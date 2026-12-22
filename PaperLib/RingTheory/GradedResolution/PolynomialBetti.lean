module
public import PaperLib.RingTheory.GradedAlgebra.HomogeneousIdeal
public import PaperLib.RingTheory.GradedResolution.BettiTable
public import PaperLib.RingTheory.StanleyReisner.Defs
public import Mathlib.RingTheory.Depth.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import TauCeti.Algebra.Category.GradedModuleCat.Ext.Finite
public import TauCeti.Algebra.Category.GradedModuleCat.Free
public import TauCeti.Algebra.Category.GradedModuleCat.Ideal
public import TauCeti.Algebra.Homology.EulerCharacteristic.ExtEuler.Graded.Poincare.Basic
public import TauCeti.LinearAlgebra.Graded.ExtendByZero

import PaperLib.RingTheory.Depth.ExtLocalization
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import TauCeti.Algebra.Category.GradedModuleCat.Idempotent.MinimalResolution
import TauCeti.Algebra.Category.ModuleCat.Ext.Basic
import TauCeti.Algebra.Homology.EulerCharacteristic.ExtEuler.Graded.ForgetGrading.Comparison
import TauCeti.Algebra.Homology.EulerCharacteristic.ExtEuler.Graded.Shift
import TauCeti.RingTheory.Depth.AuslanderBuchsbaum
import TauCeti.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.MvPolynomial.RegularSequence
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

/-!
# Graded Betti Numbers, Regularity, Projective Dimension, and Auslander–Buchsbaum
Over a field `k` and finite variable type `V`, this module equips `MvPolynomial V k` with the
standard `ℤ`-grading `TauCeti.mvPolynomialGrade V k` and develops graded Betti numbers,
Castelnuovo–Mumford regularity, projective dimension, minimal graded resolutions, the graded
Auslander–Buchsbaum formula, and short-exact-sequence / ideal calculus for finitely generated
internally `ℤ`-graded `MvPolynomial V k`-modules.

## Main declarations
* `TauCeti.mvPolynomialGrade`, `TauCeti.mvPolynomialGradedAlgebra`, `TauCeti.idealOfVars`,
  `TauCeti.idealOfVars_isMaximal`, `TauCeti.isHomogeneous_idealOfVars`,
  `TauCeti.isHomogeneous_ideal_of_isMonomialIdeal`, `TauCeti.mvPolynomialResidueObj`,
  `TauCeti.instHasExtMvPolynomialGradedModuleCat`,
  `TauCeti.instIsSemisimpleRingMvPolynomialGradeZero`.
* `TauCeti.hasProjectiveDimensionLE_mvPolynomial`, `TauCeti.subsingleton_gradedExt_of_gt_card`,
  `TauCeti.polyBetti`, `TauCeti.polyBettiSeries`, `TauCeti.polyReg`, `TauCeti.polyPd`,
  `TauCeti.polyPd_le_iff`, `TauCeti.polyPd_eq_bot_iff`, `TauCeti.polyReg_le_iff`,
  `TauCeti.polyReg_eq_bot_iff`, `TauCeti.polyBetti_of_iso`, `TauCeti.polyReg_of_iso`,
  `TauCeti.polyPd_of_iso`, `TauCeti.polyBetti_shiftObj`, `TauCeti.polyReg_shiftObj`,
  `TauCeti.polyPd_shiftObj`.
* `TauCeti.polyPd_eq_projectiveDimension`, `TauCeti.polyPd_add_depth_eq_card`,
  `TauCeti.projectiveDimension_add_depth_eq_card`.
* `TauCeti.polyPd_X₂_le`, `TauCeti.polyPd_X₁_add_one_le`, `TauCeti.polyPd_X₃_le`,
  `TauCeti.polyPd_X₂_eq_X₁_of_X₃_le`, `TauCeti.polyReg_X₂_le`, `TauCeti.polyReg_X₁_le`,
  `TauCeti.polyReg_X₃_le`, `TauCeti.polyReg_X₂_eq_X₃_of_X₁_le`,
  `TauCeti.polyReg_X₂_eq_X₁_of_X₃_add_one_lt`, strict-inequality equality laws,
  `TauCeti.ofIdealObj`, `TauCeti.quotientIdealObj`, `TauCeti.idealShortComplex`,
  `TauCeti.polyReg_quotientIdealObj_add_one`, `TauCeti.polyPd_ofIdealObj_add_one`,
  `TauCeti.polyPd_ofIdealObj_span_singleton`, `TauCeti.polyReg_ofIdealObj_span_singleton`,
  `TauCeti.polyReg_ofIdealObj_mul_singleton`, `TauCeti.polyPd_ofIdealObj_mul_singleton`,
  `TauCeti.colonShortComplex`, `TauCeti.colonShortComplex_shortExact`,
  `TauCeti.polyPd_quotientIdealObj_le_colon_sup`, `TauCeti.polyReg_quotientIdealObj_le_colon_sup`,
  and `TauCeti.witness_finOne_rat_span_X0`.
-/

@[expose] public section

open scoped BigOperators DirectSum
namespace TauCeti
open CategoryTheory CategoryTheory.Abelian

/-! ### 1. Standard `ℤ`-grading on `MvPolynomial V k` and the residue field -/

section Grading
universe uV uk
variable (V : Type uV) (k : Type uk) [CommRing k]
/-- The standard internal `ℤ`-grading on `MvPolynomial V k`, extending
`MvPolynomial.homogeneousSubmodule V k` by `⊥` in negative degrees. -/
noncomputable def mvPolynomialGrade : ℤ → Submodule k (MvPolynomial V k) :=
  Graded.extendByZero (MvPolynomial.homogeneousSubmodule V k)
/-- Definitional formula for `TauCeti.mvPolynomialGrade`. -/
theorem mvPolynomialGrade_def :
    mvPolynomialGrade V k = Graded.extendByZero (MvPolynomial.homogeneousSubmodule V k) := rfl
/-- In nonnegative degree `n : ℕ`, `mvPolynomialGrade V k n` agrees with
`MvPolynomial.homogeneousSubmodule V k n`. -/
@[simp, grind =]
theorem mvPolynomialGrade_natCast (n : ℕ) :
    mvPolynomialGrade V k n = MvPolynomial.homogeneousSubmodule V k n :=
  Graded.extendByZero_natCast _ n
/-- In every negative integer degree `q < 0`, `mvPolynomialGrade V k q` is `⊥`. -/
@[simp]
theorem mvPolynomialGrade_of_neg {q : ℤ} (hq : q < 0) : mvPolynomialGrade V k q = ⊥ :=
  Graded.extendByZero_of_neg _ hq
/-- The induced `ℤ`-indexed `GradedAlgebra` instance on `MvPolynomial V k`. -/
@[instance_reducible]
noncomputable def mvPolynomialGradedAlgebra : GradedAlgebra (mvPolynomialGrade V k) :=
  let _ := MvPolynomial.gradedAlgebra (σ := V) (R := k)
  Graded.gradedAlgebraExtendByZero (MvPolynomial.homogeneousSubmodule V k)
attribute [local instance] mvPolynomialGradedAlgebra
/-- Every variable `MvPolynomial.X v` has degree `1` in `mvPolynomialGrade V k`. -/
theorem X_mem_mvPolynomialGrade_one (v : V) :
    (MvPolynomial.X v : MvPolynomial V k) ∈ mvPolynomialGrade V k 1 := by
  rw [← Nat.cast_one, mvPolynomialGrade_natCast, MvPolynomial.mem_homogeneousSubmodule]
  exact MvPolynomial.isHomogeneous_X k v
/-- Every monomial `MvPolynomial.monomial s c` has degree `(s.degree : ℤ)`. -/
theorem monomial_mem_mvPolynomialGrade (s : V →₀ ℕ) (c : k) :
    MvPolynomial.monomial s c ∈ mvPolynomialGrade V k (s.degree : ℤ) := by
  rw [mvPolynomialGrade_natCast, MvPolynomial.mem_homogeneousSubmodule]
  exact MvPolynomial.isHomogeneous_monomial (d := s) c rfl
/-- The homogeneous maximal ideal generated by all variables in `MvPolynomial V k`. -/
noncomputable abbrev idealOfVars : Ideal (MvPolynomial V k) := MvPolynomial.idealOfVars V k
/-- Every monomial ideal in `MvPolynomial V k` is homogeneous for `mvPolynomialGrade V k`. -/
theorem isHomogeneous_ideal_of_isMonomialIdeal {I : Ideal (MvPolynomial V k)}
    (hI : MvPolynomial.IsMonomialIdeal I) : I.IsHomogeneous (mvPolynomialGrade V k) := by
  obtain ⟨M, rfl⟩ := MvPolynomial.isMonomialIdeal_iff_exists_span.mp hI
  exact Ideal.homogeneous_span _ _ fun _ ⟨s, _, hs⟩ ↦
    hs ▸ ⟨_, monomial_mem_mvPolynomialGrade V k s 1⟩
/-- The variable ideal `idealOfVars V k` is homogeneous for `mvPolynomialGrade V k`. -/
theorem isHomogeneous_idealOfVars : (idealOfVars V k).IsHomogeneous (mvPolynomialGrade V k) :=
  Ideal.homogeneous_span _ _ fun _ ⟨v, hv⟩ ↦ hv ▸ ⟨1, X_mem_mvPolynomialGrade_one V k v⟩
/-- Canonical `k`-algebra equivalence `MvPolynomial V k ⧸ idealOfVars V k ≃ₐ[k] k`. -/
noncomputable def mvPolynomialResidueAlgEquiv :
    (MvPolynomial V k ⧸ idealOfVars V k) ≃ₐ[k] k :=
  have hker : ∀ f ∈ idealOfVars V k,
      (MvPolynomial.aeval (0 : V → k) : MvPolynomial V k →ₐ[k] k) f = 0 := fun _ hf ↦ by
    rw [MvPolynomial.aeval_zero, Algebra.algebraMap_self, RingHom.id_apply]
    exact RingHom.mem_ker.mp ((MvPolynomial.ker_constantCoeff (σ := V) (R := k)).symm ▸ hf)
  AlgEquiv.ofAlgHom
    (Ideal.Quotient.liftₐ (idealOfVars V k) (MvPolynomial.aeval (0 : V → k)) hker)
    ((Ideal.Quotient.mkₐ k (idealOfVars V k)).comp (Algebra.ofId k (MvPolynomial V k)))
    (AlgHom.ext fun _ ↦ by simp)
    (Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun v ↦ by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply]
      have h0 : (Ideal.Quotient.liftₐ (idealOfVars V k) (MvPolynomial.aeval (0 : V → k)) hker)
          ((Ideal.Quotient.mkₐ k (idealOfVars V k)) (MvPolynomial.X v)) = 0 := by
        change (MvPolynomial.aeval (0 : V → k) : MvPolynomial V k →ₐ[k] k)
          (MvPolynomial.X v) = 0
        simp
      rw [h0, map_zero, map_zero, AlgHom.comp_apply, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk]
      exact (Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span (Set.mem_range_self (f := MvPolynomial.X (R := k)) v))).symm))
/-- Applying `mvPolynomialResidueAlgEquiv V k` to a residue class extracts its constant term. -/
@[simp]
theorem mvPolynomialResidueAlgEquiv_mk (f : MvPolynomial V k) :
    mvPolynomialResidueAlgEquiv V k (Ideal.Quotient.mk (idealOfVars V k) f) =
      MvPolynomial.constantCoeff f := MvPolynomial.aeval_zero f
/-- The degree-`0` subring `mvPolynomialGrade V k 0` is ring-isomorphic to `k`. -/
noncomputable def mvPolynomialGradeZeroRingEquiv : (mvPolynomialGrade V k 0) ≃+* k where
  toFun x := MvPolynomial.constantCoeff x.val
  invFun c := ⟨MvPolynomial.C c, by
    rw [← Nat.cast_zero, mvPolynomialGrade_natCast, MvPolynomial.mem_homogeneousSubmodule]
    exact MvPolynomial.isHomogeneous_C V c⟩
  left_inv x := Subtype.ext <| by
    have h0 : mvPolynomialGrade V k 0 = MvPolynomial.homogeneousSubmodule V k 0 := by
      simpa using mvPolynomialGrade_natCast V k 0
    exact (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
      ((MvPolynomial.totalDegree_zero_iff_isHomogeneous (p := x.val)).mpr
        ((MvPolynomial.mem_homogeneousSubmodule 0 x.val).mp (h0 ▸ x.property)))).symm
  right_inv c := MvPolynomial.constantCoeff_C V c
  map_mul' _ _ := map_mul _ _ _
  map_add' _ _ := map_add _ _ _
end Grading

section FieldGrading
universe uV uk
variable (V : Type uV) (k : Type uk) [Field k]
attribute [local instance] mvPolynomialGradedAlgebra
/-- Over a field `k`, the variable ideal `idealOfVars V k` is maximal. -/
theorem idealOfVars_isMaximal : (idealOfVars V k).IsMaximal :=
  MvPolynomial.isMaximal_idealOfVars V k
/-- Over a field `k`, the degree-`0` part `mvPolynomialGrade V k 0` is a semisimple ring. -/
instance instIsSemisimpleRingMvPolynomialGradeZero :
    IsSemisimpleRing (mvPolynomialGrade V k 0) :=
  (mvPolynomialGradeZeroRingEquiv V k).symm.isSemisimpleRing
end FieldGrading

section ResidueObject
universe u
variable (V : Type u) (k : Type u) [CommRing k]
attribute [local instance] mvPolynomialGradedAlgebra
/-- Homogeneity of a homogeneous ideal `I` as a submodule of the regular graded module. -/
theorem isHomogeneous_ofDecomposition_of_ideal {I : Ideal (MvPolynomial V k)}
    (hI : I.IsHomogeneous (mvPolynomialGrade V k)) :
    DirectSum.SetLike.IsHomogeneous
      (InternalGrading.ofDecomposition (mvPolynomialGrade V k)).piece I :=
  (InternalGrading.isHomogeneous_ofDecomposition_piece_iff _ (I.restrictScalars k)).2 hI
/-- The canonical quotient internal `ℤ`-grading on `MvPolynomial V k ⧸ I`. -/
noncomputable def quotientIdealGrading (I : Ideal (MvPolynomial V k))
    (hI : I.IsHomogeneous (mvPolynomialGrade V k)) : InternalGrading k (MvPolynomial V k ⧸ I) ℤ :=
  (InternalGrading.ofDecomposition (mvPolynomialGrade V k)).quotient I
    (isHomogeneous_ofDecomposition_of_ideal V k hI)
/-- A residue class in `MvPolynomial V k ⧸ I` lies in degree `q` iff it has a representative in
`mvPolynomialGrade V k q`. -/
theorem mem_quotientIdealGrading_piece_iff {I : Ideal (MvPolynomial V k)}
    (hI : I.IsHomogeneous (mvPolynomialGrade V k)) {q : ℤ} {y : MvPolynomial V k ⧸ I} :
    y ∈ (quotientIdealGrading V k I hI).piece q ↔
      ∃ a ∈ mvPolynomialGrade V k q, Ideal.Quotient.mk I a = y := by
  rw [quotientIdealGrading, InternalGrading.mem_quotient_piece_iff,
    InternalGrading.ofDecomposition_piece]; rfl
/-- Compatibility of scalar multiplication with `quotientIdealGrading`. -/
instance instGradedSMulQuotientIdealGrading (I : Ideal (MvPolynomial V k))
    (hI : I.IsHomogeneous (mvPolynomialGrade V k)) :
    SetLike.GradedSMul (mvPolynomialGrade V k) (quotientIdealGrading V k I hI).piece where
  smul_mem {_ _} a _ ha hy := by
    obtain ⟨b, hb, rfl⟩ := (mem_quotientIdealGrading_piece_iff V k hI).mp hy
    exact (mem_quotientIdealGrading_piece_iff V k hI).mpr
      ⟨a * b, SetLike.mul_mem_graded ha hb, rfl⟩
/-- A homogeneous ideal `I` of `MvPolynomial V k` as an object of `GradedModuleCat`. -/
noncomputable abbrev ofIdealObj (I : Ideal (MvPolynomial V k))
    (hI : I.IsHomogeneous (mvPolynomialGrade V k)) : GradedModuleCat.{u} (mvPolynomialGrade V k) :=
  GradedModuleCat.ofIdeal (mvPolynomialGrade V k) I hI
/-- The graded quotient `MvPolynomial V k ⧸ I` as an object of `GradedModuleCat`. -/
noncomputable abbrev quotientIdealObj (I : Ideal (MvPolynomial V k))
    (hI : I.IsHomogeneous (mvPolynomialGrade V k)) :
    GradedModuleCat.{u} (mvPolynomialGrade V k) where
  carrier := MvPolynomial V k ⧸ I
  grading := quotientIdealGrading V k I hI
/-- The residue field `MvPolynomial V k ⧸ idealOfVars V k` concentrated in degree `0`. -/
noncomputable abbrev mvPolynomialResidueObj : GradedModuleCat.{u} (mvPolynomialGrade V k) :=
  quotientIdealObj V k (idealOfVars V k) (isHomogeneous_idealOfVars V k)
/-- The graded residue field `mvPolynomialResidueObj V k` is concentrated in degree `0`. -/
theorem mvPolynomialResidueObj_piece_eq_bot {p : ℤ} (hp : p ≠ 0) :
    (mvPolynomialResidueObj V k).grading.piece p = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun y hy ↦ ?_
  obtain ⟨a, ha, rfl⟩ :=
    (mem_quotientIdealGrading_piece_iff V k (isHomogeneous_idealOfVars V k)).mp hy
  rcases lt_or_gt_of_ne hp with hneg | hpos
  · rw [mvPolynomialGrade_of_neg V k hneg, Submodule.mem_bot] at ha; simp [ha]
  · lift p to ℕ using hpos.le
    rw [mvPolynomialGrade_natCast, MvPolynomial.mem_homogeneousSubmodule] at ha
    rw [Ideal.Quotient.eq_zero_iff_mem]
    change a ∈ MvPolynomial.idealOfVars V k
    rw [← MvPolynomial.ker_constantCoeff, RingHom.mem_ker, MvPolynomial.constantCoeff_eq]
    exact ha.coeff_eq_zero (by simpa using (by omega : p ≠ 0).symm)
/-- The graded residue field `mvPolynomialResidueObj V k` is finite over `k`. -/
instance instModuleFiniteMvPolynomialResidueObj : Module.Finite k (mvPolynomialResidueObj V k) :=
  Module.Finite.equiv (mvPolynomialResidueAlgEquiv V k).toLinearEquiv.symm
/-- `GradedModuleCat.{u} (mvPolynomialGrade V k)` has `u`-small `Ext` groups. -/
instance instHasExtMvPolynomialGradedModuleCat :
    HasExt.{u} (GradedModuleCat.{u} (mvPolynomialGrade V k)) :=
  hasExt_of_enoughProjectives.{u} (GradedModuleCat.{u} (mvPolynomialGrade V k))
end ResidueObject

section ResidueFieldDim
universe u
/-- Over a field `k`, the graded residue field `mvPolynomialResidueObj V k` has dimension `1`. -/
theorem finrank_mvPolynomialResidueObj (V : Type u) (k : Type u) [Field k] :
    Module.finrank k (mvPolynomialResidueObj V k) = 1 := by
  rw [(mvPolynomialResidueAlgEquiv V k).toLinearEquiv.finrank_eq, Module.finrank_self]
end ResidueFieldDim

/-! ### 2. Hilbert syzygy bound, graded Betti numbers, regularity, and projective dimension -/

section BettiBasic
universe u
variable {V : Type u} {k : Type u} [Field k]
attribute [local instance] mvPolynomialGradedAlgebra
private theorem subsingleton_gradedExt_of_subsingleton_ext [Finite V]
    (M : GradedModuleCat.{u} (mvPolynomialGrade V k)) [Module.Finite (MvPolynomial V k) M] {n : ℕ}
    (h : Subsingleton (Ext.{u} (GradedModuleCat.toModuleCat.obj M)
      (GradedModuleCat.toModuleCat.obj (mvPolynomialResidueObj V k)) n)) (j : ℤ) :
    Subsingleton (GradedExt.{u} (GradedModuleCat.shift (mvPolynomialGrade V k)) M
      (mvPolynomialResidueObj V k) n j) := by
  have :=
    (GradedModuleCat.gradedExtForgetEquiv M (mvPolynomialResidueObj V k) n).toEquiv.subsingleton
  exact (Function.LeftInverse.injective (g := DirectSum.component k ℤ _ j)
    (f := DirectSum.lof k ℤ _ j) fun _ ↦ by simp).subsingleton
/-- Over a field `k` and finite variable set `V`, every `MvPolynomial V k`-module has projective
dimension at most `Fintype.card V` (Hilbert's syzygy theorem). -/
theorem hasProjectiveDimensionLE_mvPolynomial [Fintype V] (M : ModuleCat.{u} (MvPolynomial V k)) :
    HasProjectiveDimensionLE M (Fintype.card V) := by
  have hdim : ringKrullDim (MvPolynomial V k) ≤ (Fintype.card V : ℕ) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add, Nat.card_eq_fintype_card]
  exact TauCeti.IsRegularRing.hasProjectiveDimensionLE hdim M
/-- **Hilbert syzygy vanishing for graded `Ext`**: `GradedExt M k n j` vanishes for
`n > Fintype.card V`. -/
theorem subsingleton_gradedExt_of_gt_card [Fintype V]
    (M : GradedModuleCat.{u} (mvPolynomialGrade V k)) [Module.Finite (MvPolynomial V k) M]
    {n : ℕ} (hn : Fintype.card V < n) (j : ℤ) :
    Subsingleton (GradedExt.{u} (GradedModuleCat.shift (mvPolynomialGrade V k)) M
      (mvPolynomialResidueObj V k) n j) := by
  have := hasProjectiveDimensionLE_mvPolynomial (GradedModuleCat.toModuleCat.obj M)
  exact subsingleton_gradedExt_of_subsingleton_ext M (HasProjectiveDimensionLT.subsingleton
    (GradedModuleCat.toModuleCat.obj M) (Fintype.card V + 1) n hn _) j
/-- The graded Betti number `β_{i, j}(M) = dim_k Ext^i(M, k{j})`. -/
noncomputable def polyBetti (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
    (i : ℕ) (j : ℤ) : ℕ :=
  Module.finrank k (GradedExt.{u} (GradedModuleCat.shift (mvPolynomialGrade V k)) M
    (mvPolynomialResidueObj V k) i j)
/-- Definitional formula for `TauCeti.polyBetti`. -/
theorem polyBetti_def (M : GradedModuleCat.{u} (mvPolynomialGrade V k)) (i : ℕ) (j : ℤ) :
    polyBetti M i j = Module.finrank k (GradedExt.{u}
      (GradedModuleCat.shift (mvPolynomialGrade V k)) M (mvPolynomialResidueObj V k) i j) := rfl
/-- Graded Betti numbers vanish above homological degree `Fintype.card V`. -/
theorem polyBetti_eq_zero_of_gt_card [Fintype V] (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
    [Module.Finite (MvPolynomial V k) M] {i : ℕ} (hi : Fintype.card V < i) (j : ℤ) :
    polyBetti M i j = 0 := by
  have := subsingleton_gradedExt_of_gt_card M hi j
  exact Module.finrank_zero_of_subsingleton
/-- For finitely generated `M`, `polyBetti M i j = 0` iff the graded `Ext` vanishes. -/
theorem polyBetti_eq_zero_iff [Finite V] (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
    [Module.Finite (MvPolynomial V k) M] (i : ℕ) (j : ℤ) :
    polyBetti M i j = 0 ↔ Subsingleton (GradedExt.{u}
      (GradedModuleCat.shift (mvPolynomialGrade V k)) M (mvPolynomialResidueObj V k) i j) := by
  have := ((GradedModuleCat.isGradedExtInternallyFinite_of_finite.{u}
    M (mvPolynomialResidueObj V k)).finiteLaurentSupport i).finiteDimensional j
  exact Module.finrank_zero_iff
/-- The bigraded Betti series of a finitely generated graded `MvPolynomial V k`-module `M`. -/
noncomputable def polyBettiSeries [Finite V] (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
    [Module.Finite (MvPolynomial V k) M] : Bigraded.Series :=
  bigradedExtPoincareSeries.{u} k (GradedModuleCat.shift (mvPolynomialGrade V k))
    (GradedModuleCat.isGradedExtInternallyFinite_of_finite.{u} M (mvPolynomialResidueObj V k))
    (Nat.card V + 1)
/-- The `(i, j)`-th coefficient of `polyBettiSeries M`. -/
@[simp, grind =]
theorem coeff_polyBettiSeries [Finite V] (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
    [Module.Finite (MvPolynomial V k) M] (i j : ℤ) :
    (polyBettiSeries M).coeff (i, j) = if 0 ≤ i then polyBetti M i.toNat j else 0 := by
  have : Fintype V := Fintype.ofFinite V
  cases i with
  | ofNat n =>
      change (polyBettiSeries M).coeff ((n : ℤ), j) =
        if 0 ≤ (n : ℤ) then polyBetti M ((n : ℤ)).toNat j else 0
      rw [ite_eq_left_iff.mpr fun h ↦ (h (Int.natCast_nonneg n)).elim, Int.toNat_natCast,
        polyBettiSeries, coeff_bigradedExtPoincareSeries]
      split_ifs with hn
      · rfl
      · rw [Nat.card_eq_fintype_card] at hn
        exact (polyBetti_eq_zero_of_gt_card M (Nat.lt_of_succ_le (Nat.le_of_not_lt hn)) j).symm
  | negSucc n =>
      rw [ite_eq_right_iff.mpr fun h ↦ by omega, polyBettiSeries,
        coeff_bigradedExtPoincareSeries_negSucc]
/-- At `n : ℕ`, `(polyBettiSeries M).coeff ((n : ℤ), j) = polyBetti M n j`. -/
theorem coeff_polyBettiSeries_natCast [Finite V] (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
    [Module.Finite (MvPolynomial V k) M] (n : ℕ) (j : ℤ) :
    (polyBettiSeries M).coeff ((n : ℤ), j) = polyBetti M n j := by simp
/-- Castelnuovo–Mumford regularity of a finitely generated graded `MvPolynomial V k`-module. -/
noncomputable def polyReg [Finite V] (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
    [Module.Finite (MvPolynomial V k) M] : WithBot ℤ :=
  Bigraded.regularity (polyBettiSeries M)
/-- Definitional formula for `TauCeti.polyReg`. -/
theorem polyReg_def [Finite V] (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
    [Module.Finite (MvPolynomial V k) M] :
    polyReg M = Bigraded.regularity (polyBettiSeries M) := rfl
/-- The homological projective dimension `polyPd M : WithBot ℕ` of a finitely generated graded
`MvPolynomial V k`-module `M`. -/
noncomputable def polyPd [Finite V] (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
    [Module.Finite (MvPolynomial V k) M] : WithBot ℕ :=
  (polyBettiSeries M).coeff.support.sup fun p ↦ (p.1.toNat : WithBot ℕ)
/-- `polyPd M ≤ d` iff `polyBetti M i j = 0` for all `i > d` and `j : ℤ`. -/
theorem polyPd_le_iff [Finite V] (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
    [Module.Finite (MvPolynomial V k) M] (d : ℕ) :
    polyPd M ≤ (d : WithBot ℕ) ↔ ∀ i > d, ∀ j, polyBetti M i j = 0 := by
  rw [polyPd, Finset.sup_le_iff]
  refine ⟨fun h i hi j ↦ by_contra fun hne ↦ ?_, fun h p hp ↦ ?_⟩
  · have hmem : ((i : ℤ), j) ∈ (polyBettiSeries M).coeff.support := by
      rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff]; simpa using hne
    have hle : i ≤ d := by simpa using WithBot.coe_le_coe.mp (h _ hmem)
    omega
  · have hne : (polyBettiSeries M).coeff p ≠ 0 := Finsupp.mem_support_iff.mp hp
    rw [coeff_polyBettiSeries] at hne
    split_ifs at hne with hp0
    · exact WithBot.coe_le_coe.mpr
        (by by_contra hgt; exact hne (h p.1.toNat (Nat.lt_of_not_ge hgt) p.2))
    · exact (hne rfl).elim
/-- A nonzero graded Betti number `polyBetti M i j ≠ 0` bounds `polyPd M` below by `i`. -/
theorem le_polyPd_of_polyBetti_ne_zero [Finite V] {M : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    [Module.Finite (MvPolynomial V k) M] {i : ℕ} {j : ℤ} (h : polyBetti M i j ≠ 0) :
    (i : WithBot ℕ) ≤ polyPd M := by
  have hmem : ((i : ℤ), j) ∈ (polyBettiSeries M).coeff.support := by
    rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff]; simpa using h
  rw [polyPd]
  simpa using Finset.le_sup (f := fun p : ℤ × ℤ ↦ (p.1.toNat : WithBot ℕ)) hmem
/-- `polyPd M` is bounded above by `Fintype.card V`. -/
theorem polyPd_le_card [Fintype V] (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
    [Module.Finite (MvPolynomial V k) M] : polyPd M ≤ (Fintype.card V : WithBot ℕ) :=
  (polyPd_le_iff M (Fintype.card V)).mpr fun _ hi j ↦ polyBetti_eq_zero_of_gt_card M hi j
/-- `polyReg M ≤ r` iff `polyBetti M i j = 0` for all `i : ℕ` and `j : ℤ` with `r < j - i`. -/
theorem polyReg_le_iff [Finite V] (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
    [Module.Finite (MvPolynomial V k) M] (r : ℤ) :
    polyReg M ≤ (r : WithBot ℤ) ↔
      ∀ (i : ℕ) (j : ℤ), r < j - i → polyBetti M i j = 0 := by
  rw [polyReg_def, Bigraded.regularity_le_iff]
  refine ⟨fun h i j hij ↦ by_contra fun hne ↦ ?_, fun h m j hne ↦ ?_⟩
  · have := WithBot.coe_le_coe.mp (h (i : ℤ) j (by simpa using hne)); omega
  · rw [coeff_polyBettiSeries] at hne
    split_ifs at hne with hm
    · lift m to ℕ using hm; rw [Int.toNat_natCast] at hne
      exact WithBot.coe_le_coe.mpr (by by_contra hgt; exact hne (h m j (by omega)))
    · exact (hne rfl).elim
/-- Extended `WithBot ℤ` upper bound characterization of `polyReg M`. -/
theorem polyReg_le_withBot_iff [Finite V] (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
    [Module.Finite (MvPolynomial V k) M] (r : WithBot ℤ) :
    polyReg M ≤ r ↔
      ∀ (i : ℕ) (j : ℤ), r < ((j - i : ℤ) : WithBot ℤ) → polyBetti M i j = 0 := by
  cases r with
  | bot =>
      rw [le_bot_iff, polyReg_def, Bigraded.regularity_eq_bot_iff]
      refine ⟨fun h0 i j _ ↦ by
        simpa using congrArg (fun P : Bigraded.Series ↦ P.coeff (i, j)) h0, fun h ↦ by
        ext ⟨m, j⟩; rw [coeff_polyBettiSeries]; split_ifs with hm
        · exact h m.toNat j (WithBot.bot_lt_coe _)
        · rfl⟩
  | coe a => simp_rw [WithBot.coe_lt_coe]; exact polyReg_le_iff M a
/-- A nonzero graded Betti number `polyBetti M i j ≠ 0` bounds `polyReg M` below by `j - i`. -/
theorem le_polyReg_of_polyBetti_ne_zero [Finite V] {M : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    [Module.Finite (MvPolynomial V k) M] {i : ℕ} {j : ℤ} (h : polyBetti M i j ≠ 0) :
    ((j - i : ℤ) : WithBot ℤ) ≤ polyReg M :=
  Bigraded.le_regularity_of_coeff_ne_zero (by simpa using h)
/-- Graded Betti numbers are invariant under isomorphism in `GradedModuleCat`. -/
theorem polyBetti_of_iso {M N : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    (e : M ≅ N) (i : ℕ) (j : ℤ) : polyBetti M i j = polyBetti N i j :=
  (extLinearEquivOfIso k e (Iso.refl _) i).finrank_eq
/-- The bigraded Betti series is invariant under isomorphism in `GradedModuleCat`. -/
theorem polyBettiSeries_of_iso [Finite V] {M N : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    [Module.Finite (MvPolynomial V k) M] [Module.Finite (MvPolynomial V k) N] (e : M ≅ N) :
    polyBettiSeries M = polyBettiSeries N := by
  ext ⟨m, j⟩; simp [polyBetti_of_iso e]
/-- Castelnuovo–Mumford regularity `polyReg` is invariant under isomorphism. -/
theorem polyReg_of_iso [Finite V] {M N : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    [Module.Finite (MvPolynomial V k) M] [Module.Finite (MvPolynomial V k) N] (e : M ≅ N) :
    polyReg M = polyReg N := by
  rw [polyReg_def, polyReg_def, polyBettiSeries_of_iso e]
/-- Projective dimension `polyPd` is invariant under isomorphism. -/
theorem polyPd_of_iso [Finite V] {M N : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    [Module.Finite (MvPolynomial V k) M] [Module.Finite (MvPolynomial V k) N] (e : M ≅ N) :
    polyPd M = polyPd N := by
  rw [polyPd, polyPd, polyBettiSeries_of_iso e]
/-- Shifting `M` to `M.shiftObj d` shifts the internal Betti index by `-d`. -/
theorem polyBetti_shiftObj (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
    (d : ℤ) (i : ℕ) (j : ℤ) : polyBetti (M.shiftObj d) i j = polyBetti M i (j - d) := by
  induction d using Int.induction_on generalizing j with
  | zero =>
      rw [sub_zero]; exact polyBetti_of_iso ((GradedModuleCat.shiftFunctorZeroIso _).app M) i j
  | succ n ih =>
      have hiso : M.shiftObj ((n : ℤ) + 1) ≅
          (GradedModuleCat.shift (mvPolynomialGrade V k)).functor.obj (M.shiftObj n) :=
        ((GradedModuleCat.shiftFunctorAddIso (mvPolynomialGrade V k) n 1).app M).symm
      rw [polyBetti_of_iso hiso i j, polyBetti_def, (gradedExtShiftSourceEquiv k
        (GradedModuleCat.shift _) (M.shiftObj n) (mvPolynomialResidueObj V k) i j).finrank_eq,
        ← polyBetti_def, ih (j - 1)]; congr 1; omega
  | pred n ih =>
      rw [sub_eq_add_neg (-(n : ℤ)) 1]
      have hiso : M.shiftObj (-(n : ℤ) + -1) ≅
          (GradedModuleCat.shift (mvPolynomialGrade V k)).inverse.obj (M.shiftObj (-(n : ℤ))) :=
        ((GradedModuleCat.shiftFunctorAddIso (mvPolynomialGrade V k) (-(n : ℤ)) (-1)).app M).symm
      rw [polyBetti_of_iso hiso i j, polyBetti_def, (gradedExtShiftSourceInverseEquiv k
        (GradedModuleCat.shift _) (M.shiftObj (-(n : ℤ))) (mvPolynomialResidueObj V k) i
        j).finrank_eq, ← polyBetti_def, ih (j + 1)]; congr 1; omega
/-- Shifting `M` by `d` translates Castelnuovo–Mumford regularity by `+d`. -/
theorem polyReg_shiftObj [Finite V] (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
    [Module.Finite (MvPolynomial V k) M] (d : ℤ) :
    polyReg (M.shiftObj d) = polyReg M + (d : WithBot ℤ) := by
  have : Module.Finite (MvPolynomial V k) (M.shiftObj d) :=
    inferInstanceAs (Module.Finite (MvPolynomial V k) M)
  apply le_antisymm
  · refine (polyReg_le_withBot_iff _ _).mpr fun i j hij ↦ ?_
    rw [polyBetti_shiftObj]
    refine (polyReg_le_withBot_iff M (polyReg M)).mp le_rfl i (j - d) ?_
    cases hr : polyReg M with
    | bot => exact WithBot.bot_lt_coe _
    | coe a =>
        rw [hr, ← WithBot.coe_add, WithBot.coe_lt_coe] at hij
        exact WithBot.coe_lt_coe.mpr (by omega)
  · cases hr : polyReg M with
    | bot => simp
    | coe a =>
        rw [← WithBot.coe_add]; by_contra hnot
        have hle : polyReg M ≤ ((a - 1 : ℤ) : WithBot ℤ) :=
          (polyReg_le_iff M _).mpr fun i j hij ↦ by
            have h0 := (polyReg_le_withBot_iff (M.shiftObj d) (polyReg (M.shiftObj d))).mp le_rfl
              i (j + d) ((not_le.mp hnot).trans_le (WithBot.coe_le_coe.mpr (by omega)))
            rwa [polyBetti_shiftObj, add_sub_cancel_right] at h0
        rw [hr, WithBot.coe_le_coe] at hle; omega
/-- Shifting `M` by `d` preserves homological projective dimension `polyPd`. -/
theorem polyPd_shiftObj [Finite V] (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
    [Module.Finite (MvPolynomial V k) M] (d : ℤ) : polyPd (M.shiftObj d) = polyPd M := by
  have : Module.Finite (MvPolynomial V k) (M.shiftObj d) :=
    inferInstanceAs (Module.Finite (MvPolynomial V k) M)
  apply le_antisymm
  · rw [polyPd, Finset.sup_le_iff]; intro p hp
    have hne := Finsupp.mem_support_iff.mp hp; rw [coeff_polyBettiSeries] at hne
    split_ifs at hne with hp0
    · rw [polyBetti_shiftObj] at hne; exact le_polyPd_of_polyBetti_ne_zero hne
    · exact (hne rfl).elim
  · rw [polyPd, Finset.sup_le_iff]; intro p hp
    have hne := Finsupp.mem_support_iff.mp hp; rw [coeff_polyBettiSeries] at hne
    split_ifs at hne with hp0
    · have hne' : polyBetti (M.shiftObj d) p.1.toNat (p.2 + d) ≠ 0 := by
        rwa [polyBetti_shiftObj, add_sub_cancel_right]
      exact le_polyPd_of_polyBetti_ne_zero hne'
    · exact (hne rfl).elim

/-! ### 3. Minimal graded resolutions, projective dimension bridge, and Auslander–Buchsbaum -/
private theorem exists_piece_eq_bot_of_lt (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
    [Module.Finite (MvPolynomial V k) M] : ∃ b : ℤ, ∀ p < b, M.grading.piece p = ⊥ := by
  obtain ⟨I, _, d, π, hπ⟩ := GradedModuleCat.exists_finite_free_surjection M
  by_cases hne : Nonempty I
  · obtain ⟨b, hb⟩ := (Set.finite_range d).bddBelow
    refine ⟨b, fun p hp ↦ GradedModuleCat.piece_eq_bot_of_surjective π hπ p
      ((Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_)⟩
    ext i : 1
    have hxi := (GradedModuleCat.mem_free_piece_iff (mvPolynomialGrade V k) d p x).mp hx i
    have hbi : b ≤ d i := hb ⟨i, rfl⟩
    rwa [mvPolynomialGrade_of_neg V k (by omega), Submodule.mem_bot] at hxi
  · exact ⟨0, fun p _ ↦ GradedModuleCat.piece_eq_bot_of_surjective π hπ p
      ((Submodule.eq_bot_iff _).mpr fun _ _ ↦ by ext i : 1; exact (hne ⟨i⟩).elim)⟩
private theorem smul_eq_zero_of_mem_idealOfVars_of_concentrated
    (Q : GradedModuleCat.{u} (mvPolynomialGrade V k)) (p : ℤ)
    (hQ : ∀ q, q ≠ p → Q.grading.piece q = ⊥) {a : MvPolynomial V k}
    (ha : a ∈ idealOfVars V k) (y : Q) : a • y = 0 := by
  have hann := Q.positive_smul_top_eq_bot_of_concentrated p hQ
  refine Submodule.span_induction (fun _ ⟨v, hv⟩ ↦ ?_) (by simp)
    (fun _ _ _ _ hu hv ↦ by rw [add_smul, hu, hv, add_zero])
    (fun _ _ _ hu ↦ by rw [smul_eq_mul, mul_smul, hu, smul_zero]) ha
  subst hv
  have hxv : (MvPolynomial.X v : MvPolynomial V k) ∈
      ⨆ (i : ℤ) (_ : 0 < i), mvPolynomialGrade V k i :=
    Submodule.mem_iSup_of_mem 1 (Submodule.mem_iSup_of_mem zero_lt_one
      (X_mem_mvPolynomialGrade_one V k v))
  have hmem := Submodule.smul_mem_smul hxv (Submodule.mem_top : y ∈ (⊤ : Submodule k Q))
  rwa [hann, Submodule.mem_bot] at hmem
private noncomputable def gradedHomResidueShiftOfDual
    (Q : GradedModuleCat.{u} (mvPolynomialGrade V k)) (p : ℤ)
    (hQ : ∀ q, q ≠ p → Q.grading.piece q = ⊥) (φ : Q →ₗ[k] k) :
    Q ⟶ (mvPolynomialResidueObj V k).shiftObj p := by
  let f₀ : Q →ₗ[k] mvPolynomialResidueObj V k :=
    (mvPolynomialResidueAlgEquiv V k).symm.toLinearMap.comp φ
  have hsmul : ∀ (a : MvPolynomial V k) (y : Q), f₀ (a • y) = a • f₀ y := fun a y ↦ by
    have hsub : a - MvPolynomial.C (MvPolynomial.constantCoeff a) ∈ idealOfVars V k := by
      change a - MvPolynomial.C (MvPolynomial.constantCoeff a) ∈ MvPolynomial.idealOfVars V k
      rw [← MvPolynomial.ker_constantCoeff, RingHom.mem_ker, map_sub,
        MvPolynomial.constantCoeff_C, sub_self]
    have hQ0 := smul_eq_zero_of_mem_idealOfVars_of_concentrated Q p hQ hsub y
    have hK0 := smul_eq_zero_of_mem_idealOfVars_of_concentrated (mvPolynomialResidueObj V k) 0
      (fun _ hq ↦ mvPolynomialResidueObj_piece_eq_bot V k hq) hsub (f₀ y)
    rw [sub_smul, sub_eq_zero] at hQ0 hK0
    rw [hQ0.trans (algebraMap_smul (MvPolynomial V k) _ y),
      hK0.trans (algebraMap_smul (MvPolynomial V k) _ (f₀ y)), map_smul]
  refine GradedModuleCat.ofHom { toFun := f₀, map_add' := f₀.map_add, map_smul' := hsmul }
    (LinearMap.isHomogeneous_def.mpr fun q y hy ↦ ?_)
  rw [add_zero]
  by_cases hqp : q = p
  · subst hqp
    rw [GradedModuleCat.mem_shiftObj_piece_iff, sub_self,
      GradedModuleCat.piece_eq_top_of_concentrated
        (fun _ h ↦ mvPolynomialResidueObj_piece_eq_bot V k h)]
    exact Submodule.mem_top
  · rw [hQ q hqp, Submodule.mem_bot] at hy; subst hy; simp
private theorem subsingleton_term_of_forall_polyBetti_eq_zero [Finite V]
    (M : GradedModuleCat.{u} (mvPolynomialGrade V k)) [Module.Finite (MvPolynomial V k) M]
    (r : GradedProjectiveResolution.{u, u, u, u} (mvPolynomialGrade V k) M.grading)
    (hr : r.IsMinimal) (b : ℤ) (hbelow : ∀ n p, p < b → (r.grading n).piece p = ⊥)
    (n : ℕ) (hvan : ∀ j : ℤ, polyBetti M n j = 0) : Subsingleton (r.X n) := by
  have hpiece : ∀ p : ℤ, (r.grading n).piece p ≤
      (⨆ (i : ℤ) (_ : 0 < i), mvPolynomialGrade V k i) • (⊤ : Submodule k (r.X n)) :=
    fun p ↦ (r.termObj n).piece_le_positive_smul_top_of_subsingleton_hom
      (fun _ hq ↦ mvPolynomialGrade_of_neg V k hq) p <| by
    let Q := (r.termObj n).degreeQuotient p
    have hQ : ∀ q, q ≠ p → Q.grading.piece q = ⊥ :=
      fun _ hq ↦ (r.termObj n).degreeQuotient_piece_eq_bot hq
    have hQsub : Subsingleton Q := by
      by_contra hnot; rw [not_subsingleton_iff_nontrivial] at hnot
      obtain ⟨y, hy⟩ := exists_ne (0 : Q)
      obtain ⟨φ, hφy, _⟩ :=
        Submodule.exists_le_ker_of_notMem (p := (⊥ : Submodule k Q)) (by simpa using hy)
      let ψ := gradedHomResidueShiftOfDual Q p hQ φ
      obtain ⟨x, hx⟩ := (r.termObj n).degreeQuotientπ_surjective p y
      have hne : ((r.termObj n).degreeQuotientπ p ≫ ψ) ≠ 0 := fun h0 ↦ by
        have h := LinearMap.congr_fun (congrArg GradedModuleCat.Hom.hom h0) x
        simp only [GradedModuleCat.hom_comp, LinearMap.comp_apply, hx,
          GradedModuleCat.hom_zero, LinearMap.zero_apply] at h
        exact (map_ne_zero_iff _ (mvPolynomialResidueAlgEquiv V k).symm.injective).mpr hφy h
      have := (polyBetti_eq_zero_iff M n p).mp (hvan p)
      have hsubExt : Subsingleton (Ext.{u} M ((mvPolynomialResidueObj V k).shiftObj p) n) :=
        (extLinearEquivOfIso k (Iso.refl M) ((GradedModuleCat.shiftPowIso _ p).app
          (mvPolynomialResidueObj V k)) n).symm.toEquiv.subsingleton
      let Kp := (mvPolynomialResidueObj V k).shiftObj p
      have hKshift : ∀ q, q ≠ p → Kp.grading.piece q = ⊥ := fun q hq ↦
        (Submodule.eq_bot_iff _).mpr fun z hz ↦ (Submodule.eq_bot_iff _).mp
          (mvPolynomialResidueObj_piece_eq_bot V k (sub_ne_zero.mpr hq)) z
          ((GradedModuleCat.mem_shiftObj_piece_iff (mvPolynomialResidueObj V k) p q z).mp hz)
      exact hne (((hr.subsingleton_ext_iff
        (Kp.positive_smul_top_eq_bot_of_concentrated p hKshift) n).mp hsubExt).elim _ 0)
    exact subsingleton_of_forall_eq 0 fun _ ↦ GradedModuleCat.hom_ext <|
      LinearMap.ext fun _ ↦ hQsub.elim _ _
  exact InternalGrading.subsingleton_of_positive_smul_top_eq_top (mvPolynomialGrade V k) b
    (hbelow n) (top_unique ((r.grading n).isInternal.submodule_iSup_eq_top.symm.le.trans
      (iSup_le hpiece)))
private theorem subsingleton_of_forall_polyBetti_zero_eq_zero [Finite V]
    (M : GradedModuleCat.{u} (mvPolynomialGrade V k)) [Module.Finite (MvPolynomial V k) M]
    (h0 : ∀ j : ℤ, polyBetti M 0 j = 0) : Subsingleton M := by
  obtain ⟨b, hb⟩ := exists_piece_eq_bot_of_lt M
  obtain ⟨r, hr, hbelow⟩ := GradedProjectiveResolution.exists_isMinimal
    (fun _ hq ↦ mvPolynomialGrade_of_neg V k hq) M b hb
  have := subsingleton_term_of_forall_polyBetti_eq_zero M r hr b hbelow 0 h0
  exact r.surjective_π.subsingleton
/-- `polyPd M = ⊥` if and only if `M` is a zero module (`Subsingleton M`). -/
theorem polyPd_eq_bot_iff [Finite V] (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
    [Module.Finite (MvPolynomial V k) M] : polyPd M = ⊥ ↔ Subsingleton M := by
  refine ⟨fun hbot ↦ subsingleton_of_forall_polyBetti_zero_eq_zero M fun j ↦
      by_contra fun hne ↦ WithBot.coe_ne_bot (le_bot_iff.mp (hbot ▸
        le_polyPd_of_polyBetti_ne_zero hne)), fun hsub ↦ ?_⟩
  rw [polyPd, Finset.sup_eq_bot_iff]; intro p hp
  have hne := Finsupp.mem_support_iff.mp hp; rw [coeff_polyBettiSeries] at hne
  split_ifs at hne with hp0
  · exact (hne ((polyBetti_eq_zero_iff M p.1.toNat p.2).mpr
      (subsingleton_gradedExt_of_subsingleton_ext M
        (subsingleton_ext_of_isZero_left (@ModuleCat.isZero_of_subsingleton _ _ _ hsub) _ _)
        p.2))).elim
  · exact (hne rfl).elim
/-- `polyReg M = ⊥` if and only if `M` is a zero module (`Subsingleton M`). -/
theorem polyReg_eq_bot_iff [Finite V] (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
    [Module.Finite (MvPolynomial V k) M] : polyReg M = ⊥ ↔ Subsingleton M := by
  rw [← polyPd_eq_bot_iff M, polyReg_def, Bigraded.regularity_eq_bot_iff]
  refine ⟨fun h0 ↦ by rw [polyPd, h0]; simp, fun hbot ↦ ?_⟩
  ext ⟨m, j⟩; rw [coeff_polyBettiSeries]
  split_ifs with hm
  · exact by_contra fun hne ↦
      WithBot.coe_ne_bot (le_bot_iff.mp (hbot ▸ le_polyPd_of_polyBetti_ne_zero hne))
  · rfl
private theorem polyPd_map_le_projectiveDimension_of_reflect [Finite V]
    (M : GradedModuleCat.{u} (mvPolynomialGrade V k)) [Module.Finite (MvPolynomial V k) M]
    {A : Type u} [CommRing A] (X K : ModuleCat.{u} A)
    (hExt : ∀ i, Subsingleton (Ext.{u} X K i) → ∀ j, polyBetti M i j = 0) :
    ((polyPd M).map (Nat.cast : ℕ → ℕ∞) : WithBot ℕ∞) ≤ projectiveDimension X := by
  induction h : projectiveDimension X with
  | bot =>
      have h0 : ∀ j, polyBetti M 0 j = 0 :=
        hExt 0 (subsingleton_ext_of_isZero_left ((projectiveDimension_eq_bot_iff _).mp h) K 0)
      rw [(polyPd_eq_bot_iff M).mpr (subsingleton_of_forall_polyBetti_zero_eq_zero M h0)]; rfl
  | coe d =>
      induction d with
      | top => exact le_top
      | coe n =>
          have : HasProjectiveDimensionLE X n := (projectiveDimension_le_iff _ n).mp h.le
          have hpd : polyPd M ≤ (n : WithBot ℕ) := (polyPd_le_iff M n).mpr fun i hi ↦
            hExt i (HasProjectiveDimensionLT.subsingleton X (n + 1) i hi K)
          cases hM : polyPd M with
          | bot => exact bot_le
          | coe m =>
              rw [hM] at hpd
              exact WithBot.coe_le_coe.mpr (Nat.cast_le.mpr (WithBot.coe_le_coe.mp hpd))
/-- **Projective dimension comparison**: `polyPd M` equals
`CategoryTheory.projectiveDimension (GradedModuleCat.toModuleCat.obj M)`. -/
theorem polyPd_eq_projectiveDimension [Finite V] (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
    [Module.Finite (MvPolynomial V k) M] :
    ((polyPd M).map (Nat.cast : ℕ → ℕ∞) : WithBot ℕ∞) =
      projectiveDimension (GradedModuleCat.toModuleCat.obj M) := by
  refine le_antisymm (polyPd_map_le_projectiveDimension_of_reflect M
    (GradedModuleCat.toModuleCat.obj M)
    (GradedModuleCat.toModuleCat.obj (mvPolynomialResidueObj V k)) fun i h j ↦
      (polyBetti_eq_zero_iff M i j).mpr (subsingleton_gradedExt_of_subsingleton_ext M h j)) ?_
  cases hM : polyPd M with
  | bot =>
      rw [(projectiveDimension_eq_bot_iff _).mpr
        (@ModuleCat.isZero_of_subsingleton _ _ _ ((polyPd_eq_bot_iff M).mp hM))]
      exact bot_le
  | coe d =>
      change projectiveDimension (GradedModuleCat.toModuleCat.obj M) ≤ (d : WithBot ℕ∞)
      rw [projectiveDimension_le_iff]
      obtain ⟨b, hb⟩ := exists_piece_eq_bot_of_lt M
      obtain ⟨r, hr, hbelow⟩ := GradedProjectiveResolution.exists_isMinimal
        (fun _ hq ↦ mvPolynomialGrade_of_neg V k hq) M b hb
      exact r.hasProjectiveDimensionLT (d + 1) fun i hi ↦
        subsingleton_term_of_forall_polyBetti_eq_zero M r hr b hbelow i
          ((polyPd_le_iff M d).mp hM.le i hi)
private theorem subsingleton_of_subsingleton_localizedModule_of_le_annihilator
    {R : Type u} [CommRing R] {m : Ideal R} [hm : m.IsMaximal]
    {E : Type*} [AddCommGroup E] [Module R E] (hann : m ≤ Module.annihilator R E)
    (hloc : Subsingleton (LocalizedModule m.primeCompl E)) : Subsingleton E := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨u, hu⟩ := LocalizedModule.mk_eq.mp (hloc.elim
    (LocalizedModule.mk x (1 : m.primeCompl)) (LocalizedModule.mk (0 : E) 1))
  simp only [Submonoid.smul_def, one_smul, smul_zero] at hu
  have htop : m ⊔ Ideal.span {(u : R)} = ⊤ := by
    by_contra hne
    have hmem : (u : R) ∈ m ⊔ Ideal.span {(u : R)} :=
      Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
    rw [← hm.eq_of_le hne le_sup_left] at hmem; exact u.property hmem
  obtain ⟨a, ham, b, hbu, hab⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top : (1 : R) ∈ _)
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hbu
  have hx1 : x = (a + c * (u : R)) • x := by rw [hab, one_smul]
  rwa [add_smul, mul_smul, hu, Module.mem_annihilator.mp (hann ham) x, smul_zero, add_zero] at hx1
private theorem polyBetti_eq_zero_of_subsingleton_localizedExt [Finite V]
    (M : GradedModuleCat.{u} (mvPolynomialGrade V k)) [Module.Finite (MvPolynomial V k) M] {i : ℕ}
    (hloc : Subsingleton (Ext.{u}
      ((GradedModuleCat.toModuleCat.obj M).localizedModule (idealOfVars V k).primeCompl)
      ((GradedModuleCat.toModuleCat.obj (mvPolynomialResidueObj V k)).localizedModule
        (idealOfVars V k).primeCompl) i)) (j : ℤ) :
    polyBetti M i j = 0 := by
  let m := idealOfVars V k; have : m.IsMaximal := idealOfVars_isMaximal V k
  have : Module.Finite (MvPolynomial V k) (GradedModuleCat.toModuleCat.obj M) :=
    inferInstanceAs (Module.Finite (MvPolynomial V k) M)
  rw [← ModuleCat.localizedModuleFunctor_obj, ← ModuleCat.localizedModuleFunctor_obj] at hloc
  have hlocExt := (ModuleCat.localizedModuleExtLinearEquiv m.primeCompl
    (GradedModuleCat.toModuleCat.obj M)
    (GradedModuleCat.toModuleCat.obj (mvPolynomialResidueObj V k)) i).toEquiv.subsingleton
  have hsubExt := subsingleton_of_subsingleton_localizedModule_of_le_annihilator (m := m)
    (fun a ha ↦ Module.mem_annihilator.mpr fun x ↦ Ext.smul_eq_zero_of_mem_annihilator_right
      (Module.mem_annihilator.mpr fun y ↦ smul_eq_zero_of_mem_idealOfVars_of_concentrated
        (mvPolynomialResidueObj V k) 0
        (fun _ hq ↦ mvPolynomialResidueObj_piece_eq_bot V k hq) ha y) x) hlocExt
  exact (polyBetti_eq_zero_iff M i j).mpr (subsingleton_gradedExt_of_subsingleton_ext M hsubExt j)
private theorem projectiveDimension_localizedModule_idealOfVars [Finite V]
    (M : GradedModuleCat.{u} (mvPolynomialGrade V k)) [Module.Finite (MvPolynomial V k) M] :
    projectiveDimension ((GradedModuleCat.toModuleCat.obj M).localizedModule
      (idealOfVars V k).primeCompl) = projectiveDimension (GradedModuleCat.toModuleCat.obj M) :=
  le_antisymm
    (ModuleCat.projectiveDimension_le_projectiveDimension_of_isLocalizedModule
      (idealOfVars V k).primeCompl _)
    (polyPd_eq_projectiveDimension M ▸ polyPd_map_le_projectiveDimension_of_reflect M _ _
      fun _ h ↦ polyBetti_eq_zero_of_subsingleton_localizedExt M h)
private theorem ideal_depth_eq_localRing_depth_localizedModule
    {R : Type u} [CommRing R] [IsNoetherianRing R] (m : Ideal R) [hm : m.IsMaximal]
    (M : ModuleCat.{u} R) : m.depth M = IsLocalRing.depth (M.localizedModule m.primeCompl) := by
  let Rm := Localization.AtPrime m; let N : ModuleCat.{u} R := ModuleCat.of R (Shrink.{u} (R ⧸ m))
  have : Module.Finite R N := Module.Finite.equiv (Shrink.linearEquiv R (R ⧸ m)).symm
  have hann : m ≤ Module.annihilator R N := fun a ha ↦ Module.mem_annihilator.mpr fun x ↦ by
    apply (Shrink.linearEquiv R (R ⧸ m)).injective; rw [map_smul, map_zero]
    induction (Shrink.linearEquiv R (R ⧸ m) x) using Submodule.Quotient.induction_on with | H r =>
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, Submodule.Quotient.mk_eq_zero]
      exact Ideal.mul_mem_right r m ha
  have hiso : N.localizedModule m.primeCompl ≅
      ModuleCat.of Rm (Shrink.{u} (Rm ⧸ IsLocalRing.maximalIdeal Rm)) := by
    let e1 := (Shrink.linearEquiv Rm _).trans (IsLocalizedModule.mapEquiv m.primeCompl
      (LocalizedModule.mkLinearMap m.primeCompl N)
      (LocalizedModule.mkLinearMap m.primeCompl (R ⧸ m)) Rm (Shrink.linearEquiv R (R ⧸ m)))
    let e2 := (IsLocalizedModule.linearEquiv m.primeCompl
      (LocalizedModule.mkLinearMap m.primeCompl (R ⧸ m))
      (m.toLocalizedQuotient' Rm m.primeCompl (Algebra.linearMap R Rm)))
      |>.extendScalarsOfIsLocalization m.primeCompl Rm
    have heq : m.localized' Rm m.primeCompl (Algebra.linearMap R Rm) =
        IsLocalRing.maximalIdeal Rm := by
      rw [Ideal.localized'_eq_map, IsLocalization.AtPrime.map_eq_maximalIdeal m Rm]
    exact ((e1.trans e2).trans ((Submodule.quotEquivOfEq _ _ heq).trans
      (Shrink.linearEquiv Rm _).symm)).toModuleIso
  rw [Ideal.depth, IsLocalRing.depth, Ideal.depth, ← ModuleCat.depth_eq_of_iso_left _ hiso]
  refine eq_of_forall_le_iff fun n ↦ ?_
  have hle {A : Type u} [CommRing A] [Small.{u} A] (X Y : ModuleCat.{u} A) :
      n ≤ X.depth Y ↔ ∀ i : ℕ, (i : ℕ∞) < n → Subsingleton (Ext.{u} X Y i) :=
    ⟨fun hn _ hi ↦ ModuleCat.subsingleton_ext_of_lt_depth (hi.trans_le hn), fun hn ↦ le_sSup hn⟩
  rw [hle, hle]
  refine forall₂_congr fun i _ ↦
    ⟨ModuleCat.subsingleton_ext_localizedModule_of_subsingleton _, fun h ↦
      by_contra fun hnot ↦ not_nontrivial_iff_subsingleton.mpr h
        (ModuleCat.nontrivial_ext_localizedModule_of_le_annihilator_left hann
          (not_subsingleton_iff_nontrivial.mp hnot))⟩
private theorem depth_localization_idealOfVars_eq_card [Fintype V] :
    IsLocalRing.depth (ModuleCat.of (Localization.AtPrime (idealOfVars V k))
      (Localization.AtPrime (idealOfVars V k))) = (Fintype.card V : ℕ∞) := by
  let R := MvPolynomial V k; let m := idealOfVars V k; let Rm := Localization.AtPrime m
  have : m.IsMaximal := idealOfVars_isMaximal V k
  have : IsRegularLocalRing Rm := IsRegularRing.isRegularLocalRing_localization m
  have hle : (IsLocalRing.depth (ModuleCat.of Rm Rm) : WithBot ℕ∞) ≤
      (Fintype.card V : WithBot ℕ∞) := by
    rw [IsRegularLocalRing.depth_eq_ringKrullDim,
      IsLocalization.AtPrime.ringKrullDim_eq_height m Rm]
    refine Ideal.height_le_ringKrullDim_of_isPrime.trans_eq ?_
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add, Nat.card_eq_fintype_card]
  have hge : (Fintype.card V : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of Rm Rm) := by
    have hiso : ModuleCat.of Rm Rm ≅ (ModuleCat.of R R).localizedModule m.primeCompl :=
      (((IsLocalizedModule.iso m.primeCompl (Algebra.linearMap R Rm)).extendScalarsOfIsLocalization
        m.primeCompl Rm).symm.trans (Shrink.linearEquiv Rm _).symm).toModuleIso
    rw [IsLocalRing.depth_eq_of_iso hiso,
      ← ideal_depth_eq_localRing_depth_localizedModule m (ModuleCat.of R R),
      Ideal.depth_eq_sSup_length_isRegular m (ModuleCat.of R R) (by
        rw [lt_top_iff_ne_top, smul_eq_mul, Ideal.mul_top]
        exact (idealOfVars_isMaximal V k).ne_top)]
    refine le_sSup ⟨Finset.univ.toList.map (MvPolynomial.X : V → R),
      MvPolynomial.isRegular_map_X _ (Finset.nodup_toList _),
      fun _ hr ↦ let ⟨v, _, hv⟩ := List.mem_map.mp hr; hv ▸ Ideal.subset_span ⟨v, rfl⟩,
      by simp [Finset.length_toList]⟩
  exact le_antisymm (WithBot.coe_le_coe.mp hle) hge
/-- **Graded Auslander–Buchsbaum formula**: for nonzero finitely generated graded `M`,
`polyPd M + Ideal.depth (idealOfVars V k) M = Fintype.card V`. -/
theorem polyPd_add_depth_eq_card [Fintype V] (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
    [Module.Finite (MvPolynomial V k) M] [Nontrivial M] :
    ((polyPd M).map (Nat.cast : ℕ → ℕ∞) : WithBot ℕ∞) +
      (Ideal.depth (idealOfVars V k) (GradedModuleCat.toModuleCat.obj M) : WithBot ℕ∞) =
      (Fintype.card V : WithBot ℕ∞) := by
  let m := idealOfVars V k; let Rm := Localization.AtPrime m
  have : m.IsMaximal := idealOfVars_isMaximal V k
  have : Module.Finite (MvPolynomial V k) (GradedModuleCat.toModuleCat.obj M) :=
    inferInstanceAs (Module.Finite (MvPolynomial V k) M)
  let Mm := (GradedModuleCat.toModuleCat.obj M).localizedModule m.primeCompl
  have : Module.Finite Rm Mm := Module.Finite.equiv (Shrink.linearEquiv Rm _).symm
  have hpdEq : projectiveDimension Mm = ((polyPd M).map (Nat.cast : ℕ → ℕ∞) : WithBot ℕ∞) :=
    (projectiveDimension_localizedModule_idealOfVars M).trans (polyPd_eq_projectiveDimension M).symm
  have hneBot : projectiveDimension Mm ≠ ⊥ := by
    rw [hpdEq]
    cases hM : polyPd M with
    | bot => exact absurd ((polyPd_eq_bot_iff M).mp hM) (not_subsingleton M)
    | coe _ => exact WithBot.coe_ne_bot
  have : Nontrivial Mm := by_contra fun hnot ↦ hneBot ((projectiveDimension_eq_bot_iff Mm).mpr
    (@ModuleCat.isZero_of_subsingleton _ _ _ (not_nontrivial_iff_subsingleton.mp hnot)))
  have hneTop : projectiveDimension Mm ≠ ⊤ := by
    rw [hpdEq]
    cases hM : polyPd M with
    | bot => exact bot_ne_top
    | coe d => exact WithBot.coe_eq_top.not.mpr (ENat.natCast_ne_top d)
  have hab := ModuleCat.projectiveDimension_add_depth_eq_depth Mm hneTop
  rwa [hpdEq, ← ideal_depth_eq_localRing_depth_localizedModule m
    (GradedModuleCat.toModuleCat.obj M), depth_localization_idealOfVars_eq_card] at hab
/-- **Graded Auslander–Buchsbaum formula (categorical projective dimension form)**. -/
theorem projectiveDimension_add_depth_eq_card [Fintype V]
    (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
    [Module.Finite (MvPolynomial V k) M] [Nontrivial M] :
    projectiveDimension (GradedModuleCat.toModuleCat.obj M) +
      (Ideal.depth (idealOfVars V k) (GradedModuleCat.toModuleCat.obj M) : WithBot ℕ∞) =
      (Fintype.card V : WithBot ℕ∞) :=
  polyPd_eq_projectiveDimension M ▸ polyPd_add_depth_eq_card M

/-! ### 4. Short-exact-sequence laws, homogeneous ideals, and concrete witness -/

section ShortExactLaws
variable [Finite V] {S : ShortComplex (GradedModuleCat.{u} (mvPolynomialGrade V k))}
  [Module.Finite (MvPolynomial V k) S.X₁] [Module.Finite (MvPolynomial V k) S.X₂]
  [Module.Finite (MvPolynomial V k) S.X₃]
private theorem polyPd_le_withBot_iff (M : GradedModuleCat.{u} (mvPolynomialGrade V k))
    [Module.Finite (MvPolynomial V k) M] (d : WithBot ℕ) :
    polyPd M ≤ d ↔ ∀ (i : ℕ) (j : ℤ), d < (i : WithBot ℕ) → polyBetti M i j = 0 := by
  cases d with
  | bot =>
      rw [le_bot_iff, polyPd_eq_bot_iff]
      refine ⟨fun hsub i j _ ↦ (polyBetti_eq_zero_iff M i j).mpr
        (subsingleton_gradedExt_of_subsingleton_ext M (subsingleton_ext_of_isZero_left
          (@ModuleCat.isZero_of_subsingleton _ _ _ hsub) _ i) j),
        fun h ↦ subsingleton_of_forall_polyBetti_zero_eq_zero M fun j ↦
          h 0 j (WithBot.bot_lt_coe 0)⟩
  | coe n =>
      exact (polyPd_le_iff M n).trans
        ⟨fun h i j hij ↦ h i (WithBot.coe_lt_coe.mp hij) j,
          fun h i hi j ↦ h i j (WithBot.coe_lt_coe.mpr hi)⟩
private theorem subsingleton_gradedExt_of_polyPd_lt
    {M : GradedModuleCat.{u} (mvPolynomialGrade V k)} [Module.Finite (MvPolynomial V k) M]
    {i : ℕ} (hi : polyPd M < (i : WithBot ℕ)) (j : ℤ) :
    Subsingleton (GradedExt.{u} (GradedModuleCat.shift (mvPolynomialGrade V k)) M
      (mvPolynomialResidueObj V k) i j) :=
  (polyBetti_eq_zero_iff M i j).mp ((polyPd_le_withBot_iff M (polyPd M)).mp le_rfl i j hi)
private theorem subsingleton_gradedExt_of_polyReg_lt
    {M : GradedModuleCat.{u} (mvPolynomialGrade V k)} [Module.Finite (MvPolynomial V k) M]
    {i : ℕ} {j : ℤ} (h : polyReg M < ((j - i : ℤ) : WithBot ℤ)) :
    Subsingleton (GradedExt.{u} (GradedModuleCat.shift (mvPolynomialGrade V k)) M
      (mvPolynomialResidueObj V k) i j) :=
  (polyBetti_eq_zero_iff M i j).mp ((polyReg_le_withBot_iff M (polyReg M)).mp le_rfl i j h)
/-- **SES projective dimension bound (middle)**: `polyPd S.X₂ ≤ max (polyPd S.X₁) (polyPd S.X₃)`. -/
theorem polyPd_X₂_le (hS : S.ShortExact) :
    polyPd S.X₂ ≤ max (polyPd S.X₁) (polyPd S.X₃) := by
  refine (polyPd_le_withBot_iff _ _).mpr fun i j hi ↦ (polyBetti_eq_zero_iff S.X₂ i j).mpr ?_
  have := subsingleton_gradedExt_of_polyPd_lt ((le_max_left _ (polyPd S.X₃)).trans_lt hi) j
  have := subsingleton_gradedExt_of_polyPd_lt ((le_max_right (polyPd S.X₁) _).trans_lt hi) j
  exact subsingleton_of_exact (exact_precomp hS _ i)
/-- **SES projective dimension bound (left)**:
`polyPd S.X₁ + 1 ≤ max (polyPd S.X₂ + 1) (polyPd S.X₃)`. -/
theorem polyPd_X₁_add_one_le (hS : S.ShortExact) :
    polyPd S.X₁ + 1 ≤ max (polyPd S.X₂ + 1) (polyPd S.X₃) := by
  cases h₁ : polyPd S.X₁ with
  | bot => simp
  | coe a =>
      have hs : (polyBettiSeries S.X₁).coeff.support.Nonempty :=
        Finset.ne_empty_iff_nonempty.mp fun he ↦
          WithBot.coe_ne_bot (by rw [← h₁, polyPd, he, Finset.sup_empty])
      obtain ⟨p, hp, hpa⟩ := Finset.exists_mem_eq_sup _ hs fun q : ℤ × ℤ ↦ (q.1.toNat : WithBot ℕ)
      have rfl_ap : a = p.1.toNat := WithBot.coe_eq_coe.mp (h₁.symm.trans hpa)
      have hpne := Finsupp.mem_support_iff.mp hp; rw [coeff_polyBettiSeries] at hpne
      have hne : polyBetti S.X₁ a p.2 ≠ 0 := by
        split_ifs at hpne with hp0
        · rwa [rfl_ap]
        · exact (hpne rfl).elim
      let j := p.2; by_contra hnot; have hlt := not_le.mp hnot
      have h2 : polyPd S.X₂ < (a : WithBot ℕ) := by
        cases h₂ : polyPd S.X₂ with
        | bot => exact WithBot.bot_lt_coe a
        | coe b' =>
            have hlt1 := (le_max_left (polyPd S.X₂ + 1) (polyPd S.X₃)).trans_lt hlt; rw [h₂] at hlt1
            exact WithBot.coe_lt_coe.mpr (Nat.lt_of_succ_lt_succ (WithBot.coe_lt_coe.mp hlt1))
      have := subsingleton_gradedExt_of_polyPd_lt h2 j
      have := subsingleton_gradedExt_of_polyPd_lt
        ((le_max_right (polyPd S.X₂ + 1) (polyPd S.X₃)).trans_lt hlt) j
      exact hne ((polyBetti_eq_zero_iff S.X₁ a j).mpr
        (subsingleton_of_exact (exact_precomp₁ hS _ a (a + 1) (Nat.one_add a))))
/-- **SES projective dimension bound (right)**:
`polyPd S.X₃ ≤ max (polyPd S.X₂) (polyPd S.X₁ + 1)`. -/
theorem polyPd_X₃_le (hS : S.ShortExact) :
    polyPd S.X₃ ≤ max (polyPd S.X₂) (polyPd S.X₁ + 1) := by
  refine (polyPd_le_withBot_iff _ _).mpr fun i j hi ↦ (polyBetti_eq_zero_iff S.X₃ i j).mpr ?_
  have := subsingleton_gradedExt_of_polyPd_lt ((le_max_left _ (polyPd S.X₁ + 1)).trans_lt hi) j
  cases i with
  | zero => have := hS.epi_g; exact (Ext.precomp_mk₀_injective_of_epi _ S.g).subsingleton
  | succ m =>
      have hm : polyPd S.X₁ < (m : WithBot ℕ) := by
        cases h₁ : polyPd S.X₁ with
        | bot => exact WithBot.bot_lt_coe m
        | coe a =>
            have ha := (le_max_right (polyPd S.X₂) (polyPd S.X₁ + 1)).trans_lt hi; rw [h₁] at ha
            exact WithBot.coe_lt_coe.mpr (Nat.lt_of_succ_lt_succ (WithBot.coe_lt_coe.mp ha))
      have := subsingleton_gradedExt_of_polyPd_lt hm j
      exact subsingleton_of_exact (exact_precomp₃ hS _ m (m + 1) (Nat.one_add m))
/-- Strict-inequality equality for `polyPd`:
`polyPd S.X₁ < polyPd S.X₂ → polyPd S.X₂ = polyPd S.X₃`. -/
theorem polyPd_X₂_eq_X₃_of_lt (hS : S.ShortExact) (h : polyPd S.X₁ < polyPd S.X₂) :
    polyPd S.X₂ = polyPd S.X₃ :=
  le_antisymm ((le_max_iff.mp (polyPd_X₂_le hS)).resolve_left (not_le.mpr h))
    ((polyPd_X₃_le hS).trans (max_le le_rfl (by
      cases h₁ : polyPd S.X₁ <;> cases h₂ : polyPd S.X₂ <;> simp only [h₁, h₂] at h ⊢
      · exact bot_le
      · exact bot_le
      · exact (not_lt_bot h).elim
      · exact WithBot.coe_le_coe.mpr (WithBot.coe_lt_coe.mp h))))
/-- SES equality for `polyPd`: `polyPd S.X₃ ≤ polyPd S.X₁ → polyPd S.X₂ = polyPd S.X₁`. -/
theorem polyPd_X₂_eq_X₁_of_X₃_le (hS : S.ShortExact) (h : polyPd S.X₃ ≤ polyPd S.X₁) :
    polyPd S.X₂ = polyPd S.X₁ := by
  refine le_antisymm ((polyPd_X₂_le hS).trans (max_le le_rfl h)) ?_
  cases h₁ : polyPd S.X₁ with
  | bot => exact bot_le
  | coe a =>
      have hleft := polyPd_X₁_add_one_le hS
      have hlt : polyPd S.X₃ < ((a + 1 : ℕ) : WithBot ℕ) :=
        (h₁ ▸ h).trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self a))
      rw [h₁] at hleft
      have hle2 := (le_max_iff.mp hleft).resolve_right (not_le.mpr hlt)
      cases h₂ : polyPd S.X₂ with
      | bot => rw [h₂] at hle2; exact (not_lt_bot (WithBot.bot_lt_coe _ |>.trans_le hle2)).elim
      | coe b =>
          rw [h₂] at hle2
          exact WithBot.coe_le_coe.mpr (Nat.le_of_succ_le_succ (WithBot.coe_le_coe.mp hle2))
/-- Strict-inequality equality for `polyPd`:
`polyPd S.X₂ < polyPd S.X₁ → polyPd S.X₃ = polyPd S.X₁ + 1`. -/
theorem polyPd_X₃_eq_X₁_add_one_of_lt (hS : S.ShortExact) (h : polyPd S.X₂ < polyPd S.X₁) :
    polyPd S.X₃ = polyPd S.X₁ + 1 := by
  have hle : polyPd S.X₃ ≤ polyPd S.X₁ + 1 :=
    (polyPd_X₃_le hS).trans (max_le (h.le.trans <| by
      cases polyPd S.X₁ with
      | bot => exact bot_le
      | coe a => exact WithBot.coe_le_coe.mpr (Nat.le_succ a)) le_rfl)
  have hlt : polyPd S.X₂ + 1 < polyPd S.X₁ + 1 := by
    cases h₁ : polyPd S.X₁ <;> cases h₂ : polyPd S.X₂ <;> simp only [h₁, h₂] at h ⊢
    · exact (lt_irrefl _ h).elim
    · exact (not_lt_bot h).elim
    · exact WithBot.bot_lt_coe _
    · exact WithBot.coe_lt_coe.mpr (Nat.succ_lt_succ (WithBot.coe_lt_coe.mp h))
  exact le_antisymm hle ((le_max_iff.mp (polyPd_X₁_add_one_le hS)).resolve_left (not_le.mpr hlt))
/-- Strict-inequality equality for `polyPd`:
`polyPd S.X₂ < polyPd S.X₃ → polyPd S.X₃ = polyPd S.X₁ + 1`. -/
theorem polyPd_X₃_eq_X₁_add_one_of_X₂_lt (hS : S.ShortExact)
    (h : polyPd S.X₂ < polyPd S.X₃) : polyPd S.X₃ = polyPd S.X₁ + 1 :=
  le_antisymm ((le_max_iff.mp (polyPd_X₃_le hS)).resolve_left (not_le.mpr h))
    ((polyPd_X₁_add_one_le hS).trans (max_le (by
      cases h₂ : polyPd S.X₂ <;> cases h₃ : polyPd S.X₃ <;> simp only [h₂, h₃] at h ⊢
      · exact bot_le
      · exact bot_le
      · exact (not_lt_bot h).elim
      · exact WithBot.coe_le_coe.mpr (WithBot.coe_lt_coe.mp h)) le_rfl))
/-- **SES regularity bound (middle)**: `polyReg S.X₂ ≤ max (polyReg S.X₁) (polyReg S.X₃)`. -/
theorem polyReg_X₂_le (hS : S.ShortExact) :
    polyReg S.X₂ ≤ max (polyReg S.X₁) (polyReg S.X₃) :=
  (polyReg_le_withBot_iff _ _).mpr fun i j h ↦ (polyBetti_eq_zero_iff S.X₂ i j).mpr <|
    subsingleton_gradedExt_withBot_of_shortExact₂' hS (fun _ _ hm ↦
      subsingleton_gradedExt_of_polyReg_lt hm) (fun _ _ hm ↦
      subsingleton_gradedExt_of_polyReg_lt hm) i j h
/-- **SES regularity bound (left)**: `polyReg S.X₁ ≤ max (polyReg S.X₂) (polyReg S.X₃ + 1)`. -/
theorem polyReg_X₁_le (hS : S.ShortExact) :
    polyReg S.X₁ ≤ max (polyReg S.X₂) (polyReg S.X₃ + 1) :=
  (polyReg_le_withBot_iff _ _).mpr fun i j h ↦ (polyBetti_eq_zero_iff S.X₁ i j).mpr <|
    subsingleton_gradedExt_withBot_of_shortExact₁' hS (fun _ _ hm ↦
      subsingleton_gradedExt_of_polyReg_lt hm) (fun _ _ hm ↦
      subsingleton_gradedExt_of_polyReg_lt hm) i j h
/-- **SES regularity bound (right)**:
`polyReg S.X₃ ≤ max (polyReg S.X₁ + (-1 : ℤ)) (polyReg S.X₂)`. -/
theorem polyReg_X₃_le (hS : S.ShortExact) :
    polyReg S.X₃ ≤ max (polyReg S.X₁ + (-1 : ℤ)) (polyReg S.X₂) :=
  (polyReg_le_withBot_iff _ _).mpr fun i j h ↦ (polyBetti_eq_zero_iff S.X₃ i j).mpr <|
    subsingleton_gradedExt_withBot_of_shortExact₃' hS (fun _ _ hm ↦
      subsingleton_gradedExt_of_polyReg_lt hm) (fun _ _ hm ↦
      subsingleton_gradedExt_of_polyReg_lt hm) i j h
/-- Strict-inequality equality for `polyReg`:
`polyReg S.X₂ < polyReg S.X₁ → polyReg S.X₁ = polyReg S.X₃ + 1`. -/
theorem polyReg_X₁_eq_X₃_add_one_of_lt (hS : S.ShortExact)
    (h : polyReg S.X₂ < polyReg S.X₁) : polyReg S.X₁ = polyReg S.X₃ + 1 := by
  refine le_antisymm ((le_max_iff.mp (polyReg_X₁_le hS)).resolve_left (not_le.mpr h)) ?_
  have h3 := polyReg_X₃_le hS
  cases h₁ : polyReg S.X₁ <;> cases h₂ : polyReg S.X₂ <;> cases h₃ : polyReg S.X₃
  all_goals simp only [h₁, h₂, h₃] at h h3 ⊢
  all_goals try exact bot_le
  all_goals try exact (not_lt_bot h).elim
  · rw [← WithBot.coe_add, max_bot_right, WithBot.coe_le_coe] at h3
    rw [← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_le_coe]; omega
  · rw [WithBot.coe_lt_coe] at h
    rw [← WithBot.coe_add, ← WithBot.coe_max, WithBot.coe_le_coe] at h3
    rw [← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_le_coe]; omega
/-- Strict-inequality equality for `polyReg`:
`polyReg S.X₁ < polyReg S.X₂ → polyReg S.X₂ = polyReg S.X₃`. -/
theorem polyReg_X₂_eq_X₃_of_lt (hS : S.ShortExact) (h : polyReg S.X₁ < polyReg S.X₂) :
    polyReg S.X₂ = polyReg S.X₃ :=
  le_antisymm ((le_max_iff.mp (polyReg_X₂_le hS)).resolve_left (not_le.mpr h))
    ((polyReg_X₃_le hS).trans (max_le (by
      cases h₁ : polyReg S.X₁ <;> cases h₂ : polyReg S.X₂
      all_goals simp only [h₁, h₂] at h ⊢
      · exact bot_le
      · exact bot_le
      · exact (not_lt_bot h).elim
      · rw [WithBot.coe_lt_coe] at h; rw [← WithBot.coe_add, WithBot.coe_le_coe]; omega) le_rfl))
/-- SES equality for `polyReg`: `polyReg S.X₁ ≤ polyReg S.X₃ → polyReg S.X₂ = polyReg S.X₃`. -/
theorem polyReg_X₂_eq_X₃_of_X₁_le (hS : S.ShortExact) (h : polyReg S.X₁ ≤ polyReg S.X₃) :
    polyReg S.X₂ = polyReg S.X₃ := by
  refine le_antisymm ((polyReg_X₂_le hS).trans (max_le h le_rfl)) ?_
  cases h₃ : polyReg S.X₃ with
  | bot => exact bot_le
  | coe c =>
      have h3le := polyReg_X₃_le hS; rw [h₃] at h3le h
      have h1sub : polyReg S.X₁ + (-1 : ℤ) < (c : WithBot ℤ) := by
        cases h₁ : polyReg S.X₁ with
        | bot => exact WithBot.bot_lt_coe c
        | coe a =>
            rw [h₁, WithBot.coe_le_coe] at h; rw [← WithBot.coe_add, WithBot.coe_lt_coe]; omega
      exact (le_max_iff.mp h3le).resolve_left (not_le.mpr h1sub)
/-- SES equality for `polyReg`:
`polyReg S.X₃ + 1 < polyReg S.X₁ → polyReg S.X₂ = polyReg S.X₁`. -/
theorem polyReg_X₂_eq_X₁_of_X₃_add_one_lt (hS : S.ShortExact)
    (h : polyReg S.X₃ + 1 < polyReg S.X₁) : polyReg S.X₂ = polyReg S.X₁ := by
  refine le_antisymm ((polyReg_X₂_le hS).trans (max_le le_rfl ?_))
    ((le_max_iff.mp (polyReg_X₁_le hS)).resolve_right (not_le.mpr h))
  cases h₃ : polyReg S.X₃ with
  | bot => exact bot_le
  | coe c =>
      rw [h₃] at h
      exact (WithBot.coe_le_coe.mpr (by omega : c ≤ c + 1)).trans (by simpa using h.le)
/-- Strict-inequality equality for `polyReg`:
`polyReg S.X₂ < polyReg S.X₃ → polyReg S.X₁ = polyReg S.X₃ + 1`. -/
theorem polyReg_X₁_eq_X₃_add_one_of_X₂_lt (hS : S.ShortExact)
    (h : polyReg S.X₂ < polyReg S.X₃) : polyReg S.X₁ = polyReg S.X₃ + 1 := by
  refine polyReg_X₁_eq_X₃_add_one_of_lt hS ?_
  have h3 := (le_max_iff.mp (polyReg_X₃_le hS)).resolve_right (not_le.mpr h)
  cases h₁ : polyReg S.X₁ <;> cases h₂ : polyReg S.X₂ <;> cases h₃ : polyReg S.X₃
  all_goals simp only [h₁, h₂, h₃] at h h3 ⊢
  all_goals try exact (not_lt_bot h).elim
  all_goals try exact (not_lt_bot (h.trans_le h3)).elim
  · exact WithBot.bot_lt_coe _
  · rw [WithBot.coe_lt_coe] at h ⊢; rw [← WithBot.coe_add, WithBot.coe_le_coe] at h3; omega
end ShortExactLaws

section RegularAndIdeals
/-- Graded Betti numbers of the regular polynomial ring `MvPolynomial V k`. -/
theorem polyBetti_regular (i : ℕ) (j : ℤ) :
    polyBetti (GradedModuleCat.regular (𝒜 := mvPolynomialGrade V k)) i j =
      if i = 0 ∧ j = 0 then 1 else 0 := by
  have : Projective (GradedModuleCat.regular (𝒜 := mvPolynomialGrade V k)) :=
    GradedModuleCat.projective_of_module_projective _
  cases i with
  | zero =>
      simp only [true_and]
      let R := GradedModuleCat.regular (𝒜 := mvPolynomialGrade V k)
      let K := mvPolynomialResidueObj V k
      let e0 := Ext.linearEquiv₀ (R := k) (X := R)
        (Y := ((GradedModuleCat.shift (mvPolynomialGrade V k)) ^ j).functor.obj K)
      let e1 := GradedModuleCat.homShiftPowEquiv (mvPolynomialGrade V k) R K j
      let e3 := (GradedModuleCat.shiftFunctorZeroIso (mvPolynomialGrade V k)).app R
      let e2 : (R ⟶ K.shiftObj j) ≃ₗ[k] (K.shiftObj j).grading.piece 0 :=
        { toFun := fun f ↦ GradedModuleCat.regularShiftHomEquiv (K.shiftObj j) 0 (e3.hom ≫ f)
          invFun := fun m ↦
            e3.inv ≫ (GradedModuleCat.regularShiftHomEquiv (K.shiftObj j) 0).symm m
          left_inv := fun _ ↦ by simp
          right_inv := fun _ ↦ by simp
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun _ _ ↦ by simp }
      rw [polyBetti_def, e0.finrank_eq, e1.finrank_eq, e2.finrank_eq]
      by_cases hj : j = 0
      · subst hj; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
        have htop : (K.shiftObj 0).grading.piece 0 = ⊤ := eq_top_iff.mpr fun _ _ ↦ by
          rw [GradedModuleCat.mem_shiftObj_piece_iff, sub_zero,
            GradedModuleCat.piece_eq_top_of_concentrated
              (fun _ hq ↦ mvPolynomialResidueObj_piece_eq_bot V k hq)]
          exact Submodule.mem_top
        rw [htop, finrank_top, finrank_mvPolynomialResidueObj]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hj h).elim]
        have hbot : (K.shiftObj j).grading.piece 0 = ⊥ :=
          (Submodule.eq_bot_iff _).mpr fun x hx ↦
            (Submodule.eq_bot_iff _).mp
              (mvPolynomialResidueObj_piece_eq_bot V k (neg_ne_zero.mpr hj)) x
              (by simpa [GradedModuleCat.mem_shiftObj_piece_iff] using hx)
        rw [hbot, finrank_bot]
  | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, false_and, ↓reduceIte]
      have : Subsingleton (GradedExt.{u} (GradedModuleCat.shift (mvPolynomialGrade V k))
          (GradedModuleCat.regular (𝒜 := mvPolynomialGrade V k))
          (mvPolynomialResidueObj V k) (m + 1) j) := Ext.subsingleton_of_projective _ _ m
      exact Module.finrank_zero_of_subsingleton
variable [Finite V]
/-- `polyPd` of the regular module `MvPolynomial V k` is `0`. -/
@[simp]
theorem polyPd_regular : polyPd (GradedModuleCat.regular (𝒜 := mvPolynomialGrade V k)) = 0 :=
  le_antisymm ((polyPd_le_iff _ 0).mpr fun i hi j ↦ by simp [polyBetti_regular, Nat.ne_of_gt hi])
    (le_polyPd_of_polyBetti_ne_zero (i := 0) (j := 0) (by simp [polyBetti_regular]))
/-- `polyReg` of the regular module `MvPolynomial V k` is `0`. -/
@[simp]
theorem polyReg_regular : polyReg (GradedModuleCat.regular (𝒜 := mvPolynomialGrade V k)) = 0 :=
  le_antisymm ((polyReg_le_iff _ 0).mpr fun i j hij ↦ by
      rw [polyBetti_regular]; split_ifs with h
      · obtain ⟨rfl, rfl⟩ := h; omega
      · rfl)
    (le_polyReg_of_polyBetti_ne_zero (i := 0) (j := 0) (by simp [polyBetti_regular]))
/-- The canonical short complex `0 → I → R → R / I → 0` for a homogeneous ideal `I`. -/
noncomputable abbrev idealShortComplex (I : Ideal (MvPolynomial V k))
    (hI : I.IsHomogeneous (mvPolynomialGrade V k)) :
    ShortComplex (GradedModuleCat.{u} (mvPolynomialGrade V k)) :=
  ShortComplex.mk
    (GradedModuleCat.ofHom (M := ofIdealObj V k I hI)
      (N := GradedModuleCat.regular (𝒜 := mvPolynomialGrade V k)) I.subtype <|
      LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by
        rw [add_zero, InternalGrading.ofDecomposition_piece]
        exact (GradedModuleCat.mem_ofIdeal_piece_iff hI).mp hx)
    (GradedModuleCat.ofHom (M := GradedModuleCat.regular (𝒜 := mvPolynomialGrade V k))
      (N := quotientIdealObj V k I hI) I.mkQ <|
      LinearMap.isHomogeneous_def.mpr fun _ x hx ↦ by
        rw [add_zero]; rw [InternalGrading.ofDecomposition_piece] at hx
        exact (mem_quotientIdealGrading_piece_iff V k hI).mpr ⟨x, hx, rfl⟩)
    (GradedModuleCat.hom_ext <| LinearMap.ext fun (x : I) ↦
      (Submodule.Quotient.mk_eq_zero I).mpr x.property)
omit [Finite V] in
/-- The canonical short complex `0 → I → R → R / I → 0` is short exact. -/
theorem idealShortComplex_shortExact (I : Ideal (MvPolynomial V k))
    (hI : I.IsHomogeneous (mvPolynomialGrade V k)) : (idealShortComplex I hI).ShortExact where
  exact := GradedModuleCat.exact_iff.mpr fun (x : MvPolynomial V k) ↦ by
    change Submodule.Quotient.mk x = (0 : MvPolynomial V k ⧸ I) ↔ x ∈ Set.range I.subtype
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.property⟩
  mono_f := (GradedModuleCat.mono_iff_injective _).mpr Subtype.val_injective
  epi_g := (GradedModuleCat.epi_iff_surjective _).mpr I.mkQ_surjective
omit [Finite V] in
private theorem le_idealOfVars_of_isHomogeneous_ne_top {I : Ideal (MvPolynomial V k)}
    (hI : I.IsHomogeneous (mvPolynomialGrade V k)) (hItop : I ≠ ⊤) : I ≤ idealOfVars V k := by
  classical
  intro f hf
  change f ∈ MvPolynomial.idealOfVars V k
  rw [← MvPolynomial.ker_constantCoeff, RingHom.mem_ker]
  let f0 : MvPolynomial V k := DirectSum.decompose (mvPolynomialGrade V k) f 0
  have hcc : MvPolynomial.constantCoeff f0 = MvPolynomial.constantCoeff f := by
    have hsum := DirectSum.sum_support_decompose (mvPolynomialGrade V k) f
    conv_rhs => rw [← hsum, map_sum]
    rw [Finset.sum_eq_single 0]
    · intro p _ hp0
      have hq0 : Ideal.Quotient.mk (idealOfVars V k)
          (DirectSum.decompose (mvPolynomialGrade V k) f p : MvPolynomial V k) = 0 :=
        (Submodule.eq_bot_iff _).mp (mvPolynomialResidueObj_piece_eq_bot V k hp0) _
          ((mem_quotientIdealGrading_piece_iff V k (isHomogeneous_idealOfVars V k)).mpr
            ⟨_, (DirectSum.decompose (mvPolynomialGrade V k) f p).property, rfl⟩)
      exact RingHom.mem_ker.mp ((MvPolynomial.ker_constantCoeff (σ := V) (R := k)).symm ▸
        Ideal.Quotient.eq_zero_iff_mem.mp hq0)
    · intro h0
      have hz : DirectSum.decompose (mvPolynomialGrade V k) f 0 = 0 :=
        DFinsupp.notMem_support_iff.mp h0
      exact show MvPolynomial.constantCoeff f0 = 0 by simp [f0, hz]
  have hC : f0 = MvPolynomial.C (MvPolynomial.constantCoeff f) :=
    (congrArg Subtype.val ((mvPolynomialGradeZeroRingEquiv V k).left_inv
      ⟨f0, (DirectSum.decompose (mvPolynomialGrade V k) f 0).property⟩)).symm.trans (by
      change MvPolynomial.C (MvPolynomial.constantCoeff f0) = _; rw [hcc])
  exact by_contra fun hne ↦ hItop (Ideal.eq_top_of_isUnit_mem I (hC ▸ hI 0 hf)
    (IsUnit.map MvPolynomial.C (isUnit_iff_ne_zero.mpr hne)))
private theorem one_le_polyReg_ofIdealObj {I : Ideal (MvPolynomial V k)}
    (hI : I.IsHomogeneous (mvPolynomialGrade V k)) (hIbot : I ≠ ⊥) (hItop : I ≠ ⊤) :
    (1 : WithBot ℤ) ≤ polyReg (ofIdealObj V k I hI) := by
  have hle := le_idealOfVars_of_isHomogeneous_ne_top hI hItop
  have hnt : Nontrivial (ofIdealObj V k I hI) := nontrivial_iff.mpr <| by
    obtain ⟨f, hfI, hf0⟩ : ∃ f ∈ I, f ≠ 0 := by_contra fun h ↦ by
      push Not at h; exact hIbot ((Submodule.eq_bot_iff _).mpr h)
    exact ⟨⟨f, hfI⟩, 0, fun heq ↦ hf0 (congrArg Subtype.val heq)⟩
  have hpiece : ∀ p ≤ (0 : ℤ), (ofIdealObj V k I hI).grading.piece p = ⊥ := fun p hp ↦
    (Submodule.eq_bot_iff _).mpr fun x hx ↦ Subtype.ext <| by
      have hxm := (GradedModuleCat.mem_ofIdeal_piece_iff hI).mp hx
      rcases lt_or_eq_of_le hp with hneg | rfl
      · exact (Submodule.mem_bot k).mp (mvPolynomialGrade_of_neg V k hneg ▸ hxm)
      · have hcc : MvPolynomial.constantCoeff x.val = 0 :=
          RingHom.mem_ker.mp ((MvPolynomial.ker_constantCoeff (σ := V) (R :=
              k)).symm ▸ hle x.property)
        exact (congrArg Subtype.val ((mvPolynomialGradeZeroRingEquiv V k).left_inv
          ⟨x.val, hxm⟩)).symm.trans (by
            change MvPolynomial.C (MvPolynomial.constantCoeff x.val) = 0; rw [hcc, map_zero])
  have h0j : ∀ j ≤ (0 : ℤ), polyBetti (ofIdealObj V k I hI) 0 j = 0 := fun j hj ↦ by
    classical
    rw [polyBetti_eq_zero_iff]
    have : Subsingleton (ofIdealObj V k I hI ⟶ (mvPolynomialResidueObj V k).shiftObj j) :=
      subsingleton_of_forall_eq 0 fun f ↦ GradedModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
        rw [GradedModuleCat.hom_zero, LinearMap.zero_apply, ← DirectSum.sum_support_decompose
          (ofIdealObj V k I hI).grading.piece x, map_sum]
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        by_cases hpj : p = j
        · subst hpj
          rw [(Submodule.eq_bot_iff _).mp (hpiece p hj) _
            (DirectSum.decompose (ofIdealObj V k I hI).grading.piece x p).property, map_zero]
        · exact (Submodule.eq_bot_iff _).mp (mvPolynomialResidueObj_piece_eq_bot V k
            (sub_ne_zero.mpr hpj)) _ ((GradedModuleCat.mem_shiftObj_piece_iff _ _ _ _).mp
            (GradedModuleCat.map_mem f (DirectSum.decompose _ x p).property))
    exact ((Ext.linearEquiv₀ (R := k)).trans
      (GradedModuleCat.homShiftPowEquiv _ _ _ j)).toEquiv.subsingleton
  obtain ⟨j, hjne⟩ : ∃ j, polyBetti (ofIdealObj V k I hI) 0 j ≠ 0 := by
    by_contra hall; push Not at hall
    exact not_subsingleton _ (subsingleton_of_forall_polyBetti_zero_eq_zero _ hall)
  have hjpos : (1 : ℤ) ≤ j := by by_contra; exact hjne (h0j j (by omega))
  exact (WithBot.coe_le_coe.mpr hjpos).trans (by simpa using le_polyReg_of_polyBetti_ne_zero hjne)
/-- Regularity shift between a nonzero proper homogeneous ideal `I` and its quotient:
`polyReg (R / I) + 1 = polyReg I`. -/
theorem polyReg_quotientIdealObj_add_one {I : Ideal (MvPolynomial V k)}
    (hI : I.IsHomogeneous (mvPolynomialGrade V k)) (hIbot : I ≠ ⊥) (hItop : I ≠ ⊤) :
    polyReg (quotientIdealObj V k I hI) + 1 = polyReg (ofIdealObj V k I hI) :=
  (polyReg_X₁_eq_X₃_add_one_of_lt (idealShortComplex_shortExact I hI) (by
    rw [polyReg_regular]
    exact (WithBot.coe_lt_coe.mpr zero_lt_one).trans_le
      (one_le_polyReg_ofIdealObj hI hIbot hItop))).symm
/-- Projective dimension shift between a nonzero proper homogeneous ideal `I` and its quotient:
`polyPd I + 1 = polyPd (R / I)`. -/
theorem polyPd_ofIdealObj_add_one {I : Ideal (MvPolynomial V k)}
    (hI : I.IsHomogeneous (mvPolynomialGrade V k)) (hIbot : I ≠ ⊥) (hItop : I ≠ ⊤) :
    polyPd (ofIdealObj V k I hI) + 1 = polyPd (quotientIdealObj V k I hI) := by
  refine (polyPd_X₃_eq_X₁_add_one_of_X₂_lt (idealShortComplex_shortExact I hI) ?_).symm
  rw [polyPd_regular]
  have : Nontrivial (quotientIdealObj V k I hI) := Ideal.Quotient.nontrivial_iff.mpr hItop
  cases hq : polyPd (quotientIdealObj V k I hI) with
  | bot => exact absurd ((polyPd_eq_bot_iff _).mp hq) (not_subsingleton _)
  | coe d =>
      cases d with
      | succ m => exact WithBot.coe_lt_coe.mpr (Nat.succ_pos m)
      | zero =>
          exfalso
          let Q := GradedModuleCat.toModuleCat.obj (quotientIdealObj V k I hI)
          let Robj := ModuleCat.of (MvPolynomial V k) (MvPolynomial V k)
          let π : Robj ⟶ Q := ModuleCat.ofHom (X := Robj) (Y := Q) I.mkQ
          have : Projective Q := (projective_iff_hasProjectiveDimensionLE_zero _).mpr
            ((projectiveDimension_le_iff _ 0).mp
              (by rw [← polyPd_eq_projectiveDimension, hq]; rfl))
          have : Epi π := (ModuleCat.epi_iff_surjective π).mpr I.mkQ_surjective
          let s : Q ⟶ Robj := Projective.factorThru (𝟙 Q) π
          let u1 : Q := (1 : MvPolynomial V k ⧸ I)
          obtain ⟨f, hfI, hf0⟩ : ∃ f ∈ I, f ≠ 0 := by_contra fun h ↦ by
            push Not at h; exact hIbot ((Submodule.eq_bot_iff _).mpr h)
          have hs1 : s.hom u1 ≠ 0 := fun h0 ↦ by
            have h1 := LinearMap.congr_fun
              (congrArg ModuleCat.Hom.hom (Projective.factorThru_comp (𝟙 Q) π)) u1
            change π.hom (s.hom u1) = u1 at h1; rw [h0, map_zero] at h1
            exact (one_ne_zero : (1 : MvPolynomial V k ⧸ I) ≠ 0) h1.symm
          have hfs : f * s.hom u1 = 0 := by
            have hsmul : s.hom (f • u1) = f * s.hom u1 := LinearMap.map_smul s.hom f u1
            have hfz : f • u1 = 0 := by
              change Ideal.Quotient.mk I f * 1 = 0
              rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]; exact hfI
            rw [hfz, map_zero] at hsmul; exact hsmul.symm
          exact mul_ne_zero hf0 hs1 hfs
/-- Multiplication by nonzero homogeneous `u ∈ mvPolynomialGrade V k d` gives an isomorphism
`(ofIdealObj V k I hI).shiftObj d ≅ ofIdealObj V k (Ideal.span {u} * I) huI`. -/
noncomputable def mulSingletonIsoOfIdeal {d : ℤ} {u : MvPolynomial V k}
    (hu : u ∈ mvPolynomialGrade V k d) (hu0 : u ≠ 0) {I : Ideal (MvPolynomial V k)}
    (hI : I.IsHomogeneous (mvPolynomialGrade V k))
    (huI : (Ideal.span {u} * I).IsHomogeneous (mvPolynomialGrade V k)) :
    (ofIdealObj V k I hI).shiftObj d ≅ ofIdealObj V k (Ideal.span {u} * I) huI := by
  let f : (ofIdealObj V k I hI).shiftObj d ⟶ ofIdealObj V k (Ideal.span {u} * I) huI :=
    GradedModuleCat.ofHom
      { toFun := fun x ↦ ⟨u * x.val, Ideal.mul_mem_mul (Ideal.mem_span_singleton_self u) x.property⟩
        map_add' := fun x y ↦ Subtype.ext (mul_add u x.val y.val)
        map_smul' := fun r x ↦ Subtype.ext (by simp [mul_left_comm]) }
      (LinearMap.isHomogeneous_def.mpr fun p x hx ↦ by
        rw [add_zero, GradedModuleCat.mem_ofIdeal_piece_iff]
        rw [GradedModuleCat.mem_shiftObj_piece_iff, GradedModuleCat.mem_ofIdeal_piece_iff] at hx
        simpa [add_sub_cancel] using SetLike.mul_mem_graded hu hx)
  have : IsIso f := (GradedModuleCat.isIso_iff_bijective f).mpr
    ⟨fun _ _ hxy ↦ Subtype.ext (mul_left_cancel₀ hu0 (congrArg Subtype.val hxy)),
      fun ⟨_, hy⟩ ↦ let ⟨x, hxI, hux⟩ := Ideal.mem_span_singleton_mul.mp hy
        ⟨⟨x, hxI⟩, Subtype.ext hux⟩⟩
  exact asIso f
/-- Regularity scaling by a nonzero homogeneous factor `u` of degree `d`:
`polyReg (uI) = polyReg I + d`. -/
theorem polyReg_ofIdealObj_mul_singleton {d : ℤ} {u : MvPolynomial V k}
    (hu : u ∈ mvPolynomialGrade V k d) (hu0 : u ≠ 0) {I : Ideal (MvPolynomial V k)}
    (hI : I.IsHomogeneous (mvPolynomialGrade V k))
    (huI : (Ideal.span {u} * I).IsHomogeneous (mvPolynomialGrade V k)) :
    polyReg (ofIdealObj V k (Ideal.span {u} * I) huI) =
      polyReg (ofIdealObj V k I hI) + (d : WithBot ℤ) := by
  have : Module.Finite (MvPolynomial V k) ((ofIdealObj V k I hI).shiftObj d) :=
    inferInstanceAs (Module.Finite (MvPolynomial V k) (ofIdealObj V k I hI))
  rw [← polyReg_of_iso (mulSingletonIsoOfIdeal hu hu0 hI huI), polyReg_shiftObj]
/-- Projective dimension invariance under multiplication by a nonzero homogeneous element `u`:
`polyPd (uI) = polyPd I`. -/
theorem polyPd_ofIdealObj_mul_singleton {d : ℤ} {u : MvPolynomial V k}
    (hu : u ∈ mvPolynomialGrade V k d) (hu0 : u ≠ 0) {I : Ideal (MvPolynomial V k)}
    (hI : I.IsHomogeneous (mvPolynomialGrade V k))
    (huI : (Ideal.span {u} * I).IsHomogeneous (mvPolynomialGrade V k)) :
    polyPd (ofIdealObj V k (Ideal.span {u} * I) huI) = polyPd (ofIdealObj V k I hI) := by
  have : Module.Finite (MvPolynomial V k) ((ofIdealObj V k I hI).shiftObj d) :=
    inferInstanceAs (Module.Finite (MvPolynomial V k) (ofIdealObj V k I hI))
  rw [← polyPd_of_iso (mulSingletonIsoOfIdeal hu hu0 hI huI), polyPd_shiftObj]
private noncomputable def spanSingletonIsoRegularShift {d : ℤ} {f : MvPolynomial V k}
    (hf : f ∈ mvPolynomialGrade V k d) (hf0 : f ≠ 0)
    (hI : (Ideal.span {f} : Ideal (MvPolynomial V k)).IsHomogeneous (mvPolynomialGrade V k)) :
    (GradedModuleCat.regular (𝒜 := mvPolynomialGrade V k)).shiftObj d ≅
      ofIdealObj V k (Ideal.span {f}) hI := by
  let g : (GradedModuleCat.regular (𝒜 := mvPolynomialGrade V k)).shiftObj d ⟶
      ofIdealObj V k (Ideal.span {f}) hI :=
    GradedModuleCat.ofHom
      { toFun := fun a ↦ ⟨a * f, Ideal.mem_span_singleton'.mpr ⟨a, rfl⟩⟩
        map_add' := fun a b ↦ Subtype.ext (add_mul a b f)
        map_smul' := fun r a ↦ Subtype.ext (mul_assoc r a f) }
      (LinearMap.isHomogeneous_def.mpr fun p a ha ↦ by
        rw [add_zero, GradedModuleCat.mem_ofIdeal_piece_iff]
        rw [GradedModuleCat.mem_shiftObj_piece_iff, InternalGrading.ofDecomposition_piece] at ha
        simpa [sub_add_cancel] using SetLike.mul_mem_graded ha hf)
  have : IsIso g := (GradedModuleCat.isIso_iff_bijective g).mpr
    ⟨fun _ _ hab ↦ mul_right_cancel₀ hf0 (congrArg Subtype.val hab),
      fun ⟨_, hy⟩ ↦ let ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hy; ⟨a, Subtype.ext ha⟩⟩
  exact asIso g
/-- A nonzero principal homogeneous ideal `(f)` has `polyPd = 0`. -/
theorem polyPd_ofIdealObj_span_singleton {d : ℤ} {f : MvPolynomial V k}
    (hf : f ∈ mvPolynomialGrade V k d) (hf0 : f ≠ 0)
    (hI : (Ideal.span {f} : Ideal (MvPolynomial V k)).IsHomogeneous (mvPolynomialGrade V k)) :
    polyPd (ofIdealObj V k (Ideal.span {f}) hI) = 0 := by
  have : Module.Finite (MvPolynomial V k)
      ((GradedModuleCat.regular (𝒜 := mvPolynomialGrade V k)).shiftObj d) :=
    inferInstanceAs (Module.Finite (MvPolynomial V k) (MvPolynomial V k))
  rw [← polyPd_of_iso (spanSingletonIsoRegularShift hf hf0 hI), polyPd_shiftObj, polyPd_regular]
/-- A nonzero principal homogeneous ideal `(f)` of degree `d` has `polyReg = d`. -/
theorem polyReg_ofIdealObj_span_singleton {d : ℤ} {f : MvPolynomial V k}
    (hf : f ∈ mvPolynomialGrade V k d) (hf0 : f ≠ 0)
    (hI : (Ideal.span {f} : Ideal (MvPolynomial V k)).IsHomogeneous (mvPolynomialGrade V k)) :
    polyReg (ofIdealObj V k (Ideal.span {f}) hI) = (d : WithBot ℤ) := by
  have : Module.Finite (MvPolynomial V k)
      ((GradedModuleCat.regular (𝒜 := mvPolynomialGrade V k)).shiftObj d) :=
    inferInstanceAs (Module.Finite (MvPolynomial V k) (MvPolynomial V k))
  rw [← polyReg_of_iso (spanSingletonIsoRegularShift hf hf0 hI), polyReg_shiftObj,
    polyReg_regular, zero_add]
/-- The canonical colon short complex
`0 → (R / (I : u))(-d) → R / I → R / (I + (u)) → 0`. -/
noncomputable abbrev colonShortComplex {d : ℤ} {u : MvPolynomial V k}
    (hu : u ∈ mvPolynomialGrade V k d) {I : Ideal (MvPolynomial V k)}
    (hI : I.IsHomogeneous (mvPolynomialGrade V k)) :
    ShortComplex (GradedModuleCat.{u} (mvPolynomialGrade V k)) :=
  ShortComplex.mk
    (GradedModuleCat.ofHom
      (M := (quotientIdealObj V k (I.colon {u}) (hI.colon_singleton ⟨d, hu⟩)).shiftObj d)
      (N := quotientIdealObj V k I hI)
      (Submodule.liftQ (I.colon {u}) (I.mkQ.comp (LinearMap.mulLeft (MvPolynomial V k) u))
        fun x hx ↦ by
          rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulLeft_apply, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero, mul_comm]
          exact Submodule.mem_colon_singleton.mp hx)
      (LinearMap.isHomogeneous_def.mpr fun p y hy ↦ by
        rw [add_zero]; rw [GradedModuleCat.mem_shiftObj_piece_iff,
          mem_quotientIdealGrading_piece_iff] at hy
        obtain ⟨a, ha, rfl⟩ := hy
        exact (mem_quotientIdealGrading_piece_iff V k hI).mpr
          ⟨u * a, by simpa [add_sub_cancel] using SetLike.mul_mem_graded hu ha, rfl⟩))
    (GradedModuleCat.ofHom (M := quotientIdealObj V k I hI)
      (N := quotientIdealObj V k (I ⊔ Ideal.span {u})
        (hI.sup (Ideal.homogeneous_span _ _ (by rintro _ rfl; exact ⟨d, hu⟩))))
      (Submodule.factor (le_sup_left : I ≤ I ⊔ Ideal.span {u}))
      (LinearMap.isHomogeneous_def.mpr fun p y hy ↦ by
        rw [add_zero]
        obtain ⟨a, ha, rfl⟩ := (mem_quotientIdealGrading_piece_iff V k hI).mp hy
        exact (mem_quotientIdealGrading_piece_iff V k
          (hI.sup (Ideal.homogeneous_span _ _ (by rintro _ rfl; exact ⟨d, hu⟩)))).mpr
          ⟨a, ha, rfl⟩))
    (GradedModuleCat.hom_ext <| LinearMap.ext fun y ↦ by
      induction y using Submodule.Quotient.induction_on with | H a =>
        change Submodule.Quotient.mk (u * a) = (0 : MvPolynomial V k ⧸ (I ⊔ Ideal.span {u}))
        rw [Submodule.Quotient.mk_eq_zero]
        exact Ideal.mem_sup_right (Ideal.mul_mem_right a _ (Ideal.mem_span_singleton_self u)))
omit [Finite V] in
/-- The colon short complex `0 → (R / (I : u))(-d) → R / I → R / (I + (u)) → 0` is exact. -/
theorem colonShortComplex_shortExact {d : ℤ} {u : MvPolynomial V k}
    (hu : u ∈ mvPolynomialGrade V k d) {I : Ideal (MvPolynomial V k)}
    (hI : I.IsHomogeneous (mvPolynomialGrade V k)) : (colonShortComplex hu hI).ShortExact where
  exact := GradedModuleCat.exact_iff.mpr fun y ↦ by
    induction y using Submodule.Quotient.induction_on with | H a =>
      change Submodule.Quotient.mk a = (0 : MvPolynomial V k ⧸ (I ⊔ Ideal.span {u})) ↔
        ∃ z : MvPolynomial V k ⧸ I.colon {u}, _ = Submodule.Quotient.mk a
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_sup]
      refine ⟨fun ⟨b, hbI, c, hcu, hba⟩ ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
      · obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hcu; subst hba
        refine ⟨Submodule.Quotient.mk r, ?_⟩
        change Submodule.Quotient.mk (u * r) =
          (Submodule.Quotient.mk (b + r * u) : MvPolynomial V k ⧸ I)
        rw [mul_comm u r, Submodule.Quotient.eq]; simpa [sub_eq_add_neg] using I.neg_mem hbI
      · induction z using Submodule.Quotient.induction_on with | H r =>
          change Submodule.Quotient.mk (u * r) =
            (Submodule.Quotient.mk a : MvPolynomial V k ⧸ I) at hz
          rw [Submodule.Quotient.eq] at hz
          exact ⟨a - u * r, by simpa using I.neg_mem hz, u * r,
            Ideal.mul_mem_right r _ (Ideal.mem_span_singleton_self u), by ring⟩
  mono_f := (GradedModuleCat.mono_iff_injective _).mpr fun x y hxy ↦ by
    induction x using Submodule.Quotient.induction_on with | H a =>
    induction y using Submodule.Quotient.induction_on with | H b =>
      change Submodule.Quotient.mk (u * a) =
        (Submodule.Quotient.mk (u * b) : MvPolynomial V k ⧸ I) at hxy
      rw [Submodule.Quotient.eq, ← mul_sub, mul_comm] at hxy
      exact (Submodule.Quotient.eq _).mpr (Submodule.mem_colon_singleton.mpr hxy)
  epi_g := (GradedModuleCat.epi_iff_surjective _).mpr fun y ↦ by
    induction y using Submodule.Quotient.induction_on with
    | H a => exact ⟨Submodule.Quotient.mk a, rfl⟩
/-- Colon SES projective dimension bound. -/
theorem polyPd_quotientIdealObj_le_colon_sup {d : ℤ} {u : MvPolynomial V k}
    (hu : u ∈ mvPolynomialGrade V k d) {I : Ideal (MvPolynomial V k)}
    (hI : I.IsHomogeneous (mvPolynomialGrade V k)) :
    polyPd (quotientIdealObj V k I hI) ≤
      max (polyPd (quotientIdealObj V k (I.colon {u}) (hI.colon_singleton ⟨d, hu⟩)))
        (polyPd (quotientIdealObj V k (I ⊔ Ideal.span {u})
          (hI.sup (Ideal.homogeneous_span _ _ (by rintro _ rfl; exact ⟨d, hu⟩))))) := by
  have : Module.Finite (MvPolynomial V k)
      ((quotientIdealObj V k (I.colon {u}) (hI.colon_singleton ⟨d, hu⟩)).shiftObj d) :=
    inferInstanceAs (Module.Finite (MvPolynomial V k) (MvPolynomial V k ⧸ I.colon {u}))
  simpa only [polyPd_shiftObj] using polyPd_X₂_le (colonShortComplex_shortExact hu hI)
/-- Colon SES regularity bound. -/
theorem polyReg_quotientIdealObj_le_colon_sup {d : ℤ} {u : MvPolynomial V k}
    (hu : u ∈ mvPolynomialGrade V k d) {I : Ideal (MvPolynomial V k)}
    (hI : I.IsHomogeneous (mvPolynomialGrade V k)) :
    polyReg (quotientIdealObj V k I hI) ≤
      max (polyReg (quotientIdealObj V k (I.colon {u})
            (hI.colon_singleton ⟨d, hu⟩)) + (d : WithBot ℤ))
        (polyReg (quotientIdealObj V k (I ⊔ Ideal.span {u})
          (hI.sup (Ideal.homogeneous_span _ _ (by rintro _ rfl; exact ⟨d, hu⟩))))) := by
  have : Module.Finite (MvPolynomial V k)
      ((quotientIdealObj V k (I.colon {u}) (hI.colon_singleton ⟨d, hu⟩)).shiftObj d) :=
    inferInstanceAs (Module.Finite (MvPolynomial V k) (MvPolynomial V k ⧸ I.colon {u}))
  simpa only [polyReg_shiftObj] using polyReg_X₂_le (colonShortComplex_shortExact hu hI)
end RegularAndIdeals

/-! ### 5. Concrete witness on `MvPolynomial (Fin 1) ℚ` -/

section ConcreteWitness
/-- Homogeneity of the principal ideal `(X 0)` in `MvPolynomial (Fin 1) ℚ`. -/
theorem isHomogeneous_span_X0 :
    (Ideal.span {(MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ)}).IsHomogeneous
      (mvPolynomialGrade (Fin 1) ℚ) :=
  Ideal.homogeneous_span _ _ (by rintro _ rfl; exact ⟨1, X_mem_mvPolynomialGrade_one _ _ 0⟩)
/-- Concrete non-vacuity witness on `MvPolynomial (Fin 1) ℚ` with `I = Ideal.span {X 0}`. -/
theorem witness_finOne_rat_span_X0 :
    polyPd (ofIdealObj (Fin 1) ℚ (Ideal.span {MvPolynomial.X 0}) isHomogeneous_span_X0) = 0 ∧
      polyReg (ofIdealObj (Fin 1) ℚ (Ideal.span {MvPolynomial.X 0}) isHomogeneous_span_X0) = 1 ∧
      polyPd (quotientIdealObj (Fin 1) ℚ (Ideal.span {MvPolynomial.X 0})
        isHomogeneous_span_X0) = 1 ∧
      polyReg (quotientIdealObj (Fin 1) ℚ (Ideal.span {MvPolynomial.X 0})
        isHomogeneous_span_X0) = 0 ∧
      Ideal.depth (idealOfVars (Fin 1) ℚ) (GradedModuleCat.toModuleCat.obj
        (quotientIdealObj (Fin 1) ℚ (Ideal.span {MvPolynomial.X 0})
          isHomogeneous_span_X0)) = 0 := by
  let I : Ideal (MvPolynomial (Fin 1) ℚ) := Ideal.span {MvPolynomial.X 0}
  have hX0 : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ≠ 0 := MvPolynomial.X_ne_zero 0
  have hIbot : I ≠ ⊥ := fun h ↦
    hX0 ((Submodule.eq_bot_iff _).mp h _ (Ideal.mem_span_singleton_self _))
  have hItop : I ≠ ⊤ := fun h ↦ by
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp
      (h ▸ Submodule.mem_top : (1 : MvPolynomial (Fin 1) ℚ) ∈ I)
    exact (one_ne_zero : (1 : ℚ) ≠ 0)
      (by simpa using (congrArg MvPolynomial.constantCoeff ha).symm)
  have hpdI := polyPd_ofIdealObj_span_singleton
    (X_mem_mvPolynomialGrade_one (Fin 1) ℚ 0) hX0 isHomogeneous_span_X0
  have hregI := polyReg_ofIdealObj_span_singleton
    (X_mem_mvPolynomialGrade_one (Fin 1) ℚ 0) hX0 isHomogeneous_span_X0
  have hpdQ : polyPd (quotientIdealObj (Fin 1) ℚ I isHomogeneous_span_X0) = 1 := by
    rw [← polyPd_ofIdealObj_add_one isHomogeneous_span_X0 hIbot hItop, hpdI]; rfl
  have hregQ : polyReg (quotientIdealObj (Fin 1) ℚ I isHomogeneous_span_X0) = 0 := by
    have h := polyReg_quotientIdealObj_add_one isHomogeneous_span_X0 hIbot hItop; rw [hregI] at h
    cases hq : polyReg (quotientIdealObj (Fin 1) ℚ I isHomogeneous_span_X0) with
    | bot => rw [hq] at h; exact absurd h WithBot.bot_ne_coe
    | coe a =>
        rw [hq] at h; have ha : a + 1 = 1 := WithBot.coe_eq_coe.mp h
        exact WithBot.coe_eq_coe.mpr (by omega)
  have hdepth : Ideal.depth (idealOfVars (Fin 1) ℚ) (GradedModuleCat.toModuleCat.obj
      (quotientIdealObj (Fin 1) ℚ I isHomogeneous_span_X0)) = 0 := by
    have : Nontrivial (quotientIdealObj (Fin 1) ℚ I isHomogeneous_span_X0) :=
      Ideal.Quotient.nontrivial_iff.mpr hItop
    have hab := polyPd_add_depth_eq_card (quotientIdealObj (Fin 1) ℚ I isHomogeneous_span_X0)
    rw [hpdQ, Fintype.card_fin] at hab
    have hab' : (1 : ℕ∞) + Ideal.depth (idealOfVars (Fin 1) ℚ)
        (GradedModuleCat.toModuleCat.obj (quotientIdealObj (Fin 1) ℚ I isHomogeneous_span_X0)) =
        1 := WithBot.coe_eq_coe.mp hab
    cases hd : Ideal.depth (idealOfVars (Fin 1) ℚ) (GradedModuleCat.toModuleCat.obj
        (quotientIdealObj (Fin 1) ℚ I isHomogeneous_span_X0)) with
    | top => rw [hd, add_top] at hab'; exact absurd hab' (ENat.top_ne_natCast 1)
    | coe n =>
        rw [hd] at hab'; have hn : 1 + n = 1 := ENat.natCast_inj.mp hab'
        exact congrArg Nat.cast (by omega)
  exact ⟨hpdI, hregI, hpdQ, hregQ, hdepth⟩
end ConcreteWitness
end BettiBasic
end TauCeti
