module

public import PaperLib.Algebra.Lie.OuterDerivation.Characteristic
public import PaperLib.Algebra.LieSuperalgebra.Basic
public import Mathlib.Algebra.Lie.Killing
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.CartanExists
import Mathlib.Algebra.Lie.Derivation.Killing
import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.Algebra.Module.Submodule.Union

/-!
# Commuting Maps and Biderivations of Simple Lie Algebras

This module establishes completeness of finite-dimensional Killing and semisimple Lie algebras,
introduces commuting and skew-commuting linear maps on a Lie algebra, proves that every
skew-commuting linear map on a finite-dimensional Killing Lie algebra over an algebraically closed
field of characteristic zero vanishes, proves that every commuting linear map on a
finite-dimensional simple Lie algebra over an algebraically closed field of characteristic zero
is a scalar multiple of the identity, and deduces Tang's theorem characterizing Lie biderivations
of finite-dimensional simple Lie algebras over an algebraically closed field of characteristic
zero as inner biderivations.

All results are proved under standard Lean axioms.

## Main declarations

- `LieAlgebra.IsComplete.of_isKilling`: every finite-dimensional Killing Lie algebra over a field
  is complete.
- `LieAlgebra.IsComplete.of_isSemisimple`: every finite-dimensional semisimple Lie algebra over a
  field of characteristic zero is complete.
- `LieAlgebra.IsCommuting`: linear maps `f` satisfying `⁅x, f x⁆ = 0` for all `x`.
- `LieAlgebra.IsSkewCommuting`: linear maps `f` satisfying `⁅f x, y⁆ = -⁅x, f y⁆` for all `x, y`.
- `LieAlgebra.IsKilling.eq_zero_of_isSkewCommuting`: every skew-commuting linear map on a
  finite-dimensional Killing Lie algebra over an algebraically closed field of characteristic zero
  is zero.
- `LieAlgebra.IsSimple.exists_smul_id_of_isCommuting`: every commuting linear map on a
  finite-dimensional simple Lie algebra over an algebraically closed field of characteristic zero
  is a scalar multiple of the identity.
- `LieAlgebra.IsSimple.isBiderivation_iff_exists_innerBiderivation`: every Lie biderivation of a
  finite-dimensional simple Lie algebra over an algebraically closed field of characteristic zero
  is an inner biderivation.

## References

* Alfonso Di Bartolo, Gianmarco La Rosa, *Biderivations of complete Lie algebras*,
  arXiv:2307.15750 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace LieAlgebra

/-! ### Completeness of Killing and semisimple Lie algebras -/

section Completeness

/-- Every finite-dimensional Killing Lie algebra over a field is complete: its center is trivial
and every derivation is inner. -/
theorem IsComplete.of_isKilling {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] [LieAlgebra.IsKilling K L] : LieAlgebra.IsComplete K L :=
  (isComplete_iff K L).mpr ⟨LieAlgebra.center_eq_bot K L, LieDerivation.IsKilling.exists_eq_ad⟩

/-- Every finite-dimensional semisimple Lie algebra over a field of characteristic zero is
complete. -/
theorem IsComplete.of_isSemisimple {K L : Type*} [Field K] [CharZero K] [LieRing L]
    [LieAlgebra K L] [Module.Finite K L] [LieAlgebra.IsSemisimple K L] :
    LieAlgebra.IsComplete K L :=
  IsComplete.of_isKilling

end Completeness

/-! ### Commuting and skew-commuting linear maps -/

section CommutingMaps

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- A linear endomorphism `f` of a Lie algebra `L` is commuting if `⁅x, f x⁆ = 0` for every
`x : L`. -/
def IsCommuting (f : L →ₗ[R] L) : Prop :=
  ∀ x : L, ⁅x, f x⁆ = 0

/-- Definitional unfolding of `IsCommuting`. -/
theorem isCommuting_def (f : L →ₗ[R] L) : IsCommuting f = (∀ x : L, ⁅x, f x⁆ = 0) := (rfl)

/-- Characterization of commuting linear maps. -/
@[simp, grind =]
theorem isCommuting_iff {f : L →ₗ[R] L} : IsCommuting f ↔ ∀ x : L, ⁅x, f x⁆ = 0 := Iff.rfl

/-- Polarizing `⁅x + y, f (x + y)⁆ = 0` shows that a commuting linear map satisfies
`⁅f x, y⁆ = ⁅x, f y⁆` over any commutative ring. -/
theorem IsCommuting.lie_apply_eq {f : L →ₗ[R] L} (hf : IsCommuting f) (x y : L) :
    ⁅f x, y⁆ = ⁅x, f y⁆ := by
  have hxy : ⁅x + y, f (x + y)⁆ = 0 := hf (x + y)
  rw [map_add, add_lie, lie_add, lie_add, hf x, hf y, zero_add, add_zero] at hxy
  rw [← lie_skew y (f x), ← sub_eq_add_neg, sub_eq_zero] at hxy
  exact hxy.symm

/-- When `2` is invertible in the base ring, `f` is commuting if and only if
`⁅f x, y⁆ = ⁅x, f y⁆` for all `x, y`. -/
theorem isCommuting_iff_lie_apply_eq [Invertible (2 : R)] {f : L →ₗ[R] L} :
    IsCommuting f ↔ ∀ x y : L, ⁅f x, y⁆ = ⁅x, f y⁆ := by
  refine ⟨fun hf ↦ hf.lie_apply_eq, fun h x ↦ ?_⟩
  have hx : ⁅f x, x⁆ = ⁅x, f x⁆ := h x x
  rw [← lie_skew (f x) x] at hx
  have h2 : (2 : R) • ⁅x, f x⁆ = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_neg_eq.mpr hx
  calc
    ⁅x, f x⁆ = ⅟(2 : R) • ((2 : R) • ⁅x, f x⁆) := by rw [smul_smul, invOf_mul_self, one_smul]
    _ = 0 := by rw [h2, smul_zero]

/-- A linear endomorphism `f` of a Lie algebra `L` is skew-commuting if `⁅f x, y⁆ = -⁅x, f y⁆`
for all `x, y : L`. -/
def IsSkewCommuting (f : L →ₗ[R] L) : Prop :=
  ∀ x y : L, ⁅f x, y⁆ = -⁅x, f y⁆

/-- Definitional unfolding of `IsSkewCommuting`. -/
theorem isSkewCommuting_def (f : L →ₗ[R] L) :
    IsSkewCommuting f = (∀ x y : L, ⁅f x, y⁆ = -⁅x, f y⁆) := (rfl)

/-- Characterization of skew-commuting linear maps. -/
@[simp, grind =]
theorem isSkewCommuting_iff {f : L →ₗ[R] L} :
    IsSkewCommuting f ↔ ∀ x y : L, ⁅f x, y⁆ = -⁅x, f y⁆ := Iff.rfl

end CommutingMaps

/-! ### Weight-space projections for Cartan decompositions -/

section WeightProj

open LieModule
open scoped DirectSum

variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [Module.Finite K L] [LieAlgebra.IsKilling K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]

omit [IsKilling K L] in
private theorem nontrivial_cartan_of_nontrivial [Nontrivial L] : Nontrivial H := by
  by_contra hH
  rw [not_nontrivial_iff_subsingleton] at hH
  have h0 : (rootSpace H (0 : H → K) : Submodule K L) = ⊥ := by
    rw [LieAlgebra.rootSpace_zero_eq K L H]
    refine eq_bot_iff.mpr fun x hx ↦ ?_
    have hx' : (⟨x, hx⟩ : H) = 0 := Subsingleton.elim _ _
    exact congrArg Subtype.val hx'
  have hemp : IsEmpty (Weight K H L) := by
    refine ⟨fun χ ↦ Weight.genWeightSpace_ne_bot L χ ?_⟩
    have hχ0 : (χ : H → K) = 0 := by
      ext h
      have hh : h = 0 := Subsingleton.elim h 0
      simp [hh]
    change rootSpace H (χ : H → K) = ⊥
    rw [hχ0, ← LieSubmodule.toSubmodule_inj]
    exact h0
  have htop : (⨆ χ : Weight K H L, genWeightSpace L χ) = ⊤ :=
    LieModule.iSup_genWeightSpace_eq_top' K H L
  rw [iSup_of_empty] at htop
  exact bot_ne_top htop

omit [CharZero K] [IsKilling K L] in
private theorem isInternal_rootSpace :
    let := Classical.decEq (Weight K H L)
    DirectSum.IsInternal (fun χ : Weight K H L ↦ (rootSpace H χ).toSubmodule) := by
  classical
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨?_, ?_⟩
  · have hind := LieModule.iSupIndep_genWeightSpace' K H L
    rw [iSupIndep_def] at hind ⊢
    intro χ
    have hχ := hind χ
    rw [disjoint_iff] at hχ ⊢
    simpa [← LieSubmodule.toSubmodule_inj] using congrArg LieSubmodule.toSubmodule hχ
  · have htop := LieModule.iSup_genWeightSpace_eq_top' K H L
    simpa using congrArg LieSubmodule.toSubmodule htop

private noncomputable def weightEquiv :
    let := Classical.decEq (Weight K H L)
    (⨁ χ : Weight K H L, (rootSpace H χ).toSubmodule) ≃ₗ[K] L :=
  let := Classical.decEq (Weight K H L)
  LinearEquiv.ofBijective
    (DirectSum.coeLinearMap (fun χ : Weight K H L ↦ (rootSpace H χ).toSubmodule))
    (isInternal_rootSpace H)

private noncomputable def weightProj (χ : Weight K H L) : L →ₗ[K] L :=
  let := Classical.decEq (Weight K H L)
  ((rootSpace H χ).toSubmodule).subtype.comp
    ((DirectSum.component K (Weight K H L)
      (fun μ : Weight K H L ↦ (rootSpace H μ).toSubmodule) χ).comp
      (weightEquiv H).symm.toLinearMap)

omit [CharZero K] [IsKilling K L] in
private theorem weightProj_mem (χ : Weight K H L) (x : L) :
    weightProj H χ x ∈ rootSpace H χ :=
  let := Classical.decEq (Weight K H L)
  ((DirectSum.component K (Weight K H L)
    (fun μ : Weight K H L ↦ (rootSpace H μ).toSubmodule) χ) ((weightEquiv H).symm x)).property

omit [CharZero K] [IsKilling K L] in
private theorem sum_weightProj (x : L) :
    ∑ χ : Weight K H L, weightProj H χ x = x := by
  classical
  have h : (weightEquiv H) ((weightEquiv H).symm x) = x := (weightEquiv H).apply_symm_apply x
  have hcoe : (weightEquiv H) ((weightEquiv H).symm x) =
      DirectSum.coeLinearMap (fun χ : Weight K H L ↦ (rootSpace H χ).toSubmodule)
        ((weightEquiv H).symm x) := rfl
  rw [hcoe, DirectSum.coeLinearMap_eq_dfinsuppSum,
    DFinsupp.sum_eq_sum_fintype _ (fun _ ↦ rfl)] at h
  exact h

omit [CharZero K] [IsKilling K L] in
private theorem weightProj_self_of_mem {χ : Weight K H L} {x : L}
    (hx : x ∈ rootSpace H χ) : weightProj H χ x = x := by
  classical
  have hsymm : (weightEquiv H).symm x =
      DirectSum.lof K (Weight K H L)
        (fun ν : Weight K H L ↦ (rootSpace H ν).toSubmodule) χ ⟨x, hx⟩ := by
    apply (weightEquiv H).injective
    rw [(weightEquiv H).apply_symm_apply]
    change x = DirectSum.coeLinearMap (fun ν : Weight K H L ↦ (rootSpace H ν).toSubmodule) _
    simp
  simp only [weightProj, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hsymm,
    Submodule.coe_subtype, DirectSum.component.of, ↓reduceDIte]

omit [CharZero K] [IsKilling K L] in
private theorem weightProj_eq_zero_of_mem_of_ne {χ μ : Weight K H L} {x : L}
    (hx : x ∈ rootSpace H χ) (h : μ ≠ χ) : weightProj H μ x = 0 := by
  classical
  have hsymm : (weightEquiv H).symm x =
      DirectSum.lof K (Weight K H L)
        (fun ν : Weight K H L ↦ (rootSpace H ν).toSubmodule) χ ⟨x, hx⟩ := by
    apply (weightEquiv H).injective
    rw [(weightEquiv H).apply_symm_apply]
    change x = DirectSum.coeLinearMap (fun ν : Weight K H L ↦ (rootSpace H ν).toSubmodule) _
    simp
  simp only [weightProj, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hsymm,
    Submodule.coe_subtype, DirectSum.component.of, Ne.symm h, ↓reduceDIte, ZeroMemClass.coe_zero]

omit [CharZero K] [IsKilling K L] in
private theorem weightProj_eq_zero_of_mem_fun_of_ne {α : H → K} {μ : Weight K H L} {x : L}
    (hx : x ∈ rootSpace H α) (h : (μ : H → K) ≠ α) : weightProj H μ x = 0 := by
  by_cases hbot : rootSpace H α = ⊥
  · rw [hbot, LieSubmodule.mem_bot] at hx
    simp [hx]
  · let χ : Weight K H L := ⟨α, hbot⟩
    have hne : μ ≠ χ := fun heq ↦ h (congrArg (fun w : Weight K H L ↦ (w : H → K)) heq)
    exact weightProj_eq_zero_of_mem_of_ne H (χ := χ) hx hne

private theorem weightProj_lie_cartan (χ : Weight K H L) (h : H) (x : L) :
    weightProj H χ ⁅(h : L), x⁆ = χ h • weightProj H χ x := by
  conv_lhs => rw [← sum_weightProj H x]
  rw [lie_sum, map_sum, Finset.sum_eq_single χ]
  · have hmem : weightProj H χ x ∈ rootSpace H χ := weightProj_mem H χ x
    have hlie : ⁅(h : L), weightProj H χ x⁆ = χ h • weightProj H χ x :=
      LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace hmem h
    rw [hlie, map_smul, weightProj_self_of_mem H hmem]
  · intro μ _ hμ
    have hmem : weightProj H μ x ∈ rootSpace H μ := weightProj_mem H μ x
    have hlie : ⁅(h : L), weightProj H μ x⁆ = μ h • weightProj H μ x :=
      LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace hmem h
    rw [hlie, map_smul, weightProj_eq_zero_of_mem_of_ne H hmem hμ.symm, smul_zero]
  · intro hnot
    exact absurd (Finset.mem_univ χ) hnot

private theorem weightProj_lie_cartan_right (χ : Weight K H L) (h : H) (x : L) :
    weightProj H χ ⁅x, (h : L)⁆ = -(χ h • weightProj H χ x) := by
  rw [← lie_skew, map_neg, weightProj_lie_cartan]

omit [CharZero K] [IsKilling K L] in
private theorem weightProj_mem_cartan_of_isZero {χ : Weight K H L} (hχ : χ.IsZero) (x : L) :
    weightProj H χ x ∈ H := by
  have hm := weightProj_mem H χ x
  change weightProj H χ x ∈ rootSpace H (χ : H → K) at hm
  rw [hχ.eq, LieAlgebra.rootSpace_zero_eq K L H] at hm
  exact hm

omit [CharZero K] [IsKilling K L] in
private theorem weightProj_zero_mem_cartan [Nontrivial H] (x : L) :
    weightProj H 0 x ∈ H :=
  weightProj_mem_cartan_of_isZero H Weight.isZero_zero x

omit [CharZero K] [IsAlgClosed K] [IsKilling K L] in
private theorem mem_rootSpace_zero_of_mem_cartan [Nontrivial H] {x : L} (hx : x ∈ H) :
    x ∈ rootSpace H (0 : Weight K H L) := by
  have h0 : ((0 : Weight K H L) : H → K) = 0 := Weight.IsZero.eq Weight.isZero_zero
  change x ∈ rootSpace H ((0 : Weight K H L) : H → K)
  rw [h0, LieAlgebra.rootSpace_zero_eq K L H]
  exact hx

omit [CharZero K] [IsKilling K L] in
private theorem mem_cartan_of_weightProj_eq_zero [Nontrivial H] {x : L}
    (hx : ∀ α : Weight K H L, α.IsNonZero → weightProj H α x = 0) : x ∈ H := by
  have hsum : x = weightProj H 0 x := by
    conv_lhs => rw [← sum_weightProj H x]
    rw [Finset.sum_eq_single (0 : Weight K H L)]
    · intro α _ hα
      exact hx α (Weight.isNonZero_iff_ne_zero.mpr hα)
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  rw [hsum]
  exact weightProj_zero_mem_cartan H x

omit [CharZero K] [IsKilling K L] in
private theorem eq_weightProj_zero_add_of_proj_eq_zero [Nontrivial H] {α : Weight K H L}
    (hα : α.IsNonZero) {x y : L} (hy : weightProj H α x = y)
    (hother : ∀ μ : Weight K H L, μ.IsNonZero → μ ≠ α → weightProj H μ x = 0) :
    x = weightProj H 0 x + y := by
  classical
  conv_lhs => rw [← sum_weightProj H x]
  have hα0 : α ≠ 0 := Weight.isNonZero_iff_ne_zero.mp hα
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Weight K H L)),
    Finset.sum_eq_single α]
  · rw [hy]
  · intro μ hμ hμα
    have hμ0 : μ ≠ 0 := (Finset.mem_erase.mp hμ).1
    exact hother μ (Weight.isNonZero_iff_ne_zero.mpr hμ0) hμα
  · intro hnot
    exact absurd (Finset.mem_erase.mpr ⟨hα0, Finset.mem_univ α⟩) hnot

omit [CharZero K] in
private theorem weightProj_zero_lie_of_mem_rootSpace [Nontrivial H]
    {α : Weight K H L} {x e : L} (he : e ∈ rootSpace H α) :
    weightProj H 0 ⁅x, e⁆ = ⁅weightProj H (-α) x, e⁆ := by
  conv_lhs => rw [← sum_weightProj H x]
  rw [sum_lie, map_sum, Finset.sum_eq_single (-α)]
  · have hmem : ⁅weightProj H (-α) x, e⁆ ∈ rootSpace H (0 : Weight K H L) := by
      have h1 := LieAlgebra.lie_mem_genWeightSpace_of_mem_genWeightSpace
        (weightProj_mem H (-α) x) he
      have hadd : ((-α : Weight K H L) : H → K) + (α : H → K) =
          ((0 : Weight K H L) : H → K) := by
        rw [Weight.coe_neg, Weight.IsZero.eq Weight.isZero_zero, neg_add_cancel]
      simpa [hadd] using h1
    exact weightProj_self_of_mem H hmem
  · intro μ _ hμ
    have hmem := LieAlgebra.lie_mem_genWeightSpace_of_mem_genWeightSpace
      (weightProj_mem H μ x) he
    have hne : ((0 : Weight K H L) : H → K) ≠ (μ : H → K) + (α : H → K) := by
      intro heq
      rw [Weight.IsZero.eq Weight.isZero_zero] at heq
      have hμ' : (μ : H → K) = (-α : Weight K H L) := by
        rw [Weight.coe_neg]
        exact eq_neg_of_add_eq_zero_left heq.symm
      exact hμ (Weight.ext_iff'.mp hμ')
    exact weightProj_eq_zero_of_mem_fun_of_ne H hmem hne
  · intro hnot
    exact absurd (Finset.mem_univ (-α)) hnot

private theorem weight_neg_ne_self {α : Weight K H L} (hα : α.IsNonZero) : -α ≠ α := by
  intro heq
  have hfun : (-(α : H → K)) = (α : H → K) := by
    simpa [Weight.coe_neg] using congrArg (fun w : Weight K H L ↦ (w : H → K)) heq
  have hzero : (α : H → K) = 0 := by
    ext h
    have h1 : -(α h) = α h := congrFun hfun h
    have h2 : (2 : K) * α h = 0 := by
      rw [two_mul]
      exact add_eq_zero_iff_neg_eq.mpr h1
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  exact hα ((Weight.coe_eq_zero_iff α).mp hzero)

private theorem exists_scalar_of_mem_rootSpace {α : Weight K H L} (hα : α.IsNonZero)
    {e y : L} (he : e ∈ rootSpace H α) (he0 : e ≠ 0) (hy : y ∈ rootSpace H α) :
    ∃ c : K, y = c • e := by
  have hspan : (rootSpace H α).toSubmodule = Submodule.span K ({e} : Set L) :=
    LieAlgebra.IsKilling.toSubmodule_rootSpace_eq_span α hα e he0 he
  have hy' : y ∈ Submodule.span K ({e} : Set L) := hspan ▸ hy
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hy'
  exact ⟨c, hc.symm⟩

private theorem cartan_eq_zero_of_forall_weight_eq_zero {h : H}
    (hh : ∀ α : Weight K H L, α.IsNonZero → α h = 0) : h = 0 := by
  have hmem : h ∈ ⨅ α : Weight K H L, α.ker := by
    rw [Submodule.mem_iInf]
    intro α
    rw [LinearMap.mem_ker]
    change α h = 0
    by_cases hα : α.IsZero
    · exact congrFun hα.eq h
    · exact hh α hα
  rw [LieAlgebra.IsKilling.iInf_ker_weight_eq_bot] at hmem
  exact (Submodule.mem_bot K).mp hmem

end WeightProj

/-! ### Skew-commuting maps on Killing Lie algebras -/

section SkewCommutingKilling

open LieModule

section SkewSteps

variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [Module.Finite K L] [LieAlgebra.IsKilling K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [Nontrivial H]

omit [Nontrivial H] in
private theorem skew_weightProj_cartan {f : L →ₗ[K] L} (hf : IsSkewCommuting f)
    {α : Weight K H L} (hα : α.IsNonZero) :
    ∃ v ∈ rootSpace H α, ∀ h : H, weightProj H α (f h) = α h • v := by
  have hcor_ne : α (IsKilling.coroot α) ≠ 0 := by
    rw [IsKilling.root_apply_coroot hα]
    exact two_ne_zero
  let h₀ : H := IsKilling.coroot α
  let v : L := (α h₀)⁻¹ • weightProj H α (f h₀)
  refine ⟨v, Submodule.smul_mem _ _ (weightProj_mem H α (f h₀)), fun h ↦ ?_⟩
  have hbr : ⁅f h, (h₀ : L)⁆ = -⁅(h : L), f h₀⁆ := hf h h₀
  have hproj := congrArg (weightProj H α) hbr
  rw [weightProj_lie_cartan_right, map_neg, weightProj_lie_cartan, neg_inj] at hproj
  calc
    weightProj H α (f h) = (α h₀)⁻¹ • (α h₀ • weightProj H α (f h)) := by
      rw [smul_smul, inv_mul_cancel₀ hcor_ne, one_smul]
    _ = (α h₀)⁻¹ • (α h • weightProj H α (f h₀)) := by rw [hproj]
    _ = α h • v := by simp [v, smul_smul, mul_comm]

private theorem skew_maps_cartan_to_cartan {f : L →ₗ[K] L} (hf : IsSkewCommuting f) (h : H) :
    f h ∈ H := by
  refine mem_cartan_of_weightProj_eq_zero H fun α hα ↦ ?_
  obtain ⟨v, hv_mem, hv⟩ := skew_weightProj_cartan H hf hα
  obtain ⟨h_α, e_α, f_α, ht, he_α, hf_α⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero hα
  let β : Weight K H L := -α
  have hβ_coe : (β : H → K) = -(α : H → K) := Weight.coe_neg
  have hf_α' : f_α ∈ rootSpace H (β : H → K) := by
    rwa [hβ_coe]
  obtain ⟨c, rfl⟩ := exists_scalar_of_mem_rootSpace H hα he_α ht.e_ne_zero hv_mem
  let h₀ : H := IsKilling.coroot α
  have hα0 : α h₀ ≠ 0 := by
    rw [IsKilling.root_apply_coroot hα]
    exact two_ne_zero
  have hbr : ⁅f h₀, f_α⁆ = -⁅(h₀ : L), f f_α⁆ := hf h₀ f_α
  have hproj := congrArg (weightProj H 0) hbr
  rw [map_neg, weightProj_lie_cartan] at hproj
  have h0zero : (0 : Weight K H L) h₀ = 0 := congrFun (Weight.IsZero.eq Weight.isZero_zero) h₀
  rw [h0zero, zero_smul, neg_zero] at hproj
  have hnegβ : -β = α := neg_neg α
  rw [weightProj_zero_lie_of_mem_rootSpace H (α := β) hf_α', hnegβ, hv h₀,
    smul_lie, smul_lie, smul_smul, ht.lie_e_f] at hproj
  have hc : c = 0 := by
    have hmul : α h₀ * c = 0 := (smul_eq_zero.mp hproj).resolve_right ht.h_ne_zero
    exact (mul_eq_zero.mp hmul).resolve_left hα0
  rw [hv h, hc, zero_smul, smul_zero]

private def restrictCartan {f : L →ₗ[K] L} (hfH : ∀ h : H, f h ∈ H) : H →ₗ[K] H where
  toFun h := ⟨f h, hfH h⟩
  map_add' h₁ h₂ := Subtype.ext (map_add f (h₁ : L) (h₂ : L))
  map_smul' r h := Subtype.ext (map_smul f r (h : L))

private theorem skew_root_decomp {f : L →ₗ[K] L} (hf : IsSkewCommuting f)
    {α : Weight K H L} (hα : α.IsNonZero) {e : L} (he : e ∈ rootSpace H α) (he0 : e ≠ 0) :
    ∃ d : K, f e = weightProj H 0 (f e) + d • e ∧
      (∀ h : H, α (restrictCartan H (skew_maps_cartan_to_cartan H hf) h) = -(d * α h)) := by
  let fH := restrictCartan H (skew_maps_cartan_to_cartan H hf)
  obtain ⟨d, hd⟩ := exists_scalar_of_mem_rootSpace H hα he he0 (weightProj_mem H α (f e))
  have hother : ∀ μ : Weight K H L, μ.IsNonZero → μ ≠ α → weightProj H μ (f e) = 0 := by
    intro μ hμ hμα
    let hμ0 : H := IsKilling.coroot μ
    have hμ_ne : μ hμ0 ≠ 0 := by
      rw [IsKilling.root_apply_coroot hμ]
      exact two_ne_zero
    have hbr : ⁅(fH hμ0 : L), e⁆ = -⁅(hμ0 : L), f e⁆ := hf hμ0 e
    have hlhs : ⁅(fH hμ0 : L), e⁆ = α (fH hμ0) • e :=
      IsKilling.lie_eq_smul_of_mem_rootSpace he (fH hμ0)
    have hproj := congrArg (weightProj H μ) hbr
    rw [hlhs, map_smul, weightProj_eq_zero_of_mem_of_ne H he hμα, smul_zero,
      map_neg, weightProj_lie_cartan] at hproj
    have h0' : μ hμ0 • weightProj H μ (f e) = 0 := neg_eq_zero.mp hproj.symm
    exact (smul_eq_zero.mp h0').resolve_left hμ_ne
  refine ⟨d, eq_weightProj_zero_add_of_proj_eq_zero H hα hd hother, fun h ↦ ?_⟩
  have hbr : ⁅(fH h : L), e⁆ = -⁅(h : L), f e⁆ := hf h e
  have hlhs : ⁅(fH h : L), e⁆ = α (fH h) • e :=
    IsKilling.lie_eq_smul_of_mem_rootSpace he (fH h)
  have hproj := congrArg (weightProj H α) hbr
  rw [hlhs, map_smul, weightProj_self_of_mem H he, map_neg, weightProj_lie_cartan,
    hd, smul_smul, ← neg_smul, mul_comm (α h) d] at hproj
  exact smul_left_injective K he0 hproj

private theorem skew_root_vanish_and_cartan_ker {f : L →ₗ[K] L} (hf : IsSkewCommuting f)
    {α : Weight K H L} (hα : α.IsNonZero) :
    (∀ h : H, α (restrictCartan H (skew_maps_cartan_to_cartan H hf) h) = 0) ∧
      (∀ e ∈ rootSpace H α, f e ∈ H) := by
  let fH := restrictCartan H (skew_maps_cartan_to_cartan H hf)
  obtain ⟨h_α, e_α, f_α, ht, he_α, hf_α⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero hα
  let β : Weight K H L := -α
  have hβ_coe : (β : H → K) = -(α : H → K) := Weight.coe_neg
  have hf_α' : f_α ∈ rootSpace H (β : H → K) := by
    rwa [hβ_coe]
  obtain ⟨d, hfe, hαf⟩ := skew_root_decomp H hf hα he_α ht.e_ne_zero
  obtain ⟨d', hff', hαf'⟩ := skew_root_decomp H hf (α := β) hα.neg hf_α' ht.f_ne_zero
  have hdd' : d' = d := by
    let h₀ : H := IsKilling.coroot α
    have hα0 : α h₀ ≠ 0 := by
      rw [IsKilling.root_apply_coroot hα]
      exact two_ne_zero
    have h1 : β (fH h₀) = -(d' * β h₀) := hαf' h₀
    have h2 : β (fH h₀) = -(α (fH h₀)) := congrFun hβ_coe (fH h₀)
    have h3 : β h₀ = -(α h₀) := congrFun hβ_coe h₀
    rw [h2, h3, hαf h₀] at h1
    have h4 : d' * α h₀ = d * α h₀ := by
      simpa [mul_neg, neg_neg] using h1.symm
    exact mul_right_cancel₀ hα0 h4
  have hff : f f_α = weightProj H 0 (f f_α) + d • f_α := hdd' ▸ hff'
  have hu0 : weightProj H 0 (f e_α) ∈ H := weightProj_zero_mem_cartan H (f e_α)
  have hw0 : weightProj H 0 (f f_α) ∈ H := weightProj_zero_mem_cartan H (f f_α)
  have hh_mem : h_α ∈ rootSpace H (0 : Weight K H L) := by
    have h1 := LieAlgebra.lie_mem_genWeightSpace_of_mem_genWeightSpace he_α hf_α'
    have hadd : (α : H → K) + (β : H → K) = ((0 : Weight K H L) : H → K) := by
      rw [hβ_coe, Weight.IsZero.eq Weight.isZero_zero, add_neg_cancel]
    rw [ht.lie_e_f] at h1
    simpa [hadd] using h1
  have hbr : ⁅f e_α, f_α⁆ = -⁅e_α, f f_α⁆ := hf e_α f_α
  have hproj := congrArg (weightProj H 0) hbr
  have hlhs : weightProj H 0 ⁅f e_α, f_α⁆ = d • h_α := by
    rw [hfe, add_lie, map_add, smul_lie, map_smul, ht.lie_e_f]
    have h1 : ⁅weightProj H 0 (f e_α), f_α⁆ =
        β ⟨weightProj H 0 (f e_α), hu0⟩ • f_α :=
      IsKilling.lie_eq_smul_of_mem_rootSpace hf_α' ⟨weightProj H 0 (f e_α), hu0⟩
    have h0ne : (0 : Weight K H L) ≠ β := (Weight.isNonZero_iff_ne_zero.mp hα.neg).symm
    rw [h1, map_smul, weightProj_eq_zero_of_mem_of_ne H (χ := β) hf_α' h0ne,
      smul_zero, zero_add, weightProj_self_of_mem H hh_mem]
  have hrhs : weightProj H 0 (-⁅e_α, f f_α⁆) = -(d • h_α) := by
    rw [hff, lie_add, neg_add, map_add, map_neg, map_neg, lie_smul, map_smul, ht.lie_e_f]
    have h1 : ⁅e_α, weightProj H 0 (f f_α)⁆ =
        -(α ⟨weightProj H 0 (f f_α), hw0⟩ • e_α) := by
      rw [← lie_skew]
      exact congrArg Neg.neg
        (IsKilling.lie_eq_smul_of_mem_rootSpace he_α ⟨weightProj H 0 (f f_α), hw0⟩)
    have h0ne : (0 : Weight K H L) ≠ α := (Weight.isNonZero_iff_ne_zero.mp hα).symm
    rw [h1, map_neg, map_smul, weightProj_eq_zero_of_mem_of_ne H he_α h0ne,
      smul_zero, neg_zero, neg_zero, zero_add, weightProj_self_of_mem H hh_mem]
  rw [hlhs, hrhs] at hproj
  have hd0 : d = 0 := by
    have h2d : (2 : K) * d = 0 := by
      have hsum : (2 * d) • h_α = 0 := by
        rw [two_mul, add_smul]
        exact add_eq_zero_iff_eq_neg.mpr hproj
      exact (smul_eq_zero.mp hsum).resolve_right ht.h_ne_zero
    exact (mul_eq_zero.mp h2d).resolve_left two_ne_zero
  refine ⟨fun h ↦ by simp [hαf h, hd0], fun e he ↦ ?_⟩
  obtain ⟨c, rfl⟩ := exists_scalar_of_mem_rootSpace H hα he_α ht.e_ne_zero he
  rw [map_smul, hfe, hd0, zero_smul, add_zero]
  exact H.smul_mem c hu0

private theorem skew_root_eq_zero {f : L →ₗ[K] L} (hf : IsSkewCommuting f)
    {α : Weight K H L} (hα : α.IsNonZero) {e : L} (he : e ∈ rootSpace H α) : f e = 0 := by
  have hfeH : f e ∈ H := (skew_root_vanish_and_cartan_ker H hf hα).2 e he
  let u₀ : H := ⟨f e, hfeH⟩
  have hbeta : ∀ β : Weight K H L, β.IsNonZero → β ≠ α → β u₀ = 0 := by
    intro β hβ hβα
    obtain ⟨e_β, he_β, he_β0⟩ := β.exists_ne_zero
    have hfe_βH : f e_β ∈ H := (skew_root_vanish_and_cartan_ker H hf hβ).2 e_β he_β
    let u_β : H := ⟨f e_β, hfe_βH⟩
    have hbr : ⁅(u₀ : L), e_β⁆ = ⁅(u_β : L), e⁆ := by
      calc
        ⁅(u₀ : L), e_β⁆ = ⁅f e, e_β⁆ := rfl
        _ = -⁅e, f e_β⁆ := hf e e_β
        _ = ⁅f e_β, e⁆ := lie_skew (f e_β) e
        _ = ⁅(u_β : L), e⁆ := rfl
    have hlhs : ⁅(u₀ : L), e_β⁆ = β u₀ • e_β := IsKilling.lie_eq_smul_of_mem_rootSpace he_β u₀
    have hrhs : ⁅(u_β : L), e⁆ = α u_β • e := IsKilling.lie_eq_smul_of_mem_rootSpace he u_β
    rw [hlhs, hrhs] at hbr
    have hproj := congrArg (weightProj H β) hbr
    rw [map_smul, weightProj_self_of_mem H he_β, map_smul,
      weightProj_eq_zero_of_mem_of_ne H he hβα, smul_zero] at hproj
    exact (smul_eq_zero.mp hproj).resolve_right he_β0
  have hu0 : u₀ = 0 := cartan_eq_zero_of_forall_weight_eq_zero H fun β hβ ↦ by
    by_cases hβα : β = α
    · subst hβα
      have hneg := hbeta (-β) hβ.neg (weight_neg_ne_self H hβ)
      have hneg' : -(β u₀) = 0 := by
        simpa [Weight.coe_neg] using hneg
      exact neg_eq_zero.mp hneg'
    · exact hbeta β hβ hβα
  exact congrArg Subtype.val hu0

end SkewSteps

private theorem skew_eq_zero_of_cartan {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing L] [LieAlgebra K L] [Module.Finite K L] [LieAlgebra.IsKilling K L]
    (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [Nontrivial H]
    {f : L →ₗ[K] L} (hf : IsSkewCommuting f) : f = 0 := by
  have hfH_zero : ∀ h : H, f h = 0 := fun h ↦
    congrArg Subtype.val (cartan_eq_zero_of_forall_weight_eq_zero H fun α hα ↦
      (skew_root_vanish_and_cartan_ker H hf hα).1 h)
  ext x
  rw [LinearMap.zero_apply, ← sum_weightProj H x, map_sum]
  refine Finset.sum_eq_zero fun χ _ ↦ ?_
  by_cases hχ : χ.IsZero
  · exact hfH_zero ⟨weightProj H χ x, weightProj_mem_cartan_of_isZero H hχ x⟩
  · exact skew_root_eq_zero H hf hχ (weightProj_mem H χ x)

/-- Every skew-commuting linear map on a finite-dimensional Killing Lie algebra over an
algebraically closed field of characteristic zero is identically zero. -/
theorem IsKilling.eq_zero_of_isSkewCommuting {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing L] [LieAlgebra K L] [Module.Finite K L] [LieAlgebra.IsKilling K L]
    {f : L →ₗ[K] L} (hf : IsSkewCommuting f) : f = 0 := by
  by_cases hsub : Subsingleton L
  · exact Subsingleton.elim f 0
  have : Nontrivial L := not_subsingleton_iff_nontrivial.mp hsub
  obtain ⟨x₀, hx₀⟩ := LieAlgebra.exists_isCartanSubalgebra_engel (K := K) (L := L)
  have : (LieSubalgebra.engel K x₀).IsCartanSubalgebra := hx₀
  have : Nontrivial (LieSubalgebra.engel K x₀) :=
    nontrivial_cartan_of_nontrivial (LieSubalgebra.engel K x₀)
  exact skew_eq_zero_of_cartan (LieSubalgebra.engel K x₀) hf

end SkewCommutingKilling

/-! ### Commuting maps on simple Lie algebras -/

section CommutingSimple

open LieModule

section CommutingSteps

variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [Module.Finite K L] [LieAlgebra.IsKilling K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]

omit [IsKilling K L] in
private theorem exists_regular_cartan :
    ∃ h : H, ∀ α : Weight K H L, α.IsNonZero → α h ≠ 0 := by
  let p : {α : Weight K H L // α.IsNonZero} → Submodule K H := fun α ↦ α.val.ker
  have hp : ∀ α : {α : Weight K H L // α.IsNonZero}, p α ≠ ⊤ := by
    intro ⟨α, hα⟩ htop
    have hzero : (α : H → K) = 0 := by
      ext h
      have hm : h ∈ α.ker := by
        rw [show α.ker = ⊤ from htop]
        exact Submodule.mem_top
      exact LinearMap.mem_ker.mp hm
    exact hα ((Weight.coe_eq_zero_iff α).mp hzero)
  obtain ⟨h, hh⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
  refine ⟨h, fun α hα h0 ↦ hh ⟨α, hα⟩ ?_⟩
  exact LinearMap.mem_ker.mpr h0

private theorem comm_maps_cartan_to_cartan [Nontrivial H] {f : L →ₗ[K] L} (hf : IsCommuting f) :
    ∀ h : H, f h ∈ H := by
  obtain ⟨h_reg, hreg⟩ := exists_regular_cartan H
  have hfh_reg : f h_reg ∈ H := by
    refine mem_cartan_of_weightProj_eq_zero H fun α hα ↦ ?_
    have h0 : ⁅(h_reg : L), f h_reg⁆ = 0 := hf h_reg
    have hproj := congrArg (weightProj H α) h0
    rw [weightProj_lie_cartan, map_zero] at hproj
    exact (smul_eq_zero.mp hproj).resolve_left (hreg α hα)
  intro h
  refine mem_cartan_of_weightProj_eq_zero H fun α hα ↦ ?_
  have h0 : ⁅(h_reg : L), f h⁆ = 0 := by
    rw [← hf.lie_apply_eq h_reg h]
    have hH : ⁅(⟨f h_reg, hfh_reg⟩ : H), h⁆ = 0 := trivial_lie_zero H H _ _
    exact congrArg Subtype.val hH
  have hproj := congrArg (weightProj H α) h0
  rw [weightProj_lie_cartan, map_zero] at hproj
  exact (smul_eq_zero.mp hproj).resolve_left (hreg α hα)

private theorem comm_root_decomp [Nontrivial H] {f : L →ₗ[K] L} (hf : IsCommuting f)
    {α : Weight K H L} (hα : α.IsNonZero) :
    ∃ c : K, (∀ e ∈ rootSpace H α, f e = weightProj H 0 (f e) + c • e) ∧
      (∀ h : H, α (restrictCartan H (comm_maps_cartan_to_cartan H hf) h) = c * α h) := by
  let fH := restrictCartan H (comm_maps_cartan_to_cartan H hf)
  obtain ⟨e₀, he₀, he₀0⟩ := α.exists_ne_zero
  obtain ⟨c, hc⟩ := exists_scalar_of_mem_rootSpace H hα he₀ he₀0 (weightProj_mem H α (f e₀))
  have hproj_other : ∀ μ : Weight K H L, μ.IsNonZero → μ ≠ α → weightProj H μ (f e₀) = 0 := by
    intro μ hμ hμα
    let hμ0 : H := IsKilling.coroot μ
    have hμ_ne : μ hμ0 ≠ 0 := by
      rw [IsKilling.root_apply_coroot hμ]
      exact two_ne_zero
    have hbr : ⁅(hμ0 : L), f e₀⁆ = ⁅(fH hμ0 : L), e₀⁆ := (hf.lie_apply_eq hμ0 e₀).symm
    have hrhs : ⁅(fH hμ0 : L), e₀⁆ = α (fH hμ0) • e₀ :=
      IsKilling.lie_eq_smul_of_mem_rootSpace he₀ (fH hμ0)
    have hproj := congrArg (weightProj H μ) hbr
    rw [weightProj_lie_cartan, hrhs, map_smul,
      weightProj_eq_zero_of_mem_of_ne H he₀ hμα, smul_zero] at hproj
    exact (smul_eq_zero.mp hproj).resolve_left hμ_ne
  have hfe₀ : f e₀ = weightProj H 0 (f e₀) + c • e₀ :=
    eq_weightProj_zero_add_of_proj_eq_zero H hα hc hproj_other
  have hαf : ∀ h : H, α (fH h) = c * α h := by
    intro h
    have hbr : ⁅(h : L), f e₀⁆ = ⁅(fH h : L), e₀⁆ := (hf.lie_apply_eq h e₀).symm
    have hrhs : ⁅(fH h : L), e₀⁆ = α (fH h) • e₀ :=
      IsKilling.lie_eq_smul_of_mem_rootSpace he₀ (fH h)
    have hproj := congrArg (weightProj H α) hbr
    rw [weightProj_lie_cartan, hc, smul_smul, mul_comm (α h) c, hrhs, map_smul,
      weightProj_self_of_mem H he₀] at hproj
    exact (smul_left_injective K he₀0 hproj).symm
  refine ⟨c, fun e he ↦ ?_, hαf⟩
  obtain ⟨t, rfl⟩ := exists_scalar_of_mem_rootSpace H hα he₀ he₀0 he
  rw [map_smul, map_smul]
  conv_lhs => rw [hfe₀]
  rw [smul_add, smul_smul, smul_smul, mul_comm t c]

private noncomputable def commRootScalar [Nontrivial H] {f : L →ₗ[K] L} (hf : IsCommuting f)
    (α : Weight K H L) : K :=
  let := Classical.propDecidable α.IsNonZero
  if hα : α.IsNonZero then (comm_root_decomp H hf hα).choose else 0

private theorem comm_apply_root_decomp [Nontrivial H] {f : L →ₗ[K] L} (hf : IsCommuting f)
    {α : Weight K H L} (hα : α.IsNonZero) {e : L} (he : e ∈ rootSpace H α) :
    f e = weightProj H 0 (f e) + commRootScalar H hf α • e := by
  dsimp only [commRootScalar]
  rw [dite_eq_left_of_eq_true (eq_true hα)]
  exact (comm_root_decomp H hf hα).choose_spec.1 e he

private theorem comm_weight_apply_cartan [Nontrivial H] {f : L →ₗ[K] L} (hf : IsCommuting f)
    {α : Weight K H L} (hα : α.IsNonZero) (h : H) :
    α (restrictCartan H (comm_maps_cartan_to_cartan H hf) h) =
      commRootScalar H hf α * α h := by
  dsimp only [commRootScalar]
  rw [dite_eq_left_of_eq_true (eq_true hα)]
  exact (comm_root_decomp H hf hα).choose_spec.2 h

private theorem commRootScalar_neg [Nontrivial H] {f : L →ₗ[K] L} (hf : IsCommuting f)
    {α : Weight K H L} (hα : α.IsNonZero) :
    commRootScalar H hf (-α) = commRootScalar H hf α := by
  let fH := restrictCartan H (comm_maps_cartan_to_cartan H hf)
  let h₀ : H := IsKilling.coroot α
  have hα0 : α h₀ ≠ 0 := by
    rw [IsKilling.root_apply_coroot hα]
    exact two_ne_zero
  have h1 := comm_weight_apply_cartan H hf hα.neg h₀
  have h2 : (-α) (fH h₀) = -(α (fH h₀)) := congrFun (Weight.coe_neg (α := α)) (fH h₀)
  have h3 : (-α) h₀ = -(α h₀) := congrFun (Weight.coe_neg (α := α)) h₀
  rw [h2, h3, comm_weight_apply_cartan H hf hα h₀, mul_neg, neg_inj] at h1
  exact mul_right_cancel₀ hα0 h1.symm

private theorem comm_pair_relation [Nontrivial H] {f : L →ₗ[K] L} (hf : IsCommuting f)
    {α β : Weight K H L} (hα : α.IsNonZero) (hβ : β.IsNonZero) (hβα : β ≠ α)
    {e_α e_β : L} (he_α : e_α ∈ rootSpace H α) (he_β : e_β ∈ rootSpace H β) (he_β0 : e_β ≠ 0) :
    β ⟨weightProj H 0 (f e_α), weightProj_zero_mem_cartan H (f e_α)⟩ = 0 ∧
      (commRootScalar H hf β - commRootScalar H hf α) • ⁅e_α, e_β⁆ = 0 := by
  let u_α : H := ⟨weightProj H 0 (f e_α), weightProj_zero_mem_cartan H (f e_α)⟩
  let u_β : H := ⟨weightProj H 0 (f e_β), weightProj_zero_mem_cartan H (f e_β)⟩
  have hbr : ⁅f e_α, e_β⁆ = ⁅e_α, f e_β⁆ := hf.lie_apply_eq e_α e_β
  rw [comm_apply_root_decomp H hf hα he_α, comm_apply_root_decomp H hf hβ he_β,
    add_lie, lie_add, smul_lie, lie_smul] at hbr
  have h1 : ⁅(u_α : L), e_β⁆ = β u_α • e_β := IsKilling.lie_eq_smul_of_mem_rootSpace he_β u_α
  have h2 : ⁅e_α, (u_β : L)⁆ = -(α u_β • e_α) := by
    rw [← lie_skew]
    exact congrArg Neg.neg (IsKilling.lie_eq_smul_of_mem_rootSpace he_α u_β)
  change ⁅(u_α : L), e_β⁆ + commRootScalar H hf α • ⁅e_α, e_β⁆ =
    ⁅e_α, (u_β : L)⁆ + commRootScalar H hf β • ⁅e_α, e_β⁆ at hbr
  rw [h1, h2] at hbr
  have hrel : β u_α • e_β + α u_β • e_α =
      (commRootScalar H hf β - commRootScalar H hf α) • ⁅e_α, e_β⁆ := by
    rw [sub_smul]
    have h3 := eq_sub_of_add_eq hbr
    calc
      β u_α • e_β + α u_β • e_α
          = (-(α u_β • e_α) + commRootScalar H hf β • ⁅e_α, e_β⁆ -
              commRootScalar H hf α • ⁅e_α, e_β⁆) + α u_β • e_α := by rw [h3]
      _ = commRootScalar H hf β • ⁅e_α, e_β⁆ - commRootScalar H hf α • ⁅e_α, e_β⁆ := by abel
  have hmem_br : ⁅e_α, e_β⁆ ∈ rootSpace H ((α : H → K) + (β : H → K)) :=
    LieAlgebra.lie_mem_genWeightSpace_of_mem_genWeightSpace he_α he_β
  have hβ_ne_add : (β : H → K) ≠ (α : H → K) + (β : H → K) := by
    intro heq
    have h0 : (α : H → K) = 0 := by
      have h' := congrArg (fun g ↦ g - (β : H → K)) heq
      simpa using h'.symm
    exact hα ((Weight.coe_eq_zero_iff α).mp h0)
  have hα_ne_add : (α : H → K) ≠ (α : H → K) + (β : H → K) := by
    intro heq
    have h0 : (β : H → K) = 0 := by
      have h' := congrArg (fun g ↦ g - (α : H → K)) heq
      simpa using h'.symm
    exact hβ ((Weight.coe_eq_zero_iff β).mp h0)
  have hβ_zero : β u_α = 0 := by
    have hproj := congrArg (weightProj H β) hrel
    rw [map_add, map_smul, map_smul, map_smul, weightProj_self_of_mem H he_β,
      weightProj_eq_zero_of_mem_of_ne H he_α hβα, smul_zero, add_zero,
      weightProj_eq_zero_of_mem_fun_of_ne H hmem_br hβ_ne_add, smul_zero] at hproj
    exact (smul_eq_zero.mp hproj).resolve_right he_β0
  refine ⟨hβ_zero, ?_⟩
  by_cases hbot : rootSpace H ((α : H → K) + (β : H → K)) = ⊥
  · rw [hbot, LieSubmodule.mem_bot] at hmem_br
    simp [hmem_br]
  · let γ : Weight K H L := ⟨(α : H → K) + (β : H → K), hbot⟩
    have hγβ : γ ≠ β := fun heq ↦
      hβ_ne_add (congrArg (fun w : Weight K H L ↦ (w : H → K)) heq.symm)
    have hγα : γ ≠ α := fun heq ↦
      hα_ne_add (congrArg (fun w : Weight K H L ↦ (w : H → K)) heq.symm)
    have hproj := congrArg (weightProj H γ) hrel
    rw [map_add, map_smul, map_smul, map_smul,
      weightProj_eq_zero_of_mem_of_ne H he_β hγβ,
      weightProj_eq_zero_of_mem_of_ne H he_α hγα,
      smul_zero, smul_zero, add_zero,
      weightProj_self_of_mem H (χ := γ) hmem_br] at hproj
    exact hproj.symm

private theorem comm_apply_root_eq_smul [Nontrivial H] {f : L →ₗ[K] L} (hf : IsCommuting f)
    {α : Weight K H L} (hα : α.IsNonZero) {e : L} (he : e ∈ rootSpace H α) :
    f e = commRootScalar H hf α • e := by
  let u₀ : H := ⟨weightProj H 0 (f e), weightProj_zero_mem_cartan H (f e)⟩
  have hαu : α u₀ = 0 := by
    by_cases he0 : e = 0
    · subst he0
      have hu : u₀ = 0 := Subtype.ext (by simp [u₀])
      rw [hu]
      exact map_zero α.toLinear
    · have hcomm : ⁅e, f e⁆ = 0 := hf e
      rw [comm_apply_root_decomp H hf hα he, lie_add, lie_smul, lie_self, smul_zero, add_zero]
        at hcomm
      have h1 : ⁅e, (u₀ : L)⁆ = -(α u₀ • e) := by
        rw [← lie_skew]
        exact congrArg Neg.neg (IsKilling.lie_eq_smul_of_mem_rootSpace he u₀)
      change ⁅e, (u₀ : L)⁆ = 0 at hcomm
      rw [h1, neg_eq_zero] at hcomm
      exact (smul_eq_zero.mp hcomm).resolve_right he0
  have hu0 : u₀ = 0 := cartan_eq_zero_of_forall_weight_eq_zero H fun β hβ ↦ by
    by_cases hβα : β = α
    · subst hβα
      exact hαu
    · obtain ⟨e_β, he_β, he_β0⟩ := β.exists_ne_zero
      exact (comm_pair_relation H hf hα hβ hβα he he_β he_β0).1
  have hproj0 : weightProj H 0 (f e) = 0 := congrArg Subtype.val hu0
  rw [comm_apply_root_decomp H hf hα he, hproj0, zero_add]

private theorem commRootScalar_eq_of_bracket_ne_zero [Nontrivial H] {f : L →ₗ[K] L}
    (hf : IsCommuting f) {α β : Weight K H L} (hα : α.IsNonZero) (hβ : β.IsNonZero)
    (hbr : ∃ a ∈ rootSpace H α, ∃ b ∈ rootSpace H β, ⁅a, b⁆ ≠ 0) :
    commRootScalar H hf β = commRootScalar H hf α := by
  obtain ⟨a, ha, b, hb, hab⟩ := hbr
  by_cases hβα : β = α
  · subst hβα; rfl
  · have hb0 : b ≠ 0 := fun h0 ↦ hab (by simp [h0])
    have h0 := (comm_pair_relation H hf hα hβ hβα ha hb hb0).2
    exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hab)

private theorem commRootScalar_eq_of_apply_coroot_ne_zero [Nontrivial H] {f : L →ₗ[K] L}
    (hf : IsCommuting f) {α β : Weight K H L} (hα : α.IsNonZero) (hβ : β.IsNonZero)
    (hne : β (IsKilling.coroot α) ≠ 0) :
    commRootScalar H hf β = commRootScalar H hf α := by
  rw [IsKilling.apply_coroot_eq_cast] at hne
  have hdiff : (chainBotCoeff (α : H → K) β : ℤ) ≠ (chainTopCoeff (α : H → K) β : ℤ) := by
    intro heq
    apply hne
    simp [heq]
  have hpos : 0 < chainTopCoeff (α : H → K) β ∨ 0 < chainBotCoeff (α : H → K) β := by
    omega
  rcases hpos with htop | hbot
  · have hne_bot : rootSpace H ((1 : ℤ) • (α : H → K) + (β : H → K)) ≠ ⊥ := by
      rw [IsKilling.rootSpace_zsmul_add_ne_bot_iff α β hα 1]
      omega
    have hne_bot' : rootSpace H ((α : H → K) + (β : H → K)) ≠ ⊥ := by
      simpa using hne_bot
    exact commRootScalar_eq_of_bracket_ne_zero H hf hα hβ
      (IsKilling.exists_mem_rootSpace_lie_ne_zero hα hne_bot')
  · have hne_bot : rootSpace H ((-1 : ℤ) • (α : H → K) + (β : H → K)) ≠ ⊥ := by
      rw [IsKilling.rootSpace_zsmul_add_ne_bot_iff α β hα (-1)]
      omega
    have hne_bot' : rootSpace H (((-α : Weight K H L) : H → K) + (β : H → K)) ≠ ⊥ := by
      simpa [Weight.coe_neg] using hne_bot
    have heq := commRootScalar_eq_of_bracket_ne_zero H hf hα.neg hβ
      (IsKilling.exists_mem_rootSpace_lie_ne_zero hα.neg hne_bot')
    rw [heq, commRootScalar_neg H hf hα]

private noncomputable def eigenspaceIdealSubmodule [Nontrivial H] {f : L →ₗ[K] L}
    (hf : IsCommuting f) (lam : K) : Submodule K L :=
  (⨆ (α : Weight K H L) (_ : α.IsNonZero ∧ commRootScalar H hf α = lam),
      (rootSpace H α).toSubmodule) ⊔
    (⨆ (α : Weight K H L) (_ : α.IsNonZero ∧ commRootScalar H hf α = lam),
      (IsKilling.corootSubmodule α).toSubmodule)

private theorem rootSpace_le_eigenspaceIdealSubmodule [Nontrivial H] {f : L →ₗ[K] L}
    (hf : IsCommuting f) {lam : K} {α : Weight K H L}
    (hα : α.IsNonZero) (hlam : commRootScalar H hf α = lam) :
    (rootSpace H α).toSubmodule ≤ eigenspaceIdealSubmodule H hf lam :=
  le_trans (le_iSup₂ (f := fun (β : Weight K H L)
    (_ : β.IsNonZero ∧ commRootScalar H hf β = lam) ↦
    (rootSpace H β).toSubmodule) α ⟨hα, hlam⟩) le_sup_left

private theorem corootSubmodule_le_eigenspaceIdealSubmodule [Nontrivial H] {f : L →ₗ[K] L}
    (hf : IsCommuting f) {lam : K} {α : Weight K H L}
    (hα : α.IsNonZero) (hlam : commRootScalar H hf α = lam) :
    (IsKilling.corootSubmodule α).toSubmodule ≤ eigenspaceIdealSubmodule H hf lam :=
  le_trans (le_iSup₂ (f := fun (β : Weight K H L)
    (_ : β.IsNonZero ∧ commRootScalar H hf β = lam) ↦
    (IsKilling.corootSubmodule β).toSubmodule) α ⟨hα, hlam⟩) le_sup_right

private theorem eigenspaceIdealSubmodule_le [Nontrivial H] {f : L →ₗ[K] L}
    (hf : IsCommuting f) {lam : K} {N : Submodule K L}
    (h1 : ∀ α : Weight K H L, α.IsNonZero → commRootScalar H hf α = lam →
      (rootSpace H α).toSubmodule ≤ N)
    (h2 : ∀ α : Weight K H L, α.IsNonZero → commRootScalar H hf α = lam →
      (IsKilling.corootSubmodule α).toSubmodule ≤ N) :
    eigenspaceIdealSubmodule H hf lam ≤ N :=
  sup_le (iSup₂_le fun α hα ↦ h1 α hα.1 hα.2) (iSup₂_le fun α hα ↦ h2 α hα.1 hα.2)

private theorem lie_mem_eigenspaceIdealSubmodule [Nontrivial H] {f : L →ₗ[K] L}
    (hf : IsCommuting f) (lam : K) (y : L) {x : L}
    (hx : x ∈ eigenspaceIdealSubmodule H hf lam) :
    ⁅y, x⁆ ∈ eigenspaceIdealSubmodule H hf lam := by
  let M : Submodule K L := eigenspaceIdealSubmodule H hf lam
  let T : Submodule K L :=
    { carrier := {z : L | ∀ w ∈ M, ⁅z, w⁆ ∈ M}
      add_mem' := fun ha hb w hw ↦ by rw [add_lie]; exact M.add_mem (ha w hw) (hb w hw)
      zero_mem' := fun _ _ ↦ by simp
      smul_mem' := fun r z hz w hw ↦ by rw [smul_lie]; exact M.smul_mem r (hz w hw) }
  suffices hT : T = ⊤ by
    have hy : y ∈ T := by rw [hT]; exact Submodule.mem_top
    exact hy x hx
  have hT_of_gen : ∀ z : L,
      (∀ α : Weight K H L, α.IsNonZero → commRootScalar H hf α = lam →
        ∀ w ∈ rootSpace H α, ⁅z, w⁆ ∈ M) →
      (∀ α : Weight K H L, α.IsNonZero → commRootScalar H hf α = lam →
        ∀ w ∈ IsKilling.corootSubmodule α, ⁅z, w⁆ ∈ M) → z ∈ T := by
    intro z h1 h2 w hw
    let Mx : Submodule K L :=
      { carrier := {u : L | ⁅z, u⁆ ∈ M}
        add_mem' := fun ha hb ↦ by change ⁅z, _ + _⁆ ∈ M; rw [lie_add]; exact M.add_mem ha hb
        zero_mem' := by simp
        smul_mem' := fun r u hu ↦ by change ⁅z, r • u⁆ ∈ M; rw [lie_smul]; exact M.smul_mem r hu }
    suffices hMle : M ≤ Mx from hMle hw
    exact eigenspaceIdealSubmodule_le H hf
      (fun α hα hlam u hu ↦ h1 α hα hlam u hu)
      (fun α hα hlam u hu ↦ h2 α hα hlam u hu)
  rw [eq_top_iff]
  have htop := LieAlgebra.cartan_sup_iSup_rootSpace_eq_top H
  have htop' : (H.toLieSubmodule ⊔
      ⨆ β : Weight K H L, ⨆ (_ : β.IsNonZero), rootSpace H β).toSubmodule = ⊤ :=
    congrArg LieSubmodule.toSubmodule htop
  rw [← htop']
  simp only [LieSubmodule.sup_toSubmodule, LieSubmodule.iSup_toSubmodule]
  refine sup_le ?_ (iSup₂_le fun β hβ z hz ↦ ?_)
  · intro z hz
    refine hT_of_gen z (fun α hα hlam w hw ↦ ?_) (fun α _ _ w hw ↦ ?_)
    · have hbr : ⁅z, w⁆ = α ⟨z, hz⟩ • w := IsKilling.lie_eq_smul_of_mem_rootSpace hw ⟨z, hz⟩
      rw [hbr]
      exact rootSpace_le_eigenspaceIdealSubmodule H hf hα hlam (Submodule.smul_mem _ _ hw)
    · obtain ⟨h', _, rfl⟩ := (LieSubmodule.mem_map _).mp hw
      have hH : ⁅(⟨z, hz⟩ : H), (⟨h', h'.property⟩ : H)⁆ = 0 := trivial_lie_zero H H _ _
      have h0 : ⁅z, (h' : L)⁆ = 0 := congrArg Subtype.val hH
      change ⁅z, (h' : L)⁆ ∈ M
      rw [h0]
      exact M.zero_mem
  · refine hT_of_gen z (fun α hα hlam w hw ↦ ?_) (fun α hα hlam w hw ↦ ?_)
    · by_cases hβα : β = α
      · subst hβα
        have hmem := LieAlgebra.lie_mem_genWeightSpace_of_mem_genWeightSpace hz hw
        have h2 : ((β : H → K) + (β : H → K)) = (2 : ℕ) • (β : H → K) := by rw [two_nsmul]
        change ⁅z, w⁆ ∈ rootSpace H ((β : H → K) + (β : H → K)) at hmem
        rw [h2, IsKilling.rootSpace_two_smul β hβ, LieSubmodule.mem_bot] at hmem
        rw [hmem]
        exact M.zero_mem
      · by_cases hβneg : β = -α
        · subst hβneg
          rw [← lie_skew z w]
          refine M.neg_mem (corootSubmodule_le_eigenspaceIdealSubmodule H hf hα hlam ?_)
          have hmem0 : ⁅w, z⁆ ∈ rootSpace H (0 : H → K) := by
            have hm := LieAlgebra.lie_mem_genWeightSpace_of_mem_genWeightSpace hw hz
            simpa [Weight.coe_neg] using hm
          rw [LieAlgebra.rootSpace_zero_eq K L H] at hmem0
          have hcor : (⟨⁅w, z⁆, hmem0⟩ : H) ∈ corootSpace α := by
            rw [LieAlgebra.mem_corootSpace]
            exact Submodule.subset_span ⟨w, hw, z, hz, rfl⟩
          exact (LieSubmodule.mem_map _).mpr ⟨⟨⁅w, z⁆, hmem0⟩, hcor, rfl⟩
        · by_cases hzw0 : ⁅z, w⁆ = 0
          · rw [hzw0]
            exact M.zero_mem
          · have hwz0 : ⁅w, z⁆ ≠ 0 := fun h0 ↦ hzw0 (by rw [← lie_skew, h0, neg_zero])
            have hcβ : commRootScalar H hf β = lam := by
              rw [commRootScalar_eq_of_bracket_ne_zero H hf hα hβ ⟨w, hw, z, hz, hwz0⟩, hlam]
            have hmem := LieAlgebra.lie_mem_genWeightSpace_of_mem_genWeightSpace hz hw
            have hne_bot : rootSpace H ((β : H → K) + (α : H → K)) ≠ ⊥ := by
              intro hbot
              change ⁅z, w⁆ ∈ rootSpace H ((β : H → K) + (α : H → K)) at hmem
              rw [hbot, LieSubmodule.mem_bot] at hmem
              exact hzw0 hmem
            let γ : Weight K H L := ⟨(β : H → K) + (α : H → K), hne_bot⟩
            have hγ_nz : γ.IsNonZero := by
              intro hzero
              have hfun : (β : H → K) + (α : H → K) = 0 := hzero.eq
              have hβ' : (β : H → K) = (-α : Weight K H L) := by
                rw [Weight.coe_neg]
                exact eq_neg_of_add_eq_zero_left hfun
              exact hβneg (Weight.ext_iff'.mp hβ')
            have hcγ : commRootScalar H hf γ = lam := by
              let h₀ : H := IsKilling.coroot γ
              have hγ0 : γ h₀ ≠ 0 := by
                rw [IsKilling.root_apply_coroot hγ_nz]
                exact two_ne_zero
              have h1 := comm_weight_apply_cartan H hf hγ_nz h₀
              have h2 : γ (restrictCartan H (comm_maps_cartan_to_cartan H hf) h₀) =
                  β (restrictCartan H (comm_maps_cartan_to_cartan H hf) h₀) +
                  α (restrictCartan H (comm_maps_cartan_to_cartan H hf) h₀) := rfl
              have h3 : γ h₀ = β h₀ + α h₀ := rfl
              rw [h2, comm_weight_apply_cartan H hf hβ h₀, comm_weight_apply_cartan H hf hα h₀,
                hcβ, hlam, ← mul_add, ← h3] at h1
              exact mul_right_cancel₀ hγ0 h1.symm
            exact rootSpace_le_eigenspaceIdealSubmodule H hf hγ_nz hcγ hmem
    · obtain ⟨⟨h', hh'⟩, hcor, rfl⟩ := (LieSubmodule.mem_map _).mp hw
      have hspan : (corootSpace α).toSubmodule =
          Submodule.span K ({IsKilling.coroot α} : Set H) :=
        IsKilling.coe_corootSpace_eq_span_singleton α
      have hcor' : (⟨h', hh'⟩ : H) ∈ Submodule.span K ({IsKilling.coroot α} : Set H) :=
        hspan ▸ hcor
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hcor'
      have hx_eq : h' = r • (IsKilling.coroot α : L) := by
        have := congrArg Subtype.val hr.symm
        simpa using this
      change ⁅z, h'⁆ ∈ M
      have hbr : ⁅(IsKilling.coroot α : L), z⁆ = β (IsKilling.coroot α) • z :=
        IsKilling.lie_eq_smul_of_mem_rootSpace hz (IsKilling.coroot α)
      rw [hx_eq, lie_smul, ← lie_skew, hbr]
      by_cases hβc : β (IsKilling.coroot α) = 0
      · simp [hβc]
      · have hcβ : commRootScalar H hf β = lam := by
          rw [commRootScalar_eq_of_apply_coroot_ne_zero H hf hα hβ hβc, hlam]
        exact M.smul_mem r (M.neg_mem (M.smul_mem _
          (rootSpace_le_eigenspaceIdealSubmodule H hf hβ hcβ hz)))

end CommutingSteps

private theorem exists_nonzero_weight_of_isSimple {K L : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] [LieRing L] [LieAlgebra K L] [Module.Finite K L] [LieAlgebra.IsSimple K L]
    (H : LieSubalgebra K L) [H.IsCartanSubalgebra] :
    ∃ α : Weight K H L, α.IsNonZero := by
  by_contra hnone
  push Not at hnone
  have htop : H.toLieSubmodule = ⊤ := by
    have hsup := LieAlgebra.cartan_sup_iSup_rootSpace_eq_top H
    have hbot : (⨆ α : Weight K H L, ⨆ (_ : α.IsNonZero), rootSpace H α) = ⊥ := by
      refine iSup_eq_bot.mpr fun α ↦ iSup_eq_bot.mpr fun hα ↦ ?_
      exact (hα (hnone α)).elim
    simpa [hbot] using hsup
  have hab : IsLieAbelian L := by
    refine ⟨fun x y ↦ ?_⟩
    have hx : x ∈ H := by
      change x ∈ H.toLieSubmodule
      rw [htop]
      exact LieSubmodule.mem_top x
    have hy : y ∈ H := by
      change y ∈ H.toLieSubmodule
      rw [htop]
      exact LieSubmodule.mem_top y
    have hH : ⁅(⟨x, hx⟩ : H), (⟨y, hy⟩ : H)⁆ = 0 := trivial_lie_zero H H _ _
    exact congrArg Subtype.val hH
  exact LieAlgebra.IsSimple.non_abelian (R := K) (L := L) hab

private theorem comm_exists_smul_id_of_cartan {K L : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] [LieRing L] [LieAlgebra K L] [Module.Finite K L] [LieAlgebra.IsSimple K L]
    (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [Nontrivial H]
    {f : L →ₗ[K] L} (hf : IsCommuting f) : ∃ c : K, f = c • LinearMap.id := by
  obtain ⟨α₀, hα₀⟩ := exists_nonzero_weight_of_isSimple H
  let lam : K := commRootScalar H hf α₀
  let M : Submodule K L := eigenspaceIdealSubmodule H hf lam
  let I : LieIdeal K L :=
    { M with
      lie_mem := fun {y x} hx ↦ lie_mem_eigenspaceIdealSubmodule H hf lam y hx }
  have hI_ne_bot : I ≠ ⊥ := by
    intro hbot
    obtain ⟨e₀, he₀, he₀0⟩ := α₀.exists_ne_zero
    have he₀' : e₀ ∈ (rootSpace H α₀).toSubmodule := he₀
    have hmem : e₀ ∈ I := rootSpace_le_eigenspaceIdealSubmodule H hf hα₀ rfl he₀'
    rw [hbot, LieSubmodule.mem_bot] at hmem
    exact he₀0 hmem
  have hI_top : I = ⊤ := (IsSimple.eq_bot_or_eq_top I).resolve_left hI_ne_bot
  have hc_all : ∀ β : Weight K H L, β.IsNonZero → commRootScalar H hf β = lam := by
    intro β hβ
    by_contra hne
    obtain ⟨e_β, he_β, he_β0⟩ := β.exists_ne_zero
    have hmem : e_β ∈ M := by
      change e_β ∈ I
      rw [hI_top]
      exact LieSubmodule.mem_top e_β
    have hM_ker : M ≤ LinearMap.ker (weightProj H β) := by
      refine eigenspaceIdealSubmodule_le H hf (fun α _ hlam w hw ↦ ?_) (fun α _ _ w hw ↦ ?_)
      · rw [LinearMap.mem_ker]
        have hβα : β ≠ α := fun heq ↦ hne (heq ▸ hlam)
        exact weightProj_eq_zero_of_mem_of_ne H hw hβα
      · rw [LinearMap.mem_ker]
        obtain ⟨⟨h', hh'⟩, _, rfl⟩ := (LieSubmodule.mem_map _).mp hw
        exact weightProj_eq_zero_of_mem_of_ne H (mem_rootSpace_zero_of_mem_cartan H hh')
          (Weight.isNonZero_iff_ne_zero.mp hβ)
    have h0 : weightProj H β e_β = 0 := LinearMap.mem_ker.mp (hM_ker hmem)
    rw [weightProj_self_of_mem H he_β] at h0
    exact he_β0 h0
  let fH := restrictCartan H (comm_maps_cartan_to_cartan H hf)
  have hfH_lam : ∀ h : H, f h = lam • (h : L) := by
    intro h
    have hdiff : fH h - lam • h = 0 :=
      cartan_eq_zero_of_forall_weight_eq_zero H fun β hβ ↦ by
        rw [map_sub, map_smul]
        change β (fH h) - lam * β h = 0
        rw [comm_weight_apply_cartan H hf hβ h, hc_all β hβ, sub_self]
    exact sub_eq_zero.mp (congrArg Subtype.val hdiff)
  refine ⟨lam, ?_⟩
  ext x
  rw [LinearMap.smul_apply, LinearMap.id_apply, ← sum_weightProj H x, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun χ _ ↦ ?_
  by_cases hχ : χ.IsZero
  · exact hfH_lam ⟨weightProj H χ x, weightProj_mem_cartan_of_isZero H hχ x⟩
  · rw [comm_apply_root_eq_smul H hf hχ (weightProj_mem H χ x), hc_all χ hχ]

/-- Every commuting linear map on a finite-dimensional simple Lie algebra over an algebraically
closed field of characteristic zero is a scalar multiple of the identity. -/
theorem IsSimple.exists_smul_id_of_isCommuting {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing L] [LieAlgebra K L] [Module.Finite K L] [LieAlgebra.IsSimple K L]
    {f : L →ₗ[K] L} (hf : IsCommuting f) : ∃ c : K, f = c • LinearMap.id := by
  have : Nontrivial L := IsSimple.nontrivial K L
  obtain ⟨x₀, hx₀⟩ := LieAlgebra.exists_isCartanSubalgebra_engel (K := K) (L := L)
  have : (LieSubalgebra.engel K x₀).IsCartanSubalgebra := hx₀
  have : Nontrivial (LieSubalgebra.engel K x₀) :=
    nontrivial_cartan_of_nontrivial (LieSubalgebra.engel K x₀)
  exact comm_exists_smul_id_of_cartan (LieSubalgebra.engel K x₀) hf

end CommutingSimple

/-! ### Tang's theorem on biderivations of simple Lie algebras -/

section Biderivations

private theorem IsBiderivation.flip {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {B : L →ₗ[R] L →ₗ[R] L} (hB : IsBiderivation B) : IsBiderivation B.flip :=
  ⟨fun x y z ↦ hB.2 y z x, fun x y z ↦ hB.1 z x y⟩

private theorem IsBiderivation.add {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {B₁ B₂ : L →ₗ[R] L →ₗ[R] L} (hB₁ : IsBiderivation B₁) (hB₂ : IsBiderivation B₂) :
    IsBiderivation (B₁ + B₂) :=
  ⟨fun x y z ↦ by
      simp only [LinearMap.add_apply, hB₁.1, hB₂.1, add_lie, lie_add]
      abel,
    fun x y z ↦ by
      simp only [LinearMap.add_apply, hB₁.2, hB₂.2, add_lie, lie_add]
      abel⟩

private theorem IsBiderivation.sub {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {B₁ B₂ : L →ₗ[R] L →ₗ[R] L} (hB₁ : IsBiderivation B₁) (hB₂ : IsBiderivation B₂) :
    IsBiderivation (B₁ - B₂) :=
  ⟨fun x y z ↦ by
      simp only [LinearMap.sub_apply, hB₁.1, hB₂.1, sub_lie, lie_sub]
      abel,
    fun x y z ↦ by
      simp only [LinearMap.sub_apply, hB₁.2, hB₂.2, sub_lie, lie_sub]
      abel⟩

private theorem IsKilling.exists_linearMap_of_isBiderivation
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] [LieAlgebra.IsKilling K L]
    {B : L →ₗ[K] L →ₗ[K] L} (hB : IsBiderivation B) :
    ∃ φ : L →ₗ[K] L, ∀ x y : L, B x y = ⁅φ x, y⁆ := by
  have hex : ∀ x : L, ∃ z : L, LieDerivation.ad K L z = hB.toLieDerivationLeft x :=
    fun x ↦ LieDerivation.IsKilling.exists_eq_ad (hB.toLieDerivationLeft x)
  choose g hg using hex
  have hgad : ∀ x y : L, ⁅g x, y⁆ = B x y := fun x y ↦ by
    have h := congrArg (fun D : LieDerivation K L L ↦ D y) (hg x)
    simpa [LieDerivation.coe_ad_apply_eq_ad_apply] using h
  have hinj : ∀ z₁ z₂ : L, (∀ y : L, ⁅z₁, y⁆ = ⁅z₂, y⁆) → z₁ = z₂ := by
    intro z₁ z₂ h
    have h0 : LieDerivation.ad K L (z₁ - z₂) = 0 := by
      ext y
      simp [h y]
    exact sub_eq_zero.mp ((LieDerivation.IsKilling.ad_apply_eq_zero_iff K L (z₁ - z₂)).mp h0)
  refine ⟨
    { toFun := g
      map_add' := fun x₁ x₂ ↦ hinj _ _ fun y ↦ by
        rw [hgad, map_add, LinearMap.add_apply, add_lie, hgad, hgad]
      map_smul' := fun r x ↦ hinj _ _ fun y ↦ by
        rw [hgad, map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_lie, hgad] },
    fun x y ↦ (hgad x y).symm⟩

/-- **Tang's theorem**: over an algebraically closed field of characteristic zero, a bilinear map
on a finite-dimensional simple Lie algebra is a Lie biderivation if and only if it is an inner
biderivation `c • ⁅·, ·⁆`. -/
theorem IsSimple.isBiderivation_iff_exists_innerBiderivation
    {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing L] [LieAlgebra K L] [Module.Finite K L] [LieAlgebra.IsSimple K L]
    (B : L →ₗ[K] L →ₗ[K] L) :
    LieAlgebra.IsBiderivation B ↔ ∃ c : K, B = LieAlgebra.innerBiderivation K L c := by
  refine ⟨fun hB ↦ ?_, ?_⟩
  · let Bplus : L →ₗ[K] L →ₗ[K] L := B + B.flip
    let Bminus : L →ₗ[K] L →ₗ[K] L := B - B.flip
    have hBplus : IsBiderivation Bplus := hB.add hB.flip
    have hBminus : IsBiderivation Bminus := hB.sub hB.flip
    obtain ⟨φp, hφp⟩ := IsKilling.exists_linearMap_of_isBiderivation hBplus
    obtain ⟨φm, hφm⟩ := IsKilling.exists_linearMap_of_isBiderivation hBminus
    have hskew : IsSkewCommuting φp := by
      intro x y
      calc
        ⁅φp x, y⁆ = Bplus x y := (hφp x y).symm
        _ = Bplus y x := by simp [Bplus, add_comm]
        _ = ⁅φp y, x⁆ := hφp y x
        _ = -⁅x, φp y⁆ := (lie_skew (φp y) x).symm
    have hφp0 : φp = 0 := IsKilling.eq_zero_of_isSkewCommuting hskew
    have hcomm : IsCommuting φm := by
      intro x
      calc
        ⁅x, φm x⁆ = -⁅φm x, x⁆ := (lie_skew x (φm x)).symm
        _ = -Bminus x x := by rw [hφm x x]
        _ = 0 := by simp [Bminus]
    obtain ⟨μ, hμ⟩ := IsSimple.exists_smul_id_of_isCommuting hcomm
    refine ⟨(2 : K)⁻¹ * μ, ?_⟩
    ext x y
    have h2B : (2 : K) • B x y = μ • ⁅x, y⁆ := by
      have hp0 : Bplus x y = 0 := by
        rw [hφp x y, hφp0, LinearMap.zero_apply, zero_lie]
      have hm : Bminus x y = μ • ⁅x, y⁆ := by
        rw [hφm x y, hμ, LinearMap.smul_apply, LinearMap.id_apply, smul_lie]
      calc
        (2 : K) • B x y = B x y + B x y := two_smul K (B x y)
        _ = Bplus x y + Bminus x y := by
          simp only [Bplus, Bminus, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.flip_apply]
          abel
        _ = μ • ⁅x, y⁆ := by rw [hp0, hm, zero_add]
    calc
      B x y = (2 : K)⁻¹ • ((2 : K) • B x y) := by
        rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
      _ = ((2 : K)⁻¹ * μ) • ⁅x, y⁆ := by rw [h2B, smul_smul]
      _ = innerBiderivation K L ((2 : K)⁻¹ * μ) x y := rfl
  · rintro ⟨c, rfl⟩
    exact (isSkewSymmetricBiderivation_innerBiderivation c).1

end Biderivations

end LieAlgebra
