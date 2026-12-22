module

public import PaperLib.LinearAlgebra.ExteriorAlgebra.KunnethIntegration
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
public import TauCeti.Algebra.Module.Injective.Frobenius
public import TauCeti.LinearAlgebra.ExteriorAlgebra.AlgebraMapInv
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Dimension

import PaperLib.LinearAlgebra.ExteriorAlgebra.EulerDerivation
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorAlgebra.IntegerGrading
import TauCeti.LinearAlgebra.ExteriorAlgebra.Subspace
import TauCeti.LinearAlgebra.ExteriorPower.Basis

/-!
# Frobenius Property, Socle, Graded Degree Bounds, and Koszul Hom-Actions for Exterior Algebras

Frobenius structure, self-injectivity, augmentation-ideal nilpotency, socle characterization,
sign-inversion automorphism, split-subalgebra freeness, degree-`-1` graded exterior module theory
(socle existence, free-target degree bounds, graded-dual freeness), and the Koszul-signed
`ExteriorAlgebra R B`-action on graded `ExteriorAlgebra R A`-linear homomorphisms.

## Main declarations

- **Frobenius & self-injectivity**: `Module.Basis.isFrobeniusFunctional_topIntegral`,
  `ExteriorAlgebra.exists_isFrobeniusFunctional`, `ExteriorAlgebra.moduleInjective_self`,
  `ExteriorAlgebra.moduleInjective_of_projective`, `ExteriorAlgebra.moduleProjective_of_injective`,
  `ExteriorAlgebra.moduleProjective_iff_moduleInjective`.
- **Augmentation ideal, nilpotency, socle, sign-inversion & split freeness**:
  `ExteriorAlgebra.augIdeal`, `ExteriorAlgebra.augIdeal_eq_iSup_exteriorPower`,
  `ExteriorAlgebra.augIdeal_pow_eq_bot_of_card_lt`,
  `ExteriorAlgebra.list_prod_ι_eq_zero_of_finrank_lt`, `Module.Basis.forall_ι_mul_eq_zero_iff`,
  `Module.Basis.forall_augIdeal_mul_eq_zero_iff`, `ExteriorAlgebra.signAut`,
  `ExteriorAlgebra.signAut_of_mem_exteriorPower`, `ExteriorAlgebra.moduleFree_compHom_signAut_iff`,
  `ExteriorAlgebra.prodTensorLinearEquiv`, `ExteriorAlgebra.moduleFree_of_injective`.
- **Graded modules, duals, Koszul Hom-action & witnesses**: `ExteriorAlgebra.IsInDegree`,
  `ExteriorAlgebra.IsNegOneGradedAction`, `ExteriorAlgebra.IsHomogeneousDegreeShift`,
  `ExteriorAlgebra.exists_graded_socle_of_ne_zero`,
  `ExteriorAlgebra.degree_bound_of_nonzero_graded_hom`, `ExteriorAlgebra.gradedDualModule`,
  `ExteriorAlgebra.gradedDualBasis`, `ExteriorAlgebra.gradedDual_moduleFree`,
  `ExteriorAlgebra.gradedALinearHom`, `ExteriorAlgebra.koszulHomAction`,
  `ExteriorAlgebra.koszulGradedHomModule`,
  `ExteriorAlgebra.forall_smul_eq_iff_koszulHomAction_eq_zero`,
  `ExteriorAlgebra.exists_sharp_degree_bound_witness_rat_fin_two`.
-/
@[expose] public section
open scoped DirectSum TensorProduct
open CliffordAlgebra
/-! ### 1. Frobenius Property and Self-Injectivity of Exterior Algebras -/
namespace Module.Basis
section Frobenius

variable {R M κ : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Fintype κ] [LinearOrder κ] (b : Module.Basis κ R M)

/-- **Frobenius property of top-degree exterior integration**: `b.topIntegral` is a Frobenius
functional on `ExteriorAlgebra R M` over any commutative ring `R`. -/
theorem isFrobeniusFunctional_topIntegral : b.topIntegral.IsFrobeniusFunctional := by
  classical
  rw [LinearMap.isFrobeniusFunctional_iff]
  refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩ <;>
    (apply b.ExteriorAlgebra.repr.injective; ext S; rw [map_zero, zero_apply]
     have h0 := ha (b.ExteriorAlgebra (Sᶜ)))
  · rw [← b.ExteriorAlgebra.sum_repr a, Finset.sum_mul, map_sum,
      Finset.sum_eq_single S (fun T _ hTS ↦ by
        rw [smul_mul_assoc, map_smul, smul_eq_mul,
          b.topIntegral_basis_mul_eq_zero_of_ne_compl (fun h ↦ hTS (compl_injective h.symm)),
          mul_zero]) (fun hS ↦ (hS (Finset.mem_univ S)).elim),
      smul_mul_assoc, map_smul, smul_eq_mul] at h0
    have hmul := congrArg (· * b.topIntegral (b.ExteriorAlgebra S * b.ExteriorAlgebra (Sᶜ))) h0
    rwa [zero_mul, mul_assoc, ← sq, b.topIntegral_basis_mul_compl_sq S, mul_one] at hmul
  · rw [← b.ExteriorAlgebra.sum_repr a, Finset.mul_sum, map_sum,
      Finset.sum_eq_single S (fun T _ hTS ↦ by
        rw [mul_smul_comm, map_smul, smul_eq_mul,
          b.topIntegral_basis_mul_eq_zero_of_ne_compl (by rwa [compl_compl]), mul_zero])
        (fun hS ↦ (hS (Finset.mem_univ S)).elim),
      mul_smul_comm, map_smul, smul_eq_mul] at h0
    have hmul := congrArg (· * b.topIntegral (b.ExteriorAlgebra (Sᶜ) * b.ExteriorAlgebra S)) h0
    have hsq : (b.topIntegral (b.ExteriorAlgebra (Sᶜ) * b.ExteriorAlgebra S)) ^ 2 = 1 := by
      simpa only [compl_compl] using b.topIntegral_basis_mul_compl_sq (Sᶜ)
    rwa [zero_mul, mul_assoc, ← sq, hsq, mul_one] at hmul

end Frobenius
end Module.Basis

namespace ExteriorAlgebra
section SelfInjectivity

/-- Every exterior algebra of a finite free module carries a Frobenius functional. -/
theorem exists_isFrobeniusFunctional (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] :
    ∃ φ : ExteriorAlgebra R M →ₗ[R] R, φ.IsFrobeniusFunctional := by
  rcases subsingleton_or_nontrivial R with _ | _
  · have : Subsingleton (ExteriorAlgebra R M) := Module.subsingleton R _
    exact ⟨0, LinearMap.isFrobeniusFunctional_iff.mpr
      ⟨fun _ _ ↦ Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _⟩⟩
  · classical
    let b := Module.Free.chooseBasis R M
    have : Finite (Module.Free.ChooseBasisIndex R M) := Module.Finite.finite_basis b
    cases nonempty_fintype (Module.Free.ChooseBasisIndex R M)
    let : LinearOrder (Module.Free.ChooseBasisIndex R M) :=
      LinearOrder.lift' _ (Fintype.equivFin (Module.Free.ChooseBasisIndex R M)).injective
    exact ⟨b.topIntegral, b.isFrobeniusFunctional_topIntegral⟩

universe u v w
variable (k : Type u) (V : Type v) [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- **Self-injectivity of `ExteriorAlgebra k V`**. -/
theorem moduleInjective_self : Module.Injective (ExteriorAlgebra k V) (ExteriorAlgebra k V) :=
  let ⟨_, hφ⟩ := exists_isFrobeniusFunctional k V; hφ.moduleInjective_self

/-- **Projective modules over `ExteriorAlgebra k V` are injective**. -/
theorem moduleInjective_of_projective (P : Type w) [AddCommGroup P]
    [Module (ExteriorAlgebra k V) P] [Module.Projective (ExteriorAlgebra k V) P] :
    Module.Injective (ExteriorAlgebra k V) P :=
  let ⟨_, hφ⟩ := exists_isFrobeniusFunctional k V; hφ.moduleInjective_of_projective P

/-- **Injective modules over `ExteriorAlgebra k V` are projective**. -/
theorem moduleProjective_of_injective (P : Type w) [Small.{w} (ExteriorAlgebra k V)]
    [AddCommGroup P] [Module (ExteriorAlgebra k V) P] [Module.Injective (ExteriorAlgebra k V) P] :
    Module.Projective (ExteriorAlgebra k V) P :=
  let ⟨_, hφ⟩ := exists_isFrobeniusFunctional k V; hφ.moduleProjective_of_injective P

/-- **Quasi-Frobenius characterization**: projective iff injective over `ExteriorAlgebra k V`. -/
theorem moduleProjective_iff_moduleInjective (P : Type w) [Small.{w} (ExteriorAlgebra k V)]
    [AddCommGroup P] [Module (ExteriorAlgebra k V) P] :
    Module.Projective (ExteriorAlgebra k V) P ↔ Module.Injective (ExteriorAlgebra k V) P :=
  let ⟨_, hφ⟩ := exists_isFrobeniusFunctional k V; hφ.moduleProjective_iff_moduleInjective P

end SelfInjectivity

/-! ### 2. Augmentation Ideal Nilpotency, Socle, Sign-Inversion, and Split-Subalgebra Freeness -/

section AugIdeal

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

/-- The **augmentation ideal** of `ExteriorAlgebra R M`, the kernel of `algebraMapInv`. -/
def augIdeal : Submodule R (ExteriorAlgebra R M) :=
  LinearMap.ker (algebraMapInv (R := R) (M := M)).toLinearMap

/-- Definitional unfolding of `ExteriorAlgebra.augIdeal`. -/
theorem augIdeal_def :
    augIdeal R M = LinearMap.ker (algebraMapInv (R := R) (M := M)).toLinearMap := rfl

variable {R M}

/-- Membership characterization for `ExteriorAlgebra.augIdeal`. -/
@[simp, grind =] theorem mem_augIdeal_iff {x : ExteriorAlgebra R M} :
    x ∈ augIdeal R M ↔ algebraMapInv x = 0 := Iff.rfl

/-- Every degree-`1` generator `ι R v` lies in `ExteriorAlgebra.augIdeal R M`. -/
theorem ι_mem_augIdeal (v : M) : ι R v ∈ augIdeal R M := algebraMapInv_ι v

private lemma ι_mem_exteriorPower_one (v : M) : ι R v ∈ ⋀[R]^1 M := by
  rw [exteriorPower, pow_one]; exact LinearMap.mem_range_self _ v

/-- Every positive-degree exterior power `⋀[R]^(p + 1) M` lies in `augIdeal R M`. -/
theorem exteriorPower_succ_le_augIdeal (p : ℕ) : ⋀[R]^(p + 1) M ≤ augIdeal R M := by
  rw [exteriorPower, pow_succ']
  exact Submodule.mul_le.mpr fun _ ⟨v, hv⟩ _ _ ↦ by
    rw [← hv, mem_augIdeal_iff, map_mul, algebraMapInv_ι, zero_mul]

/-- **Graded decomposition of the augmentation ideal**: `augIdeal R M = ⨆ p, ⋀[R]^(p + 1) M`. -/
theorem augIdeal_eq_iSup_exteriorPower : augIdeal R M = ⨆ p : ℕ, ⋀[R]^(p + 1) M := by
  refine le_antisymm (fun x hx ↦ ?_) (iSup_le exteriorPower_succ_le_augIdeal)
  suffices h : x - algebraMap R (ExteriorAlgebra R M) (algebraMapInv x) ∈
      ⨆ p : ℕ, ⋀[R]^(p + 1) M by rwa [mem_augIdeal_iff.mp hx, map_zero, sub_zero] at h
  clear hx; induction x using CliffordAlgebra.left_induction with
  | algebraMap r => rw [algebraMap_leftInverse, sub_self]; exact zero_mem _
  | add x y ihx ihy => rw [map_add, map_add, add_sub_add_comm]; exact add_mem ihx ihy
  | ι_mul x m ih =>
    change ι R m * x - algebraMap R (ExteriorAlgebra R M) (algebraMapInv (ι R m * x)) ∈ _
    rw [map_mul, algebraMapInv_ι, zero_mul, map_zero, sub_zero,
      show ι R m * x = ι R m * algebraMap R (ExteriorAlgebra R M) (algebraMapInv x) +
        ι R m * (x - algebraMap R (ExteriorAlgebra R M) (algebraMapInv x)) by
          rw [mul_sub, add_sub_cancel]]
    refine add_mem (Submodule.mem_iSup_of_mem 0 ?_) ?_
    · rw [← Algebra.commutes, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (ι_mem_exteriorPower_one m)
    · exact (iSup_le fun p y hy ↦ Submodule.mem_iSup_of_mem (p + 1) <| by
        have hmul := SetLike.mul_mem_graded (ι_mem_exteriorPower_one m) hy
        rwa [show 1 + (p + 1) = (p + 1) + 1 by omega] at hmul :
        (⨆ p : ℕ, ⋀[R]^(p + 1) M) ≤
          (⨆ p : ℕ, ⋀[R]^(p + 1) M).comap (LinearMap.mulLeft R (ι R m))) ih

/-- **Graded decomposition of powers of the augmentation ideal**. -/
theorem augIdeal_pow_succ_eq_iSup_exteriorPower :
    ∀ k : ℕ, (augIdeal R M) ^ (k + 1) = ⨆ p : ℕ, ⋀[R]^(p + k + 1) M
  | 0 => by simpa only [zero_add, pow_one, add_zero] using
      augIdeal_eq_iSup_exteriorPower (R := R) (M := M)
  | k + 1 => by
    refine le_antisymm ?_ ?_
    · rw [pow_succ, augIdeal_pow_succ_eq_iSup_exteriorPower k, augIdeal_eq_iSup_exteriorPower]
      refine Submodule.mul_le.mpr fun a ha b hb ↦ ?_
      exact (iSup_le fun p x hx ↦
        (iSup_le fun q y hy ↦ Submodule.mem_iSup_of_mem (p + q) <| by
          have hmul := SetLike.mul_mem_graded hx hy
          rwa [show (p + k + 1) + (q + 1) = (p + q) + (k + 1) + 1 by omega] at hmul :
          (⨆ q : ℕ, ⋀[R]^(q + 1) M) ≤
            (⨆ r : ℕ, ⋀[R]^(r + (k + 1) + 1) M).comap (LinearMap.mulLeft R x)) hb :
        (⨆ p : ℕ, ⋀[R]^(p + k + 1) M) ≤
          (⨆ p : ℕ, ⋀[R]^(p + (k + 1) + 1) M).comap (LinearMap.mulRight R b)) ha
    · refine iSup_le fun p ↦ ?_
      rw [show p + (k + 1) + 1 = (p + 1) + (k + 1) by omega, exteriorPower, pow_add,
        ← exteriorPower, pow_succ' (augIdeal R M) (k + 1)]
      have hr : LinearMap.range (ι R : M →ₗ[R] ExteriorAlgebra R M) ≤ augIdeal R M :=
        fun _ ⟨v, hv⟩ ↦ hv ▸ ι_mem_augIdeal v
      exact Submodule.mul_le.mpr fun a ha b hb ↦ Submodule.mul_mem_mul
        (exteriorPower_succ_le_augIdeal p ha) (pow_le_pow_left hr (k + 1) hb)

/-- **Top-degree vanishing of exterior powers** for a finite basis. -/
theorem exteriorPower_eq_bot_of_card_lt {κ : Type*} [Fintype κ] (b : Module.Basis κ R M)
    {d : ℕ} (hd : Fintype.card κ < d) : ⋀[R]^d M = ⊥ := by
  classical
  let : LinearOrder κ := LinearOrder.lift' _ (Fintype.equivFin κ).injective
  have : IsEmpty (Set.powersetCard κ d) :=
    ⟨fun s ↦ (not_le_of_gt hd) (s.property ▸ Finset.card_le_univ s.val)⟩
  rw [eq_bot_iff]; intro x hx
  have hmem : (⟨x, hx⟩ : ⋀[R]^d M) ∈ Submodule.span R (Set.range (b.exteriorPower d)) := by
    rw [(b.exteriorPower d).span_eq]; trivial
  rw [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at hmem
  exact congrArg Subtype.val hmem

/-- **Top-degree vanishing of exterior powers** for a finite free module. -/
theorem exteriorPower_eq_bot_of_finrank_lt [Module.Free R M] [Module.Finite R M]
    {d : ℕ} (hd : Module.finrank R M < d) : ⋀[R]^d M = ⊥ := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · classical
    let b := Module.Free.chooseBasis R M
    have : Finite (Module.Free.ChooseBasisIndex R M) := Module.Finite.finite_basis b
    cases nonempty_fintype (Module.Free.ChooseBasisIndex R M)
    rw [Module.finrank_eq_card_basis b] at hd; exact exteriorPower_eq_bot_of_card_lt b hd

/-- **Nilpotency of the augmentation ideal** for a finite basis. -/
theorem augIdeal_pow_eq_bot_of_card_lt {κ : Type*} [Fintype κ] (b : Module.Basis κ R M) :
    ∀ {k : ℕ}, Fintype.card κ < k → (augIdeal R M) ^ k = ⊥
  | 0, hk => by omega
  | k + 1, hk => by
    rw [augIdeal_pow_succ_eq_iSup_exteriorPower, iSup_eq_bot]
    exact fun p ↦ exteriorPower_eq_bot_of_card_lt b (by omega)

/-- **Nilpotency of the augmentation ideal** for a finite free module. -/
theorem augIdeal_pow_eq_bot_of_finrank_lt [Module.Free R M] [Module.Finite R M] :
    ∀ {k : ℕ}, Module.finrank R M < k → (augIdeal R M) ^ k = ⊥
  | 0, hk => by omega
  | k + 1, hk => by
    rw [augIdeal_pow_succ_eq_iSup_exteriorPower, iSup_eq_bot]
    exact fun p ↦ exteriorPower_eq_bot_of_finrank_lt (by omega)

private lemma list_prod_ι_mem_exteriorPower (l : List M) :
    (l.map (ι R)).prod ∈ ⋀[R]^l.length M := by
  induction l with
  | nil => rw [List.map_nil, List.prod_nil, List.length_nil]; exact SetLike.one_mem_graded _
  | cons v l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, Nat.add_comm]
    exact SetLike.mul_mem_graded (ι_mem_exteriorPower_one v) ih

/-- **List-product nilpotency** for a finite basis. -/
theorem list_prod_ι_eq_zero_of_card_lt {κ : Type*} [Fintype κ] (b : Module.Basis κ R M)
    {l : List M} (hl : Fintype.card κ < l.length) : (l.map (ι R)).prod = 0 := by
  have h := list_prod_ι_mem_exteriorPower (R := R) l
  rwa [exteriorPower_eq_bot_of_card_lt b hl, Submodule.mem_bot] at h

/-- **List-product nilpotency** for a finite free module. -/
theorem list_prod_ι_eq_zero_of_finrank_lt [Module.Free R M] [Module.Finite R M]
    {l : List M} (hl : Module.finrank R M < l.length) : (l.map (ι R)).prod = 0 := by
  have h := list_prod_ι_mem_exteriorPower (R := R) l
  rwa [exteriorPower_eq_bot_of_finrank_lt hl, Submodule.mem_bot] at h

end AugIdeal
end ExteriorAlgebra

namespace Module.Basis
section Socle

variable {R M κ : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Fintype κ] [LinearOrder κ] (b : Module.Basis κ R M)

/-- **Socle characterization on basis generators**: `∀ i, ι R (b i) * x = 0` iff
`x ∈ Submodule.span R {b.ExteriorAlgebra Finset.univ}`. -/
theorem forall_ι_basis_mul_eq_zero_iff (x : _root_.ExteriorAlgebra R M) :
    (∀ i : κ, _root_.ExteriorAlgebra.ι R (b i) * x = 0) ↔
      x ∈ Submodule.span R {b.ExteriorAlgebra Finset.univ} := by
  classical
  refine ⟨fun hx ↦ ?_, fun hx i ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [mul_smul_comm, TauCeti.ExteriorAlgebra.ι_mul_basis, ite_eq_left (Finset.mem_univ i),
      smul_zero]⟩
  have hcoord : ∀ S : Finset κ, S ≠ Finset.univ → b.ExteriorAlgebra.repr x S = 0 := by
    intro S hS
    obtain ⟨i, hiS⟩ : ∃ i : κ, i ∉ S := by
      by_contra h; push Not at h; exact hS (Finset.eq_univ_iff_forall.mpr h)
    have h0 := congrArg (b.ExteriorAlgebra.coord (insert i S)) (hx i)
    rw [map_zero] at h0; nth_rw 1 [← b.ExteriorAlgebra.sum_repr x] at h0
    rw [Finset.mul_sum, map_sum,
      Finset.sum_eq_single S (fun T _ hTS ↦ by
        rw [mul_smul_comm, TauCeti.ExteriorAlgebra.ι_mul_basis]
        split_ifs with hiT; · simp
        · have hne_ins : insert i T ≠ insert i S := fun heq ↦ hTS <| by
            have her := congrArg (fun U : Finset κ ↦ U.erase i) heq
            rwa [Finset.erase_insert hiT, Finset.erase_insert hiS] at her
          rw [Units.smul_def, map_smul, map_zsmul, Module.Basis.coord_apply,
            Module.Basis.repr_self, Finsupp.single_eq_of_ne hne_ins.symm, smul_zero, smul_zero])
        (fun h ↦ (h (Finset.mem_univ S)).elim),
      mul_smul_comm, TauCeti.ExteriorAlgebra.ι_mul_basis, ite_eq_right hiS,
      Units.smul_def, map_smul, map_zsmul, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same, smul_eq_mul] at h0
    rcases Int.units_eq_one_or (TauCeti.ExteriorAlgebra.basisEraseSign i (insert i S)) with
      hu | hu <;> rw [hu] at h0
    · rwa [Units.val_one, one_zsmul, mul_one] at h0
    · rwa [Units.val_neg, Units.val_one, neg_smul, one_zsmul, mul_neg, mul_one, neg_eq_zero] at h0
  have hrepr : x = b.ExteriorAlgebra.repr x Finset.univ • b.ExteriorAlgebra Finset.univ := by
    apply b.ExteriorAlgebra.repr.injective; ext T
    rw [map_smul, Module.Basis.repr_self, smul_apply, smul_eq_mul]
    by_cases hT : T = Finset.univ; · subst hT; simp
    · rw [hcoord T hT, Finsupp.single_eq_of_ne hT, mul_zero]
  rw [hrepr]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

/-- **Socle characterization on all degree-`1` generators**. -/
theorem forall_ι_mul_eq_zero_iff (x : _root_.ExteriorAlgebra R M) :
    (∀ v : M, _root_.ExteriorAlgebra.ι R v * x = 0) ↔
      x ∈ Submodule.span R {b.ExteriorAlgebra Finset.univ} := by
  refine ⟨fun h ↦ (b.forall_ι_basis_mul_eq_zero_iff x).mp (fun i ↦ h (b i)),
    fun hx v ↦ ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
  rw [mul_smul_comm, (b.ι_mul_exteriorAlgebra_eq_zero_iff Finset.univ v).mpr (by simp [b.span_eq]),
    smul_zero]

/-- Scalar-multiple form of the socle characterization. -/
theorem forall_ι_mul_eq_zero_iff_exists_smul (x : _root_.ExteriorAlgebra R M) :
    (∀ v : M, _root_.ExteriorAlgebra.ι R v * x = 0) ↔
      ∃ c : R, x = c • b.ExteriorAlgebra Finset.univ := by
  rw [b.forall_ι_mul_eq_zero_iff, Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩, fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩⟩

/-- **Augmentation-ideal socle characterization**. -/
theorem forall_augIdeal_mul_eq_zero_iff (x : _root_.ExteriorAlgebra R M) :
    (∀ a ∈ _root_.ExteriorAlgebra.augIdeal R M, a * x = 0) ↔
      x ∈ Submodule.span R {b.ExteriorAlgebra Finset.univ} := by
  refine ⟨fun h ↦ (b.forall_ι_mul_eq_zero_iff x).mp
    (fun v ↦ h (_root_.ExteriorAlgebra.ι R v) (_root_.ExteriorAlgebra.ι_mem_augIdeal v)),
    fun hx a ha ↦ ?_⟩
  rw [_root_.ExteriorAlgebra.augIdeal_eq_iSup_exteriorPower] at ha
  have hle : (⨆ p : ℕ, ⋀[R]^(p + 1) M) ≤ LinearMap.ker (LinearMap.mulRight R x) :=
    iSup_le fun p ↦ by
      rw [_root_.ExteriorAlgebra.exteriorPower, pow_succ]
      exact Submodule.mul_le.mpr fun u _ w ⟨v, hv⟩ ↦ by
        rw [← hv, LinearMap.mem_ker, LinearMap.mulRight_apply, mul_assoc,
          (b.forall_ι_mul_eq_zero_iff x).mpr hx v, mul_zero]
  exact LinearMap.mem_ker.mp (hle ha)

end Socle
end Module.Basis

namespace ExteriorAlgebra
section SignAut
variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
/-- The **sign-inversion algebra automorphism** of `ExteriorAlgebra R M` (`ι R v ↦ -ι R v`). -/
def signAut : ExteriorAlgebra R M ≃ₐ[R] ExteriorAlgebra R M :=
  AlgEquiv.ofAlgHom (map (-LinearMap.id)) (map (-LinearMap.id)) (by ext v; simp) (by ext v; simp)

/-- `ExteriorAlgebra.signAut` sends every generator `ι R v` to `-ι R v`. -/
@[simp, grind =] theorem signAut_ι (v : M) :
    signAut R M (ι R v) = -ι R v := by simp [signAut]

/-- `ExteriorAlgebra.signAut` is self-inverse. -/
@[simp, grind =] theorem signAut_symm : (signAut R M).symm = signAut R M := rfl

/-- `ExteriorAlgebra.signAut` is an involution. -/
@[simp, grind =] theorem signAut_signAut (x : ExteriorAlgebra R M) :
    signAut R M (signAut R M x) = x := (signAut R M).symm_apply_apply x

/-- `ExteriorAlgebra.signAut` agrees pointwise with `CliffordAlgebra.involute`. -/
theorem signAut_eq_involute (x : ExteriorAlgebra R M) :
    signAut R M x = involute (Q := (0 : QuadraticForm R M)) x :=
  AlgHom.congr_fun (by apply CliffordAlgebra.hom_ext; ext v; simp :
    (signAut R M).toAlgHom = involute (Q := (0 : QuadraticForm R M))) x
variable {R M}
/-- On `⋀[R]^p M`, `ExteriorAlgebra.signAut` scales by `(-1 : R) ^ p`. -/
theorem signAut_of_mem_exteriorPower {p : ℕ} {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^p M) :
    signAut R M x = (-1 : R) ^ p • x := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r => rw [AlgEquiv.commutes, pow_zero, one_smul]
  | add a b _ _ _ iha ihb => rw [map_add, iha, ihb, smul_add]
  | mem_mul m hm k u _ ih =>
    obtain ⟨v, rfl⟩ := hm
    rw [map_mul, signAut_ι, ih, neg_mul, mul_smul_comm, ← neg_smul, pow_succ', neg_one_mul]

/-- `ExteriorAlgebra.signAut` preserves every homogeneous exterior power `⋀[R]^p M`. -/
theorem signAut_mem_exteriorPower {p : ℕ} {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^p M) :
    signAut R M x ∈ ⋀[R]^p M := by
  rw [signAut_of_mem_exteriorPower hx]; exact Submodule.smul_mem _ _ hx

private lemma moduleFree_compHom_of_ringEquiv {A N : Type*} [Ring A] [AddCommGroup N]
    [Module A N] [Module.Free A N] (φ : A ≃+* A) :
    @Module.Free A N _ _ (Module.compHom N φ.toRingHom) := by
  let b := Module.Free.chooseBasis A N
  let κ := Module.Free.ChooseBasisIndex A N
  let reprFun (x : N) : κ →₀ A := (b.repr x).mapRange φ.symm (map_zero φ.symm)
  have hadd (x y : N) : reprFun (x + y) = reprFun x + reprFun y := by
    ext k; simp [reprFun, map_add]
  have hsmul (r : A) (x : N) : reprFun (φ r • x) = r • reprFun x := by
    ext k; simp [reprFun, smul_apply, smul_eq_mul, map_mul, φ.symm_apply_apply]
  let invFun (f : κ →₀ A) : N := b.repr.symm (f.mapRange φ (map_zero φ))
  have hleft (x : N) : invFun (reprFun x) = x := by
    have h1 : (reprFun x).mapRange φ (map_zero φ) = b.repr x := by ext k; simp [reprFun]
    dsimp only [invFun]; rw [h1, LinearEquiv.symm_apply_apply]
  have hright (f : κ →₀ A) : reprFun (invFun f) = f := by ext k; simp [reprFun, invFun]
  let inst₂ : Module A N := Module.compHom N φ.toRingHom
  let eRepr : @LinearEquiv _ _ _ _ (RingHom.id _) (RingHom.id _) _ _
      N (κ →₀ A) _ _ inst₂ inferInstance :=
    @LinearEquiv.mk _ _ _ _ (RingHom.id _) (RingHom.id _) _ _
      N (κ →₀ A) _ _ inst₂ inferInstance
      (@LinearMap.mk _ _ _ _ (RingHom.id _) N (κ →₀ A) _ _ inst₂ inferInstance
        ⟨reprFun, hadd⟩ hsmul)
      invFun hleft hright
  exact @Module.Free.of_basis _ _ _ _ inst₂ κ (@Module.Basis.ofRepr _ _ _ _ _ inst₂ eRepr)

/-- Restriction of scalars along `ExteriorAlgebra.signAut` preserves freeness. -/
theorem moduleFree_compHom_signAut_iff {N : Type*} [AddCommGroup N]
    [inst : Module (ExteriorAlgebra R M) N] :
    Module.Free (ExteriorAlgebra R M) N ↔
      @Module.Free (ExteriorAlgebra R M) N _ _ (Module.compHom N (signAut R M).toRingHom) := by
  refine ⟨fun h ↦ @moduleFree_compHom_of_ringEquiv _ N _ _ inst h (signAut R M).toRingEquiv,
    fun h ↦ ?_⟩
  have h2 := @moduleFree_compHom_of_ringEquiv _ N _ _
    (Module.compHom N (signAut R M).toRingHom) h (signAut R M).symm.toRingEquiv
  have hinst : @Module.compHom (ExteriorAlgebra R M) (ExteriorAlgebra R M) N _ _
      (Module.compHom N (signAut R M).toRingHom) _ (signAut R M).symm.toRingHom = inst := by
    ext r x; change (signAut R M) ((signAut R M).symm r) • x = r • x
    rw [AlgEquiv.apply_symm_apply]
  rwa [hinst] at h2
end SignAut

section SplitFree
/-- Canonical left `ExteriorAlgebra R V`-linear isomorphism
`ExteriorAlgebra R V ⊗[R] ExteriorAlgebra R C ≃ₗ ExteriorAlgebra R (V × C)`. -/
noncomputable def prodTensorLinearEquiv (R V C : Type*) [CommRing R]
    [AddCommGroup V] [Module R V] [AddCommGroup C] [Module R C] :
    @LinearEquiv (ExteriorAlgebra R V) (ExteriorAlgebra R V) _ _
      (RingHom.id _) (RingHom.id _) _ _
      (ExteriorAlgebra R V ⊗[R] ExteriorAlgebra R C) (ExteriorAlgebra R (V × C)) _ _ _
      (Module.compHom (ExteriorAlgebra R (V × C)) (map (LinearMap.inl R V C)).toRingHom) := by
  let eR : ExteriorAlgebra R V ⊗[R] ExteriorAlgebra R C ≃ₗ[R] ExteriorAlgebra R (V × C) :=
    (GradedTensorProduct.of R (fun i : ℕ ↦ ⋀[R]^i V) (fun i : ℕ ↦ ⋀[R]^i C)).trans
      (prodEquivTensor R V C).symm.toLinearEquiv
  let : Module (ExteriorAlgebra R V) (ExteriorAlgebra R (V × C)) :=
    Module.compHom (ExteriorAlgebra R (V × C)) (map (LinearMap.inl R V C)).toRingHom
  refine
    { toFun := eR, invFun := eR.symm, left_inv := eR.left_inv, right_inv := eR.right_inv,
      map_add' := eR.map_add, map_smul' := fun r t ↦ ?_ }
  induction t with
  | tmul a b =>
    change (prodEquivTensor R V C).symm ((r * a) ᵍ⊗ₜ[R] b) =
      map (LinearMap.inl R V C) r * (prodEquivTensor R V C).symm (a ᵍ⊗ₜ[R] b)
    rw [prodEquivTensor_symm_tmul, prodEquivTensor_symm_tmul, map_mul, mul_assoc]
  | add t₁ t₂ ih₁ ih₂ =>
    simp only [smul_add, map_add, RingHom.id_apply] at ih₁ ih₂ ⊢; rw [ih₁, ih₂]

/-- Pointwise formula for `ExteriorAlgebra.prodTensorLinearEquiv` on pure tensors. -/
@[simp, grind =] theorem prodTensorLinearEquiv_tmul {R V C : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] [AddCommGroup C] [Module R C]
    (a : ExteriorAlgebra R V) (b : ExteriorAlgebra R C) :
    prodTensorLinearEquiv R V C (a ⊗ₜ[R] b) =
      map (LinearMap.inl R V C) a * map (LinearMap.inr R V C) b := rfl

/-- If `C` is a free `R`-module, `ExteriorAlgebra R (V × C)` is free over `ExteriorAlgebra R V`. -/
theorem moduleFree_prod_inl (R V C : Type*) [CommRing R]
    [AddCommGroup V] [Module R V] [AddCommGroup C] [Module R C] [Module.Free R C] :
    @Module.Free (ExteriorAlgebra R V) (ExteriorAlgebra R (V × C)) _ _
      (Module.compHom (ExteriorAlgebra R (V × C)) (map (LinearMap.inl R V C)).toRingHom) := by
  let : Module (ExteriorAlgebra R V) (ExteriorAlgebra R (V × C)) :=
    Module.compHom (ExteriorAlgebra R (V × C)) (map (LinearMap.inl R V C)).toRingHom
  have : Module.Free (ExteriorAlgebra R V) (ExteriorAlgebra R V ⊗[R] ExteriorAlgebra R C) :=
    .of_basis (Algebra.TensorProduct.basis (ExteriorAlgebra R V)
      (Module.Free.chooseBasis R (ExteriorAlgebra R C)))
  exact Module.Free.of_equiv (prodTensorLinearEquiv R V C)

/-- If `e : (V × C) ≃ₗ[R] W` with `C` free over `R`, `ExteriorAlgebra R W` is free over
`ExteriorAlgebra R V` along `e ∘ inl`. -/
theorem moduleFree_of_linearEquiv_prod {R V C W : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] [AddCommGroup C] [Module R C]
    [AddCommGroup W] [Module R W] [Module.Free R C] (e : (V × C) ≃ₗ[R] W) :
    @Module.Free (ExteriorAlgebra R V) (ExteriorAlgebra R W) _ _
      (Module.compHom (ExteriorAlgebra R W)
        (map (e.toLinearMap ∘ₗ LinearMap.inl R V C)).toRingHom) := by
  let : Module (ExteriorAlgebra R V) (ExteriorAlgebra R (V × C)) :=
    Module.compHom (ExteriorAlgebra R (V × C)) (map (LinearMap.inl R V C)).toRingHom
  let : Module (ExteriorAlgebra R V) (ExteriorAlgebra R W) :=
    Module.compHom (ExteriorAlgebra R W) (map (e.toLinearMap ∘ₗ LinearMap.inl R V C)).toRingHom
  have : Module.Free (ExteriorAlgebra R V) (ExteriorAlgebra R (V × C)) := moduleFree_prod_inl R V C
  let eAlg : ExteriorAlgebra R (V × C) ≃ₐ[R] ExteriorAlgebra R W :=
    AlgEquiv.ofAlgHom (map e.toLinearMap) (map e.symm.toLinearMap)
      (by apply hom_ext; ext w; simp) (by apply hom_ext; ext <;> simp)
  let eLin : ExteriorAlgebra R (V × C) ≃ₗ[ExteriorAlgebra R V] ExteriorAlgebra R W :=
    { toFun := eAlg, invFun := eAlg.symm, left_inv := eAlg.left_inv, right_inv := eAlg.right_inv,
      map_add' := eAlg.map_add, map_smul' := fun r x ↦ by
        change map e.toLinearMap (map (LinearMap.inl R V C) r * x) =
          map (e.toLinearMap ∘ₗ LinearMap.inl R V C) r * map e.toLinearMap x
        rw [map_mul, ← AlgHom.comp_apply, map_comp_map] }
  exact Module.Free.of_equiv eLin

/-- **Freeness over a subalgebra for any `k`-linear injection**: over a field `k`, if
`f : V →ₗ[k] W` is injective, `ExteriorAlgebra k W` is free over `ExteriorAlgebra k V`. -/
theorem moduleFree_of_injective {k V W : Type*} [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (f : V →ₗ[k] W) (hf : Function.Injective f) :
    @Module.Free (ExteriorAlgebra k V) (ExteriorAlgebra k W) _ _
      (Module.compHom (ExteriorAlgebra k W) (map f).toRingHom) := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range f)
  let e : (V × C) ≃ₗ[k] W :=
    (LinearEquiv.prodCongr (LinearEquiv.ofInjective f hf) (LinearEquiv.refl k C)).trans
      (Submodule.prodEquivOfIsCompl _ _ hC)
  have he : e.toLinearMap ∘ₗ LinearMap.inl k V C = f := by ext v; simp [e]
  rw [← he]; exact moduleFree_of_linearEquiv_prod e
end SplitFree

/-! ### 3. Degree-`-1` Graded Exterior Modules, Degree Bounds, and Graded Duals -/
section DegreePredicates
variable {M U W Z : ℤ → Type*} [∀ i, AddCommMonoid (M i)]
  [∀ i, AddCommMonoid (U i)] [∀ i, AddCommMonoid (W i)] [∀ i, AddCommMonoid (Z i)]
/-- An element `x : ⨁ i : ℤ, M i` lies in **homogeneous degree `d : ℤ`** if `x j = 0` for
all `j ≠ d`. -/
def IsInDegree (d : ℤ) (x : ⨁ i : ℤ, M i) : Prop := ∀ j : ℤ, j ≠ d → x j = 0

/-- Characterization of `ExteriorAlgebra.IsInDegree` by vanishing off degree `d`. -/
@[grind =] theorem isInDegree_iff {d : ℤ} {x : ⨁ i : ℤ, M i} :
    IsInDegree d x ↔ ∀ j : ℤ, j ≠ d → x j = 0 := Iff.rfl

/-- An element `x : ⨁ i : ℤ, M i` lies in degree `d` iff `x = DirectSum.of M d (x d)`. -/
theorem isInDegree_iff_eq_of {d : ℤ} {x : ⨁ i : ℤ, M i} :
    IsInDegree d x ↔ x = DirectSum.of M d (x d) :=
  ⟨fun hx ↦ DFinsupp.ext fun j ↦ by
    by_cases h : j = d; · subst h; simp
    · rw [hx j h, DirectSum.of_eq_of_ne d j (x d) h],
   fun hx j hj ↦ by rw [hx, DirectSum.of_eq_of_ne d j (x d) hj]⟩

/-- Zero lies in every homogeneous degree `d : ℤ`. -/
@[simp] theorem isInDegree_zero (d : ℤ) : IsInDegree (M := M) d 0 := fun _ _ ↦ rfl

/-- Every summand injection `DirectSum.of M d m` lies in degree `d`. -/
@[simp] theorem isInDegree_of (d : ℤ) (m : M d) : IsInDegree d (DirectSum.of M d m) :=
  fun j hj ↦ DirectSum.of_eq_of_ne d j m hj

/-- `IsInDegree d` is closed under addition. -/
theorem IsInDegree.add {d : ℤ} {x y : ⨁ i : ℤ, M i}
    (hx : IsInDegree d x) (hy : IsInDegree d y) :
    IsInDegree d (x + y) := fun j hj ↦ by simp [hx j hj, hy j hj]

/-- `IsInDegree d` is closed under degreewise scalar multiplication. -/
theorem IsInDegree.smul {S : Type*} [Semiring S] [∀ i, Module S (M i)]
    {d : ℤ} {x : ⨁ i : ℤ, M i} (hx : IsInDegree d x) (s : S) :
    IsInDegree d (s • x) := fun j hj ↦ by rw [DirectSum.smul_apply, hx j hj, smul_zero]

/-- A map `f` has **homogeneous degree shift `d : ℤ`** if it maps every `U i` into degree
`i + d`. -/
def IsHomogeneousDegreeShift (f : (⨁ i : ℤ, U i) → (⨁ i : ℤ, W i)) (d : ℤ) : Prop :=
  ∀ (i : ℤ) (u : U i), IsInDegree (i + d) (f (DirectSum.of U i u))

/-- Unfolding of `ExteriorAlgebra.IsHomogeneousDegreeShift`. -/
@[grind =] theorem isHomogeneousDegreeShift_iff
    {f : (⨁ i : ℤ, U i) → (⨁ i : ℤ, W i)} {d : ℤ} :
    IsHomogeneousDegreeShift f d ↔
      ∀ (i : ℤ) (u : U i), IsInDegree (i + d) (f (DirectSum.of U i u)) := Iff.rfl

/-- The zero map has every homogeneous degree shift `d : ℤ`. -/
@[simp] theorem isHomogeneousDegreeShift_zero (d : ℤ) :
    IsHomogeneousDegreeShift (fun _ : ⨁ i : ℤ, U i ↦ (0 : ⨁ i : ℤ, W i)) d :=
  fun _ _ ↦ isInDegree_zero _

/-- A map with homogeneous degree shift `d` sends degree `i` into degree `i + d`. -/
theorem IsHomogeneousDegreeShift.isInDegree_apply
    {f : (⨁ i : ℤ, U i) → (⨁ i : ℤ, W i)} {d : ℤ} (hf : IsHomogeneousDegreeShift f d)
    {i : ℤ} {x : ⨁ i : ℤ, U i} (hx : IsInDegree i x) :
    IsInDegree (i + d) (f x) := by rw [isInDegree_iff_eq_of.mp hx]; exact hf i (x i)

/-- Sum of maps with homogeneous degree shift `d` has homogeneous degree shift `d`. -/
theorem IsHomogeneousDegreeShift.add {f g : (⨁ i : ℤ, U i) → (⨁ i : ℤ, W i)} {d : ℤ}
    (hf : IsHomogeneousDegreeShift f d) (hg : IsHomogeneousDegreeShift g d) :
    IsHomogeneousDegreeShift (fun x ↦ f x + g x) d := fun i u ↦ IsInDegree.add (hf i u) (hg i u)

/-- Scalar multiple of a map with homogeneous degree shift `d` has homogeneous degree shift `d`. -/
theorem IsHomogeneousDegreeShift.smul {S : Type*} [Semiring S] [∀ i, Module S (W i)]
    {f : (⨁ i : ℤ, U i) → (⨁ i : ℤ, W i)} {d : ℤ}
    (hf : IsHomogeneousDegreeShift f d) (s : S) :
    IsHomogeneousDegreeShift (fun x ↦ s • f x) d := fun i u ↦ IsInDegree.smul (hf i u) s

/-- Composition of homogeneous maps adds their degree shifts. -/
theorem IsHomogeneousDegreeShift.comp {f : (⨁ i : ℤ, U i) → (⨁ i : ℤ, W i)}
    {g : (⨁ i : ℤ, W i) → (⨁ i : ℤ, Z i)} {d₁ d₂ : ℤ}
    (hf : IsHomogeneousDegreeShift f d₁) (hg : IsHomogeneousDegreeShift g d₂) :
    IsHomogeneousDegreeShift (g ∘ f) (d₁ + d₂) := fun i u ↦ by
  have h := hg.isInDegree_apply (hf i u); rwa [add_assoc] at h
end DegreePredicates

section DegreePredicatesGroup
variable {M : ℤ → Type*} [∀ i, AddCommGroup (M i)]
/-- `IsInDegree d` is closed under subtraction. -/
theorem IsInDegree.sub {d : ℤ} {x y : ⨁ i : ℤ, M i}
    (hx : IsInDegree d x) (hy : IsInDegree d y) :
    IsInDegree d (x - y) := fun j hj ↦ by rw [DFinsupp.sub_apply, hx j hj, hy j hj, sub_zero]

/-- `IsInDegree d` is closed under scaling by integer units `u : ℤˣ`. -/
theorem IsInDegree.units_zsmul {d : ℤ} {x : ⨁ i : ℤ, M i} (hx : IsInDegree d x) (u : ℤˣ) :
    IsInDegree d (u • x) := by
  rw [Units.smul_def]; exact fun j hj ↦ by rw [DirectSum.smul_apply, hx j hj, smul_zero]

end DegreePredicatesGroup

section GradedModules

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- A left `ExteriorAlgebra R V`-module structure on `⨁ i : ℤ, M i` is a **degree-`-1` graded
action** if every degree-`1` generator `ι R v` maps `M i` into `M (i - 1)`. -/
def IsNegOneGradedAction (M : ℤ → Type*) [∀ i, AddCommGroup (M i)]
    [Module (ExteriorAlgebra R V) (⨁ i : ℤ, M i)] : Prop :=
  ∀ (v : V) (i : ℤ) (m : M i), IsInDegree (i - 1) (ι R v • DirectSum.of M i m)

/-- Unfolding of `ExteriorAlgebra.IsNegOneGradedAction`. -/
@[grind =] theorem isNegOneGradedAction_iff (M : ℤ → Type*) [∀ i, AddCommGroup (M i)]
    [Module (ExteriorAlgebra R V) (⨁ i : ℤ, M i)] :
    IsNegOneGradedAction (R := R) (V := V) M ↔
      ∀ (v : V) (i : ℤ) (m : M i), IsInDegree (i - 1) (ι R v • DirectSum.of M i m) := Iff.rfl

section GradedActionOps
variable {M : ℤ → Type*} [∀ i, AddCommGroup (M i)]
  [Module (ExteriorAlgebra R V) (⨁ i : ℤ, M i)]

/-- Multiplying a degree-`d` element by `ι R v` lands in degree `d - 1`. -/
theorem IsNegOneGradedAction.smul_isInDegree (hM : IsNegOneGradedAction (R := R) (V := V) M)
    (v : V) {d : ℤ} {x : ⨁ i : ℤ, M i} (hx : IsInDegree d x) :
    IsInDegree (d - 1) (ι R v • x) := by rw [isInDegree_iff_eq_of.mp hx]; exact hM v d (x d)

/-- Multiplying a degree-`d` element by `a ∈ ⋀[R]^p V` lands in degree `d - p`. -/
theorem IsNegOneGradedAction.smul_of_mem_exteriorPower [∀ i, Module R (M i)]
    [IsScalarTower R (ExteriorAlgebra R V) (⨁ i : ℤ, M i)]
    (hM : IsNegOneGradedAction (R := R) (V := V) M) {p : ℕ} {a : ExteriorAlgebra R V}
    (ha : a ∈ ⋀[R]^p V) {d : ℤ} {x : ⨁ i : ℤ, M i} (hx : IsInDegree d x) :
    IsInDegree (d - (p : ℤ)) (a • x) := by
  induction ha using Submodule.pow_induction_on_left' with
  | algebraMap r => rw [algebraMap_smul, Nat.cast_zero, sub_zero]; exact IsInDegree.smul hx r
  | add u w k _ _ ihu ihw => rw [add_smul]; exact IsInDegree.add ihu ihw
  | mem_mul m hm k u _ ih =>
    obtain ⟨v, rfl⟩ := hm; rw [mul_smul]; have hstep := hM.smul_isInDegree v ih
    rwa [show d - (k : ℤ) - 1 = d - ((k + 1 : ℕ) : ℤ) by push_cast; ring] at hstep

end GradedActionOps

/-- **Graded socle existence**: every nonzero `ExteriorAlgebra R V`-linear map from a degree-`-1`
graded module sends some homogeneous element to a nonzero socle element. -/
theorem exists_graded_socle_of_ne_zero [Module.Free R V] [Module.Finite R V]
    {U : ℤ → Type*} [∀ i, AddCommGroup (U i)]
    [Module (ExteriorAlgebra R V) (⨁ i : ℤ, U i)]
    (hU : IsNegOneGradedAction (R := R) (V := V) U)
    {N : Type*} [AddCommGroup N] [Module (ExteriorAlgebra R V) N]
    {f : (⨁ i : ℤ, U i) →ₗ[ExteriorAlgebra R V] N} (hf : f ≠ 0) :
    ∃ (i : ℤ) (u : U i),
      f (DirectSum.of U i u) ≠ 0 ∧ ∀ v : V, ι R v • f (DirectSum.of U i u) = 0 := by
  have ⟨i₀, u₀, hu₀⟩ : ∃ (i : ℤ) (u : U i), f (DirectSum.of U i u) ≠ 0 := by
    by_contra h; push Not at h; apply hf; ext x
    exact DirectSum.induction_on x (by simp) (fun i u ↦ by simp [h i u])
      (fun _ _ ihx ihy ↦ by simp [ihx, ihy])
  suffices hstep : ∀ (k : ℕ) (i : ℤ) (u : U i),
      (∀ (l : List V), l.length = k → (l.map (ι R)).prod • f (DirectSum.of U i u) = 0) →
      f (DirectSum.of U i u) ≠ 0 → ∃ (i' : ℤ) (u' : U i'),
        f (DirectSum.of U i' u') ≠ 0 ∧ ∀ v : V, ι R v • f (DirectSum.of U i' u') = 0 from
    hstep (Module.finrank R V + 1) i₀ u₀ (fun l hl ↦ by
      rw [list_prod_ι_eq_zero_of_finrank_lt (R := R) (M := V) (by omega), zero_smul]) hu₀
  intro k; induction k with
  | zero =>
    intro i u hnil hne; have h0 := hnil [] rfl
    simp only [List.map_nil, List.prod_nil, one_smul] at h0; exact (hne h0).elim
  | succ k ih =>
    intro i u hnil hne
    by_cases hsoc : ∀ v : V, ι R v • f (DirectSum.of U i u) = 0
    · exact ⟨i, u, hne, hsoc⟩
    · push Not at hsoc; obtain ⟨v, _⟩ := hsoc
      set u₁ : U (i - 1) := (ι R v • DirectSum.of U i u) (i - 1)
      have hfu₁ : f (DirectSum.of U (i - 1) u₁) = ι R v • f (DirectSum.of U i u) := by
        rw [← isInDegree_iff_eq_of.mp (hU v i u), map_smul]
      refine ih (i - 1) u₁ (fun l hl ↦ ?_) (by rwa [hfu₁])
      rw [hfu₁, ← mul_smul, show (l.map (ι R)).prod * ι R v = ((l ++ [v]).map (ι R)).prod by
        simp [List.map_append, List.prod_append]]
      exact hnil (l ++ [v]) (by simp [hl])

/-- **Free-target graded degree bound**: if `U_i = 0` for `i < i_min` and `⨁ i, W i` has a
homogeneous free `ExteriorAlgebra R V`-basis of degrees `deg a ≤ h_max`, any nonzero
`ExteriorAlgebra R V`-linear map of degree shift `d` satisfies
`d ≤ h_max - Module.finrank R V - i_min`. -/
theorem degree_bound_of_nonzero_graded_hom [Module.Free R V] [Module.Finite R V]
    {U W : ℤ → Type*} [∀ i, AddCommGroup (U i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)]
    [Module (ExteriorAlgebra R V) (⨁ i : ℤ, U i)]
    [Module (ExteriorAlgebra R V) (⨁ i : ℤ, W i)]
    [IsScalarTower R (ExteriorAlgebra R V) (⨁ i : ℤ, W i)]
    (hU : IsNegOneGradedAction (R := R) (V := V) U)
    (hW : IsNegOneGradedAction (R := R) (V := V) W)
    {i_min h_max d : ℤ} (hU_low : ∀ i : ℤ, i < i_min → Subsingleton (U i))
    {α : Type*} (e : Module.Basis α (ExteriorAlgebra R V) (⨁ i : ℤ, W i))
    (deg : α → ℤ) (he : ∀ a : α, IsInDegree (deg a) (e a))
    (hmax : ∀ a : α, deg a ≤ h_max)
    {f : (⨁ i : ℤ, U i) →ₗ[ExteriorAlgebra R V] (⨁ i : ℤ, W i)}
    (hf : f ≠ 0) (hshift : IsHomogeneousDegreeShift f d) :
    d ≤ h_max - (Module.finrank R V : ℤ) - i_min := by
  classical
  have : Nontrivial R := by
    by_contra hnot; rw [not_nontrivial_iff_subsingleton] at hnot
    have : Subsingleton (ExteriorAlgebra R V) := Module.subsingleton R _
    have : Subsingleton (⨁ i : ℤ, W i) := Module.subsingleton (ExteriorAlgebra R V) _
    exact hf (Subsingleton.elim _ _)
  obtain ⟨i, u, hy_ne, hy_soc⟩ := exists_graded_socle_of_ne_zero hU hf
  set y : ⨁ j : ℤ, W j := f (DirectSum.of U i u)
  have hi_ge : i_min ≤ i := by
    by_contra hlt; push Not at hlt; have : Subsingleton (U i) := hU_low i hlt
    exact hy_ne (by simp [y, Subsingleton.elim u 0])
  let b := Module.Free.chooseBasis R V
  have : Finite (Module.Free.ChooseBasisIndex R V) := Module.Finite.finite_basis b
  cases nonempty_fintype (Module.Free.ChooseBasisIndex R V)
  let : LinearOrder (Module.Free.ChooseBasisIndex R V) :=
    LinearOrder.lift' _ (Fintype.equivFin (Module.Free.ChooseBasisIndex R V)).injective
  have hrank : Fintype.card (Module.Free.ChooseBasisIndex R V) = Module.finrank R V :=
    (Module.finrank_eq_card_basis b).symm
  have hcoeff_top : ∀ a : α, e.repr y a ∈ ⋀[R]^(Module.finrank R V) V := fun a ↦ by
    have hsoc_a : ∀ v : V, ι R v * e.repr y a = 0 := fun v ↦ by
      have h0 := congrArg (fun z ↦ e.repr z a) (hy_soc v)
      simpa only [map_smul, smul_apply, smul_eq_mul, map_zero, zero_apply] using h0
    obtain ⟨c, hc⟩ := (b.forall_ι_mul_eq_zero_iff_exists_smul (e.repr y a)).mp hsoc_a
    rw [hc]; refine Submodule.smul_mem _ c ?_
    rw [← hrank, ← Finset.card_univ, basis_apply]; exact ιMulti_range R _ ⟨_, rfl⟩
  have hid_le : i + d ≤ h_max - (Module.finrank R V : ℤ) := by
    by_contra hgt; push Not at hgt
    have hy_comp : y (i + d) = 0 := by
      have hsum : y = ∑ a ∈ (e.repr y).support, (e.repr y a) • e a := by
        simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using
          (e.linearCombination_repr y).symm
      rw [hsum]; change DirectSum.component R ℤ W (i + d) _ = 0; rw [map_sum]
      exact Finset.sum_eq_zero fun a _ ↦
        hW.smul_of_mem_exteriorPower (hcoeff_top a) (he a) (i + d) (by have := hmax a; omega)
    have hy_deg : IsInDegree (i + d) y := hshift i u
    exact hy_ne (by rw [isInDegree_iff_eq_of.mp hy_deg, hy_comp, map_zero])
  omega

end GradedModules

/-! #### Graded Duals of Free Graded Exterior Modules -/

private lemma ea_smul_comm {R V N : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup N] [Module R N] [Module (ExteriorAlgebra R V) N]
    [IsScalarTower R (ExteriorAlgebra R V) N] (a : ExteriorAlgebra R V) (r : R) (x : N) :
    a • (r • x) = r • (a • x) := by
  rw [← algebraMap_smul (ExteriorAlgebra R V) r, ← mul_smul, ← Algebra.commutes,
    mul_smul, algebraMap_smul]

section GradedDual

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {M : ℤ → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]

/-- Canonical degreewise evaluation pairing between `⨁ j : ℤ, Module.Dual R (M (-j))` and
`⨁ i : ℤ, M i`. -/
noncomputable def gradedDualEval :
    (⨁ j : ℤ, Module.Dual R (M (-j))) →ₗ[R] (⨁ i : ℤ, M i) →ₗ[R] R :=
  DirectSum.toModule R ℤ _ fun j ↦
    { toFun φ := φ.comp (DirectSum.component R ℤ M (-j))
      map_add' _ _ := LinearMap.ext fun _ ↦ rfl
      map_smul' _ _ := LinearMap.ext fun _ ↦ rfl }

/-- Evaluation of `ExteriorAlgebra.gradedDualEval` on `DirectSum.of _ j φ`. -/
@[simp, grind =] theorem gradedDualEval_of
    (j : ℤ) (φ : Module.Dual R (M (-j))) (x : ⨁ i : ℤ, M i) :
    gradedDualEval (R := R) (DirectSum.of (fun k ↦ Module.Dual R (M (-k))) j φ) x =
      φ (x (-j)) := by rw [← DirectSum.lof_eq_of R, gradedDualEval, DirectSum.toModule_lof]; rfl

/-- Evaluation of `ExteriorAlgebra.gradedDualEval` on `DirectSum.of M (-j) m` recovers `ψ j m`. -/
@[simp, grind =] theorem gradedDualEval_apply_of_neg
    (ψ : ⨁ j : ℤ, Module.Dual R (M (-j))) (j : ℤ) (m : M (-j)) :
    gradedDualEval (R := R) ψ (DirectSum.of M (-j) m) = ψ j m := by
  refine DirectSum.induction_on ψ (by simp) (fun k φ ↦ ?_)
    (fun _ _ ihu ihv ↦ by simp [ihu, ihv])
  rw [gradedDualEval_of]; by_cases hkj : k = j
  · subst hkj; simp
  · rw [DirectSum.of_eq_of_ne (-j) (-k) m (fun h ↦ hkj (neg_inj.mp h)), map_zero,
      DirectSum.of_eq_of_ne (β := fun n ↦ Module.Dual R (M (-n))) k j φ (Ne.symm hkj),
      LinearMap.zero_apply]

/-- `ExteriorAlgebra.gradedDualEval` is injective in its first argument. -/
theorem gradedDualEval_injective :
    Function.Injective (gradedDualEval (R := R) (M := M)) := fun ψ₁ ψ₂ h ↦ by
  ext j m
  simpa only [gradedDualEval_apply_of_neg] using LinearMap.congr_fun h (DirectSum.of M (-j) m)

variable [Module (ExteriorAlgebra R V) (⨁ i : ℤ, M i)]
  [IsScalarTower R (ExteriorAlgebra R V) (⨁ i : ℤ, M i)]

/-- The universal `R`-algebra homomorphism giving the **graded dual `ExteriorAlgebra R V`-action**
on `⨁ j : ℤ, Module.Dual R (M (-j))`. -/
@[no_expose] noncomputable def gradedDualActionAlgHom
    (hM : IsNegOneGradedAction (R := R) (V := V) M) :
    ExteriorAlgebra R V →ₐ[R] Module.End R (⨁ j : ℤ, Module.Dual R (M (-j))) :=
  let step (v : V) (j : ℤ) : Module.Dual R (M (-j)) →ₗ[R] Module.Dual R (M (-(j - 1))) :=
    { toFun φ :=
        { toFun m := φ ((ι R v • DirectSum.of M (-(j - 1)) m) (-j))
          map_add' _ _ := by simp [smul_add]
          map_smul' r m := by
            rw [RingHom.id_apply, ← DirectSum.lof_eq_of R, map_smul, DirectSum.lof_eq_of,
              ea_smul_comm, DirectSum.smul_apply, map_smul] }
      map_add' _ _ := LinearMap.ext fun _ ↦ rfl
      map_smul' _ _ := LinearMap.ext fun _ ↦ rfl }
  let gen : V →ₗ[R] Module.End R (⨁ j : ℤ, Module.Dual R (M (-j))) :=
    { toFun v := DirectSum.toModule R ℤ _ fun j ↦
        (DirectSum.lof R ℤ (fun k ↦ Module.Dual R (M (-k))) (j - 1)).comp (step v j)
      map_add' v₁ v₂ := DirectSum.linearMap_ext R fun j ↦ LinearMap.ext fun φ ↦ by
        simp only [LinearMap.comp_apply, LinearMap.add_apply, DirectSum.toModule_lof, ← map_add]
        congr 1; exact LinearMap.ext fun m ↦ by simp [step, map_add, add_smul]
      map_smul' r v := DirectSum.linearMap_ext R fun j ↦ LinearMap.ext fun φ ↦ by
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, RingHom.id_apply,
          DirectSum.toModule_lof, ← map_smul]
        congr 1; exact LinearMap.ext fun m ↦ by
          simp only [step, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
            smul_assoc, DirectSum.smul_apply, smul_eq_mul] }
  lift R ⟨gen, fun v ↦ DirectSum.linearMap_ext R fun j ↦ LinearMap.ext fun φ ↦ by
    simp only [mul_apply_eq_comp, LinearMap.comp_apply, LinearMap.zero_apply, gen,
      LinearMap.coe_mk, AddHom.coe_mk, DirectSum.toModule_lof]
    refine Eq.trans ?_
      (map_zero (DirectSum.lof R ℤ (fun k ↦ Module.Dual R (M (-k))) (j - 1 - 1)))
    congr 1; refine LinearMap.ext fun m ↦ ?_
    change φ ((ι R v • DirectSum.of M (-(j - 1))
      ((ι R v • DirectSum.of M (-(j - 1 - 1)) m) (-(j - 1)))) (-j)) = 0
    have hdeg : ι R v • DirectSum.of M (-(j - 1 - 1)) m =
        DirectSum.of M (-(j - 1)) ((ι R v • DirectSum.of M (-(j - 1 - 1)) m) (-(j - 1))) := by
      have h := hM v (-(j - 1 - 1)) m
      rw [show -(j - 1 - 1) - 1 = -(j - 1) by ring] at h; exact isInDegree_iff_eq_of.mp h
    rw [← hdeg, ← mul_smul, ι_sq_zero, zero_smul, DirectSum.zero_apply, map_zero]⟩

/-- Componentwise action of `ι R v` under `ExteriorAlgebra.gradedDualActionAlgHom`. -/
@[simp, grind =] theorem gradedDualActionAlgHom_ι_of_apply
    (hM : IsNegOneGradedAction (R := R) (V := V) M) (v : V) (j : ℤ)
    (φ : Module.Dual R (M (-j))) (m : M (-(j - 1))) :
    (gradedDualActionAlgHom hM (ι R v)
      (DirectSum.of (fun k ↦ Module.Dual R (M (-k))) j φ)) (j - 1) m =
      φ ((ι R v • DirectSum.of M (-(j - 1)) m) (-j)) := by
  rw [← DirectSum.lof_eq_of R, gradedDualActionAlgHom, lift_ι_apply]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, DirectSum.toModule_lof, LinearMap.comp_apply]
  simp [DirectSum.lof_eq_of]

/-- `gradedDualActionAlgHom hM (ι R v)` maps degree `j` into degree `j - 1`. -/
theorem gradedDualActionAlgHom_ι_of_isInDegree (hM : IsNegOneGradedAction (R := R) (V := V) M)
    (v : V) (j : ℤ) (φ : Module.Dual R (M (-j))) :
    IsInDegree (j - 1) (gradedDualActionAlgHom hM (ι R v)
      (DirectSum.of (fun k ↦ Module.Dual R (M (-k))) j φ)) := by
  rw [← DirectSum.lof_eq_of R, gradedDualActionAlgHom, lift_ι_apply]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, DirectSum.toModule_lof, LinearMap.comp_apply]
  rw [DirectSum.lof_eq_of]; exact isInDegree_of (j - 1) _

/-- **Reverse-adjointness of `gradedDualActionAlgHom`**:
`gradedDualEval (gradedDualActionAlgHom hM a ψ) x = gradedDualEval ψ (reverse a • x)`. -/
theorem gradedDualEval_gradedDualActionAlgHom (hM : IsNegOneGradedAction (R := R) (V := V) M)
    (a : ExteriorAlgebra R V) (ψ : ⨁ j : ℤ, Module.Dual R (M (-j))) (x : ⨁ i : ℤ, M i) :
    gradedDualEval (R := R) (gradedDualActionAlgHom hM a ψ) x =
      gradedDualEval (R := R) ψ (reverse (Q := (0 : QuadraticForm R V)) a • x) := by
  induction a using CliffordAlgebra.left_induction generalizing ψ x with
  | algebraMap r => simp [AlgHom.commutes, algebraMap_smul]
  | add a₁ a₂ ih₁ ih₂ => simp [map_add, add_smul, ih₁, ih₂]
  | ι_mul a v iha =>
    change gradedDualEval (R := R) (gradedDualActionAlgHom hM (ι R v * a) ψ) x =
      gradedDualEval (R := R) ψ (reverse (Q := (0 : QuadraticForm R V)) (ι R v * a) • x)
    rw [map_mul, mul_apply_eq_comp, reverse.map_mul, reverse_ι, mul_smul]
    have hgen : ∀ (η : ⨁ j : ℤ, Module.Dual R (M (-j))) (y : ⨁ i : ℤ, M i),
        gradedDualEval (R := R) (gradedDualActionAlgHom hM (ι R v) η) y =
          gradedDualEval (R := R) η (ι R v • y) := fun η y ↦ by
      refine DirectSum.induction_on η (by simp) (fun j φ ↦ ?_)
        (fun _ _ h₁ h₂ ↦ by simp [h₁, h₂])
      refine DirectSum.induction_on y (by simp) (fun i m ↦ ?_)
        (fun _ _ h₁ h₂ ↦ by simp [smul_add, h₁, h₂])
      rw [isInDegree_iff_eq_of.mp (gradedDualActionAlgHom_ι_of_isInDegree hM v j φ),
        gradedDualEval_of, gradedDualEval_of]
      by_cases hi : -(j - 1) = i
      · subst hi; simp [gradedDualActionAlgHom_ι_of_apply]
      · rw [DirectSum.of_eq_of_ne i (-(j - 1)) m hi, map_zero,
          hM v i m (-j) (fun h ↦ hi (by omega)), map_zero]
    rw [hgen, iha]

/-- The **graded dual `ExteriorAlgebra R V`-module** on `⨁ j : ℤ, Module.Dual R (M (-j))`. -/
@[instance_reducible] noncomputable def gradedDualModule
    (hM : IsNegOneGradedAction (R := R) (V := V) M) :
    Module (ExteriorAlgebra R V) (⨁ j : ℤ, Module.Dual R (M (-j))) :=
  Module.compHom (⨁ j : ℤ, Module.Dual R (M (-j))) (gradedDualActionAlgHom hM).toRingHom

/-- The graded dual `ExteriorAlgebra R V`-module carries a degree-`-1` graded action. -/
theorem isNegOneGradedAction_gradedDualModule (hM : IsNegOneGradedAction (R := R) (V := V) M) :
    @IsNegOneGradedAction R V _ _ _ (fun j ↦ Module.Dual R (M (-j))) _
      (gradedDualModule hM) := fun v j φ ↦ gradedDualActionAlgHom_ι_of_isInDegree hM v j φ

private lemma topIntegral_coord_eq_zero_of_ne_degree {κ α : Type*} [Fintype κ] [LinearOrder κ]
    [Finite α] (b : Module.Basis κ R V) (hM : IsNegOneGradedAction (R := R) (V := V) M)
    (e : Module.Basis α (ExteriorAlgebra R V) (⨁ i : ℤ, M i)) (deg : α → ℤ)
    (he : ∀ a : α, IsInDegree (deg a) (e a)) (a : α) {i : ℤ} (m : M i)
    (hi : i ≠ -((Fintype.card κ : ℤ) - deg a)) :
    b.topIntegral (e.repr (DirectSum.of M i m) a) = 0 := by
  classical
  cases nonempty_fintype α
  set x : ⨁ k : ℤ, M k := DirectSum.of M i m; set d₀ : ℤ := deg a - (Fintype.card κ : ℤ)
  have hproj : ∀ (a' : α) (T : Finset κ),
      IsInDegree (deg a' - (T.card : ℤ)) (b.ExteriorAlgebra T • e a') := fun a' T ↦
    hM.smul_of_mem_exteriorPower (by rw [basis_apply]; exact ιMulti_range R _ ⟨_, rfl⟩) (he a')
  have hdecomp : x = ∑ a' : α, ∑ T : Finset κ,
      (b.ExteriorAlgebra.repr (e.repr x a') T) • (b.ExteriorAlgebra T • e a') := by
    conv_lhs => rw [← e.sum_repr x]
    refine Finset.sum_congr rfl fun a' _ ↦ ?_
    conv_lhs => rw [← b.ExteriorAlgebra.sum_repr (e.repr x a')]
    rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun T _ ↦ smul_assoc _ _ _
  have hzero : ∑ a' : α, ∑ T : Finset κ,
      (if deg a' - (T.card : ℤ) = d₀ then (b.ExteriorAlgebra.repr (e.repr x a') T) •
        (b.ExteriorAlgebra T • e a') else 0) = 0 := by
    ext j; rw [DirectSum.zero_apply]; change DirectSum.component R ℤ M j _ = 0
    by_cases hj : j = d₀
    · subst hj
      have hx0 : DirectSum.component R ℤ M d₀ x = 0 := isInDegree_of i m d₀ (by omega)
      rw [← hx0]; conv_rhs => rw [hdecomp]
      simp only [map_sum]
      refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun T _ ↦ ?_
      split_ifs with hd; · rfl
      · exact ((hproj a' T).smul _ d₀ (Ne.symm hd)).symm
    · simp only [map_sum]
      refine Finset.sum_eq_zero fun a' _ ↦ Finset.sum_eq_zero fun T _ ↦ ?_
      split_ifs with hd; · exact (hproj a' T).smul _ j (by omega)
      · exact map_zero _
  have hcoord := congrArg (b.topIntegral.comp ((e.coord a).restrictScalars R)) hzero
  rw [map_zero, map_sum, Finset.sum_eq_single a (fun a' _ ha' ↦ by
      rw [map_sum]; refine Finset.sum_eq_zero fun T _ ↦ ?_
      split_ifs
      · simp [← smul_assoc, Module.Basis.coord_apply, Finsupp.single_eq_of_ne ha'.symm]
      · exact map_zero _) (fun h ↦ (h (Finset.mem_univ a)).elim),
    map_sum, Finset.sum_eq_single Finset.univ (fun T _ hT ↦ by
      split_ifs; · simp [← smul_assoc, Module.Basis.coord_apply, b.topIntegral_basis_of_ne hT]
      · exact map_zero _) (fun h ↦ (h (Finset.mem_univ _)).elim),
    Finset.card_univ, ite_eq_left rfl] at hcoord
  simpa [← smul_assoc, Module.Basis.coord_apply, b.topIntegral_apply] using hcoord

/-- **Explicit homogeneous free basis of the graded dual** of a finite free graded
`ExteriorAlgebra R V`-module, with generator degrees `(Fintype.card κ : ℤ) - deg a`. -/
noncomputable def gradedDualBasis {κ α : Type*} [Fintype κ] [LinearOrder κ] [Fintype α]
    (b : Module.Basis κ R V) (hM : IsNegOneGradedAction (R := R) (V := V) M)
    (e : Module.Basis α (ExteriorAlgebra R V) (⨁ i : ℤ, M i))
    (deg : α → ℤ) (he : ∀ a : α, IsInDegree (deg a) (e a)) :
    @Module.Basis α (ExteriorAlgebra R V) (⨁ j : ℤ, Module.Dual R (M (-j))) _ _
      (gradedDualModule hM) := by
  classical
  let : Module (ExteriorAlgebra R V) (⨁ j : ℤ, Module.Dual R (M (-j))) := gradedDualModule hM
  let Φ (a : α) : (⨁ i : ℤ, M i) →ₗ[R] R :=
    b.topIntegral.comp ((e.coord a).restrictScalars R)
  let eDual (a : α) : ⨁ j : ℤ, Module.Dual R (M (-j)) :=
    DirectSum.of (fun j ↦ Module.Dual R (M (-j))) ((Fintype.card κ : ℤ) - deg a)
      ((Φ a).comp (DirectSum.lof R ℤ M (-((Fintype.card κ : ℤ) - deg a))))
  have heDual_eval : ∀ (a : α) (x : ⨁ i : ℤ, M i),
      gradedDualEval (R := R) (eDual a) x = Φ a x := fun a x ↦ by
    refine DirectSum.induction_on x (by simp) (fun i m ↦ ?_)
      (fun _ _ h₁ h₂ ↦ by simp [h₁, h₂])
    rw [gradedDualEval_of]; by_cases hi : -((Fintype.card κ : ℤ) - deg a) = i
    · subst hi; simp [DirectSum.lof_eq_of]
    · rw [DirectSum.of_eq_of_ne i _ m hi, map_zero,
        (topIntegral_coord_eq_zero_of_ne_degree b hM e deg he a m (Ne.symm hi)).symm]; rfl
  have heDual_smul_eval : ∀ (c : ExteriorAlgebra R V) (a : α) (x : ⨁ i : ℤ, M i),
      gradedDualEval (R := R) (c • eDual a) x =
        b.topIntegral (reverse (Q := (0 : QuadraticForm R V)) c * e.repr x a) := fun c a x ↦ by
    change gradedDualEval (R := R) (gradedDualActionAlgHom hM c (eDual a)) x = _
    rw [gradedDualEval_gradedDualActionAlgHom, heDual_eval]; simp [Φ, Module.Basis.coord_apply]
  have hsum_eval : ∀ (s : Finset α) (g : α → ExteriorAlgebra R V) (a : α) (_ : a ∈ s)
      (y : ExteriorAlgebra R V),
      gradedDualEval (R := R) (∑ a' ∈ s, g a' • eDual a') (y • e a) =
        b.topIntegral (reverse (Q := (0 : QuadraticForm R V)) (g a) * y) := fun s g a ha y ↦ by
    rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single a (fun a' _ ha' ↦ by
        rw [heDual_smul_eval, map_smul, smul_apply, Module.Basis.repr_self,
          Finsupp.single_eq_of_ne ha', smul_zero, mul_zero, map_zero]) (fun h ↦ (h ha).elim),
      heDual_smul_eval, map_smul, smul_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same, smul_eq_mul, mul_one]
  refine Module.Basis.mk (v := eDual)
    (linearIndependent_iff'.mpr fun s g hg a ha ↦ ?_) fun ψ _ ↦ ?_
  · have h0 : ∀ y : ExteriorAlgebra R V,
        b.topIntegral (reverse (Q := (0 : QuadraticForm R V)) (g a) * y) = 0 := fun y ↦ by
      have hev := congrArg (fun ψ ↦ gradedDualEval (R := R) ψ (y • e a)) hg
      rw [map_zero, LinearMap.zero_apply] at hev; rwa [hsum_eval s g a ha y] at hev
    have hinv := congrArg (reverse (Q := (0 : QuadraticForm R V)))
      (b.isFrobeniusFunctional_topIntegral.eq_zero_of_forall_left h0)
    rwa [reverse_involutive (g a), map_zero] at hinv
  · let c (a : α) : ExteriorAlgebra R V :=
      reverse (Q := (0 : QuadraticForm R V)) <| ∑ S : Finset κ,
        (b.topIntegral (b.ExteriorAlgebra S * b.ExteriorAlgebra (Sᶜ)) *
          gradedDualEval (R := R) ψ (b.ExteriorAlgebra (Sᶜ) • e a)) • b.ExteriorAlgebra S
    have hψ : ψ = ∑ a : α, c a • eDual a := by
      apply gradedDualEval_injective; refine LinearMap.ext fun x ↦ ?_
      conv_lhs => rw [← e.sum_repr x]
      conv_rhs => rw [← e.sum_repr x]
      rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hsum_eval Finset.univ c a (Finset.mem_univ a) (e.repr x a)]
      conv_lhs => rw [← b.ExteriorAlgebra.sum_repr (e.repr x a)]
      conv_rhs => rw [← b.ExteriorAlgebra.sum_repr (e.repr x a)]
      rw [Finset.sum_smul, map_sum, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [smul_assoc, mul_smul_comm, LinearMap.map_smul (gradedDualEval (R := R) ψ),
        LinearMap.map_smul b.topIntegral]; congr 1
      change gradedDualEval (R := R) ψ (b.ExteriorAlgebra T • e a) =
        b.topIntegral (reverse (Q := (0 : QuadraticForm R V)) (c a) * b.ExteriorAlgebra T)
      dsimp only [c]
      rw [reverse_involutive, Finset.sum_mul, map_sum,
        Finset.sum_eq_single (Tᶜ) (fun S _ hST ↦ by
          rw [smul_mul_assoc, LinearMap.map_smul b.topIntegral, smul_eq_mul,
            b.topIntegral_basis_mul_eq_zero_of_ne_compl (S := S) (T := T)
              (fun h ↦ hST (by rw [h, compl_compl])), mul_zero])
          (fun h ↦ (h (Finset.mem_univ _)).elim),
        smul_mul_assoc, LinearMap.map_smul b.topIntegral, smul_eq_mul, compl_compl,
        mul_comm (b.topIntegral _), mul_assoc, ← sq,
        show (b.topIntegral (b.ExteriorAlgebra (Tᶜ) * b.ExteriorAlgebra T)) ^ 2 = 1 by
          simpa only [compl_compl] using b.topIntegral_basis_mul_compl_sq (Tᶜ), mul_one]
    rw [hψ]; exact Submodule.sum_mem _ fun a _ ↦
      Submodule.smul_mem _ (c a) (Submodule.subset_span (Set.mem_range_self a))

/-- The `a`-th generator of `ExteriorAlgebra.gradedDualBasis` lies in degree
`(Fintype.card κ : ℤ) - deg a`. -/
theorem gradedDualBasis_isInDegree {κ α : Type*} [Fintype κ] [LinearOrder κ] [Fintype α]
    (b : Module.Basis κ R V) (hM : IsNegOneGradedAction (R := R) (V := V) M)
    (e : Module.Basis α (ExteriorAlgebra R V) (⨁ i : ℤ, M i))
    (deg : α → ℤ) (he : ∀ a : α, IsInDegree (deg a) (e a)) (a : α) :
    IsInDegree ((Fintype.card κ : ℤ) - deg a) (gradedDualBasis b hM e deg he a) := by
  classical
  simp only [gradedDualBasis, Module.Basis.coe_mk]; exact isInDegree_of _ _

/-- **Freeness of the graded dual of a finite free graded `ExteriorAlgebra R V`-module**, with
homogeneous generator degrees `(Module.finrank R V : ℤ) - deg a`. -/
theorem gradedDual_moduleFree [Module.Free R V] [Module.Finite R V]
    {α : Type*} [Finite α] (hM : IsNegOneGradedAction (R := R) (V := V) M)
    (e : Module.Basis α (ExteriorAlgebra R V) (⨁ i : ℤ, M i))
    (deg : α → ℤ) (he : ∀ a : α, IsInDegree (deg a) (e a)) :
    @Module.Free (ExteriorAlgebra R V) (⨁ j : ℤ, Module.Dual R (M (-j))) _ _
      (gradedDualModule hM) ∧
      ∃ e' : @Module.Basis α (ExteriorAlgebra R V) (⨁ j : ℤ, Module.Dual R (M (-j))) _ _
        (gradedDualModule hM),
        ∀ a : α, IsInDegree ((Module.finrank R V : ℤ) - deg a) (e' a) := by
  classical
  cases nonempty_fintype α
  let : Module (ExteriorAlgebra R V) (⨁ j : ℤ, Module.Dual R (M (-j))) := gradedDualModule hM
  rcases subsingleton_or_nontrivial R with _ | _
  · have : Subsingleton (ExteriorAlgebra R V) := Module.subsingleton R _
    have : Subsingleton (⨁ j : ℤ, Module.Dual R (M (-j))) := Module.subsingleton R _
    let e' : Module.Basis α (ExteriorAlgebra R V) (⨁ j : ℤ, Module.Dual R (M (-j))) :=
      Module.Basis.mk (v := fun _ : α ↦ (0 : ⨁ j : ℤ, Module.Dual R (M (-j))))
        (linearIndependent_iff'.mpr fun _ _ _ _ _ ↦ Subsingleton.elim _ _)
        (fun x _ ↦ by rw [Subsingleton.elim x 0]; exact zero_mem _)
    exact ⟨Module.Free.of_basis e', e', fun _ _ _ ↦ Subsingleton.elim _ _⟩
  · let b := Module.Free.chooseBasis R V
    have : Finite (Module.Free.ChooseBasisIndex R V) := Module.Finite.finite_basis b
    cases nonempty_fintype (Module.Free.ChooseBasisIndex R V)
    let : LinearOrder (Module.Free.ChooseBasisIndex R V) :=
      LinearOrder.lift' _ (Fintype.equivFin (Module.Free.ChooseBasisIndex R V)).injective
    let e' := gradedDualBasis b hM e deg he
    refine ⟨Module.Free.of_basis e', e', fun a ↦ ?_⟩
    rw [Module.finrank_eq_card_basis b]; exact gradedDualBasis_isInDegree b hM e deg he a

end GradedDual

/-! ### 4. Koszul-Signed Action on Graded `ExteriorAlgebra R A`-Linear Hom -/

section GradedALinearHom

variable (R A B : Type*) [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  (U W : ℤ → Type*) [∀ i, AddCommGroup (U i)] [∀ i, Module R (U i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)]
  [Module (ExteriorAlgebra R (A × B)) (⨁ i : ℤ, U i)]
  [Module (ExteriorAlgebra R (A × B)) (⨁ i : ℤ, W i)]
  [IsScalarTower R (ExteriorAlgebra R (A × B)) (⨁ i : ℤ, W i)]

/-- The **degree-`d` `ExteriorAlgebra R A`-linear Hom submodule**. -/
def gradedALinearHom (d : ℤ) : Submodule R ((⨁ i : ℤ, U i) →ₗ[R] (⨁ i : ℤ, W i)) where
  carrier := {f |
    (∀ (a : A) (x : ⨁ i : ℤ, U i),
      f (ι R (a, (0 : B)) • x) = ι R (a, (0 : B)) • f x) ∧
    IsHomogeneousDegreeShift f d}
  zero_mem' := ⟨fun _ _ ↦ by simp, isHomogeneousDegreeShift_zero d⟩
  add_mem' := fun {f g} ⟨hfA, hfd⟩ ⟨hgA, hgd⟩ ↦
    ⟨fun a x ↦ by simp [hfA a x, hgA a x, smul_add], IsHomogeneousDegreeShift.add hfd hgd⟩
  smul_mem' := fun r {f} ⟨hfA, hfd⟩ ↦
    ⟨fun a x ↦ by rw [LinearMap.smul_apply, LinearMap.smul_apply, hfA a x, ea_smul_comm],
      IsHomogeneousDegreeShift.smul hfd r⟩

variable {R A B U W}

/-- Membership characterization for `ExteriorAlgebra.gradedALinearHom`. -/
@[simp, grind =] theorem mem_gradedALinearHom_iff
    {d : ℤ} {f : (⨁ i : ℤ, U i) →ₗ[R] (⨁ i : ℤ, W i)} :
    f ∈ gradedALinearHom R A B U W d ↔
      (∀ (a : A) (x : ⨁ i : ℤ, U i),
        f (ι R (a, (0 : B)) • x) = ι R (a, (0 : B)) • f x) ∧
        IsHomogeneousDegreeShift f d := Iff.rfl

end GradedALinearHom

section KoszulHomAction

variable {R : Type*} (A : Type*) {B : Type*} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  {U W : ℤ → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module R (U i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)]
  [Module (ExteriorAlgebra R (A × B)) (⨁ i : ℤ, U i)]
  [IsScalarTower R (ExteriorAlgebra R (A × B)) (⨁ i : ℤ, U i)]
  [Module (ExteriorAlgebra R (A × B)) (⨁ i : ℤ, W i)]
  [IsScalarTower R (ExteriorAlgebra R (A × B)) (⨁ i : ℤ, W i)]

/-- The **Koszul-signed operator** on `R`-linear maps for `ξ : B`, sending `of U i m` to
`i.negOnePow • (ι R (0, ξ) • f (of U i m) - f (ι R (0, ξ) • of U i m))`. -/
@[no_expose] noncomputable def koszulHomAction :
    B →ₗ[R] Module.End R ((⨁ i : ℤ, U i) →ₗ[R] (⨁ i : ℤ, W i)) where
  toFun ξ :=
    { toFun f := DirectSum.toModule R ℤ _ fun i ↦
        { toFun m := i.negOnePow • (ι R ((0 : A), ξ) • f (DirectSum.of U i m) -
            f (ι R ((0 : A), ξ) • DirectSum.of U i m))
          map_add' _ _ := by rw [← smul_add]; congr 1; simp only [map_add, smul_add]; abel
          map_smul' r m := by
            rw [RingHom.id_apply, ← DirectSum.lof_eq_of R, map_smul, DirectSum.lof_eq_of,
              map_smul, ea_smul_comm, ea_smul_comm, map_smul, ← smul_sub, smul_comm] }
      map_add' _ _ := DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun m ↦ by
        simp only [LinearMap.comp_apply, LinearMap.add_apply, DirectSum.toModule_lof,
          LinearMap.coe_mk, AddHom.coe_mk]
        rw [← smul_add]; congr 1; rw [smul_add]; abel
      map_smul' _ _ := DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun m ↦ by
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, RingHom.id_apply,
          DirectSum.toModule_lof, LinearMap.coe_mk, AddHom.coe_mk]
        rw [ea_smul_comm, ← smul_sub, smul_comm] }
  map_add' ξ₁ ξ₂ := LinearMap.ext fun f ↦
    DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun m ↦ by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
        DirectSum.toModule_lof]
      rw [← smul_add]; congr 1
      rw [show (ι R ((0 : A), ξ₁ + ξ₂) : ExteriorAlgebra R (A × B)) =
        ι R (0, ξ₁) + ι R (0, ξ₂) by
          rw [show ((0 : A), ξ₁ + ξ₂) = ((0 : A), ξ₁) + ((0 : A), ξ₂) by simp, map_add]]
      simp only [add_smul, map_add]; abel
  map_smul' r ξ := LinearMap.ext fun f ↦
    DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun m ↦ by
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, RingHom.id_apply, LinearMap.coe_mk,
        AddHom.coe_mk, DirectSum.toModule_lof]
      rw [show (ι R ((0 : A), r • ξ) : ExteriorAlgebra R (A × B)) = r • ι R (0, ξ) by
        rw [show ((0 : A), r • ξ) = r • ((0 : A), ξ) by simp, map_smul],
        smul_assoc, smul_assoc, map_smul, ← smul_sub, smul_comm]

/-- Pointwise evaluation of `ExteriorAlgebra.koszulHomAction` on `DirectSum.of U i m`. -/
@[simp, grind =] theorem koszulHomAction_apply_of (ξ : B)
    (f : (⨁ i : ℤ, U i) →ₗ[R] (⨁ i : ℤ, W i)) (i : ℤ) (m : U i) :
    koszulHomAction A ξ f (DirectSum.of U i m) = i.negOnePow •
      (ι R ((0 : A), ξ) • f (DirectSum.of U i m) -
        f (ι R ((0 : A), ξ) • DirectSum.of U i m)) := by
  rw [← DirectSum.lof_eq_of R, koszulHomAction]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, DirectSum.toModule_lof]; rfl

/-- Evaluation of `ExteriorAlgebra.koszulHomAction` on any homogeneous element `x` of degree `i`. -/
theorem koszulHomAction_apply_of_isInDegree (ξ : B)
    (f : (⨁ i : ℤ, U i) →ₗ[R] (⨁ i : ℤ, W i)) {i : ℤ} {x : ⨁ k : ℤ, U k}
    (hx : IsInDegree i x) :
    koszulHomAction A ξ f x =
      i.negOnePow • (ι R ((0 : A), ξ) • f x - f (ι R ((0 : A), ξ) • x)) := by
  rw [isInDegree_iff_eq_of.mp hx, koszulHomAction_apply_of]

private lemma ι_prod_anticomm (x y : A × B) :
    (ι R x : ExteriorAlgebra R (A × B)) * ι R y = -(ι R y * ι R x) :=
  eq_neg_of_add_eq_zero_left (ι_add_mul_swap x y)

/-- **`ExteriorAlgebra R A`-linearity preservation** under `koszulHomAction`. -/
theorem koszulHomAction_map_ι_inl (hU : IsNegOneGradedAction (R := R) (V := A × B) U)
    (ξ : B) {f : (⨁ i : ℤ, U i) →ₗ[R] (⨁ i : ℤ, W i)}
    (hfA : ∀ (a : A) (x : ⨁ i : ℤ, U i),
      f (ι R (a, (0 : B)) • x) = ι R (a, (0 : B)) • f x)
    (a : A) (x : ⨁ i : ℤ, U i) :
    koszulHomAction A ξ f (ι R (a, (0 : B)) • x) =
      ι R (a, (0 : B)) • koszulHomAction A ξ f x := by
  refine DirectSum.induction_on x (by simp) (fun i m ↦ ?_)
    (fun _ _ h₁ h₂ ↦ by simp [smul_add, h₁, h₂])
  rw [koszulHomAction_apply_of_isInDegree A ξ f (hU (a, (0 : B)) i m), koszulHomAction_apply_of,
    show (i - 1).negOnePow = -i.negOnePow by
      rw [Int.negOnePow_sub, Int.negOnePow_one, mul_neg, mul_one],
    Units.neg_smul, hfA a (DirectSum.of U i m), ← mul_smul, ← mul_smul,
    ι_prod_anticomm A ((0 : A), ξ) (a, (0 : B)), neg_smul, neg_smul, map_neg, sub_neg_eq_add,
    mul_smul, mul_smul, hfA a (ι R ((0 : A), ξ) • DirectSum.of U i m), ← smul_neg, neg_add,
    neg_neg, ← sub_eq_add_neg, ← smul_sub, smul_comm]

/-- **Degree shift of `koszulHomAction`**: maps degree shift `d` to `d - 1`. -/
theorem koszulHomAction_isHomogeneousDegreeShift
    (hU : IsNegOneGradedAction (R := R) (V := A × B) U)
    (hW : IsNegOneGradedAction (R := R) (V := A × B) W) (ξ : B)
    {f : (⨁ i : ℤ, U i) →ₗ[R] (⨁ i : ℤ, W i)} {d : ℤ}
    (hf : IsHomogeneousDegreeShift f d) :
    IsHomogeneousDegreeShift (koszulHomAction A ξ f) (d - 1) := fun i m ↦ by
  rw [koszulHomAction_apply_of]
  have h1 := hW.smul_isInDegree ((0 : A), ξ) (hf i m); rw [add_sub_assoc] at h1
  have h2 := hf.isInDegree_apply (hU ((0 : A), ξ) i m)
  rw [show i - 1 + d = i + (d - 1) by ring] at h2
  exact (h1.sub h2).units_zsmul i.negOnePow

private lemma koszulHomAction_comp_apply_of (hU : IsNegOneGradedAction (R := R) (V := A × B) U)
    (ξ η : B) (f : (⨁ i : ℤ, U i) →ₗ[R] (⨁ i : ℤ, W i)) (i : ℤ) (m : U i) :
    koszulHomAction A ξ (koszulHomAction A η f) (DirectSum.of U i m) =
      (ι R ((0 : A), ξ) * ι R ((0 : A), η)) • f (DirectSum.of U i m) -
        ι R ((0 : A), ξ) • f (ι R ((0 : A), η) • DirectSum.of U i m) +
        ι R ((0 : A), η) • f (ι R ((0 : A), ξ) • DirectSum.of U i m) -
        f ((ι R ((0 : A), η) * ι R ((0 : A), ξ)) • DirectSum.of U i m) := by
  rw [koszulHomAction_apply_of, koszulHomAction_apply_of,
    koszulHomAction_apply_of_isInDegree A η f (hU ((0 : A), ξ) i m),
    show (i - 1).negOnePow = -i.negOnePow by
      rw [Int.negOnePow_sub, Int.negOnePow_one, mul_neg, mul_one],
    Units.neg_smul, sub_neg_eq_add, smul_comm (ι R ((0 : A), ξ)) i.negOnePow,
    ← smul_add, ← mul_smul,
    show i.negOnePow * i.negOnePow = 1 by
      rcases Int.units_eq_one_or i.negOnePow with h | h <;> simp [h],
    one_smul, smul_sub, ← mul_smul, ← mul_smul]; abel

/-- **Square-zero identity**: `koszulHomAction A ξ (koszulHomAction A ξ f) = 0`. -/
theorem koszulHomAction_self (hU : IsNegOneGradedAction (R := R) (V := A × B) U)
    (ξ : B) (f : (⨁ i : ℤ, U i) →ₗ[R] (⨁ i : ℤ, W i)) :
    koszulHomAction A ξ (koszulHomAction A ξ f) = 0 :=
  DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun m ↦ by
    simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, LinearMap.zero_apply,
      koszulHomAction_comp_apply_of A hU ξ ξ f i m, ι_sq_zero, zero_smul, map_zero,
      zero_sub, sub_zero, neg_add_cancel]

/-- **Strict anticommutation** of `koszulHomAction` in `ξ` and `η`. -/
theorem koszulHomAction_anticomm (hU : IsNegOneGradedAction (R := R) (V := A × B) U)
    (ξ η : B) (f : (⨁ i : ℤ, U i) →ₗ[R] (⨁ i : ℤ, W i)) :
    koszulHomAction A ξ (koszulHomAction A η f) +
      koszulHomAction A η (koszulHomAction A ξ f) = 0 :=
  DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun m ↦ by
    simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, LinearMap.add_apply, LinearMap.zero_apply,
      koszulHomAction_comp_apply_of A hU ξ η f i m,
      koszulHomAction_comp_apply_of A hU η ξ f i m]
    rw [ι_prod_anticomm A ((0 : A), η) ((0 : A), ξ), neg_smul, neg_smul, map_neg]; abel

/-- An `R`-linear map commutes with `ExteriorAlgebra R A` iff it commutes with `ι R (a, 0)`. -/
theorem forall_map_inl_smul_iff (f : (⨁ i : ℤ, U i) →ₗ[R] (⨁ i : ℤ, W i)) :
    (∀ (α : ExteriorAlgebra R A) (x : ⨁ i : ℤ, U i),
        f (map (LinearMap.inl R A B) α • x) = map (LinearMap.inl R A B) α • f x) ↔
      (∀ (a : A) (x : ⨁ i : ℤ, U i),
        f (ι R (a, (0 : B)) • x) = ι R (a, (0 : B)) • f x) := by
  refine ⟨fun h a x ↦ by simpa only [map_apply_ι, LinearMap.inl_apply] using h (ι R a) x,
    fun h α x ↦ ?_⟩
  induction α using CliffordAlgebra.left_induction generalizing x with
  | algebraMap r => rw [AlgHom.commutes, algebraMap_smul, algebraMap_smul, map_smul]
  | add α₁ α₂ ih₁ ih₂ => rw [map_add, add_smul, add_smul, map_add, ih₁, ih₂]
  | ι_mul α a ih =>
    change f (map (LinearMap.inl R A B) (ι R a * α) • x) =
      map (LinearMap.inl R A B) (ι R a * α) • f x
    rw [map_mul, map_apply_ι, LinearMap.inl_apply, mul_smul, mul_smul, h a, ih]

/-- The universal `R`-algebra homomorphism lifting `koszulHomAction` to the graded
`ExteriorAlgebra R A`-linear Hom space `⨁ d : ℤ, gradedALinearHom R A B U W d`. -/
@[no_expose] noncomputable def koszulGradedHomAlgHom
    (hU : IsNegOneGradedAction (R := R) (V := A × B) U)
    (hW : IsNegOneGradedAction (R := R) (V := A × B) W) :
    ExteriorAlgebra R B →ₐ[R] Module.End R (⨁ d : ℤ, gradedALinearHom R A B U W d) :=
  let step (ξ : B) (d : ℤ) :
      gradedALinearHom R A B U W d →ₗ[R] gradedALinearHom R A B U W (d - 1) :=
    { toFun f := ⟨koszulHomAction A ξ f.val,
        koszulHomAction_map_ι_inl A hU ξ f.property.1,
        koszulHomAction_isHomogeneousDegreeShift A hU hW ξ f.property.2⟩
      map_add' f₁ f₂ := Subtype.ext (map_add (koszulHomAction A ξ) f₁.val f₂.val)
      map_smul' r f := Subtype.ext (map_smul (koszulHomAction A ξ) r f.val) }
  let gen : B →ₗ[R] Module.End R (⨁ d : ℤ, gradedALinearHom R A B U W d) :=
    { toFun ξ := DirectSum.toModule R ℤ _ fun d ↦
        (DirectSum.lof R ℤ (fun k ↦ gradedALinearHom R A B U W k) (d - 1)).comp (step ξ d)
      map_add' ξ₁ ξ₂ := DirectSum.linearMap_ext R fun d ↦ LinearMap.ext fun f ↦ by
        simp only [LinearMap.comp_apply, LinearMap.add_apply, DirectSum.toModule_lof, ← map_add]
        congr 1; exact Subtype.ext (by simp [step, map_add])
      map_smul' r ξ := DirectSum.linearMap_ext R fun d ↦ LinearMap.ext fun f ↦ by
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, RingHom.id_apply,
          DirectSum.toModule_lof, ← map_smul]
        congr 1; exact Subtype.ext (by simp [step, map_smul]) }
  lift R ⟨gen, fun ξ ↦ DirectSum.linearMap_ext R fun d ↦ LinearMap.ext fun f ↦ by
    simp only [mul_apply_eq_comp, LinearMap.comp_apply, LinearMap.zero_apply, gen,
      LinearMap.coe_mk, AddHom.coe_mk, DirectSum.toModule_lof]
    refine Eq.trans ?_
      (map_zero (DirectSum.lof R ℤ (fun k ↦ gradedALinearHom R A B U W k) (d - 1 - 1)))
    congr 1; exact Subtype.ext (koszulHomAction_self A hU ξ f.val)⟩

/-- Evaluation of `ExteriorAlgebra.koszulGradedHomAlgHom` on `ι R ξ` and a degree-`d` map `f`. -/
@[simp, grind =] theorem koszulGradedHomAlgHom_ι_of
    (hU : IsNegOneGradedAction (R := R) (V := A × B) U)
    (hW : IsNegOneGradedAction (R := R) (V := A × B) W)
    (ξ : B) (d : ℤ) (f : gradedALinearHom R A B U W d) :
    koszulGradedHomAlgHom A hU hW (ι R ξ)
      (DirectSum.of (fun k ↦ gradedALinearHom R A B U W k) d f) =
      DirectSum.of (fun k ↦ gradedALinearHom R A B U W k) (d - 1)
        ⟨koszulHomAction A ξ f.val,
          koszulHomAction_map_ι_inl A hU ξ f.property.1,
          koszulHomAction_isHomogeneousDegreeShift A hU hW ξ f.property.2⟩ := by
  rw [← DirectSum.lof_eq_of R, koszulGradedHomAlgHom, lift_ι_apply]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, DirectSum.toModule_lof, LinearMap.comp_apply]
  rw [DirectSum.lof_eq_of]

/-- The **`ExteriorAlgebra R B`-module structure** on
`⨁ d : ℤ, gradedALinearHom R A B U W d`. -/
@[instance_reducible] noncomputable def koszulGradedHomModule
    (hU : IsNegOneGradedAction (R := R) (V := A × B) U)
    (hW : IsNegOneGradedAction (R := R) (V := A × B) W) :
    Module (ExteriorAlgebra R B) (⨁ d : ℤ, gradedALinearHom R A B U W d) :=
  Module.compHom (⨁ d : ℤ, gradedALinearHom R A B U W d)
    (koszulGradedHomAlgHom A hU hW).toRingHom

/-- The Koszul-signed `ExteriorAlgebra R B`-module carries a degree-`-1` graded action. -/
theorem isNegOneGradedAction_koszulGradedHomModule
    (hU : IsNegOneGradedAction (R := R) (V := A × B) U)
    (hW : IsNegOneGradedAction (R := R) (V := A × B) W) :
    @IsNegOneGradedAction R B _ _ _ (fun d ↦ ↥(gradedALinearHom R A B U W d)) _
      (koszulGradedHomModule A hU hW) := fun ξ d f ↦ by
  change IsInDegree (d - 1) (koszulGradedHomAlgHom A hU hW (ι R ξ)
    (DirectSum.of (fun k ↦ gradedALinearHom R A B U W k) d f))
  rw [koszulGradedHomAlgHom_ι_of]; exact isInDegree_of _ _

/-- **Kernel identification for `koszulHomAction`**: an `ExteriorAlgebra R A`-linear map `f` is
`ExteriorAlgebra R (A × B)`-linear if and only if `∀ ξ : B, koszulHomAction A ξ f = 0`. -/
theorem forall_smul_eq_iff_koszulHomAction_eq_zero
    {f : (⨁ i : ℤ, U i) →ₗ[R] (⨁ i : ℤ, W i)}
    (hfA : ∀ (a : A) (x : ⨁ i : ℤ, U i),
      f (ι R (a, (0 : B)) • x) = ι R (a, (0 : B)) • f x) :
    (∀ (t : ExteriorAlgebra R (A × B)) (x : ⨁ i : ℤ, U i), f (t • x) = t • f x) ↔
      (∀ ξ : B, koszulHomAction A ξ f = 0) := by
  refine ⟨fun hf ξ ↦ DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun m ↦ by
    simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, koszulHomAction_apply_of,
      LinearMap.zero_apply, hf (ι R ((0 : A), ξ)) (DirectSum.of U i m), sub_self, smul_zero],
    fun hker t x ↦ ?_⟩
  have hfB : ∀ (ξ : B) (y : ⨁ i : ℤ, U i),
      f (ι R ((0 : A), ξ) • y) = ι R ((0 : A), ξ) • f y := fun ξ y ↦ by
    refine DirectSum.induction_on y (by simp) (fun i m ↦ ?_)
      (fun _ _ h₁ h₂ ↦ by simp [smul_add, h₁, h₂])
    have h0 := LinearMap.congr_fun (hker ξ) (DirectSum.of U i m)
    rw [koszulHomAction_apply_of, LinearMap.zero_apply] at h0
    rcases Int.units_eq_one_or i.negOnePow with hu | hu <;> rw [hu] at h0
    · rw [one_smul, sub_eq_zero] at h0; exact h0.symm
    · rw [Units.neg_smul, one_smul, neg_eq_zero, sub_eq_zero] at h0; exact h0.symm
  have hfAB : ∀ (v : A × B) (y : ⨁ i : ℤ, U i), f (ι R v • y) = ι R v • f y := by
    rintro ⟨a, ξ⟩ y
    rw [show (ι R (a, ξ) : ExteriorAlgebra R (A × B)) = ι R (a, (0 : B)) + ι R ((0 : A), ξ) by
      rw [show (a, ξ) = (a, (0 : B)) + ((0 : A), ξ) by simp, map_add],
      add_smul, add_smul, map_add, hfA a y, hfB ξ y]
  induction t using CliffordAlgebra.left_induction generalizing x with
  | algebraMap r => rw [algebraMap_smul, algebraMap_smul, map_smul]
  | add t₁ t₂ ih₁ ih₂ => rw [add_smul, add_smul, map_add, ih₁, ih₂]
  | ι_mul t v ih =>
    change f ((ι R v * t) • x) = (ι R v * t) • f x; rw [mul_smul, mul_smul, hfAB v, ih]

end KoszulHomAction

/-! ### 5. Non-Vacuous Witnesses over `ℚ` on `Fin 2 → ℚ` -/

section Witnesses
/-- Positive Frobenius witness on `ExteriorAlgebra ℚ (Fin 2 → ℚ)`. -/
theorem topIntegral_isFrobeniusFunctional_rat_fin_two :
    (Pi.basisFun ℚ (Fin 2)).topIntegral.IsFrobeniusFunctional :=
  (Pi.basisFun ℚ (Fin 2)).isFrobeniusFunctional_topIntegral

/-- Negative Frobenius witness on `ExteriorAlgebra ℚ (Fin 2 → ℚ)`. -/
theorem not_isFrobeniusFunctional_zero_rat_fin_two :
    ¬ (0 : ExteriorAlgebra ℚ (Fin 2 → ℚ) →ₗ[ℚ] ℚ).IsFrobeniusFunctional := fun h ↦
  one_ne_zero (h.eq_zero_of_forall_left fun _ ↦ rfl)

/-- **Sharpness witness for the graded degree bound on `Fin 2 → ℚ`**: with `m = 2`, `i_min = 0`,
and `h_max = 0`, there exist degree-`-1` graded `ExteriorAlgebra ℚ (Fin 2 → ℚ)`-modules `U`
(vanishing in negative degrees) and `W` (free of rank `1` generated in degree `0`) with a nonzero
`ExteriorAlgebra ℚ (Fin 2 → ℚ)`-linear map achieving `d = -2`, while every morphism of degree
shift `d > -2` vanishes identically. -/
theorem exists_sharp_degree_bound_witness_rat_fin_two :
    ∃ (U W : ℤ → Type) (_ : ∀ i, AddCommGroup (U i)) (_ : ∀ i, Module ℚ (U i))
      (_ : ∀ i, AddCommGroup (W i)) (_ : ∀ i, Module ℚ (W i))
      (_ : Module (ExteriorAlgebra ℚ (Fin 2 → ℚ)) (⨁ i : ℤ, U i))
      (_ : Module (ExteriorAlgebra ℚ (Fin 2 → ℚ)) (⨁ i : ℤ, W i))
      (_ : IsScalarTower ℚ (ExteriorAlgebra ℚ (Fin 2 → ℚ)) (⨁ i : ℤ, W i)),
      IsNegOneGradedAction (R := ℚ) (V := Fin 2 → ℚ) U ∧
      IsNegOneGradedAction (R := ℚ) (V := Fin 2 → ℚ) W ∧
      (∀ i : ℤ, i < 0 → Subsingleton (U i)) ∧
      (∃ e : Module.Basis Unit (ExteriorAlgebra ℚ (Fin 2 → ℚ)) (⨁ i : ℤ, W i),
        IsInDegree 0 (e ())) ∧
      (∃ f : (⨁ i : ℤ, U i) →ₗ[ExteriorAlgebra ℚ (Fin 2 → ℚ)] (⨁ i : ℤ, W i),
        f ≠ 0 ∧ IsHomogeneousDegreeShift f (-2)) ∧
      (∀ (d : ℤ)
        (g : (⨁ i : ℤ, U i) →ₗ[ExteriorAlgebra ℚ (Fin 2 → ℚ)] (⨁ i : ℤ, W i)),
        -2 < d → IsHomogeneousDegreeShift g d → g = 0) := by
  classical
  let b := Pi.basisFun ℚ (Fin 2)
  let G := TauCeti.ExteriorAlgebra.integerGrading ℚ (Fin 2 → ℚ)
  let U : ℤ → Type := fun i ↦ ↥(G i)
  let W : ℤ → Type := fun i ↦ ↥(G ((Equiv.neg ℤ).symm i))
  let : Module (ExteriorAlgebra ℚ (Fin 2 → ℚ)) (⨁ i : ℤ, U i) :=
    Module.compHom (⨁ i : ℤ, U i) ((Algebra.lsmul ℚ ℚ (⨁ i : ℤ, U i)).comp
      (algebraMapInv (R := ℚ) (M := Fin 2 → ℚ))).toRingHom
  let eW : ExteriorAlgebra ℚ (Fin 2 → ℚ) ≃ₗ[ℚ] (⨁ i : ℤ, W i) :=
    (DirectSum.decomposeLinearEquiv G).trans (DirectSum.lequivCongrLeft ℚ (Equiv.neg ℤ))
  let : Module (ExteriorAlgebra ℚ (Fin 2 → ℚ)) (⨁ i : ℤ, W i) :=
    { smul a w := eW (a * eW.symm w), one_smul w := by simp [HSMul.hSMul, SMul.smul]
      mul_smul a₁ a₂ w := by simp [HSMul.hSMul, SMul.smul, mul_assoc]
      smul_zero a := by simp [HSMul.hSMul, SMul.smul]
      smul_add a w₁ w₂ := by simp [HSMul.hSMul, SMul.smul, mul_add]
      add_smul a₁ a₂ w := by simp [HSMul.hSMul, SMul.smul, add_mul]
      zero_smul w := by simp [HSMul.hSMul, SMul.smul] }
  have : IsScalarTower ℚ (ExteriorAlgebra ℚ (Fin 2 → ℚ)) (⨁ i : ℤ, W i) :=
    ⟨fun r a w ↦ by
      change eW ((r • a) * eW.symm w) = r • eW (a * eW.symm w); rw [smul_mul_assoc, map_smul]⟩
  have heW_of : ∀ (i : ℤ) (w : W i), eW.symm (DirectSum.of W i w) = w.val := fun i w ↦ by
    change (DirectSum.decomposeLinearEquiv G).symm
      ((DirectSum.lequivCongrLeft ℚ (Equiv.neg ℤ)).symm (DirectSum.lof ℚ ℤ W i w)) = w.val
    rw [DirectSum.lequivCongrLeft_symm_lof (R := ℚ) (h := Equiv.neg ℤ)
      (M := fun p ↦ ↥(G p)), DirectSum.decomposeLinearEquiv_symm_lof]
  have heW_apply_of : ∀ (i : ℤ) (x : ExteriorAlgebra ℚ (Fin 2 → ℚ))
      (hx : x ∈ G ((Equiv.neg ℤ).symm i)), eW x = DirectSum.of W i ⟨x, hx⟩ := fun i x hx ↦
    eW.symm.injective (by rw [LinearEquiv.symm_apply_apply, heW_of])
  have hU_act : IsNegOneGradedAction (R := ℚ) (V := Fin 2 → ℚ) U := fun v i m ↦ by
    rw [show (ι ℚ v : ExteriorAlgebra ℚ (Fin 2 → ℚ)) • DirectSum.of U i m = 0 by
      change algebraMapInv (ι ℚ v) • DirectSum.of U i m = 0; rw [algebraMapInv_ι, zero_smul]]
    exact isInDegree_zero _
  have hW_act : IsNegOneGradedAction (R := ℚ) (V := Fin 2 → ℚ) W := fun v i w ↦ by
    change IsInDegree (i - 1) (eW (ι ℚ v * eW.symm (DirectSum.of W i w))); rw [heW_of]
    have hmem := TauCeti.ExteriorAlgebra.ι_mul_mem_integerGrading v w.property
    rw [show (Equiv.neg ℤ).symm i + 1 = (Equiv.neg ℤ).symm (i - 1) by simp [Equiv.neg]; ring]
      at hmem
    rw [heW_apply_of (i - 1) _ hmem]; exact isInDegree_of _ _
  have hU_low : ∀ i : ℤ, i < 0 → Subsingleton (U i) := fun i hi ↦ by
    dsimp only [U, G]; rw [TauCeti.ExteriorAlgebra.integerGrading_of_neg hi]; infer_instance
  let eW_alg : ExteriorAlgebra ℚ (Fin 2 → ℚ) ≃ₗ[ExteriorAlgebra ℚ (Fin 2 → ℚ)]
      (⨁ i : ℤ, W i) :=
    { toFun := eW, invFun := eW.symm, left_inv := eW.left_inv, right_inv := eW.right_inv,
      map_add' := eW.map_add, map_smul' := fun a x ↦ by
        change eW (a * x) = eW (a * eW.symm (eW x)); rw [LinearEquiv.symm_apply_apply] }
  let eBasis : Module.Basis Unit (ExteriorAlgebra ℚ (Fin 2 → ℚ)) (⨁ i : ℤ, W i) :=
    (Module.Basis.singleton Unit (ExteriorAlgebra ℚ (Fin 2 → ℚ))).map eW_alg
  have h1mem : (1 : ExteriorAlgebra ℚ (Fin 2 → ℚ)) ∈ G 0 := by
    dsimp only [G]; rw [← Nat.cast_zero, TauCeti.ExteriorAlgebra.integerGrading_natCast]
    exact SetLike.one_mem_graded _
  have heBasis_deg : IsInDegree 0 (eBasis ()) := by
    rw [show eBasis () = eW 1 by simp [eBasis, eW_alg],
      heW_apply_of 0 1 (by simpa [Equiv.neg] using h1mem)]; exact isInDegree_of _ _
  have htop_mem : b.ExteriorAlgebra Finset.univ ∈ G ((Equiv.neg ℤ).symm (-2 : ℤ)) := by
    have hpow : b.ExteriorAlgebra Finset.univ ∈ ⋀[ℚ]^2 (Fin 2 → ℚ) := by
      have h : b.ExteriorAlgebra Finset.univ ∈ ⋀[ℚ]^(Finset.univ : Finset (Fin 2)).card
          (Fin 2 → ℚ) := by rw [basis_apply]; exact ιMulti_range ℚ _ ⟨_, rfl⟩
      simpa only [Finset.card_univ, Fintype.card_fin] using h
    change b.ExteriorAlgebra Finset.univ ∈ G (-(-2 : ℤ))
    dsimp only [G]; rwa [show -(-2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num,
      TauCeti.ExteriorAlgebra.integerGrading_natCast]
  let topVec : ⨁ i : ℤ, W i := DirectSum.of W (-2) ⟨b.ExteriorAlgebra Finset.univ, htop_mem⟩
  have htop_eq : topVec = eW (b.ExteriorAlgebra Finset.univ) := (heW_apply_of (-2) _ htop_mem).symm
  let fR : (⨁ i : ℤ, U i) →ₗ[ℚ] (⨁ i : ℤ, W i) :=
    LinearMap.smulRight ((algebraMapInv (R := ℚ) (M := Fin 2 → ℚ)).toLinearMap.comp
      ((G 0).subtype.comp (DirectSum.component ℚ ℤ U 0))) topVec
  have hsoc_top (c : ExteriorAlgebra ℚ (Fin 2 → ℚ)) :
      c • topVec = algebraMapInv c • topVec := by
    change eW (c * eW.symm topVec) = algebraMapInv c • topVec
    rw [htop_eq, LinearEquiv.symm_apply_apply]
    have hkill := (b.forall_augIdeal_mul_eq_zero_iff (b.ExteriorAlgebra Finset.univ)).mpr
      (Submodule.subset_span (Set.mem_singleton _))
      (c - algebraMap ℚ (ExteriorAlgebra ℚ (Fin 2 → ℚ)) (algebraMapInv c))
      (by rw [mem_augIdeal_iff, map_sub, algebraMap_leftInverse, sub_self])
    rw [sub_mul, sub_eq_zero] at hkill; rw [hkill, ← Algebra.smul_def, map_smul]
  let f : (⨁ i : ℤ, U i) →ₗ[ExteriorAlgebra ℚ (Fin 2 → ℚ)] (⨁ i : ℤ, W i) :=
    { toFun := fR, map_add' := fR.map_add, map_smul' := fun a x ↦ by
        rw [show fR (a • x) = algebraMapInv a • fR x from map_smul fR (algebraMapInv a) x,
          RingHom.id_apply]
        change algebraMapInv a • ((algebraMapInv ((x 0 : U 0) :
          ExteriorAlgebra ℚ (Fin 2 → ℚ))) • topVec) = a • ((algebraMapInv ((x 0 : U 0) :
          ExteriorAlgebra ℚ (Fin 2 → ℚ))) • topVec)
        rw [smul_comm (algebraMapInv a), ← hsoc_top a, ea_smul_comm] }
  refine ⟨U, W, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, hU_act, hW_act, hU_low,
    ⟨eBasis, heBasis_deg⟩, ⟨f, fun hf0 ↦ ?_, fun i u ↦ ?_⟩, fun d g hd hg ↦ ?_⟩
  · have hval := LinearMap.congr_fun hf0 (DirectSum.of U 0 ⟨1, h1mem⟩)
    rw [show f (DirectSum.of U 0 ⟨1, h1mem⟩) = topVec by
      change (algebraMapInv (1 : ExteriorAlgebra ℚ (Fin 2 → ℚ))) • topVec = topVec; simp,
      LinearMap.zero_apply, htop_eq] at hval
    exact b.ExteriorAlgebra.ne_zero Finset.univ (eW.injective (by rw [hval, map_zero]))
  · change IsInDegree (i + -2) ((algebraMapInv
      (((DirectSum.of U i u 0 : U 0) : ExteriorAlgebra ℚ (Fin 2 → ℚ)))) • topVec)
    by_cases hi : 0 = i; · subst hi; rw [zero_add]; exact IsInDegree.smul (isInDegree_of (-2) _) _
    · rw [DirectSum.of_eq_of_ne i 0 u hi, ZeroMemClass.coe_zero, map_zero, zero_smul]
      exact isInDegree_zero _
  · by_contra hg_ne
    have hbound := degree_bound_of_nonzero_graded_hom (R := ℚ) (V := Fin 2 → ℚ)
      hU_act hW_act (i_min := 0) (h_max := 0) hU_low eBasis (fun _ ↦ 0)
      (fun _ ↦ heBasis_deg) (fun _ ↦ le_refl 0) hg_ne hg
    rw [show Module.finrank ℚ (Fin 2 → ℚ) = 2 by simp] at hbound; omega
end Witnesses
end ExteriorAlgebra
