module

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.Semisimple.Defs
public import Mathlib.Algebra.Lie.Submodule
public import Mathlib.Algebra.Lie.TensorProduct
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import Mathlib.Algebra.Lie.AdjointAction.Basic
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Engel
import Mathlib.Algebra.Lie.Killing
import Mathlib.Algebra.Lie.LieTheorem
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.Algebra.Lie.Semisimple.Lemmas
import Mathlib.Algebra.Lie.TraceForm
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Projection
import Mathlib.Order.CompactlyGenerated.Intervals

/-!
# Weyl's Complete Reducibility Theorem and Tensor-Product Semisimplicity

This file develops complete reducibility for finite-dimensional representations of Lie algebras
in characteristic zero:

1. `Dwork.IsLieSemisimple`: every Lie submodule admits a complementary Lie submodule, together
   with its lattice-theoretic characterization via atomic (irreducible) Lie submodules.
2. `Dwork.weyl_complete_reducibility`: **Weyl's Complete Reducibility Theorem** for finite-
   dimensional representations of semisimple (`LieAlgebra.HasTrivialRadical`) Lie algebras in
   characteristic zero, proved via the Casimir operator of a nondegenerate trace form.
3. `Dwork.IsCenterDiag` and `Dwork.reductive_split_of_faithful_isLieSemisimple`: simultaneous
   diagonalizability of the center and the reductive decomposition `L = Z(L) ⊕ [L, L]` with
   `[L, L]` semisimple for any Lie algebra admitting a faithful finite-dimensional semisimple
   representation over an algebraically closed field of characteristic zero.
4. `Dwork.isLieSemisimple_of_faithful_isCenterDiag`,
   `Dwork.isLieSemisimple_tensorProduct_of_faithful`, and
   `Dwork.isLieSemisimple_dual_of_faithful`: Chevalley–Weyl semisimplicity of tensor products
   and duals of finite-dimensional semisimple representations.
-/

@[expose] public section

noncomputable section

namespace Dwork

open scoped TensorProduct

/-! ### Semisimple Lie modules -/

section SemisimpleAPI

/-- A Lie module `M` over `L` is semisimple (completely reducible) if every `L`-submodule
admits a complementary `L`-submodule. -/
def IsLieSemisimple (K L M : Type*) [CommRing K] [LieRing L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] : Prop :=
  ∀ P : LieSubmodule K L M, ∃ Q : LieSubmodule K L M, IsCompl P Q

variable {K L M : Type*} [CommRing K] [LieRing L]
  [AddCommGroup M] [Module K M] [LieRingModule L M]

lemma isLieSemisimple_of_isIrreducible [LieModule.IsIrreducible K L M] :
    IsLieSemisimple K L M := by
  intro P
  rcases IsSimpleOrder.eq_bot_or_eq_top P with rfl | rfl
  · exact ⟨⊤, isCompl_bot_top⟩
  · exact ⟨⊥, isCompl_top_bot⟩

@[simp]
lemma isLieSemisimple_of_subsingleton [Subsingleton M] : IsLieSemisimple K L M := by
  intro P
  refine ⟨⊥, ?_⟩
  have hP : P = ⊥ := Subsingleton.elim P ⊥
  have htop : (⊤ : LieSubmodule K L M) = ⊥ := Subsingleton.elim ⊤ ⊥
  rw [hP, isCompl_iff, disjoint_iff, codisjoint_iff, htop, inf_idem, sup_idem]
  exact ⟨rfl, rfl⟩

lemma isAtom_iff_isIrreducible (S : LieSubmodule K L M) :
    IsAtom S ↔ LieModule.IsIrreducible K L S := by
  constructor
  · intro hS
    have hnt : Nontrivial S := (LieSubmodule.nontrivial_iff_ne_bot K L M).mpr hS.1
    refine LieModule.IsIrreducible.mk fun T hT => ?_
    have hmap_le : T.map S.incl ≤ S := by
      rintro x ⟨y, _, rfl⟩
      exact y.property
    have hmap_ne : T.map S.incl ≠ ⊥ := by
      intro hbot
      apply hT
      rw [eq_bot_iff]
      intro y hy
      have hy0 : (y : M) = 0 := by
        have hmem : (y : M) ∈ (⊥ : LieSubmodule K L M) := by
          rw [← hbot]
          exact LieSubmodule.mem_map_of_mem hy
        simpa using hmem
      exact Subtype.ext hy0
    have hmap_eq : T.map S.incl = S := (hS.le_iff.mp hmap_le).resolve_left hmap_ne
    rw [eq_top_iff]
    intro y _
    have hmem : (y : M) ∈ T.map S.incl := hmap_eq.symm ▸ y.property
    rcases (LieSubmodule.mem_map (y : M)).mp hmem with ⟨z, hz, hzy⟩
    have heq : z = y := Subtype.ext hzy
    exact heq ▸ hz
  · intro hIrr
    have hnt : Nontrivial S := LieModule.nontrivial_of_isIrreducible K L S
    refine ⟨(LieSubmodule.nontrivial_iff_ne_bot K L M).mp hnt, fun T hTS => ?_⟩
    set T' : LieSubmodule K L S := T.comap S.incl
    rcases IsSimpleOrder.eq_bot_or_eq_top T' with hbot | htop
    · rw [eq_bot_iff]
      intro x hx
      have hx' : (⟨x, hTS.le hx⟩ : S) ∈ T' := hx
      rw [hbot, LieSubmodule.mem_bot] at hx'
      exact congrArg Subtype.val hx'
    · exfalso
      apply hTS.ne
      refine le_antisymm hTS.le fun x hx => ?_
      have hx' : (⟨x, hx⟩ : S) ∈ T' := htop ▸ LieSubmodule.mem_top _
      exact hx'

lemma isLieSemisimple_iff_sSup_atoms_eq_top :
    IsLieSemisimple K L M ↔ sSup {S : LieSubmodule K L M | IsAtom S} = ⊤ := by
  constructor
  · intro h
    have hcomp : ComplementedLattice (LieSubmodule K L M) := ⟨h⟩
    have hatom : IsAtomistic (LieSubmodule K L M) := isAtomistic_of_complementedLattice
    exact sSup_atoms_eq_top
  · intro h
    have hcomp : ComplementedLattice (LieSubmodule K L M) :=
      complementedLattice_of_sSup_atoms_eq_top h
    exact hcomp.exists_isCompl

lemma isLieSemisimple_submodule (h : IsLieSemisimple K L M) (N : LieSubmodule K L M) :
    IsLieSemisimple K L N := by
  intro P
  obtain ⟨Q, hQ⟩ := h (P.map N.incl)
  refine ⟨Q.comap N.incl, ?_⟩
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  constructor
  · rw [eq_bot_iff]
    rintro ⟨x, hxN⟩ ⟨hxP, hxQ⟩
    have hmem : x ∈ P.map N.incl ⊓ Q :=
      ⟨LieSubmodule.mem_map_of_mem hxP, hxQ⟩
    rw [hQ.disjoint.eq_bot, LieSubmodule.mem_bot] at hmem
    exact Subtype.ext hmem
  · rw [eq_top_iff]
    rintro ⟨x, hxN⟩ _
    have hxsup : x ∈ P.map N.incl ⊔ Q := hQ.codisjoint.eq_top ▸ LieSubmodule.mem_top x
    rw [LieSubmodule.mem_sup] at hxsup
    rcases hxsup with ⟨p, hp, q, hq, rfl⟩
    rcases (LieSubmodule.mem_map p).mp hp with ⟨p', hp', rfl⟩
    have hqN : q ∈ N := by
      have hsub : (p' : M) + q - (p' : M) ∈ N := N.sub_mem hxN p'.property
      simpa using hsub
    rw [LieSubmodule.mem_sup]
    exact ⟨p', hp', ⟨q, hqN⟩, hq, Subtype.ext rfl⟩

lemma isLieSemisimple_of_iSup_eq_top {ι : Type*} (N : ι → LieSubmodule K L M)
    (hN : ∀ i, IsLieSemisimple K L (N i)) (htop : ⨆ i, N i = ⊤) :
    IsLieSemisimple K L M := by
  rw [isLieSemisimple_iff_sSup_atoms_eq_top, eq_top_iff, ← htop, iSup_le_iff]
  intro i
  have hsi : sSup {S : LieSubmodule K L (N i) | IsAtom S} = ⊤ :=
    isLieSemisimple_iff_sSup_atoms_eq_top.mp (hN i)
  have hmap_top : (⊤ : LieSubmodule K L (N i)).map (N i).incl = N i := by
    ext x
    simp
  rw [← hmap_top, ← hsi, (LieSubmodule.gc_map_comap (N i).incl).l_sSup]
  refine iSup₂_le fun S hS => le_sSup ?_
  change IsAtom (S.map (N i).incl)
  rw [isAtom_iff_isIrreducible]
  have hIrr : LieModule.IsIrreducible K L S := (isAtom_iff_isIrreducible S).mp hS
  have hntS : Nontrivial S := LieModule.nontrivial_of_isIrreducible K L S
  have hnt : Nontrivial (S.map (N i).incl) := by
    obtain ⟨s, hs⟩ := exists_ne (0 : S)
    refine nontrivial_of_ne ⟨(s : M), LieSubmodule.mem_map_of_mem s.property⟩ 0 ?_
    intro heq
    apply hs
    have h0 : ((s : N i) : M) = 0 := congrArg Subtype.val heq
    exact Subtype.ext (Subtype.ext h0)
  refine LieModule.IsIrreducible.mk fun T hT => ?_
  set T' : LieSubmodule K L S :=
    { toSubmodule :=
        { carrier := {s : S | (s : M) ∈ T.map (S.map (N i).incl).incl}
          add_mem' := fun ha hb => (T.map (S.map (N i).incl).incl).add_mem ha hb
          zero_mem' := (T.map (S.map (N i).incl).incl).zero_mem
          smul_mem' := fun c _ ha => (T.map (S.map (N i).incl).incl).smul_mem c ha }
      lie_mem := fun ha => (T.map (S.map (N i).incl).incl).lie_mem ha }
  have hT'ne : T' ≠ ⊥ := by
    intro hbot
    apply hT
    rw [eq_bot_iff]
    rintro ⟨x, hx⟩ hxT
    rcases (LieSubmodule.mem_map x).mp hx with ⟨s, hs, rfl⟩
    have hsT' : (⟨s, hs⟩ : S) ∈ T' := LieSubmodule.mem_map_of_mem hxT
    rw [hbot, LieSubmodule.mem_bot] at hsT'
    have h0 : (s : M) = 0 := congrArg Subtype.val (congrArg Subtype.val hsT')
    exact Subtype.ext h0
  have hT'top : T' = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top T').resolve_left hT'ne
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ _
  rcases (LieSubmodule.mem_map x).mp hx with ⟨s, hs, rfl⟩
  have hsT' : (⟨s, hs⟩ : S) ∈ T' := hT'top ▸ LieSubmodule.mem_top _
  rcases (LieSubmodule.mem_map (s : M)).mp hsT' with ⟨t, ht, hts⟩
  have heq : t = ⟨(s : M), hx⟩ := Subtype.ext hts
  exact heq ▸ ht

end SemisimpleAPI

/-! ### Semisimple Lie algebras, trace forms, and the Casimir operator -/

section CasimirAndWeyl

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma derivedSeries_one_eq_top_of_hasTrivialRadical {K L : Type*}
    [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [Module.Finite K L]
    [LieAlgebra.HasTrivialRadical K L] :
    LieAlgebra.derivedSeries K L 1 = ⊤ := by
  set D : LieIdeal K L := LieAlgebra.derivedSeries K L 1
  have hcompl : IsCompl D D.killingCompl := LieIdeal.isCompl_killingCompl D
  have hab : IsLieAbelian D.killingCompl := by
    rw [LieSubmodule.lie_abelian_iff_lie_self_eq_bot, LieSubmodule.lie_eq_bot_iff]
    intro x hx y hy
    have hmemD : ⁅x, y⁆ ∈ D :=
      LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)
    have hmemK : ⁅x, y⁆ ∈ D.killingCompl := D.killingCompl.lie_mem hy
    have hbot : ⁅x, y⁆ ∈ (⊥ : LieIdeal K L) := hcompl.disjoint.le_bot ⟨hmemD, hmemK⟩
    exact (LieSubmodule.mem_bot _).mp hbot
  have hKbot : D.killingCompl = ⊥ :=
    LieAlgebra.IsKilling.ideal_eq_bot_of_isLieAbelian D.killingCompl
  have hsup : D ⊔ D.killingCompl = ⊤ := hcompl.codisjoint.eq_top
  rwa [hKbot, sup_bot_eq] at hsup

private lemma hasTrivialRadical_of_ideal {K L : Type*}
    [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [Module.Finite K L]
    [LieAlgebra.HasTrivialRadical K L] (I : LieIdeal K L) :
    LieAlgebra.HasTrivialRadical K I := by
  rw [LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals]
  intro A hA
  have hcompl : IsCompl I I.killingCompl := LieIdeal.isCompl_killingCompl I
  let A' : LieIdeal K L :=
    { toSubmodule := A.toSubmodule.map I.incl.toLinearMap
      lie_mem := by
        rintro z _ ⟨a, ha, rfl⟩
        have hz : z ∈ I ⊔ I.killingCompl := hcompl.codisjoint.eq_top ▸ LieSubmodule.mem_top z
        rw [LieSubmodule.mem_sup] at hz
        rcases hz with ⟨x, hx, y, hy, rfl⟩
        rw [add_lie]
        have hy0 : ⁅y, (a : L)⁆ = 0 := by
          have hmem : ⁅y, (a : L)⁆ ∈ I ⊓ I.killingCompl :=
            ⟨LieSubmodule.lie_mem _ a.property, lie_mem_left K L I.killingCompl y (a : L) hy⟩
          rw [hcompl.disjoint.eq_bot] at hmem
          exact (LieSubmodule.mem_bot _).mp hmem
        change ⁅x, (a : L)⁆ + ⁅y, (a : L)⁆ ∈ A.toSubmodule.map I.incl.toLinearMap
        rw [hy0, add_zero]
        exact ⟨⁅(⟨x, hx⟩ : I), a⁆, A.lie_mem ha, rfl⟩ }
  have hA'ab : IsLieAbelian A' := by
    rw [LieSubmodule.lie_abelian_iff_lie_self_eq_bot, LieSubmodule.lie_eq_bot_iff]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    have hzero : ⁅a, b⁆ = 0 := by
      have h' : (⁅(⟨a, ha⟩ : A), ⟨b, hb⟩⁆ : A) = 0 := trivial_lie_zero _ _ _ _
      exact congrArg Subtype.val h'
    exact congrArg Subtype.val hzero
  have hA'bot : A' = ⊥ := LieAlgebra.IsKilling.ideal_eq_bot_of_isLieAbelian A'
  rw [eq_bot_iff]
  intro a ha
  have hmem : (a : L) ∈ (⊥ : LieIdeal K L) := by
    rw [← hA'bot]
    exact ⟨a, ha, rfl⟩
  exact Subtype.ext ((LieSubmodule.mem_bot _).mp hmem)

private lemma traceForm_nondegenerate_of_isFaithful {K L V : Type*}
    [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [LieAlgebra.HasTrivialRadical K L]
    [AddCommGroup V] [Module K V] [Module.Finite K V] [LieRingModule L V] [LieModule K L V]
    [LieModule.IsFaithful K L V] :
    (LieModule.traceForm K L V).Nondegenerate := by
  set B := LieModule.traceForm K L V
  refine (LieModule.traceForm_isSymm K L V).isRefl.nondegenerate_iff_separatingLeft.mpr ?_
  rw [LinearMap.separatingLeft_iff_ker_eq_bot]
  let R : LieIdeal K L :=
    LieAlgebra.InvariantForm.orthogonal B (LieModule.traceForm_lieInvariant K L V) ⊤
  have hR_ker : R.toSubmodule = LinearMap.ker B := by
    ext x
    simp only [LieSubmodule.mem_toSubmodule, R, LieAlgebra.InvariantForm.mem_orthogonal,
      LieSubmodule.mem_top, forall_true_left, LinearMap.mem_ker, LinearMap.ext_iff,
      LinearMap.zero_apply]
    constructor
    · intro h y
      rw [LieModule.traceForm_comm K L V x y]
      exact h y
    · intro h y
      rw [LieModule.traceForm_comm K L V y x]
      exact h y
  suffices hRbot : R = ⊥ by
    rw [← hR_ker, hRbot]
    rfl
  suffices hRsolv : LieAlgebra.IsSolvable R from
    LieAlgebra.HasTrivialRadical.eq_bot_of_isSolvable R
  have htf : LieModule.traceForm K R V = 0 := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    change B x y = 0
    exact (LieAlgebra.InvariantForm.mem_orthogonal B _ ⊤ y).mp hy x (LieSubmodule.mem_top x)
  have hnilp_mod : LieModule.IsNilpotent (LieAlgebra.derivedSeries K R 1) V :=
    LieModule.isNilpotent_derivedSeries_of_traceForm_eq_zero htf
  set A : LieIdeal K R := LieAlgebra.derivedSeries K R 1
  have hfaithA : LieModule.IsFaithful K A V := by
    rw [LieModule.isFaithful_iff']
    intro a ha
    have h0 : ((a : R) : L) = 0 :=
      (LieModule.isFaithful_iff' (R := K) (L := L) (M := V)).mp inferInstance _ ha
    exact Subtype.ext (Subtype.ext h0)
  set φ : A →ₗ⁅K⁆ Module.End K V := LieModule.toEnd K A V
  have hφ_inj : Function.Injective φ := LieModule.IsFaithful.injective_toEnd
  have hnilp_range : LieRing.IsNilpotent φ.range := by
    rw [LieAlgebra.isNilpotent_iff_forall (R := K)]
    rintro ⟨_, a, rfl⟩
    apply LieAlgebra.isNilpotent_ad_of_isNilpotent
    exact (LieModule.isNilpotent_iff_forall' (R := K)).mp hnilp_mod a
  have hsolv_range : LieAlgebra.IsSolvable φ.range := inferInstance
  have hsolvA : LieAlgebra.IsSolvable A :=
    (LieAlgebra.solvable_iff_equiv_solvable (LieEquiv.ofInjective φ hφ_inj)).mpr hsolv_range
  obtain ⟨k, hk⟩ := LieAlgebra.IsSolvable.solvable K A
  rw [LieIdeal.derivedSeries_eq_bot_iff] at hk
  refine LieAlgebra.IsSolvable.mk (R := K) (k := k + 1) ?_
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_add,
    LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_zero]
  exact hk

private def casimir {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L] [Module.Finite K L]
    (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate)
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] : Module.End K M :=
  let b := Module.finBasis K L
  let b' := B.dualBasis hB b
  ∑ i, LieModule.toEnd K L M (b i) ∘ₗ LieModule.toEnd K L M (b' i)

private lemma casimir_apply {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate)
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] (m : M) :
    casimir B hB m =
      ∑ i, ⁅Module.finBasis K L i, ⁅B.dualBasis hB (Module.finBasis K L) i, m⁆⁆ := by
  simp [casimir]

private lemma casimir_lie {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate)
    (hB_symm : B.IsSymm) (hB_inv : B.lieInvariant L)
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] (x : L) (m : M) :
    casimir B hB ⁅x, m⁆ = ⁅x, casimir B hB m⁆ := by
  let b := Module.finBasis K L
  let b' := B.dualBasis hB b
  have hb_dual : B.dualBasis hB b' = b := B.dualBasis_dualBasis hB hB_symm b
  have hexp_b : ∀ v : L, v = ∑ j, B v (b' j) • b j := by
    intro v
    conv_lhs => rw [← b.sum_repr v]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [← hb_dual, B.dualBasis_repr_apply hB b' v j]
  have hexp_b' : ∀ v : L, v = ∑ j, B v (b j) • b' j := by
    intro v
    conv_lhs => rw [← b'.sum_repr v]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    exact B.dualBasis_repr_apply hB b v j
  have hdiff : ⁅x, casimir B hB m⁆ - casimir B hB ⁅x, m⁆ =
      (∑ i, ⁅⁅x, b i⁆, ⁅b' i, m⁆⁆) + (∑ i, ⁅b i, ⁅⁅x, b' i⁆, m⁆⁆) := by
    rw [casimir_apply, casimir_apply, lie_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ⁅x, ⁅b i, ⁅b' i, m⁆⁆⁆ =
        ⁅⁅x, b i⁆, ⁅b' i, m⁆⁆ + ⁅b i, ⁅x, ⁅b' i, m⁆⁆⁆ :=
      leibniz_lie x (b i) ⁅b' i, m⁆
    have h2 : ⁅x, ⁅b' i, m⁆⁆ = ⁅⁅x, b' i⁆, m⁆ + ⁅b' i, ⁅x, m⁆⁆ :=
      leibniz_lie x (b' i) m
    rw [h1, h2, lie_add]
    abel
  have hsum1 : ∑ i, ⁅⁅x, b i⁆, ⁅b' i, m⁆⁆ =
      ∑ i, ∑ j, B ⁅x, b i⁆ (b' j) • ⁅b j, ⁅b' i, m⁆⁆ := by
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [hexp_b ⁅x, b i⁆]
    rw [sum_lie]
    refine Finset.sum_congr rfl fun j _ => smul_lie _ _ _
  have hsum2 : ∑ i, ⁅b i, ⁅⁅x, b' i⁆, m⁆⁆ =
      ∑ i, ∑ j, B ⁅x, b' j⁆ (b i) • ⁅b j, ⁅b' i, m⁆⁆ := by
    have hstep : ∑ i, ⁅b i, ⁅⁅x, b' i⁆, m⁆⁆ =
        ∑ i, ∑ j, B ⁅x, b' i⁆ (b j) • ⁅b i, ⁅b' j, m⁆⁆ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_lhs => rw [hexp_b' ⁅x, b' i⁆]
      rw [sum_lie, lie_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [smul_lie, lie_smul]
    rw [hstep, Finset.sum_comm]
  have hzero : ⁅x, casimir B hB m⁆ - casimir B hB ⁅x, m⁆ = 0 := by
    rw [hdiff, hsum1, hsum2, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← add_smul]
    have hc : B ⁅x, b i⁆ (b' j) + B ⁅x, b' j⁆ (b i) = 0 := by
      rw [hB_inv x (b i) (b' j), hB_symm.eq (b i) ⁅x, b' j⁆, neg_add_cancel]
    rw [hc, zero_smul]
  exact (sub_eq_zero.mp hzero).symm

private lemma trace_casimir_traceForm {K L V : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] [AddCommGroup V] [Module K V]
    [LieRingModule L V] [LieModule K L V]
    (hB : (LieModule.traceForm K L V).Nondegenerate) :
    LinearMap.trace K V (casimir (LieModule.traceForm K L V) hB (M := V)) =
      (Module.finrank K L : K) := by
  set B := LieModule.traceForm K L V
  let b := Module.finBasis K L
  let b' := B.dualBasis hB b
  change LinearMap.trace K V
    (∑ i, LieModule.toEnd K L V (b i) ∘ₗ LieModule.toEnd K L V (b' i)) = _
  rw [map_sum]
  have hB_symm : B.IsSymm := ⟨LieModule.traceForm_comm K L V⟩
  have hterm : ∀ i, LinearMap.trace K V
      (LieModule.toEnd K L V (b i) ∘ₗ LieModule.toEnd K L V (b' i)) = 1 := by
    intro i
    change B (b i) (b' i) = 1
    rw [B.apply_dualBasis_right hB hB_symm b i i]
    simp
  simp [hterm]

private lemma finrank_compl_of_isCompl {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    [Module.Finite K M] {P Q : Submodule K M} (h : IsCompl P Q) :
    Module.finrank K P + Module.finrank K Q = Module.finrank K M := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq P Q
  rw [h.codisjoint.eq_top, h.disjoint.eq_bot, finrank_top, finrank_bot, add_zero] at h1
  exact h1.symm

private lemma exists_isCompl_of_codim_one {K L : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [Module.Finite K L] [LieAlgebra.HasTrivialRadical K L] :
    ∀ (n : ℕ) {M : Type*} [AddCommGroup M] [Module K M] [Module.Finite K M]
      [LieRingModule L M] [LieModule K L M] (P : LieSubmodule K L M),
      Module.finrank K P = n →
      Module.finrank K (M ⧸ P) = 1 →
      (∀ (x : L) (m : M), ⁅x, m⁆ ∈ P) →
      ∃ Q : LieSubmodule K L M, IsCompl P Q := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M _ _ _ _ _ P hPdim hcodim hact
    by_cases hPbot : P = ⊥
    · exact ⟨⊤, hPbot ▸ isCompl_bot_top⟩
    by_cases hPatom : IsAtom P
    · -- Case 3: `P` is irreducible.
      have hIrrP : LieModule.IsIrreducible K L P := (isAtom_iff_isIrreducible P).mp hPatom
      set I : LieIdeal K L := LieModule.ker K L P
      by_cases hItop : I = ⊤
      · -- Subcase 3a: `L` acts trivially on `P`, hence `[L, L] = L` acts trivially on `M`.
        have hPkill : ∀ (x : L) (p : M), p ∈ P → ⁅x, p⁆ = 0 := by
          intro x p hp
          have hxI : x ∈ I := hItop ▸ LieSubmodule.mem_top x
          rw [LieModule.mem_ker] at hxI
          exact congrArg Subtype.val (hxI ⟨p, hp⟩)
        have hMkill : ∀ (x : L) (m : M), ⁅x, m⁆ = 0 := by
          intro x m
          have hxD : x ∈ Submodule.span K {⁅u, v⁆ | (u : L) (v : L)} := by
            rw [← LieAlgebra.coe_derivedSeries_one_eq,
              derivedSeries_one_eq_top_of_hasTrivialRadical]
            exact LieSubmodule.mem_top (R := K) (L := L) (M := L) x
          induction hxD using Submodule.span_induction with
          | mem z hz =>
            rcases hz with ⟨u, v, rfl⟩
            rw [lie_lie, hPkill u _ (hact v m), hPkill v _ (hact u m), sub_self]
          | zero => simp
          | add u v _ _ hu hv => rw [add_lie, hu, hv, add_zero]
          | smul c u _ hu => rw [smul_lie, hu, smul_zero]
        obtain ⟨Q₀, hQ₀⟩ := Submodule.exists_isCompl P.toSubmodule
        refine ⟨{ toSubmodule := Q₀
                  lie_mem := fun {x m} _ => by rw [hMkill x m]; exact Q₀.zero_mem }, ?_⟩
        rwa [← LieSubmodule.isCompl_toSubmodule]
      · -- Subcase 3b: `L` acts nontrivially on irreducible `P`.
        set J : LieIdeal K L := I.killingCompl
        have hIJ : IsCompl I J := LieIdeal.isCompl_killingCompl I
        have hItriv : LieAlgebra.HasTrivialRadical K I := hasTrivialRadical_of_ideal I
        have hJtriv : LieAlgebra.HasTrivialRadical K J := hasTrivialRadical_of_ideal J
        have hJne : J ≠ ⊥ := by
          intro hbot
          apply hItop
          have hsup : I ⊔ J = ⊤ := hIJ.codisjoint.eq_top
          rwa [hbot, sup_bot_eq] at hsup
        have hJnt : Nontrivial J := (LieSubmodule.nontrivial_iff_ne_bot K L L).mpr hJne
        have hPkillI : ∀ (x : I) (p : M), p ∈ P → ⁅(x : L), p⁆ = 0 := by
          intro x p hp
          have hxI : (x : L) ∈ I := x.property
          rw [LieModule.mem_ker] at hxI
          exact congrArg Subtype.val (hxI ⟨p, hp⟩)
        have hIkillM : ∀ (x : I) (m : M), ⁅(x : L), m⁆ = 0 := by
          intro x m
          have hxD : x ∈ Submodule.span K {⁅u, v⁆ | (u : I) (v : I)} := by
            rw [← LieAlgebra.coe_derivedSeries_one_eq,
              derivedSeries_one_eq_top_of_hasTrivialRadical]
            exact LieSubmodule.mem_top (R := K) (L := I) (M := I) x
          induction hxD using Submodule.span_induction with
          | mem z hz =>
            rcases hz with ⟨u, v, rfl⟩
            change ⁅⁅(u : L), (v : L)⁆, m⁆ = 0
            rw [lie_lie, hPkillI u _ (hact v m), hPkillI v _ (hact u m), sub_self]
          | zero => simp
          | add u v _ _ hu hv =>
            change ⁅(u : L) + (v : L), m⁆ = 0
            rw [add_lie, hu, hv, add_zero]
          | smul c u _ hu =>
            change ⁅c • (u : L), m⁆ = 0
            rw [smul_lie, hu, smul_zero]
        have hfaithJP : LieModule.IsFaithful K J P := by
          rw [LieModule.isFaithful_iff']
          intro y hy
          have hyI : (y : L) ∈ I := by
            rw [LieModule.mem_ker]
            exact hy
          have hybot : (y : L) ∈ (⊥ : LieIdeal K L) := hIJ.disjoint.le_bot ⟨hyI, y.property⟩
          exact Subtype.ext ((LieSubmodule.mem_bot _).mp hybot)
        set B := LieModule.traceForm K J P
        have hB : B.Nondegenerate := traceForm_nondegenerate_of_isFaithful (L := J) (V := P)
        have hB_symm : B.IsSymm := ⟨LieModule.traceForm_comm K J P⟩
        have hB_inv : B.lieInvariant J := LieModule.traceForm_lieInvariant K J P
        let C_M : Module.End K M := casimir B hB
        let C_P : Module.End K P := casimir B hB
        have hCM_memP : ∀ m : M, C_M m ∈ P := by
          intro m
          rw [casimir_apply]
          refine P.sum_mem fun i _ => ?_
          exact hact _ _
        have hCM_lie : ∀ (z : L) (m : M), C_M ⁅z, m⁆ = ⁅z, C_M m⁆ := by
          intro z m
          have hz : z ∈ I ⊔ J := hIJ.codisjoint.eq_top ▸ LieSubmodule.mem_top z
          rw [LieSubmodule.mem_sup] at hz
          rcases hz with ⟨x, hx, y, hy, rfl⟩
          rw [add_lie, hIkillM ⟨x, hx⟩ m, zero_add, add_lie,
            hIkillM ⟨x, hx⟩ (C_M m), zero_add]
          exact casimir_lie B hB hB_symm hB_inv ⟨y, hy⟩ m
        let C_M_hom : M →ₗ⁅K,L⁆ M :=
          { toLinearMap := C_M
            map_lie' := fun {z m} => hCM_lie z m }
        have hCP_coe : ∀ p : P, (C_P p : M) = C_M (p : M) := by
          intro p
          change P.incl (C_P p) = C_M (p : M)
          simp only [C_P, C_M, casimir_apply, map_sum]
          rfl
        let C_P_hom : P →ₗ⁅K,L⁆ P :=
          { toLinearMap := C_P
            map_lie' := fun {z p} => by
              apply Subtype.ext
              change (C_P ⁅z, p⁆ : M) = ⁅z, (C_P p : M)⁆
              rw [hCP_coe, hCP_coe]
              exact hCM_lie z p }
        have hCP_ne : C_P_hom ≠ 0 := by
          intro hzero
          have htr := trace_casimir_traceForm (L := J) (V := P) hB
          have hCP0 : C_P = 0 := congrArg LieModuleHom.toLinearMap hzero
          rw [show casimir B hB (M := P) = C_P from rfl, hCP0, map_zero] at htr
          have hpos : 0 < Module.finrank K J := Module.finrank_pos
          exact Nat.cast_ne_zero.mpr hpos.ne' htr.symm
        have hCP_ker : C_P_hom.ker = ⊥ := by
          refine (IsSimpleOrder.eq_bot_or_eq_top C_P_hom.ker).resolve_right ?_
          intro htop
          apply hCP_ne
          apply LieModuleHom.ext
          intro p
          have hp : p ∈ C_P_hom.ker := htop ▸ LieSubmodule.mem_top p
          exact LieModuleHom.mem_ker.mp hp
        have hCP_range : C_P_hom.range = ⊤ := by
          refine (IsSimpleOrder.eq_bot_or_eq_top C_P_hom.range).resolve_left ?_
          intro hbot
          apply hCP_ne
          apply LieModuleHom.ext
          intro p
          have hmem : C_P_hom p ∈ C_P_hom.range :=
            (LieModuleHom.mem_range C_P_hom (C_P_hom p)).mpr ⟨p, rfl⟩
          rw [hbot] at hmem
          exact (LieSubmodule.mem_bot (R := K) (L := L) (M := P) _).mp hmem
        refine ⟨C_M_hom.ker, ?_⟩
        rw [isCompl_iff, disjoint_iff, codisjoint_iff]
        constructor
        · rw [eq_bot_iff]
          rintro m ⟨hmP, hmker⟩
          have h0 : C_P_hom ⟨m, hmP⟩ = 0 := by
            apply Subtype.ext
            change (C_P ⟨m, hmP⟩ : M) = 0
            rw [hCP_coe]
            exact LieModuleHom.mem_ker.mp hmker
          have hmem : (⟨m, hmP⟩ : P) ∈ C_P_hom.ker := LieModuleHom.mem_ker.mpr h0
          rw [hCP_ker, LieSubmodule.mem_bot] at hmem
          exact congrArg Subtype.val hmem
        · rw [eq_top_iff]
          intro m _
          have hcm : (⟨C_M m, hCM_memP m⟩ : P) ∈ C_P_hom.range :=
            hCP_range ▸ LieSubmodule.mem_top _
          rcases (LieModuleHom.mem_range C_P_hom _).mp hcm with ⟨p, hp⟩
          rw [LieSubmodule.mem_sup]
          refine ⟨(p : M), p.property, m - (p : M), ?_, add_sub_cancel _ _⟩
          rw [LieModuleHom.mem_ker]
          change C_M (m - (p : M)) = 0
          rw [map_sub, ← hCP_coe p]
          have hpeq : (C_P p : M) = C_M m := congrArg Subtype.val hp
          rw [hpeq, sub_self]
    · -- Case 2: `P ≠ ⊥` and `P` is not an atom, so `∃ W, W ≠ ⊥ ∧ W < P`.
      have hexW : ∃ W : LieSubmodule K L M, W ≠ ⊥ ∧ W < P := by
        unfold IsAtom at hPatom
        push Not at hPatom
        obtain ⟨W, hWP, hWne⟩ := hPatom hPbot
        exact ⟨W, hWne, hWP⟩
      obtain ⟨W, hWne, hWP⟩ := hexW
      let π : M →ₗ⁅K,L⁆ M ⧸ W := LieSubmodule.Quotient.mk' W
      set P' : LieSubmodule K L (M ⧸ W) := P.map π
      have hW_pos : 0 < Module.finrank K W := by
        have hntW : Nontrivial W := (LieSubmodule.nontrivial_iff_ne_bot K L M).mpr hWne
        exact Module.finrank_pos
      have hW_lt_P : Module.finrank K W < Module.finrank K P :=
        Submodule.finrank_lt_finrank_of_lt hWP
      -- Compute `finrank K P' + finrank K W = finrank K P` via `π` restricted to `P`.
      let πP : P →ₗ[K] M ⧸ W := π.toLinearMap.comp P.toSubmodule.subtype
      have hkerπP : LinearMap.ker πP = W.toSubmodule.comap P.toSubmodule.subtype := by
        ext ⟨x, hx⟩
        simp [πP, π]
      have hrangeπP : LinearMap.range πP = P'.toSubmodule := by
        ext y
        simp only [LinearMap.mem_range, πP, LinearMap.comp_apply,
          LieSubmodule.mem_toSubmodule, P', LieSubmodule.mem_map]
        constructor
        · rintro ⟨⟨x, hx⟩, rfl⟩
          exact ⟨x, hx, rfl⟩
        · rintro ⟨x, hx, rfl⟩
          exact ⟨⟨x, hx⟩, rfl⟩
      have hkerπP_dim : Module.finrank K (LinearMap.ker πP) = Module.finrank K W := by
        rw [hkerπP]
        have e : (W.toSubmodule.comap P.toSubmodule.subtype) ≃ₗ[K] W.toSubmodule :=
          { toFun := fun ⟨⟨x, _⟩, hxW⟩ => ⟨x, hxW⟩
            invFun := fun ⟨x, hxW⟩ => ⟨⟨x, hWP.le hxW⟩, hxW⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        exact e.finrank_eq
      have hP_split : Module.finrank K P' + Module.finrank K W = Module.finrank K P := by
        have h := LinearMap.finrank_range_add_finrank_ker πP
        rw [hrangeπP, hkerπP_dim] at h
        exact h
      have hP'_lt : Module.finrank K P' < n := by omega
      have hMW_dim : Module.finrank K (M ⧸ W) + Module.finrank K W = Module.finrank K M :=
        Submodule.finrank_quotient_add_finrank W.toSubmodule
      have hMP_dim : Module.finrank K (M ⧸ P) + Module.finrank K P = Module.finrank K M :=
        Submodule.finrank_quotient_add_finrank P.toSubmodule
      have hMWP'_dim :
          Module.finrank K ((M ⧸ W) ⧸ P') + Module.finrank K P' = Module.finrank K (M ⧸ W) :=
        Submodule.finrank_quotient_add_finrank P'.toSubmodule
      have hP'_codim : Module.finrank K ((M ⧸ W) ⧸ P') = 1 := by omega
      have hact' : ∀ (x : L) (y : M ⧸ W), ⁅x, y⁆ ∈ P' := by
        intro x y
        obtain ⟨m, rfl⟩ := LieSubmodule.Quotient.surjective_mk' W y
        rw [← LieModuleHom.map_lie]
        exact LieSubmodule.mem_map_of_mem (hact x m)
      obtain ⟨Q', hQ'⟩ := ih (Module.finrank K P') hP'_lt P' rfl hP'_codim hact'
      have hQ'_dim : Module.finrank K Q' = 1 := by
        have h1 : Module.finrank K P' + Module.finrank K Q' = Module.finrank K (M ⧸ W) :=
          finrank_compl_of_isCompl (LieSubmodule.isCompl_toSubmodule.mpr hQ')
        omega
      set N : LieSubmodule K L M := Q'.comap π
      set WN : LieSubmodule K L N := W.comap N.incl
      have hWN_le : W ≤ N := by
        intro w hw
        rw [LieSubmodule.mem_comap]
        have h0 : π w = 0 := (LieSubmodule.Quotient.mk_eq_zero W).mpr hw
        rw [h0]
        exact Q'.zero_mem
      have hWN_dim : Module.finrank K WN = Module.finrank K W := by
        have e : WN.toSubmodule ≃ₗ[K] W.toSubmodule :=
          { toFun := fun ⟨⟨x, _⟩, hxW⟩ => ⟨x, hxW⟩
            invFun := fun ⟨x, hxW⟩ => ⟨⟨x, hWN_le hxW⟩, hxW⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        exact e.finrank_eq
      let πN : N →ₗ[K] M ⧸ W := π.toLinearMap.comp N.toSubmodule.subtype
      have hkerπN : LinearMap.ker πN = WN.toSubmodule := by
        ext ⟨x, hx⟩
        simp [πN, π, WN]
      have hrangeπN : LinearMap.range πN = Q'.toSubmodule := by
        ext y
        simp only [LinearMap.mem_range, πN, LinearMap.comp_apply,
          LieSubmodule.mem_toSubmodule]
        constructor
        · rintro ⟨⟨x, hx⟩, rfl⟩
          exact hx
        · intro hy
          obtain ⟨m, rfl⟩ := LieSubmodule.Quotient.surjective_mk' W y
          exact ⟨⟨m, hy⟩, rfl⟩
      have hN_dim : Module.finrank K N = Module.finrank K W + 1 := by
        have h := LinearMap.finrank_range_add_finrank_ker πN
        rw [hrangeπN, hkerπN] at h
        change Module.finrank K Q' + Module.finrank K WN = Module.finrank K N at h
        omega
      have hN_codim : Module.finrank K (N ⧸ WN) = 1 := by
        have h := Submodule.finrank_quotient_add_finrank WN.toSubmodule
        change Module.finrank K (N ⧸ WN) + Module.finrank K WN = Module.finrank K N at h
        omega
      have hactN : ∀ (x : L) (u : N), ⁅x, u⁆ ∈ WN := by
        intro x u
        rw [LieSubmodule.mem_comap]
        have hmemQ' : π ⁅x, (u : M)⁆ ∈ Q' := by
          rw [LieModuleHom.map_lie]
          exact Q'.lie_mem u.property
        have hmemP' : π ⁅x, (u : M)⁆ ∈ P' := LieSubmodule.mem_map_of_mem (hact x u)
        have hbot : π ⁅x, (u : M)⁆ ∈ (⊥ : LieSubmodule K L (M ⧸ W)) :=
          hQ'.disjoint.le_bot ⟨hmemP', hmemQ'⟩
        exact (LieSubmodule.Quotient.mk_eq_zero W).mp ((LieSubmodule.mem_bot _).mp hbot)
      have hWN_lt : Module.finrank K WN < n := by omega
      obtain ⟨QN, hQN⟩ := ih (Module.finrank K WN) hWN_lt WN rfl hN_codim hactN
      have hQN_dim : Module.finrank K QN = 1 := by
        have h1 : Module.finrank K WN + Module.finrank K QN = Module.finrank K N :=
          finrank_compl_of_isCompl (LieSubmodule.isCompl_toSubmodule.mpr hQN)
        omega
      set Q : LieSubmodule K L M := QN.map N.incl
      have hQ_dim : Module.finrank K Q = 1 := by
        have e : QN ≃ₗ[K] Q :=
          LinearEquiv.ofBijective
            (LinearMap.codRestrict Q.toSubmodule
              (N.toSubmodule.subtype.comp QN.toSubmodule.subtype)
              fun ⟨u, hu⟩ => ⟨u, hu, rfl⟩)
            ⟨by
                rintro ⟨⟨u, _⟩, _⟩ ⟨⟨v, _⟩, _⟩ h
                have huv : u = v := congrArg Subtype.val h
                exact Subtype.ext (Subtype.ext huv),
              fun ⟨x, hx⟩ => by
                rcases (LieSubmodule.mem_map x).mp hx with ⟨u, hu, rfl⟩
                exact ⟨⟨u, hu⟩, rfl⟩⟩
        rw [← e.finrank_eq, hQN_dim]
      refine ⟨Q, ?_⟩
      rw [isCompl_iff, disjoint_iff, codisjoint_iff]
      have hdisj : P ⊓ Q = ⊥ := by
        rw [eq_bot_iff]
        rintro m ⟨hmP, hmQ⟩
        rcases (LieSubmodule.mem_map m).mp hmQ with ⟨u, huQN, rfl⟩
        have hπP' : π (u : M) ∈ P' := LieSubmodule.mem_map_of_mem hmP
        have hπQ' : π (u : M) ∈ Q' := u.property
        have hπ0 : π (u : M) = 0 :=
          (LieSubmodule.mem_bot _).mp (hQ'.disjoint.le_bot ⟨hπP', hπQ'⟩)
        have huW : u ∈ WN := (LieSubmodule.Quotient.mk_eq_zero W).mp hπ0
        have hu0 : u = 0 :=
          (LieSubmodule.mem_bot _).mp (hQN.disjoint.le_bot ⟨huW, huQN⟩)
        exact congrArg Subtype.val hu0
      refine ⟨hdisj, ?_⟩
      rw [← LieSubmodule.toSubmodule_inj, LieSubmodule.sup_toSubmodule,
        LieSubmodule.top_toSubmodule]
      apply Submodule.eq_top_of_finrank_eq
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq P.toSubmodule Q.toSubmodule
      have hinf0 : Module.finrank K (P.toSubmodule ⊓ Q.toSubmodule : Submodule K M) = 0 := by
        have heq : (P.toSubmodule ⊓ Q.toSubmodule : Submodule K M) = ⊥ := by
          rw [← LieSubmodule.inf_toSubmodule, hdisj]
          rfl
        rw [heq, finrank_bot]
      change Module.finrank K (P.toSubmodule ⊔ Q.toSubmodule : Submodule K M) +
        Module.finrank K (P.toSubmodule ⊓ Q.toSubmodule : Submodule K M) =
        Module.finrank K P + Module.finrank K Q at hsup
      omega

/-- **Weyl's Complete Reducibility Theorem**: every finite-dimensional representation of a
finite-dimensional semisimple (`HasTrivialRadical`) Lie algebra over a field of characteristic
zero is completely reducible. -/
theorem weyl_complete_reducibility {K L M : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [Module.Finite K L] [LieAlgebra.HasTrivialRadical K L]
    [AddCommGroup M] [Module K M] [Module.Finite K M] [LieRingModule L M] [LieModule K L M] :
    IsLieSemisimple K L M := by
  intro P
  by_cases hPbot : P = ⊥
  · exact ⟨⊤, hPbot ▸ isCompl_bot_top⟩
  have hntP : Nontrivial P := (LieSubmodule.nontrivial_iff_ne_bot K L M).mpr hPbot
  -- Construct `H₀ ≤ H₁` inside `M →ₗ[K] P`.
  let H₁ : LieSubmodule K L (M →ₗ[K] P) :=
    { toSubmodule :=
        { carrier := {f : M →ₗ[K] P | ∃ c : K, ∀ p : P, f (p : M) = c • p}
          zero_mem' := ⟨0, fun p => by simp⟩
          add_mem' := by
            rintro f g ⟨cf, hcf⟩ ⟨cg, hcg⟩
            exact ⟨cf + cg, fun p => by simp [hcf p, hcg p, add_smul]⟩
          smul_mem' := by
            rintro a f ⟨c, hc⟩
            exact ⟨a * c, fun p => by simp [hc p, mul_smul]⟩ }
      lie_mem := by
        rintro x f ⟨c, hc⟩
        refine ⟨0, fun p => ?_⟩
        rw [LieHom.lie_apply, hc p, zero_smul]
        change ⁅x, c • p⁆ - f (⁅x, p⁆ : P) = 0
        rw [hc ⁅x, p⁆, lie_smul, sub_self] }
  let H₀ : LieSubmodule K L H₁ :=
    { toSubmodule :=
        { carrier := {f : H₁ | ∀ p : P, f.val (p : M) = 0}
          zero_mem' := fun _ => rfl
          add_mem' := fun hf hg p => by simp [hf p, hg p]
          smul_mem' := fun a f hf p => by simp [hf p] }
      lie_mem := by
        intro x f _ p
        rcases f.property with ⟨c, hc⟩
        change ⁅x, f.val (p : M)⁆ - f.val (⁅x, p⁆ : P) = 0
        rw [hc p, hc ⁅x, p⁆, lie_smul, sub_self] }
  have hactH : ∀ (x : L) (f : H₁), ⁅x, f⁆ ∈ H₀ := by
    intro x f p
    rcases f.property with ⟨c, hc⟩
    change ⁅x, f.val (p : M)⁆ - f.val (⁅x, p⁆ : P) = 0
    rw [hc p, hc ⁅x, p⁆, lie_smul, sub_self]
  -- Pick a linear functional `α` on `P` with `α p₀ = 1` to evaluate the scalar on `H₁`.
  have hPpos : 0 < Module.finrank K P := Module.finrank_pos
  let bP := Module.finBasis K P
  let idx0 : Fin (Module.finrank K P) := ⟨0, hPpos⟩
  let p₀ : P := bP idx0
  let α : Module.Dual K P := bP.dualBasis idx0
  have hαp₀ : α p₀ = 1 := by
    simp [α, p₀]
  let ev : H₁ →ₗ[K] K :=
    { toFun := fun f => α (f.val (p₀ : M))
      map_add' := fun f g => by simp
      map_smul' := fun a f => by simp }
  have hev_apply : ∀ (f : H₁) (c : K), (∀ p : P, f.val (p : M) = c • p) → ev f = c := by
    intro f c hc
    simp [ev, hc p₀, hαp₀]
  have hker_ev : LinearMap.ker ev = H₀.toSubmodule := by
    ext f
    simp only [LinearMap.mem_ker, LieSubmodule.mem_toSubmodule]
    rcases f.property with ⟨c, hc⟩
    rw [hev_apply f c hc]
    constructor
    · rintro rfl p
      simp [hc p]
    · intro hf0
      have h0 : c • p₀ = 0 := by rw [← hc p₀]; exact hf0 p₀
      have hp0_ne : p₀ ≠ 0 := bP.ne_zero idx0
      exact (smul_eq_zero.mp h0).resolve_right hp0_ne
  obtain ⟨R, hPR⟩ := Submodule.exists_isCompl P.toSubmodule
  let proj₀ : M →ₗ[K] P := P.toSubmodule.projectionOnto R hPR
  have hproj₀_apply : ∀ p : P, proj₀ (p : M) = (1 : K) • p := fun p => by
    rw [one_smul]
    exact Submodule.projectionOnto_apply_left hPR p
  have hproj₀_mem : proj₀ ∈ H₁ := ⟨1, hproj₀_apply⟩
  have hev_surj : Function.Surjective ev := by
    intro c
    refine ⟨c • ⟨proj₀, hproj₀_mem⟩, ?_⟩
    rw [map_smul, hev_apply ⟨proj₀, hproj₀_mem⟩ 1 hproj₀_apply, smul_eq_mul, mul_one]
  have hcodimH : Module.finrank K (H₁ ⧸ H₀) = 1 := by
    have e1 : (H₁ ⧸ H₀.toSubmodule) ≃ₗ[K] (H₁ ⧸ LinearMap.ker ev) :=
      Submodule.quotEquivOfEq _ _ hker_ev.symm
    have e2 : (H₁ ⧸ LinearMap.ker ev) ≃ₗ[K] K := ev.quotKerEquivOfSurjective hev_surj
    have hfin := (e1.trans e2).finrank_eq
    exact hfin.trans (Module.finrank_self K)
  obtain ⟨Q₁, hQ₁⟩ :=
    exists_isCompl_of_codim_one (Module.finrank K H₀) H₀ rfl hcodimH hactH
  have hQ₁ne : Q₁ ≠ ⊥ := by
    intro hbot
    have hH₀top : H₀ = ⊤ := by
      have hsup : H₀ ⊔ Q₁ = ⊤ := hQ₁.codisjoint.eq_top
      rwa [hbot, sup_bot_eq] at hsup
    have hmem : (⟨proj₀, hproj₀_mem⟩ : H₁) ∈ H₀ := hH₀top ▸ LieSubmodule.mem_top _
    have h0 : ev ⟨proj₀, hproj₀_mem⟩ = 0 := by
      rw [← LinearMap.mem_ker, hker_ev]
      exact hmem
    have h1 : ev ⟨proj₀, hproj₀_mem⟩ = 1 :=
      hev_apply ⟨proj₀, hproj₀_mem⟩ 1 hproj₀_apply
    exact one_ne_zero (h1.symm.trans h0)
  have hQ₁nt : Nontrivial Q₁ := (LieSubmodule.nontrivial_iff_ne_bot K L H₁).mpr hQ₁ne
  obtain ⟨⟨q, hqQ₁⟩, hqne⟩ := exists_ne (0 : Q₁)
  have hqnotH₀ : q ∉ H₀ := by
    intro hqH₀
    apply hqne
    have hbot : q ∈ (⊥ : LieSubmodule K L H₁) := hQ₁.disjoint.le_bot ⟨hqH₀, hqQ₁⟩
    exact Subtype.ext ((LieSubmodule.mem_bot _).mp hbot)
  have hevq_ne : ev q ≠ 0 := by
    intro h0
    apply hqnotH₀
    have hmem : q ∈ LinearMap.ker ev := h0
    rwa [hker_ev] at hmem
  rcases q.property with ⟨cq, hcq⟩
  have hcq_eq : ev q = cq := hev_apply q cq hcq
  have hcq_ne : cq ≠ 0 := hcq_eq ▸ hevq_ne
  let π_lin : M →ₗ[K] P := cq⁻¹ • q.val
  have hπ_id : ∀ p : P, π_lin (p : M) = p := by
    intro p
    simp [π_lin, hcq p, inv_smul_smul₀ hcq_ne]
  have hq_inv : ∀ (x : L), ⁅x, q⁆ = 0 := by
    intro x
    have hmemH₀ : ⁅x, q⁆ ∈ H₀ := hactH x q
    have hmemQ₁ : ⁅x, q⁆ ∈ Q₁ := Q₁.lie_mem hqQ₁
    exact (LieSubmodule.mem_bot _).mp (hQ₁.disjoint.le_bot ⟨hmemH₀, hmemQ₁⟩)
  let π_hom : M →ₗ⁅K,L⁆ P :=
    { toLinearMap := π_lin
      map_lie' := by
        intro x m
        have h0 : ⁅x, q.val⁆ m = 0 := by
          have hx : (⁅x, q⁆ : H₁).val = 0 := congrArg Subtype.val (hq_inv x)
          simpa using LinearMap.congr_fun hx m
        rw [LieHom.lie_apply, sub_eq_zero] at h0
        change cq⁻¹ • q.val ⁅x, m⁆ = ⁅x, cq⁻¹ • q.val m⁆
        rw [lie_smul, h0] }
  refine ⟨π_hom.ker, ?_⟩
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  constructor
  · rw [eq_bot_iff]
    rintro m ⟨hmP, hmker⟩
    have h0 : π_hom m = 0 := LieModuleHom.mem_ker.mp hmker
    have h1 : π_hom m = ⟨m, hmP⟩ := hπ_id ⟨m, hmP⟩
    exact congrArg Subtype.val (h1.symm.trans h0)
  · rw [eq_top_iff]
    intro m _
    rw [LieSubmodule.mem_sup]
    refine ⟨(π_hom m : M), (π_hom m).property, m - (π_hom m : M), ?_, add_sub_cancel _ _⟩
    rw [LieModuleHom.mem_ker, map_sub]
    change π_hom m - π_lin (π_hom m : M) = 0
    rw [hπ_id, sub_self]

end CasimirAndWeyl

/-! ### Simultaneous diagonalizability of the center and reductive decomposition -/

section CenterDiagAndReductive

/-- A Lie module `M` over `L` has simultaneously diagonalizable center action if `M` is spanned
by simultaneous eigenvectors for `LieAlgebra.center K L`. -/
def IsCenterDiag (K L M : Type*) [CommRing K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] : Prop :=
  Submodule.span K
    {v : M | ∃ χ : LieAlgebra.center K L → K,
      ∀ z : LieAlgebra.center K L, ⁅(z : L), v⁆ = χ z • v} = ⊤

@[simp]
lemma isCenterDiag_of_subsingleton {K L M : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [Subsingleton M] :
    IsCenterDiag K L M := by
  unfold IsCenterDiag
  exact Subsingleton.elim _ ⊤

private lemma center_bracket_eq_zero {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    (z : LieAlgebra.center K L) (x : L) : ⁅(z : L), x⁆ = 0 := by
  rw [← lie_skew, neg_eq_zero]
  exact (LieModule.mem_maxTrivSubmodule K L L z.val).mp z.property x

private lemma center_acts_as_scalar_of_isIrreducible {K L M : Type*} [Field K] [IsAlgClosed K]
    [LieRing L] [LieAlgebra K L] [AddCommGroup M] [Module K M] [Module.Finite K M]
    [LieRingModule L M] [LieModule K L M] [LieModule.IsIrreducible K L M]
    (z : LieAlgebra.center K L) :
    ∃ c : K, ∀ v : M, ⁅(z : L), v⁆ = c • v := by
  have hnt : Nontrivial M := LieModule.nontrivial_of_isIrreducible K L M
  set T : Module.End K M := LieModule.toEnd K L M (z : L)
  obtain ⟨c, hc⟩ := T.exists_eigenvalue
  let E : LieSubmodule K L M :=
    { toSubmodule := T.eigenspace c
      lie_mem := by
        intro x v hv
        change v ∈ T.eigenspace c at hv
        change ⁅x, v⁆ ∈ T.eigenspace c
        rw [Module.End.mem_eigenspace_iff] at hv ⊢
        change ⁅(z : L), ⁅x, v⁆⁆ = c • ⁅x, v⁆
        rw [leibniz_lie, center_bracket_eq_zero z x, zero_lie, zero_add]
        change ⁅x, T v⁆ = c • ⁅x, v⁆
        rw [hv, lie_smul] }
  have hEne : E ≠ ⊥ := by
    intro hbot
    apply Module.End.hasEigenvalue_iff.mp hc
    exact congrArg LieSubmodule.toSubmodule hbot
  have hEtop : E = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top E).resolve_left hEne
  refine ⟨c, fun v => ?_⟩
  have hv : v ∈ E := hEtop ▸ LieSubmodule.mem_top v
  exact Module.End.mem_eigenspace_iff.mp hv

theorem isCenterDiag_of_isLieSemisimple {K L M : Type*} [Field K] [IsAlgClosed K]
    [LieRing L] [LieAlgebra K L] [AddCommGroup M] [Module K M] [Module.Finite K M]
    [LieRingModule L M] [LieModule K L M] (hM : IsLieSemisimple K L M) :
    IsCenterDiag K L M := by
  unfold IsCenterDiag
  set U : Submodule K M := Submodule.span K
    {v : M | ∃ χ : LieAlgebra.center K L → K,
      ∀ z : LieAlgebra.center K L, ⁅(z : L), v⁆ = χ z • v}
  rw [eq_top_iff]
  have htop : sSup {S : LieSubmodule K L M | IsAtom S} = ⊤ :=
    isLieSemisimple_iff_sSup_atoms_eq_top.mp hM
  rw [← LieSubmodule.top_toSubmodule (R := K) (L := L) (M := M), ← htop,
    LieSubmodule.sSup_toSubmodule, sSup_le_iff]
  rintro _ ⟨S, hS, rfl⟩
  have hIrr : LieModule.IsIrreducible K L S := (isAtom_iff_isIrreducible S).mp hS
  have hscalar : ∀ z : LieAlgebra.center K L, ∃ c : K, ∀ v : S, ⁅(z : L), v⁆ = c • v :=
    fun z => center_acts_as_scalar_of_isIrreducible (M := S) z
  choose χ hχ using hscalar
  intro v hv
  apply Submodule.subset_span
  refine ⟨χ, fun z => ?_⟩
  have hz := congrArg Subtype.val (hχ z ⟨v, hv⟩)
  exact hz

theorem isCenterDiag_tensorProduct {K L M₁ M₂ : Type*} [CommRing K]
    [LieRing L] [LieAlgebra K L]
    [AddCommGroup M₁] [Module K M₁] [LieRingModule L M₁] [LieModule K L M₁]
    [AddCommGroup M₂] [Module K M₂] [LieRingModule L M₂] [LieModule K L M₂]
    (h₁ : IsCenterDiag K L M₁) (h₂ : IsCenterDiag K L M₂) :
    IsCenterDiag K L (M₁ ⊗[K] M₂) := by
  unfold IsCenterDiag at h₁ h₂ ⊢
  set S₁ := {v : M₁ | ∃ χ : LieAlgebra.center K L → K,
    ∀ z : LieAlgebra.center K L, ⁅(z : L), v⁆ = χ z • v}
  set S₂ := {v : M₂ | ∃ χ : LieAlgebra.center K L → K,
    ∀ z : LieAlgebra.center K L, ⁅(z : L), v⁆ = χ z • v}
  set U := Submodule.span K
    {v : M₁ ⊗[K] M₂ | ∃ χ : LieAlgebra.center K L → K,
      ∀ z : LieAlgebra.center K L, ⁅(z : L), v⁆ = χ z • v}
  suffices hall : ∀ t : M₁ ⊗[K] M₂, t ∈ U from eq_top_iff.mpr fun t _ => hall t
  intro t
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => exact U.add_mem hx hy
  | tmul m₁ m₂ =>
    have hm₁ : m₁ ∈ Submodule.span K S₁ := h₁ ▸ Submodule.mem_top
    induction hm₁ using Submodule.span_induction with
    | zero => rw [TensorProduct.zero_tmul]; exact U.zero_mem
    | add x y _ _ hx hy => rw [TensorProduct.add_tmul]; exact U.add_mem hx hy
    | smul c x _ hx => rw [← TensorProduct.smul_tmul']; exact U.smul_mem c hx
    | mem v₁ hv₁ =>
      have hm₂ : m₂ ∈ Submodule.span K S₂ := h₂ ▸ Submodule.mem_top
      induction hm₂ using Submodule.span_induction with
      | zero => rw [TensorProduct.tmul_zero]; exact U.zero_mem
      | add x y _ _ hx hy => rw [TensorProduct.tmul_add]; exact U.add_mem hx hy
      | smul c x _ hx => rw [TensorProduct.tmul_smul]; exact U.smul_mem c hx
      | mem v₂ hv₂ =>
        rcases hv₁ with ⟨χ₁, hχ₁⟩
        rcases hv₂ with ⟨χ₂, hχ₂⟩
        apply Submodule.subset_span
        refine ⟨fun z => χ₁ z + χ₂ z, fun z => ?_⟩
        rw [TensorProduct.LieModule.lie_tmul_right, hχ₁ z, hχ₂ z,
          ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← add_smul]

theorem isCenterDiag_dual {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [Module.Finite K M] [LieRingModule L M] [LieModule K L M]
    (hM : IsCenterDiag K L M) :
    IsCenterDiag K L (Module.Dual K M) := by
  classical
  unfold IsCenterDiag at hM ⊢
  set S : Set M := {v : M | ∃ χ : LieAlgebra.center K L → K,
    ∀ z : LieAlgebra.center K L, ⁅(z : L), v⁆ = χ z • v}
  obtain ⟨t, ht_sub, ht_span, ht_indep⟩ := exists_linearIndependent K S
  have ht_top : Submodule.span K t = ⊤ := by rwa [hM] at ht_span
  let b : Module.Basis t K M :=
    Module.Basis.mk ht_indep (by rw [Subtype.range_coe_subtype]; exact ht_top.ge)
  have hfin : Fintype t := FiniteDimensional.fintypeBasisIndex b
  let bDual : Module.Basis t K (Module.Dual K M) := b.dualBasis
  have hchi : ∀ i : t, ∃ χ : LieAlgebra.center K L → K,
      ∀ z : LieAlgebra.center K L, ⁅(z : L), b i⁆ = χ z • b i := by
    intro i
    have hi : b i ∈ S := by
      have hbi : b i = (i : M) := by simp [b]
      rw [hbi]
      exact ht_sub i.property
    exact hi
  choose χ hχ using hchi
  have hdual_mem : ∀ i : t, bDual i ∈
      {f : Module.Dual K M | ∃ ψ : LieAlgebra.center K L → K,
        ∀ z : LieAlgebra.center K L, ⁅(z : L), f⁆ = ψ z • f} := by
    intro i
    refine ⟨fun z => -χ i z, fun z => ?_⟩
    refine b.ext fun j => ?_
    rw [Module.Dual.lie_apply, hχ j z, map_smul, smul_eq_mul, LinearMap.smul_apply, smul_eq_mul,
      Module.Basis.dualBasis_apply_self]
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij]
  rw [eq_top_iff, ← bDual.span_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨i, rfl⟩
  exact hdual_mem i

private lemma hasTrivialRadical_quotient_radical {K L : Type*} [Field K]
    [LieRing L] [LieAlgebra K L] [Module.Finite K L] :
    LieAlgebra.HasTrivialRadical K (L ⧸ LieAlgebra.radical K L) := by
  set R : LieIdeal K L := LieAlgebra.radical K L
  refine LieAlgebra.hasTrivialRadical_of_no_solvable_ideals fun I hI => ?_
  set J : LieIdeal K L := I.comap R.mkQ
  have hRJ : R ≤ J := by
    intro r hr
    rw [LieIdeal.mem_comap, (LieIdeal.mkQ_eq_zero R).mpr hr]
    exact I.zero_mem
  set RJ : LieIdeal K J := R.comap J.incl
  have hRJ_solv : LieAlgebra.IsSolvable RJ := by
    have hR_solv : LieAlgebra.IsSolvable R := inferInstance
    let f : RJ →ₗ⁅K⁆ R :=
      { toFun := fun ⟨x, hx⟩ => ⟨x.val, hx⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        map_lie' := rfl }
    have hfinj : Function.Injective f := by
      rintro ⟨⟨a, _⟩, _⟩ ⟨⟨b, _⟩, _⟩ h
      have hab : a = b := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext hab)
    exact hfinj.lieAlgebra_isSolvable
  let g : J →ₗ⁅K⁆ I :=
    { toFun := fun ⟨x, hx⟩ => ⟨R.mkQ x, hx⟩
      map_add' := fun _ _ => Subtype.ext (map_add R.mkQ _ _)
      map_smul' := fun c _ => Subtype.ext (map_smul R.mkQ c _)
      map_lie' := Subtype.ext (LieHom.map_lie R.mkQ _ _) }
  have hker_g : g.ker = RJ := by
    ext ⟨x, hx⟩
    simp [g, RJ, LieIdeal.mem_comap]
  have hquot_solv : LieAlgebra.IsSolvable (J ⧸ RJ) := by
    have e1 : (J ⧸ RJ) ≃ₗ⁅K⁆ (J ⧸ g.ker) :=
      { Submodule.quotEquivOfEq RJ.toSubmodule g.ker.toSubmodule
          (congrArg LieSubmodule.toSubmodule hker_g.symm) with
        map_lie' := by
          intro a b
          induction a using Quotient.inductionOn with | _ a'
          induction b using Quotient.inductionOn with | _ b'
          rfl }
    have e2 : (J ⧸ g.ker) ≃ₗ⁅K⁆ g.range := g.quotKerEquivRange
    have hrange_solv : LieAlgebra.IsSolvable g.range :=
      (show Function.Injective g.range.incl from fun _ _ h => Subtype.ext h).lieAlgebra_isSolvable
    exact (LieAlgebra.solvable_iff_equiv_solvable (e1.trans e2)).mpr hrange_solv
  have hJ_solv : LieAlgebra.IsSolvable J :=
    LieAlgebra.isSolvable_of_isSolvable_ideal_quotient RJ hRJ_solv hquot_solv
  have hJ_le_R : J ≤ R := (LieAlgebra.LieIdeal.solvable_iff_le_radical K L J).mp hJ_solv
  rw [eq_bot_iff]
  intro y hy
  obtain ⟨x, rfl⟩ := R.surjective_mkQ y
  have hxR : x ∈ R := hJ_le_R hy
  rw [LieSubmodule.mem_bot, LieIdeal.mkQ_eq_zero]
  exact hxR

private lemma hasTrivialRadical_of_equiv {K L L' : Type*} [CommRing K]
    [LieRing L] [LieAlgebra K L] [LieRing L'] [LieAlgebra K L']
    [LieAlgebra.HasTrivialRadical K L] (e : L ≃ₗ⁅K⁆ L') :
    LieAlgebra.HasTrivialRadical K L' := by
  refine LieAlgebra.hasTrivialRadical_of_no_solvable_ideals fun I hI => ?_
  have hJsolv : LieAlgebra.IsSolvable (I.comap e.toLieHom) := by
    let f : (I.comap e.toLieHom) →ₗ⁅K⁆ I :=
      { toFun := fun ⟨x, hx⟩ => ⟨e x, hx⟩
        map_add' := fun _ _ => Subtype.ext (map_add e _ _)
        map_smul' := fun c _ => Subtype.ext (map_smul e c _)
        map_lie' := Subtype.ext (e.map_lie _ _) }
    have hfinj : Function.Injective f := fun a b h =>
      Subtype.ext (e.injective (congrArg Subtype.val h))
    exact hfinj.lieAlgebra_isSolvable
  have hJbot : I.comap e.toLieHom = ⊥ := LieAlgebra.HasTrivialRadical.eq_bot_of_isSolvable _
  rw [eq_bot_iff]
  intro y hy
  have hmem : e.symm y ∈ I.comap e.toLieHom := by
    rw [LieIdeal.mem_comap]
    simpa using hy
  rw [hJbot, LieSubmodule.mem_bot] at hmem
  rw [LieSubmodule.mem_bot, ← e.apply_symm_apply y, hmem, map_zero]

/-- **Reductive Decomposition Theorem**: if a finite-dimensional Lie algebra `L` over an
algebraically closed field `K` of characteristic zero admits a faithful finite-dimensional
semisimple representation `V`, then `L = Z(L) ⊔ [L, L]` and `[L, L]` has trivial radical. -/
theorem reductive_split_of_faithful_isLieSemisimple {K L V : Type*}
    [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing L] [LieAlgebra K L] [Module.Finite K L]
    [AddCommGroup V] [Module K V] [Module.Finite K V] [LieRingModule L V] [LieModule K L V]
    (hfaith : ∀ x : L, (∀ v : V, ⁅x, v⁆ = 0) → x = 0)
    (hV : IsLieSemisimple K L V) :
    LieAlgebra.center K L ⊔ LieAlgebra.derivedSeries K L 1 = ⊤ ∧
      LieAlgebra.HasTrivialRadical K (LieAlgebra.derivedSeries K L 1) := by
  have hatoms : sSup {S : LieSubmodule K L V | IsAtom S} = ⊤ :=
    isLieSemisimple_iff_sSup_atoms_eq_top.mp hV
  -- Step 1: `radical K L = center K L`.
  have hrad_eq_center : LieAlgebra.radical K L = LieAlgebra.center K L := by
    refine le_antisymm ?_ (LieAlgebra.center_le_radical K L)
    intro x hx
    rw [LieModule.mem_maxTrivSubmodule]
    intro y
    apply hfaith
    suffices hle : (⊤ : Submodule K V) ≤
        { carrier := {v : V | ⁅⁅y, x⁆, v⁆ = 0}
          zero_mem' := by simp
          add_mem' := fun {a b} ha hb => by
            change ⁅⁅y, x⁆, a⁆ = 0 at ha
            change ⁅⁅y, x⁆, b⁆ = 0 at hb
            change ⁅⁅y, x⁆, a + b⁆ = 0
            rw [lie_add, ha, hb, add_zero]
          smul_mem' := fun c {a} ha => by
            change ⁅⁅y, x⁆, a⁆ = 0 at ha
            change ⁅⁅y, x⁆, c • a⁆ = 0
            rw [lie_smul, ha, smul_zero] } from
      fun v => hle Submodule.mem_top
    rw [← LieSubmodule.top_toSubmodule (R := K) (L := L) (M := V), ← hatoms,
      LieSubmodule.sSup_toSubmodule, sSup_le_iff]
    rintro _ ⟨S, hS, rfl⟩
    have hIrr : LieModule.IsIrreducible K L S := (isAtom_iff_isIrreducible S).mp hS
    have hntS : Nontrivial S := LieModule.nontrivial_of_isIrreducible K L S
    obtain ⟨χ, hχ⟩ :=
      LieModule.exists_nontrivial_weightSpace_of_isSolvable K (LieAlgebra.radical K L) S
    let N : LieSubmodule K L S := LieModule.weightSpaceOfIsLieTower K S χ
    have hntN : Nontrivial N := hχ
    have hNtop : N = ⊤ := N.eq_top_of_isIrreducible K L S
    have hact_rad : ∀ v : S, ⁅x, (v : V)⁆ = χ ⟨x, hx⟩ • (v : V) := by
      intro v
      have hv : v ∈ N := hNtop ▸ LieSubmodule.mem_top v
      have hvw := (LieModule.mem_weightSpace (M := S) χ v).mp hv ⟨x, hx⟩
      exact congrArg Subtype.val hvw
    intro v hv
    change ⁅⁅y, x⁆, v⁆ = 0
    rw [lie_lie, hact_rad ⟨v, hv⟩, lie_smul, hact_rad ⟨⁅y, v⁆, S.lie_mem hv⟩, sub_self]
  -- Step 2: `L ⧸ center K L` has trivial radical.
  have hquot_triv : LieAlgebra.HasTrivialRadical K (L ⧸ LieAlgebra.center K L) := by
    have htriv_rad : LieAlgebra.HasTrivialRadical K (L ⧸ LieAlgebra.radical K L) :=
      hasTrivialRadical_quotient_radical
    let e : (L ⧸ LieAlgebra.radical K L) ≃ₗ⁅K⁆ (L ⧸ LieAlgebra.center K L) :=
      { Submodule.quotEquivOfEq _ _ (congrArg LieSubmodule.toSubmodule hrad_eq_center) with
        map_lie' := by
          intro a b
          induction a using Quotient.inductionOn with | _ a'
          induction b using Quotient.inductionOn with | _ b'
          rfl }
    exact hasTrivialRadical_of_equiv e
  -- Step 3: `center K L ⊔ derivedSeries K L 1 = ⊤`.
  have hsup : LieAlgebra.center K L ⊔ LieAlgebra.derivedSeries K L 1 = ⊤ := by
    have hDquot : LieAlgebra.derivedSeries K (L ⧸ LieAlgebra.center K L) 1 = ⊤ :=
      derivedSeries_one_eq_top_of_hasTrivialRadical
    have hmap : (LieAlgebra.derivedSeries K L 1).map (LieAlgebra.center K L).mkQ = ⊤ := by
      rw [LieIdeal.derivedSeries_map_eq 1 (LieAlgebra.center K L).surjective_mkQ, hDquot]
    rw [eq_top_iff]
    intro x _
    have hx : (LieAlgebra.center K L).mkQ x ∈
        (LieAlgebra.derivedSeries K L 1).map (LieAlgebra.center K L).mkQ :=
      hmap ▸ LieSubmodule.mem_top _
    have hx' := LieIdeal.mem_map_of_surjective (LieAlgebra.center K L).surjective_mkQ hx
    rcases hx' with ⟨⟨d, hd⟩, hdx⟩
    have hsub : x - d ∈ LieAlgebra.center K L := by
      rw [← LieIdeal.mkQ_eq_zero, map_sub, hdx, sub_self]
    rw [LieSubmodule.mem_sup]
    exact ⟨x - d, hsub, d, hd, sub_add_cancel x d⟩
  -- Step 4: `center K L ⊓ derivedSeries K L 1 = ⊥`.
  have hinf : LieAlgebra.center K L ⊓ LieAlgebra.derivedSeries K L 1 = ⊥ := by
    rw [eq_bot_iff]
    rintro z ⟨hzC, hzD⟩
    rw [LieSubmodule.mem_bot]
    apply hfaith
    suffices hle : (⊤ : Submodule K V) ≤
        { carrier := {v : V | ⁅z, v⁆ = 0}
          zero_mem' := by simp
          add_mem' := fun {a b} ha hb => by
            change ⁅z, a⁆ = 0 at ha
            change ⁅z, b⁆ = 0 at hb
            change ⁅z, a + b⁆ = 0
            rw [lie_add, ha, hb, add_zero]
          smul_mem' := fun c {a} ha => by
            change ⁅z, a⁆ = 0 at ha
            change ⁅z, c • a⁆ = 0
            rw [lie_smul, ha, smul_zero] } from
      fun v => hle Submodule.mem_top
    rw [← LieSubmodule.top_toSubmodule (R := K) (L := L) (M := V), ← hatoms,
      LieSubmodule.sSup_toSubmodule, sSup_le_iff]
    rintro _ ⟨S, hS, rfl⟩
    have hIrr : LieModule.IsIrreducible K L S := (isAtom_iff_isIrreducible S).mp hS
    have hntS : Nontrivial S := LieModule.nontrivial_of_isIrreducible K L S
    obtain ⟨c, hc⟩ := center_acts_as_scalar_of_isIrreducible (M := S) ⟨z, hzC⟩
    have htoEnd : LieModule.toEnd K L S z = c • LinearMap.id :=
      LinearMap.ext fun v => hc v
    have htr_zero : LinearMap.trace K S (LieModule.toEnd K L S z) = 0 := by
      have hall : ∀ w ∈ Submodule.span K {⁅u, w⁆ | (u : L) (w : L)},
          LinearMap.trace K S (LieModule.toEnd K L S w) = 0 := by
        intro w hw
        induction hw using Submodule.span_induction with
        | mem u hu =>
          rcases hu with ⟨a, b, rfl⟩
          simp
        | zero => simp
        | add a b _ _ ha hb => simp [ha, hb]
        | smul t a _ ha => simp [ha]
      exact hall z (by rwa [← LieAlgebra.coe_derivedSeries_one_eq])
    rw [htoEnd, map_smul, LinearMap.trace_id, smul_eq_mul] at htr_zero
    have hpos : (Module.finrank K S : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Module.finrank_pos (R := K) (M := S)).ne'
    have hc0 : c = 0 := (mul_eq_zero.mp htr_zero).resolve_right hpos
    intro v hv
    change ⁅z, v⁆ = 0
    have h0 := congrArg Subtype.val (hc ⟨v, hv⟩)
    simpa [hc0] using h0
  -- Step 5: `derivedSeries K L 1 ≃ₗ⁅K⁆ L ⧸ center K L`, hence has trivial radical.
  set D : LieIdeal K L := LieAlgebra.derivedSeries K L 1
  let ψ : D →ₗ⁅K⁆ (L ⧸ LieAlgebra.center K L) := (LieAlgebra.center K L).mkQ.comp D.incl
  have hψ_bij : Function.Bijective ψ := by
    constructor
    · intro a b hab
      have hsub : (a : L) - (b : L) ∈ LieAlgebra.center K L := by
        rw [← LieIdeal.mkQ_eq_zero, map_sub]
        exact sub_eq_zero.mpr hab
      have hmem : (a : L) - (b : L) ∈ LieAlgebra.center K L ⊓ D :=
        ⟨hsub, D.sub_mem a.property b.property⟩
      rw [hinf, LieSubmodule.mem_bot] at hmem
      exact Subtype.ext (sub_eq_zero.mp hmem)
    · intro y
      obtain ⟨x, rfl⟩ := (LieAlgebra.center K L).surjective_mkQ y
      have hx : x ∈ LieAlgebra.center K L ⊔ D := hsup ▸ LieSubmodule.mem_top x
      rw [LieSubmodule.mem_sup] at hx
      rcases hx with ⟨c, hc, d, hd, rfl⟩
      refine ⟨⟨d, hd⟩, ?_⟩
      change (LieAlgebra.center K L).mkQ d = (LieAlgebra.center K L).mkQ (c + d)
      rw [map_add, (LieIdeal.mkQ_eq_zero _).mpr hc, zero_add]
  exact ⟨hsup, hasTrivialRadical_of_equiv (LieEquiv.ofBijective ψ hψ_bij).symm⟩

/-- If `L` admits a faithful finite-dimensional semisimple representation `V` over an
algebraically closed field `K` of characteristic zero, then every finite-dimensional `L`-module
with simultaneously diagonalizable center action is semisimple. -/
theorem isLieSemisimple_of_faithful_isCenterDiag {K L V M : Type*}
    [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing L] [LieAlgebra K L] [Module.Finite K L]
    [AddCommGroup V] [Module K V] [Module.Finite K V] [LieRingModule L V] [LieModule K L V]
    (hfaith : ∀ x : L, (∀ v : V, ⁅x, v⁆ = 0) → x = 0)
    (hV : IsLieSemisimple K L V)
    [AddCommGroup M] [Module K M] [Module.Finite K M] [LieRingModule L M] [LieModule K L M]
    (hM : IsCenterDiag K L M) :
    IsLieSemisimple K L M := by
  obtain ⟨hsplit, hDtriv⟩ := reductive_split_of_faithful_isLieSemisimple hfaith hV
  set D : LieIdeal K L := LieAlgebra.derivedSeries K L 1
  let E : (LieAlgebra.center K L → K) → LieSubmodule K L M := fun χ =>
    { toSubmodule :=
        { carrier := {v : M | ∀ z : LieAlgebra.center K L, ⁅(z : L), v⁆ = χ z • v}
          zero_mem' := fun _ => by simp
          add_mem' := fun ha hb z => by rw [lie_add, ha z, hb z, smul_add]
          smul_mem' := fun c _ ha z => by rw [lie_smul, ha z, smul_comm] }
      lie_mem := by
        intro x v hv z
        rw [leibniz_lie, center_bracket_eq_zero z x, zero_lie, zero_add, hv z, lie_smul] }
  have hiSup : ⨆ χ, E χ = ⊤ := by
    rw [← LieSubmodule.toSubmodule_inj, LieSubmodule.iSup_toSubmodule,
      LieSubmodule.top_toSubmodule, eq_top_iff, ← hM, Submodule.span_le]
    rintro v ⟨χ, hχ⟩
    exact le_iSup (fun χ => (E χ).toSubmodule) χ hχ
  refine isLieSemisimple_of_iSup_eq_top E (fun χ => ?_) hiSup
  have hDss : IsLieSemisimple K D (E χ) := weyl_complete_reducibility (L := D) (M := E χ)
  intro P
  let PD : LieSubmodule K D (E χ) :=
    { toSubmodule := P.toSubmodule
      lie_mem := fun {d} _ hp => P.lie_mem (x := (d : L)) hp }
  obtain ⟨QD, hQD⟩ := hDss PD
  let Q : LieSubmodule K L (E χ) :=
    { toSubmodule := QD.toSubmodule
      lie_mem := by
        intro x q hq
        have hx : x ∈ LieAlgebra.center K L ⊔ D := hsplit ▸ LieSubmodule.mem_top x
        rw [LieSubmodule.mem_sup] at hx
        rcases hx with ⟨z, hz, d, hd, rfl⟩
        rw [add_lie]
        have hzq : ⁅z, q⁆ = χ ⟨z, hz⟩ • q := Subtype.ext (q.property ⟨z, hz⟩)
        refine QD.toSubmodule.add_mem ?_ (QD.lie_mem (x := ⟨d, hd⟩) hq)
        rw [hzq]
        exact QD.toSubmodule.smul_mem (χ ⟨z, hz⟩) hq }
  refine ⟨Q, ?_⟩
  rw [← LieSubmodule.isCompl_toSubmodule]
  have hsub : IsCompl PD.toSubmodule QD.toSubmodule := LieSubmodule.isCompl_toSubmodule.mpr hQD
  exact hsub

/-- **Chevalley–Weyl Tensor-Product Semisimplicity**: if `L` admits a faithful finite-dimensional
semisimple representation over an algebraically closed field of characteristic zero, then the
tensor product of any two finite-dimensional semisimple `L`-modules is semisimple. -/
theorem isLieSemisimple_tensorProduct_of_faithful {K L V M₁ M₂ : Type*}
    [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing L] [LieAlgebra K L] [Module.Finite K L]
    [AddCommGroup V] [Module K V] [Module.Finite K V] [LieRingModule L V] [LieModule K L V]
    (hfaith : ∀ x : L, (∀ v : V, ⁅x, v⁆ = 0) → x = 0)
    (hV : IsLieSemisimple K L V)
    [AddCommGroup M₁] [Module K M₁] [Module.Finite K M₁]
    [LieRingModule L M₁] [LieModule K L M₁]
    [AddCommGroup M₂] [Module K M₂] [Module.Finite K M₂]
    [LieRingModule L M₂] [LieModule K L M₂]
    (h₁ : IsLieSemisimple K L M₁) (h₂ : IsLieSemisimple K L M₂) :
    IsLieSemisimple K L (M₁ ⊗[K] M₂) :=
  isLieSemisimple_of_faithful_isCenterDiag hfaith hV
    (isCenterDiag_tensorProduct (isCenterDiag_of_isLieSemisimple h₁)
      (isCenterDiag_of_isLieSemisimple h₂))

/-- If `L` admits a faithful finite-dimensional semisimple representation over an algebraically
closed field of characteristic zero, then the dual of any finite-dimensional semisimple
`L`-module is semisimple. -/
theorem isLieSemisimple_dual_of_faithful {K L V M : Type*}
    [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing L] [LieAlgebra K L] [Module.Finite K L]
    [AddCommGroup V] [Module K V] [Module.Finite K V] [LieRingModule L V] [LieModule K L V]
    (hfaith : ∀ x : L, (∀ v : V, ⁅x, v⁆ = 0) → x = 0)
    (hV : IsLieSemisimple K L V)
    [AddCommGroup M] [Module K M] [Module.Finite K M] [LieRingModule L M] [LieModule K L M]
    (hM : IsLieSemisimple K L M) :
    IsLieSemisimple K L (Module.Dual K M) :=
  isLieSemisimple_of_faithful_isCenterDiag hfaith hV
    (isCenterDiag_dual (isCenterDiag_of_isLieSemisimple hM))

end CenterDiagAndReductive

end Dwork
