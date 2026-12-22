module

public import PaperLib.Algebra.Lie.Biderivation.Basic
public import Mathlib.Algebra.Lie.SemiDirect
public import Mathlib.Algebra.Lie.Weights.Killing
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.Algebra.Lie.Nilradical
public import TauCeti.Algebra.Lie.Sl2.Standard

import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.CartanExists
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.Algebra.Lie.Derivation.Solvable
import TauCeti.Algebra.Lie.GeneralLinear.Radical
import TauCeti.Algebra.Lie.HighestWeight.CompleteReducibility
import TauCeti.Algebra.Lie.Killing.BaseChange
import TauCeti.Algebra.Lie.Killing.Perfect
import TauCeti.Algebra.Lie.Sl2.Decomposition
import TauCeti.Algebra.Lie.Sl2.Embedding
import TauCeti.Algebra.Lie.Weights.Sl2System
import TauCeti.Algebra.Lie.Whitehead
import TauCeti.LinearAlgebra.Projection

/-!
# Killing Lie Algebra Vanishing, Radical Containment, Splitting, and $\mathfrak{sl}_2$-Triples

Let `K` be a field of characteristic zero. This module establishes the characteristic-zero
structural and vanishing theorems governing symmetric module-valued Lie biderivations and
$A_{BD}$-structures on Killing (finite-dimensional semisimple) and general finite-dimensional Lie
algebras:

1. **Abelian module semidirect sums (`AbelianLie`)**: linear equivalence `AbelianLie.ofLinearEquiv`,
   canonical derivation action `AbelianLie.lieHom`, derived-ideal perfectness characterization
   `AbelianLie.derivedSeries_one_semiDirect_eq_top_iff`, and solvable radical identification
   `AbelianLie.radical_eq_ker_projr`.
2. **Module decomposition on Killing Lie algebras (`LieModule`)**: `M = ⁅S, M⁆ ⊕ M^S`
   (`LieModule.isCompl_lie_top_maxTrivSubmodule`), idempotence `⁅S, ⁅S, M⁆⁆ = ⁅S, M⁆`
   (`LieModule.lie_top_lie_top_eq`), vanishing invariants on `↥⁅S, M⁆`, and the `S`-equivariant
   projection `LieModule.commutatorProj`.
3. **Coroot and $\mathfrak{sl}_2$-triple generation (`LieAlgebra.IsKilling`)**: spanning of split
   Cartan subalgebras by coroots (`LieAlgebra.IsKilling.span_coroot_isNonZero_eq_top`) and spanning
   of split Killing Lie algebras by $\mathfrak{sl}_2$-triples
   (`LieAlgebra.IsKilling.span_isSl2Triple_eq_top`).
4. **Vanishing on Killing Lie algebras (`LieBiderivation`, `IsSl2Triple`)**:
   commuting-action vanishing on `TauCeti.Sl2Std K n` and finite-dimensional
   $\mathfrak{sl}_2$-modules, and identical vanishing of all symmetric module-valued Lie
   biderivations, $A_{BD}$-structures, and CPA-structures on Killing Lie algebras in
   characteristic zero (`LieBiderivation.IsSymm.eq_zero_of_isKilling`,
   `LieBiderivation.IsABDStructure.eq_zero_of_isKilling`).
5. **Radical containment of $A_{BD}$-multiplications (`LieBiderivation`)**: on any
   finite-dimensional Lie algebra `L` in characteristic zero, every symmetric adjoint-valued Lie
   biderivation and every $A_{BD}$-structure maps `L × L` into `LieAlgebra.radical K L`
   (`LieBiderivation.IsABDStructure.apply_mem_radical`), inducing partial derivations
   `LieBiderivation.IsABDStructure.leftDerivationRadical`.

## Main declarations

* `AbelianLie.ofLinearEquiv`, `AbelianLie.instModuleFinite`, `AbelianLie.instModuleFree`,
  `AbelianLie.lieHom`, `AbelianLie.ker_projr_toLieSubalgebra_eq_range_inl`,
  `AbelianLie.derivedSeries_one_semiDirect_eq_top_iff`,
  `AbelianLie.derivedSeries_one_semiDirect_eq_top_iff_of_derivedSeries_eq_top`,
  `AbelianLie.derivedSeries_one_semiDirect_eq_top_iff_of_isKilling`,
  `AbelianLie.radical_semiDirect_eq_ker_projr`, `AbelianLie.radical_eq_ker_projr`.
* `LieModule.isCompl_lie_top_maxTrivSubmodule`,
  `LieModule.isCompl_toSubmodule_lie_top_maxTrivSubmodule`, `LieModule.lie_top_lie_top_eq`,
  `LieModule.lie_top_restrict_lie_top_eq_top`, `LieModule.maxTrivSubmodule_lie_top_eq_bot`,
  `LieModule.commutatorProj`.
* `LieAlgebra.IsKilling.span_coroot_isNonZero_eq_top`,
  `LieAlgebra.IsKilling.span_coe_coroot_isNonZero_eq`,
  `LieAlgebra.IsKilling.span_isSl2Triple_eq_top`,
  `LieAlgebra.IsKilling.exists_isSl2Triple_lie_ne_zero_of_isTriangularizable`,
  `LieAlgebra.IsKilling.exists_isSl2Triple_lie_ne_zero`.
* `LieBiderivation.eq_zero_of_lie_apply_comm_sl2Std`,
  `LieBiderivation.lie_apply_eq_zero_of_lie_apply_comm_sl2Std`,
  `IsSl2Triple.lie_apply_eq_zero_of_lie_apply_comm`.
* `LieBiderivation.IsSymm.eq_zero_of_isKilling_of_isTriangularizable`,
  `LieBiderivation.IsSymm.eq_zero_of_isKilling`,
  `LieBiderivation.symmSubmodule_eq_bot_of_isKilling`,
  `LieBiderivation.IsABDStructure.eq_zero_of_isKilling`,
  `LieBiderivation.IsCPAStructure.eq_zero_of_isKilling`.
* `LieBiderivation.apply_mem_nilradical_of_mem_radical_right`,
  `LieBiderivation.apply_mem_nilradical_of_mem_radical_left`,
  `LieBiderivation.IsSymm.apply_mem_radical`,
  `LieBiderivation.IsABDStructure.apply_mem_radical`,
  `LieBiderivation.IsSymm.leftDerivationRadical`,
  `LieBiderivation.IsABDStructure.leftDerivationRadical`.

## References

* Ignacio Bajo, Saïd Benayadi, Hassan Oubba, *Non-existence of symmetric biderivations on
  finite-dimensional perfect Lie algebras*, arXiv:2503.13059 (2025) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped TensorProduct

/-! ### 1. Abelian module semidirect sums, perfectness, and solvable radical -/

namespace AbelianLie

section Linear

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

/-- Canonical `R`-linear equivalence `M ≃ₗ[R] AbelianLie M` between an `R`-module `M` and its
abelian Lie algebra synonym `AbelianLie M`. -/
def ofLinearEquiv : M ≃ₗ[R] AbelianLie M where
  toEquiv := ofAbelian
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ofLinearEquiv_def : (ofLinearEquiv R M).toEquiv = ofAbelian := rfl

@[simp, grind =]
theorem ofLinearEquiv_apply (m : M) : ofLinearEquiv R M m = ofAbelian m := rfl

@[simp, grind =]
theorem ofLinearEquiv_symm_apply (x : AbelianLie M) :
    (ofLinearEquiv R M).symm x = ofAbelian.symm x := rfl

variable {R M}

@[simp, grind =] theorem ofAbelian_zero : ofAbelian (0 : M) = 0 := rfl

@[simp, grind =] theorem ofAbelian_add (x y : M) : ofAbelian (x + y) = ofAbelian x + ofAbelian y :=
  rfl

@[simp, grind =] theorem ofAbelian_neg (x : M) : ofAbelian (-x) = -ofAbelian x := rfl

@[simp, grind =] theorem ofAbelian_sub (x y : M) : ofAbelian (x - y) = ofAbelian x - ofAbelian y :=
  rfl

@[simp, grind =] theorem ofAbelian_smul (r : R) (x : M) : ofAbelian (r • x) = r • ofAbelian x :=
  rfl

@[simp, grind =] theorem symm_ofAbelian_zero : ofAbelian.symm (0 : AbelianLie M) = 0 := rfl

@[simp, grind =] theorem symm_ofAbelian_add (x y : AbelianLie M) :
    ofAbelian.symm (x + y) = ofAbelian.symm x + ofAbelian.symm y := rfl

@[simp, grind =] theorem symm_ofAbelian_neg (x : AbelianLie M) :
    ofAbelian.symm (-x) = -ofAbelian.symm x := rfl

@[simp, grind =] theorem symm_ofAbelian_sub (x y : AbelianLie M) :
    ofAbelian.symm (x - y) = ofAbelian.symm x - ofAbelian.symm y := rfl

@[simp, grind =] theorem symm_ofAbelian_smul (r : R) (x : AbelianLie M) :
    ofAbelian.symm (r • x) = r • ofAbelian.symm x := rfl

/-- `AbelianLie M` is module-finite over `R` whenever `M` is. -/
instance instModuleFinite [Module.Finite R M] : Module.Finite R (AbelianLie M) :=
  Module.Finite.equiv (ofLinearEquiv R M)

/-- `AbelianLie M` is free over `R` whenever `M` is. -/
instance instModuleFree [Module.Free R M] : Module.Free R (AbelianLie M) :=
  Module.Free.of_equiv (ofLinearEquiv R M)

end Linear

section SemiDirect

open _root_.LieAlgebra _root_.LieAlgebra.SemiDirectSum

variable (R L M : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- The Lie algebra homomorphism `L →ₗ⁅R⁆ LieDerivation R (AbelianLie M) (AbelianLie M)` induced
by the `L`-module structure on `M`, sending `x : L` to `m ↦ ofAbelian ⁅x, ofAbelian.symm m⁆`. -/
def lieHom : L →ₗ⁅R⁆ LieDerivation R (AbelianLie M) (AbelianLie M) where
  toFun x :=
    { toLinearMap :=
        (ofLinearEquiv R M).toLinearMap ∘ₗ
          LieModule.toEnd R L M x ∘ₗ (ofLinearEquiv R M).symm.toLinearMap
      leibniz' _ _ := by simp only [lie_eq_zero, map_zero, sub_self] }
  map_add' x y := by ext m; exact ofAbelian.symm.injective (by simp)
  map_smul' r x := by ext m; exact ofAbelian.symm.injective (by simp)
  map_lie' {x y} := by
    ext m
    apply ofAbelian.symm.injective
    rw [LieDerivation.commutator_apply]
    simp

theorem lieHom_def (x : L) :
    (lieHom R L M x : AbelianLie M →ₗ[R] AbelianLie M) =
      (ofLinearEquiv R M).toLinearMap ∘ₗ
        LieModule.toEnd R L M x ∘ₗ (ofLinearEquiv R M).symm.toLinearMap := rfl

@[simp, grind =]
theorem lieHom_apply_apply (x : L) (m : AbelianLie M) :
    lieHom R L M x m = ofAbelian ⁅x, ofAbelian.symm m⁆ := rfl

variable {R L M}

/-- Bracket of `inr x` with `inl (ofAbelian m)` in `AbelianLie M ⋊⁅lieHom R L M⁆ L`. -/
@[grind =]
theorem lie_inr_inl_lieHom (x : L) (m : M) :
    ⁅inr (lieHom R L M) x, inl (lieHom R L M) (ofAbelian m)⁆ =
      inl (lieHom R L M) (ofAbelian ⁅x, m⁆) := by
  ext <;> simp

/-- The kernel of `projr (lieHom R L M)` is an abelian Lie ideal of the semidirect sum. -/
instance instIsLieAbelianKerProjr : IsLieAbelian (projr (lieHom R L M)).ker := by
  refine ⟨fun u v ↦ Subtype.ext ?_⟩
  have hu : u.val.right = 0 := u.property
  have hv : v.val.right = 0 := v.property
  change ⁅(u : AbelianLie M ⋊⁅lieHom R L M⁆ L), (v : AbelianLie M ⋊⁅lieHom R L M⁆ L)⁆ = 0
  ext <;> simp [hu, hv]

/-- The underlying `LieSubalgebra` of `(projr (lieHom R L M)).ker` coincides with the range of
`inl (lieHom R L M)`. -/
theorem ker_projr_toLieSubalgebra_eq_range_inl :
    (projr (lieHom R L M)).ker.toLieSubalgebra = (inl (lieHom R L M)).range :=
  (IsExtension.exact (i := inl (lieHom R L M)) (p := projr (lieHom R L M))).symm

/-- The abelian module semidirect sum `AbelianLie M ⋊⁅lieHom R L M⁆ L` is perfect if and only if
`L` is perfect and `⁅(⊤ : LieIdeal R L), (⊤ : LieSubmodule R L M)⁆ = ⊤`. -/
theorem derivedSeries_one_semiDirect_eq_top_iff :
    derivedSeries R (AbelianLie M ⋊⁅lieHom R L M⁆ L) 1 = ⊤ ↔
      derivedSeries R L 1 = ⊤ ∧ ⁅(⊤ : LieIdeal R L), (⊤ : LieSubmodule R L M)⁆ = ⊤ := by
  let ψ := lieHom R L M
  let E := AbelianLie M ⋊⁅ψ⁆ L
  constructor
  · intro hE
    refine ⟨?_, ?_⟩
    · rw [← LieIdeal.derivedSeries_map_eq 1 (projr_surjective ψ), hE, eq_top_iff]
      intro x _
      have hmem := LieIdeal.mem_map (f := projr ψ) (LieSubmodule.mem_top (inr ψ x))
      simpa using hmem
    · rw [← LieSubmodule.toSubmodule_eq_top, eq_top_iff]
      intro m _
      let p : E →ₗ[R] M := (ofLinearEquiv R M).symm.toLinearMap ∘ₗ projl ψ
      have hp_mem : ∀ z ∈ (derivedSeries R E 1).toSubmodule,
          p z ∈ (⁅(⊤ : LieIdeal R L), (⊤ : LieSubmodule R L M)⁆).toSubmodule := by
        intro z hz
        rw [← LieIdeal.toLieSubalgebra_toSubmodule, LieAlgebra.coe_derivedSeries_one_eq] at hz
        induction hz using Submodule.span_induction with
        | mem _ hw =>
          obtain ⟨u, v, rfl⟩ := hw
          have hpuv : p ⁅u, v⁆ =
              ⁅u.right, ofAbelian.symm v.left⁆ - ⁅v.right, ofAbelian.symm u.left⁆ := by
            change ofAbelian.symm (⁅u, v⁆.left) = _
            rw [lie_eq_mk]
            simp [ψ]
          rw [hpuv]
          exact sub_mem (LieSubmodule.lie_mem_lie trivial trivial)
            (LieSubmodule.lie_mem_lie trivial trivial)
        | zero => simp
        | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
        | smul c _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
      have hinl : inl ψ (ofAbelian m) ∈ (derivedSeries R E 1).toSubmodule := by rw [hE]; trivial
      exact hp_mem _ hinl
  · rintro ⟨hL, hM⟩
    rw [eq_top_iff]
    intro z _
    have hz : z = inl ψ z.left + inr ψ z.right := by ext <;> simp
    rw [hz]
    refine add_mem ?_ ?_
    · have hm : ofAbelian.symm z.left ∈
          (⁅(⊤ : LieIdeal R L), (⊤ : LieSubmodule R L M)⁆).toSubmodule := by
        rw [hM]; trivial
      rw [LieSubmodule.lieIdeal_oper_eq_linear_span'] at hm
      suffices ∀ w : M, w ∈ Submodule.span R
          {w : M | ∃ a ∈ (⊤ : LieIdeal R L), ∃ v ∈ (⊤ : LieSubmodule R L M), ⁅a, v⁆ = w} →
          inl ψ (ofAbelian w) ∈ derivedSeries R E 1 by
        simpa using this (ofAbelian.symm z.left) hm
      intro w hw
      induction hw using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨a, _, v, _, rfl⟩ := h
        rw [← lie_inr_inl_lieHom]
        exact LieSubmodule.lie_mem_lie trivial trivial
      | zero => rw [ofAbelian_zero, map_zero]; exact zero_mem _
      | add _ _ _ _ hx hy => rw [ofAbelian_add, map_add]; exact add_mem hx hy
      | smul c _ _ hx => rw [ofAbelian_smul, map_smul]; exact Submodule.smul_mem _ c hx
    · have hx : z.right ∈ (derivedSeries R L 1).toSubmodule := by rw [hL]; trivial
      rw [← LieIdeal.toLieSubalgebra_toSubmodule, LieAlgebra.coe_derivedSeries_one_eq] at hx
      suffices ∀ y ∈ Submodule.span R {b : L | ∃ u v : L, ⁅u, v⁆ = b},
          inr ψ y ∈ derivedSeries R E 1 from this z.right hx
      intro y hy
      induction hy using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨a, b, rfl⟩ := h
        rw [LieHom.map_lie]
        exact LieSubmodule.lie_mem_lie trivial trivial
      | zero => rw [map_zero]; exact zero_mem _
      | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
      | smul c _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

/-- When `L` is perfect (`derivedSeries R L 1 = ⊤`), `AbelianLie M ⋊⁅lieHom R L M⁆ L` is perfect
if and only if `⁅(⊤ : LieIdeal R L), (⊤ : LieSubmodule R L M)⁆ = ⊤`. -/
theorem derivedSeries_one_semiDirect_eq_top_iff_of_derivedSeries_eq_top
    (hL : derivedSeries R L 1 = ⊤) :
    derivedSeries R (AbelianLie M ⋊⁅lieHom R L M⁆ L) 1 = ⊤ ↔
      ⁅(⊤ : LieIdeal R L), (⊤ : LieSubmodule R L M)⁆ = ⊤ := by
  rw [derivedSeries_one_semiDirect_eq_top_iff]
  exact and_iff_right hL

end SemiDirect

section Radical

open _root_.LieAlgebra _root_.LieAlgebra.SemiDirectSum

/-- Over a field `K`, if `L` is finite-dimensional with trivial solvable radical and `M` is
finite-dimensional, then the solvable radical of `AbelianLie M ⋊⁅lieHom K L M⁆ L` is the kernel of
`projr (lieHom K L M)`. -/
theorem radical_semiDirect_eq_ker_projr (K L M : Type*) [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [HasTrivialRadical K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] [FiniteDimensional K M] :
    radical K (AbelianLie M ⋊⁅lieHom K L M⁆ L) = (projr (lieHom K L M)).ker := by
  let ψ := lieHom K L M
  let E := AbelianLie M ⋊⁅ψ⁆ L
  refine le_antisymm ?_ ((LieIdeal.solvable_iff_le_radical K E (projr ψ).ker).mp inferInstance)
  have _ : IsSolvable ((radical K E).map (projr ψ)) :=
    LieIdeal.isSolvable_map (projr ψ) (radical K E) (projr_surjective ψ)
  have hbot : (radical K E).map (projr ψ) = ⊥ := HasTrivialRadical.eq_bot_of_isSolvable _
  exact LieIdeal.map_eq_bot_iff.mp hbot

/-- Over a field `K`, if `L` is a Killing Lie algebra and `M` is finite-dimensional, then the
solvable radical of `AbelianLie M ⋊⁅lieHom K L M⁆ L` is `(projr (lieHom K L M)).ker`. -/
theorem radical_eq_ker_projr (K L M : Type*) [Field K] [LieRing L] [LieAlgebra K L]
    [IsKilling K L] [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [FiniteDimensional K M] :
    radical K (AbelianLie M ⋊⁅lieHom K L M⁆ L) = (projr (lieHom K L M)).ker := by
  have := TauCeti.finite_of_isKilling (R := K) (L := L)
  exact radical_semiDirect_eq_ker_projr K L M

/-- Over a field `K`, if `L` is a Killing Lie algebra, then `AbelianLie M ⋊⁅lieHom K L M⁆ L` is
perfect if and only if `⁅(⊤ : LieIdeal K L), (⊤ : LieSubmodule K L M)⁆ = ⊤`. -/
theorem derivedSeries_one_semiDirect_eq_top_iff_of_isKilling {K L M : Type*} [Field K]
    [LieRing L] [LieAlgebra K L] [IsKilling K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] :
    derivedSeries K (AbelianLie M ⋊⁅lieHom K L M⁆ L) 1 = ⊤ ↔
      ⁅(⊤ : LieIdeal K L), (⊤ : LieSubmodule K L M)⁆ = ⊤ :=
  derivedSeries_one_semiDirect_eq_top_iff_of_derivedSeries_eq_top
    (TauCeti.derivedSeries_one_eq_top_of_isKilling K L)

end Radical

end AbelianLie

/-! ### 2. Module decomposition into commutator image and invariants -/

namespace LieModule

section KillingModuleDecomposition

variable (K S M : Type*) [Field K] [CharZero K] [LieRing S] [LieAlgebra K S]
  [LieAlgebra.IsKilling K S] [AddCommGroup M] [Module K M] [LieRingModule S M]
  [LieModule K S M] [FiniteDimensional K M]

/-- For a finite-dimensional module `M` over a Killing Lie algebra `S` over a field `K` of
characteristic zero, the commutator submodule `⁅(⊤ : LieIdeal K S), (⊤ : LieSubmodule K S M)⁆` and
the invariant submodule `maxTrivSubmodule K S M` are complementary `S`-submodules. -/
theorem isCompl_lie_top_maxTrivSubmodule :
    IsCompl ⁅(⊤ : LieIdeal K S), (⊤ : LieSubmodule K S M)⁆ (maxTrivSubmodule K S M) := by
  set N : LieSubmodule K S M := ⁅(⊤ : LieIdeal K S), (⊤ : LieSubmodule K S M)⁆
  set T : LieSubmodule K S M := maxTrivSubmodule K S M
  refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun m ⟨hmN, hmT⟩ ↦ ?_), ?_⟩
  · obtain ⟨U, hU⟩ := TauCeti.exists_isCompl_of_isKilling T
    have hNU : N ≤ U := by
      rw [LieSubmodule.lie_le_iff]
      intro a _ v _
      have hv : v ∈ T.toSubmodule ⊔ U.toSubmodule := by
        rw [(LieSubmodule.isCompl_toSubmodule.mpr hU).codisjoint.eq_top]
        exact Submodule.mem_top
      obtain ⟨t, ht, u, hu, rfl⟩ := Submodule.mem_sup.mp hv
      rw [lie_add, (mem_maxTrivSubmodule K S M t).mp ht a, zero_add]
      exact U.lie_mem hu
    exact hU.symm.disjoint.le_bot ⟨hNU hmN, hmT⟩
  · obtain ⟨W, hW⟩ := TauCeti.exists_isCompl_of_isKilling N
    have hWT : W ≤ T := fun w hw ↦ (mem_maxTrivSubmodule K S M w).mpr fun a ↦
      (LieSubmodule.mem_bot _).mp
        (hW.disjoint.le_bot ⟨LieSubmodule.lie_mem_lie trivial trivial, W.lie_mem hw⟩)
    rw [codisjoint_iff, eq_top_iff, ← hW.codisjoint.eq_top]
    exact sup_le_sup_left hWT N

/-- `K`-submodule form of `LieModule.isCompl_lie_top_maxTrivSubmodule`. -/
theorem isCompl_toSubmodule_lie_top_maxTrivSubmodule :
    IsCompl (⁅(⊤ : LieIdeal K S), (⊤ : LieSubmodule K S M)⁆).toSubmodule
      (maxTrivSubmodule K S M).toSubmodule :=
  LieSubmodule.isCompl_toSubmodule.mpr (isCompl_lie_top_maxTrivSubmodule K S M)

/-- For a finite-dimensional module `M` over a Killing Lie algebra `S` in characteristic zero,
`⁅S, ⁅S, M⁆⁆ = ⁅S, M⁆`. -/
@[simp]
theorem lie_top_lie_top_eq :
    ⁅(⊤ : LieIdeal K S), ⁅(⊤ : LieIdeal K S), (⊤ : LieSubmodule K S M)⁆⁆ =
      ⁅(⊤ : LieIdeal K S), (⊤ : LieSubmodule K S M)⁆ := by
  refine le_antisymm
    ((LieSubmodule.lie_le_iff _ _ _).mpr fun _ ha _ _ ↦ LieSubmodule.lie_mem_lie ha trivial) ?_
  rw [LieSubmodule.lie_le_iff]
  intro a _ m _
  have hm : m ∈ (⁅(⊤ : LieIdeal K S), (⊤ : LieSubmodule K S M)⁆).toSubmodule ⊔
      (maxTrivSubmodule K S M).toSubmodule := by
    rw [(isCompl_toSubmodule_lie_top_maxTrivSubmodule K S M).codisjoint.eq_top]
    exact Submodule.mem_top
  obtain ⟨u, hu, t, ht, rfl⟩ := Submodule.mem_sup.mp hm
  rw [lie_add, (mem_maxTrivSubmodule K S M t).mp ht a, add_zero]
  exact LieSubmodule.lie_mem_lie trivial hu

/-- Viewed as an `S`-module in its own right, `N₁ = ⁅(⊤ : LieIdeal K S), (⊤ : LieSubmodule K S M)⁆`
satisfies `⁅S, N₁⁆ = N₁`. -/
@[simp]
theorem lie_top_restrict_lie_top_eq_top :
    ⁅(⊤ : LieIdeal K S),
      (⊤ : LieSubmodule K S ↥⁅(⊤ : LieIdeal K S), (⊤ : LieSubmodule K S M)⁆)⁆ = ⊤ := by
  let N₁ := ⁅(⊤ : LieIdeal K S), (⊤ : LieSubmodule K S M)⁆
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ -
  have hx' : x ∈ (⁅(⊤ : LieIdeal K S), N₁⁆).toSubmodule := by rwa [lie_top_lie_top_eq K S M]
  rw [LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx'
  suffices ∀ y : M, y ∈ Submodule.span K
      {y : M | ∃ a ∈ (⊤ : LieIdeal K S), ∃ v ∈ N₁, ⁅a, v⁆ = y} →
      ∀ hy : y ∈ N₁,
        (⟨y, hy⟩ : ↥N₁) ∈ ⁅(⊤ : LieIdeal K S), (⊤ : LieSubmodule K S ↥N₁)⁆ from
    this x hx' hx
  have hspan_le : Submodule.span K
      {y : M | ∃ a ∈ (⊤ : LieIdeal K S), ∃ v ∈ N₁, ⁅a, v⁆ = y} ≤ N₁.toSubmodule := by
    rw [← LieSubmodule.lieIdeal_oper_eq_linear_span', lie_top_lie_top_eq K S M]
  intro y hy_span
  induction hy_span using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a, ha, v, hv, rfl⟩ := h
    intro hv'
    exact LieSubmodule.lie_mem_lie (x := a) (m := (⟨v, hv⟩ : ↥N₁)) ha trivial
  | zero => intro _; exact zero_mem _
  | add y₁ y₂ hy₁ hy₂ ih₁ ih₂ =>
    intro hy
    exact add_mem (ih₁ (hspan_le hy₁)) (ih₂ (hspan_le hy₂))
  | smul c y₁ hy₁ ih₁ =>
    intro hy
    exact Submodule.smul_mem _ c (ih₁ (hspan_le hy₁))

/-- Viewed as an `S`-module, `N₁ = ⁅(⊤ : LieIdeal K S), (⊤ : LieSubmodule K S M)⁆` has trivial
`S`-invariants. -/
@[simp]
theorem maxTrivSubmodule_lie_top_eq_bot :
    maxTrivSubmodule K S ↥⁅(⊤ : LieIdeal K S), (⊤ : LieSubmodule K S M)⁆ = ⊥ := by
  rw [eq_bot_iff]
  intro u hu
  rw [LieSubmodule.mem_bot]
  apply Subtype.ext
  have huM : (u : M) ∈ maxTrivSubmodule K S M :=
    (mem_maxTrivSubmodule K S M (u : M)).mpr fun a ↦
      congrArg Subtype.val ((mem_maxTrivSubmodule K S _ u).mp hu a)
  exact (LieSubmodule.mem_bot (u : M)).mp
    ((isCompl_lie_top_maxTrivSubmodule K S M).disjoint.le_bot ⟨u.property, huM⟩)

/-- Canonical `S`-equivariant projection `M →ₗ⁅K,S⁆ ↥⁅(⊤ : LieIdeal K S), (⊤ : LieSubmodule K S M)⁆`
along the invariant submodule `maxTrivSubmodule K S M`. -/
noncomputable def commutatorProj :
    M →ₗ⁅K,S⁆ ↥⁅(⊤ : LieIdeal K S), (⊤ : LieSubmodule K S M)⁆ where
  toLinearMap := (⁅(⊤ : LieIdeal K S), (⊤ : LieSubmodule K S M)⁆).toSubmodule.projectionOnto
    (maxTrivSubmodule K S M).toSubmodule (isCompl_toSubmodule_lie_top_maxTrivSubmodule K S M)
  map_lie' {a m} := by
    let hC := isCompl_toSubmodule_lie_top_maxTrivSubmodule K S M
    let p := (⁅(⊤ : LieIdeal K S), (⊤ : LieSubmodule K S M)⁆).toSubmodule.projectionOnto
      (maxTrivSubmodule K S M).toSubmodule hC
    let q := (maxTrivSubmodule K S M).toSubmodule.projectionOnto
      (⁅(⊤ : LieIdeal K S), (⊤ : LieSubmodule K S M)⁆).toSubmodule hC.symm
    have hsum : (p m : M) + (q m : M) = m := by
      simpa [p, q] using
        LinearMap.congr_fun (Submodule.subtype_comp_projectionOnto_add_eq_id hC) m
    have hqm : ⁅a, (q m : M)⁆ = 0 := (mem_maxTrivSubmodule K S M (q m : M)).mp (q m).property a
    have hbr : ⁅a, m⁆ = ⁅a, (p m : M)⁆ := by
      conv_lhs => rw [← hsum]
      rw [lie_add, hqm, add_zero]
    apply Subtype.ext
    change (p ⁅a, m⁆ : M) = ⁅a, (p m : M)⁆
    have hmem : ⁅a, m⁆ ∈ (⁅(⊤ : LieIdeal K S), (⊤ : LieSubmodule K S M)⁆).toSubmodule :=
      LieSubmodule.lie_mem_lie trivial trivial
    exact (congrArg Subtype.val (Submodule.projectionOnto_apply_of_mem_left hC hmem)).trans hbr

theorem commutatorProj_def :
    (commutatorProj K S M).toLinearMap =
      (⁅(⊤ : LieIdeal K S), (⊤ : LieSubmodule K S M)⁆).toSubmodule.projectionOnto
        (maxTrivSubmodule K S M).toSubmodule
        (isCompl_toSubmodule_lie_top_maxTrivSubmodule K S M) := rfl

variable {K S M}

theorem commutatorProj_apply_of_mem_lie_top {m : M}
    (hm : m ∈ ⁅(⊤ : LieIdeal K S), (⊤ : LieSubmodule K S M)⁆) :
    commutatorProj K S M m = ⟨m, hm⟩ :=
  Submodule.projectionOnto_apply_of_mem_left
    (isCompl_toSubmodule_lie_top_maxTrivSubmodule K S M) hm

@[simp, grind =]
theorem commutatorProj_coe (u : ↥⁅(⊤ : LieIdeal K S), (⊤ : LieSubmodule K S M)⁆) :
    commutatorProj K S M (u : M) = u :=
  Submodule.projectionOnto_apply_left
    (isCompl_toSubmodule_lie_top_maxTrivSubmodule K S M) u

theorem commutatorProj_apply_eq_zero_of_mem_maxTrivSubmodule {m : M}
    (hm : m ∈ maxTrivSubmodule K S M) :
    commutatorProj K S M m = 0 :=
  Submodule.projectionOnto_apply_of_mem_right
    (isCompl_toSubmodule_lie_top_maxTrivSubmodule K S M) hm

@[simp, grind =]
theorem commutatorProj_coe_maxTrivSubmodule (v : maxTrivSubmodule K S M) :
    commutatorProj K S M (v : M) = 0 :=
  commutatorProj_apply_eq_zero_of_mem_maxTrivSubmodule v.property

@[simp, grind =]
theorem lie_coe_commutatorProj (a : S) (m : M) :
    ⁅a, (commutatorProj K S M m : M)⁆ = ⁅a, m⁆ := by
  rw [← LieSubmodule.coe_bracket, ← LieModuleHom.map_lie,
    commutatorProj_apply_of_mem_lie_top (LieSubmodule.lie_mem_lie trivial trivial)]

theorem commutatorProj_lie (a : S) (m : M) :
    commutatorProj K S M ⁅a, m⁆ = ⟨⁅a, m⁆, LieSubmodule.lie_mem_lie trivial trivial⟩ :=
  commutatorProj_apply_of_mem_lie_top (LieSubmodule.lie_mem_lie trivial trivial)

@[simp]
theorem ker_commutatorProj :
    (commutatorProj K S M).ker = maxTrivSubmodule K S M := by
  ext m
  change m ∈ LinearMap.ker (commutatorProj K S M).toLinearMap ↔ m ∈ maxTrivSubmodule K S M
  rw [commutatorProj_def, Submodule.ker_projectionOnto]
  rfl

end KillingModuleDecomposition

end LieModule

/-! ### 3. Coroot and $\mathfrak{sl}_2$-triple generation of split Killing Lie algebras -/

namespace LieAlgebra.IsKilling

section SplitGeneration

variable {K S : Type*} [Field K] [CharZero K] [LieRing S] [LieAlgebra K S]
  [LieAlgebra.IsKilling K S]

section WithFinite

variable [FiniteDimensional K S]

/-- In a finite-dimensional Killing Lie algebra `S` over a field `K` of characteristic zero, every
splitting Cartan subalgebra `H` is spanned over `K` by the coroots of the nonzero roots of
`(S, H)`. -/
theorem span_coroot_isNonZero_eq_top (H : LieSubalgebra K S) [H.IsCartanSubalgebra]
    [LieModule.IsTriangularizable K H S] :
    Submodule.span K ((fun α : LieModule.Weight K H S ↦ coroot α) '' {α | α.IsNonZero}) = ⊤ := by
  rw [← RootPairing.IsRootSystem.span_coroot_eq_top (P := rootSystem H)]
  congr 1
  ext h
  simp

/-- Coerced into the ambient Lie algebra `S`, the coroots of the nonzero roots of `(S, H)` span
`H.toSubmodule`. -/
theorem span_coe_coroot_isNonZero_eq (H : LieSubalgebra K S) [H.IsCartanSubalgebra]
    [LieModule.IsTriangularizable K H S] :
    Submodule.span K
      ((fun α : LieModule.Weight K H S ↦ (coroot α : S)) '' {α | α.IsNonZero}) =
      H.toSubmodule := by
  have hmap := congrArg (Submodule.map H.toSubmodule.subtype) (span_coroot_isNonZero_eq_top H)
  rwa [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.image_comp] at hmap

/-- Any finite-dimensional Killing Lie algebra `S` over a field `K` of characteristic zero admitting
a splitting Cartan subalgebra `H` is spanned as a `K`-vector space by the union of its
$\mathfrak{sl}_2$-triples. -/
theorem span_isSl2Triple_eq_top (H : LieSubalgebra K S) [H.IsCartanSubalgebra]
    [LieModule.IsTriangularizable K H S] :
    Submodule.span K {x : S | ∃ h e f : S, IsSl2Triple h e f ∧ (x = h ∨ x = e ∨ x = f)} = ⊤ := by
  obtain ⟨x, hx⟩ := TauCeti.exists_isSl2System K H (L := S)
  rw [eq_top_iff, ← hx.span_range_sup_toSubmodule_eq_top, sup_le_iff]
  refine ⟨Submodule.span_le.mpr ?_, ?_⟩
  · rintro _ ⟨α, rfl⟩
    by_cases hα : α.IsNonZero
    · exact Submodule.subset_span
        ⟨coroot α, x α, x (-α), hx.isSl2Triple α hα, Or.inr (Or.inl rfl)⟩
    · rw [hx.eq_zero_of_isZero α (not_not.mp hα)]
      exact zero_mem _
  · rw [← span_coe_coroot_isNonZero_eq H]
    refine Submodule.span_mono ?_
    rintro _ ⟨α, hα, rfl⟩
    exact ⟨coroot α, x α, x (-α), hx.isSl2Triple α hα, Or.inl rfl⟩

end WithFinite

/-- If a Killing Lie algebra `S` in characteristic zero admits a splitting Cartan subalgebra `H` and
an element `m` of an `S`-module `M` is not `S`-invariant (`∃ a : S, ⁅a, m⁆ ≠ 0`), then some
$\mathfrak{sl}_2$-triple subalgebra moves `m`. -/
theorem exists_isSl2Triple_lie_ne_zero_of_isTriangularizable (H : LieSubalgebra K S)
    [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H S]
    {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule S M] [LieModule K S M]
    {m : M} (hm : ∃ a : S, ⁅a, m⁆ ≠ 0) :
    ∃ (h e f : S) (t : IsSl2Triple h e f), ∃ x ∈ t.toLieSubalgebra K, ⁅x, m⁆ ≠ 0 := by
  have _ : FiniteDimensional K S := TauCeti.finite_of_isKilling (R := K) (L := S)
  by_contra! hzero
  obtain ⟨a, ha⟩ := hm
  let f_m : S →ₗ[K] M :=
    { toFun := fun s ↦ ⁅s, m⁆
      map_add' := fun x y ↦ add_lie x y m
      map_smul' := fun c x ↦ smul_lie c x m }
  have hker : {x : S | ∃ h e f : S, IsSl2Triple h e f ∧ (x = h ∨ x = e ∨ x = f)} ⊆
      (LinearMap.ker f_m : Set S) := by
    rintro x ⟨h, e, f, t, rfl | rfl | rfl⟩
    · exact LinearMap.mem_ker.mpr (hzero x e f t x t.h_mem_toLieSubalgebra)
    · exact LinearMap.mem_ker.mpr (hzero h x f t x t.e_mem_toLieSubalgebra)
    · exact LinearMap.mem_ker.mpr (hzero h e x t x t.f_mem_toLieSubalgebra)
  have htop : (⊤ : Submodule K S) ≤ LinearMap.ker f_m := by
    rw [← span_isSl2Triple_eq_top H]
    exact Submodule.span_le.mpr hker
  exact ha (LinearMap.mem_ker.mp (htop Submodule.mem_top))

/-- Over an algebraically closed field `K` of characteristic zero, if an element `m` of an
`S`-module `M` over a Killing Lie algebra `S` satisfies `∃ a : S, ⁅a, m⁆ ≠ 0`, then some
$\mathfrak{sl}_2$-triple subalgebra moves `m`. -/
theorem exists_isSl2Triple_lie_ne_zero [IsAlgClosed K]
    {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule S M] [LieModule K S M]
    {m : M} (hm : ∃ a : S, ⁅a, m⁆ ≠ 0) :
    ∃ (h e f : S) (t : IsSl2Triple h e f), ∃ x ∈ t.toLieSubalgebra K, ⁅x, m⁆ ≠ 0 := by
  have _ : FiniteDimensional K S := TauCeti.finite_of_isKilling (R := K) (L := S)
  obtain ⟨x₀, _⟩ := LieAlgebra.exists_isCartanSubalgebra_engel K S
  exact exists_isSl2Triple_lie_ne_zero_of_isTriangularizable (LieSubalgebra.engel K x₀) hm

end SplitGeneration

end LieAlgebra.IsKilling

/-! ### 4. Commuting-action vanishing on $\mathfrak{sl}_2$-modules -/

namespace LieBiderivation

section CommutingActionSl2Std

open _root_.LieAlgebra TauCeti.Sl2Std
open TauCeti (Sl2Std)

variable {K : Type*} [Field K] [CharZero K]

/-- On a nontrivial standard irreducible $\mathfrak{sl}_2$-module `Sl2Std K n` (`n ≠ 0`) over a
field `K` of characteristic zero, any `K`-linear map `F : sl (Fin 2) K →ₗ[K] Sl2Std K n` satisfying
the commuting-action relation `∀ x y, ⁅x, F y⁆ = ⁅y, F x⁆` vanishes identically. -/
theorem eq_zero_of_lie_apply_comm_sl2Std {n : ℕ} (hn : n ≠ 0)
    {F : SpecialLinear.sl (Fin 2) K →ₗ[K] Sl2Std K n}
    (hF : ∀ x y : SpecialLinear.sl (Fin 2) K, ⁅x, F y⁆ = ⁅y, F x⁆) :
    F = 0 := by
  let e₀ := TauCeti.slFinTwoBasis K 0
  let f₀ := TauCeti.slFinTwoBasis K 1
  let h₀ := TauCeti.slFinTwoBasis K 2
  set a : Sl2Std K n := F e₀
  set b : Sl2Std K n := F f₀
  set c : Sl2Std K n := F h₀
  have hef : raise K n b = lower K n a := by
    have h := hF e₀ f₀
    dsimp only [e₀, f₀] at h
    rwa [lie_slFinTwoBasis_zero, lie_slFinTwoBasis_one] at h
  have heh : raise K n c = diag K n a := by
    have h := hF e₀ h₀
    dsimp only [e₀, h₀] at h
    rwa [lie_slFinTwoBasis_zero, lie_slFinTwoBasis_two] at h
  have hfh : lower K n c = diag K n b := by
    have h := hF f₀ h₀
    dsimp only [f₀, h₀] at h
    rwa [lie_slFinTwoBasis_one, lie_slFinTwoBasis_two] at h
  have hc_zero : c = 0 := by
    funext i
    have hcomm_l : diag K n ∘ₗ lower K n - lower K n ∘ₗ diag K n = -((2 : K) • lower K n) := by
      let _ : LieRing (Module.End K (Sl2Std K n)) := LieRing.ofAssociativeRing
      simpa [LieRing.of_associative_ring_bracket, Module.End.mul_eq_comp] using
        (lie_diag_lower (K := K) (n := n))
    have hcomm_r : diag K n ∘ₗ raise K n - raise K n ∘ₗ diag K n = (2 : K) • raise K n := by
      let _ : LieRing (Module.End K (Sl2Std K n)) := LieRing.ofAssociativeRing
      simpa [LieRing.of_associative_ring_bracket, Module.End.mul_eq_comp] using
        (lie_diag_raise (K := K) (n := n))
    have ha_i := congrFun (LinearMap.congr_fun hcomm_l a) i
    have hb_i := congrFun (LinearMap.congr_fun hcomm_r b) i
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.smul_apply,
      TauCeti.Sl2Std.sub_apply, TauCeti.Sl2Std.neg_apply, TauCeti.Sl2Std.smul_apply,
      ← heh, ← hfh, ← hef, lower_raise_apply, raise_lower_apply, diag_apply] at ha_i hb_i
    have hpoly : -((n : K) * ((n : K) + 2)) * c i = 0 := by
      linear_combination -((n : K) - 2 * (i : ℕ) - 2) * ha_i + ((n : K) - 2 * (i : ℕ) + 2) * hb_i
    have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hn2K : (n : K) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
    exact (mul_eq_zero.mp hpoly).resolve_left (neg_ne_zero.mpr (mul_ne_zero hnK hn2K))
  have hda : diag K n a = 0 := by rw [← heh, hc_zero, map_zero]
  have hdb : diag K n b = 0 := by rw [← hfh, hc_zero, map_zero]
  have hoff {v : Sl2Std K n} (hd : diag K n v = 0) (i : Fin (n + 1)) (hi : 2 * (i : ℕ) ≠ n) :
      v i = 0 := by
    have h := congrFun hd i
    rw [diag_apply, TauCeti.Sl2Std.zero_apply] at h
    have hne : (n : K) - 2 * (i : ℕ) ≠ 0 := fun h0 ↦
      hi (by exact_mod_cast (sub_eq_zero.mp h0).symm)
    exact (mul_eq_zero.mp h).resolve_left hne
  have hb_zero : b = 0 := by
    funext i
    by_cases hi : 2 * (i : ℕ) = n
    · let j : Fin (n + 1) := ⟨(i : ℕ) - 1, by omega⟩
      have hj_lt : (j : ℕ) < n := by dsimp [j]; omega
      have hj_succ : (⟨(j : ℕ) + 1, by omega⟩ : Fin (n + 1)) = i := by ext; dsimp [j]; omega
      have hstep := congrFun hef j
      rw [raise_apply, dite_eq_left hj_lt, hj_succ, lower_apply] at hstep
      have hrhs : (if h : 0 < (j : ℕ) then
          ((n : K) - (j : ℕ) + 1) * a ⟨(j : ℕ) - 1, by omega⟩ else 0) = 0 := by
        split_ifs with hj0
        · rw [hoff hda ⟨(j : ℕ) - 1, by omega⟩ (by dsimp [j] at hj0 ⊢; omega), mul_zero]
        · rfl
      rw [hrhs] at hstep
      have hfactor_ne : (((j : ℕ) : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (j : ℕ)
      exact (mul_eq_zero.mp hstep).resolve_left hfactor_ne
    · exact hoff hdb i hi
  have hlower_a : lower K n a = 0 := by rw [← hef, hb_zero, map_zero]
  have ha_zero : a = 0 := by
    funext i
    by_cases hi : 2 * (i : ℕ) = n
    · let j : Fin (n + 1) := ⟨(i : ℕ) + 1, by omega⟩
      have hj0 : 0 < (j : ℕ) := by dsimp [j]; omega
      have hj_pred : (⟨(j : ℕ) - 1, by omega⟩ : Fin (n + 1)) = i := by ext; dsimp [j]
      have hstep := congrFun hlower_a j
      rw [lower_apply, dite_eq_left hj0, hj_pred, TauCeti.Sl2Std.zero_apply] at hstep
      have hcoeff : (n : K) - (j : ℕ) + 1 ≠ 0 := by
        have hj_eq : ((j : ℕ) : K) = (((i : ℕ) + 1 : ℕ) : K) := rfl
        have hnj : (n : K) = 2 * ((i : ℕ) : K) := by exact_mod_cast hi.symm
        have hval : (n : K) - (j : ℕ) + 1 = ((i : ℕ) : K) := by
          rw [hj_eq, hnj]; push_cast; ring
        rw [hval]
        exact Nat.cast_ne_zero.mpr (by omega)
      exact (mul_eq_zero.mp hstep).resolve_left hcoeff
    · exact hoff hda i hi
  refine (TauCeti.slFinTwoBasis K).ext fun k ↦ ?_
  fin_cases k
  · simpa [e₀, a] using ha_zero
  · simpa [f₀, b] using hb_zero
  · simpa [h₀, c] using hc_zero

/-- On any standard irreducible $\mathfrak{sl}_2$-module `Sl2Std K n` (`n : ℕ`, including `n = 0`)
over a field `K` of characteristic zero, if `F : sl (Fin 2) K →ₗ[K] Sl2Std K n` satisfies
`∀ x y, ⁅x, F y⁆ = ⁅y, F x⁆`, then `⁅x, F y⁆ = 0` for all `x, y`. -/
theorem lie_apply_eq_zero_of_lie_apply_comm_sl2Std {n : ℕ}
    {F : SpecialLinear.sl (Fin 2) K →ₗ[K] Sl2Std K n}
    (hF : ∀ x y : SpecialLinear.sl (Fin 2) K, ⁅x, F y⁆ = ⁅y, F x⁆)
    (x y : SpecialLinear.sl (Fin 2) K) :
    ⁅x, F y⁆ = 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · let _ : LieRing (Module.End K (Sl2Std K 0)) := LieRing.ofAssociativeRing
    have hrep0 : rep K 0 = 0 := by
      have hlin : (rep K 0).toLinearMap = 0 := by
        have hcases : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
        refine (TauCeti.slFinTwoBasis K).ext fun k ↦ ?_
        rcases hcases k with rfl | rfl | rfl
        · change rep K 0 (TauCeti.slFinTwoBasis K 0) = 0
          rw [rep_apply_basis, Matrix.cons_val_zero, raise_zero]
        · change rep K 0 (TauCeti.slFinTwoBasis K 1) = 0
          rw [rep_apply_basis, Matrix.cons_val_one, Matrix.cons_val_zero, lower_zero]
        · change rep K 0 (TauCeti.slFinTwoBasis K 2) = 0
          rw [rep_apply_basis]
          refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
          fin_cases i
          simp [diag_apply]
      exact LieHom.ext fun z ↦ LinearMap.congr_fun hlin z
    rw [lie_eq_rep_apply, hrep0]
    rfl
  · rw [eq_zero_of_lie_apply_comm_sl2Std hn hF, LinearMap.zero_apply, lie_zero]

end CommutingActionSl2Std

end LieBiderivation

namespace IsSl2Triple

section CommutingAction

open _root_.LieAlgebra

private theorem lie_apply_eq_zero_of_lie_apply_comm_slFinTwo_algClosed {K M : Type*}
    [Field K] [CharZero K] [IsAlgClosed K]
    [AddCommGroup M] [Module K M] [LieRingModule (SpecialLinear.sl (Fin 2) K) M]
    [LieModule K (SpecialLinear.sl (Fin 2) K) M] [FiniteDimensional K M]
    {F₀ : SpecialLinear.sl (Fin 2) K →ₗ[K] M}
    (hF₀ : ∀ A B : SpecialLinear.sl (Fin 2) K, ⁅A, F₀ B⁆ = ⁅B, F₀ A⁆)
    (A B : SpecialLinear.sl (Fin 2) K) :
    ⁅B, F₀ A⁆ = 0 := by
  obtain ⟨k, N, n, hint, hn⟩ := TauCeti.Sl2Std.exists_isInternal_lieModuleEquiv K M
  let hQi := hint.submodule_iSupIndep
  let hQt := hint.submodule_iSup_eq_top
  let p (i : Fin k) : M →ₗ[K] ↥(N i).toSubmodule := TauCeti.internalProjection hQi hQt i
  have hp_lie (i : Fin k) (X : SpecialLinear.sl (Fin 2) K) (m : M) :
      p i ⁅X, m⁆ = ⟨⁅X, (p i m : M)⁆, (N i).lie_mem (p i m).property⟩ := by
    conv_lhs => rw [← TauCeti.sum_coe_internalProjection hQi hQt m]
    simp only [lie_sum, map_sum]
    rw [Finset.sum_eq_single i]
    · exact TauCeti.internalProjection_apply_of_mem hQi hQt ((N i).lie_mem (p i m).property)
    · intro j _ hji
      exact TauCeti.internalProjection_apply_eq_zero_of_mem_of_ne hQi hQt hji
        ((N j).lie_mem (p j m).property)
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hp_zero (i : Fin k) : (p i ⁅B, F₀ A⁆ : M) = 0 := by
    let e_i := (hn i).some
    let p_lie (j : Fin k) : M →ₗ[K] N j := p j
    let F_i : SpecialLinear.sl (Fin 2) K →ₗ[K] TauCeti.Sl2Std K (n i) :=
      e_i.toLinearMap ∘ₗ p_lie i ∘ₗ F₀
    have hcomm_proj (X : SpecialLinear.sl (Fin 2) K) (v : M) :
        ⁅X, e_i (p_lie i v)⁆ = e_i (p_lie i ⁅X, v⁆) :=
      (e_i.map_lie X (p_lie i v)).symm.trans (congrArg e_i (hp_lie i X v).symm)
    have hFi_comm (X Y : SpecialLinear.sl (Fin 2) K) : ⁅X, F_i Y⁆ = ⁅Y, F_i X⁆ := by
      change ⁅X, e_i (p_lie i (F₀ Y))⁆ = ⁅Y, e_i (p_lie i (F₀ X))⁆
      rw [hcomm_proj X (F₀ Y), hcomm_proj Y (F₀ X), hF₀]
    have hzero := LieBiderivation.lie_apply_eq_zero_of_lie_apply_comm_sl2Std hFi_comm B A
    have hB : e_i (p_lie i ⁅B, F₀ A⁆) = 0 :=
      (hcomm_proj B (F₀ A)).symm.trans hzero
    exact congrArg Subtype.val (e_i.injective (hB.trans (map_zero e_i).symm))
  rw [← TauCeti.sum_coe_internalProjection hQi hQt ⁅B, F₀ A⁆]
  exact Finset.sum_eq_zero fun i _ ↦ hp_zero i

/-- Let `t : IsSl2Triple h e f` be an $\mathfrak{sl}_2$-triple in a Lie algebra `S` over any field
`K` of characteristic zero, and let `M` be a finite-dimensional `S`-module. If a map `μ : S → M`
satisfies `⁅y, μ x⁆ = ⁅x, μ y⁆` for all `x, y ∈ t.toLieSubalgebra K`, then `⁅y, μ x⁆ = 0` for all
`x, y ∈ t.toLieSubalgebra K`. -/
theorem lie_apply_eq_zero_of_lie_apply_comm {K S M : Type*}
    [Field K] [CharZero K] [LieRing S] [LieAlgebra K S]
    [AddCommGroup M] [Module K M] [LieRingModule S M] [LieModule K S M] [FiniteDimensional K M]
    {h e f : S} (t : IsSl2Triple h e f) {μ : S → M}
    (hμ : ∀ x ∈ t.toLieSubalgebra K, ∀ y ∈ t.toLieSubalgebra K, ⁅y, μ x⁆ = ⁅x, μ y⁆) :
    ∀ x ∈ t.toLieSubalgebra K, ∀ y ∈ t.toLieSubalgebra K, ⁅y, μ x⁆ = 0 := by
  let A := AlgebraicClosure K
  have hker : LinearMap.ker (Algebra.linearMap K A) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (RingHom.injective (algebraMap K A))
  obtain ⟨projK, hprojK⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap K A) hker
  have hproj1 : projK 1 = 1 := by simpa using LinearMap.congr_fun hprojK (1 : K)
  have tmul_inj_S {s : S} (hs : ((1 : A) ⊗ₜ[K] s : A ⊗[K] S) = 0) : s = 0 := by
    have hret :=
      congrArg ((TensorProduct.lid K S).toLinearMap ∘ₗ TensorProduct.map projK LinearMap.id) hs
    simpa [hproj1] using hret
  have tmul_inj_M {m : M} (hm : ((1 : A) ⊗ₜ[K] m : A ⊗[K] M) = 0) : m = 0 := by
    have hret :=
      congrArg ((TensorProduct.lid K M).toLinearMap ∘ₗ TensorProduct.map projK LinearMap.id) hm
    simpa [hproj1] using hret
  let ιS : S →ₗ⁅K⁆ (A ⊗[K] S) :=
    { toLinearMap := TensorProduct.mk K A S 1
      map_lie' := fun {_ _} ↦ by simp }
  have htA : IsSl2Triple (ιS h) (ιS e) (ιS f) := t.map ιS fun h0 ↦ t.h_ne_zero (tmul_inj_S h0)
  let _ : LieRingModule (SpecialLinear.sl (Fin 2) A) (A ⊗[K] M) :=
    LieRingModule.compLieHom (A ⊗[K] M) (htA.isSl2TripleOrZero.toLieHom A)
  let _ : LieModule A (SpecialLinear.sl (Fin 2) A) (A ⊗[K] M) :=
    LieModule.compLieHom (A ⊗[K] M) (htA.isSl2TripleOrZero.toLieHom A)
  let bA := TauCeti.slFinTwoBasis A
  let G : SpecialLinear.sl (Fin 2) A →ₗ[A] (A ⊗[K] M) :=
    bA.constr A ![(1 : A) ⊗ₜ[K] μ e, (1 : A) ⊗ₜ[K] μ f, (1 : A) ⊗ₜ[K] μ h]
  have hmem_efh (i : Fin 3) : ![e, f, h] i ∈ t.toLieSubalgebra K := by
    fin_cases i
    · exact t.e_mem_toLieSubalgebra
    · exact t.f_mem_toLieSubalgebra
    · exact t.h_mem_toLieSubalgebra
  have hcases3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  have hvec1 (k : Fin 3) : ![ιS e, ιS f, ιS h] k = (1 : A) ⊗ₜ[K] (![e, f, h] k) := by
    rcases hcases3 k with rfl | rfl | rfl <;> rfl
  have hvec2 (k : Fin 3) :
      ![(1 : A) ⊗ₜ[K] μ e, (1 : A) ⊗ₜ[K] μ f, (1 : A) ⊗ₜ[K] μ h] k =
        (1 : A) ⊗ₜ[K] μ (![e, f, h] k) := by
    rcases hcases3 k with rfl | rfl | rfl <;> rfl
  have hpair (i j : Fin 3) : ⁅bA j, G (bA i)⁆ = ⁅bA i, G (bA j)⁆ := by
    change ⁅htA.isSl2TripleOrZero.toLieHom A (bA j), G (bA i)⁆ =
      ⁅htA.isSl2TripleOrZero.toLieHom A (bA i), G (bA j)⁆
    rw [htA.isSl2TripleOrZero.toLieHom_slFinTwoBasis A j,
      htA.isSl2TripleOrZero.toLieHom_slFinTwoBasis A i]
    simp only [G, Module.Basis.constr_basis, hvec1, hvec2, LieAlgebra.ExtendScalars.bracket_tmul,
      one_mul]
    exact congrArg (fun m : M ↦ ((1 : A) ⊗ₜ[K] m : A ⊗[K] M))
      (hμ (![e, f, h] i) (hmem_efh i) (![e, f, h] j) (hmem_efh j))
  have hG_comm (X Y : SpecialLinear.sl (Fin 2) A) : ⁅X, G Y⁆ = ⁅Y, G X⁆ := by
    have hstep1 (i : Fin 3) (Z : SpecialLinear.sl (Fin 2) A) :
        ⁅Z, G (bA i)⁆ = ⁅bA i, G Z⁆ := by
      let L₁ : SpecialLinear.sl (Fin 2) A →ₗ[A] (A ⊗[K] M) :=
        { toFun := fun W ↦ ⁅W, G (bA i)⁆
          map_add' := fun u v ↦ add_lie u v _
          map_smul' := fun c u ↦ smul_lie c u _ }
      let L₂ : SpecialLinear.sl (Fin 2) A →ₗ[A] (A ⊗[K] M) :=
        { toFun := fun W ↦ ⁅bA i, G W⁆
          map_add' := fun u v ↦ by rw [map_add, lie_add]
          map_smul' := fun c u ↦ by rw [G.map_smul c u, lie_smul]; rfl }
      have hL : L₁ = L₂ := bA.ext fun j ↦ hpair i j
      exact LinearMap.congr_fun hL Z
    let M₁ : SpecialLinear.sl (Fin 2) A →ₗ[A] (A ⊗[K] M) :=
      { toFun := fun W ↦ ⁅X, G W⁆
        map_add' := fun u v ↦ by rw [map_add, lie_add]
        map_smul' := fun c u ↦ by rw [G.map_smul c u, lie_smul]; rfl }
    let M₂ : SpecialLinear.sl (Fin 2) A →ₗ[A] (A ⊗[K] M) :=
      { toFun := fun W ↦ ⁅W, G X⁆
        map_add' := fun u v ↦ add_lie u v _
        map_smul' := fun c u ↦ smul_lie c u _ }
    have hM : M₁ = M₂ := bA.ext fun i ↦ hstep1 i X
    exact LinearMap.congr_fun hM Y
  have hzero_efh (i j : Fin 3) : ⁅![e, f, h] j, μ (![e, f, h] i)⁆ = 0 := by
    have hz := lie_apply_eq_zero_of_lie_apply_comm_slFinTwo_algClosed hG_comm (bA i) (bA j)
    change ⁅htA.isSl2TripleOrZero.toLieHom A (bA j), G (bA i)⁆ = 0 at hz
    rw [htA.isSl2TripleOrZero.toLieHom_slFinTwoBasis A j] at hz
    simp only [G, Module.Basis.constr_basis, hvec1, hvec2, LieAlgebra.ExtendScalars.bracket_tmul,
      one_mul] at hz
    exact tmul_inj_M hz
  have hzero_right_efh (x : S) (hx : x ∈ t.toLieSubalgebra K) (i : Fin 3) :
      ⁅![e, f, h] i, μ x⁆ = 0 := by
    rw [hμ x hx (![e, f, h] i) (hmem_efh i)]
    obtain ⟨c₁, c₂, c₃, rfl⟩ := IsSl2Triple.mem_toLieSubalgebra_iff.mp hx
    rw [t.lie_e_f, add_lie, add_lie, smul_lie, smul_lie, smul_lie]
    have h0 : ⁅e, μ (![e, f, h] i)⁆ = 0 := hzero_efh i 0
    have h1 : ⁅f, μ (![e, f, h] i)⁆ = 0 := hzero_efh i 1
    have h2 : ⁅h, μ (![e, f, h] i)⁆ = 0 := hzero_efh i 2
    rw [h0, h1, h2, smul_zero, smul_zero, smul_zero, add_zero, add_zero]
  intro x hx y hy
  obtain ⟨c₁, c₂, c₃, rfl⟩ := IsSl2Triple.mem_toLieSubalgebra_iff.mp hy
  rw [t.lie_e_f, add_lie, add_lie, smul_lie, smul_lie, smul_lie]
  have h0 : ⁅e, μ x⁆ = 0 := hzero_right_efh x hx 0
  have h1 : ⁅f, μ x⁆ = 0 := hzero_right_efh x hx 1
  have h2 : ⁅h, μ x⁆ = 0 := hzero_right_efh x hx 2
  rw [h0, h1, h2, smul_zero, smul_zero, smul_zero, add_zero, add_zero]

end CommutingAction

end IsSl2Triple

/-! ### 5. Vanishing of symmetric Lie biderivations and $A_{BD}$-structures on Killing Lie algebras
-/

namespace LieBiderivation

section KillingVanishing

open _root_.LieAlgebra LieModule

/-- Over a field `K` of characteristic zero, if a Killing Lie algebra `S` admits a splitting Cartan
subalgebra `H`, then every symmetric Lie biderivation from `S` into a finite-dimensional `S`-module
`M` vanishes identically. -/
theorem IsSymm.eq_zero_of_isKilling_of_isTriangularizable {K S M : Type*}
    [Field K] [CharZero K] [LieRing S] [LieAlgebra K S] [IsKilling K S]
    (H : LieSubalgebra K S) [H.IsCartanSubalgebra] [IsTriangularizable K H S]
    [AddCommGroup M] [Module K M] [LieRingModule S M] [LieModule K S M] [FiniteDimensional K M]
    {φ : LieBiderivation K S M} (hφ : φ.IsSymm) :
    φ = 0 := by
  have _ : FiniteDimensional K S := TauCeti.finite_of_isKilling (R := K) (L := S)
  have hinner : ∀ x : S, ∃ m : M, ∀ y : S, ⁅y, m⁆ = φ x y := fun x ↦ by
    obtain ⟨m, hm⟩ := LieDerivation.IsKilling.exists_eq_inner (φ.leftDerivation x)
    exact ⟨m, fun y ↦ by simpa using congrArg (· y) hm⟩
  choose μ hμ using hinner
  have hcomm (x y : S) : ⁅y, μ x⁆ = ⁅x, μ y⁆ := by rw [hμ x y, hμ y x, hφ x y]
  obtain ⟨x, hx⟩ := TauCeti.exists_isSl2System K H (L := S)
  have hvanish_triple (α : Weight K H S) (hα : α.IsNonZero)
      (u v : S) (hu : u ∈ (hx.isSl2Triple α hα).toLieSubalgebra K)
      (hv : v ∈ (hx.isSl2Triple α hα).toLieSubalgebra K) :
      φ u v = 0 := by
    rw [← hμ u v]
    exact (hx.isSl2Triple α hα).lie_apply_eq_zero_of_lie_apply_comm
      (fun a _ b _ ↦ hcomm a b) u hu v hv
  have hvanish_cartan_triple (h_elem : H) (α : Weight K H S) (hα : α.IsNonZero)
      (u : S) (hu : u ∈ (hx.isSl2Triple α hα).toLieSubalgebra K) :
      φ (h_elem : S) u = 0 := by
    let tα := hx.isSl2Triple α hα
    let Sα := tα.toLieSubalgebra K
    have _ : IsKilling K Sα := (tα.toLieSubalgebraEquiv K).isKilling
    let zH : H := h_elem - ((2 : K)⁻¹ * α h_elem) • IsKilling.coroot α
    let z : S := zH
    have hα_zH : α zH = 0 := by
      change (Weight.toLinear K H S α) zH = 0
      simp only [zH, map_sub, map_smul, Weight.toLinear_apply, smul_eq_mul,
        IsKilling.root_apply_coroot hα]
      have h2 : (2 : K) ≠ 0 := two_ne_zero
      field_simp [h2]; ring
    have hz_cent : ∀ v ∈ Sα, ⁅z, v⁆ = 0 := by
      intro v hv
      obtain ⟨c₁, c₂, c₃, rfl⟩ := IsSl2Triple.mem_toLieSubalgebra_iff.mp hv
      rw [tα.lie_e_f, lie_add, lie_add, lie_smul, lie_smul, lie_smul]
      have hze : ⁅z, x α⁆ = 0 := by
        rw [← LieSubalgebra.coe_bracket_of_module,
          IsKilling.lie_eq_smul_of_mem_rootSpace (hx.mem_rootSpace α) zH, hα_zH, zero_smul]
      have hzf : ⁅z, x (-α)⁆ = 0 := by
        rw [← LieSubalgebra.coe_bracket_of_module,
          IsKilling.lie_eq_smul_of_mem_rootSpace (hx.mem_rootSpace (-α)) zH, Weight.coe_neg,
          Pi.neg_apply, hα_zH, neg_zero, zero_smul]
      have hzh : ⁅z, (IsKilling.coroot α : S)⁆ = 0 := by
        rw [← H.coe_bracket zH (IsKilling.coroot α),
          trivial_lie_zero ↥H ↥H zH (IsKilling.coroot α), ZeroMemClass.coe_zero]
      simp [hze, hzf, hzh]
    have hμu_inv : μ u ∈ maxTrivSubmodule K Sα M :=
      (mem_maxTrivSubmodule K Sα M (μ u)).mpr fun v ↦ by
        change ⁅(v : S), μ u⁆ = 0
        rw [hμ u (v : S)]
        exact hvanish_triple α hα u (v : S) hu v.property
    have hzμu_inv : ⁅z, μ u⁆ ∈ maxTrivSubmodule K Sα M :=
      (mem_maxTrivSubmodule K Sα M ⁅z, μ u⁆).mpr fun v ↦ by
        change ⁅(v : S), ⁅z, μ u⁆⁆ = 0
        have hvz : ⁅(v : S), z⁆ = 0 := by
          rw [← lie_skew (v : S) z, hz_cent (v : S) v.property, neg_zero]
        have hvμ : ⁅(v : S), μ u⁆ = 0 := (mem_maxTrivSubmodule K Sα M (μ u)).mp hμu_inv v
        rw [leibniz_lie, hvz, zero_lie, hvμ, lie_zero, add_zero]
    have hzμu_comm : ⁅z, μ u⁆ ∈ ⁅(⊤ : LieIdeal K Sα), (⊤ : LieSubmodule K Sα M)⁆ := by
      rw [hcomm u z]
      exact LieSubmodule.lie_mem_lie (x := (⟨u, hu⟩ : Sα)) trivial trivial
    have hzu_zero : φ z u = 0 := by
      rw [hφ z u, ← hμ u z]
      exact (LieSubmodule.mem_bot _).mp
        ((isCompl_lie_top_maxTrivSubmodule K Sα M).disjoint.le_bot ⟨hzμu_comm, hzμu_inv⟩)
    have hdecomp : (h_elem : S) = z + ((2 : K)⁻¹ * α h_elem) • (IsKilling.coroot α : S) := by
      simp [z, zH]
    rw [hdecomp, map_add_left, map_smul_left, hzu_zero,
      hvanish_triple α hα (IsKilling.coroot α : S) u tα.h_mem_toLieSubalgebra hu, smul_zero,
      add_zero]
  have hvanish_cartan_left (h_elem : H) (y : S) : φ (h_elem : S) y = 0 := by
    have hker : (⊤ : Submodule K S) ≤ LinearMap.ker (φ (h_elem : S)) := by
      rw [← hx.span_range_sup_toSubmodule_eq_top, sup_le_iff]
      refine ⟨Submodule.span_le.mpr ?_, ?_⟩
      · rintro _ ⟨α, rfl⟩
        by_cases hα : α.IsNonZero
        · exact LinearMap.mem_ker.mpr (hvanish_cartan_triple h_elem α hα (x α)
            (hx.isSl2Triple α hα).e_mem_toLieSubalgebra)
        · rw [SetLike.mem_coe, LinearMap.mem_ker, hx.eq_zero_of_isZero α (not_not.mp hα), map_zero]
      · rw [← IsKilling.span_coe_coroot_isNonZero_eq H]
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨α, hα, rfl⟩
        exact LinearMap.mem_ker.mpr (hvanish_cartan_triple h_elem α hα (IsKilling.coroot α : S)
          (hx.isSl2Triple α hα).h_mem_toLieSubalgebra)
    exact LinearMap.mem_ker.mp (hker Submodule.mem_top)
  have hvanish_cartan_right (y : S) (h_elem : H) : φ y (h_elem : S) = 0 := by
    rw [hφ y (h_elem : S), hvanish_cartan_left h_elem y]
  have hvanish_roots (α β : Weight K H S) : φ (x α) (x β) = 0 := by
    by_cases hα : α.IsNonZero
    · by_cases hβ : β.IsNonZero
      · by_cases hαβ : α = β
        · subst hαβ
          exact hvanish_triple α hα (x α) (x α)
            (hx.isSl2Triple α hα).e_mem_toLieSubalgebra
            (hx.isSl2Triple α hα).e_mem_toLieSubalgebra
        · have hex_h : ∃ h_elem : H, α h_elem ≠ β h_elem := by
            by_contra! hall; apply hαβ; ext h_elem; exact hall h_elem
          obtain ⟨h_elem, hne⟩ := hex_h
          have heig_right (γ δ : Weight K H S) :
              ⁅(h_elem : S), φ (x γ) (x δ)⁆ = δ h_elem • φ (x γ) (x δ) := by
            have hbr : ⁅(h_elem : S), x δ⁆ = δ h_elem • x δ := by
              rw [← LieSubalgebra.coe_bracket_of_module]
              exact IsKilling.lie_eq_smul_of_mem_rootSpace (hx.mem_rootSpace δ) h_elem
            have hder := φ.apply_lie_right (x γ) (h_elem : S) (x δ)
            rw [hbr, map_smul, hvanish_cartan_right (x γ) h_elem, lie_zero, sub_zero] at hder
            exact hder.symm
          have h1 := heig_right α β
          have h2 := heig_right β α
          rw [hφ (x β) (x α)] at h2
          have hdiff : (α h_elem - β h_elem) • φ (x α) (x β) = 0 := by
            rw [sub_smul, ← h2, ← h1, sub_self]
          exact (smul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)
      · rw [hx.eq_zero_of_isZero β (not_not.mp hβ), map_zero]
    · rw [hx.eq_zero_of_isZero α (not_not.mp hα), map_zero_left]
  have hvanish_root_left (α : Weight K H S) (v : S) : φ (x α) v = 0 := by
    have hker : (⊤ : Submodule K S) ≤ LinearMap.ker (φ (x α)) := by
      rw [← hx.span_range_sup_toSubmodule_eq_top, sup_le_iff]
      refine ⟨Submodule.span_le.mpr ?_,
        fun c hc ↦ LinearMap.mem_ker.mpr (hvanish_cartan_right (x α) ⟨c, hc⟩)⟩
      rintro _ ⟨β, rfl⟩
      exact LinearMap.mem_ker.mpr (hvanish_roots α β)
    exact LinearMap.mem_ker.mp (hker Submodule.mem_top)
  ext u v
  have hker : (⊤ : Submodule K S) ≤ LinearMap.ker ((φ : S →ₗ[K] S →ₗ[K] M).flip v) := by
    rw [← hx.span_range_sup_toSubmodule_eq_top, sup_le_iff]
    refine ⟨Submodule.span_le.mpr ?_,
      fun c hc ↦ LinearMap.mem_ker.mpr (hvanish_cartan_left ⟨c, hc⟩ v)⟩
    rintro _ ⟨α, rfl⟩
    exact LinearMap.mem_ker.mpr (hvanish_root_left α v)
  exact LinearMap.mem_ker.mp (hker Submodule.mem_top)

/-- Over any field `K` of characteristic zero, every symmetric Lie biderivation from a Killing Lie
algebra `S` with values in a finite-dimensional `S`-module `M` vanishes identically. -/
theorem IsSymm.eq_zero_of_isKilling {K S M : Type*}
    [Field K] [CharZero K] [LieRing S] [LieAlgebra K S] [IsKilling K S]
    [AddCommGroup M] [Module K M] [LieRingModule S M] [LieModule K S M] [FiniteDimensional K M]
    {φ : LieBiderivation K S M} (hφ : φ.IsSymm) :
    φ = 0 := by
  by_contra hne
  let A := AlgebraicClosure K
  have _ : IsKilling A (A ⊗[K] S) := (TauCeti.isKilling_baseChange_iff K A S).mpr inferInstance
  have _ : FiniteDimensional A (A ⊗[K] S) := TauCeti.finite_of_isKilling (R := A) (L := A ⊗[K] S)
  obtain ⟨x₀, _⟩ := LieAlgebra.exists_isCartanSubalgebra_engel A (A ⊗[K] S)
  have h0 : φ.baseChange A = 0 :=
    (hφ.baseChange (A := A)).eq_zero_of_isKilling_of_isTriangularizable
      (LieSubalgebra.engel A x₀)
  exact baseChange_ne_zero A hne h0

/-- For any Killing Lie algebra `S` and finite-dimensional `S`-module `M` over a field `K` of
characteristic zero, the submodule `symmSubmodule K S M` of symmetric Lie biderivations is `⊥`. -/
@[simp]
theorem symmSubmodule_eq_bot_of_isKilling (K S M : Type*)
    [Field K] [CharZero K] [LieRing S] [LieAlgebra K S] [IsKilling K S]
    [AddCommGroup M] [Module K M] [LieRingModule S M] [LieModule K S M] [FiniteDimensional K M] :
    symmSubmodule K S M = ⊥ :=
  eq_bot_iff.mpr fun _ hφ ↦ hφ.eq_zero_of_isKilling

/-- Every $A_{BD}$-structure on a Killing Lie algebra `S` over a field `K` of characteristic zero
is zero. -/
theorem IsABDStructure.eq_zero_of_isKilling {K S : Type*}
    [Field K] [CharZero K] [LieRing S] [LieAlgebra K S] [IsKilling K S]
    {φ : S →ₗ[K] S →ₗ[K] S} (hφ : IsABDStructure φ) :
    φ = 0 := by
  have _ : FiniteDimensional K S := TauCeti.finite_of_isKilling (R := K) (L := S)
  have h0 : hφ.toLieBiderivation = 0 := hφ.isSymm_toLieBiderivation.eq_zero_of_isKilling
  simpa using congrArg toLinearMap h0

/-- Every commutative post-Lie algebra structure (CPA-structure) on a Killing Lie algebra `S` over a
field `K` of characteristic zero is zero. -/
theorem IsCPAStructure.eq_zero_of_isKilling {K S : Type*}
    [Field K] [CharZero K] [LieRing S] [LieAlgebra K S] [IsKilling K S]
    {φ : S →ₗ[K] S →ₗ[K] S} (hφ : IsCPAStructure φ) :
    φ = 0 :=
  hφ.isABDStructure.eq_zero_of_isKilling

end KillingVanishing

/-! ### 6. Radical containment of symmetric Lie biderivations and $A_{BD}$-multiplications -/

section RadicalContainment

open _root_.LieAlgebra

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]

/-- For any adjoint-valued Lie biderivation `φ : LieBiderivation K L L` on a finite-dimensional Lie
algebra `L` in characteristic zero, if `y ∈ LieAlgebra.radical K L` then
`φ x y ∈ TauCeti.LieAlgebra.nilradical K L`. -/
theorem apply_mem_nilradical_of_mem_radical_right (φ : LieBiderivation K L L) (x : L) {y : L}
    (hy : y ∈ radical K L) :
    φ x y ∈ TauCeti.LieAlgebra.nilradical K L :=
  (φ.leftDerivation x).apply_mem_nilradical_of_mem_radical hy

/-- For any adjoint-valued Lie biderivation `φ : LieBiderivation K L L` on a finite-dimensional Lie
algebra `L` in characteristic zero, if `x ∈ LieAlgebra.radical K L` then
`φ x y ∈ TauCeti.LieAlgebra.nilradical K L`. -/
theorem apply_mem_nilradical_of_mem_radical_left (φ : LieBiderivation K L L) {x : L}
    (hx : x ∈ radical K L) (y : L) :
    φ x y ∈ TauCeti.LieAlgebra.nilradical K L :=
  (φ.rightDerivation y).apply_mem_nilradical_of_mem_radical hx

/-- Every symmetric adjoint-valued Lie biderivation `φ : LieBiderivation K L L` on a
finite-dimensional Lie algebra `L` over a field `K` of characteristic zero takes values in the
solvable radical `LieAlgebra.radical K L`. -/
theorem IsSymm.apply_mem_radical {φ : LieBiderivation K L L} (hφ : φ.IsSymm) (x y : L) :
    φ x y ∈ radical K L := by
  let R := radical K L
  let π := R.mkQ
  have hright (a : L) : R.toSubmodule ≤ LinearMap.ker (π.toLinearMap ∘ₗ φ a) := by
    intro r hr
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LieHom.coe_toLinearMap, ← LieHom.mem_ker,
      LieIdeal.mkQ_ker]
    exact TauCeti.LieAlgebra.nilradical_le_radical K L
      (φ.apply_mem_nilradical_of_mem_radical_right a hr)
  let Φ₁ : L →ₗ[K] (L ⧸ R) →ₗ[K] (L ⧸ R) :=
    { toFun := fun a ↦ R.toSubmodule.liftQ (π.toLinearMap ∘ₗ φ a) (hright a)
      map_add' := fun a b ↦ by
        refine Submodule.quot_hom_ext R.toSubmodule _ _ fun c ↦ ?_
        simp [π, LieIdeal.coe_mkQ]
      map_smul' := fun r a ↦ by
        refine Submodule.quot_hom_ext R.toSubmodule _ _ fun c ↦ ?_
        simp [π, LieIdeal.coe_mkQ] }
  have hΦ₁_apply (a b : L) : Φ₁ a (π b) = π (φ a b) := rfl
  have hleft : R.toSubmodule ≤ LinearMap.ker Φ₁ := by
    intro r hr
    rw [LinearMap.mem_ker]
    refine Submodule.quot_hom_ext R.toSubmodule _ _ fun b ↦ ?_
    change Φ₁ r (π b) = 0
    rw [hΦ₁_apply, ← LieHom.mem_ker, LieIdeal.mkQ_ker]
    exact TauCeti.LieAlgebra.nilradical_le_radical K L
      (φ.apply_mem_nilradical_of_mem_radical_left hr b)
  let φbar : (L ⧸ R) →ₗ[K] (L ⧸ R) →ₗ[K] (L ⧸ R) := R.toSubmodule.liftQ Φ₁ hleft
  have hφbar_apply (a b : L) : φbar (π a) (π b) = π (φ a b) := rfl
  have hbar_abd : IsABDStructure φbar := by
    refine ⟨fun u v ↦ ?_, fun u v w ↦ ?_⟩
    · obtain ⟨a, rfl⟩ := R.surjective_mkQ u
      obtain ⟨b, rfl⟩ := R.surjective_mkQ v
      change φbar (π a) (π b) = φbar (π b) (π a)
      rw [hφbar_apply, hφbar_apply, hφ a b]
    · obtain ⟨a, rfl⟩ := R.surjective_mkQ u
      obtain ⟨b, rfl⟩ := R.surjective_mkQ v
      obtain ⟨c, rfl⟩ := R.surjective_mkQ w
      change φbar (π a) ⁅π b, π c⁆ = ⁅φbar (π a) (π b), π c⁆ + ⁅π b, φbar (π a) (π c)⁆
      rw [← π.map_lie, hφbar_apply, φ.apply_lie_right_eq_add, map_add, π.map_lie, π.map_lie,
        hφbar_apply, hφbar_apply]
  have hbar_zero : φbar = 0 := hbar_abd.eq_zero_of_isKilling
  have hker : φ x y ∈ (radical K L).mkQ.ker := by
    rw [LieHom.mem_ker]
    change π (φ x y) = 0
    rw [← hφbar_apply, hbar_zero]
    rfl
  rwa [LieIdeal.mkQ_ker] at hker

/-- Every $A_{BD}$-structure `φ` on a finite-dimensional Lie algebra `L` over a field `K` of
characteristic zero maps `L × L` into the solvable radical `LieAlgebra.radical K L`. -/
theorem IsABDStructure.apply_mem_radical {φ : L →ₗ[K] L →ₗ[K] L} (hφ : IsABDStructure φ)
    (x y : L) :
    φ x y ∈ radical K L :=
  hφ.isSymm_toLieBiderivation.apply_mem_radical x y

/-- Left partial Lie derivation `L → LieAlgebra.radical K L` attached to a symmetric adjoint-valued
Lie biderivation `φ` and an element `x : L` on a finite-dimensional Lie algebra in characteristic
zero. -/
def IsSymm.leftDerivationRadical {φ : LieBiderivation K L L} (hφ : φ.IsSymm) (x : L) :
    LieDerivation K L (radical K L) where
  toLinearMap := (φ x).codRestrict (radical K L).toSubmodule (hφ.apply_mem_radical x)
  leibniz' y z := Subtype.ext (φ.apply_lie_right x y z)

theorem IsSymm.leftDerivationRadical_def {φ : LieBiderivation K L L} (hφ : φ.IsSymm) (x : L) :
    (hφ.leftDerivationRadical x : L →ₗ[K] radical K L) =
      (φ x).codRestrict (radical K L).toSubmodule (hφ.apply_mem_radical x) := rfl

@[simp, grind =]
theorem IsSymm.coe_leftDerivationRadical_apply {φ : LieBiderivation K L L} (hφ : φ.IsSymm)
    (x y : L) :
    (hφ.leftDerivationRadical x y : L) = φ x y := rfl

/-- Left partial Lie derivation `L → LieAlgebra.radical K L` attached to an $A_{BD}$-structure `φ`
and an element `x : L` on a finite-dimensional Lie algebra in characteristic zero, sending `y` to
`⟨φ x y, hφ.apply_mem_radical x y⟩`. -/
def IsABDStructure.leftDerivationRadical {φ : L →ₗ[K] L →ₗ[K] L} (hφ : IsABDStructure φ) (x : L) :
    LieDerivation K L (radical K L) :=
  hφ.isSymm_toLieBiderivation.leftDerivationRadical x

theorem IsABDStructure.leftDerivationRadical_def {φ : L →ₗ[K] L →ₗ[K] L}
    (hφ : IsABDStructure φ) (x : L) :
    hφ.leftDerivationRadical x = hφ.isSymm_toLieBiderivation.leftDerivationRadical x := rfl

@[simp, grind =]
theorem IsABDStructure.coe_leftDerivationRadical_apply {φ : L →ₗ[K] L →ₗ[K] L}
    (hφ : IsABDStructure φ) (x y : L) :
    (hφ.leftDerivationRadical x y : L) = φ x y := rfl

end RadicalContainment

end LieBiderivation
