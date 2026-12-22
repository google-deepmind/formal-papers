module

public import Mathlib.Algebra.Lie.Sl2
public import TauCeti.Algebra.Lie.AdjointAction.Basic
public import TauCeti.Algebra.Lie.AdjointAction.InnerAutomorphismGroup
public import TauCeti.Algebra.Lie.GeneralLinear.Radical
public import TauCeti.Algebra.Lie.Reductive.Basic
public import TauCeti.RepresentationTheory.Lie.AdNilpotent
public import TauCeti.RingTheory.Nilpotent.Exp.Basic

import Mathlib.Algebra.Lie.LieTheorem
import TauCeti.Algebra.Lie.Killing.JordanDecomposition.Centralizer
import TauCeti.Algebra.Lie.Killing.Perfect
import TauCeti.Algebra.Lie.Sl2.Basic
import TauCeti.Algebra.Lie.Sl2.JacobsonMorozov
import TauCeti.Algebra.Lie.Whitehead
import TauCeti.LinearAlgebra.Trace.Exact

/-!
# Reductive Lie Algebras, Ideal-Invariant Splittings, Centralizers, and Coupled Inner Automorphisms

Reusable characteristic-zero Lie algebra structure theory on `Mathlib` and `TauCeti`: Killing
quotients, canonical reductive product projections, ideal-invariant module and derivation
splittings, reductivity of ad-semisimple centralizers with commuting Jacobson–Morozov triples,
coupled inner automorphism groups on Lie modules, and concrete non-vacuity witnesses.

## References

* Yang Chen, Yongqi Luo, Junzi Xu, *Module-Valued 2-Local Derivations on Reductive Lie
  Algebras*, arXiv:2608.20681 (2026) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Killing quotients -/

section KillingQuotient

open LieModule

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.IsKilling K L]

/-- The Killing orthogonal complement `I.killingCompl` of any ideal `I` of a finite-dimensional
Killing Lie algebra over a field is itself Killing. -/
theorem LieIdeal.isKilling_killingCompl (I : LieIdeal K L) :
    LieAlgebra.IsKilling K (I.killingCompl) := by
  refine (TauCeti.isKilling_iff_killingForm_nondegenerate K I.killingCompl).mpr ?_
  have hc := LieSubmodule.isCompl_toSubmodule.mpr (LieIdeal.isCompl_killingCompl I)
  have hker : LinearMap.ker ((killingForm K L).restrict I.killingCompl.toSubmodule) = ⊥ := by
    rw [LinearMap.BilinForm.ker_restrict_eq_of_codisjoint hc.symm.codisjoint
      (fun x hx y hy ↦ by rw [traceForm_comm]; exact (I.mem_killingCompl K L).mp hx y hy),
      LieAlgebra.IsKilling.ker_killingForm_eq_bot, Submodule.comap_bot, Submodule.ker_subtype]
  refine (traceForm_isSymm K I.killingCompl I.killingCompl).isRefl
    |>.nondegenerate_iff_separatingLeft.mpr (LinearMap.separatingLeft_iff_ker_eq_bot.mpr <|
      eq_bot_iff.mpr fun a ha ↦ ?_)
  have ha' : (⟨(a : L), a.property⟩ : I.killingCompl.toSubmodule) ∈
      LinearMap.ker ((killingForm K L).restrict I.killingCompl.toSubmodule) :=
    LinearMap.mem_ker.mpr <| LinearMap.ext fun b ↦ by
      have hb : (killingForm K I.killingCompl) a ⟨b.val, b.property⟩ = 0 := by
        simpa [killingForm] using LinearMap.congr_fun ha ⟨b.val, b.property⟩
      rwa [LieIdeal.killingForm_eq] at hb
  rw [hker, Submodule.mem_bot] at ha'
  exact (Submodule.mem_bot K).mpr (Subtype.ext (congrArg Subtype.val ha'))

/-- The canonical isomorphism `L ⧸ I ≃ₗ⁅K⁆ I.killingCompl` for an ideal `I` of a Killing
Lie algebra. -/
noncomputable def LieIdeal.quotientEquivKillingCompl (I : LieIdeal K L) :
    (L ⧸ I) ≃ₗ⁅K⁆ I.killingCompl :=
  I.quotientEquivOfIsCompl I.killingCompl.toLieSubalgebra <| by
    rw [I.killingCompl.toLieSubalgebra_toSubmodule, LieSubmodule.isCompl_toSubmodule]
    exact I.isCompl_killingCompl

/-- Definitional characterization of `LieIdeal.quotientEquivKillingCompl`. -/
theorem LieIdeal.quotientEquivKillingCompl_def (I : LieIdeal K L) :
    I.quotientEquivKillingCompl = I.quotientEquivOfIsCompl I.killingCompl.toLieSubalgebra
      (by rw [I.killingCompl.toLieSubalgebra_toSubmodule, LieSubmodule.isCompl_toSubmodule]
          exact I.isCompl_killingCompl) := (rfl)

@[simp, grind =] theorem LieIdeal.quotientEquivKillingCompl_symm_apply
    (I : LieIdeal K L) (a : I.killingCompl) :
    I.quotientEquivKillingCompl.symm a = LieSubmodule.Quotient.mk (a : L) :=
  I.quotientEquivOfIsCompl_symm_apply I.killingCompl.toLieSubalgebra _ a

@[simp, grind =] theorem LieIdeal.quotientEquivKillingCompl_apply_mk
    (I : LieIdeal K L) (a : I.killingCompl) :
    I.quotientEquivKillingCompl (LieSubmodule.Quotient.mk (a : L)) = a :=
  I.quotientEquivOfIsCompl_apply_mk_coe I.killingCompl.toLieSubalgebra _ a

/-- Every quotient `L ⧸ I` of a finite-dimensional Killing Lie algebra over a field is Killing. -/
theorem LieAlgebra.isKilling_quotient_of_isKilling (I : LieIdeal K L) :
    LieAlgebra.IsKilling K (L ⧸ I) :=
  have := I.isKilling_killingCompl; I.quotientEquivKillingCompl.symm.isKilling

/-- Every quotient `L ⧸ I` of a finite-dimensional Killing Lie algebra is semisimple. -/
theorem LieAlgebra.isSemisimple_quotient_of_isKilling (I : LieIdeal K L) :
    LieAlgebra.IsSemisimple K (L ⧸ I) :=
  have := LieAlgebra.isKilling_quotient_of_isKilling I; inferInstance

end KillingQuotient

/-! ### 2. Reductive canonical projections and product equivalence -/

namespace LieAlgebra

section ReductiveProd

open LieModule

variable (K L : Type*) [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [HasCentralRadical K L]

private noncomputable def reductiveAddHom : derivedSeries K L 1 × center K L →ₗ⁅K⁆ L where
  toFun p := (p.1 : L) + (p.2 : L)
  map_add' _ _ := by simp [add_add_add_comm]
  map_smul' _ _ := by simp [smul_add]
  map_lie' {p q} := by
    have hq2 (w : L) : ⁅w, (q.2 : L)⁆ = 0 := (mem_maxTrivSubmodule K L L q.2).mp q.2.property w
    have hp2 (w : L) : ⁅(p.2 : L), w⁆ = 0 := by
      rw [← lie_skew, (mem_maxTrivSubmodule K L L p.2).mp p.2.property w, neg_zero]
    simp [add_lie, lie_add, hq2, hp2]

private theorem bijective_reductiveAddHom : Function.Bijective (reductiveAddHom K L) := by
  let e := Submodule.prodEquivOfIsCompl (derivedSeries K L 1).toSubmodule (center K L).toSubmodule
    (LieSubmodule.isCompl_toSubmodule.mpr (TauCeti.isCompl_center_derivedSeries K L)).symm
  refine ⟨fun p q hpq ↦ ?_, fun x ↦ ?_⟩
  · have h := e.injective (a₁ := (⟨p.1.val, p.1.property⟩, ⟨p.2.val, p.2.property⟩))
      (a₂ := (⟨q.1.val, q.1.property⟩, ⟨q.2.val, q.2.property⟩)) hpq
    exact Prod.ext (Subtype.ext (congrArg (fun r ↦ (r.1 : L)) h))
      (Subtype.ext (congrArg (fun r ↦ (r.2 : L)) h))
  · obtain ⟨⟨d, z⟩, h⟩ := e.surjective x; exact ⟨(⟨d.val, d.property⟩, ⟨z.val, z.property⟩), h⟩

/-- Canonical isomorphism `L ≃ₗ⁅K⁆ derivedSeries K L 1 × center K L` of a reductive
Lie algebra in characteristic zero. -/
noncomputable def reductiveProdEquiv : L ≃ₗ⁅K⁆ derivedSeries K L 1 × center K L :=
  (LieEquiv.ofBijective (reductiveAddHom K L) (bijective_reductiveAddHom K L)).symm

@[simp, grind =] theorem reductiveProdEquiv_symm_apply (p : derivedSeries K L 1 × center K L) :
    (reductiveProdEquiv K L).symm p = (p.1 : L) + (p.2 : L) := (rfl)

/-- The canonical Lie algebra projection `L →ₗ⁅K⁆ derivedSeries K L 1`. -/
noncomputable def reductiveProjDerived : L →ₗ⁅K⁆ derivedSeries K L 1 :=
  (LieHom.fst K (derivedSeries K L 1) (center K L)).comp (reductiveProdEquiv K L).toLieHom

/-- The canonical Lie algebra projection `L →ₗ⁅K⁆ center K L`. -/
noncomputable def reductiveProjCenter : L →ₗ⁅K⁆ center K L :=
  (LieHom.snd K (derivedSeries K L 1) (center K L)).comp (reductiveProdEquiv K L).toLieHom

/-- Definitional formula for `LieAlgebra.reductiveProjDerived`. -/
theorem reductiveProjDerived_def : reductiveProjDerived K L =
    (LieHom.fst K (derivedSeries K L 1) (center K L)).comp (reductiveProdEquiv K L).toLieHom :=
  (rfl)

/-- Definitional formula for `LieAlgebra.reductiveProjCenter`. -/
theorem reductiveProjCenter_def : reductiveProjCenter K L =
    (LieHom.snd K (derivedSeries K L 1) (center K L)).comp (reductiveProdEquiv K L).toLieHom :=
  (rfl)

@[simp, grind =] theorem reductiveProdEquiv_apply (x : L) :
    reductiveProdEquiv K L x = (reductiveProjDerived K L x, reductiveProjCenter K L x) := (rfl)

/-- Every element of a reductive Lie algebra equals the sum of its derived and central parts. -/
@[simp, grind =] theorem add_reductiveProjDerived_reductiveProjCenter (x : L) :
    (reductiveProjDerived K L x : L) + (reductiveProjCenter K L x : L) = x := by
  simpa [reductiveProdEquiv_symm_apply, reductiveProdEquiv_apply] using
    (reductiveProdEquiv K L).symm_apply_apply x

variable {K L}

theorem reductiveProdEquiv_add (d : derivedSeries K L 1) (z : center K L) :
    reductiveProdEquiv K L ((d : L) + (z : L)) = (d, z) := by
  simpa [reductiveProdEquiv_symm_apply] using (reductiveProdEquiv K L).apply_symm_apply (d, z)

theorem reductiveProjDerived_of_mem_derivedSeries
    {d : L} (hd : d ∈ derivedSeries K L 1) : reductiveProjDerived K L d = ⟨d, hd⟩ := by
  simpa using congrArg Prod.fst (reductiveProdEquiv_add (K := K) ⟨d, hd⟩ (0 : center K L))

theorem reductiveProjCenter_of_mem_derivedSeries
    {d : L} (hd : d ∈ derivedSeries K L 1) : reductiveProjCenter K L d = 0 := by
  simpa using congrArg Prod.snd (reductiveProdEquiv_add (K := K) ⟨d, hd⟩ (0 : center K L))

@[simp, grind =] theorem reductiveProjCenter_of_mem_center {z : L} (hz : z ∈ center K L) :
    reductiveProjCenter K L z = ⟨z, hz⟩ := by
  simpa using congrArg Prod.snd
    (reductiveProdEquiv_add (K := K) (0 : derivedSeries K L 1) ⟨z, hz⟩)

@[simp, grind =] theorem reductiveProjDerived_of_mem_center {z : L} (hz : z ∈ center K L) :
    reductiveProjDerived K L z = 0 := by
  simpa using congrArg Prod.fst
    (reductiveProdEquiv_add (K := K) (0 : derivedSeries K L 1) ⟨z, hz⟩)

variable (K L)

/-- The canonical central projection `LieAlgebra.reductiveProjCenter K L` is surjective. -/
theorem reductiveProjCenter_surjective : Function.Surjective (reductiveProjCenter K L) :=
  fun z ↦ ⟨(z : L), reductiveProjCenter_of_mem_center z.property⟩

/-- The canonical derived projection `LieAlgebra.reductiveProjDerived K L` is surjective. -/
theorem reductiveProjDerived_surjective : Function.Surjective (reductiveProjDerived K L) :=
  fun d ↦ ⟨(d : L), reductiveProjDerived_of_mem_derivedSeries d.property⟩

end ReductiveProd
end LieAlgebra

/-! ### 3. Ideal-invariant submodules, reductive module splitting, and derivation splitting -/

section IdealInvariant

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- The `L`-submodule `M^I = {m ∈ M | ∀ x ∈ I, ⁅x, m⁆ = 0}` annihilated by `I`. -/
def LieModule.idealInvariantSubmodule (I : LieIdeal R L) : LieSubmodule R L M where
  carrier := {m : M | ∀ x ∈ I, ⁅x, m⁆ = 0}
  zero_mem' x _ := lie_zero x
  add_mem' hm₁ hm₂ x hx := by rw [lie_add, hm₁ x hx, hm₂ x hx, add_zero]
  smul_mem' _ {_} hm x hx := by rw [lie_smul, hm x hx, smul_zero]
  lie_mem {y _} hm x hx := by
    rw [leibniz_lie, hm x hx, lie_zero, add_zero, hm ⁅x, y⁆]
    rw [← lie_skew]; exact I.neg_mem (I.lie_mem hx)

@[simp, grind =]
theorem LieModule.mem_idealInvariantSubmodule_iff (I : LieIdeal R L) {m : M} :
    m ∈ LieModule.idealInvariantSubmodule (R := R) (M := M) I ↔ ∀ x ∈ I, ⁅x, m⁆ = 0 :=
  Iff.rfl

/-- An `L`-submodule of a module with trivial `I`-invariants also has trivial `I`-invariants. -/
theorem LieModule.idealInvariantSubmodule_submodule_eq_bot {I : LieIdeal R L}
    (hM : LieModule.idealInvariantSubmodule (R := R) (M := M) I = ⊥) (N : LieSubmodule R L M) :
    LieModule.idealInvariantSubmodule (R := R) (M := N) I = ⊥ :=
  eq_bot_iff.mpr fun n hn ↦ (LieSubmodule.mem_bot n).mpr <| Subtype.ext <| by
    have hmem : (n : M) ∈ LieModule.idealInvariantSubmodule (R := R) (M := M) I := fun x hx ↦
      congrArg Subtype.val ((LieModule.mem_idealInvariantSubmodule_iff I).mp hn x hx)
    rwa [hM, LieSubmodule.mem_bot] at hmem

end IdealInvariant

section ReductiveModuleSplitting

open LieAlgebra LieModule

variable {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [HasCentralRadical K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] [FiniteDimensional K M]

/-- For a finite-dimensional module `M` over a finite-dimensional reductive Lie algebra `L` in
characteristic zero, `M = ⁅⁅L, L⁆, M⁆ ⊕ M^⁅L, L⁆`. -/
theorem LieModule.isCompl_derivedOper_idealInvariant :
    IsCompl ⁅derivedSeries K L 1, (⊤ : LieSubmodule K L M)⁆
      (idealInvariantSubmodule (R := K) (M := M) (derivedSeries K L 1)) := by
  set S : LieIdeal K L := derivedSeries K L 1
  set N : LieSubmodule K L M := ⁅S, (⊤ : LieSubmodule K L M)⁆
  set I : LieSubmodule K L M := idealInvariantSubmodule (R := K) (M := M) S
  let N_S : LieSubmodule K S M := N.restr S.toLieSubalgebra
  refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun m ⟨hmN, hmI⟩ ↦ ?_), ?_⟩
  · let I_S : LieSubmodule K S M := I.restr S.toLieSubalgebra
    obtain ⟨P, hP⟩ := TauCeti.exists_isCompl_of_isKilling (I_S ⊓ N_S)
    have hNS : N_S = ⁅(⊤ : LieIdeal K S), (⊤ : LieSubmodule K S M)⁆ :=
      LieSubmodule.toSubmodule_injective <| by
        change N.toSubmodule = (⁅(⊤ : LieIdeal K S), (⊤ : LieSubmodule K S M)⁆).toSubmodule
        rw [LieSubmodule.lieIdeal_oper_eq_linear_span', LieSubmodule.lieIdeal_oper_eq_linear_span']
        exact le_antisymm
          (Submodule.span_le.mpr fun _ ⟨x, hx, v, _, h⟩ ↦
            Submodule.subset_span ⟨⟨x, hx⟩, trivial, v, trivial, h⟩)
          (Submodule.span_le.mpr fun _ ⟨x, _, v, _, h⟩ ↦
            Submodule.subset_span ⟨x.val, x.property, v, trivial, h⟩)
    have hle : N_S ≤ P := by
      rw [hNS, LieSubmodule.lie_le_iff]; intro x _ v _
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (by
        rw [(LieSubmodule.isCompl_toSubmodule.mpr hP).codisjoint.eq_top]; exact Submodule.mem_top
        : v ∈ (I_S ⊓ N_S).toSubmodule ⊔ P.toSubmodule)
      have hax : ⁅x, a⁆ = 0 := (mem_idealInvariantSubmodule_iff S).mp ha.1 x.val x.property
      rw [lie_add, hax, zero_add]; exact P.lie_mem hb
    exact hP.disjoint.le_bot ⟨⟨hmI, hmN⟩, hle hmN⟩
  · obtain ⟨Q, hQ⟩ := TauCeti.exists_isCompl_of_isKilling N_S
    have hQI : Q.toSubmodule ≤ I.toSubmodule := fun q hq x hx ↦
      (LieSubmodule.mem_bot _).mp (hQ.disjoint.le_bot
        ⟨LieSubmodule.lie_mem_lie hx trivial, Q.lie_mem (x := (⟨x, hx⟩ : S)) hq⟩)
    rw [← LieSubmodule.isCompl_toSubmodule] at hQ
    rw [codisjoint_iff, ← LieSubmodule.toSubmodule_eq_top, LieSubmodule.sup_toSubmodule,
      eq_top_iff, ← hQ.codisjoint.eq_top]
    exact sup_le_sup_left hQI _

/-- The `⁅L, L⁆`-invariants of `⁅⁅L, L⁆, M⁆` vanish for a finite-dimensional module. -/
theorem LieModule.idealInvariantSubmodule_derivedOper_eq_bot :
    idealInvariantSubmodule (R := K)
      (M := ↥(⁅derivedSeries K L 1, (⊤ : LieSubmodule K L M)⁆))
      (derivedSeries K L 1) = ⊥ :=
  eq_bot_iff.mpr fun u hu ↦ (LieSubmodule.mem_bot u).mpr (Subtype.ext ((LieSubmodule.mem_bot _).mp
    ((isCompl_derivedOper_idealInvariant (K := K) (L := L) (M := M)).disjoint.le_bot ⟨u.property,
      fun x hx ↦ congrArg Subtype.val ((mem_idealInvariantSubmodule_iff _).mp hu x hx)⟩)))

/-- If `M^⁅L, L⁆ = ⊥` for a finite-dimensional module `M` over a reductive Lie algebra `L` in
characteristic zero, then every Lie derivation `L → M` is uniquely inner. -/
theorem LieDerivation.existsUnique_inner_of_idealInvariant_eq_bot
    (hW : idealInvariantSubmodule (R := K) (M := M) (derivedSeries K L 1) = ⊥)
    (D : LieDerivation K L M) : ∃! u : M, LieDerivation.inner K L M u = D := by
  set S : LieIdeal K L := derivedSeries K L 1
  obtain ⟨u, hu⟩ := LieDerivation.IsKilling.exists_eq_inner
    (⟨D.toLinearMap.comp S.incl.toLinearMap, fun x y ↦ D.apply_lie_eq_sub x y⟩ :
      LieDerivation K S M)
  have hu_S (x : L) (hx : x ∈ S) : D x = ⁅x, u⁆ :=
    congrArg (fun f : LieDerivation K S M ↦ f ⟨x, hx⟩) hu.symm
  have hu_Z (z : L) (hz : z ∈ center K L) : D z = ⁅z, u⁆ := by
    have hmem : D z - ⁅z, u⁆ ∈ idealInvariantSubmodule (R := K) (M := M) S := fun x hx ↦ by
      have hxz : ⁅x, z⁆ = 0 := (mem_maxTrivSubmodule K L L z).mp hz x
      have hleib := D.apply_lie_eq_sub x z; rw [hxz, map_zero, hu_S x hx] at hleib
      have hjac := leibniz_lie x z u; rw [hxz, zero_lie, zero_add] at hjac
      rw [lie_sub, hjac]; exact hleib.symm
    rw [hW, LieSubmodule.mem_bot] at hmem; exact sub_eq_zero.mp hmem
  refine ⟨u, LieDerivation.ext fun x ↦ ?_, fun v hv ↦ ?_⟩
  · conv_rhs => rw [← add_reductiveProjDerived_reductiveProjCenter K L x]
    rw [map_add, hu_S _ (reductiveProjDerived K L x).property,
      hu_Z _ (reductiveProjCenter K L x).property,
      LieDerivation.inner_apply_apply, ← add_lie, add_reductiveProjDerived_reductiveProjCenter]
  · have hdiff : v - u ∈ idealInvariantSubmodule (R := K) (M := M) S := fun x hx ↦ by
      have hvx : ⁅x, v⁆ = D x := congrArg (fun f : LieDerivation K L M ↦ f x) hv
      rw [lie_sub, hvx, hu_S x hx, sub_self]
    rw [hW, LieSubmodule.mem_bot] at hdiff; exact sub_eq_zero.mp hdiff
end ReductiveModuleSplitting

section ReductiveDerivationSplitting
open LieAlgebra LieModule
variable {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [HasCentralRadical K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]

/-- Every Lie derivation `L → M^⁅L, L⁆` from a reductive Lie algebra in characteristic zero
vanishes on `⁅L, L⁆`. -/
theorem LieDerivation.apply_eq_zero_of_mem_derivedSeries_of_idealInvariant
    (D : LieDerivation K L (idealInvariantSubmodule (R := K) (M := M) (derivedSeries K L 1)))
    {x : L} (hx : x ∈ derivedSeries K L 1) : D x = 0 := by
  have hx' : x ∈ Submodule.span K {b : L | ∃ y ∈ derivedSeries K L 1,
      ∃ z ∈ derivedSeries K L 1, ⁅y, z⁆ = b} := by
    rw [← LieSubmodule.lieIdeal_oper_eq_linear_span',
      TauCeti.lie_derivedSeries_derivedSeries_eq_self]; exact hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem _ hb =>
    obtain ⟨y, hy, z, hz, rfl⟩ := hb
    have h1 : ⁅y, D z⁆ = 0 := Subtype.ext ((D z).property y hy)
    have h2 : ⁅z, D y⁆ = 0 := Subtype.ext ((D y).property z hz)
    rw [D.apply_lie_eq_sub y z, h1, h2, sub_self]
  | zero => exact map_zero D
  | add _ _ _ _ hu hv => rw [map_add, hu, hv, add_zero]
  | smul _ _ _ hu => rw [map_smul, hu, smul_zero]

variable (K L M) in
/-- Every Lie derivation `L → M^⁅L, L⁆` factors uniquely through `reductiveProjCenter`, giving
`LieDerivation K L (M^⁅L, L⁆) ≃ₗ[K] LieDerivation K (center K L) (M^⁅L, L⁆)`. -/
noncomputable def LieDerivation.idealInvariantEquivCenter :
    LieDerivation K L (idealInvariantSubmodule (R := K) (M := M) (derivedSeries K L 1)) ≃ₗ[K]
      LieDerivation K (center K L)
        (idealInvariantSubmodule (R := K) (M := M) (derivedSeries K L 1)) where
  toFun D := ⟨D.toLinearMap.comp (center K L).incl.toLinearMap,
    fun z₁ z₂ ↦ D.apply_lie_eq_sub z₁ z₂⟩
  invFun f := ⟨f.toLinearMap.comp (reductiveProjCenter K L).toLinearMap, fun x y ↦ by
    have hxy : reductiveProjCenter K L ⁅x, y⁆ = 0 :=
      reductiveProjCenter_of_mem_derivedSeries (LieSubmodule.lie_mem_lie trivial trivial)
    have hact (w : L) (u : idealInvariantSubmodule (R := K) (M := M) (derivedSeries K L 1)) :
        ⁅w, u⁆ = ⁅reductiveProjCenter K L w, u⁆ := Subtype.ext <| by
      change ⁅w, (u : M)⁆ = ⁅(reductiveProjCenter K L w : L), (u : M)⁆
      conv_lhs => rw [← add_reductiveProjDerived_reductiveProjCenter K L w]
      rw [add_lie, u.property _ (reductiveProjDerived K L w).property, zero_add]
    have hcz : ⁅reductiveProjCenter K L x, reductiveProjCenter K L y⁆ = 0 :=
      Subtype.ext ((mem_maxTrivSubmodule K L L _).mp (reductiveProjCenter K L y).property _)
    have hfleib := f.apply_lie_eq_sub (reductiveProjCenter K L x) (reductiveProjCenter K L y)
    rw [hcz, map_zero] at hfleib
    change f (reductiveProjCenter K L ⁅x, y⁆) =
      ⁅x, f (reductiveProjCenter K L y)⁆ - ⁅y, f (reductiveProjCenter K L x)⁆
    rw [hxy, map_zero, hact x, hact y, hfleib]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv D := LieDerivation.ext fun x ↦ by
    change D (reductiveProjCenter K L x : L) = D x
    conv_rhs => rw [← add_reductiveProjDerived_reductiveProjCenter K L x]
    rw [map_add, LieDerivation.apply_eq_zero_of_mem_derivedSeries_of_idealInvariant D
      (reductiveProjDerived K L x).property, zero_add]
  right_inv f := LieDerivation.ext fun z ↦ by
    change f (reductiveProjCenter K L (z : L)) =
      f z; rw [reductiveProjCenter_of_mem_center z.property]

@[simp, grind =] theorem LieDerivation.idealInvariantEquivCenter_apply
    (D : LieDerivation K L (idealInvariantSubmodule (R := K) (M := M) (derivedSeries K L 1)))
    (z : center K L) : LieDerivation.idealInvariantEquivCenter K L M D z = D (z : L) := (rfl)

@[simp, grind =] theorem LieDerivation.idealInvariantEquivCenter_symm_apply
    (f : LieDerivation K (center K L)
      (idealInvariantSubmodule (R := K) (M := M) (derivedSeries K L 1))) (x : L) :
    (LieDerivation.idealInvariantEquivCenter K L M).symm f x =
      f (reductiveProjCenter K L x) := (rfl)

variable (K L M) in
private noncomputable def reductiveDerivationMap :
    ↥(⁅derivedSeries K L 1, (⊤ : LieSubmodule K L M)⁆) ×
        LieDerivation K (center K L)
          (idealInvariantSubmodule (R := K) (M := M) (derivedSeries K L 1)) →ₗ[K]
      LieDerivation K L M where
  toFun p := LieDerivation.inner K L M (p.1 : M) +
    ⟨(idealInvariantSubmodule (R := K) (M := M) (derivedSeries K L 1)).incl.toLinearMap.comp
      ((LieDerivation.idealInvariantEquivCenter K L M).symm p.2).toLinearMap,
      fun x y ↦ congrArg Subtype.val
        (((LieDerivation.idealInvariantEquivCenter K L M).symm p.2).apply_lie_eq_sub x y)⟩
  map_add' p q := LieDerivation.ext fun x ↦ by
    change ⁅x, (p.1 : M) + (q.1 : M)⁆ +
        ((p.2 (reductiveProjCenter K L x) : M) + (q.2 (reductiveProjCenter K L x) : M)) =
      (⁅x, (p.1 : M)⁆ + (p.2 (reductiveProjCenter K L x) : M)) +
        (⁅x, (q.1 : M)⁆ + (q.2 (reductiveProjCenter K L x) : M))
    rw [lie_add]; abel
  map_smul' c p := LieDerivation.ext fun x ↦ by
    change ⁅x, c • (p.1 : M)⁆ + c • (p.2 (reductiveProjCenter K L x) : M) =
      c • (⁅x, (p.1 : M)⁆ + (p.2 (reductiveProjCenter K L x) : M))
    rw [lie_smul, smul_add]

variable (K L M) [FiniteDimensional K M]

private theorem bijective_reductiveDerivationMap :
    Function.Bijective (reductiveDerivationMap K L M) := by
  let N : LieSubmodule K L M := ⁅derivedSeries K L 1, (⊤ : LieSubmodule K L M)⁆
  let I : LieSubmodule K L M := idealInvariantSubmodule (R := K) (M := M) (derivedSeries K L 1)
  let eM : (N.toSubmodule × I.toSubmodule) ≃ₗ[K] M :=
    Submodule.prodEquivOfIsCompl N.toSubmodule I.toSubmodule (LieSubmodule.isCompl_toSubmodule.mpr
      (isCompl_derivedOper_idealInvariant (K := K) (L := L) (M := M)))
  have heM_lie (x : L) (m : M) :
      eM.symm ⁅x, m⁆ = (⟨⁅x, ((eM.symm m).1 : M)⁆, N.lie_mem (eM.symm m).1.property⟩,
        ⟨⁅x, ((eM.symm m).2 : M)⁆, I.lie_mem (eM.symm m).2.property⟩) :=
    eM.injective <| by
      rw [eM.apply_symm_apply]
      change ⁅x, m⁆ = ⁅x, ((eM.symm m).1 : M)⁆ + ⁅x, ((eM.symm m).2 : M)⁆
      rw [← lie_add]; exact congrArg (fun v ↦ ⁅x, v⁆) (eM.apply_symm_apply m).symm
  refine ⟨fun p q hpq ↦ ?_, fun D ↦ ?_⟩
  · have h0 : reductiveDerivationMap K L M (p - q) = 0 := by rw [map_sub, hpq, sub_self]
    set u : N := p.1 - q.1; set f : LieDerivation K (center K L) I := p.2 - q.2
    have hcomp (x : L) : ⁅x, (u : M)⁆ = 0 ∧ (f (reductiveProjCenter K L x) : M) = 0 := by
      have hval : ⁅x, (u : M)⁆ + (f (reductiveProjCenter K L x) : M) = 0 :=
        congrArg (fun D : LieDerivation K L M ↦ D x) h0
      have heq := eM.injective (a₁ := (⟨⁅x, (u : M)⁆, N.lie_mem u.property⟩,
          ⟨_, (f (reductiveProjCenter K L x)).property⟩)) (a₂ := 0) (by simpa [eM] using hval)
      exact ⟨congrArg (fun r ↦ (r.1 : M)) heq, congrArg (fun r ↦ (r.2 : M)) heq⟩
    have hu0 : u = 0 := by
      have huI : u ∈ idealInvariantSubmodule (R := K) (M := N) (derivedSeries K L 1) :=
        fun x _ ↦ Subtype.ext (hcomp x).1
      rwa [idealInvariantSubmodule_derivedOper_eq_bot, LieSubmodule.mem_bot] at huI
    have hf0 : f = 0 := LieDerivation.ext fun z ↦ by
      simpa [reductiveProjCenter_of_mem_center z.property] using (hcomp (z : L)).2
    exact sub_eq_zero.mp (Prod.ext hu0 hf0)
  · let mkD (B : LieSubmodule K L M)
        (π : M →ₗ[K] B) (hπ : ∀ x m, π ⁅x, m⁆ = ⁅x, π m⁆) : LieDerivation K L B :=
      ⟨π.comp D.toLinearMap, fun x y ↦ by
        change π (D ⁅x, y⁆) = ⁅x, π (D y)⁆ - ⁅y, π (D x)⁆
        rw [D.apply_lie_eq_sub x y, map_sub, hπ, hπ]⟩
    let D_N := mkD N (LinearMap.fst K _ _ ∘ₗ eM.symm.toLinearMap) fun x m ↦
      Subtype.ext (congrArg (fun p ↦ (p.1 : M)) (heM_lie x m))
    let D_I := mkD I (LinearMap.snd K _ _ ∘ₗ eM.symm.toLinearMap) fun x m ↦
      Subtype.ext (congrArg (fun p ↦ (p.2 : M)) (heM_lie x m))
    obtain ⟨u, hu, -⟩ := LieDerivation.existsUnique_inner_of_idealInvariant_eq_bot
      (idealInvariantSubmodule_derivedOper_eq_bot (K := K) (L := L) (M := M)) D_N
    refine ⟨(u, LieDerivation.idealInvariantEquivCenter K L M D_I), ?_⟩
    refine LieDerivation.ext fun x ↦ ?_
    have hu' : ⁅x, (u : M)⁆ = ((eM.symm (D x)).1 : M) :=
      congrArg (fun d : LieDerivation K L N ↦ (d x : M)) hu
    have hI' : (LieDerivation.idealInvariantEquivCenter K L M D_I
        (reductiveProjCenter K L x) : M) = ((eM.symm (D x)).2 : M) :=
      congrArg (fun d : LieDerivation K L I ↦ (d x : M))
        ((LieDerivation.idealInvariantEquivCenter K L M).symm_apply_apply D_I)
    change ⁅x, (u : M)⁆ + (LieDerivation.idealInvariantEquivCenter K L M D_I
      (reductiveProjCenter K L x) : M) = D x
    rw [hu', hI']; simpa [eM] using eM.apply_symm_apply (D x)

/-- Canonical splitting of module-valued Lie derivations on a finite-dimensional reductive Lie
algebra in characteristic zero into `⁅⁅L, L⁆, M⁆` and central derivations. -/
noncomputable def LieDerivation.reductiveModuleEquiv :
    LieDerivation K L M ≃ₗ[K]
      ↥(⁅derivedSeries K L 1, (⊤ : LieSubmodule K L M)⁆) ×
        LieDerivation K (center K L)
          (idealInvariantSubmodule (R := K) (M := M) (derivedSeries K L 1)) :=
  (LinearEquiv.ofBijective (reductiveDerivationMap K L M)
    (bijective_reductiveDerivationMap K L M)).symm

@[simp, grind =] theorem LieDerivation.reductiveModuleEquiv_symm_apply
    (p : ↥(⁅derivedSeries K L 1, (⊤ : LieSubmodule K L M)⁆) ×
      LieDerivation K (center K L)
        (idealInvariantSubmodule (R := K) (M := M) (derivedSeries K L 1))) (x : L) :
    (LieDerivation.reductiveModuleEquiv K L M).symm p x =
      ⁅x, (p.1 : M)⁆ + (p.2 (reductiveProjCenter K L x) : M) := by
  rw [LieDerivation.reductiveModuleEquiv, LinearEquiv.symm_symm, LinearEquiv.ofBijective_apply]; rfl

/-- Evaluating any `D : LieDerivation K L M` in terms of its components under
`LieDerivation.reductiveModuleEquiv`. -/
theorem LieDerivation.reductiveModuleEquiv_apply_eq (D : LieDerivation K L M) (x : L) :
    D x = ⁅x, ((LieDerivation.reductiveModuleEquiv K L M D).1 : M)⁆ +
      ((LieDerivation.reductiveModuleEquiv K L M D).2 (reductiveProjCenter K L x) : M) := by
  have h := congrArg (fun f : LieDerivation K L M ↦ f x)
    ((LieDerivation.reductiveModuleEquiv K L M).symm_apply_apply D)
  rw [LieDerivation.reductiveModuleEquiv_symm_apply] at h; exact h.symm

end ReductiveDerivationSplitting

/-! ### 4. Centralizer of an ad-semisimple element and commuting Jacobson–Morozov -/

section Centralizer
variable (R : Type*) {L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The centralizer Lie subalgebra `ker (ad s) = {y ∈ L | ⁅s, y⁆ = 0}` of `s : L`. -/
def LieAlgebra.centralizerSubalgebra (s : L) : LieSubalgebra R L where
  carrier := {y : L | ⁅s, y⁆ = 0}
  zero_mem' := lie_zero s
  add_mem' hx hy := by rw [Set.mem_ofPred_eq] at hx hy ⊢; rw [lie_add, hx, hy, add_zero]
  smul_mem' _ {_} hx := by rw [Set.mem_ofPred_eq] at hx ⊢; rw [lie_smul, hx, smul_zero]
  lie_mem' hx hy := by
    rw [Set.mem_ofPred_eq] at hx hy ⊢; rw [leibniz_lie, hx, hy, zero_lie, lie_zero, add_zero]

@[simp, grind =] theorem LieAlgebra.mem_centralizerSubalgebra_iff (s y : L) :
    y ∈ LieAlgebra.centralizerSubalgebra R s ↔ ⁅s, y⁆ = 0 := Iff.rfl

/-- The underlying submodule of `LieAlgebra.centralizerSubalgebra R s` is `ker (ad R L s)`. -/
theorem LieAlgebra.centralizerSubalgebra_toSubmodule (s : L) :
    (LieAlgebra.centralizerSubalgebra R s).toSubmodule = LinearMap.ker (LieAlgebra.ad R L s) :=
  Submodule.ext fun _ ↦ Iff.rfl
end Centralizer

section CentralizerReductive
open LieAlgebra LieModule

private theorem isCompl_ker_range_of_isSemisimple {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {f : Module.End K V}
    (hf : f.IsSemisimple) : IsCompl (LinearMap.ker f) (LinearMap.range f) := by
  have hdisj : Disjoint (LinearMap.ker f) (LinearMap.range f) := by
    rw [Submodule.disjoint_def]; rintro v hv ⟨w, rfl⟩
    have hw : w ∈ f.maxGenEigenspace 0 :=
      (Module.End.mem_maxGenEigenspace f 0 w).mpr
        ⟨2, by simpa [pow_two, LinearMap.mem_ker] using hv⟩
    rwa [hf.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace, Module.End.eigenspace_zero,
      LinearMap.mem_ker] at hw
  refine ⟨hdisj, codisjoint_iff.mpr <| Submodule.eq_top_of_finrank_eq ?_⟩
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker f) (LinearMap.range f)
  have h2 := LinearMap.finrank_range_add_finrank_ker f
  rw [hdisj.eq_bot, finrank_bot, add_zero] at h1; omega

private theorem ker_restrict_killingForm_centralizer {K L : Type*} [Field K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [IsKilling K L]
    {s : L} (hs : (ad K L s).IsSemisimple) :
    LinearMap.ker ((killingForm K L).restrict (centralizerSubalgebra K s).toSubmodule) = ⊥ := by
  have hcompl : IsCompl (centralizerSubalgebra K s).toSubmodule (LinearMap.range (ad K L s)) := by
    rw [centralizerSubalgebra_toSubmodule]; exact isCompl_ker_range_of_isSemisimple hs
  rw [LinearMap.BilinForm.ker_restrict_eq_of_codisjoint hcompl.codisjoint (by
    rintro x hx _ ⟨w, rfl⟩
    rw [ad_apply, ← traceForm_apply_lie_apply K L L x s w, ← lie_skew x s,
      hx, neg_zero, map_zero, LinearMap.zero_apply]),
    IsKilling.ker_killingForm_eq_bot, Submodule.comap_bot, Submodule.ker_subtype]

variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [IsKilling K L]

private theorem traceForm_lie_ideal_eq_zero_of_isSolvable
    {C : Type*} [LieRing C] [LieAlgebra K C]
    (I : LieIdeal K C) [IsSolvable I] :
    ∀ (n : ℕ) (W : Type _) [AddCommGroup W] [Module K W] [LieRingModule C W] [LieModule K C W]
      [FiniteDimensional K W], Module.finrank K W = n →
      ∀ (x : C), x ∈ ⁅(⊤ : LieIdeal K C), I⁆ → ∀ y : C, traceForm K C W x y = 0 := by
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro W _ _ _ _ _ hdim x hx y
  by_cases hW0 : Subsingleton W
  · simp
  have _ : Nontrivial W := not_subsingleton_iff_nontrivial.mp hW0
  obtain ⟨χ, hχ⟩ := exists_nontrivial_weightSpace_of_isSolvable K I W
  let U : LieSubmodule K C W := weightSpaceOfIsLieTower K W χ
  have hU_ne : U ≠ ⊥ := fun hbot ↦ by
    obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : weightSpace W χ)
    have hvU : v ∈ U := hv; rw [hbot, LieSubmodule.mem_bot] at hvU; exact hv0 (Subtype.ext hvU)
  have hU_zero : ∀ u ∈ U, ⁅x, u⁆ = 0 := by
    have hxspan : x ∈ Submodule.span K {b : C | ∃ c : C, ∃ a ∈ I, ⁅c, a⁆ = b} :=
      (by rw [LieSubmodule.lieIdeal_oper_eq_linear_span']
          exact Submodule.span_le.mpr fun _ ⟨c, _, a, ha, h⟩ ↦
            Submodule.subset_span ⟨c, a, ha, h⟩
        : (⁅(⊤ : LieIdeal K C), I⁆ : LieIdeal K C).toSubmodule ≤ _) hx
    clear hx; intro u hu
    induction hxspan using Submodule.span_induction with
    | mem _ hb =>
      obtain ⟨c, a, ha, rfl⟩ := hb
      have hau : ⁅a, u⁆ = χ ⟨a, ha⟩ • u := (mem_weightSpace χ u).mp hu ⟨a, ha⟩
      have hacu : ⁅a, ⁅c, u⁆⁆ = χ ⟨a, ha⟩ • ⁅c, u⁆ :=
        (mem_weightSpace χ ⁅c, u⁆).mp (U.lie_mem hu) ⟨a, ha⟩
      rw [lie_lie, hau, lie_smul, hacu, sub_self]
    | zero => exact zero_lie u
    | add _ _ _ _ hx₁ hx₂ => rw [add_lie, hx₁, hx₂, add_zero]
    | smul _ _ _ hx₁ => rw [smul_lie, hx₁, smul_zero]
  let fU : Module.End K U.toSubmodule :=
    ⟨⟨fun u ↦ ⟨⁅x, ⁅y, (u : W)⁆⁆, U.lie_mem (U.lie_mem u.property)⟩,
        fun _ _ ↦ Subtype.ext (by simp)⟩, fun _ _ ↦ Subtype.ext (by simp)⟩
  have hf_trace : traceForm K C W x y =
      LinearMap.trace K U.toSubmodule fU + traceForm K C (W ⧸ U) x y := by
    rw [traceForm_apply_apply, traceForm_apply_apply]
    exact LinearMap.trace_eq_add_of_exact U.toSubmodule.injective_subtype
      U.toSubmodule.mkQ_surjective (LinearMap.exact_subtype_mkQ U.toSubmodule)
      (LinearMap.ext fun _ ↦ rfl) (LinearMap.ext fun _ ↦ rfl)
  have hfU0 : fU = 0 :=
    LinearMap.ext fun u ↦ Subtype.ext (hU_zero ⁅y, (u : W)⁆ (U.lie_mem u.property))
  have hQlt : Module.finrank K (W ⧸ U) < n := by
    have hsum := Submodule.finrank_quotient_add_finrank U.toSubmodule
    have hpos : 0 < Module.finrank K U.toSubmodule := Nat.pos_of_ne_zero fun h0 ↦
      hU_ne ((LieSubmodule.toSubmodule_eq_bot U).mp (Submodule.finrank_eq_zero.mp h0))
    have hquot : Module.finrank K (W ⧸ U) = Module.finrank K (W ⧸ U.toSubmodule) := rfl
    omega
  rw [hf_trace, hfU0, map_zero, zero_add, ih (Module.finrank K (W ⧸ U)) hQlt (W ⧸ U) rfl x hx y]

/-- **Reductivity of the centralizer of an ad-semisimple element**: over an algebraically closed
field of characteristic zero, `LieAlgebra.centralizerSubalgebra K s` of an `ad`-semisimple element
`s` in a finite-dimensional Killing Lie algebra is reductive. -/
theorem LieAlgebra.hasCentralRadical_centralizerSubalgebra {s : L}
    (hs : (ad K L s).IsSemisimple) : HasCentralRadical K (centralizerSubalgebra K s) := by
  set C := centralizerSubalgebra K s
  have hkerC := ker_restrict_killingForm_centralizer hs
  refine hasCentralRadical_of_radical_le K C fun r hr ↦
    (mem_maxTrivSubmodule K C C r).mpr fun c ↦ ?_
  have hmemker : (⟨(⁅c, r⁆ : L), ⁅c, r⁆.property⟩ : C.toSubmodule) ∈
      LinearMap.ker ((killingForm K L).restrict C.toSubmodule) :=
    LinearMap.mem_ker.mpr <| LinearMap.ext fun y ↦
      traceForm_lie_ideal_eq_zero_of_isSolvable (radical K C) (Module.finrank K L) L rfl ⁅c, r⁆
        (LieSubmodule.lie_mem_lie trivial hr) ⟨y.val, y.property⟩
  rw [hkerC, Submodule.mem_bot] at hmemker; exact Subtype.ext (congrArg Subtype.val hmemker)

/-- **Commuting Jacobson–Morozov theorem**: over an algebraically closed field of characteristic
zero, let `s, e` be commuting elements of a finite-dimensional Killing Lie algebra `L` with `ad s`
semisimple, `ad e` nilpotent, and `e ≠ 0`. Then `e` embeds into an `sl₂`-triple `(h, e, f)`
commuting with `s`. -/
theorem LieAlgebra.exists_commuting_isSl2Triple_of_isSemisimple_ad_of_isNilpotent_ad
    {s e : L} (hs : (ad K L s).IsSemisimple) (hse : ⁅s, e⁆ = 0)
    (he : _root_.IsNilpotent (ad K L e)) (he0 : e ≠ 0) :
    ∃ h f : L, ⁅s, h⁆ = 0 ∧ ⁅s, f⁆ = 0 ∧ IsSl2Triple h e f := by
  set C := centralizerSubalgebra K s
  have _ : HasCentralRadical K C := hasCentralRadical_centralizerSubalgebra hs
  have hkerC := ker_restrict_killingForm_centralizer hs
  have hz_ss (z : center K C) : (ad K L (z : L)).IsSemisimple := by
    rw [← TauCeti.LieAlgebra.nilpotentPart_eq_zero_iff K]
    set n : L := TauCeti.LieAlgebra.nilpotentPart K (z : L)
    have hsn : ⁅s, n⁆ = 0 := by
      have hsz : ⁅(z : L), s⁆ = 0 := by rw [← lie_skew, z.val.property, neg_zero]
      rw [← lie_skew, ((TauCeti.LieAlgebra.lie_eq_zero_iff_lie_jordanParts_eq_zero (K := K)
        (z : L) s).mp hsz).1, neg_zero]
    have hn_ker : (⟨n, hsn⟩ : C.toSubmodule) ∈
        LinearMap.ker ((killingForm K L).restrict C.toSubmodule) :=
      LinearMap.mem_ker.mpr <| LinearMap.ext fun y ↦ by
        have hzy : ⁅(z : L), (y : L)⁆ = 0 := by
          have h := (mem_maxTrivSubmodule K C C z.val).mp z.property ⟨y.val, y.property⟩
          rw [← lie_skew] at h; exact congrArg Subtype.val (neg_eq_zero.mp h)
        exact TauCeti.traceForm_eq_zero_of_isNilpotent_of_lie_eq_zero
          (TauCeti.LieAlgebra.isNilpotent_ad_nilpotentPart K (z : L))
          ((TauCeti.LieAlgebra.lie_eq_zero_iff_lie_jordanParts_eq_zero (K := K)
            (z : L) y.val).mp hzy).1
    rw [hkerC, Submodule.mem_bot] at hn_ker; exact congrArg Subtype.val hn_ker
  let eC : C := ⟨e, hse⟩
  let d : derivedSeries K C 1 := reductiveProjDerived K C eC
  let z : center K C := reductiveProjCenter K C eC
  have hdz : (d : C) + (z : C) = eC := add_reductiveProjDerived_reductiveProjCenter K C eC
  have hd_nil_D : _root_.IsNilpotent (ad K (derivedSeries K C 1) d) := by
    obtain ⟨k, hk⟩ := C.isNilpotent_ad_of_isNilpotent_ad (x := eC) he
    have hstep : ∀ m (w : derivedSeries K C 1),
        (((ad K (derivedSeries K C 1) d) ^ m) w : C) = ((ad K C eC) ^ m) (w : C) := fun m ↦ by
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro w
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ad_apply, ad_apply]
        change ⁅(d : C), (((ad K (derivedSeries K C 1) d) ^ m) w : C)⁆ = _
        rw [ih w, ← hdz, add_lie, ← lie_skew (z : C),
          (mem_maxTrivSubmodule K C C z.val).mp z.property _, neg_zero, add_zero]
    exact ⟨k, LinearMap.ext fun w ↦ Subtype.ext (by rw [hstep k w, hk]; rfl)⟩
  have hd_nil_L : _root_.IsNilpotent (ad K L (d : L)) := by
    let _ : LieRing (Module.End K L) := LieRing.ofAssociativeRing
    exact TauCeti.isNilpotent_apply_of_isNilpotent_ad
      (ρ := (ad K L).comp (C.incl.comp (derivedSeries K C 1).incl)) hd_nil_D
  have hcomm_dz : Commute (ad K L (e : L)) (ad K L (d : L)) := by
    have hed : ⁅(e : L), (d : L)⁆ = 0 := by
      have hdz' : (e : L) = (d : L) + (z : L) := (congrArg Subtype.val hdz).symm
      have hzd : ⁅(z : L), (d : L)⁆ = 0 := by
        have h := (mem_maxTrivSubmodule K C C z.val).mp z.property (d : C)
        rw [← lie_skew] at h; exact congrArg Subtype.val (neg_eq_zero.mp h)
      rw [hdz', add_lie, lie_self, hzd, add_zero]
    ext w; simp [leibniz_lie e (d : L) w, hed]
  have hz_nil_L : _root_.IsNilpotent (ad K L (z : L)) := by
    rw [eq_sub_of_add_eq' (congrArg Subtype.val hdz), map_sub]
    exact hcomm_dz.isNilpotent_sub he hd_nil_L
  have hz0 : (z : L) = 0 := by
    have had0 := Module.End.eq_zero_of_isNilpotent_isSemisimple hz_nil_L (hz_ss z)
    have hmem : (z : L) ∈ center K L := (mem_maxTrivSubmodule K L L _).mpr fun w ↦ by
      rw [← lie_skew, ← ad_apply K L (z : L) w, had0, LinearMap.zero_apply, neg_zero]
    rwa [center_eq_bot, LieSubmodule.mem_bot] at hmem
  have hd_eq : (d : L) = e := by
    have hdz' : (d : L) + (z : L) = e := congrArg Subtype.val hdz; rwa [hz0, add_zero] at hdz'
  obtain ⟨hD, fD, ht⟩ := TauCeti.exists_isSl2Triple_of_isNilpotent_ad hd_nil_D
    (fun h ↦ he0 (by rw [← hd_eq, h]; rfl))
  exact ⟨(hD : L), (fD : L), hD.val.property, fD.val.property, by
    simpa [hd_eq] using ht.map (C.incl.comp (derivedSeries K C 1).incl) fun h0 ↦
      ht.h_ne_zero (Subtype.ext (Subtype.ext h0))⟩

end CentralizerReductive

/-! ### 5. Coupled inner automorphism group `LieModule.innerAutGroup` -/

namespace LieModule

section InnerAutGroup

open LinearMap.GeneralLinearGroup

variable (K L V : Type*) [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]

/-- The element `exp (toEnd K L V x)` in `GL(K, V)` associated to a nilpotent module action. -/
@[expose] noncomputable def expToEndGL (x : L) (hxV : _root_.IsNilpotent (toEnd K L V x)) :
    LinearMap.GeneralLinearGroup K V :=
  let _ : Algebra ℚ (Module.End K V) := Algebra.compHom (Module.End K V) (algebraMap ℚ K)
  TauCeti.nilpotentExpUnit hxV

/-- The element `exp (ad K L x)` in `GL(K, L)` associated to an `ad`-nilpotent element. -/
@[expose] noncomputable def expAdGL (x : L) (hxL : _root_.IsNilpotent (LieAlgebra.ad K L x)) :
    LinearMap.GeneralLinearGroup K L :=
  let _ : LieAlgebra ℚ L := TauCeti.ratLieAlgebra K L
  ofLinearEquiv (TauCeti.expAd x hxL.exists_pow_apply_eq_zero).toLinearEquiv

/-- Underlying endomorphism of `LieModule.expToEndGL`. -/
theorem coe_expToEndGL (x : L) (hxV : _root_.IsNilpotent (toEnd K L V x)) :
    let _ : Algebra ℚ (Module.End K V) := Algebra.compHom (Module.End K V) (algebraMap ℚ K)
    ((expToEndGL K L V x hxV : LinearMap.GeneralLinearGroup K V) : Module.End K V) =
      _root_.IsNilpotent.exp (toEnd K L V x) := by
  let _ : Algebra ℚ (Module.End K V) := Algebra.compHom (Module.End K V) (algebraMap ℚ K)
  exact TauCeti.coe_nilpotentExpUnit hxV

/-- Action of `LieModule.expToEndGL` on a module vector `v : V`. -/
theorem expToEndGL_smul (x : L) (hxV : _root_.IsNilpotent (toEnd K L V x)) (v : V) :
    let _ : Algebra ℚ (Module.End K V) := Algebra.compHom (Module.End K V) (algebraMap ℚ K)
    expToEndGL K L V x hxV • v = _root_.IsNilpotent.exp (toEnd K L V x) v := by
  let _ : Algebra ℚ (Module.End K V) := Algebra.compHom (Module.End K V) (algebraMap ℚ K)
  exact congrArg (fun f : Module.End K V ↦ f v) (coe_expToEndGL K L V x hxV)

/-- Underlying endomorphism of `LieModule.expAdGL`. -/
theorem coe_expAdGL (x : L) (hxL : _root_.IsNilpotent (LieAlgebra.ad K L x)) :
    let _ : LieAlgebra ℚ L := TauCeti.ratLieAlgebra K L
    ((expAdGL K L x hxL : LinearMap.GeneralLinearGroup K L) : Module.End K L) =
      (TauCeti.expAd x hxL.exists_pow_apply_eq_zero).toLinearMap :=
  rfl

/-- Action of `LieModule.expAdGL` on a Lie algebra element `y : L`. -/
theorem expAdGL_smul (x : L) (hxL : _root_.IsNilpotent (LieAlgebra.ad K L x)) (y : L) :
    let _ : LieAlgebra ℚ L := TauCeti.ratLieAlgebra K L
    expAdGL K L x hxL • y = TauCeti.expAd x hxL.exists_pow_apply_eq_zero y :=
  rfl

/-- The coupled inner automorphism group of a Lie algebra `L` and module `V`: the subgroup of
`GL(L) × GL(V)` generated by `(exp (ad x), exp (toEnd x))`. -/
def innerAutGroup :
    Subgroup (LinearMap.GeneralLinearGroup K L × LinearMap.GeneralLinearGroup K V) :=
  Subgroup.closure {p | ∃ x : L, ∃ hxL : _root_.IsNilpotent (LieAlgebra.ad K L x),
    ∃ hxV : _root_.IsNilpotent (toEnd K L V x), (expAdGL K L x hxL, expToEndGL K L V x hxV) = p}

/-- Definitional characterization of `LieModule.innerAutGroup`. -/
theorem innerAutGroup_def : innerAutGroup K L V =
    Subgroup.closure {p | ∃ x : L, ∃ hxL : _root_.IsNilpotent (LieAlgebra.ad K L x),
      ∃ hxV : _root_.IsNilpotent (toEnd K L V x),
        (expAdGL K L x hxL, expToEndGL K L V x hxV) = p} := (rfl)

/-- The bundled subtype of `LieModule.innerAutGroup K L V`. -/
abbrev InnerAutGroup : Type _ := ↥(innerAutGroup K L V)

variable {K L V}

private theorem fst_mem_intLieAlgebra (u : InnerAutGroup K L V) :
    let _ : LieAlgebra ℚ L := TauCeti.ratLieAlgebra K L
    u.val.1 ∈ TauCeti.intLieAlgebra K L := by
  let _ : LieAlgebra ℚ L := TauCeti.ratLieAlgebra K L
  exact (show innerAutGroup K L V ≤ (TauCeti.intLieAlgebra K L).comap (MonoidHom.fst _ _) from by
    rw [innerAutGroup, Subgroup.closure_le]
    rintro p ⟨x, hxL, -, rfl⟩; exact TauCeti.ofLinearEquiv_expAd_mem_intLieAlgebra x hxL) u.property

namespace InnerAutGroup

/-- The Lie algebra automorphism `L ≃ₗ⁅K⁆ L` given by the first component of `u`. -/
noncomputable def adAct (u : InnerAutGroup K L V) : L ≃ₗ⁅K⁆ L :=
  let _ : LieAlgebra ℚ L := TauCeti.ratLieAlgebra K L
  TauCeti.intLieAlgebraLieEquiv ⟨u.val.1, fst_mem_intLieAlgebra u⟩

/-- The linear automorphism `V ≃ₗ[K] V` given by the second component of `u`. -/
def modAct (u : InnerAutGroup K L V) : V ≃ₗ[K] V := u.val.2.toLinearEquiv

theorem adAct_apply (u : InnerAutGroup K L V) (x : L) :
    adAct u x = u.val.1 • x := by
  let _ : LieAlgebra ℚ L := TauCeti.ratLieAlgebra K L
  exact TauCeti.intLieAlgebraLieEquiv_apply ⟨u.val.1, fst_mem_intLieAlgebra u⟩ x

theorem modAct_apply (u : InnerAutGroup K L V) (v : V) :
    modAct u v = u.val.2 • v := (rfl)

@[simp, grind =] theorem adAct_one : adAct (1 : InnerAutGroup K L V) = LieEquiv.refl :=
  LieEquiv.ext fun x ↦ by rw [adAct_apply]; rfl

@[simp, grind =] theorem modAct_one : modAct (1 : InnerAutGroup K L V) = LinearEquiv.refl K V :=
  LinearEquiv.ext fun _ ↦ rfl

@[simp, grind =] theorem adAct_mul (u₁ u₂ : InnerAutGroup K L V) (x : L) :
    adAct (u₁ * u₂) x = adAct u₁ (adAct u₂ x) := by
  simp only [adAct_apply]; exact mul_smul u₁.val.1 u₂.val.1 x

@[simp, grind =] theorem modAct_mul (u₁ u₂ : InnerAutGroup K L V) (v : V) :
    modAct (u₁ * u₂) v = modAct u₁ (modAct u₂ v) := mul_smul u₁.val.2 u₂.val.2 v

@[simp, grind =] theorem adAct_inv (u : InnerAutGroup K L V) : adAct u⁻¹ = (adAct u).symm :=
  LieEquiv.ext fun x ↦ (adAct u).injective <| by
    have h1 : adAct u (adAct u⁻¹ x) = x := by
      rw [← adAct_mul, mul_inv_cancel, adAct_one, LieEquiv.refl_apply]
    exact h1.trans ((adAct u).apply_symm_apply x).symm

@[simp, grind =] theorem modAct_inv (u : InnerAutGroup K L V) : modAct u⁻¹ = (modAct u).symm :=
  LinearEquiv.ext fun _ ↦ rfl

/-- Equivariance of the coupled inner automorphism group:
`modAct u ⁅x, v⁆ = ⁅adAct u x, modAct u v⁆`. -/
theorem modAct_lie (u : InnerAutGroup K L V) (x : L) (v : V) :
    modAct u ⁅x, v⁆ = ⁅adAct u x, modAct u v⁆ := by
  rw [adAct_apply, modAct_apply, modAct_apply]
  suffices ∀ p ∈ innerAutGroup K L V, ∀ (x : L) (v : V),
      p.2 • ⁅x, v⁆ = ⁅p.1 • x, p.2 • v⁆ from this u.val u.property x v
  intro p hp; rw [innerAutGroup] at hp
  induction hp using Subgroup.closure_induction with
  | mem _ h =>
    obtain ⟨z, hzL, hzV, rfl⟩ := h; intro x v
    let _ : LieAlgebra ℚ L := TauCeti.ratLieAlgebra K L
    let _ : Algebra ℚ (Module.End K V) := Algebra.compHom (Module.End K V) (algebraMap ℚ K)
    let _ : LieRing (Module.End K V) := LieRing.ofAssociativeRing
    let _ : LieAlgebra K (Module.End K V) := inferInstance
    let _ : LieAlgebra ℚ (Module.End K V) :=
      LieAlgebra.ofAssociativeAlgebra (R := ℚ) (A := Module.End K V)
    have hmap : toEnd K L V (TauCeti.expAd z hzL.exists_pow_apply_eq_zero x) =
        _root_.IsNilpotent.exp (toEnd K L V z) * toEnd K L V x *
          _root_.IsNilpotent.exp (-toEnd K L V z) :=
      ((toEnd K L V).map_expAd hzL.exists_pow_apply_eq_zero
        (LieAlgebra.ad_nilpotent_of_nilpotent (R := K) hzV).exists_pow_apply_eq_zero x).trans
        (TauCeti.expAd_apply_eq_exp_mul_exp_neg (K := K) hzV (y := toEnd K L V x))
    have hval : ((expToEndGL K L V z hzV : LinearMap.GeneralLinearGroup K V) : Module.End K V) =
        _root_.IsNilpotent.exp (toEnd K L V z) := TauCeti.coe_nilpotentExpUnit hzV
    have hcomp := congrArg (fun f : Module.End K V ↦
      f (_root_.IsNilpotent.exp (toEnd K L V z) v)) hmap
    simp only [mul_apply_eq_comp, toEnd_apply_apply] at hcomp
    have hcancel : _root_.IsNilpotent.exp (-toEnd K L V z)
        (_root_.IsNilpotent.exp (toEnd K L V z) v) = v := by
      simpa only [mul_apply_eq_comp, one_apply_eq_self] using
        congrArg (fun f : Module.End K V ↦ f v) (_root_.IsNilpotent.exp_neg_mul_exp_self hzV)
    rw [hcancel] at hcomp
    change (expToEndGL K L V z hzV : Module.End K V) ⁅x, v⁆ =
      ⁅TauCeti.expAd z hzL.exists_pow_apply_eq_zero x,
        (expToEndGL K L V z hzV : Module.End K V) v⁆
    rw [hval, hcomp]
  | one => intro _ _; simp
  | mul _ _ _ _ hp hq => intro x v; simp only [Prod.snd_mul, Prod.fst_mul, mul_smul]; rw [hq, hp]
  | inv p _ hp =>
    intro x v; simp only [Prod.snd_inv, Prod.fst_inv]
    have h := hp (p.1⁻¹ • x) (p.2⁻¹ • v)
    rw [smul_inv_smul, smul_inv_smul] at h; rw [← h, inv_smul_smul]

/-- Kernel transport under the coupled inner automorphism group:
`ker (toEnd (adAct u x)) = (ker (toEnd x)).map (modAct u)`. -/
theorem ker_toEnd_adAct (u : InnerAutGroup K L V) (x : L) :
    LinearMap.ker (toEnd K L V (adAct u x)) =
      (LinearMap.ker (toEnd K L V x)).map (modAct u).toLinearMap := by
  ext v; simp only [LinearMap.mem_ker, toEnd_apply_apply, Submodule.mem_map,
    LinearEquiv.coe_toLinearMap]
  exact ⟨fun hv ↦ ⟨(modAct u).symm v, (modAct u).injective (by
      rw [map_zero, modAct_lie, (modAct u).apply_symm_apply, hv]), (modAct u).apply_symm_apply v⟩,
    fun ⟨w, hw, h⟩ ↦ by rw [← h, ← modAct_lie, hw, map_zero]⟩

/-- Generator of `LieModule.InnerAutGroup K L V` for `x : L` acting nilpotently on `L` and `V`. -/
noncomputable def exp (x : L) (hxL : _root_.IsNilpotent (LieAlgebra.ad K L x))
    (hxV : _root_.IsNilpotent (toEnd K L V x)) : InnerAutGroup K L V :=
  ⟨(expAdGL K L x hxL, expToEndGL K L V x hxV), Subgroup.subset_closure ⟨x, hxL, hxV, rfl⟩⟩

@[simp] theorem adAct_exp (x : L) (hxL : _root_.IsNilpotent (LieAlgebra.ad K L x))
    (hxV : _root_.IsNilpotent (toEnd K L V x)) (y : L) :
    adAct (exp x hxL hxV) y = expAdGL K L x hxL • y := by rw [adAct_apply]; rfl

@[simp] theorem modAct_exp (x : L) (hxL : _root_.IsNilpotent (LieAlgebra.ad K L x))
    (hxV : _root_.IsNilpotent (toEnd K L V x)) (v : V) :
    modAct (exp x hxL hxV) v = expToEndGL K L V x hxV • v := (rfl)

/-- For a Killing Lie algebra `L` and finite-dimensional module `V` over a characteristic-zero
field `K`, any `ad`-nilpotent element `x : L` yields `expOfAdNilpotent x hx : InnerAutGroup`. -/
noncomputable def expOfAdNilpotent [LieAlgebra.IsKilling K L] [FiniteDimensional K V]
    (x : L) (hx : _root_.IsNilpotent (LieAlgebra.ad K L x)) : InnerAutGroup K L V :=
  exp x hx (TauCeti.isNilpotent_toEnd_of_isNilpotent_ad hx)

/-- Definitional characterization of `LieModule.InnerAutGroup.expOfAdNilpotent`. -/
theorem expOfAdNilpotent_def [LieAlgebra.IsKilling K L] [FiniteDimensional K V]
    (x : L) (hx : _root_.IsNilpotent (LieAlgebra.ad K L x)) :
    expOfAdNilpotent (V := V) x hx =
      exp x hx (TauCeti.isNilpotent_toEnd_of_isNilpotent_ad hx) := (rfl)

@[simp] theorem adAct_expOfAdNilpotent [LieAlgebra.IsKilling K L] [FiniteDimensional K V]
    (x : L) (hx : _root_.IsNilpotent (LieAlgebra.ad K L x)) (y : L) :
    adAct (expOfAdNilpotent (V := V) x hx) y = expAdGL K L x hx • y :=
  adAct_exp x hx (TauCeti.isNilpotent_toEnd_of_isNilpotent_ad hx) y

@[simp] theorem modAct_expOfAdNilpotent [LieAlgebra.IsKilling K L] [FiniteDimensional K V]
    (x : L) (hx : _root_.IsNilpotent (LieAlgebra.ad K L x)) (v : V) :
    modAct (expOfAdNilpotent (V := V) x hx) v =
      expToEndGL K L V x (TauCeti.isNilpotent_toEnd_of_isNilpotent_ad hx) • v := (rfl)

end InnerAutGroup
end InnerAutGroup
end LieModule

/-! ### 6. Non-vacuity witnesses -/
section Witnesses
open LieAlgebra LieModule
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Non-vacuity witness for `LieAlgebra.reductiveProjCenter` on `Matrix (Fin 2) (Fin 2) ℚ`. -/
theorem LieAlgebra.reductiveProjCenter_gl_fin_two_one :
    (reductiveProjCenter ℚ (Matrix (Fin 2) (Fin 2) ℚ) 1 : Matrix (Fin 2) (Fin 2) ℚ) = 1 := by
  simpa using congrArg Subtype.val
    (reductiveProjCenter_of_mem_center (TauCeti.one_mem_center_matrix ℚ (Fin 2)))

/-- Non-vacuity witness for `LieAlgebra.reductiveProjDerived` on `Matrix (Fin 2) (Fin 2) ℚ`. -/
theorem LieAlgebra.reductiveProjDerived_gl_fin_two_single :
    (reductiveProjDerived ℚ (Matrix (Fin 2) (Fin 2) ℚ)
      (Matrix.single (0 : Fin 2) 1 (1 : ℚ)) : Matrix (Fin 2) (Fin 2) ℚ) =
      Matrix.single 0 1 1 := by
  have hmem : Matrix.single (0 : Fin 2) 1 (1 : ℚ) ∈
      derivedSeries ℚ (Matrix (Fin 2) (Fin 2) ℚ) 1 := by
    rw [TauCeti.derivedSeries_one_eq_slIdeal, TauCeti.mem_slIdeal_iff,
      Matrix.trace_single_eq_of_ne]
    decide
  simpa using congrArg Subtype.val (reductiveProjDerived_of_mem_derivedSeries hmem)

/-- Non-vacuity witness for `LieModule.idealInvariantSubmodule` on `Matrix (Fin 2) (Fin 2) ℚ`. -/
theorem LieModule.idealInvariantSubmodule_gl_fin_two_ne_bot :
    (1 : Matrix (Fin 2) (Fin 2) ℚ) ∈ idealInvariantSubmodule (R := ℚ)
        (M := Matrix (Fin 2) (Fin 2) ℚ) (derivedSeries ℚ (Matrix (Fin 2) (Fin 2) ℚ) 1) ∧
      Matrix.single (0 : Fin 2) 1 (1 : ℚ) ∉ idealInvariantSubmodule (R := ℚ)
        (M := Matrix (Fin 2) (Fin 2) ℚ) (derivedSeries ℚ (Matrix (Fin 2) (Fin 2) ℚ) 1) := by
  refine ⟨fun x _ ↦ (mem_maxTrivSubmodule ℚ _ _ 1).mp
      (TauCeti.one_mem_center_matrix ℚ (Fin 2)) x, fun h ↦ ?_⟩
  have hmem : Matrix.single (1 : Fin 2) 0 (1 : ℚ) ∈
      derivedSeries ℚ (Matrix (Fin 2) (Fin 2) ℚ) 1 := by
    rw [TauCeti.derivedSeries_one_eq_slIdeal, TauCeti.mem_slIdeal_iff,
      Matrix.trace_single_eq_of_ne]
    decide
  have h0 := congrFun (congrFun (h _ hmem) 1) 1
  simp [LieRing.of_associative_ring_bracket, Matrix.mul_apply, Matrix.single] at h0

/-- Non-vacuity witness for commuting `sl₂`-triples in `sl (Fin 2) ℚ`. -/
theorem LieAlgebra.exists_commuting_isSl2Triple_sl_fin_two_witness :
    ∃ h f : SpecialLinear.sl (Fin 2) ℚ,
      ⁅(0 : SpecialLinear.sl (Fin 2) ℚ), h⁆ = 0 ∧
        ⁅(0 : SpecialLinear.sl (Fin 2) ℚ), f⁆ = 0 ∧
        IsSl2Triple h ⟨Matrix.single 0 1 1, by
          rw [SpecialLinear.mem_sl_iff, Matrix.trace_single_eq_of_ne]; decide⟩ f :=
  ⟨_, _, zero_lie _, zero_lie _,
    TauCeti.isSl2Triple_single (R := ℚ) (n := Fin 2) (i := 0) (j := 1) (by decide)⟩
end Witnesses
