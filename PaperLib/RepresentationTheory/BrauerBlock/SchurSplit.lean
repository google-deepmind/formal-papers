module

public import PaperLib.RepresentationTheory.AlgebraRepresentation.SchurSplit
public import PaperLib.RingTheory.Idempotents.CentralBoolean
public import TauCeti.Algebra.Module.ProjectiveCover.Simple
public import TauCeti.RepresentationTheory.GroupAlgebra.Split
public import TauCeti.RingTheory.TensorProduct.CentralBaseChange

import PaperLib.RepresentationTheory.CharacterTable.LinearDegree
import TauCeti.LinearAlgebra.LinearMap.BaseChange
import TauCeti.RepresentationTheory.Symmetric.Specht.AbsoluteIrreducibility
import TauCeti.RepresentationTheory.Symmetric.Specht.Completeness
import TauCeti.RingTheory.Jacobson.TNilpotent
import TauCeti.RingTheory.Semisimple.Wedderburn.Blocks

/-!
# Schur-Split Algebras, Abelian Character Duality, and Central Base Change

An associative unital $k$-algebra $A$ over a commutative semiring or field $k$ is **Schur-split**
(`Algebra.IsSchurSplit k A`) when every simple left quotient $A / \mathfrak{m}$ has scalar
endomorphism algebra over $k$ (`Module.IsSchurSplit`). Because every simple left $A$-module in any
universe is isomorphic to such a cyclic quotient, the class avoids universe-polymorphic fields while
governing simple $A$-modules across all universes.

## Main declarations

* `Algebra.IsSchurSplit`: cyclic-quotient Schur-splitting predicate, universe-polymorphic simple
  module transfer, algebraic-closure/quotient/commutative permanence, and split Artin–Wedderburn
  equivalence (`IsSemisimpleRing.isSchurSplit_iff_nonempty_splitWedderburnAlgebraPresentation`).
* `MonoidAlgebra.card_monoidHom_units_eq_card`, `MonoidAlgebra.iInf_ker_monoidHom_units`:
  coprime finite abelian character duality (`|Hom(G, kˣ)| = |G|`, joint kernel `⊥`).
* `Algebra.IsSchurSplit.tensorProduct_left`, `Algebra.IsSchurSplit.map_jacobson_includeRight`,
  `TauCeti.IsProjectiveCover.centralBaseChange`, `Ring.isBlockIdempotent_includeRight_iff`:
  central field-extension permanence of simple modules, Jacobson radical, projective covers, and
  block idempotents on `L ⊗[k] A`.
* `MonoidAlgebra.isSchurSplit_perm_fin_three_and_not_zmod_three_rat`: rational separation witness
  (`ℚ[S₃]` Schur-split vs `ℚ[C₃]` not Schur-split).
-/

public section

open scoped MonoidAlgebra Pointwise TensorProduct

universe u v w u'

/-! ### 1. Algebra-Level Schur Splitting and Permanence -/

namespace Algebra

section Predicate

variable (k : Type u) (A : Type v) [CommSemiring k] [Ring A] [Algebra k A]

/-- An associative unital $k$-algebra $A$ is **Schur-split** over $k$ when every simple left
quotient $A / \mathfrak{m}$ is Schur-split over $k$ (`Module.IsSchurSplit k A (A ⧸ 𝔪)`). -/
class IsSchurSplit : Prop where
  /-- Every simple cyclic quotient of `A` has scalar endomorphisms over `k`. -/
  isSchurSplit_quotient :
    ∀ 𝔪 : Ideal A, IsSimpleModule A (A ⧸ 𝔪) → Module.IsSchurSplit k A (A ⧸ 𝔪)

/-- Definitional equality for `Algebra.IsSchurSplit`. -/
theorem isSchurSplit_def : IsSchurSplit k A =
    (∀ 𝔪 : Ideal A, IsSimpleModule A (A ⧸ 𝔪) → Module.IsSchurSplit k A (A ⧸ 𝔪)) :=
  propext ⟨fun h ↦ h.isSchurSplit_quotient, fun h ↦ ⟨h⟩⟩

@[simp, grind =]
theorem isSchurSplit_iff : IsSchurSplit k A ↔
    ∀ 𝔪 : Ideal A, IsSimpleModule A (A ⧸ 𝔪) → Module.IsSchurSplit k A (A ⧸ 𝔪) :=
  ⟨fun h ↦ h.isSchurSplit_quotient, fun h ↦ ⟨h⟩⟩

end Predicate

namespace IsSchurSplit

section SimpleExtraction

variable {k : Type u} {A : Type v} [CommSemiring k] [Ring A] [Algebra k A]

private theorem exists_quotient_linearEquiv_of_isSimpleModule (V : Type w) [AddCommGroup V]
    [Module A V] [IsSimpleModule A V] :
    ∃ (𝔪 : Ideal A) (_ : IsSimpleModule A (A ⧸ 𝔪)), Nonempty ((A ⧸ 𝔪) ≃ₗ[A] V) := by
  have := IsSimpleModule.nontrivial A V
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let φ : A →ₗ[A] V := LinearMap.toSpanSingleton A V v
  have hsurj : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top]
    refine (eq_bot_or_eq_top (LinearMap.range φ)).resolve_left fun hbot ↦ hv ?_
    have hmem : φ 1 ∈ LinearMap.range φ := LinearMap.mem_range_self φ 1
    rw [hbot, Submodule.mem_bot] at hmem
    simpa [φ] using hmem
  let e : (A ⧸ LinearMap.ker φ) ≃ₗ[A] V := φ.quotKerEquivOfSurjective hsurj
  exact ⟨LinearMap.ker φ, IsSimpleModule.congr e, ⟨e⟩⟩

/-- Over a Schur-split $k$-algebra $A$, every simple left $A$-module $V$ in any universe is
Schur-split over $k$. -/
theorem isSchurSplit [IsSchurSplit k A] (V : Type w) [AddCommGroup V] [Module k V] [Module A V]
    [IsScalarTower k A V] [IsSimpleModule A V] : Module.IsSchurSplit k A V := by
  obtain ⟨𝔪, h𝔪, ⟨e⟩⟩ := exists_quotient_linearEquiv_of_isSimpleModule (A := A) V
  exact (IsSchurSplit.isSchurSplit_quotient 𝔪 h𝔪).congr e

end SimpleExtraction

end IsSchurSplit

/-- Universe-polymorphic characterization of `Algebra.IsSchurSplit`: $A$ is Schur-split over $k$ if
and only if every simple left $A$-module in `Type (max v w)` is Schur-split over $k$. -/
theorem isSchurSplit_iff_forall_simple (k : Type u) (A : Type v) [CommSemiring k] [Ring A]
    [Algebra k A] :
    IsSchurSplit k A ↔
      ∀ (V : Type (max v w)) [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
        [IsSimpleModule A V], Module.IsSchurSplit k A V := by
  refine ⟨fun _ V _ _ _ _ _ ↦ IsSchurSplit.isSchurSplit (k := k) (A := A) V,
    fun h ↦ ⟨fun 𝔪 h𝔪 ↦ ?_⟩⟩
  have : IsSimpleModule A (A ⧸ 𝔪) := h𝔪
  let e : ULift.{w} (A ⧸ 𝔪) ≃ₗ[A] A ⧸ 𝔪 := ULift.moduleEquiv
  have : IsSimpleModule A (ULift.{w} (A ⧸ 𝔪)) := IsSimpleModule.congr e
  exact (h (ULift.{w} (A ⧸ 𝔪))).congr e

namespace IsSchurSplit

/-- Over a finite-dimensional $k$-algebra $A$ over a field $k$, every simple left $A$-module is
finite-dimensional over $k$. -/
theorem finiteDimensional_of_isSimpleModule {k : Type u} {A : Type v} [Field k] [Ring A]
    [Algebra k A] [Module.Finite k A] (S : Type w) [AddCommGroup S] [Module k S] [Module A S]
    [IsScalarTower k A S] [IsSimpleModule A S] : FiniteDimensional k S := by
  obtain ⟨𝔪, _, ⟨e⟩⟩ := exists_quotient_linearEquiv_of_isSimpleModule (A := A) S
  have : Module.Finite k (A ⧸ 𝔪) :=
    Module.Finite.of_surjective (Submodule.mkQ (𝔪.restrictScalars k)) (Submodule.mkQ_surjective _)
  exact Module.Finite.equiv (e.restrictScalars k)

/-- Every finite-dimensional algebra over an algebraically closed field is Schur-split. -/
instance of_isAlgClosed (k : Type u) (A : Type v) [Field k] [IsAlgClosed k] [Ring A] [Algebra k A]
    [Module.Finite k A] : IsSchurSplit k A where
  isSchurSplit_quotient 𝔪 h𝔪 := by
    have : IsSimpleModule A (A ⧸ 𝔪) := h𝔪
    have : FiniteDimensional k (A ⧸ 𝔪) := finiteDimensional_of_isSimpleModule (k := k) (A := A) _
    exact Module.IsSchurSplit.of_isAlgClosed

/-- Surjective $k$-algebra homomorphisms push `Algebra.IsSchurSplit` forward. -/
theorem of_surjective {k : Type u} {A : Type v} {B : Type w} [CommSemiring k] [Ring A] [Ring B]
    [Algebra k A] [Algebra k B] [IsSchurSplit k A] (f : A →ₐ[k] B) (hf : Function.Surjective f) :
    IsSchurSplit k B where
  isSchurSplit_quotient 𝔫 h𝔫 := by
    have : IsSimpleModule B (B ⧸ 𝔫) := h𝔫
    let _ : Module A (B ⧸ 𝔫) := Module.compHom (B ⧸ 𝔫) f.toRingHom
    have : IsScalarTower k A (B ⧸ 𝔫) :=
      IsScalarTower.of_algebraMap_smul fun c x ↦ by
        change f (algebraMap k A c) • x = c • x; rw [f.commutes, algebraMap_smul]
    let subIso : Submodule B (B ⧸ 𝔫) ≃o Submodule A (B ⧸ 𝔫) :=
      { toFun := fun U ↦ { U.toAddSubgroup with smul_mem' := fun a _ hx ↦ U.smul_mem (f a) hx }
        invFun := fun W ↦
          { W.toAddSubgroup with
            smul_mem' := fun b _ hx ↦ by obtain ⟨a, rfl⟩ := hf b; exact W.smul_mem a hx }
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
    have : IsSimpleModule A (B ⧸ 𝔫) :=
      (isSimpleModule_iff A (B ⧸ 𝔫)).mpr
        (subIso.isSimpleOrder_iff.mp ((isSimpleModule_iff B (B ⧸ 𝔫)).mp h𝔫))
    have hA : Module.IsSchurSplit k A (B ⧸ 𝔫) :=
      IsSchurSplit.isSchurSplit (k := k) (A := A) (B ⧸ 𝔫)
    refine Module.isSchurSplit_iff_forall_exists_smul.mpr ⟨h𝔫, fun g ↦ ?_⟩
    exact hA.exists_smul_eq { g.toAddMonoidHom with map_smul' := fun a x ↦ g.map_smul (f a) x }

/-- Over a commutative Schur-split $k$-algebra over a field $k$, every simple module is
finite-dimensional over $k$. -/
theorem finiteDimensional_of_isMulCommutative {k : Type u} {A : Type v} (V : Type w) [Field k]
    [Ring A] [IsMulCommutative A] [Algebra k A] [IsSchurSplit k A] [AddCommGroup V] [Module k V]
    [Module A V] [IsScalarTower k A V] [IsSimpleModule A V] : FiniteDimensional k V :=
  (IsSchurSplit.isSchurSplit (k := k) (A := A) V).finiteDimensional_of_isMulCommutative

/-- Over a commutative Schur-split $k$-algebra over a field $k$, every simple module has
dimension $1$ over $k$. -/
theorem finrank_eq_one_of_isMulCommutative {k : Type u} {A : Type v} (V : Type w) [Field k]
    [Ring A] [IsMulCommutative A] [Algebra k A] [IsSchurSplit k A] [AddCommGroup V] [Module k V]
    [Module A V] [IsScalarTower k A V] [IsSimpleModule A V] : Module.finrank k V = 1 :=
  (IsSchurSplit.isSchurSplit (k := k) (A := A) V).finrank_eq_one_of_isMulCommutative

end IsSchurSplit

end Algebra

/-- `Algebra.IsSchurSplit` is invariant under $k$-algebra equivalence. -/
theorem AlgEquiv.isSchurSplit_iff {k : Type u} {A : Type v} {B : Type w} [CommSemiring k] [Ring A]
    [Ring B] [Algebra k A] [Algebra k B] (e : A ≃ₐ[k] B) :
    Algebra.IsSchurSplit k A ↔ Algebra.IsSchurSplit k B :=
  ⟨fun _ ↦ Algebra.IsSchurSplit.of_surjective e.toAlgHom e.surjective,
    fun _ ↦ Algebra.IsSchurSplit.of_surjective e.symm.toAlgHom e.symm.surjective⟩

/-- If the group algebra $k[G]$ is Schur-split over a commutative ring $k$, then so is the quotient
group algebra $k[G / N]$ for every normal subgroup $N \trianglelefteq G$, via
`MonoidAlgebra.mapDomainAlgHom k k (QuotientGroup.mk' N)`. -/
instance MonoidAlgebra.isSchurSplit_quotient {k : Type u} {G : Type v} [CommRing k] [Group G]
    (N : Subgroup G) [N.Normal] [Algebra.IsSchurSplit k k[G]] :
    Algebra.IsSchurSplit k k[G ⧸ N] :=
  Algebra.IsSchurSplit.of_surjective (MonoidAlgebra.mapDomainAlgHom k k (QuotientGroup.mk' N))
    fun x ↦ by
      induction x using MonoidAlgebra.induction_linear with
      | zero => exact ⟨0, map_zero _⟩
      | add u v hu hv =>
        obtain ⟨u', rfl⟩ := hu; obtain ⟨v', rfl⟩ := hv; exact ⟨u' + v', map_add _ _ _⟩
      | single q c =>
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
        exact ⟨MonoidAlgebra.single g c, by simp⟩

/-! ### Semisimple Split Wedderburn Equivalence and Finite Abelian Character Duality -/

/-- A semisimple $k$-algebra over a field $k$ is Schur-split if and only if it admits a
`TauCeti.SplitWedderburnAlgebraPresentation` over $k$. -/
theorem IsSemisimpleRing.isSchurSplit_iff_nonempty_splitWedderburnAlgebraPresentation (k : Type u)
    (A : Type v) [Field k] [Ring A] [Algebra k A] [IsSemisimpleRing A] :
    Algebra.IsSchurSplit k A ↔ Nonempty (TauCeti.SplitWedderburnAlgebraPresentation k A) := by
  rw [IsSemisimpleRing.nonempty_splitWedderburnAlgebraPresentation_iff_finrank_end_eq_one k A]
  refine ⟨fun h S hS ↦ ?_, fun h ↦ ⟨fun 𝔪 h𝔪 ↦ ?_⟩⟩
  · have : IsSimpleModule A S := hS
    exact ((IsSimpleModule.isSchurSplit_iff_finite_and_finrank_end_eq_one (k := k) (A := A)
      (V := S)).mp (Algebra.IsSchurSplit.isSchurSplit S)).2
  · have : IsSimpleModule A (A ⧸ 𝔪) := h𝔪
    obtain ⟨S, ⟨e⟩⟩ := IsSemisimpleRing.exists_linearEquiv_ideal_of_isSimpleModule A (A ⧸ 𝔪)
    have : IsSimpleModule A S := IsSimpleModule.congr e.symm
    have hfin := h S inferInstance
    have hS : Module.IsSchurSplit k A S :=
      (IsSimpleModule.isSchurSplit_iff_finite_and_finrank_end_eq_one (k := k) (A := A)
        (V := S)).mpr ⟨Module.finite_of_finrank_pos (by omega), hfin⟩
    exact hS.congr e.symm

namespace MonoidAlgebra

/-- For a group $G$ whose order is invertible in a field $k$, $k[G]$ is Schur-split over $k$
if and only if $k[G]$ admits a `TauCeti.SplitWedderburnAlgebraPresentation`. -/
theorem isSchurSplit_iff_nonempty_splitWedderburnAlgebraPresentation {k : Type u} {G : Type v}
    [Field k] [Group G] (hG : IsUnit (Nat.card G : k)) :
    Algebra.IsSchurSplit k k[G] ↔ Nonempty (TauCeti.SplitWedderburnAlgebraPresentation k k[G]) := by
  have : NeZero (Nat.card G : k) := ⟨hG.ne_zero⟩
  exact IsSemisimpleRing.isSchurSplit_iff_nonempty_splitWedderburnAlgebraPresentation k k[G]

section AbelianDuality

variable {k : Type u} {G : Type v} [Field k] [CommGroup G] [Finite G]

private theorem degree_eq_one_of_commRing {A : Type*} [CommRing A] [Algebra k A]
    (P : TauCeti.SplitWedderburnAlgebraPresentation k A) (i : Fin P.blockCount) :
    P.degree i = 1 := by
  have hpos : 0 < P.degree i := NeZero.pos (P.degree i)
  by_contra hne
  let i0 : Fin (P.degree i) := ⟨0, hpos⟩
  let i1 : Fin (P.degree i) := ⟨1, by omega⟩
  have h01 : i1 ≠ i0 := by simp [i0, i1]
  let m01 := Pi.single (M := fun j ↦ Matrix (Fin (P.degree j)) (Fin (P.degree j)) k) i
    (Matrix.single i0 i1 (1 : k))
  let m10 := Pi.single (M := fun j ↦ Matrix (Fin (P.degree j)) (Fin (P.degree j)) k) i
    (Matrix.single i1 i0 (1 : k))
  have hcomm : m01 * m10 = m10 * m01 :=
    P.equiv.symm.injective (by rw [map_mul, map_mul, mul_comm])
  have hval := congrFun (congrFun (congrFun hcomm i) i0) i0
  simp only [m01, m10, Pi.mul_apply, Pi.single_eq_same, Matrix.single_mul_single_same] at hval
  simp [Matrix.single, h01] at hval

/-- For a finite abelian group $G$ over a field $k$ with $|G| \in k^\times$ and $k[G]$ Schur-split,
the group of linear characters $G \to k^\times$ has exact cardinality $|G|$. -/
theorem card_monoidHom_units_eq_card (hG : IsUnit (Nat.card G : k)) [Algebra.IsSchurSplit k k[G]] :
    Nat.card (G →* kˣ) = Nat.card G := by
  classical
  cases nonempty_fintype G
  have : NeZero (Nat.card G : k) := ⟨hG.ne_zero⟩
  obtain ⟨P⟩ := (isSchurSplit_iff_nonempty_splitWedderburnAlgebraPresentation hG).mp inferInstance
  have hdeg : ∀ i, P.degree i = 1 := degree_eq_one_of_commRing P
  have hblock : P.blockCount = Nat.card G := by
    have hfr := P.equiv.toLinearEquiv.finrank_eq
    rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis G k), ← Nat.card_eq_fintype_card,
      Module.finrank_pi_fintype] at hfr
    have hsum : (∑ i : Fin P.blockCount,
        Module.finrank k (Matrix (Fin (P.degree i)) (Fin (P.degree i)) k)) = P.blockCount := by
      simp [Module.finrank_matrix, hdeg]
    omega
  have hclasses : Nat.card (TauCeti.SimpleSubmoduleClasses k[G] k[G]) = Nat.card G := by
    rw [RingEquiv.card_simpleSubmoduleClasses_eq_of_pi P.equiv.toRingEquiv, Nat.card_fin, hblock]
  have hsimple : ∀ χ : G →* kˣ,
      IsSimpleModule k[G] (Representation.ofLinearCharacter χ).asModule :=
    fun χ ↦ (Representation.irreducible_iff_isSimpleModule_asModule _).mp
      (Representation.isIrreducible_of_finrank_eq_one _ (Module.finrank_self k))
  let Φ : (G →* kˣ) → TauCeti.SimpleSubmoduleClasses k[G] k[G] := fun χ ↦
    have := hsimple χ
    TauCeti.simpleModuleClass k[G] (Representation.ofLinearCharacter χ).asModule
  have hbij : Function.Bijective Φ := by
    refine ⟨fun χ₁ χ₂ hEq ↦ ?_, TauCeti.SimpleSubmoduleClasses.ind fun I hI ↦ ?_⟩
    · have := hsimple χ₁; have := hsimple χ₂
      obtain ⟨e⟩ := TauCeti.simpleModuleClass_eq_iff.mp hEq
      ext g
      simpa [Representation.char_ofLinearCharacter] using
        congrFun (Representation.char_iso (TauCeti.Representation.equivOfAsModuleLinearEquiv e)) g
    · have : IsSimpleModule k[G] I := hI
      have : FiniteDimensional k I :=
        Algebra.IsSchurSplit.finiteDimensional_of_isMulCommutative (k := k) (A := k[G]) I
      let ρ := Representation.ofModule' (k := k) (G := G) I
      have h1 : Module.finrank k I = 1 :=
        Algebra.IsSchurSplit.finrank_eq_one_of_isMulCommutative (k := k) (A := k[G]) I
      obtain ⟨χ, ⟨f⟩⟩ := (Representation.finrank_eq_one_iff_exists_equiv_ofLinearCharacter ρ).mp h1
      have := hsimple χ
      let eI : (Representation.ofLinearCharacter χ).asModule ≃ₗ[k[G]] I :=
        (TauCeti.Representation.asModuleLinearEquivOfEquiv f.symm).trans
          (TauCeti.Representation.ofModule'AsModuleEquiv I)
      exact ⟨χ, (TauCeti.simpleModuleClass_eq_mk_iff I).mpr ⟨eI⟩⟩
  exact (Nat.card_congr (Equiv.ofBijective Φ hbij)).trans hclasses

/-- For a finite abelian group $G$ over a field $k$ with $|G| \in k^\times$ and $k[G]$ Schur-split,
the linear characters $G \to k^\times$ separate all group elements: $\bigcap_\chi \ker \chi = 1$. -/
theorem iInf_ker_monoidHom_units (hG : IsUnit (Nat.card G : k)) [Algebra.IsSchurSplit k k[G]] :
    (⨅ χ : G →* kˣ, χ.ker) = ⊥ := by
  refine eq_bot_iff.mpr fun g hg ↦ Subgroup.mem_bot.mpr ?_
  let H : Subgroup G := Subgroup.zpowers g
  have : H.Normal := ⟨fun x hx y ↦ by simpa [mul_comm, mul_left_comm] using hx⟩
  have hlag : Nat.card H * Nat.card (G ⧸ H) = Nat.card G := Subgroup.card_mul_index H
  have hQH : IsUnit (Nat.card (G ⧸ H) : k) :=
    isUnit_of_mul_isUnit_right (x := (Nat.card H : k)) (by rwa [← Nat.cast_mul, hlag])
  have hcardQ : Nat.card ((G ⧸ H) →* kˣ) = Nat.card (G ⧸ H) := card_monoidHom_units_eq_card hQH
  let liftEquiv : ((G ⧸ H) →* kˣ) ≃ (G →* kˣ) :=
    { toFun := fun ψ ↦ ψ.comp (QuotientGroup.mk' H)
      invFun := fun χ ↦ QuotientGroup.lift H χ
        (Subgroup.zpowers_le.mpr (Subgroup.mem_iInf.mp hg χ))
      left_inv := fun ψ ↦ MonoidHom.ext fun x ↦ QuotientGroup.induction_on x fun _ ↦ rfl
      right_inv := fun χ ↦ MonoidHom.ext fun _ ↦ rfl }
  have hEq : Nat.card (G ⧸ H) = Nat.card G :=
    hcardQ.symm.trans ((Nat.card_congr liftEquiv).trans (card_monoidHom_units_eq_card hG))
  have hH1 : Nat.card H = 1 := by nlinarith [hlag, hEq, Nat.card_pos (α := G)]
  exact Subgroup.mem_bot.mp (Subgroup.card_eq_one.mp hH1 ▸ Subgroup.mem_zpowers g)

end AbelianDuality

end MonoidAlgebra

/-! ### 2. Central Field-Extension Permanence for Schur-Split Algebras -/

section CentralFieldExtension

variable {k : Type u} {L : Type u'} {A : Type v} [Field k] [Field L] [Algebra k L] [Ring A]
  [Algebra k A]

private theorem one_tmul_injective {M : Type*} [AddCommGroup M] [Module k M] :
    Function.Injective fun m : M ↦ (1 : L) ⊗ₜ[k] m := by
  let f : M →ₗ[k] L ⊗[k] M :=
    (Algebra.linearMap k L).rTensor M ∘ₗ (TensorProduct.lid k M).symm.toLinearMap
  have hf : Function.Injective f :=
    (Module.Flat.rTensor_preserves_injective_linearMap (M := M) (Algebra.linearMap k L)
      (RingHom.injective (algebraMap k L))).comp (TensorProduct.lid k M).symm.injective
  exact fun _ _ hxy ↦ hf (by simpa [f] using hxy)

namespace Algebra.IsSchurSplit

attribute [local instance low] TauCeti.CentralBaseChange.module

/-- Scalar extension along a field extension $L / k$ preserves `Module.IsSchurSplit` under
`TauCeti.CentralBaseChange.module`. -/
theorem isSchurSplit_centralBaseChange {S : Type w} [AddCommGroup S] [Module k S] [Module A S]
    [IsScalarTower k A S] [FiniteDimensional k S] (hS : Module.IsSchurSplit k A S) :
    Module.IsSchurSplit L (L ⊗[k] A) (L ⊗[k] S) := by
  have := hS.nontrivial
  let φ : A →ₗ[k] Module.End k S := (Algebra.lsmul k k S : A →ₐ[k] Module.End k S).toLinearMap
  have hφ : Function.Surjective (φ.lTensor L) :=
    (Module.FaithfullyFlat.lTensor_surjective_iff_surjective k L φ).mpr hS.lsmul_surjective
  refine Module.isSchurSplit_iff_lsmul_surjective.mpr fun T ↦ ?_
  obtain ⟨u, hu⟩ := hφ ((LinearMap.baseChangeTensorHomEquiv (R := k) (A := L) (M := S)
    (N := S)).symm T)
  refine ⟨u, LinearMap.ext fun z ↦ ?_⟩
  have hu' : LinearMap.baseChangeTensorHomEquiv (R := k) (A := L) (M := S) (N := S)
      (φ.lTensor L u) = T := by rw [hu, LinearEquiv.apply_symm_apply]
  rw [← hu']; clear hu hu' T
  induction u using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul c a =>
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul d s => simp [φ, smul_eq_mul, TensorProduct.smul_tmul']

/-- Two simple left $A$-modules over a finite-dimensional $k$-algebra become isomorphic over
$L \otimes_k A$ if and only if they are already isomorphic over $A$. -/
theorem nonempty_centralBaseChange_linearEquiv_iff [Module.Finite k A] {S₁ S₂ : Type w}
    [AddCommGroup S₁] [Module k S₁] [Module A S₁] [IsScalarTower k A S₁] [IsSimpleModule A S₁]
    [AddCommGroup S₂] [Module k S₂] [Module A S₂] [IsScalarTower k A S₂] [IsSimpleModule A S₂] :
    Nonempty ((L ⊗[k] S₁) ≃ₗ[L ⊗[k] A] (L ⊗[k] S₂)) ↔ Nonempty (S₁ ≃ₗ[A] S₂) := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨e⟩ ↦ ⟨TauCeti.CentralBaseChange.congr L e⟩⟩
  have : IsNoetherianRing A := isNoetherian_of_tower k (inferInstance : IsNoetherian k A)
  obtain ⟨𝔪, _, ⟨f₀⟩⟩ := exists_quotient_linearEquiv_of_isSimpleModule (A := A) S₁
  have : Module.Finite A S₁ := Module.Finite.equiv f₀
  have : Module.FinitePresentation A S₁ := Module.finitePresentation_of_finite A S₁
  have : Nontrivial S₁ := IsSimpleModule.nontrivial A S₁
  have he0 : (e : L ⊗[k] S₁ →ₗ[L ⊗[k] A] L ⊗[k] S₂) ≠ 0 := by
    obtain ⟨s, hs⟩ := exists_ne (0 : S₁)
    intro h0
    have h1 : e ((1 : L) ⊗ₜ[k] s) = 0 := by simpa using LinearMap.congr_fun h0 ((1 : L) ⊗ₜ[k] s)
    have htmul : (1 : L) ⊗ₜ[k] s = (1 : L) ⊗ₜ[k] (0 : S₁) := by
      simpa using e.injective (h1.trans (map_zero e).symm)
    exact hs (one_tmul_injective (k := k) (L := L) htmul)
  have hhom : (TauCeti.CentralBaseChange.homEquiv k L A S₁ S₂).symm e.toLinearMap ≠ 0 :=
    fun h ↦ he0 ((TauCeti.CentralBaseChange.homEquiv k L A S₁ S₂).symm.injective
      (h.trans (map_zero _).symm))
  obtain ⟨f, hf⟩ : ∃ f : S₁ →ₗ[A] S₂, f ≠ 0 := by
    by_contra! hall; have := subsingleton_of_forall_eq 0 hall; exact hhom (Subsingleton.elim _ _)
  have hker : LinearMap.ker f = ⊥ :=
    (eq_bot_or_eq_top (LinearMap.ker f)).resolve_right (LinearMap.ker_eq_top.not.mpr hf)
  have hran : LinearMap.range f = ⊤ :=
    (eq_bot_or_eq_top (LinearMap.range f)).resolve_left (LinearMap.range_eq_bot.not.mpr hf)
  exact ⟨LinearEquiv.ofBijective f ⟨LinearMap.ker_eq_bot.mp hker, LinearMap.range_eq_top.mp hran⟩⟩

private theorem exists_quotient_of_hom_ne_zero [Module.Finite k A] [IsSchurSplit k A]
    {T : Type*} [AddCommGroup T] [Module (L ⊗[k] A) T] [IsSimpleModule (L ⊗[k] A) T] :
    ∀ (n : ℕ) (M : Type v) [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
      [FiniteDimensional k M], Module.finrank k M = n →
      ∀ ψ : L ⊗[k] M →ₗ[L ⊗[k] A] T, ψ ≠ 0 →
        ∃ (𝔪 : Ideal A) (_ : IsSimpleModule A (A ⧸ 𝔪)),
          Nonempty ((L ⊗[k] (A ⧸ 𝔪)) ≃ₗ[L ⊗[k] A] T) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro M _ _ _ _ _ hfin ψ hψ
    have : Nontrivial M := by
      by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub; exact hψ (Subsingleton.elim _ _)
    by_cases hM : IsSimpleModule A M
    · obtain ⟨𝔪, h𝔪, ⟨e⟩⟩ := exists_quotient_linearEquiv_of_isSimpleModule (A := A) M
      have : IsSimpleModule A (A ⧸ 𝔪) := h𝔪
      have : FiniteDimensional k (A ⧸ 𝔪) := finiteDimensional_of_isSimpleModule (k := k) (A := A) _
      have := (isSchurSplit_centralBaseChange (L := L)
        (IsSchurSplit.isSchurSplit_quotient (k := k) 𝔪 h𝔪)).isSimpleModule
      let ψ' : L ⊗[k] (A ⧸ 𝔪) →ₗ[L ⊗[k] A] T :=
        ψ ∘ₗ (TauCeti.CentralBaseChange.congr L e).toLinearMap
      have hψ' : ψ' ≠ 0 := fun h0 ↦ hψ <| LinearMap.ext fun z ↦ by
        simpa [ψ'] using LinearMap.congr_fun h0 ((TauCeti.CentralBaseChange.congr L e).symm z)
      have hker : LinearMap.ker ψ' = ⊥ :=
        (eq_bot_or_eq_top (LinearMap.ker ψ')).resolve_right (LinearMap.ker_eq_top.not.mpr hψ')
      have hran : LinearMap.range ψ' = ⊤ :=
        (eq_bot_or_eq_top (LinearMap.range ψ')).resolve_left (LinearMap.range_eq_bot.not.mpr hψ')
      exact ⟨𝔪, h𝔪, ⟨LinearEquiv.ofBijective ψ'
        ⟨LinearMap.ker_eq_bot.mp hker, LinearMap.range_eq_top.mp hran⟩⟩⟩
    · have hexists : ¬ ∀ N : Submodule A M, N = ⊥ ∨ N = ⊤ := fun hall ↦
        hM ((isSimpleModule_iff A M).mpr ⟨hall⟩)
      push Not at hexists
      obtain ⟨N, hNbot, hNtop⟩ := hexists
      let Nk : Submodule k M := N.restrictScalars k
      have hNk_ne_bot : Nk ≠ ⊥ := fun h ↦ hNbot (Submodule.ext fun x ↦ Submodule.ext_iff.mp h x)
      have hNk_ne_top : Nk ≠ ⊤ := fun h ↦ hNtop (Submodule.ext fun x ↦ Submodule.ext_iff.mp h x)
      have : FiniteDimensional k N := show FiniteDimensional k Nk from inferInstance
      have hltN : Module.finrank k N < n := hfin ▸ Submodule.finrank_lt hNk_ne_top
      have hposN : 0 < Module.finrank k Nk :=
        have := Submodule.nontrivial_iff_ne_bot.mpr hNk_ne_bot; Module.finrank_pos
      have hsumQ := Submodule.finrank_quotient_add_finrank Nk
      have hltQ : Module.finrank k (M ⧸ N) < n := by change Module.finrank k (M ⧸ Nk) < n; omega
      by_cases hcomp : ψ ∘ₗ TauCeti.CentralBaseChange.map (A := k) L N.subtype = 0
      · have hexactk : Function.Exact Nk.subtype Nk.mkQ := fun x ↦ by
          simp [Submodule.Quotient.mk_eq_zero]
        have hexact : Function.Exact (TauCeti.CentralBaseChange.map (A := k) L N.subtype)
            (TauCeti.CentralBaseChange.map (A := k) L N.mkQ) := by
          rw [TauCeti.CentralBaseChange.coe_map, TauCeti.CentralBaseChange.coe_map]
          exact lTensor_exact L hexactk (Submodule.mkQ_surjective _)
        have hker_le : LinearMap.ker (TauCeti.CentralBaseChange.map (A := k) L N.mkQ) ≤
            LinearMap.ker ψ := by
          rw [hexact.linearMap_ker_eq, LinearMap.range_le_ker_iff]; exact hcomp
        have hsurjQ : Function.Surjective (TauCeti.CentralBaseChange.map (A := k) L N.mkQ) :=
          TauCeti.CentralBaseChange.map_surjective L (Submodule.mkQ_surjective N)
        let eQ := (TauCeti.CentralBaseChange.map (A := k) L N.mkQ).quotKerEquivOfSurjective hsurjQ
        let ψQ : L ⊗[k] (M ⧸ N) →ₗ[L ⊗[k] A] T := Submodule.liftQ _ ψ hker_le ∘ₗ eQ.symm.toLinearMap
        have hψQ_comp : ψQ ∘ₗ TauCeti.CentralBaseChange.map (A := k) L N.mkQ = ψ :=
          LinearMap.ext fun z ↦ by
            have hz : eQ.symm (TauCeti.CentralBaseChange.map (A := k) L N.mkQ z) =
                Submodule.Quotient.mk z := eQ.injective (by simp [eQ])
            simp [ψQ, hz]
        have hψQ : ψQ ≠ 0 := fun h0 ↦ hψ (by rw [← hψQ_comp, h0, LinearMap.zero_comp])
        exact ih (Module.finrank k (M ⧸ N)) hltQ (M ⧸ N) rfl ψQ hψQ
      · exact ih (Module.finrank k N) hltN N rfl
          (ψ ∘ₗ TauCeti.CentralBaseChange.map (A := k) L N.subtype) hcomp

/-- Over a finite-dimensional Schur-split $k$-algebra $A$, any simple left $(L \otimes_k A)$-module
is isomorphic to $L \otimes_k (A / \mathfrak{m})$ for a simple quotient $A / \mathfrak{m}$, unique
up to $A$-linear isomorphism. -/
theorem exists_centralBaseChange_linearEquiv_of_isSimpleModule [Module.Finite k A]
    [IsSchurSplit k A] (T : Type w) [AddCommGroup T] [Module (L ⊗[k] A) T]
    [IsSimpleModule (L ⊗[k] A) T] :
    ∃ (𝔪 : Ideal A) (_ : IsSimpleModule A (A ⧸ 𝔪)),
      Nonempty ((L ⊗[k] (A ⧸ 𝔪)) ≃ₗ[L ⊗[k] A] T) := by
  have := IsSimpleModule.nontrivial (L ⊗[k] A) T
  obtain ⟨t, ht⟩ := exists_ne (0 : T)
  let eval0 : (Fin 1 → L ⊗[k] A) →ₗ[L ⊗[k] A] T :=
    LinearMap.toSpanSingleton (L ⊗[k] A) T t ∘ₗ LinearMap.proj (0 : Fin 1)
  let regToT : L ⊗[k] (Fin 1 → A) →ₗ[L ⊗[k] A] T :=
    eval0 ∘ₗ (TauCeti.CentralBaseChange.piRight k L A (Fin 1)).toLinearMap
  have hne : regToT ≠ 0 := fun h0 ↦ ht <| by
    have h1 := LinearMap.congr_fun h0 ((1 : L) ⊗ₜ[k] fun _ : Fin 1 ↦ (1 : A))
    simpa [regToT, eval0, ← Algebra.TensorProduct.one_def] using h1
  exact exists_quotient_of_hom_ne_zero (k := k) (L := L) (A := A)
    (Module.finrank k (Fin 1 → A)) (Fin 1 → A) rfl regToT hne

/-- Scalar extension along any field extension $L / k$ preserves `Algebra.IsSchurSplit` for
finite-dimensional $k$-algebras. -/
instance tensorProduct_left [Module.Finite k A] [IsSchurSplit k A] :
    IsSchurSplit L (L ⊗[k] A) where
  isSchurSplit_quotient 𝔫 h𝔫 := by
    have : IsSimpleModule (L ⊗[k] A) ((L ⊗[k] A) ⧸ 𝔫) := h𝔫
    obtain ⟨𝔪, h𝔪, ⟨e⟩⟩ :=
      exists_centralBaseChange_linearEquiv_of_isSimpleModule (k := k) (L := L) (A := A)
        ((L ⊗[k] A) ⧸ 𝔫)
    have : IsSimpleModule A (A ⧸ 𝔪) := h𝔪
    have : FiniteDimensional k (A ⧸ 𝔪) := finiteDimensional_of_isSimpleModule (k := k) (A := A) _
    exact (isSchurSplit_centralBaseChange
      (IsSchurSplit.isSchurSplit_quotient (k := k) 𝔪 h𝔪)).congr e

end Algebra.IsSchurSplit

/-! ### Jacobson Radical, Projective Covers, and Block Idempotents under Base Change -/

section JacobsonAndBlocks

attribute [local instance low] TauCeti.CentralBaseChange.module

private theorem idealMap_includeRight_eq_range (I : Ideal A) :
    ((Ideal.map (Algebra.TensorProduct.includeRight : A →ₐ[k] L ⊗[k] A).toRingHom I).restrictScalars
      L : Submodule L (L ⊗[k] A)) =
      LinearMap.range ((I.subtype.restrictScalars k).baseChange L) := by
  let R : Submodule L (L ⊗[k] A) := LinearMap.range ((I.subtype.restrictScalars k).baseChange L)
  let R_ideal : Ideal (L ⊗[k] A) :=
    { R.toAddSubmonoid with
      smul_mem' := fun u z hz ↦ by
        obtain ⟨w, rfl⟩ := hz
        induction u using TensorProduct.inductionOn with
        | add x y hx hy => rw [smul_eq_mul, add_mul]; exact R.add_mem hx hy
        | tmul c a =>
          induction w using TensorProduct.inductionOn with
          | add x y hx hy => rw [map_add, smul_eq_mul, mul_add]; exact R.add_mem hx hy
          | tmul d x =>
            exact ⟨(c * d) ⊗ₜ ⟨a * x.val, I.mul_mem_left a x.property⟩, by
              simp [Algebra.TensorProduct.tmul_mul_tmul]⟩ }
  refine le_antisymm ?_ ?_
  · change Ideal.map (Algebra.TensorProduct.includeRight : A →ₐ[k] L ⊗[k] A).toRingHom I ≤ R_ideal
    exact Ideal.map_le_iff_le_comap.mpr fun x hx ↦ ⟨(1 : L) ⊗ₜ ⟨x, hx⟩, rfl⟩
  rintro z ⟨w, rfl⟩
  induction w using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | tmul c x =>
    change c ⊗ₜ[k] x.val ∈
      Ideal.map (Algebra.TensorProduct.includeRight : A →ₐ[k] L ⊗[k] A).toRingHom I
    rw [show c ⊗ₜ[k] x.val = (c ⊗ₜ[k] (1 : A)) * ((1 : L) ⊗ₜ[k] x.val) by
      simp [Algebra.TensorProduct.tmul_mul_tmul]]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ x.property)

private theorem isTwoSided_idealMap_includeRight (I : Ideal A) [I.IsTwoSided] :
    (Ideal.map (Algebra.TensorProduct.includeRight : A →ₐ[k] L ⊗[k] A).toRingHom I).IsTwoSided := by
  refine ⟨fun {b} a hb ↦ ?_⟩
  have hb' : b ∈ LinearMap.range ((I.subtype.restrictScalars k).baseChange L) := by
    rw [← idealMap_includeRight_eq_range (k := k) (L := L) I]; exact hb
  change b * a ∈
    ((Ideal.map (Algebra.TensorProduct.includeRight : A →ₐ[k] L ⊗[k] A).toRingHom I).restrictScalars
      L : Submodule L (L ⊗[k] A))
  rw [idealMap_includeRight_eq_range]
  obtain ⟨w, rfl⟩ := hb'; clear hb
  induction w using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, add_mul]; exact Submodule.add_mem _ hx hy
  | tmul c x =>
    induction a using TensorProduct.inductionOn with
    | add u v hu hv => rw [mul_add]; exact Submodule.add_mem _ hu hv
    | tmul d y =>
      exact ⟨(c * d) ⊗ₜ ⟨x.val * y, Ideal.mul_mem_right y I x.property⟩, by
        simp [Algebra.TensorProduct.tmul_mul_tmul]⟩

private theorem idealMap_includeRight_pow_le (I : Ideal A) :
    ∀ n : ℕ,
      Ideal.map (Algebra.TensorProduct.includeRight : A →ₐ[k] L ⊗[k] A).toRingHom I ^ n ≤
        Ideal.map (Algebra.TensorProduct.includeRight : A →ₐ[k] L ⊗[k] A).toRingHom (I ^ n)
  | 0 => by
    rw [Submodule.pow_zero, Submodule.pow_zero, Ideal.one_eq_top, Ideal.one_eq_top, top_le_iff,
      Ideal.eq_top_iff_one,
      ← map_one (Algebra.TensorProduct.includeRight : A →ₐ[k] L ⊗[k] A).toRingHom]
    exact Ideal.mem_map_of_mem _ Submodule.mem_top
  | n + 1 => by
    rw [Submodule.pow_succ, Submodule.pow_succ]
    refine (Ideal.mul_mono_left (idealMap_includeRight_pow_le I n)).trans ?_
    refine Ideal.mul_le.mpr fun x hx y hy ↦ ?_
    have hx' : x ∈ LinearMap.range (((I ^ n).subtype.restrictScalars k).baseChange L) := by
      rw [← idealMap_includeRight_eq_range (k := k) (L := L) (I ^ n)]; exact hx
    have hy' : y ∈ LinearMap.range ((I.subtype.restrictScalars k).baseChange L) := by
      rw [← idealMap_includeRight_eq_range (k := k) (L := L) I]; exact hy
    change x * y ∈
      ((Ideal.map (Algebra.TensorProduct.includeRight : A →ₐ[k] L ⊗[k] A).toRingHom
        (I ^ n * I)).restrictScalars L : Submodule L (L ⊗[k] A))
    rw [idealMap_includeRight_eq_range]
    obtain ⟨u, rfl⟩ := hx'; obtain ⟨v, rfl⟩ := hy'; clear hx hy
    induction u using TensorProduct.inductionOn with
    | add p q hp hq => rw [map_add, add_mul]; exact Submodule.add_mem _ hp hq
    | tmul c p =>
      induction v using TensorProduct.inductionOn with
      | add r s hr hs => rw [map_add, mul_add]; exact Submodule.add_mem _ hr hs
      | tmul d q =>
        exact ⟨(c * d) ⊗ₜ ⟨p.val * q.val, Ideal.mul_mem_mul p.property q.property⟩, by
          simp [Algebra.TensorProduct.tmul_mul_tmul]⟩

private theorem le_jacobson_of_isNilpotent {R : Type*} [Ring R] {I : Ideal R}
    (hI : IsNilpotent I) : I ≤ Ring.jacobson R := by
  have hsup : TauCeti.IsSuperfluous (I : Submodule R R) :=
    (TauCeti.isSuperfluous_smul_top_of_isNilpotent (M := R) hI).mono fun x hx ↦ by
      rw [show x = x • (1 : R) from (mul_one x).symm]
      exact Submodule.smul_mem_smul hx trivial
  refine le_sInf fun m hm ↦ ?_
  by_contra hIm
  exact hm.1 (hsup.eq_top_of_sup_eq_top (sup_comm I m ▸ hm.2 (m ⊔ I)
    (lt_of_le_of_ne le_sup_left fun h ↦ hIm (le_sup_right.trans_eq h.symm))))

private noncomputable def tensorPiMatrixAlgEquiv {n : ℕ} (d : Fin n → ℕ) :
    L ⊗[k] (∀ i : Fin n, Matrix (Fin (d i)) (Fin (d i)) k) ≃ₐ[L]
      ∀ i : Fin n, Matrix (Fin (d i)) (Fin (d i)) L := by
  let mapMat : (∀ i : Fin n, Matrix (Fin (d i)) (Fin (d i)) k) →ₐ[k]
      ∀ i : Fin n, Matrix (Fin (d i)) (Fin (d i)) L :=
    AlgHom.pi fun i ↦ (Algebra.ofId k L).mapMatrix.comp (Pi.evalAlgHom k _ i)
  let ψL : L ⊗[k] (∀ i : Fin n, Matrix (Fin (d i)) (Fin (d i)) k) →ₐ[L]
      ∀ i : Fin n, Matrix (Fin (d i)) (Fin (d i)) L :=
    Algebra.TensorProduct.lift
      (Algebra.ofId L (∀ i : Fin n, Matrix (Fin (d i)) (Fin (d i)) L)) mapMat
      fun c x ↦ by
        rw [Algebra.ofId_apply]
        exact Algebra.commute_algebraMap_left c (mapMat x)
  have hψL_tmul (c : L) (X : ∀ i : Fin n, Matrix (Fin (d i)) (Fin (d i)) k) :
      ψL (c ⊗ₜ[k] X) = c • mapMat X := by
    simp [ψL, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]
  have hsurj : Function.Surjective ψL := fun M ↦ by
    let entry (j : Fin n) (u v : Fin (d j)) : L := M j u v
    refine ⟨∑ i : Fin n, ∑ r : Fin (d i), ∑ s : Fin (d i),
      entry i r s ⊗ₜ[k] Pi.single i (Matrix.single r s 1), ?_⟩
    funext i
    simp only [map_sum, hψL_tmul, Finset.sum_apply, Pi.smul_apply, mapMat, AlgHom.pi_apply,
      AlgHom.comp_apply, Pi.evalAlgHom_apply]
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj.symm]) (by simp)]
    simp only [Pi.single_eq_same]
    ext r s
    simp only [Matrix.sum_apply, Matrix.smul_apply, AlgHom.mapMatrix_apply, Matrix.map_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single r (fun r' _ hr' ↦ by simp [Matrix.single, hr']) (by simp),
      Finset.sum_eq_single s (fun s' _ hs' ↦ by simp [Matrix.single, hs']) (by simp)]
    simp [Matrix.single, entry]
  have hdim : Module.finrank L (L ⊗[k] (∀ i : Fin n, Matrix (Fin (d i)) (Fin (d i)) k)) =
      Module.finrank L (∀ i : Fin n, Matrix (Fin (d i)) (Fin (d i)) L) := by
    rw [Module.finrank_tensorProduct, Module.finrank_self, one_mul, Module.finrank_pi_fintype,
      Module.finrank_pi_fintype]
    simp [Module.finrank_matrix]
  exact AlgEquiv.ofBijective ψL
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := ψL.toLinearMap) hdim).mpr
      hsurj, hsurj⟩

/-- Over a finite-dimensional Schur-split $k$-algebra $A$, the extended ideal
$L \cdot J(A) \subseteq L \otimes_k A$ equals the Jacobson radical $J(L \otimes_k A)$. -/
theorem Algebra.IsSchurSplit.map_jacobson_includeRight [Module.Finite k A]
    [Algebra.IsSchurSplit k A] :
    Ideal.map (Algebra.TensorProduct.includeRight : A →ₐ[k] L ⊗[k] A).toRingHom (Ring.jacobson A) =
      Ring.jacobson (L ⊗[k] A) := by
  let J := Ring.jacobson A
  let JL := Ideal.map (Algebra.TensorProduct.includeRight : A →ₐ[k] L ⊗[k] A).toRingHom J
  have : JL.IsTwoSided := isTwoSided_idealMap_includeRight J
  have : IsArtinianRing A := isArtinian_of_tower k inferInstance
  have hnilJL : IsNilpotent JL := by
    obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson A
    refine ⟨n, eq_bot_iff.mpr ((idealMap_includeRight_pow_le (k := k) (L := L) J n).trans ?_)⟩
    rw [hn, Submodule.zero_eq_bot, Ideal.map_bot]
  refine le_antisymm (le_jacobson_of_isNilpotent hnilJL) ?_
  let π : L ⊗[k] A →ₐ[k] L ⊗[k] (A ⧸ J) :=
    Algebra.TensorProduct.map (AlgHom.id k L) (Ideal.Quotient.mkₐ k J)
  have hπsurj : Function.Surjective π.toRingHom :=
    Algebra.TensorProduct.map_surjective (AlgHom.id k L) (Ideal.Quotient.mkₐ k J)
      Function.surjective_id Ideal.Quotient.mk_surjective
  have hπker : RingHom.ker π.toRingHom = JL := by
    ext z
    let qk : A →ₗ[k] A ⧸ J := (Submodule.mkQ J).restrictScalars k
    have hexactk : Function.Exact (J.subtype.restrictScalars k) qk := fun x ↦ by
      simp [qk, Ideal.Quotient.eq_zero_iff_mem]
    have hexact : Function.Exact ((J.subtype.restrictScalars k).baseChange L) (qk.baseChange L) :=
      fun w ↦ by
        simpa only [← LinearMap.baseChange_eq_lTensor] using
          lTensor_exact L hexactk (Submodule.mkQ_surjective J) w
    have hcoe : ∀ w, π w = qk.baseChange L w := fun w ↦ by
      induction w using TensorProduct.inductionOn with
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | tmul c a => rfl
    change π z = 0 ↔ z ∈ (JL.restrictScalars L : Submodule L (L ⊗[k] A))
    rw [hcoe z, ← LinearMap.mem_ker, hexact.linearMap_ker_eq, ← idealMap_includeRight_eq_range]
  let qEquiv : ((L ⊗[k] A) ⧸ JL) ≃+* (L ⊗[k] (A ⧸ J)) :=
    (Ideal.quotEquivOfEq hπker.symm).trans (RingHom.quotientKerEquivOfSurjective hπsurj)
  have : Algebra.IsSchurSplit k (A ⧸ J) :=
    Algebra.IsSchurSplit.of_surjective (Ideal.Quotient.mkₐ k J) Ideal.Quotient.mk_surjective
  obtain ⟨P⟩ := (IsSemisimpleRing.isSchurSplit_iff_nonempty_splitWedderburnAlgebraPresentation
    k (A ⧸ J)).mp inferInstance
  let wEquiv : L ⊗[k] (A ⧸ J) ≃+*
      ∀ i : Fin P.blockCount, Matrix (Fin (P.degree i)) (Fin (P.degree i)) L :=
    ((Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[k] L) P.equiv).toRingEquiv).trans
      (tensorPiMatrixAlgEquiv (k := k) (L := L) P.degree).toRingEquiv
  have : IsSemisimpleRing
      (∀ i : Fin P.blockCount, Matrix (Fin (P.degree i)) (Fin (P.degree i)) L) := inferInstance
  have : IsSemisimpleRing (L ⊗[k] (A ⧸ J)) := wEquiv.symm.isSemisimpleRing
  have : IsSemisimpleRing ((L ⊗[k] A) ⧸ JL) := qEquiv.symm.isSemisimpleRing
  have hjac0 : Ring.jacobson ((L ⊗[k] A) ⧸ JL) = ⊥ := IsSemisimpleRing.jacobson_eq_bot _
  have : RingHomSurjective (Ideal.Quotient.mk JL) := ⟨Ideal.Quotient.mk_surjective⟩
  intro z hz
  have hmk : Ideal.Quotient.mk JL z ∈ Ring.jacobson ((L ⊗[k] A) ⧸ JL) :=
    Ring.map_jacobson_le (Ideal.Quotient.mk JL) ⟨z, hz, rfl⟩
  rwa [hjac0, Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hmk

/-- Central scalar extension along a field extension $L / k$ preserves projective covers of
finitely generated modules over a finite-dimensional Schur-split $k$-algebra $A$. -/
theorem TauCeti.IsProjectiveCover.centralBaseChange [Module.Finite k A] [Algebra.IsSchurSplit k A]
    {P M : Type*} [AddCommGroup P] [Module k P] [Module A P] [IsScalarTower k A P]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] [Module.Finite A M]
    {f : P →ₗ[A] M} (hf : TauCeti.IsProjectiveCover f) :
    TauCeti.IsProjectiveCover (TauCeti.CentralBaseChange.map (A := k) L f) := by
  have : Module.Finite A P := hf.finite
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' A P
  have : Module.Projective A P := hf.projective
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property π LinearMap.id hπ
  have hprojL : Module.Projective (L ⊗[k] A) (L ⊗[k] P) :=
    Module.Projective.of_split (TauCeti.CentralBaseChange.map (A := k) L σ)
      (TauCeti.CentralBaseChange.map (A := k) L π)
      (by rw [← TauCeti.CentralBaseChange.map_comp, hσ, TauCeti.CentralBaseChange.map_id])
  refine ⟨hprojL, TauCeti.CentralBaseChange.map_surjective L hf.surjective, ?_⟩
  have : IsArtinianRing (L ⊗[k] A) := isArtinian_of_tower L inferInstance
  have hnil : IsNilpotent (Ring.jacobson (L ⊗[k] A)) :=
    IsArtinianRing.isNilpotent_jacobson (L ⊗[k] A)
  refine (TauCeti.isSuperfluous_smul_top_of_isNilpotent (M := L ⊗[k] P) hnil).mono ?_
  have hexact : Function.Exact
      (TauCeti.CentralBaseChange.map (A := k) L (LinearMap.ker f).subtype)
      (TauCeti.CentralBaseChange.map (A := k) L f) := by
    rw [TauCeti.CentralBaseChange.coe_map, TauCeti.CentralBaseChange.coe_map]
    exact lTensor_exact L (LinearMap.exact_subtype_ker_map (f.restrictScalars k)) hf.surjective
  rw [hexact.linearMap_ker_eq, LinearMap.range_le_iff_comap, eq_top_iff]
  have : IsArtinianRing A := isArtinian_of_tower k inferInstance
  have : IsSemisimpleModule A (P ⧸ Ring.jacobson A • (⊤ : Submodule A P)) :=
    TauCeti.isSemisimpleModule_quotient_smul_top A (Ring.jacobson A) P
  have hkerJ : LinearMap.ker f ≤ Ring.jacobson A • (⊤ : Submodule A P) := by
    have h2 := IsSemisimpleModule.jacobson_le_ker A A P
      (P ⧸ Ring.jacobson A • (⊤ : Submodule A P)) (Submodule.mkQ _)
    rw [Submodule.ker_mkQ] at h2
    exact hf.ker_le_jacobson.trans h2
  intro z hz; clear hz
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [Submodule.mem_comap, map_add]; exact Submodule.add_mem _ hx hy
  | tmul c x =>
    rw [Submodule.mem_comap, TauCeti.CentralBaseChange.map_tmul]
    change c ⊗ₜ[k] (x : P) ∈ Ring.jacobson (L ⊗[k] A) • (⊤ : Submodule (L ⊗[k] A) (L ⊗[k] P))
    have hxJ : (x : P) ∈ Ring.jacobson A • (⊤ : Submodule A P) := hkerJ x.property
    rw [← Algebra.IsSchurSplit.map_jacobson_includeRight (k := k) (L := L) (A := A)]
    refine Submodule.smul_induction_on (p := fun y ↦ c ⊗ₜ[k] y ∈ _) hxJ
      (fun r hr p _ ↦ ?_) (fun u v hu hv ↦ ?_)
    · rw [show c ⊗ₜ[k] (r • p) = ((1 : L) ⊗ₜ[k] r) • (c ⊗ₜ[k] p) by simp]
      exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ hr) trivial
    · rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ hu hv

namespace Algebra.IsSchurSplit

private theorem isPrimitiveIdempotent_includeRight_of_isPrimitiveIdempotent [Module.Finite k A]
    [IsSchurSplit k A] {e : A} (he : TauCeti.IsPrimitiveIdempotent e) :
    TauCeti.IsPrimitiveIdempotent
      ((Algebra.TensorProduct.includeRight : A →ₐ[k] L ⊗[k] A) e) := by
  have : IsArtinianRing A := isArtinian_of_tower k inferInstance
  have : IsNoetherianRing A := isNoetherian_of_tower k (inferInstance : IsNoetherian k A)
  let P := (Ideal.span {e} : Ideal A)
  let projP : A →ₗ[A] P :=
    { toFun := fun a ↦
        ⟨a * e, (TauCeti.mem_span_singleton_iff_mul_eq_self he.isIdempotentElem).mpr
          (by rw [mul_assoc, he.isIdempotentElem.eq])⟩
      map_add' := fun x y ↦ Subtype.ext (add_mul x y e)
      map_smul' := fun r x ↦ Subtype.ext (mul_assoc r x e) }
  have : Module.Projective A P :=
    Module.Projective.of_split P.subtype projP <| LinearMap.ext fun x ↦
      Subtype.ext ((TauCeti.mem_span_singleton_iff_mul_eq_self he.isIdempotentElem).mp x.property)
  have hPfin : IsFiniteLength A P :=
    isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
  have : IsSimpleModule A (P ⧸ Ring.jacobson A • (⊤ : Submodule A P)) :=
    he.isIndecomposableModule.isSimpleModule_quotient_jacobson_smul_top hPfin
  let S := P ⧸ Ring.jacobson A • (⊤ : Submodule A P)
  have : Nontrivial S := IsSimpleModule.nontrivial A S
  have hcov : TauCeti.IsProjectiveCover (Submodule.mkQ (Ring.jacobson A • (⊤ : Submodule A P))) :=
    TauCeti.isProjectiveCover_of_isSimpleModule_quotient_jacobson_smul_top
      (Submodule.mkQ_surjective _)
  have : FiniteDimensional k S := finiteDimensional_of_isSimpleModule (k := k) (A := A) S
  have : IsSimpleModule (L ⊗[k] A) (L ⊗[k] S) :=
    (isSchurSplit_centralBaseChange (IsSchurSplit.isSchurSplit S)).isSimpleModule
  have hindL : TauCeti.IsIndecomposableModule (L ⊗[k] A) (L ⊗[k] P) :=
    (hcov.centralBaseChange (k := k) (L := L)).isIndecomposableModule
  let eL : L ⊗[k] A := (1 : L) ⊗ₜ[k] e
  have heL : IsIdempotentElem eL := he.isIdempotentElem.map Algebra.TensorProduct.includeRight
  let PL := (Ideal.span {eL} : Ideal (L ⊗[k] A))
  let ιP : L ⊗[k] P →ₗ[k] L ⊗[k] A := (P.subtype.restrictScalars k).lTensor L
  let toPL : L ⊗[k] P →ₗ[L ⊗[k] A] PL :=
    { toFun := fun z ↦
        ⟨ιP z, by
          induction z using TensorProduct.inductionOn with
          | add x y hx hy => rw [map_add]; exact PL.add_mem hx hy
          | tmul c x =>
            have hx_eq := (TauCeti.mem_span_singleton_iff_mul_eq_self he.isIdempotentElem).mp
                x.property
            exact (TauCeti.mem_span_singleton_iff_mul_eq_self heL).mpr
              (by simp [ιP, eL, Algebra.TensorProduct.tmul_mul_tmul, hx_eq])⟩
      map_add' := fun x y ↦ Subtype.ext (map_add ιP x y)
      map_smul' := fun u z ↦ Subtype.ext <| by
        change ιP (u • z) = u * ιP z
        induction u using TensorProduct.inductionOn with
        | add x y hx hy => rw [add_smul, map_add, add_mul, hx, hy]
        | tmul c a =>
          induction z using TensorProduct.inductionOn with
          | add x y hx hy => rw [smul_add, map_add, map_add, mul_add, hx, hy]
          | tmul d x => simp [ιP, Algebra.TensorProduct.tmul_mul_tmul] }
  have hinj : Function.Injective toPL := fun x y hxy ↦
    Module.Flat.lTensor_preserves_injective_linearMap (P.subtype.restrictScalars k)
      Subtype.val_injective (congrArg Subtype.val hxy)
  have hsurj : Function.Surjective toPL := fun ⟨z, hz⟩ ↦ by
    have hze : z * eL = z := (TauCeti.mem_span_singleton_iff_mul_eq_self heL).mp hz
    refine ⟨z • ((1 : L) ⊗ₜ[k] ⟨e, Ideal.mem_span_singleton_self e⟩), Subtype.ext ?_⟩
    have hmap := congrArg Subtype.val
      (toPL.map_smul z ((1 : L) ⊗ₜ[k] ⟨e, Ideal.mem_span_singleton_self e⟩))
    exact hmap.trans (by simpa [toPL, ιP, eL] using hze)
  exact TauCeti.isPrimitiveIdempotent_of_isIndecomposableModule heL
    (hindL.of_linearEquiv (LinearEquiv.ofBijective toPL ⟨hinj, hsurj⟩))

/-- Over a finite-dimensional Schur-split $k$-algebra $A$, `Algebra.TensorProduct.includeRight`
induces an order isomorphism
`TauCeti.centralIdempotents A ≃o TauCeti.centralIdempotents (L ⊗[k] A)`. -/
noncomputable def centralIdempotentsIncludeRightOrderIso [Module.Finite k A] [IsSchurSplit k A] :
    TauCeti.centralIdempotents A ≃o TauCeti.centralIdempotents (L ⊗[k] A) := by
  classical
  let ιR : A →ₐ[k] L ⊗[k] A := Algebra.TensorProduct.includeRight
  have hinj : Function.Injective ιR := fun x y hxy ↦
    one_tmul_injective (k := k) (L := L) (by simpa [ιR] using hxy)
  have hmem : ∀ c : TauCeti.centralIdempotents A,
      ιR c.val ∈ TauCeti.centralIdempotents (L ⊗[k] A) := fun c ↦ by
    rw [TauCeti.mem_centralIdempotents]
    refine ⟨(TauCeti.isIdempotentElem_of_mem_centralIdempotents c.property).map ιR,
      Subring.mem_center_iff.mpr fun z ↦ ?_⟩
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [add_mul, mul_add, hx, hy]
    | tmul d a =>
      simp [ιR, Algebra.TensorProduct.tmul_mul_tmul,
        TauCeti.mul_comm_of_mem_centralIdempotents c.property a]
  have hsurj : ∀ b : TauCeti.centralIdempotents (L ⊗[k] A),
      ∃ c : TauCeti.centralIdempotents A, ιR c.val = b.val := fun b ↦ by
    have : IsArtinianRing A := isArtinian_of_tower k inferInstance
    obtain ⟨n, e, he_comp, he_prim⟩ :=
      TauCeti.exists_completeOrthogonalIdempotents_isPrimitiveIdempotent A
    have hb_idem := TauCeti.isIdempotentElem_of_mem_centralIdempotents b.property
    have hchoice : ∀ i : Fin n, b.val * ιR (e i) = 0 ∨ b.val * ιR (e i) = ιR (e i) := fun i ↦ by
      have hprimL := isPrimitiveIdempotent_includeRight_of_isPrimitiveIdempotent
        (k := k) (L := L) (he_prim i)
      have heL := hprimL.isIdempotentElem
      have hcomm := TauCeti.mul_comm_of_mem_centralIdempotents b.property (ιR (e i))
      have hf : IsIdempotentElem (b.val * ιR (e i)) := by
        rw [IsIdempotentElem, mul_assoc, ← mul_assoc (ιR (e i)), ← hcomm, mul_assoc, heL.eq,
          ← mul_assoc, hb_idem.eq]
      exact hprimL.eq_zero_or_eq hf (by rw [← mul_assoc, ← hcomm, mul_assoc, heL.eq])
        (by rw [mul_assoc, heL.eq])
    let S : Finset (Fin n) := Finset.univ.filter fun i ↦ b.val * ιR (e i) = ιR (e i)
    let c₀ : A := ∑ i ∈ S, e i
    have hιc : ιR c₀ = b.val := by
      calc ιR c₀ = ∑ i ∈ S, ιR (e i) := map_sum ιR e S
        _ = ∑ i : Fin n, b.val * ιR (e i) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rcases hchoice i with h0 | h1
          · have hne : ιR (e i) ≠ 0 := fun h ↦
              (he_prim i).ne_zero (hinj (h.trans (map_zero ιR).symm))
            simp [h0, hne.symm]
          · simp [h1]
        _ = b.val * ιR (∑ i : Fin n, e i) := by rw [map_sum, Finset.mul_sum]
        _ = b.val := by rw [he_comp.complete, map_one, mul_one]
    have hc_mem : c₀ ∈ TauCeti.centralIdempotents A := by
      rw [TauCeti.mem_centralIdempotents]
      refine ⟨hinj (by rw [map_mul, hιc, hb_idem.eq]), Subring.mem_center_iff.mpr fun a ↦ hinj ?_⟩
      rw [map_mul, map_mul, hιc]
      exact (TauCeti.mul_comm_of_mem_centralIdempotents b.property (ιR a)).symm
    exact ⟨⟨c₀, hc_mem⟩, hιc⟩
  exact
    { toEquiv := Equiv.ofBijective (fun c ↦ ⟨ιR c.val, hmem c⟩)
        ⟨fun c₁ c₂ h ↦ Subtype.ext (hinj (congrArg Subtype.val h)),
         fun b ↦ let ⟨c, hc⟩ := hsurj b; ⟨c, Subtype.ext hc⟩⟩
      map_rel_iff' := fun {c₁ c₂} ↦ by
        change ιR c₁.val * ιR c₂.val = ιR c₁.val ↔ c₁.val * c₂.val = c₁.val
        rw [← map_mul, hinj.eq_iff] }

@[simp, grind =]
theorem coe_centralIdempotentsIncludeRightOrderIso_apply [Module.Finite k A] [IsSchurSplit k A]
    (c : TauCeti.centralIdempotents A) :
    (centralIdempotentsIncludeRightOrderIso (k := k) (L := L) (A := A) c : L ⊗[k] A) =
      Algebra.TensorProduct.includeRight c.val := (rfl)

end Algebra.IsSchurSplit

/-- Over a finite-dimensional Schur-split $k$-algebra $A$, `Algebra.TensorProduct.includeRight`
preserves and reflects block idempotents (`Ring.IsBlockIdempotent`). -/
theorem Ring.isBlockIdempotent_includeRight_iff [Module.Finite k A] [Algebra.IsSchurSplit k A]
    (b : A) :
    Ring.IsBlockIdempotent ((Algebra.TensorProduct.includeRight : A →ₐ[k] L ⊗[k] A) b) ↔
      Ring.IsBlockIdempotent b := by
  let iso := Algebra.IsSchurSplit.centralIdempotentsIncludeRightOrderIso (k := k) (L := L) (A := A)
  have hinj : Function.Injective (Algebra.TensorProduct.includeRight : A →ₐ[k] L ⊗[k] A) :=
    fun x y hxy ↦ one_tmul_injective (k := k) (L := L) (by simpa using hxy)
  rw [Ring.isBlockIdempotent_iff_exists_isAtom, Ring.isBlockIdempotent_iff_exists_isAtom]
  refine ⟨fun ⟨hbL, hatomL⟩ ↦ ?_, fun ⟨hb, hatom⟩ ↦
    ⟨(iso ⟨b, hb⟩).property, (iso.isAtom_iff ⟨b, hb⟩).mpr hatom⟩⟩
  let c := iso.symm ⟨_, hbL⟩
  have hc_eq : c.val = b := hinj (congrArg Subtype.val (iso.apply_symm_apply ⟨_, hbL⟩))
  refine ⟨hc_eq ▸ c.property, ?_⟩
  rw [show (⟨b, hc_eq ▸ c.property⟩ : TauCeti.centralIdempotents A) = c from Subtype.ext hc_eq.symm]
  exact (iso.symm.isAtom_iff ⟨_, hbL⟩).mpr hatomL

end JacobsonAndBlocks

end CentralFieldExtension

/-! ### 3. Nontrivial Separation Witnesses over $\mathbb{Q}$ -/

namespace MonoidAlgebra

/-- Every rational symmetric-group algebra $\mathbb{Q}[S_n]$ is Schur-split over $\mathbb{Q}$, as
every simple $\mathbb{Q}[S_n]$-module is isomorphic to a Specht module whose endomorphism algebra is
$\mathbb{Q}$. -/
instance isSchurSplit_rat_perm (n : ℕ) : Algebra.IsSchurSplit ℚ ℚ[Equiv.Perm (Fin n)] where
  isSchurSplit_quotient 𝔪 h𝔪 := by
    have : IsSimpleModule ℚ[Equiv.Perm (Fin n)] (ℚ[Equiv.Perm (Fin n)] ⧸ 𝔪) := h𝔪
    obtain ⟨μ, ⟨e⟩, -⟩ :=
      TauCeti.existsUnique_nonempty_linearEquiv_spechtModule (n := n) (ℚ[Equiv.Perm (Fin n)] ⧸ 𝔪)
    let S := Representation.asModule (TauCeti.spechtModule (R := ℚ) μ).ρ
    have : IsSimpleModule ℚ[Equiv.Perm (Fin n)] S := IsSimpleModule.congr e.symm
    exact ((IsSimpleModule.isSchurSplit_iff_nonempty_algEquiv_end (k := ℚ)
      (A := ℚ[Equiv.Perm (Fin n)]) (V := S)).mpr ⟨(TauCeti.spechtModuleEndAlgEquiv μ).symm⟩).congr
      e.symm

/-- Nonabelian rational witness: $\mathbb{Q}[S_3]$ is Schur-split over $\mathbb{Q}$. -/
theorem isSchurSplit_rat_perm_fin_three : Algebra.IsSchurSplit ℚ ℚ[Equiv.Perm (Fin 3)] :=
  inferInstance

/-- Abelian rational non-splitting witness: $\mathbb{Q}[C_3]$ (`Multiplicative (ZMod 3)`) is **not**
Schur-split over $\mathbb{Q}$, since $\mathbb{Q}^\times$ contains no nontrivial cube root of
unity. -/
theorem not_isSchurSplit_rat_zmod_three :
    ¬ Algebra.IsSchurSplit ℚ ℚ[Multiplicative (ZMod 3)] := by
  intro hSplit
  have hcardG : Nat.card (Multiplicative (ZMod 3)) = 3 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have hunit : IsUnit (Nat.card (Multiplicative (ZMod 3)) : ℚ) := by rw [hcardG]; norm_num
  have hhom := card_monoidHom_units_eq_card (k := ℚ) (G := Multiplicative (ZMod 3)) hunit
  rw [hcardG] at hhom
  have hsub : Subsingleton (Multiplicative (ZMod 3) →* ℚˣ) := by
    refine ⟨fun χ₁ χ₂ ↦ ?_⟩
    have htriv : ∀ χ : Multiplicative (ZMod 3) →* ℚˣ, χ = 1 := fun χ ↦ by
      refine MonoidHom.ext fun g ↦ Units.ext ?_
      simp only [MonoidHom.one_apply, Units.val_one]
      have hg3 : g ^ 3 = 1 := by
        have hord : g ^ Fintype.card (Multiplicative (ZMod 3)) = 1 := pow_card_eq_one
        rwa [Fintype.card_multiplicative, ZMod.card] at hord
      have hχ3 : ((χ g : ℚˣ) : ℚ) ^ 3 = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← map_pow, hg3, map_one, Units.val_one]
      have hfac : (((χ g : ℚˣ) : ℚ) - 1) * ((((χ g : ℚˣ) : ℚ) + 1 / 2) ^ 2 + 3 / 4) = 0 := by
        linear_combination hχ3
      nlinarith [sq_nonneg (((χ g : ℚˣ) : ℚ) + 1 / 2)]
    rw [htriv χ₁, htriv χ₂]
  have h1 : Nat.card (Multiplicative (ZMod 3) →* ℚˣ) = 1 := Nat.card_unique
  omega

/-- Combined separation theorem over $\mathbb{Q}$: the nonabelian group algebra $\mathbb{Q}[S_3]$ is
Schur-split while the cyclic group algebra $\mathbb{Q}[C_3]$ is not. -/
theorem isSchurSplit_perm_fin_three_and_not_zmod_three_rat :
    Algebra.IsSchurSplit ℚ ℚ[Equiv.Perm (Fin 3)] ∧
      ¬ Algebra.IsSchurSplit ℚ ℚ[Multiplicative (ZMod 3)] :=
  ⟨isSchurSplit_rat_perm_fin_three, not_isSchurSplit_rat_zmod_three⟩

end MonoidAlgebra

end
