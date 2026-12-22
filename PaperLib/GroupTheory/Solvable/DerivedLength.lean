module

public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.FixedPointFree
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import TauCeti.Algebra.Group.Subgroup.Map
public import TauCeti.GroupTheory.GroupAction.ConjAct
public import TauCeti.GroupTheory.QuotientGroup.MulAut
public import TauCeti.GroupTheory.Solvable.DerivedLength

import Mathlib.RingTheory.Coprime.Basic
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Conjugation Equivariance, Derived Length, Metabelian Groups, and Cyclic Derived Factors

This module develops four reusable group-theoretic foundations over `Mathlib` and `TauCeti`
(building on `TauCeti.derivedLength` from `TauCeti.GroupTheory.Solvable.DerivedLength` and
`MulAut.ker_conjNormal` from `TauCeti.GroupTheory.GroupAction.ConjAct`):

1. **Conjugation equivariance on invariant normal subgroups**: conjugation equivariance for
   `TauCeti.Subgroup.congrOfMapEq α hN`, centralizer commutation criteria,
   triviality of `MulAut.mapQuotient (Subgroup.centralizer (N : Set G)) α`, and injective
   factorization into the centralizer of `TauCeti.Subgroup.congrOfMapEq α hN` inside `MulAut N`.
2. **Metabelian groups and derived-series shift/quotient identities**: `Group.IsMetabelian`,
   `Group.derivedLength_le_one_iff_isMulCommutative`, isomorphism/subgroup/quotient permanence,
   `Subgroup.derivedSeriesDerivedSeriesEquiv`,
   `Subgroup.quotientSubgroupOfCommutatorEquivCommutatorQuotient`,
   `Group.derivedLength_derivedSeries`, `Group.derivedLength_quotient_derivedSeries`, and
   `Group.derivedLength_derivedSeries_quotient_derivedSeries`.
3. **Concrete `[Nontrivial]` separation witnesses**: `DihedralGroup 3` (metabelian, non-abelian)
   and `Equiv.Perm (Fin 4)` (solvable, non-metabelian, derived length `3`).
4. **Cyclic metabelian splitting and three cyclic derived factors**: fixed-point-free semidirect
   splitting of finite metabelian groups with cyclic derived subgroup and cyclic abelianization,
   and impossibility of three cyclic derived factors in a finite solvable group of derived length
   `3`.

## Main declarations

- `MulAut.congrOfMapEq_mul_conjNormal_mul_inv`,
  `MulAut.congrOfMapEq_inv_mul_conjNormal_mul`, `MulAut.commute_congrOfMapEq_conjNormal_iff`,
  `MulAut.commute_congrOfMapEq_conjNormal_of_quotientGroup_congr_eq_one`,
  `MulAut.commute_congrOfMapEq_conjNormal_of_mapQuotient_eq_one`,
  `MulAut.mapQuotient_centralizer_eq_one_of_forall_commute_conjNormal`,
  `MulAut.quotientCentralizerToCentralizerCongrOfMapEq`,
  `MulAut.quotientCentralizerToCentralizerCongrOfMapEq_injective`
- `Group.derivedLength_le_one_iff_isMulCommutative`
- `Group.IsMetabelian`, `Group.isMetabelian_iff`,
  `Group.isMetabelian_iff_isMulCommutative_commutator`,
  `Group.IsMetabelian.isMulCommutative_commutator`, `Group.derivedLength_le_two_iff_isMetabelian`,
  `MulEquiv.isMetabelian_congr`
- `Subgroup.map_subtype_derivedSeries`, `Subgroup.derivedSeriesDerivedSeriesEquiv`,
  `Subgroup.derivedSeries_quotient_eq_bot_iff`,
  `Subgroup.quotientSubgroupOfCommutatorEquivCommutatorQuotient`,
  `Group.derivedLength_derivedSeries`, `Group.derivedLength_quotient_derivedSeries`,
  `Group.derivedLength_derivedSeries_quotient_derivedSeries`
- `DihedralGroup.isMetabelian`, `DihedralGroup.isMetabelian_three`,
  `DihedralGroup.not_isMulCommutative_three`,
  `Equiv.Perm.derivedSeries_three_fin_four`,
  `Equiv.Perm.isSolvable_fin_four`, `Equiv.Perm.not_isMetabelian_fin_four`,
  `Equiv.Perm.derivedLength_fin_four`
- `Subgroup.commutator_eq_normalClosure_singleton_of_closure_pair`,
  `Group.IsMetabelian.exists_isComplement'_commutator_zpowers`,
  `Group.not_all_derivedFactors_isCyclic_of_derivedLength_eq_three`
-/

@[expose] public section

open scoped commutatorElement Pointwise

/-! ### 1. Conjugation Equivariance on Invariant Normal Subgroups -/

namespace MulAut

section ConjNormalEquivariance

variable {G : Type*} [Group G]

/-- If `N` is an `α`-invariant normal subgroup of `G`, then conjugating `MulAut.conjNormal g`
by the restricted automorphism `TauCeti.Subgroup.congrOfMapEq α hN` yields
`MulAut.conjNormal (α g)`. -/
theorem congrOfMapEq_mul_conjNormal_mul_inv {N : Subgroup G} [N.Normal] (α : MulAut G)
    (hN : N.map (α : G →* G) = N) (g : G) :
    TauCeti.Subgroup.congrOfMapEq α hN * MulAut.conjNormal (H := N) g *
        (TauCeti.Subgroup.congrOfMapEq α hN)⁻¹ =
      MulAut.conjNormal (H := N) (α g) := by
  ext n
  change ((TauCeti.Subgroup.congrOfMapEq α hN
    (MulAut.conjNormal (H := N) g ((TauCeti.Subgroup.congrOfMapEq α hN).symm n))) : G) =
    α g * (n : G) * (α g)⁻¹
  rw [TauCeti.Subgroup.coe_congrOfMapEq_apply, MulAut.conjNormal_apply,
    TauCeti.Subgroup.coe_congrOfMapEq_symm_apply, map_mul, map_mul, map_inv, α.apply_symm_apply]

/-- Inverse-conjugation form of `MulAut.congrOfMapEq_mul_conjNormal_mul_inv`: conjugating
`MulAut.conjNormal g` by `(TauCeti.Subgroup.congrOfMapEq α hN)⁻¹` yields
`MulAut.conjNormal (α.symm g)`. -/
theorem congrOfMapEq_inv_mul_conjNormal_mul {N : Subgroup G} [N.Normal] (α : MulAut G)
    (hN : N.map (α : G →* G) = N) (g : G) :
    (TauCeti.Subgroup.congrOfMapEq α hN)⁻¹ * MulAut.conjNormal (H := N) g *
        TauCeti.Subgroup.congrOfMapEq α hN =
      MulAut.conjNormal (H := N) (α.symm g) := by
  have h := congrOfMapEq_mul_conjNormal_mul_inv α hN (α.symm g)
  rw [α.apply_symm_apply] at h
  rw [← h]; group

/-- For an `α`-invariant normal subgroup `N` of `G`, the restricted automorphism
`TauCeti.Subgroup.congrOfMapEq α hN` commutes with `MulAut.conjNormal g` if and only if
`(α g)⁻¹ * g ∈ Subgroup.centralizer (N : Set G)`. -/
theorem commute_congrOfMapEq_conjNormal_iff {N : Subgroup G} [N.Normal] (α : MulAut G)
    (hN : N.map (α : G →* G) = N) (g : G) :
    Commute (TauCeti.Subgroup.congrOfMapEq α hN) (MulAut.conjNormal (H := N) g) ↔
      (α g)⁻¹ * g ∈ Subgroup.centralizer (N : Set G) := by
  rw [← ker_conjNormal N, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one,
    ← congrOfMapEq_mul_conjNormal_mul_inv α hN g, mul_inv_eq_iff_eq_mul, Commute, SemiconjBy]

/-- If `H` is a normal subgroup contained in `Subgroup.centralizer (N : Set G)` and `α` preserves
both `N` and `H` while inducing the identity on `G ⧸ H`, then `TauCeti.Subgroup.congrOfMapEq α hN`
commutes with `MulAut.conjNormal g` for every `g : G`. -/
theorem commute_congrOfMapEq_conjNormal_of_quotientGroup_congr_eq_one {N H : Subgroup G}
    [N.Normal] [H.Normal] (hH : H ≤ Subgroup.centralizer (N : Set G)) (α : MulAut G)
    (hN : N.map (α : G →* G) = N) (hHmap : H.map (α : G →* G) = H)
    (hq : QuotientGroup.congr H H α hHmap = 1) (g : G) :
    Commute (TauCeti.Subgroup.congrOfMapEq α hN) (MulAut.conjNormal (H := N) g) := by
  rw [commute_congrOfMapEq_conjNormal_iff]
  have hg : QuotientGroup.congr H H α hHmap (QuotientGroup.mk g) = (g : G ⧸ H) := by rw [hq]; rfl
  rw [QuotientGroup.congr_mk] at hg
  exact hH (QuotientGroup.eq.mp hg)

/-- Characteristic-subgroup specialization of
`MulAut.commute_congrOfMapEq_conjNormal_of_quotientGroup_congr_eq_one`: if `H` is characteristic
with `H ≤ Subgroup.centralizer (N : Set G)` and `MulAut.mapQuotient H α = 1`, then
`TauCeti.Subgroup.congrOfMapEq α hN` commutes with `MulAut.conjNormal g` for all `g : G`. -/
theorem commute_congrOfMapEq_conjNormal_of_mapQuotient_eq_one {N H : Subgroup G}
    [N.Normal] [H.Characteristic] (hH : H ≤ Subgroup.centralizer (N : Set G)) (α : MulAut G)
    (hN : N.map (α : G →* G) = N) (hq : MulAut.mapQuotient H α = 1) (g : G) :
    Commute (TauCeti.Subgroup.congrOfMapEq α hN) (MulAut.conjNormal (H := N) g) := by
  rw [commute_congrOfMapEq_conjNormal_iff]
  have hg : (α g : G ⧸ H) = (g : G ⧸ H) := by rw [← MulAut.mapQuotient_mk H α g, hq]; rfl
  exact hH (QuotientGroup.eq.mp hg)

/-- If `N` is characteristic in `G` and the restricted automorphism
`TauCeti.Subgroup.congrOfMapEq α hN` commutes with `MulAut.conjNormal g` for every `g : G`, then
`α` induces the identity on `G ⧸ Subgroup.centralizer (N : Set G)`. -/
theorem mapQuotient_centralizer_eq_one_of_forall_commute_conjNormal {N : Subgroup G}
    [N.Characteristic] (α : MulAut G) (hN : N.map (α : G →* G) = N)
    (hcomm : ∀ g : G,
      Commute (TauCeti.Subgroup.congrOfMapEq α hN) (MulAut.conjNormal (H := N) g)) :
    MulAut.mapQuotient (Subgroup.centralizer (N : Set G)) α = 1 := by
  rw [← MonoidHom.mem_ker, MulAut.mem_ker_mapQuotient_iff]
  exact fun g ↦ QuotientGroup.eq.mpr ((commute_congrOfMapEq_conjNormal_iff α hN g).mp (hcomm g))

/-- When `TauCeti.Subgroup.congrOfMapEq α hN` commutes with `MulAut.conjNormal g` for every
`g : G`, the conjugation action factors through `G ⧸ Subgroup.centralizer (N : Set G)` into the
centralizer of `TauCeti.Subgroup.congrOfMapEq α hN` inside `MulAut N`. -/
def quotientCentralizerToCentralizerCongrOfMapEq {N : Subgroup G} [N.Normal] (α : MulAut G)
    (hN : N.map (α : G →* G) = N)
    (hcomm : ∀ g : G,
      Commute (TauCeti.Subgroup.congrOfMapEq α hN) (MulAut.conjNormal (H := N) g)) :
    G ⧸ Subgroup.centralizer (N : Set G) →*
      Subgroup.centralizer ({TauCeti.Subgroup.congrOfMapEq α hN} : Set (MulAut N)) :=
  QuotientGroup.lift (Subgroup.centralizer (N : Set G))
    ((MulAut.conjNormal (H := N)).codRestrict _ fun g ↦ Subgroup.mem_centralizer_iff.mpr fun _ hβ ↦
      Set.mem_singleton_iff.mp hβ ▸ (hcomm g).eq) fun g hg ↦ by
    rw [MonoidHom.mem_ker, Subtype.ext_iff, MonoidHom.codRestrict_apply, Subgroup.coe_one]
    exact (ker_conjNormal N ▸ hg : g ∈ (MulAut.conjNormal (H := N)).ker)

@[simp, grind =]
theorem coe_quotientCentralizerToCentralizerCongrOfMapEq_mk {N : Subgroup G} [N.Normal]
    (α : MulAut G) (hN : N.map (α : G →* G) = N)
    (hcomm : ∀ g : G,
      Commute (TauCeti.Subgroup.congrOfMapEq α hN) (MulAut.conjNormal (H := N) g)) (g : G) :
    (quotientCentralizerToCentralizerCongrOfMapEq α hN hcomm (g : G ⧸
      Subgroup.centralizer (N : Set G)) : MulAut N) = MulAut.conjNormal (H := N) g :=
  rfl

/-- The homomorphism `MulAut.quotientCentralizerToCentralizerCongrOfMapEq` is injective. -/
theorem quotientCentralizerToCentralizerCongrOfMapEq_injective {N : Subgroup G} [N.Normal]
    (α : MulAut G) (hN : N.map (α : G →* G) = N)
    (hcomm : ∀ g : G,
      Commute (TauCeti.Subgroup.congrOfMapEq α hN) (MulAut.conjNormal (H := N) g)) :
    Function.Injective (quotientCentralizerToCentralizerCongrOfMapEq α hN hcomm) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro q hq
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff, ← ker_conjNormal N, MonoidHom.mem_ker]
  simpa using congrArg Subtype.val (MonoidHom.mem_ker.mp hq)

end ConjNormalEquivariance

end MulAut

/-! ### 2. Derived Length and Metabelian Groups -/

namespace Group

section DerivedLength

variable {G : Type*} [Group G]

/-- A solvable group `G` has derived length at most `1` if and only if `G` is commutative. -/
theorem derivedLength_le_one_iff_isMulCommutative [IsSolvable G] :
    TauCeti.derivedLength G ≤ 1 ↔ IsMulCommutative G := by
  rw [TauCeti.derivedLength_le_iff, Subgroup.derivedSeries_one, commutator_eq_bot_iff]

end DerivedLength

section Metabelian

variable (G : Type*) [Group G]

/-- A group `G` is metabelian if its second derived subgroup `Subgroup.derivedSeries G 2` is
trivial (equivalently, its commutator subgroup `commutator G` is commutative). -/
@[mk_iff isMetabelian_iff]
class IsMetabelian : Prop where
  /-- The second derived subgroup of `G` is trivial. -/
  derivedSeries_two_eq_bot : Subgroup.derivedSeries G 2 = ⊥

variable {G}

/-- Every commutative group is metabelian. -/
instance (priority := 100) [IsMulCommutative G] : IsMetabelian G where
  derivedSeries_two_eq_bot := by
    rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_one, commutator_eq_bot,
      Subgroup.commutator_bot_left]

/-- Every metabelian group is solvable. -/
instance (priority := 100) [hG : IsMetabelian G] : IsSolvable G :=
  ⟨⟨2, hG.derivedSeries_two_eq_bot⟩⟩

/-- A group `G` is metabelian if and only if its commutator subgroup is commutative. -/
theorem isMetabelian_iff_isMulCommutative_commutator :
    IsMetabelian G ↔ IsMulCommutative (_root_.commutator G) := by
  rw [isMetabelian_iff, Subgroup.derivedSeries_succ, Subgroup.derivedSeries_one,
    Subgroup.commutator_eq_bot_iff_le_centralizer, Subgroup.le_centralizer_iff_isMulCommutative]

/-- The commutator subgroup of a metabelian group is commutative. -/
instance IsMetabelian.isMulCommutative_commutator [hG : IsMetabelian G] :
    IsMulCommutative (_root_.commutator G) :=
  isMetabelian_iff_isMulCommutative_commutator.mp hG

/-- For a solvable group `G`, `TauCeti.derivedLength G ≤ 2` if and only if `G` is metabelian. -/
theorem derivedLength_le_two_iff_isMetabelian [IsSolvable G] :
    TauCeti.derivedLength G ≤ 2 ↔ IsMetabelian G := by
  rw [TauCeti.derivedLength_le_iff, isMetabelian_iff]

/-- Every subgroup of a metabelian group is metabelian. -/
instance IsMetabelian.subgroup [IsMetabelian G] (H : Subgroup G) : IsMetabelian H :=
  derivedLength_le_two_iff_isMetabelian.mp <|
    (Subgroup.derivedLength_le H).trans (derivedLength_le_two_iff_isMetabelian.mpr inferInstance)

/-- Every quotient of a metabelian group by a normal subgroup is metabelian. -/
instance IsMetabelian.quotient [IsMetabelian G] (N : Subgroup G) [N.Normal] :
    IsMetabelian (G ⧸ N) :=
  derivedLength_le_two_iff_isMetabelian.mp <|
    (Subgroup.derivedLength_quotient_le N).trans
      (derivedLength_le_two_iff_isMetabelian.mpr inferInstance)

/-- Metabelianity is invariant under group isomorphism. -/
theorem _root_.MulEquiv.isMetabelian_congr {H : Type*} [Group H] (e : G ≃* H) :
    IsMetabelian G ↔ IsMetabelian H := by
  simp only [isMetabelian_iff]
  rw [← Subgroup.map_derivedSeries_eq (f := e.toMonoidHom) e.surjective 2,
    Subgroup.map_eq_bot_iff_of_injective _ e.injective]

end Metabelian

end Group

/-! ### 3. Derived-Series Shift and Quotient Identities -/

namespace Subgroup

section DerivedSeriesShiftQuotient

variable {G : Type*} [Group G]

/-- Pushing `Subgroup.derivedSeries (Subgroup.derivedSeries G k) m` forward along the inclusion
`subtype` yields `Subgroup.derivedSeries G (k + m)`. -/
@[simp, grind =]
theorem map_subtype_derivedSeries (k m : ℕ) :
    (derivedSeries (derivedSeries G k) m).map (derivedSeries G k).subtype =
      derivedSeries G (k + m) := by
  induction m with
  | zero => rw [derivedSeries_zero, add_zero, Subgroup.map_top, Subgroup.range_subtype]
  | succ m ih => rw [derivedSeries_succ, map_commutator, ih, ← Nat.add_assoc, derivedSeries_succ]

/-- Canonical multiplicative isomorphism `(G^{(k)})^{(m)} ≃* G^{(k + m)}` induced by restricting
the subgroup inclusion of `G^{(k)}`. -/
noncomputable def derivedSeriesDerivedSeriesEquiv (k m : ℕ) :
    derivedSeries (derivedSeries G k) m ≃* derivedSeries G (k + m) :=
  ((derivedSeries (derivedSeries G k) m).equivMapOfInjective (derivedSeries G k).subtype
      (derivedSeries G k).subtype_injective).trans
    (MulEquiv.subgroupCongr (map_subtype_derivedSeries k m))

@[simp, grind =]
theorem coe_derivedSeriesDerivedSeriesEquiv_apply (k m : ℕ)
    (x : derivedSeries (derivedSeries G k) m) :
    ((derivedSeriesDerivedSeriesEquiv k m x : derivedSeries G (k + m)) : G) =
      ((x : derivedSeries G k) : G) := rfl

@[simp, grind =]
theorem coe_derivedSeriesDerivedSeriesEquiv_symm_apply (k m : ℕ) (y : derivedSeries G (k + m)) :
    (((derivedSeriesDerivedSeriesEquiv k m).symm y : derivedSeries G k) : G) = (y : G) := by
  simpa using (coe_derivedSeriesDerivedSeriesEquiv_apply k m
    ((derivedSeriesDerivedSeriesEquiv k m).symm y)).symm

/-- For a normal subgroup `N` of `G`, `(G ⧸ N)^{(n)} = ⊥` if and only if `G^{(n)} ≤ N`. -/
theorem derivedSeries_quotient_eq_bot_iff (N : Subgroup G) [N.Normal] (n : ℕ) :
    derivedSeries (G ⧸ N) n = ⊥ ↔ derivedSeries G n ≤ N := by
  rw [← map_derivedSeries_eq (QuotientGroup.mk'_surjective N) n, Subgroup.map_eq_bot_iff,
    QuotientGroup.ker_mk']

/-- Canonical multiplicative isomorphism `G' ⧸ (N ⊓ G') ≃* (G ⧸ N)'` for any normal subgroup
`N` of `G`, sending the coset of `x ∈ G'` to the class of `x` in `G ⧸ N`. -/
noncomputable def quotientSubgroupOfCommutatorEquivCommutatorQuotient (N : Subgroup G) [N.Normal] :
    (_root_.commutator G ⧸ (N ⊓ _root_.commutator G).subgroupOf (_root_.commutator G)) ≃*
      _root_.commutator (G ⧸ N) := by
  let π := QuotientGroup.mk' N
  have hmap : (_root_.commutator G).map π = _root_.commutator (G ⧸ N) := by
    simpa only [derivedSeries_one] using map_derivedSeries_eq (QuotientGroup.mk'_surjective N) 1
  let φ : _root_.commutator G →* _root_.commutator (G ⧸ N) :=
    (π.comp (_root_.commutator G).subtype).codRestrict _ fun x ↦ hmap ▸ ⟨x.val, x.property, rfl⟩
  have hsurj : Function.Surjective φ := fun ⟨y, hy⟩ ↦ by
    obtain ⟨x, hx, rfl⟩ := hmap.symm ▸ hy; exact ⟨⟨x, hx⟩, rfl⟩
  have hker : (N ⊓ _root_.commutator G).subgroupOf (_root_.commutator G) = φ.ker := by
    ext x
    simp only [Subgroup.mem_subgroupOf, Subgroup.mem_inf, x.property, and_true, MonoidHom.mem_ker,
      Subtype.ext_iff, MonoidHom.codRestrict_apply, MonoidHom.comp_apply, Subgroup.coe_subtype,
      Subgroup.coe_one, φ, π]
    exact (QuotientGroup.eq_one_iff x.val).symm
  exact (QuotientGroup.quotientMulEquivOfEq hker).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)

@[simp, grind =]
theorem coe_quotientSubgroupOfCommutatorEquivCommutatorQuotient_mk (N : Subgroup G) [N.Normal]
    (x : _root_.commutator G) :
    ((quotientSubgroupOfCommutatorEquivCommutatorQuotient N
        (QuotientGroup.mk x) : _root_.commutator (G ⧸ N)) : G ⧸ N) =
      QuotientGroup.mk (x : G) := rfl

@[simp, grind =]
theorem quotientSubgroupOfCommutatorEquivCommutatorQuotient_symm_mk (N : Subgroup G) [N.Normal]
    (x : _root_.commutator G) :
    (quotientSubgroupOfCommutatorEquivCommutatorQuotient N).symm
        ⟨QuotientGroup.mk (x : G), by
          have hmap : (_root_.commutator G).map (QuotientGroup.mk' N) =
              _root_.commutator (G ⧸ N) := by
            simpa only [derivedSeries_one] using
              map_derivedSeries_eq (QuotientGroup.mk'_surjective N) 1
          exact hmap ▸ ⟨x.val, x.property, rfl⟩⟩ =
      QuotientGroup.mk x := by
  apply (quotientSubgroupOfCommutatorEquivCommutatorQuotient N).injective
  rw [MulEquiv.apply_symm_apply]; rfl

end DerivedSeriesShiftQuotient

end Subgroup

namespace Group

section DerivedLengthShiftQuotient

/-- Auxiliary stabilization lemma: if `derivedSeries G (n + 1) = derivedSeries G n`, then
`derivedSeries G (n + j) = derivedSeries G n` for all `j : ℕ`. -/
private theorem derivedSeries_add_eq_of_succ_eq {G : Type*} [Group G] {n : ℕ}
    (hn : Subgroup.derivedSeries G (n + 1) = Subgroup.derivedSeries G n) (j : ℕ) :
    Subgroup.derivedSeries G (n + j) = Subgroup.derivedSeries G n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, Subgroup.derivedSeries_succ, ih, ← Subgroup.derivedSeries_succ, hn]

variable {G : Type*} [Group G] [IsSolvable G]

/-- For a solvable group `G`, the `k`-th derived subgroup has derived length
`TauCeti.derivedLength G - k`. -/
@[simp]
theorem derivedLength_derivedSeries (k : ℕ) :
    TauCeti.derivedLength (Subgroup.derivedSeries G k) = TauCeti.derivedLength G - k := by
  apply le_antisymm
  · rw [TauCeti.derivedLength_le_iff,
      ← Subgroup.map_eq_bot_iff_of_injective _ (Subgroup.derivedSeries G k).subtype_injective,
      Subgroup.map_subtype_derivedSeries, ← TauCeti.derivedLength_le_iff]; omega
  · rw [Nat.sub_le_iff_le_add', TauCeti.derivedLength_le_iff,
      ← Subgroup.map_subtype_derivedSeries k (TauCeti.derivedLength (Subgroup.derivedSeries G k)),
      TauCeti.derivedSeries_derivedLength, Subgroup.map_bot]

/-- For a solvable group `G`, the quotient `G ⧸ Subgroup.derivedSeries G k` has derived length
`min (TauCeti.derivedLength G) k`. -/
@[simp]
theorem derivedLength_quotient_derivedSeries (k : ℕ) :
    TauCeti.derivedLength (G ⧸ Subgroup.derivedSeries G k) = min (TauCeti.derivedLength G) k := by
  have : (Subgroup.derivedSeries G k).Normal := Subgroup.derivedSeries_normal G k
  apply le_antisymm
  · rw [TauCeti.derivedLength_le_iff, Subgroup.derivedSeries_quotient_eq_bot_iff]
    rcases le_total (TauCeti.derivedLength G) k with h | h
    · rw [min_eq_left h, TauCeti.derivedSeries_derivedLength]; exact bot_le
    · rw [min_eq_right h]
  · by_contra hlt; push Not at hlt
    set m := TauCeti.derivedLength (G ⧸ Subgroup.derivedSeries G k)
    have hmk : Subgroup.derivedSeries G m ≤ Subgroup.derivedSeries G k :=
      (Subgroup.derivedSeries_quotient_eq_bot_iff (Subgroup.derivedSeries G k) m).mp
        TauCeti.derivedSeries_derivedLength
    have hsucc : Subgroup.derivedSeries G (m + 1) = Subgroup.derivedSeries G m :=
      le_antisymm (Subgroup.derivedSeries_antitone G (Nat.le_succ m))
        (hmk.trans (Subgroup.derivedSeries_antitone G (by omega)))
    have hm_bot : Subgroup.derivedSeries G m = ⊥ :=
      (derivedSeries_add_eq_of_succ_eq hsucc (TauCeti.derivedLength G)).symm.trans <|
        le_bot_iff.mp ((Subgroup.derivedSeries_antitone G (Nat.le_add_left _ _)).trans
          TauCeti.derivedSeries_derivedLength.le)
    have := TauCeti.derivedLength_le_iff.mpr hm_bot; omega

/-- For a solvable group `G` and `k ≤ m`, the derived-series factor
`derivedSeries G k ⧸ (derivedSeries G m).subgroupOf (derivedSeries G k)` has derived length
`min (TauCeti.derivedLength G) m - k`. -/
@[simp]
theorem derivedLength_derivedSeries_quotient_derivedSeries {k m : ℕ} (hkm : k ≤ m) :
    TauCeti.derivedLength (Subgroup.derivedSeries G k ⧸
        (Subgroup.derivedSeries G m).subgroupOf (Subgroup.derivedSeries G k)) =
      min (TauCeti.derivedLength G) m - k := by
  have : (Subgroup.derivedSeries G m).Normal := Subgroup.derivedSeries_normal G m
  have hsub : (Subgroup.derivedSeries G m).subgroupOf (Subgroup.derivedSeries G k) =
      Subgroup.derivedSeries (Subgroup.derivedSeries G k) (m - k) :=
    Subgroup.map_injective (Subgroup.derivedSeries G k).subtype_injective <| by
      rw [Subgroup.map_subtype_derivedSeries, Nat.add_sub_of_le hkm,
        Subgroup.map_subgroupOf_eq_of_le (Subgroup.derivedSeries_antitone G hkm)]
  rw [(QuotientGroup.quotientMulEquivOfEq hsub).derivedLength_eq,
    derivedLength_quotient_derivedSeries, derivedLength_derivedSeries]
  omega

end DerivedLengthShiftQuotient

end Group

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section ConcreteWitnesses

/-- Every dihedral group `DihedralGroup n` (including `n = 0`) is metabelian, since its commutator
subgroup lies in the cyclic rotation subgroup `TauCeti.dihedralRotations n`. -/
theorem DihedralGroup.isMetabelian (n : ℕ) : Group.IsMetabelian (DihedralGroup n) := by
  rw [Group.isMetabelian_iff]
  have hcomm : _root_.commutator (DihedralGroup n) ≤ TauCeti.dihedralRotations n :=
    (Group.Abelianization.commutator_le_ker (TauCeti.dihedralReflectionParity n)).trans
      fun x hx ↦ by
      cases x with
      | r i => exact TauCeti.mem_dihedralRotations_iff.mpr ⟨i, rfl⟩
      | sr i =>
        rw [MonoidHom.mem_ker, TauCeti.dihedralReflectionParity_sr] at hx
        exact absurd hx (by decide)
  have hrot_comm : IsMulCommutative (TauCeti.dihedralRotations n) :=
    let e := TauCeti.dihedralRotationsMulEquiv (n := n)
    ⟨⟨fun a b ↦ e.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩
  rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_one,
    Subgroup.commutator_eq_bot_iff_le_centralizer]
  exact hcomm.trans ((Subgroup.le_centralizer (TauCeti.dihedralRotations n)).trans
    (Subgroup.centralizer_le hcomm))

/-- The dihedral group `DihedralGroup 3` of order `6` is metabelian. -/
theorem DihedralGroup.isMetabelian_three : Group.IsMetabelian (DihedralGroup 3) :=
  DihedralGroup.isMetabelian 3

/-- `DihedralGroup 3` is not commutative. -/
theorem DihedralGroup.not_isMulCommutative_three : ¬ IsMulCommutative (DihedralGroup 3) := fun _ ↦
  absurd (mul_comm' (DihedralGroup.r (1 : ZMod 3)) (DihedralGroup.sr (0 : ZMod 3))) (by decide)

/-- The symmetric group `Equiv.Perm (Fin 4)` is solvable with third derived subgroup trivial. -/
theorem Equiv.Perm.derivedSeries_three_fin_four :
    Subgroup.derivedSeries (Equiv.Perm (Fin 4)) 3 = ⊥ := by
  have hcard4 : Nat.card (Fin 4) = 4 := by simp
  have h1 : Subgroup.derivedSeries (Equiv.Perm (Fin 4)) 1 ≤ alternatingGroup (Fin 4) :=
    alternatingGroup.commutator_perm_le
  have h2 : Subgroup.derivedSeries (Equiv.Perm (Fin 4)) 2 ≤
      (alternatingGroup.kleinFour (Fin 4)).map (alternatingGroup (Fin 4)).subtype := by
    rw [Subgroup.derivedSeries_succ, alternatingGroup.kleinFour_eq_commutator hcard4]
    have hmap : (_root_.commutator (alternatingGroup (Fin 4))).map
        (alternatingGroup (Fin 4)).subtype =
        ⁅alternatingGroup (Fin 4), alternatingGroup (Fin 4)⁆ := by
      rw [_root_.commutator_def, Subgroup.map_commutator, Subgroup.map_top, Subgroup.range_subtype]
    exact hmap ▸ Subgroup.commutator_mono h1 h1
  have hK_comm : IsMulCommutative (alternatingGroup.kleinFour (Fin 4)) := by
    have hsq : ∀ x : alternatingGroup.kleinFour (Fin 4), x * x = 1 := fun x ↦ by
      rw [← sq, ← (alternatingGroup.kleinFour_isKleinFour hcard4).exponent_two]
      exact Monoid.pow_exponent_eq_one x
    exact ⟨⟨fun a b ↦ by
      calc a * b = (a * b) * ((b * a) * (b * a)) := by rw [hsq (b * a), mul_one]
        _ = (a * (b * b) * a) * (b * a) := by group
        _ = (a * a) * (b * a) := by rw [hsq b, mul_one]
        _ = b * a := by rw [hsq a, one_mul]⟩⟩
  have hKmap_comm : IsMulCommutative
      ((alternatingGroup.kleinFour (Fin 4)).map (alternatingGroup (Fin 4)).subtype) :=
    let e := (alternatingGroup.kleinFour (Fin 4)).equivMapOfInjective
      (alternatingGroup (Fin 4)).subtype (alternatingGroup (Fin 4)).subtype_injective
    ⟨⟨fun a b ↦ e.symm.injective (by rw [map_mul, map_mul, mul_comm'])⟩⟩
  rw [Subgroup.derivedSeries_succ, Subgroup.commutator_eq_bot_iff_le_centralizer]
  exact h2.trans ((Subgroup.le_centralizer _).trans (Subgroup.centralizer_le h2))

/-- `Equiv.Perm (Fin 4)` is solvable. -/
theorem Equiv.Perm.isSolvable_fin_four : Group.IsSolvable (Equiv.Perm (Fin 4)) :=
  ⟨⟨3, Equiv.Perm.derivedSeries_three_fin_four⟩⟩

/-- `Equiv.Perm (Fin 4)` is not metabelian (`derivedSeries (Equiv.Perm (Fin 4)) 2 ≠ ⊥`). -/
theorem Equiv.Perm.not_isMetabelian_fin_four : ¬ Group.IsMetabelian (Equiv.Perm (Fin 4)) := by
  intro hM
  let x : Equiv.Perm (Fin 4) := ⁅Equiv.swap (0 : Fin 4) 1, Equiv.swap (1 : Fin 4) 2⁆
  let y : Equiv.Perm (Fin 4) := ⁅Equiv.swap (0 : Fin 4) 1, Equiv.swap (1 : Fin 4) 3⁆
  have hx : x ∈ Subgroup.derivedSeries (Equiv.Perm (Fin 4)) 1 := by
    rw [Subgroup.derivedSeries_one, _root_.commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hy : y ∈ Subgroup.derivedSeries (Equiv.Perm (Fin 4)) 1 := by
    rw [Subgroup.derivedSeries_one, _root_.commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hxy : ⁅x, y⁆ ∈ Subgroup.derivedSeries (Equiv.Perm (Fin 4)) 2 :=
    Subgroup.commutator_mem_commutator hx hy
  rw [hM.derivedSeries_two_eq_bot, Subgroup.mem_bot] at hxy
  exact absurd hxy (by decide)

/-- `Equiv.Perm (Fin 4)` has derived length `3`. -/
theorem Equiv.Perm.derivedLength_fin_four : TauCeti.derivedLength (Equiv.Perm (Fin 4)) = 3 := by
  have : Group.IsSolvable (Equiv.Perm (Fin 4)) := Equiv.Perm.isSolvable_fin_four
  have hle : TauCeti.derivedLength (Equiv.Perm (Fin 4)) ≤ 3 :=
    TauCeti.derivedLength_le_iff.mpr Equiv.Perm.derivedSeries_three_fin_four
  have hgt : 2 < TauCeti.derivedLength (Equiv.Perm (Fin 4)) := by
    by_contra h2; push Not at h2
    exact Equiv.Perm.not_isMetabelian_fin_four
      (Group.derivedLength_le_two_iff_isMetabelian.mp h2)
  omega

end ConcreteWitnesses

/-! ### 5. Cyclic Metabelian Splitting and Three Cyclic Derived Factors -/

section CyclicDerivedFactors

/-- If `G` is generated by two elements `a, b : G`, then `commutator G` is the normal closure
of `{⁅a, b⁆}` in `G`. -/
theorem Subgroup.commutator_eq_normalClosure_singleton_of_closure_pair {G : Type*} [Group G]
    {a b : G} (hgen : Subgroup.closure ({a, b} : Set G) = ⊤) :
    _root_.commutator G = Subgroup.normalClosure ({⁅a, b⁆} : Set G) := by
  let N : Subgroup G := Subgroup.normalClosure ({⁅a, b⁆} : Set G)
  refine le_antisymm ?_ (Subgroup.normalClosure_le_normal fun x hx ↦
    Set.mem_singleton_iff.mp hx ▸
      Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b))
  rw [← Subgroup.Normal.quotient_commutative_iff_commutator_le]
  let π := QuotientGroup.mk' N
  have hTgen : Subgroup.closure ({π a, π b} : Set (G ⧸ N)) = ⊤ := by
    rw [← Set.image_pair π a b, ← MonoidHom.map_closure, hgen,
      Subgroup.map_top_of_surjective π (QuotientGroup.mk'_surjective N)]
  have hab : π a * π b = π b * π a := commutatorElement_eq_one_iff_mul_comm.mp <| by
    rw [← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff ⁅a, b⁆).mpr (Subgroup.subset_normalClosure rfl)
  have hcent : Subgroup.centralizer ({π a, π b} : Set (G ⧸ N)) = ⊤ := by
    rw [eq_top_iff, ← hTgen, Subgroup.closure_le]
    rintro x (rfl | rfl) <;> refine Subgroup.mem_centralizer_iff.mpr fun y hy ↦ ?_ <;>
      rcases hy with rfl | rfl <;> first | rfl | exact hab | exact hab.symm
  refine ⟨⟨fun u v ↦ ?_⟩⟩
  have hu : u ∈ Subgroup.centralizer ({π a, π b} : Set (G ⧸ N)) := hcent ▸ Subgroup.mem_top u
  have hv_cent : Subgroup.centralizer ({u} : Set (G ⧸ N)) = ⊤ := by
    rw [eq_top_iff, ← hTgen, Subgroup.closure_le]
    exact fun y hy ↦ Subgroup.mem_centralizer_iff.mpr fun z hz ↦
      Set.mem_singleton_iff.mp hz ▸ (Subgroup.mem_centralizer_iff.mp hu y hy).symm
  exact Subgroup.mem_centralizer_iff.mp (hv_cent ▸ Subgroup.mem_top v) u rfl

/-- Every subgroup of a cyclic group is characteristic. -/
private theorem characteristic_of_isCyclic {A : Type*} [Group A] [IsCyclic A]
    (K : Subgroup A) : K.Characteristic := by
  rw [Subgroup.characteristic_iff_le_comap]
  intro φ x hx
  obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := A)
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (ha (φ a))
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (ha x)
  rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, map_zpow, ← hk, ← zpow_mul, mul_comm,
    zpow_mul]
  exact K.zpow_mem hx k

/-- In any group `G` with `IsCyclic (commutator G)` and `IsCyclic (G ⧸ commutator G)` (which is
automatically metabelian), there exists `g : G` generating `G ⧸ commutator G` such that
`Subgroup.zpowers g` is a semidirect complement to `commutator G` in `G` and conjugation by `g`
on `commutator G` is fixed-point-free. -/
theorem Group.IsMetabelian.exists_isComplement'_commutator_zpowers {G : Type*} [Group G]
    [IsCyclic (_root_.commutator G)] [IsCyclic (G ⧸ _root_.commutator G)] :
    ∃ g : G,
      Subgroup.zpowers (QuotientGroup.mk g : G ⧸ _root_.commutator G) = ⊤ ∧
        Subgroup.IsComplement' (_root_.commutator G) (Subgroup.zpowers g) ∧
        MonoidHom.FixedPointFree (MulAut.conjNormal (H := _root_.commutator G) g) := by
  obtain ⟨q₀, hq₀⟩ := IsCyclic.exists_generator (α := G ⧸ _root_.commutator G)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q₀
  have hgenQ : Subgroup.zpowers (QuotientGroup.mk g : G ⧸ _root_.commutator G) = ⊤ :=
    eq_top_iff.mpr fun q _ ↦ hq₀ q
  have hmul : ((_root_.commutator G : Subgroup G) : Set G) *
      (Subgroup.zpowers g : Set G) = Set.univ := by
    ext x; simp only [Set.mem_univ, iff_true, Set.mem_mul, SetLike.mem_coe]
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hq₀ (QuotientGroup.mk x))
    rw [← QuotientGroup.mk_zpow, QuotientGroup.eq] at hk
    refine ⟨x * (g ^ k)⁻¹, ?_, g ^ k, ⟨k, rfl⟩, inv_mul_cancel_right x (g ^ k)⟩
    simpa [mul_assoc] using (Subgroup.derivedSeries_normal G 1).conj_mem _ hk (g ^ k)
  obtain ⟨h, hh⟩ := IsCyclic.exists_generator (α := _root_.commutator G)
  have hgenG : Subgroup.closure ({g, (h : G)} : Set G) = ⊤ := by
    refine eq_top_iff.mpr fun x _ ↦ ?_
    obtain ⟨c, hc, d, hd, rfl⟩ : x ∈ ((_root_.commutator G : Subgroup G) : Set G) *
        (Subgroup.zpowers g : Set G) := hmul ▸ Set.mem_univ x
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hh ⟨c, hc⟩)
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hd
    rw [show c = (h : G) ^ m by simpa using (congrArg Subtype.val hm).symm]
    exact Subgroup.mul_mem _
      (Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)) m)
      (Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_insert _ _)) k)
  have hcomm_nc := Subgroup.commutator_eq_normalClosure_singleton_of_closure_pair hgenG
  let gh : _root_.commutator G :=
    ⟨⁅g, (h : G)⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top _)⟩
  have : (Subgroup.zpowers gh).Characteristic := characteristic_of_isCyclic _
  have : ((Subgroup.zpowers gh).map (_root_.commutator G).subtype).Normal :=
    ConjAct.normal_of_characteristic_of_normal
  have hcomm_eq_zpow : _root_.commutator G =
      (Subgroup.zpowers gh).map (_root_.commutator G).subtype :=
    le_antisymm (hcomm_nc.le.trans <| Subgroup.normalClosure_le_normal fun x hx ↦
      Set.mem_singleton_iff.mp hx ▸ ⟨gh, Subgroup.mem_zpowers gh, rfl⟩) (Subgroup.map_subtype_le _)
  have hgh_gen : ∀ y : _root_.commutator G, y ∈ Subgroup.zpowers gh := fun y ↦ by
    have hy : (y : G) ∈ (Subgroup.zpowers gh).map (_root_.commutator G).subtype :=
      hcomm_eq_zpow ▸ y.property
    obtain ⟨z, hz, hzy⟩ := hy
    exact Subtype.ext hzy ▸ hz
  obtain ⟨lam, hlam⟩ := Subgroup.mem_zpowers_iff.mp
    (hh (MulAut.conjNormal (H := _root_.commutator G) g h))
  have hgh_eq : gh = h ^ (lam - 1) := Subtype.ext <| by
    have hlam' : (h : G) ^ lam = g * (h : G) * g⁻¹ := by
      simpa [MulAut.conjNormal_apply] using congrArg Subtype.val hlam
    rw [Subgroup.coe_zpow, zpow_sub_one, hlam']; exact commutatorElement_def g (h : G)
  have hcop : IsCoprime (lam - 1) (orderOf h : ℤ) := by
    obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp (hgh_gen h)
    rw [hgh_eq, ← zpow_mul] at ht
    obtain ⟨s, hs⟩ : (orderOf h : ℤ) ∣ (lam - 1) * t - 1 := by
      rw [orderOf_dvd_iff_zpow_eq_one, zpow_sub_one, ht, mul_inv_cancel]
    exact ⟨t, -s, by linarith⟩
  have hfpf : MonoidHom.FixedPointFree (MulAut.conjNormal (H := _root_.commutator G) g) := by
    intro y hy
    obtain ⟨r, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hh y)
    have hconj : MulAut.conjNormal (H := _root_.commutator G) g (h ^ r) = h ^ (r * lam) := by
      rw [map_zpow, ← hlam, ← zpow_mul, mul_comm]
    rw [hconj] at hy
    have hpow : h ^ (r * (lam - 1)) = 1 := by rw [mul_sub_one, zpow_sub, hy, mul_inv_cancel]
    exact orderOf_dvd_iff_zpow_eq_one.mp
      (hcop.symm.dvd_of_dvd_mul_right (orderOf_dvd_iff_zpow_eq_one.mpr hpow))
  have hdisj : Disjoint (_root_.commutator G) (Subgroup.zpowers g) := by
    rw [disjoint_iff, eq_bot_iff]
    rintro x ⟨hxC, hxZ⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hxZ
    have hfix : MulAut.conjNormal (H := _root_.commutator G) g ⟨g ^ k, hxC⟩ = ⟨g ^ k, hxC⟩ :=
      Subtype.ext <| by
        rw [MulAut.conjNormal_apply, (Commute.self_zpow g k).eq, mul_inv_cancel_right]
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val (hfpf ⟨g ^ k, hxC⟩ hfix))
  exact ⟨g, hgenQ, Subgroup.isComplement'_of_disjoint_and_mul_eq_univ hdisj hmul, hfpf⟩

/-- Helper: the automorphism group of a cyclic group is commutative. -/
private theorem isMulCommutative_mulAut_of_isCyclic {A : Type*} [Group A] [IsCyclic A] :
    IsMulCommutative (MulAut A) :=
  ⟨⟨fun φ ψ ↦ (IsCyclic.mulAutMulEquiv A).injective (by rw [map_mul, map_mul, mul_comm])⟩⟩

/-- Helper: given `g ∈ G` whose conjugation on `G2` is fixed-point-free and `G2 ≠ ⊥`,
extract a prime `p`, exponent `a`, and power `h = g ^ b` such that `p ∣ orderOf g`,
`MulAut.conjNormal h ≠ 1`, and `(MulAut.conjNormal h) ^ (p ^ a) = 1`. -/
private theorem exists_prime_pow_conjNormal_ne_one {G : Type*} [Group G] [Finite G]
    (G2 : Subgroup G) [G2.Normal] (hG2 : G2 ≠ ⊥) {g : G}
    (hfpf : MonoidHom.FixedPointFree (MulAut.conjNormal (H := G2) g)) :
    ∃ p a b : ℕ, p.Prime ∧ p ∣ orderOf g ∧
      MulAut.conjNormal (H := G2) (g ^ b) ≠ 1 ∧
      (MulAut.conjNormal (H := G2) (g ^ b)) ^ (p ^ a) = 1 := by
  have hconj_ne : MulAut.conjNormal (H := G2) g ≠ 1 := fun h1 ↦ by
    have : Nontrivial G2 := (Subgroup.nontrivial_iff_ne_bot G2).mpr hG2
    obtain ⟨y, hy⟩ := exists_ne (1 : G2)
    exact hy (hfpf y (by rw [h1]; rfl))
  set d := orderOf (MulAut.conjNormal (H := G2) g)
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (fun h ↦ hconj_ne (orderOf_eq_one_iff.mp h))
  have hdg : d ∣ orderOf g := orderOf_map_dvd (MulAut.conjNormal (H := G2)) g
  set a := (orderOf g).factorization p
  set b := orderOf g / p ^ a
  have hord_eq : p ^ a * b = orderOf g := Nat.mul_div_cancel' (Nat.ordProj_dvd (orderOf g) p)
  have hpb : ¬ p ∣ b := fun h ↦ by
    have hle : a + 1 ≤ a := (hp.pow_dvd_iff_le_factorization (orderOf_pos g).ne').mp
      (by rw [pow_succ, ← hord_eq]; exact mul_dvd_mul_left (p ^ a) h)
    omega
  refine ⟨p, a, b, hp, hpd.trans hdg, fun h1 ↦ hpb (hpd.trans ?_), ?_⟩
  · rwa [orderOf_dvd_iff_pow_eq_one, ← map_pow]
  · rw [← map_pow, ← pow_mul, mul_comm b, hord_eq, pow_orderOf_eq_one, map_one]

/-- Helper: if `gQ` generates `commutator Q` and `MulAut.conjNormal q` is fixed-point-free
on `commutator Q` with `gQ ^ lam = MulAut.conjNormal q gQ`, then no prime `p ∣ orderOf gQ`
divides `lam - 1`. -/
private theorem not_dvd_sub_one_of_fixedPointFree {Q : Type*} [Group Q] [Finite Q]
    {q : Q} {gQ : _root_.commutator Q} {p : ℕ} (hp : p.Prime) (hpg : p ∣ orderOf gQ) {lam : ℤ}
    (hlam : gQ ^ lam = MulAut.conjNormal (H := _root_.commutator Q) q gQ)
    (hfpf : MonoidHom.FixedPointFree (MulAut.conjNormal (H := _root_.commutator Q) q)) :
    ¬ (p : ℤ) ∣ lam - 1 := by
  intro ⟨t, ht⟩
  let w : _root_.commutator Q := gQ ^ (orderOf gQ / p)
  have hw_ne : w ≠ 1 := fun hw1 ↦ by
    have hpos : 0 < orderOf gQ / p := Nat.div_pos (Nat.le_of_dvd (orderOf_pos gQ) hpg) hp.pos
    have hlt : orderOf gQ / p < orderOf gQ := Nat.div_lt_self (orderOf_pos gQ) hp.one_lt
    exact absurd (Nat.le_of_dvd hpos (orderOf_dvd_of_pow_eq_one hw1)) (not_le.mpr hlt)
  have hwp : w ^ p = 1 := by
    dsimp only [w]; rw [← pow_mul, Nat.div_mul_cancel hpg, pow_orderOf_eq_one]
  have hfix : MulAut.conjNormal (H := _root_.commutator Q) q w = w := by
    have hlam_eq : lam = 1 + (p : ℤ) * t := by linarith
    dsimp only [w]
    rw [map_pow, ← hlam, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      hlam_eq, zpow_add, zpow_one, zpow_mul, zpow_natCast, hwp, one_zpow, mul_one]
  exact hw_ne (hfpf w hfix)

/-- **Three cyclic derived factors impossibility**: if `G` is a finite solvable group of derived
length `3`, then `derivedSeries G 2`, `derivedSeries G 1 ⧸ (derivedSeries G 2).subgroupOf
(derivedSeries G 1)`, and `G ⧸ derivedSeries G 1` cannot all be cyclic. -/
theorem Group.not_all_derivedFactors_isCyclic_of_derivedLength_eq_three {G : Type*} [Group G]
    [Finite G] [Group.IsSolvable G] (hlen : TauCeti.derivedLength G = 3) :
    ¬ (IsCyclic (Subgroup.derivedSeries G 2) ∧
        IsCyclic (Subgroup.derivedSeries G 1 ⧸
          (Subgroup.derivedSeries G 2).subgroupOf (Subgroup.derivedSeries G 1)) ∧
        IsCyclic (G ⧸ Subgroup.derivedSeries G 1)) := by
  rintro ⟨hcyc2, hcyc12, hcyc01⟩
  let G1 := Subgroup.derivedSeries G 1
  let G2 := Subgroup.derivedSeries G 2
  have : G1.Normal := Subgroup.derivedSeries_normal G 1
  have : G2.Normal := Subgroup.derivedSeries_normal G 2
  -- Step 1: Apply Part (1) to `G1` using `commutator G1 ≃* G2`.
  have : Group.IsMetabelian G1 := by
    rw [← Group.derivedLength_le_two_iff_isMetabelian, Group.derivedLength_derivedSeries, hlen]
  let e12 : _root_.commutator G1 ≃* G2 := Subgroup.derivedSeriesDerivedSeriesEquiv (G := G) 1 1
  have : IsCyclic (_root_.commutator G1) := e12.isCyclic.mpr hcyc2
  have hG1_comm : _root_.commutator G1 = G2.subgroupOf G1 :=
    Subgroup.map_injective G1.subtype_injective <| by
      rw [← Subgroup.derivedSeries_one, Subgroup.map_subtype_derivedSeries 1 1,
        Subgroup.map_subgroupOf_eq_of_le (Subgroup.derivedSeries_antitone G (by omega))]
  have : IsCyclic (G1 ⧸ _root_.commutator G1) :=
    (QuotientGroup.quotientMulEquivOfEq hG1_comm).isCyclic.mpr hcyc12
  obtain ⟨g, hgQ, hcomp1, hfpf1⟩ :=
    Group.IsMetabelian.exists_isComplement'_commutator_zpowers (G := G1)
  have hfpf_g : MonoidHom.FixedPointFree (MulAut.conjNormal (H := G2) (g : G)) := fun y hy ↦ by
    have hcoe : ∀ z : _root_.commutator G1, ((e12 z : G2) : G) = ((z : G1) : G) := fun _ ↦ rfl
    have hsymm : ((e12.symm y : G1) : G) = (y : G) := by
      have := hcoe (e12.symm y); rw [e12.apply_symm_apply] at this; exact this.symm
    have hy' : MulAut.conjNormal (H := _root_.commutator G1) g (e12.symm y) = e12.symm y :=
      e12.injective <| Subtype.ext <| by
        rw [hcoe, MulAut.conjNormal_apply, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
          hsymm, e12.apply_symm_apply]
        exact congrArg Subtype.val hy
    simpa using congrArg e12 (hfpf1 (e12.symm y) hy')
  have hG2_ne : G2 ≠ ⊥ := TauCeti.lt_derivedLength_iff.mp (by omega : 2 < TauCeti.derivedLength G)
  obtain ⟨p, a, b, hp, hpg, hconj_h_ne, hconj_h_pa⟩ :=
    exists_prime_pow_conjNormal_ne_one G2 hG2_ne hfpf_g
  let h : G := (g : G) ^ b
  -- Step 2: Apply Part (1) to `Q := G ⧸ G2`.
  let Q := G ⧸ G2
  let π := QuotientGroup.mk' G2
  have : Group.IsMetabelian Q := by
    rw [Group.isMetabelian_iff, Subgroup.derivedSeries_quotient_eq_bot_iff]
  have hG2_inf_G1 : (G2 ⊓ _root_.commutator G).subgroupOf (_root_.commutator G) =
      G2.subgroupOf (_root_.commutator G) := by ext z; simp
  let eQcomm : (_root_.commutator G ⧸ G2.subgroupOf (_root_.commutator G)) ≃*
      _root_.commutator Q :=
    (QuotientGroup.quotientMulEquivOfEq hG2_inf_G1.symm).trans
      (Subgroup.quotientSubgroupOfCommutatorEquivCommutatorQuotient G2)
  have : IsCyclic (_root_.commutator Q) := eQcomm.symm.isCyclic.mpr hcyc12
  have hQ_comm : _root_.commutator Q = G1.map π := by
    change Subgroup.derivedSeries (G ⧸ G2) 1 = (Subgroup.derivedSeries G 1).map π
    exact (Subgroup.map_derivedSeries_eq (QuotientGroup.mk'_surjective G2) 1).symm
  have : IsCyclic (Q ⧸ _root_.commutator Q) :=
    ((QuotientGroup.quotientMulEquivOfEq hQ_comm).trans
      (QuotientGroup.quotientQuotientEquivQuotient G2 G1
        (Subgroup.derivedSeries_antitone G (by omega)))).isCyclic.mpr hcyc01
  obtain ⟨kQ, _, _, hfpfQ⟩ := Group.IsMetabelian.exists_isComplement'_commutator_zpowers (G := Q)
  obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective kQ
  let gQ : _root_.commutator Q := ⟨π (g : G), hQ_comm ▸ ⟨g.val, g.property, rfl⟩⟩
  have hord_gQ : orderOf gQ = orderOf (g : G) := by
    rw [Subgroup.orderOf_mk]
    refine dvd_antisymm (orderOf_map_dvd π (g : G)) (orderOf_dvd_iff_pow_eq_one.mpr ?_)
    have hpow_G1 : g ^ orderOf (π (g : G)) ∈ _root_.commutator G1 := by
      rw [hG1_comm, Subgroup.mem_subgroupOf, Subgroup.coe_pow, ← QuotientGroup.eq_one_iff]
      change π ((g : G) ^ orderOf (π (g : G))) = 1; rw [map_pow, pow_orderOf_eq_one]
    have hbot : g ^ orderOf (π (g : G)) ∈ (⊥ : Subgroup G1) :=
      (disjoint_iff.mp hcomp1.disjoint) ▸ ⟨hpow_G1, Subgroup.npow_mem_zpowers g _⟩
    exact congrArg Subtype.val (Subgroup.mem_bot.mp hbot)
  have hgQ_gen : ∀ z : _root_.commutator Q, z ∈ Subgroup.zpowers gQ := fun z ↦ by
    obtain ⟨q, rfl⟩ := eQcomm.surjective z
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    let u₁ : G1 := ⟨u.val, u.property⟩
    have huQ : (QuotientGroup.mk u₁ : G1 ⧸ _root_.commutator G1) ∈
        Subgroup.zpowers (QuotientGroup.mk g : G1 ⧸ _root_.commutator G1) :=
      hgQ ▸ Subgroup.mem_top _
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp huQ
    refine ⟨m, Subtype.ext ?_⟩
    rw [← QuotientGroup.mk_zpow, QuotientGroup.eq, hG1_comm, Subgroup.mem_subgroupOf] at hm
    have hmk_eq : π ((g : G) ^ m) = π (u : G) := QuotientGroup.eq.mpr (by simpa [u₁] using hm)
    have heval : ((eQcomm (QuotientGroup.mk u) : _root_.commutator Q) : Q) = π (u : G) := rfl
    rw [heval]; simpa [gQ, π] using hmk_eq
  obtain ⟨lam, hlam⟩ := Subgroup.mem_zpowers_iff.mp
    (hgQ_gen (MulAut.conjNormal (H := _root_.commutator Q) (π k) gQ))
  have hp_not_dvd_lam : ¬ (p : ℤ) ∣ lam - 1 :=
    not_dvd_sub_one_of_fixedPointFree hp (hord_gQ ▸ hpg) hlam hfpfQ
  -- Step 3: Lift `π (k * h * k⁻¹) = π (h ^ lam)` and contradict commutativity of `MulAut G2`.
  have hπ_conj_h : π (k * h * k⁻¹) = π (h ^ lam) := by
    have hπ_conj_g : π (k * (g : G) * k⁻¹) = π ((g : G) ^ lam) := by
      simpa [gQ, MulAut.conjNormal_apply, π] using (congrArg Subtype.val hlam).symm
    have hb_eq : k * h * k⁻¹ = (k * (g : G) * k⁻¹) ^ b := by simp [h, ← MulAut.conj_apply]
    rw [hb_eq, map_pow, hπ_conj_g, ← map_pow, ← zpow_natCast, ← zpow_mul, mul_comm lam,
      zpow_mul, zpow_natCast]
  have hx_mem : (k * h * k⁻¹) * (h ^ lam)⁻¹ ∈ G2 := by
    rw [← QuotientGroup.eq_one_iff]
    change π ((k * h * k⁻¹) * (h ^ lam)⁻¹) = 1
    rw [map_mul, map_inv, hπ_conj_h, mul_inv_cancel]
  let x : G2 := ⟨(k * h * k⁻¹) * (h ^ lam)⁻¹, hx_mem⟩
  have hconj_x : MulAut.conjNormal (H := G2) (x : G) = 1 := by
    ext y
    have hcomm : (x : G) * (y : G) = (y : G) * (x : G) :=
      congrArg Subtype.val (mul_comm' x y)
    rw [MulAut.conjNormal_apply, MulAut.one_apply, hcomm, mul_inv_cancel_right]
  have hconj_kh : MulAut.conjNormal (H := G2) (k * h * k⁻¹) =
      (MulAut.conjNormal (H := G2) h) ^ lam := by
    rw [show k * h * k⁻¹ = (x : G) * h ^ lam by simp [x], map_mul, hconj_x, one_mul, map_zpow]
  have hG2_map : G2.map (MulAut.conj k : G →* G) = G2 :=
    Subgroup.characteristic_iff_map_eq.mp (Subgroup.derivedSeries_characteristic G 2) _
  have hconj_eq : MulAut.conjNormal (H := G2) (k * h * k⁻¹) = MulAut.conjNormal (H := G2) h := by
    have hequiv := MulAut.congrOfMapEq_mul_conjNormal_mul_inv (N := G2) (MulAut.conj k) hG2_map h
    have : IsMulCommutative (MulAut G2) := isMulCommutative_mulAut_of_isCyclic
    rw [MulAut.conj_apply] at hequiv
    rw [← hequiv, mul_comm' (TauCeti.Subgroup.congrOfMapEq (MulAut.conj k) hG2_map),
      mul_assoc, mul_inv_cancel, mul_one]
  have hpow_lam : (MulAut.conjNormal (H := G2) h) ^ (lam - 1) = 1 := by
    rw [zpow_sub_one, ← hconj_kh, hconj_eq, mul_inv_cancel]
  obtain ⟨c, -, hc_eq⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hconj_h_pa)
  have hc_pos : 0 < c := by
    by_contra hc0; have : c = 0 := by omega
    rw [this, pow_zero] at hc_eq; exact hconj_h_ne (orderOf_eq_one_iff.mp hc_eq)
  have hp_ord : p ∣ orderOf (MulAut.conjNormal (H := G2) h) := hc_eq ▸ dvd_pow_self p hc_pos.ne'
  exact hp_not_dvd_lam
    ((Int.natCast_dvd_natCast.mpr hp_ord).trans (orderOf_dvd_iff_zpow_eq_one.mpr hpow_lam))

end CyclicDerivedFactors
