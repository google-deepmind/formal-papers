module

public import PaperLib.GroupTheory.Finite.UpperPSeries
public import PaperLib.RepresentationTheory.BrauerBlock.BlockKernel

import PaperLib.RepresentationTheory.BrauerBlock.DefectGroup
import PaperLib.RepresentationTheory.CharacterTable.LinearDegree
import TauCeti.RepresentationTheory.GrothendieckGroup.Artinian
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.PGroup
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.SymmetricThree.CharThree.Simple
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.SymmetricThree.CharTwo.Simple
import TauCeti.RingTheory.Semisimple.Schur

/-!
# Principal-Block $p$-Nilpotency and Global Linear Brauer Degrees

For a finite group $G$ and prime $p$, this module proves the principal modular block kernel
identity $\mathrm{Ker}(B_0^*) = O_{p', p}(G)$, establishes the central-norm identity
$b_0 = e_{O_{p'}(G)}$ for $p$-nilpotent groups and the principal-block $p$-nilpotency criterion
$|\mathrm{IBr}(B_0)| = 1 \iff G \text{ is } p\text{-nilpotent}$, characterizes global linear Brauer
degrees $\mathrm{IBr}(G) = \mathrm{LBr}(G)$ via $[G, G] \sqcup O^{p'}(G) \le O_p(G)$ and normal
Sylow $p$-subgroups (or normal $p$-subgroups) with commutative quotient, and provides `[Nontrivial]`
separation witnesses on $\mathrm{Sym}(3)$ at $p = 3$ and $p = 2$.

## Main declarations

* `MonoidAlgebra.piCore_compl_le_ker_ofModule_of_belongsToBlock_principalBlockIdempotent`,
  `MonoidAlgebra.brauerBlockKernel_principalBlockIdempotent`,
  `MonoidAlgebra.principalBlockIdempotent_eq_normCentralIdempotent_of_isPNilpotent`,
  `MonoidAlgebra.nonempty_linearEquiv_trivial_of_isPNilpotent`,
  `MonoidAlgebra.forall_belongsToBlock_principalBlockIdempotent_equiv_trivial_iff_isPNilpotent`,
  `MonoidAlgebra.card_belongsToBlock_principalBlockIdempotent_eq_one_iff_isPNilpotent`.
* `Sylow.exists_normal_isMulCommutative_quotient_iff_exists_isPGroup`,
  `MonoidAlgebra.finrank_isSimpleModule_eq_one_tfae`,
  `MonoidAlgebra.forall_finrank_eq_one_iff_commutator_sup_piResidual_le_pCore`,
  `MonoidAlgebra.forall_finrank_eq_one_iff_exists_sylow_normal_isMulCommutative`,
  `MonoidAlgebra.brauerCharacter_degree_eq_one_tfae`,
  `MonoidAlgebra.range_brauerCharacter_apply_one_eq_singleton_iff`.
* `MonoidAlgebra.perm_fin_three_zmod_three_witness`,
  `MonoidAlgebra.perm_fin_three_zmod_two_witness`.
-/

public section

open CategoryTheory
open scoped MonoidAlgebra Pointwise IsMulCommutative

universe u v w

namespace MonoidAlgebra

/-! ### 1. Principal-Block Kernel $O_{p', p}(G)$ and $p$-Nilpotency
( (a)) -/

section NormCornerAndPrincipalBlock

variable {F : Type u} {G : Type v} {p : ℕ} [Field F] [CharP F p] [Fact p.Prime] [Group G]
  [Finite G]

/-- The $p'$-core $O_{p'}(G)$ acts trivially on every `F[G]`-module belonging to
`principalBlockIdempotent F G`. -/
theorem piCore_compl_le_ker_ofModule_of_belongsToBlock_principalBlockIdempotent (M : Type w)
    [AddCommGroup M] [Module F[G] M] (hM : BelongsToBlock (principalBlockIdempotent F G) M) :
    Subgroup.piCore ({p}ᶜ : Set ℕ) G ≤
      (_root_.Representation.ofModule (k := F) (G := G) M).ker := by
  let K₀ := Subgroup.piCore ({p}ᶜ : Set ℕ) G
  have hndvd : ¬ p ∣ Nat.card K₀ := fun hdvd ↦
    (isPiGroup_iff_prime_dvd_card.mp (Subgroup.isPiGroup_piCore ({p}ᶜ : Set ℕ) G)) p
      (Fact.out : p.Prime) hdvd rfl
  obtain ⟨he₀_cent, he₀_aug⟩ :=
    normCentralIdempotent_mem_centralIdempotents_and_augmentation (F := F) (N := K₀) hndvd
  set b₀ := principalBlockIdempotent F G
  have he₀_b₀ : normCentralIdempotent (F := F) K₀ * b₀ = b₀ :=
    ((isBlockIdempotent_principalBlockIdempotent F G).mul_eq_zero_or_eq he₀_cent).resolve_left
      fun h0 ↦ one_ne_zero (α := F) <| by
        simpa [he₀_aug, augmentation_principalBlockIdempotent] using
          congrArg (MonoidAlgebra.augmentation F G) h0
  intro x hx; rw [Representation.mem_ker_ofModule_iff]; intro m
  calc single x (1 : F) • m = (single x (1 : F) * (normCentralIdempotent (F := F) K₀ * b₀)) • m :=
        by rw [he₀_b₀, mul_smul, belongsToBlock_iff.mp hM m]
    _ = m := by rw [← mul_assoc, single_mul_normCentralIdempotent hx, he₀_b₀,
          belongsToBlock_iff.mp hM m]

private theorem leftMulStabilizer_le_piCore_of_isBlockIdempotent {b : F[G]}
    (hb : Ring.IsBlockIdempotent b) :
    leftMulStabilizer b ≤ Subgroup.piCore ({p}ᶜ : Set ℕ) G := by
  have : HenselianRing F (⊥ : Ideal F) :=
    ⟨bot_le, fun _ _ a ha₀ _ ↦ ⟨a, Ideal.mem_bot.mp ha₀, sub_self a ▸ (⊥ : Ideal F).zero_mem⟩⟩
  have hker : RingHom.ker (algebraMap F F) = (⊥ : Ideal F) :=
    (RingHom.injective_iff_ker_eq_bot _).mp (RingHom.injective (algebraMap F F))
  have hsurj : Function.Surjective (algebraMap F F) := Function.surjective_id
  have hlift : centralLift hsurj hker hb.mem_centralIdempotents = b := by
    simpa [Algebra.algebraMap_self, mapRingHom_id] using
      mapRingHom_centralLift (G := G) hsurj hker hb.mem_centralIdempotents
  have hord := ordinaryBlockKernel_le_piCore (R := F) (F := F) (G := G) (I := ⊥) (p := p)
    hsurj hker (Fact.out : p.Prime) hb
  rwa [ordinaryBlockKernel_eq_leftMulStabilizer _ _ hb.mem_centralIdempotents, hlift] at hord

/-- **Principal Modular Block Kernel Theorem**: over any field `F` of prime characteristic `p` and
any finite group `G`,
`brauerBlockKernel (principalBlockIdempotent F G) = Subgroup.upperPSeries p G 2` ($O_{p', p}(G)$).
-/
@[simp, grind =]
theorem brauerBlockKernel_principalBlockIdempotent :
    brauerBlockKernel (principalBlockIdempotent F G) = Subgroup.upperPSeries p G 2 := by
  set b₀ := principalBlockIdempotent F G
  have hb₀ : Ring.IsBlockIdempotent b₀ := isBlockIdempotent_principalBlockIdempotent F G
  refine le_antisymm ?_ ?_
  · rw [Subgroup.le_upperPSeries_two_iff_of_normal]; intro q
    obtain ⟨z, hz, hzq⟩ := Subgroup.mem_map.mp q.property
    obtain ⟨m, hm⟩ :=
      exists_pow_p_mem_leftMulStabilizer_of_mem_brauerBlockKernel hb₀.mem_centralIdempotents hz
    refine ⟨m, Subtype.ext ?_⟩
    change (q : G ⧸ Subgroup.piCore ({p}ᶜ : Set ℕ) G) ^ p ^ m = 1
    rw [← hzq, ← map_pow, QuotientGroup.mk'_apply]
    exact (QuotientGroup.eq_one_iff _).mpr (leftMulStabilizer_le_piCore_of_isBlockIdempotent hb₀ hm)
  · rw [Subgroup.upperPSeries_two, brauerBlockKernel_def]
    refine le_iInf fun ⟨𝔪, hS, hB⟩ ↦ ?_
    have : IsSimpleModule F[G] (F[G] ⧸ 𝔪) := hS
    exact comap_pCore_le_ker_ofModule_of_le (F[G] ⧸ 𝔪)
      (piCore_compl_le_ker_ofModule_of_belongsToBlock_principalBlockIdempotent (F[G] ⧸ 𝔪) hB)

/-- When $G$ is $p$-nilpotent (`Group.IsPNilpotent p G`), `principalBlockIdempotent F G` equals the
central norm idempotent of $O_{p'}(G)$. -/
theorem principalBlockIdempotent_eq_normCentralIdempotent_of_isPNilpotent
    (hG : Group.IsPNilpotent p G) :
    principalBlockIdempotent F G =
      normCentralIdempotent (F := F) (Subgroup.piCore ({p}ᶜ : Set ℕ) G) := by
  let K₀ := Subgroup.piCore ({p}ᶜ : Set ℕ) G
  have hQ : IsPGroup p (G ⧸ K₀) := Group.isPNilpotent_iff_isPGroup_quotient_piCore.mp hG
  have hcop : ¬ p ∣ Nat.card K₀ := fun hdvd ↦
    (isPiGroup_iff_prime_dvd_card.mp (Subgroup.isPiGroup_piCore ({p}ᶜ : Set ℕ) G)) p
      (Fact.out : p.Prime) hdvd rfl
  obtain ⟨he₀_cent, he₀_aug⟩ :=
    normCentralIdempotent_mem_centralIdempotents_and_augmentation (F := F) (N := K₀) hcop
  have he₀_ne : normCentralIdempotent (F := F) K₀ ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at he₀_aug; exact zero_ne_one he₀_aug
  symm
  refine eq_principalBlockIdempotent_iff.mpr ⟨⟨he₀_cent, he₀_ne, fun c₁ c₂ hc₁ hc₂ hmul hsum ↦ ?_⟩,
    he₀_aug⟩
  let π : F[G] →ₐ[F] F[G ⧸ K₀] := mapDomainAlgHom F F (QuotientGroup.mk' K₀)
  have hc₁_cent_Q : π c₁ ∈ TauCeti.centralIdempotents F[G ⧸ K₀] := by
    refine TauCeti.mem_centralIdempotents.mpr
      ⟨(TauCeti.isIdempotentElem_of_mem_centralIdempotents hc₁).map π,
        Subring.mem_center_iff.mpr fun y ↦ ?_⟩
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add u v hu hv => rw [add_mul, mul_add, hu, hv]
    | single q r =>
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K₀ q
      have hsg : single (QuotientGroup.mk' K₀ g) r = π (single g r) := mapDomain_single.symm
      rw [hsg, ← map_mul, ← map_mul, TauCeti.mul_comm_of_mem_centralIdempotents hc₁]
  have hpair := centralIdempotents_eq_pair_of_isPGroup (F := F) (P := G ⧸ K₀) p hQ
  rw [hpair, Set.mem_insert_iff, Set.mem_singleton_iff] at hc₁_cent_Q
  rcases hc₁_cent_Q with hπ0 | hπ1
  · left
    have he₀_c₁ : normCentralIdempotent (F := F) K₀ * c₁ = c₁ := by
      rw [← hsum, add_mul, (TauCeti.isIdempotentElem_of_mem_centralIdempotents hc₁).eq,
        TauCeti.mul_comm_of_mem_centralIdempotents hc₂ c₁, hmul, add_zero]
    exact eq_zero_of_mul_normCentralIdempotent_of_mapDomainAlgHom_eq_zero hcop he₀_c₁ hπ0
  · right
    have he₀_c₂ : normCentralIdempotent (F := F) K₀ * c₂ = c₂ := by
      rw [← hsum, add_mul, hmul, zero_add,
        (TauCeti.isIdempotentElem_of_mem_centralIdempotents hc₂).eq]
    have hπ_c₂ : π c₂ = 0 := by
      have hs := congrArg π hsum
      rw [map_add, hπ1, mapDomainAlgHom_normCentralIdempotent hcop] at hs
      exact add_left_cancel (hs.trans (add_zero 1).symm)
    exact eq_zero_of_mul_normCentralIdempotent_of_mapDomainAlgHom_eq_zero hcop he₀_c₂ hπ_c₂

/-- Over any field `F` of characteristic `p`, if `G` is $p$-nilpotent then every simple
`F[G]`-module in `principalBlockIdempotent F G` is isomorphic to the trivial module. -/
theorem nonempty_linearEquiv_trivial_of_isPNilpotent (hG : Group.IsPNilpotent p G) (M : Type w)
    [AddCommGroup M] [Module F[G] M] [IsSimpleModule F[G] M]
    (hM : BelongsToBlock (principalBlockIdempotent F G) M) :
    Nonempty (M ≃ₗ[F[G]] (Representation.trivial F G F).asModule) := by
  have htop : brauerBlockKernel (principalBlockIdempotent F G) = ⊤ := by
    rwa [brauerBlockKernel_principalBlockIdempotent, ← Group.isPNilpotent_iff]
  refine TauCeti.nonempty_linearEquiv_trivial_of_forall_pow_eq_one p M fun g ↦ ⟨0, fun m ↦ ?_⟩
  rw [pow_zero, pow_one]
  exact single_smul_eq_of_mem_brauerBlockKernel (htop ▸ Subgroup.mem_top g) M hM m

/-- **Principal-Block $p$-Nilpotency Criterion (family-free form)**: every simple `F[G]`-module in
`Type (max u v w)` belonging to `principalBlockIdempotent F G` is isomorphic to the trivial module
if and only if `Group.IsPNilpotent p G`. -/
theorem forall_belongsToBlock_principalBlockIdempotent_equiv_trivial_iff_isPNilpotent :
    (∀ (M : Type (max u v w)) [AddCommGroup M] [Module F[G] M] [IsSimpleModule F[G] M],
      BelongsToBlock (principalBlockIdempotent F G) M →
        Nonempty (M ≃ₗ[F[G]] (Representation.trivial F G F).asModule)) ↔
      Group.IsPNilpotent p G := by
  refine ⟨fun h ↦ ?_, fun hG M _ _ _ hM ↦ nonempty_linearEquiv_trivial_of_isPNilpotent hG M hM⟩
  rw [Group.isPNilpotent_iff, ← brauerBlockKernel_principalBlockIdempotent (F := F), eq_top_iff]
  rintro g -; rw [mem_brauerBlockKernel_iff_forall_isSimpleModule.{u, v, w}]
  intro M _ _ _ hM m
  obtain ⟨e⟩ := h M hM
  apply e.injective; rw [e.map_smul]
  apply (Representation.trivial F G F).asModuleEquiv.injective
  rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single_one,
    Representation.trivial_apply]

end NormCornerAndPrincipalBlock

/-- **Principal-Block $p$-Nilpotency Criterion ($|\mathrm{IBr}(B_0)| = 1$)**: for any exhaustive
pairwise-nonisomorphic simple family `S : I → FGModuleCat F[G]`,
`Nat.card {i : I // BelongsToBlock (principalBlockIdempotent F G) (S i)} = 1 ↔
Group.IsPNilpotent p G`. -/
theorem card_belongsToBlock_principalBlockIdempotent_eq_one_iff_isPNilpotent
    {F G : Type u} {p : ℕ} [Field F] [CharP F p] [Fact p.Prime] [Group G] [Finite G]
    {I : Type*} (S : I → FGModuleCat.{u} F[G]) [∀ i, IsSimpleModule F[G] (S i)]
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[F[G]] S j))
    (hSexhaustive : TauCeti.IsExhaustiveSimpleFamily S) :
    Nat.card {i : I // BelongsToBlock (principalBlockIdempotent F G) (S i)} = 1 ↔
      Group.IsPNilpotent p G := by
  let _ := Fintype.ofFinite G
  have : Module.Finite F F[G] := .of_basis (MonoidAlgebra.basis G F)
  let b₀ := principalBlockIdempotent F G
  let T : FGModuleCat.{u} F[G] := FGModuleCat.of F[G]
    (_root_.Representation.trivial F G F).asModule
  have hT_simp : IsSimpleModule F[G] T :=
    (_root_.Representation.irreducible_iff_isSimpleModule_asModule
      (_root_.Representation.trivial F G F)).mp
        (_root_.Representation.isIrreducible_of_finrank_eq_one _ (Module.finrank_self F))
  obtain ⟨i₀, ⟨e₀⟩⟩ := (TauCeti.isExhaustiveSimpleFamily_iff S).mp hSexhaustive T hT_simp
  have hi₀ : BelongsToBlock b₀ (S i₀) := belongsToBlock_iff.mpr fun s ↦
    e₀.symm.injective (by rw [e₀.symm.map_smul,
      belongsToBlock_iff.mp (belongsToBlock_principalBlockIdempotent_trivial F G) (e₀.symm s)])
  refine ⟨fun hcard ↦ ?_, fun hG ↦ ?_⟩
  · obtain ⟨x₀, hx₀⟩ := Nat.card_eq_one_iff_exists.mp hcard
    have huniq : ∀ j : {i : I // BelongsToBlock b₀ (S i)}, j = ⟨i₀, hi₀⟩ :=
      fun j ↦ (hx₀ j).trans (hx₀ ⟨i₀, hi₀⟩).symm
    rw [Group.isPNilpotent_iff, ← brauerBlockKernel_principalBlockIdempotent (F := F),
      brauerBlockKernel_eq_iInf_ker_of_isExhaustiveSimpleFamily S hSexhaustive b₀, eq_top_iff]
    rintro g -; rw [Subgroup.mem_iInf]; intro j
    rw [huniq j, Representation.mem_ker_ofModule_iff]; intro s
    apply e₀.symm.injective; rw [e₀.symm.map_smul]
    apply (_root_.Representation.trivial F G F).asModuleEquiv.injective
    rw [_root_.Representation.asModuleEquiv_map_smul,
      _root_.Representation.asAlgebraHom_single_one, _root_.Representation.trivial_apply]
  · have hsub : Subsingleton {i : I // BelongsToBlock b₀ (S i)} := by
      refine ⟨fun ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ ↦ Subtype.ext (by_contra fun hne ↦ ?_)⟩
      obtain ⟨e₁⟩ := nonempty_linearEquiv_trivial_of_isPNilpotent hG (S i₁) hi₁
      obtain ⟨e₂⟩ := nonempty_linearEquiv_trivial_of_isPNilpotent hG (S i₂) hi₂
      exact (hSnoniso hne).false (e₁.trans e₂.symm)
    let _ : Unique {i : I // BelongsToBlock b₀ (S i)} := @uniqueOfSubsingleton _ hsub ⟨i₀, hi₀⟩
    exact Nat.card_unique

end MonoidAlgebra

/-! ### 2. Global Linear Brauer Degrees ( (b)) -/

/-- In any group `G` at a prime `p`, `G` has a normal Sylow $p$-subgroup `P` with `G ⧸ P`
commutative if and only if `G` has a normal $p$-subgroup `N` with `G ⧸ N` commutative. -/
theorem Sylow.exists_normal_isMulCommutative_quotient_iff_exists_isPGroup {p : ℕ} (hp : p.Prime)
    {G : Type*} [Group G] :
    (∃ P : Sylow p G, ∃ (_ : (P : Subgroup G).Normal), IsMulCommutative (G ⧸ (P : Subgroup G))) ↔
      ∃ N : Subgroup G, ∃ (_ : N.Normal), IsPGroup p N ∧ IsMulCommutative (G ⧸ N) := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨fun ⟨P, hP, hcomm⟩ ↦ ⟨P, hP, P.isPGroup, hcomm⟩, fun ⟨N, hN, hNp, hcomm⟩ ↦ ?_⟩
  obtain ⟨Q⟩ : Nonempty (Sylow p G) := inferInstance
  let H : Subgroup (G ⧸ N) := (Q : Subgroup G).map (QuotientGroup.mk' N)
  have hH_norm : H.Normal := ⟨fun x hx y ↦ by rwa [mul_comm' y x, mul_inv_cancel_right]⟩
  let K : Subgroup G := H.comap (QuotientGroup.mk' N)
  have hK_norm : K.Normal := hH_norm.comap _
  have hHp : IsPGroup p H := Q.isPGroup.map (QuotientGroup.mk' N)
  have hKp : IsPGroup p K := fun k ↦ by
    obtain ⟨a, ha⟩ := hHp ⟨QuotientGroup.mk' N k.val, k.property⟩
    have ha' : (QuotientGroup.mk' N k.val) ^ p ^ a = 1 := by
      simpa only [Subgroup.coe_pow, Subgroup.coe_one] using congrArg Subtype.val ha
    have hk_pow : (k.val) ^ p ^ a ∈ N := (QuotientGroup.eq_one_iff _).mp
      (by rwa [← map_pow, QuotientGroup.mk'_apply] at ha')
    obtain ⟨b, hb⟩ := hNp ⟨(k.val) ^ p ^ a, hk_pow⟩
    refine ⟨a + b, Subtype.ext ?_⟩
    calc (k.val) ^ p ^ (a + b) = ((k.val) ^ p ^ a) ^ p ^ b := by rw [pow_add, pow_mul]
      _ = 1 := congrArg Subtype.val hb
  have hQ_eq_K : (Q : Subgroup G) = K := le_antisymm (fun x hx ↦ Subgroup.mem_map_of_mem _ hx) <|
    (Subgroup.le_pCore_of_normal_of_isPGroup hKp).trans
      (Subgroup.pCore_eq_normalCore_sylow Q ▸ (Q : Subgroup G).normalCore_le)
  have hQ_norm : (Q : Subgroup G).Normal := hQ_eq_K.symm ▸ hK_norm
  have hN_le_Q : N ≤ (Q : Subgroup G) :=
    hQ_eq_K.symm ▸ (QuotientGroup.ker_mk' N ▸ MonoidHom.ker_le_comap _ H)
  let πNQ : G ⧸ N →* G ⧸ (Q : Subgroup G) :=
    QuotientGroup.map N (Q : Subgroup G) (MonoidHom.id G) hN_le_Q
  refine ⟨Q, hQ_norm, ⟨⟨fun u v ↦ ?_⟩⟩⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (Q : Subgroup G) u
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (Q : Subgroup G) v
  change πNQ (QuotientGroup.mk' N x) * πNQ (QuotientGroup.mk' N y) =
    πNQ (QuotientGroup.mk' N y) * πNQ (QuotientGroup.mk' N x)
  rw [← map_mul, mul_comm', map_mul]

namespace MonoidAlgebra

section LinearBrauerDegrees

section LinearDegreesField

variable {F : Type u} {G : Type v} {p : ℕ} [Field F] [CharP F p] [Fact p.Prime] [Group G]
  [Finite G]

private theorem commutator_sup_piResidual_le_ker_of_finrank_eq_one (M : Type w)
    [AddCommGroup M] [Module F[G] M]
    (h1 : let _ : Module F M := Module.restrictScalars F F[G] M; Module.finrank F M = 1) :
    commutator G ⊔ Subgroup.piResidual ({p}ᶜ : Set ℕ) G ≤
      (_root_.Representation.ofModule (k := F) (G := G) M).ker := by
  let _ : Module F M := Module.restrictScalars F F[G] M
  have : IsScalarTower F F[G] M := IsScalarTower.restrictScalars F F[G] M
  have : FiniteDimensional F M := Module.finite_of_finrank_pos (by omega)
  let ρ := _root_.Representation.ofModule' (k := F) (G := G) M
  have hρ : ρ.IsIrreducible := _root_.Representation.isIrreducible_of_finrank_eq_one ρ h1
  obtain ⟨χ, ⟨e⟩⟩ :=
    (_root_.Representation.finrank_eq_one_iff_exists_equiv_ofLinearCharacter ρ).mp h1
  have hact := (hρ.nonempty_equiv_ofLinearCharacter_iff χ).mp ⟨e⟩
  have hker_le : ρ.ker ≤ (_root_.Representation.ofModule (k := F) (G := G) M).ker :=
    fun g hg ↦ Representation.mem_ker_ofModule_iff.mpr fun m ↦ LinearMap.congr_fun hg m
  refine (sup_le (_root_.Representation.commutator_le_ker_of_finrank_eq_one ρ h1) ?_).trans hker_le
  rw [Subgroup.piResidual_compl_singleton_eq_iSup_sylow (Fact.out : p.Prime)]
  refine iSup_le fun P x hx ↦ ?_
  obtain ⟨k, hk⟩ := P.isPGroup ⟨x, hx⟩
  have hx_pow : x ^ p ^ k = 1 := congrArg Subtype.val hk
  have hsub : ((χ x : F) - 1) ^ p ^ k = 0 := by
    rw [sub_pow_char_pow, one_pow, ← Units.val_pow_eq_pow_val, ← map_pow, hx_pow, map_one,
      Units.val_one, sub_self]
  have hχ1 : (χ x : F) = 1 :=
    sub_eq_zero.mp ((pow_eq_zero_iff (pow_ne_zero k (Fact.out : p.Prime).ne_zero)).mp hsub)
  rw [MonoidHom.mem_ker, hact x, hχ1, one_smul]

private theorem finrank_eq_one_of_normal_isPGroup_isMulCommutative [Algebra.IsSchurSplit F F[G]]
    {P : Subgroup G} [P.Normal] (hP : IsPGroup p P) [IsMulCommutative (G ⧸ P)] (M : Type w)
    [AddCommGroup M] [Module F[G] M] [IsSimpleModule F[G] M] :
    (let _ : Module F M := Module.restrictScalars F F[G] M; Module.finrank F M = 1) := by
  let _ : Module F M := Module.restrictScalars F F[G] M
  have : IsScalarTower F F[G] M := IsScalarTower.restrictScalars F F[G] M
  let ρ := _root_.Representation.ofModule' (k := F) (G := G) M
  have hρ : ρ.IsIrreducible := (TauCeti.Representation.isIrreducible_ofModule'_iff M).mpr ‹_›
  have hP_ker : P ≤ ρ.ker := fun g hg ↦ LinearMap.ext fun m ↦
    Representation.mem_ker_ofModule_iff.mp (normal_isPGroup_le_ker_ofModule hP M hg) m
  let ρQ : _root_.Representation F (G ⧸ P) M := QuotientGroup.lift P ρ hP_ker
  have : IsSimpleModule F[G ⧸ P] ρQ.asModule :=
    (_root_.Representation.irreducible_iff_isSimpleModule_asModule ρQ).mp
      (quotientLift_isIrreducible hρ hP_ker)
  have : IsMulCommutative F[G ⧸ P] := ⟨⟨fun x y ↦ by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add u v hu hv => rw [add_mul, mul_add, hu, hv]
    | single q₁ c₁ =>
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp
      | add u v hu hv => rw [mul_add, add_mul, hu, hv]
      | single q₂ c₂ => rw [single_mul_single, single_mul_single, mul_comm' q₁ q₂, mul_comm c₁ c₂]⟩⟩
  exact ρQ.asModuleEquiv.symm.finrank_eq.trans
    (Algebra.IsSchurSplit.finrank_eq_one_of_isMulCommutative (k := F) (A := F[G ⧸ P]) ρQ.asModule)

/-- **Global Linear Modular Degrees (`List.TFAE`)**: over `[Field F] [CharP F p] [Fact p.Prime]`
and Schur-split `F[G]`, the following are equivalent:
1. Every simple `F[G]`-module in `Type (max u v w)` has `F`-dimension `1`.
2. `commutator G ⊔ Subgroup.piResidual {p}ᶜ G ≤ Subgroup.pCore p G`.
3. `commutator G ⊔ Subgroup.piResidual {p}ᶜ G ≤ Subgroup.piCore {p} G`.
4. `G` has a normal Sylow $p$-subgroup `P` with `G ⧸ P` commutative.
5. `G` has a normal $p$-subgroup `P` with `G ⧸ P` commutative. -/
theorem finrank_isSimpleModule_eq_one_tfae [Algebra.IsSchurSplit F F[G]] :
    List.TFAE
      [∀ (M : Type (max u v w)) [AddCommGroup M] [Module F[G] M] [IsSimpleModule F[G] M],
        (let _ : Module F M := Module.restrictScalars F F[G] M; Module.finrank F M = 1),
       commutator G ⊔ Subgroup.piResidual ({p}ᶜ : Set ℕ) G ≤ Subgroup.pCore p G,
       commutator G ⊔ Subgroup.piResidual ({p}ᶜ : Set ℕ) G ≤ Subgroup.piCore {p} G,
       ∃ P : Sylow p G, ∃ (_ : (P : Subgroup G).Normal), IsMulCommutative (G ⧸ (P : Subgroup G)),
       ∃ P : Subgroup G, ∃ (_ : P.Normal), IsPGroup p P ∧ IsMulCommutative (G ⧸ P)] := by
  tfae_have 1 → 2 := fun hall ↦ by
    rw [← iInf_ker_ofModule_simple_eq_pCore (F := F) (G := G) (p := p)]
    refine le_iInf fun ⟨𝔪, hS⟩ ↦ ?_
    have : IsSimpleModule F[G] (F[G] ⧸ 𝔪) := hS
    let e : ULift.{w} (F[G] ⧸ 𝔪) ≃ₗ[F[G]] (F[G] ⧸ 𝔪) := ULift.moduleEquiv
    have : IsSimpleModule F[G] (ULift.{w} (F[G] ⧸ 𝔪)) := IsSimpleModule.congr e
    have hu := hall (ULift.{w} (F[G] ⧸ 𝔪))
    let _ : Module F (F[G] ⧸ 𝔪) := Module.restrictScalars F F[G] (F[G] ⧸ 𝔪)
    let _ : Module F (ULift.{w} (F[G] ⧸ 𝔪)) :=
      Module.restrictScalars F F[G] (ULift.{w} (F[G] ⧸ 𝔪))
    have h1 : Module.finrank F (F[G] ⧸ 𝔪) = 1 :=
      (ULift.moduleEquiv : ULift.{w} (F[G] ⧸ 𝔪) ≃ₗ[F] (F[G] ⧸ 𝔪)).symm.finrank_eq.trans hu
    exact commutator_sup_piResidual_le_ker_of_finrank_eq_one (F[G] ⧸ 𝔪) h1
  tfae_have 2 ↔ 3 := by rw [Subgroup.piCore_singleton_eq_pCore]
  tfae_have 2 ↔ 4 := Subgroup.commutator_sup_piResidual_le_pCore_iff (Fact.out : p.Prime)
  tfae_have 4 ↔ 5 := Sylow.exists_normal_isMulCommutative_quotient_iff_exists_isPGroup
    (Fact.out : p.Prime)
  tfae_have 5 → 1 := by
    rintro ⟨P, hPn, hPp, hcomm⟩ M _ _ _
    let _ : P.Normal := hPn; let _ : IsMulCommutative (G ⧸ P) := hcomm
    exact finrank_eq_one_of_normal_isPGroup_isMulCommutative hPp M
  tfae_finish

end LinearDegreesField

section LinearDegreesFamily

variable {F G : Type u} {p : ℕ} [Field F] [CharP F p] [Fact p.Prime] [Group G] [Finite G]
  [Algebra.IsSchurSplit F F[G]] {I : Type*} (S : I → FGModuleCat.{u} F[G])
  [∀ i, IsSimpleModule F[G] (S i)]

/-- Exhaustive-family equivalence for global linear modular degrees over Schur-split `F[G]`. -/
theorem forall_finrank_eq_one_iff_commutator_sup_piResidual_le_pCore
    (hSexhaustive : TauCeti.IsExhaustiveSimpleFamily S) :
    (∀ i : I,
      (let _ : Module F (S i) := Module.restrictScalars F F[G] (S i);
        Module.finrank F (S i) = 1)) ↔
      commutator G ⊔ Subgroup.piResidual ({p}ᶜ : Set ℕ) G ≤ Subgroup.pCore p G := by
  refine ⟨fun hS1 ↦ ?_, fun hle i ↦ ?_⟩
  · rw [← iInf_ker_of_isExhaustiveSimpleFamily_eq_pCore S hSexhaustive]
    exact le_iInf fun i ↦ commutator_sup_piResidual_le_ker_of_finrank_eq_one (S i) (hS1 i)
  · have htfae :=
      (finrank_isSimpleModule_eq_one_tfae.{u, u, 0} (F := F) (G := G) (p := p)).out 2 1
    exact htfae.mp hle (S i)

/-- Exhaustive-family equivalence with a normal Sylow $p$-subgroup with abelian quotient. -/
theorem forall_finrank_eq_one_iff_exists_sylow_normal_isMulCommutative
    (hSexhaustive : TauCeti.IsExhaustiveSimpleFamily S) :
    (∀ i : I,
      (let _ : Module F (S i) := Module.restrictScalars F F[G] (S i);
        Module.finrank F (S i) = 1)) ↔
      ∃ P : Sylow p G, ∃ (_ : (P : Subgroup G).Normal),
        IsMulCommutative (G ⧸ (P : Subgroup G)) := by
  rw [forall_finrank_eq_one_iff_commutator_sup_piResidual_le_pCore S hSexhaustive,
    Subgroup.commutator_sup_piResidual_le_pCore_iff (Fact.out : p.Prime)]

end LinearDegreesFamily

section LinearDegreesPModular

variable {p : ℕ} {R K F G : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [Field K] [Algebra R K] [IsFractionRing R K]
  [CharZero K] [Field F] [Algebra R F] [Fact p.Prime] [CharP F p] [Group G] [Finite G]
  [Algebra.IsSchurSplit F F[G]] (hπ_surj : Function.Surjective (algebraMap R F))
  (hπ_ker : RingHom.ker (algebraMap R F) = IsLocalRing.maximalIdeal R)
  {I : Type*} (S : I → FGModuleCat.{u} F[G]) [∀ i, IsSimpleModule F[G] (S i)]

/-- **Global Linear Brauer Degrees (`List.TFAE` over a Schur-split $p$-modular system)**: over a
characteristic-zero $p$-modular system `(K, R, F)` with `[Algebra.IsSchurSplit F F[G]]` and an
exhaustive simple family `S : I → FGModuleCat F[G]`, all seven formulations of
$\mathrm{IBr}(G) = \mathrm{LBr}(G)$ are equivalent. -/
theorem brauerCharacter_degree_eq_one_tfae
    (hSexhaustive : TauCeti.IsExhaustiveSimpleFamily S) :
    List.TFAE
      [Set.range (fun i : I ↦ TauCeti.brauerCharacter (p := p) (K := K) hπ_surj hπ_ker (S i) 1) =
        {(1 : K)},
       ∀ i : I, (let _ : Module F (S i) := Module.restrictScalars F F[G] (S i);
        Module.finrank F (S i) = 1),
       ∀ (M : Type u) [AddCommGroup M] [Module F[G] M] [IsSimpleModule F[G] M],
        (let _ : Module F M := Module.restrictScalars F F[G] M; Module.finrank F M = 1),
       commutator G ⊔ Subgroup.piResidual ({p}ᶜ : Set ℕ) G ≤ Subgroup.pCore p G,
       commutator G ⊔ Subgroup.piResidual ({p}ᶜ : Set ℕ) G ≤ Subgroup.piCore {p} G,
       ∃ P : Sylow p G, ∃ (_ : (P : Subgroup G).Normal), IsMulCommutative (G ⧸ (P : Subgroup G)),
       ∃ P : Subgroup G, ∃ (_ : P.Normal), IsPGroup p P ∧ IsMulCommutative (G ⧸ P)] := by
  obtain ⟨i₀, -⟩ := exists_belongsToBlock_of_isExhaustiveSimpleFamily S hSexhaustive
    (isBlockIdempotent_principalBlockIdempotent F G)
  have : Nonempty I := ⟨i₀⟩
  tfae_have 1 ↔ 2 := by
    rw [Set.range_eq_singleton_iff]
    exact forall_congr' fun i ↦ by rw [TauCeti.brauerCharacter_apply_one, Nat.cast_eq_one]
  tfae_have 2 ↔ 4 := forall_finrank_eq_one_iff_commutator_sup_piResidual_le_pCore S hSexhaustive
  tfae_have 3 ↔ 4 := (finrank_isSimpleModule_eq_one_tfae.{u, u, 0} (F := F) (G := G) (p := p)).out
    1 2
  tfae_have 4 ↔ 5 := (finrank_isSimpleModule_eq_one_tfae.{u, u, 0} (F := F) (G := G) (p := p)).out
    2 3
  tfae_have 4 ↔ 6 := (finrank_isSimpleModule_eq_one_tfae.{u, u, 0} (F := F) (G := G) (p := p)).out
    2 4
  tfae_have 4 ↔ 7 := (finrank_isSimpleModule_eq_one_tfae.{u, u, 0} (F := F) (G := G) (p := p)).out
    2 5
  tfae_finish

/-- Pairwise `↔` characterizing `Set.range (fun i ↦ brauerCharacter ... (S i) 1) = {1}` by
`commutator G ⊔ Subgroup.piResidual {p}ᶜ G ≤ Subgroup.pCore p G`. -/
theorem range_brauerCharacter_apply_one_eq_singleton_iff
    (hSexhaustive : TauCeti.IsExhaustiveSimpleFamily S) :
    Set.range (fun i : I ↦ TauCeti.brauerCharacter (p := p) (K := K) hπ_surj hπ_ker (S i) 1) =
        {(1 : K)} ↔
      commutator G ⊔ Subgroup.piResidual ({p}ᶜ : Set ℕ) G ≤ Subgroup.pCore p G :=
  (brauerCharacter_degree_eq_one_tfae hπ_surj hπ_ker S hSexhaustive).out 1 4

end LinearDegreesPModular

end LinearBrauerDegrees

/-! ### 3. `[Nontrivial]` Separation Witnesses on $\mathrm{Sym}(3)$ at $p = 3$ and $p = 2$ -/

section Witnesses

private theorem isSchurSplit_of_finrank_eq_one {k A V : Type*} [Field k] [Ring A] [Algebra k A]
    [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V] [IsSimpleModule A V]
    (hdim : Module.finrank k V = 1) : Module.IsSchurSplit k A V := by
  have : FiniteDimensional k V := Module.finite_of_finrank_pos (by omega)
  let res : Module.End A V →ₗ[k] Module.End k V :=
    { toFun := fun f ↦ f.restrictScalars k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective res := fun _ _ h ↦ LinearMap.ext fun v ↦ LinearMap.congr_fun h v
  have hle : Module.finrank k (Module.End A V) ≤ 1 := by
    have h1 := LinearMap.finrank_le_finrank_of_injective hinj
    rwa [Module.finrank_linearMap k k V V, hdim, mul_one] at h1
  exact (IsSimpleModule.isSchurSplit_iff_finite_and_finrank_end_eq_one (k := k) (A := A)
    (V := V)).mpr ⟨inferInstance, le_antisymm hle (TauCeti.finrank_end_pos (k := k) (A := A)
      (S := V))⟩

private theorem isSchurSplit_zmod_three_perm_fin_three :
    Algebra.IsSchurSplit (ZMod 3) (ZMod 3)[Equiv.Perm (Fin 3)] where
  isSchurSplit_quotient 𝔪 h𝔪 := by
    have : IsSimpleModule (ZMod 3)[Equiv.Perm (Fin 3)] ((ZMod 3)[Equiv.Perm (Fin 3)] ⧸ 𝔪) := h𝔪
    let Q := (ZMod 3)[Equiv.Perm (Fin 3)] ⧸ 𝔪
    let ρ := _root_.Representation.ofModule' (k := ZMod 3) (G := Equiv.Perm (Fin 3)) Q
    have hρ : ρ.IsIrreducible := (TauCeti.Representation.isIrreducible_ofModule'_iff Q).mpr h𝔪
    rcases hρ.nonempty_equiv_trivial_or_sign_perm_fin_three with h | h
    · obtain ⟨e⟩ := h
      exact isSchurSplit_of_finrank_eq_one
        (e.toLinearEquiv.finrank_eq.trans (Module.finrank_self (ZMod 3)))
    · obtain ⟨e⟩ := h
      exact isSchurSplit_of_finrank_eq_one
        (e.toLinearEquiv.finrank_eq.trans (Module.finrank_self (ZMod 3)))

private theorem isSchurSplit_zmod_two_perm_fin_three :
    Algebra.IsSchurSplit (ZMod 2) (ZMod 2)[Equiv.Perm (Fin 3)] where
  isSchurSplit_quotient 𝔪 h𝔪 := by
    have : IsSimpleModule (ZMod 2)[Equiv.Perm (Fin 3)] ((ZMod 2)[Equiv.Perm (Fin 3)] ⧸ 𝔪) := h𝔪
    let Q := (ZMod 2)[Equiv.Perm (Fin 3)] ⧸ 𝔪
    let ρ := _root_.Representation.ofModule' (k := ZMod 2) (G := Equiv.Perm (Fin 3)) Q
    have hρ : ρ.IsIrreducible := (TauCeti.Representation.isIrreducible_ofModule'_iff Q).mpr h𝔪
    rcases hρ.nonempty_equiv_trivial_or_standard_perm_fin_three with h | h
    · obtain ⟨e⟩ := h
      exact isSchurSplit_of_finrank_eq_one
        (e.toLinearEquiv.finrank_eq.trans (Module.finrank_self (ZMod 2)))
    · obtain ⟨e⟩ := h
      let W :=
        (TauCeti.augmentationSubrepresentation (ZMod 2) (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule
      let std := TauCeti.standardRepresentation (ZMod 2) (Fin 3)
      have hdimW : Module.finrank (ZMod 2) W = 2 := by
        rw [TauCeti.finrank_augmentationSubrepresentation, Fintype.card_fin]
      have hdimQ : Module.finrank (ZMod 2) Q = 2 := e.toLinearEquiv.finrank_eq.trans hdimW
      have : FiniteDimensional (ZMod 2) Q := Module.finite_of_finrank_pos (by omega)
      have : FiniteDimensional (ZMod 2) W := Module.finite_of_finrank_pos (by omega)
      let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
      have hτ_ne : std τ ≠ 1 := fun h1 ↦ absurd
        (TauCeti.standardRepresentation_injective (k := ZMod 2) (α := Fin 3) (by decide)
          (h1.trans (map_one std).symm)) (by decide)
      obtain ⟨u, hu⟩ : ∃ u : W, (std τ - 1) u ≠ 0 := by
        by_contra! hall; exact hτ_ne (sub_eq_zero.mp (LinearMap.ext hall))
      let K : Submodule (ZMod 2) Q := LinearMap.ker (ρ τ - 1)
      let uQ : Q := e.toLinearEquiv.symm u
      have hcomm_τ : ∀ q : Q, e.toLinearEquiv (ρ τ q) = std τ (e.toLinearEquiv q) := fun q ↦
        _root_.Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap τ q
      have huQ : (ρ τ - 1) uQ ≠ 0 := fun h0 ↦ hu <| by
        have h1 := congrArg e.toLinearEquiv h0
        rw [LinearMap.sub_apply, Module.End.one_eq_id, LinearMap.id_apply, map_sub, map_zero,
          hcomm_τ, e.toLinearEquiv.apply_symm_apply] at h1
        exact h1
      have hK_ne : K ≠ ⊤ := fun htop ↦
        huQ (LinearMap.mem_ker.mp (show uQ ∈ K from htop ▸ Submodule.mem_top))
      have hdimK : Module.finrank (ZMod 2) K < 2 := (Submodule.finrank_lt hK_ne).trans_eq hdimQ
      let v : Q := (ρ τ - 1) uQ
      have hv_mem : v ∈ K := LinearMap.mem_ker.mpr <| by
        dsimp only [v]
        simp only [LinearMap.sub_apply, Module.End.one_eq_id, LinearMap.id_apply, map_sub]
        have hsq : ρ τ (ρ τ uQ) = uQ := by
          rw [← mul_apply_eq_comp, ← map_mul, Equiv.swap_mul_self, map_one, one_apply_eq_self]
        rw [hsq]
        have h2 : (2 : ZMod 2) = 0 := by decide
        calc uQ - ρ τ uQ - (ρ τ uQ - uQ)
            = (2 : ZMod 2) • uQ - (2 : ZMod 2) • ρ τ uQ := by module
          _ = 0 := by rw [h2, zero_smul, zero_smul, sub_self]
      have hv_fix : single τ (1 : ZMod 2) • v = v :=
        sub_eq_zero.mp (LinearMap.mem_ker.mp hv_mem)
      let ev : Module.End (ZMod 2)[Equiv.Perm (Fin 3)] Q →ₗ[ZMod 2] K :=
        { toFun := fun f ↦ ⟨f v, LinearMap.mem_ker.mpr <| by
            change single τ (1 : ZMod 2) • f v - f v = 0
            rw [← f.map_smul, hv_fix, sub_self]⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hev_inj : Function.Injective ev := fun f g hfg ↦ by
        have hsub : (f - g) v = 0 := congrArg Subtype.val (sub_eq_zero.mpr hfg)
        rcases LinearMap.bijective_or_eq_zero (f - g) with hbij | h0
        · exact absurd (hbij.1 (hsub.trans (map_zero _).symm)) huQ
        · exact sub_eq_zero.mp h0
      have : Module.Finite (ZMod 2) (Module.End (ZMod 2)[Equiv.Perm (Fin 3)] Q) :=
        Module.Finite.of_injective ev hev_inj
      have hle : Module.finrank (ZMod 2) (Module.End (ZMod 2)[Equiv.Perm (Fin 3)] Q) ≤ 1 :=
        Nat.lt_succ_iff.mp ((LinearMap.finrank_le_finrank_of_injective hev_inj).trans_lt hdimK)
      exact (IsSimpleModule.isSchurSplit_iff_finite_and_finrank_end_eq_one (k := ZMod 2)
        (A := (ZMod 2)[Equiv.Perm (Fin 3)]) (V := Q)).mpr
        ⟨inferInstance, le_antisymm hle (TauCeti.finrank_end_pos (k := ZMod 2)
          (A := (ZMod 2)[Equiv.Perm (Fin 3)]) (S := Q))⟩

/-- **`[Nontrivial]` separation witness on $\mathrm{Sym}(3)$ at $p = 3$**: `(ZMod 3)[S₃]` is
Schur-split and every simple `(ZMod 3)[S₃]`-module has dimension `1`, yet $S_3$ is **not**
$3$-nilpotent and `brauerBlockKernel b₀ = alternatingGroup (Fin 3)` lies strictly between `⊥` and
`⊤`. -/
theorem perm_fin_three_zmod_three_witness :
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      Algebra.IsSchurSplit (ZMod 3) (ZMod 3)[Equiv.Perm (Fin 3)] ∧
      brauerBlockKernel (principalBlockIdempotent (ZMod 3) (Equiv.Perm (Fin 3))) =
        alternatingGroup (Fin 3) ∧
      ⊥ < alternatingGroup (Fin 3) ∧
      alternatingGroup (Fin 3) < ⊤ ∧
      ¬ Group.IsPNilpotent 3 (Equiv.Perm (Fin 3)) ∧
      (∀ (M : Type) [AddCommGroup M] [Module (ZMod 3)[Equiv.Perm (Fin 3)] M]
        [IsSimpleModule (ZMod 3)[Equiv.Perm (Fin 3)] M],
        (let _ : Module (ZMod 3) M :=
          Module.restrictScalars (ZMod 3) (ZMod 3)[Equiv.Perm (Fin 3)] M;
        Module.finrank (ZMod 3) M = 1)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Algebra.IsSchurSplit (ZMod 3) (ZMod 3)[Equiv.Perm (Fin 3)] :=
    isSchurSplit_zmod_three_perm_fin_three
  have hcard_S3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by rw [Nat.card_perm, Nat.card_fin]; rfl
  have hcard_A3 : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    have h2 := two_mul_nat_card_alternatingGroup (α := Fin 3); rw [hcard_S3] at h2; omega
  have hA3_p3 : IsPGroup 3 (alternatingGroup (Fin 3)) :=
    IsPGroup.of_card (n := 1) (by rw [hcard_A3, pow_one])
  have hnot_pnil : ¬ Group.IsPNilpotent 3 (Equiv.Perm (Fin 3)) := fun hpnil ↦ by
    let K₀ := Subgroup.piCore ({3}ᶜ : Set ℕ) (Equiv.Perm (Fin 3))
    have hQ : IsPGroup 3 (Equiv.Perm (Fin 3) ⧸ K₀) :=
      Group.isPNilpotent_iff_isPGroup_quotient_piCore.mp hpnil
    have hreg : ∀ g : Equiv.Perm (Fin 3), g ^ 2 = 1 → g ∈ K₀ := fun g hg2 ↦
      pRegularSet_subset_of_isPGroup_quotient hQ <| mem_pRegularSet.mpr <|
        (isPRegularElem_of_prime_iff Fact.out g).mpr ⟨isOfFinOrder_of_finite g,
          fun hd ↦ absurd (hd.trans (orderOf_dvd_of_pow_eq_one hg2)) (by decide)⟩
    have hc : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ∈ K₀ :=
      K₀.mul_mem (hreg _ (by decide)) (hreg _ (by decide))
    have hord3 : orderOf (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) = 3 :=
      orderOf_eq_prime (by decide) (by decide)
    have hdvd3 : 3 ∣ Nat.card K₀ := by
      have hd : orderOf (⟨Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2, hc⟩ : K₀) ∣
          Nat.card K₀ := orderOf_dvd_natCard _
      rwa [← Subgroup.orderOf_coe, hord3] at hd
    exact (isPiGroup_iff_prime_dvd_card.mp
      (Subgroup.isPiGroup_piCore ({3}ᶜ : Set ℕ) (Equiv.Perm (Fin 3)))) 3 Nat.prime_three
      hdvd3 rfl
  have hb0_ker : brauerBlockKernel (principalBlockIdempotent (ZMod 3) (Equiv.Perm (Fin 3))) =
      alternatingGroup (Fin 3) := by
    have hle : alternatingGroup (Fin 3) ≤
        brauerBlockKernel (principalBlockIdempotent (ZMod 3) (Equiv.Perm (Fin 3))) := by
      rw [brauerBlockKernel_def]
      refine le_iInf fun ⟨𝔪, hS, _⟩ ↦ ?_
      have : IsSimpleModule (ZMod 3)[Equiv.Perm (Fin 3)] ((ZMod 3)[Equiv.Perm (Fin 3)] ⧸ 𝔪) := hS
      exact normal_isPGroup_le_ker_ofModule hA3_p3 _
    have hdvd := Subgroup.index_dvd_of_le hle
    rw [alternatingGroup.index_eq_two] at hdvd
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
    · exfalso; apply hnot_pnil
      rw [Group.isPNilpotent_iff, ← brauerBlockKernel_principalBlockIdempotent (F := ZMod 3)]
      exact Subgroup.index_eq_one.mp h1
    · exact Equiv.Perm.eq_alternatingGroup_of_index_eq_two h2
  have hA3_lt_top : alternatingGroup (Fin 3) < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
    have hi := alternatingGroup.index_eq_two (α := Fin 3)
    rw [htop, Subgroup.index_top] at hi; exact absurd hi (by decide)
  have hbot_lt_A3 : ⊥ < alternatingGroup (Fin 3) := bot_lt_iff_ne_bot.mpr fun hbot ↦ by
    rw [hbot, Subgroup.card_bot] at hcard_A3; exact absurd hcard_A3 (by decide)
  have hQ_comm : IsMulCommutative (Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) :=
    (isCyclic_of_prime_card alternatingGroup.index_eq_two).isMulCommutative
  have htfae3 := (finrank_isSimpleModule_eq_one_tfae.{0, 0, 0} (F := ZMod 3)
    (G := Equiv.Perm (Fin 3)) (p := 3)).out 5 1
  have hall_dim1 := htfae3.mp ⟨alternatingGroup (Fin 3), inferInstance, hA3_p3, hQ_comm⟩
  exact ⟨⟨1, Equiv.swap 0 1, by decide⟩, inferInstance, hb0_ker, hbot_lt_A3, hA3_lt_top,
    hnot_pnil, hall_dim1⟩

/-- **`[Nontrivial]` separation witness on $\mathrm{Sym}(3)$ at $p = 2$**: `(ZMod 2)[S₃]` is
Schur-split, $S_3$ is $2$-nilpotent (`brauerBlockKernel b₀ = ⊤`, $|\mathrm{IBr}(B_0)| = 1$), and
`brauerBlockKernel (1 : (ZMod 2)[S₃]) = ⊥`, while `(ZMod 2)[S₃]` possesses a $2$-dimensional simple
module (`standardRepresentation (ZMod 2) (Fin 3)`) and fails $[S_3, S_3] \sqcup O^{2'}(S_3) \le
O_2(S_3)$. -/
theorem perm_fin_three_zmod_two_witness :
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      Algebra.IsSchurSplit (ZMod 2) (ZMod 2)[Equiv.Perm (Fin 3)] ∧
      Group.IsPNilpotent 2 (Equiv.Perm (Fin 3)) ∧
      brauerBlockKernel (principalBlockIdempotent (ZMod 2) (Equiv.Perm (Fin 3))) = ⊤ ∧
      brauerBlockKernel (1 : (ZMod 2)[Equiv.Perm (Fin 3)]) = ⊥ ∧
      (∀ (M : Type) [AddCommGroup M] [Module (ZMod 2)[Equiv.Perm (Fin 3)] M]
        [IsSimpleModule (ZMod 2)[Equiv.Perm (Fin 3)] M],
        BelongsToBlock (principalBlockIdempotent (ZMod 2) (Equiv.Perm (Fin 3))) M →
          Nonempty (M ≃ₗ[(ZMod 2)[Equiv.Perm (Fin 3)]]
            (Representation.trivial (ZMod 2) (Equiv.Perm (Fin 3)) (ZMod 2)).asModule)) ∧
      ¬ (commutator (Equiv.Perm (Fin 3)) ⊔
          Subgroup.piResidual ({2}ᶜ : Set ℕ) (Equiv.Perm (Fin 3)) ≤
          Subgroup.pCore 2 (Equiv.Perm (Fin 3))) ∧
      (∃ M : FGModuleCat.{0} ((ZMod 2)[Equiv.Perm (Fin 3)]),
        IsSimpleModule ((ZMod 2)[Equiv.Perm (Fin 3)]) M ∧
          (let _ : Module (ZMod 2) M :=
            Module.restrictScalars (ZMod 2) ((ZMod 2)[Equiv.Perm (Fin 3)]) M;
          Module.finrank (ZMod 2) M = 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Algebra.IsSchurSplit (ZMod 2) (ZMod 2)[Equiv.Perm (Fin 3)] :=
    isSchurSplit_zmod_two_perm_fin_three
  obtain ⟨hnt, hpnil, -, hnot_le⟩ :=
    Group.isPNilpotent_two_and_sylow_isMulCommutative_perm_fin_three
  have hb0_ker :
      brauerBlockKernel (principalBlockIdempotent (ZMod 2) (Equiv.Perm (Fin 3))) = ⊤ := by
    rwa [brauerBlockKernel_principalBlockIdempotent, ← Group.isPNilpotent_iff]
  have h1_ker : brauerBlockKernel (1 : (ZMod 2)[Equiv.Perm (Fin 3)]) = ⊥ := by
    rw [brauerBlockKernel_one_eq_piCore, Subgroup.piCore_two_perm_fin_three_eq_bot]
  have htriv_b0 := (forall_belongsToBlock_principalBlockIdempotent_equiv_trivial_iff_isPNilpotent.{
    0, 0, 0} (F := ZMod 2) (G := Equiv.Perm (Fin 3)) (p := 2)).mpr hpnil
  have : IsArtinianRing ((ZMod 2)[Equiv.Perm (Fin 3)]) :=
    IsArtinianRing.of_finite (ZMod 2) ((ZMod 2)[Equiv.Perm (Fin 3)])
  obtain ⟨n, S, hS, -, hSexhaustive⟩ :=
    TauCeti.exists_isExhaustiveSimpleFamily ((ZMod 2)[Equiv.Perm (Fin 3)])
  let _ : ∀ i, IsSimpleModule ((ZMod 2)[Equiv.Perm (Fin 3)]) (S i) := hS
  have hnot_all1 := (forall_finrank_eq_one_iff_commutator_sup_piResidual_le_pCore
    S hSexhaustive).not.mpr hnot_le
  push Not at hnot_all1
  obtain ⟨i, hi_ne1⟩ := hnot_all1
  have hi_dim2 : (let _ : Module (ZMod 2) (S i) :=
      Module.restrictScalars (ZMod 2) ((ZMod 2)[Equiv.Perm (Fin 3)]) (S i);
      Module.finrank (ZMod 2) (S i) = 2) := by
    dsimp only
    let _ : Module (ZMod 2) (S i) :=
      Module.restrictScalars (ZMod 2) ((ZMod 2)[Equiv.Perm (Fin 3)]) (S i)
    have : IsScalarTower (ZMod 2) ((ZMod 2)[Equiv.Perm (Fin 3)]) (S i) :=
      IsScalarTower.restrictScalars (ZMod 2) ((ZMod 2)[Equiv.Perm (Fin 3)]) (S i)
    let ρ := _root_.Representation.ofModule' (k := ZMod 2) (G := Equiv.Perm (Fin 3)) (S i)
    have hρ : ρ.IsIrreducible :=
      (TauCeti.Representation.isIrreducible_ofModule'_iff (S i)).mpr (hS i)
    rcases hρ.nonempty_equiv_trivial_or_standard_perm_fin_three with h | h
    · obtain ⟨e⟩ := h
      exact (hi_ne1 (e.toLinearEquiv.finrank_eq.trans (Module.finrank_self (ZMod 2)))).elim
    · obtain ⟨e⟩ := h
      rw [e.toLinearEquiv.finrank_eq, TauCeti.finrank_augmentationSubrepresentation,
        Fintype.card_fin]
  exact ⟨hnt, inferInstance, hpnil, hb0_ker, h1_ker, htriv_b0, hnot_le, ⟨S i, hS i, hi_dim2⟩⟩

end Witnesses

end MonoidAlgebra

end
