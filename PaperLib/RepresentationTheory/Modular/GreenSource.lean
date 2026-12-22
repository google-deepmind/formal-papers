module

public import Mathlib.GroupTheory.Subgroup.Centralizer
public import PaperLib.RepresentationTheory.Modular.GreenVertex
public import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic
public import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Elementary
public import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Opposite
public import TauCeti.RepresentationTheory.Induction.Mackey.Decomposition

import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.DirectSum.Finite
import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Semiperfect
import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Uniqueness
import TauCeti.RingTheory.KrullSchmidt.Henselian

/-!
# Green Sources, $p'$-Dimension Criteria, and Mackey Off-Diagonal Splittings

Green sources `Rep.IsGreenSource P M V` (existence as indecomposable summands of
$\mathrm{Res}_P^G M$ and $N_G(P)$-conjugacy uniqueness), Higman's $k$-linear trace vanishing and
Green's $p'$-dimension Sylow vertex/source criteria, normalizer subgroup separation under
$N_G(Q) \le N$, and Mackey off-diagonal splittings `Rep.mackeyOffDiag H N V`.

## Main declarations

- `Rep.normalizerConj`, `Rep.IsGreenSource`: Green source API.
- `Rep.exists_isGreenSource`, `Rep.IsGreenSource.nonempty_retract_res`,
  `Rep.IsGreenSource.exists_normalizerConj_iso`: Green source existence and $N_G(P)$-uniqueness.
- `Rep.trace_eq_zero_of_mem_relTraceEndIdeal_of_dvd_index`, `Rep.IsGreenVertex.exists_sylow_eq`,
  `Rep.IsGreenVertex.isConjugate_sylow_of_not_dvd_finrank`,
  `Rep.IsGreenSource.not_dvd_finrank_source_of_not_dvd_finrank`: $p'$-dimension Sylow criteria.
- `Subgroup.not_isSubconjugate_subgroupOf_of_notMem`, `Rep.mackeyOffDiag`,
  `Rep.resIndMackeyOffDiagIso`, `Rep.exists_notMem_isSubconjugate_of_retract_mackeyOffDiag`:
  normalizer separation and Mackey off-diagonal splittings.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped MonoidAlgebra Pointwise

namespace Subgroup
section NormalizerSeparation
variable {G : Type*} [Group G]

private lemma mem_normalizer_of_le_inf_conj_smul {P : Subgroup G} [Finite P] {s : G}
    (hle : P ≤ P ⊓ MulAut.conj s • P) : s ∈ Subgroup.normalizer (P : Set G) := by
  have := Finite.of_equiv P (Subgroup.equivSMul (MulAut.conj s) P).toEquiv
  have hcard : Nat.card (MulAut.conj s • P : Subgroup G) = Nat.card P :=
    (Subgroup.IsConjugate.card_eq (Subgroup.isConjugate_iff.mpr ⟨s, rfl⟩)).symm
  exact Subgroup.conjAct_pointwise_smul_iff.mp
    (Subgroup.eq_of_le_of_card_ge (hle.trans inf_le_right) hcard.le).symm

/-- Every subgroup `Q ≤ G` is contained in any overgroup `N` of its normalizer `N_G(Q)`. -/
theorem le_of_normalizer_le {Q N : Subgroup G} (hQN : Subgroup.normalizer (Q : Set G) ≤ N) :
    Q ≤ N := Subgroup.le_normalizer.trans hQN

/-- Under `N_G(Q) ≤ N`, `[Finite Q]`, and `g ∉ N`, `Nat.card ↥(Q ⊓ g • Q) < Nat.card Q`. -/
theorem card_inf_conj_smul_lt_of_notMem {Q N : Subgroup G} [Finite Q]
    (hQN : Subgroup.normalizer (Q : Set G) ≤ N) {g : G} (hg : g ∉ N) :
    Nat.card ↥(Q ⊓ MulAut.conj g • Q) < Nat.card Q := by
  refine lt_of_le_of_ne (Subgroup.card_le_of_le inf_le_left) fun heq ↦ hg (hQN ?_)
  exact mem_normalizer_of_le_inf_conj_smul (Subgroup.eq_of_le_of_card_ge inf_le_left heq.ge).symm.le

/-- If `N_G(Q) ≤ N`, `[Finite Q]`, `g ∉ N`, and `P ⪯_G Q ⊓ g • Q`, then `P ≺_G Q`. -/
theorem isStrictSubconjugate_of_isSubconjugate_inf_conj_smul {Q N P : Subgroup G} [Finite Q]
    (hQN : Subgroup.normalizer (Q : Set G) ≤ N) {g : G} (hg : g ∉ N)
    (hsub : Subgroup.IsSubconjugate P (Q ⊓ MulAut.conj g • Q)) :
    Subgroup.IsStrictSubconjugate P Q := by
  have := Finite.of_injective (Subgroup.inclusion (inf_le_left : Q ⊓ MulAut.conj g • Q ≤ Q))
    (Subgroup.inclusion_injective _)
  have hlt := hsub.card_le.trans_lt (card_inf_conj_smul_lt_of_notMem hQN hg)
  exact Subgroup.isStrictSubconjugate_iff.mpr
    ⟨Subgroup.isSubconjugate_trans hsub (Subgroup.isSubconjugate_iff.mpr ⟨1, by simp⟩),
      fun hc ↦ hlt.ne hc.card_eq⟩

/-- If `[Finite Q]` and `P' ⪯_N (N ⊓ g • Q).subgroupOf N`, then `Nat.card P' ≤ Nat.card Q`. -/
theorem card_le_of_isSubconjugate_inf_conj_smul_subgroupOf {Q N : Subgroup G} [Finite Q]
    {P' : Subgroup N} {g : G}
    (hsub : Subgroup.IsSubconjugate P' ((N ⊓ MulAut.conj g • Q).subgroupOf N)) :
    Nat.card P' ≤ Nat.card Q := by
  have : Finite (MulAut.conj g • Q : Subgroup G) :=
    Finite.of_equiv Q (Subgroup.equivSMul (MulAut.conj g) Q).toEquiv
  have : Finite ↥(N ⊓ MulAut.conj g • Q) :=
    Finite.of_injective (Subgroup.inclusion inf_le_right) (Subgroup.inclusion_injective _)
  let eqSub := Subgroup.subgroupOfEquivOfLe (inf_le_left : N ⊓ MulAut.conj g • Q ≤ N)
  have : Finite ↥((N ⊓ MulAut.conj g • Q).subgroupOf N) := Finite.of_equiv _ eqSub.symm.toEquiv
  calc Nat.card P' ≤ Nat.card ↥((N ⊓ MulAut.conj g • Q).subgroupOf N) := hsub.card_le
    _ = Nat.card ↥(N ⊓ MulAut.conj g • Q) := Nat.card_congr eqSub.toEquiv
    _ ≤ Nat.card (MulAut.conj g • Q : Subgroup G) := Subgroup.card_le_of_le inf_le_right
    _ = Nat.card Q := (Subgroup.IsConjugate.card_eq (Subgroup.isConjugate_iff.mpr ⟨g, rfl⟩)).symm

/-- **Normalizer separation in `N`**: if `N_G(Q) ≤ N`, `[Finite Q]`, `g ∉ N`, and
`P' ⪯_N (N ⊓ g • Q).subgroupOf N`, then `¬ (Q.subgroupOf N ⪯_N P')`. -/
theorem not_isSubconjugate_subgroupOf_of_notMem {Q N : Subgroup G} [Finite Q]
    (hQN : Subgroup.normalizer (Q : Set G) ≤ N) {P' : Subgroup N} {g : G} (hg : g ∉ N)
    (hsub : Subgroup.IsSubconjugate P' ((N ⊓ MulAut.conj g • Q).subgroupOf N)) :
    ¬ Subgroup.IsSubconjugate (Q.subgroupOf N) P' := by
  intro hQsub
  rcases Subgroup.isSubconjugate_iff.mp (Subgroup.isSubconjugate_trans hQsub hsub) with ⟨n, hn⟩
  have hQleN : Q ≤ N := le_of_normalizer_le hQN
  have hle_Q : MulAut.conj (g⁻¹ * (n : G)) • Q ≤ Q := fun x hx ↦ by
    have hx' := (TauCeti.mem_conj_smul (g⁻¹ * (n : G)) Q x).mp hx
    let q0 : N := ⟨(g⁻¹ * (n : G))⁻¹ * x * (g⁻¹ * (n : G)), hQleN hx'⟩
    have hconj_q0 : n * q0 * n⁻¹ ∈ MulAut.conj n • Q.subgroupOf N := by
      rw [TauCeti.mem_conj_smul]
      have hq : n⁻¹ * (n * q0 * n⁻¹) * n = q0 := by group
      rw [hq]; exact hx'
    have hgq := (TauCeti.mem_conj_smul g Q _).mp (Subgroup.mem_subgroupOf.mp (hn hconj_q0)).2
    rwa [show g⁻¹ * ↑(n * q0 * n⁻¹) * g = x by simp [q0]; group] at hgq
  have hcard : Nat.card (MulAut.conj (g⁻¹ * (n : G)) • Q : Subgroup G) = Nat.card Q :=
    (Subgroup.IsConjugate.card_eq (Subgroup.isConjugate_iff.mpr ⟨g⁻¹ * (n : G), rfl⟩)).symm
  have hgn := hQN
    (Subgroup.conjAct_pointwise_smul_iff.mp (Subgroup.eq_of_le_of_card_ge hle_Q hcard.ge))
  exact hg ((by group : g = (n : G) * (g⁻¹ * (n : G))⁻¹) ▸ N.mul_mem n.property (N.inv_mem hgn))

/-- Under `N_G(Q) ≤ N`, `[Finite Q]`, `g ∉ N`, and `P' ⪯_N (N ⊓ g • Q).subgroupOf N`, `P'` is
never `N`-conjugate to `Q.subgroupOf N`. -/
theorem not_isConjugate_subgroupOf_of_notMem {Q N : Subgroup G} [Finite Q]
    (hQN : Subgroup.normalizer (Q : Set G) ≤ N) {P' : Subgroup N} {g : G} (hg : g ∉ N)
    (hsub : Subgroup.IsSubconjugate P' ((N ⊓ MulAut.conj g • Q).subgroupOf N)) :
    ¬ Subgroup.IsConjugate P' (Q.subgroupOf N) :=
  fun hc ↦ not_isSubconjugate_subgroupOf_of_notMem hQN hg hsub
    (Subgroup.isConjugate_symm hc).isSubconjugate

/-- If `Q ≤ N` is a `p`-group whose image `Q.subgroupOf N` is normal of index coprime to `p` in
`N` (i.e. a normal Sylow `p`-subgroup of `N`), then trivial intersection `Q ⊓ g • Q = ⊥` outside
`N` implies `N ⊓ g • Q = ⊥` outside `N`. -/
theorem inf_conj_smul_eq_bot_of_ti_of_normal_sylow (p : ℕ) [Fact p.Prime] {Q N : Subgroup G}
    (hQleN : Q ≤ N) (hQp : IsPGroup p Q) [(Q.subgroupOf N).Normal]
    (hndvd : ¬ p ∣ (Q.subgroupOf N).index)
    (hTI : ∀ g : G, g ∉ N → Q ⊓ MulAut.conj g • Q = ⊥) :
    ∀ g : G, g ∉ N → N ⊓ MulAut.conj g • Q = ⊥ := by
  intro g hg
  let K_G : Subgroup G := N ⊓ MulAut.conj g • Q
  have hKg_p : IsPGroup p K_G :=
    (hQp.of_equiv (Subgroup.equivSMul (MulAut.conj g) Q)).of_injective
      (Subgroup.inclusion inf_le_right) (Subgroup.inclusion_injective _)
  let K_N : Subgroup N := K_G.subgroupOf N
  have hKn_p : IsPGroup p K_N :=
    hKg_p.of_equiv (Subgroup.subgroupOfEquivOfLe (inf_le_left : K_G ≤ N)).symm
  have hQN_p := hQp.of_equiv (Subgroup.subgroupOfEquivOfLe hQleN).symm
  let S_Q : Sylow p N := hQN_p.toSylow hndvd
  have hKn_le : K_N ≤ S_Q.toSubgroup :=
    S_Q.maximal_isPGroup.le_of_ge (hQN_p.to_sup_of_normal_left hKn_p) le_sup_left |>
      le_sup_right.trans
  have hKG_le_Q : K_G ≤ Q := fun x hx ↦
    Subgroup.mem_subgroupOf.mp (hKn_le (show (⟨x, hx.1⟩ : N) ∈ K_N from hx))
  exact le_bot_iff.mp ((le_inf hKG_le_Q inf_le_right).trans_eq (hTI g hg))

end NormalizerSeparation
end Subgroup

namespace Rep
universe u
noncomputable section

attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

section KrullSchmidtHelpers
variable {k G : Type u} [CommRing k] [Group G]

/-- Canonical isomorphism between `Rep.of (Representation.directSum _)` and `Limits.biproduct`
for a finite `Type u`-indexed family of representations. -/
def directSumIsoBiproduct {ι : Type u} [Finite ι] (B : ι → Rep.{u} k G) :
    Rep.of (Representation.directSum fun i ↦ (B i).ρ) ≅ biproduct B := by
  classical
  let _ := Fintype.ofFinite ι
  let ιMap (i : ι) : B i ⟶ Rep.of (Representation.directSum fun j ↦ (B j).ρ) :=
    Rep.ofHom ⟨DirectSum.lof k ι (fun j ↦ (B j : Type u)) i, fun _ ↦ LinearMap.ext fun _ ↦ by simp⟩
  let πMap (i : ι) : Rep.of (Representation.directSum fun j ↦ (B j).ρ) ⟶ B i :=
    Rep.ofHom ⟨DirectSum.component k ι (fun j ↦ (B j : Type u)) i,
      fun _ ↦ LinearMap.ext fun _ ↦ rfl⟩
  have hsame (i : ι) : ιMap i ≫ πMap i = 𝟙 (B i) := by ext; simp [ιMap, πMap]
  have hne {i j : ι} (hij : i ≠ j) : ιMap i ≫ πMap j = 0 := by
    ext v
    change DirectSum.component k ι (fun a ↦ (B a : Type u)) j
      (DirectSum.lof k ι (fun a ↦ (B a : Type u)) i v) = 0
    rw [DirectSum.component.of, dite_eq_right_iff.mpr fun h ↦ (hij h).elim]
  refine ⟨biproduct.lift πMap, biproduct.desc ιMap, ?_, ?_⟩
  · refine Rep.hom_ext (Representation.IntertwiningMap.ext
      (DirectSum.linearMap_ext k fun i ↦ LinearMap.ext fun v ↦ ?_))
    have hcomp : ιMap i ≫ (biproduct.lift πMap ≫ biproduct.desc ιMap) = ιMap i := by
      rw [biproduct.lift_desc, Preadditive.comp_sum]
      refine (Finset.sum_eq_single i (fun j _ hji ↦ ?_)
        (fun hi ↦ (hi (Finset.mem_univ i)).elim)).trans ?_
      · rw [← Category.assoc, hne hji.symm, zero_comp]
      · rw [← Category.assoc, hsame i, Category.id_comp]
    exact congrArg (fun f : B i ⟶ _ ↦ f.hom v) hcomp
  · refine biproduct.hom_ext' _ _ fun i ↦ biproduct.hom_ext _ _ fun j ↦ ?_
    simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.id_comp,
      biproduct.ι_π]
    split_ifs with hij
    · subst hij; exact hsame i
    · exact hne hij

/-- Any retract `X` of a `k`-finite representation `Y` in `Rep k G` is `k`-finite. -/
theorem module_finite_of_retract {X Y : Rep.{u} k G} [Module.Finite k Y] (r : Retract X Y) :
    Module.Finite k X :=
  Module.Finite.of_surjective r.r.hom.toLinearMap fun x ↦
    ⟨r.i.hom x, congrArg (fun f : X ⟶ X ↦ f.hom x) r.retract⟩

private lemma module_finite_biproduct {ι : Type u} [Finite ι] (B : ι → Rep.{u} k G)
    [∀ i, Module.Finite k (B i)] : Module.Finite k (biproduct B : Rep.{u} k G) := by
  cases nonempty_fintype ι
  let e := directSumIsoBiproduct B
  exact Module.Finite.of_surjective e.hom.hom.toLinearMap fun x ↦
    ⟨e.inv.hom x, congrArg (fun f : biproduct B ⟶ biproduct B ↦ f.hom x) e.inv_hom_id⟩

/-- If `End X` is a local ring and `X` is a retract of a finite biproduct `⨁ i, B i` in `Rep k G`,
then `X` is a retract of `B i` for some index `i`. -/
theorem exists_retract_of_retract_biproduct {ι : Type*} [Finite ι] {X : Rep.{u} k G}
    [IsLocalRing (End X)] {B : ι → Rep.{u} k G} [HasBiproduct B] (r : Retract X (biproduct B)) :
    ∃ i : ι, Nonempty (Retract X (B i)) :=
  TauCeti.exists_nonempty_retract_of_retract_biproduct B r

/-- Any retract between indecomposable objects in `Rep k G` is an isomorphism. -/
theorem nonempty_iso_of_retract_indecomposable {X Y : Rep.{u} k G}
    (hX : Indecomposable X) (hY : Indecomposable Y) (r : Retract X Y) : Nonempty (X ≅ Y) := by
  have _ : IsIso r.i := TauCeti.isIso_of_isIso_comp
    (fun h ↦ hX.1 ((IsZero.iff_id_eq_zero X).mpr h))
    (fun _ he ↦ TauCeti.idempotent_eq_zero_or_id_of_indecomposable hY he)
    r.i r.r (r.retract ▸ inferInstance)
  exact ⟨asIso r.i⟩

/-- **Krull–Schmidt decomposition in `Rep K G`**: every finite-dimensional representation `X` over
a field `K` is isomorphic to a finite biproduct of finite-dimensional indecomposable objects with
local endomorphism rings. -/
theorem exists_indecomposable_iso_biproduct_of_field {K : Type u} [Field K]
    (X : Rep.{u} K G) [Module.Finite K X] :
    ∃ (n : ℕ) (P : Fin n → Rep.{u} K G), (∀ i, Indecomposable (P i)) ∧
      (∀ i, Module.Finite K (P i)) ∧ (∀ i, IsLocalRing (End (P i))) ∧
      Nonempty (X ≅ biproduct P) := by
  obtain ⟨n, f, hf, hloc⟩ := TauCeti.exists_completeOrthogonalIdempotents_isLocalRing_corner_end K X
  obtain ⟨P, hP_loc, ⟨e⟩⟩ := hf.exists_iso_biproduct_of_isLocalRing_corner hloc
  exact ⟨n, P, fun i ↦ @TauCeti.indecomposable_of_isLocalRing_end _ _ _ _ _ (hP_loc i),
    fun i ↦ module_finite_of_retract ⟨biproduct.ι P i ≫ e.inv, e.hom ≫ biproduct.π P i, by simp⟩,
    hP_loc, ⟨e⟩⟩

/-- **Krull–Schmidt biproduct cancellation in `Rep K G`**: if `W` is finite-dimensional over a
field `K` and `W ⊞ R₁ ≅ W ⊞ R₂`, then `Nonempty (R₁ ≅ R₂)`. -/
theorem nonempty_iso_right_of_biprod_iso {K : Type u} [Field K] {W R₁ R₂ : Rep.{u} K G}
    [Module.Finite K W] (e : W ⊞ R₁ ≅ W ⊞ R₂) : Nonempty (R₁ ≅ R₂) := by
  let E := Rep.equivalenceModuleMonoidAlgebra.{u} (k := K) (G := G)
  have : PreservesBinaryBiproducts E.functor :=
    preservesBinaryBiproducts_of_preservesBiproducts E.functor
  let eMod₁ := E.functor.mapBiprod W R₁ ≪≫ ModuleCat.biprodIsoProd _ _
  let eMod₂ := E.functor.mapBiprod W R₂ ≪≫ ModuleCat.biprodIsoProd _ _
  let linEq : (R₁.ρ.asModule × W.ρ.asModule) ≃ₗ[K[G]] (R₂.ρ.asModule × W.ρ.asModule) :=
    (LinearEquiv.prodComm K[G] R₁.ρ.asModule W.ρ.asModule).trans <|
      (eMod₁.symm ≪≫ E.functor.mapIso e ≪≫ eMod₂).toLinearEquiv.trans <|
        LinearEquiv.prodComm K[G] W.ρ.asModule R₂.ρ.asModule
  have : Module.Finite K W.ρ.asModule := Module.Finite.equiv W.ρ.asModuleEquiv.symm
  obtain ⟨eR⟩ := TauCeti.nonempty_linearEquiv_of_prod_linearEquiv_of_henselianRing (R := K) ⟨linEq⟩
  exact ⟨E.fullyFaithfulFunctor.preimageIso eR.toModuleIso⟩

/-- Transitivity of relative projectivity under induction from `N ≤ G`: if `W : Rep k N` is
relatively `H_N`-projective, then `Rep.ind N.subtype W` is relatively `(H_N.map N.subtype)`-
projective in `Rep k G`. -/
theorem IsRelProjective.ind_map_subtype {N : Subgroup G} {H_N : Subgroup N}
    {W : Rep.{u} k N} (hW : W.IsRelProjective H_N) :
    (Rep.ind N.subtype W).IsRelProjective (H_N.map N.subtype) := by
  let L : Subgroup G := H_N.map N.subtype
  have hLN : L ≤ N := Subgroup.map_subtype_le H_N
  have hsub : L.subgroupOf N = H_N := by
    ext x; rw [Subgroup.mem_subgroupOf, Subgroup.mem_map]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ N.subtype_injective hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  rw [← hsub] at hW
  obtain ⟨A, iA, rA, hirA⟩ := Rep.isRelProjective_iff_exists_retract_ind.mp hW
  have hRet := (⟨iA, rA, hirA⟩ : Retract W _).map (Rep.indFunctor k N.subtype)
  let eTrans := (TauCeti.Rep.indFunctorSubgroupOfIso hLN).app A
  exact ((Rep.isRelProjective_ind L _).of_iso eTrans.symm).of_retract hRet.i hRet.r hRet.retract

end KrullSchmidtHelpers

section GreenSourceDefs
variable {k G : Type u} [CommRing k] [Group G]

/-- Inner conjugation `x ↦ X.ρ n x` gives `Rep.res (MulAut.conj n).symm.toMonoidHom X ≅ X`. -/
def resConjSymmIso (n : G) (X : Rep.{u} k G) :
    Rep.res (MulAut.conj n).symm.toMonoidHom X ≅ X where
  hom := Rep.ofHom ⟨X.ρ n, fun g ↦ LinearMap.ext fun x ↦ by
    change X.ρ n (X.ρ (n⁻¹ * g * n) x) = X.ρ g (X.ρ n x)
    simp only [← mul_apply_eq_comp, ← map_mul]; group⟩
  inv := Rep.ofHom ⟨X.ρ n⁻¹, fun g ↦ LinearMap.ext fun x ↦ by
    change X.ρ n⁻¹ (X.ρ g x) = X.ρ (n⁻¹ * g * n) (X.ρ n⁻¹ x)
    simp only [← mul_apply_eq_comp, ← map_mul]; group⟩
  hom_inv_id := Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun (x : X.V) ↦ by
    change X.ρ n⁻¹ (X.ρ n x) = x; simp [← mul_apply_eq_comp, ← map_mul]))
  inv_hom_id := Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun (x : X.V) ↦ by
    change X.ρ n (X.ρ n⁻¹ x) = x; simp [← mul_apply_eq_comp, ← map_mul]))

@[simp, grind =] theorem resConjSymmIso_hom_apply (n : G) (X : Rep.{u} k G) (x : X) :
    (resConjSymmIso n X).hom.hom x = X.ρ n x := rfl

@[simp, grind =] theorem resConjSymmIso_inv_apply (n : G) (X : Rep.{u} k G) (x : X) :
    (resConjSymmIso n X).inv.hom x = X.ρ n⁻¹ x := rfl

/-- Normalizer twist ${}^n V \in \mathrm{Rep}_k(P)$ restricting `V` along `u ↦ n⁻¹ u n` for
`n ∈ Subgroup.normalizer (P : Set G)`. -/
abbrev normalizerConj (P : Subgroup G) {n : G}
    (hn : n ∈ Subgroup.normalizer (P : Set G)) (V : Rep.{u} k P) : Rep.{u} k P :=
  Rep.res (P.normalizerMonoidHom ⟨n, hn⟩).symm.toMonoidHom V

theorem normalizerConj_def (P : Subgroup G) {n : G}
    (hn : n ∈ Subgroup.normalizer (P : Set G)) (V : Rep.{u} k P) :
    normalizerConj P hn V = Rep.res (P.normalizerMonoidHom ⟨n, hn⟩).symm.toMonoidHom V := rfl

/-- `Rep.normalizerConj` preserves indecomposability in `Rep k P`. -/
theorem indecomposable_normalizerConj_iff (P : Subgroup G) {n : G}
    (hn : n ∈ Subgroup.normalizer (P : Set G)) (V : Rep.{u} k P) :
    Indecomposable (Rep.normalizerConj P hn V) ↔ Indecomposable V := by
  let E := MulEquiv.resFunctorEquiv (k := k) (P.normalizerMonoidHom ⟨n, hn⟩).symm
  have hobj : E.functor.obj V = Rep.normalizerConj P hn V := by
    rw [MulEquiv.resFunctorEquiv_functor]
  refine ⟨fun h ↦ (E.inverse.indecomposable_obj_of_map_bijective (hobj ▸ h)
    (E.fullyFaithfulInverse.map_bijective _ _)).of_iso (E.unitIso.app V).symm,
    fun h ↦ hobj ▸ E.functor.indecomposable_obj_of_map_bijective h
      (E.fullyFaithfulFunctor.map_bijective _ _)⟩

/-- Canonical `G`-isomorphism
`Rep.ind P.subtype (Rep.normalizerConj P hn V) ≅ Rep.ind P.subtype V`. -/
def indNormalizerConjIso (P : Subgroup G) {n : G}
    (hn : n ∈ Subgroup.normalizer (P : Set G)) (V : Rep.{u} k P) :
    Rep.ind P.subtype (Rep.normalizerConj P hn V) ≅ Rep.ind P.subtype V :=
  let eAut := (P.normalizerMonoidHom ⟨n, hn⟩).symm
  have hcomp : P.subtype.comp eAut.symm.toMonoidHom =
      (MulAut.conj n).toMonoidHom.comp P.subtype :=
    MonoidHom.ext fun u ↦ Subgroup.normalizerMonoidHom_apply_apply_coe P ⟨n, hn⟩ u
  (Rep.indFunctor k P.subtype).mapIso ((TauCeti.Rep.indFunctorMulEquivIso eAut.symm).symm.app V) ≪≫
    (TauCeti.Rep.indFunctorCompIso eAut.symm.toMonoidHom P.subtype).app V ≪≫
    (eqToIso (congrArg (Rep.indFunctor.{u} k) hcomp)).app V ≪≫
    ((TauCeti.Rep.indFunctorCompIso P.subtype (MulAut.conj n).toMonoidHom).symm).app V ≪≫
    (TauCeti.Rep.indFunctorMulEquivIso (MulAut.conj n)).app (Rep.ind P.subtype V) ≪≫
    resConjSymmIso n (Rep.ind P.subtype V)

/-- Normalizer twist on `Rep.res P.subtype M` is canonically isomorphic to `Rep.res P.subtype M`. -/
def normalizerConjResIso (P : Subgroup G) {n : G}
    (hn : n ∈ Subgroup.normalizer (P : Set G)) (M : Rep.{u} k G) :
    Rep.normalizerConj P hn (Rep.res P.subtype M) ≅ Rep.res P.subtype M where
  hom := Rep.ofHom ⟨M.ρ n, fun u ↦ LinearMap.ext fun m ↦ by
    change M.ρ n (M.ρ ((P.normalizerMonoidHom ⟨n, hn⟩).symm u : G) m) = M.ρ (u : G) (M.ρ n m)
    simp only [Subgroup.normalizerMonoidHom_apply_symm_apply_coe, ← mul_apply_eq_comp, ← map_mul]
    group⟩
  inv := Rep.ofHom ⟨M.ρ n⁻¹, fun u ↦ LinearMap.ext fun m ↦ by
    change M.ρ n⁻¹ (M.ρ (u : G) m) = M.ρ ((P.normalizerMonoidHom ⟨n, hn⟩).symm u : G) (M.ρ n⁻¹ m)
    simp only [Subgroup.normalizerMonoidHom_apply_symm_apply_coe, ← mul_apply_eq_comp, ← map_mul]
    group⟩
  hom_inv_id := Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun (m : M.V) ↦ by
    change M.ρ n⁻¹ (M.ρ n m) = m; simp [← mul_apply_eq_comp, ← map_mul]))
  inv_hom_id := Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun (m : M.V) ↦ by
    change M.ρ n (M.ρ n⁻¹ m) = m; simp [← mul_apply_eq_comp, ← map_mul]))

@[simp, grind =] theorem normalizerConjResIso_hom_apply (P : Subgroup G) {n : G}
    (hn : n ∈ Subgroup.normalizer (P : Set G)) (M : Rep.{u} k G) (m : M) :
    (normalizerConjResIso P hn M).hom.hom m = M.ρ n m := rfl

@[simp, grind =] theorem normalizerConjResIso_inv_apply (P : Subgroup G) {n : G}
    (hn : n ∈ Subgroup.normalizer (P : Set G)) (M : Rep.{u} k G) (m : M) :
    (normalizerConjResIso P hn M).inv.hom m = M.ρ n⁻¹ m := rfl

/-- Canonical `G`-isomorphism
`Rep.ind (MulAut.conj g • P).subtype (TauCeti.conjRep g V) ≅ Rep.ind P.subtype V`. -/
def indConjRepIso (P : Subgroup G) (g : G) (V : Rep.{u} k P) :
    Rep.ind (MulAut.conj g • P).subtype (TauCeti.conjRep g V) ≅ Rep.ind P.subtype V :=
  let eConj := TauCeti.conjSubgroupEquiv g P
  have hcomp : (MulAut.conj g • P).subtype.comp eConj.symm.toMonoidHom =
      (MulAut.conj g).toMonoidHom.comp P.subtype :=
    MonoidHom.ext fun x ↦ TauCeti.coe_conjSubgroupEquiv_symm_apply g P x
  (Rep.indFunctor k (MulAut.conj g • P).subtype).mapIso
      ((TauCeti.Rep.indFunctorMulEquivIso eConj.symm).symm.app V) ≪≫
    (TauCeti.Rep.indFunctorCompIso eConj.symm.toMonoidHom (MulAut.conj g • P).subtype).app V ≪≫
    (eqToIso (congrArg (Rep.indFunctor.{u} k) hcomp)).app V ≪≫
    ((TauCeti.Rep.indFunctorCompIso P.subtype (MulAut.conj g).toMonoidHom).symm).app V ≪≫
    (TauCeti.Rep.indFunctorMulEquivIso (MulAut.conj g)).app (Rep.ind P.subtype V) ≪≫
    resConjSymmIso g (Rep.ind P.subtype V)

/-- `V : Rep k P` is a **Green source** of `M : Rep k G` at `P ≤ G` if `M.IsGreenVertex P`,
`Indecomposable V`, and `M` is a retract of `Rep.ind P.subtype V`. -/
def IsGreenSource (P : Subgroup G) (M : Rep.{u} k G) (V : Rep.{u} k P) : Prop :=
  M.IsGreenVertex P ∧ Indecomposable V ∧ Nonempty (Retract M (Rep.ind P.subtype V))

theorem isGreenSource_def (P : Subgroup G) (M : Rep.{u} k G) (V : Rep.{u} k P) :
    IsGreenSource P M V =
      (M.IsGreenVertex P ∧ Indecomposable V ∧ Nonempty (Retract M (Rep.ind P.subtype V))) := rfl

@[simp, grind =] theorem isGreenSource_iff {P : Subgroup G} {M : Rep.{u} k G} {V : Rep.{u} k P} :
    IsGreenSource P M V ↔
      M.IsGreenVertex P ∧ Indecomposable V ∧ Nonempty (Retract M (Rep.ind P.subtype V)) := Iff.rfl

/-- Projection from `Rep.IsGreenSource` to `Rep.IsGreenVertex`. -/
theorem IsGreenSource.isGreenVertex {P : Subgroup G} {M : Rep.{u} k G} {V : Rep.{u} k P}
    (h : IsGreenSource P M V) : M.IsGreenVertex P := h.1

/-- Projection from `Rep.IsGreenSource` to `Indecomposable V`. -/
theorem IsGreenSource.indecomposable_source {P : Subgroup G} {M : Rep.{u} k G} {V : Rep.{u} k P}
    (h : IsGreenSource P M V) : Indecomposable V := h.2.1

/-- Projection from `Rep.IsGreenSource` to `Nonempty (Retract M (Rep.ind P.subtype V))`. -/
theorem IsGreenSource.nonempty_retract_ind {P : Subgroup G} {M : Rep.{u} k G} {V : Rep.{u} k P}
    (h : IsGreenSource P M V) : Nonempty (Retract M (Rep.ind P.subtype V)) := h.2.2

/-- Transport of `Rep.IsGreenSource` along isomorphisms of `M` and `V`. -/
theorem IsGreenSource.of_iso {P : Subgroup G} {M M' : Rep.{u} k G} {V V' : Rep.{u} k P}
    (eM : M ≅ M') (eV : V ≅ V') (h : IsGreenSource P M V) : IsGreenSource P M' V' :=
  let ⟨r⟩ := h.2.2
  ⟨h.1.of_iso eM, h.2.1.of_iso eV,
    ⟨(Retract.ofIso eM.symm).trans (r.trans (Retract.ofIso ((Rep.indFunctor k _).mapIso eV)))⟩⟩

/-- Isomorphism invariance of `Rep.IsGreenSource`. -/
theorem isGreenSource_congr {P : Subgroup G} {M M' : Rep.{u} k G} {V V' : Rep.{u} k P}
    (eM : M ≅ M') (eV : V ≅ V') : IsGreenSource P M V ↔ IsGreenSource P M' V' :=
  ⟨fun h ↦ h.of_iso eM eV, fun h ↦ h.of_iso eM.symm eV.symm⟩

/-- Conjugating a Green source `(P, V)` by `g : G` yields a Green source `(g • P, conjRep g V)`. -/
theorem IsGreenSource.conj_smul {P : Subgroup G} {M : Rep.{u} k G} {V : Rep.{u} k P} (g : G)
    (h : IsGreenSource P M V) : IsGreenSource (MulAut.conj g • P) M (TauCeti.conjRep g V) := by
  obtain ⟨r⟩ := h.2.2
  let E := TauCeti.conjRepEquiv (k := k) g P
  have hInd := E.functor.indecomposable_obj_of_map_bijective h.2.1
    (E.fullyFaithfulFunctor.map_bijective _ _)
  rw [TauCeti.conjRepEquiv_functor] at hInd
  exact ⟨h.1.conj_smul g, hInd, ⟨r.trans (Retract.ofIso (indConjRepIso P g V).symm)⟩⟩

/-- Twisting a Green source `V` at `P` by `n ∈ N_G(P)` yields another Green source at `P`. -/
theorem IsGreenSource.normalizerConj {P : Subgroup G} {M : Rep.{u} k G} {V : Rep.{u} k P}
    {n : G} (hn : n ∈ Subgroup.normalizer (P : Set G)) (h : IsGreenSource P M V) :
    IsGreenSource P M (Rep.normalizerConj P hn V) :=
  let ⟨r⟩ := h.2.2
  ⟨h.1, (indecomposable_normalizerConj_iff P hn V).mpr h.2.1,
    ⟨r.trans (Retract.ofIso (indNormalizerConjIso P hn V).symm)⟩⟩

end GreenSourceDefs

section MackeyOffDiagonal
variable {k G : Type u} [CommRing k] [Group G]

/-- For `H ≤ N`, the representative `d.out` of `d ∈ N \ G / H` lies in `N` iff `d = ⟦1⟧`. -/
theorem doubleCoset_out_mem_iff_eq_mk_one {H N : Subgroup G} (hHN : H ≤ N)
    (d : DoubleCoset.Quotient (N : Set G) (H : Set G)) :
    d.out ∈ N ↔ d = DoubleCoset.mk N H (1 : G) := by
  refine ⟨fun hd ↦ ?_, fun hd ↦ ?_⟩
  · rw [← DoubleCoset.out_eq' d, eq_comm]
    exact DoubleCoset.eq.mpr ⟨d.out, hd, 1, H.one_mem, by simp⟩
  · subst hd
    obtain ⟨n, hn, h, hh, heq⟩ := DoubleCoset.eq.mp
      (DoubleCoset.out_eq' (DoubleCoset.mk N H (1 : G))).symm
    exact heq ▸ N.mul_mem (N.mul_mem hn N.one_mem) (hHN hh)

/-- When `H ≤ N` and `s ∈ N`, the Mackey summand `Rep.mackeySummand H N s V` is canonically
isomorphic to `Rep.ind (H.subgroupOf N).subtype V`. -/
def mackeySummandIdCosetIso {H N : Subgroup G} (hHN : H ≤ N) {s : G} (hs : s ∈ N)
    (V : Rep.{u} k H) :
    Rep.mackeySummand H N s V ≅
      Rep.ind (H.subgroupOf N).subtype
        (Rep.res (Subgroup.subgroupOfEquivOfLe hHN).toMonoidHom V) :=
  let sN : N := ⟨s, hs⟩
  have hsub_eq : (TauCeti.mackeySubgroup s H N).subgroupOf N =
      MulAut.conj sN • H.subgroupOf N := by
    ext x
    rw [Subgroup.mem_subgroupOf, TauCeti.mackeySubgroup_def, Subgroup.mem_inf,
      TauCeti.mem_conj_smul, TauCeti.mem_conj_smul]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨x.property, hx⟩⟩
  let eSub := MulEquiv.subgroupCongr hsub_eq
  let eTot := eSub.trans (TauCeti.conjSubgroupEquiv sN (H.subgroupOf N))
  have hcomp_sub : ((TauCeti.mackeySubgroup s H N).subgroupOf N).subtype =
      ((MulAut.conj sN).toMonoidHom.comp (H.subgroupOf N).subtype).comp eTot.toMonoidHom :=
    MonoidHom.ext fun x ↦ Subtype.ext (by simp [eTot, eSub, sN]; group)
  have hcomp_res : (TauCeti.mackeyToH s H N).comp eTot.symm.toMonoidHom =
      (Subgroup.subgroupOfEquivOfLe hHN).toMonoidHom :=
    MonoidHom.ext fun x ↦ Subtype.ext (by simp [eTot, eSub, sN]; group)
  (eqToIso (congrArg (Rep.indFunctor.{u} k) hcomp_sub)).app _ ≪≫
    ((TauCeti.Rep.indFunctorCompIso eTot.toMonoidHom _).symm).app _ ≪≫
    (Rep.indFunctor k _).mapIso ((TauCeti.Rep.indFunctorMulEquivIso eTot).app _) ≪≫
    (Rep.indFunctor k _).mapIso
      ((TauCeti.Rep.resFunctorCompIso eTot.symm.toMonoidHom (TauCeti.mackeyToH s H N)).app V ≪≫
        eqToIso (congrArg (fun φ ↦ Rep.res φ V) hcomp_res)) ≪≫
    ((TauCeti.Rep.indFunctorCompIso (H.subgroupOf N).subtype
      (MulAut.conj sN).toMonoidHom).symm).app _ ≪≫
    (TauCeti.Rep.indFunctorMulEquivIso (MulAut.conj sN)).app _ ≪≫
    resConjSymmIso sN _

/-- Off-diagonal Mackey biproduct over non-identity double cosets `d ≠ ⟦1⟧` in `N \ G / H`. -/
abbrev mackeyOffDiag (H N : Subgroup G) [Finite G] (V : Rep.{u} k H) : Rep.{u} k N :=
  biproduct (Subtype.restrict (· ≠ DoubleCoset.mk N H (1 : G))
    fun d : DoubleCoset.Quotient (N : Set G) (H : Set G) ↦ Rep.mackeySummand H N d.out V)

theorem mackeyOffDiag_def (H N : Subgroup G) [Finite G] (V : Rep.{u} k H) :
    mackeyOffDiag H N V = biproduct (Subtype.restrict (· ≠ DoubleCoset.mk N H (1 : G))
      fun d : DoubleCoset.Quotient (N : Set G) (H : Set G) ↦ Rep.mackeySummand H N d.out V) := rfl

/-- **Mackey off-diagonal splitting**: for `Q ≤ N ≤ G` and `V : Rep k Q`, `Rep.res N (Rep.ind Q V)`
splits into `Rep.ind (Q.subgroupOf N) V ⊞ Rep.mackeyOffDiag Q N V`. -/
def resIndMackeyOffDiagIso {Q N : Subgroup G} [Finite G] (hQN : Q ≤ N) (V : Rep.{u} k Q) :
    Rep.res N.subtype (Rep.ind Q.subtype V) ≅
      Rep.ind (Q.subgroupOf N).subtype (Rep.res (Subgroup.subgroupOfEquivOfLe hQN).toMonoidHom V) ⊞
        mackeyOffDiag Q N V :=
  have hd0 : (DoubleCoset.mk N Q (1 : G)).out ∈ N :=
    (doubleCoset_out_mem_iff_eq_mk_one hQN (DoubleCoset.mk N Q (1 : G))).mpr rfl
  Rep.mackeyDecomposition (H := Q) (K := N) V ≪≫
    directSumIsoBiproduct (fun d : DoubleCoset.Quotient (N : Set G) (Q : Set G) ↦
      Rep.mackeySummand Q N d.out V) ≪≫
    TauCeti.biproductSubtypeNeIso
      (fun d : DoubleCoset.Quotient (N : Set G) (Q : Set G) ↦ Rep.mackeySummand Q N d.out V)
      (DoubleCoset.mk N Q (1 : G)) ≪≫
    biprod.mapIso (mackeySummandIdCosetIso hQN hd0 V) (Iso.refl (mackeyOffDiag Q N V))

/-- `Rep.mackeySummand H N s V` is relatively `((N ⊓ s • H).subgroupOf N)`-projective. -/
theorem isRelProjective_mackeySummand (H N : Subgroup G) (s : G) (V : Rep.{u} k H) :
    (Rep.mackeySummand H N s V).IsRelProjective ((N ⊓ MulAut.conj s • H).subgroupOf N) := by
  rw [← TauCeti.mackeySubgroup_def s H N]
  exact Rep.isRelProjective_ind _ _

/-- **Self-induction Mackey splitting**: `Rep.res N (Rep.ind N W) ≅ W ⊞ Rep.mackeyOffDiag N N W`. -/
def resIndSelfMackeyOffDiagIso (N : Subgroup G) [Finite G] (W : Rep.{u} k N) :
    Rep.res N.subtype (Rep.ind N.subtype W) ≅ W ⊞ mackeyOffDiag N N W :=
  let eTop : N.subgroupOf N ≃* N := Subgroup.subgroupOfEquivOfLe (le_rfl : N ≤ N)
  have hsub : (N.subgroupOf N).subtype = eTop.toMonoidHom := MonoidHom.ext fun _ ↦ rfl
  have hcomp : eTop.toMonoidHom.comp eTop.symm.toMonoidHom = MonoidHom.id N :=
    MonoidHom.ext fun _ ↦ Subtype.ext rfl
  let eId : Rep.ind (N.subgroupOf N).subtype (Rep.res eTop.toMonoidHom W) ≅ W :=
    (eqToIso (congrArg (Rep.indFunctor.{u} k) hsub)).app _ ≪≫
      (TauCeti.Rep.indFunctorMulEquivIso eTop).app _ ≪≫
      (TauCeti.Rep.resFunctorCompIso eTop.symm.toMonoidHom eTop.toMonoidHom).app W ≪≫
      eqToIso (congrArg (fun φ ↦ Rep.res φ W) hcomp)
  resIndMackeyOffDiagIso (le_rfl : N ≤ N) W ≪≫ biprod.mapIso eId (Iso.refl (mackeyOffDiag N N W))

/-- For `s ∈ N_G(P)`, the diagonal Mackey summand `Rep.mackeySummand P P s V` is canonically
isomorphic to the normalizer twist `Rep.normalizerConj P hs V`. -/
def mackeySummandSelfNormalizerIso (P : Subgroup G) {s : G}
    (hs : s ∈ Subgroup.normalizer (P : Set G)) (V : Rep.{u} k P) :
    Rep.mackeySummand P P s V ≅ Rep.normalizerConj P hs V := by
  have hle : P ≤ TauCeti.mackeySubgroup s P P := by
    rw [TauCeti.mackeySubgroup_def]
    exact le_inf le_rfl fun p hp ↦ (TauCeti.mem_conj_smul s P p).mpr
      (by simpa using (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hs) p).mp hp)
  have htop : (TauCeti.mackeySubgroup s P P).subgroupOf P = ⊤ :=
      eq_top_iff.mpr fun p _ ↦ hle p.property
  let eTop := (MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv
  have hsub : ((TauCeti.mackeySubgroup s P P).subgroupOf P).subtype = eTop.toMonoidHom :=
    MonoidHom.ext fun _ ↦ rfl
  have hres : (TauCeti.mackeyToH s P P).comp eTop.symm.toMonoidHom =
      (P.normalizerMonoidHom ⟨s, hs⟩).symm.toMonoidHom :=
    MonoidHom.ext fun x ↦ Subtype.ext (by simp [eTop])
  exact (eqToIso (congrArg (Rep.indFunctor.{u} k) hsub)).app _ ≪≫
    (TauCeti.Rep.indFunctorMulEquivIso eTop).app _ ≪≫
    (TauCeti.Rep.resFunctorCompIso eTop.symm.toMonoidHom (TauCeti.mackeyToH s P P)).app V ≪≫
    eqToIso (congrArg (fun φ ↦ Rep.res φ V) hres)

/-- **Higman linear-trace vanishing**: over `[CommRing k]` with `[CharP k p]`, for any finite-index
subgroup `H ≤ G` satisfying `p ∣ H.index`, every `f ∈ Rep.relTraceEndIdeal H M` has vanishing
`k`-linear trace `LinearMap.trace k M f.asHom.hom.toLinearMap = 0`. -/
theorem trace_eq_zero_of_mem_relTraceEndIdeal_of_dvd_index (p : ℕ) [CharP k p] {H : Subgroup G}
    [H.FiniteIndex] (hdvd : p ∣ H.index) {M : Rep.{u} k G}
    {f : End M} (hf : f ∈ Rep.relTraceEndIdeal H M) :
    LinearMap.trace k M f.asHom.hom.toLinearMap = 0 := by
  let _ := H.fintypeQuotientOfFiniteIndex
  obtain ⟨φ, hφ⟩ := Rep.mem_relTraceEndIdeal_iff.mp hf
  have hsum : f.asHom.hom.toLinearMap =
      ∑ q : G ⧸ H, M.ρ q.out ∘ₗ φ.hom.toLinearMap ∘ₗ M.ρ (q.out : G)⁻¹ := by
    ext m; simp [LinearMap.sum_apply, ← hφ]
  rw [hsum, map_sum]
  have hterm (q : G ⧸ H) :
      LinearMap.trace k M (M.ρ q.out ∘ₗ φ.hom.toLinearMap ∘ₗ M.ρ (q.out : G)⁻¹) =
        LinearMap.trace k M φ.hom.toLinearMap :=
    LinearMap.trace_conj' φ.hom.toLinearMap (LinearEquiv.ofLinearMap (M.ρ q.out) (M.ρ (q.out : G)⁻¹)
      (LinearMap.ext fun _ ↦ by simp [← mul_apply_eq_comp, ← map_mul])
      (LinearMap.ext fun _ ↦ by simp [← mul_apply_eq_comp, ← map_mul]))
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    ← Subgroup.index, (CharP.cast_eq_zero_iff k p H.index).mpr hdvd, zero_mul]

end MackeyOffDiagonal

section GreenSourcesNoFinite
variable {k G : Type u} [Field k] [Group G]

/-- **Existence of Green sources**: for finite-dimensional `M : Rep k G` over a field `k` with
Green vertex `P`, there exists a finite-dimensional Green source `U : Rep k P` of `M` at `P` that
is a retract of `Rep.res P.subtype M`. -/
theorem exists_isGreenSource {P : Subgroup G} {M : Rep.{u} k G} [Module.Finite k M]
    (hP : M.IsGreenVertex P) :
    ∃ U : Rep.{u} k P, Module.Finite k U ∧
      Nonempty (Retract U (Rep.res P.subtype M)) ∧ IsGreenSource P M U := by
  have := (Rep.indecomposable_iff_isLocalRing_end_of_field M).mp hP.indecomposable
  have : Module.Finite k (Rep.res P.subtype M) := inferInstanceAs (Module.Finite k M.V)
  obtain ⟨n, U, hU_ind, hU_fin, _, ⟨eRes⟩⟩ :=
    exists_indecomposable_iso_biproduct_of_field (Rep.res P.subtype M)
  let F := Rep.indFunctor.{u} k P.subtype
  have : PreservesBiproductsOfShape (Fin n) F := inferInstance
  let eInd := F.mapIso eRes ≪≫ F.mapBiproduct U
  obtain ⟨σM, hσM⟩ := Rep.isRelProjective_iff.mp hP.isRelProjective
  obtain ⟨i, ⟨ri⟩⟩ := TauCeti.exists_nonempty_retract_of_retract_biproduct _
    ((⟨σM, (Rep.indResAdjunction k P.subtype).counit.app M, hσM⟩ : Retract M _).trans
      (Retract.ofIso eInd))
  exact ⟨U i, hU_fin i, ⟨⟨biproduct.ι U i ≫ eRes.inv, eRes.hom ≫ biproduct.π U i, by simp⟩⟩,
    isGreenSource_iff.mpr ⟨hP, hU_ind i, ⟨ri⟩⟩⟩

end GreenSourcesNoFinite

section GreenSourcesAndPPrime
variable {k G : Type u} [Field k] [Group G] [Finite G]

/-- Finite-dimensionality of `Rep.mackeyOffDiag H N V` for finite-dimensional `V`. -/
instance instModuleFiniteMackeyOffDiag (H N : Subgroup G) (V : Rep.{u} k H) [Module.Finite k V] :
    Module.Finite k (mackeyOffDiag H N V) := by
  have hfin (d : {d : DoubleCoset.Quotient (N : Set G) (H : Set G) //
      d ≠ DoubleCoset.mk N H (1 : G)}) :
      Module.Finite k (Subtype.restrict (· ≠ DoubleCoset.mk N H (1 : G))
        (fun x : DoubleCoset.Quotient (N : Set G) (H : Set G) ↦
          Rep.mackeySummand H N x.out V) d) := by
    have : FiniteDimensional k (Rep.res (TauCeti.mackeyToH d.val.out H N) V) :=
      inferInstanceAs (Module.Finite k V.V)
    exact TauCeti.Rep.finiteDimensional_ind _
  exact @module_finite_biproduct _ _ _ _ _ _ _ hfin

/-- **Off-diagonal vertex bound**: for `Q ≤ N`, if `W : Rep k N` is finite-dimensional and
relatively `(Q.subgroupOf N)`-projective, every indecomposable retract `L` of
`Rep.mackeyOffDiag N N W` is relatively `((N ⊓ g • Q).subgroupOf N)`-projective and has Green
vertex `N`-subconjugate to `(N ⊓ g • Q).subgroupOf N` for some `g ∉ N`. -/
theorem exists_notMem_isSubconjugate_of_retract_mackeyOffDiag {Q N : Subgroup G}
    (hQleN : Q ≤ N) {W : Rep.{u} k N} [Module.Finite k W]
    (hW : W.IsRelProjective (Q.subgroupOf N)) {L : Rep.{u} k N}
    (hL_ind : Indecomposable L) (hrL : Nonempty (Retract L (mackeyOffDiag N N W))) :
    ∃ g : G, g ∉ N ∧ L.IsRelProjective ((N ⊓ MulAut.conj g • Q).subgroupOf N) ∧
      ∃ P_L : Subgroup N, L.IsGreenVertex P_L ∧
        Subgroup.IsSubconjugate P_L ((N ⊓ MulAut.conj g • Q).subgroupOf N) := by
  obtain ⟨rL⟩ := hrL
  have : Module.Finite k L := module_finite_of_retract rL
  have := (Rep.indecomposable_iff_isLocalRing_end_of_field L).mp hL_ind
  let Wres : Rep.{u} k (Q.subgroupOf N) := Rep.res (Q.subgroupOf N).subtype W
  let Wtilde : Rep.{u} k N := Rep.ind (Q.subgroupOf N).subtype Wres
  have : Module.Finite k Wres := inferInstanceAs (Module.Finite k W.V)
  have : Module.Finite k Wtilde := TauCeti.Rep.finiteDimensional_ind Wres
  obtain ⟨σW, hσW⟩ := Rep.isRelProjective_iff.mp hW
  let rWWtilde : Retract W Wtilde :=
    ⟨σW, (Rep.indResAdjunction k (Q.subgroupOf N).subtype).counit.app W, hσW⟩
  let fam (Z : Rep.{u} k N) := Subtype.restrict (· ≠ DoubleCoset.mk N N (1 : G))
    fun x : DoubleCoset.Quotient (N : Set G) (N : Set G) ↦ Rep.mackeySummand N N x.out Z
  let rOff : Retract (mackeyOffDiag N N W) (mackeyOffDiag N N Wtilde) :=
    { i := biproduct.map fun d ↦ (Rep.mackeySummandFunctor N N d.val.out).map rWWtilde.i
      r := biproduct.map fun d ↦ (Rep.mackeySummandFunctor N N d.val.out).map rWWtilde.r
      retract := by
        refine biproduct.hom_ext' _ _ fun d ↦ biproduct.hom_ext _ _ fun d' ↦ ?_
        simp only [Category.assoc, biproduct.ι_map_assoc, biproduct.map_π, Category.id_comp]
        by_cases hdd : d = d'
        · subst hdd
          rw [biproduct.ι_π_self_assoc (fam Wtilde) d, biproduct.ι_π_self (fam W) d,
            ← (Rep.mackeySummandFunctor N N d.val.out).map_comp, rWWtilde.retract]
          exact (Rep.mackeySummandFunctor N N d.val.out).map_id W
        · rw [biproduct.ι_π_ne_assoc (fam Wtilde) hdd, zero_comp, comp_zero,
            biproduct.ι_π_ne (fam W) hdd] }
  let eQN := Subgroup.subgroupOfEquivOfLe hQleN
  let V : Rep.{u} k Q := Rep.res eQN.symm.toMonoidHom Wres
  let eWtildeV : Rep.ind (Q.subgroupOf N).subtype (Rep.res eQN.toMonoidHom V) ≅ Wtilde :=
    have hcomp : eQN.symm.toMonoidHom.comp eQN.toMonoidHom = MonoidHom.id (Q.subgroupOf N) :=
      MonoidHom.ext fun _ ↦ Subtype.ext rfl
    (Rep.indFunctor k (Q.subgroupOf N).subtype).mapIso
      ((TauCeti.Rep.resFunctorCompIso eQN.toMonoidHom eQN.symm.toMonoidHom).app Wres ≪≫
        eqToIso (congrArg (fun φ ↦ Rep.res φ Wres) hcomp))
  let eBiprod : Wtilde ⊞ mackeyOffDiag N N Wtilde ≅ Wtilde ⊞ mackeyOffDiag Q N V :=
    (resIndSelfMackeyOffDiagIso N Wtilde).symm ≪≫
      (Rep.resFunctor N.subtype).mapIso ((TauCeti.Rep.indFunctorSubgroupOfIso hQleN).app Wres) ≪≫
      resIndMackeyOffDiagIso hQleN V ≪≫ biprod.mapIso eWtildeV (Iso.refl (mackeyOffDiag Q N V))
  obtain ⟨eCancel⟩ := nonempty_iso_right_of_biprod_iso eBiprod
  obtain ⟨d, ⟨rLd⟩⟩ := TauCeti.exists_nonempty_retract_of_retract_biproduct _
    ((rL.trans rOff).trans (Retract.ofIso eCancel))
  have hg_notMem : d.val.out ∉ N :=
    fun hmem ↦ d.property ((doubleCoset_out_mem_iff_eq_mk_one hQleN d.val).mp hmem)
  have hL_rel := (isRelProjective_mackeySummand Q N d.val.out V).of_retract rLd.i rLd.r rLd.retract
  obtain ⟨P_L, hPL_le, hPL_vtx⟩ := Rep.exists_isGreenVertex_le _ hL_ind hL_rel
  exact ⟨d.val.out, hg_notMem, hL_rel, P_L, hPL_vtx,
    Subgroup.isSubconjugate_iff.mpr ⟨1, by simpa using hPL_le⟩⟩

private theorem exists_normalizerConj_iso_of_retract_mackey {P : Subgroup G}
    {M : Rep.{u} k G} {V X : Rep.{u} k P} [IsLocalRing (End X)]
    (hP : M.IsGreenVertex P) (hV : Indecomposable V) (hX : Indecomposable X)
    (rMX : Retract M (Rep.ind P.subtype X))
    (rXV : Retract X (Rep.res P.subtype (Rep.ind P.subtype V))) :
    ∃ (n : G) (hn : n ∈ Subgroup.normalizer (P : Set G)),
      Nonempty (X ≅ Rep.normalizerConj P hn V) := by
  let eMack := Rep.mackeyDecomposition (H := P) (K := P) V ≪≫
    directSumIsoBiproduct (fun D : DoubleCoset.Quotient (P : Set G) (P : Set G) ↦
      Rep.mackeySummand P P D.out V)
  obtain ⟨D, ⟨rXD⟩⟩ := TauCeti.exists_nonempty_retract_of_retract_biproduct _
    (rXV.trans (Retract.ofIso eMack))
  let s : G := D.out
  let Ps : Subgroup G := P ⊓ MulAut.conj s • P
  have hX_rel : X.IsRelProjective (Ps.subgroupOf P) :=
    (isRelProjective_mackeySummand P P s V).of_retract rXD.i rXD.r rXD.retract
  have hIndX_rel := hX_rel.ind_map_subtype
  rw [Subgroup.map_subgroupOf_eq_of_le inf_le_left] at hIndX_rel
  have hPs_eq := hP.eq_of_le_of_isRelProjective inf_le_left
    (hIndX_rel.of_retract rMX.i rMX.r rMX.retract)
  have hs_norm := Subgroup.mem_normalizer_of_le_inf_conj_smul hPs_eq.symm.le
  exact ⟨s, hs_norm, nonempty_iso_of_retract_indecomposable hX
    ((indecomposable_normalizerConj_iff P hs_norm V).mpr hV)
    (rXD.trans (Retract.ofIso (mackeySummandSelfNormalizerIso P hs_norm V)))⟩

private def normalizerConjInvCancelIso (P : Subgroup G) {s : G}
    (hs : s ∈ Subgroup.normalizer (P : Set G)) (V : Rep.{u} k P) :
    V ≅ Rep.normalizerConj P (Subgroup.inv_mem _ hs) (Rep.normalizerConj P hs V) :=
  eqToIso (by
    have hcomp_id : (P.normalizerMonoidHom ⟨s, hs⟩).symm.toMonoidHom.comp
        (P.normalizerMonoidHom ⟨s⁻¹, Subgroup.inv_mem _ hs⟩).symm.toMonoidHom = MonoidHom.id P :=
      MonoidHom.ext fun _ ↦ Subtype.ext (by simp; group)
    change (Rep.resFunctor (MonoidHom.id P)).obj V = (Rep.resFunctor _ ⋙ Rep.resFunctor _).obj V
    rw [← MonoidHom.resFunctor_comp, hcomp_id])

/-- Every Green source `V` of a finite-dimensional `M : Rep k G` at `P` is a retract of
`Rep.res P.subtype M`. -/
theorem IsGreenSource.nonempty_retract_res {P : Subgroup G} {M : Rep.{u} k G} [Module.Finite k M]
    {V : Rep.{u} k P} (hV : IsGreenSource P M V) :
    Nonempty (Retract V (Rep.res P.subtype M)) := by
  obtain ⟨U, _, ⟨rUM⟩, hU_src⟩ := exists_isGreenSource hV.isGreenVertex
  have := (Rep.indecomposable_iff_isLocalRing_end_of_field U).mp hU_src.indecomposable_source
  obtain ⟨rMV⟩ := hV.nonempty_retract_ind
  obtain ⟨rMU⟩ := hU_src.nonempty_retract_ind
  obtain ⟨s, hs, ⟨eUV⟩⟩ := exists_normalizerConj_iso_of_retract_mackey hV.isGreenVertex
    hV.indecomposable_source hU_src.indecomposable_source rMU
    (rUM.trans (rMV.map (Rep.resFunctor P.subtype)))
  have hs_inv : s⁻¹ ∈ Subgroup.normalizer (P : Set G) := Subgroup.inv_mem _ hs
  let eUntwist : V ≅ Rep.normalizerConj P hs_inv U :=
    normalizerConjInvCancelIso P hs V ≪≫
      (Rep.resFunctor (P.normalizerMonoidHom ⟨s⁻¹, hs_inv⟩).symm.toMonoidHom).mapIso eUV.symm
  exact ⟨(Retract.ofIso eUntwist).trans
    ((rUM.map (Rep.resFunctor (P.normalizerMonoidHom ⟨s⁻¹, hs_inv⟩).symm.toMonoidHom)).trans
      (Retract.ofIso (normalizerConjResIso P hs_inv M)))⟩

/-- Every Green source `V` of a finite-dimensional `M : Rep k G` at `P` is finite-dimensional
over `k`. -/
theorem IsGreenSource.module_finite {P : Subgroup G} {M : Rep.{u} k G} [Module.Finite k M]
    {V : Rep.{u} k P} (hV : IsGreenSource P M V) : Module.Finite k V := by
  have : Module.Finite k (Rep.res P.subtype M) := inferInstanceAs (Module.Finite k M.V)
  obtain ⟨r⟩ := hV.nonempty_retract_res
  exact module_finite_of_retract r

/-- **$N_G(P)$-conjugacy uniqueness of Green sources**: for finite-dimensional `M : Rep k G` over a
field `k` and any two Green sources `V, W` of `M` at `P`, there exists `n ∈ N_G(P)` such that
`V ≅ Rep.normalizerConj P hn W`. -/
theorem IsGreenSource.exists_normalizerConj_iso {P : Subgroup G} {M : Rep.{u} k G}
    [Module.Finite k M] {V W : Rep.{u} k P}
    (hV : IsGreenSource P M V) (hW : IsGreenSource P M W) :
    ∃ (n : G) (hn : n ∈ Subgroup.normalizer (P : Set G)),
      Nonempty (V ≅ Rep.normalizerConj P hn W) := by
  obtain ⟨U, _, ⟨rUM⟩, hU_src⟩ := exists_isGreenSource hV.isGreenVertex
  have := (Rep.indecomposable_iff_isLocalRing_end_of_field U).mp hU_src.indecomposable_source
  obtain ⟨rMV⟩ := hV.nonempty_retract_ind
  obtain ⟨rMW⟩ := hW.nonempty_retract_ind
  obtain ⟨rMU⟩ := hU_src.nonempty_retract_ind
  obtain ⟨s₁, hs₁, ⟨eUV⟩⟩ := exists_normalizerConj_iso_of_retract_mackey hV.isGreenVertex
    hV.indecomposable_source hU_src.indecomposable_source rMU
    (rUM.trans (rMV.map (Rep.resFunctor P.subtype)))
  obtain ⟨s₂, hs₂, ⟨eUW⟩⟩ := exists_normalizerConj_iso_of_retract_mackey hW.isGreenVertex
    hW.indecomposable_source hU_src.indecomposable_source rMU
    (rUM.trans (rMW.map (Rep.resFunctor P.subtype)))
  have hs₁_inv : s₁⁻¹ ∈ Subgroup.normalizer (P : Set G) := Subgroup.inv_mem _ hs₁
  have hn : s₁⁻¹ * s₂ ∈ Subgroup.normalizer (P : Set G) := Subgroup.mul_mem _ hs₁_inv hs₂
  let e2 : Rep.normalizerConj P hs₁_inv (Rep.normalizerConj P hs₂ W) ≅
      Rep.normalizerConj P hn W := eqToIso (by
    have hcomp : (P.normalizerMonoidHom ⟨s₂, hs₂⟩).symm.toMonoidHom.comp
        (P.normalizerMonoidHom ⟨s₁⁻¹, hs₁_inv⟩).symm.toMonoidHom =
        (P.normalizerMonoidHom ⟨s₁⁻¹ * s₂, hn⟩).symm.toMonoidHom :=
      MonoidHom.ext fun _ ↦ Subtype.ext (by simp; group)
    change ((Rep.resFunctor _ ⋙ Rep.resFunctor _).obj W) = _
    rw [← MonoidHom.resFunctor_comp, hcomp])
  exact ⟨s₁⁻¹ * s₂, hn, ⟨normalizerConjInvCancelIso P hs₁ V ≪≫
    (Rep.resFunctor (P.normalizerMonoidHom ⟨s₁⁻¹, hs₁_inv⟩).symm.toMonoidHom).mapIso
      (eUV.symm ≪≫ eUW) ≪≫ e2⟩⟩


/-- If `M` is finite-dimensional, `M.IsRelProjective H`, and `p ∣ H.index`, then
`p ∣ Module.finrank k M`. -/
theorem dvd_finrank_of_isRelProjective_of_dvd_index (p : ℕ) [CharP k p] {H : Subgroup G}
    {M : Rep.{u} k G} [Module.Finite k M] (hrel : M.IsRelProjective H) (hdvd : p ∣ H.index) :
    p ∣ Module.finrank k M := by
  have h1 : (1 : End M) ∈ Rep.relTraceEndIdeal H M := (Rep.relTraceEndIdeal H M).one_mem
    ((Rep.isRelProjective_iff_relTraceEndIdeal_eq_top H M).mp hrel)
  have htr0 := trace_eq_zero_of_mem_relTraceEndIdeal_of_dvd_index p hdvd h1
  rw [show (1 : End M).asHom.hom.toLinearMap = LinearMap.id from rfl, LinearMap.trace_id] at htr0
  exact (CharP.cast_eq_zero_iff k p (Module.finrank k M)).mp htr0

/-- If `M` is finite-dimensional, `M.IsRelProjective H`, and `¬ p ∣ Module.finrank k M`, then
`¬ p ∣ H.index`. -/
theorem not_dvd_index_of_isRelProjective_of_not_dvd_finrank (p : ℕ) [CharP k p] {H : Subgroup G}
    {M : Rep.{u} k G} [Module.Finite k M] (hrel : M.IsRelProjective H)
    (hndvd : ¬ p ∣ Module.finrank k M) : ¬ p ∣ H.index :=
  fun hdvd ↦ hndvd (dvd_finrank_of_isRelProjective_of_dvd_index p hrel hdvd)

private lemma exists_indecomposable_retract_not_dvd_finrank {K₀ : Type u} [Group K₀] (p : ℕ)
    {M : Rep.{u} k K₀} [Module.Finite k M] (hndvd : ¬ p ∣ Module.finrank k M) :
    ∃ U : Rep.{u} k K₀, Module.Finite k U ∧ Indecomposable U ∧
      Nonempty (Retract U M) ∧ ¬ p ∣ Module.finrank k U := by
  obtain ⟨n, U, hU_ind, hU_fin, _, ⟨eM⟩⟩ := exists_indecomposable_iso_biproduct_of_field M
  let F := forget₂ (Rep.{u} k K₀) (ModuleCat.{u} k)
  let eqvPi : M.V ≃ₗ[k] (∀ i : Fin n, (U i : Type u)) :=
    (F.mapIso eM ≪≫ F.mapBiproduct U ≪≫
      ModuleCat.biproductIsoPi (fun i : Fin n ↦ F.obj (U i))).toLinearEquiv
  have hrank : Module.finrank k M = ∑ i : Fin n, Module.finrank k (U i) := by
    rw [eqvPi.finrank_eq, Module.finrank_pi_fintype]
  have hex : ∃ i : Fin n, ¬ p ∣ Module.finrank k (U i) := by
    by_contra! hall; exact hndvd (hrank ▸ Finset.dvd_sum fun i _ ↦ hall i)
  rcases hex with ⟨i, hi⟩; exact ⟨U i, hU_fin i, hU_ind i,
    ⟨⟨biproduct.ι U i ≫ eM.inv, eM.hom ≫ biproduct.π U i, by simp⟩⟩, hi⟩

/-- **Green's Sylow vertex criterion for $p'$-dimensional modules**: if `M` is finite-dimensional
with Green vertex `P` and `¬ p ∣ Module.finrank k M`, then `IsPGroup p P ∧ ¬ p ∣ P.index`. -/
theorem IsGreenVertex.isPGroup_and_not_dvd_index_of_not_dvd_finrank (p : ℕ) [Fact p.Prime]
    [CharP k p] {P : Subgroup G} {M : Rep.{u} k G} [Module.Finite k M]
    (hP : M.IsGreenVertex P) (hndvd : ¬ p ∣ Module.finrank k M) :
    IsPGroup p P ∧ ¬ p ∣ P.index :=
  ⟨hP.isPGroup p, not_dvd_index_of_isRelProjective_of_not_dvd_finrank p hP.isRelProjective hndvd⟩

/-- If `M` is finite-dimensional over `k` of characteristic `p` with Green vertex `P` and
`¬ p ∣ Module.finrank k M`, then `P` is the underlying subgroup of a Sylow `p`-subgroup of `G`. -/
theorem IsGreenVertex.exists_sylow_eq (p : ℕ) [Fact p.Prime] [CharP k p]
    {P : Subgroup G} {M : Rep.{u} k G} [Module.Finite k M]
    (hP : M.IsGreenVertex P) (hndvd : ¬ p ∣ Module.finrank k M) :
    ∃ S : Sylow p G, (S : Subgroup G) = P :=
  let ⟨hP_pg, hP_ndvd⟩ := hP.isPGroup_and_not_dvd_index_of_not_dvd_finrank p hndvd
  ⟨hP_pg.toSylow hP_ndvd, rfl⟩

/-- Under `M.IsGreenVertex P` and `¬ p ∣ Module.finrank k M`, `P` is `G`-conjugate to every Sylow
`p`-subgroup `S : Sylow p G`. -/
theorem IsGreenVertex.isConjugate_sylow_of_not_dvd_finrank (p : ℕ) [Fact p.Prime] [CharP k p]
    {P : Subgroup G} (S : Sylow p G) {M : Rep.{u} k G} [Module.Finite k M]
    (hP : M.IsGreenVertex P) (hndvd : ¬ p ∣ Module.finrank k M) :
    Subgroup.IsConjugate P S.toSubgroup := by
  obtain ⟨S', hS'⟩ := hP.exists_sylow_eq p hndvd
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G S' S
  exact Subgroup.isConjugate_iff.mpr ⟨g, by rw [← hS', ← Sylow.coe_subgroup_smul, hg]⟩

/-- **Green source $p'$-dimension inheritance**: if `V` is a Green source of a finite-dimensional
`M : Rep k G` at `P` and `¬ p ∣ Module.finrank k M`, then `¬ p ∣ Module.finrank k V`. -/
theorem IsGreenSource.not_dvd_finrank_source_of_not_dvd_finrank (p : ℕ) [Fact p.Prime] [CharP k p]
    {P : Subgroup G} {M : Rep.{u} k G} [Module.Finite k M] {V : Rep.{u} k P}
    (hsrc : IsGreenSource P M V) (hndvd : ¬ p ∣ Module.finrank k M) :
    ¬ p ∣ Module.finrank k V := by
  intro hdvdV
  have : Module.Finite k (Rep.res P.subtype M) := inferInstanceAs (Module.Finite k M.V)
  obtain ⟨U₀, hU₀_fin, hU₀_ind, ⟨rU₀⟩, hU₀_ndvd⟩ :=
    exists_indecomposable_retract_not_dvd_finrank (K₀ := P) p (M := Rep.res P.subtype M) hndvd
  have := (Rep.indecomposable_iff_isLocalRing_end_of_field U₀).mp hU₀_ind
  obtain ⟨rMV⟩ := hsrc.nonempty_retract_ind
  let eMack := Rep.mackeyDecomposition (H := P) (K := P) V ≪≫
    directSumIsoBiproduct (fun D : DoubleCoset.Quotient (P : Set G) (P : Set G) ↦
      Rep.mackeySummand P P D.out V)
  obtain ⟨D, ⟨rU₀D⟩⟩ := TauCeti.exists_nonempty_retract_of_retract_biproduct _
    ((rU₀.trans (rMV.map (Rep.resFunctor P.subtype))).trans (Retract.ofIso eMack))
  let s : G := D.out
  let Ps : Subgroup G := P ⊓ MulAut.conj s • P
  by_cases htop : Ps.subgroupOf P = ⊤
  · have hle_inf : P ≤ Ps := fun x hx ↦ Subgroup.mem_subgroupOf.mp
      (htop.symm ▸ Subgroup.mem_top (⟨x, hx⟩ : P))
    have hs_norm := Subgroup.mem_normalizer_of_le_inf_conj_smul hle_inf
    obtain ⟨eUN⟩ := nonempty_iso_of_retract_indecomposable hU₀_ind
      ((indecomposable_normalizerConj_iff P hs_norm V).mpr hsrc.indecomposable_source)
      (rU₀D.trans (Retract.ofIso (mackeySummandSelfNormalizerIso P hs_norm V)))
    have hrank := ((forget₂ (Rep.{u} k P) (ModuleCat.{u} k)).mapIso eUN).toLinearEquiv.finrank_eq
    exact hU₀_ndvd (hrank ▸ hdvdV)
  · have hU₀_rel := (isRelProjective_mackeySummand P P s V).of_retract rU₀D.i rU₀D.r rU₀D.retract
    obtain ⟨m, hm⟩ := (hsrc.isGreenVertex.isPGroup p).index (Ps.subgroupOf P)
    have hm_ne : m ≠ 0 := fun hm0 ↦ htop <|
      Subgroup.index_eq_one.mp (by rw [hm0, pow_zero] at hm; exact hm)
    rcases Nat.exists_eq_succ_of_ne_zero hm_ne with ⟨m', rfl⟩
    exact hU₀_ndvd (dvd_finrank_of_isRelProjective_of_dvd_index p hU₀_rel
      ⟨p ^ m', by rw [hm, pow_succ']⟩)

end GreenSourcesAndPPrime

section GreenSourceWitnesses

/-- On `C₂ = Multiplicative (ZMod 2)` over `ZMod 2`, restricting the trivial module to `⊤` gives a
Green source at `⊤`. -/
theorem isGreenSource_top_trivial_zmod_two :
    let G₂ := Multiplicative (ZMod 2)
    let M₂ := Rep.trivial (ZMod 2) G₂ (ZMod 2)
    M₂.IsGreenSource ⊤ (Rep.res (⊤ : Subgroup G₂).subtype M₂) := by
  intro G₂ M₂
  obtain ⟨σ₂, hσ₂⟩ := Rep.isRelProjective_iff.mp (Rep.isRelProjective_top M₂)
  exact isGreenSource_iff.mpr ⟨Rep.isGreenVertex_top_trivial_zmod_two, Rep.indecomposable_trivial,
    ⟨⟨σ₂, (Rep.indResAdjunction (ZMod 2) (⊤ : Subgroup G₂).subtype).counit.app M₂, hσ₂⟩⟩⟩

/-- On `C₂` over `ZMod 2`, restricting the trivial module to `⊥` is not a Green source at `⊥`. -/
theorem not_isGreenSource_bot_trivial_zmod_two :
    let G₂ := Multiplicative (ZMod 2)
    let M₂ := Rep.trivial (ZMod 2) G₂ (ZMod 2)
    ¬ M₂.IsGreenSource ⊥ (Rep.res (⊥ : Subgroup G₂).subtype M₂) :=
  fun h ↦ Rep.not_isGreenVertex_bot_trivial_zmod_two h.isGreenVertex

/-- Non-vacuity witness for `Rep.IsGreenSource` on nontrivial representation carriers. -/
theorem exists_nontrivial_isGreenSource :
    ∃ (P : Subgroup (Multiplicative (ZMod 2)))
      (M : Rep.{0} (ZMod 2) (Multiplicative (ZMod 2))) (V : Rep.{0} (ZMod 2) P),
      Nontrivial M.V ∧ Nontrivial V.V ∧ M.IsGreenSource P V :=
  ⟨⊤, Rep.trivial _ _ (ZMod 2), Rep.res (⊤ : Subgroup _).subtype (Rep.trivial _ _ (ZMod 2)),
    inferInstance, inferInstance, isGreenSource_top_trivial_zmod_two⟩

/-- Non-tautology witness for `Rep.IsGreenSource` on nontrivial representation carriers. -/
theorem exists_nontrivial_not_isGreenSource :
    ∃ (P : Subgroup (Multiplicative (ZMod 2)))
      (M : Rep.{0} (ZMod 2) (Multiplicative (ZMod 2))) (V : Rep.{0} (ZMod 2) P),
      Nontrivial M.V ∧ Nontrivial V.V ∧ ¬ M.IsGreenSource P V :=
  ⟨⊥, Rep.trivial _ _ (ZMod 2), Rep.res (⊥ : Subgroup _).subtype (Rep.trivial _ _ (ZMod 2)),
    inferInstance, inferInstance, not_isGreenSource_bot_trivial_zmod_two⟩

end GreenSourceWitnesses
end
end Rep
