/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Finite.PCriterion

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import PaperLib.GroupTheory.GroupHomology.FiveTerm.ExactSequence
import PaperLib.GroupTheory.PGroup.Frattini

/-!
# Tate's $p$-Nilpotency Theorem

This module proves **Tate's $p$-nilpotency theorem** (Tate, 1964) under standard Lean axioms via
the homological five-term exact sequence and Sylow corestriction over $\mathbb{Z} / p\mathbb{Z}$:
if $G$ is a finite group, $p$ is a prime, $P \in \mathrm{Syl}_p(G)$ is a Sylow $p$-subgroup of $G$,
and $N \trianglelefteq G$ is a normal subgroup satisfying $N \cap P \le \Phi(P)$ (equivalently
`N.subgroupOf (P : Subgroup G) ≤ frattini (P : Subgroup G)`), then both $N \sqcup P$ and $N$ are
$p$-nilpotent (`Group.IsPNilpotent p`).

## Proof overview

1. Restricting to $K = N \sqcup P \le G$ and transporting across `Shrink.mulEquiv` reduces an
   arbitrary universe `u` to a finite group $G_0 : \mathrm{Type}$ with $N_0 \trianglelefteq G_0$,
   $P_0 \in \mathrm{Syl}_p(G_0)$, $N_0 \sqcup P_0 = \top$, and $N_0 \cap P_0 \le \Phi(P_0) =
   \lambda_1(p, P_0)$.
2. Writing $\lambda_k(G_0) = (\top : \mathrm{Subgroup}\ G_0).\mathrm{pLowerCentralSeries}\ p\ k$ and
   $\lambda_k(P_0) = P_0.\mathrm{pLowerCentralSeries}\ p\ k$, each quotient $G_0 / \lambda_k(G_0)$
   is a $p$-group and satisfies $P_0 \sqcup \lambda_k(G_0) = \top$.
3. At $k = 1$, $G_0 / N_0 \cong P_0 / (N_0 \cap P_0) \twoheadrightarrow P_0 / \lambda_1(P_0)$
   factors through $G_0 / \lambda_1(G_0)$ to give $P_0 \cap \lambda_1(G_0) = \lambda_1(P_0)$.
4. For $k \to k + 1$, identifying $H_1(H, \mathbb{F}_p) \cong H / \lambda_1(H)$ and
   $H_1(L, \mathbb{F}_p)_{H / L} \cong L / (\mho_1(p, L) \cdot [L, H])$ naturally over
   $\mathbb{F}_p = \mathbb{Z} / p\mathbb{Z}$ and chasing the commutative ladder of five-term
   homology exact sequences between $(P_0, \lambda_k(P_0))$ and $(G_0, \lambda_k(G_0))$ (via
   surjectivity of Sylow corestriction on $H_2(-, \mathbb{F}_p)$) yields
   $P_0 \cap \lambda_{k+1}(G_0) = \lambda_{k+1}(P_0)$.
5. Since $\lambda_n(P_0) = \bot$ for large $n$, $\lambda_n(G_0)$ is a normal $p$-complement to
   $P_0$ in $G_0$, establishing `Group.IsPNilpotent p G₀`.

## Main results

- `Subgroup.subgroupOf_le_iff_inf_le_map_subtype`: lattice equivalence between
  `N.subgroupOf H ≤ K` and `N ⊓ H ≤ K.map H.subtype`.
- `Group.isPNilpotent_sup_of_normal_subgroupOf_le_frattini`,
  `Group.isPNilpotent_of_normal_subgroupOf_le_frattini`: Tate's $p$-nilpotency theorem on
  $N \sqcup P$ and $N$ via `N.subgroupOf P ≤ frattini P`.
- `Group.isPNilpotent_sup_of_normal_inf_le_map_frattini`,
  `Group.isPNilpotent_of_normal_inf_le_map_frattini`: intersection formulation using
  `N ⊓ P ≤ (frattini P).map P.subtype`.
- `Group.isPNilpotent_of_isPGroup_quotient_of_subgroupOf_le_frattini`,
  `Group.isPNilpotent_of_isPGroup_quotient_of_inf_le_map_frattini`: Roquette–Tate ambient
  $p$-nilpotency criterion when $G / N$ is a $p$-group.
- `QuaternionGroup.center_eq_zpowers_a_two`,
  `Group.isPNilpotent_two_center_quaternionGroup_two`,
  `Group.isPNilpotent_two_quaternionGroup_three`: `[Nontrivial]` positive witnesses with
  nontrivial Frattini intersection $N \cap P = \Phi(P) \neq \bot$ on $Q_8$ and $\mathrm{Dic}_3$.
- `alternatingGroup.not_top_subgroupOf_sylow_le_frattini_fin_four`,
  `Group.not_isPNilpotent_two_alternatingGroup_fin_four`,
  `Group.not_le_frattini_and_not_isPNilpotent_two_alternatingGroup_fin_four`: `[Nontrivial]`
  sharpness counterexample on $A_4$ at $p = 2$.

## References

- J. Tate, *Nilpotent quotient groups*, Topology **3** (1964), suppl. 1, 109–111.
- B. Huppert, *Endliche Gruppen I*, Grundlehren der mathematischen Wissenschaften **134**,
  Springer, 1967, Kap. IV, §4 (`doi:10.1007/978-3-642-64981-3`).
- D. Gorenstein, *Finite Groups*, AMS Chelsea Publishing **301**, 2007, Ch. 7, §4
  (`ISBN 978-0-8218-4342-0`).
* Zhenya Liu, Wenbin Guo, *The permutability of $\sigma_i$-sylowizers of some
  $\sigma_i$-subgroups in finite groups*, arXiv:2301.02337 (2023) (source licensed under CC BY
  4.0).

## Tags

finite groups, p-nilpotency, Tate's criterion, Frattini subgroup, group homology, corestriction
-/

public section

universe u

open CategoryTheory
open scoped commutatorElement TensorProduct IsMulCommutative

namespace Subgroup

/-- For subgroups $N, H \le G$ and $K \le H$, `N.subgroupOf H ≤ K` holds if and only if
`N ⊓ H ≤ K.map H.subtype`. -/
theorem subgroupOf_le_iff_inf_le_map_subtype {G : Type*} [Group G] {N H : Subgroup G}
    {K : Subgroup H} : N.subgroupOf H ≤ K ↔ N ⊓ H ≤ K.map H.subtype := by
  refine ⟨fun h g hg ↦ ⟨⟨g, hg.2⟩, h hg.1, rfl⟩, fun h x hx ↦ ?_⟩
  obtain ⟨y, hy, hyx⟩ := h ⟨hx, x.property⟩; exact H.subtype_injective hyx ▸ hy

end Subgroup

/-! ### 1. Private homological infrastructure over `ZMod p` in `Type` -/

section HomologicalEngine

private def relPSubgroup {H : Type} [Group H] (p : ℕ) (L : Subgroup H) : Subgroup L :=
  (L.agemo p 1 ⊔ ⁅L, (⊤ : Subgroup H)⁆).subgroupOf L

private instance instNormalRelPSubgroup {H : Type} [Group H] (p : ℕ) (L : Subgroup H) [L.Normal] :
    (relPSubgroup p L).Normal := by
  have : (L.agemo p 1).Normal := inferInstance
  have : (⁅L, (⊤ : Subgroup H)⁆).Normal := Subgroup.commutator_normal L ⊤
  have : (L.agemo p 1 ⊔ ⁅L, (⊤ : Subgroup H)⁆).Normal := Subgroup.sup_normal _ _
  exact Subgroup.normal_subgroupOf

private instance instIsMulCommutativeRelPQuot {H : Type} [Group H] (p : ℕ) (L : Subgroup H)
    [L.Normal] : IsMulCommutative (L ⧸ relPSubgroup p L) :=
  ⟨⟨fun a b ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq,
      relPSubgroup, Subgroup.mem_subgroupOf]
    have hc : (((x * y)⁻¹ * (y * x) : L) : H) = ⁅(y : H)⁻¹, (x : H)⁻¹⁆ := by
      simp [commutatorElement_def, mul_assoc]
    exact hc ▸ Subgroup.mem_sup_right
      (Subgroup.commutator_mem_commutator (L.inv_mem y.property) (Subgroup.mem_top _))⟩⟩

private lemma relPQuot_nsmul_eq_zero {H : Type} [Group H] (p : ℕ) (L : Subgroup H) [L.Normal]
    (x : Additive (L ⧸ relPSubgroup p L)) : p • x = 0 := by
  rw [← ofMul_toMul x, ← ofMul_pow]; obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective x.toMul
  rw [← hu, ← QuotientGroup.mk_pow]
  have hmem : u ^ p ∈ relPSubgroup p L := by
    change ((u ^ p : L) : H) ∈ L.agemo p 1 ⊔ ⁅L, (⊤ : Subgroup H)⁆
    have hp1 : ((u ^ p : L) : H) = (u : H) ^ (p ^ 1) := by rw [pow_one, Subgroup.coe_pow]
    exact hp1 ▸ Subgroup.mem_sup_left (Subgroup.pow_mem_agemo u.property)
  rw [(QuotientGroup.eq_one_iff _).mpr hmem, ofMul_one]

private instance instIsMulCommutativePLowerOne (H : Type) [Group H] (p : ℕ) :
    IsMulCommutative (H ⧸ (⊤ : Subgroup H).pLowerCentralSeries p 1) :=
  ⟨⟨fun a b ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    exact ((⊤ : Subgroup H).commute_mk_of_mem_pLowerCentralSeries p
      (((⊤ : Subgroup H).pLowerCentralSeries_zero p).symm ▸ Subgroup.mem_top x)
      (((⊤ : Subgroup H).pLowerCentralSeries_zero p).symm ▸ Subgroup.mem_top y)).eq⟩⟩

private lemma pLowerOne_nsmul_eq_zero (H : Type) [Group H] (p : ℕ)
    (x : Additive (H ⧸ (⊤ : Subgroup H).pLowerCentralSeries p 1)) : p • x = 0 := by
  rw [← ofMul_toMul x, ← ofMul_pow]; obtain ⟨h, hh⟩ := QuotientGroup.mk_surjective x.toMul
  rw [← hh, (⊤ : Subgroup H).mk_pow_eq_one_of_mem_pLowerCentralSeries p
    (((⊤ : Subgroup H).pLowerCentralSeries_zero p).symm ▸ Subgroup.mem_top h), ofMul_one]

private def zmodScaleHom {M : Type} [AddCommGroup M] (p : ℕ) (hM : ∀ m : M, p • m = 0) (m : M) :
    ZMod p →+ M := ZMod.lift p ⟨zmultiplesHom M m, by simpa using hM m⟩

private lemma zmodScaleHom_intCast {M : Type} [AddCommGroup M] (p : ℕ) (hM : ∀ m : M, p • m = 0)
    (m : M) (k : ℤ) : zmodScaleHom p hM m (k : ZMod p) = k • m := by simp [zmodScaleHom]

private def tensorZModLift {A M : Type} [AddCommGroup A] [AddCommGroup M] (p : ℕ)
    (hM : ∀ m : M, p • m = 0) (φ : A →+ M) : (A ⊗[ℤ] ZMod p) →+ M :=
  (TensorProduct.lift <| AddMonoidHom.toIntLinearMap
    { toFun := fun a ↦ (zmodScaleHom p hM (φ a)).toIntLinearMap
      map_zero' := LinearMap.ext <| ZMod.intCast_surjective.forall.mpr fun k ↦ by
        change zmodScaleHom p hM (φ 0) (k : ZMod p) = 0
        rw [zmodScaleHom_intCast, map_zero, smul_zero]
      map_add' := fun a₁ a₂ ↦ LinearMap.ext <| ZMod.intCast_surjective.forall.mpr fun k ↦ by
        change zmodScaleHom p hM (φ (a₁ + a₂)) (k : ZMod p) =
          zmodScaleHom p hM (φ a₁) (k : ZMod p) + zmodScaleHom p hM (φ a₂) (k : ZMod p)
        rw [zmodScaleHom_intCast, zmodScaleHom_intCast, zmodScaleHom_intCast, map_add,
          smul_add] }).toAddMonoidHom

private lemma tensorZModLift_tmul {A M : Type} [AddCommGroup A] [AddCommGroup M] (p : ℕ)
    (hM : ∀ m : M, p • m = 0) (φ : A →+ M) (a : A) (c : ZMod p) :
    tensorZModLift p hM φ (a ⊗ₜ[ℤ] c) = zmodScaleHom p hM (φ a) c := rfl

private lemma tensorZModLift_tmul_one {A M : Type} [AddCommGroup A] [AddCommGroup M] (p : ℕ)
    (hM : ∀ m : M, p • m = 0) (φ : A →+ M) (a : A) :
    tensorZModLift p hM φ (a ⊗ₜ[ℤ] (1 : ZMod p)) = φ a := by
  rw [tensorZModLift_tmul, show (1 : ZMod p) = ((1 : ℤ) : ZMod p) by simp,
    zmodScaleHom_intCast, one_smul]

private abbrev trivialResHom {H₁ H₂ : Type} [Group H₁] [Group H₂] (p : ℕ) (f : H₁ →* H₂) :
    Rep.trivial (ZMod p) H₁ (ZMod p) ⟶ Rep.res f (Rep.trivial (ZMod p) H₂ (ZMod p)) :=
  Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩

private noncomputable def h1TrivialZModToQuot (H : Type) [Group H] (p : ℕ) :
    groupHomology (Rep.trivial (ZMod p) H (ZMod p)) 1 →+
      Additive (H ⧸ (⊤ : Subgroup H).pLowerCentralSeries p 1) :=
  (tensorZModLift p (pLowerOne_nsmul_eq_zero H p)
    (Group.Abelianization.lift
      (QuotientGroup.mk' ((⊤ : Subgroup H).pLowerCentralSeries p 1))).toAdditive).comp
    (groupHomology.H1AddEquivOfIsTrivial (Rep.trivial (ZMod p) H (ZMod p))).toAddMonoidHom

private lemma h1TrivialZModToQuot_mk (H : Type) [Group H] (p : ℕ) (h : H) :
    h1TrivialZModToQuot H p
        (groupHomology.mkH1OfIsTrivial (Rep.trivial (ZMod p) H (ZMod p))
          (Additive.ofMul (Group.Abelianization.of h)) (1 : ZMod p)) =
      Additive.ofMul (QuotientGroup.mk' ((⊤ : Subgroup H).pLowerCentralSeries p 1) h) := by
  let A := Rep.trivial (ZMod p) H (ZMod p)
  rw [groupHomology.mkH1OfIsTrivial_apply, ← groupHomology.H1AddEquivOfIsTrivial_symm_tmul,
    h1TrivialZModToQuot, AddMonoidHom.comp_apply]
  change tensorZModLift p _ _ ((groupHomology.H1AddEquivOfIsTrivial A)
    ((groupHomology.H1AddEquivOfIsTrivial A).symm
      (Additive.ofMul (Group.Abelianization.of h) ⊗ₜ[ℤ] (1 : ZMod p)))) = _
  rw [AddEquiv.apply_symm_apply, tensorZModLift_tmul_one]; rfl

private noncomputable def h1TrivialZModFromQuot (H : Type) [Group H] (p : ℕ) :
    Additive (H ⧸ (⊤ : Subgroup H).pLowerCentralSeries p 1) →+
      groupHomology (Rep.trivial (ZMod p) H (ZMod p)) 1 := by
  let A := Rep.trivial (ZMod p) H (ZMod p)
  let tmulOne : Additive (Group.Abelianization H) →+ (Additive (Group.Abelianization H) ⊗[ℤ] A.V) :=
    { toFun := fun u ↦ u ⊗ₜ[ℤ] (1 : ZMod p), map_zero' := TensorProduct.zero_tmul _ _,
      map_add' := fun _ _ ↦ TensorProduct.add_tmul _ _ _ }
  let ηAb : Additive (Group.Abelianization H) →+ groupHomology A 1 :=
    (groupHomology.H1AddEquivOfIsTrivial A).symm.toAddMonoidHom.comp tmulOne
  let η : H →* Multiplicative (groupHomology A 1) :=
    { toFun := fun h ↦ Multiplicative.ofAdd (ηAb (Additive.ofMul (Group.Abelianization.of h))),
      map_one' := by simp, map_mul' := fun x y ↦ by rw [map_mul, ofMul_mul, map_add, ofAdd_add] }
  have hker : (⊤ : Subgroup H).pLowerCentralSeries p 1 ≤ η.ker := by
    rw [Subgroup.pLowerCentralSeries_succ_le_iff]
    refine ⟨fun x _ ↦ ?_, fun x _ y _ ↦ ?_⟩
    · rw [MonoidHom.mem_ker, map_pow]
      change Multiplicative.ofAdd (p • ηAb (Additive.ofMul (Group.Abelianization.of x))) = 1
      have hp0 : p • (1 : A.V) = 0 := by change p • (1 : ZMod p) = 0; simp
      have h0 : p • ηAb (Additive.ofMul (Group.Abelianization.of x)) = 0 := by
        dsimp only [ηAb, tmulOne, AddMonoidHom.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [← map_nsmul, ← TensorProduct.tmul_smul, hp0, TensorProduct.tmul_zero, map_zero]
      rw [h0, ofAdd_zero]
    · rw [MonoidHom.mem_ker]
      change Multiplicative.ofAdd (ηAb (Additive.ofMul (Group.Abelianization.of ⁅x, y⁆))) = 1
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _),
        ofMul_one, map_zero, ofAdd_zero]
  exact (QuotientGroup.lift _ η hker).toAdditive

private lemma h1TrivialZModFromQuot_mk (H : Type) [Group H] (p : ℕ) (h : H) :
    h1TrivialZModFromQuot H p
        (Additive.ofMul (QuotientGroup.mk' ((⊤ : Subgroup H).pLowerCentralSeries p 1) h)) =
      groupHomology.mkH1OfIsTrivial (Rep.trivial (ZMod p) H (ZMod p))
        (Additive.ofMul (Group.Abelianization.of h)) (1 : ZMod p) := by
  let A := Rep.trivial (ZMod p) H (ZMod p)
  change (groupHomology.H1AddEquivOfIsTrivial A).symm
    (Additive.ofMul (Group.Abelianization.of h) ⊗ₜ[ℤ] (1 : A.V)) = _
  rw [groupHomology.H1AddEquivOfIsTrivial_symm_tmul, groupHomology.mkH1OfIsTrivial_apply]

private lemma h1TrivialZModFromQuot_surjective (H : Type) [Group H] (p : ℕ) :
    Function.Surjective (h1TrivialZModFromQuot H p) := fun z ↦ by
  let A := Rep.trivial (ZMod p) H (ZMod p)
  obtain ⟨t, rfl⟩ := (groupHomology.H1AddEquivOfIsTrivial A).symm.surjective z
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ ih₁ ih₂ =>
    obtain ⟨q₁, hq₁⟩ := ih₁; obtain ⟨q₂, hq₂⟩ := ih₂
    exact ⟨q₁ + q₂, by rw [map_add, map_add, hq₁, hq₂]⟩
  | tmul u c =>
    obtain ⟨h, rfl⟩ : ∃ h : H, Additive.ofMul (Group.Abelianization.of h) = u :=
      QuotientGroup.mk'_surjective _ u.toMul
    refine ⟨(ZMod.cast c : ℤ) •
      Additive.ofMul (QuotientGroup.mk' ((⊤ : Subgroup H).pLowerCentralSeries p 1) h), ?_⟩
    have hc : c = (ZMod.cast c : ℤ) • (1 : A.V) := by
      change c = (ZMod.cast c : ℤ) • (1 : ZMod p); simp
    conv_rhs => rw [hc, TensorProduct.tmul_smul, map_zsmul]
    rw [map_zsmul]; rfl

private noncomputable def h1ResToRelZMod (H : Type) [Group H] (p : ℕ) (L : Subgroup H) [L.Normal] :
    (groupHomology.quotientHomologyRep (Rep.trivial (ZMod p) H (ZMod p)) L 1).V →+
      Additive (L ⧸ relPSubgroup p L) :=
  (tensorZModLift p (relPQuot_nsmul_eq_zero p L)
    (Group.Abelianization.lift (QuotientGroup.mk' (relPSubgroup p L))).toAdditive).comp
    (groupHomology.H1AddEquivOfIsTrivial
      (Rep.res L.subtype (Rep.trivial (ZMod p) H (ZMod p)))).toAddMonoidHom

private lemma h1ResToRelZMod_conj (H : Type) [Group H] (p : ℕ) (L : Subgroup H) [L.Normal] (g : H)
    (z : (groupHomology.quotientHomologyRep (Rep.trivial (ZMod p) H (ZMod p)) L 1).V) :
    h1ResToRelZMod H p L
      ((groupHomology.quotientHomologyRep (Rep.trivial (ZMod p) H (ZMod p)) L 1).ρ (g : H ⧸ L) z) =
      h1ResToRelZMod H p L z := by
  let A := Rep.trivial (ZMod p) H (ZMod p)
  rw [groupHomology.quotientHomologyRep_ρ_mk]
  obtain ⟨t, rfl⟩ := (groupHomology.H1AddEquivOfIsTrivial (Rep.res L.subtype A)).symm.surjective z
  change tensorZModLift p _ _ (groupHomology.H1AddEquivOfIsTrivial (Rep.res L.subtype A)
      ((groupHomology.conjActMap A L g 1).hom _)) =
    tensorZModLift p _ _ (groupHomology.H1AddEquivOfIsTrivial (Rep.res L.subtype A) _)
  rw [groupHomology.H1AddEquivOfIsTrivial_conjActMap, AddEquiv.apply_symm_apply]
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add] at hx hy ⊢; rw [hx, hy]
  | tmul u c =>
    obtain ⟨r, rfl⟩ : ∃ r : L, Additive.ofMul (Group.Abelianization.of r) = u :=
      QuotientGroup.mk'_surjective _ u.toMul
    have htriv : (A.ρ g).restrictScalars ℤ c = c := rfl
    simp only [TensorProduct.map_tmul, htriv, AddMonoidHom.coe_toIntLinearMap,
      MonoidHom.toAdditive_apply_apply, toMul_ofMul, Group.Abelianization.map_of]
    change tensorZModLift p _ _ (Additive.ofMul (Group.Abelianization.of
        (groupHomology.normalConjHom L g r)) ⊗ₜ[ℤ] (c : ZMod p)) =
      tensorZModLift p _ _ (Additive.ofMul (Group.Abelianization.of r) ⊗ₜ[ℤ] (c : ZMod p))
    rw [tensorZModLift_tmul, tensorZModLift_tmul]; congr 2
    change Additive.ofMul (QuotientGroup.mk (groupHomology.normalConjHom L g r)) =
      Additive.ofMul (QuotientGroup.mk r)
    congr 1; rw [QuotientGroup.eq, relPSubgroup, Subgroup.mem_subgroupOf]
    have hval : ((((groupHomology.normalConjHom L g r)⁻¹ * r : L) : H)) = ⁅(r : H)⁻¹, g⁆⁻¹ := by
      simp [commutatorElement_def, mul_assoc]
    exact hval ▸ Subgroup.mem_sup_right ((⁅L, (⊤ : Subgroup H)⁆).inv_mem
      (Subgroup.commutator_mem_commutator (L.inv_mem r.property) (Subgroup.mem_top g)))

private noncomputable def conjCoinvariantsZModToRel (H : Type) [Group H] (p : ℕ) (L : Subgroup H)
    [L.Normal] :
    groupHomology.conjCoinvariants (Rep.trivial (ZMod p) H (ZMod p)) L 1 →+
      Additive (L ⧸ relPSubgroup p L) :=
  let _ : Module (ZMod p) (Additive (L ⧸ relPSubgroup p L)) :=
    AddCommGroup.zmodModule (relPQuot_nsmul_eq_zero p L)
  (Representation.Coinvariants.lift
    (groupHomology.quotientHomologyRep (Rep.trivial (ZMod p) H (ZMod p)) L 1).ρ
    ((h1ResToRelZMod H p L).toZModLinearMap p)
    fun q ↦ QuotientGroup.induction_on q fun g ↦
      LinearMap.ext fun z ↦ h1ResToRelZMod_conj H p L g z).toAddMonoidHom

private noncomputable def relToConjCoinvariantsZMod (H : Type) [Group H] (p : ℕ) (L : Subgroup H)
    [L.Normal] :
    Additive (L ⧸ relPSubgroup p L) →+
      groupHomology.conjCoinvariants (Rep.trivial (ZMod p) H (ZMod p)) L 1 := by
  let A := Rep.trivial (ZMod p) H (ZMod p)
  let tmulOne : Additive (Group.Abelianization L) →+
      (Additive (Group.Abelianization L) ⊗[ℤ] (Rep.res L.subtype A).V) :=
    { toFun := fun u ↦ u ⊗ₜ[ℤ] (1 : ZMod p), map_zero' := TensorProduct.zero_tmul _ _,
      map_add' := fun _ _ ↦ TensorProduct.add_tmul _ _ _ }
  let ηAb : Additive (Group.Abelianization L) →+ groupHomology.conjCoinvariants A L 1 :=
    (groupHomology.conjCoinvariantsMk A L 1).hom.toAddMonoidHom.comp
      ((groupHomology.H1AddEquivOfIsTrivial (Rep.res L.subtype A)).symm.toAddMonoidHom.comp tmulOne)
  have hηAb : ∀ r : L, ηAb (Additive.ofMul (Group.Abelianization.of r)) =
      (groupHomology.conjCoinvariantsMk A L 1).hom
        (groupHomology.mkH1OfIsTrivial (Rep.res L.subtype A)
          (Additive.ofMul (Group.Abelianization.of r)) (1 : ZMod p)) := fun r ↦ by
    dsimp only [ηAb, tmulOne, AddMonoidHom.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      LinearMap.toAddMonoidHom_coe, AddEquiv.coe_toAddMonoidHom]
    change (groupHomology.conjCoinvariantsMk A L 1).hom
      ((groupHomology.H1AddEquivOfIsTrivial (Rep.res L.subtype A)).symm
        (Additive.ofMul (Group.Abelianization.of r) ⊗ₜ[ℤ] (1 : (Rep.res L.subtype A).V))) = _
    rw [groupHomology.H1AddEquivOfIsTrivial_symm_tmul, groupHomology.mkH1OfIsTrivial_apply]
  let η : L →* Multiplicative (groupHomology.conjCoinvariants A L 1) :=
    { toFun := fun r ↦ Multiplicative.ofAdd (ηAb (Additive.ofMul (Group.Abelianization.of r))),
      map_one' := by simp, map_mul' := fun x y ↦ by rw [map_mul, ofMul_mul, map_add, ofAdd_add] }
  have hle : L.agemo p 1 ⊔ ⁅L, (⊤ : Subgroup H)⁆ ≤ (η.ker).map L.subtype := by
    rw [sup_le_iff, Subgroup.agemo_le_iff, pow_one, Subgroup.commutator_le]
    refine ⟨fun x hx ↦ ⟨⟨x, hx⟩ ^ p, ?_, Subgroup.coe_pow L ⟨x, hx⟩ p⟩, fun x hx g _ ↦ ?_⟩
    · rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow]
      change Multiplicative.ofAdd (p • ηAb (Additive.ofMul (Group.Abelianization.of ⟨x, hx⟩))) = 1
      have h0 : p • ηAb (Additive.ofMul (Group.Abelianization.of ⟨x, hx⟩)) = 0 := by
        rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]
      rw [h0, ofAdd_zero]
    · let r : L := ⟨x, hx⟩
      refine ⟨r * (groupHomology.normalConjHom L g r)⁻¹, ?_,
        by simp [r, commutatorElement_def, mul_assoc]⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
      change Multiplicative.ofAdd (ηAb (Additive.ofMul (Group.Abelianization.of r))) =
        Multiplicative.ofAdd (ηAb (Additive.ofMul
          (Group.Abelianization.of (groupHomology.normalConjHom L g r))))
      rw [hηAb, hηAb]; congr 1; symm
      have hact := groupHomology.conjActMap_mkH1OfIsTrivial A L g
        (Additive.ofMul (Group.Abelianization.of r)) (1 : ZMod p)
      simp only [MonoidHom.toAdditive_apply_apply, toMul_ofMul, Group.Abelianization.map_of] at hact
      rw [show A.ρ g (1 : ZMod p) = 1 from rfl] at hact; rw [← hact]
      exact congr(($(groupHomology.conjActMap_comp_conjCoinvariantsMk A L g 1)).hom _)
  have hker : relPSubgroup p L ≤ η.ker := by
    rwa [relPSubgroup, Subgroup.subgroupOf_le_iff_inf_le_map_subtype,
      inf_eq_left.mpr (sup_le Subgroup.agemo_le_self (Subgroup.commutator_le_left L ⊤))]
  exact (QuotientGroup.lift _ η hker).toAdditive

private noncomputable def conjCoinvariantsTrivialZModAddEquiv (H : Type) [Group H] (p : ℕ)
    (L : Subgroup H) [L.Normal] :
    groupHomology.conjCoinvariants (Rep.trivial (ZMod p) H (ZMod p)) L 1 ≃+
      Additive (L ⧸ relPSubgroup p L) where
  toFun := conjCoinvariantsZModToRel H p L
  invFun := relToConjCoinvariantsZMod H p L
  left_inv q := by
    let A := Rep.trivial (ZMod p) H (ZMod p); let AR := Rep.res L.subtype A
    let compHom : groupHomology.conjCoinvariants A L 1 →+ groupHomology.conjCoinvariants A L 1 :=
      (relToConjCoinvariantsZMod H p L).comp (conjCoinvariantsZModToRel H p L)
    change compHom q = q
    obtain ⟨z, rfl⟩ : ∃ z, (groupHomology.conjCoinvariantsMk A L 1).hom z = q := by
      rw [groupHomology.conjCoinvariantsMk_def]; exact Representation.Coinvariants.mk_surjective _ q
    obtain ⟨t, rfl⟩ := (groupHomology.H1AddEquivOfIsTrivial AR).symm.surjective z
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
    | tmul u c =>
      obtain ⟨r, rfl⟩ : ∃ r : L, Additive.ofMul (Group.Abelianization.of r) = u :=
        QuotientGroup.mk'_surjective _ u.toMul
      have hc : c = (ZMod.cast c : ℤ) • (1 : AR.V) := by
        change c = (ZMod.cast c : ℤ) • (1 : ZMod p); simp
      rw [hc, TensorProduct.tmul_smul, map_zsmul, map_zsmul, map_zsmul]; congr 1
      have hto : conjCoinvariantsZModToRel H p L ((groupHomology.conjCoinvariantsMk A L 1).hom
          ((groupHomology.H1AddEquivOfIsTrivial AR).symm
            (Additive.ofMul (Group.Abelianization.of r) ⊗ₜ[ℤ] (1 : AR.V)))) =
          Additive.ofMul (QuotientGroup.mk' (relPSubgroup p L) r) := by
        rw [conjCoinvariantsZModToRel, groupHomology.conjCoinvariantsMk_def]
        change tensorZModLift p _ _ ((groupHomology.H1AddEquivOfIsTrivial AR)
          ((groupHomology.H1AddEquivOfIsTrivial AR).symm
            (Additive.ofMul (Group.Abelianization.of r) ⊗ₜ[ℤ] (1 : ZMod p)))) = _
        rw [AddEquiv.apply_symm_apply, tensorZModLift_tmul_one]; rfl
      change relToConjCoinvariantsZMod H p L (conjCoinvariantsZModToRel H p L
        ((groupHomology.conjCoinvariantsMk A L 1).hom ((groupHomology.H1AddEquivOfIsTrivial AR).symm
          (Additive.ofMul (Group.Abelianization.of r) ⊗ₜ[ℤ] (1 : AR.V))))) = _
      rw [hto]; rfl
  right_inv q := by
    let A := Rep.trivial (ZMod p) H (ZMod p); let AR := Rep.res L.subtype A
    obtain ⟨r, rfl⟩ : ∃ r : L, Additive.ofMul (QuotientGroup.mk' (relPSubgroup p L) r) = q :=
      QuotientGroup.mk'_surjective _ q.toMul
    have hfrom : relToConjCoinvariantsZMod H p L
        (Additive.ofMul (QuotientGroup.mk' (relPSubgroup p L) r)) =
        (groupHomology.conjCoinvariantsMk A L 1).hom ((groupHomology.H1AddEquivOfIsTrivial AR).symm
          (Additive.ofMul (Group.Abelianization.of r) ⊗ₜ[ℤ] (1 : AR.V))) := rfl
    rw [hfrom, conjCoinvariantsZModToRel, groupHomology.conjCoinvariantsMk_def]
    change tensorZModLift p _ _ ((groupHomology.H1AddEquivOfIsTrivial AR)
      ((groupHomology.H1AddEquivOfIsTrivial AR).symm
        (Additive.ofMul (Group.Abelianization.of r) ⊗ₜ[ℤ] (1 : ZMod p)))) = _
    rw [AddEquiv.apply_symm_apply, tensorZModLift_tmul_one]; rfl
  map_add' := map_add _

private lemma conjCoinvariantsTrivialZModAddEquiv_symm_mk (H : Type) [Group H] (p : ℕ)
    (L : Subgroup H) [L.Normal] (r : L) :
    (conjCoinvariantsTrivialZModAddEquiv H p L).symm
        (Additive.ofMul (QuotientGroup.mk' (relPSubgroup p L) r)) =
      (groupHomology.conjCoinvariantsMk (Rep.trivial (ZMod p) H (ZMod p)) L 1).hom
        (groupHomology.mkH1OfIsTrivial (Rep.res L.subtype (Rep.trivial (ZMod p) H (ZMod p)))
          (Additive.ofMul (Group.Abelianization.of r)) (1 : ZMod p)) := by
  let A := Rep.trivial (ZMod p) H (ZMod p); let AR := Rep.res L.subtype A
  change (groupHomology.conjCoinvariantsMk A L 1).hom ((groupHomology.H1AddEquivOfIsTrivial AR).symm
    (Additive.ofMul (Group.Abelianization.of r) ⊗ₜ[ℤ] (1 : AR.V))) = _
  rw [groupHomology.H1AddEquivOfIsTrivial_symm_tmul, groupHomology.mkH1OfIsTrivial_apply]

private lemma map_relPSubgroup_le {H₁ H₂ : Type} [Group H₁] [Group H₂] (p : ℕ)
    {L₁ : Subgroup H₁} {L₂ : Subgroup H₂} (f : H₁ →* H₂) (hf : L₁ ≤ L₂.comap f) :
    relPSubgroup p L₁ ≤ (relPSubgroup p L₂).comap (groupHomology.normalSubgroupMap f hf) := by
  intro x hx
  change (groupHomology.normalSubgroupMap f hf x : H₂) ∈ L₂.agemo p 1 ⊔ ⁅L₂, (⊤ : Subgroup H₂)⁆
  rw [groupHomology.coe_normalSubgroupMap_apply]
  have hx' : (x : H₁) ∈ L₁.agemo p 1 ⊔ ⁅L₁, (⊤ : Subgroup H₁)⁆ := hx
  have hmap : f (x : H₁) ∈ (L₁.agemo p 1 ⊔ ⁅L₁, (⊤ : Subgroup H₁)⁆).map f :=
    Subgroup.mem_map_of_mem f hx'
  rw [Subgroup.map_sup, Subgroup.map_agemo, Subgroup.map_commutator] at hmap
  exact sup_le_sup (Subgroup.agemo_mono (Subgroup.map_le_iff_le_comap.mpr hf))
    (Subgroup.commutator_mono (Subgroup.map_le_iff_le_comap.mpr hf) le_top) hmap

private lemma conjCoinvariantsTrivialZModAddEquiv_naturality {H₁ H₂ : Type} [Group H₁] [Group H₂]
    (p : ℕ) {L₁ : Subgroup H₁} [L₁.Normal] {L₂ : Subgroup H₂} [L₂.Normal]
    (f : H₁ →* H₂) (hf : L₁ ≤ L₂.comap f)
    (q : groupHomology.conjCoinvariants (Rep.trivial (ZMod p) H₁ (ZMod p)) L₁ 1) :
    conjCoinvariantsTrivialZModAddEquiv H₂ p L₂
        ((groupHomology.conjCoinvariantsChangeOfGroups f hf (trivialResHom p f) 1).hom q) =
      (QuotientGroup.map (relPSubgroup p L₁) (relPSubgroup p L₂)
        (groupHomology.normalSubgroupMap f hf) (map_relPSubgroup_le p f hf)).toAdditive
        (conjCoinvariantsTrivialZModAddEquiv H₁ p L₁ q) := by
  let A₁ := Rep.trivial (ZMod p) H₁ (ZMod p); let A₂ := Rep.trivial (ZMod p) H₂ (ZMod p)
  obtain ⟨u, rfl⟩ := (conjCoinvariantsTrivialZModAddEquiv H₁ p L₁).symm.surjective q
  rw [AddEquiv.apply_symm_apply]
  obtain ⟨r, rfl⟩ : ∃ r : L₁, Additive.ofMul (QuotientGroup.mk' (relPSubgroup p L₁) r) = u :=
    QuotientGroup.mk'_surjective _ u.toMul
  rw [conjCoinvariantsTrivialZModAddEquiv_symm_mk, groupHomology.conjCoinvariantsChangeOfGroups_mk]
  have hres1 : (groupHomology.normalSubgroupResHom f hf (trivialResHom p f)).hom (1 : ZMod p) =
      (1 : ZMod p) := by rw [groupHomology.normalSubgroupResHom_hom_apply]; rfl
  have hmap1 : ((groupHomology.map (groupHomology.normalSubgroupMap f hf)
      (groupHomology.normalSubgroupResHom f hf (trivialResHom p f)) 1).hom
        (groupHomology.mkH1OfIsTrivial (Rep.res L₁.subtype A₁)
          (Additive.ofMul (Group.Abelianization.of r)) (1 : ZMod p))) =
      groupHomology.mkH1OfIsTrivial (Rep.res L₂.subtype A₂)
        (Additive.ofMul (Group.Abelianization.of (groupHomology.normalSubgroupMap f hf r)))
        (1 : ZMod p) := by
    refine (TauCeti.groupHomology.map_mkH1OfIsTrivial (groupHomology.normalSubgroupMap f hf)
      (groupHomology.normalSubgroupResHom f hf (trivialResHom p f))
      (Additive.ofMul (Group.Abelianization.of r)) (1 : ZMod p)).trans ?_
    simp only [MonoidHom.toAdditive_apply_apply, toMul_ofMul, Group.Abelianization.map_of,
      hres1]; rfl
  rw [hmap1, ← conjCoinvariantsTrivialZModAddEquiv_symm_mk, AddEquiv.apply_symm_apply]; rfl

private noncomputable def trivialQuotientCoinvariantsEquiv (H : Type) [Group H] (p : ℕ)
    (L : Subgroup H) [L.Normal] :
    ((Rep.trivial (ZMod p) H (ZMod p)).quotientToCoinvariants L).V ≃ₗ[ZMod p] ZMod p :=
  Submodule.quotEquivOfEqBot _ <| Submodule.span_eq_bot.mpr fun _ hx ↦ by
    rcases hx with ⟨⟨_, z⟩, rfl⟩; exact sub_self z

private lemma coinf_changeOfGroups {k H₁ H₂ : Type} [CommRing k] [Group H₁] [Group H₂]
    {A₁ : Rep.{0} k H₁} {A₂ : Rep.{0} k H₂} {L₁ : Subgroup H₁} [L₁.Normal]
    {L₂ : Subgroup H₂} [L₂.Normal] (f : H₁ →* H₂) (hf : L₁ ≤ L₂.comap f)
    (φ : A₁ ⟶ Rep.res f A₂) (n : ℕ) :
    groupHomology.map f φ n ≫ groupHomology.coinf A₂ L₂ n = groupHomology.coinf A₁ L₁ n ≫
      groupHomology.map (QuotientGroup.map L₁ L₂ f hf)
        (groupHomology.quotientToCoinvariantsResHom f hf φ) n := by
  let mk₁ : A₁ ⟶ Rep.res (QuotientGroup.mk' L₁) (A₁.quotientToCoinvariants L₁) :=
    Rep.toCoinvariantsMkQ A₁ L₁
  let mk₂ : A₂ ⟶ Rep.res (QuotientGroup.mk' L₂) (A₂.quotientToCoinvariants L₂) :=
    Rep.toCoinvariantsMkQ A₂ L₂
  rw [groupHomology.coinf_def, groupHomology.coinf_def]
  change groupHomology.map f φ n ≫ groupHomology.map (QuotientGroup.mk' L₂) mk₂ n =
    groupHomology.map (QuotientGroup.mk' L₁) mk₁ n ≫ _
  rw [← groupHomology.map_comp, ← groupHomology.map_comp]
  exact groupHomology.map_congr (by ext; rfl)
    (LinearMap.ext fun m ↦ (groupHomology.quotientToCoinvariantsResHom_mk f hf φ m).symm) n

private lemma coresFromConjCoinvariants_changeOfGroups {k H₁ H₂ : Type} [CommRing k] [Group H₁]
    [Group H₂] {A₁ : Rep.{0} k H₁} {A₂ : Rep.{0} k H₂} {L₁ : Subgroup H₁} [L₁.Normal]
    {L₂ : Subgroup H₂} [L₂.Normal] (f : H₁ →* H₂) (hf : L₁ ≤ L₂.comap f)
    (φ : A₁ ⟶ Rep.res f A₂) (n : ℕ) :
    groupHomology.conjCoinvariantsChangeOfGroups f hf φ n ≫
      groupHomology.coresFromConjCoinvariants A₂ L₂ n =
      groupHomology.coresFromConjCoinvariants A₁ L₁ n ≫ groupHomology.map f φ n := by
  refine (cancel_epi (groupHomology.conjCoinvariantsMk A₁ L₁ n)).1 ?_
  rw [groupHomology.conjCoinvariantsMk_comp_changeOfGroups_assoc,
    groupHomology.conjCoinvariantsMk_comp_coresFromConjCoinvariants,
    groupHomology.conjCoinvariantsMk_comp_coresFromConjCoinvariants_assoc,
    ← groupHomology.map_comp, ← groupHomology.map_comp]
  exact groupHomology.map_congr (by ext; simp) (by ext; simp) n

private lemma four_lemma_injective {k : Type} [CommRing k]
    {M₁ M₂ M₃ M₄ N₁ N₂ N₃ N₄ : ModuleCat.{0} k}
    {f₁ : M₁ ⟶ M₂} {g₁ : M₂ ⟶ M₃} {h₁ : M₃ ⟶ M₄} {f₂ : N₁ ⟶ N₂} {g₂ : N₂ ⟶ N₃} {h₂ : N₃ ⟶ N₄}
    {v₁ : M₁ ⟶ N₁} {v₂ : M₂ ⟶ N₂} {v₃ : M₃ ⟶ N₃} {v₄ : M₄ ⟶ N₄}
    (hcomp₁ : f₁ ≫ g₁ = 0) (hex₁ : LinearMap.range g₁.hom = LinearMap.ker h₁.hom)
    (hex₂ : LinearMap.range f₂.hom = LinearMap.ker g₂.hom)
    (hsq₁ : v₁ ≫ f₂ = f₁ ≫ v₂) (hsq₂ : v₂ ≫ g₂ = g₁ ≫ v₃) (hsq₃ : v₃ ≫ h₂ = h₁ ≫ v₄)
    (hv₁ : Function.Surjective v₁.hom) (hv₂ : Function.Injective v₂.hom)
    (hv₄ : Function.Injective v₄.hom) : Function.Injective v₃.hom := by
  rw [injective_iff_map_eq_zero] at hv₄ ⊢; intro x hx
  have hh₁x : x ∈ LinearMap.ker h₁.hom := LinearMap.mem_ker.mpr <| hv₄ _ <| by
    calc v₄.hom (h₁.hom x) = (v₃ ≫ h₂).hom x := by rw [hsq₃]; rfl
      _ = 0 := by change h₂.hom (v₃.hom x) = 0; rw [hx, map_zero]
  rw [← hex₁] at hh₁x; obtain ⟨y, rfl⟩ := hh₁x
  have hg₂y : v₂.hom y ∈ LinearMap.ker g₂.hom := LinearMap.mem_ker.mpr <| by
    calc g₂.hom (v₂.hom y) = (g₁ ≫ v₃).hom y := by rw [← hsq₂]; rfl
      _ = 0 := hx
  rw [← hex₂] at hg₂y; obtain ⟨z, hz⟩ := hg₂y; obtain ⟨w, rfl⟩ := hv₁ z
  have hfw : f₁.hom w = y := hv₂ <| by
    calc v₂.hom (f₁.hom w) = (v₁ ≫ f₂).hom w := by rw [hsq₁]; rfl
      _ = v₂.hom y := hz
  exact hfw ▸ congr(($hcomp₁).hom w)

private lemma isPGroup_quotient_top_pLowerCentralSeries {G : Type*} [Group G] (p k : ℕ) :
    IsPGroup p (G ⧸ (⊤ : Subgroup G).pLowerCentralSeries p k) := by
  induction k with
  | zero =>
    have : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
    have : Subsingleton (G ⧸ (⊤ : Subgroup G).pLowerCentralSeries p 0) :=
      (QuotientGroup.quotientMulEquivOfEq
        ((⊤ : Subgroup G).pLowerCentralSeries_zero p)).toEquiv.subsingleton
    exact fun _ ↦ ⟨0, Subsingleton.elim _ _⟩
  | succ k ih =>
    intro q; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨m, hm⟩ := ih (g : G ⧸ (⊤ : Subgroup G).pLowerCentralSeries p k)
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hm
    exact ⟨m + 1, by
      rw [pow_succ, pow_mul, ← QuotientGroup.mk_pow]
      exact (⊤ : Subgroup G).mk_pow_eq_one_of_mem_pLowerCentralSeries p hm⟩

private lemma sylow_sup_eq_top_of_isPGroup_quotient {p : ℕ} (hp : p.Prime) {G : Type*}
    [Group G] [Finite G] (P : Sylow p G) {N : Subgroup G} [N.Normal]
    (hQ : IsPGroup p (G ⧸ N)) : N ⊔ (P : Subgroup G) = ⊤ := by
  have : Fact p.Prime := ⟨hp⟩
  let H : Subgroup G := N ⊔ (P : Subgroup G)
  have hdvdP : H.index ∣ (P : Subgroup G).index := Subgroup.index_dvd_of_le le_sup_right
  have hdvdN : H.index ∣ N.index := Subgroup.index_dvd_of_le le_sup_left
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hQ
  rw [← Subgroup.index_eq_card] at hm; rw [hm] at hdvdN
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).mp hdvdN
  rcases eq_or_ne j 0 with rfl | hj0
  · exact Subgroup.index_eq_one.mp hj
  · exact absurd ((dvd_pow_self p hj0).trans (hj ▸ hdvdP)) P.not_dvd_index

private lemma sylow_sup_top_pLowerCentralSeries_eq_top {p : ℕ} (hp : p.Prime) {G : Type*}
    [Group G] [Finite G] (P : Sylow p G) (k : ℕ) :
    (P : Subgroup G) ⊔ (⊤ : Subgroup G).pLowerCentralSeries p k = ⊤ :=
  sup_comm ((⊤ : Subgroup G).pLowerCentralSeries p k) (P : Subgroup G) ▸
    sylow_sup_eq_top_of_isPGroup_quotient hp P (isPGroup_quotient_top_pLowerCentralSeries p k)

private lemma map_mk'_surjective_of_sup_eq_top {G : Type*} [Group G] {N K : Subgroup G}
    [N.Normal] (hsup : N ⊔ K = ⊤) :
    Function.Surjective ((QuotientGroup.mk' N).comp K.subtype) := fun y ↦ by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
  have hcomap : (K.map (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N) = ⊤ := by
    rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_comm, hsup]
  obtain ⟨u, huK, hu⟩ := Subgroup.mem_map.mp
    (Subgroup.mem_comap.mp (hcomap.symm ▸ Subgroup.mem_top g))
  exact ⟨⟨u, huK⟩, hu⟩

private lemma inf_pLowerCentralSeries_one_of_sup_eq_top {p : ℕ} {G : Type} [Group G]
    (P : Sylow p G) {N : Subgroup G} [N.Normal] (hNP : N ⊔ (P : Subgroup G) = ⊤)
    (hN : N.subgroupOf (P : Subgroup G) ≤
      (⊤ : Subgroup (P : Subgroup G)).pLowerCentralSeries p 1) :
    (P : Subgroup G) ⊓ (⊤ : Subgroup G).pLowerCentralSeries p 1 =
      (P : Subgroup G).pLowerCentralSeries p 1 := by
  refine le_antisymm ?_ (le_inf ((P : Subgroup G).pLowerCentralSeries_le p 1)
    (Subgroup.pLowerCentralSeries_mono p 1 le_top))
  let Φ : Subgroup (P : Subgroup G) := (⊤ : Subgroup (P : Subgroup G)).pLowerCentralSeries p 1
  let q : (P : Subgroup G) →* G ⧸ N := (QuotientGroup.mk' N).comp (P : Subgroup G).subtype
  have hq_ker : q.ker = N.subgroupOf (P : Subgroup G) := by ext x; exact QuotientGroup.eq_one_iff _
  let e₀ := QuotientGroup.quotientKerEquivOfSurjective q (map_mk'_surjective_of_sup_eq_top hNP)
  let π := QuotientGroup.map q.ker Φ (MonoidHom.id _) (hq_ker.le.trans hN)
  let f : G →* ((P : Subgroup G) ⧸ Φ) := π.comp (e₀.symm.toMonoidHom.comp (QuotientGroup.mk' N))
  have hf_P : ∀ x : (P : Subgroup G), f (x : G) = QuotientGroup.mk' Φ x := fun x ↦ by
    change π (e₀.symm (q x)) = QuotientGroup.mk' Φ x
    have hqx : q x = e₀ (QuotientGroup.mk' q.ker x) := rfl; rw [hqx, e₀.symm_apply_apply]; rfl
  have hlamG1_ker : (⊤ : Subgroup G).pLowerCentralSeries p 1 ≤ f.ker := by
    rw [Subgroup.pLowerCentralSeries_succ_le_iff]
    refine ⟨fun x _ ↦ ?_, fun x _ y _ ↦ ?_⟩
    · rw [MonoidHom.mem_ker, map_pow]; obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (f x)
      exact hu ▸ (⊤ : Subgroup (P : Subgroup G)).mk_pow_eq_one_of_mem_pLowerCentralSeries p
        (((⊤ : Subgroup (P : Subgroup G)).pLowerCentralSeries_zero p).symm ▸ Subgroup.mem_top u)
    · rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute]
      obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (f x)
      obtain ⟨v, hv⟩ := QuotientGroup.mk_surjective (f y); rw [← hu, ← hv]
      exact (⊤ : Subgroup (P : Subgroup G)).commute_mk_of_mem_pLowerCentralSeries p
        (((⊤ : Subgroup (P : Subgroup G)).pLowerCentralSeries_zero p).symm ▸ Subgroup.mem_top u)
        (((⊤ : Subgroup (P : Subgroup G)).pLowerCentralSeries_zero p).symm ▸ Subgroup.mem_top v)
  intro g ⟨hgP, hg1⟩
  have hfg : f (⟨g, hgP⟩ : (P : Subgroup G)) = 1 := hlamG1_ker hg1
  rw [hf_P, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hfg; dsimp only [Φ] at hfg
  rwa [← Subgroup.subgroupOf_pLowerCentralSeries 1, Subgroup.mem_subgroupOf] at hfg

private lemma cores_two_trivialResHom_surjective {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
    [Finite G] (P : Sylow p G) :
    Function.Surjective (groupHomology.map (P : Subgroup G).subtype
      (trivialResHom p (P : Subgroup G).subtype) 2).hom := by
  let ι : (P : Subgroup G) →* G := (P : Subgroup G).subtype
  let AP : Rep.{0} (ZMod p) (P : Subgroup G) := Rep.trivial (ZMod p) (P : Subgroup G) (ZMod p)
  let AG : Rep.{0} (ZMod p) G := Rep.trivial (ZMod p) G (ZMod p)
  let α : AP ⟶ Rep.res (MonoidHom.id _) (Rep.res ι AG) := Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩
  let β : Rep.res ι AG ⟶ Rep.res (MonoidHom.id _) AP := Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩
  have hfac : groupHomology.map ι (trivialResHom p ι) 2 =
      groupHomology.map (MonoidHom.id _) α 2 ≫ groupHomology.map ι (𝟙 (Rep.res ι AG)) 2 := by
    rw [← groupHomology.map_comp]; exact groupHomology.map_congr rfl (by ext; simp [α]) 2
  have hcomp_id : groupHomology.map ((MonoidHom.id _).comp (MonoidHom.id _))
      (β ≫ (Rep.resFunctor (MonoidHom.id _)).map α) 2 =
      groupHomology.map (MonoidHom.id _) (𝟙 (Rep.res ι AG)) 2 :=
    groupHomology.map_congr (MonoidHom.id_comp _) (LinearMap.ext fun _ ↦ rfl) 2
  have hsurj_α : Function.Surjective (groupHomology.map (MonoidHom.id _) α 2).hom := fun y ↦ by
    refine ⟨(groupHomology.map (MonoidHom.id _) β 2).hom y, ?_⟩
    change (groupHomology.map (MonoidHom.id _) β 2 ≫
      groupHomology.map (MonoidHom.id _) α 2).hom y = y
    rw [← groupHomology.map_comp, hcomp_id, groupHomology.map_id]; rfl
  have hsurj_cores : Function.Surjective (groupHomology.map ι (𝟙 (Rep.res ι AG)) 2).hom :=
    groupHomology.cores_surjective_of_isUnit_index
      (groupHomology.isUnit_index_sylow_of_pow_cast_eq_zero p P (j := 1)
        (by rw [pow_one, ZMod.natCast_self])) 2
  rw [hfac, ModuleCat.hom_comp, LinearMap.coe_comp]; exact hsurj_cores.comp hsurj_α

private lemma map_one_trivialResHom_injective {p : ℕ} {G : Type} [Group G] (P : Sylow p G)
    (hbase : (P : Subgroup G) ⊓ (⊤ : Subgroup G).pLowerCentralSeries p 1 =
      (P : Subgroup G).pLowerCentralSeries p 1) :
    Function.Injective (groupHomology.map (P : Subgroup G).subtype
      (trivialResHom p (P : Subgroup G).subtype) 1).hom := by
  let ι : (P : Subgroup G) →* G := (P : Subgroup G).subtype
  let AG := Rep.trivial (ZMod p) G (ZMod p)
  rw [injective_iff_map_eq_zero]; intro z hz
  obtain ⟨q, rfl⟩ := h1TrivialZModFromQuot_surjective (P : Subgroup G) p z
  obtain ⟨x, rfl⟩ : ∃ x : (P : Subgroup G),
      Additive.ofMul (QuotientGroup.mk'
        ((⊤ : Subgroup (P : Subgroup G)).pLowerCentralSeries p 1) x) = q :=
    QuotientGroup.mk'_surjective _ q.toMul
  have hmap : (groupHomology.map ι (trivialResHom p ι) 1).hom
      (h1TrivialZModFromQuot (P : Subgroup G) p (Additive.ofMul (QuotientGroup.mk' _ x))) =
      groupHomology.mkH1OfIsTrivial AG (Additive.ofMul (Group.Abelianization.of (x : G)))
        (1 : ZMod p) :=
    by
      rw [h1TrivialZModFromQuot_mk]
      refine (TauCeti.groupHomology.map_mkH1OfIsTrivial ι (trivialResHom p ι)
        (Additive.ofMul (Group.Abelianization.of x)) (1 : ZMod p)).trans ?_
      simp only [MonoidHom.toAdditive_apply_apply, toMul_ofMul, Group.Abelianization.map_of]; rfl
  have h0 := congrArg (h1TrivialZModToQuot G p) (hmap.symm.trans hz)
  rw [map_zero, h1TrivialZModToQuot_mk] at h0
  have hx_mem : (x : G) ∈ (P : Subgroup G) ⊓ (⊤ : Subgroup G).pLowerCentralSeries p 1 :=
    ⟨x.property, (QuotientGroup.eq_one_iff (x : G)).mp (ofMul_eq_zero.mp h0)⟩
  rw [hbase] at hx_mem
  have hx_top : x ∈ (⊤ : Subgroup (P : Subgroup G)).pLowerCentralSeries p 1 := by
    rwa [← Subgroup.subgroupOf_pLowerCentralSeries 1, Subgroup.mem_subgroupOf]
  rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx_top, ofMul_one, map_zero]

private lemma inf_pLowerCentralSeries_succ {p : ℕ} (hp : p.Prime) {G : Type} [Group G] [Finite G]
    (P : Sylow p G)
    (hv₁_surj : Function.Surjective (groupHomology.map (P : Subgroup G).subtype
      (trivialResHom p (P : Subgroup G).subtype) 2).hom)
    (hv₄_inj : Function.Injective (groupHomology.map (P : Subgroup G).subtype
      (trivialResHom p (P : Subgroup G).subtype) 1).hom)
    {k : ℕ} (ih : (P : Subgroup G) ⊓ (⊤ : Subgroup G).pLowerCentralSeries p k =
      (P : Subgroup G).pLowerCentralSeries p k) :
    (P : Subgroup G) ⊓ (⊤ : Subgroup G).pLowerCentralSeries p (k + 1) =
      (P : Subgroup G).pLowerCentralSeries p (k + 1) := by
  refine le_antisymm ?_ (le_inf ((P : Subgroup G).pLowerCentralSeries_le p (k + 1))
    (Subgroup.pLowerCentralSeries_mono p (k + 1) le_top))
  -- Step 1: Identify `P / λ_k(P)` with `G / λ_k(G)` and transfer `H₂(-, F_p)`.
  let ι : (P : Subgroup G) →* G := (P : Subgroup G).subtype
  let AP : Rep.{0} (ZMod p) (P : Subgroup G) := Rep.trivial (ZMod p) (P : Subgroup G) (ZMod p)
  let AG : Rep.{0} (ZMod p) G := Rep.trivial (ZMod p) G (ZMod p)
  let φ : AP ⟶ Rep.res ι AG := trivialResHom p ι
  let LP : Subgroup (P : Subgroup G) := (⊤ : Subgroup (P : Subgroup G)).pLowerCentralSeries p k
  let LG : Subgroup G := (⊤ : Subgroup G).pLowerCentralSeries p k
  have hLP : LP ≤ LG.comap ι := fun x hx ↦ by
    dsimp only [LP] at hx; rw [← Subgroup.subgroupOf_pLowerCentralSeries k] at hx
    exact Subgroup.pLowerCentralSeries_mono p k le_top hx
  let qmap : ((P : Subgroup G) ⧸ LP) →* (G ⧸ LG) := QuotientGroup.map LP LG ι hLP
  have hqmap_bij : Function.Bijective qmap := by
    refine ⟨?_, fun y ↦ ?_⟩
    · rw [injective_iff_map_eq_one]; intro q hq; obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      have hxG : (x : G) ∈ (P : Subgroup G) ⊓ LG :=
          ⟨x.property, (QuotientGroup.eq_one_iff (x : G)).mp hq⟩
      dsimp only [LG] at hxG; rw [ih] at hxG
      have hxLP : x ∈ LP := by
        dsimp only [LP]; rwa [← Subgroup.subgroupOf_pLowerCentralSeries k, Subgroup.mem_subgroupOf]
      exact (QuotientGroup.eq_one_iff x).mpr hxLP
    · obtain ⟨u, hu⟩ := map_mk'_surjective_of_sup_eq_top
        (sup_comm (P : Subgroup G) LG ▸ sylow_sup_top_pLowerCentralSeries_eq_top hp P k) y
      exact ⟨QuotientGroup.mk' LP u, hu⟩
  let eQ : ((P : Subgroup G) ⧸ LP) ≃* (G ⧸ LG) := MulEquiv.ofBijective qmap hqmap_bij
  let eCP := trivialQuotientCoinvariantsEquiv (P : Subgroup G) p LP
  let eCG := trivialQuotientCoinvariantsEquiv G p LG
  let eCoeff : (AP.quotientToCoinvariants LP).V ≃ₗ[ZMod p] (AG.quotientToCoinvariants LG).V :=
    eCP.trans eCG.symm
  have heCoeff_eq :
      (groupHomology.quotientToCoinvariantsResHom ι hLP φ).hom.toLinearMap = eCoeff.toLinearMap :=
    by
      refine Representation.Coinvariants.hom_ext <| LinearMap.ext fun m ↦ eCG.injective ?_
      change eCG ((groupHomology.quotientToCoinvariantsResHom ι hLP φ).hom
          (Representation.Coinvariants.mk _ m)) =
        eCG (eCG.symm (eCP (Representation.Coinvariants.mk _ m)))
      rw [groupHomology.quotientToCoinvariantsResHom_mk, eCG.apply_symm_apply]; rfl
  have hv₂_eq : groupHomology.map qmap (groupHomology.quotientToCoinvariantsResHom ι hLP φ) 2 =
      (groupHomology.mapIso eQ eCoeff (fun r ↦ by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective r
        refine Representation.Coinvariants.hom_ext <| LinearMap.ext fun m ↦ ?_
        rw [LinearMap.comp_apply, LinearMap.comp_apply, ← heCoeff_eq]
        exact Rep.hom_comm_apply (groupHomology.quotientToCoinvariantsResHom ι hLP φ)
          (x : (P : Subgroup G) ⧸ LP) (Representation.Coinvariants.mk _ m)) 2).hom :=
    groupHomology.map_congr rfl heCoeff_eq 2
  have hv₂_inj : Function.Injective
      (groupHomology.map qmap (groupHomology.quotientToCoinvariantsResHom ι hLP φ) 2).hom :=
    hv₂_eq ▸ (groupHomology.mapIso eQ eCoeff _ 2).toLinearEquiv.injective
  -- Step 2: Apply the four-lemma to the five-term exact sequence ladder.
  have hv₃_inj : Function.Injective
      (groupHomology.conjCoinvariantsChangeOfGroups ι hLP φ 1).hom :=
    four_lemma_injective (groupHomology.coinf_two_comp_transgression AP LP)
      (groupHomology.range_transgression_eq_ker_coresFromConjCoinvariants AP LP)
      (groupHomology.range_coinf_two_eq_ker_transgression AG LG)
      (coinf_changeOfGroups ι hLP φ 2) (groupHomology.transgression_changeOfGroups ι hLP φ)
      (coresFromConjCoinvariants_changeOfGroups ι hLP φ 1) hv₁_surj hv₂_inj hv₄_inj
  -- Step 3: Translate injectivity on `H₁(-, F_p)` coinvariants to `P ∩ λ_{k+1}(G) ≤ λ_{k+1}(P)`.
  intro g ⟨hgP, hg_succ⟩
  have hg_k : g ∈ (P : Subgroup G) ⊓ LG :=
    ⟨hgP, ((⊤ : Subgroup G).pLowerCentralSeries_succ_le p k) hg_succ⟩
  dsimp only [LG] at hg_k; rw [ih] at hg_k
  have hu_LP : (⟨g, hgP⟩ : (P : Subgroup G)) ∈ LP := by
    dsimp only [LP]; rwa [← Subgroup.subgroupOf_pLowerCentralSeries k, Subgroup.mem_subgroupOf]
  let r : LP := ⟨⟨g, hgP⟩, hu_LP⟩
  let q₁ : groupHomology.conjCoinvariants AP LP 1 :=
    (conjCoinvariantsTrivialZModAddEquiv (P : Subgroup G) p LP).symm
      (Additive.ofMul (QuotientGroup.mk' (relPSubgroup p LP) r))
  have hq₁_map : (groupHomology.conjCoinvariantsChangeOfGroups ι hLP φ 1).hom q₁ = 0 := by
    apply (conjCoinvariantsTrivialZModAddEquiv G p LG).injective
    rw [map_zero, conjCoinvariantsTrivialZModAddEquiv_naturality, AddEquiv.apply_symm_apply]
    have hr_mem : groupHomology.normalSubgroupMap ι hLP r ∈ relPSubgroup p LG := by
      rw [relPSubgroup, Subgroup.mem_subgroupOf, groupHomology.coe_normalSubgroupMap_apply]
      change g ∈ LG.agemo p 1 ⊔ ⁅LG, (⊤ : Subgroup G)⁆
      rwa [← Subgroup.pLowerCentralSeries_succ_eq_agemo_sup_commutator]
    change Additive.ofMul (QuotientGroup.mk' (relPSubgroup p LG)
      (groupHomology.normalSubgroupMap ι hLP r)) = 0
    rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff _).mpr hr_mem, ofMul_one]
  have hq₁_zero : q₁ = 0 := hv₃_inj (hq₁_map.trans (map_zero _).symm)
  have hr_rel : r ∈ relPSubgroup p LP := by
    have h1 : Additive.ofMul (QuotientGroup.mk' (relPSubgroup p LP) r) = 0 := by
      have h := congrArg (conjCoinvariantsTrivialZModAddEquiv (P : Subgroup G) p LP) hq₁_zero
      rwa [AddEquiv.apply_symm_apply, map_zero] at h
    have h2 : QuotientGroup.mk' (relPSubgroup p LP) r = 1 := ofMul_eq_zero.mp h1
    rwa [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h2
  have hu_succ : (⟨g, hgP⟩ : (P : Subgroup G)) ∈
      (⊤ : Subgroup (P : Subgroup G)).pLowerCentralSeries p (k + 1) := by
    rw [Subgroup.pLowerCentralSeries_succ_eq_agemo_sup_commutator]; exact hr_rel
  rwa [← Subgroup.subgroupOf_pLowerCentralSeries (k + 1), Subgroup.mem_subgroupOf] at hu_succ

private lemma isPNilpotent_of_sup_eq_top_type0 {p : ℕ} (hp : p.Prime) {G : Type} [Group G]
    [Finite G] (P : Sylow p G) {N : Subgroup G} [N.Normal] (hNP : N ⊔ (P : Subgroup G) = ⊤)
    (hN : N.subgroupOf (P : Subgroup G) ≤
      (⊤ : Subgroup (P : Subgroup G)).pLowerCentralSeries p 1) : Group.IsPNilpotent p G := by
  have : Fact p.Prime := ⟨hp⟩
  -- Step 1: Establish the induction base `k = 1` and homology vertical hypotheses.
  have hbase := inf_pLowerCentralSeries_one_of_sup_eq_top P hNP hN
  have hv₁_surj := cores_two_trivialResHom_surjective P
  have hv₄_inj := map_one_trivialResHom_injective P hbase
  -- Step 2: Induct along `k` to show `P ∩ λ_k(G) = λ_k(P)` for all `k`.
  have hall : ∀ k : ℕ, (P : Subgroup G) ⊓ (⊤ : Subgroup G).pLowerCentralSeries p k =
      (P : Subgroup G).pLowerCentralSeries p k := fun k ↦ by
    induction k with
    | zero =>
      rw [(⊤ : Subgroup G).pLowerCentralSeries_zero p,
        (P : Subgroup G).pLowerCentralSeries_zero p, inf_top_eq]
    | succ k ih => exact inf_pLowerCentralSeries_succ hp P hv₁_surj hv₄_inj ih
  -- Step 3: Choose `n` with `λ_n(P) = ⊥`, yielding a normal `p`-complement `λ_n(G)`.
  obtain ⟨n, hn⟩ := P.isPGroup.exists_pLowerCentralSeries_eq_bot
  let K : Subgroup G := (⊤ : Subgroup G).pLowerCentralSeries p n
  have hdisj : Disjoint K (P : Subgroup G) :=
    disjoint_iff.mpr (inf_comm K (P : Subgroup G) ▸ (hall n).trans hn)
  have hbij : Function.Bijective ((QuotientGroup.mk' K).comp (P : Subgroup G).subtype) := by
    refine ⟨?_, map_mk'_surjective_of_sup_eq_top
      (sup_comm (P : Subgroup G) K ▸ sylow_sup_top_pLowerCentralSeries_eq_top hp P n)⟩
    rw [injective_iff_map_eq_one]; intro x hx
    exact Subtype.ext (Subgroup.disjoint_def.mp hdisj ((QuotientGroup.eq_one_iff (x : G)).mp hx)
      x.property)
  have hcardP : Nat.card (P : Subgroup G) = K.index :=
    (Nat.card_congr (Equiv.ofBijective _ hbij)).trans K.index_eq_card.symm
  have hcomp : K.IsComplement' (P : Subgroup G) :=
    Subgroup.isComplement'_of_card_mul_and_disjoint (hcardP ▸ K.card_mul_index) hdisj
  have hcardK : Nat.card K = (P : Subgroup G).index :=
    Nat.eq_of_mul_eq_mul_right Nat.card_pos <|
      hcomp.card_mul_card.trans ((P : Subgroup G).card_mul_index.symm.trans (mul_comm _ _))
  have hK_pi : IsPiGroup ({p}ᶜ : Set ℕ) K :=
    isPiGroup_iff_prime_dvd_card.mpr fun q _ hqK hqp ↦
      P.not_dvd_index (by rwa [Set.mem_singleton_iff.mp hqp, hcardK] at hqK)
  obtain ⟨hK_eq, hK_p⟩ := Group.eq_piCore_of_normal_of_isComplement'_sylow hp hK_pi hcomp
  exact Group.isPNilpotent_iff_isPGroup_quotient_piCore.mpr
    (hK_p.of_equiv (QuotientGroup.quotientMulEquivOfEq hK_eq))

end HomologicalEngine

/-! ### 2. Tate's $p$-nilpotency theorem and corollaries -/

namespace Group

/-- **Tate's $p$-nilpotency theorem (join form)**: for any prime $p$, finite group $G$, Sylow
$p$-subgroup $P \in \mathrm{Syl}_p(G)$, and normal subgroup $N \trianglelefteq G$ satisfying
`N.subgroupOf (P : Subgroup G) ≤ frattini (P : Subgroup G)`, the subgroup $N \sqcup P$ is
$p$-nilpotent. -/
theorem isPNilpotent_sup_of_normal_subgroupOf_le_frattini {p : ℕ} (hp : p.Prime)
    {G : Type u} [Group G] [Finite G] (P : Sylow p G) {N : Subgroup G} [N.Normal]
    (hN : N.subgroupOf (P : Subgroup G) ≤ frattini (P : Subgroup G)) :
    Group.IsPNilpotent p ↥(N ⊔ (P : Subgroup G)) := by
  have : Fact p.Prime := ⟨hp⟩
  -- Step 1: Pass to `K = N ⊔ P` and shrink to `G₀ : Type` for `ZMod p`-homology.
  let K : Subgroup G := N ⊔ (P : Subgroup G)
  let G₀ : Type := Shrink.{0} K; let e : G₀ ≃* K := Shrink.mulEquiv
  have : Finite G₀ := Finite.of_equiv K e.symm.toEquiv
  let P' : Sylow p K := P.subtype (le_sup_right : (P : Subgroup G) ≤ K)
  let P₀ : Sylow p G₀ := P'.comapOfInjective e.toMonoidHom e.injective
    (by rw [MonoidHom.range_eq_top.mpr e.surjective]; exact le_top)
  let N' : Subgroup K := N.subgroupOf K; let N₀ : Subgroup G₀ := N'.comap e.toMonoidHom
  have : N'.Normal := Subgroup.normal_subgroupOf
  have : N₀.Normal := Subgroup.Normal.comap ‹_› e.toMonoidHom
  -- Step 2: Verify `N₀ ⊔ P₀ = ⊤` and `N₀ ∩ P₀ ≤ λ₁(p, P₀)`.
  have hNP' : N' ⊔ (P' : Subgroup K) = ⊤ := by
    apply Subgroup.map_subtype_inj.mp
    rw [Subgroup.map_sup, Subgroup.subgroupOf_map_subtype, show (P' : Subgroup K) =
      (P : Subgroup G).subgroupOf K from rfl, Subgroup.subgroupOf_map_subtype,
      inf_eq_left.mpr (le_sup_left : N ≤ K), inf_eq_left.mpr (le_sup_right : (P : Subgroup G) ≤ K),
      Subgroup.map_top, K.range_subtype]
  have hNP₀ : N₀ ⊔ (P₀ : Subgroup G₀) = ⊤ := by
    rw [Subgroup.eq_top_iff']; intro x
    have hex : e x ∈ N' ⊔ (P' : Subgroup K) := hNP' ▸ Subgroup.mem_top (e x)
    have hmap : (N₀ ⊔ (P₀ : Subgroup G₀)).map e.toMonoidHom = N' ⊔ (P' : Subgroup K) := by
      rw [Subgroup.map_sup, Subgroup.map_comap_eq_self_of_surjective e.surjective,
        show (P₀ : Subgroup G₀) = (P' : Subgroup K).comap e.toMonoidHom from rfl,
        Subgroup.map_comap_eq_self_of_surjective e.surjective]
    obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp (hmap.symm ▸ hex); exact e.injective hyx ▸ hy
  let eP : (P₀ : Subgroup G₀) ≃* (P : Subgroup G) :=
    { toFun := fun x ↦ ⟨(e x.val : G), x.property⟩
      invFun := fun y ↦ ⟨e.symm ⟨y.val, (le_sup_right : (P : Subgroup G) ≤ K) y.property⟩, by
        change ((e (e.symm ⟨y.val, (le_sup_right : (P : Subgroup G) ≤ K) y.property⟩) : K) : G) ∈
          (P : Subgroup G)
        rw [e.apply_symm_apply]; exact y.property⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext <| by
        change ((e (e.symm ⟨y.val, (le_sup_right : (P : Subgroup G) ≤
            K) y.property⟩) : K) : G) = y.val
        rw [e.apply_symm_apply]
      map_mul' := fun x y ↦ Subtype.ext (by simp) }
  have hN_l1 := hN.trans P.isPGroup.frattini_eq_top_pLowerCentralSeries_one.le
  have hN₀ : N₀.subgroupOf (P₀ : Subgroup G₀) ≤
      (⊤ : Subgroup (P₀ : Subgroup G₀)).pLowerCentralSeries p 1 := fun x hx ↦ by
    have hmap_eq : ((⊤ : Subgroup (P : Subgroup G)).pLowerCentralSeries p 1).map
        eP.symm.toMonoidHom = (⊤ : Subgroup (P₀ : Subgroup G₀)).pLowerCentralSeries p 1 := by
      rw [Subgroup.pLowerCentralSeries_map, Subgroup.map_top_of_surjective _ eP.symm.surjective]
    exact hmap_eq ▸ ⟨eP x, hN_l1 hx, eP.symm_apply_apply x⟩
  exact (MulEquiv.isPNilpotent_congr e).mp (isPNilpotent_of_sup_eq_top_type0 hp P₀ hNP₀ hN₀)

/-- **Tate's $p$-nilpotency theorem**: for any prime $p$, finite group $G$, Sylow $p$-subgroup
$P \in \mathrm{Syl}_p(G)$, and normal subgroup $N \trianglelefteq G$ satisfying
`N.subgroupOf (P : Subgroup G) ≤ frattini (P : Subgroup G)`, $N$ is $p$-nilpotent. -/
theorem isPNilpotent_of_normal_subgroupOf_le_frattini {p : ℕ} (hp : p.Prime)
    {G : Type u} [Group G] [Finite G] (P : Sylow p G) {N : Subgroup G} [N.Normal]
    (hN : N.subgroupOf (P : Subgroup G) ≤ frattini (P : Subgroup G)) : Group.IsPNilpotent p N := by
  have hsup := isPNilpotent_sup_of_normal_subgroupOf_le_frattini hp P hN
  let eN : N ≃* ↥(N.subgroupOf (N ⊔ (P : Subgroup G))) :=
    { toFun := fun x ↦ ⟨⟨x.val, (le_sup_left : N ≤ N ⊔ (P : Subgroup G)) x.property⟩, x.property⟩
      invFun := fun y ↦ ⟨y.val.val, y.property⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
  exact (MulEquiv.isPNilpotent_congr eN).mpr (hsup.subgroup (N.subgroupOf (N ⊔ (P : Subgroup G))))

/-- **Tate's $p$-nilpotency theorem (intersection join form)**: if $N \trianglelefteq G$ satisfies
`N ⊓ (P : Subgroup G) ≤ (frattini (P : Subgroup G)).map (P : Subgroup G).subtype`, then
$N \sqcup P$ is $p$-nilpotent. -/
theorem isPNilpotent_sup_of_normal_inf_le_map_frattini {p : ℕ} (hp : p.Prime)
    {G : Type u} [Group G] [Finite G] (P : Sylow p G) {N : Subgroup G} [N.Normal]
    (hN : N ⊓ (P : Subgroup G) ≤ (frattini (P : Subgroup G)).map (P : Subgroup G).subtype) :
    Group.IsPNilpotent p ↥(N ⊔ (P : Subgroup G)) :=
  isPNilpotent_sup_of_normal_subgroupOf_le_frattini hp P
    (Subgroup.subgroupOf_le_iff_inf_le_map_subtype.mpr hN)

/-- **Tate's $p$-nilpotency theorem (intersection form)**: if $N \trianglelefteq G$ satisfies
`N ⊓ (P : Subgroup G) ≤ (frattini (P : Subgroup G)).map (P : Subgroup G).subtype`, then $N$ is
$p$-nilpotent. -/
theorem isPNilpotent_of_normal_inf_le_map_frattini {p : ℕ} (hp : p.Prime)
    {G : Type u} [Group G] [Finite G] (P : Sylow p G) {N : Subgroup G} [N.Normal]
    (hN : N ⊓ (P : Subgroup G) ≤ (frattini (P : Subgroup G)).map (P : Subgroup G).subtype) :
    Group.IsPNilpotent p N :=
  isPNilpotent_of_normal_subgroupOf_le_frattini hp P
    (Subgroup.subgroupOf_le_iff_inf_le_map_subtype.mpr hN)

/-- **Roquette–Tate quotient $p$-nilpotency criterion**: if $N \trianglelefteq G$ has $p$-group
quotient $G / N$ and `N.subgroupOf (P : Subgroup G) ≤ frattini (P : Subgroup G)`, then $G$ itself
is $p$-nilpotent. -/
theorem isPNilpotent_of_isPGroup_quotient_of_subgroupOf_le_frattini {p : ℕ} (hp : p.Prime)
    {G : Type u} [Group G] [Finite G] (P : Sylow p G) {N : Subgroup G} [N.Normal]
    (hQ : IsPGroup p (G ⧸ N)) (hN : N.subgroupOf (P : Subgroup G) ≤ frattini (P : Subgroup G)) :
    Group.IsPNilpotent p G := by
  have htop : N ⊔ (P : Subgroup G) = ⊤ := sylow_sup_eq_top_of_isPGroup_quotient hp P hQ
  exact (MulEquiv.isPNilpotent_congr ((MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv)).mp
    (isPNilpotent_sup_of_normal_subgroupOf_le_frattini hp P hN)

/-- Intersection-form variant of
`Group.isPNilpotent_of_isPGroup_quotient_of_subgroupOf_le_frattini`. -/
theorem isPNilpotent_of_isPGroup_quotient_of_inf_le_map_frattini {p : ℕ} (hp : p.Prime)
    {G : Type u} [Group G] [Finite G] (P : Sylow p G) {N : Subgroup G} [N.Normal]
    (hQ : IsPGroup p (G ⧸ N))
    (hN : N ⊓ (P : Subgroup G) ≤ (frattini (P : Subgroup G)).map (P : Subgroup G).subtype) :
    Group.IsPNilpotent p G :=
  isPNilpotent_of_isPGroup_quotient_of_subgroupOf_le_frattini hp P hQ
    (Subgroup.subgroupOf_le_iff_inf_le_map_subtype.mpr hN)

end Group

/-! ### 3. `[Nontrivial]` positive witnesses and sharpness counterexamples -/

section Witnesses

/-- In $Q_8$ (`QuaternionGroup 2`), the center equals $\langle a(2) \rangle = \{\pm 1\}$. -/
theorem QuaternionGroup.center_eq_zpowers_a_two :
    Subgroup.center (QuaternionGroup 2) = Subgroup.zpowers (QuaternionGroup.a 2) := by
  refine le_antisymm (fun x hx ↦ ?_) (Subgroup.zpowers_le.mpr ?_)
  · have h1 := Subgroup.mem_center_iff.mp hx (QuaternionGroup.a 1)
    have h2 := Subgroup.mem_center_iff.mp hx (QuaternionGroup.xa 0)
    have hcases : x = 1 ∨ x = QuaternionGroup.a 2 := by
      rcases x with i | i <;> fin_cases i <;> revert h1 h2 <;> decide
    exact hcases.elim (fun h ↦ h ▸ one_mem _) (fun h ↦ h ▸ Subgroup.mem_zpowers _)
  · rw [Subgroup.mem_center_iff]; intro y; rcases y with i | i <;> fin_cases i <;> decide

/-- **Positive `[Nontrivial]` witness on $Q_8$ (`QuaternionGroup 2`) at $p = 2$**: for
$N = Z(Q_8)$, $N$ is nontrivial, satisfies $N \cap P \le \Phi(P)$ with $N \cap P \neq \bot$ for
every $P \in \mathrm{Syl}_2(Q_8)$, and $N$ is $2$-nilpotent via Tate's theorem. -/
theorem Group.isPNilpotent_two_center_quaternionGroup_two :
    Nontrivial (QuaternionGroup 2) ∧ Nontrivial ↥(Subgroup.center (QuaternionGroup 2)) ∧
      (∀ P : Sylow 2 (QuaternionGroup 2),
        (Subgroup.center (QuaternionGroup 2)).subgroupOf (P : Subgroup (QuaternionGroup 2)) ≤
          frattini (P : Subgroup (QuaternionGroup 2)) ∧
        (Subgroup.center (QuaternionGroup 2)).subgroupOf (P : Subgroup (QuaternionGroup 2)) ≠ ⊥) ∧
      Group.IsPNilpotent 2 ↥(Subgroup.center (QuaternionGroup 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcardQ8 : Nat.card (QuaternionGroup 2) = 2 ^ 3 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]; rfl
  have ha2_mem : QuaternionGroup.a 2 ∈ Subgroup.center (QuaternionGroup 2) := by
    rw [QuaternionGroup.center_eq_zpowers_a_two]; exact Subgroup.mem_zpowers _
  have hntZ : Nontrivial ↥(Subgroup.center (QuaternionGroup 2)) :=
    ⟨⟨1, ⟨QuaternionGroup.a 2, ha2_mem⟩, fun h ↦ by
      have hval : (1 : QuaternionGroup 2) = QuaternionGroup.a 2 := congrArg Subtype.val h
      exact absurd hval (by decide)⟩⟩
  have hallP : ∀ P : Sylow 2 (QuaternionGroup 2),
      (Subgroup.center (QuaternionGroup 2)).subgroupOf (P : Subgroup (QuaternionGroup 2)) ≤
        frattini (P : Subgroup (QuaternionGroup 2)) ∧
      (Subgroup.center (QuaternionGroup 2)).subgroupOf (P : Subgroup (QuaternionGroup 2)) ≠
        ⊥ := fun P ↦ by
    have hP_card : Nat.card P = Nat.card (QuaternionGroup 2) := by
      rw [P.card_eq_multiplicity, hcardQ8, Nat.factorization_pow, smul_apply,
        Nat.Prime.factorization_self Nat.prime_two]; rfl
    have hP_top : (P : Subgroup (QuaternionGroup 2)) = ⊤ := Subgroup.eq_top_of_card_eq _ hP_card
    let u : (P : Subgroup (QuaternionGroup 2)) := ⟨QuaternionGroup.a 1, hP_top ▸ Subgroup.mem_top _⟩
    have hu_sq : u ^ (2 ^ 1) ∈ frattini (P : Subgroup (QuaternionGroup 2)) :=
      P.isPGroup.top_agemo_one_le_frattini (Subgroup.pow_mem_agemo (Subgroup.mem_top u))
    refine ⟨fun x hx ↦ ?_, fun hbot ↦ ?_⟩
    · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp
        (QuaternionGroup.center_eq_zpowers_a_two ▸ hx : (x : QuaternionGroup 2) ∈ _)
      have hsq : (QuaternionGroup.a 2 : QuaternionGroup 2) ^ (2 : ℤ) = 1 := by decide
      rcases Int.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · have h1 : (x : QuaternionGroup 2) = 1 := by rw [← hk, ← two_mul, zpow_mul, hsq, one_zpow]
        exact (Subtype.ext h1 : x = 1) ▸ one_mem _
      · have ha2 : (x : QuaternionGroup 2) = QuaternionGroup.a 2 := by
          rw [← hk, zpow_add, zpow_mul, zpow_one, hsq, one_zpow, one_mul]
        have hux : x = u ^ (2 ^ 1) := Subtype.ext (ha2.trans
          (show QuaternionGroup.a 2 = (QuaternionGroup.a 1 : QuaternionGroup 2) ^ (2 ^ 1) by
            decide))
        exact hux ▸ hu_sq
    · have ha2P : (⟨QuaternionGroup.a 2, hP_top ▸ Subgroup.mem_top _⟩ :
          (P : Subgroup (QuaternionGroup 2))) ∈
          (Subgroup.center (QuaternionGroup 2)).subgroupOf (P : Subgroup (QuaternionGroup 2)) :=
        ha2_mem
      rw [hbot, Subgroup.mem_bot] at ha2P
      have hval : (QuaternionGroup.a 2 : QuaternionGroup 2) = 1 := congrArg Subtype.val ha2P
      exact absurd hval (by decide)
  obtain ⟨P₀⟩ : Nonempty (Sylow 2 (QuaternionGroup 2)) := inferInstance
  exact ⟨inferInstance, hntZ, hallP,
    Group.isPNilpotent_of_normal_subgroupOf_le_frattini Nat.prime_two P₀ (hallP P₀).1⟩

/-- **Non-nilpotent mixed-order `[Nontrivial]` witness on $\mathrm{Dic}_3$ (`QuaternionGroup 3`,
order $12$) at $p = 2$**: `QuaternionGroup 3` is neither a $2$-group nor nilpotent, yet its normal
rotation subgroup $N = \langle a(1) \rangle$ of order $6$ satisfies $N \cap P \le \Phi(P)$ with
$N \cap P \neq \bot$ for $P \in \mathrm{Syl}_2(\mathrm{Dic}_3)$, so both $N$ and $\mathrm{Dic}_3$
are $2$-nilpotent by Tate's theorem. -/
theorem Group.isPNilpotent_two_quaternionGroup_three :
    Nontrivial (QuaternionGroup 3) ∧ ¬ IsPGroup 2 (QuaternionGroup 3) ∧
      ¬ Group.IsNilpotent (QuaternionGroup 3) ∧
      (∃ P : Sylow 2 (QuaternionGroup 3),
        (TauCeti.quaternionRotations 3).subgroupOf (P : Subgroup (QuaternionGroup 3)) ≤
          frattini (P : Subgroup (QuaternionGroup 3)) ∧
        (TauCeti.quaternionRotations 3).subgroupOf (P : Subgroup (QuaternionGroup 3)) ≠ ⊥) ∧
      Group.IsPNilpotent 2 ↥(TauCeti.quaternionRotations 3) ∧
      Group.IsPNilpotent 2 (QuaternionGroup 3) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard : Nat.card (QuaternionGroup 3) = 12 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have hnot_p : ¬ IsPGroup 2 (QuaternionGroup 3) := fun hp2 ↦ by
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hp2; rw [hcard] at hk
    exact absurd (Nat.prime_three.dvd_of_dvd_pow (hk ▸ (by decide : 3 ∣ 12))) (by decide)
  let Qsub : Subgroup (QuaternionGroup 3) := Subgroup.zpowers (QuaternionGroup.xa 0)
  have hmem_Qsub : ∀ y ∈ Qsub, y = 1 ∨ y = QuaternionGroup.xa 0 ∨
      y = QuaternionGroup.a 3 ∨ y = QuaternionGroup.xa 3 := by
    intro y hy; obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy; clear hy
    induction m using Int.induction_on with
    | zero => exact Or.inl rfl
    | succ i ih => rw [zpow_add_one]; rcases ih with h | h | h | h <;> rw [h] <;> decide
    | pred i ih => rw [zpow_sub_one]; rcases ih with h | h | h | h <;> rw [h] <;> decide
  have hcardQ : Nat.card Qsub = 4 := (Nat.card_zpowers _).trans (QuaternionGroup.orderOf_xa 0)
  have hQ_idx : Qsub.index = 3 := by have hm := Qsub.card_mul_index; rw [hcardQ, hcard] at hm; omega
  let Q₀ : Sylow 2 (QuaternionGroup 3) :=
    (IsPGroup.of_card (n := 2) hcardQ).toSylow (by rw [hQ_idx]; decide)
  have hnot_nil : ¬ Group.IsNilpotent (QuaternionGroup 3) := fun hnil ↦ by
    have hnorm : (Q₀ : Subgroup (QuaternionGroup 3)).Normal :=
      ((Group.isPClosed_iff_forall_sylow_normal Nat.prime_two).mp
        (Group.isNilpotent_iff_forall_isPClosed.mp hnil 2 Nat.prime_two)) Q₀
    have hconj := hmem_Qsub _
      (hnorm.conj_mem _ (Subgroup.mem_zpowers (QuaternionGroup.xa 0)) (QuaternionGroup.a 1))
    revert hconj; decide
  have hQ₀_prop : (TauCeti.quaternionRotations 3).subgroupOf (Q₀ : Subgroup (QuaternionGroup 3)) ≤
      frattini (Q₀ : Subgroup (QuaternionGroup 3)) ∧
      (TauCeti.quaternionRotations 3).subgroupOf (Q₀ : Subgroup (QuaternionGroup 3)) ≠ ⊥ := by
    let gen : (Q₀ : Subgroup (QuaternionGroup 3)) := ⟨QuaternionGroup.xa 0, Subgroup.mem_zpowers _⟩
    have hgen_sq : gen ^ (2 ^ 1) ∈ frattini (Q₀ : Subgroup (QuaternionGroup 3)) :=
      Q₀.isPGroup.top_agemo_one_le_frattini (Subgroup.pow_mem_agemo (Subgroup.mem_top gen))
    refine ⟨fun x hx ↦ ?_, fun hbot ↦ ?_⟩
    · have hxR : (x : QuaternionGroup 3) ∈ TauCeti.quaternionRotations 3 := hx
      rcases hmem_Qsub (x : QuaternionGroup 3) x.property with h1 | hxa0 | ha3 | hxa3
      · exact (Subtype.ext h1 : x = 1) ▸ one_mem _
      · exact absurd (hxa0 ▸ hxR) (TauCeti.xa_notMem_quaternionRotations 0)
      · have hgx : x = gen ^ (2 ^ 1) := Subtype.ext (ha3.trans
          (show QuaternionGroup.a 3 = (QuaternionGroup.xa 0 : QuaternionGroup 3) ^ (2 ^ 1) by
            decide))
        exact hgx ▸ hgen_sq
      · exact absurd (hxa3 ▸ hxR) (TauCeti.xa_notMem_quaternionRotations 3)
    · have ha3_Q : QuaternionGroup.a 3 ∈ (Q₀ : Subgroup (QuaternionGroup 3)) := ⟨2, by decide⟩
      have ha3_mem : (⟨QuaternionGroup.a 3, ha3_Q⟩ : (Q₀ : Subgroup (QuaternionGroup 3))) ∈
          (TauCeti.quaternionRotations 3).subgroupOf (Q₀ : Subgroup (QuaternionGroup 3)) :=
        TauCeti.a_mem_quaternionRotations 3
      rw [hbot, Subgroup.mem_bot] at ha3_mem
      have hval : (QuaternionGroup.a 3 : QuaternionGroup 3) = 1 := congrArg Subtype.val ha3_mem
      exact absurd hval (by decide)
  have hQ_rot : IsPGroup 2 (QuaternionGroup 3 ⧸ TauCeti.quaternionRotations 3) :=
    IsPGroup.of_card (n := 1) ((TauCeti.quaternionRotations 3).index_eq_card.symm.trans
      (TauCeti.index_quaternionRotations 3))
  exact ⟨inferInstance, hnot_p, hnot_nil, ⟨Q₀, hQ₀_prop⟩,
    Group.isPNilpotent_of_normal_subgroupOf_le_frattini Nat.prime_two Q₀ hQ₀_prop.1,
    Group.isPNilpotent_of_isPGroup_quotient_of_subgroupOf_le_frattini Nat.prime_two Q₀ hQ_rot
      hQ₀_prop.1⟩

private lemma isMulCommutative_of_forall_sq_eq_one {H : Type*} [Group H]
    (hpow2 : ∀ x : H, x ^ 2 = 1) : IsMulCommutative H :=
  have hinv : ∀ x : H, x⁻¹ = x := fun x ↦
    inv_eq_of_mul_eq_one_right (by simpa [sq] using hpow2 x)
  ⟨⟨fun a b ↦ by rw [← hinv (a * b), mul_inv_rev, hinv b, hinv a]⟩⟩

/-- In $A_4$ (`alternatingGroup (Fin 4)`), no Sylow $2$-subgroup $P$ satisfies
`(⊤ : Subgroup _).subgroupOf P ≤ frattini P`. -/
theorem alternatingGroup.not_top_subgroupOf_sylow_le_frattini_fin_four
    (P : Sylow 2 (alternatingGroup (Fin 4))) :
    ¬ (⊤ : Subgroup (alternatingGroup (Fin 4))).subgroupOf
        (P : Subgroup (alternatingGroup (Fin 4))) ≤
      frattini (P : Subgroup (alternatingGroup (Fin 4))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard4 : Nat.card (Fin 4) = 4 := Nat.card_fin 4
  have hexp : Monoid.exponent (P : Subgroup (alternatingGroup (Fin 4))) = 2 := by
    rw [alternatingGroup.two_sylow_eq_kleinFour_of_card_eq_four hcard4 P]
    exact alternatingGroup.exponent_kleinFour_of_card_eq_four hcard4
  have hpow2 := Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hexp.dvd
  have : IsMulCommutative (P : Subgroup (alternatingGroup (Fin 4))) :=
    isMulCommutative_of_forall_sq_eq_one hpow2
  have hfrat_bot : frattini (P : Subgroup (alternatingGroup (Fin 4))) = ⊥ :=
    P.isPGroup.frattini_eq_bot_iff.mpr ⟨‹_›, hpow2⟩
  rw [Subgroup.top_subgroupOf, hfrat_bot, top_le_iff]; intro htop_bot
  have hcardP := alternatingGroup.card_two_sylow_of_card_eq_four hcard4 P
  have : Subsingleton (P : Subgroup (alternatingGroup (Fin 4))) :=
    Subgroup.subsingleton_iff.mp (subsingleton_of_bot_eq_top htop_bot)
  have : Unique (P : Subgroup (alternatingGroup (Fin 4))) := uniqueOfSubsingleton 1
  rw [Nat.card_unique] at hcardP; omega

/-- The alternating group $A_4$ (`alternatingGroup (Fin 4)`) is not $2$-nilpotent. -/
theorem Group.not_isPNilpotent_two_alternatingGroup_fin_four :
    ¬ Group.IsPNilpotent 2 (alternatingGroup (Fin 4)) := by
  intro h2
  have hcard4 : Nat.card (Fin 4) = 4 := Nat.card_fin 4
  have hcommP : ∀ P : Sylow 2 (alternatingGroup (Fin 4)), IsMulCommutative P := fun P ↦ by
    have hexp : Monoid.exponent (P : Subgroup (alternatingGroup (Fin 4))) = 2 := by
      rw [alternatingGroup.two_sylow_eq_kleinFour_of_card_eq_four hcard4 P]
      exact alternatingGroup.exponent_kleinFour_of_card_eq_four hcard4
    exact isMulCommutative_of_forall_sq_eq_one
      (Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hexp.dvd)
  have hle :=
    (Group.isPNilpotent_and_forall_sylow_isMulCommutative_iff_commutator_le_piCore
      Nat.prime_two).mp ⟨h2, hcommP⟩
  rw [← alternatingGroup.kleinFour_eq_commutator hcard4] at hle
  have hV_pi := (Subgroup.isPiGroup_piCore ({2}ᶜ : Set ℕ) (alternatingGroup (Fin 4))).to_le hle
  have hcardV := alternatingGroup.kleinFour_card_of_card_eq_four hcard4
  exact (isPiGroup_iff_prime_dvd_card.mp hV_pi) 2 Nat.prime_two (by rw [hcardV]; decide) rfl

/-- **Sharpness `[Nontrivial]` counterexample on $A_4$ (`alternatingGroup (Fin 4)`) at $p = 2$**:
$A_4$ is nontrivial (with normal abelian Sylow $2$-subgroup $V_4$), fails the Frattini intersection
hypothesis `(⊤ : Subgroup _).subgroupOf P ≤ frattini P` at $N = \top$, and is not $2$-nilpotent. -/
theorem Group.not_le_frattini_and_not_isPNilpotent_two_alternatingGroup_fin_four :
    Nontrivial (alternatingGroup (Fin 4)) ∧
      (∀ P : Sylow 2 (alternatingGroup (Fin 4)),
        ¬ (⊤ : Subgroup (alternatingGroup (Fin 4))).subgroupOf
            (P : Subgroup (alternatingGroup (Fin 4))) ≤
          frattini (P : Subgroup (alternatingGroup (Fin 4)))) ∧
      ¬ Group.IsPNilpotent 2 (alternatingGroup (Fin 4)) := by
  have hcardA4 : Nat.card (alternatingGroup (Fin 4)) = 12 :=
    alternatingGroup.card_of_card_eq_four (Nat.card_fin 4)
  exact ⟨Finite.one_lt_card_iff_nontrivial.mp (by omega),
    alternatingGroup.not_top_subgroupOf_sylow_le_frattini_fin_four,
    Group.not_isPNilpotent_two_alternatingGroup_fin_four⟩

end Witnesses
