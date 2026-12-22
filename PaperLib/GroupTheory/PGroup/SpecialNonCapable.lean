module

public import PaperLib.GroupTheory.PGroup.Extraspecial
public import PaperLib.GroupTheory.QuotientGroup.CentralQuotient

import PaperLib.GroupTheory.PGroup.Frattini
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Defs
import TauCeti.Algebra.Module.ZMod.Dual
import TauCeti.GroupTheory.Commutator.Basic
import TauCeti.GroupTheory.Commutator.Map
import TauCeti.GroupTheory.Commutator.Product
import TauCeti.GroupTheory.Commutator.Subgroup
import TauCeti.GroupTheory.PGroup.Basic
import TauCeti.GroupTheory.PGroup.ConjugateElements
import TauCeti.GroupTheory.PGroup.Coset
import TauCeti.GroupTheory.PGroup.Extraspecial
import TauCeti.GroupTheory.PGroup.FixedPointSum
import TauCeti.GroupTheory.PGroup.Quotient
import TauCeti.GroupTheory.PGroup.StableChiefSeries

/-!
# Special $p$-Groups and Mazur's Non-Capability Theorem

This module develops the structural theory of non-abelian special $p$-groups and proves Mazur's
non-capability theorem for large rank-three special $p$-groups: if $G$ is a finite non-abelian
special $p$-group ($p$ prime) with $|Z(G)| = p^3$ and $|G| \ge p^{13}$, then $G$ is not capable.

## Main declarations

* `IsSpecialPGroup.isNilpotent`, `IsSpecialPGroup.isMulCommutative_quotient_center`,
  `IsSpecialPGroup.frattini_eq_commutator_of_not_isMulCommutative`,
  `IsSpecialPGroup.commutator_eq_center_of_not_isMulCommutative`,
  `IsSpecialPGroup.nilpotencyClass_eq_two`, `IsSpecialPGroup.quotient_center_pow_prime_eq_one`,
  `IsSpecialPGroup.center_pow_prime_eq_one`, `IsSpecialPGroup.exponent_quotient_center`,
  `IsSpecialPGroup.natCard_quotient_center_eq_pow_rank`,
  `IsSpecialPGroup.natCard_center_eq_pow_rank`, `IsSpecialPGroup.natCard_eq_pow_rank_add`,
  `IsSpecialPGroup.prod`: structural laws.
* `IsSpecialPGroup.not_isCapable_of_natCard_center_eq_cube`: Mazur's non-capability theorem for
  finite non-abelian special $p$-groups with $|Z(G)| = p^3$ and $|G| \ge p^{13}$.
* `isSpecialPGroup_two_dihedralGroup_four`, `isCapable_dihedralGroup_four`,
  `natCard_center_dihedralGroup_four`, `isSpecialPGroup_heisenbergGroup_zmod_three`,
  `natCard_heisenbergGroup_zmod_three`, `not_isSpecialPGroup_two_dihedralGroup_eight`,
  `exists_isSpecialPGroup_not_isCapable_rank_three`: positive, negative, and non-vacuity witnesses.

## References

* Pradeep Kumar Rai, *Bounds On the order of the Schur multiplier of $p$-groups*,
  arXiv:2301.09101 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped commutatorElement

namespace IsSpecialPGroup

section StructuralLaws

variable {p : ℕ} {G : Type*} [Group G]

private lemma isPGroup (hG : IsSpecialPGroup p G) : IsPGroup p G := (isSpecialPGroup_iff.mp hG).1

private theorem commutator_le_center (hG : IsSpecialPGroup p G) :
    commutator G ≤ Subgroup.center G := by
  rcases (isSpecialPGroup_iff.mp hG).2 with ⟨_, _⟩ | ⟨_, hZ⟩
  · exact (le_bot_iff.mp (Group.Abelianization.commutator_le_ker (MonoidHom.id G))).trans_le bot_le
  · exact hZ.le

/-- Every special $p$-group is nilpotent. -/
theorem isNilpotent (hG : IsSpecialPGroup p G) : Group.IsNilpotent G :=
  Group.isNilpotent_of_commutator_le_center hG.commutator_le_center

/-- In any special $p$-group $G$, the central quotient $G / Z(G)$ is commutative. -/
theorem isMulCommutative_quotient_center (hG : IsSpecialPGroup p G) :
    IsMulCommutative (G ⧸ Subgroup.center G) :=
  (Subgroup.Normal.quotient_commutative_iff_commutator_le (N := Subgroup.center G)).mpr
    hG.commutator_le_center

/-- In a noncommutative special $p$-group $G$, $\Phi(G) = [G, G]$. -/
theorem frattini_eq_commutator_of_not_isMulCommutative (hG : IsSpecialPGroup p G)
    (hnc : ¬ IsMulCommutative G) : frattini G = commutator G :=
  ((isSpecialPGroup_iff.mp hG).2.resolve_left fun h ↦ hnc h.1).1

/-- In a noncommutative special $p$-group $G$, $[G, G] = Z(G)$. -/
theorem commutator_eq_center_of_not_isMulCommutative (hG : IsSpecialPGroup p G)
    (hnc : ¬ IsMulCommutative G) : commutator G = Subgroup.center G :=
  ((isSpecialPGroup_iff.mp hG).2.resolve_left fun h ↦ hnc h.1).2

/-- Every noncommutative special $p$-group has exact nilpotency class $2$. -/
theorem nilpotencyClass_eq_two (hG : IsSpecialPGroup p G) (hnc : ¬ IsMulCommutative G) :
    Group.nilpotencyClass G = 2 := by
  have : Group.IsNilpotent G := hG.isNilpotent
  have := Group.nilpotencyClass_le_two_of_commutator_le_center hG.commutator_le_center
  have := mt Group.IsNilpotent.nilpotencyClass_le_one_iff.mp hnc; omega

variable [Fact p.Prime]

/-- Every element of $G / Z(G)$ in a special $p$-group ($p$ prime) satisfies $q^p = 1$. -/
theorem quotient_center_pow_prime_eq_one (hG : IsSpecialPGroup p G)
    (q : G ⧸ Subgroup.center G) : q ^ p = 1 := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  rcases (isSpecialPGroup_iff.mp hG).2 with ⟨_, hpow⟩ | ⟨hΦ, hZ⟩
  · rw [hpow x]; exact one_mem _
  · exact hG.isPGroup.pow_prime_mem_center hΦ hZ x

/-- Every central element $z \in Z(G)$ in a special $p$-group ($p$ prime) satisfies $z^p = 1$. -/
theorem center_pow_prime_eq_one (hG : IsSpecialPGroup p G) {z : G}
    (hz : z ∈ Subgroup.center G) : z ^ p = 1 := by
  rcases (isSpecialPGroup_iff.mp hG).2 with ⟨_, hpow⟩ | ⟨hΦ, hZ⟩
  · exact hpow z
  · exact hG.isPGroup.pow_prime_eq_one_of_mem_center hΦ hZ hz

/-- In a noncommutative special $p$-group ($p$ prime), $G / Z(G)$ has exponent $p$. -/
theorem exponent_quotient_center (hG : IsSpecialPGroup p G) (hnc : ¬ IsMulCommutative G) :
    Monoid.exponent (G ⧸ Subgroup.center G) = p := by
  have hdvd := Monoid.exponent_dvd_of_forall_pow_eq_one hG.quotient_center_pow_prime_eq_one
  refine ((Fact.out : p.Prime).eq_one_or_self_of_dvd _ hdvd).resolve_left fun h1 ↦
    hnc ⟨⟨fun a b ↦ ?_⟩⟩
  have ha1 : (a : G ⧸ Subgroup.center G) = 1 := by
    rw [← pow_one (a : G ⧸ Subgroup.center G), ← h1, Monoid.pow_exponent_eq_one]
  exact (Subgroup.mem_center_iff.mp ((QuotientGroup.eq_one_iff a).mp ha1) b).symm

variable [Finite G]

/-- For a finite noncommutative special $p$-group ($p$ prime), $|G / Z(G)| = p^{\mathrm{rank}(G)}$.
-/
theorem natCard_quotient_center_eq_pow_rank (hG : IsSpecialPGroup p G)
    (hnc : ¬ IsMulCommutative G) : Nat.card (G ⧸ Subgroup.center G) = p ^ Group.rank G :=
  (Nat.card_congr (QuotientGroup.quotientMulEquivOfEq
    ((hG.frattini_eq_commutator_of_not_isMulCommutative hnc).trans
      (hG.commutator_eq_center_of_not_isMulCommutative hnc))).symm.toEquiv).trans
    hG.isPGroup.natCard_quotient_frattini_eq_pow_rank

/-- For a finite special $p$-group ($p$ prime), $|Z(G)| = p^{\mathrm{rank}(Z(G))}$. -/
theorem natCard_center_eq_pow_rank (hG : IsSpecialPGroup p G) :
    Nat.card ↥(Subgroup.center G) = p ^ Group.rank ↥(Subgroup.center G) := by
  have hZP : IsPGroup p ↥(Subgroup.center G) := hG.isPGroup.to_subgroup _
  have hfrat : frattini ↥(Subgroup.center G) = ⊥ := hZP.frattini_eq_bot_iff.mpr
    ⟨inferInstance, fun z ↦ Subtype.ext (hG.center_pow_prime_eq_one z.property)⟩
  exact (Nat.card_congr ((QuotientGroup.quotientMulEquivOfEq hfrat).trans
    QuotientGroup.quotientBot).symm.toEquiv).trans hZP.natCard_quotient_frattini_eq_pow_rank

/-- For a finite noncommutative special $p$-group ($p$ prime),
$|G| = p^{\mathrm{rank}(G) + \mathrm{rank}(Z(G))}$. -/
theorem natCard_eq_pow_rank_add (hG : IsSpecialPGroup p G) (hnc : ¬ IsMulCommutative G) :
    Nat.card G = p ^ (Group.rank G + Group.rank ↥(Subgroup.center G)) := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center G),
    hG.natCard_quotient_center_eq_pow_rank hnc, hG.natCard_center_eq_pow_rank, ← pow_add]

/-- The direct product of two finite noncommutative special $p$-groups ($p$ prime) is a special
$p$-group. -/
theorem prod {G₁ G₂ : Type*} [Group G₁] [Group G₂] [Finite G₁] [Finite G₂]
    (hG₁ : IsSpecialPGroup p G₁) (hnc₁ : ¬ IsMulCommutative G₁)
    (hG₂ : IsSpecialPGroup p G₂) (hnc₂ : ¬ IsMulCommutative G₂) :
    IsSpecialPGroup p (G₁ × G₂) := by
  have hP : IsPGroup p (G₁ × G₂) := IsPGroup.prod hG₁.isPGroup hG₂.isPGroup
  have hcomm_prod : commutator (G₁ × G₂) = (commutator G₁).prod (commutator G₂) := by
    refine le_antisymm ?_ ?_
    · rw [_root_.commutator_def, Subgroup.commutator_le]; rintro ⟨a₁, a₂⟩ _ ⟨b₁, b₂⟩ _
      exact ⟨_root_.commutator_def G₁ ▸ Subgroup.commutator_mem_commutator (by simp) (by simp),
        _root_.commutator_def G₂ ▸ Subgroup.commutator_mem_commutator (by simp) (by simp)⟩
    · have hl : (commutator G₁).map (MonoidHom.inl G₁ G₂) ≤ commutator (G₁ × G₂) := by
        rw [_root_.commutator_def, _root_.commutator_def (G₁ × G₂), Subgroup.map_commutator]
        exact Subgroup.commutator_mono le_top le_top
      have hr : (commutator G₂).map (MonoidHom.inr G₁ G₂) ≤ commutator (G₁ × G₂) := by
        rw [_root_.commutator_def, _root_.commutator_def (G₁ × G₂), Subgroup.map_commutator]
        exact Subgroup.commutator_mono le_top le_top
      rintro ⟨c₁, c₂⟩ ⟨hc₁, hc₂⟩
      rw [show (c₁, c₂) = (c₁, (1 : G₂)) * ((1 : G₁), c₂) by simp]
      exact mul_mem (hl ⟨c₁, hc₁, rfl⟩) (hr ⟨c₂, hc₂, rfl⟩)
  have hZ₁ := hG₁.commutator_eq_center_of_not_isMulCommutative hnc₁
  have hZ₂ := hG₂.commutator_eq_center_of_not_isMulCommutative hnc₂
  have hcomm_Z : commutator (G₁ × G₂) = Subgroup.center (G₁ × G₂) := by
    rw [hcomm_prod, hZ₁, hZ₂, Subgroup.center_prod]
  refine isSpecialPGroup_iff.mpr ⟨hP, Or.inr ⟨?_, hcomm_Z⟩⟩
  rw [hP.frattini_eq_top_agemo_sup_commutator, hcomm_Z]
  refine sup_eq_right.mpr (Subgroup.agemo_le_iff.mpr fun ⟨x₁, x₂⟩ _ ↦ ?_)
  rw [pow_one, Subgroup.center_prod]
  exact ⟨hG₁.isPGroup.pow_prime_mem_center
    (hG₁.frattini_eq_commutator_of_not_isMulCommutative hnc₁) hZ₁ x₁,
    hG₂.isPGroup.pow_prime_mem_center
      (hG₂.frattini_eq_commutator_of_not_isMulCommutative hnc₂) hZ₂ x₂⟩

end StructuralLaws

end IsSpecialPGroup

section JacobiObstruction

private lemma finrank_le_finrank_ker_add {F A E : Type*} [DivisionRing F] [AddCommGroup A]
    [Module F A] [Module.Finite F A] [AddCommGroup E] [Module F E] [Module.Finite F E]
    (f : A →ₗ[F] E) :
    Module.finrank F A ≤ Module.finrank F (LinearMap.ker f) + Module.finrank F E := by
  have := LinearMap.finrank_range_add_finrank_ker f
  have : Module.finrank F (LinearMap.range f) ≤ Module.finrank F E := Submodule.finrank_le _; omega

private lemma exists_ne_zero_ker_of_finrank_lt {F A E : Type*} [DivisionRing F] [AddCommGroup A]
    [Module F A] [Module.Finite F A] [AddCommGroup E] [Module F E] [Module.Finite F E]
    (f : A →ₗ[F] E) (hlt : Module.finrank F E < Module.finrank F A) :
    ∃ a : A, a ≠ 0 ∧ f a = 0 := by
  have _ : Nontrivial (LinearMap.ker f) :=
    (Module.finrank_pos_iff (R := F)).mp (by have := finrank_le_finrank_ker_add f; omega)
  obtain ⟨⟨a, ha⟩, hne⟩ := exists_ne (0 : LinearMap.ker f)
  exact ⟨a, fun h ↦ hne (Subtype.ext h), LinearMap.mem_ker.mp ha⟩

private lemma exists_dual_apply_eq_one {F E : Type*} [Field F] [AddCommGroup E] [Module F E]
    {f : Module.Dual F E} (hf : f ≠ 0) : ∃ x : E, f x = 1 := by
  obtain ⟨x₀, hx₀⟩ := DFunLike.ne_iff.mp hf
  exact ⟨(f x₀)⁻¹ • x₀, by simp [smul_eq_mul, inv_mul_cancel₀ hx₀]⟩

private lemma finrank_comap_subtype_le {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Module.Finite F V] (A B : Submodule F V) :
    Module.finrank F (B.comap A.subtype) ≤ Module.finrank F B :=
  LinearMap.finrank_le_finrank_of_injective
    (f := (A.subtype.domRestrict (B.comap A.subtype)).codRestrict B fun x ↦ x.property)
    fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : B ↦ (z : V)) h))

private lemma finrank_inf_ker_ge {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Module.Finite F V] (K₀ : Submodule F V) (g : Module.Dual F V) :
    Module.finrank F K₀ ≤ Module.finrank F ↥(K₀ ⊓ LinearMap.ker g) + 1 := by
  have h1 := finrank_le_finrank_ker_add (g.comp K₀.subtype)
  have hker : LinearMap.ker (g.comp K₀.subtype) = (K₀ ⊓ LinearMap.ker g).comap K₀.subtype := by
    ext x; simp
  rw [Module.finrank_self, hker] at h1
  exact h1.trans (Nat.add_le_add_right (finrank_comap_subtype_le K₀ _) 1)

private lemma jacobi_skew_sym {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] {β : V →ₗ[F] V →ₗ[F] W}
    (hAlt : ∀ v : V, β v v = 0) (u v : V) : β v u = - β u v := by
  have h := hAlt (u + v); simp only [map_add, LinearMap.add_apply, hAlt, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

private def kerSymSubmodule {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (β : V →ₗ[F] V →ₗ[F] W)
    (K : Submodule F V) (T : W →ₗ[F] Module.Dual F V) : Submodule F V where
  carrier := {a ∈ K | ∀ b c : V, T (β a b) c = 0}
  zero_mem' := ⟨K.zero_mem, fun _ _ ↦ by simp⟩
  add_mem' := fun {a₁ a₂} ha₁ ha₂ ↦
    ⟨K.add_mem ha₁.1 ha₂.1, fun b c ↦ by simp [ha₁.2 b c, ha₂.2 b c]⟩
  smul_mem' := fun r {a} ha ↦ ⟨K.smul_mem r ha.1, fun b c ↦ by simp [ha.2 b c]⟩

private lemma sym_card_le {r m : ℕ} (hm : m ≤ 3) (hr : r ≤ m) :
    Fintype.card {p : Fin r × Fin r // p.1 ≤ p.2} ≤ m * (m + 1) / 2 := by
  interval_cases m <;> interval_cases r <;> decide

private lemma exists_ker_sym_finrank_ge {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Module.Finite F V] [AddCommGroup W] [Module F W] (β : V →ₗ[F] V →ₗ[F] W)
    (hAlt : ∀ v : V, β v v = 0) (K : Submodule F V) (T : W →ₗ[F] Module.Dual F V)
    (hJac : ∀ a b c : V, T (β a b) c + T (β b c) a + T (β c a) b = 0)
    (hK : ∀ a ∈ K, ∀ w : W, T w a = 0) :
    Module.finrank F K ≤ Module.finrank F (kerSymSubmodule β K T) +
      Fintype.card {p : Fin (Module.finrank F (V ⧸ K)) × Fin (Module.finrank F (V ⧸ K)) //
        p.1 ≤ p.2} := by
  classical
  have hvan : ∀ a ∈ K, ∀ b ∈ K, ∀ c : V, T (β a b) c = 0 := fun a ha b hb c ↦ by
    have h1 := hJac a b c; rwa [hK a ha, hK b hb, add_zero, add_zero] at h1
  have hsym : ∀ a ∈ K, ∀ b c : V, T (β a b) c = T (β a c) b := fun a ha b c ↦ by
    have h1 := hJac a b c
    rw [hK a ha, add_zero, jacobi_skew_sym hAlt a c, map_neg, LinearMap.neg_apply] at h1
    exact add_neg_eq_zero.mp h1
  set r := Module.finrank F (V ⧸ K)
  let bQ := Module.finBasis F (V ⧸ K)
  let u : Fin r → V := fun i ↦ Classical.choose (Submodule.Quotient.mk_surjective K (bQ i))
  have hu (i : Fin r) : K.mkQ (u i) = bQ i :=
    Classical.choose_spec (Submodule.Quotient.mk_surjective K (bQ i))
  let ψ : K →ₗ[F] ({p : Fin r × Fin r // p.1 ≤ p.2} → F) :=
    { toFun := fun a p ↦ T (β a.val (u p.val.1)) (u p.val.2)
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp }
  have hker_le : LinearMap.ker ψ ≤ (kerSymSubmodule β K T).comap K.subtype := fun a ha ↦ by
    rw [LinearMap.mem_ker] at ha; refine ⟨a.property, fun b c ↦ ?_⟩
    have hij : ∀ i j : Fin r, T (β a.val (u i)) (u j) = 0 := fun i j ↦ by
      rcases le_total i j with h | h
      · exact congrFun ha ⟨(i, j), h⟩
      · rw [hsym a.val a.property (u i) (u j)]; exact congrFun ha ⟨(j, i), h⟩
    let rb := bQ.repr (K.mkQ b); let rc := bQ.repr (K.mkQ c)
    have hmemK (x : V) : x - ∑ i : Fin r, bQ.repr (K.mkQ x) i • u i ∈ K := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change K.mkQ (x - ∑ i : Fin r, bQ.repr (K.mkQ x) i • u i) = 0
      simp only [map_sub, map_sum, map_smul, hu]
      change K.mkQ x - ∑ i : Fin r, (bQ.repr (K.mkQ x)) i • bQ i = 0
      rw [bQ.sum_repr, sub_self]
    have h1 : T (β a.val b) c = T (β a.val (∑ i : Fin r, rb i • u i)) c := by
      have hsub := hvan a.val a.property _ (hmemK b) c
      rwa [map_sub, map_sub, LinearMap.sub_apply, sub_eq_zero] at hsub
    have h2 : T (β a.val (∑ i : Fin r, rb i • u i)) c =
        T (β a.val (∑ i : Fin r, rb i • u i)) (∑ j : Fin r, rc j • u j) := by
      have hsub : T (β a.val (∑ i : Fin r, rb i • u i)) (c - ∑ j : Fin r, rc j • u j) = 0 := by
        rw [hsym a.val a.property]; exact hvan a.val a.property _ (hmemK c) _
      rwa [map_sub, sub_eq_zero] at hsub
    change T (β a.val b) c = 0; rw [h1, h2, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp only [map_sum, LinearMap.map_smul, LinearMap.coe_sum, Finset.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, hij, mul_zero, Finset.sum_const_zero]
  have hle_fin := (Submodule.finrank_mono hker_le).trans
    (finrank_comap_subtype_le K (kerSymSubmodule β K T))
  have hbound := finrank_le_finrank_ker_add ψ
  rw [Module.finrank_fintype_fun_eq_card] at hbound; omega

private lemma case_rank_three {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Module.Finite F V] [AddCommGroup W] [Module F W] [Module.Finite F W]
    (hd : 10 ≤ Module.finrank F V) (hW : Module.finrank F W = 3)
    (β : V →ₗ[F] V →ₗ[F] W) (hAlt : ∀ v : V, β v v = 0)
    (hSep : ∀ u : V, (∀ v : V, β u v = 0) → u = 0) (T : W →ₗ[F] Module.Dual F V)
    (hJac : ∀ a b c : V, T (β a b) c + T (β b c) a + T (β c a) b = 0)
    (hrk : Module.finrank F (LinearMap.range T) = 3) : False := by
  have hker_T : LinearMap.ker T = ⊥ := by
    have h := LinearMap.finrank_range_add_finrank_ker T; rw [hrk, hW] at h
    exact Submodule.finrank_eq_zero.mp (by omega)
  let K : Submodule F V := LinearMap.ker T.flip
  have hrk_flip : Module.finrank F (V ⧸ K) ≤ 3 := by
    rw [LinearEquiv.finrank_eq T.flip.quotKerEquivRange]
    exact (Submodule.finrank_le _).trans (by rw [Subspace.dual_finrank_eq, hW])
  have hK_fin : 7 ≤ Module.finrank F K := by
    have hq := Submodule.finrank_quotient_add_finrank K; linarith
  have hK' := exists_ker_sym_finrank_ge β hAlt K T hJac fun a ha w ↦
    DFunLike.congr_fun (LinearMap.mem_ker.mp ha) w
  have hcard := sym_card_le (m := 3) (by decide) hrk_flip
  have _ : Nontrivial (kerSymSubmodule β K T) := (Module.finrank_pos_iff (R := F)).mp (by omega)
  obtain ⟨⟨a, ha⟩, ha0⟩ := exists_ne (0 : kerSymSubmodule β K T)
  exact ha0 (Subtype.ext (hSep a fun b ↦
    LinearMap.ker_eq_bot.mp hker_T (show T (β a b) = T 0 by ext c; simp [ha.2 b c])))

private lemma exists_dual_span_le_of_finrank_le_two {F E : Type*} [Field F] [AddCommGroup E]
    [Module F E] (S : Submodule F E) (hS : Module.finrank F S ≤ 2) [Module.Finite F S]
    {g : E} (hg : g ∈ S) (hg0 : g ≠ 0) : ∃ h : E, S ≤ Submodule.span F {g, h} := by
  by_cases h1 : S ≤ Submodule.span F {g}
  · exact ⟨0, h1.trans (Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert g _)))⟩
  · obtain ⟨h, hhS, hhspan⟩ := not_le_iff_exists_mem_notMem.mp h1
    refine ⟨h, ?_⟩
    have hsp_le : Submodule.span F {g, h} ≤ S :=
      Submodule.span_le.mpr (Set.insert_subset hg (Set.singleton_subset_iff.mpr hhS))
    have _ : Module.Finite F (Submodule.span F {g, h}) :=
      Module.Finite.of_injective (Submodule.inclusion hsp_le) (Submodule.inclusion_injective hsp_le)
    have hfin1 : Module.finrank F (Submodule.span F {g}) = 1 := finrank_span_singleton hg0
    have hlt : Submodule.span F {g} < Submodule.span F {g, h} := lt_of_le_of_ne
      (Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert g _)))
      fun heq ↦ hhspan (heq ▸ Submodule.subset_span (Set.mem_insert_of_mem g rfl))
    have hfin_lt : 1 < Module.finrank F (Submodule.span F {g, h}) :=
      hfin1 ▸ Submodule.finrank_lt_finrank_of_lt hlt
    have hfin_le := Submodule.finrank_mono hsp_le
    exact (Submodule.eq_of_le_of_finrank_eq hsp_le (by omega)).ge

private lemma case_rank_two {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Module.Finite F V] [AddCommGroup W] [Module F W] [Module.Finite F W]
    (hd : 10 ≤ Module.finrank F V) (hW : Module.finrank F W = 3)
    (β : V →ₗ[F] V →ₗ[F] W) (hAlt : ∀ v : V, β v v = 0)
    (hSep : ∀ u : V, (∀ v : V, β u v = 0) → u = 0)
    (ℒ : Submodule F (W →ₗ[F] Module.Dual F V))
    (hL_mem : ∀ T ∈ ℒ, ∀ a b c : V, T (β a b) c + T (β b c) a + T (β c a) b = 0)
    (hL : ∀ w : W, (∀ T ∈ ℒ, T w = 0) → w = 0)
    (hno3 : ∀ T ∈ ℒ, Module.finrank F (LinearMap.range T) ≤ 2)
    (T₀ : W →ₗ[F] Module.Dual F V) (hT₀ : T₀ ∈ ℒ)
    (hrk2 : Module.finrank F (LinearMap.range T₀) = 2) : False := by
  classical
  have hker_dim : Module.finrank F (LinearMap.ker T₀) = 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker T₀; rw [hrk2, hW] at h; omega
  have _ : Nontrivial (LinearMap.ker T₀) := (Module.finrank_pos_iff (R := F)).mp (by omega)
  obtain ⟨⟨w₃, hw₃_ker⟩, hw₃_ne0⟩ := exists_ne (0 : LinearMap.ker T₀)
  have hw₃_ne : w₃ ≠ 0 := fun h ↦ hw₃_ne0 (Subtype.ext h)
  have hker_eq : Submodule.span F {w₃} = LinearMap.ker T₀ := Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw₃_ker))
    (by rw [finrank_span_singleton hw₃_ne, hker_dim])
  obtain ⟨θ, hθ⟩ := Module.Projective.exists_dual_eq_one F hw₃_ne
  let bR := Module.finBasisOfFinrankEq F (LinearMap.range T₀) hrk2
  let φ₀ : V →ₗ[F] (Fin 2 → F) :=
    { toFun := fun a i ↦ (bR i : Module.Dual F V) a
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp }
  let K : Submodule F V := LinearMap.ker φ₀
  have hmem_K : ∀ {a : V}, a ∈ K ↔ ∀ w : W, T₀ w a = 0 := fun {a} ↦ by
    refine ⟨fun ha w ↦ ?_, fun h ↦ LinearMap.mem_ker.mpr (funext fun i ↦ ?_)⟩
    · have hval := congrArg Subtype.val (bR.sum_repr ⟨T₀ w, w, rfl⟩)
      simp only [Submodule.coe_sum, SetLike.val_smul] at hval
      rw [← hval]
      simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hha : (bR i : Module.Dual F V) a = 0 := congrFun (LinearMap.mem_ker.mp ha) i
      rw [hha, mul_zero]
    · obtain ⟨w, hw⟩ := (bR i).property; change (bR i : Module.Dual F V) a = 0; rw [← hw, h w]
  have hrk_K : Module.finrank F (V ⧸ K) ≤ 2 := by
    rw [LinearEquiv.finrank_eq φ₀.quotKerEquivRange]
    exact (Submodule.finrank_le _).trans
      (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
  have hK_fin : 8 ≤ Module.finrank F K := by
    have hq := Submodule.finrank_quotient_add_finrank K; linarith
  have hK₀_bound := exists_ker_sym_finrank_ge β hAlt K T₀ (hL_mem T₀ hT₀) fun a ha w ↦
    hmem_K.mp ha w
  have hcard3 := sym_card_le (m := 2) (by decide) hrk_K
  let K₀ : Submodule F V := kerSymSubmodule β K T₀
  have hK₀_fin : 5 ≤ Module.finrank F K₀ := by
    change Module.finrank F K ≤ Module.finrank F K₀ + _ at hK₀_bound; omega
  let ω : V → V → F := fun a b ↦ θ (β a b)
  have hβ_K₀ : ∀ {a : V}, a ∈ K₀ → ∀ b : V, β a b = ω a b • w₃ := fun {a} ha b ↦ by
    have hker_mem : β a b ∈ LinearMap.ker T₀ :=
      LinearMap.mem_ker.mpr (LinearMap.ext fun c ↦ ha.2 b c)
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hker_eq.symm ▸ hker_mem)
    have hω : ω a b = r := by change θ (β a b) = r; rw [← hr, map_smul, hθ, smul_eq_mul, mul_one]
    rw [hω, hr]
  obtain ⟨T₁, hT₁, hg_ne⟩ : ∃ T₁ ∈ ℒ, T₁ w₃ ≠ 0 := by
    by_contra h; push Not at h; exact hw₃_ne (hL w₃ h)
  let g : Module.Dual F V := T₁ w₃; have hJac₁ := hL_mem T₁ hT₁
  by_cases hsub : K₀ ≤ LinearMap.ker g
  · obtain ⟨h, hh⟩ := exists_dual_span_le_of_finrank_le_two (LinearMap.range T₁)
      (hno3 T₁ hT₁) ⟨w₃, rfl⟩ hg_ne
    let K₁ : Submodule F V := K₀ ⊓ LinearMap.ker h
    have hK₁_fin : 4 ≤ Module.finrank F K₁ := by
      have h1 : Module.finrank F K₀ ≤ Module.finrank F K₁ + 1 := finrank_inf_ker_ge K₀ h; omega
    have hT₁_K₁ : ∀ a ∈ K₁, ∀ w : W, T₁ w a = 0 := fun a ha w ↦ by
      obtain ⟨r, s, hrs⟩ := Submodule.mem_span_pair.mp (hh ⟨w, rfl⟩)
      rw [← hrs]; simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [LinearMap.mem_ker.mp (hsub ha.1), LinearMap.mem_ker.mp ha.2, mul_zero, mul_zero, add_zero]
    let M : Submodule F V := K ⊓ LinearMap.ker g
    have hrk_M : Module.finrank F (V ⧸ M) ≤ 3 := by
      have hM_eq : M = LinearMap.ker (φ₀.prod g) := by ext x; simp [M, K, LinearMap.mem_ker]
      rw [hM_eq, LinearEquiv.finrank_eq (φ₀.prod g).quotKerEquivRange]
      refine (Submodule.finrank_le _).trans ?_
      rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
        Module.finrank_self]
    obtain ⟨c, hc⟩ := exists_dual_apply_eq_one hg_ne
    have hω_van : ∀ a ∈ K₁, ∀ b ∈ M, ω a b = 0 := fun a ha b hb ↦ by
      have h1 := hJac₁ a b c
      rw [hβ_K₀ ha.1 b, map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
      change ω a b * g c + T₁ (β b c) a + T₁ (β c a) b = 0 at h1
      rw [hc, mul_one, hT₁_K₁ a ha (β b c), add_zero, jacobi_skew_sym hAlt a c, map_neg,
        hβ_K₀ ha.1 c, map_smul, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul] at h1
      change ω a b + - (ω a c * g b) = 0 at h1
      rwa [LinearMap.mem_ker.mp hb.2, mul_zero, neg_zero, add_zero] at h1
    let pairM : K₁ →ₗ[F] Module.Dual F (V ⧸ M) :=
      { toFun := fun a ↦ M.liftQ (LinearMap.comp θ (β a.val)) fun b hb ↦
          LinearMap.mem_ker.mpr (hω_van a.val a.property b hb)
        map_add' := fun _ _ ↦ LinearMap.ext fun q ↦ by
          obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective M q; simp
        map_smul' := fun _ _ ↦ LinearMap.ext fun q ↦ by
          obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective M q; simp }
    obtain ⟨⟨a, ha⟩, ha0, hpa0⟩ := exists_ne_zero_ker_of_finrank_lt pairM
      (by rw [Subspace.dual_finrank_eq]; omega)
    exact ha0 (Subtype.ext (hSep a fun b ↦ by
      rw [hβ_K₀ ha.1 b, show ω a b = 0 from DFunLike.congr_fun hpa0 (Submodule.Quotient.mk b),
        zero_smul]))
  · obtain ⟨b, hbK₀, hgb_ne⟩ := not_le_iff_exists_mem_notMem.mp hsub
    rw [LinearMap.mem_ker] at hgb_ne
    let b' : V := (g b)⁻¹ • b
    have hb'K₀ : b' ∈ K₀ := K₀.smul_mem _ hbK₀
    have hgb' : g b' = 1 := by simp [b', map_smul, smul_eq_mul, inv_mul_cancel₀ hgb_ne]
    let K₁ : Submodule F V := K₀ ⊓ LinearMap.ker g
    have hK₁_fin : 4 ≤ Module.finrank F K₁ := by
      have h1 : Module.finrank F K₀ ≤ Module.finrank F K₁ + 1 := finrank_inf_ker_ge K₀ g; omega
    have hω_eq : ∀ a ∈ K₁, ∀ c : V, ω a c = ω a b' * g c := fun a ha c ↦ by
      have h1 := hJac₁ a b' c
      rw [hβ_K₀ ha.1 b', hβ_K₀ hb'K₀ c, jacobi_skew_sym hAlt a c, map_neg, hβ_K₀ ha.1 c] at h1
      simp only [map_smul, LinearMap.smul_apply, LinearMap.neg_apply, smul_eq_mul] at h1
      change ω a b' * g c + ω b' c * g a + - (ω a c * g b') = 0 at h1
      rw [LinearMap.mem_ker.mp ha.2, mul_zero, add_zero, hgb', mul_one] at h1
      exact (add_neg_eq_zero.mp h1).symm
    let evalB : K₁ →ₗ[F] F :=
      { toFun := fun a ↦ ω a.val b', map_add' := fun _ _ ↦ by simp [ω]
        map_smul' := fun _ _ ↦ by simp [ω] }
    obtain ⟨⟨a, ha⟩, ha0, hωab0⟩ := exists_ne_zero_ker_of_finrank_lt evalB
      (by rw [Module.finrank_self]; omega)
    exact ha0 (Subtype.ext (hSep a fun c ↦ by
      rw [hβ_K₀ ha.1 c, hω_eq a ha c,
        show ω a b' * g c = 0 from by change evalB ⟨a, ha⟩ * g c = 0; rw [hωab0, zero_mul],
        zero_smul]))

private lemma exists_dual_smul_of_finrank_le_one {F W E : Type*} [Field F] [AddCommGroup W]
    [Module F W] [AddCommGroup E] [Module F E] (T : W →ₗ[F] E)
    (hrk : Module.finrank F (LinearMap.range T) ≤ 1) [Module.Finite F (LinearMap.range T)]
    (hT : T ≠ 0) :
    ∃ (α : Module.Dual F W) (f : E), α ≠ 0 ∧ f ≠ 0 ∧ ∀ w : W, T w = α w • f := by
  have _ : Nontrivial (LinearMap.range T) := by
    obtain ⟨w, hw⟩ := DFunLike.ne_iff.mp hT
    exact ⟨⟨⟨T w, w, rfl⟩, 0, ne_of_apply_ne Subtype.val hw⟩⟩
  obtain ⟨⟨f, hfR⟩, hf0⟩ := exists_ne (0 : LinearMap.range T)
  have hf_ne : f ≠ 0 := fun h ↦ hf0 (Subtype.ext h)
  have hsp : Submodule.span F {f} = LinearMap.range T := Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hfR))
    (by rw [finrank_span_singleton hf_ne]
        have := (Module.finrank_pos_iff (R := F) (M := LinearMap.range T)).mpr inferInstance; omega)
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one F hf_ne
  refine ⟨ψ.comp T, f, fun h0 ↦ ?_, hf_ne, fun w ↦ ?_⟩
  · obtain ⟨w, hw⟩ := DFunLike.ne_iff.mp hT
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (show T w ∈ Submodule.span F {f} from
      hsp ▸ ⟨w, rfl⟩)
    have hr0 : r = 0 := by
      have h1 := DFunLike.congr_fun h0 w
      rwa [LinearMap.comp_apply, LinearMap.zero_apply, ← hr, map_smul, hψ, smul_eq_mul,
        mul_one] at h1
    exact hw (by change T w = 0; rw [← hr, hr0, zero_smul])
  · obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (show T w ∈ Submodule.span F {f} from
      hsp ▸ ⟨w, rfl⟩)
    rw [LinearMap.comp_apply, show ψ (T w) = r by rw [← hr, map_smul, hψ, smul_eq_mul, mul_one], hr]

private lemma rank_add_ge_two_of_indep {F W E : Type*} [Field F] [AddCommGroup W] [Module F W]
    [AddCommGroup E] [Module F E] [Module.Finite F E] (T₁ T₂ : W →ₗ[F] E)
    (α₁ α₂ : Module.Dual F W) (f₁ f₂ : E)
    (hT₁ : ∀ w, T₁ w = α₁ w • f₁) (hT₂ : ∀ w, T₂ w = α₂ w • f₂)
    (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ∉ Submodule.span F {α₁})
    (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ∉ Submodule.span F {f₁}) :
    2 ≤ Module.finrank F (LinearMap.range (T₁ + T₂)) := by
  classical
  obtain ⟨u, hu⟩ := exists_dual_apply_eq_one hα₁
  obtain ⟨w₀, hα₁w₀, hα₂w₀⟩ : ∃ w₀ : W, α₁ w₀ = 0 ∧ α₂ w₀ ≠ 0 := by
    by_contra h; push Not at h; apply hα₂; rw [Submodule.mem_span_singleton]
    refine ⟨α₂ u, LinearMap.ext fun w ↦ ?_⟩
    have h2 := h (w - α₁ w • u) (by simp [hu])
    simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h2
    rw [LinearMap.smul_apply, smul_eq_mul, mul_comm, ← h2]
  let w₀' : W := (α₂ w₀)⁻¹ • w₀; let w₁ : W := u - α₂ u • w₀'
  have h10 : α₁ w₀' = 0 := by simp [w₀', hα₁w₀]
  have h20 : α₂ w₀' = 1 := by simp [w₀', inv_mul_cancel₀ hα₂w₀]
  have h11 : α₁ w₁ = 1 := by simp [w₁, hu, h10]
  have h21 : α₂ w₁ = 0 := by simp [w₁, h20]
  have hsp_le : Submodule.span F {f₁, f₂} ≤ LinearMap.range (T₁ + T₂) :=
    Submodule.span_le.mpr (Set.insert_subset ⟨w₁, by simp [hT₁, hT₂, h11, h21]⟩
      (Set.singleton_subset_iff.mpr ⟨w₀', by simp [hT₁, hT₂, h10, h20]⟩))
  have hfin1 : Module.finrank F (Submodule.span F {f₁}) = 1 := finrank_span_singleton hf₁
  have hlt : Submodule.span F {f₁} < Submodule.span F {f₁, f₂} := lt_of_le_of_ne
    (Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert f₁ _)))
    fun heq ↦ hf₂ (heq ▸ Submodule.subset_span (Set.mem_insert_of_mem f₁ rfl))
  have hfin_lt : 1 < Module.finrank F (Submodule.span F {f₁, f₂}) :=
    hfin1 ▸ Submodule.finrank_lt_finrank_of_lt hlt
  have hfin_le := Submodule.finrank_mono hsp_le; omega

private lemma case_rank_le_one {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Module.Finite F V] [AddCommGroup W] [Module F W] [Module.Finite F W]
    (hd : 10 ≤ Module.finrank F V) (hW : Module.finrank F W = 3)
    (β : V →ₗ[F] V →ₗ[F] W) (hSep : ∀ u : V, (∀ v : V, β u v = 0) → u = 0)
    (ℒ : Submodule F (W →ₗ[F] Module.Dual F V))
    (hL_mem : ∀ T ∈ ℒ, ∀ a b c : V, T (β a b) c + T (β b c) a + T (β c a) b = 0)
    (hL : ∀ w : W, (∀ T ∈ ℒ, T w = 0) → w = 0)
    (hle1 : ∀ T ∈ ℒ, Module.finrank F (LinearMap.range T) ≤ 1) : False := by
  have _ : Nontrivial W := (Module.finrank_pos_iff (R := F)).mp (by omega)
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
  obtain ⟨T₁, hT₁, hT₁w₀⟩ : ∃ T₁ ∈ ℒ, T₁ w₀ ≠ 0 := by
    by_contra h; push Not at h; exact hw₀ (hL w₀ h)
  obtain ⟨α₁, f₁, hα₁, hf₁, hT₁_eq⟩ := exists_dual_smul_of_finrank_le_one T₁ (hle1 T₁ hT₁)
    fun h ↦ hT₁w₀ (by rw [h, LinearMap.zero_apply])
  by_cases hall : ∀ T ∈ ℒ, LinearMap.range T ≤ Submodule.span F {f₁}
  · obtain ⟨c, hc⟩ := exists_dual_apply_eq_one hf₁
    obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one F hf₁
    have hβ_ker : ∀ a ∈ LinearMap.ker f₁, ∀ b ∈ LinearMap.ker f₁, β a b = 0 := fun a ha b hb ↦
      hL (β a b) fun T hT ↦ by
        have hrep (w : W) : T w = ψ (T w) • f₁ := by
          obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hall T hT ⟨w, rfl⟩)
          rw [show ψ (T w) = r by rw [← hr, map_smul, hψ, smul_eq_mul, mul_one], hr]
        have hJac := hL_mem T hT a b c
        rw [hrep (β a b), hrep (β b c), hrep (β c a)] at hJac
        simp only [LinearMap.smul_apply, smul_eq_mul, hc, mul_one,
          LinearMap.mem_ker.mp ha, LinearMap.mem_ker.mp hb, mul_zero, add_zero] at hJac
        rw [hrep (β a b), hJac, zero_smul]
    let K := LinearMap.ker f₁
    have hK_fin : 9 ≤ Module.finrank F K := by
      have h1 := finrank_le_finrank_ker_add f₁; rw [Module.finrank_self] at h1; linarith
    let mapW : K →ₗ[F] W :=
      { toFun := fun a ↦ β a.val c, map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
    obtain ⟨⟨a, ha⟩, ha0, hβac0⟩ := exists_ne_zero_ker_of_finrank_lt mapW (by rw [hW]; omega)
    exact ha0 (Subtype.ext (hSep a fun v ↦ by
      have h0 := hβ_ker a ha (v - f₁ v • c) (by
        rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, hc, mul_one, sub_self])
      rwa [map_sub, LinearMap.map_smul, show β a c = 0 from hβac0, smul_zero, sub_zero] at h0))
  · push Not at hall
    obtain ⟨T₂, hT₂, hnot_le⟩ := hall
    obtain ⟨α₂, f₂, hα₂, hf₂, hT₂_eq⟩ := exists_dual_smul_of_finrank_le_one T₂ (hle1 T₂ hT₂)
      fun h ↦ hnot_le (by rw [h, LinearMap.range_zero]; exact bot_le)
    have hf₂_not : f₂ ∉ Submodule.span F {f₁} := fun hmem ↦ hnot_le <| by
      rintro _ ⟨w, rfl⟩; rw [hT₂_eq w]; exact Submodule.smul_mem _ _ hmem
    by_cases hα₂_not : α₂ ∉ Submodule.span F {α₁}
    · have := rank_add_ge_two_of_indep T₁ T₂ α₁ α₂ f₁ f₂ hT₁_eq hT₂_eq hα₁ hα₂_not hf₁ hf₂_not
      have := hle1 (T₁ + T₂) (ℒ.add_mem hT₁ hT₂); omega
    · push Not at hα₂_not
      have _ : Nontrivial (LinearMap.ker α₁) := (Module.finrank_pos_iff (R := F)).mp <| by
        have h1 := finrank_le_finrank_ker_add α₁; rw [hW, Module.finrank_self] at h1; omega
      obtain ⟨⟨w₂, hw₂⟩, hw₂_ne⟩ := exists_ne (0 : LinearMap.ker α₁)
      obtain ⟨T₃, hT₃, hT₃w₂⟩ : ∃ T₃ ∈ ℒ, T₃ w₂ ≠ 0 := by
        by_contra h; push Not at h; exact hw₂_ne (Subtype.ext (hL w₂ h))
      obtain ⟨α₃, f₃, _, hf₃, hT₃_eq⟩ := exists_dual_smul_of_finrank_le_one T₃ (hle1 T₃ hT₃)
        fun h ↦ hT₃w₂ (by rw [h, LinearMap.zero_apply])
      have hα₃_not1 : α₃ ∉ Submodule.span F {α₁} := fun hmem ↦ by
        obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
        exact hT₃w₂ (by rw [hT₃_eq w₂, ← hr, LinearMap.smul_apply, smul_eq_mul,
          LinearMap.mem_ker.mp hw₂, mul_zero, zero_smul])
      have hα₃_not2 : α₃ ∉ Submodule.span F {α₂} := fun hmem ↦
        hα₃_not1 (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hα₂_not) hmem)
      by_cases hf₃_not1 : f₃ ∉ Submodule.span F {f₁}
      · have := rank_add_ge_two_of_indep T₁ T₃ α₁ α₃ f₁ f₃ hT₁_eq hT₃_eq hα₁ hα₃_not1 hf₁ hf₃_not1
        have := hle1 (T₁ + T₃) (ℒ.add_mem hT₁ hT₃); omega
      · push Not at hf₃_not1
        have hf₃_not2 : f₃ ∉ Submodule.span F {f₂} := fun hmem ↦ hf₂_not <| by
          have hsp13 := Submodule.eq_of_le_of_finrank_eq
            (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hf₃_not1))
            (by rw [finrank_span_singleton hf₃, finrank_span_singleton hf₁])
          obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
          have hr0 : r ≠ 0 := fun h0 ↦ hf₃ (by rw [← hr, h0, zero_smul])
          exact hsp13 ▸ Submodule.mem_span_singleton.mpr
            ⟨r⁻¹, by rw [← hr, smul_smul, inv_mul_cancel₀ hr0, one_smul]⟩
        have := rank_add_ge_two_of_indep T₂ T₃ α₂ α₃ f₂ f₃ hT₂_eq hT₃_eq hα₂ hα₃_not2 hf₂ hf₃_not2
        have := hle1 (T₂ + T₃) (ℒ.add_mem hT₂ hT₃); omega

private theorem not_exists_jacobi_linear_of_finrank {F V W : Type*} [Field F] [AddCommGroup V]
    [Module F V] [Module.Finite F V] [AddCommGroup W] [Module F W] [Module.Finite F W]
    (hd : 10 ≤ Module.finrank F V) (hW : Module.finrank F W = 3)
    (β : V →ₗ[F] V →ₗ[F] W) (hAlt : ∀ v : V, β v v = 0)
    (hSep : ∀ u : V, (∀ v : V, β u v = 0) → u = 0)
    (ℒ : Submodule F (W →ₗ[F] Module.Dual F V))
    (hL_mem : ∀ T ∈ ℒ, ∀ a b c : V, T (β a b) c + T (β b c) a + T (β c a) b = 0)
    (hL : ∀ w : W, (∀ T ∈ ℒ, T w = 0) → w = 0) : False := by
  by_cases h3 : ∃ T ∈ ℒ, Module.finrank F (LinearMap.range T) = 3
  · obtain ⟨T, hT, hrk⟩ := h3; exact case_rank_three hd hW β hAlt hSep T (hL_mem T hT) hrk
  · push Not at h3
    have hno3 : ∀ T ∈ ℒ, Module.finrank F (LinearMap.range T) ≤ 2 := fun T hT ↦ by
      have := LinearMap.finrank_range_le T; have := h3 T hT; omega
    by_cases h2 : ∃ T ∈ ℒ, Module.finrank F (LinearMap.range T) = 2
    · obtain ⟨T₀, hT₀, hrk2⟩ := h2
      exact case_rank_two hd hW β hAlt hSep ℒ hL_mem hL hno3 T₀ hT₀ hrk2
    · push Not at h2
      exact case_rank_le_one hd hW β hSep ℒ hL_mem hL fun T hT ↦ by
        have := hno3 T hT; have := h2 T hT; omega

end JacobiObstruction

namespace IsSpecialPGroup

section MazurNonCapable

private lemma commutatorElement_pow_left_of_mem_center {H : Type*} [Group H] {k x : H}
    (hk : ⁅k, x⁆ ∈ Subgroup.center H) : ∀ n : ℕ, ⁅k ^ n, x⁆ = ⁅k, x⁆ ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, commutatorElement_mul_left_eq_conj_mul,
      Subgroup.mem_center_iff.mp hk (k ^ n), mul_inv_cancel_right,
      commutatorElement_pow_left_of_mem_center hk n, ← pow_succ']

private lemma toMul_zmod_smul {p : ℕ} [NeZero p] {A : Type*} [CommGroup A]
    [Module (ZMod p) (Additive A)] (c : ZMod p) (u : Additive A) :
    Additive.toMul (c • u) = (Additive.toMul u) ^ c.val := by
  conv_lhs => rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]
  exact toMul_nsmul c.val u

/-- **Mazur's Non-Capability Theorem for Rank-Three Special $p$-Groups**: if $G$ is a finite
noncommutative special $p$-group ($p$ prime) with $|Z(G)| = p^3$ and $|G| \ge p^{13}$, then $G$ is
not capable. -/
theorem not_isCapable_of_natCard_center_eq_cube {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite G] (hG : IsSpecialPGroup p G) (hnc : ¬ IsMulCommutative G)
    (hZ : Nat.card ↥(Subgroup.center G) = p ^ 3) (hcard : p ^ 13 ≤ Nat.card G) :
    ¬ Group.IsCapable G := by
  classical
  intro hcap
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  let _ : CommGroup (G ⧸ Subgroup.center G) :=
    { toGroup := inferInstance, mul_comm := have := hG.isMulCommutative_quotient_center; mul_comm' }
  let _ : CommGroup ↥(Subgroup.center G) :=
    { toGroup := inferInstance
      mul_comm := fun a b ↦ Subtype.ext (Subgroup.mem_center_iff.mp a.property b.val).symm }
  have _ : Module (ZMod p) (Additive (G ⧸ Subgroup.center G)) := AddCommGroup.zmodModule fun v ↦ by
    rw [← ofMul_toMul v, ← ofMul_pow, hG.quotient_center_pow_prime_eq_one, ofMul_one]
  have _ : Module (ZMod p) (Additive ↥(Subgroup.center G)) := AddCommGroup.zmodModule fun w ↦ by
    rw [← ofMul_toMul w, ← ofMul_pow]
    exact congrArg Additive.ofMul (Subtype.ext (hG.center_pow_prime_eq_one w.toMul.property))
  have _ : Module.Finite (ZMod p) (Additive (G ⧸ Subgroup.center G)) := Module.Finite.of_finite
  have _ : Module.Finite (ZMod p) (Additive ↥(Subgroup.center G)) := Module.Finite.of_finite
  have hd : 10 ≤ Module.finrank (ZMod p) (Additive (G ⧸ Subgroup.center G)) := by
    have hV : Nat.card (Additive (G ⧸ Subgroup.center G)) =
        p ^ Module.finrank (ZMod p) (Additive (G ⧸ Subgroup.center G)) := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
    have hGcard := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center G)
    rw [← Nat.card_congr (Additive.toMul (α := G ⧸ Subgroup.center G)), hV, hZ,
      ← pow_add] at hGcard
    have := (Nat.pow_le_pow_iff_right hp.one_lt).mp (hcard.trans_eq hGcard); omega
  have hW : Module.finrank (ZMod p) (Additive ↥(Subgroup.center G)) = 3 := by
    have hWcard : Nat.card (Additive ↥(Subgroup.center G)) =
        p ^ Module.finrank (ZMod p) (Additive ↥(Subgroup.center G)) := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
    rw [Nat.card_congr Additive.toMul] at hWcard
    exact Nat.pow_right_injective hp.two_le (hWcard.symm.trans hZ)
  let cHom := QuotientGroup.centralCommutatorHom hG.commutator_le_center
  let β : Additive (G ⧸ Subgroup.center G) →ₗ[ZMod p]
      Additive (G ⧸ Subgroup.center G) →ₗ[ZMod p] Additive ↥(Subgroup.center G) :=
    LinearMap.mk₂ (ZMod p) (fun u v ↦ Additive.ofMul (cHom u.toMul v.toMul))
      (fun _ _ _ ↦ by rw [toMul_add, map_mul, MonoidHom.mul_apply, ofMul_mul])
      (fun c _ _ ↦ by rw [toMul_zmod_smul, map_pow, MonoidHom.pow_apply, ofMul_pow]
                      conv_rhs => rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul])
      (fun _ _ _ ↦ by rw [toMul_add, map_mul, ofMul_mul])
      (fun c _ _ ↦ by rw [toMul_zmod_smul, map_pow, ofMul_pow]
                      conv_rhs => rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul])
  have hAlt : ∀ v : Additive (G ⧸ Subgroup.center G), β v v = 0 := fun v ↦ by
    apply Additive.toMul.injective; apply Subtype.ext
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective v.toMul
    change ((cHom v.toMul v.toMul : Subgroup.center G) : G) = 1
    rw [← hx, QuotientGroup.coe_centralCommutatorHom_apply_mk, commutatorElement_self]
  have hSep : ∀ u : Additive (G ⧸ Subgroup.center G),
      (∀ v : Additive (G ⧸ Subgroup.center G), β u v = 0) → u = 0 := fun u hu ↦ by
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective u.toMul
    refine Additive.toMul.injective (hx.symm.trans ((QuotientGroup.eq_one_iff x).mpr
      (Subgroup.mem_center_iff.mpr fun y ↦ ?_)))
    have hy := congrArg (fun w : Additive ↥(Subgroup.center G) ↦ (w.toMul : G))
      (hu (Additive.ofMul y))
    change ((cHom u.toMul (y : G ⧸ Subgroup.center G) : Subgroup.center G) : G) = 1 at hy
    rw [← hx, QuotientGroup.coe_centralCommutatorHom_apply_mk] at hy
    exact (commutatorElement_eq_one_iff_mul_comm.mp hy).symm
  obtain ⟨H, _, ⟨e⟩⟩ := (Group.isCapable_iff G).mp hcap
  let πH : H →* G := e.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center H))
  have hπH_surj : Function.Surjective πH := e.surjective.comp (QuotientGroup.mk'_surjective _)
  have hker_πH : πH.ker = Subgroup.center H := by ext x; simp [πH]
  let K₂ : Subgroup H := (Subgroup.center G).comap πH
  have hK₂_comm : ∀ {k : H}, k ∈ K₂ → ∀ x : H, ⁅k, x⁆ ∈ Subgroup.center H := fun hk x ↦ by
    rw [← hker_πH, MonoidHom.mem_ker, map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hk (πH x)).symm
  have hcomm_K₂ : ⁅commutator H, K₂⁆ = ⊥ := by
    have hK₂_top : ⁅K₂, ⊤⁆ ≤ Subgroup.center H :=
      Subgroup.commutator_le.mpr fun _ hk x _ ↦ hK₂_comm hk x
    rw [_root_.commutator_def]; refine Subgroup.commutator_commutator_eq_bot_of_rotate ?_ ?_
    · rw [Subgroup.commutator_comm ⊤ K₂, Subgroup.commutator_eq_bot_iff_le_centralizer]
      exact fun _ hx y _ ↦ Subgroup.mem_center_iff.mp (hK₂_top hx) y
    · rw [Subgroup.commutator_eq_bot_iff_le_centralizer]
      exact fun _ hx y _ ↦ Subgroup.mem_center_iff.mp (hK₂_top hx) y
  have hK₂_abel : ∀ {k₁ k₂ : H}, k₁ ∈ K₂ → k₂ ∈ K₂ → Commute k₁ k₂ := fun {k₁ k₂} hk₁ hk₂ ↦ by
    have hmap : (commutator H).map πH = Subgroup.center G := by
      rw [← hG.commutator_eq_center_of_not_isMulCommutative hnc, _root_.commutator_def,
        _root_.commutator_def, Subgroup.map_commutator, Subgroup.map_top_of_surjective _ hπH_surj]
    obtain ⟨c, hc, hck⟩ := show πH k₂ ∈ (commutator H).map πH from hmap.symm ▸ hk₂
    have hz : c⁻¹ * k₂ ∈ Subgroup.center H := by
      rw [← hker_πH, MonoidHom.mem_ker, map_mul, map_inv, hck, inv_mul_cancel]
    have hck₁ : Commute c k₁ := commutatorElement_eq_one_iff_mul_comm.mp
      (Subgroup.mem_bot.mp (hcomm_K₂ ▸ Subgroup.commutator_mem_commutator hc hk₁))
    rw [← mul_inv_cancel_left c k₂]; exact hck₁.symm.mul_right (Subgroup.mem_center_iff.mp hz k₁)
  let s : G → H := fun g ↦ Classical.choose (hπH_surj g)
  have hs (g : G) : πH (s g) = g := Classical.choose_spec (hπH_surj g)
  have hsK₂ (z : Subgroup.center G) : s z.val ∈ K₂ := by
    change πH (s z.val) ∈ Subgroup.center G; rw [hs]; exact z.property
  have hinv_left : ∀ {k₁ k₂ : H} (x : H), πH k₁ = πH k₂ → ⁅k₁, x⁆ = ⁅k₂, x⁆ := fun {k₁ k₂} x hk ↦ by
    have hz : k₁⁻¹ * k₂ ∈ Subgroup.center H := by
      rw [← hker_πH, MonoidHom.mem_ker, map_mul, map_inv, hk, inv_mul_cancel]
    conv_rhs => rw [← mul_inv_cancel_left k₁ k₂, ← mul_one x,
      TauCeti.commutatorElement_mul_mul_of_mem_center hz (one_mem _)]
  have hinv_right : ∀ {k x₁ x₂ : H}, k ∈ K₂ → πH x₁ = πH x₂ → ⁅k, x₁⁆ = ⁅k, x₂⁆ :=
    fun {k x₁ x₂} _ hx ↦ by
      have hz : x₁⁻¹ * x₂ ∈ Subgroup.center H := by
        rw [← hker_πH, MonoidHom.mem_ker, map_mul, map_inv, hx, inv_mul_cancel]
      conv_rhs => rw [← mul_inv_cancel_left x₁ x₂, ← mul_one k,
        TauCeti.commutatorElement_mul_mul_of_mem_center (one_mem _) hz]
  let U_mul : Subgroup ↥(Subgroup.center H) :=
    { carrier := {u | (u : H) ^ p = 1}, one_mem' := one_pow p
      mul_mem' := fun {a b} ha hb ↦ by
        change (a.val * b.val) ^ p = 1
        rw [(show Commute a.val b.val from
            (Subgroup.mem_center_iff.mp a.property b.val).symm).mul_pow,
          ha, hb, one_mul]
      inv_mem' := fun {a} ha ↦ by change (a.val)⁻¹ ^ p = 1; rw [inv_pow, ha, inv_one] }
  let _ : CommGroup ↥U_mul :=
    { toGroup := inferInstance
      mul_comm := fun a b ↦
        Subtype.ext (Subtype.ext (Subgroup.mem_center_iff.mp a.val.property b.val.val).symm) }
  have _ : Module (ZMod p) (Additive ↥U_mul) := AddCommGroup.zmodModule fun u ↦ by
    rw [← ofMul_toMul u, ← ofMul_pow]
    exact congrArg Additive.ofMul (Subtype.ext (Subtype.ext u.toMul.property))
  have hcomm_U : ∀ {k : H}, k ∈ K₂ → ∀ x : H, ⁅k, x⁆ ^ p = 1 := fun {k} hk x ↦ by
    rw [← commutatorElement_pow_left_of_mem_center (hK₂_comm hk x)]
    have hkp : k ^ p ∈ Subgroup.center H := by
      rw [← hker_πH, MonoidHom.mem_ker, map_pow]; exact hG.center_pow_prime_eq_one hk
    exact commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hkp x).symm
  let mkU (k : H) (hk : k ∈ K₂) (x : H) : U_mul := ⟨⟨⁅k, x⁆, hK₂_comm hk x⟩, hcomm_U hk x⟩
  have hq_inv : ∀ (z : Subgroup.center G) {g₁ g₂ : G},
      (g₁ : G ⧸ Subgroup.center G) = (g₂ : G ⧸ Subgroup.center G) →
      mkU (s z.val) (hsK₂ z) (s g₁) = mkU (s z.val) (hsK₂ z) (s g₂) := fun z {g₁ g₂} hg ↦ by
    have hdK₂ : (s g₁)⁻¹ * s g₂ ∈ K₂ := by
      change πH ((s g₁)⁻¹ * s g₂) ∈ Subgroup.center G
      rw [map_mul, map_inv, hs, hs]; exact QuotientGroup.eq.mp hg
    have hcomm : ⁅s z.val, (s g₁)⁻¹ * s g₂⁆ = 1 :=
      commutatorElement_eq_one_iff_mul_comm.mpr (hK₂_abel (hsK₂ z) hdK₂)
    apply Subtype.ext; apply Subtype.ext; change ⁅s z.val, s g₁⁆ = ⁅s z.val, s g₂⁆
    conv_rhs => rw [← mul_inv_cancel_left (s g₁) (s g₂), commutatorElement_mul_right_eq_mul_conj]
    rw [hcomm, mul_one, mul_inv_cancel_right]
  let pairQ (z : Subgroup.center G) (v : G ⧸ Subgroup.center G) : U_mul :=
    Quotient.liftOn' v (fun g ↦ mkU (s z.val) (hsK₂ z) (s g)) fun _ _ h ↦ hq_inv z
        (Quotient.sound h)
  have hpair_mul_left : ∀ z₁ z₂ v, pairQ (z₁ * z₂) v = pairQ z₁ v * pairQ z₂ v := fun z₁ z₂ v ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective v; apply Subtype.ext; apply Subtype.ext
    change ⁅s (z₁.val * z₂.val), s g⁆ = ⁅s z₁.val, s g⁆ * ⁅s z₂.val, s g⁆
    rw [hinv_left (s g) (k₂ := s z₁.val * s z₂.val) (by rw [hs, map_mul, hs, hs]),
      commutatorElement_mul_left_eq_conj_mul,
      Subgroup.mem_center_iff.mp (hK₂_comm (hsK₂ z₂) (s g)) (s z₁.val), mul_inv_cancel_right,
      Subgroup.mem_center_iff.mp (hK₂_comm (hsK₂ z₁) (s g))]
  have hpair_mul_right : ∀ z v₁ v₂, pairQ z (v₁ * v₂) = pairQ z v₁ * pairQ z v₂ := fun z v₁ v₂ ↦ by
    obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective v₁
    obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective v₂
    apply Subtype.ext; apply Subtype.ext
    change ⁅s z.val, s (g₁ * g₂)⁆ = ⁅s z.val, s g₁⁆ * ⁅s z.val, s g₂⁆
    rw [hinv_right (hsK₂ z) (x₂ := s g₁ * s g₂) (by rw [hs, map_mul, hs, hs]),
      commutatorElement_mul_right_eq_mul_conj, mul_assoc ⁅s z.val, s g₁⁆ (s g₁) ⁅s z.val, s g₂⁆,
      Subgroup.mem_center_iff.mp (hK₂_comm (hsK₂ z) (s g₂)) (s g₁), ← mul_assoc,
      mul_inv_cancel_right]
  let pairLeftHom (v : G ⧸ Subgroup.center G) : ↥(Subgroup.center G) →* ↥U_mul :=
    { toFun := fun z ↦ pairQ z v
      map_one' := by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective v; apply Subtype.ext; apply Subtype.ext
        change ⁅s 1, s g⁆ = 1
        rw [hinv_left (s g) (k₂ := 1) (by rw [hs, map_one]), commutatorElement_one_left]
      map_mul' := fun z₁ z₂ ↦ hpair_mul_left z₁ z₂ v }
  let pairRightHom (z : ↥(Subgroup.center G)) : G ⧸ Subgroup.center G →* ↥U_mul :=
    { toFun := fun v ↦ pairQ z v
      map_one' := by
        apply Subtype.ext; apply Subtype.ext; change ⁅s z.val, s 1⁆ = 1
        rw [hinv_right (hsK₂ z) (x₂ := 1) (by rw [hs, map_one]), commutatorElement_one_right]
      map_mul' := fun v₁ v₂ ↦ hpair_mul_right z v₁ v₂ }
  let pair : Additive ↥(Subgroup.center G) →ₗ[ZMod p]
      Additive (G ⧸ Subgroup.center G) →ₗ[ZMod p] Additive ↥U_mul :=
    LinearMap.mk₂ (ZMod p) (fun w v ↦ Additive.ofMul (pairQ w.toMul v.toMul))
      (fun _ _ _ ↦ by rw [toMul_add, hpair_mul_left, ofMul_mul])
      (fun c w v ↦ by
        rw [toMul_zmod_smul]; change Additive.ofMul (pairLeftHom v.toMul (w.toMul ^ c.val)) = _
        rw [map_pow, ofMul_pow]; conv_rhs => rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]
        rfl)
      (fun _ _ _ ↦ by rw [toMul_add, hpair_mul_right, ofMul_mul])
      (fun c w v ↦ by
        rw [toMul_zmod_smul]; change Additive.ofMul (pairRightHom w.toMul (v.toMul ^ c.val)) = _
        rw [map_pow, ofMul_pow]; conv_rhs => rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]
        rfl)
  have hpair_nondeg : ∀ w : Additive ↥(Subgroup.center G),
      (∀ v : Additive (G ⧸ Subgroup.center G), pair w v = 0) → w = 0 := fun w hw ↦ by
    refine Additive.toMul.injective (Subtype.ext ?_)
    rw [toMul_zero, OneMemClass.coe_one, ← hs w.toMul.val, ← MonoidHom.mem_ker, hker_πH,
      Subgroup.mem_center_iff]; intro x
    have hv := congrArg (fun u : Additive ↥U_mul ↦ ((u.toMul : Subgroup.center H) : H))
      (hw (Additive.ofMul (πH x : G ⧸ Subgroup.center G)))
    simp only [toMul_zero, OneMemClass.coe_one] at hv
    change ⁅s w.toMul.val, s (πH x)⁆ = 1 at hv
    rw [← hinv_right (hsK₂ w.toMul) (hs (πH x)).symm] at hv
    exact (commutatorElement_eq_one_iff_mul_comm.mp hv).symm
  have hpair_jac : ∀ a b c : Additive (G ⧸ Subgroup.center G),
      pair (β a b) c + pair (β b c) a + pair (β c a) b = 0 := fun a b c ↦ by
    obtain ⟨ga, hga⟩ := QuotientGroup.mk_surjective a.toMul
    obtain ⟨gb, hgb⟩ := QuotientGroup.mk_surjective b.toMul
    obtain ⟨gc, hgc⟩ := QuotientGroup.mk_surjective c.toMul
    have hstep : ∀ u v w : H, ⁅u, v⁆ ∈ K₂ → ⁅⁅u, v⁆, ⁅v, w⁆ * w⁆ = ⁅⁅u, v⁆, w⁆ :=
      fun u v w huv ↦ by
        have hcomm : Commute ⁅u, v⁆ ⁅v, w⁆ := (commutatorElement_eq_one_iff_mul_comm.mp
          (Subgroup.mem_bot.mp (hcomm_K₂ ▸ Subgroup.commutator_mem_commutator
            (_root_.commutator_def H ▸ Subgroup.commutator_mem_commutator (Subgroup.mem_top v)
              (Subgroup.mem_top w)) huv))).symm
        rw [commutatorElement_mul_right_eq_mul_conj,
          commutatorElement_eq_one_iff_mul_comm.mpr hcomm, one_mul,
          Subgroup.mem_center_iff.mp (hK₂_comm huv w) ⁅v, w⁆, mul_inv_cancel_right]
    have hK₂_lift (g₁ g₂ : G) : ⁅s g₁, s g₂⁆ ∈ K₂ := by
      change πH ⁅s g₁, s g₂⁆ ∈ Subgroup.center G; rw [map_commutatorElement, hs, hs]
      exact hG.commutator_le_center (_root_.commutator_def G ▸
        Subgroup.commutator_mem_commutator (Subgroup.mem_top g₁) (Subgroup.mem_top g₂))
    have heval : ∀ {u₁ u₂ u₃ : Additive (G ⧸ Subgroup.center G)} {g₁ g₂ g₃ : G},
        (g₁ : G ⧸ Subgroup.center G) = u₁.toMul → (g₂ : G ⧸ Subgroup.center G) = u₂.toMul →
        (g₃ : G ⧸ Subgroup.center G) = u₃.toMul →
        ((pair (β u₁ u₂) u₃).toMul : H) = ⁅⁅s g₁, s g₂⁆, s g₃⁆ :=
      fun {u₁ u₂ u₃ g₁ g₂ g₃} hg₁ hg₂ hg₃ ↦ by
        have hβ_eq : (β u₁ u₂).toMul = ⟨⁅g₁, g₂⁆, hG.commutator_le_center (_root_.commutator_def G ▸
            Subgroup.commutator_mem_commutator (Subgroup.mem_top g₁) (Subgroup.mem_top g₂))⟩ := by
          apply Subtype.ext; change ((cHom u₁.toMul u₂.toMul : Subgroup.center G) : G) = ⁅g₁, g₂⁆
          rw [← hg₁, ← hg₂, QuotientGroup.coe_centralCommutatorHom_apply_mk]
        have hpair_eq : ((pair (β u₁ u₂) u₃).toMul : H) = ⁅s ((β u₁ u₂).toMul : G), s g₃⁆ := by
          change ((pairQ (β u₁ u₂).toMul u₃.toMul : Subgroup.center H) : H) = _; rw [← hg₃]; rfl
        rw [hpair_eq, hβ_eq]; exact hinv_left (s g₃) (by rw [hs, map_commutatorElement, hs, hs])
    have hhw := commutatorElement_commutatorElement_conj_mul (s ga) (s gb) (s gc)
    have hconj (a₁ a₂ : H) : a₁ * a₂ * a₁⁻¹ = ⁅a₁, a₂⁆ * a₂ := by rw [commutatorElement_def]; group
    rw [hconj (s gb) (s gc), hconj (s gc) (s ga), hconj (s ga) (s gb),
      hstep (s ga) (s gb) (s gc) (hK₂_lift ga gb), hstep (s gb) (s gc) (s ga) (hK₂_lift gb gc),
      hstep (s gc) (s ga) (s gb) (hK₂_lift gc ga)] at hhw
    apply Additive.toMul.injective; apply Subtype.ext; apply Subtype.ext
    rw [toMul_add, toMul_add, toMul_zero, OneMemClass.coe_one, Subgroup.coe_mul, Subgroup.coe_mul,
      Subgroup.coe_mul, Subgroup.coe_mul, heval hga hgb hgc, heval hgb hgc hga, heval hgc hga hgb]
    exact hhw
  let ℒ : Submodule (ZMod p) (Additive ↥(Subgroup.center G) →ₗ[ZMod p]
      Module.Dual (ZMod p) (Additive (G ⧸ Subgroup.center G))) :=
    { carrier := {T | ∀ a b c : Additive (G ⧸ Subgroup.center G),
        T (β a b) c + T (β b c) a + T (β c a) b = 0}
      zero_mem' := fun _ _ _ ↦ by simp
      add_mem' := fun {T₁ T₂} h₁ h₂ a b c ↦ by
        simp only [LinearMap.add_apply]
        rw [show (T₁ (β a b) c + T₂ (β a b) c) + (T₁ (β b c) a + T₂ (β b c) a) +
              (T₁ (β c a) b + T₂ (β c a) b) =
            (T₁ (β a b) c + T₁ (β b c) a + T₁ (β c a) b) +
              (T₂ (β a b) c + T₂ (β b c) a + T₂ (β c a) b) by ring,
          h₁ a b c, h₂ a b c, add_zero]
      smul_mem' := fun r {T} hT a b c ↦ by
        simp only [LinearMap.smul_apply, smul_eq_mul]
        rw [← mul_add, ← mul_add, hT a b c, mul_zero] }
  have hL : ∀ w : Additive ↥(Subgroup.center G), (∀ T ∈ ℒ, T w = 0) → w = 0 := fun w hw ↦ by
    refine hpair_nondeg w fun v ↦ by_contra fun hne ↦ ?_
    obtain ⟨φ₀, hφ₀⟩ := TauCeti.exists_addMonoidHom_zmod_apply_ne_zero
      (ZModModule.char_nsmul_eq_zero p) hne
    let φ : Additive ↥U_mul →ₗ[ZMod p] ZMod p := φ₀.toZModLinearMap p
    let T : Additive ↥(Subgroup.center G) →ₗ[ZMod p]
        Module.Dual (ZMod p) (Additive (G ⧸ Subgroup.center G)) :=
      { toFun := fun w' ↦ φ.comp (pair w'), map_add' := fun _ _ ↦ by ext _; simp
        map_smul' := fun _ _ ↦ by ext _; simp }
    exact hφ₀ (DFunLike.congr_fun (hw T fun a b c ↦ by
      change φ (pair (β a b) c) + φ (pair (β b c) a) + φ (pair (β c a) b) = 0
      rw [← map_add, ← map_add, hpair_jac a b c, map_zero]) v)
  exact not_exists_jacobi_linear_of_finrank hd hW β hAlt hSep ℒ (fun _ hT ↦ hT) hL

end MazurNonCapable

end IsSpecialPGroup

section Witnesses

/-- $D_8$ (`DihedralGroup 4`) is a special $2$-group. -/
theorem isSpecialPGroup_two_dihedralGroup_four : IsSpecialPGroup 2 (DihedralGroup 4) :=
  isExtraspecialPGroup_two_dihedralGroup_four.isSpecialPGroup

private def dihedralEightToFourHom : DihedralGroup 8 →* DihedralGroup 4 where
  toFun
    | .r i => .r (ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4) i)
    | .sr i => .sr (ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4) i)
  map_one' := by rw [DihedralGroup.one_def]; simp
  map_mul' := by rintro (i | i) (j | j) <;> simp [DihedralGroup.r_mul_r,
    DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]

/-- $D_8$ (`DihedralGroup 4`) is capable, realized as $D_{16} / Z(D_{16})$. -/
theorem isCapable_dihedralGroup_four : Group.IsCapable (DihedralGroup 4) := by
  have hsurj : Function.Surjective dihedralEightToFourHom := by
    rintro (i | i) <;> [exact ⟨.r i.val, by fin_cases i <;> decide⟩;
      exact ⟨.sr i.val, by fin_cases i <;> decide⟩]
  have hker : dihedralEightToFourHom.ker = Subgroup.center (DihedralGroup 8) := by
    ext g; rw [MonoidHom.mem_ker, Subgroup.mem_center_iff]; revert g; decide
  exact ⟨DihedralGroup 8, inferInstance, ⟨((QuotientGroup.quotientMulEquivOfEq hker).symm.trans
    (QuotientGroup.quotientKerEquivOfSurjective dihedralEightToFourHom hsurj))⟩⟩

/-- $|Z(D_8)| = 2$. -/
theorem natCard_center_dihedralGroup_four : Nat.card ↥(Subgroup.center (DihedralGroup 4)) = 2 :=
  (isExtraspecialPGroup_iff.mp isExtraspecialPGroup_two_dihedralGroup_four).2.2.2

/-- The Heisenberg group over $\mathbb{Z}/3\mathbb{Z}$ is a special $3$-group. -/
theorem isSpecialPGroup_heisenbergGroup_zmod_three :
    IsSpecialPGroup 3 (TauCeti.HeisenbergGroup (ZMod 3)) :=
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  isExtraspecialPGroup_heisenbergGroup_zmod.isSpecialPGroup

/-- $|\mathrm{Heis}_3(\mathbb{Z}/3\mathbb{Z})| = 3^3$. -/
theorem natCard_heisenbergGroup_zmod_three :
    Nat.card (TauCeti.HeisenbergGroup (ZMod 3)) = 3 ^ 3 := by
  rw [TauCeti.HeisenbergGroup.card_eq, Nat.card_zmod]

/-- $D_{16}$ (`DihedralGroup 8`) is not a special $2$-group (sharpness: nilpotency class $3$). -/
theorem not_isSpecialPGroup_two_dihedralGroup_eight : ¬ IsSpecialPGroup 2 (DihedralGroup 8) :=
  fun h ↦ absurd (Subgroup.mem_center_iff.mp
    (h.commutator_eq_center_of_not_isMulCommutative not_isMulCommutative_dihedralGroup_eight ▸
      (_root_.commutator_def (DihedralGroup 8) ▸ Subgroup.commutator_mem_commutator
        (Subgroup.mem_top (DihedralGroup.r 1)) (Subgroup.mem_top (DihedralGroup.sr 0))))
    (DihedralGroup.sr 0)) (by decide)

/-- For every prime $p$, there exists a finite nontrivial noncommutative special $p$-group $G$
with $|Z(G)| = p^3$, $|G| = p^{13}$, and $\neg \mathrm{IsCapable}(G)$. -/
theorem exists_isSpecialPGroup_not_isCapable_rank_three (p : ℕ) [Fact p.Prime] :
    ∃ (G : Type) (_ : Group G) (_ : Finite G), IsSpecialPGroup p G ∧
      ¬ IsMulCommutative G ∧ Nontrivial G ∧
      Nat.card ↥(Subgroup.center G) = p ^ 3 ∧ p ^ 13 ≤ Nat.card G ∧ ¬ Group.IsCapable G := by
  let H := TauCeti.HeisenbergGroup (ZMod p)
  have hH : IsExtraspecialPGroup p H := isExtraspecialPGroup_heisenbergGroup_zmod
  let E := Group.CentralProduct (le_refl (Subgroup.center H)) (le_refl (Subgroup.center H))
    (MulEquiv.refl ↥(Subgroup.center H))
  have hE : IsExtraspecialPGroup p E := Group.CentralProduct.isExtraspecialPGroup hH hH (.refl _)
  have hE_card : Nat.card E = p ^ 5 := by
    rw [Group.CentralProduct.natCard_of_isExtraspecialPGroup hH (.refl _),
      TauCeti.HeisenbergGroup.card_eq, Nat.card_zmod,
      show p ^ 3 * p ^ 3 = p * p ^ 5 by ring, Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos]
  have hEE_nc : ¬ IsMulCommutative (E × E) := fun h ↦ hE.not_isMulCommutative <|
    ⟨⟨fun a b ↦ congrArg Prod.fst (@mul_comm' (E × E) _ h (a, 1) (b, 1))⟩⟩
  have hG_nc : ¬ IsMulCommutative ((E × E) × H) := fun h ↦ hH.not_isMulCommutative <|
    ⟨⟨fun a b ↦ congrArg Prod.snd (@mul_comm' ((E × E) × H) _ h ((1, 1), a) ((1, 1), b))⟩⟩
  have hG_sp : IsSpecialPGroup p ((E × E) × H) :=
    IsSpecialPGroup.prod (IsSpecialPGroup.prod hE.isSpecialPGroup hE.not_isMulCommutative
      hE.isSpecialPGroup hE.not_isMulCommutative) hEE_nc hH.isSpecialPGroup hH.not_isMulCommutative
  have hG_Z : Nat.card ↥(Subgroup.center ((E × E) × H)) = p ^ 3 := by
    rw [Subgroup.center_prod, Subgroup.center_prod,
      Nat.card_congr (Subgroup.prodEquiv ((Subgroup.center E).prod (Subgroup.center E))
        (Subgroup.center H)).toEquiv, Nat.card_prod,
      Nat.card_congr (Subgroup.prodEquiv (Subgroup.center E) (Subgroup.center E)).toEquiv,
      Nat.card_prod, (isExtraspecialPGroup_iff.mp hE).2.2.2,
      (isExtraspecialPGroup_iff.mp hH).2.2.2]; ring
  have hG_card : Nat.card ((E × E) × H) = p ^ 13 := by
    rw [Nat.card_prod, Nat.card_prod, hE_card, TauCeti.HeisenbergGroup.card_eq, Nat.card_zmod]; ring
  have _ : Nontrivial ((E × E) × H) := Finite.one_lt_card_iff_nontrivial.mp <| by
    rw [hG_card]; exact one_lt_pow₀ (Fact.out : p.Prime).one_lt (by decide)
  exact ⟨(E × E) × H, inferInstance, inferInstance, hG_sp, hG_nc, inferInstance, hG_Z,
    hG_card.ge, hG_sp.not_isCapable_of_natCard_center_eq_cube hG_nc hG_Z hG_card.ge⟩

end Witnesses
