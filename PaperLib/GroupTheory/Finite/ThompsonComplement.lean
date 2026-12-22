module

public import PaperLib.GroupTheory.Finite.ThompsonSubgroup
public import PaperLib.GroupTheory.Finite.UpperPSeries
public import PaperLib.GroupTheory.Finite.CoprimeComplement
public import PaperLib.GroupTheory.Finite.PCoreCentralizer

import PaperLib.GroupTheory.Finite.Carter
import PaperLib.GroupTheory.Finite.FocalComplement
import PaperLib.GroupTheory.Finite.PiNilpotent
import Mathlib.GroupTheory.SchurZassenhaus
import TauCeti.GroupTheory.Complement.Local
import TauCeti.GroupTheory.Perm.FinFour.Alternating
import TauCeti.GroupTheory.Solvable.Basic
import TauCeti.GroupTheory.Solvable.Composition.Length
import TauCeti.GroupTheory.Solvable.Composition.Series
import TauCeti.GroupTheory.Solvable.DerivedLength
import TauCeti.GroupTheory.Solvable.Radical

/-!
# Thompson's Normal $p$-Complement and Odd Nilpotent Maximal Subgroup Theorems

This module establishes **Thompson's 1964 normal $p$-complement theorem** and **Thompson's odd
nilpotent maximal subgroup solvability theorem** by mutual strong induction on $|G|$ in Lean under
standard Lean axioms, building on `CoprimeComplement` and `PCoreCentralizer`, and provides
concrete `[Nontrivial]` positive ($A_4$ at $p = 3$) and odd-prime sharpness ($\mathrm{Sym}(4)$ at
$p = 2$) witnesses.

## Main declarations

- `Group.isPNilpotent_of_isPNilpotent_centralizer_center_and_normalizer_thompsonSubgroup`,
  `Group.isPNilpotent_iff_isPNilpotent_centralizer_center_and_normalizer_thompsonSubgroup`:
  Thompson's normal $p$-complement theorem at odd primes $p \ge 3$.
- `Group.isSolvable_of_isCoatom_of_isNilpotent_of_odd_natCard`: every finite group possessing a
  nilpotent maximal subgroup of odd order is solvable.
- `Group.thompson_three_witness_alternatingGroup_fin_four`,
  `Group.thompson_two_sharpness_perm_fin_four`: concrete `[Nontrivial]` positive and sharpness
  witnesses on $A_4$ and $\mathrm{Sym}(4)$.

## References

* Jiangtao Shi, Fanjie Xu, Na Li, *On an extension of Shlyk's theorem*, arXiv:2506.02885 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open scoped commutatorElement Pointwise IsMulCommutative

/-! ### 1. Mutual strong induction predicates and local transport helpers -/

section ThompsonMutualInduction

universe u

private def ThompsonHypI (G : Type u) [Group G] : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Odd p → ∀ (P : Sylow p G),
    Group.IsPNilpotent p ↥(Subgroup.centralizer
      (((Subgroup.center P).map (P : Subgroup G).subtype : Subgroup G) : Set G)) →
    Group.IsPNilpotent p ↥(Subgroup.normalizer
      (((Subgroup.thompsonSubgroup' P).map (P : Subgroup G).subtype : Subgroup G) : Set G)) →
    Group.IsPNilpotent p G

private def ThompsonHypII (G : Type u) [Group G] : Prop :=
  ∀ {M : Subgroup G}, IsCoatom M → Group.IsNilpotent M → Odd (Nat.card M) →
    Group.IsSolvable G

private lemma natCard_lt_of_ne_top {G : Type*} [Group G] [Finite G] {H : Subgroup G}
    (hH : H ≠ ⊤) : Nat.card H < Nat.card G :=
  (Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr hH)).trans_eq Subgroup.card_top

private lemma natCard_quotient_lt_of_ne_bot {G : Type*} [Group G] [Finite G]
    (M : Subgroup G) (hM : M ≠ ⊥) : Nat.card (G ⧸ M) < Nat.card G := by
  rw [← M.index_eq_card, ← M.index_mul_card]
  exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
    (M.one_lt_card_iff_ne_bot.mpr hM)

private lemma le_normalizer_inf_of_normal_right {G : Type*} [Group G] (K L : Subgroup G)
    [L.Normal] : K ≤ Subgroup.normalizer ((K ⊓ L : Subgroup G) : Set G) := fun k hk ↦ by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq, Subgroup.map_inf _ _ _ (MulAut.conj k).injective,
    Subgroup.mem_normalizer_iff_map_conj_eq.mp (Subgroup.le_normalizer hk),
    Subgroup.mem_normalizer_iff_map_conj_eq.mp
      (Subgroup.le_normalizer_of_normal (Subgroup.mem_top k))]

private lemma le_normalizer_sup_of_normal_right {G : Type*} [Group G] (K L : Subgroup G)
    [L.Normal] :
    Subgroup.normalizer (K : Set G) ≤ Subgroup.normalizer ((K ⊔ L : Subgroup G) : Set G) :=
  fun g hg ↦ by
    change g ∈ Subgroup.normalizer K at hg; rw [Subgroup.mem_normalizer_iff_map_conj_eq] at hg ⊢
    rw [Subgroup.map_sup, hg,
      Subgroup.mem_normalizer_iff_map_conj_eq.mp
        (Subgroup.le_normalizer_of_normal (Subgroup.mem_top g))]

private lemma map_center_mulEquiv {A B : Type*} [Group A] [Group B] (e : A ≃* B) :
    (Subgroup.center A).map (e : A →* B) = Subgroup.center B := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; refine Subgroup.mem_center_iff.mpr fun b ↦ ?_
    obtain ⟨a, rfl⟩ := e.surjective b; change e a * e x = e x * e a
    rw [← map_mul, Subgroup.mem_center_iff.mp hx a, map_mul]
  · intro hy; exact ⟨e.symm y, Subgroup.mem_center_iff.mpr fun a ↦ e.injective
      (by rw [map_mul, map_mul, e.apply_symm_apply, Subgroup.mem_center_iff.mp hy (e a)]),
      e.apply_symm_apply y⟩

private lemma map_center_eq_of_comp {G G' : Type*} [Group G] [Group G'] {A : Subgroup G}
    {B : Subgroup G'} (e : A ≃* B) {φ : G →* G'}
    (hcomp : B.subtype.comp (e : A →* B) = φ.comp A.subtype) :
    (Subgroup.center B).map B.subtype = ((Subgroup.center A).map A.subtype).map φ := by
  rw [← map_center_mulEquiv e, Subgroup.map_map, hcomp, ← Subgroup.map_map]

private lemma map_thompsonSubgroup_eq_of_comp {G G' : Type*} [Group G] [Group G']
    {A : Subgroup G} {B : Subgroup G'} (e : A ≃* B) {φ : G →* G'}
    (hcomp : B.subtype.comp (e : A →* B) = φ.comp A.subtype) :
    (Subgroup.thompsonSubgroup' B).map B.subtype =
      ((Subgroup.thompsonSubgroup' A).map A.subtype).map φ := by
  rw [← e.map_thompsonSubgroup, Subgroup.map_map, hcomp, ← Subgroup.map_map]

private lemma prime_dvd_natCard_of_isPGroup_ne_bot {p : ℕ} [hp : Fact p.Prime] {G : Type*}
    [Group G] [Finite G] {H : Subgroup G} (hHp : IsPGroup p H) (hH : H ≠ ⊥) : p ∣ Nat.card H := by
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hHp
  rcases m with _ | m
  · exact absurd (by rw [hm, pow_zero]) (H.one_lt_card_iff_ne_bot.mpr hH).ne'
  · exact hm ▸ dvd_pow_self p (Nat.succ_ne_zero m)

private lemma sylow_ne_bot_of_prime_dvd {p : ℕ} [hp : Fact p.Prime] {M : Type*} [Group M]
    [Finite M] (S : Sylow p M) (hdvd : p ∣ Nat.card M) : (S : Subgroup M) ≠ ⊥ := fun hbot ↦ by
  have h1 : Nat.card (S : Subgroup M) = 1 := by rw [hbot, Subgroup.card_bot]
  rw [S.card_eq_multiplicity] at h1
  have := Nat.one_lt_pow
    (hp.out.factorization_pos_of_dvd Nat.card_pos.ne' hdvd).ne' hp.out.one_lt
  omega

private lemma map_equiv_centralizer_eq {G N : Type*} [Group G] [Group N] (H : Subgroup G)
    (f : G ≃* N) :
    (Subgroup.centralizer (H : Set G)).map f.toMonoidHom =
      Subgroup.centralizer ((H.map f.toMonoidHom : Subgroup N) : Set N) := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; refine Subgroup.mem_centralizer_iff.mpr ?_
    rintro _ ⟨h, hh, rfl⟩
    simpa [map_mul] using congrArg f (Subgroup.mem_centralizer_iff.mp hx h hh)
  · intro hy; exact ⟨f.symm y, Subgroup.mem_centralizer_iff.mpr fun h hh ↦ f.injective (by
      simpa [map_mul] using Subgroup.mem_centralizer_iff.mp hy (f h)
        (Subgroup.mem_map_of_mem _ hh)), f.apply_symm_apply y⟩

private lemma centralizer_eq_subgroupOf_map_subtype {G : Type*} [Group G] (L : Subgroup G)
    (H : Subgroup L) :
    Subgroup.centralizer (H : Set L) =
      (Subgroup.centralizer ((H.map L.subtype : Subgroup G) : Set G)).subgroupOf L := by
  ext x; simp only [Subgroup.mem_centralizer_iff, Subgroup.mem_subgroupOf, SetLike.mem_coe]
  refine ⟨fun hx g hg ↦ ?_, fun hx h hh ↦ Subtype.ext (hx h.val (Subgroup.mem_map_of_mem _ hh))⟩
  obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.mp hg; exact congrArg Subtype.val (hx h hh)

private lemma normalizer_eq_subgroupOf_map_subtype {G : Type*} [Group G] (L : Subgroup G)
    (H : Subgroup L) :
    Subgroup.normalizer (H : Set L) =
      (Subgroup.normalizer ((H.map L.subtype : Subgroup G) : Set G)).subgroupOf L := by
  ext x; change x ∈ Subgroup.normalizer H ↔ (x : G) ∈ Subgroup.normalizer (H.map L.subtype)
  rw [Subgroup.mem_normalizer_iff_map_conj_eq, Subgroup.mem_normalizer_iff_map_conj_eq]
  have hcomp : (MulAut.conj (x : G) : G →* G).comp L.subtype =
      L.subtype.comp (MulAut.conj x : L →* L) := by ext; rfl
  rw [Subgroup.map_map, hcomp, ← Subgroup.map_map]
  exact (Subgroup.map_injective L.subtype_injective).eq_iff.symm

private lemma isPNilpotent_subgroupOf_swap {p : ℕ} {G : Type*} [Group G] [Finite G]
    {K L : Subgroup G} (hK : Group.IsPNilpotent p K) : Group.IsPNilpotent p ↥(K.subgroupOf L) :=
  let e : ↥(L.subgroupOf K) ≃* ↥(K.subgroupOf L) :=
    { toFun := fun x ↦ ⟨⟨x.val.val, x.property⟩, x.val.property⟩, invFun :=
        fun y ↦ ⟨⟨y.val.val, y.property⟩, y.val.property⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
  e.isPNilpotent_congr.mp (hK.subgroup _)

private lemma isPNilpotent_centralizer_of_map_subtype {p : ℕ} {G : Type*} [Group G] [Finite G]
    (L : Subgroup G) (H : Subgroup L)
    (h : Group.IsPNilpotent p ↥(Subgroup.centralizer ((H.map L.subtype : Subgroup G) : Set G))) :
    Group.IsPNilpotent p ↥(Subgroup.centralizer (H : Set L)) :=
  (MulEquiv.subgroupCongr (centralizer_eq_subgroupOf_map_subtype L H)).isPNilpotent_congr.mpr
    (isPNilpotent_subgroupOf_swap h)

private lemma isPNilpotent_normalizer_of_map_subtype {p : ℕ} {G : Type*} [Group G] [Finite G]
    (L : Subgroup G) (H : Subgroup L)
    (h : Group.IsPNilpotent p ↥(Subgroup.normalizer ((H.map L.subtype : Subgroup G) : Set G))) :
    Group.IsPNilpotent p ↥(Subgroup.normalizer (H : Set L)) :=
  (MulEquiv.subgroupCongr (normalizer_eq_subgroupOf_map_subtype L H)).isPNilpotent_congr.mpr
    (isPNilpotent_subgroupOf_swap h)

private lemma isPNilpotent_map_of_eq {p : ℕ} {G Gbar : Type*} [Group G] [Group Gbar]
    (π : G →* Gbar) {H : Subgroup G} {K : Subgroup Gbar} (heq : H.map π = K)
    (hH : Group.IsPNilpotent p H) : Group.IsPNilpotent p K := by
  subst heq; exact hH.of_surjective ((π.comp H.subtype).codRestrict (H.map π) fun x ↦
    Subgroup.mem_map_of_mem π x.property) fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩

private lemma isPGroup_quotient_subgroupOf_of_le {p : ℕ} {G : Type*} [Group G]
    {C : Subgroup G} [C.Normal] (hGC : IsPGroup p (G ⧸ C)) (N : Subgroup G)
    {K : Subgroup N} [K.Normal] (hCK : C.subgroupOf N ≤ K) : IsPGroup p (N ⧸ K) := by
  let φ : N →* G ⧸ C := (QuotientGroup.mk' C).comp N.subtype
  exact ((hGC.to_subgroup φ.range).of_equiv
    (QuotientGroup.quotientKerEquivRange φ).symm).of_surjective
    (QuotientGroup.map φ.ker K (MonoidHom.id N) fun x hx ↦
      hCK ((QuotientGroup.eq_one_iff (x : G)).mp hx))
    fun q ↦ by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective K q; exact ⟨QuotientGroup.mk' φ.ker x, rfl⟩

private lemma le_normalizer_map_subtype_of_normal {G : Type*} [Group G] (M : Subgroup G)
    (H : Subgroup M) [hH : H.Normal] :
    M ≤ Subgroup.normalizer ((H.map M.subtype : Subgroup G) : Set G) := fun m hm g ↦ by
  let mM : M := ⟨m, hm⟩; constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨mM * x * mM⁻¹, hH.conj_mem x hx mM, rfl⟩
  · rintro ⟨y, hy, hy_eq⟩
    have hy' : mM⁻¹ * y * mM ∈ H := by simpa only [inv_inv] using hH.conj_mem y hy mM⁻¹
    refine ⟨mM⁻¹ * y * mM, hy', ?_⟩
    change m⁻¹ * (y : G) * m = g; change (y : G) = m * g * m⁻¹ at hy_eq; rw [hy_eq]; group

private lemma normalizer_le_normalizer_map_subtype_of_characteristic {G : Type*} [Group G]
    (K : Subgroup G) (C : Subgroup K) [hC : C.Characteristic] :
    Subgroup.normalizer (K : Set G) ≤
      Subgroup.normalizer ((C.map K.subtype : Subgroup G) : Set G) := fun g hg ↦ by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq] at hg ⊢
  let φ : MulAut K := ((MulAut.conj g).subgroupMap K).trans (MulEquiv.subgroupCongr hg)
  have hfix : C.map φ.toMonoidHom = C := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← hC.fixed φ.symm]; change φ.symm (φ x) ∈ C; rwa [φ.symm_apply_apply]
    · intro hy; refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
      have h' : φ (φ.symm y) ∈ C := by rwa [φ.apply_symm_apply]
      change φ.symm y ∈ C.comap φ.toMonoidHom at h'; rwa [hC.fixed φ] at h'
  have hcomp : (MulAut.conj g : G →* G).comp K.subtype = K.subtype.comp φ.toMonoidHom := by
    ext; rfl
  rw [Subgroup.map_map, hcomp, ← Subgroup.map_map, hfix]

private lemma exists_conj_sylow_normalizer_inf_eq {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite G] (P : Sylow p G) (H₀ : Subgroup G) (hH₀_p : IsPGroup p H₀) :
    ∃ (g : G)
      (S : Sylow p ↥(Subgroup.normalizer ((H₀.map (MulAut.conj g : G →* G)) : Set G))),
      (S : Subgroup ↥(Subgroup.normalizer ((H₀.map (MulAut.conj g : G →* G)) : Set G))).map
          (Subgroup.normalizer ((H₀.map (MulAut.conj g : G →* G)) : Set G)).subtype =
        (P : Subgroup G) ⊓ Subgroup.normalizer ((H₀.map (MulAut.conj g : G →* G)) : Set G) ∧
      H₀.map (MulAut.conj g : G →* G) ≤ (P : Subgroup G) ∧
      Nat.card ↥(Subgroup.normalizer ((H₀.map (MulAut.conj g : G →* G)) : Set G)) =
        Nat.card ↥(Subgroup.normalizer (H₀ : Set G)) := by
  let N₀ := Subgroup.normalizer (H₀ : Set G); obtain ⟨S₀⟩ : Nonempty (Sylow p N₀) := inferInstance
  have : (H₀.subgroupOf N₀).Normal := Subgroup.normal_in_normalizer
  have hH₀_le_S₀ : H₀.subgroupOf N₀ ≤ S₀ :=
    (hH₀_p.of_equiv (Subgroup.subgroupOfEquivOfLe Subgroup.le_normalizer).symm).le_sylow_of_normal
      S₀
  let Q₀ : Subgroup G := (S₀ : Subgroup N₀).map N₀.subtype
  obtain ⟨R, hQ₀R⟩ := (S₀.isPGroup.map N₀.subtype).exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G R P
  have hgP : Q₀.map (MulAut.conj g : G →* G) ≤ (P : Subgroup G) :=
    (Subgroup.map_mono hQ₀R).trans_eq (congrArg Sylow.toSubgroup hg)
  let N := Subgroup.normalizer ((H₀.map (MulAut.conj g : G →* G)) : Set G)
  let e_g : N₀ ≃* N := ((MulAut.conj g).subgroupMap N₀).trans
    (MulEquiv.subgroupCongr (Subgroup.map_equiv_normalizer_eq H₀ (MulAut.conj g)))
  let S : Sylow p N := S₀.mapSurjective (f := e_g.toMonoidHom) e_g.surjective
  have hS_map : (S : Subgroup N).map N.subtype = Q₀.map (MulAut.conj g : G →* G) := by
    rw [Sylow.coe_mapSurjective e_g.surjective S₀, Subgroup.map_map, Subgroup.map_map]; congr 1
  have hS_eq_PN : (S : Subgroup N) = ((P : Subgroup G) ⊓ N).subgroupOf N :=
    S.maximal_isPGroup.eq_of_le ((P.isPGroup.to_le inf_le_left).of_equiv
      (Subgroup.subgroupOfEquivOfLe inf_le_right).symm) fun x hx ↦
        (le_inf (hS_map ▸ hgP) (Subgroup.map_subtype_le _)) (Subgroup.mem_map_of_mem _ hx)
  exact ⟨g, S, by rw [hS_eq_PN, Subgroup.map_subgroupOf_eq_of_le inf_le_right],
    (Subgroup.map_mono ((Subgroup.map_subgroupOf_eq_of_le Subgroup.le_normalizer).symm.le.trans
      (Subgroup.map_mono (f := N₀.subtype) hH₀_le_S₀))).trans hgP,
    Nat.card_congr e_g.symm.toEquiv⟩

private lemma factorization_lt_of_sylow_lt {p : ℕ} [hp : Fact p.Prime] {G : Type*} [Group G]
    [Finite G] {N T X : Subgroup G} (S : Sylow p N) (hTp : IsPGroup p T) (hTX : T ≤ X)
    (hlt : Nat.card S < Nat.card T) :
    (Nat.card N).factorization p < (Nat.card X).factorization p := by
  obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp hTp
  have hp_lt : p ^ (Nat.card N).factorization p < p ^ b := by rwa [← S.card_eq_multiplicity, ← hb]
  exact ((Nat.pow_lt_pow_iff_right hp.out.one_lt).mp hp_lt).trans_le
    ((hp.out.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp (hb ▸ Subgroup.card_dvd_of_le hTX))

private lemma isComplement'_map_of_normal_sup_eq_top {G : Type*} [Group G] (N NG : Subgroup G)
    [N.Normal] (hsup : N ⊔ NG = ⊤) (M₁' : Subgroup NG)
    (hcomp : (N.subgroupOf NG).IsComplement' M₁') : N.IsComplement' (M₁'.map NG.subtype) := by
  rw [← Subgroup.isLocalComplement_top_iff]
  refine ⟨eq_bot_iff.mpr fun x ⟨hxN, hxM₁⟩ ↦ ?_,
      eq_top_iff.mpr (hsup ▸ sup_le le_sup_left fun x hx ↦ ?_)⟩
  · obtain ⟨u, huM₁', rfl⟩ := Subgroup.mem_map.mp hxM₁
    simp [Subgroup.disjoint_def.mp hcomp.disjoint hxN huM₁']
  · have : (N.subgroupOf NG).Normal := Subgroup.normal_subgroupOf
    obtain ⟨a, ha, b, hb, hab⟩ :=
      Subgroup.mem_sup_of_normal_left.mp (hcomp.sup_eq_top ▸ Subgroup.mem_top (⟨x, hx⟩ : NG))
    rw [show x = (a : G) * (b : G) from (congrArg Subtype.val hab).symm]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ha)
      (Subgroup.mem_sup_right (Subgroup.mem_map_of_mem _ hb))

/-! ### 2. Inductive step for Thompson's normal $p$-complement theorem -/

private lemma step1_proper_overgroup_isPNilpotent {G : Type u} [Group G] [Finite G]
    (ihI : ∀ (H : Type u) [Group H] [Finite H], Nat.card H < Nat.card G → ThompsonHypI H)
    {p : ℕ} [Fact p.Prime] (hodd : Odd p) (P : Sylow p G)
    (hCZ : Group.IsPNilpotent p ↥(Subgroup.centralizer
      (((Subgroup.center P).map (P : Subgroup G).subtype : Subgroup G) : Set G)))
    (hNJ : Group.IsPNilpotent p ↥(Subgroup.normalizer
      (((Subgroup.thompsonSubgroup' P).map (P : Subgroup G).subtype : Subgroup G) : Set G)))
    {L : Subgroup G} (hPL : (P : Subgroup G) ≤ L) (hL_ne : L ≠ ⊤) :
    Group.IsPNilpotent p L := by
  let PL : Sylow p L := P.subtype hPL
  let eP : P ≃* PL := (Subgroup.subgroupOfEquivOfLe hPL).symm.trans
    (MulEquiv.subgroupCongr (P.coe_subtype hPL).symm)
  have hcomp : (P : Subgroup G).subtype.comp (eP.symm : PL →* P) =
      L.subtype.comp (PL : Subgroup L).subtype := by ext x; rfl
  exact ihI L (natCard_lt_of_ne_top hL_ne) p hodd PL
    (isPNilpotent_centralizer_of_map_subtype L _ (map_center_eq_of_comp eP.symm hcomp ▸ hCZ))
    (isPNilpotent_normalizer_of_map_subtype L _
      (map_thompsonSubgroup_eq_of_comp eP.symm hcomp ▸ hNJ))

private lemma step1_piCore_compl_eq_bot {G : Type u} [Group G] [Finite G]
    (ihI : ∀ (H : Type u) [Group H] [Finite H], Nat.card H < Nat.card G → ThompsonHypI H)
    {p : ℕ} [Fact p.Prime] (hodd : Odd p) (P : Sylow p G)
    (hCZ : Group.IsPNilpotent p ↥(Subgroup.centralizer
      (((Subgroup.center P).map (P : Subgroup G).subtype : Subgroup G) : Set G)))
    (hNJ : Group.IsPNilpotent p ↥(Subgroup.normalizer
      (((Subgroup.thompsonSubgroup' P).map (P : Subgroup G).subtype : Subgroup G) : Set G)))
    (hnotG : ¬ Group.IsPNilpotent p G) : Subgroup.piCore ({p}ᶜ : Set ℕ) G = ⊥ := by
  let K := Subgroup.piCore ({p}ᶜ : Set ℕ) G; by_contra hK_ne
  let π := QuotientGroup.mk' K; let Gbar := G ⧸ K
  have hK_pi : IsPiGroup ({p}ᶜ : Set ℕ) K := Subgroup.isPiGroup_piCore ({p}ᶜ : Set ℕ) G
  have hdisj : Disjoint (P : Subgroup G) K := IsPiGroup.disjoint_of_disjoint disjoint_compl_right
    (isPiGroup_singleton_iff_isPGroup.mpr P.isPGroup) hK_pi
  let Pbar : Sylow p Gbar := P.mapSurjective (QuotientGroup.mk'_surjective K)
  have hPbar_coe : (Pbar : Subgroup Gbar) = (P : Subgroup G).map π :=
    Sylow.coe_mapSurjective (QuotientGroup.mk'_surjective K) P
  let fP : P →* Pbar := (π.comp (P : Subgroup G).subtype).codRestrict (Pbar : Subgroup Gbar)
    fun x ↦ hPbar_coe ▸ Subgroup.mem_map_of_mem π x.property
  have hfP_bij : Function.Bijective fP := ⟨fun x y hxy ↦ by
    have h1 : π ((x * y⁻¹ : P) : G) = 1 := by
      simpa [fP, map_mul, map_inv] using congrArg Subtype.val (mul_inv_eq_one.mpr hxy)
    exact mul_inv_eq_one.mp (Subtype.ext
      (Subgroup.disjoint_def.mp hdisj (x * y⁻¹).property ((QuotientGroup.eq_one_iff _).mp h1))),
    fun y ↦ by
      have hy : (y : Gbar) ∈ (P : Subgroup G).map π := hPbar_coe ▸ y.property
      obtain ⟨x, hx, hxy⟩ := Subgroup.mem_map.mp hy; exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  let eP : P ≃* Pbar := MulEquiv.ofBijective fP hfP_bij
  have hcomp : (Pbar : Subgroup Gbar).subtype.comp (eP : P →* Pbar) =
      π.comp (P : Subgroup G).subtype := by ext x; rfl
  have hGbar_pnil : Group.IsPNilpotent p Gbar :=
    ihI Gbar (natCard_quotient_lt_of_ne_bot K hK_ne) p hodd Pbar
      (isPNilpotent_map_of_eq π (by
        rw [map_center_eq_of_comp eP hcomp]
        exact (Subgroup.centralizer_map_quotient_of_isPiGroup_compl hK_pi
          (P.isPGroup.to_le (Subgroup.map_subtype_le _))).symm) hCZ)
      (isPNilpotent_map_of_eq π (by
        rw [map_thompsonSubgroup_eq_of_comp eP hcomp]
        exact (Subgroup.normalizer_map_quotient_of_isPiGroup_compl hK_pi
          (P.isPGroup.to_le (Subgroup.map_subtype_le _))).symm) hNJ)
  exact hnotG (Group.isPNilpotent_iff_isPGroup_quotient_piCore.mpr
    (((Group.isPNilpotent_iff_isPGroup_quotient_piCore.mp hGbar_pnil).of_equiv
      (QuotientGroup.quotientMulEquivOfEq
        (Subgroup.piCore_quotient_piCore_eq_bot ({p}ᶜ : Set ℕ) G))).of_equiv
      QuotientGroup.quotientBot))

private lemma step1_maximal_normalizer_contradiction {p : ℕ} [hp : Fact p.Prime]
    {G : Type u} [Group G] [Finite G]
    (ihI : ∀ (H : Type u) [Group H] [Finite H], Nat.card H < Nat.card G → ThompsonHypI H)
    (hodd : Odd p) (P : Sylow p G)
    (hCZ : Group.IsPNilpotent p ↥(Subgroup.centralizer
      (((Subgroup.center P).map (P : Subgroup G).subtype : Subgroup G) : Set G)))
    (hNJ : Group.IsPNilpotent p ↥(Subgroup.normalizer
      (((Subgroup.thompsonSubgroup' P).map (P : Subgroup G).subtype : Subgroup G) : Set G)))
    (H₀ : Subgroup G) (hH₀_p : IsPGroup p H₀)
    (hH₀_not : ¬ Group.IsPNilpotent p ↥(Subgroup.normalizer (H₀ : Set G)))
    (hN_ne_top : ∀ g : G, Subgroup.normalizer ((H₀.map (MulAut.conj g : G →* G)) : Set G) ≠ ⊤)
    (hZ_branch : ∀ (g : G) (SG : Subgroup G)
      (S : Sylow p ↥(Subgroup.normalizer ((H₀.map (MulAut.conj g : G →* G)) : Set G))),
      (S : Subgroup ↥(Subgroup.normalizer ((H₀.map (MulAut.conj g : G →* G)) : Set G))).map
          (Subgroup.normalizer ((H₀.map (MulAut.conj g : G →* G)) : Set G)).subtype =
        (P : Subgroup G) ⊓ Subgroup.normalizer ((H₀.map (MulAut.conj g : G →* G)) : Set G) →
      SG = (P : Subgroup G) ⊓ Subgroup.normalizer ((H₀.map (MulAut.conj g : G →* G)) : Set G) →
      SG < (P : Subgroup G) → H₀.map (MulAut.conj g : G →* G) ≤ (P : Subgroup G) →
      ¬ Group.IsPNilpotent p ↥(Subgroup.normalizer ((H₀.map (MulAut.conj g : G →* G)) : Set G)) →
      (∀ X : Subgroup G, (P : Subgroup G) ⊓ Subgroup.normalizer (SG : Set G) ≤ X →
        (Nat.card ↥(Subgroup.normalizer (H₀ : Set G))).factorization p <
          (Nat.card X).factorization p) →
      Group.IsPNilpotent p
        ↥(Subgroup.normalizer (((Subgroup.center SG).map SG.subtype : Subgroup G) : Set G)) ∧
      Group.IsPNilpotent p ↥(Subgroup.normalizer
        (((Subgroup.thompsonSubgroup' SG).map SG.subtype : Subgroup G) : Set G))) :
    False := by
  obtain ⟨g, S, hS_map, hH_le_P, hcardN_eq⟩ := exists_conj_sylow_normalizer_inf_eq P H₀ hH₀_p
  let N := Subgroup.normalizer ((H₀.map (MulAut.conj g : G →* G)) : Set G)
  let e_g : ↥(Subgroup.normalizer (H₀ : Set G)) ≃* N := ((MulAut.conj g).subgroupMap _).trans
    (MulEquiv.subgroupCongr (Subgroup.map_equiv_normalizer_eq H₀ (MulAut.conj g)))
  have hN_not : ¬ Group.IsPNilpotent p N := fun hpnil ↦ hH₀_not (e_g.isPNilpotent_congr.mpr hpnil)
  let SG : Subgroup G := (P : Subgroup G) ⊓ N
  have hSG_lt_P : SG < (P : Subgroup G) := lt_of_le_of_ne inf_le_left fun heq ↦
    hN_not (step1_proper_overgroup_isPNilpotent ihI hodd P hCZ hNJ (heq ▸ inf_le_right)
      (hN_ne_top g))
  have : Group.IsNilpotent ↥(P : Subgroup G) := P.isPGroup.isNilpotent
  have hcard_lt : ∀ X : Subgroup G, (P : Subgroup G) ⊓ Subgroup.normalizer (SG : Set G) ≤ X →
      (Nat.card ↥(Subgroup.normalizer (H₀ : Set G))).factorization p <
        (Nat.card X).factorization p := fun X hTX ↦ by
    have he : Nat.card S = Nat.card SG := (Nat.card_congr
      (S.toSubgroup.equivMapOfInjective N.subtype N.subtype_injective).toEquiv).trans
      (by rw [hS_map])
    exact hcardN_eq ▸ factorization_lt_of_sylow_lt S (P.isPGroup.to_le inf_le_left) hTX
      (he ▸ Subgroup.card_lt_of_lt (Subgroup.lt_inf_normalizer_of_isNilpotent hSG_lt_P))
  obtain ⟨hNZ_pnil, hNJ_pnil⟩ := hZ_branch g SG S hS_map rfl hSG_lt_P hH_le_P hN_not hcard_lt
  let eS : S ≃* SG := (S.toSubgroup.equivMapOfInjective N.subtype N.subtype_injective).trans
    (MulEquiv.subgroupCongr hS_map)
  have hcompS : SG.subtype.comp (eS : S →* SG) = N.subtype.comp (S : Subgroup N).subtype := by
    ext x; rfl
  exact hN_not (ihI N (natCard_lt_of_ne_top (hN_ne_top g)) p hodd S
    (isPNilpotent_centralizer_of_map_subtype N _ ((map_center_eq_of_comp eS hcompS) ▸
      (Subgroup.subgroupOfEquivOfLe (Subgroup.centralizer_le_normalizer _)).isPNilpotent_congr.mp
        (hNZ_pnil.subgroup ((Subgroup.centralizer _).subgroupOf _))))
    (isPNilpotent_normalizer_of_map_subtype N _
      ((map_thompsonSubgroup_eq_of_comp eS hcompS) ▸ hNJ_pnil)))

private lemma step1_pCore_ne_bot_and_not_thompson_le {p : ℕ} [hp : Fact p.Prime]
    {G : Type u} [Group G] [Finite G]
    (ihI : ∀ (H : Type u) [Group H] [Finite H], Nat.card H < Nat.card G → ThompsonHypI H)
    (hodd : Odd p) (P : Sylow p G)
    (hCZ : Group.IsPNilpotent p ↥(Subgroup.centralizer
      (((Subgroup.center P).map (P : Subgroup G).subtype : Subgroup G) : Set G)))
    (hNJ : Group.IsPNilpotent p ↥(Subgroup.normalizer
      (((Subgroup.thompsonSubgroup' P).map (P : Subgroup G).subtype : Subgroup G) : Set G)))
    (hnotG : ¬ Group.IsPNilpotent p G) :
    Subgroup.pCore p G ≠ ⊥ ∧
      ¬ (Subgroup.thompsonSubgroup' P).map (P : Subgroup G).subtype ≤ Subgroup.pCore p G := by
  classical
  let Bset : Set (Subgroup G) := {H : Subgroup G | IsPGroup p H ∧ H ≠ ⊥ ∧
    ¬ Group.IsPNilpotent p ↥(Subgroup.normalizer (H : Set G))}
  have hBne : Bset.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hnotG (Group.isPNilpotent_of_forall_isPNilpotent_normalizer hp.out fun H hHp hHne ↦ by
      by_contra hnot; exact Set.notMem_empty H (hemp ▸ ⟨hHp, hHne, hnot⟩))
  obtain ⟨H₀, hH₀_fin, hH₀_max⟩ := Finset.exists_max_image (Set.toFinite Bset).toFinset
    (fun K : Subgroup G ↦ (Nat.card ↥(Subgroup.normalizer (K : Set G))).factorization p)
    ((Set.toFinite Bset).toFinset_nonempty.mpr hBne)
  obtain ⟨hH₀_p, hH₀_ne, hH₀_not⟩ : H₀ ∈ Bset := (Set.toFinite Bset).mem_toFinset.mp hH₀_fin
  obtain ⟨g, hg_top⟩ : ∃ g : G,
      Subgroup.normalizer ((H₀.map (MulAut.conj g : G →* G)) : Set G) = ⊤ := by
    by_contra! hne_top
    exact step1_maximal_normalizer_contradiction ihI hodd P hCZ hNJ H₀ hH₀_p hH₀_not hne_top
      fun g SG S _ hSG _ hH_le_P _ hcard_lt ↦ by
        have hSG_ne : SG ≠ ⊥ := ne_bot_of_le_ne_bot (fun hbot ↦
          hH₀_ne ((Subgroup.map_eq_bot_iff_of_injective H₀ (MulAut.conj g).injective).mp hbot))
          (hSG ▸ le_inf hH_le_P Subgroup.le_normalizer)
        have hSG_p : IsPGroup p SG := P.isPGroup.to_le (hSG ▸ inf_le_left)
        have : Nontrivial SG :=
          Finite.one_lt_card_iff_nontrivial.mp (SG.one_lt_card_iff_ne_bot.mpr hSG_ne)
        have : Group.IsNilpotent SG := hSG_p.isNilpotent
        have hchar_pnil : ∀ (C : Subgroup SG) [C.Characteristic], C ≠ ⊥ → Group.IsPNilpotent p
            ↥(Subgroup.normalizer ((C.map SG.subtype : Subgroup G) : Set G)) := fun C _ hC_ne ↦ by
          by_contra hnotC
          exact (hH₀_max _ ((Set.toFinite Bset).mem_toFinset.mpr
            ⟨hSG_p.to_le (Subgroup.map_subtype_le _), fun hbot ↦ hC_ne
              ((Subgroup.map_eq_bot_iff_of_injective _ SG.subtype_injective).mp hbot),
              hnotC⟩)).not_gt (hcard_lt _ (inf_le_right.trans
                (normalizer_le_normalizer_map_subtype_of_characteristic SG C)))
        exact ⟨hchar_pnil (Subgroup.center SG) (Group.IsNilpotent.center_ne_bot SG),
          hchar_pnil (Subgroup.thompsonSubgroup' SG) Subgroup.thompsonSubgroup_ne_bot⟩
  have hH_ne : H₀.map (MulAut.conj g : G →* G) ≠ ⊥ := fun hbot ↦
    hH₀_ne ((Subgroup.map_eq_bot_iff_of_injective H₀ (MulAut.conj g).injective).mp hbot)
  have : (H₀.map (MulAut.conj g : G →* G)).Normal := Subgroup.normalizer_eq_top_iff.mp hg_top
  refine ⟨ne_bot_of_le_ne_bot hH_ne (Subgroup.le_pCore_iff_of_normal.mpr
    (hH₀_p.map (MulAut.conj g : G →* G))), fun hJP_le_Q ↦ ?_⟩
  let Q := Subgroup.pCore p G
  have hQP : Q ≤ (P : Subgroup G) := (Subgroup.isPGroup_pCore p G).le_sylow_of_normal P
  have hJQ_eq : (Subgroup.thompsonSubgroup' Q).map Q.subtype =
      (Subgroup.thompsonSubgroup' P).map (P : Subgroup G).subtype := by
    let eQ : Q.subgroupOf P ≃* Q := Subgroup.subgroupOfEquivOfLe hQP
    have hcompQ : Q.subtype.comp (eQ : Q.subgroupOf P →* Q) =
        (P : Subgroup G).subtype.comp (Q.subgroupOf P).subtype := by ext x; rfl
    rw [← eQ.map_thompsonSubgroup, Subgroup.map_map, hcompQ, ← Subgroup.map_map,
      Subgroup.map_thompsonSubgroup_of_le (G := P) (Q := Q.subgroupOf P) fun x hx ↦
        hJP_le_Q (Subgroup.mem_map_of_mem (P : Subgroup G).subtype hx)]
  have : ((Subgroup.thompsonSubgroup' P).map (P : Subgroup G).subtype).Normal := by
    rw [← hJQ_eq]; exact ConjAct.normal_of_characteristic_of_normal
  exact hnotG ((Subgroup.topEquiv (G := G)).isPNilpotent_congr.mp
    ((MulEquiv.subgroupCongr (Subgroup.normalizer_eq_top_iff.mpr this)).isPNilpotent_congr.mp
      hNJ))

private lemma isPNilpotent_of_sylow_le_center {p : ℕ} [hp : Fact p.Prime] {M : Type*} [Group M]
    [Finite M] (S : Sylow p M) (hS : (S : Subgroup M) ≤ Subgroup.center M) :
    Group.IsPNilpotent p M := by
  refine Group.isPNilpotent_of_sylow_forall_isPGroup_normalizer_quotient_centralizer hp.out
    ⟨S, fun K hKS _ ↦ ?_⟩
  have hCK_top : Subgroup.centralizer (K : Set M) = ⊤ := eq_top_iff.mpr fun m _ ↦
    Subgroup.mem_centralizer_iff.mpr fun k hk ↦ (Subgroup.mem_center_iff.mp (hS (hKS hk)) m).symm
  have : Subsingleton K.normalizerQuotientCentralizer :=
    Subgroup.subsingleton_normalizerQuotientCentralizer_of_normalizer_le_centralizer
      (le_top.trans hCK_top.symm.le)
  exact IsPGroup.of_card (n := 0) (by
    rw [pow_zero]; exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨1⟩⟩)

private lemma isPNilpotent_top_of_eq_top {p : ℕ} {G : Type*} [Group G] {P : Subgroup G}
    (hPp : IsPGroup p P) (hP : P = ⊤) : Group.IsPNilpotent p G :=
  (Subgroup.topEquiv (G := G)).isPNilpotent_congr.mp
    ((MulEquiv.subgroupCongr hP).isPNilpotent_congr.mp hPp.isPNilpotent)

private lemma step1_centralizer_pCore_le {p : ℕ} [hp : Fact p.Prime]
    {G : Type u} [Group G] [Finite G]
    (ihI : ∀ (H : Type u) [Group H] [Finite H], Nat.card H < Nat.card G → ThompsonHypI H)
    (hodd : Odd p) (P : Sylow p G)
    (hCZ : Group.IsPNilpotent p ↥(Subgroup.centralizer
      (((Subgroup.center P).map (P : Subgroup G).subtype : Subgroup G) : Set G)))
    (hNJ : Group.IsPNilpotent p ↥(Subgroup.normalizer
      (((Subgroup.thompsonSubgroup' P).map (P : Subgroup G).subtype : Subgroup G) : Set G)))
    (hnotG : ¬ Group.IsPNilpotent p G) (hOp' : Subgroup.piCore ({p}ᶜ : Set ℕ) G = ⊥) :
    Subgroup.centralizer (Subgroup.pCore p G : Set G) ≤ Subgroup.pCore p G := by
  classical
  let Q := Subgroup.pCore p G; let C := Subgroup.centralizer (Q : Set G)
  have : C.Normal := Subgroup.normal_centralizer
  have hQP : Q ≤ (P : Subgroup G) := (Subgroup.isPGroup_pCore p G).le_sylow_of_normal P
  by_cases hPC_top : (P : Subgroup G) ⊔ C = ⊤
  · exfalso
    have hGC_p : IsPGroup p (G ⧸ C) :=
      (P.isPGroup.map (QuotientGroup.mk' C)).of_equiv ((by
        rw [← Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective C)
          ((P : Subgroup G).map _), Subgroup.comap_map_eq, QuotientGroup.ker_mk', hPC_top,
          Subgroup.map_top, MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective C)] :
          (P : Subgroup G).map (QuotientGroup.mk' C) = ⊤) ▸ Subgroup.topEquiv (G := G ⧸ C))
    obtain ⟨H₀, hH₀P, -, hH₀_not_p⟩ : ∃ H₀ : Subgroup G, H₀ ≤ P ∧ H₀ ≠ ⊥ ∧
        ¬ IsPGroup p H₀.normalizerQuotientCentralizer := by
      by_contra! hall
      exact hnotG (Group.isPNilpotent_of_sylow_forall_isPGroup_normalizer_quotient_centralizer
        hp.out ⟨P, hall⟩)
    have hH₀_not_Q : ¬ H₀ ≤ Q := fun hleQ ↦ hH₀_not_p <|
      isPGroup_quotient_subgroupOf_of_le hGC_p (Subgroup.normalizer (H₀ : Set G))
        (Subgroup.subgroupOf_mono _ (Subgroup.centralizer_le hleQ))
    let Fset : Set (Subgroup G) := {K : Subgroup G | IsPGroup p K ∧ Q < K ∧
      ¬ Group.IsPNilpotent p ↥(Subgroup.normalizer (K : Set G))}
    have hFne : Fset.Nonempty := ⟨H₀ ⊔ Q, P.isPGroup.to_le (sup_le hH₀P hQP),
      lt_of_le_of_ne le_sup_right fun heq ↦ hH₀_not_Q (le_sup_left.trans heq.symm.le),
      fun hpnil ↦ hH₀_not_p <|
        Subgroup.isPGroup_normalizerQuotientCentralizer_of_isPNilpotent_normalizer hp.out
          (P.isPGroup.to_le hH₀P) ((Subgroup.subgroupOfEquivOfLe
            (le_normalizer_sup_of_normal_right H₀ Q)).isPNilpotent_congr.mp
            (hpnil.subgroup ((Subgroup.normalizer (H₀ : Set G)).subgroupOf _)))⟩
    obtain ⟨H₁, hH₁_fin, hH₁_max⟩ := Finset.exists_max_image (Set.toFinite Fset).toFinset
      (fun K : Subgroup G ↦ (Nat.card ↥(Subgroup.normalizer (K : Set G))).factorization p)
      ((Set.toFinite Fset).toFinset_nonempty.mpr hFne)
    obtain ⟨hH₁_p, hQH₁, hH₁_not⟩ : H₁ ∈ Fset := (Set.toFinite Fset).mem_toFinset.mp hH₁_fin
    have hQg_eq : ∀ g : G, Q.map (MulAut.conj g : G →* G) = Q := fun g ↦
      Subgroup.mem_normalizer_iff_map_conj_eq.mp
        (Subgroup.le_normalizer_of_normal (Subgroup.mem_top g))
    have hN_ne_top :
        ∀ g : G, Subgroup.normalizer ((H₁.map (MulAut.conj g : G →* G)) : Set G) ≠ ⊤ :=
      fun g htop ↦ by
        have : (H₁.map (MulAut.conj g : G →* G)).Normal := Subgroup.normalizer_eq_top_iff.mp htop
        have hHQ : H₁.map (MulAut.conj g : G →* G) ≤ Q :=
          Subgroup.le_pCore_iff_of_normal.mpr (hH₁_p.map (MulAut.conj g : G →* G))
        exact hQH₁.not_ge fun x hx ↦ by
          obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp
            (hQg_eq g ▸ hHQ (Subgroup.mem_map_of_mem _ hx))
          exact (MulAut.conj g).injective hyx ▸ hy
    exact step1_maximal_normalizer_contradiction ihI hodd P hCZ hNJ H₁ hH₁_p hH₁_not hN_ne_top
      fun g SG S hS_map hSG _ hH_le_P hN_not hcard_lt ↦ by
        let H : Subgroup G := H₁.map (MulAut.conj g : G →* G)
        let N := Subgroup.normalizer (H : Set G)
        have hQH : Q < H := lt_of_le_of_ne (hQg_eq g ▸ Subgroup.map_mono hQH₁.le) fun heq ↦
          hQH₁.ne (Subgroup.map_injective (MulAut.conj g).injective ((hQg_eq g).trans heq))
        have hQ_le_SG : Q ≤ SG := hSG ▸ le_inf hQP (hQH.le.trans Subgroup.le_normalizer)
        let ZSG : Subgroup G := (Subgroup.center SG).map SG.subtype
        have hZSG_not_Q : ¬ ZSG ≤ Q := fun hZSG_Q ↦ by
          have hZP_le_ZSG : (Subgroup.center P).map (P : Subgroup G).subtype ≤ ZSG := by
            rintro _ ⟨z, hz, rfl⟩
            have hzN : (z : G) ∈ N := Subgroup.centralizer_le_normalizer _
              (Subgroup.mem_centralizer_iff.mpr fun h hh ↦
                congrArg (P : Subgroup G).subtype (Subgroup.mem_center_iff.mp hz ⟨h, hH_le_P hh⟩))
            exact ⟨⟨(z : G), hSG ▸ ⟨z.property, hzN⟩⟩, Subgroup.mem_center_iff.mpr fun s ↦
                Subtype.ext
              (congrArg (P : Subgroup G).subtype
                (Subgroup.mem_center_iff.mp hz ⟨s.val, (hSG.le s.property).1⟩)), rfl⟩
          exact hnotG (isPNilpotent_top_of_eq_top P.isPGroup (eq_top_iff.mpr
            (hPC_top ▸ sup_le le_rfl
              ((Subgroup.le_pCore_of_piCore_compl_eq_bot_of_isPNilpotent hOp'
                ((Subgroup.subgroupOfEquivOfLe
                  (Subgroup.centralizer_le (hZP_le_ZSG.trans hZSG_Q))).isPNilpotent_congr.mp
                  (hCZ.subgroup _))).trans hQP))))
        have hchar_pnil : ∀ (K₀ : Subgroup SG) [K₀.Characteristic], ¬ K₀.map SG.subtype ≤ Q →
            Group.IsPNilpotent p ↥(Subgroup.normalizer
              ((K₀.map SG.subtype : Subgroup G) : Set G)) := fun K₀ _ hnotQ ↦ by
          let KG : Subgroup G := K₀.map SG.subtype
          have hN_le := le_normalizer_sup_of_normal_right KG Q
          have hNKQ : Group.IsPNilpotent p
              ↥(Subgroup.normalizer ((KG ⊔ Q : Subgroup G) : Set G)) := by
            by_contra hnotKQ
            exact (hH₁_max _ ((Set.toFinite Fset).mem_toFinset.mpr
              ⟨P.isPGroup.to_le (sup_le ((Subgroup.map_subtype_le _).trans (hSG ▸ inf_le_left))
                hQP), lt_of_le_of_ne le_sup_right fun heq ↦
                  hnotQ (le_sup_left.trans heq.symm.le), hnotKQ⟩)).not_gt
              (hcard_lt _ ((inf_le_right.trans
                (normalizer_le_normalizer_map_subtype_of_characteristic SG K₀)).trans hN_le))
          exact (Subgroup.subgroupOfEquivOfLe hN_le).isPNilpotent_congr.mp
            (hNKQ.subgroup ((Subgroup.normalizer (KG : Set G)).subgroupOf _))
        let NC : Subgroup N := C.subgroupOf N
        have hN_NC_p : IsPGroup p (N ⧸ NC) := isPGroup_quotient_subgroupOf_of_le hGC_p N le_rfl
        have hNC_not : ¬ Group.IsPNilpotent p NC := fun hNC_pnil ↦
          hN_not (Group.isPNilpotent_of_normal_of_isPGroup_quotient hp.out hNC_pnil hN_NC_p)
        let S₀ : Subgroup G := SG ⊓ C
        have hS₀_not_le_Q : ¬ S₀ ≤ Q := fun hS₀Q ↦ hNC_not <| by
          let T₀ : Subgroup N := (S : Subgroup N) ⊓ NC
          let SNC_sub : Subgroup NC := T₀.subgroupOf NC
          have hSNC_p : IsPGroup p SNC_sub := (S.isPGroup.to_le inf_le_left).of_equiv
            (Subgroup.subgroupOfEquivOfLe inf_le_right).symm
          have hSNC_idx : ¬ p ∣ SNC_sub.index := fun hdvd ↦ by
            let f : S →* N ⧸ NC := (QuotientGroup.mk' NC).comp (S : Subgroup N).subtype
            have hf_ker : f.ker = T₀.subgroupOf S := by
              ext x; exact (QuotientGroup.eq_one_iff (x : N)).trans
                ⟨fun hx ↦ ⟨x.property, hx⟩, fun hx ↦ hx.2⟩
            obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp ((hN_NC_p.to_subgroup f.range).of_equiv
              (QuotientGroup.quotientKerEquivRange f).symm)
            obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp hSNC_p
            obtain ⟨c, hc⟩ := IsPGroup.iff_card.mp hN_NC_p
            have hcard_S : Nat.card S = p ^ (a + b) := by
              rw [Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker, ha,
                Nat.card_congr (MulEquiv.subgroupCongr hf_ker).toEquiv,
                Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv,
                ← Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_right).toEquiv, hb, pow_add]
            have ha_le_c : a ≤ c := (Nat.pow_le_pow_iff_right hp.out.one_lt).mp <|
              Nat.le_of_dvd (pow_pos hp.out.pos c) (by
                rw [← ha, ← hc, Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv]
                exact Subgroup.card_subgroup_dvd_card f.range)
            obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ha_le_c
            have hdiv : p ^ (a + b) * (S : Subgroup N).index =
                p ^ (a + d) * (p ^ b * SNC_sub.index) := by
              rw [← hcard_S, (S : Subgroup N).card_mul_index,
                Subgroup.card_eq_card_quotient_mul_card_subgroup NC, hc,
                ← SNC_sub.card_mul_index, hb]
            have hidx_eq : (S : Subgroup N).index = p ^ d * SNC_sub.index :=
              Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos (a + b)) <|
                hdiv.trans (by simp only [pow_add]; ring)
            exact S.not_dvd_index (hidx_eq ▸ dvd_mul_of_dvd_right hdvd (p ^ d))
          refine isPNilpotent_of_sylow_le_center (hSNC_p.toSylow hSNC_idx) fun x hx ↦
            Subgroup.mem_center_iff.mpr fun y ↦ Subtype.ext (Subtype.ext ?_)
          have hxS : (x.val : G) ∈ (S : Subgroup N).map N.subtype :=
            Subgroup.mem_map_of_mem N.subtype hx.1
          rw [hS_map, ← hSG] at hxS
          exact (Subgroup.mem_centralizer_iff.mp y.property (x.val : G)
              (hS₀Q ⟨hxS, x.property⟩)).symm
        obtain ⟨x, ⟨hxSG, hxC⟩, hx_notQ⟩ : ∃ x ∈ S₀, x ∉ Q := by
          by_contra! hall; exact hS₀_not_le_Q hall
        obtain ⟨A₀, hA₀_comm, hA₀_card⟩ := Subgroup.maxAbelianSubgroups_nonempty (G := Q)
        have : IsMulCommutative A₀ := hA₀_comm
        let A₀G : Subgroup G := A₀.map Q.subtype
        let eA₀ : A₀ ≃* A₀G := A₀.equivMapOfInjective Q.subtype Q.subtype_injective
        have : IsMulCommutative A₀G :=
          ⟨⟨fun a b ↦ eA₀.symm.injective (by rw [map_mul, map_mul, mul_comm'])⟩⟩
        let B : Subgroup G := A₀G ⊔ Subgroup.zpowers x
        have hB_le_SG : B ≤ SG :=
          sup_le ((Subgroup.map_subtype_le A₀).trans hQ_le_SG) (Subgroup.zpowers_le.mpr hxSG)
        have : IsMulCommutative B := Subgroup.isMulCommutative_sup_of_commute fun a ha z hz ↦
          (commute_iff_eq a z).mpr (Subgroup.mem_centralizer_iff.mp (Subgroup.zpowers_le.mpr
            (Subgroup.mem_centralizer_iff.mpr fun u hu ↦
              Subgroup.mem_centralizer_iff.mp hxC u (Subgroup.map_subtype_le A₀ hu)) hz) a ha)
        have hA₀G_lt_B : A₀G < B := lt_of_le_of_ne le_sup_left fun heq ↦ hx_notQ
          (Subgroup.map_subtype_le A₀
            (show x ∈ A₀G from heq ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers x)))
        let BSG : Subgroup SG := B.subgroupOf SG
        let eBSG : BSG ≃* B := Subgroup.subgroupOfEquivOfLe hB_le_SG
        have : IsMulCommutative BSG := ⟨⟨fun a b ↦ eBSG.injective (by simp [map_mul, mul_comm'])⟩⟩
        have hdQ_lt_dSG : Group.maxAbelianCard Q < Group.maxAbelianCard SG := by
          rw [← hA₀_card, Nat.card_congr eA₀.toEquiv]
          exact (Subgroup.card_lt_of_lt hA₀G_lt_B).trans_le
            ((Nat.card_congr eBSG.toEquiv).symm.trans_le (Subgroup.natCard_le_maxAbelianCard BSG))
        have hJSG_not_Q : ¬ (Subgroup.thompsonSubgroup' SG).map SG.subtype ≤ Q := fun hleQ ↦
          hdQ_lt_dSG.not_ge <| by
            obtain ⟨A₁, hA₁_comm, hA₁_card⟩ := Subgroup.maxAbelianSubgroups_nonempty (G := SG)
            have : IsMulCommutative A₁ := hA₁_comm
            let A₁_Q : Subgroup Q := (A₁.map SG.subtype).subgroupOf Q
            let e₁ : A₁ ≃* A₁_Q := (A₁.equivMapOfInjective SG.subtype SG.subtype_injective).trans
              (Subgroup.subgroupOfEquivOfLe ((Subgroup.map_mono
                (Subgroup.le_thompsonSubgroup_of_mem_maxAbelianSubgroups
                  ⟨hA₁_comm, hA₁_card⟩)).trans hleQ)).symm
            have : IsMulCommutative A₁_Q :=
              ⟨⟨fun a b ↦ e₁.symm.injective (by simp [map_mul, mul_comm'])⟩⟩
            exact (hA₁_card.symm.trans (Nat.card_congr e₁.toEquiv)) ▸
              Subgroup.natCard_le_maxAbelianCard A₁_Q
        exact ⟨hchar_pnil (Subgroup.center SG) hZSG_not_Q,
          hchar_pnil (Subgroup.thompsonSubgroup' SG) hJSG_not_Q⟩
  · exact Subgroup.le_pCore_of_piCore_compl_eq_bot_of_isPNilpotent hOp'
      ((Subgroup.subgroupOfEquivOfLe (le_sup_right : C ≤ (P : Subgroup G) ⊔ C)
        ).isPNilpotent_congr.mp ((step1_proper_overgroup_isPNilpotent ihI hodd P hCZ hNJ
          le_sup_left hPC_top).subgroup _))

private lemma step1_main {G : Type u} [Group G] [Finite G]
    (ihI : ∀ (H : Type u) [Group H] [Finite H], Nat.card H < Nat.card G → ThompsonHypI H)
    (ihII : ∀ (H : Type u) [Group H] [Finite H], Nat.card H < Nat.card G → ThompsonHypII H) :
    ThompsonHypI G := fun p hp hodd P hCZ hNJ ↦ by
  classical
  by_contra hnotG
  have hOp' := step1_piCore_compl_eq_bot ihI hodd P hCZ hNJ hnotG
  obtain ⟨hQ_ne, hJP_not_Q⟩ := step1_pCore_ne_bot_and_not_thompson_le ihI hodd P hCZ hNJ hnotG
  have hCQ_le := step1_centralizer_pCore_le ihI hodd P hCZ hNJ hnotG hOp'
  let Q := Subgroup.pCore p G
  have hQP : Q ≤ (P : Subgroup G) := (Subgroup.isPGroup_pCore p G).le_sylow_of_normal P
  have hP_coatom : IsCoatom (P : Subgroup G) := by
    refine ⟨fun htop ↦ hnotG (isPNilpotent_top_of_eq_top P.isPGroup htop), fun M hPM ↦ ?_⟩
    by_contra hM_ne_top
    have hM_pnil := step1_proper_overgroup_isPNilpotent ihI hodd P hCZ hNJ hPM.le hM_ne_top
    let KM : Subgroup M := Subgroup.piCore ({p}ᶜ : Set ℕ) M
    let PM : Sylow p M := P.subtype hPM.le
    have hcard_M : Nat.card KM * Nat.card P = Nat.card M := by
      rw [← Nat.card_congr ((MulEquiv.subgroupCongr (P.coe_subtype hPM.le)).trans
          (Subgroup.subgroupOfEquivOfLe hPM.le)).toEquiv,
        ((Group.isPNilpotent_iff_isHallPiSubgroup_piCore hp.out).mp hM_pnil).natCard_eq_prod,
        (Subgroup.isHallPiSubgroup_singleton_iff.mpr ⟨PM, rfl⟩).natCard_eq_prod,
        show (Nat.card M).primeFactors.filter (· ∈ ({p}ᶜ : Set ℕ)) =
          (Nat.card M).primeFactors.filter (fun q ↦ q ∉ ({p} : Set ℕ)) by ext q; simp,
        mul_comm, Finset.prod_filter_mul_prod_filter_not]
      exact (Nat.prod_primeFactors_pow_factorization Nat.card_pos.ne').symm
    have hKMG_le_Q : KM.map M.subtype ≤ Q := hCQ_le.trans' <| by
      have hKM_cent := Subgroup.piCore_compl_singleton_le_centralizer_of_normal_of_isPGroup hp.out
        ((Subgroup.isPGroup_pCore p G).of_equiv
          (Subgroup.subgroupOfEquivOfLe (hQP.trans hPM.le)).symm)
      rintro _ ⟨k, hk, rfl⟩; refine Subgroup.mem_centralizer_iff.mpr fun q hq ↦ ?_
      exact congrArg Subtype.val
        (Subgroup.mem_centralizer_iff.mp (hKM_cent hk) ⟨q, (hQP.trans hPM.le) hq⟩ hq)
    have h1 : Nat.card KM = 1 := by
      have hKM_bot : KM.map M.subtype = ⊥ := eq_bot_iff.mpr fun x hx ↦ Subgroup.mem_bot.mpr
        (Subgroup.disjoint_def.mp (IsPiGroup.disjoint_of_disjoint disjoint_compl_left
          ((Subgroup.isPiGroup_piCore ({p}ᶜ : Set ℕ) M).map M.subtype)
          (isPiGroup_singleton_iff_isPGroup.mpr
            ((Subgroup.isPGroup_pCore p G).to_le hKMG_le_Q))) hx hx)
      rw [Nat.card_congr (KM.equivMapOfInjective M.subtype M.subtype_injective).toEquiv,
        hKM_bot, Subgroup.card_bot]
    have hlt := Subgroup.card_lt_of_lt hPM; rw [← hcard_M, h1, one_mul] at hlt; exact hlt.ne rfl
  let π := QuotientGroup.mk' Q; let Gbar := G ⧸ Q
  let Pbar : Subgroup Gbar := (P : Subgroup G).map π
  have hPbar_coatom : IsCoatom Pbar := Subgroup.isCoatom_map_quotient hQP hP_coatom
  have hPbar_p : IsPGroup p Pbar := P.isPGroup.map π
  obtain ⟨kP, hkP⟩ := IsPGroup.iff_card.mp hPbar_p
  have hsolv_Gbar : Group.IsSolvable Gbar :=
    ihII Gbar (natCard_quotient_lt_of_ne_bot Q hQ_ne) hPbar_coatom hPbar_p.isNilpotent
      (hkP ▸ hodd.pow)
  let ZQ : Subgroup G := (Subgroup.center Q).map Q.subtype
  have : ZQ.Normal := ConjAct.normal_of_characteristic_of_normal
  have : IsMulCommutative ZQ := ⟨⟨fun a b ↦
    ((Subgroup.center Q).equivMapOfInjective Q.subtype Q.subtype_injective).symm.injective
      (by simp [map_mul, mul_comm'])⟩⟩
  have hZP_le_ZQ : (Subgroup.center P).map (P : Subgroup G).subtype ≤ ZQ := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨⟨(z : G), hCQ_le (Subgroup.mem_centralizer_iff.mpr fun q hq ↦ congrArg
      (P : Subgroup G).subtype (Subgroup.mem_center_iff.mp hz ⟨q, hQP hq⟩))⟩,
      Subgroup.mem_center_iff.mpr fun q ↦ Subtype.ext (congrArg (P : Subgroup G).subtype
        (Subgroup.mem_center_iff.mp hz ⟨q.val, hQP q.property⟩)), rfl⟩
  have hCZQ_eq_Q : Subgroup.centralizer (ZQ : Set G) = Q := by
    refine le_antisymm ?_ fun q hq ↦ Subgroup.mem_centralizer_iff.mpr fun z hz ↦ ?_
    · have : (Subgroup.centralizer (ZQ : Set G)).Normal := Subgroup.normal_centralizer
      exact Subgroup.le_pCore_of_piCore_compl_eq_bot_of_isPNilpotent hOp'
        ((Subgroup.subgroupOfEquivOfLe (Subgroup.centralizer_le hZP_le_ZQ)).isPNilpotent_congr.mp
          (hCZ.subgroup ((Subgroup.centralizer (ZQ : Set G)).subgroupOf _)))
    · obtain ⟨w, hw, rfl⟩ := Subgroup.mem_map.mp hz
      exact (congrArg Q.subtype (Subgroup.mem_center_iff.mp hw ⟨q, hq⟩)).symm
  let V : Subgroup G := ZQ.ohm p 1; have : V.Normal := Subgroup.ohm_normal
  have hVZ : V ≤ ZQ := Subgroup.ohm_le_self
  have hVP : V ≤ (P : Subgroup G) := (hVZ.trans (Subgroup.map_subtype_le _)).trans hQP
  have hCV_eq_Q : Subgroup.centralizer (V : Set G) = Q :=
    Subgroup.centralizer_ohm_one_eq_pCore (Subgroup.map_subtype_le _) hCZQ_eq_Q
  let _instCommV : CommGroup V := ⟨fun a b ↦ Subtype.ext <| by
    change a.val * b.val = b.val * a.val
    exact congrArg ZQ.subtype (mul_comm' (⟨a.val, hVZ a.property⟩ : ZQ) ⟨b.val, hVZ b.property⟩)⟩
  have : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp (Q.one_lt_card_iff_ne_bot.mpr hQ_ne)
  have : Group.IsNilpotent Q := (Subgroup.isPGroup_pCore p G).isNilpotent
  have hZQ_ne : ZQ ≠ ⊥ := fun hbot ↦ Group.IsNilpotent.center_ne_bot Q
    ((Subgroup.map_eq_bot_iff_of_injective _ Q.subtype_injective).mp hbot)
  have : Nontrivial V := by
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := ZQ) p
      (prime_dvd_natCard_of_isPGroup_ne_bot
        ((Subgroup.isPGroup_pCore p G).to_le (Subgroup.map_subtype_le _)) hZQ_ne)
    exact ⟨⟨1, ⟨z.val, Subgroup.mem_ohm_of_pow_eq_one z.property
      (by rw [pow_one]; exact congrArg ZQ.subtype (hz ▸ pow_orderOf_eq_one z))⟩, fun h ↦
        hp.out.ne_one (hz.symm.trans ((Subtype.ext (congrArg V.subtype h).symm : z = 1) ▸
          orderOf_one))⟩⟩
  have hexpV : ∀ v : V, v ^ p = 1 := fun v ↦ Subtype.ext <| by
    simpa [pow_one] using ((Subgroup.mem_ohm_iff_pow_eq_one_of_isMulCommutative ZQ).mp v.property).2
  have hker_conjV : Q ≤ (MulAut.conjNormal (H := V)).ker := fun q hq ↦ by
    ext v; have hcomm := Subgroup.mem_centralizer_iff.mp (hCV_eq_Q.symm ▸ hq) v.val v.property
    change q * v.val * q⁻¹ = v.val; rw [← hcomm, mul_inv_cancel_right]
  let φ : Gbar →* MulAut V := QuotientGroup.lift Q (MulAut.conjNormal (H := V)) hker_conjV
  have hφ_inj : ∀ gbar : Gbar, φ gbar = 1 → gbar = 1 := fun gbar hφ1 ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Q gbar
    refine (QuotientGroup.eq_one_iff g).mpr
      (hCV_eq_Q ▸ Subgroup.mem_centralizer_iff.mpr fun v hv ↦ ?_)
    have hval : g * v * g⁻¹ = v :=
      congrArg V.subtype (congrArg (fun e : MulAut V ↦ e ⟨v, hv⟩) hφ1)
    exact (congrArg (· * g) hval.symm).trans (by group)
  let VP : Subgroup P := V.subgroupOf P
  have : IsMulCommutative VP := ⟨⟨fun a b ↦ Subtype.ext <| Subtype.ext <| by
    change (a.val : G) * (b.val : G) = (b.val : G) * (a.val : G)
    exact congrArg V.subtype (mul_comm' (⟨a.val.val, a.property⟩ : V) ⟨b.val.val, b.property⟩)⟩⟩
  have hCVP_eq : Subgroup.centralizer (VP : Set P) = Q.subgroupOf P := by
    rw [centralizer_eq_subgroupOf_map_subtype (P : Subgroup G) VP,
      Subgroup.map_subgroupOf_eq_of_le hVP, hCV_eq_Q]
  have hJP_not_CVP : ¬ Subgroup.thompsonSubgroup' P ≤ Subgroup.centralizer (VP : Set P) := by
    rw [hCVP_eq]; intro hle
    exact hJP_not_Q ((Subgroup.map_mono hle).trans (Subgroup.map_subgroupOf_eq_of_le hQP).le)
  have : Group.IsNilpotent P := P.isPGroup.isNilpotent
  obtain ⟨A, -, hA_not_CVP, hquad_A⟩ :=
    Subgroup.exists_mem_maxAbelianSubgroups_not_le_centralizer_and_commutator_eq_bot hJP_not_CVP
  let Abar : Subgroup Gbar := (A.map (P : Subgroup G).subtype).map π
  have hAbar_ne : Abar ≠ ⊥ := fun hbot ↦ hA_not_CVP <| by
    rw [hCVP_eq]; rintro x hx; rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hbot
    exact hbot (Subgroup.mem_map_of_mem (P : Subgroup G).subtype hx)
  obtain ⟨abar_sub, habar_ord⟩ := exists_prime_orderOf_dvd_card' (G := Abar) p
    (prime_dvd_natCard_of_isPGroup_ne_bot
      ((P.isPGroup.to_le (Subgroup.map_subtype_le A)).map π) hAbar_ne)
  let abar : Gbar := abar_sub.val
  have habar_ne1 : abar ≠ 1 := fun h1 ↦ hp.out.ne_one
    (habar_ord.symm.trans ((Subgroup.orderOf_mk abar abar_sub.property).trans (h1 ▸ orderOf_one)))
  have habar_pow : abar ^ p = 1 :=
    congrArg Abar.subtype (habar_ord ▸ pow_orderOf_eq_one abar_sub)
  have habar_Pbar : abar ∈ Pbar := Subgroup.map_mono (Subgroup.map_subtype_le A) abar_sub.property
  obtain ⟨aG, haG_AG, haG_π⟩ := Subgroup.mem_map.mp abar_sub.property
  obtain ⟨aP, haP_A, rfl⟩ := Subgroup.mem_map.mp haG_AG
  have hquad_φ : ∀ v : V, φ abar (φ abar v * v⁻¹) = φ abar v * v⁻¹ := fun v ↦ by
    rw [show abar = π (aP : G) from haG_π.symm]; set w : V := φ (π (aP : G)) v * v⁻¹
    have hwP_eq : (⟨w.val, hVP w.property⟩ : P) = (⁅(⟨v.val, hVP v.property⟩ : P), aP⁆)⁻¹ :=
        Subtype.ext <| by
      change ((aP : G) * v.val * (aP : G)⁻¹) * v.val⁻¹ =
        (v.val * (aP : G) * v.val⁻¹ * (aP : G)⁻¹)⁻¹; group
    have h1 : ⁅(⟨w.val, hVP w.property⟩ : P), aP⁆ = 1 := Subgroup.mem_bot.mp (hquad_A ▸
      Subgroup.commutator_mem_commutator (hwP_eq ▸ (⁅VP, A⁆).inv_mem
        (Subgroup.commutator_mem_commutator v.property haP_A)) haP_A)
    have hval2 : w.val * (aP : G) * w.val⁻¹ * (aP : G)⁻¹ = 1 := by
      simpa [commutatorElement_def] using congrArg (P : Subgroup G).subtype h1
    apply Subtype.ext; change (aP : G) * w.val * (aP : G)⁻¹ = w.val
    exact (show (aP : G) * w.val * (aP : G)⁻¹ = (w.val * (aP : G) * w.val⁻¹ * (aP : G)⁻¹)⁻¹ * w.val
      by group).trans (by rw [hval2, inv_one, one_mul])
  have : Nontrivial Gbar := QuotientGroup.nontrivial_iff.mpr fun htop ↦
    hJP_not_Q (le_top.trans htop.symm.le)
  obtain ⟨M_atom, hM_atom, -⟩ :=
    (eq_bot_or_exists_atom_le (⊤ : PaperLib.NormalSubgroup Gbar)).resolve_left top_ne_bot
  let U₀ : Subgroup Gbar := M_atom.toSubgroup
  have hU₀_min : PaperLib.Subgroup.IsMinimalNormal U₀ :=
    (PaperLib.NormalSubgroup.isAtom_iff M_atom).mp hM_atom
  have : U₀.Normal := hU₀_min.normal
  obtain ⟨hU₀_comm, q, hq_prime, hU₀_q, -⟩ := hU₀_min.exists_prime_isPGroup_exponent_of_isSolvable
  have : Fact q.Prime := ⟨hq_prime⟩; have : IsMulCommutative U₀ := hU₀_comm
  have hOp_Gbar : Subgroup.pCore p Gbar = ⊥ := Subgroup.pCore_quotient_pCore_eq_bot'
  have hqp : q ≠ p := fun heq ↦ hU₀_min.ne_bot <| le_bot_iff.mp <| by
    rw [← hOp_Gbar, Subgroup.le_pCore_iff_of_normal]; exact heq ▸ hU₀_q
  obtain ⟨mU, hmU⟩ := IsPGroup.iff_card.mp hU₀_q
  have hcop_U₀ : Nat.Coprime (Nat.card U₀) p :=
    hmU ▸ ((Nat.coprime_primes hq_prime hp.out).mpr hqp).pow_left mU
  have hU₀_not_Pbar : ¬ U₀ ≤ Pbar := fun hle ↦ hU₀_min.ne_bot <| eq_bot_iff.mpr fun x hx ↦
    Subgroup.mem_bot.mpr <| Subgroup.disjoint_def.mp (IsPiGroup.disjoint_of_disjoint
      (Set.disjoint_singleton.mpr hqp) (isPiGroup_singleton_iff_isPGroup.mpr hU₀_q)
      (isPiGroup_singleton_iff_isPGroup.mpr hPbar_p)) hx (hle hx)
  have hUPbar_top : U₀ ⊔ Pbar = ⊤ := hPbar_coatom.2 (U₀ ⊔ Pbar)
    (lt_of_le_of_ne le_sup_right fun heq ↦ hU₀_not_Pbar (le_sup_left.trans heq.symm.le))
  let CU₀ := Subgroup.centralizer (U₀ : Set Gbar)
  have : CU₀.Normal := Subgroup.normal_centralizer
  let D : Subgroup Gbar := Pbar ⊓ CU₀
  have hD_norm : D.Normal := by
    rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff, ← hUPbar_top]
    have hU₀_cent : U₀ ≤ Subgroup.centralizer (D : Set Gbar) := fun u hu ↦
      Subgroup.mem_centralizer_iff.mpr fun d hd ↦ (Subgroup.mem_centralizer_iff.mp hd.2 u hu).symm
    exact sup_le (hU₀_cent.trans (Subgroup.centralizer_le_normalizer _))
      (le_normalizer_inf_of_normal_right Pbar CU₀)
  have hD_bot : D = ⊥ := le_bot_iff.mp <| by
    rw [← hOp_Gbar, Subgroup.le_pCore_iff_of_normal]; exact hPbar_p.to_le inf_le_left
  exact Subgroup.false_of_odd_prime_quadratic_faithful_action hodd hexpV φ hcop_U₀
    (fun u _ hu ↦ hφ_inj u hu) (Subgroup.le_normalizer_of_normal (Subgroup.mem_top abar))
    (habar_pow ▸ CU₀.one_mem)
    (fun hc ↦ habar_ne1 (Subgroup.mem_bot.mp (hD_bot ▸ ⟨habar_Pbar, hc⟩))) hquad_φ

/-! ### 3. Inductive step for Thompson's odd nilpotent maximal subgroup theorem -/

private lemma step2_isSolvable_of_normal_ne_bot_of_isSolvable {G : Type u} [Group G] [Finite G]
    (ihII : ∀ (H : Type u) [Group H] [Finite H], Nat.card H < Nat.card G → ThompsonHypII H)
    {M N : Subgroup G} (hM : IsCoatom M) (hM_nil : Group.IsNilpotent M) (hodd : Odd (Nat.card M))
    [N.Normal] (hN_ne : N ≠ ⊥) (hN_solv : Group.IsSolvable N) : Group.IsSolvable G := by
  by_cases hNM : N ≤ M
  · let π := QuotientGroup.mk' N; let Mbar : Subgroup (G ⧸ N) := M.map π
    let fM : M →* Mbar :=
      (π.comp M.subtype).codRestrict Mbar fun x ↦ Subgroup.mem_map_of_mem π x.property
    have hfM_surj : Function.Surjective fM := by rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
    have hMbar_odd : Odd (Nat.card Mbar) := by
      obtain ⟨k, hk⟩ : Nat.card Mbar ∣ Nat.card M := by
        rw [← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective fM hfM_surj).toEquiv]
        exact fM.ker.card_quotient_dvd_card
      exact (Nat.odd_mul.mp (hk ▸ hodd)).1
    exact (Group.isSolvable_iff_subgroup_quotient N).mpr ⟨hN_solv,
      ihII (G ⧸ N) (natCard_quotient_lt_of_ne_bot N hN_ne) (Subgroup.isCoatom_map_quotient hNM hM)
        (Group.nilpotent_of_surjective fM hfM_surj) hMbar_odd⟩
  · have hsup_top : N ⊔ M = ⊤ :=
      hM.2 (N ⊔ M) (lt_of_le_of_ne le_sup_right fun heq ↦ hNM (le_sup_left.trans heq.symm.le))
    have hφ_surj : Function.Surjective ((QuotientGroup.mk' N).comp M.subtype) := fun q ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
      obtain ⟨n, hn, m, hm, rfl⟩ :=
        Subgroup.mem_sup_of_normal_left.mp (hsup_top ▸ Subgroup.mem_top g)
      exact ⟨⟨m, hm⟩, by
        change QuotientGroup.mk' N m = QuotientGroup.mk' N (n * m)
        rw [map_mul, show QuotientGroup.mk' N n = 1 from (QuotientGroup.eq_one_iff n).mpr hn,
          one_mul]⟩
    exact (Group.isSolvable_iff_subgroup_quotient N).mpr
      ⟨hN_solv, Group.isSolvable_of_surjective hφ_surj⟩

private lemma step2_isPNilpotent_of_prime_dvd_maximal {G : Type u} [Group G] [Finite G]
    (ihII : ∀ (H : Type u) [Group H] [Finite H], Nat.card H < Nat.card G → ThompsonHypII H)
    (hI : ThompsonHypI G) {M : Subgroup G} (hM : IsCoatom M) (hM_nil : Group.IsNilpotent M)
    (hodd : Odd (Nat.card M)) (hnotG : ¬ Group.IsSolvable G) {p : ℕ} (hp : p.Prime)
    (hp_dvd : p ∣ Nat.card M) : Group.IsPNilpotent p G := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd_p : Odd p :=
    hp.eq_two_or_odd.elim (fun h2 ↦ absurd (h2 ▸ hp_dvd) hodd.not_two_dvd_nat) Nat.odd_iff.mpr
  have hnorm_eq_M : ∀ {H : Subgroup G}, H ≤ M → H ≠ ⊥ → M ≤ Subgroup.normalizer (H : Set G) →
      Subgroup.normalizer (H : Set G) = M := fun {H} hHM hHne hMnorm ↦ by
    by_contra hne
    have : H.Normal :=
      Subgroup.normalizer_eq_top_iff.mp (hM.2 _ (lt_of_le_of_ne hMnorm (Ne.symm hne)))
    have : Group.IsNilpotent H :=
      (Group.isNilpotent_congr (Subgroup.subgroupOfEquivOfLe hHM)).mp inferInstance
    exact hnotG (step2_isSolvable_of_normal_ne_bot_of_isSolvable ihII hM hM_nil hodd hHne
      inferInstance)
  obtain ⟨PM⟩ : Nonempty (Sylow p M) := inferInstance
  have hPM_norm : (PM : Subgroup M).Normal := (Group.isPClosed_iff_forall_sylow_normal hp).mp
    (Group.isNilpotent_iff_forall_isPClosed.mp hM_nil p hp) PM
  let PG : Subgroup G := (PM : Subgroup M).map M.subtype
  have hPG_ne : PG ≠ ⊥ := fun hbot ↦ sylow_ne_bot_of_prime_dvd PM hp_dvd
    ((Subgroup.map_eq_bot_iff_of_injective _ M.subtype_injective).mp hbot)
  have hNPG : Subgroup.normalizer (PG : Set G) = M :=
    hnorm_eq_M (Subgroup.map_subtype_le _) hPG_ne (le_normalizer_map_subtype_of_normal M PM)
  obtain ⟨P, hPG_P⟩ := (PM.isPGroup.map M.subtype).exists_le_sylow
  have hPG_eq : (P : Subgroup G) = PG := by
    by_contra hne; have : Group.IsNilpotent ↥(P : Subgroup G) := P.isPGroup.isNilpotent
    have hinf_lt : PG < (P : Subgroup G) ⊓ M :=
      hNPG ▸ Subgroup.lt_inf_normalizer_of_isNilpotent (lt_of_le_of_ne hPG_P (Ne.symm hne))
    exact hinf_lt.ne ((congrArg (·.map M.subtype) (PM.maximal_isPGroup.eq_of_le
      ((P.isPGroup.to_le inf_le_left).of_equiv (Subgroup.subgroupOfEquivOfLe inf_le_right).symm)
      fun x hx ↦ ⟨hPG_P (Subgroup.mem_map_of_mem M.subtype hx), x.property⟩)).trans
      (Subgroup.map_subgroupOf_eq_of_le inf_le_right))
  let eP : PM ≃* P := (PM.toSubgroup.equivMapOfInjective M.subtype M.subtype_injective).trans
    (MulEquiv.subgroupCongr hPG_eq.symm)
  have hcompP : (P : Subgroup G).subtype.comp (eP : PM →* P) =
      M.subtype.comp (PM : Subgroup M).subtype := by ext x; rfl
  have hM_norm_char : ∀ (C : Subgroup PM) [C.Characteristic], M ≤ Subgroup.normalizer
      (((C.map (PM : Subgroup M).subtype).map M.subtype : Subgroup G) : Set G) := fun C _ ↦ by
    have : (C.map (PM : Subgroup M).subtype : Subgroup M).Normal :=
      Subgroup.normalizer_eq_top_iff.mp <| eq_top_iff.mpr <|
        (Subgroup.normalizer_eq_top_iff.mpr hPM_norm).symm.trans_le
          (normalizer_le_normalizer_map_subtype_of_characteristic (PM : Subgroup M) C)
    exact le_normalizer_map_subtype_of_normal M (C.map (PM : Subgroup M).subtype)
  have : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp
    (P.toSubgroup.one_lt_card_iff_ne_bot.mpr (hPG_eq ▸ hPG_ne))
  have : Group.IsNilpotent P := P.isPGroup.isNilpotent
  let ZP := (Subgroup.center P).map (P : Subgroup G).subtype
  have hZP_eq := map_center_eq_of_comp eP hcompP
  have hNZP : Subgroup.normalizer (ZP : Set G) = M := hnorm_eq_M
    (by dsimp only [ZP]; rw [hZP_eq]; exact Subgroup.map_subtype_le _)
    (fun hbot ↦ Group.IsNilpotent.center_ne_bot P
      ((Subgroup.map_eq_bot_iff_of_injective _ (P : Subgroup G).subtype_injective).mp hbot))
    (by dsimp only [ZP]; rw [hZP_eq]; exact hM_norm_char (Subgroup.center PM))
  let JP := (Subgroup.thompsonSubgroup' P).map (P : Subgroup G).subtype
  have hJP_eq := map_thompsonSubgroup_eq_of_comp eP hcompP
  have hNJP : Subgroup.normalizer (JP : Set G) = M := hnorm_eq_M
    (by dsimp only [JP]; rw [hJP_eq]; exact Subgroup.map_subtype_le _)
    (fun hbot ↦ Subgroup.thompsonSubgroup_ne_bot
      ((Subgroup.map_eq_bot_iff_of_injective _ (P : Subgroup G).subtype_injective).mp hbot))
    (by dsimp only [JP]; rw [hJP_eq]; exact hM_norm_char (Subgroup.thompsonSubgroup' PM))
  exact hI p hodd_p P ((Group.isNilpotent_iff_forall_isPNilpotent.mp
      ((Group.isNilpotent_congr (Subgroup.subgroupOfEquivOfLe
        ((Subgroup.centralizer_le_normalizer _).trans hNZP.le))).mp inferInstance)) p hp)
    ((Group.isNilpotent_iff_forall_isPNilpotent.mp
      ((Group.isNilpotent_congr (MulEquiv.subgroupCongr hNJP)).mpr hM_nil)) p hp)

private lemma step2_main {G : Type u} [Group G] [Finite G]
    (ihII : ∀ (H : Type u) [Group H] [Finite H], Nat.card H < Nat.card G → ThompsonHypII H)
    (hI : ThompsonHypI G) : ThompsonHypII G := by
  classical
  intro M hM hM_nil hodd_M
  by_cases hM_bot : M = ⊥
  · have : Nontrivial G := by
      by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
      exact hM.1 (Subsingleton.elim M ⊤)
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    have hzg : Subgroup.zpowers g = ⊤ := hM.2 _ <| hM_bot ▸
      lt_of_le_of_ne bot_le fun heq ↦ hg (Subgroup.mem_bot.mp (heq ▸ Subgroup.mem_zpowers g))
    have : IsCyclic G := ⟨⟨g, fun x ↦ Subgroup.mem_zpowers_iff.mp (hzg ▸ Subgroup.mem_top x)⟩⟩
    let _ : CommGroup G := IsCyclic.commGroup; exact inferInstance
  by_contra hnotG
  let primesM := (Nat.card M).primeFactors
  have hPNil_all : ∀ p ∈ primesM, Group.IsPNilpotent p G := fun p hp ↦
    step2_isPNilpotent_of_prime_dvd_maximal ihII hI hM hM_nil hodd_M hnotG
      (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  let K : Finset ℕ → Subgroup G := fun s ↦ ⨅ p ∈ s, Subgroup.piCore ({p}ᶜ : Set ℕ) G
  have hNorm_K : ∀ s : Finset ℕ, (K s).Normal := fun s ↦ ⟨fun x hx g ↦ by
    simp only [K, Subgroup.mem_iInf] at hx ⊢
    exact fun p hp ↦ (Subgroup.instNormalPiCore ({p}ᶜ : Set ℕ) G).conj_mem x (hx p hp) g⟩
  have hsolv_K : ∀ s : Finset ℕ, (∀ p ∈ s, p ∈ primesM) → Group.IsSolvable (G ⧸ K s) := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      intro _; let _ : Subsingleton (G ⧸ K ∅) := by
        rw [show K ∅ = ⊤ by simp [K]]; exact QuotientGroup.subsingleton_quotient_top
      exact inferInstance
    | insert a s _ ih =>
      intro hs; have ha : a ∈ primesM := hs a (Finset.mem_insert_self a s)
      have : Fact a.Prime := ⟨Nat.prime_of_mem_primeFactors ha⟩
      let Ka := Subgroup.piCore ({a}ᶜ : Set ℕ) G; have : (K s).Normal := hNorm_K s
      have : Group.IsNilpotent (G ⧸ Ka) :=
        (Group.isPNilpotent_iff_isPGroup_quotient_piCore.mp (hPNil_all a ha)).isNilpotent
      have : Group.IsSolvable (G ⧸ K s) := ih fun p hp ↦ hs p (Finset.mem_insert_of_mem hp)
      let ψ : G →* (G ⧸ Ka) × (G ⧸ K s) := (QuotientGroup.mk' Ka).prod (QuotientGroup.mk' (K s))
      have hker : ψ.ker = K (insert a s) := by
        rw [MonoidHom.ker_prod, QuotientGroup.ker_mk', QuotientGroup.ker_mk']
        ext g; simp only [K, Subgroup.mem_inf, Subgroup.mem_iInf, Finset.mem_insert, Ka]
        exact ⟨fun ⟨hga, hgs⟩ p hp ↦ hp.elim (· ▸ hga) (hgs p),
          fun h ↦ ⟨h a (Or.inl rfl), fun p hp ↦ h p (Or.inr hp)⟩⟩
      exact ((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
        (QuotientGroup.quotientKerEquivRange ψ)).isSolvable_congr.mpr inferInstance
  let N : Subgroup G := K primesM; have : N.Normal := hNorm_K primesM
  have hGN_solv : Group.IsSolvable (G ⧸ N) := hsolv_K primesM fun _ h ↦ h
  have hN_ne : N ≠ ⊥ := fun hbot ↦ hnotG <| ((QuotientGroup.quotientMulEquivOfEq hbot).trans
    QuotientGroup.quotientBot).isSolvable_congr.mp hGN_solv
  have hcop_NM : Nat.Coprime (Nat.card N) (Nat.card M) := by
    by_contra hncop; let q := (Nat.gcd (Nat.card N) (Nat.card M)).minFac
    have hq : q.Prime := Nat.minFac_prime hncop; have : Fact q.Prime := ⟨hq⟩
    obtain ⟨x, hx_ord⟩ := exists_prime_orderOf_dvd_card' (G := N) q
      ((Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _))
    have hx_pi : (x : G) ∈ Subgroup.piCore ({q}ᶜ : Set ℕ) G :=
      (Subgroup.mem_iInf.mp ((Subgroup.mem_iInf.mp x.property) q)) (Nat.mem_primeFactors.mpr
        ⟨hq, (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _), Nat.card_pos.ne'⟩)
    exact (Subgroup.isPiGroup_piCore ({q}ᶜ : Set ℕ) G).mem_of_prime_dvd_orderOf
      (g := ⟨(x : G), hx_pi⟩) hq
      (by rw [Subgroup.orderOf_mk, ← Subgroup.orderOf_mk (x : G) x.property, hx_ord]) rfl
  have hdisj_NM : Disjoint N M := Subgroup.disjoint_def.mpr fun {x} hxN hxM ↦
    orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop_NM ▸ Nat.dvd_gcd
      (Subgroup.orderOf_mk x hxN ▸ _root_.orderOf_dvd_natCard (⟨x, hxN⟩ : N))
      (Subgroup.orderOf_mk x hxM ▸ _root_.orderOf_dvd_natCard (⟨x, hxM⟩ : M))))
  have hcomp_NM : N.IsComplement' M := Subgroup.isLocalComplement_top_iff.mp
    ⟨disjoint_iff.mp hdisj_NM, hM.2 (N ⊔ M) (lt_of_le_of_ne le_sup_right fun heq ↦
      hN_ne (eq_bot_iff.mpr fun x hx ↦ Subgroup.mem_bot.mpr
        (Subgroup.disjoint_def.mp hdisj_NM hx (le_sup_left.trans heq.symm.le hx))))⟩
  have hcop_N_idx : Nat.Coprime (Nat.card N) N.index := hcomp_NM.card_right ▸ hcop_NM
  let r := (Nat.card N).minFac
  have hr : r.Prime := Nat.minFac_prime (N.one_lt_card_iff_ne_bot.mpr hN_ne).ne'
  have : Fact r.Prime := ⟨hr⟩; obtain ⟨R₀⟩ : Nonempty (Sylow r N) := inferInstance
  let R₀G : Subgroup G := (R₀ : Subgroup N).map N.subtype
  have hR₀G_ne : R₀G ≠ ⊥ := fun hbot ↦ sylow_ne_bot_of_prime_dvd R₀ (Nat.minFac_dvd _)
    ((Subgroup.map_eq_bot_iff_of_injective _ N.subtype_injective).mp hbot)
  let NG : Subgroup G := Subgroup.normalizer (R₀G : Set G)
  have hN_sup_NG : N ⊔ NG = ⊤ := sup_comm NG N ▸ Sylow.normalizer_sup_eq_top R₀
  let N₀ : Subgroup NG := N.subgroupOf NG; have : N₀.Normal := Subgroup.normal_subgroupOf
  let ψ : NG →* G ⧸ N := (QuotientGroup.mk' N).comp NG.subtype
  have hψ_ker : ψ.ker = N₀ := by ext x; exact QuotientGroup.eq_one_iff (x : G)
  have hψ_surj : Function.Surjective ψ := fun q ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
    obtain ⟨n, hn, u, hu, rfl⟩ :=
      Subgroup.mem_sup_of_normal_left.mp (hN_sup_NG ▸ Subgroup.mem_top g)
    exact ⟨⟨u, hu⟩, by
      change QuotientGroup.mk' N u = QuotientGroup.mk' N (n * u)
      rw [map_mul, show QuotientGroup.mk' N n = 1 from (QuotientGroup.eq_one_iff n).mpr hn,
        one_mul]⟩
  have hN₀_idx : N₀.index = N.index := by
    rw [N₀.index_eq_card, N.index_eq_card]
    exact Nat.card_congr ((QuotientGroup.quotientMulEquivOfEq hψ_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj)).toEquiv
  obtain ⟨M₁', hcomp_M₁'⟩ := Subgroup.exists_right_complement'_of_coprime
    (hN₀_idx ▸ hcop_N_idx.coprime_dvd_left
      (Subgroup.card_comap_dvd_of_injective N NG.subtype NG.subtype_injective))
  obtain ⟨n, -, hM₁_conj⟩ := (isComplement'_map_of_normal_sup_eq_top N NG hN_sup_NG M₁'
    hcomp_M₁').exists_mem_map_conj_eq_of_isSolvable_quotient hcop_N_idx hcomp_NM
  let R : Subgroup G := R₀G.map (MulAut.conj n : G →* G)
  have hR_le_N : R ≤ N := fun _ ⟨x, hx, heq⟩ ↦
    heq ▸ ‹N.Normal›.conj_mem x (Subgroup.map_subtype_le _ hx) n
  have hR_ne : R ≠ ⊥ := fun hbot ↦
    hR₀G_ne ((Subgroup.map_eq_bot_iff_of_injective R₀G (MulAut.conj n).injective).mp hbot)
  have hR_not_M : ¬ R ≤ M := fun hRM ↦ hR_ne (eq_bot_iff.mpr fun x hx ↦
    Subgroup.mem_bot.mpr (Subgroup.disjoint_def.mp hdisj_NM (hR_le_N hx) (hRM hx)))
  have : R.Normal := Subgroup.normalizer_eq_top_iff.mp (eq_top_iff.mpr <|
    (hM.2 (R ⊔ M) (lt_of_le_of_ne le_sup_right fun heq ↦
      hR_not_M (le_sup_left.trans heq.symm.le))) ▸ sup_le Subgroup.le_normalizer
      (hM₁_conj ▸ (Subgroup.map_mono (Subgroup.map_subtype_le M₁')).trans_eq
        (Subgroup.map_equiv_normalizer_eq R₀G (MulAut.conj n))))
  have : Group.IsNilpotent R :=
    ((R₀.isPGroup.map N.subtype).map (MulAut.conj n : G →* G)).isNilpotent
  exact hnotG (step2_isSolvable_of_normal_ne_bot_of_isSolvable ihII hM hM_nil hodd_M hR_ne
    inferInstance)

private theorem thompson_mutual_induction :
    ∀ (m : ℕ) (G : Type u) [Group G] [Finite G], Nat.card G = m →
      ThompsonHypI G ∧ ThompsonHypII G := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro G _ _ hcard
    have ihI : ∀ (H : Type u) [Group H] [Finite H], Nat.card H < Nat.card G → ThompsonHypI H :=
      fun H _ _ hlt ↦ (ih (Nat.card H) (hcard ▸ hlt) H rfl).1
    have ihII : ∀ (H : Type u) [Group H] [Finite H], Nat.card H < Nat.card G → ThompsonHypII H :=
      fun H _ _ hlt ↦ (ih (Nat.card H) (hcard ▸ hlt) H rfl).2
    have hI : ThompsonHypI G := step1_main ihI ihII
    exact ⟨hI, step2_main ihII hI⟩

end ThompsonMutualInduction

/-! ### 4. Public theorems: Thompson's normal $p$-complement and odd maximality theorems -/

namespace Group

/-- **Thompson's Normal $p$-Complement Theorem**: if $p$ is an odd prime and
$P \in \mathrm{Syl}_p(G)$ of a finite group $G$ satisfies that both $C_G(Z(P))$ and
$N_G(J(P))$ are $p$-nilpotent, then $G$ is $p$-nilpotent. -/
theorem isPNilpotent_of_isPNilpotent_centralizer_center_and_normalizer_thompsonSubgroup
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G] (hodd : Odd p) (P : Sylow p G)
    (hCZ : Group.IsPNilpotent p ↥(Subgroup.centralizer
      (((Subgroup.center P).map (P : Subgroup G).subtype : Subgroup G) : Set G)))
    (hNJ : Group.IsPNilpotent p ↥(Subgroup.normalizer
      (((Subgroup.thompsonSubgroup' P).map (P : Subgroup G).subtype : Subgroup G) : Set G))) :
    Group.IsPNilpotent p G :=
  (thompson_mutual_induction (Nat.card G) G rfl).1 p hodd P hCZ hNJ

/-- **Thompson's Normal $p$-Complement Equivalence**: for an odd prime $p$ and a Sylow
$p$-subgroup $P \in \mathrm{Syl}_p(G)$ of a finite group $G$, $G$ is $p$-nilpotent if and only if
both $C_G(Z(P))$ and $N_G(J(P))$ are $p$-nilpotent. -/
theorem isPNilpotent_iff_isPNilpotent_centralizer_center_and_normalizer_thompsonSubgroup
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G] (hodd : Odd p) (P : Sylow p G) :
    Group.IsPNilpotent p G ↔
      Group.IsPNilpotent p ↥(Subgroup.centralizer
        (((Subgroup.center P).map (P : Subgroup G).subtype : Subgroup G) : Set G)) ∧
      Group.IsPNilpotent p ↥(Subgroup.normalizer
        (((Subgroup.thompsonSubgroup' P).map (P : Subgroup G).subtype : Subgroup G) : Set G)) :=
  ⟨fun hG ↦ ⟨hG.subgroup _, hG.subgroup _⟩,
   fun ⟨hCZ, hNJ⟩ ↦
     isPNilpotent_of_isPNilpotent_centralizer_center_and_normalizer_thompsonSubgroup
       hodd P hCZ hNJ⟩

/-- **Thompson's Odd Nilpotent Maximal Subgroup Theorem**: every finite group $G$ admitting a
nilpotent maximal subgroup $M$ of odd order is solvable. -/
theorem isSolvable_of_isCoatom_of_isNilpotent_of_odd_natCard
    {G : Type*} [Group G] [Finite G] {M : Subgroup G}
    (hM : IsCoatom M) (hM_nil : Group.IsNilpotent M) (hodd : Odd (Nat.card M)) :
    Group.IsSolvable G :=
  (thompson_mutual_induction (Nat.card G) G rfl).2 hM hM_nil hodd

/-! ### 5. Concrete `[Nontrivial]` positive ($A_4$) and sharpness ($\mathrm{Sym}(4)$) witnesses -/

section ConcreteWitnesses

private def a4_c₀ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2

private def a4_d₀ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3

private def s4_z : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3

private def s4_r₀ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3

private def s4_s₀ : Equiv.Perm (Fin 4) := Equiv.swap 0 2

private lemma perm_fin_four_card : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
  rw [Nat.card_perm, Nat.card_fin]; decide

private lemma s4_dihedral_mul :
    (∀ i j : Fin 4, s4_r₀ ^ (i + j).val = s4_r₀ ^ i.val * s4_r₀ ^ j.val) ∧
    (∀ i j : Fin 4, s4_s₀ * s4_r₀ ^ (j - i).val = s4_r₀ ^ i.val * (s4_s₀ * s4_r₀ ^ j.val)) ∧
    (∀ i j : Fin 4, s4_s₀ * s4_r₀ ^ (i + j).val = (s4_s₀ * s4_r₀ ^ i.val) * s4_r₀ ^ j.val) ∧
    (∀ i j : Fin 4, s4_r₀ ^ (j - i).val = (s4_s₀ * s4_r₀ ^ i.val) * (s4_s₀ * s4_r₀ ^ j.val)) :=
  ⟨by decide, by decide, by decide, by decide⟩

private lemma isPNilpotent_center_thompson_forall_sylow {p : ℕ} [Fact p.Prime] {G : Type*}
    [Group G] [Finite G] (P₀ : Sylow p G)
    (hCZ₀ : Group.IsPNilpotent p ↥(Subgroup.centralizer
      (((Subgroup.center P₀).map (P₀ : Subgroup G).subtype : Subgroup G) : Set G)))
    (hNJ₀ : Group.IsPNilpotent p ↥(Subgroup.normalizer
      (((Subgroup.thompsonSubgroup' P₀).map (P₀ : Subgroup G).subtype : Subgroup G) : Set G))) :
    ∀ P : Sylow p G,
      Group.IsPNilpotent p ↥(Subgroup.centralizer
        (((Subgroup.center P).map (P : Subgroup G).subtype : Subgroup G) : Set G)) ∧
      Group.IsPNilpotent p ↥(Subgroup.normalizer
        (((Subgroup.thompsonSubgroup' P).map
          (P : Subgroup G).subtype : Subgroup G) : Set G)) := fun P ↦ by
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P₀ P; let cconj := MulAut.conj g
  let eP : P₀ ≃* P := ((P₀ : Subgroup G).equivMapOfInjective (cconj : G →* G)
    cconj.injective).trans (MulEquiv.subgroupCongr (congrArg Sylow.toSubgroup hg))
  have hcomp : (P : Subgroup G).subtype.comp (eP : P₀ →* P) =
      (cconj : G →* G).comp (P₀ : Subgroup G).subtype := by ext x; rfl
  exact ⟨((cconj.subgroupMap _).trans (MulEquiv.subgroupCongr
      (by rw [map_center_eq_of_comp eP hcomp]; exact map_equiv_centralizer_eq _ cconj))
    ).isPNilpotent_congr.mp hCZ₀,
    ((cconj.subgroupMap _).trans (MulEquiv.subgroupCongr
      (by rw [map_thompsonSubgroup_eq_of_comp eP hcomp]
          exact Subgroup.map_equiv_normalizer_eq _ cconj))).isPNilpotent_congr.mp hNJ₀⟩

/-- **Positive Thompson Witness ($A_4$ at $p = 3$)**: the non-abelian, non-nilpotent alternating
group $A_4$ has both $C_{A_4}(Z(P))$ and $N_{A_4}(J(P))$ $3$-nilpotent for every Sylow
$3$-subgroup $P$, and is $3$-nilpotent. -/
theorem thompson_three_witness_alternatingGroup_fin_four :
    Nontrivial (alternatingGroup (Fin 4)) ∧
    ¬ IsMulCommutative (alternatingGroup (Fin 4)) ∧
    ¬ Group.IsNilpotent (alternatingGroup (Fin 4)) ∧
    (∀ P : Sylow 3 (alternatingGroup (Fin 4)),
      Group.IsPNilpotent 3 ↥(Subgroup.centralizer
        (((Subgroup.center P).map
          (P : Subgroup (alternatingGroup (Fin 4))).subtype :
            Subgroup (alternatingGroup (Fin 4))) : Set (alternatingGroup (Fin 4)))) ∧
      Group.IsPNilpotent 3 ↥(Subgroup.normalizer
        (((Subgroup.thompsonSubgroup' P).map
          (P : Subgroup (alternatingGroup (Fin 4))).subtype :
            Subgroup (alternatingGroup (Fin 4))) : Set (alternatingGroup (Fin 4))))) ∧
    Group.IsPNilpotent 3 (alternatingGroup (Fin 4)) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let c : alternatingGroup (Fin 4) := ⟨a4_c₀, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  let d : alternatingGroup (Fin 4) := ⟨a4_d₀, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  have hcard_A4 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    have hm := (alternatingGroup (Fin 4)).card_mul_index
    rw [alternatingGroup.index_eq_two, perm_fin_four_card] at hm; omega
  have hc_ord : orderOf c = 3 := by
    rw [Subgroup.orderOf_mk]; exact orderOf_eq_prime (by decide) (by decide)
  let P₀sub : Subgroup (alternatingGroup (Fin 4)) := Subgroup.zpowers c
  have hP₀_card : Nat.card P₀sub = 3 := by rw [Nat.card_zpowers, hc_ord]
  have hP₀_p : IsPGroup 3 P₀sub := IsPGroup.of_card (n := 1) (by rw [pow_one, hP₀_card])
  let P₀ : Sylow 3 (alternatingGroup (Fin 4)) := hP₀_p.toSylow (by
    have hm := P₀sub.card_mul_index; rw [hP₀_card, hcard_A4] at hm; omega)
  have hnorm_P₀ : Subgroup.normalizer (P₀sub : Set (alternatingGroup (Fin 4))) = P₀sub := by
    refine le_antisymm (fun g hg ↦ ?_) Subgroup.le_normalizer
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp
      ((Subgroup.mem_normalizer_iff.mp hg c).mp (Subgroup.mem_zpowers c))
    have hk' : a4_c₀ ^ (k % 3).toNat = g.val * a4_c₀ * g.val⁻¹ := by
      have hmod : c ^ k = c ^ (k % 3).toNat := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k (by decide)),
          ← zpow_mod_orderOf c k, hc_ord]; rfl
      exact congrArg Subtype.val (hmod.symm.trans hk)
    have hconj : g.val * a4_c₀ * g.val⁻¹ = 1 ∨ g.val * a4_c₀ * g.val⁻¹ = a4_c₀ ∨
        g.val * a4_c₀ * g.val⁻¹ = a4_c₀ ^ 2 := by
      have := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 3)
      rw [← hk']; rcases (by omega : (k % 3).toNat = 0 ∨ (k % 3).toNat = 1 ∨
        (k % 3).toNat = 2) with h | h | h <;> rw [h] <;> simp
    rcases (by decide : ∀ x : Equiv.Perm (Fin 4), Equiv.Perm.sign x = 1 →
        (x * a4_c₀ * x⁻¹ = 1 ∨ x * a4_c₀ * x⁻¹ = a4_c₀ ∨ x * a4_c₀ * x⁻¹ = a4_c₀ ^ 2) →
        x = 1 ∨ x = a4_c₀ ∨
            x = a4_c₀ ^ 2) g.val (Equiv.Perm.mem_alternatingGroup.mp g.property) hconj
      with h1 | h2 | h3
    · exact (Subtype.ext h1 : g = 1) ▸ P₀sub.one_mem
    · exact (Subtype.ext h2 : g = c) ▸ Subgroup.mem_zpowers c
    · exact (Subtype.ext h3 : g = c ^ 2) ▸ P₀sub.pow_mem (Subgroup.mem_zpowers c) 2
  have hnot_nil : ¬ Group.IsNilpotent (alternatingGroup (Fin 4)) := fun hnil ↦
    (Subgroup.lt_normalizer_of_lt_top (lt_top_iff_ne_top.mpr fun htop ↦ by
      have h12 := htop ▸ Subgroup.card_top (G := alternatingGroup (Fin 4))
      rw [hP₀_card, hcard_A4] at h12; omega)).ne hnorm_P₀.symm
  let _ : CommGroup P₀ := (isCyclic_of_prime_card (show Nat.card P₀ = 3 from hP₀_card)).commGroup
  have hCZ₀ : Group.IsPNilpotent 3 ↥(Subgroup.centralizer
      (((Subgroup.center P₀).map (P₀ : Subgroup (alternatingGroup (Fin 4))).subtype :
        Subgroup (alternatingGroup (Fin 4))) : Set (alternatingGroup (Fin 4)))) := by
    rw [show (Subgroup.center P₀).map (P₀ : Subgroup (alternatingGroup (Fin 4))).subtype = P₀sub
      by rw [Subgroup.center_eq_top, Subgroup.map_top, Subgroup.range_subtype]; rfl]
    exact (hP₀_p.to_le ((Subgroup.centralizer_le_normalizer _).trans hnorm_P₀.le)).isPNilpotent
  have hNJ₀ : Group.IsPNilpotent 3 ↥(Subgroup.normalizer
      (((Subgroup.thompsonSubgroup' P₀).map (P₀ : Subgroup (alternatingGroup (Fin 4))).subtype :
        Subgroup (alternatingGroup (Fin 4))) : Set (alternatingGroup (Fin 4)))) := by
    rw [show (Subgroup.thompsonSubgroup' P₀).map
        (P₀ : Subgroup (alternatingGroup (Fin 4))).subtype = P₀sub by
      rw [eq_top_iff.mpr (Subgroup.center_eq_top.symm.trans_le
        Subgroup.center_le_thompsonSubgroup), Subgroup.map_top, Subgroup.range_subtype]; rfl,
      hnorm_P₀]
    exact hP₀_p.isPNilpotent
  exact ⟨⟨⟨1, c, fun h ↦ absurd (congrArg Subtype.val h) (by decide)⟩⟩,
    fun _ ↦ absurd (congrArg Subtype.val (mul_comm' c d)) (by decide), hnot_nil,
    isPNilpotent_center_thompson_forall_sylow P₀ hCZ₀ hNJ₀,
    isPNilpotent_of_isPNilpotent_centralizer_center_and_normalizer_thompsonSubgroup
      (by decide : Odd 3) P₀ hCZ₀ hNJ₀⟩

/-- **Odd-Prime Sharpness Witness ($\mathrm{Sym}(4)$ at $p = 2$)**: in $\mathrm{Sym}(4)$, for
every Sylow $2$-subgroup $P \in \mathrm{Syl}_2(\mathrm{Sym}(4))$, both $C_{\mathrm{Sym}(4)}(Z(P))$
and $N_{\mathrm{Sym}(4)}(J(P))$ are $2$-nilpotent (in fact equal to $P$), yet $\mathrm{Sym}(4)$ is
not $2$-nilpotent, demonstrating sharpness of the oddness hypothesis `Odd p`. -/
theorem thompson_two_sharpness_perm_fin_four :
    Nontrivial (Equiv.Perm (Fin 4)) ∧
    ¬ IsMulCommutative (Equiv.Perm (Fin 4)) ∧
    (∀ P : Sylow 2 (Equiv.Perm (Fin 4)),
      Group.IsPNilpotent 2 ↥(Subgroup.centralizer
        (((Subgroup.center P).map
          (P : Subgroup (Equiv.Perm (Fin 4))).subtype :
            Subgroup (Equiv.Perm (Fin 4))) : Set (Equiv.Perm (Fin 4)))) ∧
      Group.IsPNilpotent 2 ↥(Subgroup.normalizer
        (((Subgroup.thompsonSubgroup' P).map
          (P : Subgroup (Equiv.Perm (Fin 4))).subtype :
            Subgroup (Equiv.Perm (Fin 4))) : Set (Equiv.Perm (Fin 4))))) ∧
    ¬ Group.IsPNilpotent 2 (Equiv.Perm (Fin 4)) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  let P₀sub : Subgroup (Equiv.Perm (Fin 4)) := Subgroup.centralizer ({s4_z} : Set _)
  have hmem_P₀ : ∀ g : Equiv.Perm (Fin 4), g ∈ P₀sub ↔ s4_z * g = g * s4_z := fun g ↦ by
    simp [P₀sub, Subgroup.mem_centralizer_iff]
  have hP₀_card : Nat.card P₀sub = 8 := by
    have hdec : ({g : Equiv.Perm (Fin 4) | s4_z * g = g * s4_z} : Finset _).card = 8 := by decide
    rwa [Nat.card_congr (Equiv.subtypeEquivRight hmem_P₀), Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  have hP₀_p : IsPGroup 2 P₀sub := IsPGroup.of_card (n := 3) (by rw [hP₀_card]; decide)
  let P₀ : Sylow 2 (Equiv.Perm (Fin 4)) := hP₀_p.toSylow (by
    have hm := P₀sub.card_mul_index; rw [hP₀_card, perm_fin_four_card] at hm; omega)
  have hz_P₀ : s4_z ∈ P₀sub := (hmem_P₀ s4_z).mpr rfl
  have hr₀_P₀ : s4_r₀ ∈ P₀sub := (hmem_P₀ s4_r₀).mpr (by decide)
  have hs₀_P₀ : s4_s₀ ∈ P₀sub := (hmem_P₀ s4_s₀).mpr (by decide)
  let φ : DihedralGroup 4 →* P₀sub :=
    { toFun := fun x ↦ match x with
        | DihedralGroup.r i => ⟨s4_r₀ ^ i.val, P₀sub.pow_mem hr₀_P₀ i.val⟩
        | DihedralGroup.sr i =>
            ⟨s4_s₀ * s4_r₀ ^ i.val, P₀sub.mul_mem hs₀_P₀ (P₀sub.pow_mem hr₀_P₀ i.val)⟩
      map_one' := Subtype.ext (by change s4_r₀ ^ (0 : Fin 4).val = 1; decide)
      map_mul' := by
        rintro (i | i) (j | j)
        exacts [Subtype.ext (s4_dihedral_mul.1 i j), Subtype.ext (s4_dihedral_mul.2.1 i j),
          Subtype.ext (s4_dihedral_mul.2.2.1 i j), Subtype.ext (s4_dihedral_mul.2.2.2 i j)] }
  have hφ_inj : Function.Injective φ := (injective_iff_map_eq_one φ).mpr fun x hx ↦ by
    rcases x with i | i
    · exact congrArg DihedralGroup.r
        ((by decide : ∀ i : Fin 4, s4_r₀ ^ i.val = 1 → i = 0) i (congrArg Subtype.val hx))
    · exact absurd (congrArg Subtype.val hx)
        ((by decide : ∀ i : Fin 4, s4_s₀ * s4_r₀ ^ i.val ≠ 1) i)
  let _ : Fintype P₀sub := Fintype.ofFinite P₀sub
  let eD8 : DihedralGroup 4 ≃* P₀sub := MulEquiv.ofBijective φ
    ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, DihedralGroup.nat_card,
        hP₀_card]⟩)
  have hz_center : ⟨s4_z, hz_P₀⟩ ∈ Subgroup.center P₀sub :=
    Subgroup.mem_center_iff.mpr fun g ↦ Subtype.ext ((hmem_P₀ g.val).mp g.property).symm
  have hZ_sub : ∀ x ∈ Subgroup.center P₀sub,
      (x : Equiv.Perm (Fin 4)) = 1 ∨ (x : Equiv.Perm (Fin 4)) = s4_z := fun x hx ↦
    (by decide : ∀ g : Equiv.Perm (Fin 4), s4_z * g = g * s4_z → s4_r₀ * g = g * s4_r₀ →
        s4_s₀ * g = g * s4_s₀ → g = 1 ∨ g = s4_z)
      x.val ((hmem_P₀ x.val).mp x.property)
      (congrArg Subtype.val (Subgroup.mem_center_iff.mp hx ⟨s4_r₀, hr₀_P₀⟩))
      (congrArg Subtype.val (Subgroup.mem_center_iff.mp hx ⟨s4_s₀, hs₀_P₀⟩))
  have hCZ₀_eq : Subgroup.centralizer
      (((Subgroup.center P₀).map (P₀ : Subgroup (Equiv.Perm (Fin 4))).subtype :
        Subgroup (Equiv.Perm (Fin 4))) : Set (Equiv.Perm (Fin 4))) ≤ P₀sub := fun g hg ↦
    (hmem_P₀ g).mpr (Subgroup.mem_centralizer_iff.mp hg s4_z ⟨⟨s4_z, hz_P₀⟩, hz_center, rfl⟩)
  have hNJ₀_eq : Subgroup.normalizer
      (((Subgroup.thompsonSubgroup' P₀).map (P₀ : Subgroup (Equiv.Perm (Fin 4))).subtype :
        Subgroup (Equiv.Perm (Fin 4))) : Set (Equiv.Perm (Fin 4))) ≤ P₀sub := by
    rw [show (Subgroup.thompsonSubgroup' P₀).map (P₀ : Subgroup (Equiv.Perm (Fin 4))).subtype =
        P₀sub by
      change (Subgroup.thompsonSubgroup' P₀sub).map P₀sub.subtype = P₀sub
      rw [← eD8.map_thompsonSubgroup, Subgroup.thompsonSubgroup_dihedralGroup_four,
        Subgroup.map_top, MonoidHom.range_eq_top.mpr eD8.surjective, Subgroup.map_top,
        Subgroup.range_subtype]]
    intro g hg; rw [Subgroup.mem_normalizer_iff_map_conj_eq] at hg
    let ψ : MulAut P₀sub := ((MulAut.conj g).subgroupMap P₀sub).trans (MulEquiv.subgroupCongr hg)
    have hz_char : ψ ⟨s4_z, hz_P₀⟩ ∈ Subgroup.center P₀sub := by
      rw [← (inferInstance : (Subgroup.center P₀sub).Characteristic).fixed ψ.symm]
      change ψ.symm (ψ ⟨s4_z, hz_P₀⟩) ∈ Subgroup.center P₀sub; rwa [ψ.symm_apply_apply]
    rcases hZ_sub _ hz_char with h1 | h2
    · change g * s4_z * g⁻¹ = 1 at h1
      exact absurd (mul_left_cancel
        ((mul_inv_eq_iff_eq_mul.mp h1).trans (by simp : 1 * g = g * 1))) (by decide)
    · change g * s4_z * g⁻¹ = s4_z at h2
      exact (hmem_P₀ g).mpr (mul_inv_eq_iff_eq_mul.mp h2).symm
  exact ⟨⟨⟨1, Equiv.swap 0 1, by decide⟩⟩,
    fun _ ↦ absurd (mul_comm' (Equiv.swap (0 : Fin 4) 1) (Equiv.swap 1 2)) (by decide),
    isPNilpotent_center_thompson_forall_sylow P₀ (hP₀_p.to_le hCZ₀_eq).isPNilpotent
      (hP₀_p.to_le hNJ₀_eq).isPNilpotent,
    Group.not_isPNilpotent_two_perm_fin_four⟩

end ConcreteWitnesses

end Group

end
