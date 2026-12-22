module

public import PaperLib.GroupTheory.Finite.Fitting
public import PaperLib.GroupTheory.Finite.Hall.PiGroup
public import PaperLib.GroupTheory.Finite.UpperPSeries
public import PaperLib.GroupTheory.PGroup.AgemoOhm
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import PaperLib.GroupTheory.Finite.PiNilpotent
import Mathlib.GroupTheory.IndexNormal
import Mathlib.Tactic.Group

/-!
# $p$-Core Centralizer Stability and Subgroup-Ohm Membership

This module develops two foundational lemmas around the $p$-core $O_p(G)$ of a finite group and
the subgroup-ohm functor $\Omega_1(Z)$ from `PaperLib.GroupTheory.PGroup.AgemoOhm` under
standard Lean axioms, together with a concrete `[Nontrivial]` non-abelian witness on
`DihedralGroup 9`:

- **Commutative subgroup-ohm membership**: when $Z \le G$ is commutative (`[IsMulCommutative Z]`),
  the elements of $Z.\mathrm{ohm}\;p\;k$ are precisely those $x \in Z$ with $x^{p^k} = 1$, without
  invoking subgroup closure.
- **Quotient and $p$-nilpotent normal subgroup absorption**: $O_p(G / O_p(G)) = \bot$, and when
  $O_{p'}(G) = \bot$, every normal $p$-nilpotent subgroup of $G$ lies inside $O_p(G)$.
- **Thompson $p$-core centralizer theorem**: if $Z \trianglelefteq G$ is an abelian normal
  subgroup satisfying $Z \le O_p(G)$ and $C_G(Z) = O_p(G)$, then
  $C_G(\Omega_1(Z)) = O_p(G)$ (proved by stabilizing the descending $p^k$-torsion chain in $Z$).
- **Non-abelian witness**: on `DihedralGroup 9` of order $18$ at $p = 3$, the subgroup
  $Z = O_3(D_{18}) = \langle r(1) \rangle$ has order $9$, $\Omega_1(Z) = \langle r(3) \rangle < Z$
  has order $3$, and both satisfy $C_{D_{18}}(Z) = O_3(D_{18}) = C_{D_{18}}(\Omega_1(Z))$.

## Main declarations

- `Subgroup.mem_ohm_iff_pow_eq_one_of_isMulCommutative`: elementwise characterization of
  `Z.ohm p k` when `[IsMulCommutative Z]`.
- `Subgroup.pCore_quotient_pCore_eq_bot`: $O_p(G / O_p(G)) = \bot$ for finite $G$ and prime $p$.
- `Subgroup.le_pCore_of_piCore_compl_eq_bot_of_isPNilpotent`: when $O_{p'}(G) = \bot$, every normal
  $p$-nilpotent subgroup $C \trianglelefteq G$ satisfies $C \le O_p(G)$.
- `Subgroup.centralizer_ohm_one_eq_pCore`: $C_G(Z.\mathrm{ohm}\;p\;1) = O_p(G)$ whenever
  $Z \trianglelefteq G$ is abelian, $Z \le O_p(G)$, and $C_G(Z) = O_p(G)$.
- `Subgroup.pCoreCentralizer_three_witness_dihedralGroup_nine`: concrete `[Nontrivial]` non-abelian
  witness on `DihedralGroup 9` at $p = 3$.

## References

* Jiangtao Shi, Fanjie Xu, Na Li, *On an extension of Shlyk's theorem*, arXiv:2506.02885 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open scoped IsMulCommutative

namespace Subgroup

/-! ### 1. Commutative subgroup-ohm membership and $p$-core absorption -/

section Basic

/-- In any ambient group `G`, if a subgroup `Z : Subgroup G` is commutative
(`[IsMulCommutative Z]`), then `x ∈ Z.ohm p k` holds if and only if `x ∈ Z` and
`x ^ (p ^ k) = 1`. -/
@[simp, grind =]
theorem mem_ohm_iff_pow_eq_one_of_isMulCommutative {p k : ℕ} {G : Type*} [Group G]
    (Z : Subgroup G) [IsMulCommutative Z] {x : G} :
    x ∈ Z.ohm p k ↔ x ∈ Z ∧ x ^ (p ^ k) = 1 := by
  let S : Subgroup G :=
    { carrier := {g ∈ (Z : Set G) | g ^ (p ^ k) = 1}
      mul_mem' := by
        rintro a b ⟨ha, hap⟩ ⟨hb, hbp⟩
        have hcomm : Commute a b := congrArg Subtype.val (mul_comm' (⟨a, ha⟩ : Z) ⟨b, hb⟩)
        exact ⟨Z.mul_mem ha hb, by rw [hcomm.mul_pow, hap, hbp, mul_one]⟩
      one_mem' := ⟨Z.one_mem, one_pow (p ^ k)⟩
      inv_mem' := by
        rintro a ⟨ha, hap⟩
        exact ⟨Z.inv_mem ha, by rw [inv_pow, hap, inv_one]⟩ }
  have hS : Z.ohm p k = S :=
    le_antisymm (ohm_le_iff.mpr fun y hy hpow ↦ ⟨hy, hpow⟩)
      fun y hy ↦ mem_ohm_of_pow_eq_one hy.1 hy.2
  exact SetLike.ext_iff.mp hS x

/-- Taking the quotient of a finite group `G` by its $p$-core kills the $p$-core:
`Subgroup.pCore p (G ⧸ Subgroup.pCore p G) = ⊥`. -/
@[simp]
theorem pCore_quotient_pCore_eq_bot' {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G] :
    Subgroup.pCore p (G ⧸ Subgroup.pCore p G) = ⊥ := by
  let Q := Subgroup.pCore p G
  let π := QuotientGroup.mk' Q
  let Kbar := Subgroup.pCore p (G ⧸ Q)
  let K : Subgroup G := Kbar.comap π
  have : K.Normal := Subgroup.Normal.comap inferInstance π
  have hQK : Q ≤ K := (QuotientGroup.ker_mk' Q).symm.le.trans (MonoidHom.ker_le_comap π Kbar)
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp (Subgroup.isPGroup_pCore p G)
  obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp (Subgroup.isPGroup_pCore p (G ⧸ Q))
  let f : K →* Kbar := (π.comp K.subtype).codRestrict Kbar fun x ↦ x.property
  have hf_surj : Function.Surjective f := by
    rintro ⟨q, hq⟩; obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Q q; exact ⟨⟨g, hq⟩, rfl⟩
  have hf_ker : f.ker = Q.subgroupOf K := by
    ext x; rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff]
    exact QuotientGroup.eq_one_iff (x : G)
  have hcard_K : Nat.card K = p ^ (b + a) := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (Q.subgroupOf K),
      Nat.card_congr ((QuotientGroup.quotientMulEquivOfEq hf_ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective f hf_surj)).toEquiv,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hQK).toEquiv, hb, ha, pow_add]
  have hK_le_Q : K ≤ Q :=
    Subgroup.le_pCore_iff_of_normal.mpr (IsPGroup.iff_card.mpr ⟨b + a, hcard_K⟩)
  change Kbar = ⊥
  rw [← Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective Q) Kbar,
    ← le_bot_iff, Subgroup.map_le_iff_le_comap]
  intro x hx; rw [Subgroup.mem_comap, Subgroup.mem_bot]
  exact (QuotientGroup.eq_one_iff x).mpr (hK_le_Q hx)

/-- If a finite group `G` has trivial $p'$-core (`O_{p'}(G) = ⊥`), then every normal
$p$-nilpotent subgroup `C ◁ G` is a $p$-group and hence satisfies `C ≤ O_p(G)`. -/
theorem le_pCore_of_piCore_compl_eq_bot_of_isPNilpotent {p : ℕ} {G : Type*} [Group G] [Finite G]
    (hOp' : Subgroup.piCore ({p}ᶜ : Set ℕ) G = ⊥)
    {C : Subgroup G} [C.Normal] (hC : Group.IsPNilpotent p C) :
    C ≤ Subgroup.pCore p G := by
  let OC : Subgroup C := Subgroup.piCore ({p}ᶜ : Set ℕ) C
  have : (OC.map C.subtype).Normal := ConjAct.normal_of_characteristic_of_normal
  have hOC_le : OC.map C.subtype ≤ Subgroup.piCore ({p}ᶜ : Set ℕ) G :=
    Subgroup.le_piCore_of_isPiGroup ((Subgroup.isPiGroup_piCore ({p}ᶜ : Set ℕ) C).map C.subtype)
  have hOC_bot : OC = ⊥ := (Subgroup.map_eq_bot_iff_of_injective OC C.subtype_injective).mp
    (le_bot_iff.mp (hOp' ▸ hOC_le))
  have hC_p : IsPGroup p C :=
    ((Group.isPNilpotent_iff_isPGroup_quotient_piCore.mp hC).of_equiv
      (QuotientGroup.quotientMulEquivOfEq hOC_bot)).of_equiv QuotientGroup.quotientBot
  exact Subgroup.le_pCore_iff_of_normal.mpr hC_p

end Basic

/-! ### 2. Thompson $p$-core centralizer theorem for $\Omega_1(Z)$ -/

section CentralizerOhmOne

/-- **Thompson $p$-core centralizer stability**: in a finite group `G` with prime `p`, if `Z ◁ G`
is an abelian normal subgroup satisfying `Z ≤ O_p(G)` and `C_G(Z) = O_p(G)`, then the centralizer
of its elementary abelian $p$-torsion subgroup `Z.ohm p 1` still equals `O_p(G)`. -/
theorem centralizer_ohm_one_eq_pCore {p : ℕ} [hp : Fact p.Prime] {G : Type*} [Group G] [Finite G]
    {Z : Subgroup G} [Z.Normal] [IsMulCommutative Z] (hZ : Z ≤ Subgroup.pCore p G)
    (hCZ : Subgroup.centralizer (Z : Set G) = Subgroup.pCore p G) :
    Subgroup.centralizer (Z.ohm p 1 : Set G) = Subgroup.pCore p G := by
  let Q := Subgroup.pCore p G
  let V : Subgroup G := Z.ohm p 1
  have : V.Normal := Subgroup.ohm_normal
  let CV := Subgroup.centralizer (V : Set G)
  have : CV.Normal := Subgroup.normal_centralizer
  have hQ_le_CV : Q ≤ CV := by
    change Subgroup.pCore p G ≤ Subgroup.centralizer (V : Set G)
    rw [← hCZ]; exact Subgroup.centralizer_le Subgroup.ohm_le_self
  refine le_antisymm (Subgroup.le_pCore_iff_of_normal.mpr ?_) hQ_le_CV
  rw [← isPiGroup_singleton_iff_isPGroup, isPiGroup_iff_prime_dvd_card]
  intro r hr hr_dvd; rw [Set.mem_singleton_iff]; by_contra hrp
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨c, hc_ord⟩ := exists_prime_orderOf_dvd_card' (G := CV) r hr_dvd
  let Qact : Subgroup CV := Subgroup.zpowers c
  have hQact_pi : IsPiGroup ({p} : Set ℕ)ᶜ Qact :=
    isPiGroup_iff_prime_dvd_card.mpr fun s hs hdvd hsp ↦ hrp <| by
      rw [Nat.card_zpowers, hc_ord] at hdvd
      exact ((Nat.prime_dvd_prime_iff_eq hs hr).mp hdvd).symm.trans (Set.mem_singleton_iff.mp hsp)
  have hZ_p : IsPGroup p Z := (Subgroup.isPGroup_pCore p G).to_le hZ
  obtain ⟨e, he_card⟩ := IsPGroup.iff_card.mp hZ_p
  let _instCommZ : CommGroup Z := ⟨mul_comm'⟩
  let eAddZ : Multiplicative (Additive Z) ≃* Z :=
    { toFun := fun x ↦ Additive.toMul (Multiplicative.toAdd x)
      invFun := fun z ↦ Multiplicative.ofAdd (Additive.ofMul z)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  have hAddZ_pi : IsPiGroup ({p} : Set ℕ) (Multiplicative (Additive Z)) :=
    (isPiGroup_singleton_iff_isPGroup.mpr hZ_p).of_equiv eAddZ.symm
  let α : Qact →* Multiplicative (AddAut (Additive Z)) :=
    { toFun := fun q ↦ Multiplicative.ofAdd (MulAut.conjNormal (H := Z) (q.val : G)).toAdditive
      map_one' := by
        change Multiplicative.ofAdd (MulAut.conjNormal (H := Z) (1 : G)).toAdditive = 1
        simp [map_one]; rfl
      map_mul' := fun a b ↦ by
        change Multiplicative.ofAdd
            (MulAut.conjNormal (H := Z) ((a.val : G) * (b.val : G))).toAdditive =
          Multiplicative.ofAdd (MulAut.conjNormal (H := Z) (a.val : G)).toAdditive *
          Multiplicative.ofAdd (MulAut.conjNormal (H := Z) (b.val : G)).toAdditive
        rw [map_mul]; rfl }
  let chain : ℕ → AddSubgroup (Additive Z) :=
    fun i ↦ Subgroup.toAddSubgroup (((⊤ : Subgroup Z).ohm p (e - i)))
  have h0 : chain 0 = ⊤ := by
    ext x
    change Additive.toMul x ∈ (⊤ : Subgroup Z).ohm p (e - 0) ↔ x ∈ (⊤ : AddSubgroup (Additive Z))
    rw [Subgroup.mem_top_ohm_iff_pow_eq_one, Nat.sub_zero, ← he_card, pow_card_eq_one']
    exact ⟨fun _ ↦ AddSubgroup.mem_top x, fun _ ↦ rfl⟩
  have he : chain e = ⊥ := by
    ext x
    change Additive.toMul x ∈ (⊤ : Subgroup Z).ohm p (e - e) ↔ x ∈ (⊥ : AddSubgroup (Additive Z))
    rw [Nat.sub_self, Subgroup.ohm_zero_right, Subgroup.mem_bot, AddSubgroup.mem_bot]
    rfl
  have hanti : ∀ i < e, chain (i + 1) ≤ chain i := fun i hi x hx ↦ by
    change Additive.toMul x ∈ (⊤ : Subgroup Z).ohm p (e - (i + 1)) at hx
    change Additive.toMul x ∈ (⊤ : Subgroup Z).ohm p (e - i)
    rw [Subgroup.mem_top_ohm_iff_pow_eq_one] at hx ⊢
    have hsub : e - i = (e - (i + 1)) + 1 := by omega
    rw [hsub, pow_succ, pow_mul, hx, one_pow]
  have hstab_mul : ∀ {g : G}, g ∈ CV → ∀ (k : ℕ) (z : Z),
      z ∈ (⊤ : Subgroup Z).ohm p (k + 1) →
      z⁻¹ * MulAut.conjNormal (H := Z) g z ∈ (⊤ : Subgroup Z).ohm p k := by
    intro g hgCV k; induction k with
    | zero =>
      intro z hz
      rw [Subgroup.mem_top_ohm_iff_pow_eq_one, pow_one] at hz
      have hzV : (z : G) ∈ V :=
        (Subgroup.mem_ohm_iff_pow_eq_one_of_isMulCommutative Z).mpr
          ⟨z.property, by rw [pow_one]; exact congrArg Subtype.val hz⟩
      have hcomm : (z : G) * g = g * (z : G) :=
        Subgroup.mem_centralizer_iff.mp hgCV (z : G) hzV
      have hfix : MulAut.conjNormal (H := Z) g z = z := Subtype.ext <| by
        change g * (z : G) * g⁻¹ = (z : G); rw [← hcomm, mul_inv_cancel_right]
      rw [hfix, inv_mul_cancel, Subgroup.ohm_zero_right, Subgroup.mem_bot]
    | succ m ihm =>
      intro z hz
      rw [Subgroup.mem_top_ohm_iff_pow_eq_one] at hz ⊢
      have hzp : z ^ p ∈ (⊤ : Subgroup Z).ohm p (m + 1) := by
        rw [Subgroup.mem_top_ohm_iff_pow_eq_one, ← pow_mul, ← pow_succ']
        exact hz
      have hstep := ihm (z ^ p) hzp
      rw [Subgroup.mem_top_ohm_iff_pow_eq_one] at hstep
      rw [pow_succ', pow_mul, mul_pow, inv_pow, ← map_pow]
      exact hstep
  have hstab : ∀ q : Qact, ∀ i < e, ∀ x ∈ chain i, -x + (α q).toAdd x ∈ chain (i + 1) :=
    fun q i hi x hx ↦ by
      have hsub : e - i = (e - (i + 1)) + 1 := by omega
      exact hstab_mul q.val.property (e - (i + 1)) (Additive.toMul x) (hsub ▸ hx)
  have htriv := eq_one_of_isPiGroup_compl_stabilizes_chain hQact_pi hAddZ_pi α chain e h0 he
    (fun _ ↦ inferInstance) hanti hstab ⟨c, Subgroup.mem_zpowers c⟩
  have hc_mem_Q : (c : G) ∈ Q := by
    change (c : G) ∈ Subgroup.pCore p G
    rw [← hCZ, Subgroup.mem_centralizer_iff]; intro z hz
    have hconj : (c : G) * z * (c : G)⁻¹ = z :=
      congrArg Subtype.val (congrArg Additive.toMul (htriv (Additive.ofMul ⟨z, hz⟩)))
    calc z * (c : G) = ((c : G) * z * (c : G)⁻¹) * (c : G) := by rw [hconj]
      _ = (c : G) * z := by group
  have hord_Q : orderOf (⟨(c : G), hc_mem_Q⟩ : Q) = r := by
    rw [Subgroup.orderOf_mk, ← Subgroup.orderOf_mk (H := CV) (c : G) c.property, hc_ord]
  obtain ⟨t, ht⟩ := Subgroup.isPGroup_pCore p G ⟨(c : G), hc_mem_Q⟩
  exact hrp ((Nat.prime_dvd_prime_iff_eq hr hp.out).mp
    (hr.dvd_of_dvd_pow (hord_Q ▸ orderOf_dvd_of_pow_eq_one ht)))

end CentralizerOhmOne

/-! ### 3. Concrete `[Nontrivial]` non-abelian witness on `DihedralGroup 9` -/

section Witness

/-- On the non-abelian dihedral group `DihedralGroup 9` ($D_{18}$ of order $18$) at $p = 3$, the
$3$-core $Z = O_3(D_{18}) = \langle r(1) \rangle$ is abelian of order $9$,
$\Omega_1(Z) = \langle r(3) \rangle < Z$ is a proper subgroup of order $3$, and both have
centralizer equal to $O_3(D_{18})$. -/
theorem pCoreCentralizer_three_witness_dihedralGroup_nine :
    Nontrivial (DihedralGroup 9) ∧
    ¬ IsMulCommutative (DihedralGroup 9) ∧
    let Z := Subgroup.pCore 3 (DihedralGroup 9)
    Z = Subgroup.zpowers (DihedralGroup.r (1 : ZMod 9)) ∧
    Nat.card Z = 9 ∧
    IsMulCommutative Z ∧
    Z.ohm 3 1 < Z ∧
    Nat.card ↥(Z.ohm 3 1) = 3 ∧
    Subgroup.centralizer (Z : Set (DihedralGroup 9)) = Z ∧
    Subgroup.centralizer (Z.ohm 3 1 : Set (DihedralGroup 9)) = Z := by
  have hnt : Nontrivial (DihedralGroup 9) :=
    ⟨⟨DihedralGroup.r 0, DihedralGroup.r 1, by decide⟩⟩
  have hnoncomm : ¬ IsMulCommutative (DihedralGroup 9) := fun _ ↦ by
    have heq : DihedralGroup.r (1 : ZMod 9) * DihedralGroup.sr 0 =
        DihedralGroup.sr 0 * DihedralGroup.r 1 := mul_comm' _ _
    exact absurd heq (by decide)
  let R : Subgroup (DihedralGroup 9) := Subgroup.zpowers (DihedralGroup.r (1 : ZMod 9))
  have hR_card : Nat.card R = 9 := by
    rw [Nat.card_zpowers, DihedralGroup.orderOf_r_one]
  have hR_idx : R.index = 2 := by
    have hm := R.card_mul_index
    rw [hR_card, DihedralGroup.nat_card] at hm
    omega
  have : R.Normal := Subgroup.normal_of_index_eq_two hR_idx
  have hR_p : IsPGroup 3 R := IsPGroup.iff_card.mpr ⟨2, by rw [hR_card]; decide⟩
  have hR_le_Q : R ≤ Subgroup.pCore 3 (DihedralGroup 9) :=
    Subgroup.le_pCore_iff_of_normal.mpr hR_p
  have hQ_not_top : Subgroup.pCore 3 (DihedralGroup 9) ≠ ⊤ := fun htop ↦ by
    obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp (Subgroup.isPGroup_pCore 3 (DihedralGroup 9))
    rw [htop, Subgroup.card_top, DihedralGroup.nat_card] at hm
    have h2 : 2 ∣ 3 ^ m := hm ▸ ⟨9, by decide⟩
    exact absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2) (by decide)
  have hQR_eq : Subgroup.pCore 3 (DihedralGroup 9) = R := by
    by_contra hne
    have hlt : R < Subgroup.pCore 3 (DihedralGroup 9) := lt_of_le_of_ne hR_le_Q (Ne.symm hne)
    have h18 : Nat.card (DihedralGroup 9) = 18 := DihedralGroup.nat_card
    have hdvd_Q : Nat.card ↥(Subgroup.pCore 3 (DihedralGroup 9)) ∣ 18 :=
      h18 ▸ Subgroup.card_subgroup_dvd_card _
    have hlt_card : 9 < Nat.card ↥(Subgroup.pCore 3 (DihedralGroup 9)) :=
      hR_card.symm.trans_lt (Subgroup.card_lt_of_lt hlt)
    have hlt_top : Nat.card ↥(Subgroup.pCore 3 (DihedralGroup 9)) < 18 := by
      have hlt2 := Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr hQ_not_top)
      rwa [Subgroup.card_top, DihedralGroup.nat_card] at hlt2
    obtain ⟨k, hk⟩ := hdvd_Q
    rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk1
    · have : k = 0 := by omega
      subst this; omega
    · omega
    · have : 10 * 2 ≤ Nat.card ↥(Subgroup.pCore 3 (DihedralGroup 9)) * k :=
        Nat.mul_le_mul hlt_card hk1
      omega
  let _instCommR : IsMulCommutative R := inferInstance
  have hZ_comm : IsMulCommutative (Subgroup.pCore 3 (DihedralGroup 9)) := by
    rw [hQR_eq]; exact _instCommR
  have hCZ_eq : Subgroup.centralizer (Subgroup.pCore 3 (DihedralGroup 9) : Set (DihedralGroup 9)) =
      Subgroup.pCore 3 (DihedralGroup 9) := by
    rw [hQR_eq]
    refine le_antisymm (fun x hx ↦ ?_) fun x hx ↦ Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
      exact (congrArg Subtype.val
        (mul_comm' (⟨x, hx⟩ : R) (⟨y, hy⟩ : R))).symm
    cases x with
    | r i =>
      rw [Subgroup.mem_zpowers_iff]
      refine ⟨i.val, ?_⟩
      change DihedralGroup.r 1 ^ i.val = DihedralGroup.r i
      rw [DihedralGroup.r_pow, one_mul, ZMod.natCast_zmod_val]
    | sr i =>
      exfalso
      have hcomm := Subgroup.mem_centralizer_iff.mp hx (DihedralGroup.r 1)
        (Subgroup.mem_zpowers _)
      have hneq : DihedralGroup.r (1 : ZMod 9) * DihedralGroup.sr i ≠
          DihedralGroup.sr i * DihedralGroup.r 1 := by
        rw [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r]; fin_cases i <;> decide
      exact hneq hcomm
  have hOhm_lt :
      (Subgroup.pCore 3 (DihedralGroup 9)).ohm 3 1 < Subgroup.pCore 3 (DihedralGroup 9) :=
    lt_of_le_of_ne Subgroup.ohm_le_self fun heq ↦ by
      have hr1 : DihedralGroup.r (1 : ZMod 9) ∈ (Subgroup.pCore 3 (DihedralGroup 9)).ohm 3 1 := by
        rw [heq, hQR_eq]; exact Subgroup.mem_zpowers _
      have hpow := ((Subgroup.mem_ohm_iff_pow_eq_one_of_isMulCommutative
        (Subgroup.pCore 3 (DihedralGroup 9))).mp hr1).2
      revert hpow; decide
  have hOhm_eq : (Subgroup.pCore 3 (DihedralGroup 9)).ohm 3 1 =
      Subgroup.zpowers (DihedralGroup.r (3 : ZMod 9)) := by
    refine le_antisymm (Subgroup.ohm_le_iff.mpr fun x hx hpow ↦ ?_) ?_
    · cases x with
      | r i =>
        fin_cases i <;>
          first
          | exact Subgroup.one_mem _
          | exact Subgroup.mem_zpowers _
          | exact Subgroup.mem_zpowers_iff.mpr ⟨2, by decide⟩
          | (exfalso; revert hpow; decide)
      | sr i =>
        rw [hQR_eq, Subgroup.mem_zpowers_iff] at hx
        obtain ⟨k, hk⟩ := hx
        rw [DihedralGroup.r_zpow] at hk
        cases hk
    · refine Subgroup.zpowers_le.mpr (Subgroup.mem_ohm_of_pow_eq_one ?_ (by decide))
      rw [hQR_eq]
      have hr3 : DihedralGroup.r (3 : ZMod 9) = DihedralGroup.r (1 : ZMod 9) ^ 3 := by decide
      rw [hr3]; exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) 3
  have hOhm_card : Nat.card ↥((Subgroup.pCore 3 (DihedralGroup 9)).ohm 3 1) = 3 := by
    have hord : orderOf (DihedralGroup.r (3 : ZMod 9)) = 3 :=
      orderOf_eq_prime (by decide) (by decide)
    rw [hOhm_eq, Nat.card_zpowers, hord]
  have hCOhm_eq :
      Subgroup.centralizer ((Subgroup.pCore 3 (DihedralGroup 9)).ohm 3 1 : Set (DihedralGroup 9)) =
        Subgroup.pCore 3 (DihedralGroup 9) :=
    Subgroup.centralizer_ohm_one_eq_pCore le_rfl hCZ_eq
  refine ⟨hnt, hnoncomm, hQR_eq, by rw [hQR_eq, hR_card], hZ_comm, hOhm_lt, hOhm_card,
    hCZ_eq, hCOhm_eq⟩

end Witness

end Subgroup
