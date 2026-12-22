module

public import PaperLib.GroupTheory.Finite.ChermakDelgado.MeasureImage
public import Mathlib.GroupTheory.SpecificGroups.ZGroup
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

import PaperLib.GroupTheory.PGroup.NormalAbelian
import PaperLib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.SchurZassenhaus
import TauCeti.GroupTheory.Perm.FinFour.Matching

/-!
# Extremal Chermak–Delgado Regimes: Normal Closures, $p$-Groups, and $Z$-Groups

Structural results on the Chermak–Delgado measure and lattice $\mathcal{CD}(G)$ in extremal
regimes, normal-closure and $p$-group closure properties, restriction to $M(G)$, trivial-measure
maximizers, normal order-$p^2$ subgroups of $p$-groups, collapse of $\mathcal{CD}(G)$ for finite
$Z$-groups, and domain-authentic `[Nontrivial]` witnesses:

1. **Normal closure, $p$-group closure, and restriction to $M(G)$**:
   - In a finite group $G$, $\mathcal{CD}(G)$ is closed under `Subgroup.normalClosure`
     (`Subgroup.IsChermakDelgado.normalClosure`), binary joins of Chermak–Delgado $p$-subgroups are
     $p$-subgroups (`IsPGroup.sup_of_isChermakDelgado`), and the normal closure of a
     Chermak–Delgado $p$-subgroup is a $p$-subgroup (`IsPGroup.normalClosure_of_isChermakDelgado`).
   - Restricting to the greatest Chermak–Delgado subgroup $M(G)$ preserves the maximum measure
     $m^*(M(G)) = m^*(G)$ (`Group.maxChermakDelgadoMeasure_chermakDelgadoMax`, imported from
     `PaperLib.GroupTheory.Finite.ChermakDelgado.MeasureImage`) and identifies
     $\mathcal{CD}(M(G))$ with the subgroups of $M(G)$ lying in $\mathcal{CD}(G)$
     (`Subgroup.isChermakDelgado_subgroupOf_max_iff`).
2. **Trivial Chermak–Delgado subgroup (McCulloch, 2018)**:
   - When $\bot \in \mathcal{CD}(G)$, the center $Z(G)$ is trivial
     (`Group.center_eq_bot_of_isChermakDelgado_bot`), and no nontrivial $p$-subgroup (in particular
     no subgroup of prime order) belongs to $\mathcal{CD}(G)$
     (`Group.not_isChermakDelgado_of_isPGroup_of_bot`,
     `Group.not_isChermakDelgado_of_prime_card_of_bot`).
3. **Normal order-$p^2$ subgroups in $p$-groups (Sordo Vieira, 2017)**:
   - In a finite $p$-group $G$, any normal subgroup $N \trianglelefteq G$ strictly containing $Z(G)$
     with $\lvert N \rvert = p \cdot \lvert Z(G) \rvert$ satisfies
     $[G : C_G(N)] \le \lvert Z(G) \rvert$ (`IsPGroup.index_centralizer_le_card_center_of_normal`).
   - Consequently, if $\lvert G \rvert = p^n$, $\lvert Z(G) \rvert = p$, and
     $m^*(G) = p^{n+1}$, then every normal subgroup $N \trianglelefteq G$ of order $p^2$ containing
     $Z(G)$ belongs to $\mathcal{CD}(G)$
     (`IsPGroup.isChermakDelgado_of_normal_of_card_eq_prime_sq`).
4. **Chermak–Delgado lattice of a finite $Z$-group (McCulloch–Tărnăuceanu, 2018)**:
   - In any finite $Z$-group $G$, the greatest Chermak–Delgado subgroup $M(G)$ is abelian
     (`IsZGroup.isMulCommutative_chermakDelgadoMax`), forcing $L(G) = M(G)$
     (`IsZGroup.chermakDelgadoMin_eq_chermakDelgadoMax`) and collapsing `ChermakDelgado G` to a
     singleton (`IsZGroup.subsingleton_chermakDelgado`, `IsZGroup.isChermakDelgado_iff_eq_max`).
5. **Domain-authentic `[Nontrivial]` separation witnesses**:
   - $\mathrm{Sym}(\mathrm{Fin}\, 4)$ has $m^* = 24$, $\bot \in \mathcal{CD}$, and no nontrivial
     $p$-subgroup in $\mathcal{CD}$ (`Group.maxChermakDelgadoMeasure_perm_fin_four`,
     `Subgroup.isChermakDelgado_bot_perm_fin_four`,
     `Group.not_isChermakDelgado_of_isPGroup_perm_fin_four`).
   - `DihedralGroup 3` is a $Z$-group with singleton $\mathcal{CD}$ and
     $M(D_3) = \mathrm{dihedralRotations}\;3$
     (`IsZGroup.subsingleton_chermakDelgado_dihedralGroup_three`,
     `Group.chermakDelgadoMax_dihedralGroup_three`), whereas `DihedralGroup 4` ($p = 2$, $n = 3$)
     has a nontrivial Chermak–Delgado lattice
     (`Group.nontrivial_chermakDelgado_dihedralGroup_four`).

## Main declarations

- `Subgroup.IsChermakDelgado.normalClosure`, `IsPGroup.sup_of_isChermakDelgado`,
  `IsPGroup.normalClosure_of_isChermakDelgado`,
  `Subgroup.isChermakDelgado_subgroupOf_max_iff`.
- `Group.center_eq_bot_of_isChermakDelgado_bot`, `Group.not_isChermakDelgado_of_isPGroup_of_bot`,
  `Group.not_isChermakDelgado_of_prime_card_of_bot`.
- `IsPGroup.index_centralizer_le_card_center_of_normal`,
  `IsPGroup.isChermakDelgado_of_normal_of_card_eq_prime_sq`.
- `IsZGroup.isMulCommutative_chermakDelgadoMax`, `IsZGroup.chermakDelgadoMin_eq_chermakDelgadoMax`,
  `IsZGroup.subsingleton_chermakDelgado`, `IsZGroup.isChermakDelgado_iff_eq_max`.
- `Group.maxChermakDelgadoMeasure_perm_fin_four`, `Subgroup.isChermakDelgado_bot_perm_fin_four`,
  `Group.not_isChermakDelgado_of_isPGroup_perm_fin_four`,
  `IsZGroup.subsingleton_chermakDelgado_dihedralGroup_three`,
  `Group.chermakDelgadoMax_dihedralGroup_three`,
  `Group.nontrivial_chermakDelgado_dihedralGroup_four`.

## References

* Ryan McCulloch, Marius Tărnăuceanu, *Finite groups with dense ${\cal CD}$-subgroups*,
  arXiv:2503.12302 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise commutatorElement

/-! ### 1. Normal Closure, $p$-Group Closure, and Restriction to $M(G)$ -/

private lemma normalClosure_eq_sup'_conj {G : Type*} [Group G] [Fintype G] (H : Subgroup G) :
    Subgroup.normalClosure (H : Set G) =
      Finset.univ.sup' Finset.univ_nonempty (fun g : G ↦ (MulAut.conj g • H : Subgroup G)) := by
  let S := Finset.univ.sup' Finset.univ_nonempty (fun g : G ↦ (MulAut.conj g • H : Subgroup G))
  have hle_S : ∀ g : G, (MulAut.conj g • H : Subgroup G) ≤ S := fun g ↦
    Finset.le_sup' (fun x : G ↦ (MulAut.conj x • H : Subgroup G)) (Finset.mem_univ g)
  have hS_norm : S.Normal := by
    refine ⟨fun y hy x ↦ ?_⟩
    have hmap : S.map (MulAut.conj x : G →* G) ≤ S := by
      change (Finset.univ.sup' Finset.univ_nonempty
        (fun g : G ↦ (MulAut.conj g • H : Subgroup G))).map (MulAut.conj x : G →* G) ≤ S
      refine Finset.sup'_induction (p := fun K : Subgroup G ↦ K.map (MulAut.conj x : G →* G) ≤ S)
        Finset.univ_nonempty _ (fun K₁ h₁ K₂ h₂ ↦ by rw [Subgroup.map_sup]; exact sup_le h₁ h₂) ?_
      intro g _
      change (MulAut.conj x • (MulAut.conj g • H) : Subgroup G) ≤ S
      rw [← mul_smul, ← map_mul]
      exact hle_S (x * g)
    exact hmap ⟨y, hy, rfl⟩
  have h1 : H ≤ S := by simpa only [map_one, one_smul] using hle_S 1
  refine le_antisymm (@Subgroup.normalClosure_le_normal _ _ (H : Set G) S hS_norm h1) ?_
  refine Finset.sup'_le Finset.univ_nonempty _ fun g _ ↦ ?_
  rintro _ ⟨h, hh, rfl⟩
  exact Subgroup.normalClosure_normal.conj_mem h (Subgroup.subset_normalClosure hh) g

private lemma eq_of_le_of_natCard_eq {G : Type*} [Group G] [Finite G] {H K : Subgroup G}
    (hle : H ≤ K) (hcard : Nat.card H = Nat.card K) : H = K :=
  Subgroup.eq_of_le_of_card_ge hle hcard.ge

private lemma natCard_lt_of_lt_top {G : Type*} [Group G] [Finite G] {H : Subgroup G}
    (hH : H < ⊤) : Nat.card H < Nat.card G := by
  have hidx0 : H.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hidx1 : H.index ≠ 1 := fun h1 ↦ hH.ne (Subgroup.index_eq_one.mp h1)
  calc Nat.card H = Nat.card H * 1 := (mul_one _).symm
    _ < Nat.card H * H.index := Nat.mul_lt_mul_of_pos_left (by omega) Nat.card_pos
    _ = Nat.card G := H.card_mul_index

/-- In a finite group $G$, the normal closure of any Chermak–Delgado subgroup $H \le G$ is again a
Chermak–Delgado subgroup. -/
theorem Subgroup.IsChermakDelgado.normalClosure {G : Type*} [Group G] [Finite G] {H : Subgroup G}
    (hH : H.IsChermakDelgado) : (Subgroup.normalClosure (H : Set G)).IsChermakDelgado := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  rw [normalClosure_eq_sup'_conj]
  exact Finset.sup'_induction (p := Subgroup.IsChermakDelgado) Finset.univ_nonempty
    (fun g : G ↦ (MulAut.conj g • H : Subgroup G))
    (fun _ ha _ hb ↦ ha.sup hb) (fun g _ ↦ hH.conj g)

/-- The join $H \sqcup K$ of two Chermak–Delgado $p$-subgroups $H, K \le G$ in a finite group $G$
is a $p$-subgroup. -/
theorem IsPGroup.sup_of_isChermakDelgado {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (hH : H.IsChermakDelgado) (hK : K.IsChermakDelgado)
    (hHp : IsPGroup p H) (hKp : IsPGroup p K) : IsPGroup p ↥(H ⊔ K) := by
  obtain ⟨a, ha⟩ := hHp.exists_card_eq
  obtain ⟨b, hb⟩ := hKp.exists_card_eq
  have hmul := Subgroup.ncard_mul_mul_card_inf H K
  rw [hH.coe_mul_eq_sup hK, ← Nat.card_coe_set_eq, SetLike.coe_sort_coe, ha, hb, ← pow_add] at hmul
  exact IsPGroup.of_card_dvd_pow ⟨Nat.card ↥(H ⊓ K), hmul.symm⟩

/-- In a finite group $G$, the normal closure of a Chermak–Delgado $p$-subgroup $H \le G$ is a
$p$-subgroup. -/
theorem IsPGroup.normalClosure_of_isChermakDelgado {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite G] {H : Subgroup G} (hH : H.IsChermakDelgado) (hHp : IsPGroup p H) :
    IsPGroup p ↥(Subgroup.normalClosure (H : Set G)) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  rw [normalClosure_eq_sup'_conj]
  refine (Finset.sup'_induction
    (p := fun K : Subgroup G ↦ K.IsChermakDelgado ∧ IsPGroup p K)
    Finset.univ_nonempty (fun g : G ↦ (MulAut.conj g • H : Subgroup G))
    (fun _ ha _ hb ↦ ⟨ha.1.sup hb.1, IsPGroup.sup_of_isChermakDelgado ha.1 hb.1 ha.2 hb.2⟩)
    (fun g _ ↦ ⟨hH.conj g, hHp.of_equiv ((MulAut.conj g).subgroupMap H)⟩)).2

/-- A subgroup $H \le M(G)$ of a finite group $G$ belongs to $\mathcal{CD}(M(G))$ (via
`H.subgroupOf (Group.chermakDelgadoMax G)`) if and only if $H$ belongs to $\mathcal{CD}(G)$. -/
theorem Subgroup.isChermakDelgado_subgroupOf_max_iff {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} (hH : H ≤ Group.chermakDelgadoMax G) :
    (H.subgroupOf (Group.chermakDelgadoMax G)).IsChermakDelgado ↔ H.IsChermakDelgado :=
  Subgroup.isChermakDelgado_subgroupOf_chermakDelgadoMax_iff hH

/-! ### 2. Trivial Chermak–Delgado Subgroup (McCulloch, 2018) -/

/-- If the trivial subgroup $\bot \le G$ belongs to $\mathcal{CD}(G)$, then $Z(G) = \bot$. -/
theorem Group.center_eq_bot_of_isChermakDelgado_bot {G : Type*} [Group G] [Finite G]
    (hbot : (⊥ : Subgroup G).IsChermakDelgado) : Subgroup.center G = ⊥ :=
  le_bot_iff.mp ((Group.center_le_chermakDelgadoMin G).trans (Group.chermakDelgadoMin_le hbot))

/-- **McCulloch's Trivial-Maximizer Criterion**: if $\bot \in \mathcal{CD}(G)$ for a finite group
$G$, then no nontrivial $p$-subgroup $H \le G$ belongs to $\mathcal{CD}(G)$. -/
theorem Group.not_isChermakDelgado_of_isPGroup_of_bot {p : ℕ} [Fact p.Prime] {G : Type*}
    [Group G] [Finite G] (hbot : (⊥ : Subgroup G).IsChermakDelgado) {H : Subgroup G}
    (hHp : IsPGroup p H) (hHne : H ≠ ⊥) : ¬ H.IsChermakDelgado := by
  intro hH
  have hp : p.Prime := Fact.out
  have hZbot : Subgroup.center G = ⊥ := Group.center_eq_bot_of_isChermakDelgado_bot hbot
  have hmG : Group.maxChermakDelgadoMeasure G = Nat.card G := by
    rw [← Subgroup.isChermakDelgado_iff.mp hbot, Subgroup.chermakDelgadoMeasure_bot]
  let N : Subgroup G := Subgroup.normalClosure (H : Set G)
  have hN_cd : N.IsChermakDelgado := hH.normalClosure
  have hN_p : IsPGroup p N := IsPGroup.normalClosure_of_isChermakDelgado hH hHp
  have hN_ne : N ≠ ⊥ := fun hN_bot ↦
    hHne (le_bot_iff.mp (hN_bot ▸ Subgroup.le_normalClosure))
  let C : Subgroup G := Subgroup.centralizer (N : Set G)
  have hNC_mul : Nat.card N * Nat.card C = Nat.card G := by
    rw [← Subgroup.chermakDelgadoMeasure_def, Subgroup.isChermakDelgado_iff.mp hN_cd, hmG]
  have hGC_card : Nat.card (G ⧸ C) = Nat.card N := by
    have hq := Subgroup.card_eq_card_quotient_mul_card_subgroup C
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (hq.symm.trans hNC_mul.symm)
  obtain ⟨k, hk_pos, hk_card⟩ := hN_p.nontrivial_iff_card.mp ((N.nontrivial_iff_ne_bot).mpr hN_ne)
  have hQ_p : IsPGroup p (G ⧸ C) := IsPGroup.of_card (hGC_card.trans hk_card)
  let actHom : G ⧸ C →* MulAut N :=
    QuotientGroup.lift C (MulAut.conjNormal (H := N)) fun c hc ↦
      MonoidHom.mem_ker.mpr <| MulEquiv.ext fun x ↦ Subtype.ext <| by
        rw [MulAut.conjNormal_apply, MulAut.one_apply, ← hc x.val x.property,
          mul_inv_cancel_right]
  let _ : MulAction (G ⧸ C) N := MulAction.compHom N actHom
  have h1_fix : (1 : N) ∈ MulAction.fixedPoints (G ⧸ C) N := fun q ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    change MulAut.conjNormal (H := N) g 1 = 1
    exact map_one _
  have hp_dvd : p ∣ Nat.card N := hk_card ▸ dvd_pow_self p hk_pos.ne'
  obtain ⟨x, hx_fix, hx_ne⟩ :=
    hQ_p.exists_fixed_point_of_prime_dvd_card_of_fixed_point N hp_dvd h1_fix
  have hxZ : (x : G) ∈ Subgroup.center G := by
    rw [Subgroup.mem_center_iff]
    intro g
    have hfg : MulAut.conjNormal (H := N) g x = x := hx_fix (g : G ⧸ C)
    have hval : g * (x : G) * g⁻¹ = (x : G) := congrArg Subtype.val hfg
    exact (eq_mul_inv_iff_mul_eq.mp hval.symm).symm
  rw [hZbot, Subgroup.mem_bot] at hxZ
  exact hx_ne (Subtype.ext hxZ.symm)

/-- If $\bot \in \mathcal{CD}(G)$ for a finite group $G$, then no subgroup $H \le G$ of prime order
$p$ belongs to $\mathcal{CD}(G)$. -/
theorem Group.not_isChermakDelgado_of_prime_card_of_bot {p : ℕ} (hp : p.Prime) {G : Type*}
    [Group G] [Finite G] (hbot : (⊥ : Subgroup G).IsChermakDelgado) {H : Subgroup G}
    (hH : Nat.card H = p) : ¬ H.IsChermakDelgado := by
  have _ : Fact p.Prime := ⟨hp⟩
  exact Group.not_isChermakDelgado_of_isPGroup_of_bot hbot
    (IsPGroup.of_card (n := 1) (by simpa using hH))
    (H.one_lt_card_iff_ne_bot.mp (hH ▸ hp.one_lt))

/-! ### 3. Normal Order-$p^2$ Subgroups in $p$-Groups (Sordo Vieira, 2017) -/

private lemma normal_le_center_of_card_eq_prime {p : ℕ} [Fact p.Prime] {Q : Type*} [Group Q]
    [Finite Q] (hQ : IsPGroup p Q) {M : Subgroup Q} [M.Normal] (hM : Nat.card M = p) :
    M ≤ Subgroup.center Q := by
  have hp : p.Prime := Fact.out
  have hne : M ≠ ⊥ := M.one_lt_card_iff_ne_bot.mp (hM ▸ hp.one_lt)
  obtain ⟨Z₀, hZ₀_le, _, hZ₀_card⟩ := hQ.exists_le_inf_center_card_eq_prime hne
  have heq : Z₀ = M := eq_of_le_of_natCard_eq (hZ₀_le.trans inf_le_left) (hZ₀_card.trans hM.symm)
  exact heq ▸ (hZ₀_le.trans inf_le_right)

/-- In a finite $p$-group $G$, if $N \trianglelefteq G$ strictly contains $Z(G)$ with
$\lvert N \rvert = p \cdot \lvert Z(G) \rvert$, then
$[G : C_G(N)] \le \lvert Z(G) \rvert$. -/
theorem IsPGroup.index_centralizer_le_card_center_of_normal {p : ℕ} [Fact p.Prime] {G : Type*}
    [Group G] [Finite G] (hG : IsPGroup p G) {N : Subgroup G} [N.Normal]
    (hZN : Subgroup.center G < N)
    (hcard : Nat.card N = p * Nat.card ↥(Subgroup.center G)) :
    (Subgroup.centralizer (N : Set G)).index ≤ Nat.card ↥(Subgroup.center G) := by
  let Z := Subgroup.center G
  obtain ⟨x, hxN, hxZ⟩ : ∃ x ∈ N, x ∉ Z := Set.exists_of_ssubset hZN
  have hZX_lt : Z < Z ⊔ Subgroup.zpowers x :=
    lt_of_le_of_ne le_sup_left fun heq ↦ hxZ (heq ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers x))
  have hZX_le : Z ⊔ Subgroup.zpowers x ≤ N := sup_le hZN.le (Subgroup.zpowers_le.mpr hxN)
  have hrel_N : Z.relIndex N = p := by
    have hmul := Subgroup.relIndex_mul_card (H := Z) (K := N)
    rw [inf_of_le_left hZN.le, hcard] at hmul
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos hmul
  have hrel_dvd : Z.relIndex (Z ⊔ Subgroup.zpowers x) ∣ p := by
    have h1 := Subgroup.relIndex_mul_card (H := Z) (K := Z ⊔ Subgroup.zpowers x)
    have h2 : Nat.card ↥(Z ⊔ Subgroup.zpowers x) ∣ Nat.card N := Subgroup.card_dvd_of_le hZX_le
    rw [inf_of_le_left le_sup_left] at h1
    have h3 : Nat.card Z * Z.relIndex (Z ⊔ Subgroup.zpowers x) ∣ Nat.card Z * p := by
      rw [mul_comm (Nat.card Z), h1, mul_comm (Nat.card Z)]
      exact hcard ▸ h2
    exact Nat.dvd_of_mul_dvd_mul_left Nat.card_pos h3
  have hrel_ne_one : Z.relIndex (Z ⊔ Subgroup.zpowers x) ≠ 1 := fun h1 ↦
    hZX_lt.not_ge (Subgroup.relIndex_eq_one.mp h1)
  have hZX_card : Nat.card ↥(Z ⊔ Subgroup.zpowers x) = Nat.card N := by
    have hrel_eq : Z.relIndex (Z ⊔ Subgroup.zpowers x) = p :=
      ((Fact.out : p.Prime).eq_one_or_self_of_dvd _ hrel_dvd).resolve_left hrel_ne_one
    have hmul := Subgroup.relIndex_mul_card (H := Z) (K := Z ⊔ Subgroup.zpowers x)
    rw [inf_of_le_left le_sup_left, hrel_eq] at hmul
    exact hmul.symm.trans hcard.symm
  have hN_eq : N = Z ⊔ Subgroup.zpowers x := eq_of_le_of_natCard_eq hZX_le hZX_card |>.symm
  have hcent_zpow :
      Subgroup.centralizer ((Subgroup.zpowers x : Subgroup G) : Set G) =
        Subgroup.centralizer ({x} : Set G) := by
    rw [← Subgroup.centralizer_closure ({x} : Set G), Subgroup.zpowers_eq_closure]
  have hcent_eq : Subgroup.centralizer (N : Set G) = Subgroup.centralizer ({x} : Set G) := by
    rw [hN_eq, Subgroup.centralizer_sup, Subgroup.centralizer_center, top_inf_eq, hcent_zpow]
  let π := QuotientGroup.mk' Z
  have hmap_card : Nat.card ↥(N.map π) = p := by
    have hrel := Subgroup.relIndex_ker π (K := N)
    rw [QuotientGroup.ker_mk', hrel_N] at hrel
    exact hrel.symm
  have hmap_norm : (N.map π).Normal :=
    Subgroup.Normal.map inferInstance π (QuotientGroup.mk'_surjective Z)
  have hmap_le_Z : N.map π ≤ Subgroup.center (G ⧸ Z) :=
    normal_le_center_of_card_eq_prime (hG.to_quotient Z) hmap_card
  have hcomm_mem : ∀ g : G, x⁻¹ * (g * x * g⁻¹) ∈ Z := fun g ↦ by
    have hx_cent : π x ∈ Subgroup.center (G ⧸ Z) :=
      hmap_le_Z (Subgroup.mem_map_of_mem π hxN)
    have hq_eq : π (x⁻¹ * (g * x * g⁻¹)) = 1 := by
      rw [map_mul, map_inv, map_mul, map_mul, map_inv,
        Subgroup.mem_center_iff.mp hx_cent (π g), mul_inv_cancel_right, inv_mul_cancel]
    have hker : x⁻¹ * (g * x * g⁻¹) ∈ π.ker := MonoidHom.mem_ker.mpr hq_eq
    rwa [QuotientGroup.ker_mk'] at hker
  let φ : G ⧸ Subgroup.centralizer ({x} : Set G) → Z :=
    Quotient.lift (fun g : G ↦ ⟨x⁻¹ * (g * x * g⁻¹), hcomm_mem g⟩) fun a b hab ↦ Subtype.ext <| by
      have hmem : a⁻¹ * b ∈ Subgroup.centralizer ({x} : Set G) := QuotientGroup.leftRel_apply.mp hab
      have hc : (a⁻¹ * b) * x = x * (a⁻¹ * b) := Subgroup.mem_centralizer_singleton_iff.mp hmem
      have hconj : b * x * b⁻¹ = a * x * a⁻¹ := by
        calc b * x * b⁻¹ = a * ((a⁻¹ * b) * x * (a⁻¹ * b)⁻¹) * a⁻¹ := by group
          _ = a * x * a⁻¹ := by rw [hc, mul_inv_cancel_right]
      simp [hconj]
  have hφ_inj : Function.Injective φ := by
    intro q₁ q₂ hq
    obtain ⟨a, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨b, rfl⟩ := Quotient.exists_rep q₂
    apply Quotient.sound
    refine QuotientGroup.leftRel_apply.mpr (Subgroup.mem_centralizer_singleton_iff.mpr ?_)
    have heq : x⁻¹ * (a * x * a⁻¹) = x⁻¹ * (b * x * b⁻¹) := congrArg Subtype.val hq
    have hconj : a * x * a⁻¹ = b * x * b⁻¹ := mul_left_cancel heq
    calc (a⁻¹ * b) * x
        = a⁻¹ * (b * x * b⁻¹) * b := by group
      _ = a⁻¹ * (a * x * a⁻¹) * b := by rw [← hconj]
      _ = x * (a⁻¹ * b) := by group
  rw [hcent_eq, Subgroup.index_eq_card]
  exact Nat.card_le_card_of_injective φ hφ_inj

/-- **Sordo Vieira's Criterion (2017)**: in a group $G$ of order $p^n$ with
$\lvert Z(G) \rvert = p$ and $m^*(G) = p^{n+1}$, every normal subgroup $N \trianglelefteq G$ of
order $p^2$ containing $Z(G)$ belongs to $\mathcal{CD}(G)$. -/
theorem IsPGroup.isChermakDelgado_of_normal_of_card_eq_prime_sq {p n : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [Finite G] (hcardG : Nat.card G = p ^ n)
    (hcardZ : Nat.card ↥(Subgroup.center G) = p)
    (hmax : Group.maxChermakDelgadoMeasure G = p ^ (n + 1)) {N : Subgroup G} [N.Normal]
    (hZN : Subgroup.center G ≤ N) (hcardN : Nat.card N = p ^ 2) : N.IsChermakDelgado := by
  have hp : p.Prime := Fact.out
  have hZN_lt : Subgroup.center G < N := lt_of_le_of_ne hZN fun heq ↦ by
    have h12 : p ^ 1 = p ^ 2 :=
      (pow_one p).trans (hcardZ.symm.trans ((congrArg (fun K : Subgroup G ↦ Nat.card ↥K) heq).trans
        hcardN))
    exact absurd (Nat.pow_right_injective hp.one_lt h12) (by decide)
  have hG : IsPGroup p G := IsPGroup.of_card hcardG
  have hidx_le : (Subgroup.centralizer (N : Set G)).index ≤ p := by
    rw [← hcardZ]
    exact hG.index_centralizer_le_card_center_of_normal hZN_lt (by rw [hcardN, hcardZ, sq])
  have hidx_pos : 0 < (Subgroup.centralizer (N : Set G)).index :=
    Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  rw [Subgroup.isChermakDelgado_iff]
  refine le_antisymm (Group.chermakDelgadoMeasure_le_max N) ?_
  have hchain : p ^ (n + 1) * (Subgroup.centralizer (N : Set G)).index ≤
      N.chermakDelgadoMeasure * (Subgroup.centralizer (N : Set G)).index := by
    calc p ^ (n + 1) * (Subgroup.centralizer (N : Set G)).index
        = p * p ^ n * (Subgroup.centralizer (N : Set G)).index := by rw [pow_succ']
      _ = p * (Nat.card ↥(Subgroup.centralizer (N : Set G)) *
            (Subgroup.centralizer (N : Set G)).index) *
            (Subgroup.centralizer (N : Set G)).index := by
          rw [Subgroup.card_mul_index, hcardG]
      _ ≤ p * (Nat.card ↥(Subgroup.centralizer (N : Set G)) * p) *
            (Subgroup.centralizer (N : Set G)).index :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hidx_le))
      _ = N.chermakDelgadoMeasure * (Subgroup.centralizer (N : Set G)).index := by
          rw [Subgroup.chermakDelgadoMeasure_def, hcardN, sq]
          ring
  rw [hmax]
  exact Nat.le_of_mul_le_mul_right hchain hidx_pos

/-! ### 4. Chermak–Delgado Lattice of a Finite $Z$-Group (McCulloch–Tărnăuceanu, 2018) -/

private lemma disjoint_commutator_center_of_isZGroup (M : Type*) [Group M] [Finite M]
    [IsZGroup M] : Disjoint (commutator M) (Subgroup.center M) := by
  refine Subgroup.disjoint_def.mpr fun {x} hxD hxZ ↦ ?_
  by_contra hx1
  obtain ⟨p, hp, hp_ord⟩ := Nat.exists_prime_and_dvd (orderOf_eq_one_iff.not.mpr hx1)
  have _ : Fact p.Prime := ⟨hp⟩
  let y : M := x ^ (orderOf x / p)
  have hy_ord : orderOf y = p := orderOf_pow_orderOf_div (orderOf_pos x).ne' hp_ord
  have hy1 : y ≠ 1 := fun h1 ↦ hp.ne_one (by rw [h1, orderOf_one] at hy_ord; exact hy_ord.symm)
  have hyD : y ∈ commutator M := (commutator M).pow_mem hxD _
  have hyZ : y ∈ Subgroup.center M := (Subgroup.center M).pow_mem hxZ _
  have hY_p : IsPGroup p ↥(Subgroup.zpowers y) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hy_ord, pow_one])
  obtain ⟨P, hYP⟩ := hY_p.exists_le_sylow
  let P' : Subgroup M := P
  have hP_cyc : IsCyclic P' := IsZGroup.isZGroup p hp P
  have hyP : y ∈ P' := hYP (Subgroup.mem_zpowers y)
  have hP_le_D : P' ≤ commutator M :=
    (P.isPGroup.le_or_disjoint_of_coprime (IsZGroup.coprime_commutator_index M)).resolve_right
      fun hdisj ↦ hy1 (Subgroup.disjoint_def.mp hdisj hyD hyP)
  have hD_cyc : IsCyclic ↥(commutator M) := IsZGroup.isCyclic_commutator M
  let Psub : Subgroup ↥(commutator M) := P'.subgroupOf (commutator M)
  have hPsub_char : Psub.Characteristic := ⟨fun φ ↦ by
    refine IsCyclic.subgroup_eq_iff_card_eq.mpr ?_
    calc Nat.card ↥(Psub.comap φ.toMonoidHom)
        = Nat.card ↥(Psub.map φ.symm.toMonoidHom) :=
          congrArg (fun K : Subgroup ↥(commutator M) ↦ Nat.card ↥K)
            (Subgroup.comap_equiv_eq_map_symm φ Psub)
      _ = Nat.card ↥Psub := Nat.card_congr (φ.symm.subgroupMap Psub).symm.toEquiv⟩
  have hP_norm : P'.Normal := ⟨fun a ha m ↦ by
    let α : MulAut ↥(commutator M) := MulAut.conjNormal m
    have haD : a ∈ commutator M := hP_le_D ha
    have hfix : Psub.comap α.toMonoidHom = Psub := hPsub_char.fixed α
    have hmem : (⟨a, haD⟩ : commutator M) ∈ Psub := ha
    exact Subgroup.mem_comap.mp (hfix.symm ▸ hmem)⟩
  obtain ⟨K, hK⟩ := Subgroup.exists_left_complement'_of_coprime P.card_coprime_index
  let _ : MulDistribMulAction K P' :=
    MulDistribMulAction.compHom P'
      (P'.normalizerMonoidHom.comp (Subgroup.inclusion (P'.normalizer_eq_top ▸ le_top)))
  have hPK_cop : (Nat.card P').Coprime (Nat.card K) := hK.index_eq_card ▸ P.card_coprime_index
  rcases P.isPGroup.smul_mul_inv_trivial_or_surjective hPK_cop with htriv | hsurj
  · let proj : M →* P' :=
      { toFun := fun m ↦ (hK.equiv m).2
        map_one' := by
          have h1 : (1 : M) = hK.equiv.symm (1, 1) := (mul_one 1).symm
          exact congrArg Prod.snd (hK.equiv.eq_symm_apply.mp h1)
        map_mul' := fun m₁ m₂ ↦ by
          obtain ⟨⟨k₁, p₁⟩, rfl⟩ := hK.equiv.symm.surjective m₁
          obtain ⟨⟨k₂, p₂⟩, rfl⟩ := hK.equiv.symm.surjective m₂
          have hcomm_p₁k₂ : (p₁ : M) * (k₂ : M) = (k₂ : M) * (p₁ : M) :=
            (commutatorElement_eq_one_iff_mul_comm.mp (Subtype.ext_iff.mp (htriv p₁ k₂))).symm
          have hprod : (hK.equiv.symm (k₁, p₁) : M) * hK.equiv.symm (k₂, p₂) =
              hK.equiv.symm (k₁ * k₂, p₁ * p₂) := by
            change ((k₁ : M) * p₁) * ((k₂ : M) * p₂) = ((k₁ : M) * k₂) * ((p₁ : M) * p₂)
            calc ((k₁ : M) * p₁) * ((k₂ : M) * p₂)
                = (k₁ : M) * ((p₁ : M) * k₂) * p₂ := by group
              _ = (k₁ : M) * ((k₂ : M) * p₁) * p₂ := by rw [hcomm_p₁k₂]
              _ = ((k₁ : M) * k₂) * ((p₁ : M) * p₂) := by group
          rw [hprod, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply] }
    have hproj_ker : commutator M ≤ proj.ker := Group.Abelianization.commutator_le_ker proj
    have hproj_y : proj y = ⟨y, hyP⟩ := by
      have heq : y = hK.equiv.symm (1, ⟨y, hyP⟩) := (one_mul y).symm
      exact congrArg Prod.snd (hK.equiv.eq_symm_apply.mp heq)
    have h1 : proj y = 1 := hproj_ker hyD
    exact hy1 (congrArg Subtype.val (hproj_y.symm.trans h1))
  · obtain ⟨g₀, hg₀⟩ := isCyclic_iff_exists_zpowers_eq_top (α := P').mp hP_cyc
    obtain ⟨k, q, hkq⟩ := hsurj g₀
    let φk : P' →* P' :=
      { toFun := fun z ↦ k • z * z⁻¹
        map_one' := by rw [smul_one, inv_one, mul_one]
        map_mul' := fun a b ↦ by
          rw [smul_mul', mul_inv_rev]
          calc (k • a * k • b) * (b⁻¹ * a⁻¹)
              = k • a * ((k • b * b⁻¹) * a⁻¹) := by group
            _ = k • a * (a⁻¹ * (k • b * b⁻¹)) := by rw [mul_comm' (k • b * b⁻¹) a⁻¹]
            _ = (k • a * a⁻¹) * (k • b * b⁻¹) := by group }
    have hsurj_φk : Function.Surjective φk := by
      rw [← MonoidHom.range_eq_top, eq_top_iff, ← hg₀, Subgroup.zpowers_le]
      exact ⟨q, hkq⟩
    have hinj_φk : Function.Injective φk := Finite.injective_iff_surjective.mpr hsurj_φk
    have hy_ker : φk ⟨y, hyP⟩ = 1 := Subtype.ext <| by
      change (k : M) * y * (k : M)⁻¹ * y⁻¹ = 1
      rw [Subgroup.mem_center_iff.mp hyZ (k : M), mul_inv_cancel_right, mul_inv_cancel]
    exact hy1 (congrArg Subtype.val (hinj_φk (hy_ker.trans φk.map_one.symm)))

private lemma isMulCommutative_of_isZGroup_of_center_isChermakDelgado (M : Type*) [Group M]
    [Finite M] [IsZGroup M] (hZM : (Subgroup.center M).IsChermakDelgado) :
    IsMulCommutative M := by
  let D : Subgroup M := commutator M
  let Z : Subgroup M := Subgroup.center M
  have hD_cyc : IsCyclic D := IsZGroup.isCyclic_commutator M
  have hDZ_inf : D ⊓ Z = ⊥ := (disjoint_commutator_center_of_isZGroup M).eq_bot
  let C : Subgroup M := Subgroup.centralizer (D : Set M)
  have hDZ_le_CK : D ⊔ Z ≤ Subgroup.centralizer (C : Set M) :=
    sup_le (Subgroup.le_centralizer_iff.mp le_rfl) (Subgroup.center_le_centralizer _)
  have hDZ_card : Nat.card ↥(D ⊔ Z) = Nat.card D * Nat.card Z := by
    have hmul := Subgroup.ncard_mul_mul_card_inf D Z
    rw [← Subgroup.coe_mul_of_left_le_normalizer_right D Z Subgroup.le_normalizer_of_normal,
      ← Nat.card_coe_set_eq, SetLike.coe_sort_coe, hDZ_inf, Subgroup.card_bot, mul_one] at hmul
    exact hmul
  have hCK_ge : Nat.card D * Nat.card Z ≤ Nat.card ↥(Subgroup.centralizer (C : Set M)) :=
    hDZ_card ▸ Subgroup.card_le_of_le hDZ_le_CK
  let ρ : M →* MulAut D := MulAut.conjNormal (H := D)
  have hρ_ker : ρ.ker = C := by
    ext m
    simp [ρ, C, MulEquiv.ext_iff, Subtype.ext_iff, Subgroup.mem_centralizer_iff,
      eq_mul_inv_iff_mul_eq, eq_comm]
  have hidx_le : C.index ≤ Nat.totient (Nat.card D) := by
    rw [← hρ_ker, Subgroup.index_ker, ← IsCyclic.card_mulAut D]
    exact Subgroup.card_le_card_group ρ.range
  have hmZ : Group.maxChermakDelgadoMeasure M = Nat.card M * Nat.card Z := by
    rw [← Subgroup.isChermakDelgado_iff.mp hZM, Subgroup.chermakDelgadoMeasure_def,
      Subgroup.centralizer_center, Subgroup.card_top, mul_comm]
  have hC_le : C.chermakDelgadoMeasure ≤ Nat.card M * Nat.card Z :=
    hmZ ▸ Group.chermakDelgadoMeasure_le_max C
  have hineq : (Nat.card M * Nat.card Z) * Nat.card D ≤
      (Nat.card M * Nat.card Z) * Nat.totient (Nat.card D) := by
    calc (Nat.card M * Nat.card Z) * Nat.card D
        = (Nat.card C * C.index) * (Nat.card D * Nat.card Z) := by
          rw [Subgroup.card_mul_index]; ring
      _ ≤ (Nat.card C * C.index) * Nat.card ↥(Subgroup.centralizer (C : Set M)) :=
          Nat.mul_le_mul_left _ hCK_ge
      _ = C.chermakDelgadoMeasure * C.index := by
          rw [Subgroup.chermakDelgadoMeasure_def]; ring
      _ ≤ (Nat.card M * Nat.card Z) * Nat.totient (Nat.card D) :=
          Nat.mul_le_mul hC_le hidx_le
  have hD_le_tot : Nat.card D ≤ Nat.totient (Nat.card D) :=
    Nat.le_of_mul_le_mul_left hineq (Nat.mul_pos Nat.card_pos Nat.card_pos)
  have hD_card1 : Nat.card D = 1 := by
    have hpos : 0 < Nat.card D := Nat.card_pos
    by_contra hne1
    exact (Nat.totient_lt (Nat.card D) (lt_of_le_of_ne hpos (Ne.symm hne1))).not_ge hD_le_tot
  exact (commutator_eq_bot_iff M).mp ((Subgroup.eq_bot_iff_card D).mpr hD_card1)

/-- **McCulloch–Tărnăuceanu Theorem (2018)**: in any finite $Z$-group $G$, the greatest
Chermak–Delgado subgroup $M(G)$ is abelian (`IsMulCommutative`). -/
theorem IsZGroup.isMulCommutative_chermakDelgadoMax (G : Type*) [Group G] [Finite G]
    [IsZGroup G] : IsMulCommutative ↥(Group.chermakDelgadoMax G) := by
  let M := Group.chermakDelgadoMax G
  have hL_le_M : Group.chermakDelgadoMin G ≤ M := Group.chermakDelgadoMin_le_chermakDelgadoMax G
  have hZM_eq : Subgroup.center M = (Group.chermakDelgadoMin G).subgroupOf M := by
    refine le_antisymm (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    · have hzC : (z : G) ∈ Subgroup.centralizer (M : Set G) := by
        rw [Subgroup.mem_centralizer_iff]
        intro m hm
        exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hz ⟨m, hm⟩)
      rwa [Subgroup.mem_subgroupOf, Group.chermakDelgadoMin_eq_centralizer_max]
    · rw [Subgroup.mem_center_iff]
      intro m
      ext
      have hmC : (m : G) ∈ Subgroup.centralizer (Group.chermakDelgadoMin G : Set G) := by
        rw [← Group.chermakDelgadoMax_eq_centralizer_min]
        exact m.property
      exact (hmC z.val hz).symm
  have hZM_cd : (Subgroup.center M).IsChermakDelgado := by
    rw [hZM_eq]
    exact (Subgroup.isChermakDelgado_subgroupOf_max_iff hL_le_M).mpr
      (Group.isChermakDelgado_chermakDelgadoMin G)
  exact isMulCommutative_of_isZGroup_of_center_isChermakDelgado M hZM_cd

/-- In any finite $Z$-group $G$, the least and greatest Chermak–Delgado subgroups coincide:
$L(G) = M(G)$. -/
theorem IsZGroup.chermakDelgadoMin_eq_chermakDelgadoMax (G : Type*) [Group G] [Finite G]
    [IsZGroup G] : Group.chermakDelgadoMin G = Group.chermakDelgadoMax G := by
  have _ : IsMulCommutative ↥(Group.chermakDelgadoMax G) :=
    IsZGroup.isMulCommutative_chermakDelgadoMax G
  refine le_antisymm (Group.chermakDelgadoMin_le_chermakDelgadoMax G) ?_
  rw [Group.chermakDelgadoMin_eq_centralizer_max]
  exact Subgroup.le_centralizer (Group.chermakDelgadoMax G)

/-- In any finite $Z$-group $G$, the Chermak–Delgado lattice `ChermakDelgado G` is a singleton
(`Subsingleton`). -/
theorem IsZGroup.subsingleton_chermakDelgado (G : Type*) [Group G] [Finite G] [IsZGroup G] :
    Subsingleton (ChermakDelgado G) := by
  refine ⟨fun H K ↦ ChermakDelgado.ext ?_⟩
  have hmin_eq := IsZGroup.chermakDelgadoMin_eq_chermakDelgadoMax G
  have hH_eq : H.toSubgroup = Group.chermakDelgadoMax G :=
    le_antisymm (Group.le_chermakDelgadoMax H.isChermakDelgado)
      (hmin_eq ▸ Group.chermakDelgadoMin_le H.isChermakDelgado)
  have hK_eq : K.toSubgroup = Group.chermakDelgadoMax G :=
    le_antisymm (Group.le_chermakDelgadoMax K.isChermakDelgado)
      (hmin_eq ▸ Group.chermakDelgadoMin_le K.isChermakDelgado)
  exact hH_eq.trans hK_eq.symm

/-- In a finite $Z$-group $G$, a subgroup $H \le G$ is a Chermak–Delgado subgroup if and only if
$H = M(G)$. -/
theorem IsZGroup.isChermakDelgado_iff_eq_max {G : Type*} [Group G] [Finite G] [IsZGroup G]
    {H : Subgroup G} : H.IsChermakDelgado ↔ H = Group.chermakDelgadoMax G := by
  have _ : Subsingleton (ChermakDelgado G) := IsZGroup.subsingleton_chermakDelgado G
  refine ⟨fun hH ↦ ?_, fun h ↦ h ▸ Group.isChermakDelgado_chermakDelgadoMax G⟩
  have heq : (⟨H, hH⟩ : ChermakDelgado G) =
      ⟨Group.chermakDelgadoMax G, Group.isChermakDelgado_chermakDelgadoMax G⟩ :=
    Subsingleton.elim _ _
  exact congrArg ChermakDelgado.toSubgroup heq

/-! ### 5. Domain-Authentic `[Nontrivial]` Witnesses -/

section Witnesses

private lemma card_centralizer_singleton_perm_fin_four_le_eight {g : Equiv.Perm (Fin 4)}
    (hg : g ≠ 1) :
    Nat.card ↥(Subgroup.centralizer ({g} : Set (Equiv.Perm (Fin 4)))) ≤ 8 := by
  classical
  have hdec : ∀ x : Equiv.Perm (Fin 4), x ≠ 1 →
      ({σ : Equiv.Perm (Fin 4) | σ * x = x * σ} : Finset (Equiv.Perm (Fin 4))).card ≤ 8 := by
    decide
  let _ : Fintype ↥(Subgroup.centralizer ({g} : Set (Equiv.Perm (Fin 4)))) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simpa only [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq] using hdec g hg

private lemma card_centralizer_singleton_perm_fin_four_le_four {g : Equiv.Perm (Fin 4)}
    (hg : g ∉ TauCeti.symmetricGroupFourMatchingHom.ker) :
    Nat.card ↥(Subgroup.centralizer ({g} : Set (Equiv.Perm (Fin 4)))) ≤ 4 := by
  classical
  have hnot : ¬ (g = 1 ∨ ∃ m, g = TauCeti.symmetricGroupFourMatching m) :=
    mt TauCeti.mem_ker_symmetricGroupFourMatchingHom_iff.mpr hg
  have hdec : ∀ x : Equiv.Perm (Fin 4),
      ¬ (x = 1 ∨ x = Equiv.swap 0 1 * Equiv.swap 2 3 ∨
         x = Equiv.swap 0 3 * Equiv.swap 1 2 ∨
         x = Equiv.swap 0 2 * Equiv.swap 1 3) →
      ({σ : Equiv.Perm (Fin 4) | σ * x = x * σ} : Finset (Equiv.Perm (Fin 4))).card ≤ 4 := by
    decide
  have hx : ¬ (g = 1 ∨ g = Equiv.swap 0 1 * Equiv.swap 2 3 ∨
      g = Equiv.swap 0 3 * Equiv.swap 1 2 ∨
      g = Equiv.swap 0 2 * Equiv.swap 1 3) := by
    rintro (rfl | h0 | h1 | h2)
    · exact hnot (Or.inl rfl)
    · exact hnot (Or.inr ⟨0, h0.trans TauCeti.symmetricGroupFourMatching_zero.symm⟩)
    · exact hnot (Or.inr ⟨1, h1.trans TauCeti.symmetricGroupFourMatching_one.symm⟩)
    · exact hnot (Or.inr ⟨2, h2.trans TauCeti.symmetricGroupFourMatching_two.symm⟩)
  let _ : Fintype ↥(Subgroup.centralizer ({g} : Set (Equiv.Perm (Fin 4)))) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simpa only [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq] using hdec g hx

private lemma chermakDelgadoMeasure_le_twenty_four_of_le_matchingKer
    {H : Subgroup (Equiv.Perm (Fin 4))}
    (hHV : H ≤ TauCeti.symmetricGroupFourMatchingHom.ker) :
    H.chermakDelgadoMeasure ≤ 24 := by
  let V : Subgroup (Equiv.Perm (Fin 4)) := TauCeti.symmetricGroupFourMatchingHom.ker
  have hcardS4 : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
    rw [Nat.card_perm, Nat.card_fin]; decide
  have hcardV : Nat.card V = 4 := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup V
    have hQ : Nat.card (Equiv.Perm (Fin 4) ⧸ V) = 6 := by
      rw [Nat.card_congr TauCeti.symmetricGroupFourQuotientMatchingEquiv.toEquiv,
        Nat.card_perm, Nat.card_fin]; rfl
    rw [hcardS4, hQ] at hmul
    omega
  have hCV_le : Subgroup.centralizer (V : Set (Equiv.Perm (Fin 4))) ≤ V := by
    intro σ hσ
    have h0 : Equiv.swap 0 1 * Equiv.swap 2 3 ∈ V :=
      TauCeti.mem_ker_symmetricGroupFourMatchingHom_iff.mpr
        (Or.inr ⟨0, TauCeti.symmetricGroupFourMatching_zero.symm⟩)
    have h1 : Equiv.swap 0 3 * Equiv.swap 1 2 ∈ V :=
      TauCeti.mem_ker_symmetricGroupFourMatchingHom_iff.mpr
        (Or.inr ⟨1, TauCeti.symmetricGroupFourMatching_one.symm⟩)
    have hc0 := Subgroup.mem_centralizer_iff.mp hσ _ h0
    have hc1 := Subgroup.mem_centralizer_iff.mp hσ _ h1
    have hdec : ∀ τ : Equiv.Perm (Fin 4),
        (Equiv.swap 0 1 * Equiv.swap 2 3) * τ = τ * (Equiv.swap 0 1 * Equiv.swap 2 3) →
        (Equiv.swap 0 3 * Equiv.swap 1 2) * τ = τ * (Equiv.swap 0 3 * Equiv.swap 1 2) →
        (τ = 1 ∨ τ = Equiv.swap 0 1 * Equiv.swap 2 3 ∨
         τ = Equiv.swap 0 3 * Equiv.swap 1 2 ∨
         τ = Equiv.swap 0 2 * Equiv.swap 1 3) := by decide
    rw [TauCeti.mem_ker_symmetricGroupFourMatchingHom_iff]
    rcases hdec σ hc0 hc1 with rfl | h | h | h
    · exact Or.inl rfl
    · exact Or.inr ⟨0, h.trans TauCeti.symmetricGroupFourMatching_zero.symm⟩
    · exact Or.inr ⟨1, h.trans TauCeti.symmetricGroupFourMatching_one.symm⟩
    · exact Or.inr ⟨2, h.trans TauCeti.symmetricGroupFourMatching_two.symm⟩
  by_cases hH1 : H = ⊥
  · subst hH1; rw [Subgroup.chermakDelgadoMeasure_bot, hcardS4]
  · obtain ⟨g, hgH, hg1⟩ := H.bot_or_exists_ne_one.resolve_left hH1
    have hCH_le8 : Nat.card ↥(Subgroup.centralizer (H : Set (Equiv.Perm (Fin 4)))) ≤ 8 :=
      (Subgroup.card_le_of_le (Subgroup.centralizer_le (Set.singleton_subset_iff.mpr hgH))).trans
        (card_centralizer_singleton_perm_fin_four_le_eight hg1)
    by_cases hH_eq_V : H = V
    · subst hH_eq_V
      rw [Subgroup.chermakDelgadoMeasure_def]
      exact (Nat.mul_le_mul hcardV.le ((Subgroup.card_le_of_le hCV_le).trans hcardV.le)).trans
        (by decide)
    · have hH_lt_V : H < V := lt_of_le_of_ne hHV hH_eq_V
      have hH_dvd : Nat.card H ∣ 2 ^ 2 := by
        have hdvd : Nat.card H ∣ Nat.card V := Subgroup.card_dvd_of_le hHV
        rwa [hcardV] at hdvd
      have hH_lt4 : Nat.card H < 4 := by
        have hsub_lt : H.subgroupOf V < ⊤ := lt_of_le_of_ne le_top fun htop ↦ hH_lt_V.ne <|
          le_antisymm hHV fun x hx ↦ by
            have hmem : (⟨x, hx⟩ : V) ∈ H.subgroupOf V := htop ▸ Subgroup.mem_top _
            exact hmem
        have hlt := natCard_lt_of_lt_top hsub_lt
        rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHV).toEquiv, hcardV] at hlt
      have hH_le2 : Nat.card H ≤ 2 := by
        rcases (Nat.dvd_prime_pow Nat.prime_two).mp hH_dvd with ⟨k, hk, hcardk⟩
        interval_cases k <;> omega
      rw [Subgroup.chermakDelgadoMeasure_def]
      exact (Nat.mul_le_mul hH_le2 hCH_le8).trans (by decide)

private lemma chermakDelgadoMeasure_perm_fin_four_le_twenty_four
    (H : Subgroup (Equiv.Perm (Fin 4))) : H.chermakDelgadoMeasure ≤ 24 := by
  let V : Subgroup (Equiv.Perm (Fin 4)) := TauCeti.symmetricGroupFourMatchingHom.ker
  let C : Subgroup (Equiv.Perm (Fin 4)) := Subgroup.centralizer (H : Set (Equiv.Perm (Fin 4)))
  by_cases hHV : H ≤ V
  · exact chermakDelgadoMeasure_le_twenty_four_of_le_matchingKer hHV
  · by_cases hCV : C ≤ V
    · exact H.chermakDelgadoMeasure_le_centralizer.trans
        (chermakDelgadoMeasure_le_twenty_four_of_le_matchingKer hCV)
    · obtain ⟨x, hxH, hxV⟩ := Set.not_subset.mp hHV
      obtain ⟨y, hyC, hyV⟩ := Set.not_subset.mp hCV
      have hCH_le4 : Nat.card C ≤ 4 :=
        (Subgroup.card_le_of_le (Subgroup.centralizer_le (Set.singleton_subset_iff.mpr hxH))).trans
          (card_centralizer_singleton_perm_fin_four_le_four hxV)
      have hH_le_Cy : H ≤ Subgroup.centralizer ({y} : Set (Equiv.Perm (Fin 4))) :=
        Set.subset_centralizer_centralizer.trans
          (Subgroup.centralizer_le (Set.singleton_subset_iff.mpr hyC))
      have hH_le4 : Nat.card H ≤ 4 :=
        (Subgroup.card_le_of_le hH_le_Cy).trans
          (card_centralizer_singleton_perm_fin_four_le_four hyV)
      rw [Subgroup.chermakDelgadoMeasure_def]
      exact (Nat.mul_le_mul hH_le4 hCH_le4).trans (by decide)

/-- On the symmetric group $\mathrm{Sym}(\mathrm{Fin}\, 4)$ of order $24$, the maximum
Chermak–Delgado measure is $24$. -/
theorem Group.maxChermakDelgadoMeasure_perm_fin_four :
    Group.maxChermakDelgadoMeasure (Equiv.Perm (Fin 4)) = 24 := by
  have hcardS4 : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
    rw [Nat.card_perm, Nat.card_fin]; decide
  refine le_antisymm ?_ (hcardS4 ▸ Group.natCard_le_maxChermakDelgadoMeasure (Equiv.Perm (Fin 4)))
  obtain ⟨H, hH⟩ := Group.exists_chermakDelgadoMeasure_eq_max (Equiv.Perm (Fin 4))
  exact hH ▸ chermakDelgadoMeasure_perm_fin_four_le_twenty_four H

/-- On $\mathrm{Sym}(\mathrm{Fin}\, 4)$, the trivial subgroup $\bot$ is a Chermak–Delgado subgroup
($m = 24 = m^*$). -/
theorem Subgroup.isChermakDelgado_bot_perm_fin_four :
    (⊥ : Subgroup (Equiv.Perm (Fin 4))).IsChermakDelgado := by
  rw [Subgroup.isChermakDelgado_iff, Subgroup.chermakDelgadoMeasure_bot,
    Group.maxChermakDelgadoMeasure_perm_fin_four, Nat.card_perm, Nat.card_fin]
  decide

/-- No nontrivial $p$-subgroup $H \le \mathrm{Sym}(\mathrm{Fin}\, 4)$ belongs to
$\mathcal{CD}(\mathrm{Sym}(\mathrm{Fin}\, 4))$. -/
theorem Group.not_isChermakDelgado_of_isPGroup_perm_fin_four {p : ℕ} [Fact p.Prime]
    {H : Subgroup (Equiv.Perm (Fin 4))} (hHp : IsPGroup p H) (hHne : H ≠ ⊥) :
    ¬ H.IsChermakDelgado :=
  Group.not_isChermakDelgado_of_isPGroup_of_bot Subgroup.isChermakDelgado_bot_perm_fin_four
    hHp hHne

/-- Because `DihedralGroup 3` is a finite $Z$-group, its Chermak–Delgado lattice
`ChermakDelgado (DihedralGroup 3)` is a singleton (`Subsingleton`). -/
theorem IsZGroup.subsingleton_chermakDelgado_dihedralGroup_three :
    Subsingleton (ChermakDelgado (DihedralGroup 3)) :=
  have _ : IsZGroup (DihedralGroup 3) := DihedralGroup.isZGroup_three
  IsZGroup.subsingleton_chermakDelgado (DihedralGroup 3)

/-- In `DihedralGroup 3` of order $6$, the greatest Chermak–Delgado subgroup $M(D_3)$ equals the
rotation subgroup `TauCeti.dihedralRotations 3`. -/
theorem Group.chermakDelgadoMax_dihedralGroup_three :
    Group.chermakDelgadoMax (DihedralGroup 3) = TauCeti.dihedralRotations 3 := by
  have _ : IsZGroup (DihedralGroup 3) := DihedralGroup.isZGroup_three
  refine (IsZGroup.isChermakDelgado_iff_eq_max.mp ?_).symm
  have hCR : Subgroup.centralizer (TauCeti.dihedralRotations 3 : Set (DihedralGroup 3)) =
      TauCeti.dihedralRotations 3 := by
    refine le_antisymm (fun g hg ↦ ?_) (Subgroup.le_centralizer _)
    by_contra hnot
    have hconj := TauCeti.conj_eq_inv_of_notMem_dihedralRotations hnot
      (TauCeti.r_mem_dihedralRotations (1 : ZMod 3))
    have hcomm := hg (DihedralGroup.r 1) (TauCeti.r_mem_dihedralRotations 1)
    have heq : DihedralGroup.r (1 : ZMod 3) = (DihedralGroup.r 1)⁻¹ := by
      calc DihedralGroup.r (1 : ZMod 3) = g * DihedralGroup.r 1 * g⁻¹ := by
              rw [← hcomm, mul_inv_cancel_right]
        _ = (DihedralGroup.r 1)⁻¹ := hconj
    rw [DihedralGroup.inv_r] at heq
    exact absurd heq (by decide)
  have hmR : (TauCeti.dihedralRotations 3).chermakDelgadoMeasure = 9 := by
    rw [Subgroup.chermakDelgadoMeasure_def, hCR, TauCeti.card_dihedralRotations]
  refine Subgroup.isChermakDelgado_iff_forall_le.mpr fun K ↦ ?_
  rw [hmR]
  have hcardD3 : Nat.card (DihedralGroup 3) = 6 := by rw [DihedralGroup.nat_card]
  have hZD3 : Subgroup.center (DihedralGroup 3) = ⊥ := by
    ext g
    rw [Subgroup.mem_center_iff, Subgroup.mem_bot]
    refine ⟨fun hg ↦ ?_, fun hg ↦ by subst hg; simp⟩
    have h1 := hg (DihedralGroup.r 1)
    have h2 := hg (DihedralGroup.sr 0)
    revert g h1 h2
    decide
  rcases eq_or_lt_of_le (le_top : K ≤ ⊤) with rfl | hK_lt
  · rw [Subgroup.chermakDelgadoMeasure_top, hZD3, Subgroup.card_bot, hcardD3]; decide
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ K) with hK_bot | hK_gt
  · subst hK_bot; rw [Subgroup.chermakDelgadoMeasure_bot, hcardD3]; decide
  · have hCK_lt : Subgroup.centralizer (K : Set (DihedralGroup 3)) < ⊤ :=
      lt_of_le_of_ne le_top fun htop ↦ hK_gt.ne' (le_bot_iff.mp (SetLike.coe_subset_coe.mp
        (hZD3 ▸ Subgroup.centralizer_eq_top_iff_subset.mp htop)))
    have hdvd_le3 : ∀ {d : ℕ}, d ∣ 6 → d < 6 → d ≤ 3 := by
      rintro (_ | _ | _ | _ | _ | _ | d) hd hlt
      · omega
      · omega
      · omega
      · omega
      · exact absurd hd (by decide)
      · exact absurd hd (by decide)
      · omega
    rw [Subgroup.chermakDelgadoMeasure_def]
    exact Nat.mul_le_mul
      (hdvd_le3 (hcardD3 ▸ Subgroup.card_subgroup_dvd_card K)
        (hcardD3 ▸ natCard_lt_of_lt_top hK_lt))
      (hdvd_le3 (hcardD3 ▸ Subgroup.card_subgroup_dvd_card _)
        (hcardD3 ▸ natCard_lt_of_lt_top hCK_lt))

/-- In the non-abelian $2$-group `DihedralGroup 4` of order $8$, the Chermak–Delgado lattice
`ChermakDelgado (DihedralGroup 4)` is nontrivial (both $\top$ and `TauCeti.dihedralRotations 4`
have Chermak–Delgado measure $16$). -/
theorem Group.nontrivial_chermakDelgado_dihedralGroup_four :
    Nontrivial (ChermakDelgado (DihedralGroup 4)) := by
  have hcardD4 : Nat.card (DihedralGroup 4) = 8 := by rw [DihedralGroup.nat_card]
  have hZD4_card : Nat.card ↥(Subgroup.center (DihedralGroup 4)) = 2 := by
    have hZ_eq : (Subgroup.center (DihedralGroup 4) : Set (DihedralGroup 4)) =
        {DihedralGroup.r 0, DihedralGroup.r 2} := by
      ext g
      rw [SetLike.mem_coe, Subgroup.mem_center_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun hg ↦ ?_, ?_⟩
      · have h1 := hg (DihedralGroup.r 1)
        have h2 := hg (DihedralGroup.sr 0)
        revert g h1 h2
        decide
      · rintro (rfl | rfl) <;> intro x <;> revert x <;> decide
    rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq, hZ_eq, Set.ncard_pair (by decide)]
  have hm_top : (⊤ : Subgroup (DihedralGroup 4)).chermakDelgadoMeasure = 16 := by
    rw [Subgroup.chermakDelgadoMeasure_top, hcardD4, hZD4_card]
  have hm_rot : (TauCeti.dihedralRotations 4).chermakDelgadoMeasure = 16 := by
    rw [Subgroup.chermakDelgadoMeasure_def, IsPGroup.centralizer_dihedralRotations_four,
      TauCeti.card_dihedralRotations]
  have hmax_le : ∀ H : Subgroup (DihedralGroup 4), H.chermakDelgadoMeasure ≤ 16 := fun H ↦ by
    rcases eq_or_lt_of_le (le_top : H ≤ ⊤) with rfl | hH_lt
    · rw [hm_top]
    rcases eq_or_lt_of_le (le_top : Subgroup.centralizer (H : Set (DihedralGroup 4)) ≤ ⊤) with
      hC_top | hC_lt
    · have hH_le_Z : H ≤ Subgroup.center (DihedralGroup 4) :=
        Subgroup.centralizer_eq_top_iff_subset.mp hC_top
      rw [Subgroup.chermakDelgadoMeasure_def, hC_top, Subgroup.card_top, hcardD4]
      exact (Nat.mul_le_mul_right 8
        ((Subgroup.card_le_of_le hH_le_Z).trans hZD4_card.le)).trans (by decide)
    · have hdvd_le4 : ∀ {d : ℕ}, d ∣ 8 → d < 8 → d ≤ 4 := fun {d} hd hlt ↦ by
        rcases (Nat.dvd_prime_pow Nat.prime_two).mp (show d ∣ 2 ^ 3 from hd) with ⟨k, hk, rfl⟩
        interval_cases k <;> omega
      rw [Subgroup.chermakDelgadoMeasure_def]
      exact Nat.mul_le_mul
        (hdvd_le4 (hcardD4 ▸ Subgroup.card_subgroup_dvd_card H)
          (hcardD4 ▸ natCard_lt_of_lt_top hH_lt))
        (hdvd_le4 (hcardD4 ▸ Subgroup.card_subgroup_dvd_card _)
          (hcardD4 ▸ natCard_lt_of_lt_top hC_lt))
  have hmax16 : Group.maxChermakDelgadoMeasure (DihedralGroup 4) = 16 := by
    refine le_antisymm ?_ (hm_top ▸ Group.chermakDelgadoMeasure_le_max ⊤)
    obtain ⟨H, hH⟩ := Group.exists_chermakDelgadoMeasure_eq_max (DihedralGroup 4)
    exact hH ▸ hmax_le H
  have htop_cd : (⊤ : Subgroup (DihedralGroup 4)).IsChermakDelgado :=
    Subgroup.isChermakDelgado_iff.mpr (hm_top.trans hmax16.symm)
  have hrot_cd : (TauCeti.dihedralRotations 4).IsChermakDelgado :=
    Subgroup.isChermakDelgado_iff.mpr (hm_rot.trans hmax16.symm)
  refine ⟨⟨⟨⊤, htop_cd⟩, ⟨TauCeti.dihedralRotations 4, hrot_cd⟩, fun heq ↦ ?_⟩⟩
  have hsub_eq : (⊤ : Subgroup (DihedralGroup 4)) = TauCeti.dihedralRotations 4 :=
    congrArg ChermakDelgado.toSubgroup heq
  exact TauCeti.sr_notMem_dihedralRotations (0 : ZMod 4) (hsub_eq ▸ Subgroup.mem_top _)

end Witnesses

end
