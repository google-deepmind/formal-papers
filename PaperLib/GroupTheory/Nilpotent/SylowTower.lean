module

public import PaperLib.GroupTheory.Finite.PCriterion
public import PaperLib.GroupTheory.Nilpotent.Supersolvable

import PaperLib.GroupTheory.Nilpotent.FiniteSupersolvable

/-!
# Largest-Prime Sylow Towers in Finite Supersolvable Groups

This module establishes the largest-prime Sylow tower property of finite supersolvable groups
under standard Lean axioms: if $G$ is finite and supersolvable and $p$ is a prime at least as
large as every prime divisor of $|G|$, then $G$ is $p$-closed (`Group.IsPClosed p G`), its
$p$-core $O_p(G)$ is a Hall $\{p\}$-subgroup of $G$, and every Sylow $p$-subgroup of $G$ is normal
in $G$, together with a nontrivial separation witness on $\mathrm{Sym}(3)$ at $p = 3$ vs. $p = 2$.

## Main declarations

- `Group.IsSupersolvable.isPClosed_of_forall_prime_dvd_le`: largest-prime $p$-closure of finite
  supersolvable groups.
- `Group.IsSupersolvable.isHallPiSubgroup_pCore_of_max_prime`: in a finite supersolvable group,
  the $p$-core at a largest prime $p$ is a Hall $\{p\}$-subgroup.
- `Group.IsSupersolvable.normal_sylow_of_max_prime`: normality of every Sylow $p$-subgroup at a
  largest prime $p$ in a finite supersolvable group.
- `Equiv.Perm.normal_sylow_three_of_isSupersolvable_fin_three`: `[Nontrivial]` witness on
  $\mathrm{Sym}(3)$ showing $3$-closure and normal Sylow $3$-subgroups while $2$-closure fails.

## References

* Zhenya Liu, Wenbin Guo, *The permutability of $\sigma_i$-sylowizers of some
  $\sigma_i$-subgroups in finite groups*, arXiv:2301.02337 (2023) (source licensed under CC BY
  4.0).
-/

public section

namespace Group.IsSupersolvable

/-- **Sylow tower largest-prime theorem**: if `G` is a finite supersolvable group and `p` is a
prime greater than or equal to every prime divisor of `Nat.card G`, then `G` is `p`-closed
(`Group.IsPClosed p G`). -/
theorem isPClosed_of_forall_prime_dvd_le {G : Type*} [Group G] [Finite G]
    [Group.IsSupersolvable G] {p : ℕ} (hp : p.Prime)
    (hmax : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → q ≤ p) : Group.IsPClosed p G := by
  have : Fact p.Prime := ⟨hp⟩
  suffices ∀ (c : ℕ) (H : Type _) [Group H] [Finite H] [Group.IsSupersolvable H],
      Nat.card H = c → (∀ q : ℕ, q.Prime → q ∣ Nat.card H → q ≤ p) → Group.IsPClosed p H from
    this (Nat.card G) G rfl hmax
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro H _ _ _ hc hmaxH
    rcases subsingleton_or_nontrivial H with _ | _
    · exact (IsPiGroup.of_subsingleton ({p}ᶜ : Set ℕ) H).isPClosed
    · obtain ⟨M, hMN, -, hq⟩ :=
        Group.IsSupersolvable.exists_normal_le_prime_card (N := (⊤ : Subgroup H)) top_ne_bot
      have : M.Normal := hMN
      have hqp : Nat.card M ≤ p := hmaxH (Nat.card M) hq (Subgroup.card_subgroup_dvd_card M)
      have hlt_c : Nat.card (H ⧸ M) < c := by
        rw [← hc, Subgroup.card_eq_card_quotient_mul_card_subgroup M]
        exact lt_mul_of_one_lt_right Nat.card_pos hq.one_lt
      have hQ : Group.IsPClosed p (H ⧸ M) := ih (Nat.card (H ⧸ M)) hlt_c (H ⧸ M) rfl
        fun r hr hdvd ↦ hmaxH r hr (hdvd.trans (Subgroup.card_quotient_dvd_card M))
      obtain ⟨Pbar, hPbar_norm⟩ := (Group.isPClosed_iff_exists_sylow_normal hp).mp hQ
      let π := QuotientGroup.mk' M
      let K : Subgroup H := (Pbar : Subgroup (H ⧸ M)).comap π
      have : K.Normal := hPbar_norm.comap π
      have hMK : M ≤ K := (QuotientGroup.ker_mk' M).symm.le.trans (MonoidHom.ker_le_comap π _)
      have hK_ndvd : ¬ p ∣ K.index := by
        rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective M)]
        exact Pbar.not_dvd_index
      let ψ : K →* Pbar := (π.comp K.subtype).codRestrict Pbar fun x ↦ x.property
      have hψ_surj : Function.Surjective ψ := fun ⟨y, hy⟩ ↦ by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective M y; exact ⟨⟨x, hy⟩, rfl⟩
      have hψ_ker : ψ.ker = M.subgroupOf K := by
        ext x; rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff]
        exact QuotientGroup.eq_one_iff (x : H)
      have hcard_quot : (M.subgroupOf K).index = Nat.card Pbar :=
        (M.subgroupOf K).index_eq_card.trans <| Nat.card_congr <|
          ((QuotientGroup.quotientMulEquivOfEq hψ_ker.symm).trans
            (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj)).toEquiv
      obtain ⟨a, ha⟩ := Pbar.isPGroup.exists_card_eq
      have hcardK : Nat.card K = Nat.card M * p ^ a := by
        rw [← (M.subgroupOf K).card_mul_index, hcard_quot, ha,
          Nat.card_congr (Subgroup.subgroupOfEquivOfLe hMK).toEquiv]
      rcases eq_or_lt_of_le hqp with hqp_eq | hqp_lt
      · have hKp : IsPGroup p K :=
          IsPGroup.of_card (n := a + 1) (by rw [hcardK, hqp_eq, pow_succ'])
        exact (Group.isPClosed_iff_exists_sylow_normal hp).mpr ⟨hKp.toSylow hK_ndvd, ‹K.Normal›⟩
      · obtain ⟨P₀⟩ : Nonempty (Sylow p K) := inferInstance
        have hcop : ((P₀ : Subgroup K).index).Coprime (p ^ a) :=
          (hp.coprime_iff_not_dvd.mpr P₀.not_dvd_index).symm.pow_right a
        have hidx_M : (P₀ : Subgroup K).index ∣ Nat.card M :=
          hcop.dvd_of_dvd_mul_right (hcardK ▸ Subgroup.index_dvd_card (P₀ : Subgroup K))
        have hsyl1 : Nat.card (Sylow p K) = 1 :=
          ((Nat.dvd_prime hq).mp (P₀.card_dvd_index.trans hidx_M)).resolve_right fun hcard_eq ↦ by
            have hmod : Nat.card M % p = 1 % p := hcard_eq ▸ card_sylow_modEq_one p K
            rw [Nat.mod_eq_of_lt hqp_lt, Nat.mod_eq_of_lt hp.one_lt] at hmod
            exact hq.ne_one hmod
        have : Subsingleton (Sylow p K) := Finite.card_le_one_iff_subsingleton.mp hsyl1.le
        let P_H : Subgroup H := (P₀ : Subgroup K).map K.subtype
        have hPH_norm : P_H.Normal := ConjAct.normal_of_characteristic_of_normal
        have hPH_ndvd : ¬ p ∣ P_H.index := by
          rw [Subgroup.index_map_subtype (P₀ : Subgroup K)]
          exact hp.not_dvd_mul P₀.not_dvd_index hK_ndvd
        exact (Group.isPClosed_iff_exists_sylow_normal hp).mpr
          ⟨(P₀.isPGroup.map K.subtype).toSylow hPH_ndvd, hPH_norm⟩

/-- In a finite supersolvable group `G`, if `p` is a prime greater than or equal to every prime
divisor of `Nat.card G`, then `Subgroup.pCore p G` is a Hall `{p}`-subgroup of `G`. -/
theorem isHallPiSubgroup_pCore_of_max_prime {G : Type*} [Group G] [Finite G]
    [Group.IsSupersolvable G] {p : ℕ} (hp : p.Prime)
    (hmax : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → q ≤ p) :
    (Subgroup.pCore p G).IsHallPiSubgroup {p} :=
  (Group.isPClosed_iff_isHallPiSubgroup_pCore hp).mp
    (isPClosed_of_forall_prime_dvd_le hp hmax)

/-- In a finite supersolvable group `G`, if `p` is a prime greater than or equal to every prime
divisor of `Nat.card G`, then every Sylow `p`-subgroup of `G` is normal in `G`. -/
theorem normal_sylow_of_max_prime {G : Type*} [Group G] [Finite G]
    [Group.IsSupersolvable G] {p : ℕ} (hp : p.Prime)
    (hmax : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → q ≤ p) (P : Sylow p G) :
    (P : Subgroup G).Normal :=
  (Group.isPClosed_iff_forall_sylow_normal hp).mp
    (isPClosed_of_forall_prime_dvd_le hp hmax) P

end Group.IsSupersolvable

namespace Equiv.Perm

/-- Concrete `[Nontrivial]` witness on `Equiv.Perm (Fin 3)` (`p = 3`): `Sym(3)` is supersolvable
with largest prime divisor `3`, so `Sym(3)` is `3`-closed and every Sylow `3`-subgroup is normal
(whereas `Sym(3)` is not `2`-closed). -/
theorem normal_sylow_three_of_isSupersolvable_fin_three :
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      Group.IsSupersolvable (Equiv.Perm (Fin 3)) ∧
      (∀ q : ℕ, q.Prime → q ∣ Nat.card (Equiv.Perm (Fin 3)) → q ≤ 3) ∧
      Group.IsPClosed 3 (Equiv.Perm (Fin 3)) ∧
      (∀ P : Sylow 3 (Equiv.Perm (Fin 3)), (P : Subgroup (Equiv.Perm (Fin 3))).Normal) ∧
      ¬ Group.IsPClosed 2 (Equiv.Perm (Fin 3)) := by
  have hmax : ∀ q : ℕ, q.Prime → q ∣ Nat.card (Equiv.Perm (Fin 3)) → q ≤ 3 := fun q hq hdvd ↦ by
    have hc : Nat.card (Equiv.Perm (Fin 3)) = 6 := by rw [Nat.card_perm, Nat.card_fin]; rfl
    rw [hc] at hdvd
    have hle6 : q ≤ 6 := Nat.le_of_dvd (by decide) hdvd
    revert hq hdvd; interval_cases q <;> decide
  exact ⟨⟨1, Equiv.swap 0 1, by decide⟩, inferInstance, hmax,
    Group.IsSupersolvable.isPClosed_of_forall_prime_dvd_le Nat.prime_three hmax,
    Group.IsSupersolvable.normal_sylow_of_max_prime Nat.prime_three hmax,
    Group.not_isPClosed_two_perm_fin_three⟩

end Equiv.Perm
