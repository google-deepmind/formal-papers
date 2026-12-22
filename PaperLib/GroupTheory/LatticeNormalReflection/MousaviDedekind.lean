module

public import PaperLib.GroupTheory.LatticeNormalReflection.MousaviTwoGroup
public import PaperLib.GroupTheory.SpecificGroups.Dihedral
public import PaperLib.GroupTheory.SpecificGroups.Quaternion
public import PaperLib.GroupTheory.SpecificGroups.Semidihedral

import PaperLib.GroupTheory.PGroup.CyclicMaximal
import PaperLib.GroupTheory.SpecificGroups.DihedralPermutability
import PaperLib.GroupTheory.SpecificGroups.DihedralSubgroup
import PaperLib.GroupTheory.SpecificGroups.ModularPGroup
import PaperLib.GroupTheory.SpecificGroups.TwoGroupCommutativity
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Sylow
import TauCeti.GroupTheory.PGroup.Basic
import TauCeti.GroupTheory.PGroup.ConjugateElements
import TauCeti.GroupTheory.PGroup.Coset
import TauCeti.GroupTheory.PGroup.Extraspecial
import TauCeti.GroupTheory.PGroup.FixedPointSum
import TauCeti.GroupTheory.PGroup.Quotient
import TauCeti.GroupTheory.PGroup.StableChiefSeries
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Subgroups

/-!
# Cyclic-Maximal Exclusions and Commutator Structure of Dedekind $p$-Groups

This module supplies two key building blocks for Mousavi's classification (1999) of finite
$p$-groups with $\gamma(G) = \mathrm{nonNormalConjClassCount}(G) = 2$:

1. **Suzuki-family exclusions from $\gamma(G) = 2$ and cyclic-maximal $p$-group classification**:
   - `Group.nonNormalConjClassCount_dihedral_two_pow_ne_two`: $\gamma(D_{2^m}) \neq 2$ ($m \ge 3$).
   - `Group.nonNormalConjClassCount_quaternion_two_pow_ne_two`: $\gamma(Q_{2^m}) \neq 2$
     ($m \ge 3$).
   - `Group.nonNormalConjClassCount_semidihedral_ne_two`: $\gamma(SD_k) \neq 2$ for all $k$.
   - `Group.mousavi_of_cyclic_maximal`: a finite $p$-group with $\gamma(G) = 2$ and a cyclic
     subgroup of index $p$ has $p = 2$ and is isomorphic to $D_8$ or $Q_{16}$.
2. **Derived-subgroup structure of finite non-abelian Dedekind $p$-groups**:
   - `Group.dedekind_pgroup_commutator`: every finite non-abelian Dedekind $p$-group $Q$ has
     $p = 2$, $|Q'| = 2$, $q^2 \in Q'$ for all $q \in Q$, and elements $a, b \in Q$ of order $4$
     with $a^2 = b^2 = [b, a]$ generating $Q'$.

## Main declarations

- `Group.nonNormalConjClassCount_dihedral_two_pow_ne_two`
- `Group.nonNormalConjClassCount_quaternion_two_pow_ne_two`
- `Group.nonNormalConjClassCount_semidihedral_ne_two`
- `Group.mousavi_of_cyclic_maximal`
- `Group.dedekind_pgroup_commutator`
-/

@[expose] public section

open scoped Pointwise commutatorElement

namespace Group

section Helpers

variable {G : Type*} [Group G]

/-- A quotient `G ⧸ N` by a normal subgroup `N` is commutative iff `commutator G ≤ N`. -/
lemma quotient_isMulCommutative_iff_commutator_le (N : Subgroup G) [N.Normal] :
    IsMulCommutative (G ⧸ N) ↔ commutator G ≤ N := by
  constructor
  · intro hc
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨a, b, rfl⟩
    change ⁅a, b⁆ ∈ N
    have h1 : (QuotientGroup.mk ⁅a, b⁆ : G ⧸ N) = 1 := by
      rw [← QuotientGroup.mk'_apply N, map_commutatorElement,
        commutatorElement_eq_one_iff_commute]
      exact hc.is_comm.comm _ _
    exact (QuotientGroup.eq_one_iff (N := N) ⁅a, b⁆).mp h1
  · intro hle
    refine ⟨⟨fun x y ↦ ?_⟩⟩
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    have h1 : (QuotientGroup.mk ⁅a, b⁆ : G ⧸ N) = 1 := by
      rw [QuotientGroup.eq_one_iff]
      exact hle (Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b))
    exact commutatorElement_eq_one_iff_commute.mp h1

/-- A group `G` is commutative iff `commutator G = ⊥`. -/
lemma commutator_eq_bot_iff_isMulCommutative : commutator G = ⊥ ↔ IsMulCommutative G := by
  constructor
  · intro hbot
    refine ⟨⟨fun a b ↦ commutatorElement_eq_one_iff_commute.mp ?_⟩⟩
    exact Subgroup.mem_bot.mp
      (hbot ▸ Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b))
  · intro hc
    rw [eq_bot_iff, commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨a, b, rfl⟩
    exact Subgroup.mem_bot.mpr (commutatorElement_eq_one_iff_commute.mpr (hc.is_comm.comm a b))

/-- Every commutative group is Dedekind. -/
lemma isDedekind_of_isMulCommutative (hc : IsMulCommutative G) : IsDedekind G :=
  ⟨fun H ↦ ⟨fun x hx g ↦ by rw [hc.is_comm.comm g x, mul_inv_cancel_right]; exact hx⟩⟩

/-- Image of the commutator subgroup under `QuotientGroup.mk' N` is `commutator (G ⧸ N)`. -/
lemma commutator_quotient_eq_map (N : Subgroup G) [N.Normal] :
    commutator (G ⧸ N) = (commutator G).map (QuotientGroup.mk' N) := by
  rw [commutator_eq_closure, commutator_eq_closure]
  rw [MonoidHom.map_closure]
  congr 1; ext q
  simp only [Set.mem_image, QuotientGroup.mk'_apply]
  constructor
  · rintro ⟨⟨x⟩, ⟨y⟩, rfl⟩; exact ⟨⁅x, y⁆, ⟨x, y, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, y, rfl⟩, rfl⟩; exact ⟨QuotientGroup.mk x, QuotientGroup.mk y, rfl⟩

end Helpers

section SuzukiExclusions

private lemma dihedral_sr_not_normal {m : ℕ} (hm : 2 ≤ m) (i : ZMod (2 ^ m)) :
    ¬ (Subgroup.zpowers (DihedralGroup.sr i)).Normal := by
  have : NeZero (2 ^ m) := ⟨pow_ne_zero m (by decide)⟩
  have h2_ne_0 : (2 : ZMod (2 ^ m)) ≠ 0 := fun h0 ↦ by
    have hdvd := (ZMod.natCast_eq_zero_iff 2 (2 ^ m)).mp (by simpa using h0)
    have h4 : 4 ≤ 2 ^ m := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
    have hle := Nat.le_of_dvd (by decide) hdvd
    omega
  intro hN
  have hconj : DihedralGroup.r 1 * DihedralGroup.sr i * (DihedralGroup.r 1)⁻¹ ∈
      Subgroup.zpowers (DihedralGroup.sr i) :=
    hN.conj_mem (DihedralGroup.sr i) (Subgroup.mem_zpowers _) (DihedralGroup.r 1)
  have hcalc : DihedralGroup.r 1 * DihedralGroup.sr i * (DihedralGroup.r 1)⁻¹ =
      DihedralGroup.sr (i - 2) := by
    rw [DihedralGroup.inv_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r]
    congr 1; ring
  rw [hcalc, TauCeti.mem_zpowers_dihedralSr_iff] at hconj
  rcases hconj with h1 | h2
  · rw [DihedralGroup.one_def] at h1; nomatch h1
  · exact h2_ne_0 (by linear_combination -(DihedralGroup.sr.inj h2))

private lemma dihedral_sr_one_not_mem_orbit_zero {m : ℕ} (hm : 1 ≤ m) :
    Subgroup.zpowers (DihedralGroup.sr (1 : ZMod (2 ^ m))) ∉
      MulAction.orbit (ConjAct (DihedralGroup (2 ^ m)))
        (Subgroup.zpowers (DihedralGroup.sr (0 : ZMod (2 ^ m)))) := by
  have : NeZero (2 ^ m) := ⟨pow_ne_zero m (by decide)⟩
  rintro ⟨g, hg⟩
  have hmem : ConjAct.ofConjAct g * DihedralGroup.sr 0 * (ConjAct.ofConjAct g)⁻¹ ∈
      Subgroup.zpowers (DihedralGroup.sr (1 : ZMod (2 ^ m))) := by
    change g • Subgroup.zpowers (DihedralGroup.sr (0 : ZMod (2 ^ m))) =
      Subgroup.zpowers (DihedralGroup.sr (1 : ZMod (2 ^ m))) at hg
    rw [← hg, conjAct_smul_eq]
    exact ⟨DihedralGroup.sr 0, Subgroup.mem_zpowers _, rfl⟩
  rw [TauCeti.mem_zpowers_dihedralSr_iff] at hmem
  have hne1 : ConjAct.ofConjAct g * DihedralGroup.sr (0 : ZMod (2 ^ m)) *
      (ConjAct.ofConjAct g)⁻¹ ≠ 1 := fun h1 ↦ by
    have := congrArg (fun x ↦ (ConjAct.ofConjAct g)⁻¹ * x * ConjAct.ofConjAct g) h1
    simp only [mul_assoc, inv_mul_cancel_left, mul_one, inv_mul_cancel] at this
    rw [DihedralGroup.one_def] at this; nomatch this
  have hsr_eq := hmem.resolve_left hne1
  let π := ZMod.castHom (dvd_pow_self 2 (by omega : m ≠ 0)) (ZMod 2)
  have hπ2 : π 2 = 0 := by
    rw [show (2 : ZMod (2 ^ m)) = ((2 : ℕ) : ZMod (2 ^ m)) from rfl, map_natCast]; decide
  have hpar : ∀ x : DihedralGroup (2 ^ m),
      ∃ j : ZMod (2 ^ m),
        x * DihedralGroup.sr (0 : ZMod (2 ^ m)) * x⁻¹ = DihedralGroup.sr j ∧ π j = 0 := by
    rintro (k | k)
    · refine ⟨-2 * k, ?_, by rw [map_mul, map_neg, hπ2, neg_zero, zero_mul]⟩
      rw [DihedralGroup.inv_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r]; congr 1; ring
    · refine ⟨2 * k, ?_, by rw [map_mul, hπ2, zero_mul]⟩
      rw [DihedralGroup.inv_sr, DihedralGroup.sr_mul_sr, DihedralGroup.r_mul_sr]; congr 1; ring
  obtain ⟨j, hj, hπj⟩ := hpar (ConjAct.ofConjAct g)
  rw [hj] at hsr_eq
  rw [DihedralGroup.sr.inj hsr_eq, map_one] at hπj
  exact absurd hπj (by decide)

/-- For every $m \ge 3$, `DihedralGroup (2 ^ m)` does not have $\gamma(D_{2^m}) = 2$: the two
reflection subgroups `⟨sr 0⟩`, `⟨sr 1⟩` of order $2$ and `dihedralSubgroup (2 ^ m) 2 0` of order
$4$ represent three distinct non-normal conjugacy classes. -/
theorem nonNormalConjClassCount_dihedral_two_pow_ne_two {m : ℕ} (hm : 3 ≤ m) :
    nonNormalConjClassCount (DihedralGroup (2 ^ m)) ≠ 2 := by
  have : NeZero (2 ^ m) := ⟨pow_ne_zero m (by decide)⟩
  let K₁ : Subgroup (DihedralGroup (2 ^ m)) := Subgroup.zpowers (DihedralGroup.sr 0)
  let K₂ : Subgroup (DihedralGroup (2 ^ m)) := Subgroup.zpowers (DihedralGroup.sr 1)
  let K₃ : Subgroup (DihedralGroup (2 ^ m)) := DihedralGroup.dihedralSubgroup (2 ^ m) 2 0
  have hK₁_nn : ¬ K₁.Normal := dihedral_sr_not_normal (by omega) 0
  have hK₂_nn : ¬ K₂.Normal := dihedral_sr_not_normal (by omega) 1
  have hK₃_nn : ¬ K₃.Normal := by
    rw [DihedralGroup.normal_dihedralSubgroup_iff (pow_pos (by decide) m)
      (dvd_pow_self 2 (by omega))]
    intro hdvd
    have h4 : 4 ≤ 2 ^ m / 2 := by
      rw [show 2 ^ m = 2 * 2 ^ (m - 1) by rw [← pow_succ']; congr 1; omega,
        Nat.mul_div_cancel_left _ (by decide)]
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hle := Nat.le_of_dvd (by decide) hdvd
    omega
  have hcard_sr : ∀ i : ZMod (2 ^ m),
      Nat.card (Subgroup.zpowers (DihedralGroup.sr i)) = 2 := fun i ↦ by
    rw [Nat.card_zpowers]
    exact orderOf_eq_prime (by rw [sq, DihedralGroup.sr_mul_sr, sub_self, DihedralGroup.r_zero])
      (fun h1 ↦ by rw [DihedralGroup.one_def] at h1; nomatch h1)
  have hcard_K₃_gt : 2 < Nat.card K₃ := by
    have hinf_card : Nat.card (K₃ ⊓ TauCeti.dihedralRotations (2 ^ m) :
        Subgroup (DihedralGroup (2 ^ m))) = 2 :=
      DihedralGroup.natCard_dihedralSubgroup_inf_rotations (pow_pos (by decide) m)
        (dvd_pow_self 2 (by omega)) 0
    have hlt : K₃ ⊓ TauCeti.dihedralRotations (2 ^ m) < K₃ :=
      lt_of_le_of_ne inf_le_left fun heq ↦
        TauCeti.sr_notMem_dihedralRotations (0 : ZMod (2 ^ m))
          ((show DihedralGroup.sr 0 ∈ K₃ ⊓ TauCeti.dihedralRotations (2 ^ m) from
            heq.symm ▸ DihedralGroup.sr_mem_dihedralSubgroup (2 ^ m) 2 0).2)
    have hlt_c := card_lt_of_lt hlt
    omega
  intro hγ
  obtain ⟨_, _, _, _, _, hall⟩ := nonNormalConjClassCount_eq_two_iff_exists_orbits.mp hγ
  refine not_three_nonNormal_orbits hall hK₁_nn hK₂_nn hK₃_nn
    (dihedral_sr_one_not_mem_orbit_zero (by omega))
    (fun h ↦ by
      have := natCard_eq_of_mem_orbit h
      rw [show Nat.card K₁ = 2 from hcard_sr 0] at this; omega)
    (fun h ↦ by
      have := natCard_eq_of_mem_orbit h
      rw [show Nat.card K₂ = 2 from hcard_sr 1] at this; omega)

/-- For every $m \ge 3$, `QuaternionGroup (2 ^ m)` does not have $\gamma(Q_{2^m}) = 2$, because
its central quotient by the unique order-$2$ subgroup is `DihedralGroup (2 ^ m)`. -/
theorem nonNormalConjClassCount_quaternion_two_pow_ne_two {m : ℕ} (hm : 3 ≤ m) :
    nonNormalConjClassCount (QuaternionGroup (2 ^ m)) ≠ 2 := by
  have hm_ne : 2 ^ m ≠ 0 := pow_ne_zero m (by decide)
  have : NeZero (2 ^ m) := ⟨hm_ne⟩
  have hQ_pg : IsPGroup 2 (QuaternionGroup (2 ^ m)) :=
    IsPGroup.of_card (QuaternionGroup.nat_card_two_pow m)
  have hker : ∀ H : Subgroup (QuaternionGroup (2 ^ m)),
      ¬ H.Normal → (QuaternionGroup.toDihedralHom (2 ^ m)).ker ≤ H := by
    intro H hH
    rw [QuaternionGroup.ker_toDihedralHom, Subgroup.zpowers_le]
    have hne : H ≠ ⊥ := fun hbot ↦ hH (hbot ▸ Subgroup.normal_bot)
    have h2dvd : 2 ∣ Nat.card H :=
      (hQ_pg.to_subgroup H).card_eq_or_dvd.resolve_left
        ((Subgroup.one_lt_card_iff_ne_bot H).mpr hne).ne'
    let _ := Fintype.ofFinite H
    obtain ⟨⟨x, hx⟩, hx_ord⟩ :=
      exists_prime_orderOf_dvd_card (G := H) 2 (Nat.card_eq_fintype_card (α := H) ▸ h2dvd)
    have hx_ord' : orderOf x = 2 := by simpa [Subgroup.orderOf_coe] using hx_ord
    have hx_eq : x = QuaternionGroup.a ((2 ^ m : ℕ) : ZMod (2 * 2 ^ m)) :=
      (QuaternionGroup.orderOf_eq_two_iff hm_ne).mp hx_ord'
    exact hx_eq ▸ hx
  rw [nonNormalConjClassCount_eq_of_ker_le_nonNormal
    (QuaternionGroup.toDihedralHom (2 ^ m)) (QuaternionGroup.toDihedralHom_surjective (2 ^ m)) hker]
  exact nonNormalConjClassCount_dihedral_two_pow_ne_two hm

/-- For every $k \in \mathbb{N}$, `SemidihedralGroup k` does not have $\gamma(SD_k) = 2$:
`⟨(0, 1)⟩` (order $2$), `⟨(1, 1)⟩` (cyclic of order $4$), and the pullback of `⟨sr 0⟩` along
`SemidihedralGroup.toDihedralHom k` (elementary abelian of order $4$) represent three distinct
non-normal conjugacy classes. -/
theorem nonNormalConjClassCount_semidihedral_ne_two (k : ℕ) :
    nonNormalConjClassCount (SemidihedralGroup k) ≠ 2 := by
  have : NeZero (2 ^ (k + 3)) := ⟨pow_ne_zero _ (by decide)⟩
  have : NeZero (2 ^ (k + 2)) := ⟨pow_ne_zero _ (by decide)⟩
  have : Finite (SemidihedralGroup k) := SemidihedralGroup.instFinite k
  let g₀ : SemidihedralGroup k := ⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1⟩
  let g₁ : SemidihedralGroup k := ⟨Multiplicative.ofAdd 1, Multiplicative.ofAdd 1⟩
  have hg₀_ord : orderOf g₀ = 2 := SemidihedralGroup.orderOf_coset_of_even k (by simp)
  have hg₁_ord : orderOf g₁ = 4 := SemidihedralGroup.orderOf_coset_of_odd k (by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (one_lt_pow₀ (by decide) (by omega))]; decide)
  let inlSD : Multiplicative (ZMod (2 ^ (k + 3))) →* SemidihedralGroup k := SemidirectProduct.inl
  let a : SemidihedralGroup k := SplitMetacyclicGroup.a _ _ _ _
  have ha_eq : a = inlSD (Multiplicative.ofAdd (1 : ZMod (2 ^ (k + 3)))) :=
    SplitMetacyclicGroup.a_def _ _ _ _
  have h2ne : (2 : ZMod (2 ^ (k + 3))) ≠ (2 : ZMod (2 ^ (k + 3))) ^ (k + 2) := fun h ↦ by
    have hsub : ((2 ^ (k + 2) - 2 : ℕ) : ZMod (2 ^ (k + 3))) = 0 := by
      rw [Nat.cast_sub (Nat.le_self_pow (by omega) 2), Nat.cast_pow, Nat.cast_ofNat, ← h, sub_self]
    have hdvd := (ZMod.natCast_eq_zero_iff _ _).mp hsub
    have hlt : 2 ^ (k + 2) - 2 < 2 ^ (k + 3) := by
      have : 2 ^ (k + 2) < 2 ^ (k + 3) := Nat.pow_lt_pow_right (by decide) (by omega); omega
    have hpos : 0 < 2 ^ (k + 2) - 2 := by
      have h4 : 4 ≤ 2 ^ (k + 2) := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact (Nat.not_dvd_of_pos_of_lt hpos hlt) hdvd
  have hK₁_nn : ¬ (Subgroup.zpowers g₀).Normal := by
    intro hN
    have hconj := hN.conj_mem g₀ (Subgroup.mem_zpowers g₀) a
    have hcomm : ⁅a, g₀⁆ ∈ Subgroup.zpowers g₀ := by
      have h1 : ⁅a, g₀⁆ = (a * g₀ * a⁻¹) * g₀⁻¹ := by rw [commutatorElement_def]
      exact h1 ▸ mul_mem hconj (inv_mem (Subgroup.mem_zpowers g₀))
    have hval :
        ⁅a, g₀⁆ = inlSD (Multiplicative.ofAdd (2 - (2 : ZMod (2 ^ (k + 3))) ^ (k + 2))) := by
      have hga : g₀ * a * g₀⁻¹ =
          inlSD (Multiplicative.ofAdd ((2 : ZMod (2 ^ (k + 3))) ^ (k + 2) - 1)) := by
        have hg₀_eq : g₀ = SplitMetacyclicGroup.s _ _ _ _ := SemidirectProduct.ext rfl rfl
        rw [hg₀_eq, ha_eq]
        simpa only [inlSD, mul_one, SemidihedralGroup.val_scaleUnit] using
          SplitMetacyclicGroup.conj_s_inl (2 ^ (k + 3)) 2 (SemidihedralGroup.scaleUnit k)
            (SemidihedralGroup.scaleUnit_sq k) (1 : ZMod (2 ^ (k + 3)))
      have h1 : ⁅a, g₀⁆ = a * (g₀ * a * g₀⁻¹)⁻¹ := by rw [commutatorElement_def]; group
      rw [h1, hga, ha_eq, ← map_inv, ← map_mul, ← ofAdd_neg, ← ofAdd_add]
      congr 2; ring
    rw [hval] at hcomm
    have hne1 : inlSD (Multiplicative.ofAdd (2 - (2 : ZMod (2 ^ (k + 3))) ^ (k + 2))) ≠ 1 :=
      fun h1 ↦ by
        have hl := congrArg (fun z : SemidihedralGroup k ↦ Multiplicative.toAdd z.left) h1
        simp only [inlSD, SemidirectProduct.left_inl, SemidirectProduct.one_left, toAdd_ofAdd,
          toAdd_one] at hl
        exact h2ne (sub_eq_zero.mp hl)
    have heq := eq_of_mem_zpowers_ord_two hg₀_ord hcomm hne1
    have hr := congrArg SemidirectProduct.right heq
    simp only [g₀, inlSD, SemidirectProduct.right_inl] at hr
    exact absurd (Multiplicative.ofAdd.injective hr) (by decide)
  have hK₂_nn : ¬ (Subgroup.zpowers g₁).Normal := by
    intro hN
    have hconj := hN.conj_mem g₁ (Subgroup.mem_zpowers g₁) a
    have hcomm : ⁅a, g₁⁆ ∈ Subgroup.zpowers g₁ := by
      have h1 : ⁅a, g₁⁆ = (a * g₁ * a⁻¹) * g₁⁻¹ := by rw [commutatorElement_def]
      exact h1 ▸ mul_mem hconj (inv_mem (Subgroup.mem_zpowers g₁))
    have hga : g₁ * a * g₁⁻¹ =
        inlSD (Multiplicative.ofAdd ((2 : ZMod (2 ^ (k + 3))) ^ (k + 2) - 1)) := by
      have hg₁_eq : g₁ = a * SplitMetacyclicGroup.s _ _ _ _ :=
        SemidirectProduct.ext (by simp [g₁, ha_eq, inlSD]) (by simp [g₁, ha_eq, inlSD])
      have hs_conj : SplitMetacyclicGroup.s _ _ _ _ * a * (SplitMetacyclicGroup.s _ _ _ _)⁻¹ =
          inlSD (Multiplicative.ofAdd ((2 : ZMod (2 ^ (k + 3))) ^ (k + 2) - 1)) := by
        rw [ha_eq]
        simpa only [inlSD, mul_one, SemidihedralGroup.val_scaleUnit] using
          SplitMetacyclicGroup.conj_s_inl (2 ^ (k + 3)) 2 (SemidihedralGroup.scaleUnit k)
            (SemidihedralGroup.scaleUnit_sq k) (1 : ZMod (2 ^ (k + 3)))
      have hca : Commute a (inlSD (Multiplicative.ofAdd
          ((2 : ZMod (2 ^ (k + 3))) ^ (k + 2) - 1))) := by
        rw [ha_eq]; exact (Commute.all _ _).map inlSD
      calc g₁ * a * g₁⁻¹ = a * (SplitMetacyclicGroup.s _ _ _ _ * a *
            (SplitMetacyclicGroup.s _ _ _ _)⁻¹) * a⁻¹ := by rw [hg₁_eq]; group
        _ = _ := by rw [hs_conj, hca.eq, mul_assoc, mul_inv_cancel, mul_one]
    have hval :
        ⁅a, g₁⁆ = inlSD (Multiplicative.ofAdd (2 - (2 : ZMod (2 ^ (k + 3))) ^ (k + 2))) := by
      have h1 : ⁅a, g₁⁆ = a * (g₁ * a * g₁⁻¹)⁻¹ := by rw [commutatorElement_def]; group
      rw [h1, hga, ha_eq, ← map_inv, ← map_mul, ← ofAdd_neg, ← ofAdd_add]
      congr 2; ring
    rw [hval] at hcomm
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hcomm
    have hg₁4 : g₁ ^ 4 = 1 := hg₁_ord ▸ pow_orderOf_eq_one g₁
    have hmod : (Int.toNat (j % 4) : ℤ) = j % 4 :=
      Int.toNat_of_nonneg (Int.emod_nonneg j (by decide))
    have hj' : g₁ ^ (Int.toNat (j % 4)) =
        inlSD (Multiplicative.ofAdd (2 - (2 : ZMod (2 ^ (k + 3))) ^ (k + 2))) := by
      rw [← zpow_natCast, hmod]
      calc g₁ ^ (j % 4) = g₁ ^ (((4 : ℕ) : ℤ) * (j / 4) + j % 4) := by
            rw [zpow_add, zpow_mul, zpow_natCast, hg₁4, one_zpow, one_mul]
        _ = g₁ ^ j := by congr 1; exact Int.mul_ediv_add_emod j 4
        _ = _ := hj
    have hlt4 : Int.toNat (j % 4) < 4 := by omega
    interval_cases Int.toNat (j % 4)
    · rw [pow_zero] at hj'
      have hl := congrArg (fun z : SemidihedralGroup k ↦ Multiplicative.toAdd z.left) hj'
      simp only [inlSD, SemidirectProduct.one_left, SemidirectProduct.left_inl, toAdd_one,
        toAdd_ofAdd] at hl
      exact h2ne (sub_eq_zero.mp hl.symm)
    · rw [pow_one] at hj'
      have hr := congrArg SemidirectProduct.right hj'
      simp only [g₁, inlSD, SemidirectProduct.right_inl] at hr
      exact absurd (Multiplicative.ofAdd.injective hr) (by decide)
    · rw [SemidihedralGroup.coset_sq] at hj'
      have hl := congrArg (fun z : SemidihedralGroup k ↦ Multiplicative.toAdd z.left) hj'
      simp only [inlSD, SemidirectProduct.left_inl, toAdd_ofAdd, mul_one] at hl
      have hmul2 := congrArg (fun z : ZMod (2 ^ (k + 3)) ↦ (2 : ZMod (2 ^ (k + 3))) * z) hl
      have h0 : (2 : ZMod (2 ^ (k + 3))) * (2 : ZMod (2 ^ (k + 3))) ^ (k + 2) = 0 := by
        rw [← pow_succ']; exact_mod_cast ZMod.natCast_self (2 ^ (k + 3))
      rw [h0, mul_sub, h0, sub_zero] at hmul2
      have h4_0 : ((4 : ℕ) : ZMod (2 ^ (k + 3))) = 0 := by
        simpa [show (2 : ZMod (2 ^ (k + 3))) * 2 = ((4 : ℕ) : ZMod (2 ^ (k + 3))) by norm_num]
          using hmul2.symm
      have hdvd := (ZMod.natCast_eq_zero_iff 4 (2 ^ (k + 3))).mp h4_0
      have h8 : 8 ≤ 2 ^ (k + 3) := by
        calc 8 = 2 ^ 3 := by decide
          _ ≤ 2 ^ (k + 3) := Nat.pow_le_pow_right (by decide) (by omega)
      have hle := Nat.le_of_dvd (by decide) hdvd; omega
    · have hg₁3 : g₁ ^ 3 = g₁ ^ 2 * g₁ := pow_succ g₁ 2
      rw [hg₁3, SemidihedralGroup.coset_sq] at hj'
      have hr := congrArg SemidirectProduct.right hj'
      simp only [g₁, inlSD, SemidirectProduct.mul_right, SemidirectProduct.right_inl, one_mul] at hr
      exact absurd (Multiplicative.ofAdd.injective hr) (by decide)
  let K₃ : Subgroup (SemidihedralGroup k) :=
    (Subgroup.zpowers (DihedralGroup.sr (0 : ZMod (2 ^ (k + 2))))).comap
      (SemidihedralGroup.toDihedralHom k)
  have hK₃_nn : ¬ K₃.Normal := fun hN ↦ by
    have hmap := hN.map (SemidihedralGroup.toDihedralHom k)
      (SemidihedralGroup.toDihedralHom_surjective k)
    rw [Subgroup.map_comap_eq_self_of_surjective
      (SemidihedralGroup.toDihedralHom_surjective k)] at hmap
    exact dihedral_sr_not_normal (by omega : 2 ≤ k + 2) 0 hmap
  have hg₀_mem_K₃ : g₀ ∈ K₃ := by
    change SemidihedralGroup.toDihedralHom k g₀ ∈ Subgroup.zpowers (DihedralGroup.sr 0)
    rw [SemidihedralGroup.toDihedralHom_mk_ofAdd_one, map_zero, neg_zero]
    exact Subgroup.mem_zpowers _
  have hK₃_gt2 : 2 < Nat.card K₃ := by
    have hker_le : (SemidihedralGroup.toDihedralHom k).ker ≤ K₃ := Subgroup.ker_le_comap _ _
    have hker_lt : (SemidihedralGroup.toDihedralHom k).ker < K₃ :=
      lt_of_le_of_ne hker_le fun heq ↦ by
        have h1 : SemidihedralGroup.toDihedralHom k g₀ = 1 := by
          rw [← MonoidHom.mem_ker, heq]; exact hg₀_mem_K₃
        rw [SemidihedralGroup.toDihedralHom_mk_ofAdd_one, DihedralGroup.one_def] at h1
        nomatch h1
    have hker_card : Nat.card (SemidihedralGroup.toDihedralHom k).ker = 2 := by
      rw [SemidihedralGroup.ker_toDihedralHom, SemidihedralGroup.natCard_center]
    have hlt_c := card_lt_of_lt hker_lt
    omega
  have hK₃_exp2 : ∀ h ∈ K₃, h ^ 2 = 1 := by
    intro h hh
    have hmem : SemidihedralGroup.toDihedralHom k h ∈
        Subgroup.zpowers (DihedralGroup.sr (0 : ZMod (2 ^ (k + 2)))) := hh
    rw [TauCeti.mem_zpowers_dihedralSr_iff] at hmem
    have hcenter_sq : ∀ c ∈ Subgroup.center (SemidihedralGroup k), c ^ 2 = 1 := by
      intro c hc
      rw [SemidihedralGroup.center_eq_zpowers] at hc
      obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hc
      have hgen_sq :
          (inlSD (Multiplicative.ofAdd ((2 : ZMod (2 ^ (k + 3))) ^ (k + 2)))) ^ 2 = 1 := by
        rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, Nat.cast_ofNat, ← pow_succ',
          show ((2 : ZMod (2 ^ (k + 3))) ^ (k + 3)) = 0 by
            exact_mod_cast ZMod.natCast_self (2 ^ (k + 3)), ofAdd_zero, map_one]
      rw [← zpow_natCast, ← zpow_mul, mul_comm j, zpow_mul, zpow_natCast]
      exact (show (inlSD (Multiplicative.ofAdd ((2 : ZMod (2 ^ (k + 3))) ^ (k + 2))) ^ 2) ^ j = 1
        by rw [hgen_sq, one_zpow])
    rcases hmem with h1 | hsr
    · exact hcenter_sq h (SemidihedralGroup.ker_toDihedralHom k ▸ h1)
    · have hmul_ker : h * g₀⁻¹ ∈ (SemidihedralGroup.toDihedralHom k).ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hsr,
          SemidihedralGroup.toDihedralHom_mk_ofAdd_one, map_zero, neg_zero, mul_inv_cancel]
      have hc_center : h * g₀⁻¹ ∈ Subgroup.center (SemidihedralGroup k) :=
        SemidihedralGroup.ker_toDihedralHom k ▸ hmul_ker
      have heq : h = (h * g₀⁻¹) * g₀ := by group
      have hcomm : Commute (h * g₀⁻¹) g₀ := (Subgroup.mem_center_iff.mp hc_center g₀).symm
      have hg₀_sq : g₀ ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [hg₀_ord])
      rw [heq, hcomm.mul_pow, hcenter_sq _ hc_center, hg₀_sq, mul_one]
  intro hγ
  obtain ⟨_, _, _, _, _, hall⟩ := nonNormalConjClassCount_eq_two_iff_exists_orbits.mp hγ
  refine not_three_nonNormal_orbits hall hK₁_nn hK₂_nn hK₃_nn
    (fun h ↦ by
      have := natCard_eq_of_mem_orbit h
      rw [Nat.card_zpowers, Nat.card_zpowers, hg₀_ord, hg₁_ord] at this; omega)
    (fun h ↦ by
      have := natCard_eq_of_mem_orbit h
      rw [Nat.card_zpowers, hg₀_ord] at this; omega)
    (fun ⟨g, hg⟩ ↦ by
      have hmem : ConjAct.ofConjAct g * g₁ * (ConjAct.ofConjAct g)⁻¹ ∈ K₃ := by
        change g • Subgroup.zpowers g₁ = K₃ at hg
        rw [← hg, conjAct_smul_eq]
        exact ⟨g₁, Subgroup.mem_zpowers g₁, rfl⟩
      have hsq1 : (ConjAct.ofConjAct g * g₁ * (ConjAct.ofConjAct g)⁻¹) ^ 2 = 1 :=
        hK₃_exp2 _ hmem
      have hg₁_sq : g₁ ^ 2 = 1 := by
        have h1 : ConjAct.ofConjAct g * g₁ ^ 2 * (ConjAct.ofConjAct g)⁻¹ = 1 := by
          simpa only [conj_pow] using hsq1
        have h2 := congrArg (fun x ↦ (ConjAct.ofConjAct g)⁻¹ * x * ConjAct.ofConjAct g) h1
        simpa [mul_assoc] using h2
      have hdvd := orderOf_dvd_of_pow_eq_one hg₁_sq
      rw [hg₁_ord] at hdvd; omega)

end SuzukiExclusions

section CyclicMaximalClassification

variable {G : Type*} [Group G]

/-- Every finite $p$-group $G$ with $\gamma(G) = 2$ and a cyclic subgroup of index $p$ has $p = 2$
and is isomorphic to `DihedralGroup 4` ($D_8$) or `QuaternionGroup 4` ($Q_{16}$). -/
theorem mousavi_of_cyclic_maximal [Finite G] {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G)
    (hγ : nonNormalConjClassCount G = 2) {A : Subgroup G} (hA_cyc : IsCyclic A)
    (hA_idx : A.index = p) :
    p = 2 ∧ (Nonempty (G ≃* DihedralGroup 4) ∨ Nonempty (G ≃* QuaternionGroup 4)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hnc_comm : ¬ IsMulCommutative G := fun hcomm ↦ by
    have hD : IsDedekind G := isDedekind_of_isMulCommutative hcomm
    have h0 := nonNormalConjClassCount_eq_zero_iff.mpr hD
    omega
  have hnc_cyc : ¬ IsCyclic G := fun hcyc ↦ hnc_comm inferInstance
  obtain ⟨n, hn_card⟩ := hG.exists_card_eq
  have hn_ge3 : 3 ≤ n := by
    by_contra hlt
    have hn_le2 : n ≤ 2 := by omega
    have hcomm : IsMulCommutative G := by
      rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
      · have hsub : Subsingleton G :=
          (Nat.card_eq_one_iff_unique.mp (by simpa using hn_card)).1
        exact ⟨⟨fun a b ↦ Subsingleton.elim _ _⟩⟩
      · have : IsCyclic G := isCyclic_of_prime_card (by simpa using hn_card)
        infer_instance
      · exact IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := p) (by simpa using hn_card)
    exact hnc_comm hcomm
  by_cases hp2 : p = 2
  · subst hp2
    refine ⟨rfl, ?_⟩
    have hsuz := IsPGroup.nonempty_mulEquiv_of_card_two_pow_of_index_eq_two
      hn_card hnc_cyc (A := A) hA_idx
    rcases hsuz with ⟨⟨e⟩⟩ | ⟨hn4, ⟨e⟩⟩ | ⟨_, ⟨e⟩⟩ | ⟨_, ⟨e⟩⟩ | ⟨hn4, ⟨e⟩⟩
    · exfalso
      have hcomm : IsMulCommutative G := by
        refine ⟨⟨fun a b ↦ e.injective ?_⟩⟩
        rw [map_mul, map_mul, mul_comm]
      exact hnc_comm hcomm
    · exfalso
      have h1 : nonNormalConjClassCount G =
          nonNormalConjClassCount (ModularMaximalCyclicGroup 2 (n - 3)) :=
        nonNormalConjClassCount_congr e
      have h2 := ModularMaximalCyclicGroup.nonNormalConjClassCount_eq_one Nat.prime_two
        (Or.inr (by omega : 0 < n - 3))
      omega
    · by_cases hn3 : n = 3
      · left; exact ⟨e.trans (MulEquiv.cast (by rw [hn3]; rfl))⟩
      · exfalso
        have h1 := nonNormalConjClassCount_congr e
        rw [hγ] at h1
        exact nonNormalConjClassCount_dihedral_two_pow_ne_two (m := n - 1) (by omega) h1.symm
    · by_cases hn3 : n = 3
      · exfalso
        have h1 := nonNormalConjClassCount_congr e
        rw [hγ, hn3, show 3 - 2 = 1 by rfl, pow_one,
          nonNormalConjClassCount_quaternionGroup_two] at h1
        omega
      · by_cases hn4 : n = 4
        · right; exact ⟨e.trans (MulEquiv.cast (by rw [hn4]; rfl))⟩
        · exfalso
          have h1 := nonNormalConjClassCount_congr e
          rw [hγ] at h1
          exact nonNormalConjClassCount_quaternion_two_pow_ne_two (m := n - 2) (by omega) h1.symm
    · exfalso
      have h1 := nonNormalConjClassCount_congr e
      rw [hγ] at h1
      exact nonNormalConjClassCount_semidihedral_ne_two (n - 4) h1.symm
  · exfalso
    have hA_norm : A.Normal := by
      have hmin : (Nat.card G).minFac = p := by
        rw [hn_card]
        have hne1 : p ^ n ≠ 1 := (one_lt_pow₀ hp.one_lt (by omega)).ne'
        have hm_prime : (p ^ n).minFac.Prime := Nat.minFac_prime hne1
        have hm_dvd : (p ^ n).minFac ∣ p ^ n := Nat.minFac_dvd _
        exact (Nat.prime_dvd_prime_iff_eq hm_prime hp).mp (hm_prime.dvd_of_dvd_pow hm_dvd)
      exact A.normal_of_index_eq_minFac_card (hA_idx.trans hmin.symm)
    have hA_card : Nat.card A = p ^ (n - 1) := by
      have hmul := A.card_mul_index
      rw [hA_idx, hn_card, show p ^ n = p ^ (n - 1) * p by rw [← pow_succ]; congr 1; omega] at hmul
      exact Nat.eq_of_mul_eq_mul_right hp.pos hmul
    obtain ⟨a₀, ha₀⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hA_cyc
    let a : G := a₀.val
    have hA_eq : A = Subgroup.zpowers a := by
      ext g
      refine ⟨fun hg ↦ ?_, fun hg ↦ Subgroup.zpowers_le.mpr a₀.property hg⟩
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (ha₀.symm ▸ Subgroup.mem_top (⟨g, hg⟩ : A))
      exact Subgroup.mem_zpowers_iff.mpr ⟨k, congrArg Subtype.val hk⟩
    have ha_ord : orderOf a = p ^ (n - 1) := by rw [← Nat.card_zpowers, ← hA_eq, hA_card]
    obtain ⟨b, hb_notA⟩ : ∃ b : G, b ∉ A := by
      by_contra hall; push Not at hall
      have htop : A = ⊤ := eq_top_iff.mpr fun x _ ↦ hall x
      rw [htop, Subgroup.index_top] at hA_idx
      exact hp.ne_one hA_idx.symm
    have hbp_mem : b ^ p ∈ A := by
      let _ := Fintype.ofFinite (G ⧸ A)
      have hq_card : Fintype.card (G ⧸ A) = p := by
        rw [← Nat.card_eq_fintype_card]; exact hA_idx
      have h1 : (QuotientGroup.mk b : G ⧸ A) ^ p = 1 := by
        rw [← hq_card]; exact pow_card_eq_one
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h1
      exact h1
    obtain ⟨lam, hlam⟩ := Subgroup.mem_zpowers_iff.mp
      (hA_eq ▸ hA_norm.conj_mem a (hA_eq ▸ Subgroup.mem_zpowers a) b)
    have hlam_eq : b * a * b⁻¹ = a ^ lam := hlam.symm
    have hconj_pow : ∀ k : ℕ, b ^ k * a * (b ^ k)⁻¹ = a ^ (lam ^ k) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        calc b ^ (k + 1) * a * (b ^ (k + 1))⁻¹
            = b * (b ^ k * a * (b ^ k)⁻¹) * b⁻¹ := by rw [pow_succ']; group
          _ = (b * a * b⁻¹) ^ (lam ^ k) := by
                rw [ih, ← MulAut.conj_apply b, map_zpow, MulAut.conj_apply]
          _ = a ^ (lam ^ (k + 1)) := by rw [hlam_eq, ← zpow_mul, pow_succ']
    have hbp_comm : b ^ p * a * (b ^ p)⁻¹ = a := by
      obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp (hA_eq ▸ hbp_mem)
      rw [← hj]; group
    have hlam_p : (lam : ZMod (p ^ (n - 1))) ^ p = 1 := by
      have h1 : a ^ (lam ^ p - 1) = 1 := by
        rw [zpow_sub, zpow_one, ← hconj_pow p, hbp_comm, mul_inv_cancel]
      have hdvd : ((p ^ (n - 1) : ℕ) : ℤ) ∣ lam ^ p - 1 := by
        simpa [ha_ord] using orderOf_dvd_iff_zpow_eq_one.mpr h1
      have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ (n - 1))).mpr hdvd
      push_cast at h2; exact sub_eq_zero.mp h2
    obtain ⟨c, hc⟩ := zmod_pow_prime_eq_one_odd hp hp2 (by omega : 2 ≤ n - 1) hlam_p
    let z : G := a ^ (p ^ (n - 2))
    have hz_ord : orderOf z = p := by
      rw [orderOf_pow' a (pow_ne_zero _ hp.ne_zero), ha_ord,
        Nat.gcd_eq_right (Nat.pow_dvd_pow p (by omega)),
        Nat.pow_div (by omega) hp.pos, show n - 1 - (n - 2) = 1 by omega, pow_one]
    have hba_mem : ⁅b, a⁆ ∈ Subgroup.zpowers z := by
      have hdvd : ((p ^ (n - 1) : ℕ) : ℤ) ∣
          (lam - 1) - ((c : ℤ) * (p ^ (n - 2) : ℕ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [hc, show n - 1 - 1 = n - 2 by omega]
        ring
      obtain ⟨t, ht⟩ := hdvd
      have hlam_sub : lam - 1 = (c : ℤ) * (p ^ (n - 2) : ℕ) + ((p ^ (n - 1) : ℕ) : ℤ) * t := by
        linarith
      have h1 : ⁅b, a⁆ = a ^ (lam - 1) := by
        rw [commutatorElement_def, mul_assoc b a, ← mul_assoc b, hlam_eq, zpow_sub, zpow_one]
      have hpow_t : a ^ (((p ^ (n - 1) : ℕ) : ℤ) * t) = 1 := by
        rw [zpow_mul, zpow_natCast, ← ha_ord, pow_orderOf_eq_one, one_zpow]
      rw [h1, hlam_sub, zpow_add, hpow_t, mul_one, mul_comm (c : ℤ), zpow_mul, zpow_natCast,
        zpow_natCast]
      exact pow_mem (Subgroup.mem_zpowers z) c
    have htop : A ⊔ Subgroup.zpowers b = ⊤ := by
      have hlt : A < A ⊔ Subgroup.zpowers b :=
        lt_of_le_of_ne le_sup_left fun heq ↦
          hb_notA (heq.symm ▸ le_sup_right (α := Subgroup G) (Subgroup.mem_zpowers b))
      obtain ⟨k, hkn, hk⟩ := (Nat.dvd_prime_pow hp).mp
        (hn_card ▸ Subgroup.card_subgroup_dvd_card (A ⊔ Subgroup.zpowers b))
      have hlt_k : n - 1 < k :=
        (Nat.pow_lt_pow_iff_right hp.one_lt).mp (hk ▸ hA_card ▸ card_lt_of_lt hlt)
      exact Subgroup.eq_top_of_card_eq _ (by rw [hk, show k = n by omega, hn_card])
    have hz_norm : (Subgroup.zpowers z).Normal := by
      have hle_norm :
          A ⊔ Subgroup.zpowers b ≤ Subgroup.normalizer (Subgroup.zpowers z : Set G) := by
        refine sup_le ?_ (Subgroup.zpowers_le.mpr ?_)
        · rw [hA_eq, Subgroup.zpowers_le, Subgroup.mem_normalizer_iff]
          intro g
          have hcomm : Commute a z := (Commute.refl a).pow_right _
          simp only [Subgroup.mem_zpowers_iff]
          constructor
          · rintro ⟨j, rfl⟩
            exact ⟨j, by rw [(hcomm.zpow_right j).eq, mul_inv_cancel_right]⟩
          · rintro ⟨j, hj⟩
            refine ⟨j, ?_⟩
            have h1 : a * g * a⁻¹ = a * z ^ j * a⁻¹ := by
              rw [(hcomm.zpow_right j).eq, mul_inv_cancel_right]; exact hj.symm
            exact (mul_left_cancel (mul_right_cancel h1)).symm
        · rw [Subgroup.mem_normalizer_iff]
          intro g
          have hbz : b * z * b⁻¹ = z := by
            have h1 : b * z * b⁻¹ = (b * a * b⁻¹) ^ (p ^ (n - 2)) := by
              dsimp only [z]; simpa only [MulAut.conj_apply] using map_pow (MulAut.conj b) a _
            rw [h1, hlam_eq, ← zpow_natCast, ← zpow_mul]
            have hmod : (lam : ZMod (p ^ (n - 1))) * (p : ZMod (p ^ (n - 1))) ^ (n - 2) =
                (p : ZMod (p ^ (n - 1))) ^ (n - 2) := by
              rw [hc, show n - 1 - 1 = n - 2 by omega, add_mul, one_mul, mul_assoc, ← pow_add]
              have h0 : (p : ZMod (p ^ (n - 1))) ^ (n - 2 + (n - 2)) = 0 := by
                exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr
                  (Nat.pow_dvd_pow p (by omega : n - 1 ≤ n - 2 + (n - 2)))
              rw [h0, mul_zero, add_zero]
            obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd
              (lam * (p ^ (n - 2) : ℕ) - (p ^ (n - 2) : ℕ)) (p ^ (n - 1))).mp
              (by push_cast; rw [hmod, sub_self])
            have hpow_t : a ^ (((p ^ (n - 1) : ℕ) : ℤ) * t) = 1 := by
              rw [zpow_mul, zpow_natCast, ← ha_ord, pow_orderOf_eq_one, one_zpow]
            rw [show lam * (p ^ (n - 2) : ℕ) = (p ^ (n - 2) : ℕ) + ((p ^ (n - 1) : ℕ) : ℤ) * t by
              linarith, zpow_add, hpow_t, mul_one, zpow_natCast]
          have hcomm_bz : Commute b z := mul_inv_eq_iff_eq_mul.mp hbz
          simp only [Subgroup.mem_zpowers_iff]
          constructor
          · rintro ⟨j, rfl⟩
            exact ⟨j, by rw [(hcomm_bz.zpow_right j).eq, mul_inv_cancel_right]⟩
          · rintro ⟨j, hj⟩
            refine ⟨j, ?_⟩
            have h1 : b * g * b⁻¹ = b * z ^ j * b⁻¹ := by
              rw [← hj, (hcomm_bz.zpow_right j).eq, mul_inv_cancel_right]
            have h2 := congrArg (fun x ↦ b⁻¹ * x * b) h1
            simpa [mul_assoc] using h2.symm
      rw [htop, top_le_iff] at hle_norm
      exact Subgroup.normalizer_eq_top_iff.mp hle_norm
    have hcomm_le : commutator G ≤ Subgroup.zpowers z := by
      rw [← quotient_isMulCommutative_iff_commutator_le]
      have hgen : Subgroup.zpowers (QuotientGroup.mk a : G ⧸ Subgroup.zpowers z) ⊔
          Subgroup.zpowers (QuotientGroup.mk b : G ⧸ Subgroup.zpowers z) = ⊤ := by
        rw [eq_top_iff]; rintro ⟨g⟩ _
        have hg_mem : g ∈ (A : Set G) * (Subgroup.zpowers b : Set G) := by
          rw [← Subgroup.normal_mul, htop]; trivial
        rcases Set.mem_mul.mp hg_mem with ⟨u, hu, v, hv, rfl⟩
        obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hA_eq ▸ hu)
        obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hv
        change QuotientGroup.mk (a ^ i * b ^ j) ∈ _
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_zpow, QuotientGroup.mk_zpow]
        exact mul_mem (le_sup_left (α := Subgroup _) (Subgroup.zpow_mem_zpowers _ i))
          (le_sup_right (α := Subgroup _) (Subgroup.zpow_mem_zpowers _ j))
      have hcomm_ab : Commute (QuotientGroup.mk b : G ⧸ Subgroup.zpowers z)
          (QuotientGroup.mk a : G ⧸ Subgroup.zpowers z) := by
        rw [← commutatorElement_eq_one_iff_commute]
        change (QuotientGroup.mk ⁅b, a⁆ : G ⧸ Subgroup.zpowers z) = 1
        rw [QuotientGroup.eq_one_iff]; exact hba_mem
      have hsub_comm := isMulCommutative_sup_zpowers hcomm_ab.symm
      refine ⟨⟨fun x y ↦ ?_⟩⟩
      exact congrArg Subtype.val (hsub_comm.is_comm.comm
        ⟨x, by rw [hgen]; trivial⟩ ⟨y, by rw [hgen]; trivial⟩)
    have hcomm_card : Nat.card (commutator G) = p := by
      have hdvd : Nat.card (commutator G) ∣ p := by
        simpa [Nat.card_zpowers, hz_ord] using Subgroup.card_dvd_of_le hcomm_le
      rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp_eq
      · exfalso
        have hbot : commutator G = ⊥ := (Subgroup.eq_bot_iff_card _).mpr h1
        exact hnc_comm (commutator_eq_bot_iff_isMulCommutative.mp hbot)
      · exact hp_eq
    exact not_gamma_two_of_commutator_card_prime_odd hp hp2 hG hcomm_card hγ

end CyclicMaximalClassification

section DedekindPGroupCommutator

variable {G : Type*} [Group G]

/-- Auxiliary: if `Z` has prime order `p` in a finite Dedekind $p$-group `G`, then
`Z ≤ center G`. -/
private lemma dedekind_le_center_of_card_prime [Finite G] {p : ℕ} (hp : p.Prime)
    (hG : IsPGroup p G) [IsDedekind G] {Z : Subgroup G} (hZ : Nat.card Z = p) :
    Z ≤ Subgroup.center G :=
  have : Z.Normal := IsDedekind.normal Z
  le_center_of_normal_card_prime hp hG hZ

/-- If `x` has order $4$ and `c` has order $2$ with `c ∈ ⟨x⟩`, then `x ^ 2 = c`. -/
lemma sq_eq_of_mem_zpowers_ord_four [Finite G] {x c : G}
    (hx_ord : orderOf x = 4) (hc_ord : orderOf c = 2) (hc_mem : c ∈ Subgroup.zpowers x) :
    x ^ 2 = c := by
  have hx2_ord : orderOf (x ^ 2) = 2 := by rw [orderOf_pow' x (by decide), hx_ord]; decide
  have hle1 : Subgroup.zpowers (x ^ 2) ≤ Subgroup.zpowers x :=
    Subgroup.zpowers_le.mpr (pow_mem (Subgroup.mem_zpowers x) 2)
  have hle2 : Subgroup.zpowers c ≤ Subgroup.zpowers x := Subgroup.zpowers_le.mpr hc_mem
  have heq_sub : (Subgroup.zpowers (x ^ 2)).subgroupOf (Subgroup.zpowers x) =
      (Subgroup.zpowers c).subgroupOf (Subgroup.zpowers x) := by
    rw [IsCyclic.subgroup_eq_iff_card_eq,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle1).toEquiv,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle2).toEquiv,
      Nat.card_zpowers, Nat.card_zpowers, hx2_ord, hc_ord]
  have hmap := congrArg (Subgroup.map (Subgroup.zpowers x).subtype) heq_sub
  rw [Subgroup.map_subgroupOf_eq_of_le hle1, Subgroup.map_subgroupOf_eq_of_le hle2] at hmap
  exact eq_of_mem_zpowers_ord_two hc_ord (hmap ▸ Subgroup.mem_zpowers _)
    (fun h1 ↦ by rw [h1, orderOf_one] at hx2_ord; omega)

/-- If `x ^ 2` has order $2$, then `orderOf x = 4`. -/
lemma orderOf_eq_four_of_sq_orderOf_two {x : G} (h : orderOf (x ^ 2) = 2) :
    orderOf x = 4 := by
  have hx4 : x ^ 2 ^ 2 = 1 := by
    rw [show (2 ^ 2 : ℕ) = 2 * 2 by decide, pow_mul]
    exact orderOf_dvd_iff_pow_eq_one.mp (by rw [h])
  obtain ⟨k, hk2, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hx4)
  have hkeq : k = 2 := by
    by_contra hne
    have h2 : x ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp
      (hk ▸ show 2 ^ k ∣ 2 ^ 1 from Nat.pow_dvd_pow 2 (by omega))
    rw [h2, orderOf_one] at h; omega
  rw [hk, hkeq]; decide

/-- Auxiliary: in a finite Dedekind $2$-group with derived subgroup of cardinality $2$, every
square lies in the derived subgroup, and lifting $a, b$ from a non-abelian central quotient yields
order-$4$ elements with $a^2 = b^2 = [b, a]$. -/
private lemma dedekind_two_group_of_commutator_card_two [Finite G] (hG : IsPGroup 2 G)
    [IsDedekind G] (hc : Nat.card (commutator G) = 2)
    {Z : Subgroup G} [Z.Normal] (hZ : Nat.card Z = 2) (hZ_not_comm : ¬ Z ≤ commutator G)
    (hih_sq : ∀ q : G ⧸ Z, q ^ 2 ∈ commutator (G ⧸ Z))
    (hih_ab : ∃ a₁ b₁ : G ⧸ Z, orderOf a₁ = 4 ∧ orderOf b₁ = 4 ∧ a₁ ^ 2 = b₁ ^ 2 ∧
      commutator (G ⧸ Z) = Subgroup.zpowers ⁅b₁, a₁⁆ ∧ a₁ ^ 2 = ⁅b₁, a₁⁆) :
    (∀ g : G, g ^ 2 ∈ commutator G) ∧
      ∃ a b : G, orderOf a = 4 ∧ orderOf b = 4 ∧ a ^ 2 = b ^ 2 ∧
        commutator G = Subgroup.zpowers ⁅b, a⁆ ∧ a ^ 2 = ⁅b, a⁆ := by
  have hZ_center : Z ≤ Subgroup.center G := dedekind_le_center_of_card_prime Nat.prime_two hG hZ
  have hcz : commutator G ≤ Subgroup.center G :=
    commutator_le_center_of_card_prime Nat.prime_two hG hc
  have : IsCyclic (commutator G) := isCyclic_of_prime_card hc
  obtain ⟨⟨c, hc_mem⟩, hc_gen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp
    (inferInstance : IsCyclic (commutator G))
  have hcomm_eq : commutator G = Subgroup.zpowers c := by
    ext g
    refine ⟨fun hg ↦ ?_, fun hg ↦ Subgroup.zpowers_le.mpr hc_mem hg⟩
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp
      (hc_gen.symm ▸ Subgroup.mem_top (⟨g, hg⟩ : commutator G))
    exact Subgroup.mem_zpowers_iff.mpr ⟨j, congrArg Subtype.val hj⟩
  have hc_ord : orderOf c = 2 := by rw [← Nat.card_zpowers, ← hcomm_eq, hc]
  have hc_sq : c ^ 2 = 1 := hc_ord ▸ pow_orderOf_eq_one c
  have hc_center : c ∈ Subgroup.center G := hcz hc_mem
  have : IsCyclic Z := isCyclic_of_prime_card hZ
  obtain ⟨⟨z, hz_mem⟩, hz_gen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic Z)
  have hZ_eq : Z = Subgroup.zpowers z := by
    ext g
    refine ⟨fun hg ↦ ?_, fun hg ↦ Subgroup.zpowers_le.mpr hz_mem hg⟩
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp (hz_gen.symm ▸ Subgroup.mem_top (⟨g, hg⟩ : Z))
    exact Subgroup.mem_zpowers_iff.mpr ⟨j, congrArg Subtype.val hj⟩
  have hz_ord : orderOf z = 2 := by rw [← Nat.card_zpowers, ← hZ_eq, hZ]
  have hz_sq : z ^ 2 = 1 := hz_ord ▸ pow_orderOf_eq_one z
  have hz_ne1 : z ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hz_ord; omega
  have hz_not_comm : z ∉ commutator G := fun h ↦ hZ_not_comm (hZ_eq ▸ Subgroup.zpowers_le.mpr h)
  have hzc_ne : z ≠ c := fun h ↦ hz_not_comm (h ▸ hc_mem)
  obtain ⟨a₁, b₁, ha₁_ord, hb₁_ord, hab₁_sq, _, ha₁_eq⟩ := hih_ab
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a₁
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b₁
  have hba_eq_c : ⁅b, a⁆ = c := by
    have hmem : ⁅b, a⁆ ∈ Subgroup.zpowers c := hcomm_eq ▸ Subgroup.commutator_mem_commutator
      (Subgroup.mem_top b) (Subgroup.mem_top a)
    have hne : ⁅b, a⁆ ≠ 1 := fun h1 ↦ by
      have hq1 : (⁅(QuotientGroup.mk b : G ⧸ Z), QuotientGroup.mk a⁆ : G ⧸ Z) = 1 := by
        change (QuotientGroup.mk ⁅b, a⁆ : G ⧸ Z) = 1; rw [h1]; rfl
      have hord : orderOf ((QuotientGroup.mk a : G ⧸ Z) ^ 2) = 2 := by
        rw [orderOf_pow' _ (by decide), ha₁_ord]; decide
      rw [ha₁_eq, hq1, orderOf_one] at hord; omega
    exact eq_of_mem_zpowers_ord_two hc_ord hmem hne
  have hlift_sq : ∀ x : G, orderOf (QuotientGroup.mk x : G ⧸ Z) = 4 →
      (QuotientGroup.mk x : G ⧸ Z) ^ 2 = QuotientGroup.mk c →
      c ∈ Subgroup.zpowers x → orderOf x = 4 ∧ x ^ 2 = c := by
    intro x hx₁_ord hx₁_sq hc_in
    have hdiff : (x ^ 2)⁻¹ * c ∈ Z := QuotientGroup.eq.mp hx₁_sq
    have hx4 : x ^ 4 = 1 := by
      obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp (hZ_eq ▸ hdiff)
      have hx2_eq : x ^ 2 = c * (z ^ j)⁻¹ := by
        have h1 : (x ^ 2)⁻¹ * c = z ^ j := hj.symm
        calc x ^ 2 = x ^ 2 * ((x ^ 2)⁻¹ * c) * (z ^ j)⁻¹ := by rw [h1]; group
          _ = c * (z ^ j)⁻¹ := by group
      have hcc : Commute c (z ^ j)⁻¹ := (Subgroup.mem_center_iff.mp hc_center _).symm
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hx2_eq, hcc.mul_pow, hc_sq, one_mul, inv_pow,
        ← zpow_natCast, ← zpow_mul, mul_comm j, zpow_mul, zpow_natCast, hz_sq, one_zpow, inv_one]
    have hx_ord : orderOf x = 4 := Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hx4)
      (hx₁_ord ▸ orderOf_map_dvd (QuotientGroup.mk' Z) x)
    exact ⟨hx_ord, sq_eq_of_mem_zpowers_ord_four hx_ord hc_ord hc_in⟩
  have ha_pair := hlift_sq a ha₁_ord (by rw [ha₁_eq, ← hba_eq_c]; rfl) (by
    have hN : (Subgroup.zpowers a).Normal := IsDedekind.normal _
    have h2 : c = (b * a * b⁻¹) * a⁻¹ := by rw [← hba_eq_c, commutatorElement_def]
    exact h2 ▸ mul_mem (hN.conj_mem a (Subgroup.mem_zpowers a) b)
      (inv_mem (Subgroup.mem_zpowers a)))
  have hb_pair := hlift_sq b hb₁_ord (by rw [← hab₁_sq, ha₁_eq, ← hba_eq_c]; rfl) (by
    have hN : (Subgroup.zpowers b).Normal := IsDedekind.normal _
    have h2 : c⁻¹ = (a * b * a⁻¹) * b⁻¹ := by
      rw [← hba_eq_c, commutatorElement_inv, commutatorElement_def]
    have hcinv : c⁻¹ = c := inv_eq_of_mul_eq_one_right (by simpa [sq] using hc_sq)
    exact hcinv ▸ h2 ▸ mul_mem (hN.conj_mem b (Subgroup.mem_zpowers b) a)
      (inv_mem (Subgroup.mem_zpowers b)))
  have hcz_sq : (c * z) ^ 2 = 1 := by
    have hccz : Commute c z := (Subgroup.mem_center_iff.mp hc_center z).symm
    rw [hccz.mul_pow, hc_sq, hz_sq, mul_one]
  have hcz_ne1 : c * z ≠ 1 := fun h0 ↦ hzc_ne <| by
    have hcinv : c⁻¹ = c := inv_eq_of_mul_eq_one_right (by simpa [sq] using hc_sq)
    exact (eq_inv_of_mul_eq_one_right h0).trans hcinv
  have hcz_ne_c : c * z ≠ c := fun h0 ↦ hz_ne1 (mul_left_cancel (h0.trans (mul_one c).symm))
  have hkill_sq : ∀ g : G, g ^ 2 = z ∨ g ^ 2 = c * z → False := by
    intro g hg_cases
    have hnot_c : ∀ x : G, x ^ 2 = z ∨ x ^ 2 = c * z → c ∉ Subgroup.zpowers x := by
      intro x hx hcx
      have hx2_ord : orderOf (x ^ 2) = 2 := by
        rcases hx with h | h <;> rw [h]
        · exact hz_ord
        · exact orderOf_eq_prime hcz_sq hcz_ne1
      have hx2_eq := sq_eq_of_mem_zpowers_ord_four (orderOf_eq_four_of_sq_orderOf_two hx2_ord)
        hc_ord hcx
      rcases hx with h | h
      · exact hzc_ne (h.symm.trans hx2_eq)
      · exact hcz_ne_c (h.symm.trans hx2_eq)
    have hc_not_g : c ∉ Subgroup.zpowers g := hnot_c g hg_cases
    have hg_center : g ∈ Subgroup.center G := by
      have hN : (Subgroup.zpowers g).Normal := IsDedekind.normal _
      rw [Subgroup.mem_center_iff]; intro x
      have hcomm_in : ⁅x, g⁆ ∈ Subgroup.zpowers g := by
        have h2 : ⁅x, g⁆ = (x * g * x⁻¹) * g⁻¹ := by rw [commutatorElement_def]
        exact h2 ▸ mul_mem (hN.conj_mem g (Subgroup.mem_zpowers g) x)
          (inv_mem (Subgroup.mem_zpowers g))
      have hcomm_in_c : ⁅x, g⁆ ∈ Subgroup.zpowers c :=
        hcomm_eq ▸ Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top g)
      have h1' : ⁅x, g⁆ = 1 := by
        by_contra hne
        exact hc_not_g (eq_of_mem_zpowers_ord_two hc_ord hcomm_in_c hne ▸ hcomm_in)
      exact (commutatorElement_eq_one_iff_commute.mp h1').eq
    have hag_cases : (a * g) ^ 2 = z ∨ (a * g) ^ 2 = c * z := by
      have hcag : Commute a g := Subgroup.mem_center_iff.mp hg_center a
      rw [hcag.mul_pow, ha_pair.2]
      rcases hg_cases with h | h <;> rw [h]
      · exact Or.inr rfl
      · exact Or.inl (by rw [← mul_assoc, ← sq, hc_sq, one_mul])
    have hN : (Subgroup.zpowers (a * g)).Normal := IsDedekind.normal _
    have hcomm_in : ⁅b, a * g⁆ ∈ Subgroup.zpowers (a * g) := by
      have h2 : ⁅b, a * g⁆ = (b * (a * g) * b⁻¹) * (a * g)⁻¹ := by rw [commutatorElement_def]
      exact h2 ▸ mul_mem (hN.conj_mem (a * g) (Subgroup.mem_zpowers _) b)
        (inv_mem (Subgroup.mem_zpowers _))
    have hbag : ⁅b, a * g⁆ = c := by
      rw [comm_mul_right hcz, hba_eq_c,
        commutatorElement_eq_one_iff_commute.mpr (Subgroup.mem_center_iff.mp hg_center b), mul_one]
    exact hnot_c (a * g) hag_cases (hbag ▸ hcomm_in)
  have hsq_all : ∀ g : G, g ^ 2 ∈ commutator G := by
    intro g
    have hq2 := hih_sq (QuotientGroup.mk g)
    rw [commutator_quotient_eq_map, Subgroup.mem_map] at hq2
    obtain ⟨u, hu, hu_eq⟩ := hq2
    have hdiff : u⁻¹ * g ^ 2 ∈ Z := QuotientGroup.eq.mp hu_eq
    have hu_c : u = 1 ∨ u = c := by
      by_cases h1 : u = 1
      · exact Or.inl h1
      · exact Or.inr (eq_of_mem_zpowers_ord_two hc_ord (hcomm_eq ▸ hu) h1)
    have hv_z : u⁻¹ * g ^ 2 = 1 ∨ u⁻¹ * g ^ 2 = z := by
      by_cases h1 : u⁻¹ * g ^ 2 = 1
      · exact Or.inl h1
      · exact Or.inr (eq_of_mem_zpowers_ord_two hz_ord (hZ_eq ▸ hdiff) h1)
    have heq : g ^ 2 = u * (u⁻¹ * g ^ 2) := by group
    rcases hu_c with h1 | h1 <;> rcases hv_z with h2 | h2
    · rw [heq, h2, h1, mul_one]; exact (commutator G).one_mem
    · exact absurd (Or.inl (by rw [heq, h2, h1, one_mul])) (hkill_sq g)
    · rw [heq, h2, h1, mul_one]; exact hc_mem
    · exact absurd (Or.inr (by rw [heq, h2, h1])) (hkill_sq g)
  exact ⟨hsq_all, a, b, ha_pair.1, hb_pair.1, ha_pair.2.trans hb_pair.2.symm,
    hba_eq_c ▸ hcomm_eq, ha_pair.2.trans hba_eq_c.symm⟩

/-- **Derived-subgroup structure of finite non-abelian Dedekind $p$-groups**: every finite
non-abelian Dedekind $p$-group $Q$ has $p = 2$, $|Q'| = 2$, $q^2 \in Q'$ for every $q \in Q$,
and elements $a, b \in Q$ of order $4$ satisfying $a^2 = b^2 = [b, a]$ and $Q' = \langle [b, a]
\rangle$. -/
theorem dedekind_pgroup_commutator [Finite G] {p : ℕ} (hp : p.Prime)
    (hG : IsPGroup p G) [IsDedekind G] (hnc : ¬ IsMulCommutative G) :
    p = 2 ∧ Nat.card (commutator G) = 2 ∧ (∀ g : G, g ^ 2 ∈ commutator G) ∧
      ∃ a b : G, orderOf a = 4 ∧ orderOf b = 4 ∧ a ^ 2 = b ^ 2 ∧
        commutator G = Subgroup.zpowers ⁅b, a⁆ ∧ a ^ 2 = ⁅b, a⁆ := by
  suffices hmain : ∀ n : ℕ, ∀ (H : Type _) [Group H] [Finite H] [IsDedekind H],
      Nat.card H = n → IsPGroup p H → ¬ IsMulCommutative H →
      p = 2 ∧ Nat.card (commutator H) = 2 ∧ (∀ g : H, g ^ 2 ∈ commutator H) ∧
        ∃ a b : H, orderOf a = 4 ∧ orderOf b = 4 ∧ a ^ 2 = b ^ 2 ∧
          commutator H = Subgroup.zpowers ⁅b, a⁆ ∧ a ^ 2 = ⁅b, a⁆ from
    hmain (Nat.card G) G rfl hG hnc
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro H _ _ _ hn_card hH hHnc
    by_cases huniq : ∀ K₁ K₂ : Subgroup H, Nat.card K₁ = p → Nat.card K₂ = p → K₁ = K₂
    · have huniq_el : ∀ x y : H, orderOf x = p → orderOf y = p →
          Subgroup.zpowers x = Subgroup.zpowers y := fun x y hx hy ↦
        huniq _ _ (by rw [Nat.card_zpowers, hx]) (by rw [Nat.card_zpowers, hy])
      rcases isMulCommutative_or_quaternion_two_of_isDedekind_unique_order_prime hp hH huniq_el with
        hcomm | ⟨rfl, _, a, b, ha4, hb4, hab_sq, hba_inv, _, hab_top⟩
      · exact absurd hcomm hHnc
      · have hba_eq : ⁅b, a⁆ = a ^ 2 := by
          rw [commutatorElement_def, mul_assoc b a, ← mul_assoc b, hba_inv]
          have ha4_1 : a ^ 4 = 1 := ha4 ▸ pow_orderOf_eq_one a
          have h1 : a⁻¹ * a⁻¹ * a ^ 2 = 1 := by
            calc a⁻¹ * a⁻¹ * a ^ 2 = a⁻¹ * (a⁻¹ * a) * a := by rw [sq]; group
              _ = 1 := by group
          have ha2_inv : (a ^ 2)⁻¹ = a ^ 2 :=
            inv_eq_of_mul_eq_one_right (a := a ^ 2) (b := a ^ 2) (by rw [← pow_add]; exact ha4_1)
          exact (eq_inv_of_mul_eq_one_left h1).trans ha2_inv
        have hza_norm : (Subgroup.zpowers a).Normal := IsDedekind.normal _
        have hzc_norm : (Subgroup.zpowers (a ^ 2)).Normal := IsDedekind.normal _
        have hcomm_le : commutator H ≤ Subgroup.zpowers (a ^ 2) := by
          rw [← quotient_isMulCommutative_iff_commutator_le]
          have hgen : Subgroup.zpowers (QuotientGroup.mk a : H ⧸ Subgroup.zpowers (a ^ 2)) ⊔
              Subgroup.zpowers (QuotientGroup.mk b : H ⧸ Subgroup.zpowers (a ^ 2)) = ⊤ := by
            rw [eq_top_iff]; rintro ⟨g⟩ _
            have hg_mem : g ∈ (Subgroup.zpowers a : Set H) * (Subgroup.zpowers b : Set H) := by
              rw [← Subgroup.normal_mul, hab_top]; trivial
            rcases Set.mem_mul.mp hg_mem with ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
            change QuotientGroup.mk (a ^ i * b ^ j) ∈ _
            rw [QuotientGroup.mk_mul, QuotientGroup.mk_zpow, QuotientGroup.mk_zpow]
            exact mul_mem (le_sup_left (α := Subgroup _) (Subgroup.zpow_mem_zpowers _ i))
              (le_sup_right (α := Subgroup _) (Subgroup.zpow_mem_zpowers _ j))
          have hcomm_ab : Commute (QuotientGroup.mk b : H ⧸ Subgroup.zpowers (a ^ 2))
              (QuotientGroup.mk a : H ⧸ Subgroup.zpowers (a ^ 2)) := by
            rw [← commutatorElement_eq_one_iff_commute]
            change (QuotientGroup.mk ⁅b, a⁆ : H ⧸ Subgroup.zpowers (a ^ 2)) = 1
            rw [QuotientGroup.eq_one_iff, hba_eq]; exact Subgroup.mem_zpowers _
          have hsub_comm := isMulCommutative_sup_zpowers hcomm_ab.symm
          refine ⟨⟨fun x y ↦ ?_⟩⟩
          exact congrArg Subtype.val (hsub_comm.is_comm.comm
            ⟨x, by rw [hgen]; trivial⟩ ⟨y, by rw [hgen]; trivial⟩)
        have ha2_ord : orderOf (a ^ 2) = 2 := by rw [orderOf_pow' a (by decide), ha4]; decide
        have hcomm_eq : commutator H = Subgroup.zpowers (a ^ 2) :=
          le_antisymm hcomm_le (Subgroup.zpowers_le.mpr (hba_eq ▸
            Subgroup.commutator_mem_commutator (Subgroup.mem_top b) (Subgroup.mem_top a)))
        have hsq_all : ∀ g : H, g ^ 2 ∈ commutator H := by
          intro g
          rw [hcomm_eq]
          have hg_mem : g ∈ (Subgroup.zpowers a : Set H) * (Subgroup.zpowers b : Set H) := by
            rw [← Subgroup.normal_mul, hab_top]; trivial
          rcases Set.mem_mul.mp hg_mem with ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
          let Zc : Subgroup H := Subgroup.zpowers (a ^ 2)
          have hq1 : (QuotientGroup.mk (a ^ i * b ^ j) : H ⧸ Zc) ^ 2 = 1 := by
            have hqa : (QuotientGroup.mk a : H ⧸ Zc) ^ 2 = 1 := by
              change (QuotientGroup.mk (a ^ 2) : H ⧸ Zc) = 1
              rw [QuotientGroup.eq_one_iff]; exact Subgroup.mem_zpowers _
            have hqb : (QuotientGroup.mk b : H ⧸ Zc) ^ 2 = 1 := by
              change (QuotientGroup.mk (b ^ 2) : H ⧸ Zc) = 1
              rw [QuotientGroup.eq_one_iff, ← hab_sq]; exact Subgroup.mem_zpowers _
            have hq_comm : IsMulCommutative (H ⧸ Zc) :=
              (quotient_isMulCommutative_iff_commutator_le Zc).mpr hcomm_le
            have hcomm_q : Commute (QuotientGroup.mk (a ^ i) : H ⧸ Zc)
                (QuotientGroup.mk (b ^ j) : H ⧸ Zc) := hq_comm.is_comm.comm _ _
            rw [QuotientGroup.mk_mul, hcomm_q.mul_pow, QuotientGroup.mk_zpow,
              QuotientGroup.mk_zpow, ← zpow_natCast, ← zpow_mul, mul_comm i, zpow_mul,
              zpow_natCast, hqa, one_zpow, one_mul, ← zpow_natCast, ← zpow_mul, mul_comm j,
              zpow_mul, zpow_natCast, hqb, one_zpow]
          have hq1' : (QuotientGroup.mk ((a ^ i * b ^ j) ^ 2) : H ⧸ Zc) = 1 := by
            simpa [QuotientGroup.mk_pow] using hq1
          exact (QuotientGroup.eq_one_iff (N := Zc) _).mp hq1'
        exact ⟨rfl, by rw [hcomm_eq, Nat.card_zpowers, ha2_ord], hsq_all, a, b, ha4, hb4,
          hab_sq, hba_eq.symm ▸ hcomm_eq, hba_eq.symm⟩
    · push Not at huniq
      obtain ⟨Z₁, Z₂, hZ₁, hZ₂, hZ_ne⟩ := huniq
      have hZ₁_norm : Z₁.Normal := IsDedekind.normal Z₁
      have hZ₂_norm : Z₂.Normal := IsDedekind.normal Z₂
      have hZ₁_inf_Z₂ : Z₁ ⊓ Z₂ = ⊥ := by
        have hdvd : Nat.card (Z₁ ⊓ Z₂ : Subgroup H) ∣ p := by
          simpa [hZ₁] using Subgroup.card_dvd_of_le (inf_le_left : Z₁ ⊓ Z₂ ≤ Z₁)
        rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp_eq
        · exact (Subgroup.eq_bot_iff_card _).mpr h1
        · exfalso
          have h1 := Subgroup.eq_of_le_of_card_ge (inf_le_left : Z₁ ⊓ Z₂ ≤ Z₁) (by rw [hp_eq, hZ₁])
          have h2 := Subgroup.eq_of_le_of_card_ge (inf_le_right : Z₁ ⊓ Z₂ ≤ Z₂) (by rw [hp_eq, hZ₂])
          exact hZ_ne (h1.symm.trans h2)
      have hnot_both_comm : ¬ (IsMulCommutative (H ⧸ Z₁) ∧ IsMulCommutative (H ⧸ Z₂)) := by
        rintro ⟨hc1, hc2⟩
        have h1 : commutator H ≤ Z₁ := (quotient_isMulCommutative_iff_commutator_le Z₁).mp hc1
        have h2 : commutator H ≤ Z₂ := (quotient_isMulCommutative_iff_commutator_le Z₂).mp hc2
        have hbot : commutator H = ⊥ := eq_bot_iff.mpr ((le_inf h1 h2).trans hZ₁_inf_Z₂.le)
        exact hHnc (commutator_eq_bot_iff_isMulCommutative.mp hbot)
      have hquot_lt : ∀ (Z : Subgroup H) [Z.Normal], Nat.card Z = p → Nat.card (H ⧸ Z) < n := by
        intro Z _ hZ
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
        rw [hn_card, hZ] at hmul
        have hq_pos : 0 < Nat.card (H ⧸ Z) := Nat.card_pos
        have hp2 := hp.two_le
        nlinarith
      have hstep : ∀ (Z : Subgroup H) [Z.Normal], Nat.card Z = p → ¬ IsMulCommutative (H ⧸ Z) →
          p = 2 ∧ Nat.card (commutator (H ⧸ Z)) = 2 ∧
            (∀ q : H ⧸ Z, q ^ 2 ∈ commutator (H ⧸ Z)) ∧
            ∃ a₁ b₁ : H ⧸ Z, orderOf a₁ = 4 ∧ orderOf b₁ = 4 ∧ a₁ ^ 2 = b₁ ^ 2 ∧
              commutator (H ⧸ Z) = Subgroup.zpowers ⁅b₁, a₁⁆ ∧ a₁ ^ 2 = ⁅b₁, a₁⁆ := by
        intro Z _ hZ hncZ
        have : IsDedekind (H ⧸ Z) := IsDedekind.quotient Z
        exact ih (Nat.card (H ⧸ Z)) (hquot_lt Z hZ) (H ⧸ Z) rfl (hH.to_quotient Z) hncZ
      have hex_noncomm : ∃ Z : Subgroup H, ∃ (_ : Z.Normal), Nat.card Z = p ∧
          ¬ IsMulCommutative (H ⧸ Z) := by
        by_cases h1 : IsMulCommutative (H ⧸ Z₁)
        · exact ⟨Z₂, hZ₂_norm, hZ₂, fun h2 ↦ hnot_both_comm ⟨h1, h2⟩⟩
        · exact ⟨Z₁, hZ₁_norm, hZ₁, h1⟩
      obtain ⟨Z, hZn, hZ, hncZ⟩ := hex_noncomm
      obtain ⟨rfl, hq_comm_card, hq_sq, hq_ab⟩ := hstep Z hZ hncZ
      by_cases hZ_le_comm : Z ≤ commutator H
      · exfalso
        have hcomm_card4 : Nat.card (commutator H) = 4 := by
          have hcard_mul := Subgroup.card_eq_card_quotient_mul_card_subgroup
            (Z.subgroupOf (commutator H))
          have hsub_card : Nat.card (Z.subgroupOf (commutator H)) = 2 := by
            rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZ_le_comm).toEquiv, hZ]
          have hquot_equiv :
              (commutator H ⧸ Z.subgroupOf (commutator H)) ≃*
                (commutator H).map (QuotientGroup.mk' Z) := by
            let f : commutator H →* (commutator H).map (QuotientGroup.mk' Z) :=
              { toFun := fun x ↦ ⟨QuotientGroup.mk' Z x.val, Subgroup.mem_map_of_mem _ x.property⟩
                map_one' := Subtype.ext (map_one (QuotientGroup.mk' Z))
                map_mul' := fun x y ↦ Subtype.ext (map_mul (QuotientGroup.mk' Z) x.val y.val) }
            have hf_surj : Function.Surjective f := fun ⟨y, hy⟩ ↦ by
              rcases Subgroup.mem_map.mp hy with ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
            have hf_ker : f.ker = Z.subgroupOf (commutator H) := by
              ext ⟨x, hx⟩
              simp only [f, MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff,
                OneMemClass.coe_one, MonoidHom.coe_mk, OneHom.coe_mk, QuotientGroup.mk'_apply,
                QuotientGroup.eq_one_iff]
            exact (QuotientGroup.quotientMulEquivOfEq hf_ker.symm).trans
              (QuotientGroup.quotientKerEquivOfSurjective f hf_surj)
          rw [Nat.card_congr hquot_equiv.toEquiv, ← commutator_quotient_eq_map, hq_comm_card,
            hsub_card] at hcard_mul
          exact hcard_mul
        have hlift : ∀ W : Subgroup H, Nat.card W = 2 → W ≤ commutator H →
            ∃ a b : H, ⁅b, a⁆ ∈ commutator H ∧ ⁅b, a⁆ ∉ W ∧
              orderOf ⁅b, a⁆ = 2 ∧ ⁅b, a⁆ ∈ Subgroup.center H ∧
              a ^ 2 = ⁅b, a⁆ ∧ b ^ 2 = ⁅b, a⁆ ∧
              Subgroup.zpowers a ⊓ commutator H = Subgroup.zpowers ⁅b, a⁆ ∧
              Subgroup.zpowers b ⊓ commutator H = Subgroup.zpowers ⁅b, a⁆ := by
          intro W hW hW_le
          have hWn : W.Normal := IsDedekind.normal W
          have hW_nc : ¬ IsMulCommutative (H ⧸ W) := fun hcW ↦ by
            have hle : commutator H ≤ W := (quotient_isMulCommutative_iff_commutator_le W).mp hcW
            have hle_c := Nat.le_of_dvd (by decide) (hW ▸ Subgroup.card_dvd_of_le hle)
            omega
          obtain ⟨_, _, _, a₁, b₁, ha₁_ord, hb₁_ord, hab₁_sq, _, ha₁_eq⟩ := hstep W hW hW_nc
          obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a₁
          obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b₁
          have hc_mem : ⁅b, a⁆ ∈ commutator H :=
            Subgroup.commutator_mem_commutator (Subgroup.mem_top b) (Subgroup.mem_top a)
          have hc_not_W : ⁅b, a⁆ ∉ W := by
            intro hmem
            have hq1 : (⁅(b : H ⧸ W), (a : H ⧸ W)⁆ : H ⧸ W) = 1 := by
              rw [← QuotientGroup.mk'_apply W, ← QuotientGroup.mk'_apply W,
                ← map_commutatorElement, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
              exact hmem
            have hord2 : orderOf ((a : H ⧸ W) ^ 2) = 2 := by
              rw [orderOf_pow' _ (by decide), ha₁_ord]; decide
            rw [ha₁_eq, hq1, orderOf_one] at hord2
            omega
          have hW_center : W ≤ Subgroup.center H :=
            dedekind_le_center_of_card_prime Nat.prime_two hH hW
          have hba_in_a : ⁅b, a⁆ ∈ Subgroup.zpowers a := by
            have hN : (Subgroup.zpowers a).Normal := IsDedekind.normal _
            have h1 : ⁅b, a⁆ = (b * a * b⁻¹) * a⁻¹ := by rw [commutatorElement_def]
            exact h1 ▸ mul_mem (hN.conj_mem a (Subgroup.mem_zpowers a) b)
              (inv_mem (Subgroup.mem_zpowers a))
          have hba_in_b : ⁅b, a⁆ ∈ Subgroup.zpowers b := by
            have hN : (Subgroup.zpowers b).Normal := IsDedekind.normal _
            have h1 : ⁅b, a⁆⁻¹ = (a * b * a⁻¹) * b⁻¹ := by
              rw [commutatorElement_inv, commutatorElement_def]
            exact inv_mem_iff.mp (h1 ▸ mul_mem (hN.conj_mem b (Subgroup.mem_zpowers b) a)
              (inv_mem (Subgroup.mem_zpowers b)))
          have hba_comm_a : Commute ⁅b, a⁆ a := by
            obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hba_in_a
            exact hj ▸ Commute.zpow_left (Commute.refl a) j
          have hba_comm_b : Commute ⁅b, a⁆ b := by
            obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hba_in_b
            exact hj ▸ Commute.zpow_left (Commute.refl b) j
          have hba_sq : ⁅b, a⁆ ^ 2 = 1 := by
            have hconj_a2 : b * a ^ 2 * b⁻¹ = ⁅b, a⁆ ^ 2 * a ^ 2 := by
              have h1 : b * a * b⁻¹ = ⁅b, a⁆ * a := by rw [commutatorElement_def]; group
              have h2 : b * a ^ 2 * b⁻¹ = (b * a * b⁻¹) ^ 2 := by
                simpa only [MulAut.conj_apply] using map_pow (MulAut.conj b) a 2
              rw [h2, h1, hba_comm_a.mul_pow]
            have hdiff : ⁅b, a⁆⁻¹ * a ^ 2 ∈ W := QuotientGroup.eq.mp ha₁_eq.symm
            have ha2_eq : a ^ 2 = ⁅b, a⁆ * (⁅b, a⁆⁻¹ * a ^ 2) := by group
            have hcomm_b_a2 : Commute b (a ^ 2) :=
              ha2_eq ▸ hba_comm_b.symm.mul_right (Subgroup.mem_center_iff.mp (hW_center hdiff) b)
            have hba2_eq : b * a ^ 2 * b⁻¹ = a ^ 2 := by
              rw [hcomm_b_a2.eq, mul_inv_cancel_right]
            exact mul_right_cancel (hconj_a2.symm.trans (hba2_eq.trans (one_mul _).symm))
          have hba_ord2 : orderOf ⁅b, a⁆ = 2 :=
            orderOf_eq_prime hba_sq (fun h1 ↦ hc_not_W (h1 ▸ W.one_mem))
          have hba_center : ⁅b, a⁆ ∈ Subgroup.center H :=
            dedekind_le_center_of_card_prime Nat.prime_two hH
              (by rw [Nat.card_zpowers, hba_ord2]) (Subgroup.mem_zpowers _)
          have hcomm_sub : commutator H ≤ Subgroup.center H := by
            have hinf_W : W ⊓ Subgroup.zpowers ⁅b, a⁆ = ⊥ := by
              have hdvd : Nat.card (W ⊓ Subgroup.zpowers ⁅b, a⁆ : Subgroup H) ∣ 2 := by
                simpa [Nat.card_zpowers, hba_ord2] using Subgroup.card_dvd_of_le
                  (inf_le_right : W ⊓ Subgroup.zpowers ⁅b, a⁆ ≤ Subgroup.zpowers ⁅b, a⁆)
              rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
              · exact (Subgroup.eq_bot_iff_card _).mpr h1
              · exfalso
                have heq := Subgroup.eq_of_le_of_card_ge
                  (inf_le_right : W ⊓ Subgroup.zpowers ⁅b, a⁆ ≤ Subgroup.zpowers ⁅b, a⁆)
                  (by rw [h2, Nat.card_zpowers, hba_ord2])
                exact hc_not_W ((heq ▸ Subgroup.mem_zpowers ⁅b, a⁆).1)
            have hsup_eq : W ⊔ Subgroup.zpowers ⁅b, a⁆ = commutator H := by
              have hcard := card_sup_mul_card_inf_of_normal W (Subgroup.zpowers ⁅b, a⁆)
              rw [hinf_W, Subgroup.card_bot, mul_one, hW, Nat.card_zpowers, hba_ord2] at hcard
              exact Subgroup.eq_of_le_of_card_ge (sup_le hW_le (Subgroup.zpowers_le.mpr hc_mem))
                (by rw [hcard, hcomm_card4])
            rw [← hsup_eq]
            exact sup_le hW_center (Subgroup.zpowers_le.mpr hba_center)
          have hW_sq1 : ∀ w ∈ W, w ^ 2 = 1 := fun w hw ↦
            orderOf_dvd_iff_pow_eq_one.mp
              (by simpa [hW] using Subgroup.orderOf_dvd_natCard W hw)
          have hsq_and_inf : ∀ x : H, orderOf (QuotientGroup.mk x : H ⧸ W) = 4 →
              (QuotientGroup.mk x : H ⧸ W) ^ 2 = QuotientGroup.mk ⁅b, a⁆ →
              ⁅b, a⁆ ∈ Subgroup.zpowers x → x ∉ commutator H →
              x ^ 2 = ⁅b, a⁆ ∧ Subgroup.zpowers x ⊓ commutator H = Subgroup.zpowers ⁅b, a⁆ := by
            intro x hx₁_ord hx₁_sq hba_in hx_not_c
            have hdiff : ⁅b, a⁆⁻¹ * x ^ 2 ∈ W := QuotientGroup.eq.mp hx₁_sq.symm
            have hx2_eq : x ^ 2 = ⁅b, a⁆ * (⁅b, a⁆⁻¹ * x ^ 2) := by group
            have hx4 : x ^ 4 = 1 := by
              have hcomm_diff : Commute ⁅b, a⁆ (⁅b, a⁆⁻¹ * x ^ 2) :=
                (Subgroup.mem_center_iff.mp hba_center _).symm
              rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hx2_eq,
                hcomm_diff.mul_pow, hba_sq, hW_sq1 _ hdiff, mul_one]
            have hx_ord : orderOf x = 4 := Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hx4)
              (hx₁_ord ▸ orderOf_map_dvd (QuotientGroup.mk' W) x)
            have hx_sq : x ^ 2 = ⁅b, a⁆ := sq_eq_of_mem_zpowers_ord_four hx_ord hba_ord2 hba_in
            refine ⟨hx_sq, le_antisymm ?_
              (le_inf (Subgroup.zpowers_le.mpr hba_in) (Subgroup.zpowers_le.mpr hc_mem))⟩
            intro y ⟨hyx, hyc⟩
            have hlt : Subgroup.zpowers x ⊓ commutator H < Subgroup.zpowers x :=
              lt_of_le_of_ne inf_le_left fun heq ↦ hx_not_c ((heq.symm ▸ Subgroup.mem_zpowers x).2)
            have hlt_c : Nat.card (Subgroup.zpowers x ⊓ commutator H : Subgroup H) < 4 := by
              have h1 := card_lt_of_lt hlt; rwa [Nat.card_zpowers, hx_ord] at h1
            have hge_c : 2 ≤ Nat.card (Subgroup.zpowers x ⊓ commutator H : Subgroup H) := by
              have h1 := Subgroup.card_dvd_of_le (le_inf (Subgroup.zpowers_le.mpr hba_in)
                (Subgroup.zpowers_le.mpr hc_mem))
              rw [Nat.card_zpowers, hba_ord2] at h1
              exact Nat.le_of_dvd Nat.card_pos h1
            have hdvd : Nat.card (Subgroup.zpowers x ⊓ commutator H : Subgroup H) ∣ 4 := by
              have h1 := Subgroup.card_dvd_of_le
                (inf_le_left : Subgroup.zpowers x ⊓ commutator H ≤ Subgroup.zpowers x)
              rwa [Nat.card_zpowers, hx_ord] at h1
            have hcard2 : Nat.card (Subgroup.zpowers x ⊓ commutator H : Subgroup H) = 2 := by
              obtain ⟨k, hk⟩ := hdvd
              rcases k with _ | _ | _ | k <;> nlinarith
            have heq := Subgroup.eq_of_le_of_card_ge
              (le_inf (Subgroup.zpowers_le.mpr hba_in) (Subgroup.zpowers_le.mpr hc_mem))
              (by rw [hcard2, Nat.card_zpowers, hba_ord2])
            exact heq ▸ ⟨hyx, hyc⟩
          have ha_not_c : a ∉ commutator H := fun ha_in ↦
            hc_not_W ((commutatorElement_eq_one_iff_commute.mpr
              (Subgroup.mem_center_iff.mp (hcomm_sub ha_in) b)).symm ▸ W.one_mem)
          have hb_not_c : b ∉ commutator H := fun hb_in ↦
            hc_not_W ((commutatorElement_eq_one_iff_commute.mpr
              (Subgroup.mem_center_iff.mp (hcomm_sub hb_in) a).symm).symm ▸ W.one_mem)
          obtain ⟨ha_sq, hinf_a⟩ := hsq_and_inf a ha₁_ord ha₁_eq hba_in_a ha_not_c
          obtain ⟨hb_sq, hinf_b⟩ :=
            hsq_and_inf b hb₁_ord (hab₁_sq.symm.trans ha₁_eq) hba_in_b hb_not_c
          exact ⟨a, b, hc_mem, hc_not_W, hba_ord2, hba_center, ha_sq, hb_sq, hinf_a, hinf_b⟩
        obtain ⟨a, b, hc_mem, _, hc_ord, hc_center, ha_sq, _, hinf_a, hinf_b⟩ :=
          hlift Z hZ hZ_le_comm
        let C : Subgroup H := Subgroup.zpowers ⁅b, a⁆
        have hC_card : Nat.card C = 2 := by rw [Nat.card_zpowers, hc_ord]
        have hC_le : C ≤ commutator H := Subgroup.zpowers_le.mpr hc_mem
        obtain ⟨u, v, _, hd_not_C, hd_ord, _, hu_sq, _, hinf_u, _⟩ := hlift C hC_card hC_le
        have hinf_cd : Subgroup.zpowers ⁅b, a⁆ ⊓ Subgroup.zpowers ⁅v, u⁆ = ⊥ := by
          have hdvd : Nat.card (Subgroup.zpowers ⁅b, a⁆ ⊓ Subgroup.zpowers ⁅v, u⁆ :
              Subgroup H) ∣ 2 := by
            simpa [Nat.card_zpowers, hd_ord] using Subgroup.card_dvd_of_le
              (inf_le_right : Subgroup.zpowers ⁅b, a⁆ ⊓ Subgroup.zpowers ⁅v, u⁆ ≤
                Subgroup.zpowers ⁅v, u⁆)
          rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
          · exact (Subgroup.eq_bot_iff_card _).mpr h1
          · exfalso
            have heq := Subgroup.eq_of_le_of_card_ge
              (inf_le_right : Subgroup.zpowers ⁅b, a⁆ ⊓ Subgroup.zpowers ⁅v, u⁆ ≤
                Subgroup.zpowers ⁅v, u⁆)
              (by rw [h2, Nat.card_zpowers, hd_ord])
            exact hd_not_C ((heq ▸ Subgroup.mem_zpowers ⁅v, u⁆).1)
        have hcomm_of_inf : ∀ x y : H,
            Subgroup.zpowers x ⊓ commutator H = Subgroup.zpowers ⁅b, a⁆ →
            Subgroup.zpowers y ⊓ commutator H = Subgroup.zpowers ⁅v, u⁆ → Commute x y := by
          intro x y hix hiy
          rw [← commutatorElement_eq_one_iff_commute]
          have h1 : ⁅x, y⁆ ∈ Subgroup.zpowers x ⊓ commutator H := by
            refine ⟨?_,
              Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)⟩
            have hN : (Subgroup.zpowers x).Normal := IsDedekind.normal _
            have heq : ⁅x, y⁆ = x * (y * x⁻¹ * y⁻¹) := by rw [commutatorElement_def]; group
            exact heq ▸ mul_mem (Subgroup.mem_zpowers x)
              (hN.conj_mem x⁻¹ (Subgroup.inv_mem _ (Subgroup.mem_zpowers x)) y)
          have h2 : ⁅x, y⁆ ∈ Subgroup.zpowers y ⊓ commutator H := by
            refine ⟨?_,
              Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)⟩
            have hN : (Subgroup.zpowers y).Normal := IsDedekind.normal _
            have heq : ⁅x, y⁆ = (x * y * x⁻¹) * y⁻¹ := by rw [commutatorElement_def]
            exact heq ▸ mul_mem (hN.conj_mem y (Subgroup.mem_zpowers y) x)
              (Subgroup.inv_mem _ (Subgroup.mem_zpowers y))
          rw [hix] at h1; rw [hiy] at h2
          exact Subgroup.mem_bot.mp (hinf_cd ▸ ⟨h1, h2⟩)
        have hau_comm : Commute a u := hcomm_of_inf a u hinf_a hinf_u
        have hbu_comm : Commute b u := hcomm_of_inf b u hinf_b hinf_u
        have hbau : ⁅b, a * u⁆ = ⁅b, a⁆ := by
          have h1 : ⁅b, a * u⁆ = b * a * (u * b⁻¹) * u⁻¹ * a⁻¹ := by
            rw [commutatorElement_def]; group
          rw [h1, hbu_comm.inv_left.symm.eq, ← mul_assoc (b * a),
            mul_assoc (b * a * b⁻¹), mul_inv_cancel, mul_one, ← commutatorElement_def]
        have hc_in_au : ⁅b, a⁆ ∈ Subgroup.zpowers (a * u) := by
          have hN : (Subgroup.zpowers (a * u)).Normal := IsDedekind.normal _
          have h1 : ⁅b, a * u⁆ = (b * (a * u) * b⁻¹) * (a * u)⁻¹ := by rw [commutatorElement_def]
          exact hbau ▸ h1 ▸ mul_mem (hN.conj_mem (a * u) (Subgroup.mem_zpowers _) b)
            (Subgroup.inv_mem _ (Subgroup.mem_zpowers _))
        have hau_sq : (a * u) ^ 2 = ⁅b, a⁆ * ⁅v, u⁆ := by rw [hau_comm.mul_pow, ha_sq, hu_sq]
        have hc_sq : ⁅b, a⁆ ^ 2 = 1 := hc_ord ▸ pow_orderOf_eq_one ⁅b, a⁆
        have hd_sq : ⁅v, u⁆ ^ 2 = 1 := hd_ord ▸ pow_orderOf_eq_one ⁅v, u⁆
        have hcd_sq : (⁅b, a⁆ * ⁅v, u⁆) ^ 2 = 1 := by
          have hcomm_cd : Commute ⁅b, a⁆ ⁅v, u⁆ :=
            (Subgroup.mem_center_iff.mp hc_center _).symm
          rw [hcomm_cd.mul_pow, hc_sq, hd_sq, mul_one]
        have hcd_ne1 : ⁅b, a⁆ * ⁅v, u⁆ ≠ 1 := fun h0 ↦ hd_not_C <| by
          have hcinv : ⁅b, a⁆⁻¹ = ⁅b, a⁆ :=
            inv_eq_of_mul_eq_one_right (by simpa [sq] using hc_sq)
          exact ((eq_inv_of_mul_eq_one_right h0).trans hcinv) ▸ Subgroup.mem_zpowers _
        have hau_ord : orderOf (a * u) = 4 :=
          orderOf_eq_four_of_sq_orderOf_two (by rw [hau_sq]; exact orderOf_eq_prime hcd_sq hcd_ne1)
        have hcd_eq_c : ⁅b, a⁆ * ⁅v, u⁆ = ⁅b, a⁆ :=
          hau_sq ▸ sq_eq_of_mem_zpowers_ord_four hau_ord hc_ord hc_in_au
        have hd1 : ⁅v, u⁆ = 1 := mul_left_cancel (hcd_eq_c.trans (mul_one _).symm)
        rw [hd1, orderOf_one] at hd_ord; omega
      · have hcomm_card2 : Nat.card (commutator H) = 2 := by
          have hinf : commutator H ⊓ Z = ⊥ := by
            have hdvd : Nat.card (commutator H ⊓ Z : Subgroup H) ∣ 2 := by
              simpa [hZ] using Subgroup.card_dvd_of_le (inf_le_right : commutator H ⊓ Z ≤ Z)
            rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
            · exact (Subgroup.eq_bot_iff_card _).mpr h1
            · exfalso
              have heq := Subgroup.eq_of_le_of_card_ge (inf_le_right : commutator H ⊓ Z ≤ Z)
                (by rw [h2, hZ])
              exact hZ_le_comm (heq ▸ inf_le_left)
          let f : commutator H →* (commutator H).map (QuotientGroup.mk' Z) :=
            { toFun := fun x ↦ ⟨QuotientGroup.mk' Z x.val, Subgroup.mem_map_of_mem _ x.property⟩
              map_one' := Subtype.ext (map_one (QuotientGroup.mk' Z))
              map_mul' := fun x y ↦ Subtype.ext (map_mul (QuotientGroup.mk' Z) x.val y.val) }
          have hf_inj : Function.Injective f := by
            rw [injective_iff_map_eq_one]
            rintro ⟨x, hx⟩ h1
            have h1' : (QuotientGroup.mk x : H ⧸ Z) = 1 := congrArg Subtype.val h1
            have hxZ : x ∈ Z := (QuotientGroup.eq_one_iff (N := Z) x).mp h1'
            exact Subtype.ext (Subgroup.mem_bot.mp (hinf ▸ ⟨hx, hxZ⟩))
          have hf_surj : Function.Surjective f := fun ⟨y, hy⟩ ↦ by
            rcases Subgroup.mem_map.mp hy with ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
          have hcard_eq : Nat.card (commutator H) =
              Nat.card ((commutator H).map (QuotientGroup.mk' Z)) :=
            Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)
          rw [hcard_eq, ← commutator_quotient_eq_map, hq_comm_card]
        obtain ⟨hsq_all, hab⟩ := dedekind_two_group_of_commutator_card_two hH hcomm_card2
          hZ hZ_le_comm hq_sq hq_ab
        exact ⟨rfl, hcomm_card2, hsq_all, hab⟩

end DedekindPGroupCommutator

end Group
