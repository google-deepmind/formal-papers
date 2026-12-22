module

public import PaperLib.GroupTheory.Subgroup.ChiefSeries
public import Mathlib.GroupTheory.Frattini
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import TauCeti.GroupTheory.Complement.Local

import PaperLib.GroupTheory.PGroup.Frattini
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import TauCeti.GroupTheory.SpecificGroups.Quaternion.Basic

/-!
# The Frattini Subgroup and Gaschütz's Abelian Complementation Theorems

This module develops the hereditary normality, quotient triviality, and non-splitting theory of the
Frattini subgroup `frattini G`, the four-way complementation dichotomy for abelian minimal normal
subgroups, and Gaschütz's 1953 abelian Frattini-free complementation and normal direct-factor
decomposition theorems, together with concrete sharpness and separation witnesses on
`Equiv.Perm (Fin 4)`, `Equiv.Perm (Fin 3)`, `Multiplicative (ZMod 4)`, and `QuaternionGroup 2`.

## Main declarations

- `PaperLib.Subgroup.comap_frattini_quotient_eq_of_le_frattini`,
  `PaperLib.Subgroup.frattini_quotient_eq_map_of_le_frattini`,
  `PaperLib.Subgroup.frattini_quotient_frattini`:
  for any normal subgroup `N ≤ frattini G`, the Frattini subgroup of `G ⧸ N` pulls back to
  `frattini G` and equals `(frattini G).map (QuotientGroup.mk' N)`; in particular,
  `frattini (G ⧸ frattini G) = ⊥` unconditionally for every group `G`.
- `PaperLib.Subgroup.le_frattini_of_normal_of_subgroupOf_le_frattini`,
  `PaperLib.Subgroup.map_frattini_le_frattini_of_normal`:
  hereditary inclusion `D ≤ frattini G` for normal `D ≤ K` with `[IsCoatomic (Subgroup K)]` and
  `D.subgroupOf K ≤ frattini K`, and `(frattini N).map N.subtype ≤ frattini G`
  for every normal subgroup `N` with coatomic subgroup lattice.
- `PaperLib.Subgroup.frattini_perm_fin_four_eq_bot`,
  `PaperLib.Subgroup.not_normal_zpowers_finRotate_four`,
  `PaperLib.Subgroup.map_frattini_zpowers_finRotate_four_eq`,
  `PaperLib.Subgroup.zpowers_finRotate_four_sq_ne_bot`,
  `PaperLib.Subgroup.finRotate_four_sq_mem_map_frattini_zpowers`,
  `PaperLib.Subgroup.not_map_frattini_zpowers_finRotate_four_le_frattini`,
  `PaperLib.Subgroup.exists_not_map_frattini_le_frattini_perm_fin_four`:
  triviality of `frattini (Equiv.Perm (Fin 4))` via maximal point stabilizers and sharpness of the
  normality hypothesis for the non-normal cyclic subgroup `H = zpowers (finRotate 4)` with
  `(frattini H).map H.subtype = zpowers (finRotate 4 ^ 2) ≠ ⊥`.
- `PaperLib.Subgroup.eq_top_of_le_frattini_of_sup_eq_top`,
  `PaperLib.Subgroup.IsLocalComplement.eq_top_and_eq_bot_of_le_frattini`,
  `PaperLib.Subgroup.IsComplement'.eq_top_and_eq_bot_of_le_frattini`:
  non-splitting of nontrivial subgroups contained in `frattini G` when `Subgroup G` is coatomic.
- `PaperLib.Subgroup.normal_inf_of_normal_comm_of_sup_eq_top`,
  `PaperLib.Subgroup.IsMinimalNormal.complement_frattini_tfae`,
  `PaperLib.Subgroup.IsMinimalNormal.inf_frattini_eq_bot_iff_not_le_frattini`,
  `PaperLib.Subgroup.IsMinimalNormal.exists_isCoatom_and_isComplement'_iff_not_le_frattini`,
  `PaperLib.Subgroup.IsMinimalNormal.exists_isComplement'_iff_not_le_frattini`,
  `PaperLib.Subgroup.IsMinimalNormal.exists_isComplement'_iff_inf_frattini_eq_bot`,
  `PaperLib.Subgroup.IsMinimalNormal.exists_isComplement'_iff_not_le_frattini_of_isSolvable`:
  normality of `A ⊓ K` when `A` is abelian normal and `A ⊔ K = ⊤`, the four-way minimal normal
  complementation dichotomy, and its solvable-group specialization.
- `PaperLib.Subgroup.exists_sup_eq_top_and_normal_inf_and_inf_le_frattini`,
  `PaperLib.Subgroup.exists_sup_eq_top_and_normal_inf_and_inf_le_frattini_of_finite`,
  `PaperLib.Subgroup.exists_isComplement'_of_inf_frattini_eq_bot_of_wellFoundedLT`,
  `PaperLib.Subgroup.exists_isComplement'_of_inf_frattini_eq_bot`,
  `PaperLib.Subgroup.exists_isComplement'_of_frattini_eq_bot_of_wellFoundedLT`,
  `PaperLib.Subgroup.exists_isComplement'_of_frattini_eq_bot`,
  `PaperLib.Subgroup.exists_normal_isLocalComplement_of_inf_frattini_eq_bot_of_wellFoundedLT`,
  `PaperLib.Subgroup.exists_normal_isLocalComplement_of_inf_frattini_eq_bot`:
  Gaschütz's minimal supplement intersection bound, Frattini-free abelian complementation theorem,
  and normal direct-factor decomposition under `[WellFoundedLT (Subgroup G)]` and subgroup
  coatomicity, together with `[Finite G]` specializations.
- `PaperLib.Subgroup.top_inf_frattini_multiplicative_zmod_four_eq`,
  `PaperLib.Subgroup.isComplement'_top_bot_and_inf_frattini_ne_bot_multiplicative_zmod_four`,
  `PaperLib.Subgroup.card_zpowers_a_one_quaternionGroup_two`,
  `PaperLib.Subgroup.instNormalZpowersAOneQuaternionGroupTwo`,
  `PaperLib.Subgroup.not_zpowers_a_one_le_frattini_quaternionGroup_two`,
  `PaperLib.Subgroup.center_quaternionGroup_two_ne_bot`,
  `PaperLib.Subgroup.frattini_quaternionGroup_two_eq_center`,
  `PaperLib.Subgroup.zpowers_a_one_inf_frattini_eq_center_quaternionGroup_two`,
  `PaperLib.Subgroup.zpowers_a_one_inf_frattini_ne_bot_quaternionGroup_two`,
  `PaperLib.Subgroup.not_exists_isComplement'_zpowers_a_one_quaternionGroup_two`,
  `PaperLib.Subgroup.exists_isCoatom_and_isComplement'_alternatingGroup_fin_three`,
  `PaperLib.Subgroup.not_alternatingGroup_fin_three_le_frattini`:
  sharpness witnesses on `Multiplicative (ZMod 4)` and `QuaternionGroup 2` (including exact
  identifications of their Frattini subgroups and intersections), and positive active
  minimal-normal splitting witness on `Equiv.Perm (Fin 3)`.
-/

public section

open scoped Pointwise IsMulCommutative

namespace PaperLib.Subgroup

open _root_.Subgroup

/-! ### Quotient Frattini triviality, hereditary normality, and non-splitting -/

section QuotientAndHereditary

variable {G : Type*} [Group G]

/-- For any normal subgroup $N \le \Phi(G)$, pulling back the Frattini subgroup of $G / N$ along
the canonical quotient map recovers $\Phi(G)$. -/
theorem comap_frattini_quotient_eq_of_le_frattini {N : Subgroup G} [N.Normal]
    (hN : N ≤ frattini G) :
    (frattini (G ⧸ N)).comap (QuotientGroup.mk' N) = frattini G := by
  refine le_antisymm ?_ (frattini_le_comap_frattini_of_surjective (QuotientGroup.mk'_surjective N))
  rw [frattini, Order.radical]
  refine le_iInf₂ fun M hM ↦ ?_
  have hNM : N ≤ M := hN.trans (frattini_le_coatom hM)
  have hMbar : IsCoatom (M.map (QuotientGroup.mk' N)) := by
    refine ⟨fun htop ↦ hM.1 ?_, fun K hK ↦ ?_⟩
    · have hc := congrArg (comap (QuotientGroup.mk' N)) htop
      rwa [QuotientGroup.comap_map_mk', sup_eq_right.mpr hNM, comap_top] at hc
    · have hcomap_lt : M < K.comap (QuotientGroup.mk' N) := by
        calc M = (M.map (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N) := by
              rw [QuotientGroup.comap_map_mk', sup_eq_right.mpr hNM]
          _ < K.comap (QuotientGroup.mk' N) :=
              (comap_lt_comap_of_surjective (QuotientGroup.mk'_surjective N)).mpr hK
      have htop_comap : K.comap (QuotientGroup.mk' N) = ⊤ := hM.2 _ hcomap_lt
      have hm := congrArg (map (QuotientGroup.mk' N)) htop_comap
      rwa [map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N),
        map_top_of_surjective _ (QuotientGroup.mk'_surjective N)] at hm
  calc (frattini (G ⧸ N)).comap (QuotientGroup.mk' N)
      ≤ (M.map (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N) :=
        comap_mono (frattini_le_coatom hMbar)
    _ = M := by rw [QuotientGroup.comap_map_mk', sup_eq_right.mpr hNM]

/-- For any normal subgroup $N \le \Phi(G)$, the Frattini subgroup of the quotient $G / N$ is the
image of $\Phi(G)$ under the canonical quotient homomorphism. -/
theorem frattini_quotient_eq_map_of_le_frattini {N : Subgroup G} [N.Normal]
    (hN : N ≤ frattini G) :
    frattini (G ⧸ N) = (frattini G).map (QuotientGroup.mk' N) := by
  rw [← comap_frattini_quotient_eq_of_le_frattini hN,
    map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N)]

variable (G) in
/-- The Frattini subgroup of the Frattini quotient $G / \Phi(G)$ is unconditionally trivial. -/
@[simp]
theorem frattini_quotient_frattini :
    frattini (G ⧸ frattini G) = ⊥ := by
  rw [frattini_quotient_eq_map_of_le_frattini le_rfl]
  exact QuotientGroup.map_mk'_self (frattini G)

/-- Let $K \le G$ be a subgroup whose subgroup lattice is coatomic, and let $D \trianglelefteq G$
be a normal subgroup of $G$ contained in $K$. If $D$, viewed as a subgroup of $K$, lies in
$\Phi(K)$, then $D \le \Phi(G)$. -/
theorem le_frattini_of_normal_of_subgroupOf_le_frattini {K D : Subgroup G} [D.Normal]
    [IsCoatomic (Subgroup K)] (hDK : D ≤ K) (hD : D.subgroupOf K ≤ frattini K) :
    D ≤ frattini G := by
  rw [frattini, Order.radical]
  refine le_iInf₂ fun M hM ↦ ?_
  by_contra hDM
  have hMsup : M ⊔ D = ⊤ :=
    hM.2 (M ⊔ D) (lt_of_le_of_ne le_sup_left fun h ↦ hDM (h ▸ le_sup_right))
  have hmod : (K ⊓ M) ⊔ D = K := by
    rw [inf_sup_assoc_of_le (mul_normal M D) hDK, hMsup, inf_top_eq]
  have hsupK : M.subgroupOf K ⊔ frattini K = ⊤ := by
    rw [eq_top_iff]
    refine le_trans ?_ (sup_le_sup_left hD _)
    have h1 : (K ⊓ M).subgroupOf K ⊔ D.subgroupOf K = ⊤ := by
      rw [← subgroupOf_sup (inf_le_left : K ⊓ M ≤ K) hDK, hmod, subgroupOf_self]
    rw [← h1]
    exact sup_le_sup_right (subgroupOf_mono K inf_le_right) _
  have hMK : M.subgroupOf K = ⊤ := frattini_nongenerating hsupK
  exact hDM (hDK.trans (subgroupOf_eq_top.mp hMK))

/-- For every normal subgroup $N \trianglelefteq G$ whose subgroup lattice is coatomic, the image
of $\Phi(N)$ in $G$ lies in $\Phi(G)$. -/
theorem map_frattini_le_frattini_of_normal (N : Subgroup G) [N.Normal] [IsCoatomic (Subgroup N)] :
    (frattini N).map N.subtype ≤ frattini G := by
  refine le_frattini_of_normal_of_subgroupOf_le_frattini (map_subtype_le _) ?_
  rw [subgroupOf, comap_map_eq_self_of_injective N.subtype_injective]

end QuotientAndHereditary

/-! ### Sharpness of normality on `Equiv.Perm (Fin 4)` -/

section PermFinFourSharpness

private lemma zpow_eq_pow_emod_four {G : Type*} [Group G] {g : G} (h4 : g ^ 4 = 1) (k : ℤ) :
    g ^ k = g ^ (k % 4).toNat := by
  have hpos : 0 ≤ k % 4 := Int.emod_nonneg k (by norm_num)
  have hk : k = 4 * (k / 4) + k % 4 := (Int.mul_ediv_add_emod k 4).symm
  conv_lhs => rw [hk, zpow_add, zpow_mul, zpow_ofNat, h4, one_zpow, one_mul]
  rw [← zpow_natCast, Int.toNat_of_nonneg hpos]

private lemma mem_zpowers_iff_of_pow_four_eq_one {G : Type*} [Group G] {g x : G}
    (h4 : g ^ 4 = 1) :
    x ∈ zpowers g ↔ x = 1 ∨ x = g ∨ x = g ^ 2 ∨ x = g ^ 3 := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hx
    rw [zpow_eq_pow_emod_four h4 k]
    have hlt : (k % 4).toNat < 4 := by
      have := Int.emod_lt_of_pos k (by norm_num : (0 : ℤ) < 4)
      omega
    interval_cases (k % 4).toNat
    · exact Or.inl (pow_zero g)
    · exact Or.inr (Or.inl (pow_one g))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact one_mem _
    · exact mem_zpowers _
    · exact pow_mem (mem_zpowers _) 2
    · exact pow_mem (mem_zpowers _) 3

private lemma isCoatom_of_card_and_group_card {G : Type*} [Group G] {M : Subgroup G} {p n : ℕ}
    (hp : p.Prime) (hcM : Nat.card M = n) (hcG : Nat.card G = n * p) (hn : 0 < n) :
    IsCoatom M := by
  refine isCoatom_of_index_prime ?_
  have hmul := M.card_mul_index
  rw [hcM, hcG] at hmul
  exact Nat.eq_of_mul_eq_mul_left hn hmul ▸ hp

private lemma sq_mem_frattini_zpowers_of_pow_four_eq_one {G : Type*} [Group G] {g : G}
    (h4 : g ^ 4 = 1) (h2 : g ^ 2 ≠ 1) :
    (⟨g ^ 2, pow_mem (mem_zpowers g) 2⟩ : zpowers g) ∈ frattini (zpowers g) := by
  let x : zpowers g := ⟨g, mem_zpowers g⟩
  have hx4 : x ^ 4 = 1 := Subtype.ext h4
  have hx2 : x ^ 2 ≠ 1 := fun h ↦ h2 (congrArg Subtype.val h)
  have htop : zpowers x = ⊤ := eq_top_iff.mpr fun ⟨_, k, rfl⟩ _ ↦ ⟨k, Subtype.ext rfl⟩
  rw [frattini, Order.radical, mem_iInf]
  intro M
  rw [mem_iInf]
  intro hM
  by_contra hx2M
  have hxM : x ∉ M := fun h ↦ hM.1 (top_unique (htop ▸ zpowers_le.mpr h))
  have hMbot : M = ⊥ := eq_bot_iff.mpr fun y hy ↦ by
    rcases (mem_zpowers_iff_of_pow_four_eq_one hx4).mp (htop.symm ▸ mem_top y) with
      rfl | rfl | rfl | rfl
    · exact mem_bot.mpr rfl
    · exact absurd hy hxM
    · exact absurd hy hx2M
    · have hxinv : x = (x ^ 3)⁻¹ :=
        eq_inv_of_mul_eq_one_left ((by group : x * x ^ 3 = x ^ 4).trans hx4)
      exact absurd (hxinv ▸ M.inv_mem hy) hxM
  let K : Subgroup (zpowers g) := zpowers (x ^ 2)
  have hbot_lt_K : M < K := by
    rw [hMbot, bot_lt_iff_ne_bot]
    exact zpowers_ne_bot.mpr hx2
  obtain ⟨m, hm⟩ := mem_zpowers_iff.mp (hM.2 K hbot_lt_K ▸ mem_top x)
  have hx2_self : (x ^ 2) ^ 2 = 1 := (by group : (x ^ 2) ^ 2 = x ^ 4).trans hx4
  have hx2_eq_one : x ^ 2 = 1 := by
    calc x ^ 2 = ((x ^ 2) ^ m) ^ 2 := by rw [hm]
      _ = ((x ^ 2) ^ 2) ^ m := by group
      _ = 1 := by rw [hx2_self, one_zpow]
  exact hx2 hx2_eq_one

private lemma map_frattini_zpowers_eq_zpowers_sq_of_pow_four_eq_one {G : Type*} [Group G] {g : G}
    (h4 : g ^ 4 = 1) (h2 : g ^ 2 ≠ 1) :
    (frattini (zpowers g)).map (zpowers g).subtype = zpowers (g ^ 2) := by
  refine le_antisymm ?_
    (zpowers_le.mpr ⟨⟨g ^ 2, pow_mem (mem_zpowers g) 2⟩,
      sq_mem_frattini_zpowers_of_pow_four_eq_one h4 h2, rfl⟩)
  have hle : zpowers (g ^ 2) ≤ zpowers g := zpowers_le.mpr (pow_mem (mem_zpowers g) 2)
  let M : Subgroup (zpowers g) := (zpowers (g ^ 2)).subgroupOf (zpowers g)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hord_g : orderOf g = 4 :=
    orderOf_eq_prime_pow (p := 2) (n := 1) (by simpa only [pow_one] using h2) h4
  have hord_g2 : orderOf (g ^ 2) = 2 :=
    orderOf_eq_prime ((by group : (g ^ 2) ^ 2 = g ^ 4).trans h4) h2
  have hcG : Nat.card (zpowers g) = 2 * 2 := (Nat.card_zpowers g).trans hord_g
  have hcM : Nat.card M = 2 :=
    (Nat.card_congr (subgroupOfEquivOfLe hle).toEquiv).trans ((Nat.card_zpowers _).trans hord_g2)
  have hM_coatom : IsCoatom M :=
    isCoatom_of_card_and_group_card Nat.prime_two hcM hcG (by norm_num)
  calc (frattini (zpowers g)).map (zpowers g).subtype
      ≤ M.map (zpowers g).subtype := map_mono (frattini_le_coatom hM_coatom)
    _ = zpowers (g ^ 2) := map_subgroupOf_eq_of_le hle

private lemma zpowers_sq_le_frattini_of_normal {G : Type*} [Group G] [Finite G] {g : G}
    [(zpowers g).Normal] (h4 : g ^ 4 = 1) (h2 : g ^ 2 ≠ 1) :
    zpowers (g ^ 2) ≤ frattini G :=
  (map_frattini_zpowers_eq_zpowers_sq_of_pow_four_eq_one h4 h2).symm.le.trans
    (map_frattini_le_frattini_of_normal (zpowers g))

private lemma isCoatom_stabilizer_perm_fin_four (i : Fin 4) :
    IsCoatom (MulAction.stabilizer (Equiv.Perm (Fin 4)) i) := by
  refine ⟨fun htop ↦ ?_, fun K hK ↦ ?_⟩
  · have hmem : finRotate 4 ∈ MulAction.stabilizer (Equiv.Perm (Fin 4)) i := htop ▸ mem_top _
    have hi : finRotate 4 i = i := MulAction.mem_stabilizer_iff.mp hmem
    fin_cases i <;> exact absurd hi (by decide)
  · obtain ⟨σ, hσK, hσ⟩ := exists_mem_notMem_of_lt hK
    have hσi : σ i ≠ i := MulAction.mem_stabilizer_iff.not.mp hσ
    rw [eq_top_iff]
    intro τ _
    by_cases hτ : τ i = i
    · exact hK.le (MulAction.mem_stabilizer_iff.mpr hτ)
    · let π : Equiv.Perm (Fin 4) := Equiv.swap (σ i) (τ i)
      have hπ_stab : π ∈ MulAction.stabilizer (Equiv.Perm (Fin 4)) i :=
        MulAction.mem_stabilizer_iff.mpr (Equiv.swap_apply_of_ne_of_ne hσi.symm (Ne.symm hτ))
      have hrem : (π * σ)⁻¹ * τ ∈ MulAction.stabilizer (Equiv.Perm (Fin 4)) i := by
        rw [MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def, Equiv.Perm.mul_apply,
          Equiv.Perm.inv_def, Equiv.symm_apply_eq, Equiv.Perm.mul_apply]
        exact (Equiv.swap_apply_left (σ i) (τ i)).symm
      have hτ_eq : τ = (π * σ) * ((π * σ)⁻¹ * τ) := by group
      rw [hτ_eq]
      exact K.mul_mem (K.mul_mem (hK.le hπ_stab) hσK) (hK.le hrem)

/-- The Frattini subgroup of the symmetric group `Equiv.Perm (Fin 4)` is trivial. -/
@[simp]
theorem frattini_perm_fin_four_eq_bot :
    frattini (Equiv.Perm (Fin 4)) = ⊥ := by
  rw [eq_bot_iff]
  intro σ hσ
  rw [mem_bot]
  ext i
  have hi : σ ∈ MulAction.stabilizer (Equiv.Perm (Fin 4)) i :=
    frattini_le_coatom (isCoatom_stabilizer_perm_fin_four i) hσ
  have hi' : σ i = i := MulAction.mem_stabilizer_iff.mp hi
  simp [hi']

/-- The cyclic subgroup $H = \langle \mathrm{finRotate}(4) \rangle$ of order $4$ is not normal in
`Equiv.Perm (Fin 4)`. -/
theorem not_normal_zpowers_finRotate_four :
    ¬ (zpowers (finRotate 4 : Equiv.Perm (Fin 4))).Normal := by
  intro hN
  have h4 : (finRotate 4 : Equiv.Perm (Fin 4)) ^ 4 = 1 := by
    ext x
    fin_cases x <;> decide
  have hmem : Equiv.swap 0 1 * finRotate 4 * (Equiv.swap 0 1)⁻¹ ∈
      zpowers (finRotate 4 : Equiv.Perm (Fin 4)) :=
    hN.conj_mem _ (mem_zpowers _) (Equiv.swap 0 1)
  rcases (mem_zpowers_iff_of_pow_four_eq_one h4).mp hmem with h | h | h | h <;>
    exact absurd h (by decide)

/-- The square of `finRotate 4` is nontrivial in `Equiv.Perm (Fin 4)`. -/
theorem finRotate_four_sq_ne_one :
    (finRotate 4 ^ 2 : Equiv.Perm (Fin 4)) ≠ 1 := by
  intro h
  have eval0 : (finRotate 4 ^ 2) (0 : Fin 4) = 0 := Equiv.ext_iff.mp h 0
  revert eval0
  decide

/-- The cyclic subgroup generated by $\mathrm{finRotate}(4)^2 = (0\,2)(1\,3)$ in
`Equiv.Perm (Fin 4)` is nontrivial. -/
theorem zpowers_finRotate_four_sq_ne_bot :
    zpowers (finRotate 4 ^ 2 : Equiv.Perm (Fin 4)) ≠ ⊥ :=
  zpowers_ne_bot.mpr finRotate_four_sq_ne_one

/-- For the cyclic subgroup $H = \langle (0\,1\,2\,3) \rangle \le S_4$, the image of $\Phi(H)$ in
$S_4$ equals $\langle \mathrm{finRotate}(4)^2 \rangle = \langle (0\,2)(1\,3) \rangle$. -/
theorem map_frattini_zpowers_finRotate_four_eq :
    (frattini (zpowers (finRotate 4 : Equiv.Perm (Fin 4)))).map
      (zpowers (finRotate 4)).subtype =
    zpowers (finRotate 4 ^ 2 : Equiv.Perm (Fin 4)) := by
  have h4 : (finRotate 4 : Equiv.Perm (Fin 4)) ^ 4 = 1 := by
    ext x
    fin_cases x <;> decide
  exact map_frattini_zpowers_eq_zpowers_sq_of_pow_four_eq_one h4 finRotate_four_sq_ne_one

/-- For the cyclic subgroup $H = \langle (0\,1\,2\,3) \rangle \le S_4$, the involution
$(0\,2)(1\,3) = \mathrm{finRotate}(4)^2$ belongs to $\Phi(H)$. -/
theorem finRotate_four_sq_mem_map_frattini_zpowers :
    (finRotate 4 ^ 2 : Equiv.Perm (Fin 4)) ∈
      (frattini (zpowers (finRotate 4))).map (zpowers (finRotate 4)).subtype :=
  map_frattini_zpowers_finRotate_four_eq.symm ▸ mem_zpowers _

/-- The non-normal cyclic subgroup $H = \langle \mathrm{finRotate}(4) \rangle \le S_4$ fails
$\Phi(H) \le \Phi(S_4)$, showing that normality is essential in
`PaperLib.Subgroup.map_frattini_le_frattini_of_normal`. -/
theorem not_map_frattini_zpowers_finRotate_four_le_frattini :
    ¬ (frattini (zpowers (finRotate 4))).map (zpowers (finRotate 4)).subtype ≤
      frattini (Equiv.Perm (Fin 4)) := by
  intro hle
  have hmem := hle finRotate_four_sq_mem_map_frattini_zpowers
  rw [frattini_perm_fin_four_eq_bot, mem_bot] at hmem
  exact finRotate_four_sq_ne_one hmem

/-- There exists a subgroup $H \le S_4$ whose Frattini subgroup does not map into $\Phi(S_4)$. -/
theorem exists_not_map_frattini_le_frattini_perm_fin_four :
    ∃ H : Subgroup (Equiv.Perm (Fin 4)),
      ¬ (frattini H).map H.subtype ≤ frattini (Equiv.Perm (Fin 4)) :=
  ⟨zpowers (finRotate 4), not_map_frattini_zpowers_finRotate_four_le_frattini⟩

end PermFinFourSharpness

/-! ### Non-splitting of subgroups contained in the Frattini subgroup -/

section NonSplitting

variable {G : Type*} [Group G] [IsCoatomic (Subgroup G)] {N K : Subgroup G}

/-- When `Subgroup G` is coatomic and $N \le \Phi(G)$, any supplement $K$ of $N$ in $G$
($N \vee K = G$) equals the whole group $G$. -/
theorem eq_top_of_le_frattini_of_sup_eq_top (hN : N ≤ frattini G) (hsup : N ⊔ K = ⊤) :
    K = ⊤ := by
  refine frattini_nongenerating (eq_top_iff.mpr ?_)
  calc (⊤ : Subgroup G) = K ⊔ N := by rw [sup_comm, hsup]
    _ ≤ K ⊔ frattini G := sup_le_sup_left hN K

/-- When `Subgroup G` is coatomic and $N \le \Phi(G)$ admits a local complement $K$ in $\top$
($N \cap K = \bot$ and $N \vee K = \top$), necessarily $K = \top$ and $N = \bot$. -/
theorem IsLocalComplement.eq_top_and_eq_bot_of_le_frattini (h : N.IsLocalComplement K ⊤)
    (hN : N ≤ frattini G) :
    K = ⊤ ∧ N = ⊥ := by
  have hK : K = ⊤ := eq_top_of_le_frattini_of_sup_eq_top hN h.sup_eq
  refine ⟨hK, ?_⟩
  have hinf := h.inf_eq_bot
  rwa [hK, inf_top_eq] at hinf

/-- When `Subgroup G` is coatomic and $N \le \Phi(G)$ admits a group-theoretic complement $K$ in
$G$, necessarily $K = \top$ and $N = \bot$. -/
theorem IsComplement'.eq_top_and_eq_bot_of_le_frattini (h : N.IsComplement' K)
    (hN : N ≤ frattini G) :
    K = ⊤ ∧ N = ⊥ := by
  have hK : K = ⊤ := eq_top_of_le_frattini_of_sup_eq_top hN h.sup_eq_top
  refine ⟨hK, ?_⟩
  have hinf : N ⊓ K = ⊥ := disjoint_iff.mp h.disjoint
  rwa [hK, inf_top_eq] at hinf

end NonSplitting

/-! ### Minimal normal subgroup complementation dichotomy -/

section MinimalNormalSplitting

variable {G : Type*} [Group G]

/-- If $A \trianglelefteq G$ is an abelian normal subgroup and $K \le G$ satisfies $A \vee K = G$,
then the intersection $A \cap K$ is normal in $G$. -/
theorem normal_inf_of_normal_comm_of_sup_eq_top {A K : Subgroup G} [A.Normal]
    [IsMulCommutative A] (hAK : A ⊔ K = ⊤) :
    (A ⊓ K).Normal := by
  refine ⟨fun x hx g ↦ ?_⟩
  have hmul : (A : Set G) * (K : Set G) = Set.univ := by rw [← normal_mul, hAK, coe_top]
  obtain ⟨a, ha, k, hk, rfl⟩ := Set.mem_mul.mp (hmul ▸ Set.mem_univ g)
  have hkx : k * x * k⁻¹ ∈ A ⊓ K :=
    ⟨‹A.Normal›.conj_mem x hx.1 k, K.mul_mem (K.mul_mem hk hx.2) (K.inv_mem hk)⟩
  have heq : a * k * x * (a * k)⁻¹ = k * x * k⁻¹ := by
    calc a * k * x * (a * k)⁻¹ = a * (k * x * k⁻¹) * a⁻¹ := by group
      _ = k * x * k⁻¹ := by rw [setLike_mul_comm ha hkx.1, mul_inv_cancel_right]
  exact heq ▸ hkx

/-- **Minimal normal subgroup complementation dichotomy.** Let $G$ be a group with coatomic
subgroup lattice and let $N$ be an abelian minimal normal subgroup of $G$. The following four
conditions are equivalent:
1. $N \not\le \Phi(G)$;
2. $N \cap \Phi(G) = \bot$;
3. there exists a maximal proper subgroup $M < G$ complementing $N$ in $G$;
4. $N$ admits a complement in $G$. -/
theorem IsMinimalNormal.complement_frattini_tfae [IsCoatomic (Subgroup G)] {N : Subgroup G}
    (hN : IsMinimalNormal N) [IsMulCommutative N] :
    List.TFAE [
      ¬ N ≤ frattini G,
      N ⊓ frattini G = ⊥,
      ∃ M : Subgroup G, IsCoatom M ∧ N.IsComplement' M,
      ∃ K : Subgroup G, N.IsComplement' K] := by
  have : N.Normal := hN.normal
  tfae_have 1 → 2 := fun hnot ↦ by
    rcases hN.eq_bot_or_eq_self (K := N ⊓ frattini G) inferInstance inf_le_left with hbot | hself
    · exact hbot
    · exact absurd (inf_eq_left.mp hself) hnot
  tfae_have 2 → 1 := fun hbot hle ↦
    hN.ne_bot ((inf_eq_left.mpr hle).symm.trans hbot)
  tfae_have 1 → 3 := fun hnot ↦ by
    have hex : ∃ M : Subgroup G, IsCoatom M ∧ ¬ N ≤ M := by
      by_contra! hall
      exact hnot (le_iInf₂ hall)
    obtain ⟨M, hM, hNM⟩ := hex
    have hsup : N ⊔ M = ⊤ :=
      hM.2 (N ⊔ M) (lt_of_le_of_ne le_sup_right fun h ↦ hNM (h ▸ le_sup_left))
    have hnorm : (N ⊓ M).Normal := normal_inf_of_normal_comm_of_sup_eq_top hsup
    have hinf : N ⊓ M = ⊥ :=
      (hN.eq_bot_or_eq_self hnorm inf_le_left).resolve_right fun h ↦ hNM (inf_eq_left.mp h)
    exact ⟨M, hM, isLocalComplement_top_iff.mp ⟨hinf, hsup⟩⟩
  tfae_have 3 → 4 := fun ⟨M, _, hM⟩ ↦ ⟨M, hM⟩
  tfae_have 4 → 1 := fun ⟨K, hK⟩ hle ↦
    hN.ne_bot (IsComplement'.eq_top_and_eq_bot_of_le_frattini hK hle).2
  tfae_finish

/-- For any minimal normal subgroup $N$ of $G$, $N \cap \Phi(G) = \bot$ if and only if
$N \not\le \Phi(G)$. -/
theorem IsMinimalNormal.inf_frattini_eq_bot_iff_not_le_frattini {N : Subgroup G}
    (hN : IsMinimalNormal N) :
    N ⊓ frattini G = ⊥ ↔ ¬ N ≤ frattini G := by
  have : N.Normal := hN.normal
  refine ⟨fun hbot hle ↦ hN.ne_bot ((inf_eq_left.mpr hle).symm.trans hbot), fun hnot ↦ ?_⟩
  rcases hN.eq_bot_or_eq_self (K := N ⊓ frattini G) inferInstance inf_le_left with hbot | hself
  · exact hbot
  · exact absurd (inf_eq_left.mp hself) hnot

/-- An abelian minimal normal subgroup $N$ of a group $G$ with coatomic subgroup lattice admits a
maximal subgroup as complement if and only if $N \not\le \Phi(G)$. -/
theorem IsMinimalNormal.exists_isCoatom_and_isComplement'_iff_not_le_frattini
    [IsCoatomic (Subgroup G)] {N : Subgroup G} (hN : IsMinimalNormal N) [IsMulCommutative N] :
    (∃ M : Subgroup G, IsCoatom M ∧ N.IsComplement' M) ↔ ¬ N ≤ frattini G :=
  (IsMinimalNormal.complement_frattini_tfae hN).out 3 1

/-- An abelian minimal normal subgroup $N$ of a group $G$ with coatomic subgroup lattice admits a
complement in $G$ if and only if $N \not\le \Phi(G)$. -/
theorem IsMinimalNormal.exists_isComplement'_iff_not_le_frattini [IsCoatomic (Subgroup G)]
    {N : Subgroup G} (hN : IsMinimalNormal N) [IsMulCommutative N] :
    (∃ K : Subgroup G, N.IsComplement' K) ↔ ¬ N ≤ frattini G :=
  (IsMinimalNormal.complement_frattini_tfae hN).out 4 1

/-- An abelian minimal normal subgroup $N$ of a group $G$ with coatomic subgroup lattice admits a
complement in $G$ if and only if $N \cap \Phi(G) = \bot$. -/
theorem IsMinimalNormal.exists_isComplement'_iff_inf_frattini_eq_bot [IsCoatomic (Subgroup G)]
    {N : Subgroup G} (hN : IsMinimalNormal N) [IsMulCommutative N] :
    (∃ K : Subgroup G, N.IsComplement' K) ↔ N ⊓ frattini G = ⊥ :=
  (IsMinimalNormal.complement_frattini_tfae hN).out 4 2

/-- In a solvable group $G$ with coatomic subgroup lattice, a minimal normal subgroup $N$ admits a
complement in $G$ if and only if $N \not\le \Phi(G)$. -/
theorem IsMinimalNormal.exists_isComplement'_iff_not_le_frattini_of_isSolvable
    [IsCoatomic (Subgroup G)] [Group.IsSolvable G] {N : Subgroup G} (hN : IsMinimalNormal N) :
    (∃ K : Subgroup G, N.IsComplement' K) ↔ ¬ N ≤ frattini G := by
  have : IsMulCommutative N := hN.isMulCommutative_of_isSolvable
  exact IsMinimalNormal.exists_isComplement'_iff_not_le_frattini hN

end MinimalNormalSplitting

/-! ### Gaschütz's abelian Frattini-free complementation theorem -/

section GaschutzAbelianSplitting

variable {G : Type*} [Group G]

/-- **Gaschütz's minimal supplement intersection bound.** Suppose strict inclusion on `Subgroup G`
is well-founded and `Subgroup K` is coatomic for every $K \le G$. For every abelian normal subgroup
$A \trianglelefteq G$, there exists a supplement $K \le G$ ($A \vee K = \top$) such that
$A \cap K \trianglelefteq G$ and $A \cap K \le A \cap \Phi(G)$. -/
theorem exists_sup_eq_top_and_normal_inf_and_inf_le_frattini [WellFoundedLT (Subgroup G)]
    (hcoat : ∀ K : Subgroup G, IsCoatomic (Subgroup K)) {A : Subgroup G} [A.Normal]
    [IsMulCommutative A] :
    ∃ K : Subgroup G, A ⊔ K = ⊤ ∧ (A ⊓ K).Normal ∧ A ⊓ K ≤ A ⊓ frattini G := by
  obtain ⟨K, hAK, hmin⟩ := wellFounded_lt.has_min {L : Subgroup G | A ⊔ L = ⊤} ⟨⊤, sup_top_eq A⟩
  have hnorm : (A ⊓ K).Normal := normal_inf_of_normal_comm_of_sup_eq_top hAK
  have hsub : (A ⊓ K).subgroupOf K ≤ frattini K := by
    rw [frattini, Order.radical]
    refine le_iInf₂ fun M hM ↦ ?_
    by_contra hnot
    have hsupM : M ⊔ (A ⊓ K).subgroupOf K = ⊤ :=
      hM.2 _ (lt_of_le_of_ne le_sup_left fun h ↦ hnot (h ▸ le_sup_right))
    have hmap : M.map K.subtype ⊔ (A ⊓ K) = K := by
      have hm := congrArg (map K.subtype) hsupM
      rwa [_root_.Subgroup.map_sup, map_subgroupOf_eq_of_le inf_le_right,
        _root_.Subgroup.map_top, range_subtype] at hm
    have hsupAM : A ⊔ M.map K.subtype = ⊤ := by
      calc A ⊔ M.map K.subtype = A ⊔ (A ⊓ K) ⊔ M.map K.subtype := by rw [sup_inf_self]
        _ = A ⊔ (M.map K.subtype ⊔ (A ⊓ K)) := by ac_rfl
        _ = A ⊔ K := by rw [hmap]
        _ = ⊤ := hAK
    have hltK : M.map K.subtype < K := by
      refine lt_of_le_of_ne (map_subtype_le M) fun heq ↦ hM.1 ?_
      have hc := congrArg (comap K.subtype) heq
      rwa [comap_map_eq_self_of_injective K.subtype_injective, comap_subtype,
        subgroupOf_self] at hc
    exact hmin (M.map K.subtype) hsupAM hltK
  have : IsCoatomic (Subgroup K) := hcoat K
  have hle : A ⊓ K ≤ frattini G :=
    le_frattini_of_normal_of_subgroupOf_le_frattini inf_le_right hsub
  exact ⟨K, hAK, hnorm, le_inf inf_le_left hle⟩

/-- Finite-group specialization of Gaschütz's minimal supplement intersection bound. -/
theorem exists_sup_eq_top_and_normal_inf_and_inf_le_frattini_of_finite [Finite G]
    {A : Subgroup G} [A.Normal] [IsMulCommutative A] :
    ∃ K : Subgroup G, A ⊔ K = ⊤ ∧ (A ⊓ K).Normal ∧ A ⊓ K ≤ A ⊓ frattini G :=
  exists_sup_eq_top_and_normal_inf_and_inf_le_frattini fun _ ↦ inferInstance

/-- **Gaschütz's abelian Frattini-free complementation theorem** (well-founded coatomic form). If
strict inclusion on `Subgroup G` is well-founded and `Subgroup K` is coatomic for every $K \le G$,
then every abelian normal subgroup $A \trianglelefteq G$ satisfying $A \cap \Phi(G) = \bot$ admits
a complement in $G$. -/
theorem exists_isComplement'_of_inf_frattini_eq_bot_of_wellFoundedLT [WellFoundedLT (Subgroup G)]
    (hcoat : ∀ K : Subgroup G, IsCoatomic (Subgroup K)) {A : Subgroup G} [A.Normal]
    [IsMulCommutative A] (hA : A ⊓ frattini G = ⊥) :
    ∃ K : Subgroup G, A.IsComplement' K := by
  obtain ⟨K, hsup, _, hle⟩ := exists_sup_eq_top_and_normal_inf_and_inf_le_frattini hcoat (A := A)
  rw [hA, le_bot_iff] at hle
  exact ⟨K, isLocalComplement_top_iff.mp ⟨hle, hsup⟩⟩

/-- **Gaschütz's abelian Frattini-free complementation theorem** for finite groups: every abelian
normal subgroup $A \trianglelefteq G$ with $A \cap \Phi(G) = \bot$ admits a complement in $G$. -/
theorem exists_isComplement'_of_inf_frattini_eq_bot [Finite G] {A : Subgroup G} [A.Normal]
    [IsMulCommutative A] (hA : A ⊓ frattini G = ⊥) :
    ∃ K : Subgroup G, A.IsComplement' K :=
  exists_isComplement'_of_inf_frattini_eq_bot_of_wellFoundedLT (fun _ ↦ inferInstance) hA

/-- In a group $G$ with well-founded subgroup lattice, coatomic subgroup lattices on all subgroups,
and trivial Frattini subgroup $\Phi(G) = \bot$, every abelian normal subgroup admits a complement
in $G$. -/
theorem exists_isComplement'_of_frattini_eq_bot_of_wellFoundedLT [WellFoundedLT (Subgroup G)]
    (hcoat : ∀ K : Subgroup G, IsCoatomic (Subgroup K)) (hΦ : frattini G = ⊥)
    (A : Subgroup G) [A.Normal] [IsMulCommutative A] :
    ∃ K : Subgroup G, A.IsComplement' K :=
  exists_isComplement'_of_inf_frattini_eq_bot_of_wellFoundedLT hcoat (by simp [hΦ])

/-- In a finite Frattini-free group ($\Phi(G) = \bot$), every abelian normal subgroup admits a
complement in $G$. -/
theorem exists_isComplement'_of_frattini_eq_bot [Finite G] (hΦ : frattini G = ⊥)
    (A : Subgroup G) [A.Normal] [IsMulCommutative A] :
    ∃ K : Subgroup G, A.IsComplement' K :=
  exists_isComplement'_of_inf_frattini_eq_bot (by simp [hΦ])

/-- **Gaschütz's normal direct-factor decomposition** (well-founded coatomic form). Let $N \le A$
be normal subgroups of $G$ with $A$ abelian and $N \cap \Phi(G) = \bot$. Under well-foundedness of
`Subgroup G` and coatomicity of `Subgroup K` for every $K \le G$, there exists a normal subgroup
$C \trianglelefteq G$ that is a local complement of $N$ in $A$ ($N \cap C = \bot$ and
$N \vee C = A$, in particular $C \le A$). -/
theorem exists_normal_isLocalComplement_of_inf_frattini_eq_bot_of_wellFoundedLT
    [WellFoundedLT (Subgroup G)] (hcoat : ∀ K : Subgroup G, IsCoatomic (Subgroup K))
    {N A : Subgroup G} [N.Normal] [A.Normal] [IsMulCommutative A]
    (hNA : N ≤ A) (hN : N ⊓ frattini G = ⊥) :
    ∃ C : Subgroup G, C.Normal ∧ N.IsLocalComplement C A := by
  have : IsMulCommutative N := isMulCommutative_anti hNA
  obtain ⟨K, hK⟩ := exists_isComplement'_of_inf_frattini_eq_bot_of_wellFoundedLT hcoat hN
  refine ⟨K ⊓ A, ?_, hK.isLocalComplement_inf hNA⟩
  have hAK : A ⊔ K = ⊤ := eq_top_iff.mpr (hK.sup_eq_top ▸ sup_le_sup_right hNA K)
  simpa only [inf_comm] using normal_inf_of_normal_comm_of_sup_eq_top hAK

/-- **Gaschütz's normal direct-factor decomposition** for finite groups: if $N \le A$ are normal
subgroups of a finite group $G$ with $A$ abelian and $N \cap \Phi(G) = \bot$, then $N$ admits a
$G$-normal local complement $C \trianglelefteq G$ inside $A$. -/
theorem exists_normal_isLocalComplement_of_inf_frattini_eq_bot [Finite G]
    {N A : Subgroup G} [N.Normal] [A.Normal] [IsMulCommutative A]
    (hNA : N ≤ A) (hN : N ⊓ frattini G = ⊥) :
    ∃ C : Subgroup G, C.Normal ∧ N.IsLocalComplement C A :=
  exists_normal_isLocalComplement_of_inf_frattini_eq_bot_of_wellFoundedLT
    (fun _ ↦ inferInstance) hNA hN

end GaschutzAbelianSplitting

/-! ### Sharpness and active splitting witnesses -/

section Witnesses

/-- On `Equiv.Perm (Fin 3)`, the abelian minimal normal subgroup $A_3 \trianglelefteq S_3$ admits a
maximal proper subgroup of $S_3$ as a complement. -/
theorem exists_isCoatom_and_isComplement'_alternatingGroup_fin_three :
    ∃ M : Subgroup (Equiv.Perm (Fin 3)),
      IsCoatom M ∧ (alternatingGroup (Fin 3)).IsComplement' M := by
  have hsolv : Group.IsSolvable (Equiv.Perm (Fin 3)) :=
    Equiv.Perm.isSolvable (by simp)
  have hmin : IsMinimalNormal (alternatingGroup (Fin 3)) :=
    isMinimalNormal_alternatingGroup_fin_three
  have : IsMulCommutative (alternatingGroup (Fin 3)) := hmin.isMulCommutative_of_isSolvable
  refine (IsMinimalNormal.exists_isCoatom_and_isComplement'_iff_not_le_frattini hmin).mpr ?_
  intro hle
  let M : Subgroup (Equiv.Perm (Fin 3)) := zpowers (Equiv.swap 0 1)
  have hM : IsCoatom M := isCoatom_of_card_and_group_card Nat.prime_three
    ((Nat.card_zpowers _).trans (Equiv.Perm.IsSwap.orderOf ⟨0, 1, by decide, rfl⟩))
    (by rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl) (by norm_num)
  have hc_mem_M : finRotate 3 ∈ M :=
    frattini_le_coatom hM (hle (Equiv.Perm.finRotate_bit1_mem_alternatingGroup (n := 1)))
  rcases (mem_zpowers_iff_of_pow_four_eq_one (by decide)).mp hc_mem_M with h | h | h | h <;>
    exact absurd h (by decide)

/-- The minimal normal subgroup $A_3 \trianglelefteq S_3$ is not contained in $\Phi(S_3)$. -/
theorem not_alternatingGroup_fin_three_le_frattini :
    ¬ (alternatingGroup (Fin 3) : Subgroup (Equiv.Perm (Fin 3))) ≤
      frattini (Equiv.Perm (Fin 3)) := by
  have hsolv : Group.IsSolvable (Equiv.Perm (Fin 3)) := Equiv.Perm.isSolvable (by simp)
  have hmin : IsMinimalNormal (alternatingGroup (Fin 3)) :=
    isMinimalNormal_alternatingGroup_fin_three
  have : IsMulCommutative (alternatingGroup (Fin 3)) := hmin.isMulCommutative_of_isSolvable
  exact (IsMinimalNormal.exists_isCoatom_and_isComplement'_iff_not_le_frattini hmin).mp
    exists_isCoatom_and_isComplement'_alternatingGroup_fin_three

/-- In `Multiplicative (ZMod 4)`, intersecting `⊤` with the Frattini subgroup yields the subgroup
of order $2$ generated by `Multiplicative.ofAdd 2`. -/
theorem top_inf_frattini_multiplicative_zmod_four_eq :
    (⊤ : Subgroup (Multiplicative (ZMod 4))) ⊓ frattini (Multiplicative (ZMod 4)) =
      zpowers (Multiplicative.ofAdd (2 : ZMod 4)) := by
  rw [top_inf_eq, _root_.frattini_multiplicative_zmod_four]

/-- **Sharpness of `A ⊓ frattini G = ⊥` (non-necessity for general abelian normal subgroups).**
In `Multiplicative (ZMod 4)`, the abelian normal subgroup `⊤` admits the complement `⊥` even though
`⊤ ⊓ frattini (Multiplicative (ZMod 4)) ≠ ⊥`. -/
theorem isComplement'_top_bot_and_inf_frattini_ne_bot_multiplicative_zmod_four :
    (⊤ : Subgroup (Multiplicative (ZMod 4))).IsComplement' ⊥ ∧
      (⊤ : Subgroup (Multiplicative (ZMod 4))) ⊓ frattini (Multiplicative (ZMod 4)) ≠ ⊥ := by
  refine ⟨isComplement'_top_bot, ?_⟩
  rw [top_inf_frattini_multiplicative_zmod_four_eq]
  exact zpowers_ne_bot.mpr (by decide)

private lemma zpowers_a_one_eq_quaternionRotations_two :
    zpowers (QuaternionGroup.a 1 : QuaternionGroup 2) = TauCeti.quaternionRotations 2 := by
  ext g
  rw [mem_zpowers_iff, TauCeti.mem_quaternionRotations_iff]
  constructor
  · rintro ⟨k, rfl⟩
    have h4 : (QuaternionGroup.a 1 : QuaternionGroup 2) ^ 4 = 1 :=
      QuaternionGroup.a_one_pow_n (n := 2)
    exact ⟨(k % 4).toNat, by rw [zpow_eq_pow_emod_four h4 k, QuaternionGroup.a_one_pow]⟩
  · rintro ⟨i, rfl⟩
    refine ⟨(i.val : ℤ), ?_⟩
    rw [zpow_natCast, QuaternionGroup.a_one_pow, ZMod.natCast_zmod_val]

private lemma isCoatom_zpowers_xa_zero_quaternionGroup_two :
    IsCoatom (zpowers (QuaternionGroup.xa 0 : QuaternionGroup 2)) :=
  isCoatom_of_card_and_group_card Nat.prime_two
    ((Nat.card_zpowers _).trans (QuaternionGroup.orderOf_xa 0))
    (by rw [Nat.card_eq_fintype_card, QuaternionGroup.card]) (by norm_num)

/-- In the quaternion group $Q_8$, the cyclic subgroup $A = \langle a(1) \rangle$ has order $4$. -/
theorem card_zpowers_a_one_quaternionGroup_two :
    Nat.card (zpowers (QuaternionGroup.a 1 : QuaternionGroup 2)) = 4 := by
  rw [Nat.card_zpowers, QuaternionGroup.orderOf_a_one]

/-- In the quaternion group $Q_8$, the cyclic subgroup $A = \langle a(1) \rangle$ of order $4$ is
normal. -/
scoped instance instNormalZpowersAOneQuaternionGroupTwo :
    (zpowers (QuaternionGroup.a 1 : QuaternionGroup 2)).Normal := by
  rw [zpowers_a_one_eq_quaternionRotations_two]
  infer_instance

/-- In $Q_8$, the cyclic normal subgroup $A = \langle a(1) \rangle$ of order $4$ is not contained in
$\Phi(Q_8)$. -/
theorem not_zpowers_a_one_le_frattini_quaternionGroup_two :
    ¬ zpowers (QuaternionGroup.a 1 : QuaternionGroup 2) ≤ frattini (QuaternionGroup 2) := by
  intro hle
  have ha1K : QuaternionGroup.a 1 ∈ zpowers (QuaternionGroup.xa 0 : QuaternionGroup 2) :=
    frattini_le_coatom isCoatom_zpowers_xa_zero_quaternionGroup_two (hle (mem_zpowers _))
  rcases (mem_zpowers_iff_of_pow_four_eq_one (QuaternionGroup.xa_pow_four 0)).mp ha1K with
    h | h | h | h <;> exact absurd h (by decide)

/-- The center of the quaternion group $Q_8$ is nontrivial. -/
theorem center_quaternionGroup_two_ne_bot :
    center (QuaternionGroup 2) ≠ ⊥ := by
  rw [TauCeti.center_quaternionGroup_eq_zpowers (by decide)]
  exact zpowers_ne_bot.mpr (by decide)

/-- The Frattini subgroup of the quaternion group $Q_8$ coincides with its center $Z(Q_8)$. -/
theorem frattini_quaternionGroup_two_eq_center :
    frattini (QuaternionGroup 2) = center (QuaternionGroup 2) := by
  rw [TauCeti.center_quaternionGroup_eq_zpowers (by decide)]
  refine le_antisymm (fun g hg ↦ ?_) ?_
  · have hA_coatom : IsCoatom (zpowers (QuaternionGroup.a 1 : QuaternionGroup 2)) :=
      isCoatom_of_index_prime
        (by rw [zpowers_a_one_eq_quaternionRotations_two, TauCeti.index_quaternionRotations]
            exact Nat.prime_two)
    have hgA : g ∈ TauCeti.quaternionRotations 2 :=
      zpowers_a_one_eq_quaternionRotations_two ▸ frattini_le_coatom hA_coatom hg
    have hgK : g ∈ zpowers (QuaternionGroup.xa 0 : QuaternionGroup 2) :=
      frattini_le_coatom isCoatom_zpowers_xa_zero_quaternionGroup_two hg
    rcases (mem_zpowers_iff_of_pow_four_eq_one (QuaternionGroup.xa_pow_four 0)).mp hgK with
      rfl | rfl | rfl | rfl
    · exact one_mem _
    · exact absurd hgA (TauCeti.xa_notMem_quaternionRotations 0)
    · rw [QuaternionGroup.xa_sq]
      exact mem_zpowers _
    · have hxa3 : (QuaternionGroup.xa 0 : QuaternionGroup 2) ^ 3 = QuaternionGroup.xa 2 := by
        decide
      rw [hxa3] at hgA
      exact absurd hgA (TauCeti.xa_notMem_quaternionRotations 2)
  · have ha2 : (QuaternionGroup.a 1 : QuaternionGroup 2) ^ 2 = QuaternionGroup.a 2 := rfl
    exact ha2 ▸ zpowers_sq_le_frattini_of_normal (QuaternionGroup.a_one_pow_n (n := 2)) (by decide)

/-- In $Q_8$, the cyclic normal subgroup $A = \langle a(1) \rangle$ of order $4$ meets $\Phi(Q_8)$
in the center $Z(Q_8)$. -/
theorem zpowers_a_one_inf_frattini_eq_center_quaternionGroup_two :
    zpowers (QuaternionGroup.a 1 : QuaternionGroup 2) ⊓ frattini (QuaternionGroup 2) =
      center (QuaternionGroup 2) := by
  rw [frattini_quaternionGroup_two_eq_center, inf_eq_right,
    TauCeti.center_quaternionGroup_eq_zpowers (by decide), zpowers_le]
  exact ⟨2, by decide⟩

/-- In $Q_8$, the cyclic normal subgroup $A = \langle a(1) \rangle$ satisfies
$A \cap \Phi(Q_8) \ne \bot$. -/
theorem zpowers_a_one_inf_frattini_ne_bot_quaternionGroup_two :
    zpowers (QuaternionGroup.a 1 : QuaternionGroup 2) ⊓ frattini (QuaternionGroup 2) ≠ ⊥ := by
  rw [zpowers_a_one_inf_frattini_eq_center_quaternionGroup_two]
  exact center_quaternionGroup_two_ne_bot

/-- **Sharpness of `A ⊓ frattini G = ⊥` (insufficiency of `¬ A ≤ frattini G`).** In $Q_8$, the
abelian normal subgroup $A = \langle a(1) \rangle$ satisfies $A \not\le \Phi(Q_8)$, yet admits no
complement in $Q_8$. -/
theorem not_exists_isComplement'_zpowers_a_one_quaternionGroup_two :
    ¬ ∃ D : Subgroup (QuaternionGroup 2),
      (zpowers (QuaternionGroup.a 1 : QuaternionGroup 2)).IsComplement' D := by
  rw [zpowers_a_one_eq_quaternionRotations_two]
  exact TauCeti.not_exists_isComplement'_quaternionRotations 2

end Witnesses

end PaperLib.Subgroup
