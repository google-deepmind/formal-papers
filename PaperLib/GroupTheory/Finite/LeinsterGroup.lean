module

public import PaperLib.GroupTheory.LatticeNormalReflection.NormalLattice
public import Mathlib.GroupTheory.Complement

import PaperLib.GroupTheory.ElementOrderSum.Basic
import PaperLib.GroupTheory.FiniteAbelian.CyclicSubgroupProduct
import PaperLib.GroupTheory.PGroup.Frattini
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Divisors
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Leinster Groups, Abelian Quotients, and Coprime Multiplicativity

For a group $G$, let $\tau(G)$ (`Group.normalSubgroupCount G`) be the cardinality of its normal
sublattice `Subgroup.normalSublattice G`, and for finite $G$ let
$\sigma(G) = \sum_{N \trianglelefteq G} |N|$ (`Group.normalSubgroupOrderSum G`, extended by $0$ on
infinite groups). A group $G$ is a *Leinster group* (`Group.IsLeinster G`) if it is finite and
$\sigma(G) = 2|G|$.

## Main declarations

* `Group.normalSubgroupCount`, `Group.normalSubgroupOrderSum`, `Group.IsLeinster`: core definitions
  and basic congruence / finiteness / simple-group lemmas
  (`Group.normalSubgroupCount_eq_two_iff_isSimpleGroup`,
  `Group.card_lt_normalSubgroupOrderSum`, `Group.IsLeinster.not_isSimpleGroup`).
* `Subgroup.normalSublatticeProdOrderIso`, `Group.normalSubgroupCount_prod_of_coprime`,
  `Group.normalSubgroupOrderSum_prod_of_coprime`,
  `Group.normalSubgroupCount_eq_mul_of_normal_isComplement`,
  `Group.normalSubgroupOrderSum_eq_mul_of_normal_isComplement`: coprime multiplicativity of $\tau$
  and $\sigma$ for direct products and internal normal complements.
* `Group.quotient_normalSubgroupOrderSum_le`,
  `Group.isCyclic_quotient_of_normalSubgroupOrderSum_le`,
  `Group.isCyclic_abelianization_of_normalSubgroupOrderSum_le`,
  `Group.isLeinster_iff_isCyclic_and_perfect_of_isMulCommutative`: Leinster's abelian quotient
  theorem and classification of abelian Leinster groups via perfect numbers.
* `Group.even_card_odd_normalSubgroups_of_isLeinster`,
  `Group.even_normalSubgroupCount_of_isLeinster_of_odd`,
  `Group.normalSubgroupOrderSum_dihedralGroup_of_odd`,
  `Group.isLeinster_dihedralGroup_iff_perfect_of_odd`,
  `Group.not_isLeinster_dihedralGroup_of_odd_three_primes`: parity of odd-order normal subgroups,
  odd dihedral Leinster classification, and concrete witnesses
  (`Group.isLeinster_multiplicative_zmod_six`,
  `Group.isLeinster_multiplicative_zmod_twentyeight`,
  `Group.not_isLeinster_dihedralGroup_three`).

## References

* Sekhar Jyoti Baishya, *On Leinster groups of order pqrs*, arXiv:1911.04829 (2019) (source
  licensed under CC0 1.0).
-/

public section

open Subgroup

/-! ### 1. Core Definitions, Congruence API, and Simple Group Bounds -/

section CoreDefinitions

private lemma finite_normalSublattice (G : Type*) [Group G] [Finite G] :
    Finite (Subgroup.normalSublattice G) := by
  have : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G ↦ (H : Set G)) SetLike.coe_injective
  exact Subtype.finite

private def normalSublatticeCongr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Subgroup.normalSublattice G ≃o Subgroup.normalSublattice H where
  toFun N := ⟨(N : Subgroup G).map e, Subgroup.mem_normalSublattice_iff.mpr
    (Subgroup.Normal.map (Subgroup.mem_normalSublattice_iff.mp N.property)
        (e : G →* H) e.surjective)⟩
  invFun M := ⟨(M : Subgroup H).map e.symm, Subgroup.mem_normalSublattice_iff.mpr
    (Subgroup.Normal.map (Subgroup.mem_normalSublattice_iff.mp M.property)
      (e.symm : H →* G) e.symm.surjective)⟩
  left_inv N := by
    ext x
    simp [Subgroup.mem_map]
  right_inv M := by
    ext y
    simp [Subgroup.mem_map]
  map_rel_iff' {N₁ N₂} := by
    constructor
    · intro h x hx
      have hx' : e x ∈ (N₂ : Subgroup G).map (e : G →* H) := h ⟨x, hx, rfl⟩
      rcases hx' with ⟨y, hy, hyx⟩
      exact e.injective hyx ▸ hy
    · intro h y hy
      rcases hy with ⟨x, hx, rfl⟩
      exact ⟨x, h hx, rfl⟩

private lemma coe_normalSublatticeCongr {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (N : Subgroup.normalSublattice G) :
    ((normalSublatticeCongr e N : Subgroup.normalSublattice H) : Subgroup H) =
      (N : Subgroup G).map e := rfl

private lemma card_normalSublatticeCongr {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (N : Subgroup.normalSublattice G) :
    Nat.card ↥((normalSublatticeCongr e N : Subgroup.normalSublattice H) : Subgroup H) =
      Nat.card ↥(N : Subgroup G) := by
  rw [coe_normalSublatticeCongr]
  exact Nat.card_congr (e.subgroupMap (N : Subgroup G)).symm.toEquiv

end CoreDefinitions

namespace Group

section BasicAPI

/-- The number $\tau(G)$ of normal subgroups of a group $G$. -/
@[expose] noncomputable def normalSubgroupCount (G : Type*) [Group G] : ℕ :=
  Nat.card (Subgroup.normalSublattice G)

/-- Definitional formula for `Group.normalSubgroupCount`. -/
lemma normalSubgroupCount_def (G : Type*) [Group G] :
    normalSubgroupCount G = Nat.card (Subgroup.normalSublattice G) := by rfl

/-- Isomorphic groups have the same number of normal subgroups. -/
theorem normalSubgroupCount_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    normalSubgroupCount G = normalSubgroupCount H :=
  Nat.card_congr (normalSublatticeCongr e).toEquiv

/-- The sum $\sigma(G) = \sum_{N \trianglelefteq G} |N|$ of the orders of normal subgroups of a
finite group $G$, equal to $0$ on all infinite groups. -/
@[expose] noncomputable def normalSubgroupOrderSum (G : Type*) [Group G] : ℕ :=
  @dite ℕ (Finite G) (Classical.propDecidable (Finite G))
    (fun _ ↦
      have : Finite (Subgroup G) :=
        Finite.of_injective (fun H : Subgroup G ↦ (H : Set G)) SetLike.coe_injective
      have : Finite (Subgroup.normalSublattice G) := Subtype.finite
      let _ := Fintype.ofFinite (Subgroup.normalSublattice G)
      ∑ N : Subgroup.normalSublattice G, Nat.card (N : Subgroup G))
    (fun _ ↦ 0)

/-- Definitional formula for `Group.normalSubgroupOrderSum`. -/
lemma normalSubgroupOrderSum_def (G : Type*) [Group G] :
    normalSubgroupOrderSum G =
      @dite ℕ (Finite G) (Classical.propDecidable (Finite G))
        (fun _ ↦
          have : Finite (Subgroup G) :=
            Finite.of_injective (fun H : Subgroup G ↦ (H : Set G)) SetLike.coe_injective
          have : Finite (Subgroup.normalSublattice G) := Subtype.finite
          let _ := Fintype.ofFinite (Subgroup.normalSublattice G)
          ∑ N : Subgroup.normalSublattice G, Nat.card (N : Subgroup G))
        (fun _ ↦ 0) := by rfl

/-- For a finite group $G$ equipped with a `Fintype` instance on `Subgroup.normalSublattice G`,
`Group.normalSubgroupOrderSum G` equals the finite sum of `Nat.card (N : Subgroup G)`. -/
theorem normalSubgroupOrderSum_eq_sum (G : Type*) [Group G] [Finite G]
    [Fintype (Subgroup.normalSublattice G)] :
    normalSubgroupOrderSum G =
      ∑ N : Subgroup.normalSublattice G, Nat.card (N : Subgroup G) := by
  rw [normalSubgroupOrderSum_def]
  split_ifs
  convert rfl

/-- On any infinite group $G$, `Group.normalSubgroupOrderSum G = 0`. -/
@[simp, grind =]
theorem normalSubgroupOrderSum_of_infinite (G : Type*) [Group G] [Infinite G] :
    normalSubgroupOrderSum G = 0 := by
  rw [normalSubgroupOrderSum_def]
  split_ifs with h
  · exact (not_finite G).elim
  · rfl

/-- Isomorphic groups have equal normal subgroup order sums. -/
theorem normalSubgroupOrderSum_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    normalSubgroupOrderSum G = normalSubgroupOrderSum H := by
  by_cases hG : Finite G
  · have : Finite H := Finite.of_equiv G e.toEquiv
    have := finite_normalSublattice G
    have := finite_normalSublattice H
    let _ := Fintype.ofFinite (Subgroup.normalSublattice G)
    let _ := Fintype.ofFinite (Subgroup.normalSublattice H)
    rw [normalSubgroupOrderSum_eq_sum, normalSubgroupOrderSum_eq_sum]
    exact Fintype.sum_equiv (normalSublatticeCongr e).toEquiv _ _ fun N ↦
      (card_normalSublatticeCongr e N).symm
  · have : Infinite G := not_finite_iff_infinite.mp hG
    have : Infinite H := (Equiv.infinite_iff e.toEquiv).mp inferInstance
    simp

/-- A group $G$ is a *Leinster group* if it is finite and $\sigma(G) = 2|G|$. -/
@[expose] def IsLeinster (G : Type*) [Group G] : Prop :=
  Finite G ∧ normalSubgroupOrderSum G = 2 * Nat.card G

/-- Definitional unfolding of `Group.IsLeinster`. -/
lemma isLeinster_def (G : Type*) [Group G] :
    IsLeinster G ↔ Finite G ∧ normalSubgroupOrderSum G = 2 * Nat.card G := by rfl

/-- Equivalent `IsLeinster` characterization when `[Finite G]` is already in context. -/
@[simp]
lemma isLeinster_iff (G : Type*) [Group G] [Finite G] :
    IsLeinster G ↔ normalSubgroupOrderSum G = 2 * Nat.card G := by
  rw [isLeinster_def]
  exact and_iff_right inferInstance

/-- Any Leinster group is finite. -/
theorem IsLeinster.finite {G : Type*} [Group G] (h : IsLeinster G) : Finite G := h.1

/-- For a Leinster group $G$, $\sigma(G) = 2|G|$. -/
theorem IsLeinster.normalSubgroupOrderSum_eq {G : Type*} [Group G] (h : IsLeinster G) :
    normalSubgroupOrderSum G = 2 * Nat.card G := h.2

/-- Being a Leinster group is invariant under group isomorphism. -/
theorem isLeinster_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    IsLeinster G ↔ IsLeinster H := by
  simp only [isLeinster_def, normalSubgroupOrderSum_congr e, Nat.card_congr e.toEquiv,
    Equiv.finite_iff e.toEquiv]

/-- Every nontrivial finite group satisfies $|G| < \sigma(G)$. -/
theorem card_lt_normalSubgroupOrderSum (G : Type*) [Group G] [Finite G] [Nontrivial G] :
    Nat.card G < normalSubgroupOrderSum G := by
  classical
  have := finite_normalSublattice G
  let _ := Fintype.ofFinite (Subgroup.normalSublattice G)
  rw [normalSubgroupOrderSum_eq_sum]
  have hne : (⊥ : Subgroup.normalSublattice G) ≠ ⊤ := by
    intro h
    have hsub : (⊥ : Subgroup G) = ⊤ := congrArg Subtype.val h
    exact bot_ne_top hsub
  have hmem : (⊥ : Subgroup.normalSublattice G) ∈
      (Finset.univ : Finset (Subgroup.normalSublattice G)) := Finset.mem_univ _
  have htop : (⊤ : Subgroup.normalSublattice G) ∈
      (Finset.univ : Finset (Subgroup.normalSublattice G)) := Finset.mem_univ _
  have hsum : Nat.card ((⊥ : Subgroup.normalSublattice G) : Subgroup G) +
      Nat.card ((⊤ : Subgroup.normalSublattice G) : Subgroup G) ≤
      ∑ N : Subgroup.normalSublattice G, Nat.card (N : Subgroup G) :=
    Finset.add_le_sum (f := fun N : Subgroup.normalSublattice G ↦ Nat.card (N : Subgroup G))
      (fun _ _ ↦ Nat.zero_le _) hmem htop hne
  have hbot : Nat.card ((⊥ : Subgroup.normalSublattice G) : Subgroup G) = 1 :=
    Subgroup.card_bot
  have htop' : Nat.card ((⊤ : Subgroup.normalSublattice G) : Subgroup G) = Nat.card G :=
    Subgroup.card_top
  omega

/-- Every finite group satisfies $|G| \le \sigma(G)$. -/
theorem card_le_normalSubgroupOrderSum (G : Type*) [Group G] [Finite G] :
    Nat.card G ≤ normalSubgroupOrderSum G := by
  classical
  have := finite_normalSublattice G
  let _ := Fintype.ofFinite (Subgroup.normalSublattice G)
  rw [normalSubgroupOrderSum_eq_sum]
  calc Nat.card G = Nat.card ((⊤ : Subgroup.normalSublattice G) : Subgroup G) :=
        Subgroup.card_top.symm
    _ ≤ ∑ N : Subgroup.normalSublattice G, Nat.card (N : Subgroup G) :=
        Finset.single_le_sum (f := fun N : Subgroup.normalSublattice G ↦ Nat.card (N : Subgroup G))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)

/-- A finite group $G$ has $\tau(G) = 2$ if and only if $G$ is simple. -/
theorem normalSubgroupCount_eq_two_iff_isSimpleGroup (G : Type*) [Group G] [Finite G] :
    normalSubgroupCount G = 2 ↔ IsSimpleGroup G := by
  classical
  have := finite_normalSublattice G
  let _ := Fintype.ofFinite (Subgroup.normalSublattice G)
  rw [normalSubgroupCount_def, Nat.card_eq_fintype_card]
  constructor
  · intro hcard
    have hnt : Nontrivial G := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      have hsubL : Subsingleton (Subgroup.normalSublattice G) :=
        ⟨fun A B ↦ Subtype.ext (Subsingleton.elim _ _)⟩
      have hle : Fintype.card (Subgroup.normalSublattice G) ≤ 1 :=
        Fintype.card_le_one_iff.mpr fun _ _ ↦ Subsingleton.elim _ _
      omega
    refine ⟨fun N hNn ↦ ?_⟩
    by_contra hneither
    push Not at hneither
    let L0 : Subgroup.normalSublattice G := ⊥
    let L1 : Subgroup.normalSublattice G := ⟨N, Subgroup.mem_normalSublattice_iff.mpr hNn⟩
    let L2 : Subgroup.normalSublattice G := ⊤
    have h01 : L0 ≠ L1 := fun h ↦ hneither.1 (congrArg Subtype.val h).symm
    have h02 : L0 ≠ L2 := fun h ↦ bot_ne_top (congrArg Subtype.val h)
    have h12 : L1 ≠ L2 := fun h ↦ hneither.2 (congrArg Subtype.val h)
    have h3 : 3 ≤ Fintype.card (Subgroup.normalSublattice G) := by
      have hsub : ({L0, L1, L2} : Finset (Subgroup.normalSublattice G)).card ≤
          (Finset.univ : Finset (Subgroup.normalSublattice G)).card :=
        Finset.card_le_univ _
      rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
        Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton] at hsub
      exact hsub
    omega
  · intro hs
    have heq : (Finset.univ : Finset (Subgroup.normalSublattice G)) = {⊥, ⊤} := by
      ext N
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases hs.eq_bot_or_eq_top_of_normal (N : Subgroup G) with hbot | htop
      · left; exact Subtype.ext hbot
      · right; exact Subtype.ext htop
    have hne : (⊥ : Subgroup.normalSublattice G) ≠ ⊤ := fun h ↦
      bot_ne_top (congrArg Subtype.val h)
    rw [← Finset.card_univ, heq, Finset.card_insert_of_notMem (by simp [hne]),
      Finset.card_singleton]

/-- No simple group is Leinster. -/
theorem IsLeinster.not_isSimpleGroup {G : Type*} [Group G] (hL : IsLeinster G) :
    ¬ IsSimpleGroup G := by
  intro hs
  have : Finite G := hL.finite
  classical
  have := finite_normalSublattice G
  let _ := Fintype.ofFinite (Subgroup.normalSublattice G)
  have huniv : (Finset.univ : Finset (Subgroup.normalSublattice G)) = {⊥, ⊤} := by
    ext N
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases hs.eq_bot_or_eq_top_of_normal (N : Subgroup G) with hbot | htop
    · left; exact Subtype.ext hbot
    · right; exact Subtype.ext htop
  have hne : (⊥ : Subgroup.normalSublattice G) ≠ ⊤ := fun h ↦
    bot_ne_top (congrArg Subtype.val h)
  have hsum : normalSubgroupOrderSum G = 1 + Nat.card G := by
    rw [normalSubgroupOrderSum_eq_sum, huniv,
      Finset.sum_insert (by simp [hne]), Finset.sum_singleton]
    change Nat.card (⊥ : Subgroup G) + Nat.card (⊤ : Subgroup G) = 1 + Nat.card G
    rw [Subgroup.card_bot, Subgroup.card_top]
  have hle : 2 * Nat.card G = 1 + Nat.card G := hL.normalSubgroupOrderSum_eq.symm.trans hsum
  have hnt : Nontrivial G := hs.toNontrivial
  have hgt : 1 < Nat.card G := Finite.one_lt_card
  omega

end BasicAPI

end Group

/-! ### 2. Coprime Multiplicativity of $\tau$ and $\sigma$ -/

namespace Subgroup

private lemma eq_prod_map_of_coprime {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (hcop : (Nat.card G₁).Coprime (Nat.card G₂)) (L : Subgroup (G₁ × G₂)) :
    L = (L.map (MonoidHom.fst G₁ G₂)).prod (L.map (MonoidHom.snd G₁ G₂)) := by
  ext ⟨x, y⟩
  rw [Subgroup.mem_prod, Subgroup.mem_map, Subgroup.mem_map]
  refine ⟨fun hxy ↦ ⟨⟨(x, y), hxy, rfl⟩, ⟨(x, y), hxy, rfl⟩⟩, ?_⟩
  rintro ⟨⟨⟨x', y'⟩, hx'y', rfl⟩, ⟨⟨x'', y''⟩, hx''y'', rfl⟩⟩
  dsimp at hx'y' hx''y'' ⊢
  let m := Nat.card G₁
  let n := Nat.card G₂
  have hbez : (m : ℤ) * Nat.gcdA m n + (n : ℤ) * Nat.gcdB m n = 1 := by
    have h := (Nat.gcd_eq_gcd_ab m n).symm
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    exact h
  have hx_pow : (x', y') ^ ((n : ℤ) * Nat.gcdB m n) = (x', 1) := by
    refine Prod.ext ?_ ?_
    · have h1 : (n : ℤ) * Nat.gcdB m n = 1 - (m : ℤ) * Nat.gcdA m n := by linarith
      change x' ^ ((n : ℤ) * Nat.gcdB m n) = x'
      rw [h1, zpow_sub, zpow_one, zpow_mul, zpow_natCast, pow_card_eq_one', one_zpow, inv_one,
        mul_one]
    · change y' ^ ((n : ℤ) * Nat.gcdB m n) = 1
      rw [zpow_mul, zpow_natCast, pow_card_eq_one', one_zpow]
  have hy_pow : (x'', y'') ^ ((m : ℤ) * Nat.gcdA m n) = (1, y'') := by
    refine Prod.ext ?_ ?_
    · change x'' ^ ((m : ℤ) * Nat.gcdA m n) = 1
      rw [zpow_mul, zpow_natCast, pow_card_eq_one', one_zpow]
    · have h1 : (m : ℤ) * Nat.gcdA m n = 1 - (n : ℤ) * Nat.gcdB m n := by linarith
      change y'' ^ ((m : ℤ) * Nat.gcdA m n) = y''
      rw [h1, zpow_sub, zpow_one, zpow_mul, zpow_natCast, pow_card_eq_one', one_zpow, inv_one,
        mul_one]
  have hx1 : (x', (1 : G₂)) ∈ L := hx_pow ▸ L.zpow_mem hx'y' _
  have hy1 : ((1 : G₁), y'') ∈ L := hy_pow ▸ L.zpow_mem hx''y'' _
  simpa using L.mul_mem hx1 hy1

private lemma map_fst_prod_eq {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (N₁ : Subgroup G₁) (N₂ : Subgroup G₂) :
    (N₁.prod N₂).map (MonoidHom.fst G₁ G₂) = N₁ := by
  ext x
  simp only [Subgroup.mem_map, Subgroup.mem_prod, MonoidHom.coe_fst, Prod.exists,
    exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨1, hx, N₂.one_mem⟩⟩

private lemma map_snd_prod_eq {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (N₁ : Subgroup G₁) (N₂ : Subgroup G₂) :
    (N₁.prod N₂).map (MonoidHom.snd G₁ G₂) = N₂ := by
  ext y
  simp only [Subgroup.mem_map, Subgroup.mem_prod, MonoidHom.coe_snd, Prod.exists,
    exists_eq_right]
  exact ⟨fun ⟨_, _, hy⟩ ↦ hy, fun hy ↦ ⟨1, N₁.one_mem, hy⟩⟩

/-- For groups $G_1, G_2$ with coprime `Nat.card`, the normal sublattice of $G_1 \times G_2$ is
order-isomorphic to $\mathrm{Norm}(G_1) \times \mathrm{Norm}(G_2)$. -/
def normalSublatticeProdOrderIso {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (hcop : (Nat.card G₁).Coprime (Nat.card G₂)) :
    normalSublattice (G₁ × G₂) ≃o normalSublattice G₁ × normalSublattice G₂ where
  toFun L :=
    (⟨(L : Subgroup (G₁ × G₂)).map (MonoidHom.fst G₁ G₂),
        mem_normalSublattice_iff.mpr (Subgroup.Normal.map
          (mem_normalSublattice_iff.mp L.property) _ Prod.fst_surjective)⟩,
      ⟨(L : Subgroup (G₁ × G₂)).map (MonoidHom.snd G₁ G₂),
        mem_normalSublattice_iff.mpr (Subgroup.Normal.map
          (mem_normalSublattice_iff.mp L.property) _ Prod.snd_surjective)⟩)
  invFun NM :=
    ⟨(NM.1 : Subgroup G₁).prod (NM.2 : Subgroup G₂), mem_normalSublattice_iff.mpr (by
      have := (mem_normalSublattice_iff.mp NM.1.property)
      have := (mem_normalSublattice_iff.mp NM.2.property)
      infer_instance)⟩
  left_inv L := Subtype.ext (eq_prod_map_of_coprime hcop L).symm
  right_inv NM := Prod.ext
    (Subtype.ext (map_fst_prod_eq _ _))
    (Subtype.ext (map_snd_prod_eq _ _))
  map_rel_iff' {L₁ L₂} := by
    refine ⟨fun h ↦ ?_, fun h ↦
      ⟨Subgroup.map_mono h, Subgroup.map_mono h⟩⟩
    change (L₁ : Subgroup (G₁ × G₂)) ≤ (L₂ : Subgroup (G₁ × G₂))
    rw [eq_prod_map_of_coprime hcop (L₁ : Subgroup (G₁ × G₂)),
      eq_prod_map_of_coprime hcop (L₂ : Subgroup (G₁ × G₂))]
    exact Subgroup.prod_mono h.1 h.2

end Subgroup

namespace Group

section CoprimeMultiplicativity

/-- Coprime multiplicativity of $\tau$: if $(|G_1|, |G_2|) = 1$, then
$\tau(G_1 \times G_2) = \tau(G_1)\tau(G_2)$. -/
theorem normalSubgroupCount_prod_of_coprime {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (hcop : (Nat.card G₁).Coprime (Nat.card G₂)) :
    normalSubgroupCount (G₁ × G₂) = normalSubgroupCount G₁ * normalSubgroupCount G₂ := by
  rw [normalSubgroupCount_def, normalSubgroupCount_def, normalSubgroupCount_def,
    Nat.card_congr (Subgroup.normalSublatticeProdOrderIso hcop).toEquiv, Nat.card_prod]

/-- Coprime multiplicativity of $\sigma$: if $(|G_1|, |G_2|) = 1$, then
$\sigma(G_1 \times G_2) = \sigma(G_1)\sigma(G_2)$. -/
theorem normalSubgroupOrderSum_prod_of_coprime {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [Finite G₁] [Finite G₂] (hcop : (Nat.card G₁).Coprime (Nat.card G₂)) :
    normalSubgroupOrderSum (G₁ × G₂) = normalSubgroupOrderSum G₁ * normalSubgroupOrderSum G₂ := by
  classical
  have := finite_normalSublattice (G₁ × G₂)
  have := finite_normalSublattice G₁
  have := finite_normalSublattice G₂
  let _ := Fintype.ofFinite (Subgroup.normalSublattice (G₁ × G₂))
  let _ := Fintype.ofFinite (Subgroup.normalSublattice G₁)
  let _ := Fintype.ofFinite (Subgroup.normalSublattice G₂)
  rw [normalSubgroupOrderSum_eq_sum, normalSubgroupOrderSum_eq_sum, normalSubgroupOrderSum_eq_sum]
  let iso := Subgroup.normalSublatticeProdOrderIso hcop
  calc ∑ L : Subgroup.normalSublattice (G₁ × G₂), Nat.card (L : Subgroup (G₁ × G₂))
      = ∑ NM : Subgroup.normalSublattice G₁ × Subgroup.normalSublattice G₂,
          Nat.card ↥((NM.1 : Subgroup G₁).prod (NM.2 : Subgroup G₂)) := by
        refine Fintype.sum_equiv iso.toEquiv _ _ fun L ↦ ?_
        have hL : (L : Subgroup (G₁ × G₂)) =
            ((iso.toEquiv L).1 : Subgroup G₁).prod ((iso.toEquiv L).2 : Subgroup G₂) :=
          Subgroup.eq_prod_map_of_coprime hcop (L : Subgroup (G₁ × G₂))
        exact congrArg (fun S : Subgroup (G₁ × G₂) ↦ Nat.card S) hL
    _ = ∑ NM : Subgroup.normalSublattice G₁ × Subgroup.normalSublattice G₂,
          Nat.card (NM.1 : Subgroup G₁) * Nat.card (NM.2 : Subgroup G₂) := by
        refine Finset.sum_congr rfl fun NM _ ↦ ?_
        rw [Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod]
    _ = (∑ N₁ : Subgroup.normalSublattice G₁, Nat.card (N₁ : Subgroup G₁)) *
          (∑ N₂ : Subgroup.normalSublattice G₂, Nat.card (N₂ : Subgroup G₂)) := by
        rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

/-- Internal direct product multiplicativity for $\tau$: if $G = A \times B$ internally with
$A, B \trianglelefteq G$ of coprime orders, then $\tau(G) = \tau(A)\tau(B)$. -/
theorem normalSubgroupCount_eq_mul_of_normal_isComplement {G : Type*} [Group G]
    {A B : Subgroup G} [A.Normal] [B.Normal] (hcompl : A.IsComplement' B)
    (hcop : (Nat.card A).Coprime (Nat.card B)) :
    normalSubgroupCount G = normalSubgroupCount A * normalSubgroupCount B := by
  rw [← normalSubgroupCount_congr (Subgroup.mulEquivProdOfNormalIsComplement hcompl),
    normalSubgroupCount_prod_of_coprime hcop]

/-- Internal direct product multiplicativity for $\sigma$: if $G = A \times B$ internally with
$A, B \trianglelefteq G$ of coprime orders, then $\sigma(G) = \sigma(A)\sigma(B)$. -/
theorem normalSubgroupOrderSum_eq_mul_of_normal_isComplement {G : Type*} [Group G] [Finite G]
    {A B : Subgroup G} [A.Normal] [B.Normal] (hcompl : A.IsComplement' B)
    (hcop : (Nat.card A).Coprime (Nat.card B)) :
    normalSubgroupOrderSum G = normalSubgroupOrderSum A * normalSubgroupOrderSum B := by
  rw [← normalSubgroupOrderSum_congr (Subgroup.mulEquivProdOfNormalIsComplement hcompl),
    normalSubgroupOrderSum_prod_of_coprime hcop]

end CoprimeMultiplicativity

/-! ### 3. Leinster's Abelian Quotient Theorem -/

section AbelianQuotient

/-- For any finite group $G$ and normal subgroup $N \trianglelefteq G$,
$|N| \, \sigma(G / N) \le \sigma(G)$. -/
theorem quotient_normalSubgroupOrderSum_le {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] :
    Nat.card N * normalSubgroupOrderSum (G ⧸ N) ≤ normalSubgroupOrderSum G := by
  classical
  have := finite_normalSublattice G
  have := finite_normalSublattice (G ⧸ N)
  let _ := Fintype.ofFinite (Subgroup.normalSublattice G)
  let _ := Fintype.ofFinite (Subgroup.normalSublattice (G ⧸ N))
  let L₀ : Subgroup.normalSublattice G := ⟨N, Subgroup.mem_normalSublattice_iff.mpr inferInstance⟩
  let e := QuotientGroup.normalSublatticeOrderIsoIci N
  have hcard_map : ∀ K : Subgroup.normalSublattice (G ⧸ N),
      Nat.card N * Nat.card (K : Subgroup (G ⧸ N)) =
        Nat.card (((e K : Set.Ici L₀) : Subgroup.normalSublattice G) : Subgroup G) := by
    intro K
    let M : Subgroup G := (((e K : Set.Ici L₀) : Subgroup.normalSublattice G) : Subgroup G)
    have hM_def : M = (K : Subgroup (G ⧸ N)).comap (QuotientGroup.mk' N) := by
      change ((e K : Set.Ici L₀) : Subgroup.normalSublattice G).val = _
      exact QuotientGroup.coe_normalSublatticeOrderIsoIci_apply N K
    have hidx : M.index = (K : Subgroup (G ⧸ N)).index := by
      rw [hM_def]
      exact (K : Subgroup (G ⧸ N)).index_comap_of_surjective (QuotientGroup.mk'_surjective N)
    have hmul₁ : Nat.card M * M.index = Nat.card G := M.card_mul_index
    have hmul₂ : Nat.card (K : Subgroup (G ⧸ N)) * (K : Subgroup (G ⧸ N)).index =
        Nat.card (G ⧸ N) := (K : Subgroup (G ⧸ N)).card_mul_index
    have hmul₃ : Nat.card N * Nat.card (G ⧸ N) = Nat.card G := by
      rw [← Subgroup.index_eq_card]
      exact mul_comm (Nat.card N) N.index ▸ N.card_mul_index
    have hpos_idx : 0 < (K : Subgroup (G ⧸ N)).index :=
      Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    apply Nat.eq_of_mul_eq_mul_right hpos_idx
    calc Nat.card N * Nat.card (K : Subgroup (G ⧸ N)) * (K : Subgroup (G ⧸ N)).index
        = Nat.card N * (Nat.card (K : Subgroup (G ⧸ N)) * (K : Subgroup (G ⧸ N)).index) := by
          ring
      _ = Nat.card N * Nat.card (G ⧸ N) := by rw [hmul₂]
      _ = Nat.card G := hmul₃
      _ = Nat.card M * M.index := hmul₁.symm
      _ = Nat.card M * (K : Subgroup (G ⧸ N)).index := by rw [hidx]
  rw [normalSubgroupOrderSum_eq_sum, normalSubgroupOrderSum_eq_sum, Finset.mul_sum]
  let f : Subgroup.normalSublattice (G ⧸ N) → Subgroup.normalSublattice G :=
    fun K ↦ (e K : Set.Ici L₀)
  have hf_inj : Function.Injective f := fun K₁ K₂ h ↦ e.injective (Subtype.ext h)
  calc ∑ K : Subgroup.normalSublattice (G ⧸ N), Nat.card N * Nat.card (K : Subgroup (G ⧸ N))
      = ∑ K : Subgroup.normalSublattice (G ⧸ N), Nat.card (f K : Subgroup G) := by
        refine Finset.sum_congr rfl fun K _ ↦ hcard_map K
    _ = ∑ M ∈ Finset.univ.image f, Nat.card (M : Subgroup G) :=
        (Finset.sum_image (f := fun M : Subgroup.normalSublattice G ↦ Nat.card (M : Subgroup G))
          fun _ _ _ _ h ↦ hf_inj h).symm
    _ ≤ ∑ M : Subgroup.normalSublattice G, Nat.card (M : Subgroup G) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

private lemma exists_non_isCyclic_sylow_of_isMulCommutative {A : Type*} [Group A] [Finite A]
    [IsMulCommutative A] (hnc : ¬ IsCyclic A) :
    ∃ (p : ℕ), p.Prime ∧ ∃ P : Sylow p A, ¬ IsCyclic P := by
  open scoped IsMulCommutative in
  by_contra hall
  push Not at hall
  apply hnc
  rw [IsCyclic.iff_exponent_eq_card]
  refine dvd_antisymm Group.exponent_dvd_nat_card ?_
  have hexp_pos : 0 < Monoid.exponent A := Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
  rw [← Nat.factorization_le_iff_dvd Nat.card_pos.ne' hexp_pos.ne']
  intro p
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p A))
    have hcycP : IsCyclic P := hall p hp P
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := P)
    have hord : orderOf (g : A) = p ^ (Nat.card A).factorization p := by
      rw [Subgroup.orderOf_coe, orderOf_eq_card_of_forall_mem_zpowers hg, P.card_eq_multiplicity]
    have hdvd : p ^ (Nat.card A).factorization p ∣ Monoid.exponent A :=
      hord ▸ Monoid.order_dvd_exponent (g : A)
    exact (hp.pow_dvd_iff_le_factorization hexp_pos.ne').mp hdvd
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma two_mul_card_lt_normalSubgroupOrderSum_of_isMulCommutative_of_not_isCyclic
    {A : Type*} [Group A] [Finite A] [IsMulCommutative A] (hnc : ¬ IsCyclic A) :
    2 * Nat.card A < normalSubgroupOrderSum A := by
  classical
  open scoped IsMulCommutative in
  obtain ⟨p, hp, P, hncP⟩ := exists_non_isCyclic_sylow_of_isMulCommutative hnc
  have : Fact p.Prime := ⟨hp⟩
  have hP_pg : IsPGroup p P := P.isPGroup
  have hP_norm : (P : Subgroup A).Normal := (P : Subgroup A).normal_of_isMulCommutative
  have hcop : (Nat.card (P : Subgroup A)).Coprime (P : Subgroup A).index := P.card_coprime_index
  obtain ⟨Q, hQ_comp⟩ := Subgroup.exists_right_complement'_of_coprime hcop
  have hQ_norm : Q.Normal := Q.normal_of_isMulCommutative
  have hP_le_Q : (P : Subgroup A).index = Nat.card Q := by
    have h1 := (P : Subgroup A).card_mul_index
    have h2 := hQ_comp.card_mul_card
    rw [← h1] at h2
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h2.symm
  have hcop_PQ : (Nat.card (P : Subgroup A)).Coprime (Nat.card Q) := by
    simpa [hP_le_Q] using hcop
  have hrank : 2 ≤ Group.rank P := by
    by_contra hle
    exact hncP (Group.isCyclic_iff_rank_le_one.mpr (by omega))
  have hcoatom_card : p + 1 ≤ Nat.card {M : Subgroup P | IsCoatom M} := by
    rw [hP_pg.natCard_isCoatom_eq_geom_sum]
    have hsub : Finset.range 2 ⊆ Finset.range (Group.rank P) := Finset.range_mono hrank
    calc p + 1 = ∑ i ∈ Finset.range 2, p ^ i := by simp [Finset.sum_range_succ]; ring
      _ ≤ ∑ i ∈ Finset.range (Group.rank P), p ^ i :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
  have := finite_normalSublattice P
  have := finite_normalSublattice Q
  let _ := Fintype.ofFinite (Subgroup.normalSublattice P)
  let _ := Fintype.ofFinite (Subgroup.normalSublattice Q)
  let S : Finset (Subgroup.normalSublattice P) :=
    Finset.univ.filter fun M ↦ IsCoatom (M : Subgroup P)
  have hS_card : p + 1 ≤ S.card := by
    let emb : S ≃ {M : Subgroup P | IsCoatom M} :=
      { toFun := fun M ↦ ⟨(M.val : Subgroup P), (Finset.mem_filter.mp M.property).2⟩
        invFun := fun M ↦ ⟨⟨M.val, Subgroup.mem_normalSublattice_iff.mpr
          M.val.normal_of_isMulCommutative⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, M.property⟩⟩
        left_inv := fun M ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun M ↦ Subtype.ext rfl }
    rw [← Fintype.card_coe S, ← Nat.card_eq_fintype_card, Nat.card_congr emb]
    exact hcoatom_card
  have hP_nt : Nontrivial P := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact hncP inferInstance
  have hbot_not_S : (⊥ : Subgroup.normalSublattice P) ∉ S := by
    intro hmem
    have hco : IsCoatom (⊥ : Subgroup P) := (Finset.mem_filter.mp hmem).2
    have hidx : (⊥ : Subgroup P).index = p := (hP_pg.normal_and_index_eq_prime_of_isCoatom hco).2
    have hcardP : Nat.card P = p := by simpa [Subgroup.index_bot] using hidx
    exact hncP (isCyclic_of_prime_card hcardP)
  have htop_not_S : (⊤ : Subgroup.normalSublattice P) ∉ S := by
    intro hmem
    exact (Finset.mem_filter.mp hmem).2.1 rfl
  have hbot_ne_top : (⊥ : Subgroup.normalSublattice P) ≠ ⊤ := fun h ↦
    bot_ne_top (congrArg Subtype.val h)
  have hM_card : ∀ M ∈ S, Nat.card (M : Subgroup P) = Nat.card P / p := by
    intro M hmem
    have hco : IsCoatom (M : Subgroup P) := (Finset.mem_filter.mp hmem).2
    have hidx : (M : Subgroup P).index = p := (hP_pg.normal_and_index_eq_prime_of_isCoatom hco).2
    have hmul : Nat.card (M : Subgroup P) * p = Nat.card P := by
      simpa [hidx] using (M : Subgroup P).card_mul_index
    exact Nat.eq_div_of_mul_eq_left hp.ne_zero hmul
  have hp_dvd_P : p ∣ Nat.card P := by
    obtain ⟨M, hM⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hco : IsCoatom (M : Subgroup P) := (Finset.mem_filter.mp hM).2
    have hidx : (M : Subgroup P).index = p := (hP_pg.normal_and_index_eq_prime_of_isCoatom hco).2
    have hdvd := Subgroup.index_dvd_card (M : Subgroup P)
    rwa [hidx] at hdvd
  have hdiv_pos : 1 ≤ Nat.card P / p := Nat.div_pos (Nat.le_of_dvd Nat.card_pos hp_dvd_P) hp.pos
  have hsumP_gt : 2 * Nat.card P < normalSubgroupOrderSum P := by
    rw [normalSubgroupOrderSum_eq_sum]
    let T := insert (⊥ : Subgroup.normalSublattice P) (insert ⊤ S)
    have hT_le : ∑ M ∈ T, Nat.card (M : Subgroup P) ≤
        ∑ M : Subgroup.normalSublattice P, Nat.card (M : Subgroup P) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    have hT_eq : ∑ M ∈ T, Nat.card (M : Subgroup P) =
        1 + Nat.card P + S.card * (Nat.card P / p) := by
      rw [Finset.sum_insert (by simp [hbot_ne_top, hbot_not_S]),
        Finset.sum_insert htop_not_S, Finset.sum_congr rfl fun M hM ↦ hM_card M hM,
        Finset.sum_const, smul_eq_mul]
      change Nat.card (⊥ : Subgroup P) + (Nat.card (⊤ : Subgroup P) + S.card * (Nat.card P / p)) =
        _
      rw [Subgroup.card_bot, Subgroup.card_top]
      ring
    have hmul_div : p * (Nat.card P / p) = Nat.card P := Nat.mul_div_cancel' hp_dvd_P
    have hS_prod : Nat.card P + 1 ≤ S.card * (Nat.card P / p) := by
      calc Nat.card P + 1 ≤ p * (Nat.card P / p) + 1 * (Nat.card P / p) := by
            rw [hmul_div, one_mul]; omega
        _ = (p + 1) * (Nat.card P / p) := by ring
        _ ≤ S.card * (Nat.card P / p) := Nat.mul_le_mul_right _ hS_card
    omega
  have hsum_eq : normalSubgroupOrderSum A = normalSubgroupOrderSum P * normalSubgroupOrderSum Q :=
    normalSubgroupOrderSum_eq_mul_of_normal_isComplement hQ_comp hcop_PQ
  have hQ_pos : 0 < Nat.card Q := Nat.card_pos
  have hsumQ_ge : Nat.card Q ≤ normalSubgroupOrderSum Q := card_le_normalSubgroupOrderSum Q
  have hcardA : Nat.card A = Nat.card P * Nat.card Q := hQ_comp.card_mul_card.symm
  rw [hsum_eq, hcardA]
  nlinarith

/-- **Leinster's Abelian Quotient Theorem**: if $G$ is a finite group satisfying
$\sigma(G) \le 2|G|$, then every abelian quotient $G / N$ is cyclic. -/
theorem isCyclic_quotient_of_normalSubgroupOrderSum_le {G : Type*} [Group G] [Finite G]
    (hsum : normalSubgroupOrderSum G ≤ 2 * Nat.card G) (N : Subgroup G) [N.Normal]
    [IsMulCommutative (G ⧸ N)] : IsCyclic (G ⧸ N) := by
  by_contra hnc
  have hgt : 2 * Nat.card (G ⧸ N) < normalSubgroupOrderSum (G ⧸ N) :=
    two_mul_card_lt_normalSubgroupOrderSum_of_isMulCommutative_of_not_isCyclic hnc
  have hle : Nat.card N * normalSubgroupOrderSum (G ⧸ N) ≤ normalSubgroupOrderSum G :=
    quotient_normalSubgroupOrderSum_le N
  have hmul : Nat.card N * Nat.card (G ⧸ N) = Nat.card G := by
    rw [← Subgroup.index_eq_card]
    exact mul_comm (Nat.card N) N.index ▸ N.card_mul_index
  have hN_pos : 0 < Nat.card N := Nat.card_pos
  nlinarith

/-- If $G$ is a finite group satisfying $\sigma(G) \le 2|G|$, then its abelianization
$G / [G, G]$ is cyclic. -/
theorem isCyclic_abelianization_of_normalSubgroupOrderSum_le {G : Type*} [Group G] [Finite G]
    (hsum : normalSubgroupOrderSum G ≤ 2 * Nat.card G) :
    IsCyclic (G ⧸ commutator G) :=
  isCyclic_quotient_of_normalSubgroupOrderSum_le hsum (commutator G)

/-- A finite abelian group $G$ is Leinster if and only if $G$ is cyclic and $|G|$ is a perfect
number. -/
theorem isLeinster_iff_isCyclic_and_perfect_of_isMulCommutative {G : Type*} [Group G] [Finite G]
    [IsMulCommutative G] :
    IsLeinster G ↔ IsCyclic G ∧ Nat.Perfect (Nat.card G) := by
  classical
  have hsum_cyc : ∀ {H : Type _} [Group H] [Finite H], IsCyclic H →
      normalSubgroupOrderSum H = ∑ d ∈ (Nat.card H).divisors, d := by
    intro H _ _ hcyc
    let _ := hcyc.commGroup
    let n := Nat.card H
    have hn : NeZero n := ⟨Nat.card_pos.ne'⟩
    let eH : H ≃* Multiplicative (ZMod n) := (zmodCyclicMulEquiv hcyc).symm
    rw [normalSubgroupOrderSum_congr eH]
    have := finite_normalSublattice (Multiplicative (ZMod n))
    let _ := Fintype.ofFinite (Subgroup.normalSublattice (Multiplicative (ZMod n)))
    rw [normalSubgroupOrderSum_eq_sum]
    let iso : Subgroup.normalSublattice (Multiplicative (ZMod n)) ≃ n.divisors :=
      { toFun := fun N ↦
          let d := ZMod.addSubgroupOrderIsoDivisors n (Subgroup.toAddSubgroup' N.val)
          ⟨d.val, Nat.mem_divisors.mpr ⟨d.property, hn.ne⟩⟩
        invFun := fun d ↦
          let d' : {m : ℕ // m ∣ n} := ⟨d.val, (Nat.mem_divisors.mp d.property).1⟩
          ⟨AddSubgroup.toSubgroup ((ZMod.addSubgroupOrderIsoDivisors n).symm d'),
            Subgroup.mem_normalSublattice_iff.mpr (Subgroup.normal_of_isMulCommutative _)⟩
        left_inv := fun N ↦ Subtype.ext (by
          apply Subgroup.toAddSubgroup'.injective
          change ((ZMod.addSubgroupOrderIsoDivisors n).symm
            (ZMod.addSubgroupOrderIsoDivisors n (Subgroup.toAddSubgroup' N.val))) = _
          exact (ZMod.addSubgroupOrderIsoDivisors n).left_inv _)
        right_inv := fun d ↦ Subtype.ext (by
          dsimp only
          change (ZMod.addSubgroupOrderIsoDivisors n (AddSubgroup.toSubgroup.symm
            (AddSubgroup.toSubgroup ((ZMod.addSubgroupOrderIsoDivisors n).symm
              ⟨d.val, (Nat.mem_divisors.mp d.property).1⟩)))).val = d.val
          rw [AddSubgroup.toSubgroup.symm_apply_apply, RelIso.apply_symm_apply]) }
    have hcard_iso : ∀ N : Subgroup.normalSublattice (Multiplicative (ZMod n)),
        Nat.card (N : Subgroup (Multiplicative (ZMod n))) = (iso N).val := fun N ↦ by
      have h1 : (iso N).val =
          Nat.card ↥(Subgroup.toAddSubgroup' (N : Subgroup (Multiplicative (ZMod n)))) := by
        change (ZMod.addSubgroupOrderIsoDivisors n (Subgroup.toAddSubgroup' N.val)).val = _
        rw [ZMod.addSubgroupOrderIsoDivisors_apply_val]
      rw [h1]
      exact (Nat.card_congr (Multiplicative.ofAdd.subtypeEquiv
        (fun a ↦ Subgroup.mem_toAddSubgroup' (S := N.val) a))).symm
    calc ∑ N : Subgroup.normalSublattice (Multiplicative (ZMod n)),
            Nat.card (N : Subgroup (Multiplicative (ZMod n)))
        = ∑ d : n.divisors, d.val :=
          Fintype.sum_equiv iso _ (fun d : n.divisors ↦ d.val) hcard_iso
      _ = ∑ d ∈ n.divisors, d := Finset.sum_coe_sort n.divisors (fun d : ℕ ↦ d)
  constructor
  · intro hL
    have hcyc : IsCyclic G := by
      let eBot : G ≃* G ⧸ (⊥ : Subgroup G) := (QuotientGroup.quotientBot).symm
      have : IsMulCommutative (G ⧸ (⊥ : Subgroup G)) :=
        ⟨⟨fun x y ↦ by
          obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
          obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
          rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, mul_comm']⟩⟩
      rw [eBot.isCyclic]
      exact isCyclic_quotient_of_normalSubgroupOrderSum_le hL.normalSubgroupOrderSum_eq.le ⊥
    refine ⟨hcyc, (Nat.perfect_iff_sum_divisors_eq_two_mul Nat.card_pos).mpr ?_⟩
    rw [← hsum_cyc hcyc, hL.normalSubgroupOrderSum_eq]
  · rintro ⟨hcyc, hperf⟩
    rw [isLeinster_iff, hsum_cyc hcyc]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul Nat.card_pos).mp hperf

end AbelianQuotient

/-! ### 4. Parity of Odd-Order Normal Subgroups, Odd Dihedral Groups, and Witnesses -/

section ParityAndDihedral

/-- In any Leinster group $G$, the number of normal subgroups of odd order is even. -/
theorem even_card_odd_normalSubgroups_of_isLeinster {G : Type*} [Group G] (hL : IsLeinster G) :
    Even (Nat.card {N : Subgroup.normalSublattice G // Odd (Nat.card (N : Subgroup G))}) := by
  classical
  have : Finite G := hL.finite
  have := finite_normalSublattice G
  let _ := Fintype.ofFinite (Subgroup.normalSublattice G)
  let S : Finset (Subgroup.normalSublattice G) :=
    Finset.univ.filter fun N ↦ Odd (Nat.card (N : Subgroup G))
  have hsum : ∑ N : Subgroup.normalSublattice G, Nat.card (N : Subgroup G) = 2 * Nat.card G := by
    rw [← normalSubgroupOrderSum_eq_sum]
    exact hL.normalSubgroupOrderSum_eq
  have hsplit : (∑ N ∈ S, Nat.card (N : Subgroup G)) +
      (∑ N ∈ Finset.univ \ S, Nat.card (N : Subgroup G)) = 2 * Nat.card G := by
    rw [← hsum, add_comm]
    exact Finset.sum_sdiff (f := fun N : Subgroup.normalSublattice G ↦ Nat.card (N : Subgroup G))
      (Finset.subset_univ S)
  have hS_mod : (∑ N ∈ S, Nat.card (N : Subgroup G)) % 2 = S.card % 2 := by
    rw [Finset.sum_nat_mod]
    have hones : ∑ N ∈ S, Nat.card (N : Subgroup G) % 2 = ∑ _N ∈ S, 1 := by
      refine Finset.sum_congr rfl fun N hN ↦ ?_
      exact Nat.odd_iff.mp (Finset.mem_filter.mp hN).2
    rw [hones, Finset.sum_const, smul_eq_mul, mul_one]
  have hcomp_mod : (∑ N ∈ Finset.univ \ S, Nat.card (N : Subgroup G)) % 2 = 0 := by
    rw [Finset.sum_nat_mod]
    have hzeros : ∑ N ∈ Finset.univ \ S, Nat.card (N : Subgroup G) % 2 = 0 := by
      refine Finset.sum_eq_zero fun N hN ↦ ?_
      dsimp only [S] at hN
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and] at hN
      exact Nat.not_odd_iff.mp hN
    rw [hzeros, Nat.zero_mod]
  have htot_mod : S.card % 2 = 0 := by
    have h := congrArg (· % 2) hsplit
    rw [Nat.add_mod, hS_mod, hcomp_mod, add_zero, Nat.mod_mod, Nat.mul_mod_right] at h
    exact h
  have hScard_eq : Nat.card {N : Subgroup.normalSublattice G //
      Odd (Nat.card (N : Subgroup G))} = S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hScard_eq]
  exact Nat.even_iff.mpr htot_mod

/-- In any odd-order Leinster group $G$, $\tau(G)$ is even. -/
theorem even_normalSubgroupCount_of_isLeinster_of_odd {G : Type*} [Group G] (hL : IsLeinster G)
    (hodd : Odd (Nat.card G)) : Even (normalSubgroupCount G) := by
  have : Finite G := hL.finite
  have heven := even_card_odd_normalSubgroups_of_isLeinster hL
  let e : {N : Subgroup.normalSublattice G // Odd (Nat.card (N : Subgroup G))} ≃
      Subgroup.normalSublattice G :=
    Equiv.subtypeUnivEquiv fun N ↦
      hodd.of_dvd_nat (Subgroup.card_subgroup_dvd_card (N : Subgroup G))
  rwa [normalSubgroupCount_def, ← Nat.card_congr e]

private lemma normal_dihedralGroup_eq_top_or_le_rotations {n : ℕ} (hn : Odd n)
    (N : Subgroup (DihedralGroup n)) [N.Normal] :
    N = ⊤ ∨ N ≤ TauCeti.dihedralRotations n := by
  by_cases hle : N ≤ TauCeti.dihedralRotations n
  · exact Or.inr hle
  · left
    obtain ⟨s, hsN, hsR⟩ := not_le_iff_exists_mem_notMem.mp hle
    have hrot_le : TauCeti.dihedralRotations n ≤ N := by
      intro g hg
      have hg_pow : g ^ n = 1 := by
        have hord : orderOf (⟨g, hg⟩ : TauCeti.dihedralRotations n) ∣
            Nat.card (TauCeti.dihedralRotations n) := orderOf_dvd_natCard _
        rw [TauCeti.card_dihedralRotations] at hord
        have hsub : (⟨g, hg⟩ : TauCeti.dihedralRotations n) ^ n = 1 :=
          orderOf_dvd_iff_pow_eq_one.mp hord
        simpa using congrArg Subtype.val hsub
      obtain ⟨m, rfl⟩ := hn
      let y : DihedralGroup (2 * m + 1) := g ^ (m + 1)
      have hyR : y ∈ TauCeti.dihedralRotations (2 * m + 1) := pow_mem hg (m + 1)
      have hconj : s * y⁻¹ * s⁻¹ = (y⁻¹)⁻¹ :=
        TauCeti.conj_eq_inv_of_notMem_dihedralRotations hsR (inv_mem hyR)
      have hsq_mem : y ^ 2 ∈ N := by
        have hmem : y * s * y⁻¹ * s⁻¹ ∈ N :=
          N.mul_mem ((‹N.Normal›).conj_mem s hsN y) (inv_mem hsN)
        have heq : y * s * y⁻¹ * s⁻¹ = y ^ 2 := by
          calc y * s * y⁻¹ * s⁻¹ = y * (s * y⁻¹ * s⁻¹) := by simp [mul_assoc]
            _ = y * y := by rw [hconj, inv_inv]
            _ = y ^ 2 := (sq y).symm
        exact heq ▸ hmem
      have hy2_eq : y ^ 2 = g := by
        calc (g ^ (m + 1)) ^ 2 = g ^ ((m + 1) * 2) := (pow_mul g (m + 1) 2).symm
          _ = g ^ (2 * m + 1 + 1) := by ring_nf
          _ = g ^ (2 * m + 1) * g := pow_succ g (2 * m + 1)
          _ = g := by rw [hg_pow, one_mul]
      exact hy2_eq ▸ hsq_mem
    have hrel : (TauCeti.dihedralRotations n).relIndex N * N.index =
        (TauCeti.dihedralRotations n).index := Subgroup.relIndex_mul_index hrot_le
    rw [TauCeti.index_dihedralRotations] at hrel
    rcases (Nat.dvd_prime Nat.prime_two).mp ⟨_, hrel.symm.trans (mul_comm _ _)⟩ with h1 | h2
    · exact Subgroup.index_eq_one.mp h1
    · exfalso
      rw [h2] at hrel
      have hrel1 : (TauCeti.dihedralRotations n).relIndex N = 1 :=
        Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) (hrel.trans (one_mul 2).symm)
      exact hsR ((Subgroup.relIndex_eq_one.mp hrel1) hsN)

private lemma normal_map_subtype_dihedralRotations {n : ℕ}
    (K : Subgroup (TauCeti.dihedralRotations n)) :
    (K.map (TauCeti.dihedralRotations n).subtype).Normal := by
  refine ⟨fun g hg x ↦ ?_⟩
  rcases hg with ⟨k, hkK, rfl⟩
  by_cases hx : x ∈ TauCeti.dihedralRotations n
  · have hcomm : x * (k : DihedralGroup n) = (k : DihedralGroup n) * x := by
      have hk_cyc := (TauCeti.isCyclic_dihedralRotations n).isMulCommutative
      exact congrArg (fun z : TauCeti.dihedralRotations n ↦ (z : DihedralGroup n))
        (hk_cyc.is_comm.comm ⟨x, hx⟩ k)
    have heq : x * (k : DihedralGroup n) * x⁻¹ = (k : DihedralGroup n) := by
      rw [hcomm, mul_inv_cancel_right]
    exact heq ▸ ⟨k, hkK, rfl⟩
  · have hinv : x * (k : DihedralGroup n) * x⁻¹ = (k⁻¹ : TauCeti.dihedralRotations n) :=
      TauCeti.conj_eq_inv_of_notMem_dihedralRotations hx k.property
    exact hinv ▸ ⟨k⁻¹, K.inv_mem hkK, rfl⟩

/-- For odd $n \ge 1$, the sum of the orders of normal subgroups of `DihedralGroup n` is
$\sigma(D_n) = 2n + \sum_{d \mid n} d$. -/
theorem normalSubgroupOrderSum_dihedralGroup_of_odd {n : ℕ} (hn : Odd n) :
    normalSubgroupOrderSum (DihedralGroup n) = 2 * n + ∑ d ∈ n.divisors, d := by
  classical
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hn
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hfin : Finite (DihedralGroup n) :=
    Nat.finite_of_card_ne_zero (by rw [DihedralGroup.nat_card]; omega)
  have := finite_normalSublattice (DihedralGroup n)
  let _ := Fintype.ofFinite (Subgroup.normalSublattice (DihedralGroup n))
  rw [normalSubgroupOrderSum_eq_sum]
  let S : Finset (Subgroup.normalSublattice (DihedralGroup n)) :=
    Finset.univ.filter fun N ↦ (N : Subgroup (DihedralGroup n)) ≤ TauCeti.dihedralRotations n
  have htop_not_S : (⊤ : Subgroup.normalSublattice (DihedralGroup n)) ∉ S := by
    intro hmem
    have hle : (⊤ : Subgroup (DihedralGroup n)) ≤ TauCeti.dihedralRotations n :=
      (Finset.mem_filter.mp hmem).2
    exact TauCeti.sr_notMem_dihedralRotations 0 (hle trivial)
  have huniv : (Finset.univ : Finset (Subgroup.normalSublattice (DihedralGroup n))) =
      insert ⊤ S := by
    ext N
    simp only [Finset.mem_univ, Finset.mem_insert, true_iff, S, Finset.mem_filter, true_and]
    rcases normal_dihedralGroup_eq_top_or_le_rotations hn (N : Subgroup (DihedralGroup n)) with
      htop | hle
    · left; exact Subtype.ext htop
    · right; exact hle
  rw [huniv, Finset.sum_insert htop_not_S]
  have htop_card : Nat.card ((⊤ : Subgroup.normalSublattice (DihedralGroup n)) :
      Subgroup (DihedralGroup n)) = 2 * n := by
    change Nat.card (⊤ : Subgroup (DihedralGroup n)) = 2 * n
    rw [Subgroup.card_top, DihedralGroup.nat_card]
  rw [htop_card]
  congr 1
  let eRot := TauCeti.dihedralRotationsMulEquiv n
  let iso : S ≃ n.divisors :=
    { toFun := fun N ↦
        let K : Subgroup (TauCeti.dihedralRotations n) :=
          (N.val : Subgroup (DihedralGroup n)).subgroupOf (TauCeti.dihedralRotations n)
        let A : AddSubgroup (ZMod n) := Subgroup.toAddSubgroup' (K.map (eRot : _ →* _))
        let d := ZMod.addSubgroupOrderIsoDivisors n A
        ⟨d.val, Nat.mem_divisors.mpr ⟨d.property, hn_pos.ne'⟩⟩
      invFun := fun d ↦
        let d' : {m : ℕ // m ∣ n} := ⟨d.val, (Nat.mem_divisors.mp d.property).1⟩
        let K : Subgroup (TauCeti.dihedralRotations n) :=
          (((ZMod.addSubgroupOrderIsoDivisors n).symm d').toSubgroup).comap (eRot : _ →* _)
        let M : Subgroup (DihedralGroup n) := K.map (TauCeti.dihedralRotations n).subtype
        ⟨⟨M, Subgroup.mem_normalSublattice_iff.mpr (normal_map_subtype_dihedralRotations K)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subgroup.map_subtype_le K⟩⟩
      left_inv := fun N ↦ Subtype.ext (Subtype.ext (by
        have hle : (N.val : Subgroup (DihedralGroup n)) ≤ TauCeti.dihedralRotations n :=
          (Finset.mem_filter.mp N.property).2
        ext x
        rw [Subgroup.mem_map]
        constructor
        · rintro ⟨a, ha, rfl⟩
          rw [Subgroup.mem_comap, RelIso.symm_apply_apply, Multiplicative.mem_toSubgroup,
            Subgroup.mem_toAddSubgroup', ofAdd_toAdd, Subgroup.mem_map] at ha
          rcases ha with ⟨b, hb, hba⟩
          have hba' : b = a := eRot.injective hba
          exact hba' ▸ hb
        · intro hx
          refine ⟨⟨x, hle hx⟩, ?_, rfl⟩
          rw [Subgroup.mem_comap, RelIso.symm_apply_apply, Multiplicative.mem_toSubgroup,
            Subgroup.mem_toAddSubgroup', ofAdd_toAdd, Subgroup.mem_map]
          exact ⟨⟨x, hle hx⟩, hx, rfl⟩))
      right_inv := fun d ↦ Subtype.ext (by
        let d' : {m : ℕ // m ∣ n} := ⟨d.val, (Nat.mem_divisors.mp d.property).1⟩
        have hsub : Subgroup.toAddSubgroup' ((((((ZMod.addSubgroupOrderIsoDivisors n).symm
            d').toSubgroup.comap (eRot : _ →* _)).map (TauCeti.dihedralRotations n).subtype)
              |>.subgroupOf (TauCeti.dihedralRotations n)).map (eRot : _ →* _)) =
            (ZMod.addSubgroupOrderIsoDivisors n).symm d' := by
          ext a
          rw [Subgroup.mem_toAddSubgroup', Subgroup.mem_map]
          constructor
          · rintro ⟨y, hy, hya⟩
            rw [Subgroup.mem_subgroupOf, Subgroup.mem_map] at hy
            rcases hy with ⟨z, hz, hzy⟩
            have hzy' : z = y := Subtype.ext hzy
            subst hzy'
            rw [Subgroup.mem_comap, Multiplicative.mem_toSubgroup] at hz
            have ha : Multiplicative.toAdd (eRot z) = a := by
              simpa using congrArg Multiplicative.toAdd hya
            exact ha ▸ hz
          · intro ha
            refine ⟨eRot.symm (Multiplicative.ofAdd a), ?_, by simp⟩
            rw [Subgroup.mem_subgroupOf, Subgroup.mem_map]
            refine ⟨eRot.symm (Multiplicative.ofAdd a), ?_, rfl⟩
            rw [Subgroup.mem_comap, Multiplicative.mem_toSubgroup]
            simpa using ha
        change (ZMod.addSubgroupOrderIsoDivisors n (Subgroup.toAddSubgroup' _)).val = d.val
        rw [hsub, RelIso.apply_symm_apply]) }
  have hcard_iso : ∀ N : S, Nat.card (N.val : Subgroup (DihedralGroup n)) = (iso N).val := by
    intro N
    have hle : (N.val : Subgroup (DihedralGroup n)) ≤ TauCeti.dihedralRotations n :=
      (Finset.mem_filter.mp N.property).2
    let K := (N.val : Subgroup (DihedralGroup n)).subgroupOf (TauCeti.dihedralRotations n)
    have h1 : Nat.card (N.val : Subgroup (DihedralGroup n)) = Nat.card K :=
      (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv).symm
    have h2 : Nat.card K = Nat.card (K.map eRot.toMonoidHom) :=
      Nat.card_congr (eRot.subgroupMap K).toEquiv
    have h3 : (iso N).val = Nat.card ↥(Subgroup.toAddSubgroup' (K.map eRot.toMonoidHom)) := by
      change (ZMod.addSubgroupOrderIsoDivisors n
        (Subgroup.toAddSubgroup' (K.map eRot.toMonoidHom))).val = _
      rw [ZMod.addSubgroupOrderIsoDivisors_apply_val]
    have h4 : Nat.card (K.map eRot.toMonoidHom) =
        Nat.card ↥(Subgroup.toAddSubgroup' (K.map eRot.toMonoidHom)) :=
      (Nat.card_congr (Multiplicative.ofAdd.subtypeEquiv
        (fun a ↦ Subgroup.mem_toAddSubgroup' (S := K.map eRot.toMonoidHom) a))).symm
    rw [h1, h2, h4, h3]
  calc ∑ N ∈ S, Nat.card (N : Subgroup (DihedralGroup n))
      = ∑ N : S, Nat.card (N.val : Subgroup (DihedralGroup n)) :=
        (Finset.sum_coe_sort S _).symm
    _ = ∑ d : n.divisors, d.val :=
        Fintype.sum_equiv iso _ (fun d : n.divisors ↦ d.val) hcard_iso
    _ = ∑ d ∈ n.divisors, d := Finset.sum_coe_sort n.divisors (fun d : ℕ ↦ d)

/-- For odd $n \ge 1$, `DihedralGroup n` is a Leinster group if and only if $n$ is a perfect
number. -/
theorem isLeinster_dihedralGroup_iff_perfect_of_odd {n : ℕ} (hn : Odd n) :
    IsLeinster (DihedralGroup n) ↔ Nat.Perfect n := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hn
  have : Finite (DihedralGroup n) :=
    Nat.finite_of_card_ne_zero (by rw [DihedralGroup.nat_card]; omega)
  rw [isLeinster_iff, normalSubgroupOrderSum_dihedralGroup_of_odd hn, DihedralGroup.nat_card,
    Nat.perfect_iff_sum_divisors_eq_two_mul hn_pos]
  omega

/-- No dihedral group $D_{pqr}$ with odd primes $p < q < r$ is a Leinster group. -/
theorem not_isLeinster_dihedralGroup_of_odd_three_primes {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp2 : 2 < p) (hpq : p < q) (hqr : q < r) :
    ¬ IsLeinster (DihedralGroup (p * q * r)) := by
  have hodd : Odd (p * q * r) := by
    have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
    have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
    have hr_odd : Odd r := hr.odd_of_ne_two (by omega)
    exact (hp_odd.mul hq_odd).mul hr_odd
  rw [isLeinster_dihedralGroup_iff_perfect_of_odd hodd]
  have hpos : 0 < p * q * r := mul_pos (mul_pos hp.pos hq.pos) hr.pos
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul hpos]
  have hcop_pq : p.Coprime q := (Nat.coprime_primes hp hq).mpr (by omega)
  have hcop_pqr : (p * q).Coprime r :=
    Nat.Coprime.mul_left ((Nat.coprime_primes hp hr).mpr (by omega))
      ((Nat.coprime_primes hq hr).mpr (by omega))
  have hsum : ∑ d ∈ (p * q * r).divisors, d = (1 + p) * (1 + q) * (1 + r) := by
    rw [hcop_pqr.sum_divisors_mul, hcop_pq.sum_divisors_mul,
      hp.divisors, hq.divisors, hr.divisors,
      Finset.sum_pair hp.ne_one.symm, Finset.sum_pair hq.ne_one.symm,
      Finset.sum_pair hr.ne_one.symm]
  rw [hsum]
  have hq5 : 5 ≤ q := by
    by_contra hlt
    have h34 : q = 3 ∨ q = 4 := by omega
    rcases h34 with rfl | rfl <;> [omega; exact (by decide : ¬ Nat.Prime 4) hq]
  have hr7 : 7 ≤ r := by
    by_contra hlt
    have h6 : r = 6 := by omega
    rw [h6] at hr
    exact (by decide : ¬ Nat.Prime 6) hr
  have hb1 : 3 * (1 + p) ≤ 4 * p := by omega
  have hb2 : 5 * (1 + q) ≤ 6 * q := by omega
  have hb3 : 7 * (1 + r) ≤ 8 * r := by omega
  have hprod : 105 * ((1 + p) * (1 + q) * (1 + r)) ≤ 192 * (p * q * r) := by
    calc 105 * ((1 + p) * (1 + q) * (1 + r))
        = (3 * (1 + p)) * (5 * (1 + q)) * (7 * (1 + r)) := by ring
      _ ≤ (4 * p) * (6 * q) * (8 * r) := by gcongr
      _ = 192 * (p * q * r) := by ring
  nlinarith

/-- Witness: the cyclic group $\mathbb{Z}/6\mathbb{Z}$ is a Leinster group. -/
theorem isLeinster_multiplicative_zmod_six : IsLeinster (Multiplicative (ZMod 6)) := by
  rw [isLeinster_iff_isCyclic_and_perfect_of_isMulCommutative]
  refine ⟨inferInstance, ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  decide

/-- Witness: the cyclic group $\mathbb{Z}/28\mathbb{Z}$ is a Leinster group. -/
theorem isLeinster_multiplicative_zmod_twentyeight : IsLeinster (Multiplicative (ZMod 28)) := by
  rw [isLeinster_iff_isCyclic_and_perfect_of_isMulCommutative]
  refine ⟨inferInstance, ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  decide

/-- Witness: the symmetric group $D_3 \cong S_3$ is not a Leinster group. -/
theorem not_isLeinster_dihedralGroup_three : ¬ IsLeinster (DihedralGroup 3) := by
  rw [isLeinster_dihedralGroup_iff_perfect_of_odd (by decide : Odd 3)]
  decide

end ParityAndDihedral

end Group

end
