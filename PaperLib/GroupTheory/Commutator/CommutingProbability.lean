module

public import Mathlib.Data.Rat.Floor
public import Mathlib.GroupTheory.CommutingProbability

import Mathlib.GroupTheory.ClassEquation
import TauCeti.Algebra.Group.Conj
import TauCeti.GroupTheory.Commutator.Basic
import TauCeti.GroupTheory.Commutator.Map
import TauCeti.GroupTheory.Commutator.Product
import TauCeti.GroupTheory.Commutator.Subgroup
import TauCeti.GroupTheory.SpecificGroups.KleinFour

/-!
# Commuting Probability, Gustafson's `5 / 8` Gap, and Isoclinic `5 / 8` Rigidity

For a finite group `G`, Mathlib's commuting probability
`commProb G = Nat.card { p : G × G // Commute p.1 p.2 } / (Nat.card G : ℚ) ^ 2` equals the ratio
`Nat.card (ConjClasses G) / Nat.card G` of conjugacy classes to group elements. Following
William H. Gustafson (1973), this module establishes the central-index and smallest-prime upper
bounds on `commProb G`, proves the universal `(5 / 8, 1)` commutativity gap (refined to
`(11 / 27, 1)` on finite groups of odd order), derives the exact commuting-probability formula for
groups whose derived subgroup has order `2`, characterizes the extremal value `commProb G = 5 / 8`
via central index `4` and central-quotient isomorphism with the Klein four-group, and evaluates
`commProb` on `DihedralGroup 4`, `Equiv.Perm (Fin 3)`, and `DihedralGroup 5`.

## Main declarations

- **Unconditional conjugacy-class and central-index bounds**:
  `Group.two_mul_card_conjClasses_le_card_add_card_center`,
  `commProb_le_one_add_inv_index_center`,
  `index_center_mul_two_mul_commProb_sub_one_le_one`,
  `cast_index_center_le_inv_two_mul_commProb_sub_one`,
  `index_center_le_floor_inv_two_mul_commProb_sub_one`.
- **Prime-refined non-commutative gap and smallest-prime specializations**:
  `Group.mul_card_conjClasses_le_card_add_sub_one_mul_card_center`,
  `Subgroup.sq_le_index_center_of_forall_subgroup_quotient_center`,
  `commProb_le_of_forall_subgroup_quotient_center`,
  `commProb_prime_gap_lt_add_one_div_two_mul`,
  `commProb_prime_gap_strictAntiOn`,
  `commProb_le_minFac_index_center_gap_of_not_isMulCommutative`,
  `commProb_le_minFac_card_gap_of_not_isMulCommutative`.
- **Gustafson's `5 / 8` theorem and odd-order `11 / 27` refinement**:
  `commProb_le_five_eighths_of_not_isMulCommutative`,
  `five_eighths_lt_commProb_iff_isMulCommutative`,
  `commProb_le_eleven_twenty_sevenths_of_odd_card_of_not_isMulCommutative`,
  `eleven_twenty_sevenths_lt_commProb_iff_isMulCommutative_of_odd_card`.
- **Exact formula for derived subgroups of order `2`**:
  `Subgroup.commutator_le_center_of_card_commutator_eq_two`,
  `ConjClasses.carrier_mk_eq_smul_commutator_of_card_commutator_eq_two`,
  `ConjClasses.card_carrier_mk_eq_two_of_card_commutator_eq_two`,
  `Subgroup.index_centralizer_eq_two_of_card_commutator_eq_two`,
  `Group.two_mul_card_conjClasses_eq_card_add_card_center_of_card_commutator_eq_two`,
  `Group.card_conjClasses_eq_of_card_commutator_eq_two`,
  `commProb_eq_one_add_inv_index_center_of_card_commutator_eq_two`.
- **Characterization of the `5 / 8` extremum**:
  `Subgroup.index_center_eq_four_iff_nonempty_quotient_center_mulEquiv_kleinFour`,
  `commProb_eq_five_eighths_iff_index_center_eq_four`,
  `commProb_eq_five_eighths_iff_nonempty_quotient_center_mulEquiv_kleinFour`,
  `tfae_commProb_eq_five_eighths`,
  `Subgroup.card_commutator_eq_two_of_index_center_eq_four`,
  `Subgroup.commutator_le_center_of_index_center_eq_four`,
  `card_commutator_eq_two_of_commProb_eq_five_eighths`,
  `commutator_le_center_of_commProb_eq_five_eighths`.
- **Explicit finite-group witnesses (`D₄`, `S₃`, `D₅`)**:
  `DihedralGroup.card_center_four`, `DihedralGroup.index_center_four`,
  `DihedralGroup.card_commutator_four`, `DihedralGroup.commProb_four`,
  `Equiv.Perm.index_center_fin_three`, `Equiv.Perm.commProb_fin_three`,
  `DihedralGroup.index_center_five`, `DihedralGroup.commProb_five`.

## References

* Rashid Rezaei, Francesco G. Russo, *Bounds for the relative n-th nilpotency degree in compact
  groups*, arXiv:0910.4716 (2009) (source licensed under CC BY 3.0).
-/

public section

open scoped BigOperators Pointwise commutatorElement IsMulCommutative

/-! ### Conjugacy-class counting and unconditional central-index bounds -/

section CentralIndexBound

variable {G : Type*} [Group G]

private lemma index_centralizer_ne_one_of_notMem_center {x : G} (hx : x ∉ Subgroup.center G) :
    (Subgroup.centralizer ({x} : Set G)).index ≠ 1 := by
  intro h1
  rw [Subgroup.index_eq_one] at h1
  apply hx
  rw [Subgroup.mem_center_iff]
  intro g
  have hg : g ∈ Subgroup.centralizer ({x} : Set G) := h1 ▸ Subgroup.mem_top g
  exact Subgroup.mem_centralizer_singleton_iff.mp hg

private lemma notMem_center_of_mem_noncenter [Finite G] {x : G}
    (hc : (ConjClasses.mk x).carrier.Nontrivial) : x ∉ Subgroup.center G := by
  intro hxZ
  have h1 : (ConjClasses.mk x).carrier.ncard = 1 :=
    ConjClasses.ncard_carrier_mk_of_mem_center hxZ
  have hgt1 : 1 < (ConjClasses.mk x).carrier.ncard :=
    (Set.one_lt_ncard (Set.toFinite _)).mpr hc
  omega

/-- If every non-central element `x ∉ Subgroup.center G` of a finite group `G` has centralizer
index at least `p` (`1 ≤ p`), then
`p * Nat.card (ConjClasses G) ≤ Nat.card G + (p - 1) * Nat.card ↥(Subgroup.center G)`. -/
theorem Group.mul_card_conjClasses_le_card_add_sub_one_mul_card_center [Finite G] {p : ℕ}
    (hp : 1 ≤ p)
    (hcent : ∀ x : G, x ∉ Subgroup.center G → p ≤ (Subgroup.centralizer ({x} : Set G)).index) :
    p * Nat.card (ConjClasses G) ≤
      Nat.card G + (p - 1) * Nat.card ↥(Subgroup.center G) := by
  classical
  have := Fintype.ofFinite G
  have hp_carrier : ∀ c ∈ (ConjClasses.noncenter G).toFinset, p ≤ c.carrier.toFinset.card := by
    intro c hc
    obtain ⟨x, rfl⟩ := ConjClasses.exists_rep c
    rw [Set.mem_toFinset, ConjClasses.mem_noncenter] at hc
    have hx : x ∉ Subgroup.center G := notMem_center_of_mem_noncenter hc
    have hcard_eq : (ConjClasses.mk x).carrier.toFinset.card =
        (Subgroup.centralizer ({x} : Set G)).index := by
      rw [← Set.ncard_eq_toFinset_card', ConjClasses.ncard_carrier_mk]
    exact hcard_eq ▸ hcent x hx
  have hpart := Group.card_center_add_sum_card_noncenter_eq_card G
  have hbij : Fintype.card (Subgroup.center G) =
      Fintype.card ((ConjClasses.noncenter G)ᶜ : Set _) :=
    Fintype.card_congr ((ConjClasses.mk_bijOn G).equiv _)
  have hsdiff : Fintype.card ((ConjClasses.noncenter G)ᶜ : Set _) +
      (ConjClasses.noncenter G).toFinset.card = Fintype.card (ConjClasses G) := by
    rw [← Set.toFinset_card, Set.toFinset_compl, Finset.compl_eq_univ_sdiff]
    exact Finset.card_sdiff_add_card_eq_card (ConjClasses.noncenter G).toFinset.subset_univ
  have hsum : p * (ConjClasses.noncenter G).toFinset.card ≤
      ∑ c ∈ (ConjClasses.noncenter G).toFinset, c.carrier.toFinset.card := by
    simpa only [Finset.sum_const, smul_eq_mul, mul_comm] using Finset.sum_le_sum hp_carrier
  simp only [Nat.card_eq_fintype_card]
  have hmul : p * Fintype.card (ConjClasses G) =
      p * Fintype.card (Subgroup.center G) + p * (ConjClasses.noncenter G).toFinset.card := by
    rw [← hsdiff, ← hbij, mul_add]
  have hp1 : p = 1 + (p - 1) := by omega
  nlinarith

/-- Every finite group `G` satisfies
`2 * Nat.card (ConjClasses G) ≤ Nat.card G + Nat.card ↥(Subgroup.center G)`, since central elements
form singleton conjugacy classes and non-central conjugacy classes have cardinality at least `2`. -/
theorem Group.two_mul_card_conjClasses_le_card_add_card_center [Finite G] :
    2 * Nat.card (ConjClasses G) ≤ Nat.card G + Nat.card ↥(Subgroup.center G) := by
  simpa only [Nat.reduceSub, one_mul] using
    Group.mul_card_conjClasses_le_card_add_sub_one_mul_card_center (G := G) (p := 2)
    (by decide) fun x hx ↦ by
      have hpos : 0 < (Subgroup.centralizer ({x} : Set G)).index := Subgroup.index_pos
      have hne1 := index_centralizer_ne_one_of_notMem_center hx
      omega

/-- Unconditional central-index upper bound on the commuting probability of a finite group:
`commProb G ≤ (1 + ((Subgroup.center G).index : ℚ)⁻¹) / 2`. -/
theorem commProb_le_one_add_inv_index_center [Finite G] :
    commProb G ≤ (1 + ((Subgroup.center G).index : ℚ)⁻¹) / 2 := by
  have hG_pos : (0 : ℚ) < Nat.card G := Nat.cast_pos.mpr Nat.card_pos
  have hm_pos : (0 : ℚ) < (Subgroup.center G).index := Nat.cast_pos.mpr Subgroup.index_pos
  have hG_split : (Nat.card G : ℚ) =
      (Nat.card ↥(Subgroup.center G) : ℚ) * ((Subgroup.center G).index : ℚ) := by
    exact_mod_cast (Subgroup.center G).card_mul_index.symm
  have hconj_rat : 2 * (Nat.card (ConjClasses G) : ℚ) ≤
      (Nat.card G : ℚ) + (Nat.card ↥(Subgroup.center G) : ℚ) := by
    exact_mod_cast Group.two_mul_card_conjClasses_le_card_add_card_center (G := G)
  rw [commProb_def', div_le_div_iff₀ hG_pos two_pos]
  calc (Nat.card (ConjClasses G) : ℚ) * 2
      = 2 * (Nat.card (ConjClasses G) : ℚ) := mul_comm _ _
    _ ≤ (Nat.card G : ℚ) + (Nat.card ↥(Subgroup.center G) : ℚ) := hconj_rat
    _ = (1 + ((Subgroup.center G).index : ℚ)⁻¹) * (Nat.card G : ℚ) := by
        rw [hG_split]
        have hm_ne : ((Subgroup.center G).index : ℚ) ≠ 0 := hm_pos.ne'
        field_simp

/-- Cleared-denominator central-index inequality for the commuting probability of a finite group:
`((Subgroup.center G).index : ℚ) * (2 * commProb G - 1) ≤ 1`. -/
theorem index_center_mul_two_mul_commProb_sub_one_le_one [Finite G] :
    ((Subgroup.center G).index : ℚ) * (2 * commProb G - 1) ≤ 1 := by
  have hm_pos : (0 : ℚ) < (Subgroup.center G).index := Nat.cast_pos.mpr Subgroup.index_pos
  have hbound := commProb_le_one_add_inv_index_center (G := G)
  have hsub : 2 * commProb G - 1 ≤ ((Subgroup.center G).index : ℚ)⁻¹ := by linarith
  calc ((Subgroup.center G).index : ℚ) * (2 * commProb G - 1)
      ≤ ((Subgroup.center G).index : ℚ) * ((Subgroup.center G).index : ℚ)⁻¹ :=
        mul_le_mul_of_nonneg_left hsub hm_pos.le
    _ = 1 := mul_inv_cancel₀ hm_pos.ne'

/-- Whenever `1 / 2 < commProb G` in a finite group `G`, the central index is bounded in `ℚ` by
`(2 * commProb G - 1)⁻¹`. -/
theorem cast_index_center_le_inv_two_mul_commProb_sub_one [Finite G] (h : 1 / 2 < commProb G) :
    ((Subgroup.center G).index : ℚ) ≤ (2 * commProb G - 1)⁻¹ := by
  have hpos : 0 < 2 * commProb G - 1 := by linarith
  rw [← one_div, le_div_iff₀ hpos]
  exact index_center_mul_two_mul_commProb_sub_one_le_one (G := G)

/-- Whenever `1 / 2 < commProb G` in a finite group `G`, the central index is bounded by the
natural floor `⌊(2 * commProb G - 1)⁻¹⌋₊`. -/
theorem index_center_le_floor_inv_two_mul_commProb_sub_one [Finite G] (h : 1 / 2 < commProb G) :
    (Subgroup.center G).index ≤ ⌊(2 * commProb G - 1)⁻¹⌋₊ :=
  Nat.le_floor (cast_index_center_le_inv_two_mul_commProb_sub_one h)

end CentralIndexBound

/-! ### Prime-refined gap and Gustafson's `5 / 8` theorem -/

section PrimeRefinedGap

variable {G : Type*} [Group G]

/-- In any non-commutative group `G`, if every nontrivial proper subgroup `H` of the central
quotient `G ⧸ Subgroup.center G` satisfies `p ≤ Nat.card H` and `p ≤ H.index`, then
`p ^ 2 ≤ (Subgroup.center G).index` (unless `(Subgroup.center G).index = 0` is infinite, in which
case some factor `Nat.card H` or `H.index` vanishes so `p = 0` automatically). -/
theorem Subgroup.sq_le_index_center_of_forall_subgroup_quotient_center
    (hG : ¬ IsMulCommutative G) {p : ℕ}
    (hsub : ∀ H : Subgroup (G ⧸ Subgroup.center G),
      H ≠ ⊥ → H ≠ ⊤ → p ≤ Nat.card H ∧ p ≤ H.index) :
    p ^ 2 ≤ (Subgroup.center G).index := by
  have hQ_nt : Nontrivial (G ⧸ Subgroup.center G) :=
    QuotientGroup.nontrivial_iff.mpr fun htop ↦ hG (Subgroup.center_eq_top_iff.mp htop)
  have hQ_ncyc : ¬ IsCyclic (G ⧸ Subgroup.center G) :=
    fun hcyc ↦ hG (@isMulCommutative_of_isCyclic_quotient_center_self G _ hcyc)
  obtain ⟨u, hu1⟩ := exists_ne (1 : G ⧸ Subgroup.center G)
  have hbot : Subgroup.zpowers u ≠ ⊥ := Subgroup.zpowers_ne_bot.mpr hu1
  have htop : Subgroup.zpowers u ≠ ⊤ := fun ht ↦
    hQ_ncyc ⟨⟨u, fun v ↦ Subgroup.mem_zpowers_iff.mp (ht ▸ Subgroup.mem_top v)⟩⟩
  obtain ⟨hcardH, hidxH⟩ := hsub (Subgroup.zpowers u) hbot htop
  calc p ^ 2 = p * p := sq p
    _ ≤ Nat.card ↥(Subgroup.zpowers u) * (Subgroup.zpowers u).index :=
        Nat.mul_le_mul hcardH hidxH
    _ = Nat.card (G ⧸ Subgroup.center G) := (Subgroup.zpowers u).card_mul_index
    _ = (Subgroup.center G).index := rfl

/-- Prime-refined commuting-probability bound for non-commutative finite groups: if `2 ≤ p` and
every nontrivial proper subgroup `H` of `G ⧸ Subgroup.center G` satisfies `p ≤ Nat.card H` and
`p ≤ H.index`, then `p ^ 2 ≤ (Subgroup.center G).index` and
`commProb G ≤ ((p : ℚ) ^ 2 + p - 1) / (p : ℚ) ^ 3`. -/
theorem commProb_le_of_forall_subgroup_quotient_center [Finite G]
    (hG : ¬ IsMulCommutative G) {p : ℕ} (hp : 2 ≤ p)
    (hsub : ∀ H : Subgroup (G ⧸ Subgroup.center G),
      H ≠ ⊥ → H ≠ ⊤ → p ≤ Nat.card H ∧ p ≤ H.index) :
    p ^ 2 ≤ (Subgroup.center G).index ∧
      commProb G ≤ ((p : ℚ) ^ 2 + p - 1) / (p : ℚ) ^ 3 := by
  have hm_ge : p ^ 2 ≤ (Subgroup.center G).index :=
    Subgroup.sq_le_index_center_of_forall_subgroup_quotient_center hG hsub
  refine ⟨hm_ge, ?_⟩
  let π := QuotientGroup.mk' (Subgroup.center G)
  have hπ_surj : Function.Surjective π := QuotientGroup.mk'_surjective _
  have hcent : ∀ x : G, x ∉ Subgroup.center G → p ≤ (Subgroup.centralizer ({x} : Set G)).index := by
    intro x hx
    have hZ_le_Cx : Subgroup.center G ≤ Subgroup.centralizer ({x} : Set G) := fun z hz ↦
      Subgroup.mem_centralizer_singleton_iff.mpr (Subgroup.mem_center_iff.mp hz x).symm
    have hbot : (Subgroup.centralizer ({x} : Set G)).map π ≠ ⊥ := by
      intro hb
      have hxH : π x ∈ (Subgroup.centralizer ({x} : Set G)).map π :=
        ⟨x, Subgroup.mem_centralizer_singleton_iff.mpr rfl, rfl⟩
      rw [hb, Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hxH
      exact hx hxH
    have htop : (Subgroup.centralizer ({x} : Set G)).map π ≠ ⊤ := by
      intro ht
      have hidx1 : (Subgroup.centralizer ({x} : Set G)).index = 1 := by
        rw [← (Subgroup.centralizer ({x} : Set G)).index_map_eq hπ_surj
          (by simpa only [π, QuotientGroup.ker_mk'] using hZ_le_Cx), ht, Subgroup.index_top]
      exact index_centralizer_ne_one_of_notMem_center hx hidx1
    rw [← (Subgroup.centralizer ({x} : Set G)).index_map_eq hπ_surj
      (by simpa only [π, QuotientGroup.ker_mk'] using hZ_le_Cx)]
    exact (hsub ((Subgroup.centralizer ({x} : Set G)).map π) hbot htop).2
  have hp_conj := Group.mul_card_conjClasses_le_card_add_sub_one_mul_card_center (G := G)
    (show 1 ≤ p by omega) hcent
  have hG_pos : (0 : ℚ) < Nat.card G := Nat.cast_pos.mpr Nat.card_pos
  have hp_pos : (0 : ℚ) < p := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℚ) < (Subgroup.center G).index := Nat.cast_pos.mpr Subgroup.index_pos
  have hp1_cast : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := Nat.cast_sub (by omega)
  have hG_split : (Nat.card G : ℚ) =
      (Nat.card ↥(Subgroup.center G) : ℚ) * ((Subgroup.center G).index : ℚ) := by
    exact_mod_cast (Subgroup.center G).card_mul_index.symm
  have hp_conj_rat : (p : ℚ) * (Nat.card (ConjClasses G) : ℚ) ≤
      (Nat.card G : ℚ) + ((p : ℚ) - 1) * (Nat.card ↥(Subgroup.center G) : ℚ) := by
    have hq : ((p * Nat.card (ConjClasses G) : ℕ) : ℚ) ≤
        ((Nat.card G + (p - 1) * Nat.card ↥(Subgroup.center G) : ℕ) : ℚ) :=
      Nat.cast_le.mpr hp_conj
    simpa only [Nat.cast_mul, Nat.cast_add, hp1_cast] using hq
  have hstep1 : commProb G ≤
      (1 + ((p : ℚ) - 1) * ((Subgroup.center G).index : ℚ)⁻¹) / (p : ℚ) := by
    rw [commProb_def', div_le_div_iff₀ hG_pos hp_pos]
    calc (Nat.card (ConjClasses G) : ℚ) * (p : ℚ)
        = (p : ℚ) * (Nat.card (ConjClasses G) : ℚ) := mul_comm _ _
      _ ≤ (Nat.card G : ℚ) + ((p : ℚ) - 1) * (Nat.card ↥(Subgroup.center G) : ℚ) := hp_conj_rat
      _ = (1 + ((p : ℚ) - 1) * ((Subgroup.center G).index : ℚ)⁻¹) * (Nat.card G : ℚ) := by
          rw [hG_split]
          have hm_ne : ((Subgroup.center G).index : ℚ) ≠ 0 := hm_pos.ne'
          field_simp
  have hm_inv_le : ((Subgroup.center G).index : ℚ)⁻¹ ≤ ((p : ℚ) ^ 2)⁻¹ :=
    inv_anti₀ (pow_pos hp_pos 2) (by exact_mod_cast hm_ge)
  have hp_sub_nonneg : (0 : ℚ) ≤ (p : ℚ) - 1 := by
    have : (1 : ℚ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
    linarith
  calc commProb G
      ≤ (1 + ((p : ℚ) - 1) * ((Subgroup.center G).index : ℚ)⁻¹) / (p : ℚ) := hstep1
    _ ≤ (1 + ((p : ℚ) - 1) * ((p : ℚ) ^ 2)⁻¹) / (p : ℚ) := by gcongr
    _ = ((p : ℚ) ^ 2 + p - 1) / (p : ℚ) ^ 3 := by
        have hp_ne : (p : ℚ) ≠ 0 := hp_pos.ne'
        field_simp
        ring

/-- For every integer `p ≥ 2`, the prime-refined non-commutative upper bound
`((p : ℚ) ^ 2 + p - 1) / (p : ℚ) ^ 3` is strictly smaller than `((p : ℚ) + 1) / (2 * p)`. -/
theorem commProb_prime_gap_lt_add_one_div_two_mul {p : ℕ} (hp : 2 ≤ p) :
    ((p : ℚ) ^ 2 + p - 1) / (p : ℚ) ^ 3 < ((p : ℚ) + 1) / (2 * (p : ℚ)) := by
  have hp_rat : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hp_pos : (0 : ℚ) < p := by linarith
  rw [div_lt_div_iff₀ (pow_pos hp_pos 3) (by positivity)]
  have hdiff : ((p : ℚ) + 1) * (p : ℚ) ^ 3 - ((p : ℚ) ^ 2 + p - 1) * (2 * (p : ℚ)) =
      (p : ℚ) * ((p : ℚ) - 1) * ((p : ℚ) ^ 2 - 2) := by ring
  have hp1_pos : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have hp2_pos : (0 : ℚ) < (p : ℚ) ^ 2 - 2 := by nlinarith
  have hprod_pos : (0 : ℚ) < (p : ℚ) * ((p : ℚ) - 1) * ((p : ℚ) ^ 2 - 2) := by positivity
  linarith

/-- The rational bound `p ↦ ((p : ℚ) ^ 2 + p - 1) / (p : ℚ) ^ 3` is strictly decreasing on
`{p : ℕ | 2 ≤ p}`. -/
theorem commProb_prime_gap_strictAntiOn :
    StrictAntiOn (fun p : ℕ ↦ ((p : ℚ) ^ 2 + p - 1) / (p : ℚ) ^ 3) {p : ℕ | 2 ≤ p} := by
  intro p hp q hq hpq
  have hp_rat : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hq2 : (2 : ℚ) ≤ q := by exact_mod_cast hq
  have hq_rat : (p : ℚ) + 1 ≤ q := by exact_mod_cast (Nat.succ_le_of_lt hpq)
  have hp_pos : (0 : ℚ) < p := by linarith
  have hq_pos : (0 : ℚ) < q := by linarith [hq2]
  rw [div_lt_div_iff₀ (pow_pos hq_pos 3) (pow_pos hp_pos 3)]
  set d : ℚ := (q : ℚ) - p
  have hd : (q : ℚ) = p + d := by ring
  have hd_pos : (0 : ℚ) < d := by linarith
  rw [hd]
  have hdiff : ((p : ℚ) ^ 2 + p - 1) * ((p : ℚ) + d) ^ 3 -
      (((p : ℚ) + d) ^ 2 + ((p : ℚ) + d) - 1) * (p : ℚ) ^ 3 =
      d * (((p : ℚ) ^ 4 + 2 * (p : ℚ) ^ 3 - 3 * (p : ℚ) ^ 2) +
        d * ((2 * (p : ℚ) ^ 3 + 3 * (p : ℚ) ^ 2 - 3 * p) +
          d * ((p : ℚ) ^ 2 + p - 1))) := by ring
  have ht3 : (0 : ℚ) < (p : ℚ) ^ 2 + p - 1 := by nlinarith
  have ht2 : (0 : ℚ) < 2 * (p : ℚ) ^ 3 + 3 * (p : ℚ) ^ 2 - 3 * p := by nlinarith
  have ht1 : (0 : ℚ) < (p : ℚ) ^ 4 + 2 * (p : ℚ) ^ 3 - 3 * (p : ℚ) ^ 2 := by
    have hfac : (p : ℚ) ^ 4 + 2 * (p : ℚ) ^ 3 - 3 * (p : ℚ) ^ 2 =
        (p : ℚ) ^ 2 * ((p : ℚ) ^ 2 + 2 * p - 3) := by ring
    have hquad : (0 : ℚ) < (p : ℚ) ^ 2 + 2 * p - 3 := by nlinarith
    rw [hfac]
    positivity
  have hpos : (0 : ℚ) < d * (((p : ℚ) ^ 4 + 2 * (p : ℚ) ^ 3 - 3 * (p : ℚ) ^ 2) +
      d * ((2 * (p : ℚ) ^ 3 + 3 * (p : ℚ) ^ 2 - 3 * p) +
        d * ((p : ℚ) ^ 2 + p - 1))) := by positivity
  linarith

private lemma forall_subgroup_ge_minFac_of_dvd [Finite G]
    (hG : ¬ IsMulCommutative G) {n : ℕ} (hn_pos : 0 < n)
    (hdvd : (Subgroup.center G).index ∣ n) :
    2 ≤ n.minFac ∧ ∀ H : Subgroup (G ⧸ Subgroup.center G),
      H ≠ ⊥ → H ≠ ⊤ → n.minFac ≤ Nat.card H ∧ n.minFac ≤ H.index := by
  have hm_ne1 : (Subgroup.center G).index ≠ 1 := fun h1 ↦
    hG (Subgroup.center_eq_top_iff.mp (Subgroup.index_eq_one.mp h1))
  have hm_le_n : (Subgroup.center G).index ≤ n := Nat.le_of_dvd hn_pos hdvd
  have hm_pos : 0 < (Subgroup.center G).index := Subgroup.index_pos
  have hn_ne1 : n ≠ 1 := by omega
  refine ⟨(Nat.minFac_prime hn_ne1).two_le, fun H hbot htop ↦ ⟨?_, ?_⟩⟩
  · have : Nontrivial H := Subgroup.bot_or_nontrivial H |>.resolve_left hbot
    exact Nat.minFac_le_of_dvd Finite.one_lt_card ((Subgroup.card_subgroup_dvd_card H).trans hdvd)
  · have hidx_pos : 0 < H.index := Subgroup.index_pos
    have hidx_ne1 : H.index ≠ 1 := mt Subgroup.index_eq_one.mp htop
    exact Nat.minFac_le_of_dvd (by omega) ((Subgroup.index_dvd_card H).trans hdvd)

/-- Smallest-prime-divisor commuting-probability bound on the central index: for every
non-commutative finite group `G`, setting `p = ((Subgroup.center G).index).minFac` gives
`p ^ 2 ≤ (Subgroup.center G).index` and `commProb G ≤ ((p : ℚ) ^ 2 + p - 1) / (p : ℚ) ^ 3`. -/
theorem commProb_le_minFac_index_center_gap_of_not_isMulCommutative [Finite G]
    (hG : ¬ IsMulCommutative G) :
    let p := ((Subgroup.center G).index).minFac
    p ^ 2 ≤ (Subgroup.center G).index ∧
      commProb G ≤ ((p : ℚ) ^ 2 + p - 1) / (p : ℚ) ^ 3 := by
  obtain ⟨hp2, hsub⟩ := forall_subgroup_ge_minFac_of_dvd hG Subgroup.index_pos dvd_rfl
  exact commProb_le_of_forall_subgroup_quotient_center hG hp2 hsub

/-- Smallest-prime-divisor commuting-probability bound on the group order: for every
non-commutative finite group `G`, setting `p = (Nat.card G).minFac` gives
`p ^ 2 ≤ (Subgroup.center G).index` and `commProb G ≤ ((p : ℚ) ^ 2 + p - 1) / (p : ℚ) ^ 3`. -/
theorem commProb_le_minFac_card_gap_of_not_isMulCommutative [Finite G]
    (hG : ¬ IsMulCommutative G) :
    let p := (Nat.card G).minFac
    p ^ 2 ≤ (Subgroup.center G).index ∧
      commProb G ≤ ((p : ℚ) ^ 2 + p - 1) / (p : ℚ) ^ 3 := by
  obtain ⟨hp2, hsub⟩ := forall_subgroup_ge_minFac_of_dvd hG Nat.card_pos
    (Subgroup.index_dvd_card (Subgroup.center G))
  exact commProb_le_of_forall_subgroup_quotient_center hG hp2 hsub

/-- **Gustafson's `5 / 8` theorem**: every non-commutative finite group `G` satisfies
`commProb G ≤ 5 / 8`. -/
theorem commProb_le_five_eighths_of_not_isMulCommutative [Finite G]
    (hG : ¬ IsMulCommutative G) : commProb G ≤ 5 / 8 := by
  obtain ⟨hp2, hsub⟩ := forall_subgroup_ge_minFac_of_dvd hG Subgroup.index_pos dvd_rfl
  have hbound := (commProb_le_of_forall_subgroup_quotient_center hG hp2 hsub).2
  have hmono : (((((Subgroup.center G).index).minFac : ℚ) ^ 2 +
      ((Subgroup.center G).index).minFac - 1) /
      (((Subgroup.center G).index).minFac : ℚ) ^ 3) ≤
      ((2 : ℚ) ^ 2 + 2 - 1) / (2 : ℚ) ^ 3 :=
    commProb_prime_gap_strictAntiOn.antitoneOn (Set.mem_ofPred.mpr (le_rfl)) hp2 hp2
  exact hbound.trans (by norm_num at hmono ⊢; exact hmono)

/-- **Gustafson's `(5 / 8, 1)` commutativity gap**: a finite group `G` satisfies
`5 / 8 < commProb G` if and only if `G` is commutative (in which case `commProb G = 1`). -/
theorem five_eighths_lt_commProb_iff_isMulCommutative [Finite G] :
    5 / 8 < commProb G ↔ IsMulCommutative G := by
  refine ⟨fun hlt ↦ by_contra fun hG ↦ ?_, fun hcomm ↦ ?_⟩
  · linarith [commProb_le_five_eighths_of_not_isMulCommutative hG]
  · rw [commProb_eq_one_iff.mpr hcomm]
    norm_num

/-- **Odd-order `11 / 27` commuting-probability theorem**: every non-commutative finite group `G`
of odd order satisfies `commProb G ≤ 11 / 27`. -/
theorem commProb_le_eleven_twenty_sevenths_of_odd_card_of_not_isMulCommutative [Finite G]
    (hodd : Odd (Nat.card G)) (hG : ¬ IsMulCommutative G) : commProb G ≤ 11 / 27 := by
  obtain ⟨hp2, hsub⟩ := forall_subgroup_ge_minFac_of_dvd hG Nat.card_pos
    (Subgroup.index_dvd_card (Subgroup.center G))
  have hp_ne2 : (Nat.card G).minFac ≠ 2 := fun h2 ↦
    hodd.not_two_dvd_nat (h2 ▸ Nat.minFac_dvd (Nat.card G))
  have hp3 : 3 ≤ (Nat.card G).minFac := by omega
  have hbound := (commProb_le_of_forall_subgroup_quotient_center hG hp2 hsub).2
  have hmono : ((((Nat.card G).minFac : ℚ) ^ 2 + (Nat.card G).minFac - 1) /
      ((Nat.card G).minFac : ℚ) ^ 3) ≤ ((3 : ℚ) ^ 2 + 3 - 1) / (3 : ℚ) ^ 3 :=
    commProb_prime_gap_strictAntiOn.antitoneOn (Set.mem_ofPred.mpr (by decide)) hp2 hp3
  exact hbound.trans (by norm_num at hmono ⊢; exact hmono)

/-- For a finite group `G` of odd order, `11 / 27 < commProb G` if and only if `G` is
commutative. -/
theorem eleven_twenty_sevenths_lt_commProb_iff_isMulCommutative_of_odd_card [Finite G]
    (hodd : Odd (Nat.card G)) : 11 / 27 < commProb G ↔ IsMulCommutative G := by
  refine ⟨fun hlt ↦ by_contra fun hG ↦ ?_, fun hcomm ↦ ?_⟩
  · linarith [commProb_le_eleven_twenty_sevenths_of_odd_card_of_not_isMulCommutative hodd hG]
  · rw [commProb_eq_one_iff.mpr hcomm]
    norm_num

end PrimeRefinedGap

/-! ### Exact formula for derived subgroups of order two -/

section DerivedOrderTwo

variable {G : Type*} [Group G]

private lemma card_smul_subgroup_eq {x : G} (H : Subgroup G) :
    Nat.card ↥(x • (H : Set G)) = Nat.card ↥H := by
  refine Nat.card_congr ⟨fun y ↦ ⟨x⁻¹ * y.val, ?_⟩,
    fun c ↦ ⟨x * c.val, ⟨c.val, c.property, rfl⟩⟩,
      fun y ↦ Subtype.ext (mul_inv_cancel_left x y.val),
    fun c ↦ Subtype.ext (inv_mul_cancel_left x c.val)⟩
  obtain ⟨c, hc, hyc⟩ := y.property
  have hyc' : x * c = y.val := hyc
  have : x⁻¹ * y.val = c := by rw [← hyc', inv_mul_cancel_left]
  exact this ▸ hc

/-- In any group `G` (not necessarily finite) whose derived subgroup `_root_.commutator G` has
cardinality `2`, `_root_.commutator G` is contained in `Subgroup.center G`. -/
theorem Subgroup.commutator_le_center_of_card_commutator_eq_two
    (h2 : Nat.card ↥(_root_.commutator G) = 2) :
    _root_.commutator G ≤ Subgroup.center G := by
  have : Finite ↥(_root_.commutator G) := Nat.finite_of_card_ne_zero (by omega)
  have hnt : Nontrivial ↥(_root_.commutator G) :=
    Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨c, hc1⟩ := exists_ne (1 : ↥(_root_.commutator G))
  have hex : ∀ x : ↥(_root_.commutator G), x = 1 ∨ x = c := by
    intro x
    by_contra h
    push Not at h
    have hinj : Function.Injective (fun i : Fin 3 ↦ ![1, c, x] i) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [Ne.symm hc1]
    have hle := Nat.card_le_card_of_injective _ hinj
    rw [Nat.card_fin, h2] at hle
    omega
  intro z hz
  rw [Subgroup.mem_center_iff]
  intro g
  rcases hex ⟨z, hz⟩ with h | h
  · have hz1 : z = 1 := congrArg Subtype.val h
    rw [hz1, mul_one, one_mul]
  · have hzc : z = c := congrArg Subtype.val h
    let w : ↥(_root_.commutator G) := MulAut.conjNormal g ⟨z, hz⟩
    rcases hex w with hw1 | hwc
    · exfalso
      have hw1' : ⟨z, hz⟩ = (1 : ↥(_root_.commutator G)) :=
        (MulAut.conjNormal g).injective (hw1.trans (map_one _).symm)
      exact hc1 (h.symm.trans hw1')
    · have hconj : g * z * g⁻¹ = z := by
        calc g * z * g⁻¹ = (w : G) := (MulAut.conjNormal_apply g ⟨z, hz⟩).symm
          _ = c := congrArg Subtype.val hwc
          _ = z := hzc.symm
      exact eq_mul_of_mul_inv_eq hconj

/-- If `Nat.card ↥(_root_.commutator G) = 2`, then the conjugacy class of every non-central element
`x ∉ Subgroup.center G` equals the left coset `x • (_root_.commutator G : Set G)`. -/
theorem ConjClasses.carrier_mk_eq_smul_commutator_of_card_commutator_eq_two
    (h2 : Nat.card ↥(_root_.commutator G) = 2) {x : G} (hx : x ∉ Subgroup.center G) :
    (ConjClasses.mk x).carrier = x • ((_root_.commutator G : Subgroup G) : Set G) := by
  have hsub : (ConjClasses.mk x).carrier ⊆ x • ((_root_.commutator G : Subgroup G) : Set G) := by
    intro y hy
    rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm,
      isConj_iff] at hy
    obtain ⟨g, rfl⟩ := hy
    refine ⟨⁅x⁻¹, g⁆, Subgroup.commutator_mem_commutator
      (Subgroup.mem_top x⁻¹) (Subgroup.mem_top g), ?_⟩
    simp only [smul_eq_mul, commutatorElement_def]
    group
  have : Finite ↥(_root_.commutator G) := Nat.finite_of_card_ne_zero (by omega)
  have hfin : (x • ((_root_.commutator G : Subgroup G) : Set G)).Finite :=
    Set.Finite.smul_set (Set.toFinite _)
  have hncard_rhs : (x • ((_root_.commutator G : Subgroup G) : Set G)).ncard = 2 := by
    rw [← Nat.card_coe_set_eq, card_smul_subgroup_eq, h2]
  have hncard_gt1 : 1 < (ConjClasses.mk x).carrier.ncard := by
    have hfin_lhs : (ConjClasses.mk x).carrier.Finite := hfin.subset hsub
    have hnt : (ConjClasses.mk x).carrier.Nontrivial := by
      obtain ⟨g, hg⟩ : ∃ g : G, g * x ≠ x * g := by
        by_contra hall
        push Not at hall
        exact hx (Subgroup.mem_center_iff.mpr hall)
      refine ⟨x, ConjClasses.mem_carrier_mk, g * x * g⁻¹, ?_, ?_⟩
      · rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
        exact ⟨g⁻¹, by group⟩
      · intro heq
        exact hg (eq_mul_of_mul_inv_eq heq.symm)
    exact (Set.one_lt_ncard hfin_lhs).mpr hnt
  exact Set.eq_of_subset_of_ncard_le hsub (by omega) hfin

/-- If `Nat.card ↥(_root_.commutator G) = 2`, then the conjugacy class of every non-central element
`x ∉ Subgroup.center G` has cardinality `2`. -/
theorem ConjClasses.card_carrier_mk_eq_two_of_card_commutator_eq_two
    (h2 : Nat.card ↥(_root_.commutator G) = 2) {x : G} (hx : x ∉ Subgroup.center G) :
    Nat.card (ConjClasses.mk x).carrier = 2 := by
  rw [ConjClasses.carrier_mk_eq_smul_commutator_of_card_commutator_eq_two h2 hx,
    card_smul_subgroup_eq, h2]

/-- If `Nat.card ↥(_root_.commutator G) = 2`, then every non-central element
`x ∉ Subgroup.center G` has centralizer of index `2`. -/
theorem Subgroup.index_centralizer_eq_two_of_card_commutator_eq_two
    (h2 : Nat.card ↥(_root_.commutator G) = 2) {x : G} (hx : x ∉ Subgroup.center G) :
    (Subgroup.centralizer ({x} : Set G)).index = 2 := by
  rw [← ConjClasses.card_carrier_mk,
    ConjClasses.card_carrier_mk_eq_two_of_card_commutator_eq_two h2 hx]

private lemma two_mul_card_conjClasses_eq_of_forall_index_centralizer_eq_two [Finite G]
    (hcent : ∀ x : G, x ∉ Subgroup.center G → (Subgroup.centralizer ({x} : Set G)).index = 2) :
    2 * Nat.card (ConjClasses G) = Nat.card G + Nat.card ↥(Subgroup.center G) := by
  classical
  have := Fintype.ofFinite G
  have htwo : ∀ c ∈ (ConjClasses.noncenter G).toFinset, c.carrier.toFinset.card = 2 := by
    intro c hc
    obtain ⟨x, rfl⟩ := ConjClasses.exists_rep c
    rw [Set.mem_toFinset, ConjClasses.mem_noncenter] at hc
    have hx : x ∉ Subgroup.center G := notMem_center_of_mem_noncenter hc
    rw [← Set.ncard_eq_toFinset_card', ConjClasses.ncard_carrier_mk]
    exact hcent x hx
  have hpart := Group.card_center_add_sum_card_noncenter_eq_card G
  have hbij : Fintype.card (Subgroup.center G) =
      Fintype.card ((ConjClasses.noncenter G)ᶜ : Set _) :=
    Fintype.card_congr ((ConjClasses.mk_bijOn G).equiv _)
  have hsdiff : Fintype.card ((ConjClasses.noncenter G)ᶜ : Set _) +
      (ConjClasses.noncenter G).toFinset.card = Fintype.card (ConjClasses G) := by
    rw [← Set.toFinset_card, Set.toFinset_compl, Finset.compl_eq_univ_sdiff]
    exact Finset.card_sdiff_add_card_eq_card (ConjClasses.noncenter G).toFinset.subset_univ
  have hsum : ∑ c ∈ (ConjClasses.noncenter G).toFinset, c.carrier.toFinset.card =
      2 * (ConjClasses.noncenter G).toFinset.card := by
    rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm]
  simp only [Nat.card_eq_fintype_card]
  omega

private lemma commProb_eq_one_add_inv_index_center_of_forall_index_centralizer_eq_two [Finite G]
    (hcent : ∀ x : G, x ∉ Subgroup.center G → (Subgroup.centralizer ({x} : Set G)).index = 2) :
    commProb G = (1 + ((Subgroup.center G).index : ℚ)⁻¹) / 2 := by
  have hG_pos : (0 : ℚ) < Nat.card G := Nat.cast_pos.mpr Nat.card_pos
  have hm_pos : (0 : ℚ) < (Subgroup.center G).index := Nat.cast_pos.mpr Subgroup.index_pos
  have hG_split : (Nat.card G : ℚ) =
      (Nat.card ↥(Subgroup.center G) : ℚ) * ((Subgroup.center G).index : ℚ) := by
    exact_mod_cast (Subgroup.center G).card_mul_index.symm
  have hconj : 2 * (Nat.card (ConjClasses G) : ℚ) =
      (Nat.card G : ℚ) + (Nat.card ↥(Subgroup.center G) : ℚ) := by
    exact_mod_cast two_mul_card_conjClasses_eq_of_forall_index_centralizer_eq_two hcent
  rw [commProb_def', div_eq_div_iff hG_pos.ne' two_ne_zero]
  calc (Nat.card (ConjClasses G) : ℚ) * 2
      = 2 * (Nat.card (ConjClasses G) : ℚ) := mul_comm _ _
    _ = (Nat.card G : ℚ) + (Nat.card ↥(Subgroup.center G) : ℚ) := hconj
    _ = (1 + ((Subgroup.center G).index : ℚ)⁻¹) * (Nat.card G : ℚ) := by
        rw [hG_split]
        have hm_ne : ((Subgroup.center G).index : ℚ) ≠ 0 := hm_pos.ne'
        field_simp

/-- In a finite group `G` whose derived subgroup has cardinality `2`,
`2 * Nat.card (ConjClasses G) = Nat.card G + Nat.card ↥(Subgroup.center G)`. -/
theorem Group.two_mul_card_conjClasses_eq_card_add_card_center_of_card_commutator_eq_two
    [Finite G] (h2 : Nat.card ↥(_root_.commutator G) = 2) :
    2 * Nat.card (ConjClasses G) = Nat.card G + Nat.card ↥(Subgroup.center G) :=
  two_mul_card_conjClasses_eq_of_forall_index_centralizer_eq_two fun x hx ↦
    Subgroup.index_centralizer_eq_two_of_card_commutator_eq_two h2 (x := x) hx

/-- In a finite group `G` whose derived subgroup has cardinality `2`, the number of conjugacy
classes is `Nat.card ↥(Subgroup.center G) + (Nat.card G - Nat.card ↥(Subgroup.center G)) / 2`. -/
theorem Group.card_conjClasses_eq_of_card_commutator_eq_two [Finite G]
    (h2 : Nat.card ↥(_root_.commutator G) = 2) :
    Nat.card (ConjClasses G) =
      Nat.card ↥(Subgroup.center G) + (Nat.card G - Nat.card ↥(Subgroup.center G)) / 2 := by
  have heq := Group.two_mul_card_conjClasses_eq_card_add_card_center_of_card_commutator_eq_two h2
  have hle : Nat.card ↥(Subgroup.center G) ≤ Nat.card G :=
    Subgroup.card_le_card_group (Subgroup.center G)
  omega

/-- Exact commuting-probability formula for finite groups with derived subgroup of cardinality `2`:
`commProb G = (1 + ((Subgroup.center G).index : ℚ)⁻¹) / 2`. -/
theorem commProb_eq_one_add_inv_index_center_of_card_commutator_eq_two [Finite G]
    (h2 : Nat.card ↥(_root_.commutator G) = 2) :
    commProb G = (1 + ((Subgroup.center G).index : ℚ)⁻¹) / 2 :=
  commProb_eq_one_add_inv_index_center_of_forall_index_centralizer_eq_two fun x hx ↦
    Subgroup.index_centralizer_eq_two_of_card_commutator_eq_two h2 (x := x) hx

end DerivedOrderTwo

/-! ### Characterization of the `5 / 8` extremum -/

section FiveEighthsRigidity

variable {G : Type*} [Group G]

/-- In any group `G`, the center has index `4` if and only if the central quotient
`G ⧸ Subgroup.center G` is isomorphic to the Klein four-group
`Multiplicative (ZMod 2) × Multiplicative (ZMod 2)`. -/
theorem Subgroup.index_center_eq_four_iff_nonempty_quotient_center_mulEquiv_kleinFour :
    (Subgroup.center G).index = 4 ↔
      Nonempty (G ⧸ Subgroup.center G ≃*
        Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := by
  let Q := G ⧸ Subgroup.center G
  let V := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)
  have hV_klein : IsKleinFour V :=
    (MulEquiv.isKleinFour_congr (MulEquiv.prodMultiplicative (ZMod 2) (ZMod 2))).mp inferInstance
  constructor
  · intro h4
    have hcard : Nat.card Q = 4 := h4
    have : Finite Q := Nat.finite_of_card_ne_zero (by omega)
    have hnot_cyc : ¬ IsCyclic Q := by
      intro hcyc
      have hcomm : IsMulCommutative G :=
        @isMulCommutative_of_isCyclic_quotient_center_self G _ hcyc
      have htop : Subgroup.center G = ⊤ := Subgroup.center_eq_top
      have h1 : (Subgroup.center G).index = 1 := Subgroup.index_eq_one.mpr htop
      omega
    have hsq : ∀ u : Q, u ^ 2 = 1 := by
      intro u
      have hdvd : orderOf u ∣ 4 :=
        hcard ▸ (Nat.card_zpowers u ▸ (Subgroup.zpowers u).card_subgroup_dvd_card)
      have hpos : 0 < orderOf u := orderOf_pos u
      have hle : orderOf u ≤ 4 := Nat.le_of_dvd (by omega) hdvd
      have hne4 : orderOf u ≠ 4 := by
        intro ho4
        apply hnot_cyc
        refine ⟨⟨u, fun v ↦ ?_⟩⟩
        have htop : Subgroup.zpowers u = ⊤ := by
          apply Subgroup.eq_top_of_card_eq
          rw [Nat.card_zpowers, ho4, hcard]
        exact Subgroup.mem_zpowers_iff.mp (htop ▸ Subgroup.mem_top v)
      have ho12 : orderOf u = 1 ∨ orderOf u = 2 := by
        interval_cases h : orderOf u
        · exact Or.inl rfl
        · exact Or.inr rfl
        · norm_num at hdvd
        · exact absurd rfl hne4
      rcases ho12 with ho | ho
      · rw [orderOf_eq_one_iff.mp ho, one_pow]
      · rw [← ho, pow_orderOf_eq_one]
    have hexp : Monoid.exponent Q = 2 := by
      apply Nat.dvd_antisymm
      · exact Monoid.exponent_dvd_of_forall_pow_eq_one hsq
      · have hnt : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp (by omega)
        obtain ⟨u, hu1⟩ := exists_ne (1 : Q)
        have hou : orderOf u = 2 := orderOf_eq_prime (hsq u) hu1
        exact hou ▸ Monoid.order_dvd_exponent u
    have hQ_klein : IsKleinFour Q := ⟨hcard, hexp⟩
    exact @IsKleinFour.nonempty_mulEquiv Q V _ _ hQ_klein hV_klein
  · rintro ⟨e⟩
    calc (Subgroup.center G).index = Nat.card Q := rfl
      _ = Nat.card V := Nat.card_congr e.toEquiv
      _ = 4 := @IsKleinFour.card_four V _ hV_klein

/-- In a finite group `G`, `commProb G = 5 / 8` if and only if `(Subgroup.center G).index = 4`. -/
theorem commProb_eq_five_eighths_iff_index_center_eq_four [Finite G] :
    commProb G = 5 / 8 ↔ (Subgroup.center G).index = 4 := by
  constructor
  · intro h58
    have hG_ncomm : ¬ IsMulCommutative G := by
      intro hcomm
      have h1 : commProb G = 1 := commProb_eq_one
      linarith
    have hm_le4 : (Subgroup.center G).index ≤ 4 := by
      have hle := cast_index_center_le_inv_two_mul_commProb_sub_one (G := G) (by linarith)
      rw [h58] at hle
      norm_num at hle
      exact_mod_cast hle
    have hm_ge4 : 4 ≤ (Subgroup.center G).index := by
      have hm_pos : 0 < (Subgroup.center G).index := Subgroup.index_pos
      have hm_ne1 : (Subgroup.center G).index ≠ 1 := fun h1 ↦
        hG_ncomm (Subgroup.center_eq_top_iff.mp (Subgroup.index_eq_one.mp h1))
      have hm_ne2 : (Subgroup.center G).index ≠ 2 := fun h2 ↦ by
        have hcyc : IsCyclic (G ⧸ Subgroup.center G) :=
          @isCyclic_of_prime_card _ _ 2 ⟨Nat.prime_two⟩ h2
        exact hG_ncomm (@isMulCommutative_of_isCyclic_quotient_center_self G _ hcyc)
      have hm_ne3 : (Subgroup.center G).index ≠ 3 := fun h3 ↦ by
        have hcyc : IsCyclic (G ⧸ Subgroup.center G) :=
          @isCyclic_of_prime_card _ _ 3 ⟨Nat.prime_three⟩ h3
        exact hG_ncomm (@isMulCommutative_of_isCyclic_quotient_center_self G _ hcyc)
      omega
    omega
  · intro h4
    have hcent : ∀ x : G, x ∉ Subgroup.center G →
        (Subgroup.centralizer ({x} : Set G)).index = 2 := by
      intro x hx
      let Cx := Subgroup.centralizer ({x} : Set G)
      have hZ_le_Cx : Subgroup.center G ≤ Cx := fun z hz ↦
        Subgroup.mem_centralizer_singleton_iff.mpr (Subgroup.mem_center_iff.mp hz x).symm
      have hmul : (Subgroup.center G).relIndex Cx * Cx.index = 4 := by
        rw [Subgroup.relIndex_mul_index hZ_le_Cx, h4]
      have hCx_ne1 : Cx.index ≠ 1 := index_centralizer_ne_one_of_notMem_center hx
      have hrel_ne1 : (Subgroup.center G).relIndex Cx ≠ 1 := by
        intro hrel1
        rw [Subgroup.relIndex_eq_one] at hrel1
        exact hx (hrel1 (Subgroup.mem_centralizer_singleton_iff.mpr rfl))
      have hCx_pos : 0 < Cx.index := Subgroup.index_pos
      have hrel_pos : 0 < (Subgroup.center G).relIndex Cx := by
        by_contra h0
        have h0' : (Subgroup.center G).relIndex Cx = 0 := by omega
        rw [h0', zero_mul] at hmul
        omega
      have hCx_le4 : Cx.index ≤ 4 :=
        Nat.le_of_dvd (by omega) ⟨(Subgroup.center G).relIndex Cx, by linarith⟩
      interval_cases hC : Cx.index <;> omega
    rw [commProb_eq_one_add_inv_index_center_of_forall_index_centralizer_eq_two hcent, h4]
    norm_num

/-- In a finite group `G`, `commProb G = 5 / 8` if and only if `G ⧸ Subgroup.center G` is
isomorphic to `Multiplicative (ZMod 2) × Multiplicative (ZMod 2)`. -/
theorem commProb_eq_five_eighths_iff_nonempty_quotient_center_mulEquiv_kleinFour [Finite G] :
    commProb G = 5 / 8 ↔
      Nonempty (G ⧸ Subgroup.center G ≃*
        Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :=
  commProb_eq_five_eighths_iff_index_center_eq_four.trans
    Subgroup.index_center_eq_four_iff_nonempty_quotient_center_mulEquiv_kleinFour

/-- Three-way characterization of the `5 / 8` commuting-probability boundary on a finite group `G`:
1. `commProb G = 5 / 8`;
2. `(Subgroup.center G).index = 4`;
3. `G ⧸ Subgroup.center G` is isomorphic to the Klein four-group
   `Multiplicative (ZMod 2) × Multiplicative (ZMod 2)`. -/
theorem tfae_commProb_eq_five_eighths [Finite G] :
    List.TFAE
      [commProb G = 5 / 8,
       (Subgroup.center G).index = 4,
       Nonempty (G ⧸ Subgroup.center G ≃*
         Multiplicative (ZMod 2) × Multiplicative (ZMod 2))] := by
  tfae_have 1 ↔ 2 := commProb_eq_five_eighths_iff_index_center_eq_four
  tfae_have 2 ↔ 3 :=
    Subgroup.index_center_eq_four_iff_nonempty_quotient_center_mulEquiv_kleinFour
  tfae_finish

/-- In any group `G` whose center has index `4`, the derived subgroup `_root_.commutator G` has
cardinality `2`. -/
theorem Subgroup.card_commutator_eq_two_of_index_center_eq_four
    (h4 : (Subgroup.center G).index = 4) :
    Nat.card ↥(_root_.commutator G) = 2 := by
  obtain ⟨e⟩ := Subgroup.index_center_eq_four_iff_nonempty_quotient_center_mulEquiv_kleinFour.mp h4
  let u₁ : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) := (Multiplicative.ofAdd 1, 1)
  let u₂ : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) := (1, Multiplicative.ofAdd 1)
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (e.symm u₁)
  obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective (e.symm u₂)
  have hQ_comm : IsMulCommutative (G ⧸ Subgroup.center G) :=
    ⟨⟨fun x y ↦ e.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩
  have hcomm_le_Z : _root_.commutator G ≤ Subgroup.center G := by
    rw [_root_.commutator_def, Subgroup.commutator_le]
    intro x _ y _
    rw [← QuotientGroup.commute_mk_iff]
    exact Commute.all _ _
  have hab_Z : ⁅a, b⁆ ∈ Subgroup.center G :=
    hcomm_le_Z (Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b))
  have ha_sq : a ^ 2 ∈ Subgroup.center G := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ha, ← map_pow]
    have hu1 : u₁ ^ 2 = 1 := by decide
    rw [hu1, map_one]
  have hab_sq : ⁅a, b⁆ ^ 2 = 1 := by
    have hc : Commute a ⁅b, a⁆ := by
      have hc' : Commute a ⁅a, b⁆ := Subgroup.mem_center_iff.mp hab_Z a
      simpa only [commutatorElement_inv] using hc'.inv_right
    have hpow : ⁅b, a⁆ ^ 2 = ⁅b, a ^ 2⁆ := hc.commutatorElement_pow_right 2
    have hba2 : ⁅b, a ^ 2⁆ = 1 :=
      commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp ha_sq b)
    have hba_sq : ⁅b, a⁆ ^ 2 = 1 := hpow.trans hba2
    calc ⁅a, b⁆ ^ 2 = (⁅b, a⁆⁻¹) ^ 2 := by rw [← commutatorElement_inv]
      _ = (⁅b, a⁆ ^ 2)⁻¹ := inv_pow ⁅b, a⁆ 2
      _ = 1 := by rw [hba_sq, inv_one]
  have hab_inv : ⁅a, b⁆⁻¹ = ⁅a, b⁆ :=
    inv_eq_of_mul_eq_one_right (by simpa only [sq] using hab_sq)
  have hv_cases : ∀ v : Multiplicative (ZMod 2) × Multiplicative (ZMod 2),
      v = 1 ∨ v = u₁ ∨ v = u₂ ∨ v = u₁ * u₂ := by decide
  have hrep : ∀ g : G, ∃ r : G, (r = 1 ∨ r = a ∨ r = b ∨ r = a * b) ∧
      ∃ z ∈ Subgroup.center G, g = r * z := by
    intro g
    have hmk : ∀ r : G, e (r : G ⧸ Subgroup.center G) = e (g : G ⧸ Subgroup.center G) →
        ∃ z ∈ Subgroup.center G, g = r * z := fun r hr ↦
      ⟨r⁻¹ * g, QuotientGroup.eq.mp (e.injective hr), (mul_inv_cancel_left r g).symm⟩
    rcases hv_cases (e (g : G ⧸ Subgroup.center G)) with hv | hv | hv | hv
    · obtain ⟨z, hz, hgz⟩ := hmk 1 (by rw [QuotientGroup.mk_one, map_one, hv])
      exact ⟨1, Or.inl rfl, z, hz, hgz⟩
    · obtain ⟨z, hz, hgz⟩ := hmk a (by rw [ha, e.apply_symm_apply, hv])
      exact ⟨a, Or.inr (Or.inl rfl), z, hz, hgz⟩
    · obtain ⟨z, hz, hgz⟩ := hmk b (by rw [hb, e.apply_symm_apply, hv])
      exact ⟨b, Or.inr (Or.inr (Or.inl rfl)), z, hz, hgz⟩
    · obtain ⟨z, hz, hgz⟩ := hmk (a * b) (by
        rw [QuotientGroup.mk_mul, map_mul, ha, hb, e.apply_symm_apply, e.apply_symm_apply, hv])
      exact ⟨a * b, Or.inr (Or.inr (Or.inr rfl)), z, hz, hgz⟩
  have hab_ne1 : ⁅a, b⁆ ≠ 1 := by
    intro h1
    have hab_comm : Commute a b := commutatorElement_eq_one_iff_mul_comm.mp h1
    have ha_Z : a ∈ Subgroup.center G := by
      rw [Subgroup.mem_center_iff]
      intro g
      obtain ⟨r, hr, z, hz, rfl⟩ := hrep g
      have hrz : ∀ r₀ : G, Commute a r₀ → r₀ * z * a = a * (r₀ * z) := fun r₀ hxr ↦ by
        calc r₀ * z * a = r₀ * (z * a) := mul_assoc r₀ z a
          _ = r₀ * (a * z) := by rw [(Subgroup.mem_center_iff.mp hz a).symm]
          _ = r₀ * a * z := (mul_assoc r₀ a z).symm
          _ = a * r₀ * z := by rw [hxr.symm.eq]
          _ = a * (r₀ * z) := mul_assoc a r₀ z
      rcases hr with hr | hr | hr | hr
      · rw [hr]; exact hrz 1 (Commute.one_right a)
      · rw [hr]; exact hrz a (Commute.refl a)
      · rw [hr]; exact hrz b hab_comm
      · rw [hr]; exact hrz (a * b) ((Commute.refl a).mul_right hab_comm)
    have hu1_eq : u₁ = 1 := by
      calc u₁ = e (a : G ⧸ Subgroup.center G) := by rw [ha, e.apply_symm_apply]
        _ = e 1 := by rw [(QuotientGroup.eq_one_iff a).mpr ha_Z]
        _ = 1 := map_one e
    revert hu1_eq
    decide
  have hcomm_eq : _root_.commutator G = Subgroup.zpowers ⁅a, b⁆ := by
    refine le_antisymm ?_ (Subgroup.zpowers_le.mpr
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)))
    rw [_root_.commutator_def, Subgroup.commutator_le]
    rintro x - y -
    obtain ⟨rx, hrx, zx, hzx, rfl⟩ := hrep x
    obtain ⟨ry, hry, zy, hzy, rfl⟩ := hrep y
    rw [TauCeti.commutatorElement_mul_mul_of_mem_center hzx hzy]
    have hmem1 : (1 : G) ∈ Subgroup.zpowers ⁅a, b⁆ := one_mem _
    have hmemc : ⁅a, b⁆ ∈ Subgroup.zpowers ⁅a, b⁆ := Subgroup.mem_zpowers _
    have hba : ⁅b, a⁆ = ⁅a, b⁆ := by rw [← commutatorElement_inv, hab_inv]
    have hab_a : ⁅a * b, a⁆ = ⁅a, b⁆ := by
      rw [commutatorElement_mul_left_eq_conj_mul, commutatorElement_self, mul_one, hba]
      calc a * ⁅a, b⁆ * a⁻¹ = ⁅a, b⁆ * a * a⁻¹ := by rw [Subgroup.mem_center_iff.mp hab_Z a]
        _ = ⁅a, b⁆ := mul_inv_cancel_right _ _
    have hab_b : ⁅a * b, b⁆ = ⁅a, b⁆ := by
      rw [commutatorElement_mul_left_eq_conj_mul, commutatorElement_self]
      group
    have ha_ab : ⁅a, a * b⁆ = ⁅a, b⁆ := by rw [← commutatorElement_inv, hab_a, hab_inv]
    have hb_ab : ⁅b, a * b⁆ = ⁅a, b⁆ := by rw [← commutatorElement_inv, hab_b, hab_inv]
    rcases hrx with rfl | rfl | rfl | rfl <;> rcases hry with rfl | rfl | rfl | rfl <;>
      simp only [commutatorElement_self, commutatorElement_one_left, commutatorElement_one_right,
        hba, hab_a, hab_b, ha_ab, hb_ab, hmem1, hmemc]
  rw [hcomm_eq, Nat.card_zpowers]
  exact orderOf_eq_prime hab_sq hab_ne1

/-- In any group `G` whose center has index `4`, `_root_.commutator G ≤ Subgroup.center G`. -/
theorem Subgroup.commutator_le_center_of_index_center_eq_four
    (h4 : (Subgroup.center G).index = 4) :
    _root_.commutator G ≤ Subgroup.center G :=
  Subgroup.commutator_le_center_of_card_commutator_eq_two
    (Subgroup.card_commutator_eq_two_of_index_center_eq_four h4)

/-- Every finite group `G` attaining `commProb G = 5 / 8` has derived subgroup of cardinality
`2`. -/
theorem card_commutator_eq_two_of_commProb_eq_five_eighths [Finite G]
    (h58 : commProb G = 5 / 8) :
    Nat.card ↥(_root_.commutator G) = 2 :=
  Subgroup.card_commutator_eq_two_of_index_center_eq_four
    (commProb_eq_five_eighths_iff_index_center_eq_four.mp h58)

/-- Every finite group `G` attaining `commProb G = 5 / 8` has central derived subgroup
`_root_.commutator G ≤ Subgroup.center G` (nilpotency class `2`). -/
theorem commutator_le_center_of_commProb_eq_five_eighths [Finite G]
    (h58 : commProb G = 5 / 8) :
    _root_.commutator G ≤ Subgroup.center G :=
  Subgroup.commutator_le_center_of_card_commutator_eq_two
    (card_commutator_eq_two_of_commProb_eq_five_eighths h58)

end FiveEighthsRigidity

/-! ### Explicit finite-group witnesses (`D₄`, `S₃`, and `D₅`) -/

namespace DihedralGroup

/-- The center of `DihedralGroup 4` (order `8`) has cardinality `2`. -/
theorem card_center_four : Nat.card ↥(Subgroup.center (DihedralGroup 4)) = 2 := by
  rw [DihedralGroup.center_eq_closure_of_even_ne_two (by decide) (by decide), Nat.card_zpowers,
    DihedralGroup.orderOf_r]
  decide

/-- The center of `DihedralGroup 4` has index `4`. -/
@[simp]
theorem index_center_four : (Subgroup.center (DihedralGroup 4)).index = 4 := by
  have h := (Subgroup.center (DihedralGroup 4)).card_mul_index
  rw [card_center_four, DihedralGroup.nat_card] at h
  omega

/-- The derived subgroup of `DihedralGroup 4` has cardinality `2`. -/
@[simp]
theorem card_commutator_four : Nat.card ↥(_root_.commutator (DihedralGroup 4)) = 2 :=
  Subgroup.card_commutator_eq_two_of_index_center_eq_four index_center_four

/-- `DihedralGroup 4` attains Gustafson's upper bound `commProb (DihedralGroup 4) = 5 / 8`. -/
@[simp]
theorem commProb_four : commProb (DihedralGroup 4) = 5 / 8 :=
  commProb_eq_five_eighths_iff_index_center_eq_four.mpr index_center_four

/-- The center of `DihedralGroup 5` (order `10`) has index `10`. -/
@[simp]
theorem index_center_five : (Subgroup.center (DihedralGroup 5)).index = 10 := by
  rw [DihedralGroup.center_eq_bot_of_odd_ne_one (by decide) (by decide), Subgroup.index_bot,
    DihedralGroup.nat_card]

/-- `DihedralGroup 5` has commuting probability `commProb (DihedralGroup 5) = 2 / 5`
(strictly below `1 / 2`). -/
@[simp]
theorem commProb_five : commProb (DihedralGroup 5) = 2 / 5 := by
  rw [DihedralGroup.commProb_odd (by decide)]
  norm_num

end DihedralGroup

namespace Equiv.Perm

/-- The center of `Equiv.Perm (Fin 3)` (`S₃`, of order `6`) has index `6`. -/
theorem index_center_fin_three : (Subgroup.center (Equiv.Perm (Fin 3))).index = 6 := by
  have hbot : Subgroup.center (Equiv.Perm (Fin 3)) = ⊥ := by
    ext σ
    rw [Subgroup.mem_center_iff, Subgroup.mem_bot]
    revert σ
    decide
  rw [hbot, Subgroup.index_bot, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rfl

/-- The symmetric group `Equiv.Perm (Fin 3)` (`S₃`) has commuting probability
`commProb (Equiv.Perm (Fin 3)) = 1 / 2` (strictly below `5 / 8`). -/
@[simp]
theorem commProb_fin_three : commProb (Equiv.Perm (Fin 3)) = 1 / 2 := by
  rw [commProb_def']
  have hconj : Nat.card (ConjClasses (Equiv.Perm (Fin 3))) = 3 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hcard : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    rfl
  rw [hconj, hcard]
  norm_num

end Equiv.Perm
