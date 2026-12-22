module

public import PaperLib.GroupTheory.Coset.SubgroupCover
public import Mathlib.GroupTheory.PGroup

import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Covering Numbers of Finite $p$-Groups and Elementary Abelian $p$-Planes

This module establishes the subgroup covering theory of finite $p$-groups and elementary abelian
$p$-planes `(ZMod p × ZMod p)`:

1. **Finite $p$-group lower bound $p + 1$**: counting proof of
   `((p + 1 : ℕ) : ℕ∞) ≤ Subgroup.coveringNumber G` for every finite $p$-group `G`
   (`IsPGroup.natCast_succ_le_coveringNumber`, `IsAddPGroup.natCast_succ_le_coveringNumber`, and
   the prime-power cardinality corollaries `Subgroup.natCast_succ_le_coveringNumber_of_card`,
   `AddSubgroup.natCast_succ_le_coveringNumber_of_card`).
2. **Elementary abelian $p$-plane lines**: the `p + 1` cyclic lines `AddSubgroup.zmodPlaneLine p`
   of `ZMod p × ZMod p` with injectivity, cardinality `p`, pairwise trivial intersection, union
   coverage, exhaustiveness over all proper nontrivial subgroups
   (`AddSubgroup.eq_zmodPlaneLine_of_ne_bot_of_ne_top`), and exact covering number
   `AddSubgroup.coveringNumber_zmod_prod_zmod`.
3. **Finite abelian $p$-group coverability equivalence**: the four-way `List.TFAE` characterization
   `IsAddPGroup.isCoverable_tfae` and `AddSubgroup.isCoverable_tfae_of_card_eq_prime_pow`.
4. **Domain-authentic witness**: `AddSubgroup.coveringNumber_zmod_three_prod_zmod_three`.

## Main declarations

- `IsPGroup.natCast_succ_le_coveringNumber`, `IsAddPGroup.natCast_succ_le_coveringNumber`,
  `Subgroup.natCast_succ_le_coveringNumber_of_card`,
  `AddSubgroup.natCast_succ_le_coveringNumber_of_card`.
- `AddSubgroup.zmodPlaneLine`, `AddSubgroup.zmodPlaneLine_def`,
  `AddSubgroup.zmodPlaneLine_castSucc`, `AddSubgroup.zmodPlaneLine_last`,
  `AddSubgroup.mem_zmodPlaneLine_iff`, `AddSubgroup.isAddCyclic_zmodPlaneLine`,
  `AddSubgroup.natCard_zmodPlaneLine`, `AddSubgroup.zmodPlaneLine_ne_bot`,
  `AddSubgroup.zmodPlaneLine_ne_top`, `AddSubgroup.zmodPlaneLine_inf_eq_bot`,
  `AddSubgroup.zmodPlaneLine_injective`, `AddSubgroup.iUnion_zmodPlaneLine`,
  `AddSubgroup.isProperCover_zmodPlaneLine`,
  `AddSubgroup.eq_zmodPlaneLine_of_ne_bot_of_ne_top`,
  `AddSubgroup.existsUnique_zmodPlaneLine_of_ne_bot_of_ne_top`,
  `AddSubgroup.coveringNumber_zmod_prod_zmod`.
- `IsAddPGroup.isCoverable_tfae`, `AddSubgroup.isCoverable_tfae_of_card_eq_prime_pow`,
  `AddSubgroup.coveringNumber_zmod_three_prod_zmod_three`.

## References

* Malcolm Hoong Wai Chen, *Rings as unions of proper ideals*, arXiv:2508.05455 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open scoped BigOperators DirectSum

/-! ### 1. Finite $p$-group lower bound $p + 1$ -/

section PGroupBound

/-- **Finite $p$-group lower bound**: for any prime `p` and any finite `p`-group `G` (including the
trivial group), `((p + 1 : ℕ) : ℕ∞) ≤ Subgroup.coveringNumber G`. -/
@[to_additive
  /-- **Finite additive $p$-group lower bound**: for any prime `p` and any finite additive `p`-group
  `G` (including the trivial group), `((p + 1 : ℕ) : ℕ∞) ≤ AddSubgroup.coveringNumber G`. -/]
theorem IsPGroup.natCast_succ_le_coveringNumber {p : ℕ} {G : Type*} [Group G] [Finite G]
    (hp : p.Prime) (hG : IsPGroup p G) :
    ((p + 1 : ℕ) : ℕ∞) ≤ Subgroup.coveringNumber G := by
  classical
  cases nonempty_fintype G
  have : Fact p.Prime := ⟨hp⟩
  rw [Subgroup.le_coveringNumber_iff]
  intro m H hproper hcov
  have hm_pos : 1 ≤ m := by
    rcases m with _ | m
    · have h1 : (1 : G) ∈ ⋃ i : Fin 0, (H i : Set G) := hcov.symm ▸ Set.mem_univ 1
      simp at h1
    · omega
  let i₀ : Fin m := ⟨0, hm_pos⟩
  obtain ⟨n, hn_dvd⟩ := hG.exists_card_dvd_pow
  obtain ⟨k, -, hcardG⟩ := (Nat.dvd_prime_pow hp).mp hn_dvd
  have hgt1 : 1 < Fintype.card G := by
    rw [← Nat.card_eq_fintype_card]
    by_contra! hle1
    have : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp hle1
    exact hproper i₀ (Subsingleton.elim (H i₀) ⊤)
  have hk_pos : 1 ≤ k := by
    rcases k with _ | k
    · rw [Nat.card_eq_fintype_card, pow_zero] at hcardG
      omega
    · omega
  have hp_dvd_G : p ∣ Fintype.card G := by
    rw [← Nat.card_eq_fintype_card, hcardG]
    exact dvd_pow_self p (by omega)
  have hp_le_G : p ≤ Fintype.card G := Nat.le_of_dvd (by omega) hp_dvd_G
  have hcard_Hi : ∀ i : Fin m, Fintype.card (H i) ≤ Fintype.card G / p := by
    intro i
    have hmul : Nat.card (H i) * (H i).index = p ^ k := by
      rw [Subgroup.card_mul_index, hcardG]
    have hdvd_idx : (H i).index ∣ p ^ k := ⟨Nat.card (H i), by rw [mul_comm, hmul]⟩
    obtain ⟨r, -, hr⟩ := (Nat.dvd_prime_pow hp).mp hdvd_idx
    have hr_pos : 1 ≤ r := by
      rcases r with _ | r
      · rw [pow_zero, Subgroup.index_eq_one] at hr
        exact (hproper i hr).elim
      · omega
    have hp_le_idx : p ≤ (H i).index := by
      rw [hr]
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ r := Nat.pow_le_pow_right hp.pos hr_pos
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Nat.le_div_iff_mul_le hp.pos]
    calc Nat.card (H i) * p ≤ Nat.card (H i) * (H i).index :=
          Nat.mul_le_mul_left _ hp_le_idx
      _ = Nat.card G := Subgroup.card_mul_index (H i)
  let S : Finset G := Finset.univ.erase 1
  let Ti : Fin m → Finset G := fun i ↦ Finset.univ.filter (fun g : G ↦ g ∈ H i ∧ g ≠ 1)
  have hsub : S ⊆ Finset.univ.biUnion Ti := by
    intro g hg
    rw [Finset.mem_erase] at hg
    have hg_mem : g ∈ ⋃ i : Fin m, (H i : Set G) := hcov.symm ▸ Set.mem_univ g
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hg_mem
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ g,
      hi, hg.1⟩⟩
  have hcard_S : S.card = Fintype.card G - 1 := Finset.card_erase_of_mem (Finset.mem_univ 1)
  have hcard_Ti : ∀ i : Fin m, (Ti i).card ≤ Fintype.card G / p - 1 := by
    intro i
    have heq : Ti i = (Finset.univ.filter (fun g : G ↦ g ∈ H i)).erase 1 := by
      ext g
      simp [Ti, and_comm]
    have h1_mem : (1 : G) ∈ Finset.univ.filter (fun g : G ↦ g ∈ H i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ 1, (H i).one_mem⟩
    have hfcard : (Finset.univ.filter (fun g : G ↦ g ∈ H i)).card = Fintype.card (H i) := by
      rw [← Fintype.card_subtype]
    rw [heq, Finset.card_erase_of_mem h1_mem, hfcard]
    exact Nat.sub_le_sub_right (hcard_Hi i) 1
  have hcount : Fintype.card G - 1 ≤ m * (Fintype.card G / p - 1) := by
    calc Fintype.card G - 1 = S.card := hcard_S.symm
      _ ≤ (Finset.univ.biUnion Ti).card := Finset.card_le_card hsub
      _ ≤ ∑ i : Fin m, (Ti i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin m, (Fintype.card G / p - 1) := Finset.sum_le_sum fun i _ ↦ hcard_Ti i
      _ = m * (Fintype.card G / p - 1) := by simp
  by_contra! hlt
  rw [Nat.cast_lt] at hlt
  have hm_le_p : m ≤ p := Nat.le_of_lt_succ hlt
  have hq_pos : 1 ≤ Fintype.card G / p := Nat.div_pos hp_le_G hp.pos
  have hmul_p : p * (Fintype.card G / p - 1) = Fintype.card G - p := by
    rw [Nat.mul_sub_one, Nat.mul_div_cancel' hp_dvd_G]
  have hle_Gp : Fintype.card G - 1 ≤ Fintype.card G - p :=
    hcount.trans ((Nat.mul_le_mul_right _ hm_le_p).trans_eq hmul_p)
  have hp2 := hp.two_le
  omega

/-- Corollary for groups of prime-power cardinality `Nat.card G = p ^ n`. -/
@[to_additive
  /-- Corollary for additive groups of prime-power cardinality `Nat.card A = p ^ n`. -/]
theorem Subgroup.natCast_succ_le_coveringNumber_of_card {p n : ℕ} {G : Type*} [Group G]
    (hp : p.Prime) (hcard : Nat.card G = p ^ n) :
    ((p + 1 : ℕ) : ℕ∞) ≤ Subgroup.coveringNumber G := by
  have hpos : 0 < Nat.card G := by rw [hcard]; exact pow_pos hp.pos n
  have : Finite G := Nat.finite_of_card_ne_zero hpos.ne'
  exact (IsPGroup.of_card hcard).natCast_succ_le_coveringNumber hp

end PGroupBound

/-! ### 2. Elementary abelian $p$-plane lines `ZMod p × ZMod p` -/

namespace AddSubgroup

section ElementaryPPlane

/-- The `p + 1` cyclic lines through the origin in `ZMod p × ZMod p`, indexed by `Fin (p + 1)`:
for `i.val < p`, `zmodPlaneLine p i = zmultiples (1, i.val)` (matching $I_0 = \langle(1, 0)\rangle$
and $I_j = \langle(1, j)\rangle$ for $1 \le j \le p - 1$), and for `i = Fin.last p`,
`zmodPlaneLine p (Fin.last p) = zmultiples (0, 1)`. -/
def zmodPlaneLine (p : ℕ) (i : Fin (p + 1)) : AddSubgroup (ZMod p × ZMod p) :=
  if (i : ℕ) < p then zmultiples ((1 : ZMod p), ((i : ℕ) : ZMod p))
  else zmultiples ((0 : ZMod p), (1 : ZMod p))

/-- Definitional unfolding of `AddSubgroup.zmodPlaneLine`. -/
theorem zmodPlaneLine_def (p : ℕ) (i : Fin (p + 1)) :
    zmodPlaneLine p i =
      if (i : ℕ) < p then zmultiples ((1 : ZMod p), ((i : ℕ) : ZMod p))
      else zmultiples ((0 : ZMod p), (1 : ZMod p)) := (rfl)

/-- On `Fin.castSucc j` (`j : Fin p`), `zmodPlaneLine p` is `zmultiples (1, j.val)`. -/
@[simp, grind =]
theorem zmodPlaneLine_castSucc (p : ℕ) (j : Fin p) :
    zmodPlaneLine p j.castSucc = zmultiples ((1 : ZMod p), ((j : ℕ) : ZMod p)) := by
  simp [zmodPlaneLine_def, Fin.val_castSucc, j.isLt]

/-- At `Fin.last p`, `zmodPlaneLine p` is `zmultiples (0, 1)`. -/
@[simp, grind =]
theorem zmodPlaneLine_last (p : ℕ) :
    zmodPlaneLine p (Fin.last p) = zmultiples ((0 : ZMod p), (1 : ZMod p)) := by
  simp [zmodPlaneLine_def]

/-- Explicit elementwise membership characterization for `zmodPlaneLine p i` when `p` is prime:
for `i.val < p`, `(x, y) ∈ zmodPlaneLine p i ↔ y = (i.val : ZMod p) * x`, and for `i.val = p`,
`(x, y) ∈ zmodPlaneLine p i ↔ x = 0`. -/
theorem mem_zmodPlaneLine_iff {p : ℕ} [Fact p.Prime] {i : Fin (p + 1)} {v : ZMod p × ZMod p} :
    v ∈ zmodPlaneLine p i ↔
      if (i : ℕ) < p then v.2 = ((i : ℕ) : ZMod p) * v.1 else v.1 = 0 := by
  rcases v with ⟨x, y⟩
  by_cases hi : (i : ℕ) < p
  · simp only [zmodPlaneLine_def, ite_eq_left hi, mem_zmultiples_iff]
    constructor
    · rintro ⟨k, hk⟩
      have hx : (k : ZMod p) = x := by simpa [zsmul_eq_mul] using (Prod.ext_iff.mp hk).1
      have hy : (k : ZMod p) * ((i : ℕ) : ZMod p) = y := by
        simpa [zsmul_eq_mul] using (Prod.ext_iff.mp hk).2
      rw [← hy, hx, mul_comm]
    · intro hy
      refine ⟨(x.val : ℤ), Prod.ext ?_ ?_⟩
      · simp [zsmul_eq_mul]
      · simp [zsmul_eq_mul, hy, mul_comm]
  · simp only [zmodPlaneLine_def, ite_eq_right hi, mem_zmultiples_iff]
    constructor
    · rintro ⟨k, hk⟩
      simpa [zsmul_eq_mul] using (Prod.ext_iff.mp hk).1.symm
    · intro hx
      refine ⟨(y.val : ℤ), Prod.ext ?_ ?_⟩
      · simp [zsmul_eq_mul, hx]
      · simp [zsmul_eq_mul]

/-- Every `zmodPlaneLine p i` is cyclic. -/
theorem isAddCyclic_zmodPlaneLine (p : ℕ) (i : Fin (p + 1)) :
    IsAddCyclic (zmodPlaneLine p i) := by
  by_cases hi : (i : ℕ) < p
  · rw [zmodPlaneLine_def, ite_eq_left hi]
    infer_instance
  · rw [zmodPlaneLine_def, ite_eq_right hi]
    infer_instance

/-- For prime `p`, every `zmodPlaneLine p i` has cardinality `p`. -/
theorem natCard_zmodPlaneLine (p : ℕ) [Fact p.Prime] (i : Fin (p + 1)) :
    Nat.card (zmodPlaneLine p i) = p := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  by_cases hi : (i : ℕ) < p
  · let f : ZMod p ≃ (zmodPlaneLine p i) :=
      { toFun := fun x ↦ ⟨(x, ((i : ℕ) : ZMod p) * x), by simp [mem_zmodPlaneLine_iff, hi]⟩
        invFun := fun v ↦ v.val.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨x, y⟩, hv⟩ ↦ by
          have hy : y = ((i : ℕ) : ZMod p) * x := by
            simpa [mem_zmodPlaneLine_iff, hi] using hv
          ext <;> simp [hy] }
    rw [Nat.card_congr f.symm, Nat.card_zmod]
  · let f : ZMod p ≃ (zmodPlaneLine p i) :=
      { toFun := fun y ↦ ⟨(0, y), by simp [mem_zmodPlaneLine_iff, hi]⟩
        invFun := fun v ↦ v.val.2
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨x, y⟩, hv⟩ ↦ by
          have hx : x = 0 := by simpa [mem_zmodPlaneLine_iff, hi] using hv
          ext <;> simp [hx] }
    rw [Nat.card_congr f.symm, Nat.card_zmod]

/-- For prime `p`, every `zmodPlaneLine p i` is nontrivial (`≠ ⊥`). -/
theorem zmodPlaneLine_ne_bot (p : ℕ) [Fact p.Prime] (i : Fin (p + 1)) :
    zmodPlaneLine p i ≠ ⊥ := by
  have hp : p.Prime := Fact.out
  intro hbot
  have hcard := natCard_zmodPlaneLine p i
  rw [hbot, AddSubgroup.card_bot] at hcard
  exact hp.ne_one hcard.symm

/-- For prime `p`, every `zmodPlaneLine p i` is a proper subgroup (`≠ ⊤`). -/
theorem zmodPlaneLine_ne_top (p : ℕ) [Fact p.Prime] (i : Fin (p + 1)) :
    zmodPlaneLine p i ≠ ⊤ := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  intro htop
  have hcard := natCard_zmodPlaneLine p i
  rw [htop, AddSubgroup.card_top, Nat.card_prod, Nat.card_zmod] at hcard
  have : p * 1 = p * p := by simpa using hcard.symm
  exact hp.ne_one (Nat.mul_left_cancel hp.pos this).symm

/-- Distinct lines in `ZMod p × ZMod p` intersect trivially:
`zmodPlaneLine p i ⊓ zmodPlaneLine p j = ⊥` whenever `i ≠ j`. -/
theorem zmodPlaneLine_inf_eq_bot (p : ℕ) [Fact p.Prime] {i j : Fin (p + 1)} (hij : i ≠ j) :
    zmodPlaneLine p i ⊓ zmodPlaneLine p j = ⊥ := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [eq_bot_iff]
  rintro ⟨x, y⟩ hmem
  obtain ⟨hvi, hvj⟩ : (x, y) ∈ zmodPlaneLine p i ∧ (x, y) ∈ zmodPlaneLine p j := hmem
  rw [mem_bot]
  rw [mem_zmodPlaneLine_iff] at hvi hvj
  by_cases hi : (i : ℕ) < p <;> by_cases hj : (j : ℕ) < p
  · simp only [ite_eq_left hi, ite_eq_left hj] at hvi hvj
    have hdiff : (((i : ℕ) : ZMod p) - ((j : ℕ) : ZMod p)) * x = 0 := by
      rw [sub_mul, ← hvi, ← hvj, sub_self]
    have hne_cast : ((i : ℕ) : ZMod p) ≠ ((j : ℕ) : ZMod p) := by
      intro heq
      have hval : (i : ℕ) = (j : ℕ) := by
        rw [← ZMod.val_natCast_of_lt hi, ← ZMod.val_natCast_of_lt hj, heq]
      exact hij (Fin.ext hval)
    have hx0 : x = 0 := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne_cast)
    rw [hx0, mul_zero] at hvi
    exact Prod.ext hx0 hvi
  · simp only [ite_eq_left hi, ite_eq_right hj] at hvi hvj
    rw [hvj, mul_zero] at hvi
    exact Prod.ext hvj hvi
  · simp only [ite_eq_right hi, ite_eq_left hj] at hvi hvj
    rw [hvi, mul_zero] at hvj
    exact Prod.ext hvi hvj
  · exfalso
    exact hij (Fin.ext (by omega))

/-- For prime `p`, the map `zmodPlaneLine p : Fin (p + 1) → AddSubgroup (ZMod p × ZMod p)` is
injective. -/
theorem zmodPlaneLine_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (zmodPlaneLine p) := by
  intro i j hij
  by_contra hne
  have hinf := zmodPlaneLine_inf_eq_bot p hne
  rw [hij, inf_idem] at hinf
  exact zmodPlaneLine_ne_bot p j hinf

/-- The `p + 1` lines `zmodPlaneLine p i` cover all of `ZMod p × ZMod p`. -/
theorem iUnion_zmodPlaneLine (p : ℕ) [Fact p.Prime] :
    (⋃ i : Fin (p + 1), (zmodPlaneLine p i : Set (ZMod p × ZMod p))) = Set.univ := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  ext ⟨x, y⟩
  simp only [Set.mem_iUnion, SetLike.mem_coe, Set.mem_univ, iff_true]
  by_cases hx : x = 0
  · refine ⟨Fin.last p, ?_⟩
    rw [mem_zmodPlaneLine_iff]
    simp [hx]
  · let m : ZMod p := y * x⁻¹
    have hm_lt : m.val < p := ZMod.val_lt m
    refine ⟨⟨m.val, Nat.lt_succ_of_lt hm_lt⟩, ?_⟩
    rw [mem_zmodPlaneLine_iff]
    simp only [ite_eq_left hm_lt, ZMod.natCast_zmod_val]
    exact (inv_mul_cancel_right₀ hx y).symm

/-- The `p + 1` lines `zmodPlaneLine p` form a proper additive subgroup cover of
`ZMod p × ZMod p`. -/
theorem isProperCover_zmodPlaneLine (p : ℕ) [Fact p.Prime] :
    IsProperCover Finset.univ (zmodPlaneLine p) :=
  isProperCover_univ_iff.mpr ⟨zmodPlaneLine_ne_top p, iUnion_zmodPlaneLine p⟩

/-- **Exhaustiveness of `zmodPlaneLine`**: for prime `p`, every proper nontrivial additive subgroup
`H` of `ZMod p × ZMod p` (`H ≠ ⊥`, `H ≠ ⊤`) equals `zmodPlaneLine p i` for some
`i : Fin (p + 1)`. -/
theorem eq_zmodPlaneLine_of_ne_bot_of_ne_top {p : ℕ} [Fact p.Prime]
    {H : AddSubgroup (ZMod p × ZMod p)} (hbot : H ≠ ⊥) (htop : H ≠ ⊤) :
    ∃ i : Fin (p + 1), H = zmodPlaneLine p i := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hmul : Nat.card H * H.index = p ^ 2 := by
    rw [AddSubgroup.card_mul_index, Nat.card_prod, Nat.card_zmod, sq]
  have hdvd : Nat.card H ∣ p ^ 2 := ⟨H.index, hmul.symm⟩
  obtain ⟨k, hk_le, hk⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hk_ne0 : k ≠ 0 := by
    rintro rfl
    rw [pow_zero, AddSubgroup.card_eq_one] at hk
    exact hbot hk
  have hk_ne2 : k ≠ 2 := by
    rintro rfl
    rw [hk] at hmul
    have hidx1 : H.index = 1 :=
      Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (hmul.trans (mul_one _).symm)
    exact htop (AddSubgroup.index_eq_one.mp hidx1)
  have hk1 : k = 1 := by omega
  have hcardH : Nat.card H = p := by simpa [hk1] using hk
  have ⟨v, hvH, hv0⟩ : ∃ v ∈ H, v ≠ 0 := by
    by_contra! hall
    exact hbot (eq_bot_iff.mpr fun x hx ↦ mem_bot.mpr (hall x hx))
  have hv_union : v ∈ ⋃ i : Fin (p + 1), (zmodPlaneLine p i : Set (ZMod p × ZMod p)) :=
    (iUnion_zmodPlaneLine p).symm ▸ Set.mem_univ v
  obtain ⟨i, hvi⟩ := Set.mem_iUnion.mp hv_union
  refine ⟨i, ?_⟩
  let Z : AddSubgroup (ZMod p × ZMod p) := zmultiples v
  have hZH : Z ≤ H := zmultiples_le.mpr hvH
  have hZL : Z ≤ zmodPlaneLine p i := zmultiples_le.mpr hvi
  have hpv : p • v = 0 := by ext <;> simp
  have hcardZ : Nat.card Z = p := by rw [Nat.card_zmultiples, addOrderOf_eq_prime hpv hv0]
  have hfinH : Finite H := Nat.finite_of_card_ne_zero (by rw [hcardH]; exact hp.ne_zero)
  have hfinL : Finite (zmodPlaneLine p i) :=
    Nat.finite_of_card_ne_zero (by rw [natCard_zmodPlaneLine p i]; exact hp.ne_zero)
  have hZEqH : Z = H := AddSubgroup.eq_of_le_of_card_ge hZH (by rw [hcardZ, hcardH])
  have hZEqL : Z = zmodPlaneLine p i :=
    AddSubgroup.eq_of_le_of_card_ge hZL (by rw [hcardZ, natCard_zmodPlaneLine])
  exact hZEqH.symm.trans hZEqL

/-- Uniqueness-enhanced exhaustiveness: every proper nontrivial additive subgroup of
`ZMod p × ZMod p` equals `zmodPlaneLine p i` for a unique `i : Fin (p + 1)`. -/
theorem existsUnique_zmodPlaneLine_of_ne_bot_of_ne_top {p : ℕ} [Fact p.Prime]
    {H : AddSubgroup (ZMod p × ZMod p)} (hbot : H ≠ ⊥) (htop : H ≠ ⊤) :
    ∃! i : Fin (p + 1), H = zmodPlaneLine p i := by
  obtain ⟨i, rfl⟩ := eq_zmodPlaneLine_of_ne_bot_of_ne_top hbot htop
  exact ⟨i, rfl, fun j hj ↦ zmodPlaneLine_injective p hj.symm⟩

/-- For every prime `p`, the additive subgroup covering number of `ZMod p × ZMod p` is `p + 1`. -/
@[simp]
theorem coveringNumber_zmod_prod_zmod (p : ℕ) [Fact p.Prime] :
    coveringNumber (ZMod p × ZMod p) = (p + 1 : ℕ) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  refine le_antisymm
    (coveringNumber_le_of_cover (zmodPlaneLine p) (zmodPlaneLine_ne_top p) (iUnion_zmodPlaneLine p))
    ?_
  have hcard : Nat.card (ZMod p × ZMod p) = p ^ 2 := by
    rw [Nat.card_prod, Nat.card_zmod, sq]
  exact natCast_succ_le_coveringNumber_of_card hp hcard

end ElementaryPPlane

end AddSubgroup

/-! ### 3. Finite abelian $p$-group coverability characterization -/

namespace IsAddPGroup

/-- **Four-way `TFAE` characterization of coverability for finite abelian $p$-groups**:
for a prime `p` and a finite additive commutative `p`-group `A` (`IsAddPGroup p A`), the following
are equivalent:
1. `AddSubgroup.IsCoverable A`;
2. `AddSubgroup.coveringNumber A = p + 1`;
3. `¬ IsAddCyclic A`;
4. `∃ K : AddSubgroup A, Nonempty (A ⧸ K ≃+ ZMod p × ZMod p)`. -/
theorem isCoverable_tfae {p : ℕ} {A : Type*} [AddCommGroup A] [Finite A]
    (hp : p.Prime) (hA : IsAddPGroup p A) :
    List.TFAE
      [ AddSubgroup.IsCoverable A,
        AddSubgroup.coveringNumber A = (p + 1 : ℕ),
        ¬ IsAddCyclic A,
        ∃ K : AddSubgroup A, Nonempty (A ⧸ K ≃+ ZMod p × ZMod p) ] := by
  have : Fact p.Prime := ⟨hp⟩
  tfae_have 2 → 1 := fun h ↦
    AddSubgroup.coveringNumber_ne_top_iff.mp (h ▸ ENat.natCast_ne_top (p + 1))
  tfae_have 1 → 3 := fun h _ ↦ AddSubgroup.not_isCoverable_of_isAddCyclic h
  tfae_have 3 → 4 := by
    intro hncyc
    classical
    obtain ⟨ι, hι, n, hn_gt1, ⟨ev⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' A
    obtain ⟨M, hcard_dvd⟩ := hA.exists_card_dvd_pow
    have hni_pow : ∀ i : ι, ∃ r : ℕ, r ≠ 0 ∧ n i = p ^ r := by
      intro i
      have : NeZero (n i) := ⟨by have := hn_gt1 i; omega⟩
      let proj : (⨁ j : ι, ZMod (n j)) →+ ZMod (n i) := DFinsupp.evalAddMonoidHom i
      have hproj_surj : Function.Surjective (proj.comp ev.toAddMonoidHom) := fun z ↦
        ⟨ev.symm (DirectSum.of (fun j ↦ ZMod (n j)) i z), by
          change (ev (ev.symm (DirectSum.of (fun j ↦ ZMod (n j)) i z))) i = z
          rw [ev.apply_symm_apply, DirectSum.of_eq_same (β := fun j ↦ ZMod (n j)) i z]⟩
      have hdvdA : Nat.card (ZMod (n i)) ∣ Nat.card A :=
        AddSubgroup.card_dvd_of_surjective hproj_surj
      rw [Nat.card_zmod] at hdvdA
      obtain ⟨r, -, hr⟩ := (Nat.dvd_prime_pow hp).mp (hdvdA.trans hcard_dvd)
      refine ⟨r, ?_, hr⟩
      rintro rfl
      have := hn_gt1 i
      rw [hr, pow_zero] at this
      omega
    have hcard_ι : 2 ≤ Fintype.card ι := by
      by_contra! hlt2
      apply hncyc
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_lt_succ hlt2) with h0 | h1
      · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
        have : Subsingleton A := ev.toEquiv.subsingleton
        infer_instance
      · obtain ⟨i₀⟩ := Fintype.card_eq_one_iff.mp h1
        let inv1 : ZMod (n i₀) →+ A :=
          ev.symm.toAddMonoidHom.comp (DirectSum.of (fun j ↦ ZMod (n j)) i₀)
        have hsurj1 : Function.Surjective inv1 := fun a ↦ by
          refine ⟨(ev a) i₀, ev.injective ?_⟩
          rw [show ev (inv1 ((ev a) i₀)) = DirectSum.of (fun j ↦ ZMod (n j)) i₀ ((ev a) i₀) from
            ev.apply_symm_apply _]
          ext j
          have hj : j = i₀ := Fintype.card_le_one_iff.mp (by omega) j i₀
          rw [hj, DirectSum.of_eq_same (β := fun k ↦ ZMod (n k)) i₀ ((ev a) i₀)]
        exact isAddCyclic_of_surjective inv1 hsurj1
    have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨i₁, i₂, hi₁₂⟩ := exists_pair_ne ι
    obtain ⟨r₁, hr₁, hn₁⟩ := hni_pow i₁
    obtain ⟨r₂, hr₂, hn₂⟩ := hni_pow i₂
    have hdvd₁ : p ∣ n i₁ := hn₁ ▸ dvd_pow_self p hr₁
    have hdvd₂ : p ∣ n i₂ := hn₂ ▸ dvd_pow_self p hr₂
    let π₁ : ZMod (n i₁) →+ ZMod p := (ZMod.castHom hdvd₁ (ZMod p)).toAddMonoidHom
    let π₂ : ZMod (n i₂) →+ ZMod p := (ZMod.castHom hdvd₂ (ZMod p)).toAddMonoidHom
    let c₁ : (⨁ j : ι, ZMod (n j)) →+ ZMod p := π₁.comp (DFinsupp.evalAddMonoidHom i₁)
    let c₂ : (⨁ j : ι, ZMod (n j)) →+ ZMod p := π₂.comp (DFinsupp.evalAddMonoidHom i₂)
    let ψ : A →+ ZMod p × ZMod p := (c₁.prod c₂).comp ev.toAddMonoidHom
    have hψ_surj : Function.Surjective ψ := by
      rintro ⟨u, v⟩
      obtain ⟨z₁, rfl⟩ := ZMod.castHom_surjective hdvd₁ u
      obtain ⟨z₂, rfl⟩ := ZMod.castHom_surjective hdvd₂ v
      refine ⟨ev.symm (DirectSum.of (fun j ↦ ZMod (n j)) i₁ z₁ +
        DirectSum.of (fun j ↦ ZMod (n j)) i₂ z₂), Prod.ext ?_ ?_⟩
      · change π₁ ((ev (ev.symm _)) i₁) = _
        rw [ev.apply_symm_apply, DirectSum.add_apply,
          DirectSum.of_eq_same (β := fun j ↦ ZMod (n j)) i₁ z₁,
          DirectSum.of_eq_of_ne (β := fun j ↦ ZMod (n j)) i₂ i₁ z₂ hi₁₂, add_zero]
        rfl
      · change π₂ ((ev (ev.symm _)) i₂) = _
        rw [ev.apply_symm_apply, DirectSum.add_apply,
          DirectSum.of_eq_of_ne (β := fun j ↦ ZMod (n j)) i₁ i₂ z₁ hi₁₂.symm,
          DirectSum.of_eq_same (β := fun j ↦ ZMod (n j)) i₂ z₂, zero_add]
        rfl
    exact ⟨ψ.ker, ⟨QuotientAddGroup.quotientKerEquivOfSurjective ψ hψ_surj⟩⟩
  tfae_have 4 → 2 := by
    rintro ⟨K, ⟨e⟩⟩
    refine le_antisymm ?_ (hA.natCast_succ_le_coveringNumber hp)
    calc AddSubgroup.coveringNumber A
        ≤ AddSubgroup.coveringNumber (A ⧸ K) := AddSubgroup.coveringNumber_le_quotient K
      _ = AddSubgroup.coveringNumber (ZMod p × ZMod p) := e.addSubgroupCoveringNumber_eq
      _ = (p + 1 : ℕ) := AddSubgroup.coveringNumber_zmod_prod_zmod p
  tfae_finish

end IsAddPGroup

namespace AddSubgroup

/-- Prime-power cardinality formulation of `IsAddPGroup.isCoverable_tfae` (`Nat.card A = p ^ n`). -/
theorem isCoverable_tfae_of_card_eq_prime_pow {p n : ℕ} {A : Type*} [AddCommGroup A]
    (hp : p.Prime) (hcard : Nat.card A = p ^ n) :
    List.TFAE
      [ IsCoverable A,
        coveringNumber A = (p + 1 : ℕ),
        ¬ IsAddCyclic A,
        ∃ K : AddSubgroup A, Nonempty (A ⧸ K ≃+ ZMod p × ZMod p) ] := by
  have hpos : 0 < Nat.card A := by rw [hcard]; exact pow_pos hp.pos n
  have : Finite A := Nat.finite_of_card_ne_zero hpos.ne'
  exact (IsAddPGroup.of_card hcard).isCoverable_tfae hp

/-- The elementary abelian ternary plane `ZMod 3 × ZMod 3` has additive subgroup covering number
`4`. -/
theorem coveringNumber_zmod_three_prod_zmod_three : coveringNumber (ZMod 3 × ZMod 3) = 4 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; simp

end AddSubgroup
