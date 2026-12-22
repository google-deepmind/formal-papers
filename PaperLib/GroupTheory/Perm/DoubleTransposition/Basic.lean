module

public import Mathlib.GroupTheory.GroupAction.Jordan
public import TauCeti.GroupTheory.Perm.Jordan
import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# Double Transpositions: Basic Theory and Overlap Classification

This module defines double transpositions (`Equiv.Perm.IsDoubleTransposition`), establishes their
core algebraic and support properties (involution characterization, order, sign, conjugacy), and
proves the combinatorial overlap classification (overlaps of size $1$, $2$, and $3$) for pairs of
double transpositions.

## Main declarations

- `Equiv.Perm.IsDoubleTransposition`, `Equiv.Perm.isDoubleTransposition_def`,
  `Equiv.Perm.isDoubleTransposition_iff_sq_eq_one_and_card_support`: definition and involution
  characterization.
- `Equiv.Perm.IsDoubleTransposition.sq_eq_one`, `Equiv.Perm.IsDoubleTransposition.inv_eq`,
  `Equiv.Perm.IsDoubleTransposition.orderOf_eq_two`,
  `Equiv.Perm.IsDoubleTransposition.support_eq`,
  `Equiv.Perm.IsDoubleTransposition.card_support_eq_four`,
  `Equiv.Perm.IsDoubleTransposition.sign_eq_one`,
  `Equiv.Perm.IsDoubleTransposition.mem_alternatingGroup`,
  `Equiv.Perm.IsDoubleTransposition.conj`, `Equiv.Perm.IsDoubleTransposition.ne_one`: core API.
- `Equiv.Perm.IsDoubleTransposition.isThreeCycle_mul_sq_of_card_inter_eq_one`,
  `Equiv.Perm.IsDoubleTransposition.isThreeCycle_or_fiveCycle_mul_of_card_inter_eq_three`,
  `Equiv.Perm.IsDoubleTransposition.exists_shared_swap_or_parallel_of_card_inter_eq_two`:
  overlap classification for pairs of double transpositions.

## References

* Coen del Valle, Nick Gill, Pablo Spiga, *On the maximum relational complexity of affine
  groups*, arXiv:2610.20077 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset MulAction Subgroup

namespace Equiv.Perm

/-! ### Definition and basic properties -/

section Basic

variable {α : Type*} [DecidableEq α]

/-- A permutation `σ : Equiv.Perm α` is a *double transposition* if it is a product of two
disjoint transpositions on four pairwise distinct points of `α`. -/
def IsDoubleTransposition (σ : Perm α) : Prop :=
  ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    σ = Equiv.swap a b * Equiv.swap c d

/-- Definitional unfolding of `Equiv.Perm.IsDoubleTransposition`. -/
theorem isDoubleTransposition_def (σ : Perm α) :
    σ.IsDoubleTransposition ↔
      ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        σ = Equiv.swap a b * Equiv.swap c d :=
  Iff.rfl

/-- Disjoint transpositions have disjoint supports. -/
lemma disjoint_swap_of_ne {a b c d : α}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    Disjoint (Equiv.swap a b) (Equiv.swap c d) := by
  intro x
  by_cases hxa : x = a
  · right; subst hxa; exact Equiv.swap_apply_of_ne_of_ne hac had
  · by_cases hxb : x = b
    · right; subst hxb; exact Equiv.swap_apply_of_ne_of_ne hbc hbd
    · left; exact Equiv.swap_apply_of_ne_of_ne hxa hxb

/-- Conjugating a transposition by `g : Perm α` yields `Equiv.swap (g u) (g v)`. -/
lemma conj_swap_eq (g : Perm α) (u v : α) :
    g * Equiv.swap u v * g⁻¹ = Equiv.swap (g u) (g v) := by
  ext x
  simp [Perm.mul_apply, Equiv.swap_apply_def, Equiv.symm_apply_eq]
  split_ifs <;> simp

/-- Explicit evaluation of a product of two disjoint swaps at each of its four moved points and
outside its support. -/
theorem doubleSwap_apply_eq {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (Equiv.swap a b * Equiv.swap c d).IsDoubleTransposition ∧
      (Equiv.swap a b * Equiv.swap c d) a = b ∧
      (Equiv.swap a b * Equiv.swap c d) b = a ∧
      (Equiv.swap a b * Equiv.swap c d) c = d ∧
      (Equiv.swap a b * Equiv.swap c d) d = c ∧
      ∀ z, z ≠ a → z ≠ b → z ≠ c → z ≠ d → (Equiv.swap a b * Equiv.swap c d) z = z := by
  refine ⟨⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hac had, Equiv.swap_apply_left]
  · rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hbc hbd, Equiv.swap_apply_right]
  · rw [Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm]
  · rw [Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
  · intro z hza hzb hzc hzd
    rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hzc hzd, Equiv.swap_apply_of_ne_of_ne hza hzb]

private lemma doubleSwap_apply_a {a b c d : α} (hac : a ≠ c) (had : a ≠ d) :
    (Equiv.swap a b * Equiv.swap c d) a = b := by
  rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hac had, Equiv.swap_apply_left]

private lemma doubleSwap_apply_b {a b c d : α} (hbc : b ≠ c) (hbd : b ≠ d) :
    (Equiv.swap a b * Equiv.swap c d) b = a := by
  rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hbc hbd, Equiv.swap_apply_right]

private lemma doubleSwap_apply_c {a b c d : α} (had : a ≠ d) (hbd : b ≠ d) :
    (Equiv.swap a b * Equiv.swap c d) c = d := by
  rw [Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm]

private lemma doubleSwap_apply_d {a b c d : α} (hac : a ≠ c) (hbc : b ≠ c) :
    (Equiv.swap a b * Equiv.swap c d) d = c := by
  rw [Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]

private lemma doubleSwap_apply_other {a b c d z : α}
    (hza : z ≠ a) (hzb : z ≠ b) (hzc : z ≠ c) (hzd : z ≠ d) :
    (Equiv.swap a b * Equiv.swap c d) z = z := by
  rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hzc hzd, Equiv.swap_apply_of_ne_of_ne hza hzb]

theorem IsDoubleTransposition.sq_eq_one {σ : Perm α} (hσ : σ.IsDoubleTransposition) :
    σ ^ 2 = 1 := by
  rcases hσ with ⟨a, b, c, d, _, hac, had, hbc, hbd, _, rfl⟩
  have hcomm : Commute (Equiv.swap a b) (Equiv.swap c d) :=
    (disjoint_swap_of_ne hac had hbc hbd).commute
  rw [sq, mul_assoc, ← mul_assoc (Equiv.swap c d), hcomm.symm.eq, mul_assoc,
    Equiv.swap_mul_self, mul_one, Equiv.swap_mul_self]

theorem IsDoubleTransposition.apply_apply {σ : Perm α} (hσ : σ.IsDoubleTransposition) (x : α) :
    σ (σ x) = x := by
  have := DFunLike.congr_fun hσ.sq_eq_one x
  simpa [sq, Perm.mul_apply] using this

theorem IsDoubleTransposition.inv_eq {σ : Perm α} (hσ : σ.IsDoubleTransposition) :
    σ⁻¹ = σ := by
  rw [inv_eq_iff_mul_eq_one, ← sq]
  exact hσ.sq_eq_one

theorem IsDoubleTransposition.ne_one {σ : Perm α} (hσ : σ.IsDoubleTransposition) :
    σ ≠ 1 := by
  rcases hσ with ⟨a, b, c, d, hab, hac, had, _, _, _, rfl⟩
  intro h
  have ha : (Equiv.swap a b * Equiv.swap c d) a = a := by rw [h]; rfl
  rw [doubleSwap_apply_a hac had] at ha
  exact hab ha.symm

theorem IsDoubleTransposition.orderOf_eq_two {σ : Perm α} (hσ : σ.IsDoubleTransposition) :
    orderOf σ = 2 :=
  orderOf_eq_prime hσ.sq_eq_one hσ.ne_one

theorem IsDoubleTransposition.conj {σ : Perm α} (hσ : σ.IsDoubleTransposition) (g : Perm α) :
    (g * σ * g⁻¹).IsDoubleTransposition := by
  rcases hσ with ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩
  refine ⟨g a, g b, g c, g d, g.injective.ne hab, g.injective.ne hac, g.injective.ne had,
    g.injective.ne hbc, g.injective.ne hbd, g.injective.ne hcd, ?_⟩
  have h1 : g * (Equiv.swap a b * Equiv.swap c d) * g⁻¹ =
      (g * Equiv.swap a b * g⁻¹) * (g * Equiv.swap c d * g⁻¹) := by group
  rw [h1, conj_swap_eq, conj_swap_eq]

theorem IsDoubleTransposition.support_eq [Fintype α] {σ : Perm α}
    {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (hσ : σ = Equiv.swap a b * Equiv.swap c d) :
    σ.supportFinset = {a, b, c, d} := by
  subst hσ
  ext x
  simp only [mem_supportFinset_iff, mem_insert, mem_singleton]
  by_cases hxc : x = c
  · subst hxc; rw [doubleSwap_apply_c had hbd]; simp [hcd.symm]
  · by_cases hxd : x = d
    · subst hxd; rw [doubleSwap_apply_d hac hbc]; simp [hcd]
    · by_cases hxa : x = a
      · subst hxa; rw [doubleSwap_apply_a hac had]; simp [hab.symm]
      · by_cases hxb : x = b
        · subst hxb; rw [doubleSwap_apply_b hbc hbd]; simp [hab]
        · rw [doubleSwap_apply_other hxa hxb hxc hxd]; simp [hxa, hxb, hxc, hxd]

theorem IsDoubleTransposition.card_support_eq_four [Fintype α] {σ : Perm α}
    (hσ : σ.IsDoubleTransposition) : σ.supportFinset.card = 4 := by
  rcases hσ with ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩
  rw [IsDoubleTransposition.support_eq hab hac had hbc hbd hcd rfl]
  simp [hab, hac, had, hbc, hbd, hcd]

theorem IsDoubleTransposition.sign_eq_one [Fintype α] {σ : Perm α}
    (hσ : σ.IsDoubleTransposition) : Perm.sign σ = 1 := by
  rcases hσ with ⟨a, b, c, d, hab, _, _, _, _, hcd, rfl⟩
  rw [map_mul, sign_swap hab, sign_swap hcd]
  decide

theorem IsDoubleTransposition.mem_alternatingGroup [Fintype α] {σ : Perm α}
    (hσ : σ.IsDoubleTransposition) : σ ∈ alternatingGroup α :=
  Equiv.Perm.mem_alternatingGroup.mpr hσ.sign_eq_one

/-- A permutation of a finite type is a double transposition if and only if it is an involution
with support of cardinality $4$. -/
theorem isDoubleTransposition_iff_sq_eq_one_and_card_support [Fintype α] {σ : Perm α} :
    σ.IsDoubleTransposition ↔ σ ^ 2 = 1 ∧ σ.supportFinset.card = 4 := by
  refine ⟨fun h ↦ ⟨h.sq_eq_one, h.card_support_eq_four⟩, ?_⟩
  rintro ⟨hsq, hcard⟩
  have hinv : ∀ x, σ (σ x) = x := fun x ↦ by
    have := DFunLike.congr_fun hsq x; simpa [sq, Perm.mul_apply] using this
  obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < σ.supportFinset.card)
  set b := σ a
  have hab : a ≠ b := (mem_supportFinset_iff.mp ha).symm
  have hb : b ∈ σ.supportFinset := by rw [mem_supportFinset_iff, hinv a]; exact hab
  have hrem : (σ.supportFinset \ {a, b}).card = 2 := by
    have hsub : ({a, b} : Finset α) ⊆ σ.supportFinset := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    rw [card_sdiff_of_subset hsub, hcard, card_pair hab]
  obtain ⟨c, hc⟩ := card_pos.mp (by omega : 0 < (σ.supportFinset \ {a, b}).card)
  rw [mem_sdiff, mem_insert, mem_singleton, not_or] at hc
  rcases hc with ⟨hc_supp, hca', hcb'⟩
  have hca : c ≠ a := hca'
  have hcb : c ≠ b := hcb'
  set d := σ c
  have hcd : c ≠ d := (mem_supportFinset_iff.mp hc_supp).symm
  have hda : d ≠ a := fun h ↦ hcb (by rw [← hinv c, show σ c = d from rfl, h])
  have hdb : d ≠ b := fun h ↦ hca (by rw [← hinv c, show σ c = d from rfl, h, hinv a])
  have hd : d ∈ σ.supportFinset := by rw [mem_supportFinset_iff, hinv c]; exact hcd
  have hsupp_eq : σ.supportFinset = {a, b, c, d} := by
    symm
    refine eq_of_subset_of_card_le ?_ ?_
    · intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    · rw [hcard]
      have h4 : ({a, b, c, d} : Finset α).card = 4 := by
        simp [hab, hca.symm, hda.symm, hcb.symm, hdb.symm, hcd]
      omega
  refine ⟨a, b, c, d, hab, hca.symm, hda.symm, hcb.symm, hdb.symm, hcd, ?_⟩
  ext x
  by_cases hxa : x = a
  · subst hxa; rw [doubleSwap_apply_a hca.symm hda.symm]
  · by_cases hxb : x = b
    · subst hxb; rw [doubleSwap_apply_b hcb.symm hdb.symm, hinv a]
    · by_cases hxc : x = c
      · subst hxc; rw [doubleSwap_apply_c hda.symm hdb.symm]
      · by_cases hxd : x = d
        · subst hxd; rw [doubleSwap_apply_d hca.symm hcb.symm, hinv c]
        · have hx_not : x ∉ σ.supportFinset := by rw [hsupp_eq]; simp [hxa, hxb, hxc, hxd]
          rw [notMem_supportFinset_iff.mp hx_not, doubleSwap_apply_other hxa hxb hxc hxd]

end Basic

/-! ### Overlap classification for pairs of double transpositions -/

section Overlaps

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Two points form a $2$-cycle of a double transposition `σ` iff `σ` swaps them and they are
distinct. -/
private lemma exists_pair_of_mem_support {σ : Perm α} (hσ : σ.IsDoubleTransposition)
    {a : α} (ha : a ∈ σ.supportFinset) :
    ∃ c d : α, a ≠ σ a ∧ a ≠ c ∧ a ≠ d ∧ σ a ≠ c ∧ σ a ≠ d ∧ c ≠ d ∧
      σ = Equiv.swap a (σ a) * Equiv.swap c d := by
  rcases hσ with ⟨x, y, z, w, hxy, hxz, hxw, hyz, hyw, hzw, rfl⟩
  have hsupp := IsDoubleTransposition.support_eq hxy hxz hxw hyz hyw hzw rfl
  rw [hsupp, mem_insert, mem_insert, mem_insert, mem_singleton] at ha
  have hcomm : Equiv.swap x y * Equiv.swap z w = Equiv.swap z w * Equiv.swap x y :=
    (disjoint_swap_of_ne hxz hxw hyz hyw).commute.eq
  rcases ha with rfl | rfl | rfl | rfl
  · rw [doubleSwap_apply_a hxz hxw]; exact ⟨z, w, hxy, hxz, hxw, hyz, hyw, hzw, rfl⟩
  · rw [doubleSwap_apply_b hyz hyw, Equiv.swap_comm x a]
    exact ⟨z, w, hxy.symm, hyz, hyw, hxz, hxw, hzw, rfl⟩
  · rw [doubleSwap_apply_c hxw hyw, hcomm]
    exact ⟨x, y, hzw, hxz.symm, hyz.symm, hxw.symm, hyw.symm, hxy, rfl⟩
  · rw [doubleSwap_apply_d hxz hyz, hcomm, Equiv.swap_comm z a]
    exact ⟨x, y, hzw.symm, hxw.symm, hyw.symm, hxz.symm, hyz.symm, hxy, rfl⟩

/-- A permutation acting as a $3$-cycle on `{u, v, w}` and fixing all other points is a
$3$-cycle. -/
private lemma isThreeCycle_of_action {σ : Perm α} {u v w : α}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hu : σ u = v) (hv : σ v = w) (hw : σ w = u)
    (hfix : ∀ z, z ≠ u → z ≠ v → z ≠ w → σ z = z) :
    σ.IsThreeCycle := by
  have heq : σ = Equiv.swap u w * Equiv.swap u v := by
    ext z
    by_cases hzu : z = u
    · subst hzu
      rw [hu, Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne huv.symm hvw]
    · by_cases hzv : z = v
      · subst hzv; rw [hv, Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]
      · by_cases hzw : z = w
        · subst hzw
          rw [hw, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne huw.symm hvw.symm,
            Equiv.swap_apply_right]
        · rw [hfix z hzu hzv hzw, Perm.mul_apply,
            Equiv.swap_apply_of_ne_of_ne hzu hzv, Equiv.swap_apply_of_ne_of_ne hzu hzw]
  rw [heq]
  exact isThreeCycle_swap_mul_swap_same huw huv hvw.symm

/-- A permutation cycling five pairwise distinct points and fixing all other points is a
$5$-cycle. -/
private lemma isCycle_and_card_five_of_action {σ : Perm α} {x₀ x₁ x₂ x₃ x₄ : α}
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h03 : x₀ ≠ x₃) (h04 : x₀ ≠ x₄)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄)
    (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h34 : x₃ ≠ x₄)
    (h0 : σ x₀ = x₁) (h1 : σ x₁ = x₂) (h2 : σ x₂ = x₃) (h3 : σ x₃ = x₄) (h4 : σ x₄ = x₀)
    (hfix : ∀ z, z ≠ x₀ → z ≠ x₁ → z ≠ x₂ → z ≠ x₃ → z ≠ x₄ → σ z = z) :
    σ.IsCycle ∧ σ.supportFinset.card = 5 := by
  have hsupp : σ.supportFinset = {x₀, x₁, x₂, x₃, x₄} := by
    ext z
    simp only [mem_supportFinset_iff, mem_insert, mem_singleton]
    constructor
    · intro hz; by_contra h; push Not at h
      exact hz (hfix z h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · rw [h0]; exact h01.symm
      · rw [h1]; exact h12.symm
      · rw [h2]; exact h23.symm
      · rw [h3]; exact h34.symm
      · rw [h4]; exact h04
  refine ⟨⟨x₀, by rw [h0]; exact h01.symm, fun z hz ↦ ?_⟩, ?_⟩
  · have hzm : z ∈ σ.supportFinset := mem_supportFinset_iff.mpr hz
    rw [hsupp, mem_insert, mem_insert, mem_insert, mem_insert, mem_singleton] at hzm
    rcases hzm with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, by simpa using h0⟩
    · refine ⟨2, ?_⟩; change (σ * σ) x₀ = z; rw [Perm.mul_apply, h0, h1]
    · refine ⟨3, ?_⟩; change (σ * σ * σ) x₀ = z; rw [Perm.mul_apply, Perm.mul_apply, h0, h1, h2]
    · refine ⟨4, ?_⟩; change (σ * σ * σ * σ) x₀ = z
      rw [Perm.mul_apply, Perm.mul_apply, Perm.mul_apply, h0, h1, h2, h3]
  · rw [hsupp]; simp [h01, h02, h03, h04, h12, h13, h14, h23, h24, h34]

/-- **Overlap-1 lemma**: if two double transpositions `x` and `y` have supports intersecting in a
single point, then `(x * y) ^ 2` is a $3$-cycle. -/
theorem IsDoubleTransposition.isThreeCycle_mul_sq_of_card_inter_eq_one
    {x y : Perm α} (hx : x.IsDoubleTransposition) (hy : y.IsDoubleTransposition)
    (hinter : (x.supportFinset ∩ y.supportFinset).card = 1) :
    ((x * y) ^ 2).IsThreeCycle := by
  obtain ⟨a, ha⟩ := card_eq_one.mp hinter
  have ha_mem : a ∈ x.supportFinset ∩ y.supportFinset := by rw [ha]; exact mem_singleton_self a
  obtain ⟨c, d, hab, hac, had, hbc, hbd, hcd, hx_eq⟩ :=
    exists_pair_of_mem_support hx (mem_inter.mp ha_mem).1
  obtain ⟨f, g, hae, haf, hag, hef, heg, hfg, hy_eq⟩ :=
    exists_pair_of_mem_support hy (mem_inter.mp ha_mem).2
  set b := x a; set e := y a
  have hx_supp : x.supportFinset = {a, b, c, d} :=
    IsDoubleTransposition.support_eq hab hac had hbc hbd hcd hx_eq
  have hy_supp : y.supportFinset = {a, e, f, g} :=
    IsDoubleTransposition.support_eq hae haf hag hef heg hfg hy_eq
  have hdisj : ∀ u ∈ ({b, c, d} : Finset α), ∀ v ∈ ({e, f, g} : Finset α), u ≠ v := by
    intro u hu v hv huv; subst huv
    have hu_a : u = a := mem_singleton.mp
      (ha ▸ mem_inter.mpr ⟨by rw [hx_supp]; exact mem_insert_of_mem hu,
        by rw [hy_supp]; exact mem_insert_of_mem hv⟩)
    subst hu_a; simp only [mem_insert, mem_singleton] at hu
    rcases hu with h | h | h
    · exact hab h
    · exact hac h
    · exact had h
  have hbe : b ≠ e := hdisj b (by simp) e (by simp)
  have hbf : b ≠ f := hdisj b (by simp) f (by simp)
  have hbg : b ≠ g := hdisj b (by simp) g (by simp)
  have hce : c ≠ e := hdisj c (by simp) e (by simp)
  have hcf : c ≠ f := hdisj c (by simp) f (by simp)
  have hcg : c ≠ g := hdisj c (by simp) g (by simp)
  have hde : d ≠ e := hdisj d (by simp) e (by simp)
  have hdf : d ≠ f := hdisj d (by simp) f (by simp)
  have hdg : d ≠ g := hdisj d (by simp) g (by simp)
  have hxy_a : (x * y) a = e := by
    rw [Perm.mul_apply, hx_eq, hy_eq, doubleSwap_apply_a haf hag,
      doubleSwap_apply_other hae.symm hbe.symm hce.symm hde.symm]
  have hxy_e : (x * y) e = b := by
    rw [Perm.mul_apply, hx_eq, hy_eq, doubleSwap_apply_b hef heg, doubleSwap_apply_a hac had]
  have hxy_b : (x * y) b = a := by
    rw [Perm.mul_apply, hx_eq, hy_eq, doubleSwap_apply_other hab.symm hbe hbf hbg,
      doubleSwap_apply_b hbc hbd]
  have hxy_c : (x * y) c = d := by
    rw [Perm.mul_apply, hx_eq, hy_eq, doubleSwap_apply_other hac.symm hce hcf hcg,
      doubleSwap_apply_c had hbd]
  have hxy_d : (x * y) d = c := by
    rw [Perm.mul_apply, hx_eq, hy_eq, doubleSwap_apply_other had.symm hde hdf hdg,
      doubleSwap_apply_d hac hbc]
  have hxy_f : (x * y) f = g := by
    rw [Perm.mul_apply, hx_eq, hy_eq, doubleSwap_apply_c hag heg,
      doubleSwap_apply_other hag.symm hbg.symm hcg.symm hdg.symm]
  have hxy_g : (x * y) g = f := by
    rw [Perm.mul_apply, hx_eq, hy_eq, doubleSwap_apply_d haf hef,
      doubleSwap_apply_other haf.symm hbf.symm hcf.symm hdf.symm]
  refine isThreeCycle_of_action hab hae hbe
    (by simp [sq, Perm.mul_apply, hxy_a, hxy_e])
    (by simp [sq, Perm.mul_apply, hxy_b, hxy_a])
    (by simp [sq, Perm.mul_apply, hxy_e, hxy_b]) (fun z hza hzb hze ↦ ?_)
  by_cases hzc : z = c
  · subst hzc; simp [sq, Perm.mul_apply, hxy_c, hxy_d]
  · by_cases hzd : z = d
    · subst hzd; simp [sq, Perm.mul_apply, hxy_d, hxy_c]
    · by_cases hzf : z = f
      · subst hzf; simp [sq, Perm.mul_apply, hxy_f, hxy_g]
      · by_cases hzg : z = g
        · subst hzg; simp [sq, Perm.mul_apply, hxy_g, hxy_f]
        · have hz_xy : (x * y) z = z := by
            rw [Perm.mul_apply, hx_eq, hy_eq, doubleSwap_apply_other hza hze hzf hzg,
              doubleSwap_apply_other hza hzb hzc hzd]
          simp [sq, Perm.mul_apply, hz_xy]

/-- **Overlap-3 lemma**: if two double transpositions `x` and `y` have supports intersecting in
$3$ points, then `x * y` is either a $3$-cycle or a $5$-cycle. -/
theorem IsDoubleTransposition.isThreeCycle_or_fiveCycle_mul_of_card_inter_eq_three
    {x y : Perm α} (hx : x.IsDoubleTransposition) (hy : y.IsDoubleTransposition)
    (hinter : (x.supportFinset ∩ y.supportFinset).card = 3) :
    (x * y).IsThreeCycle ∨ ((x * y).IsCycle ∧ (x * y).supportFinset.card = 5) := by
  have hx4 : x.supportFinset.card = 4 := hx.card_support_eq_four
  have hy4 : y.supportFinset.card = 4 := hy.card_support_eq_four
  have hsdiff_x : (x.supportFinset \ y.supportFinset).card = 1 := by
    have := card_sdiff_add_card_inter x.supportFinset y.supportFinset; omega
  have hsdiff_y : (y.supportFinset \ x.supportFinset).card = 1 := by
    have :=
      card_sdiff_add_card_inter y.supportFinset x.supportFinset; rw [inter_comm] at this; omega
  obtain ⟨b, hb_eq⟩ := card_eq_one.mp hsdiff_x
  obtain ⟨e, he_eq⟩ := card_eq_one.mp hsdiff_y
  rcases mem_sdiff.mp (hb_eq ▸ mem_singleton_self b) with ⟨hbx, hby⟩
  rcases mem_sdiff.mp (he_eq ▸ mem_singleton_self e) with ⟨hey, hex⟩
  obtain ⟨c, d, hba, hbc, hbd, hac, had, hcd, hx_eq⟩ := exists_pair_of_mem_support hx hbx
  set a := x b
  have hx_supp : x.supportFinset = {b, a, c, d} :=
    IsDoubleTransposition.support_eq hba hbc hbd hac had hcd hx_eq
  have hax : a ∈ x.supportFinset := by rw [hx_supp]; simp
  have hcx : c ∈ x.supportFinset := by rw [hx_supp]; simp
  have hdx : d ∈ x.supportFinset := by rw [hx_supp]; simp
  have hnot_sd : ∀ u ∈ x.supportFinset, u ≠ b → u ∈ y.supportFinset := fun u hu hub ↦ by
    by_contra huy
    exact hub (mem_singleton.mp (hb_eq ▸ mem_sdiff.mpr ⟨hu, huy⟩))
  have hay : a ∈ y.supportFinset := hnot_sd a hax hba.symm
  have hcy : c ∈ y.supportFinset := hnot_sd c hcx hbc.symm
  have hdy : d ∈ y.supportFinset := hnot_sd d hdx hbd.symm
  have heb : e ≠ b := fun h ↦ hex (h ▸ hbx)
  have hea : e ≠ a := fun h ↦ hex (h ▸ hax)
  have hec : e ≠ c := fun h ↦ hex (h ▸ hcx)
  have hed : e ≠ d := fun h ↦ hex (h ▸ hdx)
  have hy_supp : y.supportFinset = {a, c, d, e} := by
    symm
    refine eq_of_subset_of_card_le ?_ ?_
    · intro u hu; simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> assumption
    · rw [hy4]
      have h4 : ({a, c, d, e} : Finset α).card = 4 := by
        simp [hac, had, hea.symm, hcd, hec.symm, hed.symm]
      omega
  have hinv_y : ∀ z, y (y z) = z := hy.apply_apply
  have hye_mem : y e ∈ ({a, c, d} : Finset α) := by
    have h1 : y e ∈ y.supportFinset := by
      rw [mem_supportFinset_iff, hinv_y e]; exact (mem_supportFinset_iff.mp hey).symm
    rw [hy_supp, mem_insert, mem_insert, mem_insert, mem_singleton] at h1
    rcases h1 with h | h | h | h
    · simp [h]
    · simp [h]
    · simp [h]
    · exact False.elim ((mem_supportFinset_iff.mp hey) h)
  have hfix_y : ∀ z, z ≠ a → z ≠ c → z ≠ d → z ≠ e → y z = z := fun z hza hzc hzd hze ↦
    notMem_supportFinset_iff.mp (by rw [hy_supp]; simp [hza, hzc, hzd, hze])
  simp only [mem_insert, mem_singleton] at hye_mem
  rcases hye_mem with hye | hye | hye
  · have hyc : y c = d := by
      have hc_s : y c ∈ y.supportFinset := by
        rw [mem_supportFinset_iff, hinv_y c]; exact (mem_supportFinset_iff.mp hcy).symm
      rw [hy_supp] at hc_s; simp only [mem_insert, mem_singleton] at hc_s
      rcases hc_s with h | h | h | h
      · exact False.elim (hec (by rw [← hinv_y e, hye, ← h, hinv_y c]))
      · exact False.elim ((mem_supportFinset_iff.mp hcy) h)
      · exact h
      · exact False.elim (hac (by rw [← hye, ← h, hinv_y c]))
    have hyd : y d = c := by rw [← hyc, hinv_y]
    have hya : y a = e := by rw [← hye, hinv_y]
    left
    refine isThreeCycle_of_action hea.symm hba.symm heb
      (by rw [Perm.mul_apply, hya, hx_eq, doubleSwap_apply_other heb hea hec hed])
      (by rw [Perm.mul_apply, hye, hx_eq, doubleSwap_apply_b hac had])
      (by rw [Perm.mul_apply, notMem_supportFinset_iff.mp hby, hx_eq, doubleSwap_apply_a hbc hbd])
      (fun z hza hze hzb ↦ ?_)
    by_cases hzc : z = c
    · subst hzc; rw [Perm.mul_apply, hyc, hx_eq, doubleSwap_apply_d hbc hac]
    · by_cases hzd : z = d
      · subst hzd; rw [Perm.mul_apply, hyd, hx_eq, doubleSwap_apply_c hbd had]
      · rw [Perm.mul_apply, hfix_y z hza hzc hzd hze, hx_eq,
          doubleSwap_apply_other hzb hza hzc hzd]
  · have hya : y a = d := by
      have ha_s : y a ∈ y.supportFinset := by
        rw [mem_supportFinset_iff, hinv_y a]; exact (mem_supportFinset_iff.mp hay).symm
      rw [hy_supp] at ha_s; simp only [mem_insert, mem_singleton] at ha_s
      rcases ha_s with h | h | h | h
      · exact False.elim ((mem_supportFinset_iff.mp hay) h)
      · exact False.elim (hea (by rw [← hinv_y e, hye, ← h, hinv_y a]))
      · exact h
      · exact False.elim (hac (by rw [← hye, ← h, hinv_y a]))
    have hyd : y d = a := by rw [← hya, hinv_y]
    have hyc : y c = e := by rw [← hye, hinv_y]
    right
    refine isCycle_and_card_five_of_action hba hbc heb.symm hbd hac hea.symm had hec.symm hcd hed
      (by rw [Perm.mul_apply, notMem_supportFinset_iff.mp hby, hx_eq, doubleSwap_apply_a hbc hbd])
      (by rw [Perm.mul_apply, hya, hx_eq, doubleSwap_apply_d hbc hac])
      (by rw [Perm.mul_apply, hyc, hx_eq, doubleSwap_apply_other heb hea hec hed])
      (by rw [Perm.mul_apply, hye, hx_eq, doubleSwap_apply_c hbd had])
      (by rw [Perm.mul_apply, hyd, hx_eq, doubleSwap_apply_b hac had])
      (fun z hzb hza hzc hze hzd ↦ by
        rw [Perm.mul_apply, hfix_y z hza hzc hzd hze, hx_eq,
          doubleSwap_apply_other hzb hza hzc hzd])
  · have hya : y a = c := by
      have ha_s : y a ∈ y.supportFinset := by
        rw [mem_supportFinset_iff, hinv_y a]; exact (mem_supportFinset_iff.mp hay).symm
      rw [hy_supp] at ha_s; simp only [mem_insert, mem_singleton] at ha_s
      rcases ha_s with h | h | h | h
      · exact False.elim ((mem_supportFinset_iff.mp hay) h)
      · exact h
      · exact False.elim (hea (by rw [← hinv_y e, hye, ← h, hinv_y a]))
      · exact False.elim (had (by rw [← hye, ← h, hinv_y a]))
    have hyc : y c = a := by rw [← hya, hinv_y]
    have hyd : y d = e := by rw [← hye, hinv_y]
    right
    refine isCycle_and_card_five_of_action hba hbd heb.symm hbc had hea.symm hac hed.symm hcd.symm
      hec
      (by rw [Perm.mul_apply, notMem_supportFinset_iff.mp hby, hx_eq, doubleSwap_apply_a hbc hbd])
      (by rw [Perm.mul_apply, hya, hx_eq, doubleSwap_apply_c hbd had])
      (by rw [Perm.mul_apply, hyd, hx_eq, doubleSwap_apply_other heb hea hec hed])
      (by rw [Perm.mul_apply, hye, hx_eq, doubleSwap_apply_d hbc hac])
      (by rw [Perm.mul_apply, hyc, hx_eq, doubleSwap_apply_b hac had])
      (fun z hzb hza hzd hze hzc ↦ by
        rw [Perm.mul_apply, hfix_y z hza hzc hzd hze, hx_eq,
          doubleSwap_apply_other hzb hza hzc hzd])

/-- **Overlap-2 lemma**: let `x = (a b)(c d)` and `y` be double transpositions whose supports
intersect in exactly $2$ points. Then either the subgroup `⟨x, y⟩` contains two distinct double
transpositions sharing a transposition, or else `y` is parallel to `x`: there exist distinct
`e, f ∉ x.support` such that `y = (u e)(v f)` with `u ∈ {a, b}` and `v ∈ {c, d}`. -/
theorem IsDoubleTransposition.exists_shared_swap_or_parallel_of_card_inter_eq_two
    {x y : Perm α} {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hx : x = Equiv.swap a b * Equiv.swap c d) (hy : y.IsDoubleTransposition)
    (hinter : (x.supportFinset ∩ y.supportFinset).card = 2) :
    (∃ u v p q r s : α, u ≠ v ∧ p ≠ q ∧ r ≠ s ∧
      Equiv.swap u v * Equiv.swap p q ∈ Subgroup.closure ({x, y} : Set (Perm α)) ∧
      Equiv.swap u v * Equiv.swap r s ∈ Subgroup.closure ({x, y} : Set (Perm α)) ∧
      (Equiv.swap u v * Equiv.swap p q).IsDoubleTransposition ∧
      (Equiv.swap u v * Equiv.swap r s).IsDoubleTransposition ∧
      Equiv.swap u v * Equiv.swap p q ≠ Equiv.swap u v * Equiv.swap r s) ∨
    (∃ u ∈ ({a, b} : Finset α), ∃ v ∈ ({c, d} : Finset α), ∃ e f : α,
      e ∉ x.supportFinset ∧ f ∉ x.supportFinset ∧ e ≠ f ∧
      y = Equiv.swap u e * Equiv.swap v f) := by
  have hx_supp : x.supportFinset = {a, b, c, d} :=
    IsDoubleTransposition.support_eq hab hac had hbc hbd hcd hx
  have hx_dt : x.IsDoubleTransposition := ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hx⟩
  have hx_cl : x ∈ Subgroup.closure ({x, y} : Set (Perm α)) :=
    Subgroup.subset_closure (Set.mem_insert x {y})
  have hy_cl : y ∈ Subgroup.closure ({x, y} : Set (Perm α)) :=
    Subgroup.subset_closure (Set.mem_insert_of_mem x (Set.mem_singleton y))
  have hinv_x : ∀ z, x (x z) = z := hx_dt.apply_apply
  have hinv_y : ∀ z, y (y z) = z := hy.apply_apply
  obtain ⟨p, q, hpq, hinter_eq⟩ := card_eq_two.mp hinter
  rcases mem_inter.mp (hinter_eq ▸ by simp : p ∈ x.supportFinset ∩ y.supportFinset) with ⟨hpx, hpy⟩
  rcases mem_inter.mp (hinter_eq ▸ by simp : q ∈ x.supportFinset ∩ y.supportFinset) with ⟨hqx, hqy⟩
  by_cases hypq : y p = q
  · obtain ⟨e, f, _, hpe, hpf, hqe, hqf, hef, hy_eq⟩ := exists_pair_of_mem_support hy hpy
    rw [hypq] at hqe hqf hy_eq
    have hy_supp : y.supportFinset = {p, q, e, f} :=
      IsDoubleTransposition.support_eq hpq hpe hpf hqe hqf hef hy_eq
    have he_not_x : e ∉ x.supportFinset := fun hex ↦ by
      have : e ∈ ({p, q} : Finset α) := hinter_eq ▸ mem_inter.mpr ⟨hex, by rw [hy_supp]; simp⟩
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl
      · exact hpe rfl
      · exact hqe rfl
    have hf_not_x : f ∉ x.supportFinset := fun hfx ↦ by
      have : f ∈ ({p, q} : Finset α) := hinter_eq ▸ mem_inter.mpr ⟨hfx, by rw [hy_supp]; simp⟩
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl
      · exact hpf rfl
      · exact hqf rfl
    by_cases hxpq : x p = q
    · obtain ⟨r, s, _, hpr, hps, hqr, hqs, hrs, hx_eq'⟩ := exists_pair_of_mem_support hx_dt hpx
      rw [hxpq] at hqr hqs hx_eq'
      left
      refine ⟨p, q, r, s, e, f, hpq, hrs, hef, hx_eq' ▸ hx_cl, hy_eq ▸ hy_cl,
        hx_eq' ▸ hx_dt, hy_eq ▸ hy, fun heq ↦ he_not_x ?_⟩
      have he_in : e ∈ (Equiv.swap p q * Equiv.swap r s).supportFinset := by
        rw [heq, ← hy_eq, hy_supp]; simp
      rwa [← hx_eq'] at he_in
    · have hconj_eq : x * y * x⁻¹ = Equiv.swap (x p) (x q) * Equiv.swap e f := by
        rw [hy_eq]
        have h1 : x * (Equiv.swap p q * Equiv.swap e f) * x⁻¹ =
            (x * Equiv.swap p q * x⁻¹) * (x * Equiv.swap e f * x⁻¹) := by group
        rw [h1, conj_swap_eq, conj_swap_eq, notMem_supportFinset_iff.mp he_not_x,
          notMem_supportFinset_iff.mp hf_not_x]
      have hcomm1 : Equiv.swap p q * Equiv.swap e f = Equiv.swap e f * Equiv.swap p q :=
        (disjoint_swap_of_ne hpe hpf hqe hqf).commute.eq
      have hxp_s : x p ∈ x.supportFinset := by
        rw [mem_supportFinset_iff, hinv_x p]; exact (mem_supportFinset_iff.mp hpx).symm
      have hxq_s : x q ∈ x.supportFinset := by
        rw [mem_supportFinset_iff, hinv_x q]; exact (mem_supportFinset_iff.mp hqx).symm
      have hcomm2 : Equiv.swap (x p) (x q) * Equiv.swap e f =
          Equiv.swap e f * Equiv.swap (x p) (x q) :=
        (disjoint_swap_of_ne (a := x p) (b := x q) (c := e) (d := f)
          (fun h ↦ he_not_x (h ▸ hxp_s)) (fun h ↦ hf_not_x (h ▸ hxp_s))
          (fun h ↦ he_not_x (h ▸ hxq_s)) (fun h ↦ hf_not_x (h ▸ hxq_s))).commute.eq
      have hconj_cl : x * y * x⁻¹ ∈ Subgroup.closure ({x, y} : Set (Perm α)) :=
        Subgroup.mul_mem _ (Subgroup.mul_mem _ hx_cl hy_cl) (Subgroup.inv_mem _ hx_cl)
      left
      refine ⟨e, f, p, q, x p, x q, hef, hpq, x.injective.ne hpq,
        hcomm1 ▸ hy_eq ▸ hy_cl, hcomm2 ▸ hconj_eq ▸ hconj_cl,
        hcomm1 ▸ hy_eq ▸ hy, hcomm2 ▸ hconj_eq ▸ (hy.conj x), fun heq ↦ ?_⟩
      rw [← hcomm1, ← hy_eq, ← hcomm2, ← hconj_eq] at heq
      have hp_eq : y p = (x * y * x⁻¹) p := congrFun (congrArg DFunLike.coe heq) p
      rw [hypq, hconj_eq, doubleSwap_apply_other (mem_supportFinset_iff.mp hpx).symm
        (fun h ↦ hxpq (by rw [h, hinv_x q])) hpe hpf] at hp_eq
      exact hpq hp_eq.symm
  · set e := y p; set f := y q
    have hpe : p ≠ e := (mem_supportFinset_iff.mp hpy).symm
    have hqf : q ≠ f := (mem_supportFinset_iff.mp hqy).symm
    have hqe : q ≠ e := fun h ↦ hypq h.symm
    have hpf : p ≠ f := fun h ↦ hypq (by have := congrArg y h; rwa [hinv_y q] at this)
    have hef : e ≠ f := y.injective.ne hpq
    have hey : e ∈ y.supportFinset := by rw [mem_supportFinset_iff, hinv_y p]; exact hpe
    have hfy : f ∈ y.supportFinset := by rw [mem_supportFinset_iff, hinv_y q]; exact hqf
    have hy_supp : y.supportFinset = {p, e, q, f} := by
      symm
      refine eq_of_subset_of_card_le ?_ ?_
      · intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> assumption
      · rw [hy.card_support_eq_four]
        have h4 : ({p, e, q, f} : Finset α).card = 4 := by
          simp [hpe, hpq, hpf, hqe.symm, hef, hqf]
        omega
    have hy_eq : y = Equiv.swap p e * Equiv.swap q f := by
      ext z
      by_cases hzp : z = p
      · subst hzp; rw [doubleSwap_apply_a hpq hpf]
      · by_cases hze : z = e
        · subst hze; rw [doubleSwap_apply_b hqe.symm hef, hinv_y p]
        · by_cases hzq : z = q
          · subst hzq; rw [doubleSwap_apply_c hpf hef]
          · by_cases hzf : z = f
            · subst hzf; rw [doubleSwap_apply_d hpq hqe.symm, hinv_y q]
            · have hz_not : z ∉ y.supportFinset := by rw [hy_supp]; simp [hzp, hze, hzq, hzf]
              rw [notMem_supportFinset_iff.mp hz_not, doubleSwap_apply_other hzp hze hzq hzf]
    have he_not_x : e ∉ x.supportFinset := fun hex ↦ by
      have : e ∈ ({p, q} : Finset α) := hinter_eq ▸ mem_inter.mpr ⟨hex, hey⟩
      simp only [mem_insert, mem_singleton] at this
      rcases this with h | h
      · exact hpe h.symm
      · exact hqe h.symm
    have hf_not_x : f ∉ x.supportFinset := fun hfx ↦ by
      have : f ∈ ({p, q} : Finset α) := hinter_eq ▸ mem_inter.mpr ⟨hfx, hfy⟩
      simp only [mem_insert, mem_singleton] at this
      rcases this with h | h
      · exact hpf h.symm
      · exact hqf h.symm
    by_cases hxpq : x p = q
    · obtain ⟨r, s, _, hpr, hps, hqr, hqs, hrs, hx_eq'⟩ := exists_pair_of_mem_support hx_dt hpx
      rw [hxpq] at hqr hqs hx_eq'
      have hx_supp' : x.supportFinset = {p, q, r, s} :=
        IsDoubleTransposition.support_eq hpq hpr hps hqr hqs hrs hx_eq'
      have hr_not_y : r ∉ y.supportFinset := fun hry ↦ by
        have : r ∈ ({p, q} : Finset α) :=
          hinter_eq ▸ mem_inter.mpr ⟨by rw [hx_supp']; simp, hry⟩
        simp only [mem_insert, mem_singleton] at this
        rcases this with h | h
        · exact hpr h.symm
        · exact hqr h.symm
      have hs_not_y : s ∉ y.supportFinset := fun hsy ↦ by
        have : s ∈ ({p, q} : Finset α) :=
          hinter_eq ▸ mem_inter.mpr ⟨by rw [hx_supp']; simp, hsy⟩
        simp only [mem_insert, mem_singleton] at this
        rcases this with h | h
        · exact hps h.symm
        · exact hqs h.symm
      have hconj_eq : y * x * y⁻¹ = Equiv.swap e f * Equiv.swap r s := by
        rw [hx_eq']
        have h1 : y * (Equiv.swap p q * Equiv.swap r s) * y⁻¹ =
            (y * Equiv.swap p q * y⁻¹) * (y * Equiv.swap r s * y⁻¹) := by group
        rw [h1, conj_swap_eq, conj_swap_eq, notMem_supportFinset_iff.mp hr_not_y,
          notMem_supportFinset_iff.mp hs_not_y]
      have hcomm1 : Equiv.swap p q * Equiv.swap r s = Equiv.swap r s * Equiv.swap p q :=
        (disjoint_swap_of_ne hpr hps hqr hqs).commute.eq
      have hcomm2 : Equiv.swap e f * Equiv.swap r s = Equiv.swap r s * Equiv.swap e f :=
        (disjoint_swap_of_ne (a := e) (b := f) (c := r) (d := s)
          (fun h ↦ he_not_x (h ▸ by rw [hx_supp']; simp))
          (fun h ↦ he_not_x (h ▸ by rw [hx_supp']; simp))
          (fun h ↦ hf_not_x (h ▸ by rw [hx_supp']; simp))
          (fun h ↦ hf_not_x (h ▸ by rw [hx_supp']; simp))).commute.eq
      have hconj_cl : y * x * y⁻¹ ∈ Subgroup.closure ({x, y} : Set (Perm α)) :=
        Subgroup.mul_mem _ (Subgroup.mul_mem _ hy_cl hx_cl) (Subgroup.inv_mem _ hy_cl)
      left
      refine ⟨r, s, p, q, e, f, hrs, hpq, hef,
        hcomm1 ▸ hx_eq' ▸ hx_cl, hcomm2 ▸ hconj_eq ▸ hconj_cl,
        hcomm1 ▸ hx_eq' ▸ hx_dt, hcomm2 ▸ hconj_eq ▸ (hx_dt.conj y), fun heq ↦ ?_⟩
      rw [← hcomm1, ← hx_eq', ← hcomm2, ← hconj_eq] at heq
      have hp_eq : x p = (y * x * y⁻¹) p := congrFun (congrArg DFunLike.coe heq) p
      rw [hxpq, hconj_eq, doubleSwap_apply_other hpe hpf hpr hps] at hp_eq
      exact hpq hp_eq.symm
    · right
      rw [hx_supp, mem_insert, mem_insert, mem_insert, mem_singleton] at hpx hqx
      have hxa : x a = b := by rw [hx, doubleSwap_apply_a hac had]
      have hxb : x b = a := by rw [hx, doubleSwap_apply_b hbc hbd]
      have hxc : x c = d := by rw [hx, doubleSwap_apply_c had hbd]
      have hxd : x d = c := by rw [hx, doubleSwap_apply_d hac hbc]
      have hcomm_y : Equiv.swap p e * Equiv.swap q f = Equiv.swap q f * Equiv.swap p e :=
        (disjoint_swap_of_ne hpq hpf hqe.symm hef).commute.eq
      rcases hpx with rfl | rfl | rfl | rfl <;> rcases hqx with rfl | rfl | rfl | rfl
      · exact False.elim (hpq rfl)
      · exact False.elim (hxpq hxa)
      · exact ⟨p, by simp, q, by simp, e, f, he_not_x, hf_not_x, hef, hy_eq⟩
      · exact ⟨p, by simp, q, by simp, e, f, he_not_x, hf_not_x, hef, hy_eq⟩
      · exact False.elim (hxpq hxb)
      · exact False.elim (hpq rfl)
      · exact ⟨p, by simp, q, by simp, e, f, he_not_x, hf_not_x, hef, hy_eq⟩
      · exact ⟨p, by simp, q, by simp, e, f, he_not_x, hf_not_x, hef, hy_eq⟩
      · exact ⟨q, by simp, p, by simp, f, e, hf_not_x, he_not_x, hef.symm, hy_eq.trans hcomm_y⟩
      · exact ⟨q, by simp, p, by simp, f, e, hf_not_x, he_not_x, hef.symm, hy_eq.trans hcomm_y⟩
      · exact False.elim (hpq rfl)
      · exact False.elim (hxpq hxc)
      · exact ⟨q, by simp, p, by simp, f, e, hf_not_x, he_not_x, hef.symm, hy_eq.trans hcomm_y⟩
      · exact ⟨q, by simp, p, by simp, f, e, hf_not_x, he_not_x, hef.symm, hy_eq.trans hcomm_y⟩
      · exact False.elim (hxpq hxd)
      · exact False.elim (hpq rfl)

end Overlaps

end Equiv.Perm
