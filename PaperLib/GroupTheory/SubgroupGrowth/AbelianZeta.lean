module

public import PaperLib.GroupTheory.SubgroupGrowth.Basic
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

import Mathlib.Data.ZMod.QuotientGroup

/-!
# Sublattice Counting in Free Abelian Groups and Bushnell–Reiner–Solomon Identities

Subgroup growth of free abelian groups `Fin d → Multiplicative ℤ` (isomorphic to $\mathbb{Z}^d$),
split short-exact coset-lift bijections over `Multiplicative ℤ`, the identity-twist endomorphism on
`ArithmeticFunction ℕ`, Bushnell–Reiner–Solomon Dirichlet convolution factorizations,
multiplicativity and prime-power formulas, polynomial growth bounds, and surjective abelianization
lower bounds.

## Main declarations

- `ArithmeticFunction.idTwistHom`, `ArithmeticFunction.idTwistHom_def`,
  `ArithmeticFunction.idTwistHom_apply`,
  `ArithmeticFunction.idTwistHom_zeta`, `ArithmeticFunction.idTwistHom_pow`,
  `ArithmeticFunction.IsMultiplicative.idTwistHom`.
- `Group.subgroupGrowth_of_subsingleton`, `Group.subgroupGrowth_freeAbelian_zero_of_two_le`,
  `Group.splitIntExtSubgroupsEquiv`, `Group.splitIntExtSubgroupsEquiv_comap`,
  `Group.splitIntExtSubgroupsEquiv_divisor_coe`,
  `Group.HasFiniteSubgroupGrowth.of_splitIntExt`,
  `Group.subgroupGrowth_eq_sum_divisors_of_splitIntExt`,
  `Group.subgroupGrowth_freeAbelian_succ`.
- `Group.subgroupGrowthArith`, `Group.subgroupGrowthArith_def`,
  `Group.subgroupGrowthArith_apply`, `Group.subgroupGrowthArith_congr`,
  `Group.subgroupGrowthArith_freeAbelian_zero`,
  `Group.subgroupGrowthArith_freeAbelian_succ_eq_idTwistHom_mul_zeta`,
  `Group.subgroupGrowthArith_freeAbelian_eq_prod_pow`,
  `Group.subgroupGrowthArith_freeAbelian_succ`,
  `Group.isMultiplicative_subgroupGrowthArith_freeAbelian`,
  `Group.subgroupGrowth_freeAbelian_mul_of_coprime`,
  `Group.subgroupGrowth_freeAbelian_eq_prod_primeFactors`,
  `Group.subgroupGrowth_freeAbelian_one`, `Group.subgroupGrowth_freeAbelian_two`,
  `Group.subgroupGrowth_freeAbelian_prime`, `Group.subgroupGrowth_freeAbelian_prime_pow_succ`.
- `Group.pow_pred_le_subgroupGrowth_freeAbelian`, `Group.subgroupGrowth_freeAbelian_le_pow`,
  `Group.cumulSubgroupGrowth_freeAbelian_le_pow`,
  `Group.subgroupGrowth_freeAbelian_le_normalSubgroupGrowth_of_surjective`,
  `Group.pow_pred_le_normalSubgroupGrowth_of_surjective_freeAbelian`,
  `Group.pow_pred_le_subgroupGrowth_of_surjective_freeAbelian`.

## References

* Abdelmalek Abdesselam, Bernhard Heim, Markus Neuhauser, *On a mod $3$ property of $\ell
  $-tuples of pairwise commuting permutations*, arXiv:2403.01441 (2024) (source licensed under
  CC BY 4.0).
-/
public section

/-! ### Identity-Twist Endomorphism on Arithmetic Functions -/

namespace ArithmeticFunction

private lemma pmul_id_mul (α β : ArithmeticFunction ℕ) :
    ArithmeticFunction.id.pmul (α * β) =
      (ArithmeticFunction.id.pmul α) * (ArithmeticFunction.id.pmul β) := by
  ext n
  simp only [pmul_apply, id_apply, ArithmeticFunction.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_eq : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
  rw [← hp_eq]
  ring

/-- The identity-twist semiring endomorphism sending `α` to `n ↦ n * α n` on the
Dirichlet convolution semiring `ArithmeticFunction ℕ`. -/
def idTwistHom : ArithmeticFunction ℕ →+* ArithmeticFunction ℕ where
  toFun α := ArithmeticFunction.id.pmul α
  map_one' := by ext n; by_cases hn : n = 1 <;> simp [hn]
  map_mul' := pmul_id_mul
  map_zero' := by ext n; simp
  map_add' α β := by ext n; simp [mul_add]

/-- Definitional characterization of `ArithmeticFunction.idTwistHom` as pointwise multiplication by
`ArithmeticFunction.id`. -/
theorem idTwistHom_def (α : ArithmeticFunction ℕ) :
    idTwistHom α = ArithmeticFunction.id.pmul α := by
  rw [idTwistHom]; rfl

/-- Pointwise evaluation of `ArithmeticFunction.idTwistHom`: `idTwistHom α n = n * α n`. -/
@[simp, grind =] theorem idTwistHom_apply (α : ArithmeticFunction ℕ) (n : ℕ) :
    idTwistHom α n = n * α n := by
  rw [idTwistHom_def, pmul_apply, id_apply]

/-- Applying `ArithmeticFunction.idTwistHom` to `ArithmeticFunction.zeta` yields `id`. -/
@[simp, grind =] theorem idTwistHom_zeta :
    idTwistHom ArithmeticFunction.zeta = ArithmeticFunction.id := by
  ext n; cases n <;> simp

/-- Applying `ArithmeticFunction.idTwistHom` shifts `ArithmeticFunction.pow j` to
`ArithmeticFunction.pow (j + 1)`. -/
@[simp, grind =] theorem idTwistHom_pow (j : ℕ) :
    idTwistHom (ArithmeticFunction.pow j) = ArithmeticFunction.pow (j + 1) := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp [pow_succ']

/-- `ArithmeticFunction.idTwistHom` preserves multiplicativity of arithmetic functions. -/
theorem IsMultiplicative.idTwistHom {α : ArithmeticFunction ℕ} (hα : α.IsMultiplicative) :
    (ArithmeticFunction.idTwistHom α).IsMultiplicative := by
  rw [idTwistHom_def]
  exact isMultiplicative_id.pmul hα

end ArithmeticFunction

namespace Group

/-! ### Subsingleton Base Case and Split Short-Exact Coset-Lift Bijection -/

section SubsingletonBase

/-- In a subsingleton group `G`, `subgroupGrowth G n = 0` for every `2 ≤ n` (while
`subgroupGrowth G 1 = 1` by `Group.subgroupGrowth_one`). -/
theorem subgroupGrowth_of_subsingleton (G : Type*) [Group G] [Subsingleton G] {n : ℕ}
    (hn : 2 ≤ n) : subgroupGrowth G n = 0 := by
  have hn0 : n ≠ 0 := by omega
  have hempty : subgroupsOfIndex G n = ∅ := by
    ext H
    simp only [mem_subgroupsOfIndex_iff, Set.mem_empty_iff_false, iff_false]
    rw [Subsingleton.elim H ⊤, Subgroup.index_top]
    omega
  rw [subgroupGrowth_of_ne_zero hn0, hempty, Nat.card_coe_set_eq, Set.ncard_empty]

/-- Rank-`0` free abelian group base case: `subgroupGrowth (Fin 0 → Multiplicative ℤ) n = 0` for
every `2 ≤ n`. -/
theorem subgroupGrowth_freeAbelian_zero_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    subgroupGrowth (Fin 0 → Multiplicative ℤ) n = 0 :=
  subgroupGrowth_of_subsingleton (Fin 0 → Multiplicative ℤ) hn

end SubsingletonBase

section SplitShortExact

variable {A B : Type*} [CommGroup A] [CommGroup B]

private lemma π_section_apply {π : B →* Multiplicative ℤ} {s : Multiplicative ℤ →* B}
    (hsplit : π.comp s = MonoidHom.id (Multiplicative ℤ)) (z : Multiplicative ℤ) :
    π (s z) = z :=
  DFunLike.congr_fun hsplit z

private lemma surjective_of_split {π : B →* Multiplicative ℤ} {s : Multiplicative ℤ →* B}
    (hsplit : π.comp s = MonoidHom.id (Multiplicative ℤ)) :
    Function.Surjective π :=
  fun z ↦ ⟨s z, π_section_apply hsplit z⟩

private lemma index_comap_mul_index_map {ι : A →* B} {π : B →* Multiplicative ℤ}
    {s : Multiplicative ℤ →* B} (hexact : Function.MulExact ι π)
    (hsplit : π.comp s = MonoidHom.id (Multiplicative ℤ)) (H : Subgroup B) :
    (H.comap ι).index * (H.map π).index = H.index := by
  have hker : π.ker = ι.range := hexact.monoidHom_ker_eq
  have hsurj : Function.Surjective π := surjective_of_split hsplit
  rw [H.index_comap ι, ← hker, H.index_map π, π.range_eq_top_of_surjective hsurj,
    Subgroup.index_top, mul_one, ← Subgroup.relIndex_sup_right π.ker H, sup_comm π.ker H,
    Subgroup.relIndex_mul_index le_sup_left]

private lemma mem_range_of_mul_section_inv {ι : A →* B} {π : B →* Multiplicative ℤ}
    {s : Multiplicative ℤ →* B} (hexact : Function.MulExact ι π)
    (hsplit : π.comp s = MonoidHom.id (Multiplicative ℤ)) (b : B) :
    b * (s (π b))⁻¹ ∈ Set.range ι := by
  rw [← hexact]
  simp [π_section_apply hsplit]

private noncomputable def splitProj {ι : A →* B} {π : B →* Multiplicative ℤ}
    {s : Multiplicative ℤ →* B} (hι : Function.Injective ι)
    (hexact : Function.MulExact ι π) (hsplit : π.comp s = MonoidHom.id (Multiplicative ℤ)) :
    B →* A :=
  let f : B → A := fun b ↦ (mem_range_of_mul_section_inv hexact hsplit b).choose
  have hf : ∀ b : B, ι (f b) = b * (s (π b))⁻¹ :=
    fun b ↦ (mem_range_of_mul_section_inv hexact hsplit b).choose_spec
  { toFun := f
    map_one' := hι (by simp [hf 1])
    map_mul' := fun b₁ b₂ ↦ hι (by
      rw [map_mul, hf (b₁ * b₂), hf b₁, hf b₂, map_mul, map_mul, mul_inv]
      simp [mul_assoc, mul_left_comm]) }

private lemma ι_splitProj_eq {ι : A →* B} {π : B →* Multiplicative ℤ}
    {s : Multiplicative ℤ →* B} (hι : Function.Injective ι)
    (hexact : Function.MulExact ι π) (hsplit : π.comp s = MonoidHom.id (Multiplicative ℤ))
    (b : B) : ι (splitProj hι hexact hsplit b) = b * (s (π b))⁻¹ :=
  (mem_range_of_mul_section_inv hexact hsplit b).choose_spec

private lemma ι_splitProj_mul_section {ι : A →* B} {π : B →* Multiplicative ℤ}
    {s : Multiplicative ℤ →* B} (hι : Function.Injective ι)
    (hexact : Function.MulExact ι π) (hsplit : π.comp s = MonoidHom.id (Multiplicative ℤ))
    (b : B) : ι (splitProj hι hexact hsplit b) * s (π b) = b := by
  rw [ι_splitProj_eq hι hexact hsplit b, inv_mul_cancel_right]

private lemma splitProj_ι {ι : A →* B} {π : B →* Multiplicative ℤ}
    {s : Multiplicative ℤ →* B} (hι : Function.Injective ι)
    (hexact : Function.MulExact ι π) (hsplit : π.comp s = MonoidHom.id (Multiplicative ℤ))
    (a : A) : splitProj hι hexact hsplit (ι a) = a :=
  hι (by simp [ι_splitProj_eq hι hexact hsplit (ι a), hexact.apply_apply_eq_one a])

private lemma splitProj_section {ι : A →* B} {π : B →* Multiplicative ℤ}
    {s : Multiplicative ℤ →* B} (hι : Function.Injective ι)
    (hexact : Function.MulExact ι π) (hsplit : π.comp s = MonoidHom.id (Multiplicative ℤ))
    (z : Multiplicative ℤ) : splitProj hι hexact hsplit (s z) = 1 :=
  hι (by simp [ι_splitProj_eq hι hexact hsplit (s z), π_section_apply hsplit])

private noncomputable def splitIntSubgroup {ι : A →* B} {π : B →* Multiplicative ℤ}
    {s : Multiplicative ℤ →* B} (hι : Function.Injective ι)
    (hexact : Function.MulExact ι π) (hsplit : π.comp s = MonoidHom.id (Multiplicative ℤ))
    (k : ℕ) (M : Subgroup A) (c : A ⧸ M) : Subgroup B where
  carrier := {b | ∃ q : ℤ, π b = Multiplicative.ofAdd (q * (k : ℤ)) ∧
    (splitProj hι hexact hsplit b : A ⧸ M) = c ^ q}
  one_mem' := ⟨0, by simp, by simp⟩
  mul_mem' := by
    intro b₁ b₂ ⟨q₁, hπ₁, hp₁⟩ ⟨q₂, hπ₂, hp₂⟩
    refine ⟨q₁ + q₂, ?_, ?_⟩
    · rw [map_mul, hπ₁, hπ₂, ← ofAdd_add, add_mul]
    · rw [map_mul, QuotientGroup.mk_mul, hp₁, hp₂, zpow_add]
  inv_mem' := by
    intro b ⟨q, hπ, hp⟩
    refine ⟨-q, ?_, ?_⟩
    · rw [map_inv, hπ, ← ofAdd_neg, neg_mul]
    · rw [map_inv, QuotientGroup.mk_inv, hp, zpow_neg]

private lemma mem_splitIntSubgroup_iff {ι : A →* B} {π : B →* Multiplicative ℤ}
    {s : Multiplicative ℤ →* B} (hι : Function.Injective ι)
    (hexact : Function.MulExact ι π) (hsplit : π.comp s = MonoidHom.id (Multiplicative ℤ))
    (k : ℕ) (M : Subgroup A) (c : A ⧸ M) (b : B) :
    b ∈ splitIntSubgroup hι hexact hsplit k M c ↔
      ∃ q : ℤ, π b = Multiplicative.ofAdd (q * (k : ℤ)) ∧
        (splitProj hι hexact hsplit b : A ⧸ M) = c ^ q := Iff.rfl

private lemma comap_splitIntSubgroup {ι : A →* B} {π : B →* Multiplicative ℤ}
    {s : Multiplicative ℤ →* B} (hι : Function.Injective ι)
    (hexact : Function.MulExact ι π) (hsplit : π.comp s = MonoidHom.id (Multiplicative ℤ))
    {k : ℕ} (hk : k ≠ 0) (M : Subgroup A) (c : A ⧸ M) :
    (splitIntSubgroup hι hexact hsplit k M c).comap ι = M := by
  ext a
  rw [Subgroup.mem_comap, mem_splitIntSubgroup_iff, hexact.apply_apply_eq_one a,
    splitProj_ι hι hexact hsplit a]
  constructor
  · rintro ⟨q, hq, ha⟩
    have hq0 : q * (k : ℤ) = 0 := by
      have := congrArg Multiplicative.toAdd hq
      simpa using this.symm
    rcases mul_eq_zero.mp hq0 with rfl | hk0
    · simpa [QuotientGroup.eq_one_iff] using ha
    · exact absurd (Int.natCast_eq_zero.mp hk0) hk
  · intro ha
    exact ⟨0, by simp, by simpa [QuotientGroup.eq_one_iff] using ha⟩

private lemma map_splitIntSubgroup {ι : A →* B} {π : B →* Multiplicative ℤ}
    {s : Multiplicative ℤ →* B} (hι : Function.Injective ι)
    (hexact : Function.MulExact ι π) (hsplit : π.comp s = MonoidHom.id (Multiplicative ℤ))
    (k : ℕ) (M : Subgroup A) (c : A ⧸ M) :
    (splitIntSubgroup hι hexact hsplit k M c).map π =
      Subgroup.toAddSubgroup'.symm (AddSubgroup.zmultiples (k : ℤ)) := by
  ext z
  rw [Subgroup.mem_map]
  simp_rw [mem_splitIntSubgroup_iff]
  change _ ↔ z.toAdd ∈ AddSubgroup.zmultiples (k : ℤ)
  rw [AddSubgroup.mem_zmultiples_iff]
  simp only [zsmul_eq_mul]
  constructor
  · rintro ⟨b, ⟨q, hπ, _⟩, rfl⟩
    exact ⟨q, (congrArg Multiplicative.toAdd hπ).symm⟩
  · rintro ⟨q, hq⟩
    obtain ⟨a₀, ha₀⟩ := QuotientGroup.mk_surjective c
    let b : B := ι (a₀ ^ q) * s (Multiplicative.ofAdd (q * (k : ℤ)))
    have hπb : π b = Multiplicative.ofAdd (q * (k : ℤ)) := by
      simp [b, hexact.apply_apply_eq_one, π_section_apply hsplit]
    have hpb : (splitProj hι hexact hsplit b : A ⧸ M) = c ^ q := by
      simp [b, splitProj_ι hι hexact hsplit, splitProj_section hι hexact hsplit, ← ha₀]
    exact ⟨b, ⟨q, hπb, hpb⟩, hπb.trans (Multiplicative.toAdd.injective hq)⟩

private lemma index_splitIntSubgroup {ι : A →* B} {π : B →* Multiplicative ℤ}
    {s : Multiplicative ℤ →* B} (hι : Function.Injective ι)
    (hexact : Function.MulExact ι π) (hsplit : π.comp s = MonoidHom.id (Multiplicative ℤ))
    {k : ℕ} (hk : k ≠ 0) (M : Subgroup A) (c : A ⧸ M) :
    (splitIntSubgroup hι hexact hsplit k M c).index = M.index * k := by
  rw [← index_comap_mul_index_map hexact hsplit, comap_splitIntSubgroup hι hexact hsplit hk,
    map_splitIntSubgroup hι hexact hsplit]
  have hidx : (Subgroup.toAddSubgroup'.symm (AddSubgroup.zmultiples (k : ℤ))).index =
      (AddSubgroup.zmultiples (k : ℤ)).index := rfl
  rw [hidx, Int.index_zmultiples, Int.natAbs_natCast]

private lemma exists_lift_of_index_eq {ι : A →* B} {π : B →* Multiplicative ℤ}
    {s : Multiplicative ℤ →* B} (hexact : Function.MulExact ι π)
    (hsplit : π.comp s = MonoidHom.id (Multiplicative ℤ)) {n : ℕ} (hn : n ≠ 0)
    (H : Subgroup B) (hH : H.index = n) :
    ∃ h₀ ∈ H, π h₀ = Multiplicative.ofAdd (((n / (H.comap ι).index : ℕ) : ℤ)) := by
  have hprod : (H.comap ι).index * (H.map π).index = n :=
    (index_comap_mul_index_map hexact hsplit H).trans hH
  have hm0 : (H.comap ι).index ≠ 0 := left_ne_zero_of_mul (hprod.symm ▸ hn)
  have hk : (H.map π).index = n / (H.comap ι).index :=
    Nat.eq_div_of_mul_eq_right hm0 hprod
  have hmap : H.map π =
      Subgroup.toAddSubgroup'.symm (AddSubgroup.zmultiples (((H.map π).index : ℕ) : ℤ)) :=
    Subgroup.toAddSubgroup'.injective ((eq_zmultiples_of_index_eq rfl).trans
      (Subgroup.toAddSubgroup'.apply_symm_apply _).symm)
  have hmem : Multiplicative.ofAdd (((n / (H.comap ι).index : ℕ) : ℤ)) ∈ H.map π := by
    rw [hmap, hk]
    change (((n / (H.comap ι).index : ℕ) : ℤ)) ∈
      AddSubgroup.zmultiples (((n / (H.comap ι).index : ℕ) : ℤ))
    exact AddSubgroup.mem_zmultiples _
  exact Subgroup.mem_map.mp hmem

private lemma eq_splitIntSubgroup_of_lift {ι : A →* B} {π : B →* Multiplicative ℤ}
    {s : Multiplicative ℤ →* B} (hι : Function.Injective ι)
    (hexact : Function.MulExact ι π) (hsplit : π.comp s = MonoidHom.id (Multiplicative ℤ))
    {n : ℕ} (hn : n ≠ 0) (H : Subgroup B) (hH : H.index = n) {h₀ : B} (hh₀ : h₀ ∈ H)
    (hπ₀ : π h₀ = Multiplicative.ofAdd (((n / (H.comap ι).index : ℕ) : ℤ))) :
    H = splitIntSubgroup hι hexact hsplit (n / (H.comap ι).index) (H.comap ι)
      (splitProj hι hexact hsplit h₀ : A ⧸ H.comap ι) := by
  have hprod : (H.comap ι).index * (H.map π).index = n :=
    (index_comap_mul_index_map hexact hsplit H).trans hH
  have hm0 : (H.comap ι).index ≠ 0 := left_ne_zero_of_mul (hprod.symm ▸ hn)
  have hk : (H.map π).index = n / (H.comap ι).index :=
    Nat.eq_div_of_mul_eq_right hm0 hprod
  have hmap : H.map π =
      Subgroup.toAddSubgroup'.symm (AddSubgroup.zmultiples (((H.map π).index : ℕ) : ℤ)) :=
    Subgroup.toAddSubgroup'.injective ((eq_zmultiples_of_index_eq rfl).trans
      (Subgroup.toAddSubgroup'.apply_symm_apply _).symm)
  ext b
  rw [mem_splitIntSubgroup_iff]
  constructor
  · intro hb
    have hπb : π b ∈ H.map π := Subgroup.mem_map_of_mem π hb
    rw [hmap, hk] at hπb
    change (π b).toAdd ∈ AddSubgroup.zmultiples (((n / (H.comap ι).index : ℕ) : ℤ)) at hπb
    obtain ⟨q, hq⟩ := AddSubgroup.mem_zmultiples_iff.mp hπb
    rw [zsmul_eq_mul] at hq
    have hπb_eq : π b = Multiplicative.ofAdd (q * ((n / (H.comap ι).index : ℕ) : ℤ)) :=
      Multiplicative.toAdd.injective hq.symm
    refine ⟨q, hπb_eq, ?_⟩
    have hker : b * (h₀ ^ q)⁻¹ ∈ Set.range ι := by
      rw [← hexact, map_mul, map_inv, map_zpow, hπb_eq, hπ₀, ← ofAdd_zsmul, zsmul_eq_mul,
        Int.cast_id, mul_inv_cancel]
    obtain ⟨a, ha⟩ := hker
    have haH : a ∈ H.comap ι := by
      rw [Subgroup.mem_comap, ha]
      exact H.mul_mem hb (H.inv_mem (H.zpow_mem hh₀ q))
    have hproj : splitProj hι hexact hsplit b = a * (splitProj hι hexact hsplit h₀) ^ q := by
      have h1 := congrArg (splitProj hι hexact hsplit) ha
      rw [splitProj_ι hι hexact hsplit, map_mul, map_inv, map_zpow] at h1
      exact eq_mul_of_mul_inv_eq h1.symm
    rw [hproj, QuotientGroup.mk_mul, QuotientGroup.mk_zpow,
      (QuotientGroup.eq_one_iff a).mpr haH, one_mul]
  · rintro ⟨q, hπb, hpb⟩
    have hquot : ((splitProj hι hexact hsplit b * (splitProj hι hexact hsplit h₀ ^ q)⁻¹ : A) :
        A ⧸ H.comap ι) = 1 := by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_zpow, hpb, mul_inv_cancel]
    have haH : splitProj hι hexact hsplit b * (splitProj hι hexact hsplit h₀ ^ q)⁻¹ ∈ H.comap ι :=
      (QuotientGroup.eq_one_iff _).mp hquot
    rw [Subgroup.mem_comap] at haH
    have heq : b = ι (splitProj hι hexact hsplit b * (splitProj hι hexact hsplit h₀ ^ q)⁻¹) *
        h₀ ^ q := by
      rw [map_mul, map_inv, map_zpow, mul_assoc]
      have hhq : (ι (splitProj hι hexact hsplit h₀) ^ q)⁻¹ * h₀ ^ q = s (π h₀) ^ q := by
        have h0 := ι_splitProj_mul_section hι hexact hsplit h₀
        calc (ι (splitProj hι hexact hsplit h₀) ^ q)⁻¹ * h₀ ^ q
          _ = (ι (splitProj hι hexact hsplit h₀) ^ q)⁻¹ *
                (ι (splitProj hι hexact hsplit h₀) * s (π h₀)) ^ q := by rw [h0]
          _ = (ι (splitProj hι hexact hsplit h₀) ^ q)⁻¹ *
                (ι (splitProj hι hexact hsplit h₀) ^ q * s (π h₀) ^ q) := by rw [mul_zpow]
          _ = s (π h₀) ^ q := inv_mul_cancel_left _ _
      rw [hhq, ← map_zpow s, hπ₀, ← ofAdd_zsmul, zsmul_eq_mul, Int.cast_id, ← hπb,
        ι_splitProj_mul_section hι hexact hsplit b]
    rw [heq]
    exact H.mul_mem haH (H.zpow_mem hh₀ q)

private lemma coset_eq_of_mem_splitIntSubgroup {ι : A →* B} {π : B →* Multiplicative ℤ}
    {s : Multiplicative ℤ →* B} (hι : Function.Injective ι)
    (hexact : Function.MulExact ι π) (hsplit : π.comp s = MonoidHom.id (Multiplicative ℤ))
    {k : ℕ} (hk : k ≠ 0) (M : Subgroup A) (c : A ⧸ M) {h₀ : B}
    (hh₀ : h₀ ∈ splitIntSubgroup hι hexact hsplit k M c)
    (hπ₀ : π h₀ = Multiplicative.ofAdd (k : ℤ)) :
    (splitProj hι hexact hsplit h₀ : A ⧸ M) = c := by
  obtain ⟨q, hq, hc⟩ := hh₀
  have hq1 : q = 1 := by
    have h1 : q * (k : ℤ) = 1 * (k : ℤ) := by
      rw [one_mul]
      exact Multiplicative.ofAdd.injective (hq.symm.trans hπ₀)
    exact mul_right_cancel₀ (Int.natCast_ne_zero.mpr hk) h1
  subst hq1
  simpa using hc

private lemma div_ne_zero_of_mem_divisors {m n : ℕ} (hm : m ∈ n.divisors) : n / m ≠ 0 := by
  obtain ⟨hdvd, hn⟩ := Nat.mem_divisors.mp hm
  exact Nat.div_ne_zero_iff.mpr ⟨fun hm0 ↦ hn (zero_dvd_iff.mp (hm0 ▸ hdvd)),
    Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd⟩

private lemma triple_sigma_ext {n : ℕ} {m₁ m₂ : ↥n.divisors}
    {M₁ : ↥(subgroupsOfIndex A m₁.val)} {M₂ : ↥(subgroupsOfIndex A m₂.val)}
    {a₁ : A} {c₂ : A ⧸ M₂.val}
    (hM : M₁.val = M₂.val) (hm : m₁.val = m₂.val) (hc : (a₁ : A ⧸ M₂.val) = c₂) :
    (⟨m₁, M₁, (a₁ : A ⧸ M₁.val)⟩ : Σ m : ↥n.divisors, Σ M : ↥(subgroupsOfIndex A m.val), A ⧸
        M.val) =
      ⟨m₂, M₂, c₂⟩ := by
  have hm' : m₁ = m₂ := Subtype.ext hm
  subst hm'
  have hM' : M₁ = M₂ := Subtype.ext hM
  subst hM'
  rw [hc]

/-- Coset-lift bijection for a split short exact sequence of commutative groups
`1 → A →[ι] B →[π] Multiplicative ℤ → 1` with section `s` (`π.comp s = MonoidHom.id _`): for
every `n ≠ 0`, `↥(subgroupsOfIndex B n)` is in bijection with triples `(m, M, c)` where
`m ∈ n.divisors`, `M ∈ subgroupsOfIndex A m`, and `c : A ⧸ M`. -/
noncomputable def splitIntExtSubgroupsEquiv (ι : A →* B) (π : B →* Multiplicative ℤ)
    (s : Multiplicative ℤ →* B) (hι : Function.Injective ι)
    (hexact : Function.MulExact ι π) (hsplit : π.comp s = MonoidHom.id (Multiplicative ℤ))
    {n : ℕ} (hn : n ≠ 0) :
    ↥(subgroupsOfIndex B n) ≃ Σ m : ↥n.divisors, Σ M : ↥(subgroupsOfIndex A m.val), A ⧸ M.val where
  toFun H :=
    have hprod : (H.val.comap ι).index * (H.val.map π).index = n :=
      (index_comap_mul_index_map hexact hsplit H.val).trans (mem_subgroupsOfIndex_iff.mp H.property)
    have hmem_div : (H.val.comap ι).index ∈ n.divisors :=
      Nat.mem_divisors.mpr ⟨⟨(H.val.map π).index, hprod.symm⟩, hn⟩
    let hlift := exists_lift_of_index_eq hexact hsplit hn H.val
        (mem_subgroupsOfIndex_iff.mp H.property)
    ⟨⟨(H.val.comap ι).index, hmem_div⟩, ⟨H.val.comap ι, mem_subgroupsOfIndex_iff.mpr rfl⟩,
      (splitProj hι hexact hsplit hlift.choose : A ⧸ H.val.comap ι)⟩
  invFun x :=
    ⟨splitIntSubgroup hι hexact hsplit (n / x.1.val) x.2.1.val x.2.2, by
      rw [mem_subgroupsOfIndex_iff,
        index_splitIntSubgroup hι hexact hsplit (div_ne_zero_of_mem_divisors x.1.property),
        mem_subgroupsOfIndex_iff.mp x.2.1.property,
        Nat.mul_div_cancel' (Nat.mem_divisors.mp x.1.property).1]⟩
  left_inv H := by
    apply Subtype.ext
    dsimp only
    let hlift := exists_lift_of_index_eq hexact hsplit hn H.val
        (mem_subgroupsOfIndex_iff.mp H.property)
    exact (eq_splitIntSubgroup_of_lift hι hexact hsplit hn H.val
      (mem_subgroupsOfIndex_iff.mp H.property) hlift.choose_spec.1 hlift.choose_spec.2).symm
  right_inv := by
    rintro ⟨m, M, c⟩
    dsimp only
    have hdvd : m.val ∣ n := (Nat.mem_divisors.mp m.property).1
    have hm_idx : M.val.index = m.val := mem_subgroupsOfIndex_iff.mp M.property
    have hk0 : n / m.val ≠ 0 := div_ne_zero_of_mem_divisors m.property
    let Hsub := splitIntSubgroup hι hexact hsplit (n / m.val) M.val c
    have hHcomap : Hsub.comap ι = M.val := comap_splitIntSubgroup hι hexact hsplit hk0 M.val c
    have hHidx : Hsub.index = n := by
      rw [index_splitIntSubgroup hι hexact hsplit hk0, hm_idx, Nat.mul_div_cancel' hdvd]
    let hlift := exists_lift_of_index_eq hexact hsplit hn Hsub hHidx
    have hh₀_mem : hlift.choose ∈ Hsub := hlift.choose_spec.1
    have hπ₀ : π hlift.choose = Multiplicative.ofAdd (((n / m.val : ℕ) : ℤ)) :=
      hlift.choose_spec.2.trans (congrArg (fun t : ℕ ↦ Multiplicative.ofAdd ((n / t : ℕ) : ℤ))
        ((congrArg Subgroup.index hHcomap).trans hm_idx))
    exact triple_sigma_ext hHcomap ((congrArg Subgroup.index hHcomap).trans hm_idx)
      (coset_eq_of_mem_splitIntSubgroup hι hexact hsplit hk0 M.val c hh₀_mem hπ₀)

/-- The subgroup component of `splitIntExtSubgroupsEquiv` sends `H` to its pullback
`H.1.comap ι`. -/
@[simp, grind =] theorem splitIntExtSubgroupsEquiv_comap (ι : A →* B)
    (π : B →* Multiplicative ℤ) (s : Multiplicative ℤ →* B) (hι : Function.Injective ι)
    (hexact : Function.MulExact ι π) (hsplit : π.comp s = MonoidHom.id (Multiplicative ℤ))
    {n : ℕ} (hn : n ≠ 0) (H : ↥(subgroupsOfIndex B n)) :
    (splitIntExtSubgroupsEquiv ι π s hι hexact hsplit hn H).2.1.val = H.val.comap ι := by
  rw [splitIntExtSubgroupsEquiv]; rfl

/-- The divisor component of `splitIntExtSubgroupsEquiv` at `H` equals `(H.1.comap ι).index`. -/
@[simp, grind =] theorem splitIntExtSubgroupsEquiv_divisor_coe (ι : A →* B)
    (π : B →* Multiplicative ℤ) (s : Multiplicative ℤ →* B) (hι : Function.Injective ι)
    (hexact : Function.MulExact ι π) (hsplit : π.comp s = MonoidHom.id (Multiplicative ℤ))
    {n : ℕ} (hn : n ≠ 0) (H : ↥(subgroupsOfIndex B n)) :
    ((splitIntExtSubgroupsEquiv ι π s hι hexact hsplit hn H).1 : ℕ) = (H.val.comap ι).index := by
  rw [splitIntExtSubgroupsEquiv]; rfl

/-- If `A` has finite subgroup growth, then any commutative group `B` fitting in a split short
exact sequence `1 → A →[ι] B →[π] Multiplicative ℤ → 1` has finite subgroup growth. -/
theorem HasFiniteSubgroupGrowth.of_splitIntExt [HasFiniteSubgroupGrowth A]
    (ι : A →* B) (π : B →* Multiplicative ℤ) (s : Multiplicative ℤ →* B)
    (hι : Function.Injective ι) (hexact : Function.MulExact ι π)
    (hsplit : π.comp s = MonoidHom.id (Multiplicative ℤ)) :
    HasFiniteSubgroupGrowth B where
  finite_subgroupsOfIndex {n} hn := by
    have hdiv : ∀ m : ↥n.divisors, m.val ≠ 0 := fun m ↦ (Nat.pos_of_mem_divisors m.property).ne'
    have : ∀ m : ↥n.divisors, Finite ↥(subgroupsOfIndex A m.val) :=
      fun m ↦ HasFiniteSubgroupGrowth.finite_subgroupsOfIndex (hdiv m)
    have : ∀ (m : ↥n.divisors) (M : ↥(subgroupsOfIndex A m.val)), Finite (A ⧸ M.val) := fun m M ↦ by
      have : M.val.FiniteIndex := finiteIndex_of_mem_subgroupsOfIndex (hdiv m) M.property
      exact Subgroup.fintypeQuotientOfFiniteIndex.finite
    exact Set.finite_coe_iff.mp
      (Finite.of_equiv _ (splitIntExtSubgroupsEquiv ι π s hι hexact hsplit hn).symm)

/-- Divisor-sum subgroup growth identity for a split short exact sequence
`1 → A →[ι] B →[π] Multiplicative ℤ → 1` of commutative groups with `[HasFiniteSubgroupGrowth A]`
and `n ≠ 0`: `subgroupGrowth B n = ∑ m ∈ n.divisors, m * subgroupGrowth A m`. -/
theorem subgroupGrowth_eq_sum_divisors_of_splitIntExt [HasFiniteSubgroupGrowth A]
    (ι : A →* B) (π : B →* Multiplicative ℤ) (s : Multiplicative ℤ →* B)
    (hι : Function.Injective ι) (hexact : Function.MulExact ι π)
    (hsplit : π.comp s = MonoidHom.id (Multiplicative ℤ)) {n : ℕ} (hn : n ≠ 0) :
    subgroupGrowth B n = ∑ m ∈ n.divisors, m * subgroupGrowth A m := by
  have hdiv : ∀ m : ↥n.divisors, m.val ≠ 0 := fun m ↦ (Nat.pos_of_mem_divisors m.property).ne'
  have : ∀ m : ↥n.divisors, Finite ↥(subgroupsOfIndex A m.val) :=
    fun m ↦ HasFiniteSubgroupGrowth.finite_subgroupsOfIndex (hdiv m)
  have : ∀ (m : ↥n.divisors) (M : ↥(subgroupsOfIndex A m.val)), Finite (A ⧸ M.val) := fun m M ↦ by
    have : M.val.FiniteIndex := finiteIndex_of_mem_subgroupsOfIndex (hdiv m) M.property
    exact Subgroup.fintypeQuotientOfFiniteIndex.finite
  rw [subgroupGrowth_of_ne_zero hn,
    Nat.card_congr (splitIntExtSubgroupsEquiv ι π s hι hexact hsplit hn),
    Nat.card_sigma, Finset.sum_coe_sort n.divisors (fun m ↦
      Nat.card (Σ M : ↥(subgroupsOfIndex A m), A ⧸ M.val))]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm0 : m ≠ 0 := (Nat.pos_of_mem_divisors hm).ne'
  let m' : ↥n.divisors := ⟨m, hm⟩
  change Nat.card (Σ M : ↥(subgroupsOfIndex A m'.val), A ⧸ M.val) = m * subgroupGrowth A m
  have : Fintype ↥(subgroupsOfIndex A m'.val) := Fintype.ofFinite _
  rw [Nat.card_sigma]
  have hq : ∀ M : ↥(subgroupsOfIndex A m'.val), Nat.card (A ⧸ M.val) = m :=
    fun M ↦ mem_subgroupsOfIndex_iff.mp M.property
  simp_rw [hq]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul, mul_comm,
    ← subgroupGrowth_of_ne_zero hm0]

end SplitShortExact

/-! ### Divisor Recurrence for Free Abelian Groups -/

section FreeAbelianRecurrence

private def freeAbelianIncl (d : ℕ) :
    (Fin d → Multiplicative ℤ) →* (Fin (d + 1) → Multiplicative ℤ) where
  toFun v i := if h : i.val < d then v ⟨i.val, h⟩ else 1
  map_one' := by ext i; split_ifs <;> rfl
  map_mul' u v := by ext i; dsimp only [Pi.mul_apply]; split_ifs <;> simp

private def freeAbelianLast (d : ℕ) :
    (Fin (d + 1) → Multiplicative ℤ) →* Multiplicative ℤ :=
  Pi.evalMonoidHom (fun _ : Fin (d + 1) ↦ Multiplicative ℤ) (Fin.last d)

private def freeAbelianSect (d : ℕ) :
    Multiplicative ℤ →* (Fin (d + 1) → Multiplicative ℤ) where
  toFun z i := if i = Fin.last d then z else 1
  map_one' := by ext i; split_ifs <;> rfl
  map_mul' z₁ z₂ := by ext i; dsimp only [Pi.mul_apply]; split_ifs <;> simp

private lemma injective_freeAbelianIncl (d : ℕ) : Function.Injective (freeAbelianIncl d) := by
  intro u v h
  ext i
  have hi := congrFun h i.castSucc
  simpa [freeAbelianIncl, i.isLt] using hi

private lemma mulExact_freeAbelian (d : ℕ) :
    Function.MulExact (freeAbelianIncl d) (freeAbelianLast d) := by
  intro w
  simp only [freeAbelianLast, Pi.evalMonoidHom_apply, Set.mem_range]
  constructor
  · intro hw
    refine ⟨fun j ↦ w j.castSucc, ?_⟩
    ext i
    simp only [freeAbelianIncl, MonoidHom.coe_mk, OneHom.coe_mk]
    by_cases hi : i.val < d
    · simp [hi]
    · have hilast : i = Fin.last d := by
        apply Fin.ext
        rw [Fin.val_last]
        omega
      simp [hilast, hw]
  · rintro ⟨u, rfl⟩
    simp [freeAbelianIncl]

private lemma split_freeAbelian (d : ℕ) :
    (freeAbelianLast d).comp (freeAbelianSect d) = MonoidHom.id (Multiplicative ℤ) :=
  MonoidHom.ext fun z ↦ by simp [freeAbelianLast, freeAbelianSect]

/-- Divisor recurrence for free abelian subgroup growth (`n ≠ 0`):
`subgroupGrowth (Fin (d + 1) → Multiplicative ℤ) n` equals
`∑ m ∈ n.divisors, m * subgroupGrowth (Fin d → Multiplicative ℤ) m`. -/
theorem subgroupGrowth_freeAbelian_succ (d : ℕ) {n : ℕ} (hn : n ≠ 0) :
    subgroupGrowth (Fin (d + 1) → Multiplicative ℤ) n =
      ∑ m ∈ n.divisors, m * subgroupGrowth (Fin d → Multiplicative ℤ) m :=
  subgroupGrowth_eq_sum_divisors_of_splitIntExt (freeAbelianIncl d) (freeAbelianLast d)
    (freeAbelianSect d) (injective_freeAbelianIncl d) (mulExact_freeAbelian d)
    (split_freeAbelian d) hn

end FreeAbelianRecurrence

/-! ### Bushnell–Reiner–Solomon Dirichlet Product Identities and Multiplicativity -/

section SolomonZeta

/-- The subgroup growth sequence `n ↦ subgroupGrowth G n` bundled as an `ArithmeticFunction ℕ`. -/
noncomputable def subgroupGrowthArith (G : Type*) [Group G] : ArithmeticFunction ℕ :=
  ⟨subgroupGrowth G, subgroupGrowth_zero⟩

/-- Definitional unfolding of `Group.subgroupGrowthArith`. -/
theorem subgroupGrowthArith_def (G : Type*) [Group G] :
    subgroupGrowthArith G = ⟨subgroupGrowth G, subgroupGrowth_zero⟩ := by
  rw [subgroupGrowthArith]

/-- Pointwise evaluation of `Group.subgroupGrowthArith`:
`subgroupGrowthArith G n = subgroupGrowth G n`. -/
@[simp, grind =] theorem subgroupGrowthArith_apply (G : Type*) [Group G] (n : ℕ) :
    subgroupGrowthArith G n = subgroupGrowth G n := by
  rw [subgroupGrowthArith_def]; rfl

/-- Isomorphic groups have identical `subgroupGrowthArith` arithmetic functions. -/
theorem subgroupGrowthArith_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    subgroupGrowthArith G = subgroupGrowthArith H := by
  ext n
  simp only [subgroupGrowthArith_apply]
  exact subgroupGrowth_congr e n

/-- For rank `0`, `subgroupGrowthArith (Fin 0 → Multiplicative ℤ)` equals the Dirichlet unit
`1`. -/
@[simp, grind =] theorem subgroupGrowthArith_freeAbelian_zero :
    subgroupGrowthArith (Fin 0 → Multiplicative ℤ) = 1 := by
  ext n
  match n with
  | 0 => simp
  | 1 => simp
  | n + 2 =>
    rw [subgroupGrowthArith_apply, subgroupGrowth_freeAbelian_zero_of_two_le (by omega),
      ArithmeticFunction.one_apply_ne (by omega)]

/-- In `ArithmeticFunction ℕ`, `subgroupGrowthArith (Fin (d + 1) → Multiplicative ℤ)` is the
Dirichlet convolution of `idTwistHom (subgroupGrowthArith (Fin d → Multiplicative ℤ))` with
`ArithmeticFunction.zeta`. -/
theorem subgroupGrowthArith_freeAbelian_succ_eq_idTwistHom_mul_zeta (d : ℕ) :
    subgroupGrowthArith (Fin (d + 1) → Multiplicative ℤ) =
      ArithmeticFunction.idTwistHom (subgroupGrowthArith (Fin d → Multiplicative ℤ)) *
        ArithmeticFunction.zeta := by
  ext n
  by_cases hn : n = 0
  · simp [hn]
  · rw [subgroupGrowthArith_apply, subgroupGrowth_freeAbelian_succ d hn,
      ArithmeticFunction.mul_zeta_apply]
    exact Finset.sum_congr rfl fun m _ ↦ by simp

/-- Bushnell–Reiner–Solomon Dirichlet convolution factorization:
`subgroupGrowthArith (Fin d → Multiplicative ℤ) = ∏ j ∈ Finset.range d, ArithmeticFunction.pow j`
in the Dirichlet ring `ArithmeticFunction ℕ`. -/
theorem subgroupGrowthArith_freeAbelian_eq_prod_pow (d : ℕ) :
    subgroupGrowthArith (Fin d → Multiplicative ℤ) =
      ∏ j ∈ Finset.range d, ArithmeticFunction.pow j := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [subgroupGrowthArith_freeAbelian_succ_eq_idTwistHom_mul_zeta, ih, map_prod,
      Finset.prod_range_succ', ArithmeticFunction.pow_zero_eq_zeta,
      Finset.prod_congr rfl fun j _ ↦ ArithmeticFunction.idTwistHom_pow j]

/-- Stepwise Dirichlet convolution recurrence:
`subgroupGrowthArith (Fin (d + 1) → Multiplicative ℤ)` equals
`subgroupGrowthArith (Fin d → Multiplicative ℤ) * ArithmeticFunction.pow d`. -/
theorem subgroupGrowthArith_freeAbelian_succ (d : ℕ) :
    subgroupGrowthArith (Fin (d + 1) → Multiplicative ℤ) =
      subgroupGrowthArith (Fin d → Multiplicative ℤ) * ArithmeticFunction.pow d := by
  rw [subgroupGrowthArith_freeAbelian_eq_prod_pow, subgroupGrowthArith_freeAbelian_eq_prod_pow,
    Finset.prod_range_succ]

/-- For every rank `d`, `subgroupGrowthArith (Fin d → Multiplicative ℤ)` is multiplicative in the
sense of `ArithmeticFunction.IsMultiplicative`. -/
theorem isMultiplicative_subgroupGrowthArith_freeAbelian (d : ℕ) :
    (subgroupGrowthArith (Fin d → Multiplicative ℤ)).IsMultiplicative := by
  rw [subgroupGrowthArith_freeAbelian_eq_prod_pow]
  exact ArithmeticFunction.isMultiplicative_finsetProd _ _ fun _ _ ↦
    ArithmeticFunction.isMultiplicative_pow

/-- Coprime multiplicativity of sublattice counts in `Fin d → Multiplicative ℤ`. -/
theorem subgroupGrowth_freeAbelian_mul_of_coprime (d : ℕ) {m n : ℕ} (hmn : m.Coprime n) :
    subgroupGrowth (Fin d → Multiplicative ℤ) (m * n) =
      subgroupGrowth (Fin d → Multiplicative ℤ) m *
        subgroupGrowth (Fin d → Multiplicative ℤ) n := by
  simpa only [subgroupGrowthArith_apply] using
    (isMultiplicative_subgroupGrowthArith_freeAbelian d).map_mul_of_coprime hmn

/-- Euler prime-power factorization of `subgroupGrowth (Fin d → Multiplicative ℤ) n` for `n ≠ 0`
over `p ∈ n.primeFactors`. -/
theorem subgroupGrowth_freeAbelian_eq_prod_primeFactors (d : ℕ) {n : ℕ} (hn : n ≠ 0) :
    subgroupGrowth (Fin d → Multiplicative ℤ) n =
      ∏ p ∈ n.primeFactors, subgroupGrowth (Fin d → Multiplicative ℤ) (p ^ n.factorization p) := by
  have h := (isMultiplicative_subgroupGrowthArith_freeAbelian d).multiplicative_factorization
    (subgroupGrowthArith (Fin d → Multiplicative ℤ)) hn
  simpa [Finsupp.prod, Nat.support_factorization] using h

/-- Rank-`1` free abelian subgroup growth: `subgroupGrowth (Fin 1 → Multiplicative ℤ) n = 1` for
every `n ≠ 0`. -/
theorem subgroupGrowth_freeAbelian_one {n : ℕ} (hn : n ≠ 0) :
    subgroupGrowth (Fin 1 → Multiplicative ℤ) n = 1 := by
  have h := DFunLike.congr_fun (subgroupGrowthArith_freeAbelian_eq_prod_pow 1) n
  simpa [ArithmeticFunction.pow_zero_eq_zeta, ArithmeticFunction.zeta_apply_ne hn] using h

/-- Rank-`2` free abelian subgroup growth equals the sum-of-divisors function
`ArithmeticFunction.sigma 1 n` for every `n : ℕ`. -/
theorem subgroupGrowth_freeAbelian_two (n : ℕ) :
    subgroupGrowth (Fin 2 → Multiplicative ℤ) n = ArithmeticFunction.sigma 1 n := by
  have h := DFunLike.congr_fun (subgroupGrowthArith_freeAbelian_eq_prod_pow 2) n
  rw [subgroupGrowthArith_apply, Finset.prod_range_succ, Finset.prod_range_one,
    ArithmeticFunction.pow_zero_eq_zeta, ArithmeticFunction.zeta_mul_pow_eq_sigma] at h
  exact h

/-- Prime-power recurrence for sublattice counts in `Fin (d + 1) → Multiplicative ℤ` at prime `p`
and exponent `k`. -/
theorem subgroupGrowth_freeAbelian_prime_pow_succ (d : ℕ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    subgroupGrowth (Fin (d + 1) → Multiplicative ℤ) (p ^ k) =
      ∑ i ∈ Finset.range (k + 1), p ^ i * subgroupGrowth (Fin d → Multiplicative ℤ) (p ^ i) := by
  rw [subgroupGrowth_freeAbelian_succ d (pow_ne_zero k hp.ne_zero),
    Nat.divisors_prime_pow hp, Finset.sum_map]
  rfl

/-- At a prime index `p`, `subgroupGrowth (Fin d → Multiplicative ℤ) p` equals the projective
hyperplane count `∑ j ∈ Finset.range d, p ^ j`. -/
theorem subgroupGrowth_freeAbelian_prime (d : ℕ) {p : ℕ} (hp : p.Prime) :
    subgroupGrowth (Fin d → Multiplicative ℤ) p = ∑ j ∈ Finset.range d, p ^ j := by
  induction d with
  | zero =>
    rw [subgroupGrowth_freeAbelian_zero_of_two_le hp.two_le, Finset.range_zero, Finset.sum_empty]
  | succ d ih =>
    have h := subgroupGrowth_freeAbelian_prime_pow_succ d hp 1
    rw [pow_one, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, one_mul,
      subgroupGrowth_one, pow_one, ih, Finset.mul_sum] at h
    rw [h, Finset.sum_range_succ', pow_zero, add_comm]
    refine congrArg (· + 1) (Finset.sum_congr rfl fun j _ ↦ (pow_succ' p j).symm)

end SolomonZeta

/-! ### Polynomial Growth Sandwich and Abelianization Lower Bounds -/

section PolynomialBounds

/-- Polynomial lower bound `n ^ (d - 1) ≤ subgroupGrowth (Fin d → Multiplicative ℤ) n` for `1 ≤ d`
and `n ≠ 0`. -/
theorem pow_pred_le_subgroupGrowth_freeAbelian {d n : ℕ} (hd : 1 ≤ d) (hn : n ≠ 0) :
    n ^ (d - 1) ≤ subgroupGrowth (Fin d → Multiplicative ℤ) n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  clear hd
  induction m generalizing n with
  | zero => simp [subgroupGrowth_freeAbelian_one hn]
  | succ m ih =>
    rw [subgroupGrowth_freeAbelian_succ (m + 1) hn]
    have hmem : n ∈ n.divisors := Nat.mem_divisors_self n hn
    have hterm : n ^ (m + 1) ≤ n * subgroupGrowth (Fin (m + 1) → Multiplicative ℤ) n := by
      rw [pow_succ']
      exact Nat.mul_le_mul_left n (ih hn)
    exact hterm.trans (Finset.single_le_sum
      (f := fun k ↦ k * subgroupGrowth (Fin (m + 1) → Multiplicative ℤ) k)
      (fun _ _ ↦ Nat.zero_le _) hmem)

/-- Polynomial upper bound `subgroupGrowth (Fin d → Multiplicative ℤ) n ≤ n ^ (2 * d - 1)` for
`1 ≤ d` and `n ≠ 0`. -/
theorem subgroupGrowth_freeAbelian_le_pow {d n : ℕ} (hd : 1 ≤ d) (hn : n ≠ 0) :
    subgroupGrowth (Fin d → Multiplicative ℤ) n ≤ n ^ (2 * d - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  clear hd
  induction m generalizing n with
  | zero =>
    rw [subgroupGrowth_freeAbelian_one hn]
    exact Nat.one_le_pow _ n (Nat.pos_of_ne_zero hn)
  | succ m ih =>
    rw [subgroupGrowth_freeAbelian_succ (m + 1) hn]
    have hsum : ∑ k ∈ n.divisors, k * subgroupGrowth (Fin (m + 1) → Multiplicative ℤ) k ≤
        n.divisors.card * n ^ (2 * m + 2) := by
      rw [← smul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun k hk ↦ ?_
      have hk0 : k ≠ 0 := (Nat.pos_of_mem_divisors hk).ne'
      have hkle : k ≤ n := Nat.divisor_le hk
      have hexp₁ : 2 * (m + 1) - 1 + 1 = 2 * m + 2 := by omega
      calc k * subgroupGrowth (Fin (m + 1) → Multiplicative ℤ) k
        _ ≤ k * k ^ (2 * (m + 1) - 1) := Nat.mul_le_mul_left k (ih hk0)
        _ = k ^ (2 * m + 2) := by rw [← pow_succ', hexp₁]
        _ ≤ n ^ (2 * m + 2) := Nat.pow_le_pow_left hkle _
    refine hsum.trans ?_
    have hexp₂ : 2 * m + 2 + 1 = 2 * (m + 1 + 1) - 1 := by omega
    calc n.divisors.card * n ^ (2 * m + 2)
      _ ≤ n * n ^ (2 * m + 2) := Nat.mul_le_mul_right _ (Nat.card_divisors_le_self n)
      _ = n ^ (2 * (m + 1 + 1) - 1) := by rw [← pow_succ', hexp₂]

/-- Cumulative polynomial upper bound
`cumulSubgroupGrowth (Fin d → Multiplicative ℤ) N ≤ N ^ (2 * d)` for `1 ≤ d` and every `N : ℕ`. -/
theorem cumulSubgroupGrowth_freeAbelian_le_pow {d : ℕ} (hd : 1 ≤ d) (N : ℕ) :
    cumulSubgroupGrowth (Fin d → Multiplicative ℤ) N ≤ N ^ (2 * d) := by
  by_cases hN : N = 0
  · have hd0 : 2 * d ≠ 0 := by omega
    simp [hN, zero_pow hd0]
  · rw [cumulSubgroupGrowth_eq_sum_Icc]
    have hsum : ∑ k ∈ Finset.Icc 1 N, subgroupGrowth (Fin d → Multiplicative ℤ) k ≤
        (Finset.Icc 1 N).card * N ^ (2 * d - 1) := by
      rw [← smul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun k hk ↦ ?_
      obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
      exact (subgroupGrowth_freeAbelian_le_pow hd (by omega)).trans
        (Nat.pow_le_pow_left hkN _)
    refine hsum.trans ?_
    rw [Nat.card_Icc]
    have hcard : N + 1 - 1 = N := by omega
    have hexp : 2 * d - 1 + 1 = 2 * d := by omega
    rw [hcard, ← pow_succ', hexp]

section SurjectiveAbelianization

variable {G : Type*} [Group G] [HasFiniteSubgroupGrowth G]

/-- Pullback along a surjective homomorphism `f : G →* (Fin d → Multiplicative ℤ)` bounds
`subgroupGrowth (Fin d → Multiplicative ℤ) n ≤ normalSubgroupGrowth G n`. -/
theorem subgroupGrowth_freeAbelian_le_normalSubgroupGrowth_of_surjective {d : ℕ}
    (f : G →* (Fin d → Multiplicative ℤ)) (hf : Function.Surjective f) (n : ℕ) :
    subgroupGrowth (Fin d → Multiplicative ℤ) n ≤ normalSubgroupGrowth G n := by
  rw [← normalSubgroupGrowth_eq_subgroupGrowth]
  exact normalSubgroupGrowth_le_of_surjective f hf n

/-- If `G` admits a surjection onto `Fin d → Multiplicative ℤ` (`1 ≤ d`), then
`n ^ (d - 1) ≤ normalSubgroupGrowth G n` for every `n ≠ 0`. -/
theorem pow_pred_le_normalSubgroupGrowth_of_surjective_freeAbelian {d n : ℕ} (hd : 1 ≤ d)
    (hn : n ≠ 0) (f : G →* (Fin d → Multiplicative ℤ)) (hf : Function.Surjective f) :
    n ^ (d - 1) ≤ normalSubgroupGrowth G n :=
  (pow_pred_le_subgroupGrowth_freeAbelian hd hn).trans
    (subgroupGrowth_freeAbelian_le_normalSubgroupGrowth_of_surjective f hf n)

/-- If `G` admits a surjection onto `Fin d → Multiplicative ℤ` (`1 ≤ d`), then
`n ^ (d - 1) ≤ subgroupGrowth G n` for every `n ≠ 0`. -/
theorem pow_pred_le_subgroupGrowth_of_surjective_freeAbelian {d n : ℕ} (hd : 1 ≤ d)
    (hn : n ≠ 0) (f : G →* (Fin d → Multiplicative ℤ)) (hf : Function.Surjective f) :
    n ^ (d - 1) ≤ subgroupGrowth G n :=
  (pow_pred_le_normalSubgroupGrowth_of_surjective_freeAbelian hd hn f hf).trans
    (normalSubgroupGrowth_le_subgroupGrowth n)

end SurjectiveAbelianization

end PolynomialBounds

end Group

end
