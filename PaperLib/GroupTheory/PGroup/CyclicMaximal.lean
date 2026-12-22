module

public import PaperLib.GroupTheory.SpecificGroups.Quaternion
public import PaperLib.GroupTheory.SpecificGroups.Semidihedral

import Mathlib.GroupTheory.IndexNormal
import TauCeti.Data.ZMod.Two
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Classification of Finite $2$-Groups with a Cyclic Maximal Subgroup

Suzuki's classification of finite non-cyclic $2$-groups admitting a cyclic subgroup of index $2$,
formalized on PaperLib's canonical group carriers:
`Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ (n - 1)))`,
`ModularMaximalCyclicGroup 2 (n - 3)`, `DihedralGroup (2 ^ (n - 1))`,
`QuaternionGroup (2 ^ (n - 2))`, and `SemidihedralGroup (n - 4)`.

## Main declarations

* `ZMod.sq_eq_one_two_iff`, `ZMod.sq_eq_one_four_iff`, `ZMod.sq_eq_one_two_pow_iff`:
  solutions to $u^2 = 1$ in $\mathbb{Z}/2^m\mathbb{Z}$.
* `SplitMetacyclicGroup.liftHomTwo`, `SplitMetacyclicGroup.liftMulEquivTwo`: universal
  homomorphism and recognition isomorphism for index-$2$ split metacyclic groups.
* `IsPGroup.two_le_of_card_two_pow_not_isCyclic`: non-cyclic $2$-groups have order $2^n$ with
  $n \ge 2$.
* `IsPGroup.nonempty_mulEquiv_prod_two_pow`, `IsPGroup.mulEquivDihedralTwoPow`,
  `IsPGroup.mulEquivQuaternionTwoPow`, `IsPGroup.mulEquivModularTwoPow`,
  `IsPGroup.nonempty_mulEquiv_modular_two_pow`, `IsPGroup.mulEquivSemidihedralTwoPow`,
  `IsPGroup.nonempty_mulEquiv_semidihedral_two_pow`: recognition isomorphisms by conjugation type.
* `IsPGroup.nonempty_mulEquiv_of_card_two_pow_of_index_eq_two`: Suzuki's classification theorem.
* `IsPGroup.exists_isCyclic_index_eq_two_prod_two_pow`,
  `IsPGroup.exists_isCyclic_index_eq_two_modular`,
  `IsPGroup.exists_isCyclic_index_eq_two_dihedral`,
  `IsPGroup.exists_isCyclic_index_eq_two_quaternion`,
  `IsPGroup.exists_isCyclic_index_eq_two_semidihedral`,
  `IsPGroup.card_two_pow_not_isCyclic_exists_index_two_iff`: converse existence lemmas and full
  equivalence.
* `IsPGroup.witness_prod_two_two`, `IsPGroup.witness_dihedral_four`,
  `IsPGroup.witness_quaternion_two`, `IsPGroup.witness_modular_two_one`,
  `IsPGroup.witness_semidihedral_zero`, `IsPGroup.not_exists_isCyclic_index_eq_two_elemAbelian8`:
  concrete `[Nontrivial]` witnesses for all five branches and a negative separation witness.
-/

public section

/-! ### 1. Square Roots of Unity Modulo Powers of Two -/

namespace ZMod

/-- In $\mathbb{Z}/2\mathbb{Z}$, $u^2 = 1$ if and only if $u = 1$. -/
theorem sq_eq_one_two_iff (u : ZMod 2) : u ^ 2 = 1 ↔ u = 1 := by revert u; decide

/-- In $\mathbb{Z}/4\mathbb{Z}$, $u^2 = 1$ if and only if $u = 1$ or $u = -1$. -/
theorem sq_eq_one_four_iff (u : ZMod 4) : u ^ 2 = 1 ↔ u = 1 ∨ u = -1 := by revert u; decide

private lemma two_pow_pred_sq_eq_zero {m : ℕ} (hm : 2 ≤ m) :
    ((2 : ZMod (2 ^ m)) ^ (m - 1)) ^ 2 = 0 := by
  rw [← pow_mul]
  exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.pow_dvd_pow 2 (by omega : m ≤ (m - 1) * 2))

private lemma two_mul_two_pow_pred_eq_zero {m : ℕ} (hm : 1 ≤ m) :
    (2 : ZMod (2 ^ m)) * (2 : ZMod (2 ^ m)) ^ (m - 1) = 0 := by
  rw [← pow_succ', show m - 1 + 1 = m by omega]; exact_mod_cast ZMod.natCast_self (2 ^ m)

private lemma intCast_two_pow_pred_mul {m : ℕ} (hm : 1 ≤ m) (q : ℤ) :
    (((2 : ℤ) ^ (m - 1) * q : ℤ) : ZMod (2 ^ m)) = 0 ∨
      (((2 : ℤ) ^ (m - 1) * q : ℤ) : ZMod (2 ^ m)) = (2 : ZMod (2 ^ m)) ^ (m - 1) := by
  have h20 := two_mul_two_pow_pred_eq_zero hm
  rcases Int.even_or_odd q with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · left; push_cast; linear_combination r * h20
  · right; push_cast; linear_combination r * h20

private lemma isCoprime_two_pow_of_odd (k : ℕ) {z : ℤ} (hz : Odd z) :
    IsCoprime ((2 : ℤ) ^ k) z := by
  obtain ⟨r, rfl⟩ := hz
  have h2 : IsCoprime (2 : ℤ) (2 * r + 1) := ⟨-r, 1, by ring⟩
  exact h2.pow_left

/-- For every $m \ge 3$, an element $u \in \mathbb{Z}/2^m\mathbb{Z}$ satisfies $u^2 = 1$ if and
only if $u \in \{1,\, -1,\, 2^{m-1} + 1,\, 2^{m-1} - 1\}$. -/
theorem sq_eq_one_two_pow_iff {m : ℕ} (hm : 3 ≤ m) (u : ZMod (2 ^ m)) :
    u ^ 2 = 1 ↔
      u = 1 ∨ u = -1 ∨
        u = (2 : ZMod (2 ^ m)) ^ (m - 1) + 1 ∨
        u = (2 : ZMod (2 ^ m)) ^ (m - 1) - 1 := by
  have hsq0 := two_pow_pred_sq_eq_zero (m := m) (by omega)
  have h20 := two_mul_two_pow_pred_eq_zero (m := m) (by omega)
  constructor
  · intro hu
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective u
    have hdvd : ((2 ^ m : ℕ) : ℤ) ∣ a ^ 2 - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hu, sub_self]
    have h2dvd : (2 : ℤ) ∣ a ^ 2 - 1 :=
      dvd_trans (by exact_mod_cast dvd_pow_self 2 (by omega : m ≠ 0)) hdvd
    have ha_odd : Odd a := by
      rcases Int.even_or_odd a with ⟨r, rfl⟩ | hodd
      · obtain ⟨q, hq⟩ := h2dvd
        have hpar : (2 : ℤ) * (2 * r ^ 2 - q) = 1 := by linear_combination hq
        omega
      · exact hodd
    obtain ⟨t, rfl⟩ := ha_odd
    have hpow : ((2 ^ m : ℕ) : ℤ) = 4 * (2 : ℤ) ^ (m - 2) := by
      push_cast; conv_lhs => rw [show m = (m - 2) + 2 by omega, pow_add]
      ring
    rw [show (2 * t + 1) ^ 2 - 1 = 4 * (t * (t + 1)) by ring, hpow] at hdvd
    have hdvd' : (2 : ℤ) ^ (m - 2) ∣ t * (t + 1) :=
      (mul_dvd_mul_iff_left (by decide : (4 : ℤ) ≠ 0)).mp hdvd
    have hm1 : (2 : ℤ) ^ (m - 1) = 2 * (2 : ℤ) ^ (m - 2) := by rw [← pow_succ']; congr 1; omega
    rcases Int.even_or_odd t with ht_even | ht_odd
    · have hcop := isCoprime_two_pow_of_odd (m - 2) ht_even.add_one
      obtain ⟨q, hq⟩ := hcop.dvd_of_dvd_mul_right hdvd'
      rw [show (2 * t + 1 : ℤ) = (2 : ℤ) ^ (m - 1) * q + 1 by rw [hq, hm1]; ring,
        Int.cast_add, Int.cast_one]
      rcases intCast_two_pow_pred_mul (m := m) (by omega) q with h0 | h1
      · exact Or.inl (by rw [h0, zero_add])
      · exact Or.inr (Or.inr (Or.inl (by rw [h1])))
    · have hcop := isCoprime_two_pow_of_odd (m - 2) ht_odd
      obtain ⟨q, hq⟩ := hcop.dvd_of_dvd_mul_left hdvd'
      rw [show (2 * t + 1 : ℤ) = (2 : ℤ) ^ (m - 1) * q - 1 by
          rw [hm1]; linear_combination 2 * hq, Int.cast_sub, Int.cast_one]
      rcases intCast_two_pow_pred_mul (m := m) (by omega) q with h0 | h1
      · exact Or.inr (Or.inl (by rw [h0, zero_sub]))
      · exact Or.inr (Or.inr (Or.inr (by rw [h1])))
  · rintro (rfl | rfl | rfl | rfl)
    · exact one_pow 2
    · exact neg_one_sq
    · linear_combination hsq0 + h20
    · linear_combination hsq0 - h20

end ZMod

/-! ### 2. Universal Recognition for Index-$2$ Split Metacyclic Groups -/

namespace SplitMetacyclicGroup

section LiftTwo

variable {G : Type*} [Group G] {m : ℕ} {u : (ZMod m)ˣ} {hu : u ^ 2 = 1} {a b : G}

private def zmodPowerHom {k : ℕ} {x : G} (hx : x ^ k = 1) : Multiplicative (ZMod k) →* G :=
  (ZMod.lift k ⟨zmultiplesHom (Additive G) (Additive.ofMul x), by
    simpa using congrArg Additive.ofMul hx⟩).toMultiplicativeLeft

private lemma zmodPowerHom_ofAdd_intCast {k : ℕ} {x : G} (hx : x ^ k = 1) (z : ℤ) :
    zmodPowerHom hx (Multiplicative.ofAdd (z : ZMod k)) = x ^ z := by
  let p : {f : ℤ →+ Additive G // f (k : ℤ) = 0} :=
    ⟨zmultiplesHom (Additive G) (Additive.ofMul x), by simpa using congrArg Additive.ofMul hx⟩
  simpa only [zmodPowerHom, p, AddMonoidHom.coe_toMultiplicativeLeft, Function.comp_apply,
    toAdd_ofAdd, zmultiplesHom_apply, toMul_zsmul, toMul_ofMul] using
    congrArg Additive.toMul (ZMod.lift_coe k p z)

private lemma zmodPowerHom_ofAdd {k : ℕ} {x : G} (hx : x ^ k = 1) (i : ZMod k) :
    zmodPowerHom hx (Multiplicative.ofAdd i) = x ^ (ZMod.cast i : ℤ) := by
  simpa only [ZMod.intCast_zmod_cast] using zmodPowerHom_ofAdd_intCast hx (ZMod.cast i : ℤ)

private lemma zmodPowerHom_ofAdd_one {k : ℕ} {x : G} (hx : x ^ k = 1) :
    zmodPowerHom hx (Multiplicative.ofAdd 1) = x := by
  simpa only [Int.cast_one, zpow_one] using zmodPowerHom_ofAdd_intCast hx 1

section Hom
variable (ha : a ^ m = 1) (hb : b ^ 2 = 1)
  (hconj : b * a * b⁻¹ = a ^ (ZMod.cast (u : ZMod m) : ℤ))

/-- Universal homomorphism out of `SplitMetacyclicGroup m 2 u hu`: given $a, b \in G$ with
$a^m = 1$, $b^2 = 1$, and $b a b^{-1} = a^{\tilde{u}}$, sends $(i, 0) \mapsto a^{\tilde{\imath}}$
and $(0, 1) \mapsto b$. -/
def liftHomTwo : SplitMetacyclicGroup m 2 u hu →* G :=
  SemidirectProduct.lift (zmodPowerHom ha) (zmodPowerHom hb) fun y ↦ by
    refine MonoidHom.ext fun x ↦ ?_
    change zmodPowerHom ha (action m 2 u hu y x) =
      zmodPowerHom hb y * zmodPowerHom ha x * (zmodPowerHom hb y)⁻¹
    rcases y.eq_one_or_eq_ofAdd_one with rfl | rfl
    · rw [map_one, map_one, MulAut.one_apply, one_mul, inv_one, mul_one]
    · obtain ⟨z, hz⟩ := ZMod.intCast_surjective (Multiplicative.toAdd x)
      have hx : x = Multiplicative.ofAdd (z : ZMod m) := by rw [hz, ofAdd_toAdd]
      rw [hx, zmodPowerHom_ofAdd_one hb, action_ofAdd_one,
        show (u : ZMod m) * (z : ZMod m) =
          (((ZMod.cast (u : ZMod m) : ℤ) * z : ℤ) : ZMod m) by simp,
        zmodPowerHom_ofAdd_intCast ha, zmodPowerHom_ofAdd_intCast ha, zpow_mul, ← hconj]
      simpa only [MulAut.conj_apply] using (map_zpow (MulAut.conj b) a z).symm

@[simp, grind =]
theorem liftHomTwo_inl_ofAdd (i : ZMod m) :
    liftHomTwo (hu := hu) ha hb hconj (SemidirectProduct.inl (Multiplicative.ofAdd i)) =
      a ^ (ZMod.cast i : ℤ) := by rw [liftHomTwo, SemidirectProduct.lift_inl, zmodPowerHom_ofAdd]

@[simp, grind =]
theorem liftHomTwo_a :
    liftHomTwo (hu := hu) ha hb hconj (SplitMetacyclicGroup.a m 2 u hu) = a := by
  rw [liftHomTwo, a_def, SemidirectProduct.lift_inl, zmodPowerHom_ofAdd_one]

@[simp, grind =]
theorem liftHomTwo_s : liftHomTwo (hu := hu) ha hb hconj (s m 2 u hu) = b := by
  rw [liftHomTwo, s_def, SemidirectProduct.lift_inr, zmodPowerHom_ofAdd_one]

private lemma range_liftHomTwo :
    (liftHomTwo (hu := hu) ha hb hconj).range = Subgroup.closure ({a, b} : Set G) := by
  have hamem : a ∈ Subgroup.closure ({a, b} : Set G) := Subgroup.subset_closure (by simp)
  have hbmem : b ∈ Subgroup.closure ({a, b} : Set G) := Subgroup.subset_closure (by simp)
  refine le_antisymm ?_ ?_
  · rintro _ ⟨⟨x, y⟩, rfl⟩
    change zmodPowerHom ha x * zmodPowerHom hb y ∈ Subgroup.closure ({a, b} : Set G)
    rw [← ofAdd_toAdd x, zmodPowerHom_ofAdd]
    rcases y.eq_one_or_eq_ofAdd_one with rfl | rfl
    · rw [map_one, mul_one]; exact zpow_mem hamem _
    · rw [zmodPowerHom_ofAdd_one]; exact mul_mem (zpow_mem hamem _) hbmem
  · rw [Subgroup.closure_le]; rintro _ (rfl | rfl)
    · exact ⟨SplitMetacyclicGroup.a m 2 u hu, liftHomTwo_a ha hb hconj⟩
    · exact ⟨s m 2 u hu, liftHomTwo_s ha hb hconj⟩
end Hom

section Equiv
variable (hord : orderOf a = m) (hb : b ^ 2 = 1)
  (hconj : b * a * b⁻¹ = a ^ (ZMod.cast (u : ZMod m) : ℤ))

private lemma liftHomTwo_injective (hb_notMem : b ∉ Subgroup.zpowers a) :
    Function.Injective (liftHomTwo (hu := hu) (hord ▸ pow_orderOf_eq_one a) hb hconj) := by
  rw [injective_iff_map_eq_one]
  rintro ⟨x, y⟩ hxy
  change zmodPowerHom (hord ▸ pow_orderOf_eq_one a) x * zmodPowerHom hb y = 1 at hxy
  rw [← ofAdd_toAdd x, zmodPowerHom_ofAdd] at hxy
  rcases y.eq_one_or_eq_ofAdd_one with rfl | rfl
  · rw [map_one, mul_one, ← zpow_zero a, zpow_eq_zpow_iff_modEq, hord,
      ← ZMod.intCast_eq_intCast_iff, ZMod.intCast_zmod_cast, Int.cast_zero] at hxy
    exact SemidirectProduct.ext (Multiplicative.toAdd.injective (by simpa using hxy)) rfl
  · rw [zmodPowerHom_ofAdd_one] at hxy
    exact absurd (Subgroup.mem_zpowers_iff.mpr ⟨-(ZMod.cast (Multiplicative.toAdd x) : ℤ),
      by rw [zpow_neg, inv_eq_of_mul_eq_one_right hxy]⟩) hb_notMem

/-- Recognition isomorphism `SplitMetacyclicGroup m 2 u hu ≃* G` from generators $a, b \in G$
with $\mathrm{ord}(a) = m$, $b^2 = 1$, $b a b^{-1} = a^{\tilde{u}}$, $b \notin \langle a \rangle$,
and $\langle a, b \rangle = G$. -/
noncomputable def liftMulEquivTwo (hb_notMem : b ∉ Subgroup.zpowers a)
    (hgen : Subgroup.closure ({a, b} : Set G) = ⊤) : SplitMetacyclicGroup m 2 u hu ≃* G :=
  MulEquiv.ofBijective (liftHomTwo (hu := hu) (hord ▸ pow_orderOf_eq_one a) hb hconj)
    ⟨liftHomTwo_injective hord hb hconj hb_notMem,
      MonoidHom.range_eq_top.mp (by rw [range_liftHomTwo, hgen])⟩

@[simp, grind =]
theorem liftMulEquivTwo_apply (hb_notMem : b ∉ Subgroup.zpowers a)
    (hgen : Subgroup.closure ({a, b} : Set G) = ⊤) (g : SplitMetacyclicGroup m 2 u hu) :
    liftMulEquivTwo (hu := hu) hord hb hconj hb_notMem hgen g =
      liftHomTwo (hu := hu) (hord ▸ pow_orderOf_eq_one a) hb hconj g :=
  MulEquiv.ofBijective_apply _ _ g
end Equiv

end LiftTwo

end SplitMetacyclicGroup

/-! ### 3. Recognition Isomorphisms by Conjugation Action -/

namespace IsPGroup

section Helpers

variable {G : Type*} [Group G]

/-- Every non-cyclic group $G$ of order $2^n$ satisfies $2 \le n$. -/
theorem two_le_of_card_two_pow_not_isCyclic {n : ℕ} (hcard : Nat.card G = 2 ^ n)
    (hnc : ¬ IsCyclic G) : 2 ≤ n := by
  by_contra hlt
  have hle : n ≤ 1 := by omega
  interval_cases n
  · rw [pow_zero] at hcard
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp hcard).1
    exact hnc inferInstance
  · rw [pow_one] at hcard
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact hnc (isCyclic_of_prime_card hcard)

private lemma even_exponent_of_sq_eq_zpow {n : ℕ} (hn : 2 ≤ n)
    (hcard : Nat.card G = 2 ^ n) (hnc : ¬ IsCyclic G) {a b : G}
    (hord : orderOf a = 2 ^ (n - 1)) {s : ℤ} (hb2 : b ^ 2 = a ^ s) : Even s := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  rcases Int.even_or_odd s with hs | hs
  · exact hs
  · exfalso
    have hpow_ne : b ^ (2 ^ (n - 1)) ≠ 1 := by
      have hmul : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by rw [← pow_succ']; congr 1; omega
      rw [hmul, pow_mul, hb2, ← zpow_natCast, ← zpow_mul, ← zpow_zero a, ne_eq,
        zpow_eq_zpow_iff_modEq, hord, Int.modEq_zero_iff_dvd]
      intro hmod
      rw [show ((2 ^ (n - 1) : ℕ) : ℤ) = ((2 ^ (n - 2) : ℕ) : ℤ) * 2 by
        rw [hmul]; push_cast; ring, mul_comm s] at hmod
      exact (Int.not_even_iff_odd.mpr hs) (even_iff_two_dvd.mpr
        ((mul_dvd_mul_iff_left (by positivity : ((2 ^ (n - 2) : ℕ) : ℤ) ≠ 0)).mp hmod))
    obtain ⟨k, hkn, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (hcard ▸ orderOf_dvd_natCard b)
    have hkeq : k = n := by
      by_contra hne
      exact hpow_ne (orderOf_dvd_iff_pow_eq_one.mp (hk ▸ Nat.pow_dvd_pow 2 (by omega)))
    exact hnc (isCyclic_of_orderOf_eq_card b (by rw [hk, hkeq, hcard]))

private lemma closure_pair_zpow_mul_eq {a b : G} (k : ℤ) :
    Subgroup.closure ({a, a ^ k * b} : Set G) = Subgroup.closure ({a, b} : Set G) := by
  refine le_antisymm ?_ ?_
  · rw [Subgroup.closure_le]; rintro _ (rfl | rfl)
    · exact Subgroup.subset_closure (by simp)
    · exact mul_mem (zpow_mem (Subgroup.subset_closure (by simp)) k)
        (Subgroup.subset_closure (by simp))
  · rw [Subgroup.closure_le]; rintro g (hg | hg)
    · rw [hg]; exact Subgroup.subset_closure (by simp)
    · rw [hg]
      have hmem : a ^ (-k) * (a ^ k * b) ∈ Subgroup.closure ({a, a ^ k * b} : Set G) :=
        mul_mem (zpow_mem (Subgroup.subset_closure (by simp)) (-k))
          (Subgroup.subset_closure (by simp))
      rwa [← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul] at hmem

private lemma zpow_mul_notMem_zpowers {a b : G} (hb : b ∉ Subgroup.zpowers a) (k : ℤ) :
    a ^ k * b ∉ Subgroup.zpowers a := fun h ↦ by
  have h1 := mul_mem (zpow_mem (Subgroup.mem_zpowers a) (-k)) h
  rw [← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul] at h1
  exact hb h1

private lemma conj_zpow_mul {a b : G} {r : ℤ} (hconj : b * a * b⁻¹ = a ^ r) (k : ℤ) :
    (a ^ k * b) * a * (a ^ k * b)⁻¹ = a ^ r := by
  calc (a ^ k * b) * a * (a ^ k * b)⁻¹ = a ^ k * (b * a * b⁻¹) * (a ^ k)⁻¹ := by group
    _ = a ^ k * a ^ r * a ^ (-k) := by rw [hconj, zpow_neg]
    _ = a ^ (k + r + -k) := by rw [← zpow_add, ← zpow_add]
    _ = a ^ r := by congr 1; ring

private lemma zpow_mul_sq {a b : G} {r : ℤ} (hconj : b * a * b⁻¹ = a ^ r) (k : ℤ) :
    (a ^ k * b) ^ 2 = a ^ ((1 + r) * k) * b ^ 2 := by
  have hbk : b * a ^ k * b⁻¹ = a ^ (r * k) := by
    simpa only [MulAut.conj_apply, hconj, ← zpow_mul] using map_zpow (MulAut.conj b) a k
  calc (a ^ k * b) ^ 2 = a ^ k * (b * a ^ k * b⁻¹) * b ^ 2 := by rw [sq, sq]; group
    _ = a ^ k * a ^ (r * k) * b ^ 2 := by rw [hbk]
    _ = a ^ ((1 + r) * k) * b ^ 2 := by rw [← zpow_add]; congr 2; ring

private lemma cast_zpow_eq {m : ℕ} {a : G} (hord : orderOf a = m) (c : ZMod m) (z : ℤ)
    (hcz : (z : ZMod m) = c) : a ^ (ZMod.cast c : ℤ) = a ^ z := by
  rw [zpow_eq_zpow_iff_modEq, hord, ← ZMod.intCast_eq_intCast_iff, ZMod.intCast_zmod_cast, hcz]

private lemma sq_eq_one_or_half_pow {n : ℕ} (hn : 3 ≤ n) {a b : G}
    (hord : orderOf a = 2 ^ (n - 1)) {s : ℤ} (hs : a ^ s = b ^ 2)
    (h2s : (2 : ZMod (2 ^ (n - 1))) * (s : ZMod (2 ^ (n - 1))) = 0) :
    b ^ 2 = 1 ∨ b ^ 2 = a ^ (2 ^ (n - 2)) := by
  have h2pow : (2 ^ (n - 1) : ℕ) = 2 * 2 ^ (n - 2) := by rw [← pow_succ']; congr 1; omega
  have hdvd : ((2 ^ (n - 2) : ℕ) : ℤ) ∣ s := by
    have hdvd2 : ((2 ^ (n - 1) : ℕ) : ℤ) ∣ 2 * s := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact h2s
    rw [h2pow, Nat.cast_mul, Nat.cast_ofNat] at hdvd2
    exact (mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)).mp hdvd2
  obtain ⟨q, rfl⟩ := hdvd
  rcases Int.even_or_odd q with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · left
    rw [← hs, show ((2 ^ (n - 2) : ℕ) : ℤ) * (r + r) = ((2 ^ (n - 1) : ℕ) : ℤ) * r by
      rw [h2pow]; push_cast; ring, zpow_mul, zpow_natCast, ← hord, pow_orderOf_eq_one, one_zpow]
  · right
    rw [← hs, show ((2 ^ (n - 2) : ℕ) : ℤ) * (2 * r + 1) =
      ((2 ^ (n - 1) : ℕ) : ℤ) * r + ((2 ^ (n - 2) : ℕ) : ℤ) by rw [h2pow]; push_cast; ring,
      zpow_add, zpow_mul, zpow_natCast, ← hord, pow_orderOf_eq_one, one_zpow, one_mul,
      zpow_natCast]

end Helpers

section Recognition

variable {G : Type*} [Group G]

/-- **Abelian recognition**: if $G$ is a non-cyclic group of order $2^n$ ($n \ge 2$) generated by
commuting elements $a, b$ with $\mathrm{ord}(a) = 2^{n-1}$, $b \notin \langle a \rangle$, and
$b^2 \in \langle a \rangle$, then
$G \simeq* (\mathbb{Z}/2\mathbb{Z}) \times (\mathbb{Z}/2^{n-1}\mathbb{Z})$. -/
theorem nonempty_mulEquiv_prod_two_pow {n : ℕ} (hn : 2 ≤ n) (hcard : Nat.card G = 2 ^ n)
    (hnc : ¬ IsCyclic G) {a b : G} (hord : orderOf a = 2 ^ (n - 1))
    (hb_notMem : b ∉ Subgroup.zpowers a) (hb_sq : b ^ 2 ∈ Subgroup.zpowers a)
    (hgen : Subgroup.closure ({a, b} : Set G) = ⊤) (hcomm : b * a = a * b) :
    Nonempty (G ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ (n - 1)))) := by
  obtain ⟨s, hs⟩ := Subgroup.mem_zpowers_iff.mp hb_sq
  obtain ⟨t, rfl⟩ := even_exponent_of_sq_eq_zpow hn hcard hnc hord hs.symm
  have hconj : b * a * b⁻¹ = a ^ (1 : ℤ) := by rw [hcomm, mul_inv_cancel_right, zpow_one]
  let b' : G := a ^ (-t) * b
  have hb'2 : b' ^ 2 = 1 := by
    dsimp only [b']; rw [zpow_mul_sq hconj (-t), ← hs, ← zpow_add,
      show (1 + 1) * -t + (t + t) = 0 by ring, zpow_zero]
  have hb'_conj : b' * a * b'⁻¹ = a ^ (ZMod.cast ((1 : (ZMod (2 ^ (n - 1)))ˣ) :
      ZMod (2 ^ (n - 1))) : ℤ) := by
    rw [conj_zpow_mul hconj (-t), Units.val_one]; exact (cast_zpow_eq hord 1 1 Int.cast_one).symm
  let e1 : SplitMetacyclicGroup (2 ^ (n - 1)) 2 1 (one_pow 2) ≃* G :=
    SplitMetacyclicGroup.liftMulEquivTwo hord hb'2 hb'_conj
      (zpow_mul_notMem_zpowers hb_notMem (-t)) ((closure_pair_zpow_mul_eq (-t)).trans hgen)
  have hact1 : SplitMetacyclicGroup.action (2 ^ (n - 1)) 2 1 (one_pow 2) = 1 := by
    ext y x; apply Multiplicative.toAdd.injective; simp
  let e2 : SplitMetacyclicGroup (2 ^ (n - 1)) 2 1 (one_pow 2) ≃*
      Multiplicative (ZMod (2 ^ (n - 1))) × Multiplicative (ZMod 2) :=
    { toFun := fun g ↦ (g.left, g.right), invFun := fun p ↦ ⟨p.1, p.2⟩,
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl,
      map_mul' := fun x y ↦ Prod.ext (by simp [SemidirectProduct.mul_left, hact1]) rfl }
  exact ⟨(e1.symm.trans e2).trans MulEquiv.prodComm⟩

section DihedralRec
variable {n : ℕ} {a b : G} (hord : orderOf a = 2 ^ (n - 1)) (hb2 : b ^ 2 = 1)
  (hconj : b * a * b⁻¹ = a⁻¹) (hb_notMem : b ∉ Subgroup.zpowers a)
  (hgen : Subgroup.closure ({a, b} : Set G) = ⊤)

/-- **Dihedral recognition**: if $a, b \in G$ generate $G$ with $\mathrm{ord}(a) = 2^{n-1}$,
$b^2 = 1$, $b a b^{-1} = a^{-1}$, and $b \notin \langle a \rangle$, then
$G \simeq* D_{2^{n-1}}$. -/
noncomputable def mulEquivDihedralTwoPow : G ≃* DihedralGroup (2 ^ (n - 1)) :=
  have hbb : b * b = 1 := by rwa [← sq]
  have hba_sq : (b * a) * (b * a) = 1 := by
    rw [inv_eq_of_mul_eq_one_right hbb] at hconj
    calc (b * a) * (b * a) = (b * a * b) * a := by group
      _ = 1 := by rw [hconj, inv_mul_cancel]
  have hb1 : b ≠ 1 := fun h ↦ hb_notMem (h ▸ one_mem _)
  have hba1 : b * a ≠ 1 := fun h ↦ hb_notMem (Subgroup.mem_zpowers_iff.mpr
    ⟨-1, by rw [zpow_neg_one]; exact (eq_inv_of_mul_eq_one_left h).symm⟩)
  have hord' : orderOf (b * (b * a)) = 2 ^ (n - 1) := by rw [← mul_assoc, hbb, one_mul, hord]
  have hgen' : Subgroup.closure ({b, b * a} : Set G) = ⊤ := by
    rw [← hgen]; refine le_antisymm ?_ ?_
    · rw [Subgroup.closure_le]; rintro _ (rfl | rfl)
      · exact Subgroup.subset_closure (by simp)
      · exact mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
    · rw [Subgroup.closure_le]
      have hb_m : b ∈ Subgroup.closure ({b, b * a} : Set G) := Subgroup.subset_closure (by simp)
      have hba_m : b * a ∈ Subgroup.closure ({b, b * a} : Set G) :=
        Subgroup.subset_closure (by simp)
      rintro g (hg | hg)
      · rw [hg]
        have hmem : b * (b * a) ∈ Subgroup.closure ({b, b * a} : Set G) := mul_mem hb_m hba_m
        rwa [← mul_assoc, hbb, one_mul] at hmem
      · rw [hg]; exact hb_m
  (TauCeti.dihedralGroupMulEquiv hbb hba_sq hb1 hba1 hord' hgen').symm

@[simp, grind =]
theorem mulEquivDihedralTwoPow_symm_r_one :
    (mulEquivDihedralTwoPow hord hb2 hconj hb_notMem hgen).symm (DihedralGroup.r 1) = a := by
  have hbb : b * b = 1 := by rwa [← sq]
  rw [mulEquivDihedralTwoPow, MulEquiv.symm_symm, TauCeti.dihedralGroupMulEquiv_apply,
    TauCeti.dihedralHom_r, ← mul_assoc, hbb, one_mul]
  exact (cast_zpow_eq hord 1 1 Int.cast_one).trans (zpow_one a)

@[simp, grind =]
theorem mulEquivDihedralTwoPow_symm_sr_zero :
    (mulEquivDihedralTwoPow hord hb2 hconj hb_notMem hgen).symm (DihedralGroup.sr 0) = b := by
  rw [mulEquivDihedralTwoPow, MulEquiv.symm_symm, TauCeti.dihedralGroupMulEquiv_apply,
    TauCeti.dihedralHom_sr, ZMod.cast_zero, zpow_zero, mul_one]
end DihedralRec

section QuaternionRec
variable {n : ℕ} (hn : 3 ≤ n) {a b : G} (hord : orderOf a = 2 ^ (n - 1))
  (hb2 : b ^ 2 = a ^ (2 ^ (n - 2))) (hconj : b * a * b⁻¹ = a⁻¹)
  (hb_notMem : b ∉ Subgroup.zpowers a) (hgen : Subgroup.closure ({a, b} : Set G) = ⊤)

/-- **Generalized quaternion recognition**: for $n \ge 3$, if $a, b \in G$ generate $G$ with
$\mathrm{ord}(a) = 2^{n-1}$, $b^2 = a^{2^{n-2}}$, $b a b^{-1} = a^{-1}$, and
$b \notin \langle a \rangle$, then $G \simeq* Q_{2^{n-2}}$. -/
noncomputable def mulEquivQuaternionTwoPow : G ≃* QuaternionGroup (2 ^ (n - 2)) :=
  (QuaternionGroup.liftMulEquiv (by rw [hord, ← pow_succ']; congr 1; omega)
    hb2 hconj hb_notMem hgen).symm

@[simp, grind =]
theorem mulEquivQuaternionTwoPow_symm_a_one :
    (mulEquivQuaternionTwoPow hn hord hb2 hconj hb_notMem hgen).symm (QuaternionGroup.a 1) = a := by
  rw [mulEquivQuaternionTwoPow, MulEquiv.symm_symm, QuaternionGroup.liftMulEquiv_apply,
    QuaternionGroup.liftHom_a_one]

@[simp, grind =]
theorem mulEquivQuaternionTwoPow_symm_xa_zero :
    (mulEquivQuaternionTwoPow hn hord hb2 hconj hb_notMem hgen).symm (QuaternionGroup.xa 0) = b :=
  by rw [mulEquivQuaternionTwoPow, MulEquiv.symm_symm, QuaternionGroup.liftMulEquiv_apply,
    QuaternionGroup.liftHom_xa_zero]
end QuaternionRec

section ModularRec
variable {n : ℕ} (hn : 4 ≤ n) {a b : G} (hord : orderOf a = 2 ^ (n - 1)) (hb2 : b ^ 2 = 1)
  (hconj : b * a * b⁻¹ = a ^ (2 ^ (n - 2) + 1)) (hb_notMem : b ∉ Subgroup.zpowers a)
  (hgen : Subgroup.closure ({a, b} : Set G) = ⊤)

/-- **Modular $2$-group recognition (split form)**: for $n \ge 4$, if $a, b \in G$ generate $G$
with $\mathrm{ord}(a) = 2^{n-1}$, $b^2 = 1$, $b a b^{-1} = a^{2^{n-2} + 1}$, and
$b \notin \langle a \rangle$, then $G \simeq* \mathrm{Mod}_{2, n-3}$. -/
noncomputable def mulEquivModularTwoPow : G ≃* ModularMaximalCyclicGroup 2 (n - 3) :=
  have hord' : orderOf a = 2 ^ ((n - 3) + 2) := by rw [hord]; congr 1; omega
  have hconj' : b * a * b⁻¹ = a ^ (ZMod.cast ((ModularMaximalCyclicGroup.scaleUnit 2 (n - 3) :
      (ZMod (2 ^ ((n - 3) + 2)))ˣ) : ZMod (2 ^ ((n - 3) + 2))) : ℤ) := by
    rw [hconj, ← zpow_natCast]
    refine (cast_zpow_eq hord' _ _ ?_).symm
    rw [ModularMaximalCyclicGroup.val_scaleUnit, show n - 2 = (n - 3) + 1 by omega]
    push_cast; ring
  (SplitMetacyclicGroup.liftMulEquivTwo hord' hb2 hconj' hb_notMem hgen).symm

@[simp, grind =]
theorem mulEquivModularTwoPow_symm_a :
    (mulEquivModularTwoPow hn hord hb2 hconj hb_notMem hgen).symm
      (SplitMetacyclicGroup.a _ _ _ _) = a := by
  rw [mulEquivModularTwoPow, MulEquiv.symm_symm, SplitMetacyclicGroup.liftMulEquivTwo_apply,
    SplitMetacyclicGroup.liftHomTwo_a]

@[simp, grind =]
theorem mulEquivModularTwoPow_symm_s :
    (mulEquivModularTwoPow hn hord hb2 hconj hb_notMem hgen).symm
      (SplitMetacyclicGroup.s _ _ _ _) = b := by
  rw [mulEquivModularTwoPow, MulEquiv.symm_symm, SplitMetacyclicGroup.liftMulEquivTwo_apply,
    SplitMetacyclicGroup.liftHomTwo_s]
end ModularRec

/-- **Modular $2$-group recognition (general squaring)**: for $n \ge 4$, adjusting $b$ produces an
involution outside $\langle a \rangle$ and $G \simeq* \mathrm{Mod}_{2, n-3}$. -/
theorem nonempty_mulEquiv_modular_two_pow {n : ℕ} (hn : 4 ≤ n) (hcard : Nat.card G = 2 ^ n)
    (hnc : ¬ IsCyclic G) {a b : G} (hord : orderOf a = 2 ^ (n - 1))
    (hb_notMem : b ∉ Subgroup.zpowers a) (hb_sq : b ^ 2 ∈ Subgroup.zpowers a)
    (hgen : Subgroup.closure ({a, b} : Set G) = ⊤)
    (hconj : b * a * b⁻¹ = a ^ (2 ^ (n - 2) + 1)) :
    Nonempty (G ≃* ModularMaximalCyclicGroup 2 (n - 3)) := by
  obtain ⟨s, hs⟩ := Subgroup.mem_zpowers_iff.mp hb_sq
  obtain ⟨t, rfl⟩ := even_exponent_of_sq_eq_zpow (by omega) hcard hnc hord hs.symm
  have hunit : IsUnit ((2 : ZMod (2 ^ (n - 1))) ^ (n - 3) + 1) := by
    rw [show (2 : ZMod (2 ^ (n - 1))) ^ (n - 3) = 2 * (2 : ZMod (2 ^ (n - 1))) ^ (n - 4) by
      rw [← pow_succ']; congr 1; omega]
    exact ZMod.isUnit_two_mul_add isUnit_one
  obtain ⟨w, hw⟩ := hunit
  let j : ZMod (2 ^ (n - 1)) := -(t : ZMod (2 ^ (n - 1))) *
    ((w⁻¹ : (ZMod (2 ^ (n - 1)))ˣ) : ZMod (2 ^ (n - 1)))
  let k : ℤ := ZMod.cast j
  have hconjZ : b * a * b⁻¹ = a ^ ((2 ^ (n - 2) + 1 : ℕ) : ℤ) := by rw [zpow_natCast]; exact hconj
  have hb'2 : (a ^ k * b) ^ 2 = 1 := by
    rw [zpow_mul_sq hconjZ k, ← hs, ← zpow_add, ← zpow_zero a, zpow_eq_zpow_iff_modEq, hord,
      ← ZMod.intCast_eq_intCast_iff, Int.cast_zero]; push_cast
    rw [show (k : ZMod (2 ^ (n - 1))) = j from ZMod.intCast_zmod_cast j,
      show (1 + ((2 : ZMod (2 ^ (n - 1))) ^ (n - 2) + 1)) =
        2 * ((2 : ZMod (2 ^ (n - 1))) ^ (n - 3) + 1) by
          rw [show (2 : ZMod (2 ^ (n - 1))) ^ (n - 2) =
            2 * (2 : ZMod (2 ^ (n - 1))) ^ (n - 3) by rw [← pow_succ']; congr 1; omega]; ring,
      ← hw]
    have hwinv : (w : ZMod (2 ^ (n - 1))) *
        ((w⁻¹ : (ZMod (2 ^ (n - 1)))ˣ) : ZMod (2 ^ (n - 1))) = 1 := Units.mul_inv w
    dsimp only [j]; linear_combination -(2 * (t : ZMod (2 ^ (n - 1)))) * hwinv
  exact ⟨mulEquivModularTwoPow hn hord hb'2 (by rw [conj_zpow_mul hconjZ k, zpow_natCast])
    (zpow_mul_notMem_zpowers hb_notMem k) ((closure_pair_zpow_mul_eq k).trans hgen)⟩

section SemidihedralRec
variable {n : ℕ} (hn : 4 ≤ n) {a b : G} (hord : orderOf a = 2 ^ (n - 1)) (hb2 : b ^ 2 = 1)
  (hconj : b * a * b⁻¹ = a ^ (2 ^ (n - 2) - 1)) (hb_notMem : b ∉ Subgroup.zpowers a)
  (hgen : Subgroup.closure ({a, b} : Set G) = ⊤)

/-- **Semidihedral $2$-group recognition (split form)**: for $n \ge 4$, if $a, b \in G$ generate
$G$ with $\mathrm{ord}(a) = 2^{n-1}$, $b^2 = 1$, $b a b^{-1} = a^{2^{n-2} - 1}$, and
$b \notin \langle a \rangle$, then $G \simeq* SD_{n-4}$. -/
noncomputable def mulEquivSemidihedralTwoPow : G ≃* SemidihedralGroup (n - 4) :=
  have hord' : orderOf a = 2 ^ ((n - 4) + 3) := by rw [hord]; congr 1; omega
  have hconj' : b * a * b⁻¹ = a ^ (ZMod.cast ((SemidihedralGroup.scaleUnit (n - 4) :
      (ZMod (2 ^ ((n - 4) + 3)))ˣ) : ZMod (2 ^ ((n - 4) + 3))) : ℤ) := by
    rw [hconj, ← zpow_natCast]
    refine (cast_zpow_eq hord' _ _ ?_).symm
    rw [SemidihedralGroup.val_scaleUnit, show n - 2 = (n - 4) + 2 by omega, Int.cast_natCast,
      Nat.cast_sub (Nat.one_le_pow _ _ (by decide))]
    push_cast; rfl
  (SplitMetacyclicGroup.liftMulEquivTwo hord' hb2 hconj' hb_notMem hgen).symm

@[simp, grind =]
theorem mulEquivSemidihedralTwoPow_symm_a :
    (mulEquivSemidihedralTwoPow hn hord hb2 hconj hb_notMem hgen).symm
      (SplitMetacyclicGroup.a _ _ _ _) = a := by
  rw [mulEquivSemidihedralTwoPow, MulEquiv.symm_symm, SplitMetacyclicGroup.liftMulEquivTwo_apply,
    SplitMetacyclicGroup.liftHomTwo_a]

@[simp, grind =]
theorem mulEquivSemidihedralTwoPow_symm_s :
    (mulEquivSemidihedralTwoPow hn hord hb2 hconj hb_notMem hgen).symm
      (SplitMetacyclicGroup.s _ _ _ _) = b := by
  rw [mulEquivSemidihedralTwoPow, MulEquiv.symm_symm, SplitMetacyclicGroup.liftMulEquivTwo_apply,
    SplitMetacyclicGroup.liftHomTwo_s]
end SemidihedralRec

/-- **Semidihedral $2$-group recognition (general squaring)**: for $n \ge 4$, $b^2 \in \{1,
a^{2^{n-2}}\}$ and replacing $b$ by $a b$ when necessary yields $G \simeq* SD_{n-4}$. -/
theorem nonempty_mulEquiv_semidihedral_two_pow {n : ℕ} (hn : 4 ≤ n) {a b : G}
    (hord : orderOf a = 2 ^ (n - 1)) (hb_notMem : b ∉ Subgroup.zpowers a)
    (hb_sq : b ^ 2 ∈ Subgroup.zpowers a) (hgen : Subgroup.closure ({a, b} : Set G) = ⊤)
    (hconj : b * a * b⁻¹ = a ^ (2 ^ (n - 2) - 1)) :
    Nonempty (G ≃* SemidihedralGroup (n - 4)) := by
  obtain ⟨s, hs⟩ := Subgroup.mem_zpowers_iff.mp hb_sq
  have h1le : 1 ≤ 2 ^ (n - 2) := Nat.one_le_pow _ _ (by decide)
  have hconjZ : b * a * b⁻¹ = a ^ ((2 ^ (n - 2) - 1 : ℕ) : ℤ) := by rw [zpow_natCast]; exact hconj
  have hconj_s : a ^ (((2 ^ (n - 2) - 1 : ℕ) : ℤ) * s) = a ^ s := by
    have h := map_zpow (MulAut.conj b) a s
    simp only [MulAut.conj_apply, hconjZ, ← zpow_mul] at h
    exact h.symm.trans (by rw [hs]; group)
  rw [zpow_eq_zpow_iff_modEq, hord, ← ZMod.intCast_eq_intCast_iff] at hconj_s
  have h2s : (2 : ZMod (2 ^ (n - 1))) * (s : ZMod (2 ^ (n - 1))) = 0 := by
    have hsub : ((2 : ZMod (2 ^ (n - 1))) ^ (n - 3) - 1) *
        (2 * (s : ZMod (2 ^ (n - 1)))) = 0 := by
      rw [Int.cast_mul, Int.cast_natCast, Nat.cast_sub h1le] at hconj_s
      push_cast at hconj_s
      rw [show (2 : ZMod (2 ^ (n - 1))) ^ (n - 2) = (2 : ZMod (2 ^ (n - 1))) ^ (n - 3) * 2 by
        rw [← pow_succ]; congr 1; omega] at hconj_s
      linear_combination hconj_s
    have hunit : IsUnit ((2 : ZMod (2 ^ (n - 1))) ^ (n - 3) - 1) := by
      rw [show (2 : ZMod (2 ^ (n - 1))) ^ (n - 3) = 2 * (2 : ZMod (2 ^ (n - 1))) ^ (n - 4) by
        rw [← pow_succ']; congr 1; omega, sub_eq_add_neg]
      exact ZMod.isUnit_two_mul_add isUnit_one.neg
    exact hunit.mul_right_eq_zero.mp hsub
  rcases sq_eq_one_or_half_pow (by omega) hord hs h2s with hb2 | hb2
  · exact ⟨mulEquivSemidihedralTwoPow hn hord hb2 hconj hb_notMem hgen⟩
  · have h2pow : (2 ^ (n - 1) : ℕ) = 2 * 2 ^ (n - 2) := by rw [← pow_succ']; congr 1; omega
    have hb'2 : (a ^ (1 : ℤ) * b) ^ 2 = 1 := by
      rw [zpow_mul_sq hconjZ 1, hb2, mul_one,
        show (1 : ℤ) + ((2 ^ (n - 2) - 1 : ℕ) : ℤ) = ((2 ^ (n - 2) : ℕ) : ℤ) by omega,
        zpow_natCast, ← pow_add, ← two_mul, ← h2pow, ← hord, pow_orderOf_eq_one]
    exact ⟨mulEquivSemidihedralTwoPow hn hord hb'2
      (by rw [conj_zpow_mul hconjZ 1, zpow_natCast])
      (zpow_mul_notMem_zpowers hb_notMem 1) ((closure_pair_zpow_mul_eq 1).trans hgen)⟩

end Recognition

/-! ### 4. Suzuki's Classification of Finite $2$-Groups with a Cyclic Maximal Subgroup -/

section Classification

variable {G : Type*} [Group G]

private lemma sq_eq_one_cases {n : ℕ} (hn : 2 ≤ n) (r : ZMod (2 ^ (n - 1))) (hr : r ^ 2 = 1) :
    r = 1 ∨ (3 ≤ n ∧ r = -1) ∨
      (4 ≤ n ∧ r = (2 : ZMod (2 ^ (n - 1))) ^ (n - 2) + 1) ∨
      (4 ≤ n ∧ r = (2 : ZMod (2 ^ (n - 1))) ^ (n - 2) - 1) := by
  by_cases h2 : n = 2
  · subst h2; exact Or.inl ((ZMod.sq_eq_one_two_iff r).mp hr)
  · by_cases h3 : n = 3
    · subst h3
      rcases (ZMod.sq_eq_one_four_iff r).mp hr with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨le_rfl, rfl⟩)
    · have hn4 : 4 ≤ n := by omega
      rcases (ZMod.sq_eq_one_two_pow_iff (by omega : 3 ≤ n - 1) r).mp hr with
        rfl | rfl | hmod | hsd
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨by omega, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hn4, by rwa [show n - 1 - 1 = n - 2 by omega] at hmod⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hn4, by rwa [show n - 1 - 1 = n - 2 by omega] at hsd⟩))

/-- **Suzuki's classification of finite $2$-groups with a cyclic maximal subgroup**: every
non-cyclic group $G$ of order $2^n$ admitting a cyclic subgroup $A \le G$ of index $2$ is
isomorphic to one of $C_2 \times C_{2^{n-1}}$, $\mathrm{Mod}_{2, n-3}$ ($n \ge 4$),
$D_{2^{n-1}}$ ($n \ge 3$), $Q_{2^{n-2}}$ ($n \ge 3$), or $SD_{n-4}$ ($n \ge 4$). -/
theorem nonempty_mulEquiv_of_card_two_pow_of_index_eq_two {n : ℕ}
    (hcard : Nat.card G = 2 ^ n) (hnc : ¬ IsCyclic G) {A : Subgroup G} [IsCyclic A]
    (hA : A.index = 2) :
    Nonempty (G ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ (n - 1)))) ∨
      (4 ≤ n ∧ Nonempty (G ≃* ModularMaximalCyclicGroup 2 (n - 3))) ∨
      (3 ≤ n ∧ Nonempty (G ≃* DihedralGroup (2 ^ (n - 1)))) ∨
      (3 ≤ n ∧ Nonempty (G ≃* QuaternionGroup (2 ^ (n - 2)))) ∨
      (4 ≤ n ∧ Nonempty (G ≃* SemidihedralGroup (n - 4))) := by
  have hn2 : 2 ≤ n := two_le_of_card_two_pow_not_isCyclic hcard hnc
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  have : A.Normal := Subgroup.normal_of_index_eq_two hA
  have hcardA : Nat.card A = 2 ^ (n - 1) := by
    have hmul := A.card_mul_index
    rw [hA, hcard, show 2 ^ n = 2 ^ (n - 1) * 2 by rw [← pow_succ]; congr 1; omega] at hmul
    omega
  obtain ⟨a₀, ha₀⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic A)
  let a : G := a₀.val
  have hA_eq : A = Subgroup.zpowers a := by
    ext g
    refine ⟨fun hg ↦ ?_, fun hg ↦ Subgroup.zpowers_le.mpr a₀.property hg⟩
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (ha₀.symm ▸ Subgroup.mem_top (⟨g, hg⟩ : A))
    exact Subgroup.mem_zpowers_iff.mpr ⟨k, congrArg Subtype.val hk⟩
  have hord : orderOf a = 2 ^ (n - 1) := by rw [← Nat.card_zpowers, ← hA_eq, hcardA]
  obtain ⟨b, hb_notA⟩ : ∃ b : G, b ∉ A := by
    by_contra hall; push Not at hall
    have htop : A = ⊤ := eq_top_iff.mpr fun x _ ↦ hall x
    rw [htop, Subgroup.index_top] at hA; omega
  have hb_notMem : b ∉ Subgroup.zpowers a := hA_eq ▸ hb_notA
  have hgen : Subgroup.closure ({a, b} : Set G) = ⊤ := by
    classical
    let K := Subgroup.closure ({a, b} : Set G)
    have hAK : A < K := lt_of_le_of_ne
      (by rw [hA_eq, Subgroup.zpowers_le]; exact Subgroup.subset_closure (by simp))
      (fun heq ↦ hb_notA (heq ▸ Subgroup.subset_closure (by simp)))
    have : Fintype G := Fintype.ofFinite G
    have hcard_lt : Nat.card A < Nat.card K := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Set.card_lt_card (SetLike.coe_ssubset_coe.mpr hAK)
    obtain ⟨k, hkn, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (hcard ▸ Subgroup.card_subgroup_dvd_card K)
    have hlt : n - 1 < k :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hk ▸ hcardA ▸ hcard_lt)
    exact Subgroup.eq_top_of_card_eq K (by rw [hk, show k = n by omega, hcard])
  have hb_sq : b ^ 2 ∈ Subgroup.zpowers a := by
    rw [← hA_eq]
    have : Fintype (G ⧸ A) := Fintype.ofFinite _
    have hq : (QuotientGroup.mk b : G ⧸ A) ^ 2 = 1 := by
      rw [← show Fintype.card (G ⧸ A) = 2 by
        rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hA]]
      exact pow_card_eq_one
    rwa [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hq
  obtain ⟨r₀, hr₀⟩ := Subgroup.mem_zpowers_iff.mp
    (hA_eq ▸ (inferInstance : A.Normal).conj_mem a (hA_eq ▸ Subgroup.mem_zpowers a) b)
  let r : ZMod (2 ^ (n - 1)) := r₀
  have hconj_r : b * a * b⁻¹ = a ^ (ZMod.cast r : ℤ) :=
    hr₀.symm.trans (cast_zpow_eq hord r r₀ rfl).symm
  have hr_sq : r ^ 2 = 1 := by
    have hcomm_b2 : b ^ 2 * a * (b ^ 2)⁻¹ = a := by
      obtain ⟨s, hs⟩ := Subgroup.mem_zpowers_iff.mp hb_sq; rw [← hs]; group
    have hconj2 : b ^ 2 * a * (b ^ 2)⁻¹ = a ^ ((r₀ : ℤ) ^ 2) := by
      rw [show b ^ 2 * a * (b ^ 2)⁻¹ = b * (b * a * b⁻¹) * b⁻¹ by rw [sq]; group, ← hr₀]
      simpa only [MulAut.conj_apply, ← hr₀, ← zpow_mul, ← sq] using map_zpow (MulAut.conj b) a r₀
    have hmod := hconj2.symm.trans hcomm_b2
    conv_rhs at hmod => rw [← zpow_one a]
    rw [zpow_eq_zpow_iff_modEq, hord, ← ZMod.intCast_eq_intCast_iff] at hmod
    simpa only [r, Int.cast_pow, Int.cast_one] using hmod
  rcases sq_eq_one_cases hn2 r hr_sq with hr1 | ⟨hn3, hrn1⟩ | ⟨hn4, hrmod⟩ | ⟨hn4, hrsd⟩
  · rw [hr1, cast_zpow_eq hord 1 1 Int.cast_one, zpow_one] at hconj_r
    exact Or.inl (nonempty_mulEquiv_prod_two_pow hn2 hcard hnc hord hb_notMem hb_sq hgen
      (mul_inv_eq_iff_eq_mul.mp hconj_r))
  · have hinv : b * a * b⁻¹ = a⁻¹ := by
      rw [hconj_r, hrn1, cast_zpow_eq hord (-1) (-1) (by simp), zpow_neg_one]
    obtain ⟨s, hs⟩ := Subgroup.mem_zpowers_iff.mp hb_sq
    have h2s : (2 : ZMod (2 ^ (n - 1))) * (s : ZMod (2 ^ (n - 1))) = 0 := by
      have hinv_s : a ^ (-s) = a ^ s := by
        have h := map_zpow (MulAut.conj b) a s
        simp only [MulAut.conj_apply, hinv, inv_zpow, ← zpow_neg] at h
        exact h.symm.trans (by rw [hs]; group)
      rw [zpow_eq_zpow_iff_modEq, hord, ← ZMod.intCast_eq_intCast_iff, Int.cast_neg] at hinv_s
      linear_combination -hinv_s
    rcases sq_eq_one_or_half_pow hn3 hord hs h2s with hb2 | hb2
    · exact Or.inr (Or.inr (Or.inl ⟨hn3, ⟨mulEquivDihedralTwoPow hord hb2 hinv hb_notMem hgen⟩⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hn3,
        ⟨mulEquivQuaternionTwoPow hn3 hord hb2 hinv hb_notMem hgen⟩⟩)))
  · have hconj_mod : b * a * b⁻¹ = a ^ (2 ^ (n - 2) + 1) := by
      rw [hconj_r, hrmod, cast_zpow_eq hord _ ((2 ^ (n - 2) + 1 : ℕ) : ℤ) (by push_cast; rfl),
        zpow_natCast]
    exact Or.inr (Or.inl ⟨hn4,
      nonempty_mulEquiv_modular_two_pow hn4 hcard hnc hord hb_notMem hb_sq hgen hconj_mod⟩)
  · have hconj_sd : b * a * b⁻¹ = a ^ (2 ^ (n - 2) - 1) := by
      rw [hconj_r, hrsd, cast_zpow_eq hord _ ((2 ^ (n - 2) - 1 : ℕ) : ℤ) (by
        rw [Int.cast_natCast, Nat.cast_sub (Nat.one_le_pow _ _ (by decide))]; push_cast; rfl),
        zpow_natCast]
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hn4,
      nonempty_mulEquiv_semidihedral_two_pow hn4 hord hb_notMem hb_sq hgen hconj_sd⟩)))

end Classification

/-! ### 5. Converse Existence Lemmas, Full Equivalence, and Concrete Witnesses -/

section ConverseAndWitnesses

/-- For $n \ge 2$, $C_2 \times C_{2^{n-1}}$ has order $2^n$, is non-cyclic, and admits an
index-$2$ cyclic subgroup. -/
theorem exists_isCyclic_index_eq_two_prod_two_pow {n : ℕ} (hn : 2 ≤ n) :
    Nat.card (Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ (n - 1)))) = 2 ^ n ∧
      ¬ IsCyclic (Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ (n - 1)))) ∧
      ∃ A : Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ (n - 1)))),
        IsCyclic A ∧ A.index = 2 := by
  have hcard :
      Nat.card (Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ (n - 1)))) = 2 ^ n := by
    rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod, Nat.card_zmod, ← pow_succ']
    congr 1; omega
  have hnc : ¬ IsCyclic (Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ (n - 1)))) := by
    rw [Group.isCyclic_prod_iff]; rintro ⟨-, -, hcop⟩
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod, Nat.card_zmod] at hcop
    have h2 : 2 ∣ Nat.gcd 2 (2 ^ (n - 1)) := Nat.dvd_gcd dvd_rfl (dvd_pow_self 2 (by omega))
    rw [hcop.gcd_eq_one] at h2; omega
  refine ⟨hcard, hnc, (MonoidHom.fst (Multiplicative (ZMod 2))
      (Multiplicative (ZMod (2 ^ (n - 1))))).ker, ?_, ?_⟩
  · let e : Multiplicative (ZMod (2 ^ (n - 1))) ≃*
        (MonoidHom.fst (Multiplicative (ZMod 2)) (Multiplicative (ZMod (2 ^ (n - 1))))).ker :=
      { toFun := fun y ↦ ⟨(1, y), rfl⟩, invFun := fun x ↦ x.val.2, left_inv := fun _ ↦ rfl,
        right_inv := fun ⟨⟨_, _⟩, hx⟩ ↦ Subtype.ext (Prod.ext hx.symm rfl),
        map_mul' := fun _ _ ↦ Subtype.ext (Prod.ext (mul_one 1).symm rfl) }
    exact isCyclic_of_surjective e e.surjective
  · rw [Subgroup.index_eq_card]
    let e := QuotientGroup.quotientKerEquivOfRightInverse
      (MonoidHom.fst (Multiplicative (ZMod 2)) (Multiplicative (ZMod (2 ^ (n - 1)))))
      (fun x ↦ (x, 1)) (fun _ ↦ rfl)
    rw [Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- For $n \ge 4$, `ModularMaximalCyclicGroup 2 (n - 3)` has order $2^n$, is non-cyclic, and
admits an index-$2$ cyclic subgroup. -/
theorem exists_isCyclic_index_eq_two_modular {n : ℕ} (hn : 4 ≤ n) :
    Nat.card (ModularMaximalCyclicGroup 2 (n - 3)) = 2 ^ n ∧
      ¬ IsCyclic (ModularMaximalCyclicGroup 2 (n - 3)) ∧
      ∃ A : Subgroup (ModularMaximalCyclicGroup 2 (n - 3)), IsCyclic A ∧ A.index = 2 :=
  ⟨by rw [ModularMaximalCyclicGroup.nat_card]; congr 1; omega,
    fun h ↦ ModularMaximalCyclicGroup.not_isMulCommutative Nat.prime_two (n - 3) h.isMulCommutative,
    SplitMetacyclicGroup.baseSubgroup _ _ _ _, inferInstance,
    SplitMetacyclicGroup.index_baseSubgroup _ _ _ _⟩

/-- For $n \ge 3$, `DihedralGroup (2 ^ (n - 1))` has order $2^n$, is non-cyclic, and admits an
index-$2$ cyclic subgroup. -/
theorem exists_isCyclic_index_eq_two_dihedral {n : ℕ} (hn : 3 ≤ n) :
    Nat.card (DihedralGroup (2 ^ (n - 1))) = 2 ^ n ∧
      ¬ IsCyclic (DihedralGroup (2 ^ (n - 1))) ∧
      ∃ A : Subgroup (DihedralGroup (2 ^ (n - 1))), IsCyclic A ∧ A.index = 2 :=
  ⟨by rw [DihedralGroup.nat_card, ← pow_succ']; congr 1; omega,
    fun h ↦ (isMaximalClassPGroup_two_dihedralGroup_two_pow
      (by omega : 2 ≤ n - 1)).not_isMulCommutative h.isMulCommutative,
    TauCeti.dihedralRotations _, inferInstance, TauCeti.index_dihedralRotations _⟩

/-- For $n \ge 3$, `QuaternionGroup (2 ^ (n - 2))` has order $2^n$, is non-cyclic, and admits an
index-$2$ cyclic subgroup. -/
theorem exists_isCyclic_index_eq_two_quaternion {n : ℕ} (hn : 3 ≤ n) :
    Nat.card (QuaternionGroup (2 ^ (n - 2))) = 2 ^ n ∧
      ¬ IsCyclic (QuaternionGroup (2 ^ (n - 2))) ∧
      ∃ A : Subgroup (QuaternionGroup (2 ^ (n - 2))), IsCyclic A ∧ A.index = 2 :=
  ⟨by rw [QuaternionGroup.nat_card_two_pow]; congr 1; omega,
    fun h ↦ by
      have h1 := QuaternionGroup.isCyclic_iff.mp h
      have h2 : 2 ^ 1 ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega,
    TauCeti.quaternionRotations _, inferInstance, TauCeti.index_quaternionRotations _⟩

/-- For $n \ge 4$, `SemidihedralGroup (n - 4)` has order $2^n$, is non-cyclic, and admits an
index-$2$ cyclic subgroup. -/
theorem exists_isCyclic_index_eq_two_semidihedral {n : ℕ} (hn : 4 ≤ n) :
    Nat.card (SemidihedralGroup (n - 4)) = 2 ^ n ∧
      ¬ IsCyclic (SemidihedralGroup (n - 4)) ∧
      ∃ A : Subgroup (SemidihedralGroup (n - 4)), IsCyclic A ∧ A.index = 2 :=
  ⟨by rw [SemidihedralGroup.nat_card]; congr 1; omega,
    fun h ↦ SemidihedralGroup.not_isMulCommutative (n - 4) h.isMulCommutative,
    SplitMetacyclicGroup.baseSubgroup _ _ _ _, inferInstance,
    SplitMetacyclicGroup.index_baseSubgroup _ _ _ _⟩

private lemma transport_cyclic_maximal {G H : Type*} [Group G] [Group H] {n : ℕ} (e : G ≃* H)
    (hH : Nat.card H = 2 ^ n ∧ ¬ IsCyclic H ∧ ∃ A : Subgroup H, IsCyclic A ∧ A.index = 2) :
    Nat.card G = 2 ^ n ∧ ¬ IsCyclic G ∧ ∃ A : Subgroup G, IsCyclic A ∧ A.index = 2 := by
  rcases hH with ⟨hcard, hnc, A, _, hAidx⟩
  refine ⟨(Nat.card_congr e.toEquiv).trans hcard,
    fun _ ↦ hnc (isCyclic_of_surjective e e.surjective), A.comap e.toMonoidHom, ?_, ?_⟩
  · let eA : A.comap e.toMonoidHom ≃* A :=
      { toFun := fun x ↦ ⟨e x.val, x.property⟩, invFun :=
          fun y ↦ ⟨e.symm y.val, by simp [y.property]⟩,
        left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val),
        right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val),
        map_mul' := fun x y ↦ Subtype.ext (map_mul e x.val y.val) }
    exact isCyclic_of_surjective eA.symm eA.symm.surjective
  · rw [Subgroup.index_comap_of_surjective A e.surjective, hAidx]

/-- **Complete iff form of Suzuki's classification**: a group $G$ has order $2^n$, is non-cyclic,
and possesses a cyclic subgroup of index $2$ if and only if it belongs to one of the five canonical
families. -/
theorem card_two_pow_not_isCyclic_exists_index_two_iff {G : Type*} [Group G] {n : ℕ} :
    (Nat.card G = 2 ^ n ∧ ¬ IsCyclic G ∧ ∃ A : Subgroup G, IsCyclic A ∧ A.index = 2) ↔
      (2 ≤ n ∧ Nonempty (G ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ (n - 1))))) ∨
        (4 ≤ n ∧ Nonempty (G ≃* ModularMaximalCyclicGroup 2 (n - 3))) ∨
        (3 ≤ n ∧ Nonempty (G ≃* DihedralGroup (2 ^ (n - 1)))) ∨
        (3 ≤ n ∧ Nonempty (G ≃* QuaternionGroup (2 ^ (n - 2)))) ∨
        (4 ≤ n ∧ Nonempty (G ≃* SemidihedralGroup (n - 4))) := by
  constructor
  · rintro ⟨hcard, hnc, A, hAcyc, hAidx⟩
    rcases nonempty_mulEquiv_of_card_two_pow_of_index_eq_two hcard hnc hAidx with
      h | h | h | h | h
    · exact Or.inl ⟨two_le_of_card_two_pow_not_isCyclic hcard hnc, h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · rintro (⟨hn, ⟨e⟩⟩ | ⟨hn, ⟨e⟩⟩ | ⟨hn, ⟨e⟩⟩ | ⟨hn, ⟨e⟩⟩ | ⟨hn, ⟨e⟩⟩)
    · exact transport_cyclic_maximal e (exists_isCyclic_index_eq_two_prod_two_pow hn)
    · exact transport_cyclic_maximal e (exists_isCyclic_index_eq_two_modular hn)
    · exact transport_cyclic_maximal e (exists_isCyclic_index_eq_two_dihedral hn)
    · exact transport_cyclic_maximal e (exists_isCyclic_index_eq_two_quaternion hn)
    · exact transport_cyclic_maximal e (exists_isCyclic_index_eq_two_semidihedral hn)

/-- Concrete `[Nontrivial]` witness for the abelian branch ($n = 2$): $C_2 \times C_2$. -/
theorem witness_prod_two_two :
    Nontrivial (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ∧
      Nat.card (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) = 2 ^ 2 ∧
      ¬ IsCyclic (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ∧
      ∃ A : Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)),
        IsCyclic A ∧ A.index = 2 :=
  ⟨inferInstance, exists_isCyclic_index_eq_two_prod_two_pow (n := 2) le_rfl⟩

/-- Concrete `[Nontrivial]` witness for the dihedral branch ($n = 3$): `DihedralGroup 4`. -/
theorem witness_dihedral_four :
    Nontrivial (DihedralGroup 4) ∧ Nat.card (DihedralGroup 4) = 2 ^ 3 ∧
      ¬ IsCyclic (DihedralGroup 4) ∧
      ∃ A : Subgroup (DihedralGroup 4), IsCyclic A ∧ A.index = 2 :=
  ⟨inferInstance, exists_isCyclic_index_eq_two_dihedral (n := 3) le_rfl⟩

/-- Concrete `[Nontrivial]` witness for the quaternion branch ($n = 3$): `QuaternionGroup 2`. -/
theorem witness_quaternion_two :
    Nontrivial (QuaternionGroup 2) ∧ Nat.card (QuaternionGroup 2) = 2 ^ 3 ∧
      ¬ IsCyclic (QuaternionGroup 2) ∧
      ∃ A : Subgroup (QuaternionGroup 2), IsCyclic A ∧ A.index = 2 :=
  ⟨inferInstance, exists_isCyclic_index_eq_two_quaternion (n := 3) le_rfl⟩

private lemma nontrivial_splitMetacyclic_two {m : ℕ} {u : (ZMod m)ˣ} {hu : u ^ 2 = 1} :
    Nontrivial (SplitMetacyclicGroup m 2 u hu) :=
  ⟨⟨1, SplitMetacyclicGroup.s _ _ _ _, fun h ↦
    absurd (Multiplicative.ofAdd.injective (congrArg SemidirectProduct.right h :
      (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd 1)) (by decide)⟩⟩

/-- Concrete `[Nontrivial]` witness for the modular branch ($n = 4$):
`ModularMaximalCyclicGroup 2 1`. -/
theorem witness_modular_two_one :
    Nontrivial (ModularMaximalCyclicGroup 2 1) ∧
      Nat.card (ModularMaximalCyclicGroup 2 1) = 2 ^ 4 ∧
      ¬ IsCyclic (ModularMaximalCyclicGroup 2 1) ∧
      ∃ A : Subgroup (ModularMaximalCyclicGroup 2 1), IsCyclic A ∧ A.index = 2 :=
  ⟨nontrivial_splitMetacyclic_two, exists_isCyclic_index_eq_two_modular (n := 4) le_rfl⟩

/-- Concrete `[Nontrivial]` witness for the semidihedral branch ($n = 4$):
`SemidihedralGroup 0`. -/
theorem witness_semidihedral_zero :
    Nontrivial (SemidihedralGroup 0) ∧ Nat.card (SemidihedralGroup 0) = 2 ^ 4 ∧
      ¬ IsCyclic (SemidihedralGroup 0) ∧
      ∃ A : Subgroup (SemidihedralGroup 0), IsCyclic A ∧ A.index = 2 :=
  ⟨nontrivial_splitMetacyclic_two, exists_isCyclic_index_eq_two_semidihedral (n := 4) le_rfl⟩

/-- Negative separation witness ($n = 3$): $C_2 \times C_2 \times C_2$ has order $2^3$ and is
non-cyclic, yet possesses no cyclic subgroup of index $2$. -/
theorem not_exists_isCyclic_index_eq_two_elemAbelian8 :
    Nat.card (Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) = 2 ^ 3 ∧
      ¬ ∃ A : Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod 2) ×
          Multiplicative (ZMod 2)), IsCyclic A ∧ A.index = 2 := by
  have hcard : Nat.card (Multiplicative (ZMod 2) × Multiplicative (ZMod 2) ×
      Multiplicative (ZMod 2)) = 2 ^ 3 := by
    rw [Nat.card_prod, Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; norm_num
  refine ⟨hcard, ?_⟩
  rintro ⟨A, hAcyc, hAidx⟩
  have hcardA : Nat.card A = 4 := by
    have hmul := A.card_mul_index; rw [hAidx, hcard] at hmul; omega
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hAcyc
  have hord : orderOf g = 4 := by rw [← Nat.card_zpowers, hg, Subgroup.card_top, hcardA]
  have hg2 : g ^ 2 = 1 := by
    rcases g with ⟨⟨x, y, z⟩, _⟩
    apply Subtype.ext
    have h2 : ∀ u : Multiplicative (ZMod 2), u ^ 2 = 1 := by decide
    exact Prod.ext (h2 x) (Prod.ext (h2 y) (h2 z))
  have hdvd : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one hg2
  rw [hord] at hdvd; omega

end ConverseAndWitnesses

end IsPGroup

end
