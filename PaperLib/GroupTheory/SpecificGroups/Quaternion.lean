module

public import PaperLib.GroupTheory.PGroup.MaximalClass
public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.Metacyclic
public import Mathlib.GroupTheory.SpecificGroups.ZGroup
public import TauCeti.GroupTheory.SpecificGroups.Quaternion.Basic

import TauCeti.Data.ZMod.MulCastHom
import TauCeti.Data.ZMod.Two
import TauCeti.GroupTheory.SpecificGroups.KleinFour

/-!
# Dicyclic and Generalized Quaternion Groups

For $n \in \mathbb{N}$, `QuaternionGroup n` ($Q_n$) has presentation
$\langle a, x \mid a^{2n} = 1,\, x^2 = a^n,\, x a x^{-1} = a^{-1} \rangle$, elements `a i` and
`xa i` ($i \in \mathbb{Z}/(2n)\mathbb{Z}$), and index-$2$ cyclic rotation subgroup $A_n$
(`TauCeti.quaternionRotations n`). We prove universal recognition, unique involution, center and
dihedral quotient, lower central series, odd/even abelianization dichotomy, nilpotency,
maximal-class $2$-groups, and $Z$-group parity for all $n \in \mathbb{N}$.

## Main declarations

* `QuaternionGroup.nat_card`, `QuaternionGroup.card_quaternionRotations`, `QuaternionGroup.liftHom`,
  `QuaternionGroup.liftHom_unique`, `QuaternionGroup.range_liftHom`, `QuaternionGroup.liftMulEquiv`,
  `QuaternionGroup.nonempty_liftMulEquiv`.
* `QuaternionGroup.orderOf_eq_two_iff`, `QuaternionGroup.existsUnique_orderOf_eq_two`,
  `QuaternionGroup.natCard_sq_eq_one`, `QuaternionGroup.natCard_subgroup_eq_two_iff`,
  `QuaternionGroup.not_nonempty_mulEquiv_dihedralGroup`.
* `QuaternionGroup.commutative_iff`, `QuaternionGroup.isCyclic_iff`, `QuaternionGroup.center_zero`,
  `QuaternionGroup.center_one`, `QuaternionGroup.center_eq_zpowers_a`,
  `QuaternionGroup.natCard_center`, `QuaternionGroup.normal_zpowers_a_n`,
  `QuaternionGroup.toDihedralHom`, `QuaternionGroup.ker_toDihedralHom`,
  `QuaternionGroup.quotientZPowersAMulEquiv`, `QuaternionGroup.quotientCenterMulEquiv`.
* `QuaternionGroup.instIsMetacyclic`,
  `QuaternionGroup.commutator_eq_zpowers_a_two`,
  `QuaternionGroup.lowerCentralSeries_top_eq_zpowers_a_two_pow`,
  `QuaternionGroup.oddAbelianizationHom`, `QuaternionGroup.abelianizationOddMulEquiv`,
  `QuaternionGroup.evenAbelianizationHom`, `QuaternionGroup.abelianizationEvenMulEquiv`,
  `QuaternionGroup.isKleinFour_abelianization_of_even`, `QuaternionGroup.isNilpotent_iff`,
  `QuaternionGroup.nat_card_two_pow`, `QuaternionGroup.nilpotencyClass_two_pow`,
  `QuaternionGroup.isMaximalClassPGroup_two_pow`, `QuaternionGroup.isZGroup_iff`,
  `QuaternionGroup.not_isMaximalClassPGroup_two_one`, `QuaternionGroup.isZGroup_three`,
  `QuaternionGroup.not_isZGroup_two`.
-/

public section

open Subgroup
open scoped commutatorElement

namespace QuaternionGroup

/-! ### 1. Cardinality Helpers and Constructor Arithmetic -/

private lemma a_pow {n : ℕ} (i : ZMod (2 * n)) (k : ℕ) :
    (a i : QuaternionGroup n) ^ k = a (i * (k : ZMod (2 * n))) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, a_mul_a, Nat.cast_add, Nat.cast_one, mul_add, mul_one]

private lemma a_zpow {n : ℕ} (i : ZMod (2 * n)) (k : ℤ) :
    (a i : QuaternionGroup n) ^ k = a (i * (k : ZMod (2 * n))) := by
  cases k with
  | ofNat m => simp [a_pow]
  | negSucc m =>
    rw [zpow_negSucc, a_pow, TauCeti.inv_quaternionGroup_a]; congr 1; push_cast; ring

private lemma a_one_zpow {n : ℕ} (k : ℤ) :
    (a 1 : QuaternionGroup n) ^ k = a (k : ZMod (2 * n)) := by rw [a_zpow, one_mul]

private lemma two_mul_natCast_self (n : ℕ) : (2 : ZMod (2 * n)) * (n : ZMod (2 * n)) = 0 := by
  rw [show (2 : ZMod (2 * n)) * (n : ZMod (2 * n)) = ((2 * n : ℕ) : ZMod (2 * n)) by
    push_cast; ring, ZMod.natCast_self]

/-- For every $n \in \mathbb{N}$, the natural-number cardinality of `QuaternionGroup n` equals $4n$
(taking the value $0$ on the infinite group `QuaternionGroup 0`). -/
theorem nat_card (n : ℕ) : Nat.card (QuaternionGroup n) = 4 * n :=
  TauCeti.natCard_quaternionGroup n

/-- For every $n \in \mathbb{N}$, the cyclic rotation subgroup `TauCeti.quaternionRotations n` has
natural-number cardinality $2n$ (taking the value $0$ at $n = 0$). -/
theorem card_quaternionRotations (n : ℕ) : Nat.card (TauCeti.quaternionRotations n) = 2 * n :=
  TauCeti.natCard_quaternionRotations n

/-! ### 2. Universal Homomorphism and Recognition Isomorphism -/

section Recognition

variable {G : Type*} [Group G] {n : ℕ} {c x : G}

/-- **Universal homomorphism out of `QuaternionGroup n`**: given elements $c, x \in G$ satisfying
$c^{2n} = 1$, $x^2 = c^n$, and $x c x^{-1} = c^{-1}$, `liftHom hc hx hconj` is the unique group
homomorphism $Q_n \to G$ sending `a 1` to $c$ and `xa 0` to $x$. -/
def liftHom (hc : c ^ (2 * n) = 1) (hx : x ^ 2 = c ^ n) (hconj : x * c * x⁻¹ = c⁻¹) :
    QuaternionGroup n →* G :=
  let _ := hc
  TauCeti.quaternionHom hx hconj

/-- Evaluation of `QuaternionGroup.liftHom` on a rotation element `a i`. -/
@[simp, grind =]
theorem liftHom_a (hc : c ^ (2 * n) = 1) (hx : x ^ 2 = c ^ n) (hconj : x * c * x⁻¹ = c⁻¹)
    (i : ZMod (2 * n)) : liftHom hc hx hconj (a i) = c ^ (ZMod.cast i : ℤ) :=
  TauCeti.quaternionHom_a hx hconj i

/-- Evaluation of `QuaternionGroup.liftHom` on a non-rotation element `xa i`. -/
@[simp, grind =]
theorem liftHom_xa (hc : c ^ (2 * n) = 1) (hx : x ^ 2 = c ^ n) (hconj : x * c * x⁻¹ = c⁻¹)
    (i : ZMod (2 * n)) : liftHom hc hx hconj (xa i) = x * c ^ (ZMod.cast i : ℤ) :=
  TauCeti.quaternionHom_xa hx hconj i

/-- Evaluation of `QuaternionGroup.liftHom` on the rotation generator `a 1`. -/
@[grind =]
theorem liftHom_a_one (hc : c ^ (2 * n) = 1) (hx : x ^ 2 = c ^ n) (hconj : x * c * x⁻¹ = c⁻¹) :
    liftHom hc hx hconj (a 1) = c := by
  rw [liftHom_a]
  conv_rhs => rw [← zpow_one c]
  rw [zpow_eq_zpow_iff_modEq]
  apply Int.ModEq.of_dvd ((orderOf_dvd_of_pow_eq_one hc).natCast)
  rw [← ZMod.intCast_eq_intCast_iff, ZMod.intCast_zmod_cast, Int.cast_one]

/-- Evaluation of `QuaternionGroup.liftHom` on the generator `xa 0`. -/
@[grind =]
theorem liftHom_xa_zero (hc : c ^ (2 * n) = 1) (hx : x ^ 2 = c ^ n) (hconj : x * c * x⁻¹ = c⁻¹) :
    liftHom hc hx hconj (xa 0) = x := by simp [liftHom_xa]

/-- Two group homomorphisms out of `QuaternionGroup n` are equal if they agree on `a 1` and
`xa 0`. -/
theorem hom_ext {φ ψ : QuaternionGroup n →* G}
    (ha : φ (a 1) = ψ (a 1)) (hxa : φ (xa 0) = ψ (xa 0)) : φ = ψ := by
  ext g
  rcases g with i | i
  · rw [show a i = (a 1 : QuaternionGroup n) ^ (ZMod.cast i : ℤ) by
      rw [a_one_zpow, ZMod.intCast_zmod_cast], map_zpow, map_zpow, ha]
  · rw [show xa i = xa 0 * (a 1 : QuaternionGroup n) ^ (ZMod.cast i : ℤ) by
      rw [a_one_zpow, ZMod.intCast_zmod_cast, xa_mul_a, zero_add],
      map_mul, map_mul, map_zpow, map_zpow, ha, hxa]

/-- Uniqueness of `QuaternionGroup.liftHom`: any homomorphism $\varphi : Q_n \to G$ sending `a 1` to
$c$ and `xa 0` to $x$ equals `liftHom hc hx hconj`. -/
theorem liftHom_unique (hc : c ^ (2 * n) = 1) (hx : x ^ 2 = c ^ n) (hconj : x * c * x⁻¹ = c⁻¹)
    (φ : QuaternionGroup n →* G) (ha : φ (a 1) = c) (hxa : φ (xa 0) = x) :
    φ = liftHom hc hx hconj :=
  hom_ext (ha.trans (liftHom_a_one hc hx hconj).symm)
    (hxa.trans (liftHom_xa_zero hc hx hconj).symm)

/-- The image of `QuaternionGroup.liftHom` is the subgroup generated by $c$ and $x$. -/
theorem range_liftHom (hc : c ^ (2 * n) = 1) (hx : x ^ 2 = c ^ n) (hconj : x * c * x⁻¹ = c⁻¹) :
    (liftHom hc hx hconj).range = Subgroup.closure {c, x} :=
  TauCeti.range_quaternionHom hx hconj

/-- When $\mathrm{ord}(c) = 2n$ and $x \notin \langle c \rangle$, `QuaternionGroup.liftHom` is
injective. -/
theorem liftHom_injective (hord : orderOf c = 2 * n) (hx : x ^ 2 = c ^ n)
    (hconj : x * c * x⁻¹ = c⁻¹) (hx_notMem : x ∉ Subgroup.zpowers c) :
    Function.Injective (liftHom (hord ▸ pow_orderOf_eq_one c) hx hconj) :=
  let _ := hx_notMem
  TauCeti.quaternionHom_injective hx hconj hord

/-- **Recognition isomorphism for dicyclic and generalized quaternion groups**: if $c, x \in G$
satisfy $\mathrm{ord}(c) = 2n$, $x^2 = c^n$, $x c x^{-1} = c^{-1}$, $x \notin \langle c \rangle$,
and $\langle c, x \rangle = G$, then `liftHom` induces an explicit isomorphism
`QuaternionGroup n ≃* G`. -/
noncomputable def liftMulEquiv (hord : orderOf c = 2 * n) (hx : x ^ 2 = c ^ n)
    (hconj : x * c * x⁻¹ = c⁻¹) (hx_notMem : x ∉ Subgroup.zpowers c)
    (hgen : Subgroup.closure ({c, x} : Set G) = ⊤) : QuaternionGroup n ≃* G :=
  let _ := hx_notMem
  TauCeti.quaternionGroupMulEquiv hx hconj hord hgen

/-- Evaluation of `QuaternionGroup.liftMulEquiv` agrees with `QuaternionGroup.liftHom`. -/
@[simp, grind =]
theorem liftMulEquiv_apply (hord : orderOf c = 2 * n) (hx : x ^ 2 = c ^ n)
    (hconj : x * c * x⁻¹ = c⁻¹) (hx_notMem : x ∉ Subgroup.zpowers c)
    (hgen : Subgroup.closure ({c, x} : Set G) = ⊤) (g : QuaternionGroup n) :
    liftMulEquiv hord hx hconj hx_notMem hgen g =
      liftHom (hord ▸ pow_orderOf_eq_one c) hx hconj g :=
  TauCeti.quaternionGroupMulEquiv_apply hx hconj hord hgen g

/-- Existential recognition criterion: any group generated by $c, x$ with $\mathrm{ord}(c) = 2n$,
$x^2 = c^n$, $x c x^{-1} = c^{-1}$, and $x \notin \langle c \rangle$ is isomorphic to
`QuaternionGroup n`. -/
theorem nonempty_liftMulEquiv (hord : orderOf c = 2 * n) (hx : x ^ 2 = c ^ n)
    (hconj : x * c * x⁻¹ = c⁻¹) (hx_notMem : x ∉ Subgroup.zpowers c)
    (hgen : Subgroup.closure ({c, x} : Set G) = ⊤) : Nonempty (QuaternionGroup n ≃* G) :=
  let _ := hx_notMem
  TauCeti.nonempty_quaternionGroup_mulEquiv hx hconj hord hgen

end Recognition

/-! ### 3. Unique Involution and Non-Isomorphism with Dihedral Groups -/

section Involution

/-- For $n \neq 0$ and any $g \in Q_n$, $\mathrm{ord}(g) = 2$ if and only if $g = a_n$. -/
theorem orderOf_eq_two_iff {n : ℕ} (hn : n ≠ 0) {g : QuaternionGroup n} :
    orderOf g = 2 ↔ g = a n := by
  have : NeZero n := ⟨hn⟩
  exact TauCeti.orderOf_eq_two_quaternionGroup_iff

/-- For $n \neq 0$, `QuaternionGroup n` possesses a unique element of order $2$ (namely `a n`). -/
theorem existsUnique_orderOf_eq_two {n : ℕ} (hn : n ≠ 0) :
    ∃! g : QuaternionGroup n, orderOf g = 2 :=
  ⟨a n, (orderOf_eq_two_iff hn).mpr rfl, fun _ hg ↦ (orderOf_eq_two_iff hn).mp hg⟩

/-- For $n \neq 0$, `QuaternionGroup n` has exactly two solutions to $g^2 = 1$ ($1$ and $a_n$). -/
theorem natCard_sq_eq_one {n : ℕ} (hn : n ≠ 0) :
    Nat.card {g : QuaternionGroup n // g ^ 2 = 1} = 2 := by
  have : NeZero n := ⟨hn⟩
  let e : Bool ≃ {g : QuaternionGroup n // g ^ 2 = 1} :=
    { toFun := fun b ↦
        if b then ⟨a n, TauCeti.quaternionGroup_a_self_sq n⟩ else ⟨1, one_pow 2⟩
      invFun := fun x ↦ decide (x.val = a n)
      left_inv := fun b ↦ by cases b <;> simp [TauCeti.quaternionGroup_a_self_ne_one.symm]
      right_inv := fun ⟨g, hg⟩ ↦ by
        rcases TauCeti.sq_eq_one_quaternionGroup_iff.mp hg with rfl | rfl <;>
          simp [TauCeti.quaternionGroup_a_self_ne_one.symm] }
  rw [← Nat.card_congr e]; simp

/-- For $n \neq 0$, a subgroup $H \le Q_n$ has cardinality $2$ iff $H = \langle a_n \rangle$. -/
theorem natCard_subgroup_eq_two_iff {n : ℕ} (hn : n ≠ 0) {H : Subgroup (QuaternionGroup n)} :
    Nat.card H = 2 ↔ H = Subgroup.zpowers (a n) := by
  refine ⟨fun hcard ↦ ?_, fun hH ↦ by rw [hH, Nat.card_zpowers, (orderOf_eq_two_iff hn).mpr rfl]⟩
  have : Finite H := Nat.finite_of_card_ne_zero (by omega)
  have hcyc : IsCyclic H := @isCyclic_of_prime_card H _ 2 ⟨Nat.prime_two⟩ hcard
  obtain ⟨x, hx⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcyc
  have hord_val : orderOf (x : QuaternionGroup n) = 2 := by
    rw [Subgroup.orderOf_coe, ← Nat.card_zpowers, hx, Subgroup.card_top, hcard]
  have hle : Subgroup.zpowers (a n) ≤ H := by
    rw [Subgroup.zpowers_le, ← (orderOf_eq_two_iff hn).mp hord_val]; exact x.property
  refine (Subgroup.eq_of_le_of_card_ge hle ?_).symm
  rw [hcard, Nat.card_zpowers, (orderOf_eq_two_iff hn).mpr rfl]

/-- For $n \neq 0$, `QuaternionGroup n` is not isomorphic to `DihedralGroup (2 * n)` (in contrast
to `quaternionGroupZeroEquivDihedralGroupZero` at $n = 0$). -/
theorem not_nonempty_mulEquiv_dihedralGroup {n : ℕ} (hn : n ≠ 0) :
    ¬ Nonempty (QuaternionGroup n ≃* DihedralGroup (2 * n)) := by
  rintro ⟨e⟩
  have : NeZero (2 * n) := ⟨by omega⟩
  have hsr (i : ZMod (2 * n)) : e.symm (DihedralGroup.sr i) = a n :=
    (orderOf_eq_two_iff hn).mp (by rw [MulEquiv.orderOf_eq, DihedralGroup.orderOf_sr])
  have h01 : (0 : ZMod (2 * n)) = 1 :=
    DihedralGroup.sr.inj (e.symm.injective ((hsr 0).trans (hsr 1).symm))
  have hval := congrArg ZMod.val h01
  rw [ZMod.val_zero, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 * n)] at hval
  omega

end Involution

/-! ### 4. Commutativity, Cyclicity, Center, and Central Dihedral Quotient -/

section CenterQuotient

/-- `QuaternionGroup n` is commutative if and only if $n = 1$. -/
theorem commutative_iff {n : ℕ} : IsMulCommutative (QuaternionGroup n) ↔ n = 1 :=
  TauCeti.isMulCommutative_quaternionGroup_iff

/-- `QuaternionGroup n` is cyclic if and only if $n = 1$. -/
theorem isCyclic_iff {n : ℕ} : IsCyclic (QuaternionGroup n) ↔ n = 1 :=
  ⟨fun h ↦ commutative_iff.mp h.isMulCommutative, fun h ↦ h ▸ quaternionGroup_one_isCyclic⟩

/-- At $n = 0$, the center of `QuaternionGroup 0` is trivial. -/
theorem center_zero : Subgroup.center (QuaternionGroup 0) = ⊥ := by
  rw [TauCeti.center_quaternionGroup_eq_zpowers (by decide)]; simp

/-- At $n = 1$, the center of `QuaternionGroup 1` is the whole group. -/
theorem center_one : Subgroup.center (QuaternionGroup 1) = ⊤ := by
  have : IsMulCommutative (QuaternionGroup 1) := commutative_iff.mpr rfl
  exact Subgroup.center_eq_top

/-- For every $n \ge 2$, the center of `QuaternionGroup n` is generated by `a n`. -/
theorem center_eq_zpowers_a {n : ℕ} (hn : 2 ≤ n) :
    Subgroup.center (QuaternionGroup n) = Subgroup.zpowers (a n) :=
  TauCeti.center_quaternionGroup_eq_zpowers (by omega)

/-- For every $n \ge 2$, the center of `QuaternionGroup n` has cardinality $2$. -/
theorem natCard_center {n : ℕ} (hn : 2 ≤ n) :
    Nat.card (Subgroup.center (QuaternionGroup n)) = 2 := by
  have : NeZero n := ⟨by omega⟩
  exact TauCeti.natCard_center_quaternionGroup (by omega)

/-- Canonical quotient homomorphism $q_n : Q_n \to D_n$ reducing indices modulo $n$:
`a i ↦ r (i mod n)` and `xa i ↦ sr (i mod n)`. -/
def toDihedralHom (n : ℕ) : QuaternionGroup n →* DihedralGroup n where
  toFun
    | a i => DihedralGroup.r (ZMod.castHom (dvd_mul_left n 2) (ZMod n) i)
    | xa i => DihedralGroup.sr (ZMod.castHom (dvd_mul_left n 2) (ZMod n) i)
  map_one' := by rw [one_def]; simp
  map_mul' := by
    let π := ZMod.castHom (dvd_mul_left n 2) (ZMod n)
    have hπn : π (n : ZMod (2 * n)) = 0 := by simp [π]
    rintro (i | i) (j | j)
    · simp [map_add]
    · simp [map_sub]
    · simp [map_add]
    · simp only [xa_mul_xa, DihedralGroup.sr_mul_sr, DihedralGroup.r.injEq]
      change π ((n : ZMod (2 * n)) + j - i) = π j - π i
      rw [map_sub, map_add, hπn, zero_add]

/-- Evaluation of `QuaternionGroup.toDihedralHom` on a rotation `a i`. -/
@[simp, grind =]
theorem toDihedralHom_a (n : ℕ) (i : ZMod (2 * n)) :
    toDihedralHom n (a i) = DihedralGroup.r (ZMod.castHom (dvd_mul_left n 2) (ZMod n) i) := by rfl

/-- Evaluation of `QuaternionGroup.toDihedralHom` on a non-rotation `xa i`. -/
@[simp, grind =]
theorem toDihedralHom_xa (n : ℕ) (i : ZMod (2 * n)) :
    toDihedralHom n (xa i) = DihedralGroup.sr (ZMod.castHom (dvd_mul_left n 2) (ZMod n) i) := by
  rfl

private def toDihedralRightInv (n : ℕ) : DihedralGroup n → QuaternionGroup n
  | DihedralGroup.r j => a ((ZMod.cast j : ℤ) : ZMod (2 * n))
  | DihedralGroup.sr j => xa ((ZMod.cast j : ℤ) : ZMod (2 * n))

private lemma toDihedralRightInv_spec (n : ℕ) :
    Function.RightInverse (toDihedralRightInv n) (toDihedralHom n) := by
  rintro (j | j) <;> simp [toDihedralRightInv, toDihedralHom_a, toDihedralHom_xa]

/-- For every $n \in \mathbb{N}$, `QuaternionGroup.toDihedralHom n` is surjective. -/
theorem toDihedralHom_surjective (n : ℕ) : Function.Surjective (toDihedralHom n) :=
  (toDihedralRightInv_spec n).surjective

/-- For every $n \in \mathbb{N}$, the kernel of `QuaternionGroup.toDihedralHom n` is
$\langle a_n \rangle$. -/
theorem ker_toDihedralHom (n : ℕ) : (toDihedralHom n).ker = Subgroup.zpowers (a n) := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_zpowers_iff]
  rcases g with i | i
  · rw [toDihedralHom_a, DihedralGroup.one_def, DihedralGroup.r.injEq,
      ZMod.exact_mulCastHom_castHom n (rfl : 2 * n = 2 * n), Set.mem_range,
      ZMod.intCast_surjective.exists]
    exact exists_congr fun k ↦ by
      rw [ZMod.mulCastHom_intCast, a_zpow, a.injEq, mul_comm (k : ZMod (2 * n))]
  · rw [toDihedralHom_xa, DihedralGroup.one_def]
    exact ⟨fun h ↦ (nomatch h), fun ⟨_, hk⟩ ↦ by rw [a_zpow] at hk; nomatch hk⟩

/-- For every $n \in \mathbb{N}$, $\langle a_n \rangle$ is normal in `QuaternionGroup n`. -/
instance normal_zpowers_a_n (n : ℕ) : (Subgroup.zpowers (a n : QuaternionGroup n)).Normal := by
  rw [← ker_toDihedralHom n]; infer_instance

/-- For every $n \in \mathbb{N}$, the quotient $Q_n / \langle a_n \rangle$ is isomorphic to
`DihedralGroup n` via `toDihedralHom n`. -/
def quotientZPowersAMulEquiv (n : ℕ) :
    QuaternionGroup n ⧸ Subgroup.zpowers (a n) ≃* DihedralGroup n :=
  (QuotientGroup.quotientMulEquivOfEq (ker_toDihedralHom n).symm).trans
    (QuotientGroup.quotientKerEquivOfRightInverse (toDihedralHom n) (toDihedralRightInv n)
      (toDihedralRightInv_spec n))

/-- Evaluation of `QuaternionGroup.quotientZPowersAMulEquiv` on a coset `QuotientGroup.mk g`. -/
@[simp, grind =]
theorem quotientZPowersAMulEquiv_mk (n : ℕ) (g : QuaternionGroup n) :
    quotientZPowersAMulEquiv n (QuotientGroup.mk g) = toDihedralHom n g := by
  simp [quotientZPowersAMulEquiv]

/-- For every $n \ge 2$, the central quotient $Q_n / Z(Q_n)$ is isomorphic to `DihedralGroup n`. -/
def quotientCenterMulEquiv {n : ℕ} (hn : 2 ≤ n) :
    QuaternionGroup n ⧸ Subgroup.center (QuaternionGroup n) ≃* DihedralGroup n :=
  (QuotientGroup.quotientMulEquivOfEq (center_eq_zpowers_a hn)).trans (quotientZPowersAMulEquiv n)

/-- Evaluation of `QuaternionGroup.quotientCenterMulEquiv` on a coset `QuotientGroup.mk g`. -/
@[simp, grind =]
theorem quotientCenterMulEquiv_mk {n : ℕ} (hn : 2 ≤ n) (g : QuaternionGroup n) :
    quotientCenterMulEquiv hn (QuotientGroup.mk g) = toDihedralHom n g := by
  simp [quotientCenterMulEquiv]

end CenterQuotient

/-! ### 5. Metacyclicity, Solvability, Derived Subgroup, and Lower Central Series -/

section DerivedAndLowerCentral

private lemma a_mul_mem_zpowers_a {n : ℕ} (c t : ZMod (2 * n)) :
    a (c * t) ∈ Subgroup.zpowers (a c : QuaternionGroup n) :=
  Subgroup.mem_zpowers_iff.mpr ⟨ZMod.cast t, by rw [a_zpow, ZMod.intCast_zmod_cast]⟩

private lemma commutatorElement_xa_a {n : ℕ} (i j : ZMod (2 * n)) :
    ⁅(xa i : QuaternionGroup n), a j⁆ = a (2 * (-j)) := by
  simp only [commutatorElement_def, TauCeti.inv_quaternionGroup_xa, TauCeti.inv_quaternionGroup_a,
    xa_mul_a, xa_mul_xa, a_mul_a, a.injEq]
  calc (n : ZMod (2 * n)) + ((n : ZMod (2 * n)) + i) - (i + j) + -j
      = 2 * (n : ZMod (2 * n)) + 2 * (-j) := by ring
    _ = 2 * (-j) := by rw [two_mul_natCast_self, zero_add]

private lemma commutatorElement_xa_xa {n : ℕ} (i j : ZMod (2 * n)) :
    ⁅(xa i : QuaternionGroup n), xa j⁆ = a (2 * (j - i)) := by
  simp only [commutatorElement_def, TauCeti.inv_quaternionGroup_xa, xa_mul_xa, a_mul_xa, a.injEq]
  calc (n : ZMod (2 * n)) + ((n : ZMod (2 * n)) + j) -
        ((n : ZMod (2 * n)) + i - ((n : ZMod (2 * n)) + j - i))
      = 2 * (n : ZMod (2 * n)) + 2 * (j - i) := by ring
    _ = 2 * (j - i) := by rw [two_mul_natCast_self, zero_add]

/-- Every dicyclic / generalized quaternion group `QuaternionGroup n` ($n \in \mathbb{N}$) is
metacyclic, as an extension of $\mathbb{Z}/2\mathbb{Z}$ by `TauCeti.quaternionRotations n`. -/
instance instIsMetacyclic (n : ℕ) : Group.IsMetacyclic (QuaternionGroup n) := by
  refine Group.IsMetacyclic.of_ker_le_range
    (TauCeti.quaternionRotations n).subtype (TauCeti.quaternionCosetParity n) (fun g hg ↦ ?_)
  rcases g with i | i
  · exact ⟨⟨a i, TauCeti.a_mem_quaternionRotations i⟩, rfl⟩
  · rw [MonoidHom.mem_ker, TauCeti.quaternionCosetParity_xa] at hg
    exact absurd (Multiplicative.ofAdd.injective hg) (by decide)

private lemma commutator_zpowers_a_top {n : ℕ} (c : ZMod (2 * n)) :
    ⁅Subgroup.zpowers (a c : QuaternionGroup n), (⊤ : Subgroup (QuaternionGroup n))⁆ =
      Subgroup.zpowers (a (2 * c)) := by
  refine le_antisymm (Subgroup.commutator_le.mpr fun x hx y _ ↦ ?_) (Subgroup.zpowers_le.mpr ?_)
  · obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    rw [a_zpow]
    rcases y with j | j
    · rw [show ⁅(a (c * (z : ZMod (2 * n))) : QuaternionGroup n), a j⁆ = 1 by
        simp only [commutatorElement_def, TauCeti.inv_quaternionGroup_a, a_mul_a, one_def,
          a.injEq]
        ring]
      exact one_mem _
    · rw [TauCeti.commutatorElement_quaternionGroup_a_xa,
        show 2 * (c * (z : ZMod (2 * n))) = (2 * c) * z by ring]
      exact a_mul_mem_zpowers_a (2 * c) (z : ZMod (2 * n))
  · rw [← TauCeti.commutatorElement_quaternionGroup_a_xa c (0 : ZMod (2 * n))]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_zpowers _) (Subgroup.mem_top _)

/-- For every $n \in \mathbb{N}$ (including $n = 0$), $[Q_n, Q_n] = \langle a_2 \rangle$. -/
theorem commutator_eq_zpowers_a_two (n : ℕ) :
    commutator (QuaternionGroup n) = Subgroup.zpowers (a 2) := by
  refine le_antisymm (Subgroup.commutator_le.mpr fun x _ y _ ↦ ?_) (Subgroup.zpowers_le.mpr ?_)
  · rcases x with i | i <;> rcases y with j | j
    · rw [show ⁅(a i : QuaternionGroup n), a j⁆ = a (2 * 0) by
        simp only [commutatorElement_def, TauCeti.inv_quaternionGroup_a, a_mul_a, a.injEq]; ring]
      exact a_mul_mem_zpowers_a 2 0
    · exact TauCeti.commutatorElement_quaternionGroup_a_xa i j ▸ a_mul_mem_zpowers_a 2 i
    · exact commutatorElement_xa_a i j ▸ a_mul_mem_zpowers_a 2 (-j)
    · exact commutatorElement_xa_xa i j ▸ a_mul_mem_zpowers_a 2 (j - i)
  · rw [show (a 2 : QuaternionGroup n) = ⁅a 1, xa (0 : ZMod (2 * n))⁆ by
      rw [TauCeti.commutatorElement_quaternionGroup_a_xa, mul_one]]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- For every $n \in \mathbb{N}$ and $k \ge 1$, the $k$-th term of the lower central series of
`QuaternionGroup n` is generated by `a ((2 : ZMod (2 * n)) ^ k)`. -/
theorem lowerCentralSeries_top_eq_zpowers_a_two_pow {n k : ℕ} (hk : 1 ≤ k) :
    lowerCentralSeries (⊤ : Subgroup (QuaternionGroup n)) k =
      Subgroup.zpowers (a ((2 : ZMod (2 * n)) ^ k)) := by
  refine Nat.le_induction ?_ (fun j _ ih ↦ ?_) k hk
  · rw [Subgroup.top_lowerCentralSeries_one, pow_one, commutator_eq_zpowers_a_two]
  · rw [Subgroup.lowerCentralSeries_succ, ih, pow_succ', commutator_zpowers_a_top]

end DerivedAndLowerCentral

/-! ### 6. Abelianization Dichotomy (Odd vs. Even Parameter) -/

section Abelianization

private lemma odd_two_mul_zsmul_eq_zero {n : ℕ} (hn : Odd n) :
    ((2 * n : ℕ) : ℤ) • (2 : ZMod 4) = 0 := by
  obtain ⟨m, rfl⟩ := hn
  simp only [zsmul_eq_mul]; push_cast
  rw [show ((2 * (2 * m + 1) : ZMod 4) * 2) = (4 : ZMod 4) * (2 * m + 1) by ring,
    show (4 : ZMod 4) = 0 from rfl, zero_mul]

private def oddBeta {n : ℕ} (hn : Odd n) : ZMod (2 * n) →+ ZMod 4 :=
  ZMod.lift (2 * n) ⟨zmultiplesHom (ZMod 4) 2, odd_two_mul_zsmul_eq_zero hn⟩

private lemma oddBeta_eq {n : ℕ} (hn : Odd n) (i : ZMod (2 * n)) :
    oddBeta hn i = 2 * ((ZMod.cast i : ℤ) : ZMod 4) := by
  have h := ZMod.lift_coe (2 * n) ⟨zmultiplesHom (ZMod 4) 2, odd_two_mul_zsmul_eq_zero hn⟩
    (ZMod.cast i : ℤ)
  rw [ZMod.intCast_zmod_cast] at h
  change oddBeta hn i = (ZMod.cast i : ℤ) • (2 : ZMod 4) at h
  rw [h, zsmul_eq_mul, mul_comm]

private lemma oddBeta_neg {n : ℕ} (hn : Odd n) (i : ZMod (2 * n)) :
    oddBeta hn (-i) = oddBeta hn i := by
  rw [map_neg, oddBeta_eq]
  refine neg_eq_iff_add_eq_zero.mpr ?_
  rw [show 2 * ((ZMod.cast i : ℤ) : ZMod 4) + 2 * ((ZMod.cast i : ℤ) : ZMod 4) =
      (4 : ZMod 4) * ((ZMod.cast i : ℤ) : ZMod 4) by ring,
    show (4 : ZMod 4) = 0 from rfl, zero_mul]

private lemma oddBeta_n {n : ℕ} (hn : Odd n) : oddBeta hn (n : ZMod (2 * n)) = 2 := by
  have h : oddBeta hn ((n : ℤ) : ZMod (2 * n)) = (n : ℤ) • (2 : ZMod 4) :=
    ZMod.lift_coe (2 * n) _ (n : ℤ)
  rw [Int.cast_natCast] at h; rw [h]
  obtain ⟨m, rfl⟩ := hn
  simp only [zsmul_eq_mul]; push_cast
  rw [show ((2 * m + 1 : ZMod 4) * 2) = (4 : ZMod 4) * m + 2 by ring,
    show (4 : ZMod 4) = 0 from rfl, zero_mul, zero_add]

/-- When $n$ is odd, the explicit homomorphism $\eta_n : Q_n \to \mathbb{Z}/4\mathbb{Z}$
(written multiplicatively) sending $a_i \mapsto 2\tilde{\imath} \bmod 4$ and
$xa_i \mapsto (2\tilde{\imath} + 1) \bmod 4$. -/
def oddAbelianizationHom {n : ℕ} (hn : Odd n) :
    QuaternionGroup n →* Multiplicative (ZMod 4) where
  toFun
    | a i => Multiplicative.ofAdd (2 * ((ZMod.cast i : ℤ) : ZMod 4))
    | xa i => Multiplicative.ofAdd (2 * ((ZMod.cast i : ℤ) : ZMod 4) + 1)
  map_one' := by rw [one_def]; simp
  map_mul' := by
    rintro (i | i) (j | j)
    · simp only [a_mul_a, ← oddBeta_eq hn, ← ofAdd_add, map_add]
    · simp only [a_mul_xa, ← oddBeta_eq hn, ← ofAdd_add]
      congr 1; rw [sub_eq_add_neg, map_add, oddBeta_neg]; ring
    · simp only [xa_mul_a, ← oddBeta_eq hn, ← ofAdd_add]; congr 1; rw [map_add]; ring
    · simp only [xa_mul_xa, ← oddBeta_eq hn, ← ofAdd_add]
      congr 1; rw [sub_eq_add_neg, map_add, map_add, oddBeta_n hn, oddBeta_neg]; ring

/-- Evaluation of `QuaternionGroup.oddAbelianizationHom` on a rotation `a i`. -/
@[simp, grind =]
theorem oddAbelianizationHom_a {n : ℕ} (hn : Odd n) (i : ZMod (2 * n)) :
    oddAbelianizationHom hn (a i) = Multiplicative.ofAdd (2 * ((ZMod.cast i : ℤ) : ZMod 4)) := by
  rfl

/-- Evaluation of `QuaternionGroup.oddAbelianizationHom` on a non-rotation `xa i`. -/
@[simp, grind =]
theorem oddAbelianizationHom_xa {n : ℕ} (hn : Odd n) (i : ZMod (2 * n)) :
    oddAbelianizationHom hn (xa i) =
      Multiplicative.ofAdd (2 * ((ZMod.cast i : ℤ) : ZMod 4) + 1) := by rfl

private def oddAbelianizationRightInv (n : ℕ) (y : Multiplicative (ZMod 4)) : QuaternionGroup n :=
  (xa 0) ^ (Multiplicative.toAdd y).val

private lemma oddAbelianizationRightInv_spec {n : ℕ} (hn : Odd n) :
    Function.RightInverse (oddAbelianizationRightInv n) (oddAbelianizationHom hn) := fun y ↦ by
  rw [oddAbelianizationRightInv, map_pow, oddAbelianizationHom_xa, ZMod.cast_zero, Int.cast_zero,
    mul_zero, zero_add]
  change Multiplicative.ofAdd ((Multiplicative.toAdd y).val • (1 : ZMod 4)) = y
  simp

/-- When $n$ is odd, `QuaternionGroup.oddAbelianizationHom hn` is surjective. -/
theorem oddAbelianizationHom_surjective {n : ℕ} (hn : Odd n) :
    Function.Surjective (oddAbelianizationHom hn) :=
  (oddAbelianizationRightInv_spec hn).surjective

/-- When $n$ is odd, the kernel of `QuaternionGroup.oddAbelianizationHom hn` equals $[Q_n, Q_n]$. -/
theorem ker_oddAbelianizationHom {n : ℕ} (hn : Odd n) :
    (oddAbelianizationHom hn).ker = commutator (QuaternionGroup n) := by
  rw [commutator_eq_zpowers_a_two]
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_zpowers_iff]
  rcases g with i | i
  · rw [oddAbelianizationHom_a, ← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff,
      show (2 : ZMod 4) = ((2 : ℕ) : ZMod 4) from rfl,
      ZMod.natCast_mul_eq_zero_iff (m := 2) 2 rfl (by decide), map_intCast,
      show ((ZMod.cast i : ℤ) : ZMod 2) = ZMod.castHom (dvd_mul_right 2 n) (ZMod 2) i by
        conv_rhs => rw [← ZMod.intCast_zmod_cast i, map_intCast],
      ZMod.exact_mulCastHom_castHom 2 (mul_comm n 2), Set.mem_range,
      ZMod.intCast_surjective.exists]
    exact exists_congr fun k ↦ by
      rw [ZMod.mulCastHom_intCast, a_zpow, a.injEq, mul_comm (k : ZMod (2 * n))]; norm_cast
  · rw [oddAbelianizationHom_xa, ← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff]
    refine ⟨fun h0 ↦ ?_, fun ⟨_, hk⟩ ↦ by rw [a_zpow] at hk; nomatch hk⟩
    have h2 := congrArg (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) h0
    rw [map_add, map_mul, map_ofNat, map_one, map_zero, show (2 : ZMod 2) = 0 from rfl, zero_mul,
      zero_add] at h2
    exact absurd h2 one_ne_zero

/-- **Odd abelianization isomorphism**: when $n$ is odd, the abelianization of `QuaternionGroup n`
is isomorphic to `Multiplicative (ZMod 4)` via `oddAbelianizationHom hn`. -/
def abelianizationOddMulEquiv {n : ℕ} (hn : Odd n) :
    Group.Abelianization (QuaternionGroup n) ≃* Multiplicative (ZMod 4) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_oddAbelianizationHom hn).symm).trans
    (QuotientGroup.quotientKerEquivOfRightInverse (oddAbelianizationHom hn)
      (oddAbelianizationRightInv n) (oddAbelianizationRightInv_spec hn))

/-- Evaluation of `QuaternionGroup.abelianizationOddMulEquiv` on `Abelianization.of g`. -/
@[simp, grind =]
theorem abelianizationOddMulEquiv_of {n : ℕ} (hn : Odd n) (g : QuaternionGroup n) :
    abelianizationOddMulEquiv hn (Group.Abelianization.of g) = oddAbelianizationHom hn g := by
  simp [abelianizationOddMulEquiv]; rfl

/-- When $n$ is even (including $n = 0$), the explicit homomorphism
$Q_n \to (\mathbb{Z}/2\mathbb{Z}) \times (\mathbb{Z}/2\mathbb{Z})$ (written multiplicatively)
sending $a_i \mapsto (i \bmod 2,\, 0)$ and $xa_i \mapsto (i \bmod 2,\, 1)$. -/
def evenAbelianizationHom {n : ℕ} (hn : Even n) :
    QuaternionGroup n →* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) where
  toFun
    | a i => (Multiplicative.ofAdd (ZMod.castHom (dvd_mul_right 2 n) (ZMod 2) i), 1)
    | xa i =>
        (Multiplicative.ofAdd (ZMod.castHom (dvd_mul_right 2 n) (ZMod 2) i),
          Multiplicative.ofAdd 1)
  map_one' := by rw [one_def]; simp
  map_mul' := by
    let π := ZMod.castHom (dvd_mul_right 2 n) (ZMod 2)
    have hπn : π (n : ZMod (2 * n)) = 0 := by
      obtain ⟨m, hm⟩ := hn
      rw [show (n : ZMod (2 * n)) = (2 : ZMod (2 * n)) * (m : ZMod (2 * n)) by
        rw [hm]; push_cast; ring, map_mul, map_ofNat, show (2 : ZMod 2) = 0 from rfl, zero_mul]
    have h11 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 := by
      rw [← ofAdd_add]; decide
    rintro (i | i) (j | j)
    · simp [← ofAdd_add]
    · simp only [a_mul_xa, Prod.mk_mul_mk, Prod.mk.injEq, one_mul, and_true, ← ofAdd_add]
      congr 1; change π (j - i) = π i + π j
      rw [map_sub, sub_eq_add_neg, ZMod.neg_eq_self_mod_two, add_comm]
    · simp [← ofAdd_add]
    · simp only [xa_mul_xa, Prod.mk_mul_mk, Prod.mk.injEq, h11, and_true, ← ofAdd_add]
      congr 1; change π ((n : ZMod (2 * n)) + j - i) = π i + π j
      rw [map_sub, map_add, hπn, zero_add, sub_eq_add_neg, ZMod.neg_eq_self_mod_two, add_comm]

/-- Evaluation of `QuaternionGroup.evenAbelianizationHom` on a rotation `a i`. -/
@[simp, grind =]
theorem evenAbelianizationHom_a {n : ℕ} (hn : Even n) (i : ZMod (2 * n)) :
    evenAbelianizationHom hn (a i) =
      (Multiplicative.ofAdd (ZMod.castHom (dvd_mul_right 2 n) (ZMod 2) i), 1) := by rfl

/-- Evaluation of `QuaternionGroup.evenAbelianizationHom` on a non-rotation `xa i`. -/
@[simp, grind =]
theorem evenAbelianizationHom_xa {n : ℕ} (hn : Even n) (i : ZMod (2 * n)) :
    evenAbelianizationHom hn (xa i) =
      (Multiplicative.ofAdd (ZMod.castHom (dvd_mul_right 2 n) (ZMod 2) i),
        Multiplicative.ofAdd 1) := by rfl

private def evenAbelianizationRightInv (n : ℕ)
    (uv : Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) : QuaternionGroup n :=
  if Multiplicative.toAdd uv.2 = 0 then
    a (((Multiplicative.toAdd uv.1).val : ℕ) : ZMod (2 * n))
  else
    xa (((Multiplicative.toAdd uv.1).val : ℕ) : ZMod (2 * n))

private lemma evenAbelianizationRightInv_spec {n : ℕ} (hn : Even n) :
    Function.RightInverse (evenAbelianizationRightInv n) (evenAbelianizationHom hn) := by
  rintro ⟨u, v⟩
  rcases v.eq_one_or_eq_ofAdd_one with rfl | rfl <;> simp [evenAbelianizationRightInv]

/-- When $n$ is even (including $n = 0$), `QuaternionGroup.evenAbelianizationHom hn` is
surjective. -/
theorem evenAbelianizationHom_surjective {n : ℕ} (hn : Even n) :
    Function.Surjective (evenAbelianizationHom hn) :=
  (evenAbelianizationRightInv_spec hn).surjective

/-- When $n$ is even (including $n = 0$), the kernel of `QuaternionGroup.evenAbelianizationHom hn`
equals $[Q_n, Q_n]$. -/
theorem ker_evenAbelianizationHom {n : ℕ} (hn : Even n) :
    (evenAbelianizationHom hn).ker = commutator (QuaternionGroup n) := by
  rw [commutator_eq_zpowers_a_two]
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_zpowers_iff]
  rcases g with i | i
  · rw [evenAbelianizationHom_a, Prod.mk_eq_one, and_iff_left rfl, ← ofAdd_zero,
      Multiplicative.ofAdd.injective.eq_iff,
      ZMod.exact_mulCastHom_castHom 2 (mul_comm n 2), Set.mem_range,
      ZMod.intCast_surjective.exists]
    exact exists_congr fun k ↦ by
      rw [ZMod.mulCastHom_intCast, a_zpow, a.injEq, mul_comm (k : ZMod (2 * n))]; norm_cast
  · rw [evenAbelianizationHom_xa, Prod.mk_eq_one]
    exact ⟨fun ⟨_, h1⟩ ↦ absurd (Multiplicative.ofAdd.injective h1) (by decide),
      fun ⟨_, hk⟩ ↦ by rw [a_zpow] at hk; nomatch hk⟩

/-- **Even abelianization isomorphism**: when $n$ is even (including $n = 0$), the abelianization
of `QuaternionGroup n` is isomorphic to
`Multiplicative (ZMod 2) × Multiplicative (ZMod 2)` via `evenAbelianizationHom hn`. -/
def abelianizationEvenMulEquiv {n : ℕ} (hn : Even n) :
    Group.Abelianization (QuaternionGroup n) ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_evenAbelianizationHom hn).symm).trans
    (QuotientGroup.quotientKerEquivOfRightInverse (evenAbelianizationHom hn)
      (evenAbelianizationRightInv n) (evenAbelianizationRightInv_spec hn))

/-- Evaluation of `QuaternionGroup.abelianizationEvenMulEquiv` on `Abelianization.of g`. -/
@[simp, grind =]
theorem abelianizationEvenMulEquiv_of {n : ℕ} (hn : Even n) (g : QuaternionGroup n) :
    abelianizationEvenMulEquiv hn (Group.Abelianization.of g) = evenAbelianizationHom hn g := by
  simp [abelianizationEvenMulEquiv]; rfl

/-- When $n$ is even (including $n = 0$), `Abelianization (QuaternionGroup n)` is a Klein
four-group. -/
theorem isKleinFour_abelianization_of_even {n : ℕ} (hn : Even n) :
    IsKleinFour (Group.Abelianization (QuaternionGroup n)) :=
  (((MulEquiv.prodMultiplicative (ZMod 2) (ZMod 2)).trans
    (abelianizationEvenMulEquiv hn).symm).isKleinFour_congr).mp inferInstance

end Abelianization

/-! ### 7. Nilpotency, Maximal Class, $Z$-Group Parity, and Non-Vacuity Witnesses -/

section NilpotentAndZGroup

private lemma lowerCentralSeries_two_pow_succ_eq_bot (k : ℕ) :
    lowerCentralSeries (⊤ : Subgroup (QuaternionGroup (2 ^ k))) (k + 1) = ⊥ := by
  rw [lowerCentralSeries_top_eq_zpowers_a_two_pow (by omega), Subgroup.zpowers_eq_bot,
    one_def, a.injEq,
    show ((2 : ZMod (2 * 2 ^ k)) ^ (k + 1)) = ((2 * 2 ^ k : ℕ) : ZMod (2 * 2 ^ k)) by
      push_cast; ring,
    ZMod.natCast_self]

/-- `QuaternionGroup n` ($n \in \mathbb{N}$) is nilpotent if and only if $n = 2^k$ for some
$k \in \mathbb{N}$ (excluding $n = 0$ and any $n$ with an odd prime divisor). -/
theorem isNilpotent_iff (n : ℕ) :
    Group.IsNilpotent (QuaternionGroup n) ↔ ∃ k : ℕ, n = 2 ^ k := by
  rw [Subgroup.nilpotent_iff_lowerCentralSeries]
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ ⟨k + 1, lowerCentralSeries_two_pow_succ_eq_bot k⟩⟩
  have hc' : lowerCentralSeries (⊤ : Subgroup (QuaternionGroup n)) (max c 1) = ⊥ := by
    have hle :=
      Subgroup.lowerCentralSeries_antitone (⊤ : Subgroup (QuaternionGroup n)) (le_max_left c 1)
    rwa [hc, le_bot_iff] at hle
  rw [lowerCentralSeries_top_eq_zpowers_a_two_pow (le_max_right c 1), Subgroup.zpowers_eq_bot,
    one_def, a.injEq] at hc'
  have hdvd : 2 * n ∣ 2 ^ max c 1 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact hc')
  have hndvd : n ∣ 2 ^ (max c 1 - 1) := by
    rw [show 2 ^ max c 1 = 2 * 2 ^ (max c 1 - 1) by
      conv_lhs => rw [← Nat.sub_add_cancel (le_max_right c 1), pow_succ']] at hdvd
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdvd
  obtain ⟨k, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hndvd
  exact ⟨k, rfl⟩

/-- For every $k \in \mathbb{N}$, `QuaternionGroup (2 ^ k)` has cardinality $2^{k+2}$. -/
theorem nat_card_two_pow (k : ℕ) : Nat.card (QuaternionGroup (2 ^ k)) = 2 ^ (k + 2) :=
  TauCeti.natCard_quaternionGroup_two_pow k

/-- For every $k \ge 1$, `QuaternionGroup (2 ^ k)` of order $2^{k+2}$ has nilpotency class
$k + 1$. -/
theorem nilpotencyClass_two_pow {k : ℕ} (hk : 1 ≤ k) :
    Group.nilpotencyClass (QuaternionGroup (2 ^ k)) = k + 1 := by
  have hbot := lowerCentralSeries_two_pow_succ_eq_bot k
  have : Group.IsNilpotent (QuaternionGroup (2 ^ k)) :=
    Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨k + 1, hbot⟩
  have hle : Group.nilpotencyClass (QuaternionGroup (2 ^ k)) ≤ k + 1 :=
    Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp hbot
  have hnle : ¬ Group.nilpotencyClass (QuaternionGroup (2 ^ k)) ≤ k := by
    rw [← Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le,
      lowerCentralSeries_top_eq_zpowers_a_two_pow hk, Subgroup.zpowers_eq_bot, one_def, a.injEq]
    intro hzero
    have hdvd : 2 * 2 ^ k ∣ 2 ^ k := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact hzero)
    have hpos : 0 < 2 ^ k := Nat.pos_of_ne_zero (pow_ne_zero k (by decide))
    have hle' : 2 * 2 ^ k ≤ 2 ^ k := Nat.le_of_dvd hpos hdvd
    omega
  omega

/-- For every $k \ge 1$, `QuaternionGroup (2 ^ k)` is a $2$-group of maximal nilpotency class
(of order $2^{k+2}$ and nilpotency class $k + 1$). -/
theorem isMaximalClassPGroup_two_pow {k : ℕ} (hk : 1 ≤ k) :
    IsMaximalClassPGroup 2 (QuaternionGroup (2 ^ k)) :=
  isMaximalClassPGroup_iff.mpr ⟨k + 2, by omega, nat_card_two_pow k, nilpotencyClass_two_pow hk⟩

/-- **$Z$-group parity criterion for dicyclic groups**: for $n \neq 0$, `QuaternionGroup n` is a
$Z$-group (every Sylow subgroup is cyclic) if and only if $n$ is odd. -/
theorem isZGroup_iff {n : ℕ} (hn : n ≠ 0) : IsZGroup (QuaternionGroup n) ↔ Odd n := by
  have : NeZero n := ⟨hn⟩
  refine ⟨fun hZ ↦ ?_, fun hodd ↦ ⟨fun p hp P ↦ ?_⟩⟩
  · by_contra hnot_odd
    have : IsKleinFour (Group.Abelianization (QuaternionGroup n)) :=
      isKleinFour_abelianization_of_even (Nat.not_odd_iff_even.mp hnot_odd)
    exact IsKleinFour.not_isCyclic hZ.isCyclic_abelianization
  · have : Fact p.Prime := ⟨hp⟩
    by_cases hp2 : p = 2
    · subst hp2
      let H : Subgroup (QuaternionGroup n) := Subgroup.zpowers (xa 0)
      have hcardH : Nat.card H = 2 ^ 2 := by rw [Nat.card_zpowers, orderOf_xa]; rfl
      have hP_card : Nat.card P = 2 ^ 2 := by
        rw [P.card_eq_multiplicity, nat_card, Nat.factorization_mul (by decide) hn,
          add_apply, show (4 : ℕ) = 2 ^ 2 from rfl,
          Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd hodd.not_two_dvd_nat, add_zero]
      obtain ⟨Q, hHQ⟩ := (IsPGroup.of_card hcardH).exists_le_sylow
      have hQ_card : Nat.card Q = 2 ^ 2 :=
        (Q.card_eq_multiplicity.trans P.card_eq_multiplicity.symm).trans hP_card
      have hHQ_eq : H = Q.toSubgroup :=
        Subgroup.eq_of_le_of_card_ge hHQ (by rw [hQ_card, hcardH])
      have hcycQ : IsCyclic Q := hHQ_eq ▸ inferInstanceAs (IsCyclic (Subgroup.zpowers (xa 0)))
      obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (QuaternionGroup n) Q P
      exact isCyclic_of_surjective _ (Q.equivSMul g).surjective
    · let A := TauCeti.quaternionRotations n
      have hleA : P.toSubgroup ≤ A := fun g hg ↦ by
        obtain ⟨a, ha⟩ := P.isPGroup ⟨g, hg⟩
        have hga : g ^ (p ^ a) = 1 := by simpa using congrArg Subtype.val ha
        have hord1 : orderOf (QuotientGroup.mk g : QuaternionGroup n ⧸ A) ∣ p ^ a :=
          orderOf_dvd_of_pow_eq_one (by rw [← QuotientGroup.mk_pow, hga, QuotientGroup.mk_one])
        have hord2 : orderOf (QuotientGroup.mk g : QuaternionGroup n ⧸ A) ∣ 2 :=
          orderOf_dvd_of_pow_eq_one (by
            rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff,
              ← TauCeti.index_quaternionRotations n]
            exact pow_index_mem A g)
        have hcop : Nat.Coprime (p ^ a) 2 :=
          ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).pow_left a
        have hdvd1 : orderOf (QuotientGroup.mk g : QuaternionGroup n ⧸ A) ∣ 1 :=
          hcop.gcd_eq_one ▸ Nat.dvd_gcd hord1 hord2
        exact (QuotientGroup.eq_one_iff g).mp (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hdvd1))
      exact Subgroup.isCyclic_of_le hleA

/-- Negative boundary witness at $k = 0$: `QuaternionGroup 1` (cyclic of order $4$) is a
nontrivial $2$-group that does not have maximal nilpotency class. -/
theorem not_isMaximalClassPGroup_two_one : ¬ IsMaximalClassPGroup 2 (QuaternionGroup 1) :=
  fun h ↦ h.not_isMulCommutative (commutative_iff.mpr rfl)

/-- Positive nontrivial noncommutative witness: the dicyclic group `QuaternionGroup 3` of order
$12$ is a noncommutative $Z$-group. -/
theorem isZGroup_three : IsZGroup (QuaternionGroup 3) :=
  (isZGroup_iff (by decide)).mpr ⟨1, rfl⟩

/-- Negative nontrivial witness: the classical quaternion group `QuaternionGroup 2` of order $8$
is not a $Z$-group. -/
theorem not_isZGroup_two : ¬ IsZGroup (QuaternionGroup 2) :=
  mt (isZGroup_iff (by decide)).mp (by decide)

end NilpotentAndZGroup

end QuaternionGroup

end
