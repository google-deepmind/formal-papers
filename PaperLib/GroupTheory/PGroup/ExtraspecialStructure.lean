module

public import PaperLib.GroupTheory.PGroup.AgemoOhm
public import PaperLib.GroupTheory.PGroup.Extraspecial
public import Mathlib.GroupTheory.Exponent

import PaperLib.GroupTheory.PGroup.Frattini
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.IndexNormal
import TauCeti.GroupTheory.Commutator.Basic
import TauCeti.GroupTheory.Commutator.Map
import TauCeti.GroupTheory.Commutator.Product
import TauCeti.GroupTheory.Commutator.Subgroup
import TauCeti.GroupTheory.ExponentPrime.Automorphisms
import TauCeti.GroupTheory.ExponentPrime.Basic
import TauCeti.GroupTheory.PGroup.Basic
import TauCeti.GroupTheory.PGroup.ConjugateElements
import TauCeti.GroupTheory.PGroup.Coset
import TauCeti.GroupTheory.PGroup.Extraspecial
import TauCeti.GroupTheory.PGroup.FixedPointSum
import TauCeti.GroupTheory.PGroup.Quotient
import TauCeti.GroupTheory.PGroup.StableChiefSeries
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# Normal Subgroups, Endomorphisms, and Odd-Prime Structure of Extraspecial $p$-Groups

This module develops structural results for extraspecial $p$-groups ($p$ prime):

1. **Normal subgroups and non-injective endomorphisms**: Every nontrivial normal subgroup of an
   extraspecial $p$-group contains the center $Z(G)$. Consequently, an endomorphism
   $\varphi : G \to G$ is non-injective if and only if $Z(G) \le \ker \varphi$, if and only if
   $\mathrm{im}(\varphi)$ is an elementary abelian $p$-group.
2. **Odd-prime power homomorphism and $\Omega_1(G)$ splitting**: For an odd prime $p$, the
   class-$2$ binomial law implies $(x y)^p = x^p y^p$, so $x \mapsto x^p$ is a homomorphism
   $G \to Z(G)$ with kernel $\Omega_1(G) = \{x \in G \mid x^p = 1\}$. Hence every odd
   extraspecial $p$-group has exponent $p$ (with $\Omega_1(G) = G$) or exponent $p^2$ (with
   $[G : \Omega_1(G)] = p$, so $\Omega_1(G)$ is maximal). In the finite exponent-$p^2$ case of
   order $p^{2n+1}$, $\Omega_1(G)$ splits as $C_p \times C_p$ for $n = 1$ and as $C_p \times K$
   for an extraspecial subgroup $K \le G$ of order $p^{2(n-1)+1}$ and exponent $p$ when $n \ge 2$.

Canonical odd-prime extraspecial families $p_+^{1+2n}$ and $p_-^{1+2n}$ are constructed in
`PaperLib.GroupTheory.PGroup.ExtraspecialPlusMinus`.

## Main declarations

* `IsExtraspecialPGroup.center_le_of_normal_ne_bot`,
  `IsExtraspecialPGroup.not_injective_tfae`,
  `IsExtraspecialPGroup.not_injective_iff_center_le_ker`,
  `IsExtraspecialPGroup.not_injective_iff_range_elementary_abelian`:
  minimal normal central containment and endomorphism trichotomy.
* `IsExtraspecialPGroup.mul_pow_prime_of_odd`,
  `IsExtraspecialPGroup.mem_top_ohm_one_iff_of_odd`,
  `IsExtraspecialPGroup.powPrimeCenterHom`,
  `IsExtraspecialPGroup.powPrimeCenterHom_def`,
  `IsExtraspecialPGroup.coe_powPrimeCenterHom_apply`,
  `IsExtraspecialPGroup.ker_powPrimeCenterHom`,
  `IsExtraspecialPGroup.pow_prime_sq_eq_one`,
  `IsExtraspecialPGroup.exponent_eq_prime_or_sq_of_odd`,
  `IsExtraspecialPGroup.isCoatom_top_ohm_one_of_exponent_sq`,
  `IsExtraspecialPGroup.exists_top_ohm_one_mulEquiv_prod_of_exponent_sq`:
  odd-prime $p$-th power homomorphism, exponent dichotomy, and symplectic splitting of
  $\Omega_1(G)$.
-/

public section

open scoped commutatorElement

/-! ### 1. Normal Subgroups and Non-Injective Endomorphisms -/

namespace IsExtraspecialPGroup
section NormalAndEndo

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

/-- Every nontrivial normal subgroup of an extraspecial $p$-group ($p$ prime, not assumed finite)
contains the center $Z(G)$. -/
theorem center_le_of_normal_ne_bot (hG : IsExtraspecialPGroup p G) {N : Subgroup G}
    [N.Normal] (hN : N ≠ ⊥) : Subgroup.center G ≤ N := by
  obtain ⟨hP, hΦ, hZ, hZcard⟩ := isExtraspecialPGroup_iff.mp hG
  have hE : TauCeti.IsExtraspecial p G :=
    TauCeti.isExtraspecial_iff_commutator_eq_center.mpr
      ⟨Fact.out, hZcard, hZ, fun g ↦ hP.pow_prime_mem_center hΦ hZ g⟩
  exact hE.center_le_of_normal hN

/-- **Endomorphism trichotomy for extraspecial $p$-groups**: for an extraspecial $p$-group $G$
($p$ prime, not assumed finite) and an endomorphism $\varphi : G \to G$, the following are
equivalent:
1. $\varphi$ is not injective;
2. $Z(G) \le \ker \varphi$;
3. $\mathrm{im}(\varphi)$ is commutative and every $x \in \mathrm{im}(\varphi)$ satisfies
   $x^p = 1$. -/
theorem not_injective_tfae (hG : IsExtraspecialPGroup p G) (φ : G →* G) :
    List.TFAE
      [ ¬ Function.Injective φ,
        Subgroup.center G ≤ φ.ker,
        IsMulCommutative φ.range ∧ ∀ x ∈ φ.range, x ^ p = 1 ] := by
  obtain ⟨hP, hΦ, hZ, _⟩ := isExtraspecialPGroup_iff.mp hG
  tfae_have 1 → 2 := fun hninj ↦
    hG.center_le_of_normal_ne_bot (mt φ.ker_eq_bot_iff.mp hninj)
  tfae_have 2 → 3 := fun hZker ↦ by
    have hcomm : IsMulCommutative φ.range := ⟨⟨fun a b ↦ by
      obtain ⟨x, hx⟩ := a.property; obtain ⟨y, hy⟩ := b.property
      apply Subtype.ext; change (a : G) * (b : G) = (b : G) * (a : G); rw [← hx, ← hy]
      refine commutatorElement_eq_one_iff_mul_comm.mp ?_
      rw [← map_commutatorElement]
      exact hZker (hZ.le (_root_.commutator_def G ▸
        Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)))⟩⟩
    refine ⟨hcomm, fun x hx ↦ ?_⟩
    obtain ⟨g, rfl⟩ := hx; rw [← map_pow]
    exact hZker (hP.pow_prime_mem_center hΦ hZ g)
  tfae_have 3 → 1 := fun ⟨hcomm, _⟩ hinj ↦ hG.not_isMulCommutative ⟨⟨fun a b ↦ by
    have hval := congrArg Subtype.val (@mul_comm' φ.range _ hcomm ⟨φ a, ⟨a, rfl⟩⟩ ⟨φ b, ⟨b, rfl⟩⟩)
    change φ a * φ b = φ b * φ a at hval; rw [← map_mul, ← map_mul] at hval
    exact hinj hval⟩⟩
  tfae_finish

/-- An endomorphism of an extraspecial $p$-group ($p$ prime) is non-injective if and only if its
kernel contains $Z(G)$. -/
theorem not_injective_iff_center_le_ker (hG : IsExtraspecialPGroup p G) (φ : G →* G) :
    ¬ Function.Injective φ ↔ Subgroup.center G ≤ φ.ker :=
  (hG.not_injective_tfae φ).out 1 2

/-- An endomorphism of an extraspecial $p$-group ($p$ prime) is non-injective if and only if its
image is an elementary abelian $p$-group. -/
theorem not_injective_iff_range_elementary_abelian (hG : IsExtraspecialPGroup p G) (φ : G →* G) :
    ¬ Function.Injective φ ↔ IsMulCommutative φ.range ∧ ∀ x ∈ φ.range, x ^ p = 1 :=
  (hG.not_injective_tfae φ).out 1 3

end NormalAndEndo

/-! ### 2. Odd-Prime Power Homomorphism and $\Omega_1(G)$ Splitting -/

section OddPower

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

private lemma prime_dvd_choose_two_of_ne_two (hp2 : p ≠ 2) : p ∣ p.choose 2 := by
  have hp : p.Prime := Fact.out
  rw [Nat.choose_two_right,
    Nat.mul_div_assoc _ (Nat.Odd.sub_odd (hp.odd_of_ne_two hp2) odd_one).two_dvd]
  exact dvd_mul_right p _

/-- In an extraspecial $p$-group for an odd prime $p$, the $p$-th power map is multiplicative:
$(x y)^p = x^p y^p$. -/
theorem mul_pow_prime_of_odd (hp2 : p ≠ 2) (hG : IsExtraspecialPGroup p G) (x y : G) :
    (x * y) ^ p = x ^ p * y ^ p := by
  obtain ⟨hP, hΦ, hZ, _⟩ := isExtraspecialPGroup_iff.mp hG
  have hcZ : ⁅y, x⁆ ∈ Subgroup.center G := hZ.le (_root_.commutator_def G ▸
    Subgroup.commutator_mem_commutator (Subgroup.mem_top y) (Subgroup.mem_top x))
  have hx : Commute x ⁅y, x⁆ := Subgroup.mem_center_iff.mp hcZ x
  have hy : Commute y ⁅y, x⁆ := Subgroup.mem_center_iff.mp hcZ y
  rw [hx.mul_pow_eq_pow_mul_pow_mul_commutatorElement_pow_choose_two hy p]
  obtain ⟨k, hk⟩ := prime_dvd_choose_two_of_ne_two (p := p) hp2
  rw [hk, pow_mul, hP.commutatorElement_pow_prime_eq_one hΦ hZ y x, one_pow, mul_one]

/-- The $p$-th power homomorphism $G \to Z(G)$ sending $x \mapsto x^p$ for an odd extraspecial
$p$-group $G$. -/
def powPrimeCenterHom (hp2 : p ≠ 2) (hG : IsExtraspecialPGroup p G) : G →* Subgroup.center G where
  toFun x := ⟨x ^ p,
    let ⟨hP, hΦ, hZ, _⟩ := isExtraspecialPGroup_iff.mp hG
    hP.pow_prime_mem_center hΦ hZ x⟩
  map_one' := Subtype.ext (one_pow p)
  map_mul' x y := Subtype.ext (hG.mul_pow_prime_of_odd hp2 x y)

/-- Unfolding equation for `IsExtraspecialPGroup.powPrimeCenterHom`. -/
theorem powPrimeCenterHom_def (hp2 : p ≠ 2) (hG : IsExtraspecialPGroup p G) :
    (hG.powPrimeCenterHom hp2 : G → Subgroup.center G) =
      fun x ↦ ⟨x ^ p,
        let ⟨hP, hΦ, hZ, _⟩ := isExtraspecialPGroup_iff.mp hG
        hP.pow_prime_mem_center hΦ hZ x⟩ := (rfl)

/-- The underlying group element of `hG.powPrimeCenterHom hp2 x` is `x ^ p`. -/
@[simp, grind =]
theorem coe_powPrimeCenterHom_apply (hp2 : p ≠ 2) (hG : IsExtraspecialPGroup p G) (x : G) :
    ((hG.powPrimeCenterHom hp2 x : Subgroup.center G) : G) = x ^ p := (rfl)

/-- For an odd prime $p$ and an extraspecial $p$-group $G$, the kernel of `powPrimeCenterHom` is
$\Omega_1(G)$. -/
theorem ker_powPrimeCenterHom (hp2 : p ≠ 2) (hG : IsExtraspecialPGroup p G) :
    (hG.powPrimeCenterHom hp2).ker = (⊤ : Subgroup G).ohm p 1 := by
  refine le_antisymm ?_ ?_
  · intro x hx
    rw [MonoidHom.mem_ker, Subtype.ext_iff, coe_powPrimeCenterHom_apply, OneMemClass.coe_one] at hx
    exact Subgroup.mem_ohm_of_pow_eq_one (Subgroup.mem_top x) (by simpa [pow_one] using hx)
  · rw [Subgroup.ohm_le_iff]; intro x _ hx
    rw [MonoidHom.mem_ker, Subtype.ext_iff, coe_powPrimeCenterHom_apply, OneMemClass.coe_one]
    simpa [pow_one] using hx

/-- In an odd extraspecial $p$-group, membership in $\Omega_1(G)$ is equivalent to $x^p = 1$. -/
@[grind =]
theorem mem_top_ohm_one_iff_of_odd (hp2 : p ≠ 2) (hG : IsExtraspecialPGroup p G) {x : G} :
    x ∈ (⊤ : Subgroup G).ohm p 1 ↔ x ^ p = 1 := by
  rw [← hG.ker_powPrimeCenterHom hp2, MonoidHom.mem_ker, Subtype.ext_iff,
    coe_powPrimeCenterHom_apply, OneMemClass.coe_one]

/-- Every element of an extraspecial $p$-group ($p$ prime) satisfies $x^{p^2} = 1$. -/
theorem pow_prime_sq_eq_one (hG : IsExtraspecialPGroup p G) (x : G) : x ^ (p ^ 2) = 1 := by
  obtain ⟨hP, hΦ, hZ, _⟩ := isExtraspecialPGroup_iff.mp hG
  rw [sq, pow_mul]
  exact hP.pow_prime_eq_one_of_mem_center hΦ hZ (hP.pow_prime_mem_center hΦ hZ x)

/-- **Exponent dichotomy for odd extraspecial $p$-groups**: for an extraspecial $p$-group $G$
with odd prime $p$, either $\exp(G) = p$ and $\Omega_1(G) = G$, or $\exp(G) = p^2$ and
$[G : \Omega_1(G)] = p$. -/
theorem exponent_eq_prime_or_sq_of_odd (hp2 : p ≠ 2) (hG : IsExtraspecialPGroup p G) :
    (Monoid.exponent G = p ∧ (⊤ : Subgroup G).ohm p 1 = ⊤) ∨
      (Monoid.exponent G = p ^ 2 ∧ ((⊤ : Subgroup G).ohm p 1).index = p) := by
  obtain ⟨_, _, _, hZcard⟩ := isExtraspecialPGroup_iff.mp hG
  have hp : p.Prime := Fact.out
  have h1 : Monoid.exponent G ≠ 1 := fun hexp1 ↦ hG.not_isMulCommutative ⟨⟨fun a b ↦ by
    rw [show a = 1 by rw [← pow_one a, ← hexp1, Monoid.pow_exponent_eq_one],
      show b = 1 by rw [← pow_one b, ← hexp1, Monoid.pow_exponent_eq_one]]⟩⟩
  obtain ⟨k, hk_le, hk_eq⟩ :=
    (Nat.dvd_prime_pow hp).mp (Monoid.exponent_dvd_of_forall_pow_eq_one hG.pow_prime_sq_eq_one)
  interval_cases k
  · exact absurd (by simpa using hk_eq) h1
  · left
    have hexp : Monoid.exponent G = p := by simpa using hk_eq
    refine ⟨hexp, (Subgroup.eq_top_iff' _).mpr fun x ↦ (hG.mem_top_ohm_one_iff_of_odd hp2).mpr ?_⟩
    rw [← hexp]; exact Monoid.pow_exponent_eq_one x
  · right
    refine ⟨hk_eq, ?_⟩
    let φ := hG.powPrimeCenterHom hp2
    have hrange_ne : φ.range ≠ ⊥ := fun hbot ↦ by
      have hall : ∀ x : G, x ^ p = 1 := fun x ↦ by
        have hmem : φ x ∈ (⊥ : Subgroup (Subgroup.center G)) := hbot ▸ ⟨x, rfl⟩
        exact congrArg Subtype.val (Subgroup.mem_bot.mp hmem)
      have hle : p ^ 2 ≤ p :=
        Nat.le_of_dvd hp.pos (hk_eq ▸ Monoid.exponent_dvd_of_forall_pow_eq_one hall)
      nlinarith [hp.two_le]
    have : Finite ↥(Subgroup.center G) := hG.finite_center
    have hcard_range : Nat.card ↥φ.range = p := by
      have hd := Subgroup.card_dvd_of_le (le_top : φ.range ≤ ⊤)
      rw [Subgroup.card_top, hZcard] at hd
      exact (hp.eq_one_or_self_of_dvd _ hd).resolve_left fun hcard1 ↦
        hrange_ne (Subgroup.eq_bot_of_card_eq _ hcard1)
    have heq := Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
    rw [← Subgroup.index_eq_card, hG.ker_powPrimeCenterHom hp2] at heq
    exact heq.trans hcard_range

/-- In an odd extraspecial $p$-group of exponent $p^2$, $\Omega_1(G)$ has index $p$ and is
therefore a maximal proper subgroup (`IsCoatom`). -/
theorem isCoatom_top_ohm_one_of_exponent_sq (hp2 : p ≠ 2)
    (hG : IsExtraspecialPGroup p G) (hexp : Monoid.exponent G = p ^ 2) :
    IsCoatom ((⊤ : Subgroup G).ohm p 1) := by
  have hp : p.Prime := Fact.out
  rcases hG.exponent_eq_prime_or_sq_of_odd hp2 with ⟨hp1, _⟩ | ⟨_, hidx⟩
  · exfalso; have : p ^ 2 = p := hexp.symm.trans hp1; nlinarith [hp.two_le]
  · exact Subgroup.isCoatom_of_index_prime (by rw [hidx]; exact hp)

end OddPower

section SymplecticHelpers

private lemma zmodMulEquivOfOrderPrime {H : Type*} [Group H] {p : ℕ} [Fact p.Prime] {g : H}
    (hgen : ∀ x : H, x ∈ Subgroup.zpowers g) (hord : orderOf g = p) :
    Nonempty (H ≃* Multiplicative (ZMod p)) := by
  have hcard : Nat.card H = p := by
    have htop : Subgroup.zpowers g = ⊤ := (Subgroup.eq_top_iff' _).mpr hgen
    rw [← Subgroup.card_top, ← htop, Nat.card_zpowers, hord]
  exact ⟨(zmodMulEquivOfGenerator hgen hcard).symm⟩

@[instance_reducible]
private def quotientCenterAddCommGroup {p : ℕ} {G : Type*} [Group G]
    (hG : IsExtraspecialPGroup p G) : AddCommGroup (Additive (G ⧸ Subgroup.center G)) :=
  { add_comm := fun a b ↦ Additive.toMul.injective <| by
      have := hG.isMulCommutative_quotient_center; exact mul_comm' a.toMul b.toMul }

@[instance_reducible]
private def quotientCenterModule {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (hG : IsExtraspecialPGroup p G) :
    let _ := quotientCenterAddCommGroup hG
    Module (ZMod p) (Additive (G ⧸ Subgroup.center G)) :=
  let _ := quotientCenterAddCommGroup hG
  AddCommGroup.zmodModule fun x ↦ Additive.toMul.injective <| by
    change Additive.toMul (p • x) = 1
    rw [toMul_nsmul, hG.quotient_center_pow_prime_eq_one]

/-- Clean diamond-free symplectic commutator form on `Additive (G ⧸ Subgroup.center G)`. -/
private noncomputable def buildQuotientBilin {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (hG : IsExtraspecialPGroup p G) {z : G} (hz : z ∈ Subgroup.center G) (hz1 : z ≠ 1) :
    let _ := quotientCenterAddCommGroup hG
    let _ := quotientCenterModule hG
    LinearMap.BilinForm (ZMod p) (Additive (G ⧸ Subgroup.center G)) := by
  let _ := quotientCenterAddCommGroup hG; let _ := quotientCenterModule hG
  let f : Additive (G ⧸ Subgroup.center G) → Additive (G ⧸ Subgroup.center G) → ZMod p :=
    fun u v ↦ hG.commutatorForm hz hz1 u v
  have hB_eq := hG.commutatorForm_eq_iff hz hz1
  have hB_pow := hG.pow_commutatorForm_val hz hz1
  obtain ⟨hP, hΦ, hZ, _⟩ := isExtraspecialPGroup_iff.mp hG
  have hzp : z ^ p = 1 := hP.pow_prime_eq_one_of_mem_center hΦ hZ hz
  have hlift : ∀ u : Additive (G ⧸ Subgroup.center G),
      ∃ x : G, u = Additive.ofMul (x : G ⧸ Subgroup.center G) := fun u ↦ by
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective u.toMul
    exact ⟨x, (ofMul_toMul u).symm.trans (congrArg Additive.ofMul hx.symm)⟩
  have hpow_zmod : ∀ (a b : ZMod p), z ^ (a + b).val = z ^ a.val * z ^ b.val := fun a b ↦ by
    rw [← pow_add, ZMod.val_add]
    conv_rhs => rw [← Nat.div_add_mod (a.val + b.val) p, pow_add, pow_mul, hzp, one_pow, one_mul]
  have hpow_mul : ∀ (c a : ZMod p), z ^ (c * a).val = (z ^ a.val) ^ c.val := fun c a ↦ by
    rw [← pow_mul, mul_comm a.val c.val, ZMod.val_mul]
    conv_rhs => rw [← Nat.div_add_mod (c.val * a.val) p, pow_add, pow_mul, hzp, one_pow, one_mul]
  have hsmul_mk : ∀ (c : ZMod p) (x : G),
      c • Additive.ofMul (x : G ⧸ Subgroup.center G) =
        Additive.ofMul ((x ^ c.val : G) : G ⧸ Subgroup.center G) := fun c x ↦
    Additive.toMul.injective <| by
      conv_lhs => rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]
      rw [toMul_nsmul, toMul_ofMul, toMul_ofMul, QuotientGroup.mk_pow]
  exact LinearMap.mk₂ (ZMod p) f
    (fun u₁ u₂ v ↦ by
      obtain ⟨x₁, rfl⟩ := hlift u₁; obtain ⟨x₂, rfl⟩ := hlift u₂; obtain ⟨y, rfl⟩ := hlift v
      change f (Additive.ofMul ((x₁ * x₂ : G) : G ⧸ Subgroup.center G)) _ = _
      rw [hB_eq, hpow_zmod, hB_pow, hB_pow]
      exact commutatorElement_mul_left_of_commutator_le_center hZ.le x₁ x₂ y)
    (fun c u v ↦ by
      obtain ⟨x, rfl⟩ := hlift u; obtain ⟨y, rfl⟩ := hlift v
      rw [hsmul_mk, smul_eq_mul, hB_eq, hpow_mul, hB_pow]
      exact commutatorElement_pow_left_of_commutator_le_center hZ.le x y c.val)
    (fun u v₁ v₂ ↦ by
      obtain ⟨x, rfl⟩ := hlift u; obtain ⟨y₁, rfl⟩ := hlift v₁; obtain ⟨y₂, rfl⟩ := hlift v₂
      change f _ (Additive.ofMul ((y₁ * y₂ : G) : G ⧸ Subgroup.center G)) = _
      rw [hB_eq, hpow_zmod, hB_pow, hB_pow]
      exact commutatorElement_mul_right_of_commutator_le_center hZ.le x y₁ y₂)
    (fun c u v ↦ by
      obtain ⟨x, rfl⟩ := hlift u; obtain ⟨y, rfl⟩ := hlift v
      rw [hsmul_mk, smul_eq_mul, hB_eq, hpow_mul, hB_pow]
      exact commutatorElement_pow_right_of_commutator_le_center hZ.le x y c.val)

private lemma buildQuotientBilin_eq_iff {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (hG : IsExtraspecialPGroup p G) {z : G} (hz : z ∈ Subgroup.center G) (hz1 : z ≠ 1)
    (x y : G) (c : ZMod p) :
    let _ := quotientCenterAddCommGroup hG
    let _ := quotientCenterModule hG
    buildQuotientBilin hG hz hz1 (Additive.ofMul (x : G ⧸ Subgroup.center G))
      (Additive.ofMul (y : G ⧸ Subgroup.center G)) = c ↔ ⁅x, y⁆ = z ^ c.val :=
  hG.commutatorForm_eq_iff hz hz1 x y c

private lemma buildQuotientBilin_isAlt {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (hG : IsExtraspecialPGroup p G) {z : G} (hz : z ∈ Subgroup.center G) (hz1 : z ≠ 1) :
    let _ := quotientCenterAddCommGroup hG
    let _ := quotientCenterModule hG
    (buildQuotientBilin hG hz hz1).IsAlt := by
  dsimp only; let _ := quotientCenterAddCommGroup hG; let _ := quotientCenterModule hG
  intro u; obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (Additive.toMul u)
  rw [(ofMul_toMul u).symm.trans (congrArg Additive.ofMul hx.symm)]
  exact (buildQuotientBilin_eq_iff hG hz hz1 x x 0).mpr
    (by rw [commutatorElement_self, ZMod.val_zero, pow_zero])

private lemma buildQuotientBilin_nondegenerate {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (hG : IsExtraspecialPGroup p G) {z : G} (hz : z ∈ Subgroup.center G) (hz1 : z ≠ 1) :
    let _ := quotientCenterAddCommGroup hG
    let _ := quotientCenterModule hG
    (buildQuotientBilin hG hz hz1).Nondegenerate := by
  dsimp only; let _ := quotientCenterAddCommGroup hG; let _ := quotientCenterModule hG
  have hAlt := buildQuotientBilin_isAlt hG hz hz1
  have hSep : (buildQuotientBilin hG hz hz1).SeparatingLeft := fun u hu ↦ by
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (Additive.toMul u)
    have hu_eq := (ofMul_toMul u).symm.trans (congrArg Additive.ofMul hx.symm)
    have hxc : x ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr fun y ↦ by
      have hy := hu (Additive.ofMul (y : G ⧸ Subgroup.center G)); rw [hu_eq] at hy
      have hcomm := (buildQuotientBilin_eq_iff hG hz hz1 x y 0).mp hy
      rw [ZMod.val_zero, pow_zero] at hcomm
      exact (commutatorElement_eq_one_iff_mul_comm.mp hcomm).symm
    rw [hu_eq, (QuotientGroup.eq_one_iff x).mpr hxc]; rfl
  exact ⟨hSep, fun v hv ↦ hSep v fun u ↦ hAlt.isRefl u v (hv u)⟩

private def quotientCenterSubmodule {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (hG : IsExtraspecialPGroup p G) (H : Subgroup G) :
    let _ := quotientCenterAddCommGroup hG
    let _ := quotientCenterModule hG
    Submodule (ZMod p) (Additive (G ⧸ Subgroup.center G)) :=
  let _ := quotientCenterAddCommGroup hG; let _ := quotientCenterModule hG
  { carrier := {v | Additive.toMul v ∈ H.map (QuotientGroup.mk' (Subgroup.center G))}
    zero_mem' := one_mem (H.map (QuotientGroup.mk' (Subgroup.center G)))
    add_mem' := fun ha hb ↦ (H.map (QuotientGroup.mk' (Subgroup.center G))).mul_mem ha hb
    smul_mem' := fun c {a} ha ↦ by
      change Additive.toMul (c • a) ∈ H.map (QuotientGroup.mk' (Subgroup.center G))
      have hsmul : Additive.toMul (c • a) = (Additive.toMul a) ^ c.val := by
        conv_lhs => rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]
        exact toMul_nsmul c.val a
      rw [hsmul]; exact (H.map (QuotientGroup.mk' (Subgroup.center G))).pow_mem ha c.val }

private lemma natCard_quotientCenterSubmodule {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (hG : IsExtraspecialPGroup p G) (H : Subgroup G) :
    let _ := quotientCenterAddCommGroup hG
    let _ := quotientCenterModule hG
    Nat.card ↥(quotientCenterSubmodule hG H) =
      Nat.card ↥(H.map (QuotientGroup.mk' (Subgroup.center G))) := by
  dsimp only; let _ := quotientCenterAddCommGroup hG; let _ := quotientCenterModule hG
  exact Nat.card_congr
    ⟨fun u ↦ ⟨u.val.toMul, u.property⟩, fun y ↦ ⟨Additive.ofMul y.val, y.property⟩,
      fun u ↦ Subtype.ext (ofMul_toMul u.val), fun y ↦ Subtype.ext (toMul_ofMul y.val)⟩

private lemma exists_nondegenerate_compl_radical {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (B : LinearMap.BilinForm K V) (hAlt : B.IsAlt) (U : Submodule K V) :
    ∃ W : Submodule K V, W ≤ U ∧ Disjoint (U ⊓ B.orthogonal U) W ∧
      (U ⊓ B.orthogonal U) ⊔ W = U ∧ (B.restrict W).Nondegenerate := by
  set R := U ⊓ B.orthogonal U
  obtain ⟨W_in_U, hcompl⟩ := Submodule.exists_isCompl (R.comap U.subtype)
  let W := W_in_U.map U.subtype
  have hW_le : W ≤ U := Submodule.map_subtype_le U W_in_U
  have hdisj : Disjoint R W := by
    rw [Submodule.disjoint_def]; intro v hvR ⟨u, huW, huv⟩
    have huR : u ∈ R.comap U.subtype := by
      rw [Submodule.mem_comap]; exact (huv : (u : V) = v) ▸ hvR
    exact huv ▸ congrArg Subtype.val ((Submodule.mem_bot K).mp (hcompl.disjoint.le_bot ⟨huR, huW⟩))
  have hsup : R ⊔ W = U := by
    refine le_antisymm (sup_le inf_le_left hW_le) fun v hvU ↦ ?_
    obtain ⟨r, hr, w, hw, hrw⟩ := Submodule.mem_sup.mp
      (hcompl.sup_eq_top.symm ▸ Submodule.mem_top : (⟨v, hvU⟩ : ↥U) ∈ R.comap U.subtype ⊔ W_in_U)
    have hv_eq : (r : V) + (w : V) = v := congrArg Subtype.val hrw
    rw [← hv_eq]
    exact Submodule.add_mem_sup (hr : (r : V) ∈ R) ⟨w, hw, rfl⟩
  refine ⟨W, hW_le, hdisj, hsup, B.nondegenerate_restrict_of_disjoint_orthogonal hAlt.isRefl ?_⟩
  rw [Submodule.disjoint_def]; intro w hwW hworth
  have hworth_U : w ∈ B.orthogonal U := by
    rw [LinearMap.BilinForm.mem_orthogonal_iff]; intro u huU
    obtain ⟨r, hrR, w', hw'W, rfl⟩ := Submodule.mem_sup.mp (hsup.symm ▸ huU)
    rw [map_add, LinearMap.add_apply,
      hAlt.isRefl _ _ ((LinearMap.BilinForm.mem_orthogonal_iff.mp hrR.2) w (hW_le hwW)),
      (LinearMap.BilinForm.mem_orthogonal_iff.mp hworth) w' hw'W, add_zero]
  exact (Submodule.mem_bot K).mp (hdisj.le_bot ⟨⟨hW_le hwW, hworth_U⟩, hwW⟩)

private lemma card_map_quotient_center {p : ℕ} {G : Type*} [Group G]
    (hG : IsExtraspecialPGroup p G) (H : Subgroup G) (hZ_le : Subgroup.center G ≤ H) :
    Nat.card ↥(H.map (QuotientGroup.mk' (Subgroup.center G))) * p = Nat.card ↥H := by
  obtain ⟨_, _, _, hZcard⟩ := isExtraspecialPGroup_iff.mp hG
  let π : G →* G ⧸ Subgroup.center G := QuotientGroup.mk' (Subgroup.center G)
  have hsub_card : Nat.card ↥((Subgroup.center G).subgroupOf H) = p := by
    have heq := Nat.card_congr
      (Subgroup.equivMapOfInjective ((Subgroup.center G).subgroupOf H) H.subtype
        H.subtype_injective).toEquiv
    rwa [Subgroup.map_subgroupOf_eq_of_le hZ_le, hZcard] at heq
  have hquot_card : Nat.card (↥H ⧸ (Subgroup.center G).subgroupOf H) = Nat.card ↥(H.map π) := by
    let πH : ↥H →* G ⧸ Subgroup.center G := π.comp H.subtype
    have hker' : πH.ker = (Subgroup.center G).subgroupOf H := by
      ext x; simp [πH, π, MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
    have hrange : πH.range = H.map π := by
      ext y; simp [πH, Subgroup.mem_map]
    rw [← hrange, ← hker']; exact Nat.card_congr (QuotientGroup.quotientKerEquivRange πH).toEquiv
  have heq := Subgroup.card_eq_card_quotient_mul_card_subgroup ((Subgroup.center G).subgroupOf H)
  rw [hquot_card, hsub_card] at heq; exact heq.symm

private noncomputable def mulEquivProdOfCommDisjointSup {H : Type*} [Group H]
    (A B : Subgroup H) (hcomm : ∀ a ∈ A, ∀ b ∈ B, Commute a b)
    (hdisj : Disjoint A B) (hsup : A ⊔ B = ⊤) : H ≃* ↥A × ↥B :=
  let f : ↥A × ↥B →* H :=
    { toFun := fun ab ↦ (ab.1 : H) * (ab.2 : H)
      map_one' := mul_one 1
      map_mul' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ by
        change (a₁ : H) * (a₂ : H) * ((b₁ : H) * (b₂ : H)) =
          (a₁ : H) * (b₁ : H) * ((a₂ : H) * (b₂ : H))
        rw [mul_assoc (a₁ : H) (a₂ : H), ← mul_assoc (a₂ : H) (b₁ : H),
          (hcomm a₂ a₂.property b₁ b₁.property).eq, mul_assoc, mul_assoc] }
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_one]; rintro ⟨a, b⟩ hab
    have haB : (a : H) ∈ B := (eq_inv_of_mul_eq_one_left hab) ▸ inv_mem b.property
    have ha1 : (a : H) = 1 := Subgroup.mem_bot.mp (hdisj.le_bot ⟨a.property, haB⟩)
    exact Prod.ext (Subtype.ext ha1) (Subtype.ext (by simpa [f, ha1] using hab))
  have hf_surj : Function.Surjective f := MonoidHom.range_eq_top.mp <|
    le_antisymm le_top <| hsup ▸ sup_le
      (fun a ha ↦ ⟨(⟨a, ha⟩, 1), by simp [f]⟩) (fun b hb ↦ ⟨(1, ⟨b, hb⟩), by simp [f]⟩)
  (MulEquiv.ofBijective f ⟨hf_inj, hf_surj⟩).symm

private lemma isExtraspecialPGroup_of_nondegenerate_preimage {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [Finite G] (hG : IsExtraspecialPGroup p G)
    {z : G} (hz : z ∈ Subgroup.center G) (hz1 : z ≠ 1)
    (W : let _ := quotientCenterAddCommGroup hG; let _ := quotientCenterModule hG
      Submodule (ZMod p) (Additive (G ⧸ Subgroup.center G)))
    (K : Subgroup G) (hK_mem : ∀ g : G, g ∈ K ↔ Additive.ofMul (g : G ⧸ Subgroup.center G) ∈ W)
    (hK_card : ∃ m, Nat.card ↥K = p ^ m) (hK_pow : ∀ k : ↥K, k ^ p = 1)
    (hnd : let _ := quotientCenterAddCommGroup hG; let _ := quotientCenterModule hG
      ((buildQuotientBilin hG hz hz1).restrict W).Nondegenerate)
    (hW_nt : let _ := quotientCenterAddCommGroup hG; let _ := quotientCenterModule hG
      Nontrivial ↥W) :
    IsExtraspecialPGroup p ↥K ∧ Monoid.exponent ↥K = p := by
  let _ := quotientCenterAddCommGroup hG; let _ := quotientCenterModule hG
  obtain ⟨_, _, hZ, hZcard⟩ := isExtraspecialPGroup_iff.mp hG
  have hp : p.Prime := Fact.out
  let B := buildQuotientBilin hG hz hz1
  have hB_eq := buildQuotientBilin_eq_iff hG hz hz1
  have hZ_le_K : Subgroup.center G ≤ K := fun w hw ↦
    (hK_mem w).mpr (by rw [(QuotientGroup.eq_one_iff w).mpr hw]; exact W.zero_mem)
  have hK_P : IsPGroup p ↥K := by obtain ⟨m, hm⟩ := hK_card; exact IsPGroup.of_card hm
  have hK_center : Subgroup.center ↥K = (Subgroup.center G).subgroupOf K := by
    ext k; constructor
    · intro hk
      have hw0 :
          (⟨Additive.ofMul (k.val : G ⧸ Subgroup.center G),
            (hK_mem k.val).mp k.property⟩ : ↥W) = 0 := by
        refine hnd.1 _ fun w ↦ ?_
        obtain ⟨y, hy_mk⟩ := QuotientGroup.mk_surjective (Additive.toMul w.val)
        have hw_eq := (ofMul_toMul w.val).symm.trans (congrArg Additive.ofMul hy_mk.symm)
        have hcomm : (k : G) * y = y * (k : G) :=
          congrArg Subtype.val (Subgroup.mem_center_iff.mp hk
            ⟨y, (hK_mem y).mpr (hw_eq ▸ w.property)⟩).symm
        have hB0 : B (Additive.ofMul (k.val : G ⧸ Subgroup.center G))
            (Additive.ofMul (y : G ⧸ Subgroup.center G)) = 0 :=
          (hB_eq k.val y 0).mpr (by
            rw [ZMod.val_zero, pow_zero]; exact commutatorElement_eq_one_iff_mul_comm.mpr hcomm)
        simpa [LinearMap.BilinForm.restrict_apply, hw_eq] using hB0
      exact (QuotientGroup.eq_one_iff k.val).mp
        (Additive.ofMul.injective (congrArg Subtype.val hw0))
    · intro hk; exact Subgroup.mem_center_iff.mpr fun y ↦
        Subtype.ext (Subgroup.mem_center_iff.mp hk y.val)
  have hK_center_card : Nat.card ↥(Subgroup.center ↥K) = p := by
    rw [hK_center]
    have heq := Nat.card_congr
      (Subgroup.equivMapOfInjective ((Subgroup.center G).subgroupOf K) K.subtype
        K.subtype_injective).toEquiv
    rwa [Subgroup.map_subgroupOf_eq_of_le hZ_le_K, hZcard] at heq
  have hK_comm_le : commutator ↥K ≤ Subgroup.center ↥K := by
    rw [_root_.commutator_def, Subgroup.commutator_le]; intro a _ b _; rw [hK_center]
    exact hZ.le (_root_.commutator_def G ▸
      Subgroup.commutator_mem_commutator (Subgroup.mem_top a.val) (Subgroup.mem_top b.val))
  have hK_noncomm : ¬ IsMulCommutative ↥K := fun hcomm ↦ by
    obtain ⟨w, hw0⟩ := exists_ne (0 : ↥W)
    refine hw0 (hnd.1 w fun w' ↦ ?_)
    obtain ⟨x, hx_mk⟩ := QuotientGroup.mk_surjective (Additive.toMul w.val)
    obtain ⟨y, hy_mk⟩ := QuotientGroup.mk_surjective (Additive.toMul w'.val)
    have hw_eq := (ofMul_toMul w.val).symm.trans (congrArg Additive.ofMul hx_mk.symm)
    have hw'_eq := (ofMul_toMul w'.val).symm.trans (congrArg Additive.ofMul hy_mk.symm)
    have hxy : x * y = y * x := congrArg Subtype.val
      (@mul_comm' ↥K _ hcomm ⟨x, (hK_mem x).mpr (hw_eq ▸ w.property)⟩
        ⟨y, (hK_mem y).mpr (hw'_eq ▸ w'.property)⟩)
    have hB0 : B (Additive.ofMul (x : G ⧸ Subgroup.center G))
        (Additive.ofMul (y : G ⧸ Subgroup.center G)) = 0 :=
      (hB_eq x y 0).mpr (by
        rw [ZMod.val_zero, pow_zero]; exact commutatorElement_eq_one_iff_mul_comm.mpr hxy)
    simpa [LinearMap.BilinForm.restrict_apply, hw_eq, hw'_eq] using hB0
  have hK_comm_ne_bot : commutator ↥K ≠ ⊥ := fun hbot ↦
    hK_noncomm ⟨⟨fun a b ↦ commutatorElement_eq_one_iff_mul_comm.mp <| Subgroup.mem_bot.mp <|
      hbot ▸ _root_.commutator_def ↥K ▸
        Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)⟩⟩
  have hK_comm_eq_center : commutator ↥K = Subgroup.center ↥K := by
    have hdvd := Subgroup.card_dvd_of_le hK_comm_le; rw [hK_center_card] at hdvd
    have hcard_c : Nat.card ↥(commutator ↥K) = p := (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left
      fun h1 ↦ hK_comm_ne_bot (Subgroup.eq_bot_of_card_eq _ h1)
    exact Subgroup.eq_of_le_of_card_ge hK_comm_le (by rw [hK_center_card, hcard_c])
  have hK_frat : frattini ↥K = commutator ↥K := by
    rw [hK_P.frattini_eq_top_agemo_sup_commutator]
    have hagemo : (⊤ : Subgroup ↥K).agemo p 1 = ⊥ := le_bot_iff.mp <|
      Subgroup.agemo_le_iff.mpr fun x _ ↦ Subgroup.mem_bot.mpr (by simpa [pow_one] using hK_pow x)
    rw [hagemo, bot_sup_eq]
  have hK_exp : Monoid.exponent ↥K = p :=
    (hp.eq_one_or_self_of_dvd _ (Monoid.exponent_dvd_of_forall_pow_eq_one hK_pow)).resolve_left
      fun h1 ↦ hK_noncomm ⟨⟨fun a b ↦ by
        rw [show a = 1 by rw [← pow_one a, ← h1, Monoid.pow_exponent_eq_one],
          show b = 1 by rw [← pow_one b, ← h1, Monoid.pow_exponent_eq_one]]⟩⟩
  exact ⟨isExtraspecialPGroup_iff.mpr ⟨hK_P, hK_frat, hK_comm_eq_center, hK_center_card⟩, hK_exp⟩

end SymplecticHelpers

section OddSplitting

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

/-- **Structural splitting of $\Omega_1(G)$ in odd extraspecial $p$-groups of exponent $p^2$**:
for a finite extraspecial $p$-group $G$ ($p$ an odd prime) of order $p^{2n+1}$ ($n \ge 1$) and
exponent $p^2$:
* if $n = 1$, then $\Omega_1(G) \simeq_* C_p \times C_p$;
* if $n \ge 2$, then there exists an extraspecial $p$-subgroup $K \le G$ of order
  $p^{2(n-1)+1}$ and exponent $p$ such that $\Omega_1(G) \simeq_* C_p \times K$. -/
theorem exists_top_ohm_one_mulEquiv_prod_of_exponent_sq [Finite G] (hp2 : p ≠ 2)
    (hG : IsExtraspecialPGroup p G) {n : ℕ} (hn : 1 ≤ n) (hcard : Nat.card G = p ^ (2 * n + 1))
    (hexp : Monoid.exponent G = p ^ 2) :
    (n = 1 → Nonempty (((⊤ : Subgroup G).ohm p 1) ≃*
        Multiplicative (ZMod p) × Multiplicative (ZMod p))) ∧
      (2 ≤ n → ∃ K : Subgroup G, IsExtraspecialPGroup p K ∧
        Nat.card K = p ^ (2 * (n - 1) + 1) ∧ Monoid.exponent K = p ∧
        Nonempty (((⊤ : Subgroup G).ohm p 1) ≃* Multiplicative (ZMod p) × K)) := by
  obtain ⟨hP, hΦ, hZ, hZcard⟩ := isExtraspecialPGroup_iff.mp hG
  have hp : p.Prime := Fact.out
  set H : Subgroup G := (⊤ : Subgroup G).ohm p 1
  have hH_idx : H.index = p := by
    rcases hG.exponent_eq_prime_or_sq_of_odd hp2 with ⟨hp1, _⟩ | ⟨_, hidx⟩
    · exfalso; have : p ^ 2 = p := hexp.symm.trans hp1; nlinarith [hp.two_le]
    · exact hidx
  have hZ_le_H : Subgroup.center G ≤ H := fun z hz ↦
    (hG.mem_top_ohm_one_iff_of_odd hp2).mpr (hP.pow_prime_eq_one_of_mem_center hΦ hZ hz)
  have hH_card : Nat.card ↥H = p ^ (2 * n) := by
    have hm := H.card_mul_index; rw [hH_idx, hcard, pow_succ] at hm
    exact Nat.mul_right_cancel hp.pos hm
  have _ : Nontrivial ↥(Subgroup.center G) :=
    Finite.one_lt_card_iff_nontrivial.mp (hZcard.symm ▸ hp.one_lt)
  obtain ⟨z₀, hz₀⟩ := exists_ne (1 : Subgroup.center G)
  have hz1 : (z₀ : G) ≠ 1 := fun h ↦ hz₀ (Subtype.ext h)
  let π : G →* G ⧸ Subgroup.center G := QuotientGroup.mk' (Subgroup.center G)
  have hcardQ : Nat.card (G ⧸ Subgroup.center G) = p ^ (2 * n) := by
    have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center G)
    rw [hcard, hZcard, pow_succ] at hm; exact Nat.mul_right_cancel hp.pos hm.symm
  have hHmap_card : Nat.card ↥(H.map π) = p ^ (2 * n - 1) := by
    have hm := card_map_quotient_center hG H hZ_le_H
    rw [hH_card, show p ^ (2 * n) = p ^ (2 * n - 1) * p by rw [← pow_succ]; congr 1; omega] at hm
    exact Nat.mul_right_cancel hp.pos hm
  let _ := quotientCenterAddCommGroup hG; let _ := quotientCenterModule hG
  let B := buildQuotientBilin hG z₀.property hz1
  have hB_eq := buildQuotientBilin_eq_iff hG z₀.property hz1
  have hBalt := buildQuotientBilin_isAlt hG z₀.property hz1
  have hBnd := buildQuotientBilin_nondegenerate hG z₀.property hz1
  have hdimV : Module.finrank (ZMod p) (Additive (G ⧸ Subgroup.center G)) = 2 * n := by
    have hV := Module.natCard_eq_pow_finrank (K := ZMod p) (V := Additive (G ⧸ Subgroup.center G))
    rw [Nat.card_zmod] at hV
    exact Nat.pow_right_injective hp.two_le
      (hV.symm.trans ((Nat.card_congr Additive.toMul).trans hcardQ))
  let U := quotientCenterSubmodule hG H
  have hdimU : Module.finrank (ZMod p) ↥U = 2 * n - 1 := by
    have hU := Module.natCard_eq_pow_finrank (K := ZMod p) (V := ↥U)
    rw [Nat.card_zmod] at hU
    exact Nat.pow_right_injective hp.two_le
      (hU.symm.trans ((natCard_quotientCenterSubmodule hG H).trans hHmap_card))
  let R := U ⊓ B.orthogonal U
  have hdim_orth : Module.finrank (ZMod p) ↥(B.orthogonal U) = 1 := by
    have h := LinearMap.BilinForm.finrank_add_finrank_orthogonal hBalt.isRefl U
    rw [LinearMap.BilinForm.orthogonal_top_eq_bot hBnd, inf_bot_eq, finrank_bot,
      add_zero, hdimU, hdimV] at h
    exact Nat.add_left_cancel (n := 2 * n - 1) (h.trans (by omega))
  have hdimR : Module.finrank (ZMod p) ↥R = 1 := by
    have horth_le : B.orthogonal U ≤ U := by
      by_contra hnot
      have hdisj : Disjoint U (B.orthogonal U) := by
        have hlt : U ⊓ B.orthogonal U < B.orthogonal U := lt_of_le_of_ne inf_le_right fun heq ↦
          hnot (heq ▸ inf_le_left)
        have hlt_dim := Submodule.finrank_lt_finrank_of_lt hlt
        have hdim0 : Module.finrank (ZMod p) ↥(U ⊓ B.orthogonal U) = 0 := by omega
        rw [disjoint_iff]; exact Submodule.finrank_eq_zero.mp hdim0
      have hBaltU : (B.restrict U).IsAlt := fun u ↦ hBalt u.val
      obtain ⟨k, hk⟩ := hBaltU.even_finrank
        (B.nondegenerate_restrict_of_disjoint_orthogonal hBalt.isRefl hdisj)
      rw [hdimU] at hk; omega
    rw [show R = B.orthogonal U from inf_eq_right.mpr horth_le, hdim_orth]
  have _ : Nontrivial ↥R := Module.nontrivial_of_finrank_eq_succ hdimR
  obtain ⟨⟨dbar, hdbar_R⟩, hdbar_ne⟩ := exists_ne (0 : ↥R)
  have hdbar_ne0 : dbar ≠ 0 := fun h ↦ hdbar_ne (Subtype.ext h)
  obtain ⟨d, hdH, hd_mk⟩ := hdbar_R.1
  have hdbar_eq : dbar = Additive.ofMul (d : G ⧸ Subgroup.center G) :=
    (ofMul_toMul dbar).symm.trans (congrArg Additive.ofMul hd_mk.symm)
  have hd_notZ : d ∉ Subgroup.center G := fun hdZ ↦
    hdbar_ne0 (hdbar_eq.trans (by rw [(QuotientGroup.eq_one_iff d).mpr hdZ]; rfl))
  have hd_pow : d ^ p = 1 := (hG.mem_top_ohm_one_iff_of_odd hp2).mp hdH
  have hd_ord : orderOf d = p := orderOf_eq_prime hd_pow fun h ↦ hd_notZ (h ▸ one_mem _)
  have hd_comm_H : ∀ h ∈ H, Commute d h := fun h hh ↦ by
    have hB0 : B dbar (Additive.ofMul (π h)) = 0 :=
      hBalt.isRefl _ _ ((LinearMap.BilinForm.mem_orthogonal_iff.mp hdbar_R.2)
        (Additive.ofMul (π h)) ⟨h, hh, rfl⟩)
    rw [hdbar_eq] at hB0
    have hcomm := (hB_eq d h 0).mp hB0; rw [ZMod.val_zero, pow_zero] at hcomm
    exact commutatorElement_eq_one_iff_mul_comm.mp hcomm
  obtain ⟨W, hW_le_U, hRW_disj, hRW_sup, hB_W_nd⟩ := exists_nondegenerate_compl_radical B hBalt U
  have hdimW : Module.finrank (ZMod p) ↥W = 2 * (n - 1) := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq R W
    rw [hRW_sup, hRW_disj.eq_bot, finrank_bot, add_zero, hdimR, hdimU] at hadd; omega
  let K : Subgroup G :=
    { carrier := {g : G | Additive.ofMul (π g) ∈ W}
      one_mem' := W.zero_mem
      mul_mem' := fun {a b} ha hb ↦ by change Additive.ofMul (π a * π b) ∈ W; exact W.add_mem ha hb
      inv_mem' := fun {a} ha ↦ by change Additive.ofMul (π a)⁻¹ ∈ W; exact W.neg_mem ha }
  have hK_le_H : K ≤ H := fun g hg ↦ by
    obtain ⟨h, hhH, hhg⟩ := hW_le_U hg
    have hgh : g * h⁻¹ ∈ Subgroup.center G := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      change π g * (π h)⁻¹ = 1; rw [hhg, toMul_ofMul, mul_inv_cancel]
    exact (show g = g * h⁻¹ * h by group) ▸ mul_mem (hZ_le_H hgh) hhH
  have hZ_le_K : Subgroup.center G ≤ K := fun z hz ↦ by
    change Additive.ofMul (z : G ⧸ Subgroup.center G) ∈ W
    rw [(QuotientGroup.eq_one_iff z).mpr hz]; exact W.zero_mem
  have hK_card : Nat.card ↥K = p ^ (2 * (n - 1) + 1) := by
    have hKmap_card : Nat.card ↥(K.map π) = p ^ (2 * (n - 1)) := by
      have heq : Nat.card ↥(K.map π) = Nat.card ↥W := Nat.card_congr
        ⟨fun q ↦ ⟨Additive.ofMul q.val, by obtain ⟨g, hg, hgq⟩ := q.property; exact hgq ▸ hg⟩,
         fun w ↦ ⟨w.val.toMul, by
           obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) w.val.toMul
           exact ⟨g, by
             change Additive.ofMul (π g) ∈ W
             rw [hg, ofMul_toMul]; exact w.property, hg⟩⟩,
         fun q ↦ Subtype.ext (toMul_ofMul q.val), fun w ↦ Subtype.ext (ofMul_toMul w.val)⟩
      rw [heq, Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod, hdimW]
    rw [← card_map_quotient_center hG K hZ_le_K, hKmap_card, ← pow_succ]
  have hH_split : Nonempty (↥H ≃* Multiplicative (ZMod p) × ↥K) := by
    let D : Subgroup ↥H := Subgroup.zpowers (⟨d, hdH⟩ : ↥H)
    let K' : Subgroup ↥H := K.subgroupOf H
    have hD_comm : ∀ a ∈ D, ∀ b ∈ K', Commute a b := fun a ha b _ ↦ by
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
      exact Subtype.ext ((hd_comm_H b.val b.property).zpow_left k).eq
    have hD_disj : Disjoint D K' := by
      rw [Subgroup.disjoint_def]; intro x hxD hxK'
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hxD
      have hd_zpow : Additive.ofMul (π (d ^ k)) = (k : ZMod p) • dbar := by
        rw [map_zpow, hdbar_eq, Int.cast_smul_eq_zsmul (ZMod p) k]; exact ofMul_zpow k (π d)
      have h0 : Additive.ofMul (π (d ^ k)) = 0 :=
        (Submodule.mem_bot (ZMod p)).mp (hRW_disj.le_bot ⟨hd_zpow ▸ R.smul_mem _ hdbar_R, hxK'⟩)
      obtain ⟨q, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd k p).mp
        ((smul_eq_zero.mp (hd_zpow.symm.trans h0)).resolve_right hdbar_ne0)
      exact Subtype.ext <| by
        change d ^ ((p : ℤ) * q) = 1; rw [zpow_mul, zpow_natCast, hd_pow, one_zpow]
    have hD_sup : D ⊔ K' = ⊤ := by
      rw [Subgroup.eq_top_iff']; intro x
      have hxRW : Additive.ofMul (π x.val) ∈ R ⊔ W := by
        rw [hRW_sup]; exact ⟨x.val, x.property, rfl⟩
      obtain ⟨r, hrR, w, hwW, hrw⟩ := Submodule.mem_sup.mp hxRW
      have htopR : Submodule.span (ZMod p) {(⟨dbar, hdbar_R⟩ : ↥R)} = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [hdimR, finrank_span_singleton hdbar_ne])
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
        (htopR.symm ▸ Submodule.mem_top : (⟨r, hrR⟩ : ↥R) ∈ _)
      have hr_eq : c • dbar = r := congrArg Subtype.val hc
      let dc : ↥H := (⟨d, hdH⟩ : ↥H) ^ c.val
      have hk_mem : dc⁻¹ * x ∈ K' := by
        change Additive.ofMul (π ((d ^ c.val)⁻¹ * x.val)) ∈ W
        have hdc : Additive.ofMul (π (d ^ c.val)) = c • dbar := by
          rw [map_pow, hdbar_eq, ofMul_pow, ← Nat.cast_smul_eq_nsmul (ZMod p),
            ZMod.natCast_zmod_val]; rfl
        have hstep : Additive.ofMul (π ((d ^ c.val)⁻¹ * x.val)) =
            -(Additive.ofMul (π (d ^ c.val))) + Additive.ofMul (π x.val) := by
          rw [map_mul, map_inv]; rfl
        rw [hstep, hdc, hr_eq, ← hrw, neg_add_cancel_left]; exact hwW
      exact (mul_inv_cancel_left dc x).symm ▸
        Subgroup.mul_mem_sup (pow_mem (Subgroup.mem_zpowers _) c.val) hk_mem
    have hD_ord : orderOf (⟨⟨d, hdH⟩, Subgroup.mem_zpowers _⟩ : ↥D) = p := by
      rw [← Subgroup.orderOf_coe, ← Subgroup.orderOf_coe, hd_ord]
    obtain ⟨eD⟩ := zmodMulEquivOfOrderPrime (fun ⟨_, hx⟩ ↦ by
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx; exact ⟨k, Subtype.ext (by simp)⟩) hD_ord
    exact ⟨(mulEquivProdOfCommDisjointSup D K' hD_comm hD_disj hD_sup).trans
      (MulEquiv.prodCongr eD
        ⟨⟨fun x ↦ ⟨x.val.val, x.property⟩, fun x ↦ ⟨⟨x.val, hK_le_H x.property⟩, x.property⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩,
          fun _ _ ↦ rfl⟩)⟩
  refine ⟨fun hn1 ↦ ?_, fun hn2 ↦ ?_⟩
  · subst hn1
    have hK_ord : orderOf (⟨z₀.val, hZ_le_K z₀.property⟩ : ↥K) = p := by
      rw [← Subgroup.orderOf_coe]
      exact orderOf_eq_prime (hP.pow_prime_eq_one_of_mem_center hΦ hZ z₀.property) hz1
    have hK_gen : ∀ y : ↥K, y ∈ Subgroup.zpowers (⟨z₀.val, hZ_le_K z₀.property⟩ : ↥K) := fun y ↦
      (Subgroup.eq_top_of_card_eq (Subgroup.zpowers (⟨z₀.val, hZ_le_K z₀.property⟩ : ↥K))
        (by rw [Nat.card_zpowers, hK_ord, hK_card]; simp)).symm ▸ Subgroup.mem_top y
    obtain ⟨eH⟩ := hH_split; obtain ⟨eK⟩ := zmodMulEquivOfOrderPrime hK_gen hK_ord
    exact ⟨eH.trans (MulEquiv.prodCongr (MulEquiv.refl _) eK)⟩
  · have hW_nt : Nontrivial ↥W := Module.nontrivial_of_finrank_pos (by rw [hdimW]; omega)
    obtain ⟨hK_es, hK_exp⟩ := isExtraspecialPGroup_of_nondegenerate_preimage hG z₀.property hz1 W K
      (fun _ ↦ Iff.rfl) ⟨2 * (n - 1) + 1, hK_card⟩
      (fun k ↦ Subtype.ext (by
        simpa using (hG.mem_top_ohm_one_iff_of_odd hp2).mp (hK_le_H k.property)))
      hB_W_nd hW_nt
    exact ⟨K, hK_es, hK_card, hK_exp, hH_split⟩

end OddSplitting
end IsExtraspecialPGroup

end
