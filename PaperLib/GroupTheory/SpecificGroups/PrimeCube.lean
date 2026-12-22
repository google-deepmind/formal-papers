module

public import PaperLib.FieldTheory.Galois.FrattiniExtension
public import PaperLib.GroupTheory.SpecificGroups.ModularPGroup

import Mathlib.GroupTheory.IndexNormal
import TauCeti.Data.ZMod.MulCastHom

/-!
# Presentations, Frattini Projections, and Classification of Non-Abelian Groups of Order $p^3$

This module develops universal presentations, recognition isomorphisms, Frattini projections, and
the classification of non-abelian groups of order $p^3$ for odd primes $p$ on the canonical
carriers `TauCeti.HeisenbergGroup (ZMod p)` ($\mathbb{H}_{p^3}$) and
`ModularMaximalCyclicGroup p 0` ($\mathrm{Mod}_{p, 0} = C_{p^2} \rtimes C_p$):

1. **Heisenberg group $\mathbb{H}_{p^3}$**: canonical generators `genU`, `genV`, `genW` with
   $u^p = v^p = w^p = 1$, $wu = uw$, $wv = vw$, $vu = uvw$; exponent $p$ ($p$ odd prime);
   universal homomorphism `liftHomZMod`, recognition isomorphism `liftMulEquivZMod`, and Frattini
   projection `projUVHom` onto $(\mathbb{Z}/p\mathbb{Z})^2$ with kernel `zAxis = frattini`.
2. **Modular group $\mathrm{Mod}_{p, 0}$**: canonical generators `genU`, `genV` with
   $u^{p^2} = v^p = 1$, $vu = u^{p+1} v$; exponent $p^2$ ($p$ prime); universal homomorphism
   `liftHomZero`, recognition isomorphism `liftMulEquivZero`, and Frattini projection `projUVHom`
   onto $(\mathbb{Z}/p\mathbb{Z})^2$ with kernel $\langle u^p \rangle = \Phi(\mathrm{Mod}_{p, 0})$.
3. **Classification ($p$ odd prime) and witnesses**: non-isomorphism
   $\mathbb{H}_{p^3} \not\cong \mathrm{Mod}_{p, 0}$, complete classification
   `nonempty_mulEquiv_heisenberg_or_modular_of_card_eq_prime_cube`, order-$27$ witnesses at
   $p = 3$, and sharpness isomorphism $\mathbb{H}_8 \simeq* \mathrm{Mod}_{2, 0} \simeq* D_4$ at
   $p = 2$.

## Main declarations

* `TauCeti.HeisenbergGroup.genU`, `genV`, `genW`, `exponent_zmod`, `liftHomZMod`,
  `liftHomZMod_injective`, `liftMulEquivZMod`, `projUVHom`, `ker_projUVHom`,
  `frattini_zmod_eq_zAxis`, `isFrattiniExtension_projUVHom`.
* `ModularMaximalCyclicGroup.genU`, `genV`, `orderOf_genU`, `exponent_zero`, `liftHomZero`,
  `liftHomZero_injective`, `liftMulEquivZero`, `projUVHom`, `ker_projUVHom`,
  `isExtraspecialPGroup_zero`, `frattini_zero_eq_zpowers`, `isFrattiniExtension_projUVHom`.
* `not_nonempty_mulEquiv_heisenberg_modular`,
  `nonempty_mulEquiv_heisenberg_or_modular_of_card_eq_prime_cube`,
  `heisenbergGroupZModTwoMulEquivModularTwoZero`, `heisenbergGroupZModTwoMulEquivDihedralFour`.
-/

public section

open Subgroup
open scoped commutatorElement

/-! ### Private Arithmetic & Group Helpers -/

private lemma pow_mod_eq_of_pow_eq_one {G : Type*} [Group G] {x : G} {m : ℕ}
    (hx : x ^ m = 1) (n : ℕ) : x ^ (n % m) = x ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n m]
  rw [pow_add, pow_mul, hx, one_pow, one_mul]

private lemma pow_val_natCast_of_pow_eq_one {G : Type*} [Group G] {x : G} {m : ℕ}
    (hx : x ^ m = 1) (n : ℕ) : x ^ (n : ZMod m).val = x ^ n := by
  rw [ZMod.val_natCast, pow_mod_eq_of_pow_eq_one hx]

private lemma pow_val_add_of_pow_eq_one {G : Type*} [Group G] {x : G} {m : ℕ} [NeZero m]
    (hx : x ^ m = 1) (a b : ZMod m) : x ^ (a + b).val = x ^ a.val * x ^ b.val := by
  rw [ZMod.val_add, pow_mod_eq_of_pow_eq_one hx, pow_add]

private lemma pow_val_one_of_pow_eq_one {G : Type*} [Group G] {x : G} {m : ℕ}
    (hx : x ^ m = 1) : x ^ (1 : ZMod m).val = x := by
  simpa only [Nat.cast_one, pow_one] using pow_val_natCast_of_pow_eq_one hx 1

private lemma dvd_choose_two_of_odd {p : ℕ} (hp : Odd p) : p ∣ p.choose 2 := by
  rw [Nat.choose_two_right, Nat.mul_div_assoc _ (Nat.Odd.sub_odd hp odd_one).two_dvd]
  exact dvd_mul_right p _

private lemma bijective_of_injective_of_natCard_eq {α β : Type*} [Finite α] [Finite β]
    {f : α → β} (hinj : Function.Injective f) (hcard : Nat.card α = Nat.card β) :
    Function.Bijective f := by
  let _ := Fintype.ofFinite α; let _ := Fintype.ofFinite β
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
  exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩

private lemma mul_pow_eq_of_commutator_le_center {G : Type*} [Group G]
    (hc : commutator G ≤ Subgroup.center G) (a b : G) (n : ℕ) :
    (a * b) ^ n = a ^ n * b ^ n * ⁅b, a⁆ ^ n.choose 2 := by
  have hba_center : ⁅b, a⁆ ∈ Subgroup.center G :=
    hc (_root_.commutator_def G ▸
      Subgroup.commutator_mem_commutator (Subgroup.mem_top b) (Subgroup.mem_top a))
  have hcomm : ∀ k : ℕ, ∀ g : G, Commute (⁅b, a⁆ ^ k) g := fun k g ↦
    Commute.pow_left (show Commute ⁅b, a⁆ g from (Subgroup.mem_center_iff.mp hba_center g).symm) k
  have hba_pow : ∀ k : ℕ, b ^ k * a = a * b ^ k * ⁅b, a⁆ ^ k := fun k ↦ by
    have h1 := commutatorElement_pow_left_of_commutator_le_center hc b a k
    calc b ^ k * a = (b ^ k * a * (b ^ k)⁻¹ * a⁻¹) * (a * b ^ k) := by group
      _ = ⁅b, a⁆ ^ k * (a * b ^ k) := by rw [← commutatorElement_def, h1]
      _ = a * b ^ k * ⁅b, a⁆ ^ k := (hcomm k (a * b ^ k)).eq
  induction n with
  | zero => simp
  | succ n ih =>
    calc (a * b) ^ (n + 1)
        = a ^ n * b ^ n * ⁅b, a⁆ ^ n.choose 2 * (a * b) := by rw [pow_succ, ih]
      _ = a ^ n * b ^ n * (a * b) * ⁅b, a⁆ ^ n.choose 2 := by
            rw [mul_assoc (a ^ n * b ^ n), (hcomm _ (a * b)).eq, ← mul_assoc]
      _ = a ^ n * (a * b ^ n * ⁅b, a⁆ ^ n) * b * ⁅b, a⁆ ^ n.choose 2 := by
            simp only [mul_assoc]; rw [← mul_assoc (b ^ n), hba_pow n]; simp only [mul_assoc]
      _ = (a ^ n * a) * (b ^ n * b) * (⁅b, a⁆ ^ n * ⁅b, a⁆ ^ n.choose 2) := by
            simp only [mul_assoc, (hcomm n b).eq]
      _ = a ^ (n + 1) * b ^ (n + 1) * ⁅b, a⁆ ^ (n + 1).choose 2 := by
            rw [← pow_succ a n, ← pow_succ b n, ← pow_add,
              Nat.choose_succ_succ' n 1, Nat.choose_one_right]

private lemma exponent_eq_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Monoid.exponent G = Monoid.exponent H := by
  refine Nat.dvd_antisymm ?_ ?_ <;> rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
  · exact fun g ↦ e.injective (by rw [map_pow, map_one, Monoid.pow_exponent_eq_one])
  · exact fun h ↦ e.symm.injective (by rw [map_pow, map_one, Monoid.pow_exponent_eq_one])

/-! ### 1. Heisenberg Group Presentation, Recognition, and Frattini Projection -/

namespace TauCeti.HeisenbergGroup

/-- Canonical generator $u = (0, 1, 0)$ of `HeisenbergGroup (ZMod p)`. -/
@[expose] def genU (p : ℕ) : HeisenbergGroup (ZMod p) := ⟨0, 1, 0⟩

/-- Canonical generator $v = (1, 0, 0)$ of `HeisenbergGroup (ZMod p)`. -/
@[expose] def genV (p : ℕ) : HeisenbergGroup (ZMod p) := ⟨1, 0, 0⟩

/-- Canonical central generator $w = (0, 0, 1)$ of `HeisenbergGroup (ZMod p)`. -/
@[expose] def genW (p : ℕ) : HeisenbergGroup (ZMod p) := ⟨0, 0, 1⟩

/-- Unfolding equation for `HeisenbergGroup.genU`. -/
theorem genU_def (p : ℕ) : genU p = ⟨0, 1, 0⟩ := rfl

/-- Unfolding equation for `HeisenbergGroup.genV`. -/
theorem genV_def (p : ℕ) : genV p = ⟨1, 0, 0⟩ := rfl

/-- Unfolding equation for `HeisenbergGroup.genW`. -/
theorem genW_def (p : ℕ) : genW p = ⟨0, 0, 1⟩ := rfl

@[simp, grind =] theorem genU_x (p : ℕ) : (genU p).x = 0 := rfl

@[simp, grind =] theorem genU_y (p : ℕ) : (genU p).y = 1 := rfl

@[simp, grind =] theorem genU_z (p : ℕ) : (genU p).z = 0 := rfl

@[simp, grind =] theorem genV_x (p : ℕ) : (genV p).x = 1 := rfl

@[simp, grind =] theorem genV_y (p : ℕ) : (genV p).y = 0 := rfl

@[simp, grind =] theorem genV_z (p : ℕ) : (genV p).z = 0 := rfl

@[simp, grind =] theorem genW_x (p : ℕ) : (genW p).x = 0 := rfl

@[simp, grind =] theorem genW_y (p : ℕ) : (genW p).y = 0 := rfl

@[simp, grind =] theorem genW_z (p : ℕ) : (genW p).z = 1 := rfl

/-- Commutation relation $v u = u v w$ in `HeisenbergGroup (ZMod p)`. -/
theorem genV_mul_genU (p : ℕ) : genV p * genU p = genU p * genV p * genW p := by ext <;> simp

/-- Centrality relation $w u = u w$ in `HeisenbergGroup (ZMod p)`. -/
theorem genW_mul_genU (p : ℕ) : genW p * genU p = genU p * genW p := by ext <;> simp

/-- Centrality relation $w v = v w$ in `HeisenbergGroup (ZMod p)`. -/
theorem genW_mul_genV (p : ℕ) : genW p * genV p = genV p * genW p := by ext <;> simp

/-- The generator `genU p` satisfies $u^p = 1$ in `HeisenbergGroup (ZMod p)`. -/
theorem genU_pow (p : ℕ) : (genU p) ^ p = 1 := by rw [pow_eq]; ext <;> simp

/-- The generator `genV p` satisfies $v^p = 1$ in `HeisenbergGroup (ZMod p)`. -/
theorem genV_pow (p : ℕ) : (genV p) ^ p = 1 := by rw [pow_eq]; ext <;> simp

/-- The central generator `genW p` satisfies $w^p = 1$ in `HeisenbergGroup (ZMod p)`. -/
theorem genW_pow (p : ℕ) : (genW p) ^ p = 1 := by rw [pow_eq]; ext <;> simp

/-- For every odd $p \in \mathbb{N}$, every element of `HeisenbergGroup (ZMod p)` satisfies
$a^p = 1$. -/
theorem pow_eq_one_of_odd {p : ℕ} (hp : Odd p) (a : HeisenbergGroup (ZMod p)) : a ^ p = 1 := by
  have hchoose : (p.choose 2 : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_choose_two_of_odd hp)
  rw [pow_eq]; ext <;> simp [nsmul_eq_mul, hchoose]

/-- For every odd prime $p$, `HeisenbergGroup (ZMod p)` has exponent $p$. -/
theorem exponent_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Monoid.exponent (HeisenbergGroup (ZMod p)) = p := by
  have hp : p.Prime := Fact.out
  have hdvd : Monoid.exponent (HeisenbergGroup (ZMod p)) ∣ p :=
    Monoid.exponent_dvd_of_forall_pow_eq_one (pow_eq_one_of_odd (hp.odd_of_ne_two hp2))
  refine (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left fun h1 ↦ ?_
  have hu1 : genU p = 1 := by rw [← pow_one (genU p), ← h1, Monoid.pow_exponent_eq_one]
  exact one_ne_zero (congrArg HeisenbergGroup.y hu1)

private lemma mul_pow_comm_heisenberg {G : Type*} [Group G] {u v w : G}
    (hwu : w * u = u * w) (hwv : w * v = v * w) (hvu : v * u = u * v * w) :
    ∀ a b : ℕ, v ^ a * u ^ b = u ^ b * v ^ a * w ^ (a * b) := by
  have hcomm_wu : ∀ k : ℕ, w ^ k * u = u * w ^ k := fun k ↦
    (Commute.pow_left (show Commute w u from hwu) k).eq
  have hcomm_w_vpow : ∀ k a : ℕ, w ^ k * v ^ a = v ^ a * w ^ k := fun k a ↦
    ((Commute.pow_left (show Commute w v from hwv) k).pow_right a).eq
  have hv_ub : ∀ b : ℕ, v * u ^ b = u ^ b * v * w ^ b := fun b ↦ by
    induction b with
    | zero => simp
    | succ b ih =>
      calc v * u ^ (b + 1) = (v * u ^ b) * u := by rw [pow_succ, mul_assoc]
        _ = u ^ b * v * (w ^ b * u) := by rw [ih, mul_assoc]
        _ = u ^ b * (u * v * w) * w ^ b := by rw [hcomm_wu b]; simp only [mul_assoc, ← hvu]
        _ = u ^ (b + 1) * v * w ^ (b + 1) := by rw [pow_succ, pow_succ']; simp only [mul_assoc]
  intro a b
  induction a with
  | zero => simp
  | succ a ih =>
    calc v ^ (a + 1) * u ^ b = (v * u ^ b) * v ^ a * w ^ (a * b) := by
            rw [pow_succ', mul_assoc, ih]; simp only [mul_assoc]
      _ = u ^ b * v * (w ^ b * v ^ a) * w ^ (a * b) := by rw [hv_ub b]; simp only [mul_assoc]
      _ = u ^ b * (v * v ^ a) * (w ^ b * w ^ (a * b)) := by
            rw [hcomm_w_vpow b a]; simp only [mul_assoc]
      _ = u ^ b * v ^ (a + 1) * w ^ ((a + 1) * b) := by
            rw [← pow_succ', ← pow_add, show b + a * b = (a + 1) * b by ring]

section LiftHomZMod

variable (p : ℕ) [NeZero p] {G : Type*} [Group G] (u v w : G)
  (hu : u ^ p = 1) (hv : v ^ p = 1) (hw : w ^ p = 1)
  (hwu : w * u = u * w) (hwv : w * v = v * w) (hvu : v * u = u * v * w)

include hu hv hw hwu hwv hvu in
/-- **Universal homomorphism out of `HeisenbergGroup (ZMod p)`**: given $p \neq 0$ and elements
$u, v, w \in G$ satisfying $u^p = v^p = w^p = 1$, $wu = uw$, $wv = vw$, and $vu = uvw$, maps
$(x, y, z) \mapsto u^{\tilde{y}} v^{\tilde{x}} w^{\tilde{z}}$ sending `genU p ↦ u`, `genV p ↦ v`,
`genW p ↦ w`. -/
def liftHomZMod : HeisenbergGroup (ZMod p) →* G where
  toFun a := u ^ a.y.val * v ^ a.x.val * w ^ a.z.val
  map_one' := by simp
  map_mul' a b := by
    have hcomm_w_u : ∀ k m : ℕ, w ^ k * u ^ m = u ^ m * w ^ k := fun k m ↦
      ((Commute.pow_left (show Commute w u from hwu) k).pow_right m).eq
    have hcomm_w_v : ∀ k m : ℕ, w ^ k * v ^ m = v ^ m * w ^ k := fun k m ↦
      ((Commute.pow_left (show Commute w v from hwv) k).pow_right m).eq
    have hz_mul : w ^ (a.z + b.z + a.x * b.y).val =
        w ^ (a.x.val * b.y.val) * w ^ a.z.val * w ^ b.z.val := by
      rw [pow_val_add_of_pow_eq_one hw, pow_val_add_of_pow_eq_one hw, ZMod.val_mul,
        pow_mod_eq_of_pow_eq_one hw]
      simp only [← pow_add]; congr 1; ring
    simp only [mul_x, mul_y, mul_z]
    rw [pow_val_add_of_pow_eq_one hu, pow_val_add_of_pow_eq_one hv, hz_mul]
    calc u ^ a.y.val * u ^ b.y.val * (v ^ a.x.val * v ^ b.x.val) *
            (w ^ (a.x.val * b.y.val) * w ^ a.z.val * w ^ b.z.val)
        = u ^ a.y.val * (u ^ b.y.val * v ^ a.x.val * w ^ (a.x.val * b.y.val)) *
            v ^ b.x.val * w ^ a.z.val * w ^ b.z.val := by
            simp only [mul_assoc]
            rw [← mul_assoc (v ^ b.x.val) (w ^ (a.x.val * b.y.val)),
              ← hcomm_w_v (a.x.val * b.y.val) b.x.val]
            simp only [mul_assoc]
      _ = u ^ a.y.val * v ^ a.x.val * (u ^ b.y.val * v ^ b.x.val * w ^ a.z.val) *
            w ^ b.z.val := by
            rw [← mul_pow_comm_heisenberg hwu hwv hvu a.x.val b.y.val]; simp only [mul_assoc]
      _ = u ^ a.y.val * v ^ a.x.val * w ^ a.z.val *
            (u ^ b.y.val * v ^ b.x.val * w ^ b.z.val) := by
            rw [mul_assoc (u ^ b.y.val), ← hcomm_w_v a.z.val b.x.val,
              ← mul_assoc (u ^ b.y.val), ← hcomm_w_u a.z.val b.y.val]
            simp only [mul_assoc]

/-- Function-level unfolding of `HeisenbergGroup.liftHomZMod`. -/
theorem liftHomZMod_def :
    (liftHomZMod p u v w hu hv hw hwu hwv hvu : HeisenbergGroup (ZMod p) → G) =
      fun a ↦ u ^ a.y.val * v ^ a.x.val * w ^ a.z.val := by rfl

/-- Explicit normal-form evaluation of `HeisenbergGroup.liftHomZMod`. -/
theorem liftHomZMod_apply (a : HeisenbergGroup (ZMod p)) :
    liftHomZMod p u v w hu hv hw hwu hwv hvu a = u ^ a.y.val * v ^ a.x.val * w ^ a.z.val := by rfl

@[simp, grind =] theorem liftHomZMod_genU :
    liftHomZMod p u v w hu hv hw hwu hwv hvu (genU p) = u := by
  simpa only [liftHomZMod_apply, genU_x, genU_y, genU_z, ZMod.val_zero, pow_zero, mul_one] using
    pow_val_one_of_pow_eq_one hu

@[simp, grind =] theorem liftHomZMod_genV :
    liftHomZMod p u v w hu hv hw hwu hwv hvu (genV p) = v := by
  simpa only [liftHomZMod_apply, genV_x, genV_y, genV_z, ZMod.val_zero, pow_zero, one_mul,
    mul_one] using pow_val_one_of_pow_eq_one hv

@[simp, grind =] theorem liftHomZMod_genW :
    liftHomZMod p u v w hu hv hw hwu hwv hvu (genW p) = w := by
  simpa only [liftHomZMod_apply, genW_x, genW_y, genW_z, ZMod.val_zero, pow_zero, one_mul] using
    pow_val_one_of_pow_eq_one hw

end LiftHomZMod

section LiftMulEquivZMod

variable (p : ℕ) [Fact p.Prime] {G : Type*} [Group G] (u v w : G)
  (hu : u ^ p = 1) (hv : v ^ p = 1) (hw : w ^ p = 1)
  (hwu : w * u = u * w) (hwv : w * v = v * w) (hvu : v * u = u * v * w) (hw1 : w ≠ 1)

include hw1 in
/-- For prime $p$, `HeisenbergGroup.liftHomZMod` is injective whenever $w \neq 1$. -/
theorem liftHomZMod_injective :
    Function.Injective (liftHomZMod p u v w hu hv hw hwu hwv hvu) := by
  let φ := liftHomZMod p u v w hu hv hw hwu hwv hvu
  rw [injective_iff_map_eq_one]; intro a ha
  have hord : orderOf w = p := orderOf_eq_prime hw hw1
  have hz_zero : ∀ c : ZMod p, w ^ c.val = 1 → c = 0 := fun c hc ↦ by
    have hdvd : p ∣ c.val := by have h := orderOf_dvd_of_pow_eq_one hc; rwa [hord] at h
    exact (ZMod.val_eq_zero c).mp (Nat.eq_zero_of_dvd_of_lt hdvd c.val_lt)
  have hax : a.x = 0 := hz_zero a.x <| by
    have h1 : φ ⁅a, genU p⁆ = 1 := by rw [map_commutatorElement, ha, commutatorElement_one_left]
    rw [show ⁅a, genU p⁆ = ⟨0, 0, a.x⟩ by rw [commutatorElement_eq]; ext <;> simp,
      liftHomZMod_apply] at h1
    simpa only [ZMod.val_zero, pow_zero, one_mul] using h1
  have hay : a.y = 0 := hz_zero a.y <| by
    have h1 : φ ⁅genV p, a⁆ = 1 := by rw [map_commutatorElement, ha, commutatorElement_one_right]
    rw [show ⁅genV p, a⁆ = ⟨0, 0, a.y⟩ by rw [commutatorElement_eq]; ext <;> simp,
      liftHomZMod_apply] at h1
    simpa only [ZMod.val_zero, pow_zero, one_mul] using h1
  have haz : a.z = 0 := hz_zero a.z <| by
    simpa only [liftHomZMod_apply, hax, hay, ZMod.val_zero, pow_zero, one_mul] using ha
  ext <;> simp [hax, hay, haz]

variable (hcard : Nat.card G = p ^ 3)

include hu hv hw hwu hwv hvu hw1 hcard in
/-- **Universal recognition isomorphism for `HeisenbergGroup (ZMod p)`**: for prime $p$ and a group
$G$ of order $p^3$ with elements $u, v, w \in G$ satisfying $u^p = v^p = w^p = 1$, $wu = uw$,
$wv = vw$, $vu = uvw$, and $w \neq 1$, `liftHomZMod` is an isomorphism
`HeisenbergGroup (ZMod p) ≃* G`. -/
noncomputable def liftMulEquivZMod : HeisenbergGroup (ZMod p) ≃* G :=
  MulEquiv.ofBijective (liftHomZMod p u v w hu hv hw hwu hwv hvu) <| by
    have hp : p.Prime := Fact.out
    have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 3 hp.ne_zero)
    exact bijective_of_injective_of_natCard_eq
      (liftHomZMod_injective p u v w hu hv hw hwu hwv hvu hw1)
      (by rw [card_eq, Nat.card_zmod, hcard])

/-- Evaluation of `HeisenbergGroup.liftMulEquivZMod` agrees with `liftHomZMod`. -/
theorem liftMulEquivZMod_apply (a : HeisenbergGroup (ZMod p)) :
    liftMulEquivZMod p u v w hu hv hw hwu hwv hvu hw1 hcard a =
      u ^ a.y.val * v ^ a.x.val * w ^ a.z.val := by
  simp only [liftMulEquivZMod, MulEquiv.ofBijective_apply, liftHomZMod_apply]

@[simp, grind =] theorem liftMulEquivZMod_genU :
    liftMulEquivZMod p u v w hu hv hw hwu hwv hvu hw1 hcard (genU p) = u := by
  simp only [liftMulEquivZMod, MulEquiv.ofBijective_apply, liftHomZMod_genU]

@[simp, grind =] theorem liftMulEquivZMod_genV :
    liftMulEquivZMod p u v w hu hv hw hwu hwv hvu hw1 hcard (genV p) = v := by
  simp only [liftMulEquivZMod, MulEquiv.ofBijective_apply, liftHomZMod_genV]

@[simp, grind =] theorem liftMulEquivZMod_genW :
    liftMulEquivZMod p u v w hu hv hw hwu hwv hvu hw1 hcard (genW p) = w := by
  simp only [liftMulEquivZMod, MulEquiv.ofBijective_apply, liftHomZMod_genW]

@[simp] theorem liftMulEquivZMod_symm_u :
    (liftMulEquivZMod p u v w hu hv hw hwu hwv hvu hw1 hcard).symm u = genU p := by
  rw [MulEquiv.symm_apply_eq, liftMulEquivZMod_genU]

@[simp] theorem liftMulEquivZMod_symm_v :
    (liftMulEquivZMod p u v w hu hv hw hwu hwv hvu hw1 hcard).symm v = genV p := by
  rw [MulEquiv.symm_apply_eq, liftMulEquivZMod_genV]

@[simp] theorem liftMulEquivZMod_symm_w :
    (liftMulEquivZMod p u v w hu hv hw hwu hwv hvu hw1 hcard).symm w = genW p := by
  rw [MulEquiv.symm_apply_eq, liftMulEquivZMod_genW]

end LiftMulEquivZMod

/-- Canonical Frattini projection `HeisenbergGroup (ZMod p) →* Multiplicative (ZMod p) ×
Multiplicative (ZMod p)` sending $(x, y, z) \mapsto (\mathrm{ofAdd}\, y, \mathrm{ofAdd}\, x)$. -/
@[expose] def projUVHom (p : ℕ) :
    HeisenbergGroup (ZMod p) →* Multiplicative (ZMod p) × Multiplicative (ZMod p) where
  toFun a := (Multiplicative.ofAdd a.y, Multiplicative.ofAdd a.x)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Function-level unfolding of `HeisenbergGroup.projUVHom`. -/
theorem projUVHom_def (p : ℕ) :
    (projUVHom p : HeisenbergGroup (ZMod p) →
      Multiplicative (ZMod p) × Multiplicative (ZMod p)) =
      fun a ↦ (Multiplicative.ofAdd a.y, Multiplicative.ofAdd a.x) := rfl

@[simp, grind =] theorem projUVHom_apply (p : ℕ) (a : HeisenbergGroup (ZMod p)) :
    projUVHom p a = (Multiplicative.ofAdd a.y, Multiplicative.ofAdd a.x) := rfl

/-- `projUVHom p` maps `genU p` to `(ofAdd 1, 1)`. -/
theorem projUVHom_genU (p : ℕ) : projUVHom p (genU p) = (Multiplicative.ofAdd 1, 1) := rfl

/-- `projUVHom p` maps `genV p` to `(1, ofAdd 1)`. -/
theorem projUVHom_genV (p : ℕ) : projUVHom p (genV p) = (1, Multiplicative.ofAdd 1) := rfl

/-- `projUVHom p` maps `genW p` to `(1, 1)`. -/
theorem projUVHom_genW (p : ℕ) : projUVHom p (genW p) = (1, 1) := rfl

/-- `HeisenbergGroup.projUVHom p` is surjective for all $p \in \mathbb{N}$. -/
theorem projUVHom_surjective (p : ℕ) : Function.Surjective (projUVHom p) := fun ⟨a, b⟩ ↦
  ⟨⟨Multiplicative.toAdd b, Multiplicative.toAdd a, 0⟩, by simp⟩

/-- The kernel of `HeisenbergGroup.projUVHom p` is `zAxis`. -/
theorem ker_projUVHom (p : ℕ) : (projUVHom p).ker = zAxis := by
  ext a
  simp only [MonoidHom.mem_ker, projUVHom_apply, Prod.mk_eq_one, mem_zAxis_iff,
    ← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff, and_comm]

/-- For every prime $p$, the Frattini subgroup of `HeisenbergGroup (ZMod p)` equals `zAxis`. -/
theorem frattini_zmod_eq_zAxis (p : ℕ) [Fact p.Prime] :
    frattini (HeisenbergGroup (ZMod p)) = zAxis :=
  (isExtraspecialPGroup_iff.mp (isExtraspecialPGroup_heisenbergGroup_zmod (p := p))).2.1.trans
    commutator_eq_zAxis

/-- For every prime $p$, `HeisenbergGroup.projUVHom p` is a Frattini extension. -/
theorem isFrattiniExtension_projUVHom (p : ℕ) [Fact p.Prime] :
    (projUVHom p).IsFrattiniExtension :=
  ⟨projUVHom_surjective p, by rw [ker_projUVHom, frattini_zmod_eq_zAxis]⟩

end TauCeti.HeisenbergGroup

/-! ### 2. Modular Group `ModularMaximalCyclicGroup p 0` Presentation and Frattini Projection -/

namespace ModularMaximalCyclicGroup

/-- Canonical base generator $u = \mathrm{inl}(\mathrm{ofAdd}\, 1)$ of order $p^2$ in
`ModularMaximalCyclicGroup p 0`. -/
@[expose] def genU (p : ℕ) : ModularMaximalCyclicGroup p 0 :=
  SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod (p ^ 2)))

/-- Canonical acting generator $v = \mathrm{inr}(\mathrm{ofAdd}\, 1)$ of order $p$ in
`ModularMaximalCyclicGroup p 0`. -/
@[expose] def genV (p : ℕ) : ModularMaximalCyclicGroup p 0 :=
  SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod p))

/-- Unfolding equation for `ModularMaximalCyclicGroup.genU`. -/
theorem genU_def (p : ℕ) :
    genU p = SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod (p ^ 2))) := rfl

/-- Unfolding equation for `ModularMaximalCyclicGroup.genV`. -/
theorem genV_def (p : ℕ) :
    genV p = SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod p)) := rfl

@[simp, grind =]
theorem left_genU (p : ℕ) : (genU p).left = Multiplicative.ofAdd (1 : ZMod (p ^ 2)) := rfl

@[simp, grind =] theorem right_genU (p : ℕ) : (genU p).right = 1 := rfl

@[simp, grind =] theorem left_genV (p : ℕ) : (genV p).left = 1 := rfl

@[simp, grind =]
theorem right_genV (p : ℕ) : (genV p).right = Multiplicative.ofAdd (1 : ZMod p) := rfl

private lemma genU_pow_prime (p : ℕ) :
    (genU p) ^ p = SemidirectProduct.inl (Multiplicative.ofAdd (p : ZMod (p ^ 2))) := by
  rw [genU_def, ← map_pow]; congr 1; exact Multiplicative.toAdd.injective (by simp [nsmul_eq_mul])

/-- The base generator `genU p` satisfies $u^{p^2} = 1$ in `ModularMaximalCyclicGroup p 0`. -/
theorem genU_pow_sq (p : ℕ) : (genU p) ^ (p ^ 2) = 1 := by
  rw [genU_def, ← map_pow,
    show (Multiplicative.ofAdd (1 : ZMod (p ^ 2))) ^ (p ^ 2) = 1 from
      Multiplicative.toAdd.injective (by simp [nsmul_eq_mul]), map_one]

/-- The acting generator `genV p` satisfies $v^p = 1$ in `ModularMaximalCyclicGroup p 0`. -/
theorem genV_pow (p : ℕ) : (genV p) ^ p = 1 := by
  rw [genV_def, ← map_pow,
    show (Multiplicative.ofAdd (1 : ZMod p)) ^ p = 1 from
      Multiplicative.toAdd.injective (by simp [nsmul_eq_mul]), map_one]

/-- Presentation conjugation relation $v u = u^{p+1} v$ in `ModularMaximalCyclicGroup p 0`. -/
theorem genV_mul_genU (p : ℕ) : genV p * genU p = (genU p) ^ (p + 1) * genV p := by
  have hconj := SplitMetacyclicGroup.conj_s_inl (p ^ 2) p (scaleUnit p 0) (scaleUnit_pow p 0) 1
  have hupow : (genU p) ^ (p + 1) =
      SemidirectProduct.inl (Multiplicative.ofAdd ((scaleUnit p 0 : ZMod (p ^ 2)) * 1)) := by
    rw [genU_def, ← map_pow]; congr 1
    exact Multiplicative.toAdd.injective (by simp [nsmul_eq_mul, add_comm])
  change SplitMetacyclicGroup.s (p ^ 2) p (scaleUnit p 0) (scaleUnit_pow p 0) *
      SemidirectProduct.inl (Multiplicative.ofAdd 1) =
    (genU p) ^ (p + 1) * SplitMetacyclicGroup.s (p ^ 2) p (scaleUnit p 0) (scaleUnit_pow p 0)
  rw [hupow, ← hconj, inv_mul_cancel_right]

/-- For every prime $p$, $u^p \neq 1$ in `ModularMaximalCyclicGroup p 0`. -/
theorem genU_pow_prime_ne_one {p : ℕ} [Fact p.Prime] : (genU p) ^ p ≠ 1 := fun h ↦ by
  have hp : p.Prime := Fact.out
  have hl := congrArg (fun g : ModularMaximalCyclicGroup p 0 ↦ Multiplicative.toAdd g.left) h
  rw [genU_pow_prime, SemidirectProduct.left_inl, SemidirectProduct.one_left,
    toAdd_ofAdd, toAdd_one] at hl
  exact (Nat.le_of_dvd hp.pos ((ZMod.natCast_eq_zero_iff p (p ^ 2)).mp hl)).not_gt
    (by nlinarith [hp.one_lt])

/-- For every prime $p$, every element of `ModularMaximalCyclicGroup p 0` satisfies
$g^{p^2} = 1$. -/
theorem pow_sq_eq_one {p : ℕ} [Fact p.Prime] (g : ModularMaximalCyclicGroup p 0) :
    g ^ (p ^ 2) = 1 := by
  have hp : p.Prime := Fact.out
  rw [show g ^ (p ^ 2) = (g ^ p) ^ p by rw [← pow_mul]; exact congrArg (g ^ ·) (sq p)]
  rcases eq_or_ne p 2 with rfl | hp2
  · rw [sq_two 0 g, ← map_pow]
    set t : ZMod (2 ^ 2) := Multiplicative.toAdd g.left *
      (1 + ((Multiplicative.toAdd g.right).val : ZMod (2 ^ 2)) * (2 : ZMod (2 ^ 2)) ^ 0)
    have h1 : (Multiplicative.ofAdd (2 * t)) ^ 2 = 1 := Multiplicative.toAdd.injective <| by
      simp only [toAdd_pow, toAdd_ofAdd, toAdd_one, nsmul_eq_mul, Nat.cast_ofNat]
      calc (2 : ZMod (2 ^ 2)) * (2 * t) = (4 : ZMod (2 ^ 2)) * t := by ring
        _ = 0 := by rw [show (4 : ZMod (2 ^ 2)) = 0 by decide, zero_mul]
    rw [show 2 * Multiplicative.toAdd g.left * (1 + ((Multiplicative.toAdd g.right).val :
        ZMod (2 ^ 2)) * (2 : ZMod (2 ^ 2)) ^ 0) = 2 * t by ring, h1, map_one]
  · rw [pow_of_odd (hp.odd_of_ne_two hp2) g, ← map_pow,
      show (Multiplicative.ofAdd ((p : ZMod (p ^ 2)) * Multiplicative.toAdd g.left)) ^ p = 1 from
        Multiplicative.toAdd.injective <| by
          simp only [toAdd_pow, toAdd_ofAdd, toAdd_one, nsmul_eq_mul]
          rw [← mul_assoc, ← sq, ← Nat.cast_pow, ZMod.natCast_self, zero_mul], map_one]

/-- For every prime $p$, `genU p` has exact order $p^2$ in `ModularMaximalCyclicGroup p 0`. -/
theorem orderOf_genU {p : ℕ} [Fact p.Prime] : orderOf (genU p) = p ^ 2 := by
  have hp : p.Prime := Fact.out
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one (genU_pow_sq p))
  have hk2 : k = 2 := by
    by_contra hk_ne
    have hdiv : orderOf (genU p) ∣ p := by
      rw [hk_eq]; simpa only [pow_one] using pow_dvd_pow p (by omega : k ≤ 1)
    exact genU_pow_prime_ne_one (orderOf_dvd_iff_pow_eq_one.mp hdiv)
  rw [hk_eq, hk2]

/-- For every prime $p$, `ModularMaximalCyclicGroup p 0` has exponent $p^2$. -/
theorem exponent_zero (p : ℕ) [Fact p.Prime] :
    Monoid.exponent (ModularMaximalCyclicGroup p 0) = p ^ 2 := by
  refine Nat.dvd_antisymm (Monoid.exponent_dvd_of_forall_pow_eq_one pow_sq_eq_one) ?_
  have hdvd := Monoid.order_dvd_exponent (genU p); rwa [orderOf_genU] at hdvd

private lemma conj_pow_modular {G : Type*} [Group G] {p : ℕ} {u v : G}
    (hu : u ^ (p ^ 2) = 1) (hvu : v * u = u ^ (p + 1) * v) :
    ∀ j : ℕ, v ^ j * u * (v ^ j)⁻¹ = u ^ (1 + j * p) := by
  have h1 : v * u * v⁻¹ = u ^ (p + 1) := by rw [hvu, mul_inv_cancel_right]
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    calc v ^ (j + 1) * u * (v ^ (j + 1))⁻¹
        = v * (v ^ j * u * (v ^ j)⁻¹) * v⁻¹ := by rw [pow_succ', mul_inv_rev]; group
      _ = u ^ ((p + 1) * (1 + j * p)) := by rw [ih, ← conj_pow, h1, ← pow_mul]
      _ = u ^ (1 + (j + 1) * p + p ^ 2 * j) := by congr 1; ring
      _ = u ^ (1 + (j + 1) * p) := by rw [pow_add, pow_mul, hu, one_pow, mul_one]

section LiftHomZero

variable (p : ℕ) [NeZero p] {G : Type*} [Group G] (u v : G)
  (hu : u ^ (p ^ 2) = 1) (hv : v ^ p = 1) (hvu : v * u = u ^ (p + 1) * v)

include hu hv hvu in
/-- **Universal homomorphism out of `ModularMaximalCyclicGroup p 0`**: given $p \neq 0$ and
elements $u, v \in G$ satisfying $u^{p^2} = 1$, $v^p = 1$, and $v u = u^{p+1} v$, constructs the
unique homomorphism `ModularMaximalCyclicGroup p 0 →* G` sending `genU p ↦ u` and `genV p ↦ v`. -/
def liftHomZero : ModularMaximalCyclicGroup p 0 →* G :=
  SemidirectProduct.lift
    { toFun := fun a ↦ u ^ (Multiplicative.toAdd a).val
      map_one' := by simp
      map_mul' := fun a b ↦ pow_val_add_of_pow_eq_one hu (Multiplicative.toAdd a) _ }
    { toFun := fun b ↦ v ^ (Multiplicative.toAdd b).val
      map_one' := by simp
      map_mul' := fun a b ↦ pow_val_add_of_pow_eq_one hv (Multiplicative.toAdd a) _ }
    fun y ↦ MonoidHom.ext fun x ↦ by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        MonoidHom.coe_mk, OneHom.coe_mk]
      rw [SplitMetacyclicGroup.action_apply_toAdd, ZMod.cast_eq_val, zpow_natCast,
        val_scaleUnit_pow, pow_one]
      set j : ℕ := (Multiplicative.toAdd y).val; set i : ℕ := (Multiplicative.toAdd x).val
      have hmul : (1 + (j : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) * Multiplicative.toAdd x =
          (((1 + j * p) * i : ℕ) : ZMod (p ^ 2)) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      rw [hmul, pow_val_natCast_of_pow_eq_one hu, ← conj_pow, conj_pow_modular hu hvu j, ← pow_mul]

/-- Function-level unfolding of `ModularMaximalCyclicGroup.liftHomZero`. -/
theorem liftHomZero_def :
    (liftHomZero p u v hu hv hvu : ModularMaximalCyclicGroup p 0 → G) =
      fun g ↦ u ^ (Multiplicative.toAdd g.left).val * v ^ (Multiplicative.toAdd g.right).val := by
  rfl

/-- Explicit normal-form evaluation of `ModularMaximalCyclicGroup.liftHomZero`. -/
theorem liftHomZero_apply (g : ModularMaximalCyclicGroup p 0) :
    liftHomZero p u v hu hv hvu g =
      u ^ (Multiplicative.toAdd g.left).val * v ^ (Multiplicative.toAdd g.right).val := by rfl

@[simp, grind =] theorem liftHomZero_genU : liftHomZero p u v hu hv hvu (genU p) = u := by
  rw [liftHomZero_apply, left_genU, right_genU, toAdd_ofAdd, toAdd_one, ZMod.val_zero, pow_zero,
    mul_one, pow_val_one_of_pow_eq_one hu]

@[simp, grind =] theorem liftHomZero_genV : liftHomZero p u v hu hv hvu (genV p) = v := by
  rw [liftHomZero_apply, left_genV, right_genV, toAdd_one, toAdd_ofAdd, ZMod.val_zero, pow_zero,
    one_mul, pow_val_one_of_pow_eq_one hv]

end LiftHomZero

section LiftMulEquivZero

variable (p : ℕ) [Fact p.Prime] {G : Type*} [Group G] (u v : G)
  (hu : u ^ (p ^ 2) = 1) (hup : u ^ p ≠ 1) (hv : v ^ p = 1) (hvu : v * u = u ^ (p + 1) * v)

include hup in
/-- For prime $p$, `ModularMaximalCyclicGroup.liftHomZero` is injective whenever $u^p \neq 1$. -/
theorem liftHomZero_injective : Function.Injective (liftHomZero p u v hu hv hvu) := by
  have hp : p.Prime := Fact.out
  have hord_u : orderOf u = p ^ 2 := by
    obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hu)
    have hk2 : k = 2 := by
      by_contra hk_ne
      have hdiv : orderOf u ∣ p := by
        rw [hk_eq]; simpa only [pow_one] using pow_dvd_pow p (by omega : k ≤ 1)
      exact hup (orderOf_dvd_iff_pow_eq_one.mp hdiv)
    rw [hk_eq, hk2]
  rw [injective_iff_map_eq_one]; intro g hg
  rw [liftHomZero_apply] at hg
  set i : ℕ := (Multiplicative.toAdd g.left).val; set j : ℕ := (Multiplicative.toAdd g.right).val
  have hcomm_vj_u : v ^ j * u * (v ^ j)⁻¹ = u := by
    rw [eq_inv_of_mul_eq_one_right hg, inv_inv, mul_assoc, ← pow_mul_comm', inv_mul_cancel_left]
  have hpow_jp : u ^ (j * p) = 1 := by
    have h1 := hcomm_vj_u.symm.trans (conj_pow_modular hu hvu j)
    rw [pow_add, pow_one] at h1; exact mul_left_cancel (a := u) (by rw [mul_one, ← h1])
  have hdvd_j : p ∣ j := by
    have hdvd : p ^ 2 ∣ j * p := hord_u ▸ orderOf_dvd_of_pow_eq_one hpow_jp
    rw [sq, mul_comm j p] at hdvd; exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd
  have hj0 : j = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_j (Multiplicative.toAdd g.right).val_lt
  have hui : u ^ i = 1 := by simpa [hj0] using hg
  have hi0 : i = 0 := Nat.eq_zero_of_dvd_of_lt
    (hord_u ▸ orderOf_dvd_of_pow_eq_one hui) (Multiplicative.toAdd g.left).val_lt
  exact SemidirectProduct.ext (Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).mp hi0))
    (Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).mp hj0))

variable (hcard : Nat.card G = p ^ 3)

include hu hup hv hvu hcard in
/-- **Universal recognition isomorphism for `ModularMaximalCyclicGroup p 0`**: for prime $p$ and a
group $G$ of order $p^3$ with elements $u, v \in G$ satisfying $u^{p^2} = 1$, $u^p \neq 1$,
$v^p = 1$, and $v u = u^{p+1} v$, `liftHomZero` is an isomorphism
`ModularMaximalCyclicGroup p 0 ≃* G`. -/
noncomputable def liftMulEquivZero : ModularMaximalCyclicGroup p 0 ≃* G :=
  MulEquiv.ofBijective (liftHomZero p u v hu hv hvu) <| by
    have hp : p.Prime := Fact.out
    have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 3 hp.ne_zero)
    exact bijective_of_injective_of_natCard_eq
      (liftHomZero_injective p u v hu hup hv hvu) (by rw [nat_card, hcard])

/-- Evaluation of `ModularMaximalCyclicGroup.liftMulEquivZero` agrees with `liftHomZero`. -/
theorem liftMulEquivZero_apply (g : ModularMaximalCyclicGroup p 0) :
    liftMulEquivZero p u v hu hup hv hvu hcard g =
      u ^ (Multiplicative.toAdd g.left).val * v ^ (Multiplicative.toAdd g.right).val := by
  simp only [liftMulEquivZero, MulEquiv.ofBijective_apply, liftHomZero_apply]

@[simp, grind =] theorem liftMulEquivZero_genU :
    liftMulEquivZero p u v hu hup hv hvu hcard (genU p) = u := by
  simp only [liftMulEquivZero, MulEquiv.ofBijective_apply, liftHomZero_genU]

@[simp, grind =] theorem liftMulEquivZero_genV :
    liftMulEquivZero p u v hu hup hv hvu hcard (genV p) = v := by
  simp only [liftMulEquivZero, MulEquiv.ofBijective_apply, liftHomZero_genV]

@[simp] theorem liftMulEquivZero_symm_u :
    (liftMulEquivZero p u v hu hup hv hvu hcard).symm u = genU p := by
  rw [MulEquiv.symm_apply_eq, liftMulEquivZero_genU]

@[simp] theorem liftMulEquivZero_symm_v :
    (liftMulEquivZero p u v hu hup hv hvu hcard).symm v = genV p := by
  rw [MulEquiv.symm_apply_eq, liftMulEquivZero_genV]

end LiftMulEquivZero

/-- Canonical Frattini projection `ModularMaximalCyclicGroup p 0 →* Multiplicative (ZMod p) ×
Multiplicative (ZMod p)` sending `genU p ↦ (ofAdd 1, 1)` and `genV p ↦ (1, ofAdd 1)`. -/
@[expose] def projUVHom (p : ℕ) :
    ModularMaximalCyclicGroup p 0 →* Multiplicative (ZMod p) × Multiplicative (ZMod p) where
  toFun g :=
    (Multiplicative.ofAdd
        (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) (Multiplicative.toAdd g.left)),
      g.right)
  map_one' := Prod.ext (by simp) rfl
  map_mul' g₁ g₂ := by
    let π := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
    refine Prod.ext ?_ rfl
    change Multiplicative.ofAdd (π (Multiplicative.toAdd (g₁ * g₂).left)) =
      Multiplicative.ofAdd (π (Multiplicative.toAdd g₁.left)) *
        Multiplicative.ofAdd (π (Multiplicative.toAdd g₂.left))
    rw [← ofAdd_add]; congr 1
    simp only [SemidirectProduct.mul_left, toAdd_mul, SplitMetacyclicGroup.action_apply_toAdd,
      map_add, map_mul]
    have hπp : π (p : ZMod (p ^ 2)) = 0 := by rw [map_natCast, ZMod.natCast_self]
    have hu1 : π (((scaleUnit p 0 ^ (ZMod.cast (Multiplicative.toAdd g₁.right) : ℤ) :
        (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2))) = 1 := by
      cases (ZMod.cast (Multiplicative.toAdd g₁.right) : ℤ) with
      | ofNat n =>
        rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, map_pow]; simp [hπp]
      | negSucc n =>
        rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, map_pow]; simp [hπp]
    rw [hu1, one_mul]

/-- Function-level unfolding of `ModularMaximalCyclicGroup.projUVHom`. -/
theorem projUVHom_def (p : ℕ) :
    (projUVHom p : ModularMaximalCyclicGroup p 0 →
      Multiplicative (ZMod p) × Multiplicative (ZMod p)) = fun g ↦
      (Multiplicative.ofAdd
          (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
            (Multiplicative.toAdd g.left)),
        g.right) := rfl

@[simp, grind =] theorem projUVHom_apply (p : ℕ) (g : ModularMaximalCyclicGroup p 0) :
    projUVHom p g =
      (Multiplicative.ofAdd
          (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
            (Multiplicative.toAdd g.left)),
        g.right) := rfl

/-- `projUVHom p` maps `genU p` to `(ofAdd 1, 1)`. -/
theorem projUVHom_genU (p : ℕ) : projUVHom p (genU p) = (Multiplicative.ofAdd 1, 1) := by
  simp [genU_def]

/-- `projUVHom p` maps `genV p` to `(1, ofAdd 1)`. -/
theorem projUVHom_genV (p : ℕ) : projUVHom p (genV p) = (1, Multiplicative.ofAdd 1) := by
  simp [genV_def]

/-- `ModularMaximalCyclicGroup.projUVHom p` is surjective for all $p \in \mathbb{N}$. -/
theorem projUVHom_surjective (p : ℕ) : Function.Surjective (projUVHom p) := fun ⟨a, b⟩ ↦
  ⟨⟨Multiplicative.ofAdd ((ZMod.cast (Multiplicative.toAdd a) : ℤ) : ZMod (p ^ 2)), b⟩,
    Prod.ext (by simp) rfl⟩

/-- The kernel of `ModularMaximalCyclicGroup.projUVHom p` equals $\langle u^p \rangle$. -/
theorem ker_projUVHom (p : ℕ) : (projUVHom p).ker = Subgroup.zpowers ((genU p) ^ p) := by
  rw [genU_pow_prime]; ext g
  rw [MonoidHom.mem_ker, SplitMetacyclicGroup.mem_zpowers_inl_ofAdd_iff, projUVHom_apply,
    Prod.mk_eq_one, ← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff,
    ZMod.exact_mulCastHom_castHom p (sq p).symm, Set.mem_range, ZMod.intCast_surjective.exists]
  simp only [ZMod.mulCastHom_intCast]
  exact ⟨fun ⟨⟨q, hq⟩, hr⟩ ↦ ⟨q, SemidirectProduct.ext
      (Multiplicative.toAdd.injective (by simpa [mul_comm] using hq.symm)) hr⟩,
    fun ⟨i, hi⟩ ↦ hi ▸ ⟨⟨ZMod.cast i, by simp [mul_comm]⟩, rfl⟩⟩

/-- For every prime $p$, `ModularMaximalCyclicGroup p 0` is an extraspecial $p$-group. -/
theorem isExtraspecialPGroup_zero (p : ℕ) [Fact p.Prime] :
    IsExtraspecialPGroup p (ModularMaximalCyclicGroup p 0) :=
  (isExtraspecialPGroup_iff_not_isMulCommutative_of_natCard_eq_prime_cube (nat_card p 0)).mpr
    (not_isMulCommutative Fact.out 0)

/-- For every prime $p$, the Frattini subgroup of `ModularMaximalCyclicGroup p 0` equals
$\langle u^p \rangle$. -/
theorem frattini_zero_eq_zpowers (p : ℕ) [Fact p.Prime] :
    frattini (ModularMaximalCyclicGroup p 0) = Subgroup.zpowers ((genU p) ^ p) := by
  rw [(isExtraspecialPGroup_iff.mp (isExtraspecialPGroup_zero p)).2.1, commutator_eq_zpowers,
    pow_one, genU_pow_prime]

/-- For every prime $p$, `ModularMaximalCyclicGroup.projUVHom p` is a Frattini extension. -/
theorem isFrattiniExtension_projUVHom (p : ℕ) [Fact p.Prime] :
    (projUVHom p).IsFrattiniExtension :=
  ⟨projUVHom_surjective p, by rw [ker_projUVHom, frattini_zero_eq_zpowers]⟩

end ModularMaximalCyclicGroup

/-! ### 3. Classification of Non-Abelian Groups of Order $p^3$ ($p$ Odd Prime) and Witnesses -/

section Classification

/-- For every odd prime $p$, `TauCeti.HeisenbergGroup (ZMod p)` and
`ModularMaximalCyclicGroup p 0` are not isomorphic (they have exponents $p$ and $p^2$). -/
theorem not_nonempty_mulEquiv_heisenberg_modular (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ¬ Nonempty (TauCeti.HeisenbergGroup (ZMod p) ≃* ModularMaximalCyclicGroup p 0) := by
  rintro ⟨e⟩
  have hp : p.Prime := Fact.out
  have hexp := exponent_eq_of_mulEquiv e
  rw [TauCeti.HeisenbergGroup.exponent_zmod hp2, ModularMaximalCyclicGroup.exponent_zero] at hexp
  nlinarith [hp.one_lt]

private lemma exists_modular_mulEquiv_of_pow_ne_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {G : Type*} [Group G] [Finite G] (hcard : Nat.card G = p ^ 3)
    (hE : IsExtraspecialPGroup p G) {u : G} (hup : u ^ p ≠ 1) :
    Nonempty (G ≃* ModularMaximalCyclicGroup p 0) := by
  have hp : p.Prime := Fact.out
  obtain ⟨hP, hΦ, hZ, hcardZ⟩ := isExtraspecialPGroup_iff.mp hE
  have hpow_Z : ∀ x : G, x ^ p ∈ Subgroup.center G := hP.pow_prime_mem_center hΦ hZ
  have hZ_pow : ∀ {z : G}, z ∈ Subgroup.center G → z ^ p = 1 :=
    hP.pow_prime_eq_one_of_mem_center hΦ hZ
  have hcomm_pow := hP.commutatorElement_pow_prime_eq_one hΦ hZ
  have hu_sq : u ^ (p ^ 2) = 1 := by rw [sq, pow_mul]; exact hZ_pow (hpow_Z u)
  let powP : G →* Subgroup.center G :=
    { toFun := fun g ↦ ⟨g ^ p, hpow_Z g⟩
      map_one' := Subtype.ext (one_pow p)
      map_mul' := fun a b ↦ Subtype.ext <| by
        change (a * b) ^ p = a ^ p * b ^ p
        rw [mul_pow_eq_of_commutator_le_center hZ.le]
        obtain ⟨q, hq⟩ := dvd_choose_two_of_odd (hp.odd_of_ne_two hp2)
        rw [hq, pow_mul, hcomm_pow b a, one_pow, mul_one] }
  let K : Subgroup G := powP.ker
  have hrange_card : Nat.card powP.range = p := by
    have hdvd : Nat.card powP.range ∣ p := by
      simpa only [hcardZ] using Subgroup.card_subgroup_dvd_card powP.range
    refine (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left fun h1 ↦ ?_
    have hbot : powP.range = ⊥ := Subgroup.eq_bot_of_card_eq _ h1
    have hpow1 : powP u = 1 := Subgroup.mem_bot.mp (hbot ▸ MonoidHom.mem_range.mpr ⟨u, rfl⟩)
    exact hup (congrArg Subtype.val hpow1)
  have hK_idx : K.index = p := by rw [Subgroup.index_ker, hrange_card]
  have hK_card : Nat.card K = p ^ 2 := by
    have hmul := K.card_mul_index; rw [hcard, hK_idx] at hmul
    exact Nat.mul_right_cancel hp.pos (by rw [hmul]; ring)
  have hZ_le_K : Subgroup.center G ≤ K := fun z hz ↦ MonoidHom.mem_ker.mpr (Subtype.ext (hZ_pow hz))
  have hZ_lt_K : Subgroup.center G < K := lt_of_le_of_ne hZ_le_K fun heq ↦ by
    have hc := hcardZ; rw [heq, hK_card] at hc; nlinarith [hp.one_lt]
  obtain ⟨v₀, hv₀_K, hv₀_nZ⟩ := exists_mem_notMem_of_lt hZ_lt_K
  have hv₀_pow : v₀ ^ p = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hv₀_K)
  have hZ_sup_v₀ : Subgroup.center G ⊔ Subgroup.zpowers v₀ = K := by
    have hle : Subgroup.center G ⊔ Subgroup.zpowers v₀ ≤ K :=
      sup_le hZ_le_K (Subgroup.zpowers_le.mpr hv₀_K)
    have hlt : Subgroup.center G < Subgroup.center G ⊔ Subgroup.zpowers v₀ :=
      lt_of_le_of_ne le_sup_left fun heq ↦
        hv₀_nZ (heq ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers v₀))
    obtain ⟨r, hr_le, hr_eq⟩ := (Nat.dvd_prime_pow hp).mp (hK_card ▸ Subgroup.card_dvd_of_le hle)
    have hcard_gt : p < Nat.card ↥(Subgroup.center G ⊔ Subgroup.zpowers v₀) := by
      by_contra hle_card
      exact hlt.ne (Subgroup.eq_of_le_of_card_ge le_sup_left (hcardZ.symm ▸ not_lt.mp hle_card))
    have hr2 : r = 2 := by
      by_contra hr_ne
      have : p ^ r ≤ p ^ 1 := Nat.pow_le_pow_right hp.pos (by omega)
      rw [← hr_eq, pow_one] at this; omega
    exact Subgroup.eq_of_le_of_card_ge hle (by rw [hK_card, hr_eq, hr2])
  have hK_sup_u : K ⊔ Subgroup.zpowers u = ⊤ := by
    have hu_nK : u ∉ K := fun h ↦ hup (congrArg Subtype.val (MonoidHom.mem_ker.mp h))
    exact (Subgroup.isCoatom_of_index_prime (hK_idx ▸ hp)).2 _ (lt_of_le_of_ne le_sup_left
      fun heq ↦ hu_nK (heq ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers u)))
  have hcomm_ne : ⁅v₀, u⁆ ≠ 1 := fun h1 ↦ hv₀_nZ <| by
    have hle_cent : Subgroup.center G ⊔ Subgroup.zpowers v₀ ⊔ Subgroup.zpowers u ≤
        Subgroup.centralizer {v₀} :=
      sup_le (sup_le (fun z hz ↦ Subgroup.mem_centralizer_iff.mpr fun _ h ↦
          h ▸ Subgroup.mem_center_iff.mp hz v₀)
        (Subgroup.zpowers_le.mpr (Subgroup.mem_centralizer_iff.mpr fun _ h ↦ h ▸ rfl)))
        (Subgroup.zpowers_le.mpr (Subgroup.mem_centralizer_iff.mpr fun _ h ↦
          h ▸ commutatorElement_eq_one_iff_mul_comm.mp h1))
    rw [hZ_sup_v₀, hK_sup_u, top_le_iff] at hle_cent
    exact Subgroup.mem_center_iff.mpr fun g ↦
      (Subgroup.mem_centralizer_iff.mp (hle_cent ▸ Subgroup.mem_top g) v₀ rfl).symm
  have hup_zpowers : Subgroup.zpowers (⟨u ^ p, hpow_Z u⟩ : Subgroup.center G) = ⊤ := by
    have hord : orderOf (⟨u ^ p, hpow_Z u⟩ : Subgroup.center G) = p :=
      orderOf_eq_prime (Subtype.ext (hZ_pow (hpow_Z u))) fun h ↦ hup (congrArg Subtype.val h)
    exact Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord, hcardZ])
  have hcomm_Z : ⁅v₀, u⁆ ∈ Subgroup.center G :=
    hZ.le (_root_.commutator_def G ▸
      Subgroup.commutator_mem_commutator (Subgroup.mem_top v₀) (Subgroup.mem_top u))
  obtain ⟨kℤ, hkℤ⟩ := Subgroup.mem_zpowers_iff.mp
    (hup_zpowers.symm ▸ Subgroup.mem_top (⟨⁅v₀, u⁆, hcomm_Z⟩ : Subgroup.center G))
  have hkℤ_val : (u ^ p) ^ kℤ = ⁅v₀, u⁆ := congrArg Subtype.val hkℤ
  set k : ℕ := (kℤ : ZMod p).val
  have hk_eq : (u ^ p) ^ k = ⁅v₀, u⁆ := by
    obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((k : ℤ) - kℤ) p).mp
      (by push_cast; exact sub_eq_zero.mpr (by simp [k]))
    rw [← zpow_natCast, show (k : ℤ) = kℤ + p * q by linarith, zpow_add, zpow_mul, zpow_natCast,
      hZ_pow (hpow_Z u), one_zpow, mul_one, hkℤ_val]
  have hk_ne : (k : ZMod p) ≠ 0 := fun h0 ↦ by
    obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff k p).mp h0
    rw [hq, pow_mul, hZ_pow (hpow_Z u), one_pow] at hk_eq; exact hcomm_ne hk_eq.symm
  set m : ℕ := ((k : ZMod p)⁻¹).val; set v : G := v₀ ^ m
  have hv_pow : v ^ p = 1 := by rw [← pow_mul, mul_comm m p, pow_mul, hv₀_pow, one_pow]
  have hcomm_vu : ⁅v, u⁆ = u ^ p := by
    rw [commutatorElement_pow_left_of_commutator_le_center hZ.le, ← hk_eq, ← pow_mul]
    nth_rw 2 [← pow_one (u ^ p)]
    rw [pow_eq_pow_iff_modEq, orderOf_eq_prime (hZ_pow (hpow_Z u)) hup,
      ← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_one,
      show (m : ZMod p) = (k : ZMod p)⁻¹ from ZMod.natCast_zmod_val _, mul_inv_cancel₀ hk_ne]
  have hvu : v * u = u ^ (p + 1) * v := by
    calc v * u = (v * u * v⁻¹ * u⁻¹) * (u * v) := by group
      _ = u ^ p * (u * v) := by rw [← commutatorElement_def, hcomm_vu]
      _ = u ^ (p + 1) * v := by rw [pow_succ, mul_assoc]
  exact ⟨(ModularMaximalCyclicGroup.liftMulEquivZero p u v hu_sq hup hv_pow hvu hcard).symm⟩

/-- **Classification of non-abelian groups of order $p^3$ for odd primes $p$**: every non-abelian
group $G$ of cardinality $p^3$ ($p$ an odd prime) is isomorphic either to the Heisenberg group
`TauCeti.HeisenbergGroup (ZMod p)` (exponent $p$) or to the modular maximal-cyclic group
`ModularMaximalCyclicGroup p 0` (exponent $p^2$). -/
theorem nonempty_mulEquiv_heisenberg_or_modular_of_card_eq_prime_cube {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) {G : Type*} [Group G] (hcard : Nat.card G = p ^ 3)
    (hnc : ¬ IsMulCommutative G) :
    Nonempty (G ≃* TauCeti.HeisenbergGroup (ZMod p)) ∨
      Nonempty (G ≃* ModularMaximalCyclicGroup p 0) := by
  have hp : p.Prime := Fact.out
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 3 hp.ne_zero)
  have hE : IsExtraspecialPGroup p G :=
    (isExtraspecialPGroup_iff_not_isMulCommutative_of_natCard_eq_prime_cube hcard).mpr hnc
  by_cases hexp : ∀ g : G, g ^ p = 1
  · left
    obtain ⟨-, -, hZ, -⟩ := isExtraspecialPGroup_iff.mp hE
    have hex_nc : ∃ u v : G, v * u ≠ u * v := by
      by_contra h; push Not at h; exact hnc ⟨⟨fun a b ↦ h b a⟩⟩
    obtain ⟨u, v, hvu_ne⟩ := hex_nc
    set w : G := ⁅v, u⁆
    have hw_Z : w ∈ Subgroup.center G :=
      hZ.le (_root_.commutator_def G ▸
        Subgroup.commutator_mem_commutator (Subgroup.mem_top v) (Subgroup.mem_top u))
    have hvu : v * u = u * v * w := by
      calc v * u = (v * u * v⁻¹ * u⁻¹) * (u * v) := by group
        _ = w * (u * v) := by rw [← commutatorElement_def]
        _ = u * v * w := (Subgroup.mem_center_iff.mp hw_Z (u * v)).symm
    exact ⟨(TauCeti.HeisenbergGroup.liftMulEquivZMod p u v w
      (hexp u) (hexp v) (hexp w) (Subgroup.mem_center_iff.mp hw_Z u).symm
      (Subgroup.mem_center_iff.mp hw_Z v).symm hvu
      (fun h1 ↦ hvu_ne (by simpa [h1] using hvu)) hcard).symm⟩
  · right; push Not at hexp; obtain ⟨u, hup⟩ := hexp
    exact exists_modular_mulEquiv_of_pow_ne_one hp2 hcard hE hup

/-! ### Concrete `[Nontrivial]` Witnesses at $p = 3$ and Sharpness at $p = 2$ -/

/-- Concrete witness at $p = 3$: `TauCeti.HeisenbergGroup (ZMod 3)` has cardinality $27$. -/
theorem natCard_heisenbergGroup_zmod_three_eq :
    Nat.card (TauCeti.HeisenbergGroup (ZMod 3)) = 27 := by
  rw [TauCeti.HeisenbergGroup.card_eq, Nat.card_zmod]; norm_num

/-- Concrete witness at $p = 3$: `ModularMaximalCyclicGroup 3 0` has cardinality $27$. -/
theorem natCard_modularMaximalCyclicGroup_three_zero :
    Nat.card (ModularMaximalCyclicGroup 3 0) = 27 := by
  rw [ModularMaximalCyclicGroup.nat_card]; norm_num

/-- Concrete witness at $p = 3$: `TauCeti.HeisenbergGroup (ZMod 3)` is non-commutative. -/
theorem not_isMulCommutative_heisenbergGroup_zmod_three :
    ¬ IsMulCommutative (TauCeti.HeisenbergGroup (ZMod 3)) :=
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  (isExtraspecialPGroup_heisenbergGroup_zmod (p := 3)).not_isMulCommutative

/-- Concrete witness at $p = 3$: `ModularMaximalCyclicGroup 3 0` is non-commutative. -/
theorem not_isMulCommutative_modularMaximalCyclicGroup_three_zero :
    ¬ IsMulCommutative (ModularMaximalCyclicGroup 3 0) :=
  ModularMaximalCyclicGroup.not_isMulCommutative (by decide : Nat.Prime 3) 0

/-- Concrete witness at $p = 3$: the two non-abelian groups of order $27$,
`TauCeti.HeisenbergGroup (ZMod 3)` and `ModularMaximalCyclicGroup 3 0`, are non-isomorphic. -/
theorem not_nonempty_mulEquiv_heisenberg_modular_three :
    ¬ Nonempty (TauCeti.HeisenbergGroup (ZMod 3) ≃* ModularMaximalCyclicGroup 3 0) :=
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  not_nonempty_mulEquiv_heisenberg_modular 3 (by decide)

private lemma modularTwoZero_heisenberg_relations :
    let u := ModularMaximalCyclicGroup.genV 2
    let v := ModularMaximalCyclicGroup.genU 2 * ModularMaximalCyclicGroup.genV 2
    let w := (ModularMaximalCyclicGroup.genU 2) ^ 2
    u ^ 2 = 1 ∧ v ^ 2 = 1 ∧ w ^ 2 = 1 ∧ w * u = u * w ∧ w * v = v * w ∧ v * u = u * v * w ∧
      w ≠ 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let a := ModularMaximalCyclicGroup.genU 2; let s := ModularMaximalCyclicGroup.genV 2
  have ha4 : a ^ 4 = 1 := ModularMaximalCyclicGroup.genU_pow_sq 2
  have hs2 : s ^ 2 = 1 := ModularMaximalCyclicGroup.genV_pow 2
  have hsa : s * a = a ^ 3 * s := ModularMaximalCyclicGroup.genV_mul_genU 2
  have hcomm_a2_s : a ^ 2 * s = s * a ^ 2 := by
    symm
    calc s * a ^ 2 = (s * a) * a := by rw [pow_two a, mul_assoc]
      _ = (a ^ 3 * s) * a := by rw [hsa]
      _ = a ^ 3 * (a ^ 3 * s) := by rw [mul_assoc, hsa]
      _ = a ^ 4 * a ^ 2 * s := by rw [← mul_assoc, ← pow_add, ← pow_add]
      _ = a ^ 2 * s := by rw [ha4, one_mul]
  refine ⟨hs2, ?_, by rw [← pow_mul]; exact ha4, hcomm_a2_s, ?_, ?_,
    ModularMaximalCyclicGroup.genU_pow_prime_ne_one (p := 2)⟩
  · calc (a * s) ^ 2 = a * (s * a) * s := by rw [pow_two (a * s)]; group
      _ = (a * a ^ 3) * (s * s) := by rw [hsa]; group
      _ = 1 := by rw [← pow_succ', ← pow_two s, ha4, hs2, mul_one]
  · rw [← mul_assoc, pow_mul_comm', mul_assoc, hcomm_a2_s, mul_assoc]
  · calc (a * s) * s = a := by rw [mul_assoc, ← pow_two s, hs2, mul_one]
      _ = a ^ 4 * a := by rw [ha4, one_mul]
      _ = a ^ 3 * s ^ 2 * a ^ 2 := by rw [hs2, mul_one, ← pow_succ, ← pow_add]
      _ = (a ^ 3 * s) * s * a ^ 2 := by rw [pow_two s]; group
      _ = s * (a * s) * a ^ 2 := by rw [← hsa]; group

/-- **Sharpness witness at $p = 2$**: when $p = 2$ (where the odd-prime hypothesis fails),
`TauCeti.HeisenbergGroup (ZMod 2)` is isomorphic to `ModularMaximalCyclicGroup 2 0` (both
isomorphic to $D_4$). -/
noncomputable def heisenbergGroupZModTwoMulEquivModularTwoZero :
    TauCeti.HeisenbergGroup (ZMod 2) ≃* ModularMaximalCyclicGroup 2 0 :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  TauCeti.HeisenbergGroup.liftMulEquivZMod 2
    (ModularMaximalCyclicGroup.genV 2)
    (ModularMaximalCyclicGroup.genU 2 * ModularMaximalCyclicGroup.genV 2)
    ((ModularMaximalCyclicGroup.genU 2) ^ 2)
    modularTwoZero_heisenberg_relations.1 modularTwoZero_heisenberg_relations.2.1
    modularTwoZero_heisenberg_relations.2.2.1 modularTwoZero_heisenberg_relations.2.2.2.1
    modularTwoZero_heisenberg_relations.2.2.2.2.1 modularTwoZero_heisenberg_relations.2.2.2.2.2.1
    modularTwoZero_heisenberg_relations.2.2.2.2.2.2 (ModularMaximalCyclicGroup.nat_card 2 0)

@[simp] theorem heisenbergGroupZModTwoMulEquivModularTwoZero_genU :
    heisenbergGroupZModTwoMulEquivModularTwoZero (TauCeti.HeisenbergGroup.genU 2) =
      ModularMaximalCyclicGroup.genV 2 := by
  simp only [heisenbergGroupZModTwoMulEquivModularTwoZero,
    TauCeti.HeisenbergGroup.liftMulEquivZMod_genU]

@[simp] theorem heisenbergGroupZModTwoMulEquivModularTwoZero_genV :
    heisenbergGroupZModTwoMulEquivModularTwoZero (TauCeti.HeisenbergGroup.genV 2) =
      ModularMaximalCyclicGroup.genU 2 * ModularMaximalCyclicGroup.genV 2 := by
  simp only [heisenbergGroupZModTwoMulEquivModularTwoZero,
    TauCeti.HeisenbergGroup.liftMulEquivZMod_genV]

@[simp] theorem heisenbergGroupZModTwoMulEquivModularTwoZero_genW :
    heisenbergGroupZModTwoMulEquivModularTwoZero (TauCeti.HeisenbergGroup.genW 2) =
      (ModularMaximalCyclicGroup.genU 2) ^ 2 := by
  simp only [heisenbergGroupZModTwoMulEquivModularTwoZero,
    TauCeti.HeisenbergGroup.liftMulEquivZMod_genW]

/-- At $p = 2$, `TauCeti.HeisenbergGroup (ZMod 2)` is isomorphic to `DihedralGroup 4`. -/
noncomputable def heisenbergGroupZModTwoMulEquivDihedralFour :
    TauCeti.HeisenbergGroup (ZMod 2) ≃* DihedralGroup 4 :=
  heisenbergGroupZModTwoMulEquivModularTwoZero.trans
    ModularMaximalCyclicGroup.mulEquivDihedralFour

end Classification

end
