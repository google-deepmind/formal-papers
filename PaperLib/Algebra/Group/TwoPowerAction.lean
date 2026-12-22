module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import TauCeti.Algebra.Group.ElementaryTwoQuotient.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.NoncommRing

/-!
# Conjugation Norm Operators and Elementary 2-Rank Stabilization

This module develops the group-theoretic and $\mathbb{F}_2$-linear algebra engine underlying
2-rank stabilization under $2$-power automorphisms:

1. **Conjugation and norm operators on an abelian normal subgroup $X \triangleleft G$**:
   given $\gamma \in G$, defines `TwoPowerAction.conjAct`, `TwoPowerAction.conjComm`, and the
   multiplicative norm operator `TwoPowerAction.nuPow` ($x \mapsto \prod_{s=0}^{t-1} \gamma^s x
   \gamma^{-s}$), proving the twisted power identity
   `TwoPowerAction.mul_zpow_eq_nuPow` ($(x \gamma)^t = \nu_t(x) \gamma^t$), the commutator norm
   identity `TwoPowerAction.nuPow_conjComm`, normality
   `TwoPowerAction.map_subtype_nuPow_sup_normal`, and the quotient isomorphism
   `TwoPowerAction.quotientNuPowEquiv`.
2. **$\mathbb{F}_2$-linear nilpotency and 2-rank stabilization**: proves
   `TwoPowerAction.twoRank_quotient_nuPow_stabilizes`, showing that if $\varphi^{2^d} = \mathrm{id}$
   on a finite commutative group $X$ and $\mathrm{rk}_2(X / \nu_{2^j}(Y)) =
   \mathrm{rk}_2(X / \nu_{2^{j+1}}(Y))$ for a subgroup $Y \ge [X, \varphi]$, then
   $\mathrm{rk}_2(X / \nu_{2^m}(Y)) = \mathrm{rk}_2(X / \nu_{2^j}(Y))$ for all $m \ge j$.

## Main declarations

* `TwoPowerAction.conjAct`, `TwoPowerAction.conjComm`, `TwoPowerAction.nuPow`: conjugation,
  conjugation-commutator, and multiplicative norm operators on $X \triangleleft G$.
* `TwoPowerAction.mul_zpow_eq_nuPow`, `TwoPowerAction.nuPow_conjComm`: power and commutator
  identities for `TwoPowerAction.nuPow`.
* `TwoPowerAction.map_subtype_nuPow_sup_normal`, `TwoPowerAction.quotientNuPowEquiv`: normality of
  coinvariant subgroups in $X \langle \gamma^t \rangle$ and quotient equivalence.
* `TwoPowerAction.twoRank_quotient_nuPow_stabilizes`: Fukuda-type elementary 2-rank stabilization
  for $2$-power endomorphisms of finite abelian groups.

## References

* Mohamed Mahmoud Chems-Eddin, *The rank of the 2-class group of some fields with large degree*,
  arXiv:2001.00865 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open TauCeti

namespace TwoPowerAction

/-! ### 1. Conjugation and norm operators on an abelian normal subgroup -/

section ConjugationNorm

/-- Conjugation by `γ : G` restricted to a normal subgroup `X : Subgroup G`. -/
def conjAct {G : Type*} [Group G] (X : Subgroup G) [hN : X.Normal] (γ : G) : X →* X where
  toFun x := ⟨γ * (x : G) * γ⁻¹, hN.conj_mem (x : G) x.property γ⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp [mul_assoc])

/-- Coercion of `conjAct X γ x` to the ambient group `G`. -/
@[simp]
theorem conjAct_apply_coe {G : Type*} [Group G] (X : Subgroup G) [X.Normal] (γ : G) (x : X) :
    ((conjAct X γ x : X) : G) = γ * (x : G) * γ⁻¹ := by rfl

/-- Coercion of the $t$-fold iterate `(conjAct X γ)^[t] x` to `G`. -/
@[simp]
theorem conjAct_iterate_coe {G : Type*} [Group G] (X : Subgroup G) [X.Normal] (γ : G) (t : ℕ)
    (x : X) : (((conjAct X γ)^[t] x : X) : G) = γ ^ t * (x : G) * (γ ^ t)⁻¹ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', conjAct_apply_coe, ih, pow_succ', mul_inv_rev]; group

/-- The commutator-difference homomorphism $x \mapsto x \cdot (\gamma x \gamma^{-1})^{-1}$ on a
commutative normal subgroup `X`. -/
def conjComm {G : Type*} [Group G] (X : Subgroup G) [X.Normal] (hX : ∀ x y : X, x * y = y * x)
    (γ : G) : X →* X where
  toFun x := x * (conjAct X γ x)⁻¹
  map_one' := by simp
  map_mul' x y := by let _ : CommGroup X := { mul_comm := hX }; rw [map_mul, mul_inv]; ac_rfl

/-- Application formula for `TwoPowerAction.conjComm`. -/
@[simp]
theorem conjComm_apply {G : Type*} [Group G] (X : Subgroup G) [X.Normal]
    (hX : ∀ x y : X, x * y = y * x) (γ : G) (x : X) :
    conjComm X hX γ x = x * (conjAct X γ x)⁻¹ := by rfl

/-- The multiplicative conjugation norm operator $\nu_t(x) = \prod_{s=0}^{t-1} \gamma^s x
\gamma^{-s}$ on a commutative normal subgroup `X`. -/
def nuPow {G : Type*} [Group G] (X : Subgroup G) [X.Normal] (hX : ∀ x y : X, x * y = y * x)
    (γ : G) : ℕ → (X →* X)
  | 0 => 1
  | t + 1 =>
    { toFun := fun x ↦ x * conjAct X γ (nuPow X hX γ t x)
      map_one' := by simp
      map_mul' := fun x y ↦ by
        let _ : CommGroup X := { mul_comm := hX }; rw [map_mul, map_mul]; ac_rfl }

/-- Value of `nuPow` at `0`. -/
@[simp]
theorem nuPow_zero {G : Type*} [Group G] (X : Subgroup G) [X.Normal]
    (hX : ∀ x y : X, x * y = y * x) (γ : G) (x : X) : nuPow X hX γ 0 x = 1 := by rfl

/-- Recursive evaluation formula for `nuPow` at `t + 1`. -/
@[simp]
theorem nuPow_succ {G : Type*} [Group G] (X : Subgroup G) [X.Normal]
    (hX : ∀ x y : X, x * y = y * x) (γ : G) (t : ℕ) (x : X) :
    nuPow X hX γ (t + 1) x = x * conjAct X γ (nuPow X hX γ t x) := by rfl

/-- Twisted power formula: $((x : G) \cdot \gamma)^t = (\nu_t(x) : G) \cdot \gamma^t$. -/
theorem mul_zpow_eq_nuPow {G : Type*} [Group G] (X : Subgroup G) [X.Normal]
    (hX : ∀ x y : X, x * y = y * x) (γ : G) (x : X) (t : ℕ) :
    ((x : G) * γ) ^ t = (nuPow X hX γ t x : G) * γ ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', ih, nuPow_succ, Subgroup.coe_mul, conjAct_apply_coe, pow_succ']; group

/-- Norm of a conjugation-commutator telescopes to $x \cdot (\gamma^t x \gamma^{-t})^{-1}$. -/
theorem nuPow_conjComm {G : Type*} [Group G] (X : Subgroup G) [X.Normal]
    (hX : ∀ x y : X, x * y = y * x) (γ : G) (t : ℕ) (x : X) :
    nuPow X hX γ t (conjComm X hX γ x) = x * ((conjAct X γ)^[t] x)⁻¹ := by
  let _ : CommGroup X := { mul_comm := hX }
  induction t with
  | zero => simp
  | succ t ih =>
    rw [nuPow_succ, ih, map_mul, map_inv, Function.iterate_succ_apply']
    change (x * (conjAct X γ x)⁻¹) *
      (conjAct X γ x * (conjAct X γ ((conjAct X γ)^[t] x))⁻¹) =
      x * (conjAct X γ ((conjAct X γ)^[t] x))⁻¹
    group

private theorem nuPow_conjAct_mem_map {G : Type*} [Group G] (X : Subgroup G)
    [X.Normal] (hX : ∀ x y : X, x * y = y * x) (γ : G) (Y : Subgroup X)
    (hconj : (conjComm X hX γ).range ≤ Y) (t : ℕ) :
    ∀ h ∈ Y.map (nuPow X hX γ t), (conjAct X γ)^[t] h ∈ Y.map (nuPow X hX γ t) := by
  intro h hh
  have h1 : h * ((conjAct X γ)^[t] h)⁻¹ ∈ Y.map (nuPow X hX γ t) := by
    rw [← nuPow_conjComm X hX γ t h]; exact Subgroup.mem_map_of_mem _ (hconj ⟨h, rfl⟩)
  let _ : CommGroup X := { mul_comm := hX }
  have h2 : (conjAct X γ)^[t] h = (h * ((conjAct X γ)^[t] h)⁻¹)⁻¹ * h := by group
  rw [h2]
  exact Subgroup.mul_mem _ (Subgroup.inv_mem _ h1) hh

private theorem conj_zpow_mem_of_mem_iterate {G : Type*} [Group G] [Finite G] (X : Subgroup G)
    [X.Normal] (γ : G) (t : ℕ) (H : Subgroup X) (hH : ∀ h ∈ H, (conjAct X γ)^[t] h ∈ H)
    (k : ℤ) {h : X} (hh : h ∈ H) :
    ∃ h' ∈ H, (γ ^ t) ^ k * (h : G) * ((γ ^ t) ^ k)⁻¹ = (h' : G) := by
  have hH_inv : ∀ h ∈ H, ∃ b ∈ H, (γ ^ t)⁻¹ * (h : G) * γ ^ t = (b : G) := by
    have hbij : Function.Bijective (fun a : H ↦ (⟨(conjAct X γ)^[t] a, hH a.val a.property⟩ : H)) :=
      (Finite.injective_iff_bijective).mp fun a b hab ↦ Subtype.ext <| Subtype.ext <| by
        have hab1 : γ ^ t * (a.val : G) * (γ ^ t)⁻¹ = γ ^ t * (b.val : G) * (γ ^ t)⁻¹ := by
          simpa [conjAct_iterate_coe] using congrArg (fun z : H ↦ ((z.val : X) : G)) hab
        simpa [mul_assoc] using congrArg (fun g ↦ (γ ^ t)⁻¹ * g * γ ^ t) hab1
    intro h hh
    obtain ⟨b, hb⟩ := hbij.2 ⟨h, hh⟩
    have hb' : γ ^ t * (b.val : G) * (γ ^ t)⁻¹ = (h : G) := by
      simpa [conjAct_iterate_coe] using congrArg (fun z : H ↦ (z.val : G)) hb
    exact ⟨b.val, b.property, by rw [← hb']; group⟩
  induction k using Int.induction_on with
  | zero => exact ⟨h, hh, by simp⟩
  | succ k ih =>
    obtain ⟨h₁, hh₁, h₁_eq⟩ := ih
    refine ⟨(conjAct X γ)^[t] h₁, hH h₁ hh₁, ?_⟩
    rw [conjAct_iterate_coe, ← h₁_eq, zpow_add_one]; group
  | pred k ih =>
    obtain ⟨h₁, hh₁, h₁_eq⟩ := ih
    obtain ⟨b, hb, hb_eq⟩ := hH_inv h₁ hh₁
    refine ⟨b, hb, ?_⟩
    rw [← hb_eq, ← h₁_eq, sub_eq_neg_add, zpow_add, zpow_neg_one]; group

private theorem mem_map_subtype_sup_zpowers_iff {G : Type*} [Group G] [Finite G] (X : Subgroup G)
    [X.Normal] (γ : G) (t : ℕ) (H : Subgroup X) (hH : ∀ h ∈ H, (conjAct X γ)^[t] h ∈ H) (u : G) :
    u ∈ H.map X.subtype ⊔ Subgroup.zpowers (γ ^ t) ↔
      ∃ h ∈ H, ∃ k : ℤ, u = (h : G) * (γ ^ t) ^ k := by
  let S : Subgroup G :=
    { carrier := { a : G | ∃ h ∈ H, ∃ k : ℤ, a = (h : G) * (γ ^ t) ^ k }
      one_mem' := ⟨1, H.one_mem, 0, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨y₁, hy₁, k₁, rfl⟩ ⟨y₂, hy₂, k₂, rfl⟩
        obtain ⟨y₂', hy₂', hy₂'_eq⟩ := conj_zpow_mem_of_mem_iterate X γ t H hH k₁ hy₂
        exact ⟨y₁ * y₂', H.mul_mem hy₁ hy₂', k₁ + k₂, by
          rw [Subgroup.coe_mul, zpow_add, ← hy₂'_eq]; group⟩
      inv_mem' := by
        rintro _ ⟨y, hy, k, rfl⟩
        obtain ⟨y', hy', hy'_eq⟩ := conj_zpow_mem_of_mem_iterate X γ t H hH (-k) (H.inv_mem hy)
        exact ⟨y', hy', -k, by rw [← hy'_eq, zpow_neg, Subgroup.coe_inv]; group⟩ }
  have hKS : H.map X.subtype ⊔ Subgroup.zpowers (γ ^ t) = S := by
    refine le_antisymm (sup_le ?_ ?_) ?_
    · rintro _ ⟨y, hy, rfl⟩; exact ⟨y, hy, 0, by simp⟩
    · rintro _ ⟨k, rfl⟩; exact ⟨1, H.one_mem, k, by simp⟩
    · rintro _ ⟨y, hy, k, rfl⟩
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨y, hy, rfl⟩)
        (Subgroup.mem_sup_right ⟨k, rfl⟩)
  rw [hKS]; rfl

private theorem mem_sup_zpowers_iff_of_normal {G : Type*} [Group G] [Finite G] (X : Subgroup G)
    [X.Normal] (γ : G) (t : ℕ) (u : G) :
    u ∈ X ⊔ Subgroup.zpowers (γ ^ t) ↔ ∃ x : X, ∃ k : ℤ, u = (x : G) * (γ ^ t) ^ k := by
  have htop : (⊤ : Subgroup X).map X.subtype = X := by ext a; simp
  rw [← htop, mem_map_subtype_sup_zpowers_iff X γ t ⊤ (fun _ _ ↦ trivial)]
  simp

/-- The subgroup $\nu_t(Y) \langle \gamma^t \rangle$ is normal in $X \langle \gamma^t \rangle$
whenever $Y$ contains `[X, γ]`. -/
theorem map_subtype_nuPow_sup_normal {G : Type*} [Group G] [Finite G] (X : Subgroup G)
    [X.Normal] (hX : ∀ x y : X, x * y = y * x) (γ : G) (Y : Subgroup X)
    (hconj : (conjComm X hX γ).range ≤ Y) (t : ℕ) :
    let U : Subgroup G := X ⊔ Subgroup.zpowers (γ ^ t)
    let K : Subgroup G := (Y.map (nuPow X hX γ t)).map X.subtype ⊔ Subgroup.zpowers (γ ^ t)
    (K.subgroupOf U).Normal := by
  intro U K
  let H : Subgroup X := Y.map (nuPow X hX γ t)
  have hH_conj := nuPow_conjAct_mem_map X hX γ Y hconj t
  have hK_iff : ∀ a, a ∈ K ↔ ∃ y ∈ H, ∃ m : ℤ, a = (y : G) * (γ ^ t) ^ m :=
    mem_map_subtype_sup_zpowers_iff X γ t H hH_conj
  have hXK : ∀ x : X, ∀ a ∈ K, (x : G) * a * (x : G)⁻¹ ∈ K := fun x a ha ↦ by
    obtain ⟨y, hy, m, rfl⟩ := (hK_iff a).mp ha
    have hxy : (x : G) * (y : G) * (x : G)⁻¹ = (y : G) := by
      have : x * y * x⁻¹ = y := by rw [hX x y]; group
      simpa [Subgroup.coe_mul, Subgroup.coe_inv] using congrArg Subtype.val this
    have hxγ : (x : G) * γ ^ t * (x : G)⁻¹ ∈ K := by
      have hcomm_x : (x : G) * γ ^ t * (x : G)⁻¹ =
          ((nuPow X hX γ t (conjComm X hX γ x) : X) : G) * γ ^ t := by
        rw [nuPow_conjComm, Subgroup.coe_mul, Subgroup.coe_inv, conjAct_iterate_coe]; group
      rw [hcomm_x]
      exact (hK_iff _).mpr ⟨_, Subgroup.mem_map_of_mem _ (hconj ⟨x, rfl⟩), 1, by simp⟩
    have hxγm : (x : G) * (γ ^ t) ^ m * (x : G)⁻¹ ∈ K := by
      simpa using K.zpow_mem hxγ m
    have htot : (x : G) * ((y : G) * (γ ^ t) ^ m) * (x : G)⁻¹ =
        ((x : G) * (y : G) * (x : G)⁻¹) * ((x : G) * (γ ^ t) ^ m * (x : G)⁻¹) := by group
    rw [htot, hxy]
    exact K.mul_mem (Subgroup.mem_sup_left ⟨y, hy, rfl⟩) hxγm
  have hγK : ∀ (k : ℤ) (a : G), a ∈ K → (γ ^ t) ^ k * a * ((γ ^ t) ^ k)⁻¹ ∈ K := by
    intro k a ha
    obtain ⟨y, hy, m, rfl⟩ := (hK_iff a).mp ha
    obtain ⟨y', hy', hy'_eq⟩ := conj_zpow_mem_of_mem_iterate X γ t H hH_conj k hy
    have hcomm : (γ ^ t) ^ k * (γ ^ t) ^ m * ((γ ^ t) ^ k)⁻¹ = (γ ^ t) ^ m := by
      rw [← zpow_neg, ← zpow_add, ← zpow_add]; congr 1; omega
    have hrew : (γ ^ t) ^ k * ((y : G) * (γ ^ t) ^ m) * ((γ ^ t) ^ k)⁻¹ =
        (y' : G) * (γ ^ t) ^ m := by rw [← hy'_eq, ← hcomm]; group
    exact hrew ▸ (hK_iff _).mpr ⟨y', hy', m, rfl⟩
  have hUK : U ≤ Subgroup.normalizer K := sup_le
    (fun x hx ↦ Subgroup.mem_normalizer_iff.mpr fun a ↦
      ⟨fun ha ↦ hXK ⟨x, hx⟩ a ha, fun ha ↦ by simpa [mul_assoc] using hXK ⟨x⁻¹, X.inv_mem hx⟩ _ ha⟩)
    (Subgroup.zpowers_le.mpr <| Subgroup.mem_normalizer_iff.mpr fun a ↦
      ⟨fun ha ↦ by simpa using hγK 1 a ha, fun ha ↦ by simpa [mul_assoc] using hγK (-1) _ ha⟩)
  exact ⟨fun ⟨a, _⟩ haK ⟨u, huU⟩ ↦ (Subgroup.mem_normalizer_iff.mp (hUK huU) a).mp haK⟩

/-- Canonical isomorphism $(X / \nu_t(Y)) \simeq^* (X \langle \gamma^t \rangle / \nu_t(Y)
\langle \gamma^t \rangle)$ when $X \cap \langle \gamma \rangle = 1$ and $[X, \gamma] \le Y$. -/
def quotientNuPowEquiv {G : Type*} [Group G] [Finite G] (X : Subgroup G) [X.Normal]
    (hX : ∀ x y : X, x * y = y * x) (γ : G) (Y : Subgroup X)
    (hconj : (conjComm X hX γ).range ≤ Y) (hdisj : X ⊓ Subgroup.zpowers γ = ⊥) (t : ℕ) :
    let U : Subgroup G := X ⊔ Subgroup.zpowers (γ ^ t)
    let K : Subgroup G := (Y.map (nuPow X hX γ t)).map X.subtype ⊔ Subgroup.zpowers (γ ^ t)
    let _ : (K.subgroupOf U).Normal := map_subtype_nuPow_sup_normal X hX γ Y hconj t
    let _ : (Y.map (nuPow X hX γ t)).Normal := ⟨fun n hn g ↦ by simpa [hX g n] using hn⟩
    (X ⧸ Y.map (nuPow X hX γ t)) ≃* (U ⧸ K.subgroupOf U) := by
  intro U K _ _
  let φ : X →* U ⧸ K.subgroupOf U :=
    (QuotientGroup.mk' (K.subgroupOf U)).comp
      { toFun := fun x ↦ ⟨(x : G), Subgroup.mem_sup_left x.property⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl }
  have hsurj : Function.Surjective φ := by
    rintro ⟨u, huU⟩
    obtain ⟨x, k, rfl⟩ := (mem_sup_zpowers_iff_of_normal X γ t u).mp huU
    refine ⟨x, QuotientGroup.eq.mpr ?_⟩
    change ((x : G)⁻¹ * ((x : G) * (γ ^ t) ^ k)) ∈ K
    have : (x : G)⁻¹ * ((x : G) * (γ ^ t) ^ k) = (γ ^ t) ^ k := by group
    rw [this]; exact Subgroup.mem_sup_right ⟨k, rfl⟩
  have hker : φ.ker = Y.map (nuPow X hX γ t) := by
    ext x
    change QuotientGroup.mk (⟨(x : G), Subgroup.mem_sup_left x.property⟩ : U) = 1 ↔
      x ∈ Y.map (nuPow X hX γ t)
    rw [QuotientGroup.eq_one_iff]
    change (x : G) ∈ K ↔ _
    rw [mem_map_subtype_sup_zpowers_iff X γ t (Y.map (nuPow X hX γ t))
      (nuPow_conjAct_mem_map X hX γ Y hconj t) (x : G)]
    constructor
    · rintro ⟨y, hy, k, hxk⟩
      have hzk : (γ ^ t) ^ k ∈ X ⊓ Subgroup.zpowers γ :=
        ⟨(show (γ ^ t) ^ k = (y⁻¹ * x : X) by rw [Subgroup.coe_mul, Subgroup.coe_inv, hxk]; group) ▸
          (y⁻¹ * x).property,
          ⟨(t : ℤ) * k, by change γ ^ ((t : ℤ) * k) = (γ ^ t) ^ k; rw [zpow_mul, zpow_natCast]⟩⟩
      rw [hdisj, Subgroup.mem_bot] at hzk
      rw [hzk, mul_one] at hxk
      exact (Subtype.ext hxk) ▸ hy
    · intro hx; exact ⟨x, hx, 0, by simp⟩
  exact (QuotientGroup.quotientMulEquivOfEq hker).symm.trans
    (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)

end ConjugationNorm

/-! ### 2. Elementary 2-rank stabilization for $2$-power endomorphisms -/

section RankStabilizes

private theorem zmodTwo_neg_eq_self {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (v : V) :
    -v = v := by
  have h := add_smul (1 : ZMod 2) 1 v
  rw [show (1 + 1 : ZMod 2) = 0 by decide, zero_smul, one_smul] at h
  exact (eq_neg_of_add_eq_zero_left h.symm).symm

private theorem end_zmodTwo_add_pow_two_pow {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (T : Module.End (ZMod 2) V) (j : ℕ) : (T + 1) ^ 2 ^ j = T ^ 2 ^ j + 1 := by
  have h2 : ∀ f : Module.End (ZMod 2) V, f + f = 0 := fun f ↦ LinearMap.ext fun v ↦ by
    have h := add_smul (1 : ZMod 2) 1 (f v)
    rw [show (1 + 1 : ZMod 2) = 0 by decide, zero_smul, one_smul] at h
    exact h.symm
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_mul, ih, pow_two]
    calc (T ^ 2 ^ j + 1) * (T ^ 2 ^ j + 1)
        = (T ^ 2 ^ j * T ^ 2 ^ j + (T ^ 2 ^ j + T ^ 2 ^ j)) + 1 := by noncomm_ring
      _ = T ^ (2 ^ j * 2) + 1 := by rw [h2, add_zero, pow_mul, pow_two]

private theorem end_sub_one_pow_two_pow_eq_zero {X : Type*} [CommGroup X] (φ : X →* X) (d : ℕ)
    (hφ : ∀ x : X, φ^[2 ^ d] x = x) :
    (elementaryTwoQuotientMap φ - 1) ^ 2 ^ d = 0 := by
  set Φ := elementaryTwoQuotientMap φ
  set T := Φ - 1
  have hΦ_pow : Φ ^ 2 ^ d = 1 := LinearMap.ext fun v ↦ by
    obtain ⟨x, rfl⟩ := elementaryTwoQuotientMk_surjective v
    suffices ∀ m, (Φ ^ m) (elementaryTwoQuotientMk x) = elementaryTwoQuotientMk (φ^[m] x) by
      rw [one_apply_eq_self, this, hφ x]
    intro m; induction m with
    | zero => simp
    | succ m ihm =>
      rw [pow_succ', Function.iterate_succ_apply', mul_apply_eq_comp, ihm,
        elementaryTwoQuotientMap_mk]
  have h1 : T ^ 2 ^ d + 1 = 1 := by
    have hΦ_eq : Φ = T + 1 := by simp [T]
    rw [← end_zmodTwo_add_pow_two_pow, ← hΦ_eq, hΦ_pow]
  exact add_eq_right.mp h1

private theorem sum_range_two_pow_end_zmodTwo {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (T : Module.End (ZMod 2) V) (j : ℕ) :
    ∑ s ∈ Finset.range (2 ^ j), (T + 1) ^ s = T ^ (2 ^ j - 1) := by
  have h11 : (1 + 1 : Module.End (ZMod 2) V) = 0 := LinearMap.ext fun v ↦ by
    have h := add_smul (1 : ZMod 2) 1 v
    rw [show (1 + 1 : ZMod 2) = 0 by decide, zero_smul, one_smul] at h
    exact h.symm
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', two_mul, Finset.sum_range_add]
    have hshift : ∑ s ∈ Finset.range (2 ^ j), (T + 1) ^ (2 ^ j + s) =
        (T + 1) ^ 2 ^ j * ∑ s ∈ Finset.range (2 ^ j), (T + 1) ^ s := by
      simp_rw [pow_add, Finset.mul_sum]
    rw [hshift, ih, end_zmodTwo_add_pow_two_pow, ← one_add_mul,
      show (1 + (T ^ 2 ^ j + 1) : Module.End (ZMod 2) V) = T ^ 2 ^ j + (1 + 1) by abel, h11,
      add_zero, ← pow_add]
    congr 1; have := Nat.one_le_pow j 2 zero_lt_two; omega

private theorem elementaryTwoQuotientMap_nu {X : Type*} [CommGroup X] (φ : X →* X)
    (ν : ℕ → (X →* X)) (hν0 : ν 0 = 1) (hν_succ : ∀ t x, ν (t + 1) x = x * φ (ν t x)) (t : ℕ) :
    elementaryTwoQuotientMap (ν t) = ∑ s ∈ Finset.range t, (elementaryTwoQuotientMap φ) ^ s := by
  induction t with
  | zero =>
    refine LinearMap.ext fun v ↦ ?_
    obtain ⟨x, rfl⟩ := elementaryTwoQuotientMk_surjective v
    rw [Finset.range_zero, Finset.sum_empty, LinearMap.zero_apply, elementaryTwoQuotientMap_mk,
      hν0, MonoidHom.one_apply, elementaryTwoQuotientMk_one]
  | succ t ih =>
    refine LinearMap.ext fun v ↦ ?_
    obtain ⟨x, rfl⟩ := elementaryTwoQuotientMk_surjective v
    rw [Finset.sum_range_succ', LinearMap.add_apply, pow_zero, one_apply_eq_self,
      elementaryTwoQuotientMap_mk, hν_succ, elementaryTwoQuotientMk_mul,
      ← elementaryTwoQuotientMap_mk φ ((ν t) x), ← elementaryTwoQuotientMap_mk (ν t) x,
      ih, add_comm]
    congr 1
    rw [LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [pow_succ', mul_apply_eq_comp]

/-- Elementary 2-rank stabilization: if `φ^[2 ^ d] = id` on a finite commutative group `X`, `Y`
contains the image of `x ↦ x * (φ x)⁻¹`, `ν` satisfies `ν 0 = 1` and
`ν (t + 1) x = x * φ (ν t x)`, and `twoRank (X ⧸ Y.map (ν (2 ^ j))) =
twoRank (X ⧸ Y.map (ν (2 ^ (j + 1))))`, then `twoRank (X ⧸ Y.map (ν (2 ^ m))) =
twoRank (X ⧸ Y.map (ν (2 ^ j)))` for all `m ≥ j`. -/
theorem twoRank_quotient_nuPow_stabilizes {X : Type*} [CommGroup X] [Finite X]
    (φ : X →* X) (d : ℕ) (hφ : ∀ x : X, φ^[2 ^ d] x = x) (ν : ℕ → (X →* X))
    (hν0 : ν 0 = 1) (hν_succ : ∀ t x, ν (t + 1) x = x * φ (ν t x)) (Y : Subgroup X)
    (hconj : ∀ x : X, x * (φ x)⁻¹ ∈ Y) {j : ℕ}
    (heq : twoRank (X ⧸ Y.map (ν (2 ^ j))) = twoRank (X ⧸ Y.map (ν (2 ^ (j + 1))))) :
    ∀ m ≥ j, twoRank (X ⧸ Y.map (ν (2 ^ m))) = twoRank (X ⧸ Y.map (ν (2 ^ j))) := by
  set Φ := elementaryTwoQuotientMap φ
  set T := Φ - 1
  have hΦ_eq : Φ = T + 1 := by simp [T]
  set W : Submodule (ZMod 2) (ElementaryTwoQuotient X) :=
    LinearMap.range (elementaryTwoQuotientMap Y.subtype)
  have hT_range : LinearMap.range T ≤ W := by
    rintro _ ⟨v, rfl⟩
    obtain ⟨x, rfl⟩ := elementaryTwoQuotientMk_surjective v
    have hmk : T (elementaryTwoQuotientMk x) = elementaryTwoQuotientMk (x * (φ x)⁻¹) := by
      change Φ (elementaryTwoQuotientMk x) - elementaryTwoQuotientMk x =
        elementaryTwoQuotientMk (x * (φ x)⁻¹)
      rw [sub_eq_add_neg, zmodTwo_neg_eq_self, elementaryTwoQuotientMap_mk,
        elementaryTwoQuotientMk_mul, elementaryTwoQuotientMk_inv, zmodTwo_neg_eq_self, add_comm]
    rw [hmk]
    exact ⟨elementaryTwoQuotientMk ⟨x * (φ x)⁻¹, hconj x⟩, by rw [elementaryTwoQuotientMap_mk]; rfl⟩
  have hrank : ∀ f : X →* X,
      twoRank (X ⧸ Y.map f) + Module.finrank (ZMod 2) (W.map (elementaryTwoQuotientMap f)) =
        Module.finrank (ZMod 2) (ElementaryTwoQuotient X) := fun f ↦ by
    let q := QuotientGroup.mk' (Y.map f)
    let L := elementaryTwoQuotientMap q
    have hL_surj := elementaryTwoQuotientMap_surjective q (QuotientGroup.mk'_surjective (Y.map f))
    have hL_ker : LinearMap.ker L = W.map (elementaryTwoQuotientMap f) := by
      ext v
      rw [LinearMap.mem_ker, Submodule.mem_map]
      constructor
      · intro hv
        obtain ⟨g, hg_ker, rfl⟩ := MonoidHom.exists_mem_ker_elementaryTwoQuotientMk_eq q
          (QuotientGroup.mk'_surjective (Y.map f)) hv
        rw [QuotientGroup.ker_mk', Subgroup.mem_map] at hg_ker
        obtain ⟨y, hy, rfl⟩ := hg_ker
        exact ⟨elementaryTwoQuotientMk y,
          ⟨elementaryTwoQuotientMk ⟨y, hy⟩, by rw [elementaryTwoQuotientMap_mk]; rfl⟩,
          by rw [elementaryTwoQuotientMap_mk]⟩
      · rintro ⟨w, ⟨y, rfl⟩, rfl⟩
        obtain ⟨y₀, rfl⟩ := elementaryTwoQuotientMk_surjective y
        rw [elementaryTwoQuotientMap_mk, elementaryTwoQuotientMap_mk]
        change L (elementaryTwoQuotientMk (f (y₀ : X))) = 0
        rw [elementaryTwoQuotientMap_mk,
          (show q (f (y₀ : X)) = 1 from
            (QuotientGroup.ker_mk' (Y.map f)).ge (Subgroup.mem_map_of_mem f y₀.property)),
          elementaryTwoQuotientMk_one]
    rw [twoRank_def, (L.quotKerEquivOfSurjective hL_surj).symm.finrank_eq, ← hL_ker]
    exact Submodule.finrank_quotient_add_finrank (LinearMap.ker L)
  have hnu_pow : ∀ r : ℕ, elementaryTwoQuotientMap (ν (2 ^ r)) = T ^ (2 ^ r - 1) := fun r ↦ by
    rw [elementaryTwoQuotientMap_nu φ ν hν0 hν_succ]
    change ∑ s ∈ Finset.range (2 ^ r), Φ ^ s = _
    rw [hΦ_eq, sum_range_two_pow_end_zmodTwo]
  have hT_nil : T ^ 2 ^ d = 0 := end_sub_one_pow_two_pow_eq_zero φ d hφ
  let W_at : ℕ → Submodule (ZMod 2) (ElementaryTwoQuotient X) := fun r ↦ W.map (T ^ (2 ^ r - 1))
  have hW_antitone : ∀ r : ℕ, W_at (r + 1) ≤ W_at r := fun r ↦ by
    have hpow_le := Nat.one_le_pow r 2 zero_lt_two
    have hexp : 2 ^ (r + 1) - 1 = (2 ^ r - 1) + 2 ^ r := by rw [pow_succ']; omega
    have hsub : W.map (T ^ 2 ^ r) ≤ W := by
      rw [show 2 ^ r = 1 + (2 ^ r - 1) by omega, pow_add, pow_one, Module.End.mul_eq_comp,
        Submodule.map_comp]
      exact (Submodule.map_mono le_top).trans (by simpa using hT_range)
    calc W_at (r + 1) = W.map (T ^ ((2 ^ r - 1) + 2 ^ r)) := by dsimp [W_at]; rw [hexp]
      _ = (W.map (T ^ 2 ^ r)).map (T ^ (2 ^ r - 1)) := by
          rw [pow_add, Module.End.mul_eq_comp, Submodule.map_comp]
      _ ≤ W.map (T ^ (2 ^ r - 1)) := Submodule.map_mono hsub
  have hW_step : ∀ r : ℕ, W_at (r + 1) = (W_at r).map (T ^ 2 ^ r) := fun r ↦ by
    have hpow_le := Nat.one_le_pow r 2 zero_lt_two
    have hexp : 2 ^ (r + 1) - 1 = 2 ^ r + (2 ^ r - 1) := by rw [pow_succ']; omega
    change W.map (T ^ (2 ^ (r + 1) - 1)) = (W.map (T ^ (2 ^ r - 1))).map (T ^ 2 ^ r)
    rw [hexp, pow_add, Module.End.mul_eq_comp, Submodule.map_comp]
  have hW_eq_step : W_at (j + 1) = W_at j := by
    have h1 := hrank (ν (2 ^ j)); have h2 := hrank (ν (2 ^ (j + 1)))
    rw [hnu_pow] at h1 h2
    exact Submodule.eq_of_le_of_finrank_eq (hW_antitone j) (by
      change twoRank (X ⧸ Y.map (ν (2 ^ j))) + Module.finrank (ZMod 2) (W_at j) = _ at h1
      change twoRank (X ⧸ Y.map (ν (2 ^ (j + 1)))) +
        Module.finrank (ZMod 2) (W_at (j + 1)) = _ at h2
      omega)
  have hW_iter : ∀ k : ℕ, (W_at j).map ((T ^ 2 ^ j) ^ k) = W_at j := fun k ↦ by
    induction k with
    | zero => simp [Module.End.one_eq_id]
    | succ k ihk =>
      rw [pow_succ', Module.End.mul_eq_comp, Submodule.map_comp, ihk, ← hW_step, hW_eq_step]
  have hW_j_bot : W_at j = ⊥ := by
    have h0 : (T ^ 2 ^ j) ^ 2 ^ d = 0 := by
      rw [← pow_mul, mul_comm, pow_mul, hT_nil, zero_pow (pow_ne_zero j two_ne_zero)]
    have := hW_iter (2 ^ d); rw [h0] at this; simpa using this.symm
  have hW_m_bot : ∀ m ≥ j, W_at m = ⊥ := fun m hm ↦ by
    induction m, hm using Nat.le_induction with
    | base => exact hW_j_bot
    | succ m hm ih => exact eq_bot_iff.mpr ((hW_antitone m).trans ih.le)
  intro m hm
  have h1 := hrank (ν (2 ^ j)); have h2 := hrank (ν (2 ^ m))
  rw [hnu_pow, show W.map (T ^ (2 ^ j - 1)) = W_at j from rfl,
    hW_j_bot, finrank_bot, add_zero] at h1
  rw [hnu_pow, show W.map (T ^ (2 ^ m - 1)) = W_at m from rfl, hW_m_bot m hm, finrank_bot,
    add_zero] at h2
  exact h2.trans h1.symm

end RankStabilizes

end TwoPowerAction

end
