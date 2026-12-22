module

public import PaperLib.GroupTheory.Perm.FirstReturn.Basic
import Mathlib.GroupTheory.Perm.Basic

/-!
# First-Return Excursion Segments, Discrete Kac Identity, and Dihedral Orbit Reflections

This module develops excursion segments, the discrete Kac identity, the canonical cycle-orbit
bijection, and dihedral orbit reflections for permutation groups `Equiv.Perm α`:
1. **Half-open excursion segments**: `Equiv.Perm.firstReturnSegment`, cardinality equal to
   `Equiv.Perm.firstReturnTime`, and pairwise disjointness across `{a : α // p a}`.
2. **Discrete Kac identity and cycle-orbit bijection**: partitioning every cycle orbit meeting $p$
   into disjoint excursion segments, the discrete Kac identities
   `Equiv.Perm.sum_firstReturnTime_eq_card_permOrbit` and
   `Equiv.Perm.sum_firstReturnTime_subtype_eq_card`, and the canonical bijection
   `Equiv.Perm.orbitsFinsetFirstReturnEquiv`.
3. **Dihedral orbit reflections**: the reflection predicate `Equiv.Perm.IsOrbitReflection` on
   cyclic finsets, automatic involutivity, the odd/even fixed-point dichotomy, and the alternating
   2-colouring antipodal fixed-point theorem.

## Main declarations

- `Equiv.Perm.firstReturnSegment`, `Equiv.Perm.card_firstReturnSegment`,
  `Equiv.Perm.disjoint_firstReturnSegment_of_ne`, `Equiv.Perm.pairwiseDisjoint_firstReturnSegment`:
  half-open excursion finsets and disjointness.
- `Equiv.Perm.biUnion_subtype_firstReturnSegment_eq_permOrbit`,
  `Equiv.Perm.sum_firstReturnTime_eq_card_permOrbit`,
  `Equiv.Perm.sum_firstReturnTime_subtype_eq_card`, `Equiv.Perm.orbitsFinsetFirstReturnEquiv`,
  `Equiv.Perm.card_orbitsFinset_firstReturn`: discrete Kac identity and cycle-orbit bijection.
- `Equiv.Perm.IsOrbitReflection`, `Equiv.Perm.IsOrbitReflection.apply_apply_eq_of_isCycleOn`,
  `Equiv.Perm.IsOrbitReflection.existsUnique_fixed_of_odd`,
  `Equiv.Perm.IsOrbitReflection.card_filter_fixed_eq_zero_or_two_of_even`,
  `Equiv.Perm.IsOrbitReflection.card_filter_fixed_eq_two_of_alternating`: dihedral orbit
  reflections, involutivity, fixed-point dichotomy, and alternating 2-colouring theorem.
- `Equiv.Perm.isOrbitReflection_finRotate_four_neg`,
  `Equiv.Perm.not_isOrbitReflection_finRotate_four_one`: positive and negative witnesses on
  `Perm (Fin 4)`.
-/

@[expose] public section

namespace Equiv.Perm

section FirstReturnSegment

variable {α : Type*} [Finite α] [DecidableEq α]

/-- The half-open excursion segment $\{\sigma^k(x) \mid 0 \le k < r_{\sigma, p}(x)\}$ starting at
$x \in \{a : \alpha \mid p(a)\}$ and running until its first return to $p$. -/
def firstReturnSegment (σ : Perm α) (p : α → Prop) [DecidablePred p]
    (x : {a : α // p a}) : Finset α :=
  (Finset.range (σ.firstReturnTime p x)).image (fun k ↦ (σ ^ k) x.val)

/-- Definitional unfolding of `Equiv.Perm.firstReturnSegment`. -/
lemma firstReturnSegment_def (σ : Perm α) (p : α → Prop) [DecidablePred p]
    (x : {a : α // p a}) :
    σ.firstReturnSegment p x =
      (Finset.range (σ.firstReturnTime p x)).image (fun k ↦ (σ ^ k) x.val) :=
  rfl

/-- Membership characterization for `Equiv.Perm.firstReturnSegment`. -/
@[simp, grind =]
lemma mem_firstReturnSegment (σ : Perm α) (p : α → Prop) [DecidablePred p]
    {x : {a : α // p a}} {a : α} :
    a ∈ σ.firstReturnSegment p x ↔ ∃ k < σ.firstReturnTime p x, (σ ^ k) x.val = a := by
  simp [firstReturnSegment]

/-- Every $x \in \{a : \alpha \mid p(a)\}$ belongs to its own `Equiv.Perm.firstReturnSegment`. -/
lemma self_mem_firstReturnSegment (σ : Perm α) (p : α → Prop) [DecidablePred p]
    (x : {a : α // p a}) : x.val ∈ σ.firstReturnSegment p x :=
  (σ.mem_firstReturnSegment p).mpr ⟨0, σ.firstReturnTime_pos p x, by simp⟩

/-- Every excursion segment `Equiv.Perm.firstReturnSegment` is nonempty. -/
lemma firstReturnSegment_nonempty (σ : Perm α) (p : α → Prop) [DecidablePred p]
    (x : {a : α // p a}) : (σ.firstReturnSegment p x).Nonempty :=
  ⟨x.val, σ.self_mem_firstReturnSegment p x⟩

/-- Within `Equiv.Perm.firstReturnSegment` starting at $x$, the starting element $x$ is the unique
element satisfying $p$. -/
lemma prop_iff_eq_of_mem_firstReturnSegment (σ : Perm α) (p : α → Prop) [DecidablePred p]
    {x : {a : α // p a}} {a : α} (ha : a ∈ σ.firstReturnSegment p x) :
    p a ↔ a = x.val := by
  obtain ⟨k, hk, rfl⟩ := (σ.mem_firstReturnSegment p).mp ha
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk₀
  · simp [x.property]
  · exact ⟨fun hp ↦ (σ.not_prop_pow_apply_of_lt_firstReturnTime p x hk₀ hk hp).elim,
      fun heq ↦ (σ.not_prop_pow_apply_of_lt_firstReturnTime p x hk₀ hk
          (heq.symm ▸ x.property)).elim⟩

/-- The cardinality of the half-open excursion segment `Equiv.Perm.firstReturnSegment` equals
`Equiv.Perm.firstReturnTime`. -/
@[simp, grind =]
lemma card_firstReturnSegment (σ : Perm α) (p : α → Prop) [DecidablePred p]
    (x : {a : α // p a}) :
    (σ.firstReturnSegment p x).card = σ.firstReturnTime p x := by
  rw [firstReturnSegment, Finset.card_image_of_injOn (σ.injOn_pow_range_firstReturnTime p x),
    Finset.card_range]

/-- Excursion segments `Equiv.Perm.firstReturnSegment` starting at distinct elements of
$\{a : \alpha \mid p(a)\}$ are disjoint. -/
theorem disjoint_firstReturnSegment_of_ne (σ : Perm α) (p : α → Prop) [DecidablePred p]
    {x y : {a : α // p a}} (hxy : x ≠ y) :
    _root_.Disjoint (σ.firstReturnSegment p x) (σ.firstReturnSegment p y) := by
  rw [Finset.disjoint_left]
  intro z hzx hzy
  obtain ⟨j, hj, rfl⟩ := (σ.mem_firstReturnSegment p).mp hzx
  obtain ⟨k, hk, hEq⟩ := (σ.mem_firstReturnSegment p).mp hzy
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · exact σ.not_pow_eq_pow_of_lt_firstReturnTime p hlt hk hEq.symm
  · exact hxy (Subtype.ext ((σ ^ j).injective hEq.symm))
  · exact σ.not_pow_eq_pow_of_lt_firstReturnTime p hgt hj hEq

/-- The family of excursion segments `Equiv.Perm.firstReturnSegment` indexed by
$\{a : \alpha \mid p(a)\}$ is pairwise disjoint. -/
theorem pairwiseDisjoint_firstReturnSegment (σ : Perm α) (p : α → Prop) [DecidablePred p] :
    (_root_.Set.univ : _root_.Set {a : α // p a}).PairwiseDisjoint (σ.firstReturnSegment p) :=
  fun _ _ _ _ hne ↦ σ.disjoint_firstReturnSegment_of_ne p hne

end FirstReturnSegment

section FirstReturnOrbit

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Every excursion segment `Equiv.Perm.firstReturnSegment` starting at $x$ is contained in
`Equiv.Perm.permOrbit` of $x$. -/
lemma firstReturnSegment_subset_permOrbit (σ : Perm α) (p : α → Prop) [DecidablePred p]
    (x : {a : α // p a}) :
    σ.firstReturnSegment p x ⊆ σ.permOrbit x.val := by
  intro a ha
  obtain ⟨k, _, rfl⟩ := (σ.mem_firstReturnSegment p).mp ha
  exact σ.pow_apply_mem_permOrbit (σ.self_mem_permOrbit x.val) k

/-- Every cycle orbit $\mathcal{O}_\sigma(x_0)$ meeting $p$ is partitioned as the disjoint union
of the half-open excursion segments `Equiv.Perm.firstReturnSegment` over elements of
$\mathcal{O}_\sigma(x_0)$ satisfying $p$. -/
theorem biUnion_subtype_firstReturnSegment_eq_permOrbit (σ : Perm α) (p : α → Prop)
    [DecidablePred p] {x₀ : α} (hmeet : ∃ a ∈ σ.permOrbit x₀, p a) :
    ((σ.permOrbit x₀).subtype p).biUnion (σ.firstReturnSegment p) = σ.permOrbit x₀ := by
  ext y
  simp only [Finset.mem_biUnion, Finset.mem_subtype]
  refine ⟨fun ⟨x, hx, hy⟩ ↦ (permOrbit_eq_permOrbit_iff.mpr (mem_permOrbit.mp hx).symm) ▸
    σ.firstReturnSegment_subset_permOrbit p x hy, fun hy ↦ ?_⟩
  obtain ⟨a₀, ha₀, hpa₀⟩ := hmeet
  have hsc : σ⁻¹.SameCycle y a₀ :=
    sameCycle_inv.mpr ((mem_permOrbit.mp hy).symm.trans (mem_permOrbit.mp ha₀))
  obtain ⟨m, hm⟩ := hsc.exists_nat_pow_eq
  have hex : ∃ k : ℕ, p (((σ⁻¹ : Perm α) ^ k) y) := ⟨m, hm.symm ▸ hpa₀⟩
  set k := Nat.find hex
  let x : {a : α // p a} := ⟨((σ⁻¹ : Perm α) ^ k) y, Nat.find_spec hex⟩
  have hpow : (σ ^ k) x.val = y := by
    dsimp only [x]
    rw [← mul_apply, inv_pow, mul_inv_cancel, one_apply]
  have hx_mem : x.val ∈ σ.permOrbit x₀ := by
    rwa [mem_permOrbit, ← sameCycle_pow_right (n := k), hpow, ← mem_permOrbit]
  refine ⟨x, hx_mem, (σ.mem_firstReturnSegment p).mpr ⟨k, ?_, hpow⟩⟩
  by_contra hge
  push Not at hge
  have hsub : ((σ⁻¹ : Perm α) ^ (k - σ.firstReturnTime p x)) y =
      (σ ^ σ.firstReturnTime p x) x.val := by
    set r := σ.firstReturnTime p x
    change ((σ⁻¹ : Perm α) ^ (k - r)) y = (σ ^ r) (((σ⁻¹ : Perm α) ^ k) y)
    rw [← mul_apply, ← pow_mul_pow_sub σ⁻¹ hge, inv_pow σ r, mul_inv_cancel_left]
  have hlt : k - σ.firstReturnTime p x < k :=
    Nat.sub_lt (lt_of_lt_of_le (σ.firstReturnTime_pos p x) hge) (σ.firstReturnTime_pos p x)
  exact Nat.find_min hex hlt (hsub ▸ σ.pow_firstReturnTime_apply_prop p x)

/-- Discrete Kac identity on a finite cycle orbit `Equiv.Perm.permOrbit`: for any cycle orbit
$\mathcal{O}_\sigma(x_0)$ meeting $p$, the sum of `Equiv.Perm.firstReturnTime` over the elements of
$\mathcal{O}_\sigma(x_0)$ satisfying $p$ equals $|\mathcal{O}_\sigma(x_0)|$. -/
theorem sum_firstReturnTime_eq_card_permOrbit (σ : Perm α) (p : α → Prop) [DecidablePred p]
    {x₀ : α} (hmeet : ∃ a ∈ σ.permOrbit x₀, p a) :
    ∑ x ∈ (σ.permOrbit x₀).subtype p, σ.firstReturnTime p x = (σ.permOrbit x₀).card := by
  conv_rhs => rw [← σ.biUnion_subtype_firstReturnSegment_eq_permOrbit p hmeet]
  rw [Finset.card_biUnion
    (fun _ _ _ _ hne ↦ σ.disjoint_firstReturnSegment_of_ne p hne)]
  simp only [card_firstReturnSegment]

/-- Discrete Kac identity over the subtype `{a : α // a ∈ O ∧ p a}` for any cycle orbit
$O \in \mathrm{Orb}(\sigma)$ meeting $p$:
$\sum_{x \in O \cap p} r_{\sigma, p}(x) = |O|$. -/
theorem sum_firstReturnTime_subtype_eq_card (σ : Perm α) (p : α → Prop) [DecidablePred p]
    {O : Finset α} (hO : O ∈ σ.orbitsFinset) (hmeet : ∃ a ∈ O, p a) :
    ∑ x : {a : α // a ∈ O ∧ p a}, σ.firstReturnTime p ⟨x.val, x.property.2⟩ = O.card := by
  obtain ⟨x₀, rfl⟩ := mem_orbitsFinset.mp hO
  rw [← σ.sum_firstReturnTime_eq_card_permOrbit p hmeet]
  have hsum : ∑ y : (σ.permOrbit x₀).subtype p, σ.firstReturnTime p y.val =
      ∑ x ∈ (σ.permOrbit x₀).subtype p, σ.firstReturnTime p x :=
    Finset.sum_coe_sort ((σ.permOrbit x₀).subtype p) (σ.firstReturnTime p)
  rw [← hsum]
  refine Fintype.sum_equiv
    (Equiv.ofBijective (fun (x : {a : α // a ∈ σ.permOrbit x₀ ∧ p a}) ↦
      (⟨⟨x.val, x.property.2⟩, Finset.mem_subtype.mpr x.property.1⟩ : (σ.permOrbit x₀).subtype p))
      ⟨fun x y h ↦ Subtype.ext (congrArg (fun z : (σ.permOrbit x₀).subtype p ↦ z.val.val) h),
       fun y ↦ ⟨⟨y.val.val, Finset.mem_subtype.mp y.property, y.val.property⟩, rfl⟩⟩)
    _ _ (fun _ ↦ rfl)

/-- Restricting the $\sigma$-orbit of $x$ to the subtype $\{a : \alpha \mid p(a)\}$ yields
precisely the $(\sigma_p)$-orbit of $x$. -/
lemma subtype_permOrbit_eq_permOrbit_firstReturn (σ : Perm α) (p : α → Prop)
    [DecidablePred p] (x : {a : α // p a}) :
    (σ.permOrbit x.val).subtype p = (σ.firstReturn p).permOrbit x := by
  ext y
  simp only [Finset.mem_subtype, mem_permOrbit, sameCycle_firstReturn_iff]

private lemma biUnion_permOrbit_firstReturn_firstReturnSegment (σ : Perm α) (p : α → Prop)
    [DecidablePred p] (x : {a : α // p a}) :
    ((σ.firstReturn p).permOrbit x).biUnion (σ.firstReturnSegment p) = σ.permOrbit x.val := by
  rw [← σ.subtype_permOrbit_eq_permOrbit_firstReturn p x]
  exact σ.biUnion_subtype_firstReturnSegment_eq_permOrbit p
    ⟨x.val, σ.self_mem_permOrbit x.val, x.property⟩

/-- Restricting any cycle orbit $O \in \mathrm{Orb}(\sigma)$ meeting $p$ to the subtype
$\{a : \alpha \mid p(a)\}$ produces a cycle orbit of `Equiv.Perm.firstReturn`. -/
lemma subtype_mem_orbitsFinset_firstReturn (σ : Perm α) (p : α → Prop) [DecidablePred p]
    {O : Finset α} (hO : O ∈ σ.orbitsFinset ∧ ∃ a ∈ O, p a) :
    O.subtype p ∈ (σ.firstReturn p).orbitsFinset := by
  obtain ⟨hO_mem, a, haO, hpa⟩ := hO
  obtain ⟨x₀, hOx₀⟩ := mem_orbitsFinset.mp hO_mem
  have hEq : O = σ.permOrbit a := by
    rw [← hOx₀]
    exact permOrbit_eq_permOrbit_iff.mpr (mem_permOrbit.mp (hOx₀ ▸ haO))
  rw [hEq, σ.subtype_permOrbit_eq_permOrbit_firstReturn p ⟨a, hpa⟩]
  exact permOrbit_mem_orbitsFinset (σ.firstReturn p) ⟨a, hpa⟩

/-- Taking the union of `Equiv.Perm.firstReturnSegment` across any cycle orbit of
`Equiv.Perm.firstReturn` recovers a cycle orbit of $\sigma$ that meets $p$. -/
lemma biUnion_firstReturnSegment_mem_orbitsFinset (σ : Perm α) (p : α → Prop)
    [DecidablePred p] {O' : Finset {a : α // p a}} (hO' : O' ∈ (σ.firstReturn p).orbitsFinset) :
    O'.biUnion (σ.firstReturnSegment p) ∈ σ.orbitsFinset ∧
      ∃ a ∈ O'.biUnion (σ.firstReturnSegment p), p a := by
  obtain ⟨x, hx⟩ := mem_orbitsFinset.mp hO'
  rw [← hx, σ.biUnion_permOrbit_firstReturn_firstReturnSegment p x]
  exact ⟨σ.permOrbit_mem_orbitsFinset x.val, x.val, σ.self_mem_permOrbit x.val, x.property⟩

/-- Canonical bijection between the cycle orbits of $\sigma$ that meet $p$ and the cycle orbits
of the induced first-return permutation $\sigma_p$, given forward by intersecting an orbit with
$\{a : \alpha \mid p(a)\}$ and backward by taking the union of excursion segments. -/
def orbitsFinsetFirstReturnEquiv (σ : Perm α) (p : α → Prop) [DecidablePred p] :
    {O : Finset α // O ∈ σ.orbitsFinset ∧ ∃ a ∈ O, p a} ≃ (σ.firstReturn p).orbitsFinset where
  toFun O := ⟨O.val.subtype p, σ.subtype_mem_orbitsFinset_firstReturn p O.property⟩
  invFun O' := ⟨O'.val.biUnion (σ.firstReturnSegment p),
    σ.biUnion_firstReturnSegment_mem_orbitsFinset p O'.property⟩
  left_inv O := by
    apply Subtype.ext
    dsimp only
    obtain ⟨hO_mem, b, hbO, hpb⟩ := O.property
    obtain ⟨x₀, hOx₀⟩ := mem_orbitsFinset.mp hO_mem
    rw [← hOx₀]
    exact σ.biUnion_subtype_firstReturnSegment_eq_permOrbit p ⟨b, hOx₀ ▸ hbO, hpb⟩
  right_inv O' := by
    apply Subtype.ext
    dsimp only
    obtain ⟨x, hx⟩ := mem_orbitsFinset.mp O'.property
    rw [← hx, σ.biUnion_permOrbit_firstReturn_firstReturnSegment p x,
      σ.subtype_permOrbit_eq_permOrbit_firstReturn p x]

/-- Forward action of `Equiv.Perm.orbitsFinsetFirstReturnEquiv` via `Finset.subtype`. -/
@[simp, grind =]
lemma coe_orbitsFinsetFirstReturnEquiv_apply (σ : Perm α) (p : α → Prop) [DecidablePred p]
    (O : {O : Finset α // O ∈ σ.orbitsFinset ∧ ∃ a ∈ O, p a}) :
    ((σ.orbitsFinsetFirstReturnEquiv p O : (σ.firstReturn p).orbitsFinset) :
      Finset {a : α // p a}) = O.val.subtype p :=
  rfl

/-- Inverse action of `Equiv.Perm.orbitsFinsetFirstReturnEquiv` via `Finset.biUnion` of
`Equiv.Perm.firstReturnSegment`. -/
@[simp, grind =]
lemma coe_orbitsFinsetFirstReturnEquiv_symm_apply (σ : Perm α) (p : α → Prop)
    [DecidablePred p] (O' : (σ.firstReturn p).orbitsFinset) :
    (((σ.orbitsFinsetFirstReturnEquiv p).symm O' :
      {O : Finset α // O ∈ σ.orbitsFinset ∧ ∃ a ∈ O, p a}) : Finset α) =
      O'.val.biUnion (σ.firstReturnSegment p) :=
  rfl

/-- The number of cycle orbits of the induced first-return permutation $\sigma_p$ equals the
number of cycle orbits of $\sigma$ that meet $p$. -/
theorem card_orbitsFinset_firstReturn (σ : Perm α) (p : α → Prop) [DecidablePred p] :
    (σ.firstReturn p).orbitsFinset.card =
      (σ.orbitsFinset.filter (fun O ↦ ∃ a ∈ O, p a)).card := by
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact (Fintype.card_congr ((Equiv.subtypeEquivRight fun _ ↦ Finset.mem_filter).trans
    (σ.orbitsFinsetFirstReturnEquiv p))).symm

end FirstReturnOrbit

section DihedralReflection

variable {α : Type*}

/-- A permutation $\varphi \in \mathrm{Perm}(\alpha)$ is a *dihedral orbit reflection* for
$\sigma \in \mathrm{Perm}(\alpha)$ on a finite subset $O \subseteq \alpha$ if $\varphi$ preserves
$O$ and reverses $\sigma$ on $O$, i.e. $\varphi(\sigma(x)) = \sigma^{-1}(\varphi(x))$ for all
$x \in O$. -/
def IsOrbitReflection (σ : Perm α) (O : Finset α) (φ : Perm α) : Prop :=
  (∀ x ∈ O, φ x ∈ O) ∧ ∀ x ∈ O, φ (σ x) = σ⁻¹ (φ x)

/-- Definitional unfolding of `Equiv.Perm.IsOrbitReflection`. -/
lemma isOrbitReflection_def (σ : Perm α) (O : Finset α) (φ : Perm α) :
    σ.IsOrbitReflection O φ = ((∀ x ∈ O, φ x ∈ O) ∧ ∀ x ∈ O, φ (σ x) = σ⁻¹ (φ x)) :=
  rfl

/-- Simp characterization of `Equiv.Perm.IsOrbitReflection`. -/
@[simp, grind =]
lemma isOrbitReflection_iff (σ : Perm α) (O : Finset α) (φ : Perm α) :
    σ.IsOrbitReflection O φ ↔ (∀ x ∈ O, φ x ∈ O) ∧ ∀ x ∈ O, φ (σ x) = σ⁻¹ (φ x) :=
  Iff.rfl

/-- Power-reversal identity along a cycle finset $O$: if $\varphi$ reverses $\sigma$ on $O$, then
$\varphi(\sigma^n(x)) = (\sigma^{-1})^n(\varphi(x))$ for every $x \in O$ and $n \in \mathbb{N}$. -/
lemma apply_pow_eq_inv_pow_apply_of_isCycleOn {σ φ : Perm α} {O : Finset α}
    (hcyc : σ.IsCycleOn O) (hrev : ∀ x ∈ O, φ (σ x) = σ⁻¹ (φ x))
    {x : α} (hx : x ∈ O) (n : ℕ) :
    φ ((σ ^ n) x) = ((σ⁻¹ : Perm α) ^ n) (φ x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmem : (σ ^ n) x ∈ O := Set.MapsTo.perm_pow hcyc.1.mapsTo n hx
    rw [pow_succ', mul_apply, hrev ((σ ^ n) x) hmem, ih, pow_succ', mul_apply]

/-- Automatic involutivity on a finite cyclic orbit: any dihedral orbit reflection $\varphi$ on a
cycle finset $O$ of $\sigma$ satisfies $\varphi(\varphi(x)) = x$ for all $x \in O$. -/
theorem IsOrbitReflection.apply_apply_eq_of_isCycleOn {σ φ : Perm α} {O : Finset α}
    (hcyc : σ.IsCycleOn O) (hrefl : σ.IsOrbitReflection O φ) {x : α} (hx : x ∈ O) :
    φ (φ x) = x := by
  obtain ⟨k, _, hk⟩ := hcyc.exists_pow_eq hx (hrefl.1 x hx)
  calc
    φ (φ x) = φ ((σ ^ k) x) := by rw [hk]
    _ = ((σ⁻¹ : Perm α) ^ k) (φ x) := apply_pow_eq_inv_pow_apply_of_isCycleOn hcyc hrefl.2 hx k
    _ = ((σ⁻¹ : Perm α) ^ k) ((σ ^ k) x) := by rw [hk]
    _ = x := by rw [← mul_apply, inv_pow, inv_mul_cancel, one_apply]

private lemma image_pow_range_card_eq_of_isCycleOn [DecidableEq α] {σ : Perm α} {O : Finset α}
    (hcyc : σ.IsCycleOn O) {x₀ : α} (hx₀ : x₀ ∈ O) :
    (Finset.range O.card).image (fun k ↦ (σ ^ k) x₀) = O := by
  refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
    exact Set.MapsTo.perm_pow hcyc.1.mapsTo k hx₀
  · rw [Finset.card_image_of_injOn (by rw [Finset.coe_range]; exact hcyc.injOn_pow_apply hx₀),
      Finset.card_range]

private lemma fixed_pow_iff_two_mul_eq_of_isCycleOn {σ φ : Perm α} {O : Finset α}
    (hcyc : σ.IsCycleOn O) (hrev : ∀ x ∈ O, φ (σ x) = σ⁻¹ (φ x))
    {x₀ : α} (hx₀ : x₀ ∈ O) {s k : ℕ} (hs : s < O.card) (hφx₀ : (σ ^ s) x₀ = φ x₀)
    (hk : k < O.card) :
    φ ((σ ^ k) x₀) = (σ ^ k) x₀ ↔ 2 * k = s ∨ 2 * k = s + O.card := by
  rw [apply_pow_eq_inv_pow_apply_of_isCycleOn hcyc hrev hx₀ k, ← (σ ^ k).injective.eq_iff,
    ← mul_apply, inv_pow, mul_inv_cancel, one_apply, ← hφx₀, ← mul_apply, ← pow_add, ← two_mul,
    hcyc.pow_apply_eq_pow_apply hx₀, Nat.ModEq, Nat.mod_eq_of_lt hs]
  by_cases h2k : 2 * k < O.card
  · rw [Nat.mod_eq_of_lt h2k]
    omega
  · push Not at h2k
    rw [Nat.mod_eq_sub_mod h2k, Nat.mod_eq_of_lt (by omega)]
    omega

/-- Fixed-point count on an odd cyclic finset: if $\varphi$ is a dihedral orbit reflection on $O$
and $|O|$ is odd, then $\varphi$ fixes a unique element of $O$. -/
theorem IsOrbitReflection.card_filter_fixed_eq_one_of_odd [DecidableEq α] {σ φ : Perm α}
    {O : Finset α} (hcyc : σ.IsCycleOn O) (hrefl : σ.IsOrbitReflection O φ) (hodd : Odd O.card) :
    (O.filter (fun x ↦ φ x = x)).card = 1 := by
  obtain ⟨x₀, hx₀⟩ : O.Nonempty := Finset.card_pos.mp (Odd.pos hodd)
  obtain ⟨s, hs, hφx₀⟩ := hcyc.exists_pow_eq hx₀ (hrefl.1 x₀ hx₀)
  conv_lhs => rw [← image_pow_range_card_eq_of_isCycleOn hcyc hx₀]
  rw [Finset.filter_image]
  let k₀ : ℕ := if Even s then s / 2 else (s + O.card) / 2
  have hk₀_spec : k₀ < O.card ∧ (2 * k₀ = s ∨ 2 * k₀ = s + O.card) := by
    rcases hodd with ⟨m, hm⟩
    by_cases hev : Even s
    · simp only [k₀, ite_eq_left hev]
      rcases hev with ⟨j, rfl⟩
      omega
    · simp only [k₀, ite_eq_right hev]
      rcases Nat.not_even_iff_odd.mp hev with ⟨j, rfl⟩
      omega
  have hfilter : (Finset.range O.card).filter (fun k ↦ φ ((σ ^ k) x₀) = (σ ^ k) x₀) = {k₀} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    refine ⟨fun ⟨hk, hfix⟩ ↦ ?_, fun hEq ↦ hEq ▸
      ⟨hk₀_spec.1, (fixed_pow_iff_two_mul_eq_of_isCycleOn hcyc hrefl.2 hx₀ hs hφx₀
        hk₀_spec.1).mpr hk₀_spec.2⟩⟩
    have h2k := (fixed_pow_iff_two_mul_eq_of_isCycleOn hcyc hrefl.2 hx₀ hs hφx₀ hk).mp hfix
    have hk₀_or := hk₀_spec.2
    rcases hodd with ⟨m, hm⟩
    omega
  rw [hfilter, Finset.image_singleton, Finset.card_singleton]

/-- On an odd cyclic finset $O$, any dihedral orbit reflection $\varphi$ has a unique fixed point
`∃! x ∈ O, φ x = x`. -/
theorem IsOrbitReflection.existsUnique_fixed_of_odd {σ φ : Perm α} {O : Finset α}
    (hcyc : σ.IsCycleOn O) (hrefl : σ.IsOrbitReflection O φ) (hodd : Odd O.card) :
    ∃! x, x ∈ O ∧ φ x = x := by
  classical
  have hcard := hrefl.card_filter_fixed_eq_one_of_odd hcyc hodd
  rw [Finset.card_eq_one_iff_existsUnique] at hcard
  simpa only [Finset.mem_filter] using hcard

/-- On an even cyclic finset $O$, every element $a \in O$ is distinct from its antipodal point
$\sigma^{|O| / 2}(a)$. -/
theorem ne_pow_half_card_of_even {σ : Perm α} {O : Finset α}
    (hcyc : σ.IsCycleOn O) (heven : Even O.card) {a : α} (ha : a ∈ O) :
    a ≠ (σ ^ (O.card / 2)) a := by
  have hpos : 0 < O.card := Finset.card_pos.mpr ⟨a, ha⟩
  rcases heven with ⟨m, hm⟩
  have hm_pos : 0 < O.card / 2 := by omega
  have hm_lt : O.card / 2 < O.card := by omega
  intro hEq
  have h0 : (σ ^ 0) a = (σ ^ (O.card / 2)) a := by simpa using hEq
  exact hm_pos.ne (hcyc.injOn_pow_apply ha hpos hm_lt h0)

/-- On an even cyclic finset $O$, if a dihedral orbit reflection $\varphi$ fixes $a \in O$, then
the fixed-point set of $\varphi$ in $O$ is precisely the antipodal pair
$\{a, \sigma^{|O| / 2}(a)\}$. -/
theorem IsOrbitReflection.filter_fixed_eq_pair_of_even [DecidableEq α] {σ φ : Perm α}
    {O : Finset α} (hcyc : σ.IsCycleOn O) (hrefl : σ.IsOrbitReflection O φ)
    (heven : Even O.card) {a : α} (ha : a ∈ O) (hφa : φ a = a) :
    O.filter (fun x ↦ φ x = x) = {a, (σ ^ (O.card / 2)) a} := by
  have hpos : 0 < O.card := Finset.card_pos.mpr ⟨a, ha⟩
  have h0 : (σ ^ 0) a = φ a := by simp [hφa]
  conv_lhs => rw [← image_pow_range_card_eq_of_isCycleOn hcyc ha]
  rw [Finset.filter_image]
  have hfilter : (Finset.range O.card).filter (fun k ↦ φ ((σ ^ k) a) = (σ ^ k) a) =
      {0, O.card / 2} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    rcases heven with ⟨m, hm⟩
    refine ⟨fun ⟨hk, hfix⟩ ↦ ?_, fun hk_or ↦ ⟨by omega,
      (fixed_pow_iff_two_mul_eq_of_isCycleOn hcyc hrefl.2 ha hpos h0 (by omega)).mpr (by omega)⟩⟩
    have h2k := (fixed_pow_iff_two_mul_eq_of_isCycleOn hcyc hrefl.2 ha hpos h0 hk).mp hfix
    omega
  rw [hfilter, Finset.image_insert, Finset.image_singleton, pow_zero, one_apply]

/-- Fixed-point count dichotomy on an even cyclic finset: if $\varphi$ is a dihedral orbit
reflection on $O$ and $|O|$ is even, then $\varphi$ fixes either $0$ or $2$ elements of $O$. -/
theorem IsOrbitReflection.card_filter_fixed_eq_zero_or_two_of_even [DecidableEq α] {σ φ : Perm α}
    {O : Finset α} (hcyc : σ.IsCycleOn O) (hrefl : σ.IsOrbitReflection O φ)
    (heven : Even O.card) :
    (O.filter (fun x ↦ φ x = x)).card = 0 ∨ (O.filter (fun x ↦ φ x = x)).card = 2 := by
  rcases (O.filter (fun x ↦ φ x = x)).eq_empty_or_nonempty with hemp | ⟨a, ha⟩
  · left
    simp [hemp]
  · right
    obtain ⟨haO, hφa⟩ := Finset.mem_filter.mp ha
    rw [hrefl.filter_fixed_eq_pair_of_even hcyc heven haO hφa,
      Finset.card_pair (ne_pow_half_card_of_even hcyc heven haO)]

/-- Along an alternating $2$-colouring on a cyclic finset $O$, $\sigma^n(x)$ has the same colour
as $x$ if and only if $n$ is even. -/
lemma col_pow_eq_iff_even_of_isCycleOn {σ : Perm α} {O : Finset α}
    (hcyc : σ.IsCycleOn O) {col : α → Bool} (hcol : ∀ x ∈ O, col (σ x) = !(col x))
    {x : α} (hx : x ∈ O) (n : ℕ) :
    col ((σ ^ n) x) = col x ↔ Even n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply, hcol ((σ ^ n) x) (Set.MapsTo.perm_pow hcyc.1.mapsTo n hx),
      Nat.even_add_one, ← ih]
    cases col ((σ ^ n) x) <;> cases col x <;> decide

/-- Any nonempty cyclic finset $O$ admitting a $2$-colouring that alternates along $\sigma$ has
even cardinality. -/
theorem even_card_of_alternating {σ : Perm α} {O : Finset α}
    (hcyc : σ.IsCycleOn O) (hne : O.Nonempty) {col : α → Bool}
    (hcol : ∀ x ∈ O, col (σ x) = !(col x)) :
    Even O.card := by
  obtain ⟨x₀, hx₀⟩ := hne
  exact (col_pow_eq_iff_even_of_isCycleOn hcyc hcol hx₀ O.card).mp
    (by rw [hcyc.pow_card_apply hx₀])

/-- Existence of a fixed point for a colour-preserving dihedral orbit reflection on an
alternatingly $2$-coloured nonempty cyclic finset $O$. -/
theorem IsOrbitReflection.exists_fixed_of_alternating {σ φ : Perm α} {O : Finset α}
    (hcyc : σ.IsCycleOn O) (hne : O.Nonempty) (hrefl : σ.IsOrbitReflection O φ)
    {col : α → Bool} (hcol : ∀ x ∈ O, col (σ x) = !(col x))
    (hφcol : ∀ x ∈ O, col (φ x) = col x) :
    ∃ a ∈ O, φ a = a := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨s, _, hs⟩ := hcyc.exists_pow_eq hx₀ (hrefl.1 x₀ hx₀)
  have hev : Even s :=
    (col_pow_eq_iff_even_of_isCycleOn hcyc hcol hx₀ s).mp (by rw [hs, hφcol x₀ hx₀])
  obtain ⟨k, rfl⟩ := hev
  refine ⟨(σ ^ k) x₀, Set.MapsTo.perm_pow hcyc.1.mapsTo k hx₀, ?_⟩
  rw [apply_pow_eq_inv_pow_apply_of_isCycleOn hcyc hrefl.2 hx₀ k, ← hs, ← mul_apply, pow_add,
    inv_pow, inv_mul_cancel_left]

/-- Alternating $2$-colouring fixed-point theorem: if $\mathrm{col}$ alternates along $\sigma$ on a
nonempty cyclic finset $O$ and a dihedral orbit reflection $\varphi$ preserves $\mathrm{col}$ on
$O$, then $\varphi$ fixes exactly $2$ elements of $O$. -/
theorem IsOrbitReflection.card_filter_fixed_eq_two_of_alternating [DecidableEq α] {σ φ : Perm α}
    {O : Finset α} (hcyc : σ.IsCycleOn O) (hne : O.Nonempty) (hrefl : σ.IsOrbitReflection O φ)
    {col : α → Bool} (hcol : ∀ x ∈ O, col (σ x) = !(col x))
    (hφcol : ∀ x ∈ O, col (φ x) = col x) :
    (O.filter (fun x ↦ φ x = x)).card = 2 := by
  have hev := even_card_of_alternating hcyc hne hcol
  obtain ⟨a, haO, hφa⟩ := hrefl.exists_fixed_of_alternating hcyc hne hcol hφcol
  rw [hrefl.filter_fixed_eq_pair_of_even hcyc hev haO hφa,
    Finset.card_pair (ne_pow_half_card_of_even hcyc hev haO)]

end DihedralReflection

section FinFourWitnesses

/-- Positive witness for `Equiv.Perm.IsOrbitReflection` on `Perm (Fin 4)`: negation `Equiv.neg`
is a dihedral orbit reflection for `finRotate 4` on `Finset.univ`. -/
theorem isOrbitReflection_finRotate_four_neg :
    (finRotate 4).IsOrbitReflection Finset.univ (Equiv.neg (Fin 4)) := by
  rw [isOrbitReflection_iff]
  decide

/-- Negative witness for `Equiv.Perm.IsOrbitReflection` on `Perm (Fin 4)`: the identity permutation
is not a dihedral orbit reflection for `finRotate 4` on `Finset.univ`. -/
theorem not_isOrbitReflection_finRotate_four_one :
    ¬ (finRotate 4).IsOrbitReflection Finset.univ (1 : Perm (Fin 4)) := by
  rw [isOrbitReflection_iff]
  decide

end FinFourWitnesses

end Equiv.Perm
