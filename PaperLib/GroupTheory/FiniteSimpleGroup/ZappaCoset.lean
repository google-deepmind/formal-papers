module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Support
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.GroupTheory.Sylow

import Mathlib.Algebra.Group.Shrink
import Mathlib.Data.Fintype.Shrink
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# `p`-Elements and Conder's Conjecture on Sylow Cosets

This module defines `p`-elements of a group (`Group.IsPElement`), develops their elementary
algebraic and permutation-orbit API, and states Conder's conjecture on Sylow `p`-subgroup cosets
consisting solely of `p`-elements in finite simple groups (`Group.ConderConjectureFor` and
`Group.ConderConjecture`), together with unconditional base cases for finite abelian simple groups
and concrete separating witnesses, under standard Lean axioms.

## Main declarations

* `Group.IsPElement`, `Group.isPElement_def`, `Group.isPElement_one`,
  `Group.isPElement_iff_exists_pow_eq_one`, `Group.isPElement_iff_isPGroup_zpowers`,
  `Group.IsPElement.pow`, `Group.IsPElement.inv`, `Group.isPElement_inv`,
  `Group.IsPElement.zpow`, `Group.IsPElement.conj`, `Group.isPElement_mul_comm`,
  `Group.IsPElement.of_injective`, `IsPGroup.isPElement`,
  `Group.forall_coset_isPElement_mul_left`: definition and group-theoretic API for `p`-elements.
* `Group.isPElement_perm_iff_forall_natCard_orbit`, `Group.isPElement_mul_iff_of_disjoint`,
  `Group.IsPElement.orderOf_le_pow_of_card_lt`: orbit-length, disjoint-product, and order-bound
  characterizations of `p`-elements in finite symmetric groups.
* `Group.ConderConjectureFor`, `Group.conderConjectureFor_def`, `Group.conderConjectureFor_iff`,
  `Group.ConderConjectureFor.of_mulEquiv`, `Group.conderConjectureFor_iff_of_mulEquiv`,
  `Group.ConderConjecture`, `Group.conderConjecture_def`, `Group.conderConjecture_iff`,
  `Group.conderConjecture_iff_forall`, `Group.conderConjecture_iff_universe`: Conder's conjecture
  on nontrivial Sylow `p`-subgroup cosets consisting solely of `p`-elements.
* `Group.conderConjectureFor_of_isMulCommutative`,
  `Group.conderConjectureFor_multiplicative_zmod`,
  `Group.isPElement_and_not_isPElement_witness`: unconditional abelian-simple base case and
  separating witnesses.

## References

* Ru Zhang, Rulin Shen, *On Zappa's question in the case of alternating groups*,
  arXiv:2603.09369 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Group

/-! ### `p`-elements in groups -/

/-- An element `g` of a group `G` is a `p`-element if its order is a power of `p`. -/
def IsPElement {G : Type*} [Group G] (p : ℕ) (g : G) : Prop := ∃ k : ℕ, orderOf g = p ^ k

@[grind =]
theorem isPElement_def {G : Type*} [Group G] (p : ℕ) (g : G) :
    IsPElement p g ↔ ∃ k : ℕ, orderOf g = p ^ k := by rfl

@[simp, grind .]
theorem isPElement_one {G : Type*} [Group G] (p : ℕ) : IsPElement p (1 : G) :=
  ⟨0, by simp⟩

/-- For a prime `p`, `g` is a `p`-element if and only if `g ^ (p ^ k) = 1` for some `k : ℕ`. -/
theorem isPElement_iff_exists_pow_eq_one {G : Type*} [Group G] {p : ℕ} [hp : Fact p.Prime]
    {g : G} : IsPElement p g ↔ ∃ k : ℕ, g ^ (p ^ k) = 1 := by
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, by rw [← hk, pow_orderOf_eq_one]⟩, fun ⟨k, hk⟩ ↦ ?_⟩
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp.out).mp (orderOf_dvd_of_pow_eq_one hk)
  exact ⟨j, hj⟩

/-- For a prime `p`, `g` is a `p`-element if and only if `Subgroup.zpowers g` is a `p`-group. -/
theorem isPElement_iff_isPGroup_zpowers {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] {g : G} :
    IsPElement p g ↔ IsPGroup p (Subgroup.zpowers g) := by
  refine ⟨fun ⟨k, hk⟩ ↦ IsPGroup.of_card ((Nat.card_zpowers g).trans hk), fun h ↦ ?_⟩
  obtain ⟨k, hk⟩ := h ⟨g, Subgroup.mem_zpowers g⟩
  exact isPElement_iff_exists_pow_eq_one.mpr ⟨k, congrArg Subtype.val hk⟩

/-- Natural-number powers of a `p`-element (for `p` prime) are `p`-elements. -/
theorem IsPElement.pow {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] {g : G}
    (hg : IsPElement p g) (n : ℕ) : IsPElement p (g ^ n) := by
  obtain ⟨k, hk⟩ := isPElement_iff_exists_pow_eq_one.mp hg
  exact isPElement_iff_exists_pow_eq_one.mpr ⟨k, by rw [← pow_mul, mul_comm, pow_mul, hk, one_pow]⟩

/-- The inverse of a `p`-element is a `p`-element. -/
theorem IsPElement.inv {G : Type*} [Group G] {p : ℕ} {g : G} (hg : IsPElement p g) :
    IsPElement p g⁻¹ :=
  let ⟨k, hk⟩ := hg
  ⟨k, (orderOf_inv g).trans hk⟩

@[simp]
theorem isPElement_inv {G : Type*} [Group G] {p : ℕ} {g : G} :
    IsPElement p g⁻¹ ↔ IsPElement p g :=
  ⟨fun h ↦ inv_inv g ▸ h.inv, IsPElement.inv⟩

/-- Integer powers of a `p`-element (for `p` prime) are `p`-elements. -/
theorem IsPElement.zpow {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] {g : G}
    (hg : IsPElement p g) (n : ℤ) : IsPElement p (g ^ n) := by
  cases n with
  | ofNat m => simpa using hg.pow m
  | negSucc m => exact zpow_negSucc g m ▸ (hg.pow (m + 1)).inv

/-- Being a `p`-element is invariant under conjugation. -/
theorem IsPElement.conj {G : Type*} [Group G] {p : ℕ} (h g : G) :
    IsPElement p (h * g * h⁻¹) ↔ IsPElement p g := by
  simp only [IsPElement, ← MulAut.conj_apply, MulEquiv.orderOf_eq]

/-- Being a `p`-element is symmetric in a product `g * h` versus `h * g`. -/
theorem isPElement_mul_comm {G : Type*} [Group G] {p : ℕ} (g h : G) :
    IsPElement p (g * h) ↔ IsPElement p (h * g) := by
  simpa [mul_assoc] using IsPElement.conj g (h * g)

/-- Injective group homomorphisms reflect and preserve `p`-elements. -/
theorem IsPElement.of_injective {G H : Type*} [Group G] [Group H] {p : ℕ} {f : H →* G}
    (hf : Function.Injective f) {x : H} : IsPElement p (f x) ↔ IsPElement p x := by
  simp only [IsPElement, orderOf_injective f hf x]

/-- Left coset shifting by an element of `P` preserves the all-`p`-element property of `P α`. -/
theorem forall_coset_isPElement_mul_left {G : Type*} [Group G] {p : ℕ} {P : Subgroup G}
    {α h : G} (hh : h ∈ P) (hcos : ∀ g ∈ P, IsPElement p (g * α)) :
    ∀ g ∈ P, IsPElement p (g * (h * α)) := fun g hg ↦ by
  simpa [mul_assoc] using hcos (g * h) (P.mul_mem hg hh)

/-! ### Permutation `p`-elements -/

/-- For a prime `p`, a permutation `α` on a finite set `Ω` is a `p`-element if and only if every
`⟨α⟩`-orbit has cardinality a power of `p`. -/
theorem isPElement_perm_iff_forall_natCard_orbit {Ω : Type*} [Finite Ω] {p : ℕ} [hp : Fact p.Prime]
    {α : Equiv.Perm Ω} :
    IsPElement p α ↔
      ∀ x : Ω, ∃ t : ℕ, Nat.card (MulAction.orbit (Subgroup.zpowers α) x) = p ^ t := by
  have : Fintype Ω := Fintype.ofFinite Ω
  classical
  constructor
  · intro hα x
    obtain ⟨k, hk⟩ := isPElement_iff_exists_pow_eq_one.mp hα
    have hcard_dvd : Nat.card (MulAction.orbit (Subgroup.zpowers α) x) ∣ orderOf α := by
      have hcard : Nat.card (MulAction.orbit (Subgroup.zpowers α) x) =
          Nat.card (Subgroup.zpowers α ⧸ MulAction.stabilizer (Subgroup.zpowers α) x) :=
        Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (Subgroup.zpowers α) x)
      rw [hcard, ← Nat.card_zpowers α]
      exact Subgroup.card_quotient_dvd_card (MulAction.stabilizer (Subgroup.zpowers α) x)
    have hord_dvd : orderOf α ∣ p ^ k := orderOf_dvd_of_pow_eq_one hk
    obtain ⟨t, -, ht⟩ := (Nat.dvd_prime_pow hp.out).mp (hcard_dvd.trans hord_dvd)
    exact ⟨t, ht⟩
  · intro horb
    choose f hf using horb
    let M : ℕ := Finset.univ.sup f
    refine isPElement_iff_exists_pow_eq_one.mpr ⟨M, ?_⟩
    ext x
    let S := MulAction.stabilizer (Subgroup.zpowers α) x
    have : Fintype (Subgroup.zpowers α ⧸ S) := Fintype.ofFinite _
    have hcard : Fintype.card (Subgroup.zpowers α ⧸ S) = p ^ f x := by
      rw [← Nat.card_eq_fintype_card]
      exact (Nat.card_congr
        (MulAction.orbitEquivQuotientStabilizer (Subgroup.zpowers α) x)).symm.trans (hf x)
    let a : Subgroup.zpowers α := ⟨α, Subgroup.mem_zpowers α⟩
    have hq1 : (QuotientGroup.mk a : Subgroup.zpowers α ⧸ S) ^ (p ^ f x) = 1 := by
      rw [← hcard]; exact pow_card_eq_one
    have hmemS : a ^ (p ^ f x) ∈ S := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]; exact hq1
    have hfix : (α ^ (p ^ f x)) x = x := by
      simpa [S, MulAction.mem_stabilizer_iff, a] using hmemS
    obtain ⟨q, hq⟩ := Nat.pow_dvd_pow p (Finset.le_sup (f := f) (Finset.mem_univ x))
    rw [hq, pow_mul]
    exact Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hfix q

/-- A product of disjoint permutations on a finite set is a `p`-element if and only if both factors
are `p`-elements. -/
theorem isPElement_mul_iff_of_disjoint {Ω : Type*} [Finite Ω] {p : ℕ} [hp : Fact p.Prime]
    {α β : Equiv.Perm Ω} (hdisj : α.Disjoint β) :
    IsPElement p (α * β) ↔ IsPElement p α ∧ IsPElement p β := by
  have : Fintype Ω := Fintype.ofFinite Ω
  constructor
  · intro hab
    obtain ⟨k, hk⟩ := isPElement_iff_exists_pow_eq_one.mp hab
    have hcomm : Commute α β := hdisj.commute
    have hpow : α ^ (p ^ k) * β ^ (p ^ k) = 1 := by rw [← hcomm.mul_pow, hk]
    have hα : α ^ (p ^ k) = 1 := by
      ext x
      rcases hdisj x with hαx | hβx
      · exact Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hαx (p ^ k)
      · have hβpow : (β ^ (p ^ k)) x = x :=
          Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hβx (p ^ k)
        have hx := congrArg (fun g : Equiv.Perm Ω ↦ g x) hpow
        simpa [Equiv.Perm.mul_apply, hβpow] using hx
    have hβ : β ^ (p ^ k) = 1 := by simpa [hα] using hpow
    exact ⟨isPElement_iff_exists_pow_eq_one.mpr ⟨k, hα⟩,
      isPElement_iff_exists_pow_eq_one.mpr ⟨k, hβ⟩⟩
  · rintro ⟨hα, hβ⟩
    obtain ⟨k₁, hk₁⟩ := isPElement_iff_exists_pow_eq_one.mp hα
    obtain ⟨k₂, hk₂⟩ := isPElement_iff_exists_pow_eq_one.mp hβ
    refine isPElement_iff_exists_pow_eq_one.mpr ⟨max k₁ k₂, ?_⟩
    rw [hdisj.commute.mul_pow]
    have h1 : α ^ (p ^ max k₁ k₂) = 1 := by
      have : p ^ k₁ ∣ p ^ max k₁ k₂ := Nat.pow_dvd_pow p (le_max_left k₁ k₂)
      obtain ⟨m, hm⟩ := this; rw [hm, pow_mul, hk₁, one_pow]
    have h2 : β ^ (p ^ max k₁ k₂) = 1 := by
      have : p ^ k₂ ∣ p ^ max k₁ k₂ := Nat.pow_dvd_pow p (le_max_right k₁ k₂)
      obtain ⟨m, hm⟩ := this; rw [hm, pow_mul, hk₂, one_pow]
    rw [h1, h2, one_mul]

/-- If `α` is a permutation `p`-element (for `p` prime) on a finite set `Ω` with
`|Ω| < p ^ (m + 1)`, then `orderOf α ≤ p ^ m`. -/
theorem IsPElement.orderOf_le_pow_of_card_lt {Ω : Type*} [Fintype Ω] {p m : ℕ}
    [hp : Fact p.Prime] {α : Equiv.Perm Ω} (hα : IsPElement p α)
    (hcard : Fintype.card Ω < p ^ (m + 1)) : orderOf α ≤ p ^ m := by
  classical
  obtain ⟨r, hr⟩ := hα
  rcases eq_or_ne r 0 with rfl | hr0
  · exact hr.trans_le (pow_zero p ▸ Nat.one_le_pow m p hp.out.pos)
  · have hex : ∃ c ∈ α.cycleType, ¬ c ∣ p ^ (r - 1) := by
      by_contra h; push Not at h
      have hdvd : orderOf α ∣ p ^ (r - 1) := α.lcm_cycleType ▸ Multiset.lcm_dvd.mpr h
      rw [hr, Nat.pow_dvd_pow_iff_le_right hp.out.one_lt] at hdvd; omega
    obtain ⟨c, hc, hndvd⟩ := hex
    obtain ⟨j, hjr, rfl⟩ := (Nat.dvd_prime_pow hp.out).mp (hr ▸ Equiv.Perm.dvd_of_mem_cycleType hc)
    have hj : j = r := Classical.byContradiction fun hne ↦ hndvd (Nat.pow_dvd_pow p (by omega))
    subst hj
    have hlt : p ^ j < p ^ (m + 1) :=
      (Multiset.le_sum_of_mem hc).trans_lt (α.sum_cycleType_le.trans_lt hcard)
    have hjm : j < m + 1 := (Nat.pow_lt_pow_iff_right hp.out.one_lt).mp hlt
    exact hr.trans_le (Nat.pow_le_pow_right hp.out.pos (by omega))

/-! ### Conder's conjecture on Sylow cosets of `p`-elements -/

/-- **Conder's Conjecture** specialized to a group `S`: if `S` is finite and simple and a
nontrivial coset `P g` of a Sylow `p`-subgroup `P` of `S` consists entirely of `p`-elements, then
`|P| = 5` (M. D. E. Conder, *Adv. Math.* **313** (2017), 167–175; following G. Zappa,
*Arch. Math.* **13** (1962), 169–173). -/
def ConderConjectureFor (S : Type*) [Group S] : Prop :=
  Finite S → IsSimpleGroup S → ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p S) (g : S),
    g ∉ P → (∀ x ∈ P, IsPElement p (x * g)) → Nat.card P = 5

theorem conderConjectureFor_def (S : Type*) [Group S] :
    ConderConjectureFor S = (Finite S → IsSimpleGroup S → ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p S)
      (g : S), g ∉ P → (∀ x ∈ P, IsPElement p (x * g)) → Nat.card P = 5) := by rfl

@[simp]
theorem conderConjectureFor_iff (S : Type*) [Group S] :
    ConderConjectureFor S ↔ (Finite S → IsSimpleGroup S → ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p S)
      (g : S), g ∉ P → (∀ x ∈ P, IsPElement p (x * g)) → Nat.card P = 5) := by rfl

/-- `ConderConjectureFor` is invariant under group isomorphism. -/
theorem ConderConjectureFor.of_mulEquiv {S₁ S₂ : Type*} [Group S₁] [Group S₂]
    (e : S₁ ≃* S₂) (h₁ : ConderConjectureFor S₁) : ConderConjectureFor S₂ := by
  intro hFin₂ hS₂ p _ P₂ g₂ hg₂ hcoset₂
  have hFin₁ : Finite S₁ := Finite.of_equiv S₂ e.symm.toEquiv
  have hS₁ : IsSimpleGroup S₁ := e.isSimpleGroup
  let P₁ : Sylow p S₁ := P₂.mapSurjective (f := e.symm.toMonoidHom) e.symm.surjective
  have hmem : ∀ x : S₁, x ∈ P₁ ↔ e x ∈ P₂ := fun x ↦ by
    change x ∈ (P₂ : Subgroup S₂).map e.symm.toMonoidHom ↔ e x ∈ P₂
    exact ⟨fun ⟨y, hy, hxy⟩ ↦ by simpa [← hxy] using hy, fun hx ↦ ⟨e x, hx, by simp⟩⟩
  have hg₁ : e.symm g₂ ∉ P₁ := by rw [hmem, e.apply_symm_apply]; exact hg₂
  have hcoset₁ : ∀ x ∈ P₁, IsPElement p (x * e.symm g₂) := fun x hx ↦ by
    rw [← IsPElement.of_injective (f := e.toMonoidHom) e.injective]
    simpa [map_mul] using hcoset₂ (e x) ((hmem x).mp hx)
  have heq : Nat.card P₂ = Nat.card P₁ := Nat.card_congr
    ((P₂ : Subgroup S₂).equivMapOfInjective e.symm.toMonoidHom e.symm.injective).toEquiv
  exact heq.trans (h₁ hFin₁ hS₁ p P₁ (e.symm g₂) hg₁ hcoset₁)

/-- `ConderConjectureFor` is preserved and reflected by group isomorphisms. -/
theorem conderConjectureFor_iff_of_mulEquiv {S₁ S₂ : Type*} [Group S₁] [Group S₂]
    (e : S₁ ≃* S₂) : ConderConjectureFor S₁ ↔ ConderConjectureFor S₂ :=
  ⟨ConderConjectureFor.of_mulEquiv e, ConderConjectureFor.of_mulEquiv e.symm⟩

/-- **Conder's Conjecture**: in every finite simple group `S`, if a nontrivial coset `P g` of a
Sylow `p`-subgroup `P` of `S` consists entirely of `p`-elements, then `|P| = 5`
(M. D. E. Conder, *Adv. Math.* **313** (2017), 167–175). -/
def ConderConjecture.{u} : Prop :=
  ∀ (S : Type u) [Group S] [Finite S] [IsSimpleGroup S] (p : ℕ) [Fact p.Prime]
    (P : Sylow p S) (g : S), g ∉ P → (∀ x ∈ P, IsPElement p (x * g)) → Nat.card P = 5

theorem conderConjecture_def.{u} :
    ConderConjecture.{u} = ∀ (S : Type u) [Group S] [Finite S] [IsSimpleGroup S] (p : ℕ)
      [Fact p.Prime] (P : Sylow p S) (g : S),
      g ∉ P → (∀ x ∈ P, IsPElement p (x * g)) → Nat.card P = 5 := by rfl

@[simp]
theorem conderConjecture_iff.{u} :
    ConderConjecture.{u} ↔ ∀ (S : Type u) [Group S] [Finite S] [IsSimpleGroup S] (p : ℕ)
      [Fact p.Prime] (P : Sylow p S) (g : S),
      g ∉ P → (∀ x ∈ P, IsPElement p (x * g)) → Nat.card P = 5 := by rfl

/-- `ConderConjecture.{u}` is equivalent to `∀ S : Type u, ConderConjectureFor S`. -/
theorem conderConjecture_iff_forall.{u} :
    ConderConjecture.{u} ↔ ∀ (S : Type u) [Group S], ConderConjectureFor S :=
  ⟨fun h S _ hFin hS p _ P g hg hc ↦ @h S _ hFin hS p _ P g hg hc,
   fun h S _ hFin hS p _ P g hg hc ↦ h S hFin hS p P g hg hc⟩

/-- Universe invariance of `ConderConjecture`: truth in `Type u` is equivalent to truth in
`Type v` for any two universe levels `u` and `v`. -/
theorem conderConjecture_iff_universe.{u, v} :
    ConderConjecture.{u} ↔ ConderConjecture.{v} := by
  constructor
  · intro h S _ hFin hS p _ P g hg hc
    let e : Shrink.{u} S ≃* S := Shrink.mulEquiv
    have h0 : ConderConjectureFor (Shrink.{u} S) := fun hFin₀ hS₀ p' _ P' g' hg' hc' ↦
      @h (Shrink.{u} S) _ hFin₀ hS₀ p' _ P' g' hg' hc'
    exact h0.of_mulEquiv e hFin hS p P g hg hc
  · intro h S _ hFin hS p _ P g hg hc
    let e : Shrink.{v} S ≃* S := Shrink.mulEquiv
    have h0 : ConderConjectureFor (Shrink.{v} S) := fun hFin₀ hS₀ p' _ P' g' hg' hc' ↦
      @h (Shrink.{v} S) _ hFin₀ hS₀ p' _ P' g' hg' hc'
    exact h0.of_mulEquiv e hFin hS p P g hg hc

/-! ### Unconditional abelian base case and separating witnesses -/

/-- Every abelian group satisfies `ConderConjectureFor`: any Sylow `p`-subgroup of a finite
abelian simple group is normal, hence either `⊤` (no nontrivial cosets) or `⊥` (every nontrivial
element has prime order `|S| ≠ p` and is not a `p`-element). -/
theorem conderConjectureFor_of_isMulCommutative (S : Type*) [Group S] [IsMulCommutative S] :
    ConderConjectureFor S := by
  intro hFin hS p hp P g hg hcoset
  have : (P : Subgroup S).Normal :=
    ⟨fun n hn x ↦ by
      rw [IsMulCommutative.is_comm.comm x n, mul_assoc, mul_inv_cancel, mul_one]
      exact hn⟩
  rcases hS.eq_bot_or_eq_top_of_normal (P : Subgroup S) with hbot | htop
  · exfalso
    have hg1 : g ≠ 1 := fun h1 ↦ hg (h1 ▸ P.one_mem)
    have hge : IsPElement p g := by simpa using hcoset 1 P.one_mem
    obtain ⟨k, hk⟩ := (isPElement_def p g).mp hge
    have hk_ne0 : k ≠ 0 := fun hk0 ↦ hg1 (orderOf_eq_one_iff.mp (hk.trans (by simp [hk0])))
    have hp_dvd_ord : p ∣ orderOf g := hk ▸ dvd_pow_self p hk_ne0
    have hp_dvd_card : p ∣ Nat.card S := hp_dvd_ord.trans (orderOf_dvd_natCard g)
    have hPcard : Nat.card P = 1 := by
      have : (P : Subgroup S) = ⊥ := hbot
      rw [this]; exact Nat.card_unique
    have hfac : (Nat.card S).factorization p = 0 := by
      have hcard := P.card_eq_multiplicity
      rw [hPcard] at hcard
      have hpow1 : p ^ (Nat.card S).factorization p = 1 := hcard.symm
      exact (Nat.pow_eq_one.mp hpow1).resolve_left hp.out.ne_one
    have hpos : 0 < (Nat.card S).factorization p :=
      hp.out.factorization_pos_of_dvd Nat.card_pos.ne' hp_dvd_card
    omega
  · exact (hg (show g ∈ (P : Subgroup S) from htop ▸ Subgroup.mem_top g)).elim

/-- For every prime `q`, `Multiplicative (ZMod q)` is a finite simple group satisfying
`ConderConjectureFor`. -/
theorem conderConjectureFor_multiplicative_zmod (q : ℕ) [hp : Fact q.Prime] :
    IsSimpleGroup (Multiplicative (ZMod q)) ∧ ConderConjectureFor (Multiplicative (ZMod q)) := by
  have : NeZero q := ⟨hp.out.ne_zero⟩
  refine ⟨isSimpleGroup_of_prime_card (p := q) ?_,
    conderConjectureFor_of_isMulCommutative (Multiplicative (ZMod q))⟩
  rw [Nat.card_eq_fintype_card]
  simp

/-- Separating witnesses for `IsPElement`: in `Perm (Fin 3)`, the transposition `(0 1)` is a
`2`-element and not a `3`-element, while the `3`-cycle `(0 1 2)` is a `3`-element and not a
`2`-element. -/
theorem isPElement_and_not_isPElement_witness :
    let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    IsPElement 2 τ ∧ ¬ IsPElement 3 τ ∧ IsPElement 3 σ ∧ ¬ IsPElement 2 σ := by
  intro τ σ
  have hτ2 : orderOf τ = 2 := orderOf_eq_prime (by decide) (by decide)
  have hσ3 : orderOf σ = 3 := orderOf_eq_prime (by decide) (by decide)
  refine ⟨⟨1, by simpa using hτ2⟩, fun ⟨k, hk⟩ ↦ ?_, ⟨1, by simpa using hσ3⟩, fun ⟨k, hk⟩ ↦ ?_⟩
  · rw [hτ2] at hk
    have hdvd : 2 ∣ 3 ^ k := ⟨1, by omega⟩
    exact absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_two hdvd) (by decide)
  · rw [hσ3] at hk
    have hdvd : 3 ∣ 2 ^ k := ⟨1, by omega⟩
    exact absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_three hdvd) (by decide)

end Group

namespace IsPGroup

/-- Every element of a `p`-subgroup (for `p` prime) is a `p`-element in the ambient group. -/
theorem isPElement {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] {P : Subgroup G}
    (hP : IsPGroup p P) {g : G} (hg : g ∈ P) : Group.IsPElement p g := by
  obtain ⟨k, hk⟩ := hP.exists_orderOf_eq_pow ⟨g, hg⟩
  exact (Group.IsPElement.of_injective P.subtype_injective (x := ⟨g, hg⟩)).mpr ⟨k, hk⟩

end IsPGroup
