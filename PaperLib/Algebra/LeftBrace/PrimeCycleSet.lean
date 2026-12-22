module

public import PaperLib.Algebra.LeftBrace.CycleBase
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Tactic.Abel

/-!
# Simplicity and Prime-Size Classification of Finite Cycle Sets

This module establishes fundamental structural theorems on finite simple and prime-size
indecomposable non-degenerate cycle sets, including the Etingof–Schedler–Soloviev classification
of indecomposable involutive solutions of prime cardinality.

## Main declarations

- `YangBaxter.CycleSet.IsSimple.isIndecomposable`: every simple finite cycle set of cardinality
  $> 2$ is indecomposable (Cedó–Okniński).
- `YangBaxter.CycleSet.IsSimple.isIrretractable_of_not_prime`: every simple finite cycle set of
  non-prime cardinality is irretractable (Vendramin).
- `YangBaxter.CycleSet.isIndecomposable_zmod_of_pos`, `YangBaxter.CycleSet.isSimple_zmod_of_prime`:
  indecomposability and simplicity of cyclic shift cycle sets on $\mathbb{Z}/p\mathbb{Z}$.
- `YangBaxter.CycleSet.isRetractable_of_isIndecomposable_of_prime`,
  `YangBaxter.CycleSet.nonempty_equiv_zmod_of_isIndecomposable_of_prime`,
  `YangBaxter.CycleSet.isSimple_of_isIndecomposable_of_prime`: the Etingof–Schedler–Soloviev
  theorem that every finite indecomposable non-degenerate cycle set of prime cardinality is
  retractable, isomorphic to $\mathbb{Z}/p\mathbb{Z}$, and simple.

## References

- P. Etingof, T. Schedler, A. Soloviev, *Set-theoretical solutions to the quantum Yang–Baxter
  equation*, Duke Math. J. 100 (1999), 169–209.
- L. Vendramin, *Extensions of set-theoretic solutions of the Yang–Baxter equation and a
  conjecture of Gateva-Ivanova*, J. Pure Appl. Algebra 220 (2016), 2064–2076.
- M. Castelli, F. Catino, G. Pinto, *Indecomposable involutive set-theoretic solutions of the
  Yang–Baxter equation*, J. Algebra Appl. 18 (2019), 1950174.
- F. Cedó, J. Okniński, *Constructing finite simple solutions of the Yang–Baxter equation*, Adv.
  Math. 391 (2021), 107968.
* Marco Castelli, *A characterization of finite simple set-theoretic solutions of the
  Yang-Baxter equation*, arXiv:2203.16693 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace YangBaxter.CycleSet

open scoped LeftBrace

open PaperLib.YangBaxter.CycleSet

section SimplicityAndPrimeSize

attribute [local instance] zmod

/-- `Nat.card` form of the orbit-stabilizer theorem for finite groups and sets. -/
private lemma natCard_orbit_mul_stabilizer {G α : Type*} [Group G] [MulAction G α]
    [Finite G] [Finite α] (x : α) :
    Nat.card (MulAction.orbit G x) * Nat.card (MulAction.stabilizer G x) = Nat.card G := by
  let : Fintype G := Fintype.ofFinite G
  let : Fintype α := Fintype.ofFinite α
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact MulAction.card_orbit_mul_card_stabilizer_eq_card_group G x

/-- `Nat.card` form of Lagrange's theorem for additive subgroups of additive groups. -/
private lemma natCard_addSubgroup_dvd_card {G : Type*} [AddGroup G]
    (H : AddSubgroup G) : Nat.card H ∣ Nat.card G := by
  have h1 := Subgroup.card_subgroup_dvd_card (AddSubgroup.toSubgroup H)
  let eH : H ≃ AddSubgroup.toSubgroup H :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨Multiplicative.ofAdd x, hx⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨Multiplicative.toAdd x, hx⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr eH, Nat.card_congr (Multiplicative.ofAdd (α := G))]
  exact h1

/-- The orbit equivalence relation of `permGroup X` on $X$ is always a congruence of $X$. -/
private def permOrbitSetoid (X : Type*) [CycleSet X] : Setoid X :=
  MulAction.orbitRel (permGroup X) X

private lemma isCongruence_permOrbitSetoid (X : Type*) [CycleSet X] :
    IsCongruence X (permOrbitSetoid X) := by
  refine ⟨fun x y x' y' _ ⟨g, hg⟩ ↦ ?_, fun x y x' y' _ ⟨g, hg⟩ ↦ ?_⟩
  · change ∃ h : permGroup X, h • (sigma y y') = sigma x x'
    refine ⟨⟨sigma x, sigma_mem_permGroup x⟩ * g * ⟨sigma y, sigma_mem_permGroup y⟩⁻¹, ?_⟩
    change sigma x (g.val ((sigma y).symm (sigma y y'))) = sigma x x'
    rw [Equiv.symm_apply_apply]
    exact congrArg (sigma x) hg
  · change ∃ h : permGroup X, h • ((sigma y).symm y') = (sigma x).symm x'
    refine ⟨⟨sigma x, sigma_mem_permGroup x⟩⁻¹ * g * ⟨sigma y, sigma_mem_permGroup y⟩, ?_⟩
    change (sigma x).symm (g.val (sigma y ((sigma y).symm y'))) = (sigma x).symm x'
    rw [Equiv.apply_symm_apply]
    exact congrArg (sigma x).symm hg

/-- Every simple finite cycle set of cardinality strictly greater than $2$ is indecomposable
(Cedó–Okniński, Lemma 4.1). -/
theorem IsSimple.isIndecomposable {X : Type*} [CycleSet X] [Finite X]
    (hsimp : IsSimple X) (hcard : 2 < Nat.card X) : IsIndecomposable X := by
  have : Nonempty X := by
    have hpos : 0 < Nat.card X := by omega
    exact Nat.card_pos_iff.mp hpos |>.1
  have : IsCongruence X (permOrbitSetoid X) := isCongruence_permOrbitSetoid X
  rcases hsimp.eq_bot_or_eq_top_of_isCongruence (permOrbitSetoid X) with hbot | htop
  · exfalso
    have htriv : ∀ x y : X, sigma x y = y := by
      intro x y
      have hrel : permOrbitSetoid X (sigma x y) y := ⟨⟨sigma x, sigma_mem_permGroup x⟩, rfl⟩
      rw [hbot] at hrel
      exact hrel
    have htriv_symm : ∀ x y : X, (sigma x).symm y = y := fun x y ↦ by
      apply (sigma x).injective
      rw [Equiv.apply_symm_apply, htriv]
    have hnt : Nontrivial X := (isSimple_iff.mp hsimp).1
    rcases exists_pair_ne X with ⟨x, y, hxy⟩
    have hexz : ∃ z : X, z ≠ x ∧ z ≠ y := by
      by_contra hall
      push Not at hall
      have hle : Nat.card X ≤ 2 := by
        have : Fintype X := Fintype.ofFinite X
        classical
        rw [Nat.card_eq_fintype_card]
        calc
          Fintype.card X = (Finset.univ : Finset X).card := rfl
          _ ≤ ({x, y} : Finset X).card := Finset.card_le_card fun w _ ↦ by
              by_cases hwx : w = x
              · simp [hwx]
              · simp [hall w hwx]
          _ ≤ 2 := Finset.card_le_two
      omega
    rcases hexz with ⟨z, hzx, hzy⟩
    let c : Setoid X :=
      { r := fun a b ↦ a = b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x)
        iseqv :=
          { refl := fun _ ↦ Or.inl rfl
            symm := by rintro a b (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> tauto
            trans := by
              intro a b d hab hbd
              rcases hab with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hbd
              · rcases hbd with rfl | ⟨h1, _⟩ | ⟨_, rfl⟩
                · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
                · exact (hxy h1.symm).elim
                · exact Or.inl rfl
              · rcases hbd with rfl | ⟨_, rfl⟩ | ⟨h1, _⟩
                · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
                · exact Or.inl rfl
                · exact (hxy h1).elim } }
    have : IsCongruence X c :=
      ⟨fun a b a' b' _ ha'b' ↦ by rw [htriv, htriv]; exact ha'b',
       fun a b a' b' _ ha'b' ↦ by rw [htriv_symm, htriv_symm]; exact ha'b'⟩
    rcases hsimp.eq_bot_or_eq_top_of_isCongruence c with hcb | hct
    · have hrel : c x y := Or.inr (Or.inl ⟨rfl, rfl⟩)
      rw [hcb] at hrel
      exact hxy hrel
    · have hrel : c x z := by rw [hct]; exact True.intro
      rcases hrel with h1 | ⟨_, h2⟩ | ⟨h3, _⟩
      · exact hzx h1.symm
      · exact hzy h2
      · exact hxy h3
  · rw [isIndecomposable_iff]
    refine ⟨inferInstance, ⟨fun x y ↦ ?_⟩⟩
    have hrel : permOrbitSetoid X y x := by rw [htop]; exact True.intro
    exact hrel

/-- The cyclic shift cycle set `ZMod n` is indecomposable for every $n \ge 1$. -/
theorem isIndecomposable_zmod_of_pos {n : ℕ} [NeZero n] : IsIndecomposable (ZMod n) := by
  rw [isIndecomposable_iff]
  refine ⟨⟨0⟩, ⟨fun x y ↦ ?_⟩⟩
  let g : permGroup (ZMod n) := ⟨sigma (0 : ZMod n), sigma_mem_permGroup 0⟩
  have hpow : ∀ k : ℕ, (g ^ k) • x = x + (k : ZMod n) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_smul, ih]
      change (x + (k : ZMod n)) + 1 = x + ((k + 1 : ℕ) : ZMod n)
      push_cast
      ring
  refine ⟨g ^ (y - x).val, ?_⟩
  rw [hpow, ZMod.natCast_zmod_val, add_sub_cancel]

/-- The cyclic shift cycle set `ZMod p` is simple for every prime $p$. -/
theorem isSimple_zmod_of_prime {p : ℕ} (hp : p.Prime) : IsSimple (ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [isSimple_iff_congruence]
  refine ⟨inferInstance, fun c hc ↦ ?_⟩
  have hstep : ∀ k : ℕ, ∀ u v : ZMod p, c u v → c (u + k) (v + k) := by
    intro k
    induction k with
    | zero => intro u v h; simpa using h
    | succ k ih =>
      intro u v h
      have h1 := hc.sigma_rel (c.refl 0) (ih u v h)
      change c ((u + k) + 1) ((v + k) + 1) at h1
      push_cast
      simpa [add_assoc] using h1
  let H : AddSubgroup (ZMod p) :=
    { carrier := {d : ZMod p | c d 0}
      zero_mem' := c.refl 0
      add_mem' := fun {a b} ha hb ↦ by
        have h1 := hstep b.val a 0 ha
        rw [ZMod.natCast_zmod_val, zero_add] at h1
        exact c.trans h1 hb
      neg_mem' := fun {a} ha ↦ by
        have h1 := hstep (-a).val a 0 ha
        rw [ZMod.natCast_zmod_val, add_neg_cancel, zero_add] at h1
        exact c.symm h1 }
  have hdvd : Nat.card H ∣ p := by
    have h1 := natCard_addSubgroup_dvd_card H
    rwa [Nat.card_zmod] at h1
  have hrel_iff : ∀ x y : ZMod p, c x y ↔ x - y ∈ H := by
    intro x y
    constructor
    · intro hxy
      have h1 := hstep (-y).val x y hxy
      rw [ZMod.natCast_zmod_val, add_neg_cancel, ← sub_eq_add_neg] at h1
      exact h1
    · intro hmem
      have h1 := hstep y.val (x - y) 0 hmem
      rw [ZMod.natCast_zmod_val, sub_add_cancel, zero_add] at h1
      exact h1
  rcases hp.eq_one_or_self_of_dvd (Nat.card H) hdvd with h1 | hp'
  · left
    ext x y
    rw [Setoid.bot_def, hrel_iff]
    constructor
    · intro hmem
      have : Subsingleton H := (Nat.card_eq_one_iff_unique.mp h1).1
      have h0 : (⟨x - y, hmem⟩ : H) = ⟨0, H.zero_mem⟩ := Subsingleton.elim _ _
      exact sub_eq_zero.mp (congrArg Subtype.val h0)
    · rintro rfl
      rw [sub_self]
      exact H.zero_mem
  · right
    ext x y
    rw [Setoid.top_def, hrel_iff]
    have : Fintype H := Fintype.ofFinite H
    have hcard_eq : Fintype.card H = Fintype.card (ZMod p) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hp', Nat.card_zmod]
    have htop : (H : Set (ZMod p)) = Set.univ := by
      classical
      have hfin : (H : Set (ZMod p)).toFinset = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa [Set.toFinset_card] using hcard_eq)
      ext w
      simpa using Finset.ext_iff.mp hfin w
    exact iff_true_intro (Set.ext_iff.mp htop (x - y) |>.mpr True.intro)

/-- A finite simple cycle set whose cardinality is not prime is irretractable
(Cedó–Okniński, Proposition 4.2). -/
theorem IsSimple.isIrretractable_of_not_prime {X : Type*} [CycleSet X] [Finite X]
    (hsimp : IsSimple X) (hnp : ¬ (Nat.card X).Prime) :
    IsIrretractable X := by
  have : Nontrivial X := (isSimple_iff.mp hsimp).1
  have hcard_gt1 : 1 < Nat.card X := Finite.one_lt_card
  have hcard_gt2 : 2 < Nat.card X := by
    by_contra hle
    have h2 : Nat.card X = 2 := by omega
    exact hnp (h2 ▸ Nat.prime_two)
  have hind : IsIndecomposable X := hsimp.isIndecomposable hcard_gt2
  rw [← retractSetoid_eq_bot_iff]
  rcases hsimp.eq_bot_or_eq_top_of_isCongruence (retractSetoid X) with hbot | htop
  · exact hbot
  · exfalso
    rw [retractSetoid_eq_top_iff] at htop
    rcases (isIndecomposable_iff.mp hind) with ⟨⟨x₀⟩, htrans⟩
    set τ : Equiv.Perm X := sigma x₀
    have hgen : permGroup X = Subgroup.zpowers τ := by
      apply le_antisymm
      · rw [permGroup_def, Subgroup.closure_le]
        rintro _ ⟨x, rfl⟩
        rw [htop x x₀]
        exact Subgroup.mem_zpowers τ
      · rw [Subgroup.zpowers_le]
        exact sigma_mem_permGroup x₀
    have hord_eq : orderOf τ = Nat.card X := by
      have horb : MulAction.orbit (Subgroup.zpowers τ) x₀ = Set.univ := by
        ext y
        simp only [Set.mem_univ, iff_true, MulAction.mem_orbit_iff]
        rcases htrans.exists_smul_eq x₀ y with ⟨g, hg⟩
        have hg' : g.val ∈ Subgroup.zpowers τ := hgen ▸ g.property
        exact ⟨⟨g.val, hg'⟩, hg⟩
      have hcard_orb : Nat.card (MulAction.orbit (Subgroup.zpowers τ) x₀) = Nat.card X := by
        rw [horb]
        exact Nat.card_congr (Equiv.Set.univ X)
      have hstab_bot : MulAction.stabilizer (Subgroup.zpowers τ) x₀ = ⊥ := by
        rw [eq_bot_iff]
        intro ⟨g, hg⟩ hgx
        rw [Subgroup.mem_bot]
        apply Subtype.ext
        ext y
        rcases htrans.exists_smul_eq x₀ y with ⟨h, rfl⟩
        have hh : h.val ∈ Subgroup.zpowers τ := hgen ▸ h.property
        rcases Subgroup.mem_zpowers_iff.mp hg with ⟨k, hk⟩
        rcases Subgroup.mem_zpowers_iff.mp hh with ⟨m, hm⟩
        change g (h.val x₀) = h.val x₀
        rw [← hk, ← hm]
        have hcomm : (τ ^ k) * (τ ^ m) = (τ ^ m) * (τ ^ k) := by
          rw [← zpow_add, ← zpow_add, add_comm]
        have h1 : (τ ^ k) ((τ ^ m) x₀) = (τ ^ m) ((τ ^ k) x₀) :=
          Equiv.congr_fun hcomm x₀
        rw [h1]
        have hgx' : (τ ^ k) x₀ = x₀ := by rwa [hk]
        exact congrArg (τ ^ m) hgx'
      have hmul := natCard_orbit_mul_stabilizer (G := Subgroup.zpowers τ) x₀
      have hstab_one : Nat.card (MulAction.stabilizer (Subgroup.zpowers τ) x₀) = 1 := by
        rw [hstab_bot]
        exact Nat.card_unique
      rw [hcard_orb, hstab_one, mul_one, Nat.card_zpowers] at hmul
      exact hmul.symm
    rcases Nat.exists_dvd_of_not_prime2 (by omega : 2 ≤ Nat.card X) hnp with ⟨d, hdvd, hd1, hdn⟩
    let K : Subgroup (Equiv.Perm X) := Subgroup.zpowers (τ ^ d)
    let c : Setoid X := MulAction.orbitRel K X
    have : IsCongruence X c := by
      refine ⟨fun x y x' y' _ ⟨⟨g, hg⟩, hgy⟩ ↦ ?_, fun x y x' y' _ ⟨⟨g, hg⟩, hgy⟩ ↦ ?_⟩
      · rcases Subgroup.mem_zpowers_iff.mp hg with ⟨k, hk⟩
        refine ⟨⟨(τ ^ d) ^ k, Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩⟩, ?_⟩
        change ((τ ^ d) ^ k) (sigma y y') = sigma x x'
        rw [htop x x₀, htop y x₀]
        have hcomm : ((τ ^ d) ^ k) * τ = τ * ((τ ^ d) ^ k) := by
          have h1 : (τ ^ d) ^ k = τ ^ ((d : ℤ) * k) := by rw [← zpow_natCast, ← zpow_mul]
          rw [h1]
          calc
            τ ^ ((d : ℤ) * k) * τ = τ ^ ((d : ℤ) * k) * τ ^ (1 : ℤ) := by rw [zpow_one]
            _ = τ ^ ((d : ℤ) * k + 1) := (zpow_add τ _ _).symm
            _ = τ ^ (1 + (d : ℤ) * k) := by rw [add_comm]
            _ = τ ^ (1 : ℤ) * τ ^ ((d : ℤ) * k) := zpow_add τ _ _
            _ = τ * τ ^ ((d : ℤ) * k) := by rw [zpow_one]
        have h1 : ((τ ^ d) ^ k) (τ y') = τ (((τ ^ d) ^ k) y') := Equiv.congr_fun hcomm y'
        rw [h1]
        have hgy' : ((τ ^ d) ^ k) y' = x' := by rwa [hk]
        exact congrArg τ hgy'
      · rcases Subgroup.mem_zpowers_iff.mp hg with ⟨k, hk⟩
        refine ⟨⟨(τ ^ d) ^ k, Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩⟩, ?_⟩
        change ((τ ^ d) ^ k) ((sigma y).symm y') = (sigma x).symm x'
        rw [htop x x₀, htop y x₀]
        have hcomm : ((τ ^ d) ^ k) * τ⁻¹ = τ⁻¹ * ((τ ^ d) ^ k) := by
          have h1 : (τ ^ d) ^ k = τ ^ ((d : ℤ) * k) := by rw [← zpow_natCast, ← zpow_mul]
          rw [h1]
          calc
            τ ^ ((d : ℤ) * k) * τ⁻¹ = τ ^ ((d : ℤ) * k) * τ ^ (-1 : ℤ) := by rw [zpow_neg_one]
            _ = τ ^ ((d : ℤ) * k + (-1)) := (zpow_add τ _ _).symm
            _ = τ ^ ((-1) + (d : ℤ) * k) := by rw [add_comm]
            _ = τ ^ (-1 : ℤ) * τ ^ ((d : ℤ) * k) := zpow_add τ _ _
            _ = τ⁻¹ * τ ^ ((d : ℤ) * k) := by rw [zpow_neg_one]
        have h1 : ((τ ^ d) ^ k) (τ.symm y') = τ.symm (((τ ^ d) ^ k) y') :=
          Equiv.congr_fun hcomm y'
        rw [h1]
        have hgy' : ((τ ^ d) ^ k) y' = x' := by rwa [hk]
        exact congrArg τ.symm hgy'
    have hK_card : Nat.card K = Nat.card X / d := by
      rw [Nat.card_zpowers, orderOf_pow, hord_eq, Nat.gcd_eq_right hdvd]
    have hK_gt1 : 1 < Nat.card K := by
      rw [hK_card]
      have hmul : d * (Nat.card X / d) = Nat.card X := Nat.mul_div_cancel' hdvd
      have hd_pos : 0 < d := by omega
      have hq_ne1 : Nat.card X / d ≠ 1 := by
        intro hq1
        rw [hq1, mul_one] at hmul
        omega
      have hq_pos : 0 < Nat.card X / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hd_pos
      omega
    have hK_lt : Nat.card K < Nat.card X := by
      rw [hK_card]
      exact Nat.div_lt_self (by omega) hd1
    rcases hsimp.eq_bot_or_eq_top_of_isCongruence c with hcb | hct
    · have hne1 : τ ^ d ≠ 1 := by
        intro h1
        have hord1 : orderOf (τ ^ d) = 1 := orderOf_eq_one_iff.mpr h1
        have hcardK1 : Nat.card K = 1 := by
          change Nat.card (Subgroup.zpowers (τ ^ d)) = 1
          rw [Nat.card_zpowers, hord1]
        omega
      have hex : ∃ x : X, (τ ^ d) x ≠ x := by
        by_contra hall
        push Not at hall
        exact hne1 (Equiv.ext hall)
      rcases hex with ⟨x, hx⟩
      have hrel : c ((τ ^ d) x) x := ⟨⟨τ ^ d, Subgroup.mem_zpowers (τ ^ d)⟩, rfl⟩
      rw [hcb] at hrel
      exact hx hrel
    · have horb : MulAction.orbit K x₀ = Set.univ := by
        ext y
        simp only [Set.mem_univ, iff_true, MulAction.mem_orbit_iff]
        have hrel : c y x₀ := by rw [hct]; exact True.intro
        exact hrel
      have hcard_orb : Nat.card (MulAction.orbit K x₀) = Nat.card X := by
        rw [horb]
        exact Nat.card_congr (Equiv.Set.univ X)
      have hdvd_orb : Nat.card (MulAction.orbit K x₀) ∣ Nat.card K := by
        have hmul := natCard_orbit_mul_stabilizer (G := K) x₀
        exact ⟨_, hmul.symm⟩
      rw [hcard_orb] at hdvd_orb
      have hle : Nat.card X ≤ Nat.card K := Nat.le_of_dvd (by omega) hdvd_orb
      omega

/-- Every finite indecomposable non-degenerate cycle set of prime cardinality is retractable
(key step of Etingof–Schedler–Soloviev 1999, Theorem 2.13). -/
theorem isRetractable_of_isIndecomposable_of_prime {X : Type*} [CycleSet X] [Finite X]
    [IsNondegenerate X] (hind : IsIndecomposable X) (hp : (Nat.card X).Prime) :
    IsRetractable X := by
  by_contra hnot
  rw [isRetractable_iff, not_not] at hnot
  set p := Nat.card X
  let B := PermGroupBrace X
  have : Finite B := PermGroupBrace.instFinite
  have hsoc : LeftBrace.socle B = ⊥ :=
    PermGroupBrace.socle_eq_bot_of_isIrretractable hnot
  let XB : Set B := Set.range (PermGroupBrace.ofSigmaInv (X := X))
  have : LeftBrace.IsLambdaInvariant XB := instIsLambdaInvariantRangeOfSigmaInv
  have hXB : LeftBrace.IsTransitiveCycleBase XB :=
    isTransitiveCycleBase_range_ofSigmaInv hind
  have hequiv : CycleSetEquiv X XB := equivRangeOfSigmaInv hnot
  have hXB_card : Nat.card XB = p := (Nat.card_congr hequiv.toEquiv).symm
  -- Step 1: `p ∣ Nat.card B` and `¬ p * p ∣ Nat.card B`
  have hp_dvd_B : p ∣ Nat.card B := by
    rcases (isIndecomposable_iff.mp hind).1 with ⟨x₀⟩
    have horb : MulAction.orbit (permGroup X) x₀ = Set.univ := by
      ext y
      simp only [Set.mem_univ, iff_true, MulAction.mem_orbit_iff]
      exact (isIndecomposable_iff.mp hind).2.exists_smul_eq x₀ y
    have hmul := natCard_orbit_mul_stabilizer (G := permGroup X) x₀
    have hcard_orb : Nat.card (MulAction.orbit (permGroup X) x₀) = p := by
      rw [horb]
      exact Nat.card_congr (Equiv.Set.univ X)
    have hcard_B : Nat.card B = Nat.card (permGroup X) :=
      Nat.card_congr PermGroupBrace.mulEquiv.toEquiv
    rw [hcard_orb] at hmul
    rw [hcard_B]
    exact ⟨_, hmul.symm⟩
  have hB_dvd_fac : Nat.card B ∣ p.factorial := by
    have hcard_B : Nat.card B = Nat.card (permGroup X) :=
      Nat.card_congr PermGroupBrace.mulEquiv.toEquiv
    have hdvd : Nat.card (permGroup X) ∣ Nat.card (Equiv.Perm X) :=
      Subgroup.card_subgroup_dvd_card (permGroup X)
    have hperm_card : Nat.card (Equiv.Perm X) = p.factorial := by
      let : Fintype X := Fintype.ofFinite X
      classical
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card]
    rw [hcard_B, ← hperm_card]
    exact hdvd
  have hnot_pp_dvd : ¬ p * p ∣ Nat.card B := by
    intro hpp
    have h1 : p * p ∣ p.factorial := hpp.trans hB_dvd_fac
    have hfac : p.factorial = p * (p - 1).factorial := by
      cases hp_eq : p with
      | zero => exact (hp.ne_zero hp_eq).elim
      | succ k => simp [Nat.factorial_succ]
    rw [hfac] at h1
    have h2 : p ∣ (p - 1).factorial := (Nat.mul_dvd_mul_iff_left hp.pos).mp h1
    have hprime_fac : ∀ n : ℕ, p ∣ n.factorial → p ≤ n := by
      intro n
      induction n with
      | zero =>
        intro h0
        exact (hp.not_dvd_one h0).elim
      | succ k ih =>
        intro hsk
        rw [Nat.factorial_succ] at hsk
        rcases hp.dvd_mul.mp hsk with h1' | h2'
        · exact Nat.le_of_dvd (Nat.succ_pos k) h1'
        · exact (ih h2').trans (Nat.le_succ k)
    have hle : p ≤ p - 1 := hprime_fac (p - 1) h2
    have hpos : 0 < p := hp.pos
    omega
  set m := Nat.card B / p
  have hB_eq : Nat.card B = p * m := (Nat.mul_div_cancel' hp_dvd_B).symm
  have hcop : Nat.Coprime p m := by
    rw [hp.coprime_iff_not_dvd]
    intro hpm
    apply hnot_pp_dvd
    rw [hB_eq]
    exact Nat.mul_dvd_mul_left p hpm
  -- Step 2: Torsion left ideals `Bp` and `Bm` decompose `(B, +) = Bp ⊕ Bm`
  let Bp : Subgroup B := LeftBrace.torsionLeftIdeal B (p : ℤ)
  let Bm : Subgroup B := LeftBrace.torsionLeftIdeal B (m : ℤ)
  have : LeftBrace.IsLeftIdeal Bp := LeftBrace.instIsLeftIdealTorsion (p : ℤ)
  have : LeftBrace.IsLeftIdeal Bm := LeftBrace.instIsLeftIdealTorsion (m : ℤ)
  have hcard_smul : ∀ a : B, (Nat.card B : ℤ) • a = 0 := by
    intro a
    rw [natCast_zsmul]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard a)
  have hbez : (1 : ℤ) = (p : ℤ) * Nat.gcdA p m + (m : ℤ) * Nat.gcdB p m := by
    have h := Nat.gcd_eq_gcd_ab p m
    rw [hcop.gcd_eq_one] at h
    exact_mod_cast h
  set u : ℤ := Nat.gcdA p m
  set v : ℤ := Nat.gcdB p m
  have hdecomp : ∀ a : B, (v * (m : ℤ)) • a ∈ Bp ∧ (u * (p : ℤ)) • a ∈ Bm ∧
      (v * (m : ℤ)) • a + (u * (p : ℤ)) • a = a := by
    intro a
    refine ⟨?_, ?_, ?_⟩
    · rw [LeftBrace.mem_torsionLeftIdeal_iff, ← mul_zsmul]
      have hmul : (p : ℤ) * (v * (m : ℤ)) = v * (Nat.card B : ℤ) := by
        rw [hB_eq]; push_cast; ring
      rw [hmul, mul_zsmul, hcard_smul, smul_zero]
    · rw [LeftBrace.mem_torsionLeftIdeal_iff, ← mul_zsmul]
      have hmul : (m : ℤ) * (u * (p : ℤ)) = u * (Nat.card B : ℤ) := by
        rw [hB_eq]; push_cast; ring
      rw [hmul, mul_zsmul, hcard_smul, smul_zero]
    · rw [← add_zsmul]
      have hsum : v * (m : ℤ) + u * (p : ℤ) = 1 := by linarith
      rw [hsum, one_zsmul]
  have hinter : ∀ a : B, a ∈ Bp → a ∈ Bm → a = 0 := by
    intro a hap ham
    rw [LeftBrace.mem_torsionLeftIdeal_iff] at hap ham
    have h1 : a = (u * (p : ℤ) + v * (m : ℤ)) • a := by
      have : u * (p : ℤ) + v * (m : ℤ) = 1 := by linarith
      rw [this, one_zsmul]
    rw [h1, add_zsmul, mul_zsmul, mul_zsmul, hap, ham, smul_zero, smul_zero, add_zero]
  have hequiv_prod : B ≃ Bp × Bm :=
    { toFun := fun a ↦ (⟨(v * (m : ℤ)) • a, (hdecomp a).1⟩, ⟨(u * (p : ℤ)) • a, (hdecomp a).2.1⟩)
      invFun := fun q ↦ q.1.val + q.2.val
      left_inv := fun a ↦ (hdecomp a).2.2
      right_inv := fun ⟨⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩⟩ ↦ by
        apply Prod.ext <;> apply Subtype.ext
        · have h1 := (hdecomp (a₁ + a₂)).1
          have h2 := (hdecomp (a₁ + a₂)).2.1
          have h3 := (hdecomp (a₁ + a₂)).2.2
          have hdiff_p : (v * (m : ℤ)) • (a₁ + a₂) - a₁ ∈ Bp :=
            LeftBrace.IsLeftIdeal.sub_mem h1 ha₁
          have hdiff_m : (v * (m : ℤ)) • (a₁ + a₂) - a₁ ∈ Bm := by
            have heq : (v * (m : ℤ)) • (a₁ + a₂) - a₁ = a₂ - (u * (p : ℤ)) • (a₁ + a₂) := by
              have h4 : (v * (m : ℤ)) • (a₁ + a₂) + (u * (p : ℤ)) • (a₁ + a₂) = a₁ + a₂ := h3
              have h5 := congrArg (fun z ↦ z - a₁ - (u * (p : ℤ)) • (a₁ + a₂)) h4
              calc
                (v * (m : ℤ)) • (a₁ + a₂) - a₁
                    = (v * (m : ℤ)) • (a₁ + a₂) + (u * (p : ℤ)) • (a₁ + a₂) - a₁ -
                        (u * (p : ℤ)) • (a₁ + a₂) := by abel
                _ = a₁ + a₂ - a₁ - (u * (p : ℤ)) • (a₁ + a₂) := h5
                _ = a₂ - (u * (p : ℤ)) • (a₁ + a₂) := by abel
            rw [heq]
            exact LeftBrace.IsLeftIdeal.sub_mem ha₂ h2
          exact sub_eq_zero.mp (hinter _ hdiff_p hdiff_m)
        · have h1 := (hdecomp (a₁ + a₂)).1
          have h2 := (hdecomp (a₁ + a₂)).2.1
          have h3 := (hdecomp (a₁ + a₂)).2.2
          have hdiff_m : (u * (p : ℤ)) • (a₁ + a₂) - a₂ ∈ Bm :=
            LeftBrace.IsLeftIdeal.sub_mem h2 ha₂
          have hdiff_p : (u * (p : ℤ)) • (a₁ + a₂) - a₂ ∈ Bp := by
            have heq : (u * (p : ℤ)) • (a₁ + a₂) - a₂ = a₁ - (v * (m : ℤ)) • (a₁ + a₂) := by
              have h4 : (v * (m : ℤ)) • (a₁ + a₂) + (u * (p : ℤ)) • (a₁ + a₂) = a₁ + a₂ := h3
              have h5 := congrArg (fun z ↦ z - a₂ - (v * (m : ℤ)) • (a₁ + a₂)) h4
              calc
                (u * (p : ℤ)) • (a₁ + a₂) - a₂
                    = (v * (m : ℤ)) • (a₁ + a₂) + (u * (p : ℤ)) • (a₁ + a₂) - a₂ -
                        (v * (m : ℤ)) • (a₁ + a₂) := by abel
                _ = a₁ + a₂ - a₂ - (v * (m : ℤ)) • (a₁ + a₂) := h5
                _ = a₁ - (v * (m : ℤ)) • (a₁ + a₂) := by abel
            rw [heq]
            exact LeftBrace.IsLeftIdeal.sub_mem ha₁ h1
          exact sub_eq_zero.mp (hinter _ hdiff_p hdiff_m) }
  have hprod_card : Nat.card Bp * Nat.card Bm = p * m := by
    rw [← Nat.card_prod, ← Nat.card_congr hequiv_prod, hB_eq]
  have hBm_cop : Nat.Coprime p (Nat.card Bm) := by
    rw [hp.coprime_iff_not_dvd]
    intro hdvd
    have : Fact p.Prime := ⟨hp⟩
    let BmAdd := LeftBrace.IsLeftIdeal.toAddSubgroup Bm
    let : Fintype BmAdd := Fintype.ofFinite BmAdd
    have hcard_eq : Fintype.card BmAdd = Nat.card Bm := by
      rw [← Nat.card_eq_fintype_card]; rfl
    rw [← hcard_eq] at hdvd
    rcases exists_prime_addOrderOf_dvd_card p hdvd with ⟨⟨a, ha⟩, hord⟩
    have hm0 : m • a = 0 := by
      have ha' : a ∈ Bm := ha
      rw [LeftBrace.mem_torsionLeftIdeal_natCast_iff] at ha'
      exact ha'
    have hord_a : addOrderOf a = p := by
      have h1 : addOrderOf a = addOrderOf (⟨a, ha⟩ : BmAdd) :=
        AddSubgroup.addOrderOf_coe (⟨a, ha⟩ : BmAdd)
      rw [h1, hord]
    have hp_dvd_m : p ∣ m := by
      rw [← hord_a]
      exact addOrderOf_dvd_of_nsmul_eq_zero hm0
    exact (hp.coprime_iff_not_dvd.mp hcop) hp_dvd_m
  have hBp_dvd_p : Nat.card Bp ∣ p := by
    have hdvd : Nat.card Bp ∣ p * m := ⟨Nat.card Bm, hprod_card.symm⟩
    have hcop_Bp_m : Nat.Coprime (Nat.card Bp) m := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      rcases Nat.exists_prime_and_dvd hne with ⟨q, hq, hqdvd⟩
      have hqBp : q ∣ Nat.card Bp := hqdvd.trans (Nat.gcd_dvd_left _ _)
      have hqm : q ∣ m := hqdvd.trans (Nat.gcd_dvd_right _ _)
      have : Fact q.Prime := ⟨hq⟩
      let BpAdd := LeftBrace.IsLeftIdeal.toAddSubgroup Bp
      let : Fintype BpAdd := Fintype.ofFinite BpAdd
      have hcard_eq : Fintype.card BpAdd = Nat.card Bp := by
        rw [← Nat.card_eq_fintype_card]; rfl
      rw [← hcard_eq] at hqBp
      rcases exists_prime_addOrderOf_dvd_card q hqBp with ⟨⟨a, ha⟩, hord⟩
      have hp0 : p • a = 0 := by
        have ha' : a ∈ Bp := ha
        rw [LeftBrace.mem_torsionLeftIdeal_natCast_iff] at ha'
        exact ha'
      have hord_a : addOrderOf a = q := by
        have h1 : addOrderOf a = addOrderOf (⟨a, ha⟩ : BpAdd) :=
          AddSubgroup.addOrderOf_coe (⟨a, ha⟩ : BpAdd)
        rw [h1, hord]
      have hq_dvd_p : q ∣ p := by
        rw [← hord_a]
        exact addOrderOf_dvd_of_nsmul_eq_zero hp0
      have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hq_dvd_p
      subst hqp
      exact (hp.coprime_iff_not_dvd.mp hcop) hqm
    exact hcop_Bp_m.dvd_of_dvd_mul_right hdvd
  have hBp_card : Nat.card Bp = p := by
    have hp_dvd_Bp : p ∣ Nat.card Bp :=
      hBm_cop.dvd_of_dvd_mul_right ⟨m, hprod_card⟩
    exact Nat.dvd_antisymm hBp_dvd_p hp_dvd_Bp
  have hBm_card : Nat.card Bm = m := by
    rw [hBp_card] at hprod_card
    exact Nat.eq_of_mul_eq_mul_left hp.pos hprod_card
  -- Step 3: `Bp` acts trivially on `Bp` via `lambda`
  have hBp_triv : ∀ a ∈ Bp, ∀ w ∈ Bp, LeftBrace.lambda a w = w := by
    let BpAdd := LeftBrace.IsLeftIdeal.toAddSubgroup Bp
    have hBpAdd_card : Nat.card BpAdd = p := hBp_card
    have hnt_Bp : Nontrivial BpAdd :=
      Finite.one_lt_card_iff_nontrivial.mp (by rw [hBpAdd_card]; exact hp.one_lt)
    rcases exists_ne (0 : BpAdd) with ⟨w₀, hw₀⟩
    have hw₀_gen : AddSubgroup.zmultiples w₀ = ⊤ := by
      have hdvd : Nat.card (AddSubgroup.zmultiples w₀) ∣ p := by
        rw [← hBpAdd_card]
        exact natCard_addSubgroup_dvd_card _
      rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hfull
      · exfalso
        have : Subsingleton (AddSubgroup.zmultiples w₀) := (Nat.card_eq_one_iff_unique.mp h1).1
        have heq : (⟨w₀, AddSubgroup.mem_zmultiples w₀⟩ : AddSubgroup.zmultiples w₀) =
            ⟨0, (AddSubgroup.zmultiples w₀).zero_mem⟩ := Subsingleton.elim _ _
        exact hw₀ (congrArg Subtype.val heq)
      · have : Fintype BpAdd := Fintype.ofFinite BpAdd
        have : Fintype (AddSubgroup.zmultiples w₀) := Fintype.ofFinite _
        have hce : Fintype.card (AddSubgroup.zmultiples w₀) = Fintype.card BpAdd := by
          rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hfull, hBpAdd_card]
        rw [eq_top_iff]
        intro z _
        classical
        have hfin : (AddSubgroup.zmultiples w₀ : Set BpAdd).toFinset = Finset.univ :=
          Finset.eq_univ_of_card _ (by simpa [Set.toFinset_card] using hce)
        simpa using Finset.ext_iff.mp hfin z
    let θ : Bp →* Multiplicative (AddAut BpAdd) :=
      { toFun := fun a ↦ Multiplicative.ofAdd
          { toFun := fun w ↦
              ⟨LeftBrace.lambda a.val w.val, LeftBrace.IsLeftIdeal.lambda_mem a.val w.property⟩
            invFun := fun w ↦
              ⟨LeftBrace.lambda a.val⁻¹ w.val,
                LeftBrace.IsLeftIdeal.lambda_mem a.val⁻¹ w.property⟩
            left_inv := fun w ↦ Subtype.ext (LeftBrace.lambda_inv_self_apply a.val w.val)
            right_inv := fun w ↦ Subtype.ext (LeftBrace.apply_lambda_inv_self a.val w.val)
            map_add' := fun w₁ w₂ ↦
              Subtype.ext (map_add (LeftBrace.lambda a.val).toAdd w₁.val w₂.val) }
        map_one' := by
          apply Multiplicative.toAdd.injective
          ext w : 1
          exact Subtype.ext (LeftBrace.lambda_one_apply w.val)
        map_mul' := fun a b ↦ by
          apply Multiplicative.toAdd.injective
          ext w : 1
          exact Subtype.ext (LeftBrace.lambda_mul_apply a.val b.val w.val) }
    have hθ_inj : Function.Injective (fun φ : θ.range ↦ (φ.val.toAdd w₀ : BpAdd)) := by
      intro φ₁ φ₂ hφ
      have hφ' : φ₁.val.toAdd w₀ = φ₂.val.toAdd w₀ := hφ
      apply Subtype.ext
      apply Multiplicative.toAdd.injective
      ext z : 1
      have hz : z ∈ AddSubgroup.zmultiples w₀ := by rw [hw₀_gen]; exact True.intro
      rcases AddSubgroup.mem_zmultiples_iff.mp hz with ⟨k, rfl⟩
      rw [map_zsmul, map_zsmul, hφ']
    have hcard_range_lt : Nat.card θ.range < p := by
      let : Fintype BpAdd := Fintype.ofFinite BpAdd
      let : Fintype θ.range := Fintype.ofFinite θ.range
      classical
      have hne0 : ∀ φ : θ.range, φ.val.toAdd w₀ ≠ 0 := fun φ h0 ↦
        hw₀ (φ.val.toAdd.injective (h0.trans (map_zero φ.val.toAdd).symm))
      let eval : θ.range → {z : BpAdd // z ≠ 0} := fun φ ↦ ⟨φ.val.toAdd w₀, hne0 φ⟩
      have heval_inj : Function.Injective eval := fun φ₁ φ₂ h ↦ hθ_inj (congrArg Subtype.val h)
      have hle : Fintype.card θ.range ≤ Fintype.card {z : BpAdd // z ≠ 0} :=
        Fintype.card_le_of_injective eval heval_inj
      have hcard_ne0 : Fintype.card {z : BpAdd // z ≠ 0} = p - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, ← Nat.card_eq_fintype_card,
          hBpAdd_card]
      rw [Nat.card_eq_fintype_card]
      have hpos : 0 < p := hp.pos
      omega
    have hcard_range_dvd : Nat.card θ.range ∣ p := by
      rw [← hBp_card]
      have hmul := Subgroup.card_mul_index θ.ker
      have heq : Nat.card θ.range = θ.ker.index := by
        have h1 := Nat.card_congr (QuotientGroup.quotientKerEquivRange θ).toEquiv
        rw [Subgroup.index]
        exact h1.symm
      rw [← heq] at hmul
      exact ⟨Nat.card θ.ker, by rw [mul_comm]; exact hmul.symm⟩
    have hrange_one : Nat.card θ.range = 1 := by
      rcases hp.eq_one_or_self_of_dvd _ hcard_range_dvd with h1 | hp'
      · exact h1
      · omega
    have : Subsingleton θ.range := (Nat.card_eq_one_iff_unique.mp hrange_one).1
    intro a ha w hw
    have hθa : (⟨θ ⟨a, ha⟩, ⟨⟨a, ha⟩, rfl⟩⟩ : θ.range) = ⟨1, θ.range.one_mem⟩ :=
      Subsingleton.elim _ _
    have h1 := congrArg (fun φ : θ.range ↦ (φ.val.toAdd ⟨w, hw⟩).val) hθa
    exact h1
  -- Step 4: `Bp` acts transitively on `XB` via `lambda`
  have hXB_cb : LeftBrace.IsCycleBase XB := (LeftBrace.isTransitiveCycleBase_iff.mp hXB).1
  have hXB_ne : XB.Nonempty := (LeftBrace.isTransitiveCycleBase_iff.mp hXB).2.1
  have hXB_tr : ∀ x ∈ XB, ∀ y ∈ XB, ∃ a : B, LeftBrace.lambda a x = y :=
    (LeftBrace.isTransitiveCycleBase_iff.mp hXB).2.2
  have hXB_gen : AddSubgroup.closure XB = ⊤ := (LeftBrace.isCycleBase_iff.mp hXB_cb).2
  have hBp_trans : LeftBrace.IdealActsTransitively Bp XB := by
    have hnt_Bp : Nontrivial Bp :=
      Finite.one_lt_card_iff_nontrivial.mp (by rw [hBp_card]; exact hp.one_lt)
    rcases exists_ne (1 : Bp) with ⟨⟨a₀, ha₀⟩, ha₀_ne⟩
    have ha₀_not_soc : a₀ ∉ LeftBrace.socle B := by
      intro hmem
      rw [hsoc, Subgroup.mem_bot] at hmem
      exact ha₀_ne (Subtype.ext hmem)
    have hex_move : ∃ x₀ : XB, LeftBrace.lambda a₀ x₀.val ≠ x₀.val := by
      by_contra hall
      push Not at hall
      apply ha₀_not_soc
      rw [LeftBrace.mem_socle_iff_lambda_apply]
      intro b
      have hb : b ∈ AddSubgroup.closure XB := by rw [hXB_gen]; exact True.intro
      refine AddSubgroup.closure_induction (p := fun c _ ↦ LeftBrace.lambda a₀ c = c) ?_ ?_ ?_ ?_ hb
      · intro x hx; exact hall ⟨x, hx⟩
      · exact map_zero (LeftBrace.lambda a₀).toAdd
      · intro c d _ _ ihc ihd; rw [map_add, ihc, ihd]
      · intro c _ ihc; rw [map_neg, ihc]
    rcases hex_move with ⟨x₀, hx₀_move⟩
    let : MulAction Bp XB :=
      { smul := fun g x ↦ LeftBrace.lambdaRestrictPerm XB g.val x
        one_smul := fun x ↦ Subtype.ext (by
          change (LeftBrace.lambdaRestrictPerm XB (1 : B) x).val = x.val
          rw [LeftBrace.lambdaRestrictPerm_apply, LeftBrace.lambda_one_apply])
        mul_smul := fun g h x ↦ Subtype.ext (by
          change (LeftBrace.lambdaRestrictPerm XB (g.val * h.val) x).val =
            (LeftBrace.lambdaRestrictPerm XB g.val (LeftBrace.lambdaRestrictPerm XB h.val x)).val
          rw [LeftBrace.lambdaRestrictPerm_apply, LeftBrace.lambdaRestrictPerm_apply,
            LeftBrace.lambdaRestrictPerm_apply, LeftBrace.lambda_mul_apply]) }
    have horb_dvd : Nat.card (MulAction.orbit Bp x₀) ∣ p := by
      rw [← hBp_card]
      have hmul := natCard_orbit_mul_stabilizer (G := Bp) x₀
      exact ⟨_, hmul.symm⟩
    have horb_gt1 : 1 < Nat.card (MulAction.orbit Bp x₀) := by
      refine Finite.one_lt_card_iff_nontrivial.mpr ?_
      refine ⟨⟨x₀, MulAction.mem_orbit_self x₀⟩,
        ⟨(⟨a₀, ha₀⟩ : Bp) • x₀, MulAction.mem_orbit x₀ (⟨a₀, ha₀⟩ : Bp)⟩, ?_⟩
      intro heq
      have hval := congrArg (fun z : MulAction.orbit Bp x₀ ↦ z.val.val) heq
      change x₀.val = (LeftBrace.lambdaRestrictPerm XB a₀ x₀).val at hval
      rw [LeftBrace.lambdaRestrictPerm_apply] at hval
      exact hx₀_move hval.symm
    have horb_eq_p : Nat.card (MulAction.orbit Bp x₀) = p := by
      rcases hp.eq_one_or_self_of_dvd _ horb_dvd with h1 | hp'
      · omega
      · exact hp'
    have horb_univ : MulAction.orbit Bp x₀ = Set.univ := by
      have : Fintype XB := Fintype.ofFinite XB
      have : Fintype (MulAction.orbit Bp x₀) := Fintype.ofFinite _
      classical
      have hcard_eq : (MulAction.orbit Bp x₀).toFinset.card = Fintype.card XB := by
        rw [Set.toFinset_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
          horb_eq_p, hXB_card]
      have hfin := Finset.eq_univ_of_card _ hcard_eq
      ext y
      simpa using Finset.ext_iff.mp hfin y
    rw [LeftBrace.idealActsTransitively_iff]
    intro x hx y hy
    have hmem_x : (⟨x, hx⟩ : XB) ∈ MulAction.orbit Bp x₀ := by rw [horb_univ]; exact True.intro
    have hmem_y : (⟨y, hy⟩ : XB) ∈ MulAction.orbit Bp x₀ := by rw [horb_univ]; exact True.intro
    rcases MulAction.mem_orbit_iff.mp hmem_x with ⟨g₁, hg₁⟩
    rcases MulAction.mem_orbit_iff.mp hmem_y with ⟨g₂, hg₂⟩
    refine ⟨g₂.val * g₁.val⁻¹, Bp.mul_mem g₂.property (Bp.inv_mem g₁.property), ?_⟩
    have hstep := congrArg Subtype.val
      (show (g₂ * g₁⁻¹) • (⟨x, hx⟩ : XB) = ⟨y, hy⟩ by
        rw [mul_smul, ← hg₁, inv_smul_smul, hg₂])
    change (LeftBrace.lambdaRestrictPerm XB (g₂.val * g₁.val⁻¹) ⟨x, hx⟩).val = y at hstep
    rwa [LeftBrace.lambdaRestrictPerm_apply] at hstep
  -- Step 5: `lambda b w = w` for all `b : B` and `w ∈ Bp`
  rcases hXB_ne with ⟨x₀, hx₀⟩
  set x₀p : B := (v * (m : ℤ)) • x₀
  have hx₀p_mem : x₀p ∈ Bp := (hdecomp x₀).1
  have hy_p_eq : ∀ y ∈ XB, (v * (m : ℤ)) • y = x₀p := by
    intro y hy
    rcases (LeftBrace.idealActsTransitively_iff.mp hBp_trans) x₀ hx₀ y hy with ⟨a, ha, rfl⟩
    rw [← map_zsmul]
    exact hBp_triv a ha x₀p hx₀p_mem
  have hx₀p_ne : x₀p ≠ 0 := by
    intro h0
    have hsub : XB ⊆ (Bm : Set B) := by
      intro y hy
      have hyp : (v * (m : ℤ)) • y = 0 := (hy_p_eq y hy).trans h0
      have hsum := (hdecomp y).2.2
      rw [hyp, zero_add] at hsum
      rw [← hsum]
      exact (hdecomp y).2.1
    have htop_le : (⊤ : AddSubgroup B) ≤ LeftBrace.IsLeftIdeal.toAddSubgroup Bm := by
      rw [← hXB_gen, AddSubgroup.closure_le]
      exact hsub
    have hle_card : Nat.card B ≤ Nat.card Bm := by
      have : Fintype B := Fintype.ofFinite B
      have : Fintype Bm := Fintype.ofFinite Bm
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_le_of_injective (fun b : B ↦ (⟨b, htop_le True.intro⟩ : Bm))
        (fun _ _ h ↦ congrArg Subtype.val h)
    rw [hB_eq, hBm_card] at hle_card
    have hm_pos : 0 < m := by
      have hB_pos : 0 < Nat.card B := Nat.card_pos
      rw [hB_eq] at hB_pos
      exact Nat.pos_of_mul_pos_left hB_pos
    have hp_gt1 : 1 < p := hp.one_lt
    nlinarith
  have hlam_Bp : ∀ b : B, ∀ w ∈ Bp, LeftBrace.lambda b w = w := by
    have hfix_x₀p : ∀ b : B, LeftBrace.lambda b x₀p = x₀p := by
      intro b
      rw [map_zsmul]
      exact hy_p_eq (LeftBrace.lambda b x₀)
        ((LeftBrace.isCycleBase_iff.mp hXB_cb).1.lambda_mem b hx₀)
    let BpAdd := LeftBrace.IsLeftIdeal.toAddSubgroup Bp
    have hw_gen : AddSubgroup.zmultiples (⟨x₀p, hx₀p_mem⟩ : BpAdd) = ⊤ := by
      have hdvd : Nat.card (AddSubgroup.zmultiples (⟨x₀p, hx₀p_mem⟩ : BpAdd)) ∣ p := by
        have : Nat.card BpAdd = p := hBp_card
        rw [← this]
        exact natCard_addSubgroup_dvd_card _
      rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hfull
      · exfalso
        have : Subsingleton (AddSubgroup.zmultiples (⟨x₀p, hx₀p_mem⟩ : BpAdd)) :=
          (Nat.card_eq_one_iff_unique.mp h1).1
        have heq : (⟨⟨x₀p, hx₀p_mem⟩, AddSubgroup.mem_zmultiples _⟩ :
              AddSubgroup.zmultiples (⟨x₀p, hx₀p_mem⟩ : BpAdd)) =
            ⟨0, (AddSubgroup.zmultiples _).zero_mem⟩ := Subsingleton.elim _ _
        exact hx₀p_ne (congrArg (fun z ↦ z.val.val) heq)
      · have : Fintype BpAdd := Fintype.ofFinite BpAdd
        have : Fintype (AddSubgroup.zmultiples (⟨x₀p, hx₀p_mem⟩ : BpAdd)) := Fintype.ofFinite _
        have hce : Fintype.card (AddSubgroup.zmultiples (⟨x₀p, hx₀p_mem⟩ : BpAdd)) =
            Fintype.card BpAdd := by
          rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hfull]
          exact hBp_card.symm
        rw [eq_top_iff]
        intro z _
        classical
        have hfin : (AddSubgroup.zmultiples (⟨x₀p, hx₀p_mem⟩ : BpAdd) : Set BpAdd).toFinset =
            Finset.univ :=
          Finset.eq_univ_of_card _ (by simpa [Set.toFinset_card] using hce)
        simpa using Finset.ext_iff.mp hfin z
    intro b w hw
    have hw_mem : (⟨w, hw⟩ : BpAdd) ∈ AddSubgroup.zmultiples (⟨x₀p, hx₀p_mem⟩ : BpAdd) := by
      rw [hw_gen]; exact True.intro
    rcases AddSubgroup.mem_zmultiples_iff.mp hw_mem with ⟨k, hk⟩
    have hwk : w = k • x₀p := (congrArg Subtype.val hk).symm
    rw [hwk, map_zsmul, hfix_x₀p b]
  -- Step 6: `Bm` is a two-sided ideal of `B`
  have hmul_Bp : ∀ b : B, ∀ w ∈ Bp, b * w = b + w := by
    intro b w hw
    rw [LeftBrace.mul_eq_add_lambda, hlam_Bp b w hw]
  have hBm_normal : Bm.Normal := by
    refine ⟨fun z hz b ↦ ?_⟩
    set bp := (v * (m : ℤ)) • b
    set bm := (u * (p : ℤ)) • b
    have hbp : bp ∈ Bp := (hdecomp b).1
    have hbm : bm ∈ Bm := (hdecomp b).2.1
    have hb_eq : b = bm * bp := by
      rw [hmul_Bp bm bp hbp, add_comm]
      exact (hdecomp b).2.2.symm
    have hbp_conj : bp * z * bp⁻¹ ∈ Bm := by
      have hcomm : bp * z = LeftBrace.lambda bp z * bp := by
        rw [LeftBrace.mul_eq_add_lambda, hmul_Bp _ bp hbp, add_comm]
      rw [hcomm, mul_inv_cancel_right]
      exact LeftBrace.IsLeftIdeal.lambda_mem bp hz
    rw [hb_eq, mul_inv_rev]
    have hrew : bm * bp * z * (bp⁻¹ * bm⁻¹) = bm * (bp * z * bp⁻¹) * bm⁻¹ := by group
    rw [hrew]
    exact Bm.mul_mem (Bm.mul_mem hbm hbp_conj) (Bm.inv_mem hbm)
  have : LeftBrace.IsIdeal Bm := LeftBrace.IsIdeal.of_normal Bm
  -- Step 7: All `Bm`-orbits on `XB` have size dividing both `m` and `p`, hence size `1`
  have hBm_le_soc : Bm ≤ LeftBrace.socle B := by
    refine LeftBrace.le_socle_of_idealOrbitSetoid_eq_bot hXB_cb ?_
    ext x y
    rw [Setoid.bot_def, LeftBrace.idealOrbitSetoid_rel]
    constructor
    · rintro ⟨z, hz, hzx⟩
      let : MulAction Bm XB :=
        { smul := fun g w ↦ LeftBrace.lambdaRestrictPerm XB g.val w
          one_smul := fun w ↦ Subtype.ext (by
            change (LeftBrace.lambdaRestrictPerm XB (1 : B) w).val = w.val
            rw [LeftBrace.lambdaRestrictPerm_apply, LeftBrace.lambda_one_apply])
          mul_smul := fun g h w ↦ Subtype.ext (by
            change (LeftBrace.lambdaRestrictPerm XB (g.val * h.val) w).val =
              (LeftBrace.lambdaRestrictPerm XB g.val
                (LeftBrace.lambdaRestrictPerm XB h.val w)).val
            rw [LeftBrace.lambdaRestrictPerm_apply, LeftBrace.lambdaRestrictPerm_apply,
              LeftBrace.lambdaRestrictPerm_apply, LeftBrace.lambda_mul_apply]) }
      -- All `Bm`-orbits on `XB` have equal cardinality because `B` acts transitively on `XB`
      -- and `Bm` is normal in `B`.
      have horb_eq : ∀ w : XB,
          Nat.card (MulAction.orbit Bm w) = Nat.card (MulAction.orbit Bm x) := by
        intro w
        rcases hXB_tr x.val x.property w.val w.property with ⟨b, hbx⟩
        let eOrb : MulAction.orbit Bm x ≃ MulAction.orbit Bm w :=
          { toFun := fun q ↦ ⟨LeftBrace.lambdaRestrictPerm XB b q.val, by
              rcases MulAction.mem_orbit_iff.mp q.property with ⟨⟨g, hg⟩, hgx⟩
              refine MulAction.mem_orbit_iff.mpr
                ⟨⟨b * g * b⁻¹, hBm_normal.conj_mem g hg b⟩, ?_⟩
              apply Subtype.ext
              have hgx' : LeftBrace.lambda g x.val = q.val.val := by
                have h1 := congrArg Subtype.val hgx
                change (LeftBrace.lambdaRestrictPerm XB g x).val = q.val.val at h1
                rwa [LeftBrace.lambdaRestrictPerm_apply] at h1
              change (LeftBrace.lambdaRestrictPerm XB (b * g * b⁻¹) w).val =
                (LeftBrace.lambdaRestrictPerm XB b q.val).val
              rw [LeftBrace.lambdaRestrictPerm_apply, LeftBrace.lambdaRestrictPerm_apply,
                ← hbx, LeftBrace.lambda_mul_apply, LeftBrace.lambda_mul_apply,
                LeftBrace.lambda_inv_self_apply]
              exact congrArg (LeftBrace.lambda b) hgx'⟩
            invFun := fun q ↦ ⟨LeftBrace.lambdaRestrictPerm XB b⁻¹ q.val, by
              rcases MulAction.mem_orbit_iff.mp q.property with ⟨⟨g, hg⟩, hgw⟩
              have hconj : b⁻¹ * g * b ∈ Bm := by
                have h1 := hBm_normal.conj_mem g hg b⁻¹
                simpa [inv_inv] using h1
              refine MulAction.mem_orbit_iff.mpr ⟨⟨b⁻¹ * g * b, hconj⟩, ?_⟩
              apply Subtype.ext
              have hgw' : LeftBrace.lambda g w.val = q.val.val := by
                have h1 := congrArg Subtype.val hgw
                change (LeftBrace.lambdaRestrictPerm XB g w).val = q.val.val at h1
                rwa [LeftBrace.lambdaRestrictPerm_apply] at h1
              change (LeftBrace.lambdaRestrictPerm XB (b⁻¹ * g * b) x).val =
                (LeftBrace.lambdaRestrictPerm XB b⁻¹ q.val).val
              rw [LeftBrace.lambdaRestrictPerm_apply, LeftBrace.lambdaRestrictPerm_apply,
                LeftBrace.lambda_mul_apply, LeftBrace.lambda_mul_apply, hbx]
              exact congrArg (LeftBrace.lambda b⁻¹) hgw'⟩
            left_inv := fun q ↦ Subtype.ext (Subtype.ext (by
              change (LeftBrace.lambdaRestrictPerm XB b⁻¹
                (LeftBrace.lambdaRestrictPerm XB b q.val)).val = q.val.val
              rw [LeftBrace.lambdaRestrictPerm_apply, LeftBrace.lambdaRestrictPerm_apply,
                LeftBrace.lambda_inv_self_apply]))
            right_inv := fun q ↦ Subtype.ext (Subtype.ext (by
              change (LeftBrace.lambdaRestrictPerm XB b
                (LeftBrace.lambdaRestrictPerm XB b⁻¹ q.val)).val = q.val.val
              rw [LeftBrace.lambdaRestrictPerm_apply, LeftBrace.lambdaRestrictPerm_apply,
                LeftBrace.apply_lambda_inv_self])) }
        exact (Nat.card_congr eOrb).symm
      have hdvd_p : Nat.card (MulAction.orbit Bm x) ∣ p := by
        rw [← hXB_card]
        let c := LeftBrace.idealOrbitSetoid Bm XB
        have : Fintype XB := Fintype.ofFinite XB
        have : Fintype (Quotient c) := Fintype.ofFinite (Quotient c)
        classical
        have hsum : Fintype.card XB =
            ∑ q : Quotient c, Fintype.card {w : XB // Quotient.mk c w = q} := by
          rw [← Fintype.card_sigma]
          exact Fintype.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk c)).symm
        have hfib : ∀ q : Quotient c,
            Fintype.card {w : XB // Quotient.mk c w = q} = Nat.card (MulAction.orbit Bm x) := by
          intro q
          refine Quotient.inductionOn q fun w ↦ ?_
          rw [← horb_eq w, Nat.card_eq_fintype_card]
          refine Fintype.card_congr
            { toFun := fun ⟨u, hu⟩ ↦ ⟨u, by
                rcases (LeftBrace.idealOrbitSetoid_rel Bm XB u w).mp (Quotient.exact hu) with
                  ⟨g, hg, hgu⟩
                refine MulAction.mem_orbit_iff.mpr ⟨⟨g⁻¹, Bm.inv_mem hg⟩, Subtype.ext ?_⟩
                change (LeftBrace.lambdaRestrictPerm XB g⁻¹ w).val = u.val
                rw [LeftBrace.lambdaRestrictPerm_apply, ← hgu]
                exact LeftBrace.lambda_inv_self_apply g u.val⟩
              invFun := fun ⟨u, hu⟩ ↦ ⟨u, by
                rcases MulAction.mem_orbit_iff.mp hu with ⟨⟨g, hg⟩, hgw⟩
                refine Quotient.sound ((LeftBrace.idealOrbitSetoid_rel Bm XB u w).mpr
                  ⟨g⁻¹, Bm.inv_mem hg, ?_⟩)
                have h1 : LeftBrace.lambda g w.val = u.val := by
                  have h0 := congrArg Subtype.val hgw
                  change (LeftBrace.lambdaRestrictPerm XB g w).val = u.val at h0
                  rwa [LeftBrace.lambdaRestrictPerm_apply] at h0
                rw [← h1]
                exact LeftBrace.lambda_inv_self_apply g w.val⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
        simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
        rw [Nat.card_eq_fintype_card (α := XB), hsum]
        exact dvd_mul_left _ _
      have hdvd_m : Nat.card (MulAction.orbit Bm x) ∣ m := by
        rw [← hBm_card]
        have hmul := natCard_orbit_mul_stabilizer (G := Bm) x
        exact ⟨_, hmul.symm⟩
      have horb1 : Nat.card (MulAction.orbit Bm x) = 1 :=
        Nat.eq_one_of_dvd_coprimes hcop hdvd_p hdvd_m
      have : Subsingleton (MulAction.orbit Bm x) := (Nat.card_eq_one_iff_unique.mp horb1).1
      have hy_mem : y ∈ MulAction.orbit Bm x :=
        MulAction.mem_orbit_iff.mpr ⟨⟨z, hz⟩, Subtype.ext (by
          change (LeftBrace.lambdaRestrictPerm XB z x).val = y.val
          rw [LeftBrace.lambdaRestrictPerm_apply, hzx])⟩
      have heq : (⟨y, hy_mem⟩ : MulAction.orbit Bm x) = ⟨x, MulAction.mem_orbit_self x⟩ :=
        Subsingleton.elim _ _
      exact (congrArg Subtype.val heq).symm
    · rintro rfl
      exact ⟨1, Bm.one_mem, LeftBrace.lambda_one_apply x.val⟩
  -- Step 8: `Bm = ⊥` forces `B = Bp` and hence `B = socle B = ⊥`, contradiction!
  have hBm_bot : Bm = ⊥ := le_antisymm (hBm_le_soc.trans (le_of_eq hsoc)) bot_le
  have hB_le_Bp : ∀ b : B, b ∈ Bp := by
    intro b
    have hbm : (u * (p : ℤ)) • b = 0 := by
      have h1 : (u * (p : ℤ)) • b ∈ (⊥ : Subgroup B) := hBm_bot ▸ (hdecomp b).2.1
      rw [Subgroup.mem_bot, LeftBrace.one_eq_zero] at h1
      exact h1
    have hsum := (hdecomp b).2.2
    rw [hbm, add_zero] at hsum
    rw [← hsum]
    exact (hdecomp b).1
  have hB_soc : ∀ b : B, b ∈ LeftBrace.socle B := by
    intro b
    rw [LeftBrace.mem_socle_iff_lambda_apply]
    intro w
    exact hlam_Bp b w (hB_le_Bp w)
  have hB_card_one : Nat.card B = 1 := by
    have : Subsingleton B := ⟨fun a b ↦ by
      have ha : a ∈ (⊥ : Subgroup B) := hsoc ▸ hB_soc a
      have hb : b ∈ (⊥ : Subgroup B) := hsoc ▸ hB_soc b
      rw [Subgroup.mem_bot] at ha hb
      exact ha.trans hb.symm⟩
    exact Nat.card_unique
  rw [hB_eq] at hB_card_one
  have hp_dvd_one : p ∣ 1 := ⟨m, hB_card_one.symm⟩
  exact hp.not_dvd_one hp_dvd_one

/-- **Etingof–Schedler–Soloviev Theorem 2.13**: up to isomorphism, there is a unique finite
indecomposable non-degenerate cycle set of prime size $p$, namely the cyclic shift cycle set
`ZMod p`. -/
theorem nonempty_equiv_zmod_of_isIndecomposable_of_prime {X : Type*} [CycleSet X] [Finite X]
    [IsNondegenerate X] (hind : IsIndecomposable X) (hp : (Nat.card X).Prime) :
    Nonempty (CycleSetEquiv X (ZMod (Nat.card X))) := by
  have hret : IsRetractable X := isRetractable_of_isIndecomposable_of_prime hind hp
  rcases (isIndecomposable_iff.mp hind) with ⟨⟨x₀⟩, htrans⟩
  -- All `retractSetoid X`-classes have equal size dividing `p` since `permGroup X` acts
  -- transitively on `X` and preserves `retractSetoid X`.
  have htop : retractSetoid X = ⊤ := by
    rcases isRetractable_iff_exists_ne.mp hret with ⟨a, b, hab, hsig⟩
    let c := retractSetoid X
    have hc : IsCongruence X c := instIsCongruenceRetractOfFinite
    have : Fintype X := Fintype.ofFinite X
    have : Fintype (Quotient c) := Fintype.ofFinite (Quotient c)
    classical
    -- All fibers of `Quotient.mk c` have the same cardinality.
    have hperm_rel : ∀ g : permGroup X, ∀ u v : X, c u v → c (g • u) (g • v) := by
      intro ⟨g, hg⟩
      refine Subgroup.closure_induction
        (p := fun f _ ↦ ∀ u v : X, c u v → c (f u) (f v)) ?_ ?_ ?_ ?_ hg
      · rintro _ ⟨z, rfl⟩ u v huv
        exact hc.sigma_rel (c.refl z) huv
      · intro u v huv; exact huv
      · intro f₁ f₂ _ _ ih₁ ih₂ u v huv
        exact ih₁ _ _ (ih₂ _ _ huv)
      · intro f _ ih u v huv
        let qf : Quotient c → Quotient c :=
          Quotient.lift (fun w ↦ Quotient.mk c (f w)) (fun w₁ w₂ hw ↦ Quotient.sound (ih _ _ hw))
        have hsurj : Function.Surjective qf := fun q ↦ Quotient.inductionOn q fun w ↦
          ⟨Quotient.mk c (f⁻¹ w), by
            change Quotient.mk c (f (f.symm w)) = Quotient.mk c w
            rw [Equiv.apply_symm_apply]⟩
        have hinj : Function.Injective qf := Finite.injective_iff_surjective.mpr hsurj
        apply Quotient.exact
        apply hinj
        change Quotient.mk c (f (f.symm u)) = Quotient.mk c (f (f.symm v))
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact Quotient.sound huv
    have hfib_eq : ∀ q : Quotient c,
        Fintype.card {w : X // Quotient.mk c w = q} =
          Fintype.card {w : X // Quotient.mk c w = Quotient.mk c a} := by
      intro q
      refine Quotient.inductionOn q fun u ↦ ?_
      rcases htrans.exists_smul_eq a u with ⟨g, hga⟩
      refine Fintype.card_congr
        { toFun := fun ⟨w, hw⟩ ↦ ⟨g⁻¹ • w, by
            have h1 : c w u := Quotient.exact hw
            have h2 := hperm_rel g⁻¹ w u h1
            rw [← hga, inv_smul_smul] at h2
            exact Quotient.sound h2⟩
          invFun := fun ⟨w, hw⟩ ↦ ⟨g • w, by
            have h1 : c w a := Quotient.exact hw
            have h2 := hperm_rel g w a h1
            rw [hga] at h2
            exact Quotient.sound h2⟩
          left_inv := fun ⟨w, _⟩ ↦ Subtype.ext (smul_inv_smul g w)
          right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (inv_smul_smul g w) }
    have hsum : Fintype.card X =
        ∑ q : Quotient c, Fintype.card {w : X // Quotient.mk c w = q} := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk c)).symm
    simp only [hfib_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
    have hdvd : Fintype.card {w : X // Quotient.mk c w = Quotient.mk c a} ∣ Nat.card X := by
      rw [Nat.card_eq_fintype_card, hsum]
      exact dvd_mul_left _ _
    have hgt1 : 1 < Fintype.card {w : X // Quotient.mk c w = Quotient.mk c a} := by
      refine Fintype.one_lt_card_iff.mpr ?_
      refine ⟨⟨a, rfl⟩, ⟨b, Quotient.sound (c.symm hsig)⟩, ?_⟩
      intro heq
      exact hab (congrArg Subtype.val heq)
    have hfull : Fintype.card {w : X // Quotient.mk c w = Quotient.mk c a} = Fintype.card X := by
      rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
      · omega
      · rw [hp', Nat.card_eq_fintype_card]
    have hq1 : Fintype.card (Quotient c) = 1 := by
      rw [hfull] at hsum
      nlinarith
    have : Subsingleton (Quotient c) := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    ext u v
    simp only [Setoid.top_def]
    exact iff_true_intro (Quotient.exact (Subsingleton.elim (Quotient.mk c u) (Quotient.mk c v)))
  rw [retractSetoid_eq_top_iff] at htop
  set p := Nat.card X
  have : NeZero p := ⟨hp.ne_zero⟩
  set τ : Equiv.Perm X := sigma x₀
  have hgen : permGroup X = Subgroup.zpowers τ := by
    apply le_antisymm
    · rw [permGroup_def, Subgroup.closure_le]
      rintro _ ⟨x, rfl⟩
      rw [htop x x₀]
      exact Subgroup.mem_zpowers τ
    · rw [Subgroup.zpowers_le]
      exact sigma_mem_permGroup x₀
  have hord : orderOf τ = p := by
    have horb : MulAction.orbit (Subgroup.zpowers τ) x₀ = Set.univ := by
      ext y
      simp only [Set.mem_univ, iff_true, MulAction.mem_orbit_iff]
      rcases htrans.exists_smul_eq x₀ y with ⟨g, hg⟩
      have hg' : g.val ∈ Subgroup.zpowers τ := by rw [← hgen]; exact g.property
      exact ⟨⟨g.val, hg'⟩, hg⟩
    have hstab : MulAction.stabilizer (Subgroup.zpowers τ) x₀ = ⊥ := by
      rw [eq_bot_iff]
      intro ⟨g, hg⟩ hgx
      rw [Subgroup.mem_bot]
      apply Subtype.ext
      ext y
      rcases htrans.exists_smul_eq x₀ y with ⟨h, rfl⟩
      rcases Subgroup.mem_zpowers_iff.mp hg with ⟨k, hk⟩
      have hh' : h.val ∈ Subgroup.zpowers τ := by rw [← hgen]; exact h.property
      rcases Subgroup.mem_zpowers_iff.mp hh' with ⟨m, hm⟩
      change g (h.val x₀) = h.val x₀
      rw [← hk, ← hm]
      have hcomm : (τ ^ k) * (τ ^ m) = (τ ^ m) * (τ ^ k) := by
        rw [← zpow_add, ← zpow_add, add_comm]
      have h1 : (τ ^ k) ((τ ^ m) x₀) = (τ ^ m) ((τ ^ k) x₀) := Equiv.congr_fun hcomm x₀
      rw [h1]
      have hgx' : (τ ^ k) x₀ = x₀ := by rwa [hk]
      exact congrArg (τ ^ m) hgx'
    have hmul := natCard_orbit_mul_stabilizer (G := Subgroup.zpowers τ) x₀
    have hcard_orb : Nat.card (MulAction.orbit (Subgroup.zpowers τ) x₀) = p := by
      rw [horb]; exact Nat.card_congr (Equiv.Set.univ X)
    have hstab1 : Nat.card (MulAction.stabilizer (Subgroup.zpowers τ) x₀) = 1 := by
      rw [hstab]; exact Nat.card_unique
    rw [hcard_orb, hstab1, mul_one, Nat.card_zpowers] at hmul
    exact hmul.symm
  let φ : ZMod p → X := fun k ↦ (τ ^ k.val) x₀
  have hφ_surj : Function.Surjective φ := by
    intro y
    rcases htrans.exists_smul_eq x₀ y with ⟨g, rfl⟩
    have hg' : g.val ∈ Subgroup.zpowers τ := by rw [← hgen]; exact g.property
    rcases Subgroup.mem_zpowers_iff.mp hg' with ⟨k, hk⟩
    have hpow : (τ ^ k) = τ ^ ((k : ZMod p).val) := by
      rw [← zpow_natCast, zpow_eq_zpow_iff_modEq, hord]
      exact (ZMod.intCast_eq_intCast_iff _ _ _).mp (by simp)
    refine ⟨(k : ZMod p), ?_⟩
    change (τ ^ (k : ZMod p).val) x₀ = g.val x₀
    rw [← hpow, hk]
  have hφ_bij : Function.Bijective φ := by
    have : Fintype X := Fintype.ofFinite X
    have hcard_eq : Fintype.card (ZMod p) = Fintype.card X := by
      rw [ZMod.card, ← Nat.card_eq_fintype_card]
    exact (Fintype.bijective_iff_surjective_and_card φ).mpr ⟨hφ_surj, hcard_eq⟩
  let e : CycleSetEquiv (ZMod p) X :=
    { toEquiv := Equiv.ofBijective φ hφ_bij
      map_sigma' := fun a b ↦ by
        change φ (b + 1) = sigma (φ a) (φ b)
        rw [htop (φ a) x₀]
        change (τ ^ (b + 1).val) x₀ = τ ((τ ^ b.val) x₀)
        have hstep : τ ((τ ^ b.val) x₀) = (τ ^ (b.val + 1)) x₀ := by
          rw [pow_succ']
          rfl
        rw [hstep]
        have hmod : (b + 1).val ≡ b.val + 1 [MOD p] := by
          rw [← ZMod.natCast_eq_natCast_iff]
          simp
        have hmod' : (b + 1).val ≡ b.val + 1 [MOD orderOf τ] := by
          simpa only [hord] using hmod
        have hpeq : τ ^ (b + 1).val = τ ^ (b.val + 1) := pow_eq_pow_iff_modEq.mpr hmod'
        rw [hpeq] }
  exact ⟨e.symm⟩

/-- Every finite indecomposable non-degenerate cycle set of prime cardinality is simple
(Castelli–Catino–Pinto, Lemma 1). -/
theorem isSimple_of_isIndecomposable_of_prime {X : Type*} [CycleSet X] [Finite X]
    [IsNondegenerate X] (hind : IsIndecomposable X) (hp : (Nat.card X).Prime) :
    IsSimple X := by
  rcases nonempty_equiv_zmod_of_isIndecomposable_of_prime hind hp with ⟨e⟩
  exact (isSimple_congr e).mpr (isSimple_zmod_of_prime hp)

end SimplicityAndPrimeSize

end YangBaxter.CycleSet
