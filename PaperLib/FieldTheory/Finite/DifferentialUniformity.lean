module

public import Mathlib.Data.Nat.BitIndices
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.Lagrange

import PaperLib.FieldTheory.Finite.PermutationPolynomial

/-!
# Differential Uniformity, CCZ-Equivalence, Algebraic Degree, and Quadratic APN Functions

Develops differential uniformity (`Function.addDeriv`, `Function.diffTableCount`,
`Function.differentialUniformity`, `Function.IsDiffUniform`, `Function.IsAPN`), EA/CCZ-equivalence
(`Function.IsEAEquivOver`, `Function.IsEAEquiv`, `Function.IsCCZEquivOver`, `Function.IsCCZEquiv`)
and invariance, binary weight (`FiniteField.binaryWeight`), univariate polynomials
(`FiniteField.univariatePoly`), algebraic degree (`FiniteField.algebraicDegree`,
`FiniteField.IsQuadratic`), the quadratic APN criterion (`FiniteField.quadDelta`,
`FiniteField.isAPN_iff_quadDelta_eq_zero`), and concrete `GaloisField 2 2` witnesses.

## Main declarations

- `Function.addDeriv`, `Function.diffTableCount`, `Function.differentialUniformity`,
  `Function.IsDiffUniform`, `Function.IsAPN`, `Function.isAPN_iff_forall_diffTableCount_le_two`,
  `Function.isAPN_iff_addDeriv_eq_iff`, `Function.isAPN_iff_add_eq_zero`,
  `Function.IsEAEquivOver`, `Function.IsEAEquiv`, `Function.IsCCZEquivOver`,
  `Function.IsCCZEquiv`, `Function.IsEAEquivOver.isCCZEquivOver`,
  `Function.IsCCZEquivOver.differentialUniformity_eq`, `Function.IsCCZEquivOver.isAPN_iff`.
- `FiniteField.binaryWeight`, `FiniteField.univariatePoly`, `FiniteField.algebraicDegree`,
  `FiniteField.IsQuadratic`, `FiniteField.quadDelta`, `FiniteField.quadDelta_add`,
  `FiniteField.isAPN_iff_quadDelta_eq_zero`, `FiniteField.isAPN_cube_galoisField_two_two`,
  `FiniteField.not_isAPN_sq_galoisField_two_two`.

## References

* Lijing Zheng, Haibin Kan, Yanjun Li, Jie Peng, Deng Tang, *Constructing new APN functions
  through relative trace functions*, arXiv:2101.11535 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Polynomial

namespace Function

/-! ### 1. Differential Uniformity and APN Functions -/

section AddDeriv
variable {G H : Type*}

/-- The additive derivative of `f : G → H` in direction `a : G`: `x ↦ f (x + a) - f x`. -/
def addDeriv [Add G] [Sub H] (f : G → H) (a x : G) : H := f (x + a) - f x

theorem addDeriv_def [Add G] [Sub H] (f : G → H) (a : G) :
    addDeriv f a = fun x ↦ f (x + a) - f x := rfl

@[simp, grind =] theorem addDeriv_apply [Add G] [Sub H] (f : G → H) (a x : G) :
    addDeriv f a x = f (x + a) - f x := rfl

/-- In an additive group of exponent `2`, `addDeriv f a x` equals `f (x + a) + f x`. -/
theorem addDeriv_eq_add [Add G] [AddCommGroup H] (hH : ∀ y : H, y + y = 0)
    (f : G → H) (a x : G) : addDeriv f a x = f (x + a) + f x := by
  have hneg : ∀ y : H, -y = y := fun y ↦ neg_eq_of_add_eq_zero_right (hH y)
  rw [addDeriv_apply, sub_eq_add_neg, hneg]

theorem addDeriv_eq_add_charTwo [Add G] [NonAssocRing H] [CharP H 2]
    (f : G → H) (a x : G) : addDeriv f a x = f (x + a) + f x :=
  addDeriv_eq_add CharTwo.add_self_eq_zero f a x

theorem addDeriv_zero [AddZeroClass G] [AddGroup H] (f : G → H) (x : G) : addDeriv f 0 x = 0 := by
  simp

theorem addDeriv_const [Add G] [AddGroup H] (c : H) (a x : G) :
    addDeriv (fun _ : G ↦ c) a x = 0 := by simp

theorem addDeriv_add [Add G] [AddCommGroup H] (f g : G → H) (a x : G) :
    addDeriv (f + g) a x = addDeriv f a x + addDeriv g a x := by simp [addDeriv_apply]; abel

theorem addDeriv_smul {R : Type*} [Ring R] [Add G] [AddCommGroup H] [Module R H]
    (c : R) (f : G → H) (a x : G) : addDeriv (c • f) a x = c • addDeriv f a x := by
  simp [addDeriv_apply, smul_sub]

theorem addDeriv_add_self [AddCommGroup G] (hG : ∀ x : G, x + x = 0)
    [AddCommGroup H] (hH : ∀ y : H, y + y = 0) (f : G → H) (a x : G) :
    addDeriv f a (x + a) = addDeriv f a x := by
  rw [addDeriv_eq_add hH, addDeriv_eq_add hH, add_assoc, hG a, add_zero, add_comm]
end AddDeriv

section DiffTable
variable {G H : Type*}

/-- The difference distribution table entry `Δ_f(a, b) = #{x : G | f (x + a) - f x = b}`. -/
noncomputable def diffTableCount [Add G] [Sub H] (f : G → H) (a : G) (b : H) : ℕ :=
  Nat.card {x : G // addDeriv f a x = b}

theorem diffTableCount_def [Add G] [Sub H] (f : G → H) (a : G) (b : H) :
    diffTableCount f a b = Nat.card {x : G // addDeriv f a x = b} := rfl

theorem diffTableCount_eq_card_filter [Add G] [Sub H] [Fintype G] [DecidableEq H]
    (f : G → H) (a : G) (b : H) :
    diffTableCount f a b = #(univ.filter fun x : G ↦ addDeriv f a x = b) := by
  rw [diffTableCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem diffTableCount_le_card [Add G] [Sub H] [Finite G] (f : G → H) (a : G) (b : H) :
    diffTableCount f a b ≤ Nat.card G :=
  Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

@[simp] theorem diffTableCount_zero_zero [AddZeroClass G] [AddGroup H] (f : G → H) :
    diffTableCount f 0 0 = Nat.card G :=
  Nat.card_congr ⟨Subtype.val, fun x ↦ ⟨x, addDeriv_zero f x⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩

theorem diffTableCount_zero_of_ne [AddZeroClass G] [AddGroup H] (f : G → H)
    {b : H} (hb : b ≠ 0) : diffTableCount f 0 b = 0 :=
  @Nat.card_of_isEmpty _ ⟨fun ⟨x, hx⟩ ↦ hb (hx.symm.trans (addDeriv_zero f x))⟩

theorem diffTableCount_pos_iff [Add G] [Sub H] [Finite G] (f : G → H) (a : G) (b : H) :
    0 < diffTableCount f a b ↔ ∃ x : G, addDeriv f a x = b := by
  rw [diffTableCount_def, Nat.card_pos_iff]
  exact ⟨fun ⟨⟨x, hx⟩, _⟩ ↦ ⟨x, hx⟩, fun ⟨x, hx⟩ ↦ ⟨⟨x, hx⟩, Subtype.finite⟩⟩
end DiffTable

section DifferentialUniformity
variable {G H : Type*}

/-- The differential uniformity of `f : G → H`: `sup_{a ≠ 0, b} diffTableCount f a b`. -/
noncomputable def differentialUniformity [Add G] [Zero G] [Sub H] (f : G → H) : ℕ :=
  sSup {k : ℕ | ∃ a ≠ (0 : G), ∃ b : H, diffTableCount f a b = k}

theorem differentialUniformity_def [Add G] [Zero G] [Sub H] (f : G → H) :
    differentialUniformity f =
      sSup {k : ℕ | ∃ a ≠ (0 : G), ∃ b : H, diffTableCount f a b = k} := rfl

/-- Over a finite domain, every nonzero-direction count is at most `differentialUniformity f`. -/
theorem le_differentialUniformity [Add G] [Zero G] [Sub H] [Finite G]
    (f : G → H) {a : G} (ha : a ≠ 0) (b : H) : diffTableCount f a b ≤ differentialUniformity f :=
  le_csSup ⟨Nat.card G, fun _ ⟨a', _, b', hk⟩ ↦ hk ▸ diffTableCount_le_card f a' b'⟩ ⟨a, ha, b, rfl⟩

/-- Upper bound criterion for `Function.differentialUniformity`. -/
theorem differentialUniformity_le [Add G] [Zero G] [Sub H] {f : G → H} {δ : ℕ}
    (h : ∀ a : G, a ≠ 0 → ∀ b : H, diffTableCount f a b ≤ δ) : differentialUniformity f ≤ δ :=
  csSup_le' fun _ ⟨a, ha, b, hk⟩ ↦ hk ▸ h a ha b

theorem differentialUniformity_le_card [Add G] [Zero G] [Sub H] [Finite G] (f : G → H) :
    differentialUniformity f ≤ Nat.card G :=
  differentialUniformity_le fun a _ b ↦ diffTableCount_le_card f a b

theorem differentialUniformity_eq_zero_of_subsingleton [Add G] [Zero G] [Sub H]
    [Subsingleton G] (f : G → H) : differentialUniformity f = 0 := by
  rw [differentialUniformity_def, show {k : ℕ | ∃ a ≠ (0 : G), ∃ b : H, diffTableCount f a b = k}
    = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨a, ha, _⟩ ↦ ha (Subsingleton.elim a 0),
    sSup_empty, bot_eq_zero]

/-- In char `2`, any function on a nontrivial finite group has differential uniformity `≥ 2`. -/
theorem two_le_differentialUniformity [AddCommGroup G] [Finite G] [Nontrivial G]
    (hG : ∀ x : G, x + x = 0) [AddCommGroup H] (hH : ∀ y : H, y + y = 0) (f : G → H) :
    2 ≤ differentialUniformity f := by
  obtain ⟨a, ha⟩ := exists_ne (0 : G)
  let φ : Bool → {z : G // addDeriv f a z = addDeriv f a 0} :=
    fun t ↦ if t then ⟨0, rfl⟩ else ⟨a, by simpa using addDeriv_add_self hG hH f a 0⟩
  have hinj : Function.Injective φ := fun t₁ t₂ ht ↦ by
    cases t₁ <;> cases t₂ <;> simp only [φ, Bool.false_eq_true, ↓reduceIte] at ht ⊢
    · exact absurd (congrArg Subtype.val ht) ha
    · exact absurd (congrArg Subtype.val ht).symm ha
  have h2 : 2 ≤ diffTableCount f a (addDeriv f a 0) := by
    simpa [Nat.card_eq_fintype_card, diffTableCount_def] using Nat.card_le_card_of_injective φ hinj
  exact h2.trans (le_differentialUniformity f ha (addDeriv f a 0))

/-- `f : G → H` is differentially `δ`-uniform if `G` is nontrivial and
`differentialUniformity f = δ`. -/
def IsDiffUniform [Add G] [Zero G] [Sub H] (δ : ℕ) (f : G → H) : Prop :=
  Nontrivial G ∧ differentialUniformity f = δ

theorem isDiffUniform_def [Add G] [Zero G] [Sub H] (δ : ℕ) (f : G → H) :
    IsDiffUniform δ f = (Nontrivial G ∧ differentialUniformity f = δ) := rfl

@[simp, grind =] theorem isDiffUniform_iff [Add G] [Zero G] [Sub H] {δ : ℕ} {f : G → H} :
    IsDiffUniform δ f ↔ Nontrivial G ∧ differentialUniformity f = δ := Iff.rfl

/-- `f : G → H` is almost perfect nonlinear (APN) if it is differentially `2`-uniform. -/
def IsAPN [Add G] [Zero G] [Sub H] (f : G → H) : Prop := IsDiffUniform 2 f

theorem isAPN_def [Add G] [Zero G] [Sub H] (f : G → H) : IsAPN f = IsDiffUniform 2 f := rfl

@[simp, grind =] theorem isAPN_iff [Add G] [Zero G] [Sub H] {f : G → H} :
    IsAPN f ↔ IsDiffUniform 2 f := Iff.rfl

/-- Over finite char-`2` groups, `f` is APN iff `diffTableCount f a b ≤ 2` for all `a ≠ 0, b`. -/
theorem isAPN_iff_forall_diffTableCount_le_two [AddCommGroup G] [Finite G] [Nontrivial G]
    (hG : ∀ x : G, x + x = 0) [AddCommGroup H] (hH : ∀ y : H, y + y = 0) {f : G → H} :
    IsAPN f ↔ ∀ a : G, a ≠ 0 → ∀ b : H, diffTableCount f a b ≤ 2 := by
  rw [isAPN_iff, isDiffUniform_iff]
  exact ⟨fun ⟨_, h⟩ a ha b ↦ (le_differentialUniformity f ha b).trans h.le,
    fun h ↦ ⟨inferInstance, le_antisymm (differentialUniformity_le h)
      (two_le_differentialUniformity hG hH f)⟩⟩

/-- Over finite char-`2` groups, `f` is APN iff
`addDeriv f a x = addDeriv f a y ↔ y = x ∨ y = x + a` for all `a ≠ 0`. -/
theorem isAPN_iff_addDeriv_eq_iff [AddCommGroup G] [Finite G] [Nontrivial G]
    (hG : ∀ x : G, x + x = 0) [AddCommGroup H] (hH : ∀ y : H, y + y = 0) {f : G → H} :
    IsAPN f ↔
      ∀ a : G, a ≠ 0 → ∀ x y : G, addDeriv f a x = addDeriv f a y ↔ y = x ∨ y = x + a := by
  rw [isAPN_iff_forall_diffTableCount_le_two hG hH]
  refine ⟨fun h a ha x y ↦ ⟨fun hxy ↦ ?_, ?_⟩, fun h a ha b ↦ ?_⟩
  · by_contra hnot; push Not at hnot
    let S := {z : G // addDeriv f a z = addDeriv f a x}
    let φ : Fin 3 → S := ![⟨x, rfl⟩, ⟨x + a, addDeriv_add_self hG hH f a x⟩, ⟨y, hxy.symm⟩]
    have hinj : Function.Injective φ := fun i j hij ↦ by
      have hv := congrArg Subtype.val hij
      fin_cases i <;> fin_cases j
      · rfl
      · exfalso; exact ha (by simpa [φ] using hv)
      · exfalso; exact hnot.1 (by simpa [φ] using hv.symm)
      · exfalso; exact ha (by simpa [φ] using hv.symm)
      · rfl
      · exfalso; exact hnot.2 (by simpa [φ] using hv.symm)
      · exfalso; exact hnot.1 (by simpa [φ] using hv)
      · exfalso; exact hnot.2 (by simpa [φ] using hv)
      · rfl
    have hcard := Nat.card_le_card_of_injective φ hinj
    have hle := h a ha (addDeriv f a x)
    rw [Nat.card_fin] at hcard; rw [diffTableCount_def] at hle; dsimp only [S] at hcard; omega
  · rintro (rfl | rfl)
    · exact rfl
    · exact (addDeriv_add_self hG hH f a x).symm
  · by_cases hpos : ∃ x : G, addDeriv f a x = b
    · obtain ⟨x, hx⟩ := hpos
      classical
      have : Fintype G := Fintype.ofFinite G; rw [diffTableCount_eq_card_filter]
      have hsub : (univ.filter fun y : G ↦ addDeriv f a y = b) ⊆ {x, x + a} := fun y hy ↦ by
        rcases (h a ha x y).mp (hx.trans (mem_filter.mp hy).2.symm) with rfl | rfl <;> simp
      exact (card_le_card hsub).trans card_le_two
    · push Not at hpos; rw [diffTableCount_def, @Nat.card_of_isEmpty _ ⟨fun ⟨x, hx⟩ ↦ hpos x hx⟩]
      omega

/-- Over finite char-`2` groups, `f` is APN iff
`f x + f y + f z + f (x + y + z) = 0 ↔ x = y ∨ x = z ∨ y = z`. -/
theorem isAPN_iff_add_eq_zero [AddCommGroup G] [Finite G] [Nontrivial G]
    (hG : ∀ x : G, x + x = 0) [AddCommGroup H] (hH : ∀ y : H, y + y = 0) {f : G → H} :
    IsAPN f ↔
      ∀ x y z : G, f x + f y + f z + f (x + y + z) = 0 ↔ x = y ∨ x = z ∨ y = z := by
  have hnegG : ∀ u : G, -u = u := fun u ↦ neg_eq_of_add_eq_zero_right (hG u)
  have hnegH : ∀ u : H, -u = u := fun u ↦ neg_eq_of_add_eq_zero_right (hH u)
  have hadd0 : ∀ u v : H, u + v = 0 ↔ u = v := fun u v ↦
    ⟨fun h ↦ by rw [← hnegH v]; exact eq_neg_of_add_eq_zero_left h, fun h ↦ by rw [h, hH v]⟩
  have hpair : ∀ u v : H, u + u + v + v = 0 := fun u v ↦ by
    rw [add_assoc, add_comm v v, hH v, add_zero, hH u]
  rw [isAPN_iff_addDeriv_eq_iff hG hH]
  refine ⟨fun h x y z ↦ ⟨fun hsum ↦ ?_, ?_⟩, fun h a ha x z ↦ ⟨fun hxz ↦ ?_, ?_⟩⟩
  · by_contra hnot; push Not at hnot; rcases hnot with ⟨hxy, hxz, hyz⟩
    let a := x + y
    have ha : a ≠ 0 := fun h0 ↦ hxy (by rw [← hnegG y]; exact eq_neg_of_add_eq_zero_left h0)
    have hya : y = x + a := by simp only [a, ← add_assoc, hG x, zero_add]
    have heq : addDeriv f a x = addDeriv f a z := by
      rw [addDeriv_eq_add hH, addDeriv_eq_add hH, ← hya, add_comm z (x + y), ← hadd0]
      rw [show f y + f x + (f (x + y + z) + f z) = f x + f y + f z + f (x + y + z) by abel, hsum]
    rcases (h a ha x z).mp heq with hzx | hzy
    · exact hxz hzx.symm
    · exact hyz (hya.trans hzy.symm)
  · rintro (rfl | rfl | rfl)
    · rw [show x + x + z = z by rw [hG x, zero_add]]; exact hpair (f x) (f z)
    · rw [show x + y + x = y by rw [add_right_comm, hG x, zero_add]]
      rw [show f x + f y + f x + f y = f x + f x + f y + f y by abel]; exact hpair (f x) (f y)
    · rw [show x + y + y = x by rw [add_assoc, hG y, add_zero]]
      rw [show f x + f y + f y + f x = f x + f x + f y + f y by abel]; exact hpair (f x) (f y)
  · let y := x + a
    have hsum : f x + f y + f z + f (x + y + z) = 0 := by
      rw [show x + y + z = z + a by simp only [y, ← add_assoc, hG x, zero_add, add_comm a z]]
      rw [addDeriv_eq_add hH, addDeriv_eq_add hH, ← hadd0] at hxz
      rw [show f x + f (x + a) + f z + f (z + a) = f (x + a) + f x + (f (z + a) + f z) by abel,
        hxz]
    rcases (h x y z).mp hsum with hxy | hxz' | hyz
    · exact absurd (by simpa [y] using hxy.symm) ha
    · exact Or.inl hxz'.symm
    · exact Or.inr hyz.symm
  · rintro (rfl | rfl)
    · exact rfl
    · exact (addDeriv_add_self hG hH f a x).symm

end DifferentialUniformity

/-! ### 2. EA-Equivalence and CCZ-Equivalence -/

section Equivalence

section Defs
variable (k : Type*) [Ring k] {G H G' H' : Type*}
  [AddCommGroup G] [Module k G] [AddCommGroup H] [Module k H]
  [AddCommGroup G'] [Module k G'] [AddCommGroup H'] [Module k H']

/-- Extended affine equivalence (EA-equivalence) over a ring `k`. -/
def IsEAEquivOver (f : G → H) (g : G' → H') : Prop :=
  ∃ (L₁ : G ≃ᵃ[k] G') (L₂ : H' ≃ᵃ[k] H) (A : G' →ᵃ[k] H),
    ∀ x : G, f x = L₂ (g (L₁ x)) + A (L₁ x)

theorem isEAEquivOver_def (f : G → H) (g : G' → H') : IsEAEquivOver k f g =
    (∃ (L₁ : G ≃ᵃ[k] G') (L₂ : H' ≃ᵃ[k] H) (A : G' →ᵃ[k] H),
      ∀ x : G, f x = L₂ (g (L₁ x)) + A (L₁ x)) := rfl

@[grind =] theorem isEAEquivOver_iff {f : G → H} {g : G' → H'} : IsEAEquivOver k f g ↔
    ∃ (L₁ : G ≃ᵃ[k] G') (L₂ : H' ≃ᵃ[k] H) (A : G' →ᵃ[k] H),
      ∀ x : G, f x = L₂ (g (L₁ x)) + A (L₁ x) := Iff.rfl

/-- Carlet–Charpin–Zinoviev equivalence (CCZ-equivalence) over a ring `k`. -/
def IsCCZEquivOver (f : G → H) (g : G' → H') : Prop :=
  ∃ L : (G × H) ≃ᵃ[k] (G' × H'), L '' {(x, f x) | x : G} = {(u, g u) | u : G'}

theorem isCCZEquivOver_def (f : G → H) (g : G' → H') : IsCCZEquivOver k f g =
    (∃ L : (G × H) ≃ᵃ[k] (G' × H'), L '' {(x, f x) | x : G} = {(u, g u) | u : G'}) := rfl

@[grind =] theorem isCCZEquivOver_iff {f : G → H} {g : G' → H'} : IsCCZEquivOver k f g ↔
    ∃ L : (G × H) ≃ᵃ[k] (G' × H'), L '' {(x, f x) | x : G} = {(u, g u) | u : G'} := Iff.rfl
end Defs

/-- Extended affine equivalence over `𝔽₂ = ZMod 2`. -/
abbrev IsEAEquiv {G H G' H' : Type*} [AddCommGroup G] [Module (ZMod 2) G]
    [AddCommGroup H] [Module (ZMod 2) H] [AddCommGroup G'] [Module (ZMod 2) G']
    [AddCommGroup H'] [Module (ZMod 2) H'] (f : G → H) (g : G' → H') : Prop :=
  IsEAEquivOver (ZMod 2) f g

/-- CCZ-equivalence over `𝔽₂ = ZMod 2`. -/
abbrev IsCCZEquiv {G H G' H' : Type*} [AddCommGroup G] [Module (ZMod 2) G]
    [AddCommGroup H] [Module (ZMod 2) H] [AddCommGroup G'] [Module (ZMod 2) G']
    [AddCommGroup H'] [Module (ZMod 2) H'] (f : G → H) (g : G' → H') : Prop :=
  IsCCZEquivOver (ZMod 2) f g

variable {k G H G' H' G'' H'' : Type*} [Ring k]
  [AddCommGroup G] [Module k G] [AddCommGroup H] [Module k H]
  [AddCommGroup G'] [Module k G'] [AddCommGroup H'] [Module k H']
  [AddCommGroup G''] [Module k G''] [AddCommGroup H''] [Module k H'']

/-- Every EA-equivalence is a CCZ-equivalence. -/
theorem IsEAEquivOver.isCCZEquivOver {f : G → H} {g : G' → H'}
    (h : IsEAEquivOver k f g) : IsCCZEquivOver k f g := by
  obtain ⟨L₁, L₂, A, hf⟩ := h
  let L : (G × H) ≃ᵃ[k] (G' × H') :=
    { toFun := fun p ↦ (L₁ p.1, L₂.symm (p.2 - A (L₁ p.1)))
      invFun := fun q ↦ (L₁.symm q.1, L₂ q.2 + A q.1)
      left_inv := fun _ ↦ by simp
      right_inv := fun _ ↦ by simp
      linear :=
        { toFun := fun p ↦ (L₁.linear p.1, L₂.linear.symm (p.2 - A.linear (L₁.linear p.1)))
          invFun := fun q ↦ (L₁.linear.symm q.1, L₂.linear q.2 + A.linear q.1)
          left_inv := fun _ ↦ by simp
          right_inv := fun _ ↦ by simp
          map_add' := fun _ _ ↦ Prod.ext (by simp)
            (by simp only [Prod.fst_add, Prod.snd_add, map_add, map_sub]; abel)
          map_smul' := fun _ _ ↦ Prod.ext (by simp) (by simp [smul_sub]) }
      map_vadd' := fun p v ↦ Prod.ext
        (by change L₁ (v.1 + p.1) = L₁.linear v.1 + L₁ p.1
            rw [← vadd_eq_add, L₁.map_vadd, vadd_eq_add])
        (by
          have hsub : v.2 + p.2 - A (L₁ (v.1 +ᵥ p.1)) =
              (v.2 - A.linear (L₁.linear v.1)) +ᵥ (p.2 - A (L₁ p.1)) := by
            rw [L₁.map_vadd, A.map_vadd, vadd_eq_add, vadd_eq_add]; abel
          change L₂.symm (v.2 + p.2 - A (L₁ (v.1 + p.1))) =
            L₂.linear.symm (v.2 - A.linear (L₁.linear v.1)) + L₂.symm (p.2 - A (L₁ p.1))
          rw [← vadd_eq_add (a := v.1), hsub, L₂.symm.map_vadd]; simp [vadd_eq_add]) }
  refine ⟨L, Set.ext fun q ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨p, ⟨x, rfl⟩, rfl⟩; refine ⟨L₁ x, Prod.ext rfl ?_⟩
    change g (L₁ x) = L₂.symm (f x - A (L₁ x)); rw [hf x, add_sub_cancel_right, L₂.symm_apply_apply]
  · rintro ⟨u, rfl⟩
    refine ⟨(L₁.symm u, f (L₁.symm u)), ⟨L₁.symm u, rfl⟩, Prod.ext (L₁.apply_symm_apply u) ?_⟩
    change L₂.symm (f (L₁.symm u) - A (L₁ (L₁.symm u))) = g u
    rw [hf (L₁.symm u), L₁.apply_symm_apply, add_sub_cancel_right, L₂.symm_apply_apply]

/-- `Function.IsCCZEquivOver` is reflexive. -/
theorem IsCCZEquivOver.refl (f : G → H) : IsCCZEquivOver k f f :=
  ⟨AffineEquiv.refl k (G × H), by simp⟩

/-- `Function.IsCCZEquivOver` is symmetric. -/
theorem IsCCZEquivOver.symm {f : G → H} {g : G' → H'} (h : IsCCZEquivOver k f g) :
    IsCCZEquivOver k g f := by
  obtain ⟨L, hL⟩ := h; exact ⟨L.symm, by rw [L.image_symm, ← hL, L.injective.preimage_image]⟩

/-- `Function.IsCCZEquivOver` is transitive. -/
theorem IsCCZEquivOver.trans {f : G → H} {g : G' → H'} {h' : G'' → H''}
    (h₁ : IsCCZEquivOver k f g) (h₂ : IsCCZEquivOver k g h') : IsCCZEquivOver k f h' := by
  obtain ⟨L₁, hL₁⟩ := h₁; obtain ⟨L₂, hL₂⟩ := h₂
  exact ⟨L₁.trans L₂, by rw [AffineEquiv.coe_trans, Set.image_comp, hL₁, hL₂]⟩

private lemma differentialUniformity_le_of_isCCZEquivOver {f : G → H} {g : G' → H'} [Finite G']
    (h : IsCCZEquivOver k f g) : differentialUniformity f ≤ differentialUniformity g := by
  obtain ⟨L, hL⟩ := h
  have hgraph : ∀ x : G, L (x, f x) = ((L (x, f x)).1, g (L (x, f x)).1) := fun x ↦ by
    rcases (hL ▸ ⟨(x, f x), ⟨x, rfl⟩, rfl⟩ : L (x, f x) ∈ {(u, g u) | u : G'}) with ⟨u, hu⟩
    rw [congrArg Prod.fst hu.symm, ← hu]
  refine differentialUniformity_le fun a ha b ↦ ?_
  by_cases hpos : ∃ x₀ : G, addDeriv f a x₀ = b
  · obtain ⟨x₀, hx₀⟩ := hpos; let a' : G' := (L.linear (a, b)).1; let b' : H' := (L.linear (a, b)).2
    have hshift : ∀ x : G, addDeriv f a x = b → L (x + a, f (x + a)) = L (x, f x) + (a', b') :=
      fun x hx ↦ by
        have hp : (x + a, f (x + a)) = (a, b) +ᵥ (x, f x) := Prod.ext (add_comm x a)
          (by change f (x + a) = b + f x; rw [eq_add_of_sub_eq hx, add_comm])
        rw [hp, L.map_vadd, vadd_eq_add, add_comm]
    have ha' : a' ≠ 0 := fun ha0 ↦ by
      have hfst : (L (x₀ + a, f (x₀ + a))).1 = (L (x₀, f x₀)).1 := by
        rw [hshift x₀ hx₀, Prod.fst_add, ha0, add_zero]
      have hLeq : L (x₀ + a, f (x₀ + a)) = L (x₀, f x₀) := by rw [hgraph (x₀ + a), hgraph x₀, hfst]
      exact ha (add_left_cancel (by rw [add_zero]; exact congrArg Prod.fst (L.injective hLeq)))
    let φ : {x : G // addDeriv f a x = b} → {u : G' // addDeriv g a' u = b'} :=
      fun ⟨x, hx⟩ ↦ ⟨(L (x, f x)).1, by
        have h1 := hshift x hx
        have hfst : (L (x + a, f (x + a))).1 = (L (x, f x)).1 + a' := by rw [h1, Prod.fst_add]
        have hs := congrArg Prod.snd h1; rw [hgraph (x + a), hgraph x, hfst] at hs
        dsimp only at hs; rw [addDeriv_apply, hs, Prod.snd_add, add_sub_cancel_left]⟩
    have hinj : Function.Injective φ := fun ⟨x₁, _⟩ ⟨x₂, _⟩ h12 ↦ by
      have hfst : (L (x₁, f x₁)).1 = (L (x₂, f x₂)).1 := congrArg Subtype.val h12
      have hLeq : L (x₁, f x₁) = L (x₂, f x₂) := by rw [hgraph x₁, hgraph x₂, hfst]
      exact Subtype.ext (congrArg Prod.fst (L.injective hLeq))
    exact (Nat.card_le_card_of_injective φ hinj).trans (le_differentialUniformity g ha' b')
  · push Not at hpos; rw [diffTableCount_def, @Nat.card_of_isEmpty _ ⟨fun ⟨x, hx⟩ ↦ hpos x hx⟩]
    exact Nat.zero_le _

/-- CCZ-equivalence preserves differential uniformity over finite domains. -/
theorem IsCCZEquivOver.differentialUniformity_eq [Finite G] [Finite G']
    {f : G → H} {g : G' → H'} (h : IsCCZEquivOver k f g) :
    differentialUniformity f = differentialUniformity g :=
  le_antisymm (differentialUniformity_le_of_isCCZEquivOver h)
    (differentialUniformity_le_of_isCCZEquivOver h.symm)

/-- CCZ-equivalence induces a bijection between the domains `G ≃ G'`. -/
noncomputable def IsCCZEquivOver.domainEquiv {f : G → H} {g : G' → H'}
    (h : IsCCZEquivOver k f g) : G ≃ G' := by
  classical
  let L := h.choose; have hL : L '' {(x, f x) | x : G} = {(u, g u) | u : G'} := h.choose_spec
  have hgraph : ∀ x : G, L (x, f x) = ((L (x, f x)).1, g (L (x, f x)).1) := fun x ↦ by
    rcases (hL ▸ ⟨(x, f x), ⟨x, rfl⟩, rfl⟩ : L (x, f x) ∈ {(u, g u) | u : G'}) with ⟨u, hu⟩
    rw [congrArg Prod.fst hu.symm, ← hu]
  refine Equiv.ofBijective (fun x ↦ (L (x, f x)).1) ⟨fun x₁ x₂ hx ↦ ?_, fun u ↦ ?_⟩
  · dsimp only at hx; have hLeq : L (x₁, f x₁) = L (x₂, f x₂) := by rw [hgraph x₁, hgraph x₂, hx]
    exact congrArg Prod.fst (L.injective hLeq)
  · rcases (hL ▸ ⟨u, rfl⟩ : (u, g u) ∈ L '' {(x, f x) | x : G}) with ⟨p, ⟨x, rfl⟩, hx⟩
    exact ⟨x, congrArg Prod.fst hx⟩

theorem IsCCZEquivOver.isDiffUniform_iff [Finite G] [Finite G'] {δ : ℕ} {f : G → H} {g : G' → H'}
    (h : IsCCZEquivOver k f g) : IsDiffUniform δ f ↔ IsDiffUniform δ g := by
  rw [_root_.Function.isDiffUniform_iff, _root_.Function.isDiffUniform_iff,
    h.differentialUniformity_eq, Equiv.nontrivial_congr h.domainEquiv]

/-- CCZ-equivalence preserves the APN property over finite domains. -/
theorem IsCCZEquivOver.isAPN_iff [Finite G] [Finite G'] {f : G → H} {g : G' → H'}
    (h : IsCCZEquivOver k f g) : IsAPN f ↔ IsAPN g := h.isDiffUniform_iff

theorem IsEAEquivOver.differentialUniformity_eq [Finite G] [Finite G'] {f : G → H} {g : G' → H'}
    (h : IsEAEquivOver k f g) : differentialUniformity f = differentialUniformity g :=
  h.isCCZEquivOver.differentialUniformity_eq

theorem IsEAEquivOver.isAPN_iff [Finite G] [Finite G'] {f : G → H} {g : G' → H'}
    (h : IsEAEquivOver k f g) : IsAPN f ↔ IsAPN g := h.isCCZEquivOver.isAPN_iff

end Equivalence

end Function

namespace FiniteField

/-! ### 3. Binary Weight, Univariate Representation, Algebraic Degree, and Quadratic APN -/

section BinaryWeight

/-- The binary (Hamming) weight of `n : ℕ`, defined as `n.bitIndices.length`. -/
def binaryWeight (n : ℕ) : ℕ := n.bitIndices.length

theorem binaryWeight_def (n : ℕ) : binaryWeight n = n.bitIndices.length := rfl

@[simp, grind =] theorem binaryWeight_zero : binaryWeight 0 = 0 := by simp [binaryWeight]

@[simp, grind =] theorem binaryWeight_one : binaryWeight 1 = 1 := by simp [binaryWeight]

@[simp, grind =] theorem binaryWeight_two_mul (n : ℕ) :
    binaryWeight (2 * n) = binaryWeight n := by simp [binaryWeight]

@[simp, grind =] theorem binaryWeight_two_mul_add_one (n : ℕ) :
    binaryWeight (2 * n + 1) = binaryWeight n + 1 := by simp [binaryWeight]

@[simp, grind =] theorem binaryWeight_two_pow (k : ℕ) :
    binaryWeight (2 ^ k) = 1 := by simp [binaryWeight]

@[simp, grind =] theorem binaryWeight_mul_two_pow (n k : ℕ) :
    binaryWeight (n * 2 ^ k) = binaryWeight n := by
  rw [binaryWeight_def, mul_comm, Nat.bitIndices_two_pow_mul, List.length_map, ← binaryWeight_def]

theorem binaryWeight_two_pow_mul (k n : ℕ) : binaryWeight (2 ^ k * n) = binaryWeight n := by
  rw [mul_comm, binaryWeight_mul_two_pow]

/-- For `0 < k`, `2 ^ k + 1` has binary weight `2`. -/
theorem binaryWeight_two_pow_add_one {k : ℕ} (hk : 0 < k) : binaryWeight (2 ^ k + 1) = 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [pow_succ', binaryWeight_two_mul_add_one, binaryWeight_two_pow]

theorem binaryWeight_two_pow_add_one_le (k : ℕ) : binaryWeight (2 ^ k + 1) ≤ 2 := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [pow_zero, show (1 : ℕ) + 1 = 2 * 1 by rfl, binaryWeight_two_mul, binaryWeight_one]; omega
  · exact (binaryWeight_two_pow_add_one (Nat.pos_of_ne_zero hk)).le

/-- For distinct `i ≠ j`, `2 ^ i + 2 ^ j` has binary weight `2`. -/
theorem binaryWeight_two_pow_add_two_pow {i j : ℕ} (hij : i ≠ j) :
    binaryWeight (2 ^ i + 2 ^ j) = 2 := by
  have hlt : ∀ {a b : ℕ}, a < b → binaryWeight (2 ^ a + 2 ^ b) = 2 := fun {a b} hab ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
    rw [add_assoc, pow_add, ← mul_one_add (2 ^ a), add_comm 1, binaryWeight_two_pow_mul]
    exact binaryWeight_two_pow_add_one (Nat.succ_pos d)
  rcases lt_trichotomy i j with h | rfl | h
  · exact hlt h
  · exact absurd rfl hij
  · rw [add_comm]; exact hlt h

theorem binaryWeight_two_pow_add_two_pow_le (i j : ℕ) : binaryWeight (2 ^ i + 2 ^ j) ≤ 2 := by
  by_cases hij : i = j
  · subst hij; rw [← two_mul, binaryWeight_two_mul, binaryWeight_two_pow]; omega
  · exact (binaryWeight_two_pow_add_two_pow hij).le

@[simp] theorem binaryWeight_eq_zero_iff {n : ℕ} : binaryWeight n = 0 ↔ n = 0 :=
  ⟨fun h ↦ by
    rw [binaryWeight_def, List.length_eq_zero_iff] at h
    have := Nat.sum_map_two_pow_bitIndices n; rw [h] at this; exact this.symm,
   fun h ↦ h ▸ binaryWeight_zero⟩

theorem binaryWeight_eq_one_iff {n : ℕ} : binaryWeight n = 1 ↔ ∃ i : ℕ, n = 2 ^ i := by
  refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ binaryWeight_two_pow i⟩
  rw [binaryWeight_def, List.length_eq_one_iff] at h; rcases h with ⟨i, hi⟩
  have := Nat.sum_map_two_pow_bitIndices n; rw [hi] at this; exact ⟨i, by simpa using this.symm⟩

theorem binaryWeight_eq_two_iff {n : ℕ} :
    binaryWeight n = 2 ↔ ∃ i j : ℕ, i < j ∧ n = 2 ^ i + 2 ^ j := by
  refine ⟨fun h ↦ ?_, fun ⟨i, j, hij, hn⟩ ↦ hn ▸ binaryWeight_two_pow_add_two_pow hij.ne⟩
  rw [binaryWeight_def, List.length_eq_two] at h; rcases h with ⟨i, j, hij⟩
  have hs := (Nat.bitIndices_sorted (n := n)).pairwise; rw [hij, List.pairwise_pair] at hs
  have hsum := Nat.sum_map_two_pow_bitIndices n; rw [hij] at hsum
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
  exact ⟨i, j, hs, hsum.symm⟩

theorem binaryWeight_le_two_iff {n : ℕ} : binaryWeight n ≤ 2 ↔
    n = 0 ∨ (∃ i : ℕ, n = 2 ^ i) ∨ (∃ i j : ℕ, i < j ∧ n = 2 ^ i + 2 ^ j) := by
  constructor
  · intro h; interval_cases hbw : binaryWeight n
    · exact Or.inl (binaryWeight_eq_zero_iff.mp hbw)
    · exact Or.inr (Or.inl (binaryWeight_eq_one_iff.mp hbw))
    · exact Or.inr (Or.inr (binaryWeight_eq_two_iff.mp hbw))
  · rintro (rfl | ⟨i, rfl⟩ | ⟨i, j, _, rfl⟩) <;> simp [binaryWeight_two_pow_add_two_pow_le]

private lemma binaryWeight_two_pow_add_of_lt {k m : ℕ} (hm : m < 2 ^ k) :
    binaryWeight (2 ^ k + m) = binaryWeight m + 1 := by
  induction k generalizing m with
  | zero =>
    obtain rfl : m = 0 := by omega
    simp
  | succ k ih =>
    have hdiv_lt : m / 2 < 2 ^ k := by rw [pow_succ'] at hm; omega
    rcases Nat.mod_two_eq_zero_or_one m with hm2 | hm2
    · rw [show m = 2 * (m / 2) by omega, pow_succ', ← mul_add, binaryWeight_two_mul,
        binaryWeight_two_mul]; exact ih hdiv_lt
    · rw [show m = 2 * (m / 2) + 1 by omega, pow_succ', ← add_assoc, ← mul_add,
        binaryWeight_two_mul_add_one, binaryWeight_two_mul_add_one, ih hdiv_lt]

private def frobeniusShift (n i : ℕ) : ℕ := if 2 * i < 2 ^ n then 2 * i else 2 * i - 2 ^ n + 1

private lemma frobeniusShift_lt {n i : ℕ} (hi : i < 2 ^ n) : frobeniusShift n i < 2 ^ n := by
  dsimp [frobeniusShift]; split_ifs with h
  · exact h
  · have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide); omega

private lemma frobeniusShift_injOn (n : ℕ) (hn : 0 < n) :
    Set.InjOn (frobeniusShift n) {i : ℕ | i < 2 ^ n} := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  intro i hi j hj hij; dsimp [frobeniusShift] at hij; rw [pow_succ'] at hi hj hij
  split_ifs at hij with h1 h2 h2 <;> omega

private lemma binaryWeight_frobeniusShift {n i : ℕ} (hi : i < 2 ^ n) :
    binaryWeight (frobeniusShift n i) = binaryWeight i := by
  dsimp [frobeniusShift]; split_ifs with h
  · exact binaryWeight_two_mul i
  · have hn : 1 ≤ n := by
      by_contra hn0; have h0 : n = 0 := by omega
      subst h0; omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
    have hge : 2 ^ m ≤ i := by rw [hpow] at h; omega
    have hsub_lt : i - 2 ^ m < 2 ^ m := by rw [hpow] at hi; omega
    rw [show 2 * i - 2 ^ (m + 1) + 1 = 2 * (i - 2 ^ m) + 1 by rw [hpow]; omega,
      binaryWeight_two_mul_add_one]
    conv_rhs => rw [(Nat.add_sub_cancel' hge).symm, binaryWeight_two_pow_add_of_lt hsub_lt]

end BinaryWeight

section UnivariatePoly
variable {F : Type*} [Field F] [Finite F]

/-- The canonical univariate polynomial of degree `< |F|` representing `f : F → F`. -/
noncomputable def univariatePoly (f : F → F) : F[X] :=
  let _ := Fintype.ofFinite F; let _ := Classical.decEq F; Lagrange.interpolate univ id f

theorem univariatePoly_def {K : Type*} [Field K] [Fintype K] [DecidableEq K] (f : K → K) :
    univariatePoly f = Lagrange.interpolate univ id f := by unfold univariatePoly; congr!

@[simp, grind =] theorem eval_univariatePoly (f : F → F) (x : F) :
    (univariatePoly f).eval x = f x := by
  classical
  have : Fintype F := Fintype.ofFinite F; rw [univariatePoly_def]
  exact Lagrange.eval_interpolate_at_node f Function.injective_id.injOn (mem_univ x)

theorem degree_univariatePoly_lt (f : F → F) : (univariatePoly f).degree < Nat.card F := by
  classical
  have : Fintype F := Fintype.ofFinite F
  rw [univariatePoly_def, Nat.card_eq_fintype_card, ← card_univ]
  exact Lagrange.degree_interpolate_lt f Function.injective_id.injOn

/-- The natural degree of `FiniteField.univariatePoly f` is strictly less than `Nat.card F`. -/
theorem natDegree_univariatePoly_lt (f : F → F) : (univariatePoly f).natDegree < Nat.card F := by
  by_cases h0 : univariatePoly f = 0
  · rw [h0, natDegree_zero]; exact Nat.card_pos
  · exact Nat.cast_lt.mp ((degree_eq_natDegree h0).symm ▸ degree_univariatePoly_lt f)

theorem eq_univariatePoly_of_natDegree_lt {p : F[X]} {f : F → F}
    (hp : p.natDegree < Nat.card F) (heval : ∀ x : F, p.eval x = f x) : p = univariatePoly f := by
  classical
  have : Fintype F := Fintype.ofFinite F; rw [univariatePoly_def]
  have hdeg : p.degree < #(univ : Finset F) := by
    rw [card_univ, ← Nat.card_eq_fintype_card]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hp)
  exact Lagrange.eq_interpolate_of_eval_eq f Function.injective_id.injOn hdeg fun x _ ↦ heval x

theorem univariatePoly_eq_iff {p : F[X]} {f : F → F} :
    p = univariatePoly f ↔ p.natDegree < Nat.card F ∧ ∀ x : F, p.eval x = f x :=
  ⟨fun h ↦ h ▸ ⟨natDegree_univariatePoly_lt f, eval_univariatePoly f⟩,
   fun ⟨hp, hev⟩ ↦ eq_univariatePoly_of_natDegree_lt hp hev⟩

@[simp] theorem univariatePoly_inj {f g : F → F} : univariatePoly f = univariatePoly g ↔ f = g :=
  ⟨fun h ↦ funext fun x ↦ by rw [← eval_univariatePoly f x, h, eval_univariatePoly],
   congrArg univariatePoly⟩

@[simp] theorem univariatePoly_const (c : F) : univariatePoly (fun _ : F ↦ c) = C c :=
  (eq_univariatePoly_of_natDegree_lt ((natDegree_C c).symm ▸ Nat.card_pos) fun _ ↦ eval_C).symm

theorem univariatePoly_zero : univariatePoly (0 : F → F) = 0 := by
  rw [show (0 : F → F) = fun _ ↦ 0 from rfl, univariatePoly_const, C_0]

/-- `FiniteField.univariatePoly` is additive. -/
theorem univariatePoly_add (f g : F → F) :
    univariatePoly (f + g) = univariatePoly f + univariatePoly g :=
  (eq_univariatePoly_of_natDegree_lt ((natDegree_add_le _ _).trans_lt
    (max_lt (natDegree_univariatePoly_lt f) (natDegree_univariatePoly_lt g)))
    fun x ↦ by simp).symm

/-- `FiniteField.univariatePoly` commutes with scalar multiplication. -/
theorem univariatePoly_smul (c : F) (f : F → F) :
    univariatePoly (c • f) = c • univariatePoly f :=
  (eq_univariatePoly_of_natDegree_lt ((natDegree_smul_le c _).trans_lt
    (natDegree_univariatePoly_lt f)) fun x ↦ by simp).symm

/-- For `i < Nat.card F`, the univariate representation of `x ↦ c * x ^ i` is `C c * X ^ i`. -/
theorem univariatePoly_monomial_pow (c : F) {i : ℕ} (hi : i < Nat.card F) :
    univariatePoly (fun x : F ↦ c * x ^ i) = C c * X ^ i :=
  (eq_univariatePoly_of_natDegree_lt ((natDegree_C_mul_X_pow_le c i).trans_lt hi)
    fun x ↦ by simp).symm

theorem univariatePoly_eval (p : F[X]) :
    univariatePoly (fun x : F ↦ p.eval x) = p %ₘ (X ^ Nat.card F - X) := by
  have : Fintype F := Fintype.ofFinite F
  have hmod := (FiniteField.eval_eq_iff_modByMonic_eq).mp
    (eval_univariatePoly (fun y : F ↦ p.eval y))
  have hdeg : (univariatePoly (fun y : F ↦ p.eval y)).degree <
      (X ^ Fintype.card F - X : F[X]).degree := by
    rw [degree_X_pow_sub_X Fintype.one_lt_card, ← Nat.card_eq_fintype_card]
    exact degree_univariatePoly_lt _
  rw [(modByMonic_eq_self_iff (monic_X_pow_sub (by simp [Fintype.one_lt_card]))).mpr hdeg] at hmod
  simpa only [Nat.card_eq_fintype_card] using hmod
end UnivariatePoly

section AlgebraicDegree
variable {F : Type*} [Field F] [Finite F]

/-- The algebraic degree of `f : F → F`: maximum binary weight of nonzero terms in
`FiniteField.univariatePoly f`. -/
noncomputable def algebraicDegree (f : F → F) : ℕ := (univariatePoly f).support.sup binaryWeight

theorem algebraicDegree_def (f : F → F) :
    algebraicDegree f = (univariatePoly f).support.sup binaryWeight := rfl

theorem algebraicDegree_le_iff {f : F → F} {d : ℕ} :
    algebraicDegree f ≤ d ↔ ∀ i ∈ (univariatePoly f).support, binaryWeight i ≤ d := by
  rw [algebraicDegree_def, Finset.sup_le_iff]

@[simp] theorem algebraicDegree_const (c : F) : algebraicDegree (fun _ : F ↦ c) = 0 := by
  rw [algebraicDegree_def, univariatePoly_const]; by_cases hc : c = 0 <;> simp [hc]

/-- The zero function has algebraic degree `0`. -/
theorem algebraicDegree_zero : algebraicDegree (0 : F → F) = 0 := by
  rw [show (0 : F → F) = fun _ ↦ 0 from rfl, algebraicDegree_const]

/-- Subadditivity of algebraic degree under pointwise addition. -/
theorem algebraicDegree_add_le (f g : F → F) :
    algebraicDegree (f + g) ≤ max (algebraicDegree f) (algebraicDegree g) := by
  rw [algebraicDegree_def, univariatePoly_add]; exact (sup_mono support_add).trans sup_union.le

/-- Scalar multiplication does not increase algebraic degree. -/
theorem algebraicDegree_smul_le (c : F) (f : F → F) :
    algebraicDegree (c • f) ≤ algebraicDegree f := by
  rw [algebraicDegree_def, univariatePoly_smul]; exact sup_mono (support_smul c _)

/-- For `i < Nat.card F`, `x ↦ c * x ^ i` has algebraic degree at most `binaryWeight i`. -/
theorem algebraicDegree_monomial_le (c : F) {i : ℕ} (hi : i < Nat.card F) :
    algebraicDegree (fun x : F ↦ c * x ^ i) ≤ binaryWeight i := by
  rw [algebraicDegree_def, univariatePoly_monomial_pow c hi]
  exact (sup_mono (support_C_mul_X_pow_subset i c)).trans (by simp)

theorem algebraicDegree_monomial_eq {c : F} (hc : c ≠ 0) {i : ℕ} (hi : i < Nat.card F) :
    algebraicDegree (fun x : F ↦ c * x ^ i) = binaryWeight i := by
  rw [algebraicDegree_def, univariatePoly_monomial_pow c hi, support_C_mul_X_pow i hc]
  exact sup_singleton

private lemma card_eq_two_pow_of_charTwo {K : Type*} [Field K] [Finite K] [CharP K 2] :
    ∃ n : ℕ, 0 < n ∧ Nat.card K = 2 ^ n := by
  have : Fintype K := Fintype.ofFinite K; obtain ⟨⟨n, hn⟩, _, hc⟩ := FiniteField.card K 2
  exact ⟨n, hn, Nat.card_eq_fintype_card.trans hc⟩

private lemma support_sum_C_mul_X_pow {R : Type*} [Semiring R] {s : Finset ℕ}
    {c : ℕ → R} {k : ℕ → ℕ} (hk : Set.InjOn k s) (hc : ∀ i ∈ s, c i ≠ 0) :
    (∑ i ∈ s, C (c i) * X ^ k i).support = s.image k := by
  classical
  ext j; simp only [mem_support_iff, finsetSum_coeff, coeff_C_mul_X_pow, mem_image]
  refine ⟨fun h ↦ ?_, fun ⟨i, hi, hij⟩ ↦ ?_⟩
  · obtain ⟨i, hi, hij⟩ := exists_ne_zero_of_sum_ne_zero h
    exact ⟨i, hi, (ite_ne_right_iff.mp hij).1.symm⟩
  · rw [← hij, sum_eq_single_of_mem i hi (fun m hm hmi ↦
      ite_eq_right fun hkm ↦ hmi (hk hm hi hkm.symm)), ite_eq_left rfl]; exact hc i hi

private lemma pow_two_pow_eq_frobeniusShift {K : Type*} [Field K] [Finite K]
    {n i : ℕ} (hcard : Nat.card K = 2 ^ n) (x : K) : (x ^ 2) ^ i = x ^ frobeniusShift n i := by
  have hpowK : x ^ 2 ^ n = x := by
    have : Fintype K := Fintype.ofFinite K
    rw [← hcard, Nat.card_eq_fintype_card]; exact FiniteField.pow_card x
  dsimp [frobeniusShift]; split_ifs with h
  · rw [← pow_mul]
  · rw [← pow_mul]; conv_lhs =>
      rw [← Nat.add_sub_cancel' (Nat.le_of_not_lt h), pow_add, hpowK, mul_comm, ← pow_succ]

private lemma algebraicDegree_frobenius_sum [CharP F 2] (f g : F → F) (c : ℕ → F)
    (hc : ∀ i ∈ (univariatePoly f).support, c i ≠ 0)
    (hg : ∀ x : F, g x = ∑ i ∈ (univariatePoly f).support, c i * (x ^ 2) ^ i) :
    algebraicDegree g = algebraicDegree f := by
  classical
  obtain ⟨n, hn, hcard⟩ := card_eq_two_pow_of_charTwo (K := F); let p := univariatePoly f
  have hsupp_lt : ∀ i ∈ p.support, i < 2 ^ n := fun i hi ↦
    hcard ▸ (le_natDegree_of_mem_supp i hi).trans_lt (natDegree_univariatePoly_lt f)
  let q : F[X] := ∑ i ∈ p.support, C (c i) * X ^ frobeniusShift n i
  have hq_deg : q.natDegree < Nat.card F := by
    rw [hcard]; have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    have hle : q.natDegree ≤ 2 ^ n - 1 := natDegree_sum_le_of_forall_le _ _ fun i hi ↦
      (natDegree_C_mul_X_pow_le _ _).trans
        (Nat.le_sub_one_of_lt (frobeniusShift_lt (hsupp_lt i hi)))
    omega
  have hq_eval : ∀ x : F, q.eval x = g x := fun x ↦ by
    simp only [q, eval_finsetSum, eval_mul, eval_C, eval_X_pow]
    rw [hg x]; exact sum_congr rfl fun i _ ↦ by rw [pow_two_pow_eq_frobeniusShift hcard x]
  have hq_eq : q = univariatePoly g := eq_univariatePoly_of_natDegree_lt hq_deg hq_eval
  have hq_supp : q.support = p.support.image (frobeniusShift n) :=
    support_sum_C_mul_X_pow ((frobeniusShift_injOn n hn).mono fun i hi ↦ hsupp_lt i hi) hc
  rw [algebraicDegree_def, ← hq_eq, hq_supp, sup_image]
  exact sup_congr rfl fun i hi ↦ binaryWeight_frobeniusShift (hsupp_lt i hi)

/-- In characteristic `2`, precomposing with `x ↦ x ^ 2` preserves algebraic degree. -/
theorem algebraicDegree_comp_pow_two [CharP F 2] (f : F → F) :
    algebraicDegree (fun x : F ↦ f (x ^ 2)) = algebraicDegree f :=
  algebraicDegree_frobenius_sum f (fun x ↦ f (x ^ 2)) (univariatePoly f).coeff
    (fun _ hi ↦ mem_support_iff.mp hi) fun x ↦ by
    rw [← eval_univariatePoly f (x ^ 2)]
    conv_lhs => rw [(univariatePoly f).as_sum_support_C_mul_X_pow]
    simp [eval_finsetSum]

/-- In characteristic `2`, postcomposing with `x ↦ x ^ 2` preserves algebraic degree. -/
theorem algebraicDegree_pow_two_comp [CharP F 2] (f : F → F) :
    algebraicDegree (fun x : F ↦ (f x) ^ 2) = algebraicDegree f :=
  algebraicDegree_frobenius_sum f (fun x ↦ (f x) ^ 2) (fun i ↦ (univariatePoly f).coeff i ^ 2)
    (fun _ hi ↦ pow_ne_zero 2 (mem_support_iff.mp hi)) fun x ↦ by
    rw [← eval_univariatePoly f x]
    conv_lhs => arg 1; rw [(univariatePoly f).as_sum_support_C_mul_X_pow]
    simp only [eval_finsetSum, eval_mul, eval_C, eval_X_pow, CharTwo.sum_sq]
    exact sum_congr rfl fun i _ ↦ by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm i 2]

/-- In characteristic `2`, precomposing with `x ↦ x ^ 2 ^ k` preserves algebraic degree. -/
theorem algebraicDegree_comp_pow_two_pow [CharP F 2] (k : ℕ) (f : F → F) :
    algebraicDegree (fun x : F ↦ f (x ^ 2 ^ k)) = algebraicDegree f := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    have heq : (fun x : F ↦ f (x ^ 2 ^ (k + 1))) = fun x : F ↦ (fun y ↦ f (y ^ 2)) (x ^ 2 ^ k) :=
      funext fun x ↦ by rw [pow_succ', mul_comm 2, pow_mul]
    rw [heq, ih (fun y ↦ f (y ^ 2)), algebraicDegree_comp_pow_two]

/-- In characteristic `2`, `x ↦ c * x ^ (2 ^ k * i)` has the same algebraic degree as
`x ↦ c * x ^ i`. -/
theorem algebraicDegree_pow_two_pow_mul [CharP F 2] (c : F) (k i : ℕ) :
    algebraicDegree (fun x : F ↦ c * x ^ (2 ^ k * i)) =
      algebraicDegree (fun x : F ↦ c * x ^ i) := by
  have heq : (fun x : F ↦ c * x ^ (2 ^ k * i)) = fun x : F ↦ (fun y : F ↦ c * y ^ i) (x ^ 2 ^ k) :=
    funext fun x ↦ by rw [pow_mul]
  rw [heq]; exact algebraicDegree_comp_pow_two_pow k (fun y : F ↦ c * y ^ i)

/-- `f : F → F` is quadratic if `algebraicDegree f = 2`. -/
def IsQuadratic (f : F → F) : Prop := algebraicDegree f = 2

theorem isQuadratic_def (f : F → F) : IsQuadratic f = (algebraicDegree f = 2) := rfl

@[simp, grind =] theorem isQuadratic_iff {f : F → F} :
    IsQuadratic f ↔ algebraicDegree f = 2 := Iff.rfl
end AlgebraicDegree

section QuadraticAPN

/-- Linearized quadratic difference `Δ_{d,f}(x) = f (d * x) + f (d * x + d) + f d`. -/
def quadDelta {F : Type*} [Add F] [Mul F] (f : F → F) (d x : F) : F :=
  f (d * x) + f (d * x + d) + f d

theorem quadDelta_def {F : Type*} [Add F] [Mul F] (f : F → F) (d : F) :
    quadDelta f d = fun x ↦ f (d * x) + f (d * x + d) + f d := rfl

@[simp, grind =] theorem quadDelta_apply {F : Type*} [Add F] [Mul F] (f : F → F) (d x : F) :
    quadDelta f d x = f (d * x) + f (d * x + d) + f d := rfl

/-- When `f 0 = 0` in characteristic `2`, `quadDelta f d 0 = 0`. -/
theorem quadDelta_zero {F : Type*} [NonAssocRing F] [CharP F 2] {f : F → F}
    (hf0 : f 0 = 0) (d : F) : quadDelta f d 0 = 0 := by
  simp [quadDelta_apply, hf0, CharTwo.add_self_eq_zero]

/-- When `f 0 = 0` in characteristic `2`, `quadDelta f d 1 = 0`. -/
theorem quadDelta_one {F : Type*} [NonAssocRing F] [CharP F 2] {f : F → F}
    (hf0 : f 0 = 0) (d : F) : quadDelta f d 1 = 0 := by
  simp [quadDelta_apply, hf0, CharTwo.add_self_eq_zero]

private lemma add_pow_two_pow {R : Type*} [CommSemiring R] [CharP R 2] (a : ℕ) (x y : R) :
    (x + y) ^ 2 ^ a = x ^ 2 ^ a + y ^ 2 ^ a := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, CharTwo.add_sq]

private lemma quadDelta_monomial_two_pow {F : Type*} [CommRing F] [CharP F 2]
    (c d x : F) (a : ℕ) : quadDelta (fun w : F ↦ c * w ^ 2 ^ a) d x = 0 := by
  simp only [quadDelta_apply, add_pow_two_pow, mul_add]
  rw [show c * (d * x) ^ 2 ^ a + (c * (d * x) ^ 2 ^ a + c * d ^ 2 ^ a) + c * d ^ 2 ^ a =
      (c * (d * x) ^ 2 ^ a + c * (d * x) ^ 2 ^ a) + (c * d ^ 2 ^ a + c * d ^ 2 ^ a) by abel,
    CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]

private lemma quadDelta_monomial_two_pow_add_two_pow {F : Type*} [CommRing F] [CharP F 2]
    (c d x : F) (a b : ℕ) : quadDelta (fun w : F ↦ c * w ^ (2 ^ a + 2 ^ b)) d x =
      c * d ^ (2 ^ a + 2 ^ b) * (x ^ 2 ^ a + x ^ 2 ^ b) := by
  simp only [quadDelta_apply, pow_add, mul_pow, add_pow_two_pow]; rw [← sub_eq_zero]
  calc c * (d ^ 2 ^ a * x ^ 2 ^ a * (d ^ 2 ^ b * x ^ 2 ^ b)) +
        c * ((d ^ 2 ^ a * x ^ 2 ^ a + d ^ 2 ^ a) * (d ^ 2 ^ b * x ^ 2 ^ b + d ^ 2 ^ b)) +
        c * (d ^ 2 ^ a * d ^ 2 ^ b) - c * (d ^ 2 ^ a * d ^ 2 ^ b) * (x ^ 2 ^ a + x ^ 2 ^ b)
      = (2 : F) * (c * d ^ 2 ^ a * d ^ 2 ^ b * (x ^ 2 ^ a * x ^ 2 ^ b + 1)) := by ring
    _ = 0 := by rw [CharTwo.two_eq_zero, zero_mul]

/-- Over a finite field `F` of characteristic `2`, if `algebraicDegree f ≤ 2` and `f 0 = 0`,
then `x ↦ quadDelta f d x` is additive for every `d : F`. -/
theorem quadDelta_add {F : Type*} [Field F] [Finite F] [CharP F 2] {f : F → F}
    (hfdeg : algebraicDegree f ≤ 2) (hf0 : f 0 = 0) (d x y : F) :
    quadDelta f d (x + y) = quadDelta f d x + quadDelta f d y := by
  let p := univariatePoly f
  have h0 : 0 ∉ p.support := by
    simpa [p, mem_support_iff, coeff_zero_eq_eval_zero] using (eval_univariatePoly f 0).trans hf0
  have hf_eq : ∀ z : F, f z = ∑ i ∈ p.support, p.coeff i * z ^ i := fun z ↦ by
    rw [← eval_univariatePoly f z]; conv_lhs => rw [(univariatePoly f).as_sum_support_C_mul_X_pow]
    simp only [eval_finsetSum, eval_mul, eval_C, eval_X_pow]; rfl
  have hqd : ∀ z : F, quadDelta f d z =
      ∑ i ∈ p.support, quadDelta (fun w : F ↦ p.coeff i * w ^ i) d z := fun z ↦ by
    simp only [quadDelta_apply, hf_eq, ← sum_add_distrib]
  rw [hqd (x + y), hqd x, hqd y, ← sum_add_distrib]
  refine sum_congr rfl fun i hi ↦ ?_
  rcases binaryWeight_le_two_iff.mp (algebraicDegree_le_iff.mp hfdeg i hi) with
    rfl | ⟨a, rfl⟩ | ⟨a, b, _, rfl⟩
  · exact absurd hi h0
  · simp only [quadDelta_monomial_two_pow, add_zero]
  · simp only [quadDelta_monomial_two_pow_add_two_pow, add_pow_two_pow]; ring

/-- **Quadratic APN criterion**: over a finite field `F` of characteristic `2`, a function `f` with
`algebraicDegree f ≤ 2` and `f 0 = 0` is APN iff `quadDelta f d x = 0 → x = 0 ∨ x = 1`
for every `d ≠ 0`. -/
theorem isAPN_iff_quadDelta_eq_zero {F : Type*} [Field F] [Finite F] [CharP F 2]
    {f : F → F} (hfdeg : algebraicDegree f ≤ 2) (hf0 : f 0 = 0) :
    Function.IsAPN f ↔ ∀ d : F, d ≠ 0 → ∀ x : F, quadDelta f d x = 0 → x = 0 ∨ x = 1 := by
  have hqd_deriv : ∀ d x : F, quadDelta f d x =
      Function.addDeriv f d (d * x) + Function.addDeriv f d 0 := fun d x ↦ by
    rw [quadDelta_apply, Function.addDeriv_eq_add_charTwo, Function.addDeriv_eq_add_charTwo,
      zero_add, hf0, add_zero, add_comm (f (d * x + d)) (f (d * x))]
  rw [Function.isAPN_iff_addDeriv_eq_iff CharTwo.add_self_eq_zero CharTwo.add_self_eq_zero]
  refine ⟨fun h d hd x hx ↦ ?_, fun h a ha u v ↦ ⟨fun huv ↦ ?_, ?_⟩⟩
  · have heq : Function.addDeriv f d (d * x) = Function.addDeriv f d 0 := by
      rw [← CharTwo.add_eq_zero, ← hqd_deriv d x, hx]
    rcases (h d hd (d * x) 0).mp heq with h0 | h1
    · exact Or.inl (mul_eq_zero.mp h0.symm |>.resolve_left hd)
    · exact Or.inr (mul_left_cancel₀ hd
        (by simpa using CharTwo.add_eq_zero.mp (by simpa using h1.symm)))
  · let x₁ := a⁻¹ * u; let x₂ := a⁻¹ * v
    have hu : a * x₁ = u := mul_inv_cancel_left₀ ha u
    have hv : a * x₂ = v := mul_inv_cancel_left₀ ha v
    have hqd0 : quadDelta f a (x₁ + x₂) = 0 := by
      rw [quadDelta_add hfdeg hf0, hqd_deriv a x₁, hqd_deriv a x₂, hu, hv, huv,
        CharTwo.add_self_eq_zero]
    rcases h a ha (x₁ + x₂) hqd0 with h0 | h1
    · exact Or.inl (by rw [← hu, ← hv, (CharTwo.add_eq_zero.mp h0).symm])
    · have hx12 : x₂ = x₁ + 1 := by
        rw [← CharTwo.add_eq_zero, ← add_assoc, add_comm x₂ x₁, h1, CharTwo.add_self_eq_zero]
      exact Or.inr (by rw [← hu, ← hv, hx12, mul_add, mul_one])
  · rintro (rfl | rfl)
    · exact rfl
    · exact (Function.addDeriv_add_self CharTwo.add_self_eq_zero
        CharTwo.add_self_eq_zero f a u).symm
end QuadraticAPN

/-! ### 4. Concrete Witnesses on `GaloisField 2 2` -/
section Witnesses

/-- Over a finite field `F` of characteristic `2`, the cube map `x ↦ x ^ 3` is APN. -/
theorem isAPN_cube {F : Type*} [Field F] [Finite F] [CharP F 2] :
    Function.IsAPN (fun x : F ↦ x ^ 3) := by
  rw [Function.isAPN_iff_forall_diffTableCount_le_two
    CharTwo.add_self_eq_zero CharTwo.add_self_eq_zero]
  intro a ha b
  classical
  have : Fintype F := Fintype.ofFinite F; rw [Function.diffTableCount_eq_card_filter]
  let p : F[X] := C a * X ^ 2 + C (a ^ 2) * X + C (a ^ 3 + b)
  have hp_coeff2 : p.coeff 2 = a := by
    simp only [p, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  have hp0 : p ≠ 0 := fun h ↦ ha (by rw [← hp_coeff2, h, coeff_zero])
  have hp_deg : p.natDegree ≤ 2 := (natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le (natDegree_C_mul_X_pow_le a 2)
      (by rw [← pow_one (X : F[X])]
          exact (natDegree_C_mul_X_pow_le _ 1).trans (Nat.le_succ 1))))
    (by rw [natDegree_C]; exact Nat.zero_le 2))
  have hsub : (univ.filter fun x : F ↦ Function.addDeriv (fun y : F ↦ y ^ 3) a x = b) ⊆
      p.roots.toFinset := fun x hx ↦ by
    rw [mem_filter] at hx; simp only [Multiset.mem_toFinset, mem_roots hp0, IsRoot.def]
    have hder := hx.2; rw [Function.addDeriv_eq_add_charTwo] at hder
    have hexp : (x + a) ^ 3 + x ^ 3 = a * x ^ 2 + a ^ 2 * x + a ^ 3 := by
      rw [show (x + a) ^ 3 + x ^ 3 = 2 * x ^ 3 + 3 * a * x ^ 2 + 3 * a ^ 2 * x + a ^ 3 by ring,
        show (3 : F) = 2 + 1 by norm_num, CharTwo.two_eq_zero]; ring
    rw [← CharTwo.add_eq_zero, hexp, add_assoc] at hder; simpa [p] using hder
  exact (card_le_card hsub).trans
    ((Multiset.toFinset_card_le _).trans ((card_roots' p).trans hp_deg))

/-- On `GaloisField 2 2` (`𝔽₄`), the cube map `x ↦ x ^ 3` is APN. -/
theorem isAPN_cube_galoisField_two_two : Function.IsAPN (fun x : GaloisField 2 2 ↦ x ^ 3) :=
  isAPN_cube

/-- Over any finite field `F` of characteristic `2` with `2 < |F|`, `x ↦ x ^ 2` is not APN. -/
theorem not_isAPN_sq {F : Type*} [Field F] [Finite F] [CharP F 2]
    (hF : 2 < Nat.card F) : ¬ Function.IsAPN (fun x : F ↦ x ^ 2) := by
  intro h; rw [Function.isAPN_iff, Function.isDiffUniform_iff] at h
  have hderiv : ∀ x : F, Function.addDeriv (fun y : F ↦ y ^ 2) 1 x = 1 := fun x ↦ by
    rw [Function.addDeriv_eq_add_charTwo, CharTwo.add_sq, one_pow, add_comm (x ^ 2) 1,
      add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have hcount : Function.diffTableCount (fun y : F ↦ y ^ 2) 1 1 = Nat.card F :=
    Nat.card_congr ⟨Subtype.val, fun x ↦ ⟨x, hderiv x⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
  have hle := Function.le_differentialUniformity (fun y : F ↦ y ^ 2) one_ne_zero 1
  rw [hcount, h.2] at hle; omega

/-- On `GaloisField 2 2` (`𝔽₄`), the Frobenius map `x ↦ x ^ 2` is not APN. -/
theorem not_isAPN_sq_galoisField_two_two : ¬ Function.IsAPN (fun x : GaloisField 2 2 ↦ x ^ 2) :=
  not_isAPN_sq (by rw [GaloisField.card 2 2 two_ne_zero]; decide)

/-- On `GaloisField 2 2` (`𝔽₄`), `x ↦ x ^ 3` is quadratic (`algebraicDegree = 2`). -/
theorem isQuadratic_cube_galoisField_two_two : IsQuadratic (fun x : GaloisField 2 2 ↦ x ^ 3) := by
  rw [isQuadratic_iff]
  have hdeg := algebraicDegree_monomial_eq (one_ne_zero : (1 : GaloisField 2 2) ≠ 0) (i := 3)
    (by rw [GaloisField.card 2 2 two_ne_zero]; decide)
  simpa using hdeg.trans (by decide : binaryWeight 3 = 2)

/-- On `GaloisField 2 2` (`𝔽₄`), `x ↦ x ^ 2` is not quadratic. -/
theorem not_isQuadratic_sq_galoisField_two_two :
    ¬ IsQuadratic (fun x : GaloisField 2 2 ↦ x ^ 2) := by
  rw [isQuadratic_iff]
  have hdeg := algebraicDegree_monomial_eq (one_ne_zero : (1 : GaloisField 2 2) ≠ 0) (i := 2)
    (by rw [GaloisField.card 2 2 two_ne_zero]; decide)
  have hbw : binaryWeight 2 = 1 := by simpa using binaryWeight_two_pow 1
  simp_rw [one_mul] at hdeg; rw [hdeg, hbw]; decide
end Witnesses

end FiniteField
