module

public import Mathlib.FieldTheory.Finite.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Multiplicative $c$-Differential Uniformity over Finite Fields

For a function $f : F \to F$ on a finite field $F$ and elements $a, b, c \in F$, the
multiplicative $c$-derivative of $f$ with respect to $a$ is ${}_c D_a f(x) = f(x + a) - c f(x)$,
and the $c$-differential entry ${}_c \Delta_f(a, b) = \#\{x \in F : f(x + a) - c f(x) = b\}$
counts preimages of $b$ under ${}_c D_a f$. The $c$-differential uniformity of $f$ is
${}_c \Delta_f = \max \{ {}_c \Delta_f(a, b) : a, b \in F,\; a \ne 0 \text{ if } c = 1 \}$, which
specializes at $c = 1$ to classical differential uniformity.

## Main declarations

* `PaperLib.FiniteField.cDiffDeriv`, `PaperLib.FiniteField.cDiffCount`,
  `PaperLib.FiniteField.cDiffMaxOne`, `PaperLib.FiniteField.cDiffUniformity`: multiplicative
  $c$-derivative, $c$-differential multiplicity, unit-shift maximum ${}_c \Delta_f(1, \cdot)$,
  and $c$-differential uniformity ${}_c \Delta_f$.
* `PaperLib.FiniteField.IsDifferentiallyCUniform`, `PaperLib.FiniteField.IsPerfectCNonlinear`,
  `PaperLib.FiniteField.IsAlmostPerfectCNonlinear`: $(c, \delta)$-uniformity, perfect
  $c$-nonlinearity ($\mathrm{P}c\mathrm{N}$, ${}_c \Delta_f = 1$), and almost perfect
  $c$-nonlinearity ($\mathrm{AP}c\mathrm{N}$, ${}_c \Delta_f = 2$).
* `PaperLib.FiniteField.cDiffUniformity_le_iff`,
  `PaperLib.FiniteField.cDiffCount_le_cDiffUniformity`,
  `PaperLib.FiniteField.one_le_cDiffMaxOne`, `PaperLib.FiniteField.one_le_cDiffUniformity`,
  `PaperLib.FiniteField.cDiffCount_le_of_ringHom`: characterization, lower bounds, and subfield
  embedding monotonicity of $c$-differential counts.
* `PaperLib.FiniteField.cDiffUniformity_pow`, `PaperLib.FiniteField.cDiffUniformity_pow_le`,
  `PaperLib.FiniteField.cDiffUniformity_one_pow`: Yan--Mesnager--Zhou reduction of
  ${}_c \Delta_{x^d}$ for $c \ne 1$ to
  $\max(\max_{b \in F} {}_c \Delta_{x^d}(1, b), \gcd(d, |F| - 1))$, together with the $c = 1$
  comparison and concrete witnesses on `ZMod 3`.

## References

* Haode Yan, *On $-1$-differential uniformity of ternary APN power functions*, arXiv:2101.10543
  (2021) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace PaperLib.FiniteField

section Definitions

/-- Multiplicative $c$-derivative ${}_c D_a f(x) = f(x + a) - c f(x)$ of $f : F \to F$ with
respect to $a \in F$. -/
def cDiffDeriv {F : Type*} [Ring F] (f : F → F) (c a x : F) : F :=
  f (x + a) - c * f x

/-- Explicit unfolding of `PaperLib.FiniteField.cDiffDeriv`. -/
theorem cDiffDeriv_def {F : Type*} [Ring F] (f : F → F) (c a x : F) :
    cDiffDeriv f c a x = f (x + a) - c * f x := by rfl

/-- Evaluation of `PaperLib.FiniteField.cDiffDeriv`. -/
@[simp, grind =] theorem cDiffDeriv_apply {F : Type*} [Ring F] (f : F → F) (c a x : F) :
    cDiffDeriv f c a x = f (x + a) - c * f x := by rfl

/-- Multiplicity ${}_c \Delta_f(a, b) = \#\{x \in F : f(x + a) - c f(x) = b\}$ in a ring `F`. -/
noncomputable def cDiffCount (F : Type*) [Ring F] (f : F → F) (c a b : F) : ℕ :=
  Nat.card {x : F // f (x + a) - c * f x = b}

/-- Explicit unfolding of `PaperLib.FiniteField.cDiffCount`. -/
theorem cDiffCount_def (F : Type*) [Ring F] (f : F → F) (c a b : F) :
    cDiffCount F f c a b = Nat.card {x : F // f (x + a) - c * f x = b} := by rfl

/-- `Finset.filter` presentation of `PaperLib.FiniteField.cDiffCount` when `F` has `Fintype` and
`DecidableEq`. -/
theorem cDiffCount_eq_card_filter (F : Type*) [Ring F] [Fintype F] [DecidableEq F]
    (f : F → F) (c a b : F) :
    cDiffCount F f c a b = (Finset.univ.filter fun x : F ↦ f (x + a) - c * f x = b).card := by
  rw [cDiffCount, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Maximum of ${}_c \Delta_f(1, b)$ over $b \in F$. -/
noncomputable def cDiffMaxOne (F : Type*) [Field F] [Finite F] (f : F → F) (c : F) : ℕ := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  exact Finset.univ.sup fun b : F ↦ cDiffCount F f c 1 b

/-- `Finset.sup` presentation of `PaperLib.FiniteField.cDiffMaxOne`. -/
theorem cDiffMaxOne_def (F : Type*) [Field F] [Fintype F] (f : F → F) (c : F) :
    cDiffMaxOne F f c = Finset.univ.sup fun b : F ↦ cDiffCount F f c 1 b := by
  classical
  rw [cDiffMaxOne]
  convert rfl

/-- Multiplicative $c$-differential uniformity
${}_c \Delta_f = \max\{{}_c \Delta_f(a, b) : a, b \in F,\; a \ne 0 \text{ if } c = 1\}$. -/
noncomputable def cDiffUniformity (F : Type*) [Field F] [Finite F] (f : F → F) (c : F) : ℕ := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  exact (Finset.univ.filter fun p : F × F ↦ c = 1 → p.1 ≠ 0).sup
    fun p ↦ cDiffCount F f c p.1 p.2

/-- `Finset.sup` presentation of `PaperLib.FiniteField.cDiffUniformity`. -/
theorem cDiffUniformity_def (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (f : F → F) (c : F) :
    cDiffUniformity F f c =
      (Finset.univ.filter fun p : F × F ↦ c = 1 → p.1 ≠ 0).sup
        fun p ↦ cDiffCount F f c p.1 p.2 := by
  classical
  rw [cDiffUniformity]
  convert rfl

/-- A function $f : F \to F$ is differentially $(c, \delta)$-uniform when
${}_c \Delta_f = \delta$. -/
def IsDifferentiallyCUniform (F : Type*) [Field F] [Finite F]
    (f : F → F) (c : F) (δ : ℕ) : Prop :=
  cDiffUniformity F f c = δ

/-- Explicit unfolding of `PaperLib.FiniteField.IsDifferentiallyCUniform`. -/
theorem isDifferentiallyCUniform_def (F : Type*) [Field F] [Finite F]
    (f : F → F) (c : F) (δ : ℕ) :
    IsDifferentiallyCUniform F f c δ = (cDiffUniformity F f c = δ) := by rfl

/-- Characterization of `PaperLib.FiniteField.IsDifferentiallyCUniform`. -/
@[simp, grind =] theorem isDifferentiallyCUniform_iff (F : Type*) [Field F] [Finite F]
    (f : F → F) (c : F) (δ : ℕ) :
    IsDifferentiallyCUniform F f c δ ↔ cDiffUniformity F f c = δ := Iff.rfl

/-- A function $f : F \to F$ is perfect $c$-nonlinear ($\mathrm{P}c\mathrm{N}$) when
${}_c \Delta_f = 1$. -/
def IsPerfectCNonlinear (F : Type*) [Field F] [Finite F] (f : F → F) (c : F) : Prop :=
  cDiffUniformity F f c = 1

/-- Explicit unfolding of `PaperLib.FiniteField.IsPerfectCNonlinear`. -/
theorem isPerfectCNonlinear_def (F : Type*) [Field F] [Finite F] (f : F → F) (c : F) :
    IsPerfectCNonlinear F f c = (cDiffUniformity F f c = 1) := by rfl

/-- Characterization of `PaperLib.FiniteField.IsPerfectCNonlinear`. -/
@[simp, grind =] theorem isPerfectCNonlinear_iff (F : Type*) [Field F] [Finite F]
    (f : F → F) (c : F) :
    IsPerfectCNonlinear F f c ↔ cDiffUniformity F f c = 1 := Iff.rfl

/-- A function $f : F \to F$ is almost perfect $c$-nonlinear ($\mathrm{AP}c\mathrm{N}$) when
${}_c \Delta_f = 2$. -/
def IsAlmostPerfectCNonlinear (F : Type*) [Field F] [Finite F] (f : F → F) (c : F) : Prop :=
  cDiffUniformity F f c = 2

/-- Explicit unfolding of `PaperLib.FiniteField.IsAlmostPerfectCNonlinear`. -/
theorem isAlmostPerfectCNonlinear_def (F : Type*) [Field F] [Finite F] (f : F → F) (c : F) :
    IsAlmostPerfectCNonlinear F f c = (cDiffUniformity F f c = 2) := by rfl

/-- Characterization of `PaperLib.FiniteField.IsAlmostPerfectCNonlinear`. -/
@[simp, grind =] theorem isAlmostPerfectCNonlinear_iff (F : Type*) [Field F] [Finite F]
    (f : F → F) (c : F) :
    IsAlmostPerfectCNonlinear F f c ↔ cDiffUniformity F f c = 2 := Iff.rfl

end Definitions

section BasicBounds

/-- Summing `cDiffCount F f c a b` over all `b : F` yields `Nat.card F`. -/
theorem sum_cDiffCount_eq_natCard {F : Type*} [Ring F] [Fintype F] (f : F → F) (c a : F) :
    ∑ b : F, cDiffCount F f c a b = Nat.card F := by
  classical
  simp_rw [cDiffCount_eq_card_filter]
  have hpart :
      (∑ b : F, (Finset.univ.filter fun x : F ↦ f (x + a) - c * f x = b).card) =
        (Finset.univ : Finset F).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp
    · intro b₁ _ b₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
  rw [hpart, Finset.card_univ, Nat.card_eq_fintype_card]

variable {F : Type*} [Field F] [Finite F]

/-- Upper bound characterization for `PaperLib.FiniteField.cDiffMaxOne`:
`cDiffMaxOne F f c ≤ δ` iff `cDiffCount F f c 1 b ≤ δ` for every `b : F`. -/
theorem cDiffMaxOne_le_iff {f : F → F} {c : F} {δ : ℕ} :
    cDiffMaxOne F f c ≤ δ ↔ ∀ b : F, cDiffCount F f c 1 b ≤ δ := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  rw [cDiffMaxOne_def, Finset.sup_le_iff]
  simp

/-- Each unit-shift entry `cDiffCount F f c 1 b` is at most `cDiffMaxOne F f c`. -/
theorem cDiffCount_one_le_cDiffMaxOne (f : F → F) (c b : F) :
    cDiffCount F f c 1 b ≤ cDiffMaxOne F f c :=
  cDiffMaxOne_le_iff.mp le_rfl b

/-- Upper bound characterization for `PaperLib.FiniteField.cDiffUniformity`:
`cDiffUniformity F f c ≤ δ` iff `cDiffCount F f c a b ≤ δ` for all `a, b : F` with
`c = 1 → a ≠ 0`. -/
theorem cDiffUniformity_le_iff {f : F → F} {c : F} {δ : ℕ} :
    cDiffUniformity F f c ≤ δ ↔ ∀ a b : F, (c = 1 → a ≠ 0) → cDiffCount F f c a b ≤ δ := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  rw [cDiffUniformity_def, Finset.sup_le_iff]
  simp

/-- Every valid entry `cDiffCount F f c a b` (with `a ≠ 0` when `c = 1`) is at most
`cDiffUniformity F f c`. -/
theorem cDiffCount_le_cDiffUniformity {f : F → F} {c a b : F} (ha : c = 1 → a ≠ 0) :
    cDiffCount F f c a b ≤ cDiffUniformity F f c :=
  cDiffUniformity_le_iff.mp le_rfl a b ha

/-- The unit-shift maximum `cDiffMaxOne F f c` is at most `cDiffUniformity F f c`. -/
theorem cDiffMaxOne_le_cDiffUniformity (f : F → F) (c : F) :
    cDiffMaxOne F f c ≤ cDiffUniformity F f c :=
  cDiffMaxOne_le_iff.mpr fun _ ↦ cDiffCount_le_cDiffUniformity fun _ ↦ one_ne_zero

/-- The maximum defining `PaperLib.FiniteField.cDiffUniformity` is attained by some valid pair
`(a, b)`. -/
theorem exists_cDiffCount_eq_cDiffUniformity (f : F → F) (c : F) :
    ∃ a b : F, (c = 1 → a ≠ 0) ∧ cDiffCount F f c a b = cDiffUniformity F f c := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let s : Finset (F × F) := Finset.univ.filter fun p : F × F ↦ c = 1 → p.1 ≠ 0
  have hs : s.Nonempty := ⟨(1, 0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ ↦ one_ne_zero⟩⟩
  obtain ⟨⟨a, b⟩, hab, hmax⟩ := Finset.exists_mem_eq_sup s hs fun p ↦ cDiffCount F f c p.1 p.2
  rw [Finset.mem_filter] at hab
  refine ⟨a, b, hab.2, ?_⟩
  rw [cDiffUniformity_def]
  exact hmax.symm

/-- The unit-shift maximum is at least `1`: `1 ≤ cDiffMaxOne F f c`. -/
theorem one_le_cDiffMaxOne (f : F → F) (c : F) : 1 ≤ cDiffMaxOne F f c := by
  let _ : Fintype F := Fintype.ofFinite F
  have hsum : ∑ b : F, cDiffCount F f c 1 b = Nat.card F := sum_cDiffCount_eq_natCard f c 1
  by_contra hlt
  rw [not_le, Nat.lt_one_iff] at hlt
  have hzero : ∀ b : F, cDiffCount F f c 1 b = 0 := fun b ↦
    Nat.eq_zero_of_le_zero (hlt ▸ cDiffCount_one_le_cDiffMaxOne f c b)
  have hsum0 : ∑ b : F, cDiffCount F f c 1 b = 0 := Finset.sum_eq_zero fun b _ ↦ hzero b
  rw [hsum0] at hsum
  exact absurd hsum.symm (Nat.card_pos (α := F)).ne'

/-- Every $c$-differential uniformity is at least `1`: `1 ≤ cDiffUniformity F f c`. -/
theorem one_le_cDiffUniformity (f : F → F) (c : F) : 1 ≤ cDiffUniformity F f c :=
  (one_le_cDiffMaxOne f c).trans (cDiffMaxOne_le_cDiffUniformity f c)

/-- Every $c$-differential uniformity is bounded above by `Nat.card F`. -/
theorem cDiffUniformity_le_natCard (f : F → F) (c : F) :
    cDiffUniformity F f c ≤ Nat.card F := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  refine cDiffUniformity_le_iff.mpr fun a b _ ↦ ?_
  rw [cDiffCount_eq_card_filter, Nat.card_eq_fintype_card]
  exact Finset.card_filter_le _ _

/-- An injective field homomorphism `φ : K →+* L` embeds the $c$-differential solution set of a
power function $x \mapsto x^d$ in `K` into that in `L`. -/
theorem cDiffCount_le_of_ringHom {K L : Type*} [Field K] [Field L] [Finite L]
    (φ : K →+* L) (d : ℕ) (c a b : K) :
    cDiffCount K (fun x ↦ x ^ d) c a b ≤
      cDiffCount L (fun y ↦ y ^ d) (φ c) (φ a) (φ b) := by
  rw [cDiffCount, cDiffCount]
  refine Nat.card_le_card_of_injective
    (fun x ↦ ⟨φ x.val, by
      have hx := x.property
      have hmap := congrArg φ hx
      simpa only [map_sub, map_add, map_mul, map_pow] using hmap⟩) ?_
  intro x₁ x₂ h
  exact Subtype.ext (φ.injective (Subtype.ext_iff.mp h))

end BasicBounds

section PowerReduction

private lemma card_pow_eq_of_ne_zero {F : Type*} [Field F] [Finite F]
    {d : ℕ} (hd : 0 < d) {y : F} (hy : y ≠ 0) :
    Nat.card {x : F // x ^ d = y} ≤ Nat.gcd d (Nat.card F - 1) := by
  by_cases hex : ∃ u : F, u ^ d = y
  · rcases hex with ⟨u₀, hu₀⟩
    have hu₀_ne : u₀ ≠ 0 := by
      rintro rfl
      rw [zero_pow hd.ne'] at hu₀
      exact hy hu₀.symm
    let u₀' : Fˣ := Units.mk0 u₀ hu₀_ne
    have hinj : Function.Injective
        (fun x : {x : F // x ^ d = y} ↦
          (⟨Units.mk0 x.val (fun hx0 ↦ by
            have hx := x.property
            rw [hx0, zero_pow hd.ne'] at hx
            exact hy hx.symm) * u₀'⁻¹, by
            rw [MonoidHom.mem_ker, powMonoidHom_apply, mul_pow, inv_pow]
            ext
            simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
              Units.val_mk0, u₀', x.property, hu₀, mul_inv_cancel₀ hy, Units.val_one]⟩ :
            (powMonoidHom d : Fˣ →* Fˣ).ker)) := by
      intro x₁ x₂ h
      have h' : (Units.mk0 x₁.val _ * u₀'⁻¹ : Fˣ) = Units.mk0 x₂.val _ * u₀'⁻¹ :=
        Subtype.ext_iff.mp h
      have h'' := mul_right_cancel h'
      exact Subtype.ext (Units.ext_iff.mp h'')
    have hle := Nat.card_le_card_of_injective _ hinj
    rw [IsCyclic.card_powMonoidHom_ker, Nat.card_units, Nat.gcd_comm] at hle
    exact hle
  · have hempty : IsEmpty {x : F // x ^ d = y} := ⟨fun x ↦ hex ⟨x.val, x.property⟩⟩
    simp

private lemma cDiffCount_zero_pow_le {F : Type*} [Field F] [Finite F]
    {c : F} (hc : c ≠ 1) {d : ℕ} (hd : 0 < d) (b : F) :
    cDiffCount F (fun x ↦ x ^ d) c 0 b ≤ Nat.gcd d (Nat.card F - 1) := by
  have h1c : (1 - c) ≠ 0 := sub_ne_zero.mpr hc.symm
  let y : F := b / (1 - c)
  have heq : {x : F // (x + 0) ^ d - c * x ^ d = b} ≃ {x : F // x ^ d = y} :=
    { toFun := fun x ↦ ⟨x.val, by
        have hx : (1 - c) * x.val ^ d = b := by
          calc
            (1 - c) * x.val ^ d = (x.val + 0) ^ d - c * x.val ^ d := by ring
            _ = b := x.property
        exact (eq_div_iff_mul_eq h1c).mpr (by rw [mul_comm]; exact hx)⟩
      invFun := fun x ↦ ⟨x.val, by
        calc
          (x.val + 0) ^ d - c * x.val ^ d = (1 - c) * x.val ^ d := by ring
          _ = (1 - c) * (b / (1 - c)) := by rw [x.property]
          _ = b := mul_div_cancel₀ b h1c⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [cDiffCount, Nat.card_congr heq]
  rcases eq_or_ne y 0 with hy0 | hy
  · rw [hy0]
    have hsub : Subsingleton {x : F // x ^ d = 0} :=
      ⟨fun x₁ x₂ ↦ Subtype.ext
        ((eq_zero_of_pow_eq_zero x₁.property).trans (eq_zero_of_pow_eq_zero x₂.property).symm)⟩
    let _ : Fintype {x : F // x ^ d = 0} := Fintype.ofFinite _
    have hcard_le : Nat.card {x : F // x ^ d = 0} ≤ 1 := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_le_one_iff_subsingleton.mpr hsub
    have hq_pos : 0 < Nat.card F - 1 := Nat.sub_pos_of_lt (Finite.one_lt_card (α := F))
    have hgcd_pos : 0 < Nat.gcd d (Nat.card F - 1) := Nat.gcd_pos_of_pos_right d hq_pos
    exact hcard_le.trans hgcd_pos
  · exact card_pow_eq_of_ne_zero hd hy

private lemma cDiffCount_ne_zero_pow_eq {F : Type*} [Field F]
    (d : ℕ) (c : F) {a : F} (ha : a ≠ 0) (b : F) :
    cDiffCount F (fun x ↦ x ^ d) c a b = cDiffCount F (fun x ↦ x ^ d) c 1 (b / a ^ d) := by
  have had : a ^ d ≠ 0 := pow_ne_zero d ha
  let e : {x : F // (x + a) ^ d - c * x ^ d = b} ≃
      {y : F // (y + 1) ^ d - c * y ^ d = b / a ^ d} :=
    { toFun := fun x ↦ ⟨x.val / a, by
        have h1 : x.val / a + 1 = (x.val + a) / a := div_add_one ha
        rw [h1, div_pow, div_pow, mul_div_assoc', ← sub_div, x.property]⟩
      invFun := fun y ↦ ⟨y.val * a, by
        have h1 : y.val * a + a = (y.val + 1) * a := by ring
        rw [h1, mul_pow, mul_pow]
        calc
          (y.val + 1) ^ d * a ^ d - c * (y.val ^ d * a ^ d) =
              ((y.val + 1) ^ d - c * y.val ^ d) * a ^ d := by ring
          _ = (b / a ^ d) * a ^ d := by rw [y.property]
          _ = b := div_mul_cancel₀ b had⟩
      left_inv := fun x ↦ Subtype.ext (div_mul_cancel₀ x.val ha)
      right_inv := fun y ↦ Subtype.ext (mul_div_cancel_right₀ y.val ha) }
  rw [cDiffCount, cDiffCount, Nat.card_congr e]

/-- **Yan--Mesnager--Zhou power reduction theorem**: for any finite field `F`, `c ≠ 1`, and
`d : ℕ`, the $c$-differential uniformity of $x \mapsto x^d$ equals
`max (cDiffMaxOne F (fun x ↦ x ^ d) c) (Nat.gcd d (Nat.card F - 1))`. -/
theorem cDiffUniformity_pow {F : Type*} [Field F] [Finite F] {c : F} (hc : c ≠ 1) (d : ℕ) :
    cDiffUniformity F (fun x ↦ x ^ d) c =
      max (cDiffMaxOne F (fun x ↦ x ^ d) c) (Nat.gcd d (Nat.card F - 1)) := by
  refine le_antisymm ?_ ?_
  · refine cDiffUniformity_le_iff.mpr fun a b _ ↦ ?_
    rcases eq_or_ne a 0 with rfl | ha
    · rcases Nat.eq_zero_or_pos d with rfl | hd
      · have h0 : cDiffCount F (fun x : F ↦ x ^ 0) c 0 b =
            cDiffCount F (fun x : F ↦ x ^ 0) c 1 b := by
          simp [cDiffCount]
        rw [h0]
        exact le_max_of_le_left (cDiffCount_one_le_cDiffMaxOne _ c b)
      · exact le_max_of_le_right (cDiffCount_zero_pow_le hc hd b)
    · rw [cDiffCount_ne_zero_pow_eq d c ha b]
      exact le_max_of_le_left (cDiffCount_one_le_cDiffMaxOne _ c (b / a ^ d))
  · refine max_le (cDiffMaxOne_le_cDiffUniformity _ c) ?_
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [Nat.gcd_zero_left]
      have hcard0 : Nat.card {x : F // (x + 1) ^ 0 - c * x ^ 0 = 1 - c} = Nat.card F := by
        let e : {x : F // (x + 1) ^ 0 - c * x ^ 0 = 1 - c} ≃ F :=
          { toFun := fun x ↦ x.val
            invFun := fun x ↦ ⟨x, by simp⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        exact Nat.card_congr e
      have hle : cDiffCount F (fun x : F ↦ x ^ 0) c 1 (1 - c) ≤
          cDiffUniformity F (fun x : F ↦ x ^ 0) c :=
        cDiffCount_le_cDiffUniformity fun _ ↦ one_ne_zero
      change Nat.card {x : F // (x + 1) ^ 0 - c * x ^ 0 = 1 - c} ≤
        cDiffUniformity F (fun x : F ↦ x ^ 0) c at hle
      rw [hcard0] at hle
      exact (Nat.sub_le (Nat.card F) 1).trans hle
    · have h1c : (1 - c) ≠ 0 := sub_ne_zero.mpr hc.symm
      have hcard : Nat.card {x : F // (x + 0) ^ d - c * x ^ d = 1 - c} =
          Nat.gcd d (Nat.card F - 1) := by
        let e : {x : F // (x + 0) ^ d - c * x ^ d = 1 - c} ≃
            (powMonoidHom d : Fˣ →* Fˣ).ker :=
          { toFun := fun x ↦
              have hx1 : x.val ^ d = 1 := by
                have hx : (1 - c) * x.val ^ d = (1 - c) * 1 := by
                  calc
                    (1 - c) * x.val ^ d = (x.val + 0) ^ d - c * x.val ^ d := by ring
                    _ = 1 - c := x.property
                    _ = (1 - c) * 1 := by ring
                exact mul_left_cancel₀ h1c hx
              have hx0 : x.val ≠ 0 := by
                intro hx0
                rw [hx0, zero_pow hd.ne'] at hx1
                exact zero_ne_one hx1
              ⟨Units.mk0 x.val hx0, by
                rw [MonoidHom.mem_ker, powMonoidHom_apply]
                exact Units.ext (by simpa using hx1)⟩
            invFun := fun u ↦ ⟨u.val.val, by
              have hu : u.val.val ^ d = 1 := by
                simpa [powMonoidHom_apply] using Units.ext_iff.mp u.property
              calc
                (u.val.val + 0) ^ d - c * u.val.val ^ d = (1 - c) * u.val.val ^ d := by ring
                _ = 1 - c := by rw [hu, mul_one]⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ Subtype.ext (Units.ext rfl) }
        rw [Nat.card_congr e, IsCyclic.card_powMonoidHom_ker, Nat.card_units, Nat.gcd_comm]
      rw [← hcard]
      exact cDiffCount_le_cDiffUniformity fun h ↦ absurd h hc

/-- Sufficient condition to bound `cDiffUniformity F (fun x ↦ x ^ d) c ≤ δ` when `c ≠ 1`: it
suffices that `Nat.gcd d (Nat.card F - 1) ≤ δ` and `cDiffCount F (fun x ↦ x ^ d) c 1 b ≤ δ`
for every `b : F`. -/
theorem cDiffUniformity_pow_le {F : Type*} [Field F] [Finite F] {c : F} (hc : c ≠ 1)
    {d δ : ℕ} (hgcd : Nat.gcd d (Nat.card F - 1) ≤ δ)
    (hb : ∀ b : F, cDiffCount F (fun x ↦ x ^ d) c 1 b ≤ δ) :
    cDiffUniformity F (fun x ↦ x ^ d) c ≤ δ := by
  rw [cDiffUniformity_pow hc d]
  exact max_le (cDiffMaxOne_le_iff.mpr hb) hgcd

/-- At `c = 1` (classical differential uniformity), `a = 0` is excluded, so
`cDiffUniformity F (fun x ↦ x ^ d) 1 = cDiffMaxOne F (fun x ↦ x ^ d) 1`. -/
theorem cDiffUniformity_one_pow {F : Type*} [Field F] [Finite F] (d : ℕ) :
    cDiffUniformity F (fun x ↦ x ^ d) 1 = cDiffMaxOne F (fun x ↦ x ^ d) 1 := by
  refine le_antisymm ?_ (cDiffMaxOne_le_cDiffUniformity _ 1)
  refine cDiffUniformity_le_iff.mpr fun a b ha ↦ ?_
  rw [cDiffCount_ne_zero_pow_eq d 1 (ha rfl) b]
  exact cDiffCount_one_le_cDiffMaxOne _ 1 (b / a ^ d)

end PowerReduction

section Witnesses

/-- Over `ZMod 3`, the squaring map `x ↦ x ^ 2` is planar (`IsPerfectCNonlinear` at `c = 1`),
having `1`-differential uniformity `1`. -/
theorem cDiffUniformity_sq_one_zmod_three :
    cDiffUniformity (ZMod 3) (fun x ↦ x ^ 2) 1 = 1 := by
  rw [cDiffUniformity_one_pow]
  refine le_antisymm ?_ ?_
  · refine cDiffMaxOne_le_iff.mpr fun b ↦ ?_
    rw [cDiffCount_eq_card_filter]
    fin_cases b <;> decide
  · have h := cDiffCount_one_le_cDiffMaxOne (F := ZMod 3) (fun x ↦ x ^ 2) 1 1
    rw [cDiffCount_eq_card_filter] at h
    exact le_trans (by decide : 1 ≤ (Finset.univ.filter fun x : ZMod 3 ↦
      (x + 1) ^ 2 - 1 * x ^ 2 = 1).card) h

/-- Over `ZMod 3`, `x ↦ x ^ 2` satisfies `IsPerfectCNonlinear (ZMod 3) (fun x ↦ x ^ 2) 1`. -/
theorem isPerfectCNonlinear_sq_one_zmod_three :
    IsPerfectCNonlinear (ZMod 3) (fun x ↦ x ^ 2) 1 :=
  cDiffUniformity_sq_one_zmod_three

/-- Over `ZMod 3`, the squaring map `x ↦ x ^ 2` has `(-1)`-differential uniformity `2`. -/
theorem cDiffUniformity_sq_neg_one_zmod_three :
    cDiffUniformity (ZMod 3) (fun x ↦ x ^ 2) (-1) = 2 := by
  have hc : (-1 : ZMod 3) ≠ 1 := by decide
  rw [cDiffUniformity_pow hc 2]
  have hmax : cDiffMaxOne (ZMod 3) (fun x ↦ x ^ 2) (-1) = 2 := by
    refine le_antisymm ?_ ?_
    · refine cDiffMaxOne_le_iff.mpr fun b ↦ ?_
      rw [cDiffCount_eq_card_filter]
      fin_cases b <;> decide
    · have h := cDiffCount_one_le_cDiffMaxOne (F := ZMod 3) (fun x ↦ x ^ 2) (-1) 1
      rw [cDiffCount_eq_card_filter] at h
      exact le_trans (by decide : 2 ≤ (Finset.univ.filter fun x : ZMod 3 ↦
        (x + 1) ^ 2 - (-1) * x ^ 2 = 1).card) h
  have hgcd : Nat.gcd 2 (Nat.card (ZMod 3) - 1) = 2 := by
    rw [Nat.card_zmod]
    decide
  rw [hmax, hgcd, max_self]

/-- Over `ZMod 3`, `x ↦ x ^ 2` is almost perfect `(-1)`-nonlinear (`APcN` at `c = -1`). -/
theorem isAlmostPerfectCNonlinear_sq_neg_one_zmod_three :
    IsAlmostPerfectCNonlinear (ZMod 3) (fun x ↦ x ^ 2) (-1) :=
  cDiffUniformity_sq_neg_one_zmod_three

/-- Negative witness: `x ↦ x ^ 2` over `ZMod 3` is not perfect `(-1)`-nonlinear. -/
theorem not_isPerfectCNonlinear_sq_neg_one_zmod_three :
    ¬ IsPerfectCNonlinear (ZMod 3) (fun x ↦ x ^ 2) (-1) := by
  rw [isPerfectCNonlinear_iff, cDiffUniformity_sq_neg_one_zmod_three]
  decide

/-- Sharpness of the `c ≠ 1` hypothesis in `cDiffUniformity_pow`: at `c = 1`, `d = 2` over
`ZMod 3`, `cDiffUniformity = 1 < 2 = max cDiffMaxOne (gcd 2 2)`. -/
theorem cDiffUniformity_sq_one_lt_max_gcd_zmod_three :
    cDiffUniformity (ZMod 3) (fun x ↦ x ^ 2) 1 <
      max (cDiffMaxOne (ZMod 3) (fun x ↦ x ^ 2) 1) (Nat.gcd 2 (Nat.card (ZMod 3) - 1)) := by
  rw [← cDiffUniformity_one_pow 2, cDiffUniformity_sq_one_zmod_three, Nat.card_zmod]
  decide

end Witnesses

end PaperLib.FiniteField
