module

public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Involutive Orbit Quotients, Achiral--Chiral Dichotomy, and Census Identities

This module develops the foundational combinatorics of involutive orbit spaces for a self-map
`τ : Q → Q`:

1. **Achiral and chiral elements**: fixed points (`Function.IsAchiral`) and moved points
   (`Function.IsChiral`) partition `Q`, illustrated by general nontriviality witnesses and an
   explicit transposition witness on `Fin 3`.
2. **Involutive orbit quotients**: for an involution `hτ : Function.Involutive τ`, the involutive
   orbit relation `q₁ = q₂ ∨ q₂ = τ q₁` forms a `Setoid Q` (`hτ.orbitSetoid`) with quotient
   `hτ.OrbitQuotient` and projection `hτ.orbitMk`. Achiral and chiral classes partition
   `hτ.OrbitQuotient`, and `hτ.achiralEquiv` gives a constructive bijection between achiral
   elements and achiral classes.
3. **Fiber dichotomy, census identities, and invariant-subtype restriction**: fibers of
   `hτ.orbitMk` have unconditional cardinalities `1` (achiral) and `2` (chiral); on finite `Q`
   (and `τ`-invariant subtypes `{q : Q // P q}` via `hτ.restrict`), the census invariants
   `hτ.totalOrbitCount`, `hτ.achiralCount`, and `hτ.chiralOrbitCount` satisfy all exact
   achiral--chiral counting identities.

## Main declarations

- `Function.IsAchiral`, `Function.IsChiral`: predicates `τ q = q` and `τ q ≠ q` for `τ : Q → Q`,
  with `Function.isAchiral_def`, `Function.isAchiral_iff`, `Function.isChiral_def`,
  `Function.isChiral_iff`, `Function.isChiral_iff_not_isAchiral`, and nontriviality witnesses
  `Function.exists_involutive_isChiral`, `Function.exists_isAchiral_and_isChiral_fin_three`.
- `Function.Involutive.orbitSetoid`, `Function.Involutive.OrbitQuotient`,
  `Function.Involutive.orbitMk`: involutive orbit setoid, quotient, and projection for
  `hτ : Function.Involutive τ`, with `Function.Involutive.orbitRel_iff`,
  `Function.Involutive.orbitMk_apply_self`, and `Function.Involutive.orbitMk_eq_iff`.
- `Function.Involutive.IsAchiralClass`, `Function.Involutive.IsChiralClass`,
  `Function.Involutive.achiralEquiv`: class predicates and constructive bijection between achiral
  elements and achiral classes, with `Function.Involutive.isAchiralClass_orbitMk_iff`,
  `Function.Involutive.isChiralClass_orbitMk_iff`, and
  `Function.Involutive.isChiralClass_iff_not_isAchiralClass`.
- `Function.Involutive.totalOrbitCount`, `Function.Involutive.achiralCount`,
  `Function.Involutive.chiralOrbitCount`: natural-number census invariants and fiber/counting
  theorems `Function.Involutive.card_fiber_eq_one_iff`,
  `Function.Involutive.card_fiber_eq_two_iff`, `Function.Involutive.two_mul_chiralOrbitCount`,
  `Function.Involutive.totalOrbitCount_eq_achiralCount_add_chiralOrbitCount`,
  `Function.Involutive.card_eq_achiralCount_add_two_mul_chiralOrbitCount`,
  `Function.Involutive.two_mul_totalOrbitCount_eq_card_add_achiralCount`,
  `Function.Involutive.achiralCount_le_totalOrbitCount`,
  `Function.Involutive.totalOrbitCount_le_card`, and `Function.Involutive.restrict`.
-/

public section

namespace Function

section AchiralChiral

variable {Q : Type*}

/-- An element `q : Q` is achiral under a self-map `τ : Q → Q` if `τ q = q`. -/
def IsAchiral (τ : Q → Q) (q : Q) : Prop :=
  τ q = q

/-- Definitional unfolding of `Function.IsAchiral`. -/
theorem isAchiral_def (τ : Q → Q) (q : Q) :
    IsAchiral τ q = (τ q = q) :=
  by rfl

/-- Logical characterization of `Function.IsAchiral` as fixed-point equality `τ q = q`. -/
@[simp, grind =]
theorem isAchiral_iff {τ : Q → Q} {q : Q} :
    IsAchiral τ q ↔ τ q = q :=
  Iff.rfl

/-- An element `q : Q` is chiral under a self-map `τ : Q → Q` if `τ q ≠ q`. -/
def IsChiral (τ : Q → Q) (q : Q) : Prop :=
  τ q ≠ q

/-- Definitional unfolding of `Function.IsChiral`. -/
theorem isChiral_def (τ : Q → Q) (q : Q) :
    IsChiral τ q = (τ q ≠ q) :=
  by rfl

/-- Logical characterization of `Function.IsChiral` as non-fixed-point inequality `τ q ≠ q`. -/
@[simp, grind =]
theorem isChiral_iff {τ : Q → Q} {q : Q} :
    IsChiral τ q ↔ τ q ≠ q :=
  Iff.rfl

/-- An element `q : Q` is chiral under `τ` if and only if it is not achiral under `τ`. -/
theorem isChiral_iff_not_isAchiral {τ : Q → Q} {q : Q} :
    IsChiral τ q ↔ ¬ IsAchiral τ q :=
  Iff.rfl

/-- An element `q : Q` is not chiral under `τ` if and only if it is achiral under `τ`. -/
theorem not_isChiral_iff_isAchiral {τ : Q → Q} {q : Q} :
    ¬ IsChiral τ q ↔ IsAchiral τ q :=
  not_not

/-- Every nontrivial type `Q` admits an involution with an achiral element (namely `id`) as well as
an involution with a chiral element (namely a transposition `Equiv.swap a b` of distinct points). -/
theorem exists_involutive_isChiral [Nontrivial Q] :
    (∃ τ : Q → Q, Involutive τ ∧ ∃ q : Q, IsAchiral τ q) ∧
      (∃ τ : Q → Q, Involutive τ ∧ ∃ q : Q, IsChiral τ q) := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne Q
  refine ⟨⟨id, fun _ ↦ rfl, a, rfl⟩, ⟨Equiv.swap a b, (Equiv.swap a b).symm_apply_apply, a, ?_⟩⟩
  rw [isChiral_iff, Equiv.swap_apply_left]
  exact hab.symm

/-- Non-vacuity and non-tautology witness on `Fin 3`: the transposition `Equiv.swap 0 1` is an
involution under which `2` is achiral while `0` is chiral. -/
theorem exists_isAchiral_and_isChiral_fin_three :
    Involutive (⇑(Equiv.swap (0 : Fin 3) 1)) ∧
      IsAchiral (Equiv.swap (0 : Fin 3) 1) 2 ∧
      IsChiral (Equiv.swap (0 : Fin 3) 1) 0 := by
  refine ⟨fun x ↦ Equiv.swap_apply_self 0 1 x, ?_, ?_⟩
  · rw [isAchiral_iff]
    decide
  · rw [isChiral_iff]
    decide

end AchiralChiral

namespace Involutive

section OrbitQuotient

variable {Q : Type*} {τ : Q → Q}

/-- For an involution `hτ : Function.Involutive τ`, the involutive orbit `Setoid` on `Q` relates
`q₁` and `q₂` when `q₁ = q₂ ∨ q₂ = τ q₁`. -/
@[instance_reducible]
def orbitSetoid (hτ : Involutive τ) : Setoid Q where
  r q₁ q₂ := q₁ = q₂ ∨ q₂ = τ q₁
  iseqv := by
    refine ⟨fun _ ↦ Or.inl rfl, ?_, ?_⟩
    · rintro q₁ q₂ (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (hτ q₁).symm
    · rintro q₁ q₂ q₃ (rfl | rfl) (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl (hτ q₁).symm

/-- Definitional unfolding of the relation of `Function.Involutive.orbitSetoid`. -/
theorem orbitSetoid_def (hτ : Involutive τ) (q₁ q₂ : Q) :
    hτ.orbitSetoid q₁ q₂ = (q₁ = q₂ ∨ q₂ = τ q₁) :=
  by rfl

/-- Two elements are related under `hτ.orbitSetoid` if and only if they are equal or one is the
`τ`-image of the other. -/
theorem orbitRel_iff (hτ : Involutive τ) {q₁ q₂ : Q} :
    hτ.orbitSetoid q₁ q₂ ↔ q₁ = q₂ ∨ q₂ = τ q₁ :=
  Iff.rfl

/-- The involutive orbit quotient `Q / ~_τ` associated to an involution `hτ : Involutive τ`. -/
abbrev OrbitQuotient (hτ : Involutive τ) : Type _ :=
  Quotient hτ.orbitSetoid

/-- The canonical quotient projection `π_τ : Q → Q / ~_τ` onto `hτ.OrbitQuotient`. -/
def orbitMk (hτ : Involutive τ) (q : Q) : hτ.OrbitQuotient :=
  Quotient.mk hτ.orbitSetoid q

/-- Definitional unfolding of `Function.Involutive.orbitMk`. -/
theorem orbitMk_def (hτ : Involutive τ) (q : Q) :
    hτ.orbitMk q = Quotient.mk hτ.orbitSetoid q :=
  by rfl

/-- Quotient induction principle for `hτ.OrbitQuotient` in terms of `hτ.orbitMk`. -/
@[elab_as_elim]
theorem orbitQuotient_inductionOn {hτ : Involutive τ} {motive : hτ.OrbitQuotient → Prop}
    (c : hτ.OrbitQuotient) (h : ∀ q : Q, motive (hτ.orbitMk q)) : motive c :=
  Quotient.inductionOn c h

/-- The canonical projection `hτ.orbitMk` is surjective onto `hτ.OrbitQuotient`. -/
theorem orbitMk_surjective (hτ : Involutive τ) :
    Surjective hτ.orbitMk :=
  Quotient.mk_surjective

/-- The canonical projection `hτ.orbitMk` identifies `τ q` with `q` for every `q : Q`. -/
@[simp]
theorem orbitMk_apply_self (hτ : Involutive τ) (q : Q) :
    hτ.orbitMk (τ q) = hτ.orbitMk q :=
  Quotient.sound (Or.inr (hτ q).symm)

/-- Two elements of `Q` have equal `hτ.orbitMk` classes if and only if `q₁ = q₂ ∨ q₂ = τ q₁`. -/
theorem orbitMk_eq_iff (hτ : Involutive τ) {q₁ q₂ : Q} :
    hτ.orbitMk q₁ = hτ.orbitMk q₂ ↔ q₁ = q₂ ∨ q₂ = τ q₁ :=
  Quotient.eq

/-- An orbit class `c ∈ Q / ~_τ` is achiral if every representative `q` in the fiber over `c` is
fixed by `τ`. -/
def IsAchiralClass (hτ : Involutive τ) (c : hτ.OrbitQuotient) : Prop :=
  ∀ q : Q, hτ.orbitMk q = c → τ q = q

/-- Definitional unfolding of `Function.Involutive.IsAchiralClass`. -/
theorem isAchiralClass_def (hτ : Involutive τ) (c : hτ.OrbitQuotient) :
    hτ.IsAchiralClass c = (∀ q : Q, hτ.orbitMk q = c → τ q = q) :=
  by rfl

/-- An orbit class `c ∈ Q / ~_τ` is chiral if every representative `q` in the fiber over `c` is
moved by `τ`. -/
def IsChiralClass (hτ : Involutive τ) (c : hτ.OrbitQuotient) : Prop :=
  ∀ q : Q, hτ.orbitMk q = c → τ q ≠ q

/-- Definitional unfolding of `Function.Involutive.IsChiralClass`. -/
theorem isChiralClass_def (hτ : Involutive τ) (c : hτ.OrbitQuotient) :
    hτ.IsChiralClass c = (∀ q : Q, hτ.orbitMk q = c → τ q ≠ q) :=
  by rfl

/-- The orbit class `hτ.orbitMk q` is achiral if and only if `τ q = q`. -/
@[simp, grind =]
theorem isAchiralClass_orbitMk_iff (hτ : Involutive τ) {q : Q} :
    hτ.IsAchiralClass (hτ.orbitMk q) ↔ τ q = q := by
  refine ⟨fun h ↦ h q rfl, fun hq q' hq' ↦ ?_⟩
  rcases hτ.orbitMk_eq_iff.mp hq' with rfl | hEq
  · exact hq
  · have hq'' : q' = τ q := by rw [← hτ q', hEq]
    rw [hq'', hτ q, hq]

/-- The orbit class `hτ.orbitMk q` is chiral if and only if `τ q ≠ q`. -/
@[simp, grind =]
theorem isChiralClass_orbitMk_iff (hτ : Involutive τ) {q : Q} :
    hτ.IsChiralClass (hτ.orbitMk q) ↔ τ q ≠ q := by
  refine ⟨fun h ↦ h q rfl, fun hq q' hq' hfixed ↦ hq ?_⟩
  rcases hτ.orbitMk_eq_iff.mp hq' with rfl | hEq
  · exact hfixed
  · rw [hEq, hfixed]
    exact hfixed

/-- A class in `hτ.OrbitQuotient` is chiral if and only if it is not achiral. -/
theorem isChiralClass_iff_not_isAchiralClass (hτ : Involutive τ) {c : hτ.OrbitQuotient} :
    hτ.IsChiralClass c ↔ ¬ hτ.IsAchiralClass c :=
  hτ.orbitQuotient_inductionOn c fun _ ↦ by simp

/-- A class in `hτ.OrbitQuotient` is not chiral if and only if it is achiral. -/
theorem not_isChiralClass_iff_isAchiralClass (hτ : Involutive τ) {c : hτ.OrbitQuotient} :
    ¬ hτ.IsChiralClass c ↔ hτ.IsAchiralClass c := by
  rw [hτ.isChiralClass_iff_not_isAchiralClass, not_not]

private theorem achiral_eq_of_orbitRel (hτ : Involutive τ) (q₁ q₂ : Q)
    (hrel : hτ.orbitSetoid q₁ q₂) (hq₁ : hτ.IsAchiralClass (hτ.orbitMk q₁)) : q₁ = q₂ := by
  rcases hrel with hEq | hEq
  · exact hEq
  · exact (hτ.isAchiralClass_orbitMk_iff.mp hq₁).symm.trans hEq.symm

/-- The canonical projection `hτ.orbitMk` restricts to a constructive bijection between achiral
elements `{q : Q // IsAchiral τ q}` and achiral orbit classes
`{c : hτ.OrbitQuotient // hτ.IsAchiralClass c}`. -/
def achiralEquiv (hτ : Involutive τ) :
    {q : Q // IsAchiral τ q} ≃ {c : hτ.OrbitQuotient // hτ.IsAchiralClass c} where
  toFun u := ⟨hτ.orbitMk u.val, hτ.isAchiralClass_orbitMk_iff.mpr u.property⟩
  invFun v :=
    ⟨Quotient.hrecOn v.val (fun q (_ : hτ.IsAchiralClass (hτ.orbitMk q)) ↦ q)
      (fun q₁ q₂ hrel ↦ Function.hfunext
        (congrArg hτ.IsAchiralClass (Quotient.sound hrel))
        fun hc₁ _ _ ↦ heq_of_eq (hτ.achiral_eq_of_orbitRel q₁ q₂ hrel hc₁)) v.property,
     by
      obtain ⟨c, hc⟩ := v
      induction c using hτ.orbitQuotient_inductionOn with | h q₀ =>
      exact hτ.isAchiralClass_orbitMk_iff.mp hc⟩
  left_inv u := Subtype.ext rfl
  right_inv v := by
    obtain ⟨c, hc⟩ := v
    induction c using hτ.orbitQuotient_inductionOn with | h q₀ =>
    exact Subtype.ext rfl

/-- Evaluating `hτ.achiralEquiv` on an achiral element projects it via `hτ.orbitMk`. -/
@[simp, grind =]
theorem coe_achiralEquiv_apply (hτ : Involutive τ) (u : {q : Q // IsAchiral τ q}) :
    (hτ.achiralEquiv u : hτ.OrbitQuotient) = hτ.orbitMk u.val :=
  by rfl

/-- Evaluating `(hτ.achiralEquiv).symm` on the achiral class of `q` recovers `q`. -/
@[simp, grind =]
theorem coe_achiralEquiv_symm_orbitMk (hτ : Involutive τ) (q : Q)
    (hq : hτ.IsAchiralClass (hτ.orbitMk q)) :
    (hτ.achiralEquiv.symm ⟨hτ.orbitMk q, hq⟩ : Q) = q :=
  by rfl

/-- Projecting `(hτ.achiralEquiv).symm v` via `hτ.orbitMk` recovers the achiral class `v.1`. -/
@[simp]
theorem orbitMk_coe_achiralEquiv_symm (hτ : Involutive τ)
    (v : {c : hτ.OrbitQuotient // hτ.IsAchiralClass c}) :
    hτ.orbitMk (hτ.achiralEquiv.symm v : Q) = v.val :=
  (coe_achiralEquiv_apply hτ (hτ.achiralEquiv.symm v)).symm.trans
    (congrArg Subtype.val (hτ.achiralEquiv.apply_symm_apply v))

end OrbitQuotient

section Census

variable {Q : Type*} {τ : Q → Q}

/-- Total involutive orbit count `N_tot(τ) := Nat.card (Q / ~_τ)`. -/
noncomputable def totalOrbitCount (hτ : Involutive τ) : ℕ :=
  Nat.card hτ.OrbitQuotient

/-- Definitional unfolding of `Function.Involutive.totalOrbitCount`. -/
theorem totalOrbitCount_def (hτ : Involutive τ) :
    hτ.totalOrbitCount = Nat.card hτ.OrbitQuotient :=
  by rfl

/-- Achiral element count `N_ach(τ) := Nat.card {q : Q // IsAchiral τ q}`. -/
noncomputable def achiralCount (hτ : Involutive τ) : ℕ :=
  let _ := hτ
  Nat.card {q : Q // IsAchiral τ q}

/-- Definitional unfolding of `Function.Involutive.achiralCount`. -/
theorem achiralCount_def (hτ : Involutive τ) :
    hτ.achiralCount = Nat.card {q : Q // IsAchiral τ q} :=
  by rfl

/-- Under `hτ.achiralEquiv`, `hτ.achiralCount` equals the cardinality of achiral orbit classes. -/
theorem achiralCount_eq_card_isAchiralClass (hτ : Involutive τ) :
    hτ.achiralCount = Nat.card {c : hτ.OrbitQuotient // hτ.IsAchiralClass c} :=
  Nat.card_congr hτ.achiralEquiv

/-- Chiral orbit count `N_chi(τ) := Nat.card {c : Q / ~_τ // IsChiralClass c}`. -/
noncomputable def chiralOrbitCount (hτ : Involutive τ) : ℕ :=
  Nat.card {c : hτ.OrbitQuotient // hτ.IsChiralClass c}

/-- Definitional unfolding of `Function.Involutive.chiralOrbitCount`. -/
theorem chiralOrbitCount_def (hτ : Involutive τ) :
    hτ.chiralOrbitCount = Nat.card {c : hτ.OrbitQuotient // hτ.IsChiralClass c} :=
  by rfl

/-- Unconditional fiber dichotomy (size `1`): for any involution `hτ` on `Q` (without finiteness
assumptions on `Q`) and any `c : hτ.OrbitQuotient`, the fiber `{q : Q // hτ.orbitMk q = c}` has
cardinality `1` if and only if `c` is achiral. -/
theorem card_fiber_eq_one_iff (hτ : Involutive τ) {c : hτ.OrbitQuotient} :
    Nat.card {q : Q // hτ.orbitMk q = c} = 1 ↔ hτ.IsAchiralClass c := by
  induction c using hτ.orbitQuotient_inductionOn with | h q₀ =>
  rw [Nat.card_eq_one_iff_exists, hτ.isAchiralClass_orbitMk_iff]
  constructor
  · rintro ⟨x, hx⟩
    have h1 : (⟨q₀, rfl⟩ : {q : Q // hτ.orbitMk q = hτ.orbitMk q₀}) = x := hx _
    have h2 : (⟨τ q₀, hτ.orbitMk_apply_self q₀⟩ : {q : Q // hτ.orbitMk q = hτ.orbitMk q₀}) = x :=
      hx _
    exact congrArg Subtype.val (h2.trans h1.symm)
  · intro hq₀
    refine ⟨⟨q₀, rfl⟩, fun ⟨q, hq⟩ ↦ Subtype.ext ?_⟩
    change q = q₀
    rcases hτ.orbitMk_eq_iff.mp hq with rfl | hEq
    · rfl
    · rw [← hτ q, ← hEq, hq₀]

/-- Unconditional fiber dichotomy (size `2`): for any involution `hτ` on `Q` (without finiteness
assumptions on `Q`) and any `c : hτ.OrbitQuotient`, the fiber `{q : Q // hτ.orbitMk q = c}` has
cardinality `2` if and only if `c` is chiral. -/
theorem card_fiber_eq_two_iff (hτ : Involutive τ) {c : hτ.OrbitQuotient} :
    Nat.card {q : Q // hτ.orbitMk q = c} = 2 ↔ hτ.IsChiralClass c := by
  induction c using hτ.orbitQuotient_inductionOn with | h q₀ =>
  rw [Nat.card_eq_two_iff' (⟨q₀, rfl⟩ : {q : Q // hτ.orbitMk q = hτ.orbitMk q₀}),
    hτ.isChiralClass_orbitMk_iff]
  constructor
  · rintro ⟨y, hy, _⟩ hfixed
    apply hy
    apply Subtype.ext
    change y.val = q₀
    rcases hτ.orbitMk_eq_iff.mp y.property with hEq | hEq
    · exact hEq
    · rw [← hτ y.val, ← hEq, hfixed]
  · intro hne
    refine ⟨⟨τ q₀, hτ.orbitMk_apply_self q₀⟩, fun h ↦ hne (congrArg Subtype.val h), ?_⟩
    rintro ⟨q, hq⟩ hqne
    apply Subtype.ext
    change q = τ q₀
    rcases hτ.orbitMk_eq_iff.mp hq with rfl | hEq
    · exact False.elim (hqne rfl)
    · rw [← hτ q, ← hEq]

/-- On a finite type `Q`, chiral elements partition into two-element fibers over chiral classes:
`2 * hτ.chiralOrbitCount = Nat.card {q : Q // IsChiral τ q}`. -/
theorem two_mul_chiralOrbitCount [Finite Q] (hτ : Involutive τ) :
    2 * hτ.chiralOrbitCount = Nat.card {q : Q // IsChiral τ q} := by
  let _ : Finite hτ.OrbitQuotient := Finite.of_surjective hτ.orbitMk hτ.orbitMk_surjective
  let _ : Fintype {c : hτ.OrbitQuotient // hτ.IsChiralClass c} := Fintype.ofFinite _
  let e : {q : Q // IsChiral τ q} ≃
      Σ c : {c : hτ.OrbitQuotient // hτ.IsChiralClass c}, {q : Q // hτ.orbitMk q = c.val} :=
    { toFun := fun u ↦ ⟨⟨hτ.orbitMk u.val, hτ.isChiralClass_orbitMk_iff.mpr u.property⟩, ⟨u.val,
      rfl⟩⟩
      invFun := fun s ↦ ⟨s.2.val, s.1.property s.2.val s.2.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, rfl⟩⟩ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  have hfib : ∀ c : {c : hτ.OrbitQuotient // hτ.IsChiralClass c},
      Nat.card {q : Q // hτ.orbitMk q = c.val} = 2 :=
    fun c ↦ hτ.card_fiber_eq_two_iff.mpr c.property
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.nsmul_eq_mul,
    mul_comm]
  rfl

/-- On a finite type `Q`, total orbits decompose into achiral and chiral orbits:
`hτ.totalOrbitCount = hτ.achiralCount + hτ.chiralOrbitCount`. -/
theorem totalOrbitCount_eq_achiralCount_add_chiralOrbitCount [Finite Q] (hτ : Involutive τ) :
    hτ.totalOrbitCount = hτ.achiralCount + hτ.chiralOrbitCount := by
  classical
  let _ : Finite hτ.OrbitQuotient := Finite.of_surjective hτ.orbitMk hτ.orbitMk_surjective
  calc
    hτ.totalOrbitCount
      = Nat.card ({c : hτ.OrbitQuotient // hτ.IsAchiralClass c} ⊕
          {c : hτ.OrbitQuotient // ¬ hτ.IsAchiralClass c}) :=
        Nat.card_congr (Equiv.sumCompl hτ.IsAchiralClass).symm
    _ = Nat.card {c : hτ.OrbitQuotient // hτ.IsAchiralClass c} +
          Nat.card {c : hτ.OrbitQuotient // ¬ hτ.IsAchiralClass c} :=
        Nat.card_sum
    _ = hτ.achiralCount + hτ.chiralOrbitCount := by
        rw [hτ.achiralCount_eq_card_isAchiralClass]
        congr 1
        exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦
          hτ.isChiralClass_iff_not_isAchiralClass.symm)

/-- On a finite type `Q`, elements decompose into achiral fixed points and chiral pairs:
`Nat.card Q = hτ.achiralCount + 2 * hτ.chiralOrbitCount`. -/
theorem card_eq_achiralCount_add_two_mul_chiralOrbitCount [Finite Q] (hτ : Involutive τ) :
    Nat.card Q = hτ.achiralCount + 2 * hτ.chiralOrbitCount := by
  classical
  calc
    Nat.card Q
      = Nat.card ({q : Q // IsAchiral τ q} ⊕ {q : Q // ¬ IsAchiral τ q}) :=
        Nat.card_congr (Equiv.sumCompl (IsAchiral τ)).symm
    _ = Nat.card {q : Q // IsAchiral τ q} + Nat.card {q : Q // ¬ IsAchiral τ q} :=
        Nat.card_sum
    _ = hτ.achiralCount + 2 * hτ.chiralOrbitCount := by
        rw [← hτ.achiralCount_def, hτ.two_mul_chiralOrbitCount]
        exact congrArg (hτ.achiralCount + ·)
          (Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ isChiral_iff_not_isAchiral.symm))

/-- Burnside-type identity for involutions on a finite type `Q`:
`2 * hτ.totalOrbitCount = Nat.card Q + hτ.achiralCount`. -/
theorem two_mul_totalOrbitCount_eq_card_add_achiralCount [Finite Q] (hτ : Involutive τ) :
    2 * hτ.totalOrbitCount = Nat.card Q + hτ.achiralCount := by
  have h1 := hτ.totalOrbitCount_eq_achiralCount_add_chiralOrbitCount
  have h2 := hτ.card_eq_achiralCount_add_two_mul_chiralOrbitCount
  omega

/-- On a finite type `Q`, the achiral count is at most the total involutive orbit count. -/
theorem achiralCount_le_totalOrbitCount [Finite Q] (hτ : Involutive τ) :
    hτ.achiralCount ≤ hτ.totalOrbitCount := by
  have h1 := hτ.totalOrbitCount_eq_achiralCount_add_chiralOrbitCount
  omega

/-- On a finite type `Q`, the total involutive orbit count is at most `Nat.card Q`. -/
theorem totalOrbitCount_le_card [Finite Q] (hτ : Involutive τ) :
    hτ.totalOrbitCount ≤ Nat.card Q := by
  have h1 := hτ.totalOrbitCount_eq_achiralCount_add_chiralOrbitCount
  have h2 := hτ.card_eq_achiralCount_add_two_mul_chiralOrbitCount
  omega

end Census

section Restrict

variable {Q : Type*} {τ : Q → Q}

/-- Restriction of an involution `hτ : Involutive τ` to the subtype `{q : Q // P q}` of a
`τ`-invariant predicate `P : Q → Prop` (`∀ q, P (τ q) ↔ P q`). -/
def restrict (hτ : Involutive τ) {P : Q → Prop} (hP : ∀ q : Q, P (τ q) ↔ P q) :
    {q : Q // P q} → {q : Q // P q} :=
  let _ := hτ
  fun u ↦ ⟨τ u.val, (hP u.val).mpr u.property⟩

/-- Definitional unfolding of `Function.Involutive.restrict`. -/
theorem restrict_def (hτ : Involutive τ) {P : Q → Prop} (hP : ∀ q : Q, P (τ q) ↔ P q) :
    hτ.restrict hP = fun u ↦ ⟨τ u.val, (hP u.val).mpr u.property⟩ :=
  by rfl

/-- Underlying value of `hτ.restrict hP u` in `Q`. -/
@[simp, grind =]
theorem coe_restrict_apply (hτ : Involutive τ) {P : Q → Prop} (hP : ∀ q : Q, P (τ q) ↔ P q)
    (u : {q : Q // P q}) :
    (hτ.restrict hP u : Q) = τ u.val :=
  by rfl

/-- The restricted map `hτ.restrict hP` is an involution on `{q : Q // P q}`. -/
theorem involutive_restrict (hτ : Involutive τ) {P : Q → Prop} (hP : ∀ q : Q, P (τ q) ↔ P q) :
    Involutive (hτ.restrict hP) :=
  fun u ↦ Subtype.ext (hτ u.val)

/-- Achirality on `{q : Q // P q}` under `hτ.restrict hP` agrees with achirality in `Q`. -/
@[grind =]
theorem isAchiral_restrict_iff (hτ : Involutive τ) {P : Q → Prop} (hP : ∀ q : Q, P (τ q) ↔ P q)
    {u : {q : Q // P q}} :
    IsAchiral (hτ.restrict hP) u ↔ IsAchiral τ u.val :=
  Subtype.ext_iff

/-- Chirality on `{q : Q // P q}` under `hτ.restrict hP` agrees with chirality in `Q`. -/
@[grind =]
theorem isChiral_restrict_iff (hτ : Involutive τ) {P : Q → Prop} (hP : ∀ q : Q, P (τ q) ↔ P q)
    {u : {q : Q // P q}} :
    IsChiral (hτ.restrict hP) u ↔ IsChiral τ u.val :=
  Subtype.ext_iff.not

/-- Census identities for the restricted involution `hτ.involutive_restrict hP` on a finite
`τ`-invariant subtype `{q : Q // P q}`. -/
theorem census_identities_restrict (hτ : Involutive τ) {P : Q → Prop}
    (hP : ∀ q : Q, P (τ q) ↔ P q) [Finite {q : Q // P q}] :
    2 * (hτ.involutive_restrict hP).chiralOrbitCount =
        Nat.card {u : {q : Q // P q} // IsChiral (hτ.restrict hP) u} ∧
      (hτ.involutive_restrict hP).totalOrbitCount =
        (hτ.involutive_restrict hP).achiralCount +
          (hτ.involutive_restrict hP).chiralOrbitCount ∧
      Nat.card {q : Q // P q} =
        (hτ.involutive_restrict hP).achiralCount +
          2 * (hτ.involutive_restrict hP).chiralOrbitCount ∧
      2 * (hτ.involutive_restrict hP).totalOrbitCount =
        Nat.card {q : Q // P q} + (hτ.involutive_restrict hP).achiralCount ∧
      (hτ.involutive_restrict hP).achiralCount ≤
        (hτ.involutive_restrict hP).totalOrbitCount ∧
      (hτ.involutive_restrict hP).totalOrbitCount ≤ Nat.card {q : Q // P q} :=
  let hτP := hτ.involutive_restrict hP
  ⟨hτP.two_mul_chiralOrbitCount,
   hτP.totalOrbitCount_eq_achiralCount_add_chiralOrbitCount,
   hτP.card_eq_achiralCount_add_two_mul_chiralOrbitCount,
   hτP.two_mul_totalOrbitCount_eq_card_add_achiralCount,
   hτP.achiralCount_le_totalOrbitCount,
   hτP.totalOrbitCount_le_card⟩

end Restrict

end Involutive

end Function
