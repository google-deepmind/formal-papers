module

public import PaperLib.Algebra.HomLie.Quotient

/-!
# Derived Series and Solvable Hom-Lie Algebras

Theory of the derived series, solvability, solvability class, and solvable series for
multiplicative Hom-Lie algebras over an arbitrary commutative ring `R`.

## Main declarations

- `HomLieSubalgebra.derived`, `HomLieSubalgebra.derivedIdeal`: the commutator subalgebra
  `[S, S]` of a Hom-Lie subalgebra `S`, which is a Hom-Lie ideal of `S`.
- `HomLieAlgebra.derivedSeries`: the derived series `L^(i)` of a multiplicative Hom-Lie algebra.
- `HomLieAlgebra.IsSolvable`, `HomLieAlgebra.IsSolvableOfClass`,
  `HomLieAlgebra.IsSolvableOfClassLe`: solvability and exact/bounded solvability class.
- `HomLieAlgebra.DescendingSeries`, `HomLieAlgebra.DescendingSeries.IsSolvable`: finite
  descending chains and solvable series (`L_{i+1}` ideal in `L_i` with `L_i ⧸ L_{i+1}` abelian).
- `HomLieAlgebra.abelian_quotient_iff_bracketSubmodule_le`,
  `HomLieAlgebra.isSolvableOfClassLe_iff_exists_solvableSeries`,
  `HomLieAlgebra.isSolvableOfClass_one_iff_isAbelian`: characterization of solvable series and
  minimality of the derived series.
- `HomLieAlgebra.derivedSeries_map`, `HomLieEquiv.isSolvableOfClass_iff`,
  `HomLieAlgebra.IsSolvableOfClassLe.subalgebra`, `HomLieAlgebra.IsSolvableOfClassLe.quotient`,
  `HomLieAlgebra.isSolvableOfClassLe_add_of_ideal`, `HomLieAlgebra.derivedSeries_prod`,
  `HomLieAlgebra.isSolvableOfClassLe_prod_max`: functoriality, closure under subalgebras,
  quotients, extensions, and direct products.

## References

* Shadi Shaqaqha, Nadeen Kdaisat, *Extraction Algorithm of Hom-Lie Algebras Based on Solvable
  and Nilpotent Groups*, arXiv:2303.14826 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open PaperLib

universe u v w

/-! ### 1. Derived Subalgebra and Derived Series -/

namespace HomLieSubalgebra

variable {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L]
variable {H : HomLieAlgebra R L}

/-- View a Hom-Lie subalgebra `S₂ ≤ S₁` that absorbs brackets from `S₁` as a Hom-Lie ideal of
`S₁.toHomLieAlgebra`. -/
def toIdealOfLe (S₂ : HomLieSubalgebra H) {S₁ : HomLieSubalgebra H} (_h : S₂ ≤ S₁)
    (hi : ∀ x ∈ S₂, ∀ y ∈ S₁, H.bracket x y ∈ S₂) : HomLieIdeal S₁.toHomLieAlgebra where
  toSubmodule := S₂.toSubmodule.comap S₁.toSubmodule.subtype
  twist_mem' {x} hx := by
    change H.twist x.val ∈ S₂
    exact S₂.twist_mem hx
  bracket_mem_left' {x y} hx := by
    change H.bracket x.val y.val ∈ S₂
    exact hi x.val hx y.val y.property

/-- Membership in `toIdealOfLe`. -/
@[simp]
theorem mem_toIdealOfLe (S₂ : HomLieSubalgebra H) {S₁ : HomLieSubalgebra H} (h : S₂ ≤ S₁)
    (hi : ∀ x ∈ S₂, ∀ y ∈ S₁, H.bracket x y ∈ S₂) (x : S₁) :
    x ∈ S₂.toIdealOfLe h hi ↔ (x : L) ∈ S₂ := Iff.rfl

section Derived

variable [H.IsMultiplicative]

/-- The derived Hom-Lie subalgebra `[S, S]` of a Hom-Lie subalgebra `S` in a multiplicative
Hom-Lie algebra `H`. -/
def derived (S : HomLieSubalgebra H) : HomLieSubalgebra H where
  toSubmodule := _root_.HomLieAlgebra.bracketSubmodule H S.toSubmodule S.toSubmodule
  twist_mem' {x} hx := _root_.HomLieAlgebra.bracketSubmodule_twist_le H
    (Submodule.map_le_iff_le_comap.mpr fun _ ha ↦ S.twist_mem ha)
    (Submodule.map_le_iff_le_comap.mpr fun _ ha ↦ S.twist_mem ha)
    (Submodule.mem_map_of_mem hx)
  bracket_mem' {x y} hx hy := by
    have hle : _root_.HomLieAlgebra.bracketSubmodule H S.toSubmodule S.toSubmodule ≤
        S.toSubmodule :=
      (_root_.HomLieAlgebra.bracketSubmodule_le_iff H).mpr fun _ ha _ hb ↦ S.bracket_mem ha hb
    exact _root_.HomLieAlgebra.bracket_mem_bracketSubmodule H (hle hx) (hle hy)

/-- Underlying submodule of `S.derived`. -/
@[simp]
theorem derived_toSubmodule (S : HomLieSubalgebra H) :
    S.derived.toSubmodule =
      _root_.HomLieAlgebra.bracketSubmodule H S.toSubmodule S.toSubmodule := rfl

/-- `[S, S] ≤ S`. -/
theorem derived_le (S : HomLieSubalgebra H) : S.derived ≤ S :=
  (_root_.HomLieAlgebra.bracketSubmodule_le_iff H).mpr fun _ ha _ hb ↦ S.bracket_mem ha hb

/-- Monotonicity of `HomLieSubalgebra.derived`. -/
theorem derived_mono {S₁ S₂ : HomLieSubalgebra H} (h : S₁ ≤ S₂) : S₁.derived ≤ S₂.derived :=
  _root_.HomLieAlgebra.bracketSubmodule_mono H h h

/-- `[S, S]` viewed as a Hom-Lie ideal of `S.toHomLieAlgebra`. -/
def derivedIdeal (S : HomLieSubalgebra H) : HomLieIdeal S.toHomLieAlgebra :=
  S.derived.toIdealOfLe S.derived_le fun _ hx _ hy ↦
    _root_.HomLieAlgebra.bracket_mem_bracketSubmodule H (S.derived_le hx) hy

/-- Membership in `S.derivedIdeal`. -/
@[simp]
theorem mem_derivedIdeal (S : HomLieSubalgebra H) (x : S) :
    x ∈ S.derivedIdeal ↔ (x : L) ∈ S.derived := Iff.rfl

/-- Image of `S.derived` under a Hom-Lie morphism `f : HomLieHom H H₂`. -/
theorem map_derived {L₂ : Type w} [AddCommGroup L₂] [Module R L₂]
    {H₂ : HomLieAlgebra R L₂} [H₂.IsMultiplicative]
    (f : HomLieHom H H₂) (S : HomLieSubalgebra H) :
    S.derived.map f = (S.map f).derived := by
  rw [← toSubmodule_inj, map_toSubmodule, derived_toSubmodule, derived_toSubmodule,
    map_toSubmodule, _root_.HomLieAlgebra.map_bracketSubmodule f S.toSubmodule S.toSubmodule]

end Derived

end HomLieSubalgebra

namespace HomLieAlgebra

section DerivedSeries

variable {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L]

/-- The *derived series* `L^(i)` of a multiplicative Hom-Lie algebra `H`, defined by
`L^(0) = L` and `L^(i + 1) = [L^(i), L^(i)]`. -/
def derivedSeries (H : HomLieAlgebra R L) [H.IsMultiplicative] : ℕ → HomLieSubalgebra H
  | 0 => ⊤
  | i + 1 => (derivedSeries H i).derived

/-- `L^(0) = ⊤`. -/
@[simp, grind =]
theorem derivedSeries_zero (H : HomLieAlgebra R L) [H.IsMultiplicative] :
    derivedSeries H 0 = ⊤ := rfl

/-- `L^(i + 1) = [L^(i), L^(i)]`. -/
@[simp, grind =]
theorem derivedSeries_succ (H : HomLieAlgebra R L) [H.IsMultiplicative] (i : ℕ) :
    derivedSeries H (i + 1) = (derivedSeries H i).derived := rfl

/-- Underlying submodule of `L^(i + 1)`. -/
@[simp]
theorem derivedSeries_succ_toSubmodule (H : HomLieAlgebra R L) [H.IsMultiplicative] (i : ℕ) :
    (derivedSeries H (i + 1)).toSubmodule =
      bracketSubmodule H (derivedSeries H i).toSubmodule (derivedSeries H i).toSubmodule := rfl

/-- `L^(i + 1) ≤ L^(i)`. -/
theorem derivedSeries_succ_le (H : HomLieAlgebra R L) [H.IsMultiplicative] (i : ℕ) :
    derivedSeries H (i + 1) ≤ derivedSeries H i :=
  (derivedSeries H i).derived_le

/-- The derived series is antitone: `i ≤ j → L^(j) ≤ L^(i)`. -/
theorem derivedSeries_antitone (H : HomLieAlgebra R L) [H.IsMultiplicative] :
    Antitone (derivedSeries H) :=
  antitone_nat_of_succ_le (derivedSeries_succ_le H)

/-- `L^(i + 1)` is a Hom-Lie ideal of `L^(i)`. -/
def derivedSeriesIdeal (H : HomLieAlgebra R L) [H.IsMultiplicative] (i : ℕ) :
    HomLieIdeal (derivedSeries H i).toHomLieAlgebra :=
  (derivedSeries H i).derivedIdeal

/-- A multiplicative Hom-Lie algebra `H` is *solvable of class at most `k`* if `L^(k) = {0}`. -/
def IsSolvableOfClassLe (H : HomLieAlgebra R L) [H.IsMultiplicative] (k : ℕ) : Prop :=
  derivedSeries H k = ⊥

/-- Unfolding lemma for `IsSolvableOfClassLe`. -/
theorem isSolvableOfClassLe_iff (H : HomLieAlgebra R L) [H.IsMultiplicative] (k : ℕ) :
    IsSolvableOfClassLe H k ↔ derivedSeries H k = ⊥ := Iff.rfl

/-- A multiplicative Hom-Lie algebra `H` is *solvable* if `L^(n) = {0}` for some `n : ℕ`. -/
def IsSolvable (H : HomLieAlgebra R L) [H.IsMultiplicative] : Prop :=
  ∃ n : ℕ, derivedSeries H n = ⊥

/-- Unfolding lemma for `IsSolvable`. -/
theorem isSolvable_iff (H : HomLieAlgebra R L) [H.IsMultiplicative] :
    IsSolvable H ↔ ∃ n : ℕ, IsSolvableOfClassLe H n := Iff.rfl

/-- A multiplicative Hom-Lie algebra `H` is *solvable of class `k`* if `L^(k) = {0}` and
(when `0 < k`) `L^(k - 1) ≠ {0}`. -/
def IsSolvableOfClass (H : HomLieAlgebra R L) [H.IsMultiplicative] (k : ℕ) : Prop :=
  derivedSeries H k = ⊥ ∧ (0 < k → derivedSeries H (k - 1) ≠ ⊥)

/-- Unfolding lemma for `IsSolvableOfClass`. -/
theorem isSolvableOfClass_iff (H : HomLieAlgebra R L) [H.IsMultiplicative] (k : ℕ) :
    IsSolvableOfClass H k ↔ derivedSeries H k = ⊥ ∧ (0 < k → derivedSeries H (k - 1) ≠ ⊥) :=
  Iff.rfl

/-- Solvable of class `k` implies solvable of class `≤ k`. -/
theorem IsSolvableOfClass.isSolvableOfClassLe {H : HomLieAlgebra R L} [H.IsMultiplicative]
    {k : ℕ} (hk : IsSolvableOfClass H k) : IsSolvableOfClassLe H k :=
  hk.1

/-- Solvable of class `k` implies solvable. -/
theorem IsSolvableOfClass.isSolvable {H : HomLieAlgebra R L} [H.IsMultiplicative]
    {k : ℕ} (hk : IsSolvableOfClass H k) : IsSolvable H :=
  ⟨k, hk.1⟩

/-- Solvable of class `≤ k` implies solvable. -/
theorem IsSolvableOfClassLe.isSolvable {H : HomLieAlgebra R L} [H.IsMultiplicative]
    {k : ℕ} (hk : IsSolvableOfClassLe H k) : IsSolvable H :=
  ⟨k, hk⟩

/-- Monotonicity of `IsSolvableOfClassLe`: if `k ≤ m` and `L^(k) = ⊥`, then `L^(m) = ⊥`. -/
theorem IsSolvableOfClassLe.mono {H : HomLieAlgebra R L} [H.IsMultiplicative]
    {k m : ℕ} (hk : IsSolvableOfClassLe H k) (hkm : k ≤ m) :
    IsSolvableOfClassLe H m :=
  le_bot_iff.mp ((derivedSeries_antitone H hkm).trans hk.le)

/-- `H` is solvable of class `0` if and only if `L` is subsingleton. -/
theorem isSolvableOfClass_zero_iff (H : HomLieAlgebra R L) [H.IsMultiplicative] :
    IsSolvableOfClass H 0 ↔ Subsingleton L := by
  rw [isSolvableOfClass_iff]
  simp only [derivedSeries_zero, lt_self_iff_false, IsEmpty.forall_iff, and_true,
    ← HomLieSubalgebra.toSubmodule_inj, HomLieSubalgebra.top_toSubmodule,
    HomLieSubalgebra.bot_toSubmodule]
  constructor
  · intro h
    refine ⟨fun x y ↦ sub_eq_zero.mp ((Submodule.mem_bot R).mp ?_)⟩
    rw [← h]
    exact trivial
  · intro _
    ext x
    simp [Subsingleton.elim x 0]

/-- Solvability of class `≤ 1` is equivalent to being abelian. -/
theorem isSolvableOfClassLe_one_iff_isAbelian (H : HomLieAlgebra R L) [H.IsMultiplicative] :
    IsSolvableOfClassLe H 1 ↔ H.IsAbelian := by
  rw [isSolvableOfClassLe_iff, ← HomLieSubalgebra.toSubmodule_inj,
    derivedSeries_succ_toSubmodule, derivedSeries_zero, HomLieSubalgebra.top_toSubmodule,
    HomLieSubalgebra.bot_toSubmodule, eq_bot_iff, bracketSubmodule_le_iff H,
    PaperLib.HomLieAlgebra.isAbelian_iff]
  simp

/-- For a nontrivial multiplicative Hom-Lie algebra, solvability of class `1` is equivalent to
being abelian. -/
theorem isSolvableOfClass_one_iff_isAbelian (H : HomLieAlgebra R L) [H.IsMultiplicative]
    [Nontrivial L] : IsSolvableOfClass H 1 ↔ H.IsAbelian := by
  rw [isSolvableOfClass_iff, ← isSolvableOfClassLe_iff, isSolvableOfClassLe_one_iff_isAbelian]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ hbot ↦ ?_⟩⟩
  rw [derivedSeries_zero] at hbot
  have hsub : Subsingleton L :=
    (isSolvableOfClass_zero_iff H).mp ⟨hbot, fun h0 ↦ absurd h0 (Nat.lt_irrefl 0)⟩
  obtain ⟨a, b, hab⟩ := ‹Nontrivial L›
  exact hab (Subsingleton.elim a b)

/-- Every solvable multiplicative Hom-Lie algebra has a unique minimal solvability class. -/
theorem IsSolvable.exists_isSolvableOfClass {H : HomLieAlgebra R L} [H.IsMultiplicative]
    (h : IsSolvable H) : ∃ k : ℕ, IsSolvableOfClass H k := by
  classical
  let k := Nat.find h
  have hk : derivedSeries H k = ⊥ := Nat.find_spec h
  refine ⟨k, hk, fun hpos hprev ↦ ?_⟩
  have hlt : k - 1 < k := Nat.sub_lt hpos zero_lt_one
  exact Nat.find_min h hlt hprev

/-- Uniqueness of the exact solvability class. -/
theorem IsSolvableOfClass.unique {H : HomLieAlgebra R L} [H.IsMultiplicative]
    {k m : ℕ} (hk : IsSolvableOfClass H k) (hm : IsSolvableOfClass H m) : k = m := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : k ≤ m - 1 := Nat.le_pred_of_lt hlt
    exact hm.2 (Nat.zero_lt_of_lt hlt) (hk.isSolvableOfClassLe.mono hle)
  · have hle : m ≤ k - 1 := Nat.le_pred_of_lt hgt
    exact hk.2 (Nat.zero_lt_of_lt hgt) (hm.isSolvableOfClassLe.mono hle)

end DerivedSeries

/-! ### 2. Abelian Quotients and Solvable Series -/

section SolvableSeries

variable {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L]

/-- **Abelian Quotient Criterion (ideal form)**: `L ⧸ I` is abelian if and only if
`[L, L] ≤ I`. -/
theorem abelian_quotient_iff_bracketSubmodule_le (H : HomLieAlgebra R L) (I : HomLieIdeal H) :
    (HomLieIdeal.Quotient.homLieAlgebra I).IsAbelian ↔
      bracketSubmodule H ⊤ ⊤ ≤ I.toSubmodule := by
  rw [PaperLib.HomLieAlgebra.isAbelian_iff, bracketSubmodule_le_iff H]
  constructor
  · intro h x _ y _
    have hq := h (Submodule.Quotient.mk x) (Submodule.Quotient.mk y)
    rwa [HomLieIdeal.Quotient.bracket_mk, Submodule.Quotient.mk_eq_zero] at hq
  · intro h q₁ q₂
    induction q₁ using Submodule.Quotient.induction_on with
    | _ x =>
      induction q₂ using Submodule.Quotient.induction_on with
      | _ y =>
        rw [HomLieIdeal.Quotient.bracket_mk, Submodule.Quotient.mk_eq_zero]
        exact h x trivial y trivial

/-- **Abelian Quotient Criterion (subalgebra form)**: a Hom-Lie subalgebra `S` is a Hom-Lie
ideal of `H` with abelian quotient `L ⧸ S` if and only if `[L, L] ≤ S`. -/
theorem isIdeal_and_abelian_quotient_iff (H : HomLieAlgebra R L) (S : HomLieSubalgebra H) :
    (∃ hI : ∀ x ∈ S, ∀ y : L, H.bracket x y ∈ S,
      (HomLieIdeal.Quotient.homLieAlgebra
        ⟨S.toSubmodule, S.twist_mem', fun {x _} hx ↦ hI x hx _⟩).IsAbelian) ↔
      bracketSubmodule H ⊤ ⊤ ≤ S.toSubmodule := by
  constructor
  · rintro ⟨hI, hab⟩
    exact (abelian_quotient_iff_bracketSubmodule_le H
      ⟨S.toSubmodule, S.twist_mem', fun {x _} hx ↦ hI x hx _⟩).mp hab
  · intro h
    have hI : ∀ x ∈ S, ∀ y : L, H.bracket x y ∈ S := fun x _ y ↦
      h ((bracketSubmodule_le_iff H).mp le_rfl x trivial y trivial)
    refine ⟨hI, (abelian_quotient_iff_bracketSubmodule_le H
      ⟨S.toSubmodule, S.twist_mem', fun {x _} hx ↦ hI x hx _⟩).mpr h⟩

/-- A finite descending series `L = L_0 ⊇ L_1 ⊇ ⋯ ⊇ L_n = {0}` of Hom-Lie subalgebras of `H`. -/
structure DescendingSeries (H : HomLieAlgebra R L) (n : ℕ) where
  /-- The `i`-th term `L_i` of the descending series. -/
  step : Fin (n + 1) → HomLieSubalgebra H
  /-- Initial condition `L_0 = L`. -/
  step_zero : step 0 = ⊤
  /-- Terminal condition `L_n = {0}`. -/
  step_last : step (Fin.last n) = ⊥
  /-- Monotonicity `L_{i+1} ≤ L_i` at each step. -/
  antitone : ∀ i : Fin n, step i.succ ≤ step i.castSucc

namespace DescendingSeries

/-- A finite descending series `L = L_0 ⊇ ⋯ ⊇ L_n = {0}` is a *solvable series* if for each
`i < n`, `L_{i+1}` is a Hom-Lie ideal of `L_i` and the quotient `L_i ⧸ L_{i+1}` is abelian. -/
def IsSolvable {H : HomLieAlgebra R L} {n : ℕ} (D : DescendingSeries H n) : Prop :=
  ∀ i : Fin n,
    ∃ hi : ∀ x ∈ D.step i.succ, ∀ y ∈ D.step i.castSucc, H.bracket x y ∈ D.step i.succ,
      (HomLieIdeal.Quotient.homLieAlgebra
        ((D.step i.succ).toIdealOfLe (D.antitone i) hi)).IsAbelian

/-- **Solvable Series Criterion**: a descending series `L = L_0 ⊇ ⋯ ⊇ L_n = {0}` is solvable
if and only if `[L_i, L_i] ≤ L_{i+1}` for all `i < n`. -/
theorem isSolvable_iff_bracket_le {H : HomLieAlgebra R L} {n : ℕ} (D : DescendingSeries H n) :
    D.IsSolvable ↔
      ∀ i : Fin n,
        bracketSubmodule H (D.step i.castSucc).toSubmodule (D.step i.castSucc).toSubmodule ≤
          (D.step i.succ).toSubmodule := by
  constructor
  · intro hD i
    obtain ⟨hi, hab⟩ := hD i
    have hq := (_root_.HomLieAlgebra.abelian_quotient_iff_bracketSubmodule_le
      (D.step i.castSucc).toHomLieAlgebra
      ((D.step i.succ).toIdealOfLe (D.antitone i) hi)).mp hab
    rw [bracketSubmodule_le_iff H]
    intro x hx y hy
    have hx' : (⟨x, hx⟩ : D.step i.castSucc) ∈ (⊤ : Submodule R (D.step i.castSucc)) := trivial
    have hy' : (⟨y, hy⟩ : D.step i.castSucc) ∈ (⊤ : Submodule R (D.step i.castSucc)) := trivial
    have hmem := bracket_mem_bracketSubmodule (D.step i.castSucc).toHomLieAlgebra hx' hy'
    exact hq hmem
  · intro h
    rw [IsSolvable]
    intro i
    have hi : ∀ x ∈ D.step i.succ, ∀ y ∈ D.step i.castSucc, H.bracket x y ∈ D.step i.succ :=
      fun x hx y hy ↦ h i (bracket_mem_bracketSubmodule H (D.antitone i hx) hy)
    refine ⟨hi, (_root_.HomLieAlgebra.abelian_quotient_iff_bracketSubmodule_le
      (D.step i.castSucc).toHomLieAlgebra
      ((D.step i.succ).toIdealOfLe (D.antitone i) hi)).mpr ?_⟩
    rw [bracketSubmodule_le_iff (D.step i.castSucc).toHomLieAlgebra]
    rintro ⟨x, hx⟩ _ ⟨y, hy⟩ _
    exact h i (bracket_mem_bracketSubmodule H hx hy)

end DescendingSeries

/-- **Minimality of the Derived Series**: if `L = L_0 ⊇ ⋯ ⊇ L_n = {0}` is a solvable series,
then `L^(i) ≤ L_i` for every `i ≤ n`. -/
theorem derivedSeries_le_of_isSolvable {H : HomLieAlgebra R L} [H.IsMultiplicative]
    {n : ℕ} (D : DescendingSeries H n) (hD : D.IsSolvable) (i : Fin (n + 1)) :
    derivedSeries H i.val ≤ D.step i := by
  have hbr := (D.isSolvable_iff_bracket_le).mp hD
  rcases i with ⟨k, hk⟩
  induction k with
  | zero =>
    change derivedSeries H 0 ≤ D.step 0
    rw [derivedSeries_zero, D.step_zero]
  | succ j ih =>
    have hjlt : j < n := Nat.lt_of_succ_lt_succ hk
    have hstep := ih (Nat.lt_succ_of_lt hjlt)
    change derivedSeries H (j + 1) ≤ D.step ⟨j + 1, hk⟩
    rw [derivedSeries_succ]
    refine le_trans (HomLieSubalgebra.derived_mono hstep) ?_
    exact hbr ⟨j, hjlt⟩

/-- The truncated derived series as a `DescendingSeries k` whenever `H.IsSolvableOfClassLe k`. -/
def derivedSeriesTrunc (H : HomLieAlgebra R L) [H.IsMultiplicative]
    {k : ℕ} (hk : IsSolvableOfClassLe H k) : DescendingSeries H k where
  step i := derivedSeries H i.val
  step_zero := rfl
  step_last := hk
  antitone i := derivedSeries_succ_le H i.val

/-- The truncated derived series is always a solvable series. -/
theorem isSolvable_derivedSeriesTrunc (H : HomLieAlgebra R L) [H.IsMultiplicative]
    {k : ℕ} (hk : IsSolvableOfClassLe H k) : (derivedSeriesTrunc H hk).IsSolvable := by
  rw [DescendingSeries.isSolvable_iff_bracket_le]
  intro i
  exact le_rfl

/-- `H` is solvable of class `≤ k` if and only if `H` admits a solvable series of length `k`. -/
theorem isSolvableOfClassLe_iff_exists_solvableSeries (H : HomLieAlgebra R L) [H.IsMultiplicative]
    (k : ℕ) : IsSolvableOfClassLe H k ↔ ∃ D : DescendingSeries H k, D.IsSolvable := by
  constructor
  · intro hk
    exact ⟨derivedSeriesTrunc H hk, isSolvable_derivedSeriesTrunc H hk⟩
  · rintro ⟨D, hD⟩
    have hle := derivedSeries_le_of_isSolvable D hD (Fin.last k)
    rw [Fin.val_last, D.step_last] at hle
    exact le_bot_iff.mp hle

end SolvableSeries

/-! ### 3. Functoriality, Subalgebras, Quotients, Extensions, and Products -/

section Closure

variable {R : Type u} [CommRing R]

/-- **Morphisms and derived series**: for any `f : HomLieHom H H₂` between multiplicative Hom-Lie
algebras, `f (L₁^(i)) = (f(L₁))^(i)` inside `H₂`. -/
theorem derivedSeries_map {L₁ : Type v} {L₂ : Type w}
    [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]
    {H₁ : HomLieAlgebra R L₁} {H₂ : HomLieAlgebra R L₂}
    [H₁.IsMultiplicative] [H₂.IsMultiplicative]
    (f : HomLieHom H₁ H₂) (i : ℕ) :
    (derivedSeries H₁ i).map f =
      (derivedSeries (_root_.HomLieHom.range f).toHomLieAlgebra i).map
        (_root_.HomLieHom.range f).incl := by
  induction i with
  | zero =>
    ext y
    simp only [derivedSeries_zero, HomLieSubalgebra.mem_map, HomLieSubalgebra.mem_top, true_and,
      HomLieSubalgebra.incl_apply]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨⟨f x, (_root_.HomLieHom.mem_range f).mpr ⟨x, rfl⟩⟩, hx⟩,
      fun ⟨⟨_, hx⟩, hy⟩ ↦ by
        obtain ⟨x, rfl⟩ := (_root_.HomLieHom.mem_range f).mp hx
        exact ⟨x, hy⟩⟩
  | succ k ih =>
    rw [derivedSeries_succ, HomLieSubalgebra.map_derived, ih, derivedSeries_succ,
      HomLieSubalgebra.map_derived]

/-- For a surjective morphism `f : HomLieHom H₁ H₂`, `f (L₁^(i)) = L₂^(i)`. -/
theorem derivedSeries_map_of_surjective {L₁ : Type v} {L₂ : Type w}
    [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]
    {H₁ : HomLieAlgebra R L₁} {H₂ : HomLieAlgebra R L₂}
    [H₁.IsMultiplicative] [H₂.IsMultiplicative]
    (f : HomLieHom H₁ H₂) (hf : Function.Surjective f) (i : ℕ) :
    (derivedSeries H₁ i).map f = derivedSeries H₂ i := by
  induction i with
  | zero =>
    rw [derivedSeries_zero, derivedSeries_zero]
    exact _root_.HomLieHom.range_eq_top_of_surjective f hf
  | succ k ih =>
    rw [derivedSeries_succ, HomLieSubalgebra.map_derived, ih, derivedSeries_succ]

/-- Image of a Hom-Lie subalgebra `S` of `L₁` under `HomLieSubalgebra.incl` satisfies
`(S^(i)) ⊆ L₁^(i)`. -/
theorem derivedSeries_subalgebra_le {L : Type v} [AddCommGroup L] [Module R L]
    {H : HomLieAlgebra R L} [H.IsMultiplicative] (S : HomLieSubalgebra H) (i : ℕ) :
    (derivedSeries S.toHomLieAlgebra i).map S.incl ≤ derivedSeries H i := by
  induction i with
  | zero => exact le_top
  | succ k ih =>
    rw [derivedSeries_succ, HomLieSubalgebra.map_derived, derivedSeries_succ]
    exact HomLieSubalgebra.derived_mono ih

/-- Monotonicity of derived series along inclusions of Hom-Lie subalgebras. -/
theorem derivedSeries_subalgebra_mono {L : Type v} [AddCommGroup L] [Module R L]
    {H : HomLieAlgebra R L} [H.IsMultiplicative] {S₁ S₂ : HomLieSubalgebra H} (h : S₁ ≤ S₂)
    (i : ℕ) :
    (derivedSeries S₁.toHomLieAlgebra i).map S₁.incl ≤
      (derivedSeries S₂.toHomLieAlgebra i).map S₂.incl := by
  induction i with
  | zero =>
    intro y hy
    obtain ⟨x, _, rfl⟩ := (HomLieSubalgebra.mem_map S₁.incl _).mp hy
    exact (HomLieSubalgebra.mem_map S₂.incl _).mpr ⟨⟨x.val, h x.property⟩, trivial, rfl⟩
  | succ k ih =>
    rw [derivedSeries_succ, HomLieSubalgebra.map_derived, derivedSeries_succ,
      HomLieSubalgebra.map_derived]
    exact HomLieSubalgebra.derived_mono ih

/-- Iterated derived series identity `L^(m + k) = (L^(m))^(k)`. -/
theorem derivedSeries_add {L : Type v} [AddCommGroup L] [Module R L]
    (H : HomLieAlgebra R L) [H.IsMultiplicative] (m k : ℕ) :
    derivedSeries H (m + k) =
      (derivedSeries (derivedSeries H m).toHomLieAlgebra k).map
        (derivedSeries H m).incl := by
  induction k with
  | zero =>
    ext x
    simp [derivedSeries_zero]
  | succ j ih =>
    rw [← Nat.add_assoc, derivedSeries_succ, ih, derivedSeries_succ,
      HomLieSubalgebra.map_derived]

/-- If `H₁` is solvable of class `≤ k` and `f : HomLieHom H₁ H₂`, then `f.range` is solvable of
class `≤ k`. -/
theorem IsSolvableOfClassLe.range {L₁ : Type v} {L₂ : Type w}
    [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]
    {H₁ : HomLieAlgebra R L₁} {H₂ : HomLieAlgebra R L₂}
    [H₁.IsMultiplicative] [H₂.IsMultiplicative]
    {k : ℕ} (hk : IsSolvableOfClassLe H₁ k) (f : HomLieHom H₁ H₂) :
    IsSolvableOfClassLe (_root_.HomLieHom.range f).toHomLieAlgebra k := by
  rw [isSolvableOfClassLe_iff] at hk ⊢
  have himg : (derivedSeries (_root_.HomLieHom.range f).toHomLieAlgebra k).map
      (_root_.HomLieHom.range f).incl = ⊥ := by
    rw [← derivedSeries_map f k, hk]
    ext y
    simp [eq_comm]
  ext ⟨x, hx⟩
  simp only [HomLieSubalgebra.mem_bot]
  constructor
  · intro hxmem
    have hmem : x ∈ (derivedSeries (_root_.HomLieHom.range f).toHomLieAlgebra k).map
        (_root_.HomLieHom.range f).incl :=
      (HomLieSubalgebra.mem_map (_root_.HomLieHom.range f).incl _).mpr ⟨⟨x, hx⟩, hxmem, rfl⟩
    rw [himg, HomLieSubalgebra.mem_bot] at hmem
    exact Subtype.ext hmem
  · intro h0
    rw [h0]
    exact zero_mem _

/-- Every Hom-Lie subalgebra of a solvable Hom-Lie algebra of class `≤ k` is solvable of class
`≤ k`. -/
theorem IsSolvableOfClassLe.subalgebra {L : Type v} [AddCommGroup L] [Module R L]
    {H : HomLieAlgebra R L} [H.IsMultiplicative]
    {k : ℕ} (hk : IsSolvableOfClassLe H k) (S : HomLieSubalgebra H) :
    IsSolvableOfClassLe S.toHomLieAlgebra k := by
  rw [isSolvableOfClassLe_iff] at hk ⊢
  have hle : (derivedSeries S.toHomLieAlgebra k).map S.incl ≤ ⊥ :=
    (derivedSeries_subalgebra_le S k).trans hk.le
  ext ⟨x, hx⟩
  simp only [HomLieSubalgebra.mem_bot]
  constructor
  · intro hxmem
    have hmem : (S.incl ⟨x, hx⟩ : L) ∈ (⊥ : HomLieSubalgebra H) :=
      hle ((HomLieSubalgebra.mem_map S.incl _).mpr ⟨⟨x, hx⟩, hxmem, rfl⟩)
    exact Subtype.ext ((HomLieSubalgebra.mem_bot).mp hmem)
  · intro h0
    rw [h0]
    exact zero_mem _

/-- Every Hom-Lie subalgebra of a solvable Hom-Lie algebra is solvable. -/
theorem IsSolvable.subalgebra {L : Type v} [AddCommGroup L] [Module R L]
    {H : HomLieAlgebra R L} [H.IsMultiplicative] (h : IsSolvable H) (S : HomLieSubalgebra H) :
    IsSolvable S.toHomLieAlgebra :=
  let ⟨k, (hk : IsSolvableOfClassLe H k)⟩ := h
  ⟨k, hk.subalgebra S⟩

/-- Every quotient of a solvable Hom-Lie algebra of class `≤ k` is solvable of class `≤ k`. -/
theorem IsSolvableOfClassLe.quotient {L : Type v} [AddCommGroup L] [Module R L]
    {H : HomLieAlgebra R L} [H.IsMultiplicative]
    {k : ℕ} (hk : IsSolvableOfClassLe H k) (I : HomLieIdeal H) :
    IsSolvableOfClassLe (HomLieIdeal.Quotient.homLieAlgebra I) k := by
  rw [isSolvableOfClassLe_iff] at hk ⊢
  rw [← derivedSeries_map_of_surjective I.mkQ I.mkQ_surjective k, hk]
  ext q
  simp [eq_comm]

/-- Every quotient of a solvable Hom-Lie algebra is solvable. -/
theorem IsSolvable.quotient {L : Type v} [AddCommGroup L] [Module R L]
    {H : HomLieAlgebra R L} [H.IsMultiplicative] (h : IsSolvable H) (I : HomLieIdeal H) :
    IsSolvable (HomLieIdeal.Quotient.homLieAlgebra I) :=
  let ⟨k, (hk : IsSolvableOfClassLe H k)⟩ := h
  ⟨k, hk.quotient I⟩

/-- **Extension Theorem for Solvability**: if `I` is a Hom-Lie ideal solvable of class `≤ k` and
`L ⧸ I` is solvable of class `≤ m`, then `L` is solvable of class `≤ k + m`. -/
theorem isSolvableOfClassLe_add_of_ideal {L : Type v} [AddCommGroup L] [Module R L]
    {H : HomLieAlgebra R L} [H.IsMultiplicative] (I : HomLieIdeal H) {k m : ℕ}
    (hk : IsSolvableOfClassLe I.toHomLieAlgebra k)
    (hm : IsSolvableOfClassLe (HomLieIdeal.Quotient.homLieAlgebra I) m) :
    IsSolvableOfClassLe H (k + m) := by
  have hsub : derivedSeries H m ≤ I.toHomLieSubalgebra := by
    intro x hx
    have hq : I.mkQ x ∈ (derivedSeries H m).map I.mkQ :=
      (HomLieSubalgebra.mem_map I.mkQ _).mpr ⟨x, hx, rfl⟩
    rw [derivedSeries_map_of_surjective I.mkQ I.mkQ_surjective m, hm] at hq
    rw [HomLieSubalgebra.mem_bot] at hq
    exact I.ker_mkQ ▸ (_root_.HomLieHom.mem_ker I.mkQ).mpr hq
  rw [isSolvableOfClassLe_iff, Nat.add_comm k m, derivedSeries_add]
  refine le_bot_iff.mp ((derivedSeries_subalgebra_mono hsub k).trans ?_)
  change ((derivedSeries I.toHomLieAlgebra k).map I.incl) ≤ ⊥
  rw [hk]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := (HomLieSubalgebra.mem_map I.incl _).mp hy
  rw [HomLieSubalgebra.mem_bot] at hx ⊢
  rw [hx, map_zero]

/-- If `I` and `L ⧸ I` are solvable, then `L` is solvable. -/
theorem isSolvable_of_ideal {L : Type v} [AddCommGroup L] [Module R L]
    {H : HomLieAlgebra R L} [H.IsMultiplicative] (I : HomLieIdeal H)
    (hI : IsSolvable I.toHomLieAlgebra)
    (hq : IsSolvable (HomLieIdeal.Quotient.homLieAlgebra I)) : IsSolvable H :=
  let ⟨k, hk⟩ := hI
  let ⟨m, hm⟩ := hq
  ⟨k + m, isSolvableOfClassLe_add_of_ideal I hk hm⟩

/-- Derived series of a direct product `(L₁ × L₂)^(i) = L₁^(i) × L₂^(i)`. -/
theorem derivedSeries_prod {L₁ : Type v} {L₂ : Type w}
    [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]
    (H₁ : HomLieAlgebra R L₁) (H₂ : HomLieAlgebra R L₂)
    [H₁.IsMultiplicative] [H₂.IsMultiplicative] (i : ℕ) :
    (derivedSeries (H₁.prod H₂) i).toSubmodule =
      (derivedSeries H₁ i).toSubmodule.prod (derivedSeries H₂ i).toSubmodule := by
  induction i with
  | zero =>
    ext ⟨x, y⟩
    simp
  | succ k ih =>
    rw [derivedSeries_succ_toSubmodule, ih, _root_.HomLieAlgebra.bracketSubmodule_prod]
    rfl

/-- Product of solvable Hom-Lie algebras of classes `≤ k` and `≤ m` is solvable of class
`≤ max k m`. -/
theorem isSolvableOfClassLe_prod_max {L₁ : Type v} {L₂ : Type w}
    [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]
    {H₁ : HomLieAlgebra R L₁} {H₂ : HomLieAlgebra R L₂}
    [H₁.IsMultiplicative] [H₂.IsMultiplicative] {k m : ℕ}
    (hk : IsSolvableOfClassLe H₁ k) (hm : IsSolvableOfClassLe H₂ m) :
    IsSolvableOfClassLe (H₁.prod H₂) (max k m) := by
  rw [isSolvableOfClassLe_iff, ← HomLieSubalgebra.toSubmodule_inj, derivedSeries_prod,
    HomLieSubalgebra.bot_toSubmodule]
  have h1 : (derivedSeries H₁ (max k m)).toSubmodule = ⊥ := by
    rw [← HomLieSubalgebra.bot_toSubmodule, HomLieSubalgebra.toSubmodule_inj]
    exact hk.mono (le_max_left k m)
  have h2 : (derivedSeries H₂ (max k m)).toSubmodule = ⊥ := by
    rw [← HomLieSubalgebra.bot_toSubmodule, HomLieSubalgebra.toSubmodule_inj]
    exact hm.mono (le_max_right k m)
  rw [h1, h2]
  ext ⟨x, y⟩
  simp

/-- Product of solvable Hom-Lie algebras of classes `≤ k` and `≤ m` is solvable of class
`≤ k + m`. -/
theorem isSolvableOfClassLe_prod {L₁ : Type v} {L₂ : Type w}
    [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]
    {H₁ : HomLieAlgebra R L₁} {H₂ : HomLieAlgebra R L₂}
    [H₁.IsMultiplicative] [H₂.IsMultiplicative] {k m : ℕ}
    (hk : IsSolvableOfClassLe H₁ k) (hm : IsSolvableOfClassLe H₂ m) :
    IsSolvableOfClassLe (H₁.prod H₂) (k + m) :=
  (isSolvableOfClassLe_prod_max hk hm).mono (max_le (Nat.le_add_right k m) (Nat.le_add_left m k))

/-- Direct product of two solvable Hom-Lie algebras is solvable. -/
theorem isSolvable_prod {L₁ : Type v} {L₂ : Type w}
    [AddCommGroup L₁] [Module R L₁] [AddCommGroup L₂] [Module R L₂]
    {H₁ : HomLieAlgebra R L₁} {H₂ : HomLieAlgebra R L₂}
    [H₁.IsMultiplicative] [H₂.IsMultiplicative]
    (h₁ : IsSolvable H₁) (h₂ : IsSolvable H₂) : IsSolvable (H₁.prod H₂) :=
  let ⟨k, hk⟩ := h₁
  let ⟨m, hm⟩ := h₂
  ⟨max k m, isSolvableOfClassLe_prod_max hk hm⟩

end Closure

end HomLieAlgebra

namespace HomLieEquiv

variable {R : Type u} [CommRing R]
variable {L₁ : Type v} [AddCommGroup L₁] [Module R L₁]
variable {L₂ : Type w} [AddCommGroup L₂] [Module R L₂]
variable {H₁ : HomLieAlgebra R L₁} {H₂ : HomLieAlgebra R L₂}

/-- Forward image of the derived series under a `HomLieEquiv`. -/
theorem derivedSeries_map [H₁.IsMultiplicative] [H₂.IsMultiplicative]
    (e : HomLieEquiv H₁ H₂) (i : ℕ) :
    (_root_.HomLieAlgebra.derivedSeries H₁ i).map e.toHomLieHom =
      _root_.HomLieAlgebra.derivedSeries H₂ i :=
  _root_.HomLieAlgebra.derivedSeries_map_of_surjective
    e.toHomLieHom e.toLinearEquiv.surjective i

/-- `IsSolvableOfClassLe` transfers along a `HomLieEquiv`. -/
theorem isSolvableOfClassLe_iff [H₁.IsMultiplicative] [H₂.IsMultiplicative]
    (e : HomLieEquiv H₁ H₂) (k : ℕ) :
    _root_.HomLieAlgebra.IsSolvableOfClassLe H₁ k ↔
      _root_.HomLieAlgebra.IsSolvableOfClassLe H₂ k := by
  constructor
  · intro hk
    rw [_root_.HomLieAlgebra.isSolvableOfClassLe_iff, ← derivedSeries_map e k, hk]
    ext y
    simp [eq_comm]
  · intro hk
    rw [_root_.HomLieAlgebra.isSolvableOfClassLe_iff] at hk ⊢
    rw [← derivedSeries_map e.symm k, hk]
    ext x
    simp [eq_comm]

/-- `IsSolvableOfClass` transfers along a `HomLieEquiv`. -/
theorem isSolvableOfClass_iff [H₁.IsMultiplicative] [H₂.IsMultiplicative]
    (e : HomLieEquiv H₁ H₂) (k : ℕ) :
    _root_.HomLieAlgebra.IsSolvableOfClass H₁ k ↔
      _root_.HomLieAlgebra.IsSolvableOfClass H₂ k := by
  simp only [_root_.HomLieAlgebra.isSolvableOfClass_iff, ne_eq,
    ← _root_.HomLieAlgebra.isSolvableOfClassLe_iff]
  rw [isSolvableOfClassLe_iff e k, isSolvableOfClassLe_iff e (k - 1)]

/-- `IsSolvable` transfers along a `HomLieEquiv`. -/
theorem isSolvable_iff [H₁.IsMultiplicative] [H₂.IsMultiplicative]
    (e : HomLieEquiv H₁ H₂) :
    _root_.HomLieAlgebra.IsSolvable H₁ ↔ _root_.HomLieAlgebra.IsSolvable H₂ := by
  simp only [_root_.HomLieAlgebra.isSolvable_iff, isSolvableOfClassLe_iff e]

end HomLieEquiv
