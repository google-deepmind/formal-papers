module

public import PaperLib.NumberTheory.LocalField.BoundedDegree
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Padics.Complex
public import TauCeti.NumberTheory.LocalField.InertiaDegree
public import TauCeti.NumberTheory.LocalField.RamificationIndex

import PaperLib.NumberTheory.Height.Resultant
import PaperLib.NumberTheory.NumberField.NormValuation
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.NumberTheory.SumPrimeReciprocals
import TauCeti.NumberTheory.Height.FiniteOrder
import TauCeti.NumberTheory.Height.NumberField
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.NumberTheory.NumberField.AutomorphismAction
import TauCeti.NumberTheory.NumberField.FiniteGaloisIntermediateField
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.Kummer.LocalUnit

/-!
# Bombieri–Zannier Local Criterion for the Northcott Property

For a Galois extension $L / \mathbb{Q}$, let $S(L)$ be the set of rational primes $p$ for which
$L$ embeds into a finite extension of $\mathbb{Q}_p$, and for each $p \in S(L)$ let $e_p$ and
$f_p$ be the ramification index and inertia degree of the local closure $\mathbb{Q}_p(\iota(L))$
over $\mathbb{Q}_p$ (canonically independent of the embedding $\iota$ because $L / \mathbb{Q}$ is
normal). Bombieri and Zannier's local criterion states that
\[
  \liminf_{\alpha \in L} H(\alpha)
    \ge \exp\left(\frac{1}{2} \sum_{p \in S(L)} \frac{\log p}{e_p (p^{f_p} + 1)}\right),
\]
and in particular $L$ has the Northcott property whenever the series diverges.

## Main declarations

* `Field.erealExp`, `Field.erealExp_bot`, `Field.erealExp_top`, `Field.erealExp_coe`,
  `Field.erealExp_strictMono`: extended-real exponential with `⊥ ↦ 0` and `⊤ ↦ ⊤`.
* `Field.bombieriZannierLocalPrimes`, `Field.mem_bombieriZannierLocalPrimes_iff`,
  `Field.mem_bombieriZannierLocalPrimes_iff_of_prime`,
  `Field.mem_bombieriZannierLocalPrimes_iff_exists_finite_extension`: the prime set $S(L)$.
* `Field.bzLocalClosure`, `Field.bzFieldRamificationIdx`, `Field.bzFieldInertiaDeg`,
  `Field.bzLocalRamificationIdx`, `Field.bzLocalInertiaDeg`, `Field.bzLocalTerm`,
  `Field.bzLocalField_eq_of_isGalois`, `Field.bzLocalRamificationIdx_eq_of_embedding`,
  `Field.bzLocalInertiaDeg_eq_of_embedding`: local closure $\mathbb{Q}_p(\iota(L))$, local
  invariants $e_p, f_p$, canonical Galois invariance, and local series terms.
* `Field.half_sum_bzLocalTerm_le_log_of_infinite`: finite-subset height bound via
  Vandermonde–Hadamard at infinite places and pigeonhole/Cauchy–Schwarz at $p \in T$.
* `Field.erealExp_half_tsum_bzLocalTerm_le_liminf`,
  `Field.exp_half_tsum_bzLocalTerm_le_liminf_ereal`,
  `Field.exp_half_tsum_bzLocalTerm_le_liminf`,
  `Field.finite_setOfPred_absMulHeight₁_le_of_not_summable`,
  `Field.tendsto_absMulHeight₁_cofinite_atTop_of_not_summable`,
  `Field.liminf_absMulHeight₁_eq_top_of_not_summable`,
  `Field.liminf_absMulHeight₁_eq_top_of_tsum_ennreal_eq_top`: all convergent, divergent, and
  unified `EReal` forms of the Bombieri–Zannier local criterion.
* `Field.bombieriZannierLocalPrimes_rat`, `Field.bzLocalRamificationIdx_rat`,
  `Field.bzLocalInertiaDeg_rat`, `Field.bzLocalTerm_rat`,
  `Field.not_summable_bzLocalTerm_rat`, `Field.finite_setOfPred_absMulHeight₁_le_rat`,
  `Field.tendsto_absMulHeight₁_rat_cofinite_atTop`,
  `Field.liminf_absMulHeight₁_rat_eq_top`: concrete witness over `ℚ`.

## References

* Martin Widmer, *On the Northcott property for infinite extensions*, arXiv:2310.11337 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open Filter IntermediateField IsDedekindDomain NumberField
open scoped ENNReal NumberField ValuativeRel

namespace Field

/-! ### 1. Extended-real exponential `Field.erealExp` -/

section ERealExp

/-- Exponential function on `EReal`, sending `⊥ ↦ 0`, `⊤ ↦ ⊤`, and `(r : ℝ) ↦ Real.exp r`. -/
noncomputable def erealExp : EReal → EReal
  | ⊥ => 0
  | ⊤ => ⊤
  | (r : ℝ) => (Real.exp r : EReal)

/-- Unfolding lemma for `Field.erealExp`. -/
theorem erealExp_def (x : EReal) :
    erealExp x = match x with | ⊥ => 0 | ⊤ => ⊤ | (r : ℝ) => (Real.exp r : EReal) := by
  unfold erealExp; rfl

@[simp] theorem erealExp_bot : erealExp ⊥ = 0 := by unfold erealExp; rfl

@[simp] theorem erealExp_top : erealExp ⊤ = ⊤ := by unfold erealExp; rfl

@[simp] theorem erealExp_coe (r : ℝ) : erealExp (r : EReal) = (Real.exp r : EReal) := by
  unfold erealExp; rfl

@[simp] theorem erealExp_zero : erealExp 0 = 1 := by
  rw [← EReal.coe_zero, erealExp_coe, Real.exp_zero, EReal.coe_one]

theorem erealExp_nonneg (x : EReal) : 0 ≤ erealExp x := by
  cases x with | bot => simp | coe r => exact EReal.coe_nonneg.mpr (Real.exp_pos r).le | top => simp

/-- `Field.erealExp` is strictly increasing on `EReal`. -/
theorem erealExp_strictMono : StrictMono erealExp := fun x y hxy ↦ by
  cases x <;> cases y <;>
    simp_all [erealExp_coe, Real.exp_pos, EReal.coe_pos, Real.exp_lt_exp, EReal.coe_lt_coe_iff]

theorem erealExp_mono : Monotone erealExp := erealExp_strictMono.monotone

@[simp] theorem erealExp_le_erealExp {x y : EReal} : erealExp x ≤ erealExp y ↔ x ≤ y :=
  erealExp_strictMono.le_iff_le

@[simp] theorem erealExp_lt_erealExp {x y : EReal} : erealExp x < erealExp y ↔ x < y :=
  erealExp_strictMono.lt_iff_lt

@[simp] theorem erealExp_eq_top_iff {x : EReal} : erealExp x = ⊤ ↔ x = ⊤ := by cases x <;> simp

@[simp] theorem erealExp_eq_zero_iff {x : EReal} : erealExp x = 0 ↔ x = ⊥ := by
  cases x with | bot => simp | coe r => simp [(Real.exp_pos r).ne'] | top => simp
end ERealExp

/-! ### 2. Canonical Bombieri–Zannier prime set `S(L)` and local invariants `e_p`, `f_p` -/

section LocalInvariants

/-- The set $S(L)$ of rational primes $p$ such that $L$ embeds into a finite extension of
$\mathbb{Q}_p$ inside $\overline{\mathbb{Q}_p}$. -/
@[expose] def bombieriZannierLocalPrimes (L : Type*) [Field L] [Algebra ℚ L] : Set ℕ :=
  {p : ℕ | p.Prime ∧ ∀ [Fact p.Prime],
    ∃ (E : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])),
      FiniteDimensional ℚ_[p] E ∧ Nonempty (L →ₐ[ℚ] E)}

/-- Unfolding lemma for `Field.bombieriZannierLocalPrimes`. -/
theorem bombieriZannierLocalPrimes_def (L : Type*) [Field L] [Algebra ℚ L] :
    bombieriZannierLocalPrimes L =
      {p : ℕ | p.Prime ∧ ∀ [Fact p.Prime],
        ∃ (E : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])),
          FiniteDimensional ℚ_[p] E ∧ Nonempty (L →ₐ[ℚ] E)} := by
  unfold bombieriZannierLocalPrimes; rfl

@[simp, grind =]
theorem mem_bombieriZannierLocalPrimes_iff {L : Type*} [Field L] [Algebra ℚ L] {p : ℕ} :
    p ∈ bombieriZannierLocalPrimes L ↔
      p.Prime ∧ ∀ [Fact p.Prime],
        ∃ (E : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])),
          FiniteDimensional ℚ_[p] E ∧ Nonempty (L →ₐ[ℚ] E) := by
  unfold bombieriZannierLocalPrimes; rfl

/-- Characterization of `p ∈ bombieriZannierLocalPrimes L` when `[Fact p.Prime]` is in context. -/
theorem mem_bombieriZannierLocalPrimes_iff_of_prime {L : Type*} [Field L] [Algebra ℚ L]
    {p : ℕ} [hp : Fact p.Prime] :
    p ∈ bombieriZannierLocalPrimes L ↔
      ∃ (E : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])),
        FiniteDimensional ℚ_[p] E ∧ Nonempty (L →ₐ[ℚ] E) :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨hp.out, fun {_} ↦ h⟩⟩

theorem prime_of_mem_bombieriZannierLocalPrimes {L : Type*} [Field L] [Algebra ℚ L]
    {p : ℕ} (hp : p ∈ bombieriZannierLocalPrimes L) : p.Prime := hp.1

/-- Any embedding of `L` into an arbitrary finite field extension `E / ℚ_[p]` witnesses
`p ∈ bombieriZannierLocalPrimes L`. -/
theorem mem_bombieriZannierLocalPrimes_of_finite_extension {L : Type*} [Field L] [Algebra ℚ L]
    {p : ℕ} (hp : p.Prime) {E : Type*} [Field E] [Fact p.Prime]
    [Algebra ℚ_[p] E] [Module.Finite ℚ_[p] E] (ι : L →+* E) :
    p ∈ bombieriZannierLocalPrimes L := by
  let φ : E →ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p] := IsAlgClosed.lift
  exact ⟨hp, fun {_} ↦ ⟨φ.fieldRange, Module.Finite.equiv φ.equivFieldRange.toLinearEquiv,
    ⟨(φ.equivFieldRange.toRingHom.comp ι).toRatAlgHom⟩⟩⟩

/-- `p ∈ bombieriZannierLocalPrimes L` if and only if `p` is prime and `L` embeds into some
finite field extension `E` of `ℚ_[p]` (in any universe `v`). -/
theorem mem_bombieriZannierLocalPrimes_iff_exists_finite_extension.{u, v} (L : Type u) [Field L]
    [Algebra ℚ L] {p : ℕ} :
    p ∈ bombieriZannierLocalPrimes L ↔
      p.Prime ∧ ∀ [Fact p.Prime],
        ∃ (E : Type v) (_ : Field E) (_ : Algebra ℚ_[p] E) (_ : Module.Finite ℚ_[p] E),
          Nonempty (L →+* E) := by
  refine ⟨fun ⟨hp, hE⟩ ↦ ⟨hp, fun {_} ↦ ?_⟩,
    fun ⟨hp, hE⟩ ↦ ⟨hp, fun {_} ↦ let ⟨_, _, _, _, ⟨ι⟩⟩ := hE
      mem_bombieriZannierLocalPrimes_iff_of_prime.mp
        (mem_bombieriZannierLocalPrimes_of_finite_extension hp ι)⟩⟩
  obtain ⟨E, hfin, ⟨ι⟩⟩ := hE
  exact ⟨ULift.{v} E, inferInstance, inferInstance,
    Module.Finite.equiv (ULift.moduleEquiv (R := ℚ_[p]) (M := E)).symm,
    ⟨ULift.ringEquiv.symm.toRingHom.comp ι.toRingHom⟩⟩

/-- Canonical local closure $\mathbb{Q}_p(\iota(L))$ inside $\overline{\mathbb{Q}_p}$ attached
to a ring embedding `ι : L →+* E`. -/
noncomputable def bzLocalClosure {L : Type*} [Field L]
    {p : ℕ} [Fact p.Prime] {E : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])}
    (ι : L →+* E) : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]) :=
  IntermediateField.adjoin ℚ_[p] (Set.range fun x : L ↦ (ι x : AlgebraicClosure ℚ_[p]))

/-- Unfolding lemma for `Field.bzLocalClosure`. -/
theorem bzLocalClosure_def {L : Type*} [Field L]
    {p : ℕ} [Fact p.Prime] {E : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])}
    (ι : L →+* E) :
    bzLocalClosure ι =
      IntermediateField.adjoin ℚ_[p] (Set.range fun x : L ↦ (ι x : AlgebraicClosure ℚ_[p])) := by
  unfold bzLocalClosure; rfl

/-- `bzLocalClosure ι` is finite over `ℚ_[p]` whenever `E` is finite over `ℚ_[p]`. -/
instance finite_bzLocalClosure {L : Type*} [Field L]
    {p : ℕ} [Fact p.Prime] {E : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])}
    [Module.Finite ℚ_[p] E] (ι : L →+* E) : Module.Finite ℚ_[p] (bzLocalClosure ι) := by
  have hle : bzLocalClosure ι ≤ E :=
    IntermediateField.adjoin_le_iff.mpr fun _ ⟨x, hx⟩ ↦ hx ▸ (ι x).property
  exact Module.Finite.of_injective (IntermediateField.inclusion hle).toLinearMap
    (IntermediateField.inclusion_injective hle)

/-- Ramification index of a finite intermediate field `F / ℚ_[p]` inside
`AlgebraicClosure ℚ_[p]`. -/
noncomputable def bzFieldRamificationIdx (p : ℕ) [Fact p.Prime]
    (F : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [Module.Finite ℚ_[p] F] : ℕ :=
  let _ := TauCeti.finiteIntermediateFieldValuativeRel ℚ_[p] (AlgebraicClosure ℚ_[p]) F
  let _ := TauCeti.finiteIntermediateFieldTopology ℚ_[p] (AlgebraicClosure ℚ_[p]) F
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField ℚ_[p]
    (AlgebraicClosure ℚ_[p]) F
  have := TauCeti.finiteIntermediateField_valuativeExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) F
  TauCeti.ramificationIndex ℚ_[p] F

/-- Inertia degree of a finite intermediate field `F / ℚ_[p]` inside
`AlgebraicClosure ℚ_[p]`. -/
noncomputable def bzFieldInertiaDeg (p : ℕ) [Fact p.Prime]
    (F : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [Module.Finite ℚ_[p] F] : ℕ :=
  let _ := TauCeti.finiteIntermediateFieldValuativeRel ℚ_[p] (AlgebraicClosure ℚ_[p]) F
  let _ := TauCeti.finiteIntermediateFieldTopology ℚ_[p] (AlgebraicClosure ℚ_[p]) F
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField ℚ_[p]
    (AlgebraicClosure ℚ_[p]) F
  have := TauCeti.finiteIntermediateField_valuativeExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) F
  TauCeti.inertiaDegree ℚ_[p] F

/-- Unfolding lemma for `Field.bzFieldRamificationIdx`. -/
theorem bzFieldRamificationIdx_def (p : ℕ) [Fact p.Prime]
    (F : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [Module.Finite ℚ_[p] F] :
    bzFieldRamificationIdx p F =
      (let _ := TauCeti.finiteIntermediateFieldValuativeRel ℚ_[p] (AlgebraicClosure ℚ_[p]) F
      let _ := TauCeti.finiteIntermediateFieldTopology ℚ_[p] (AlgebraicClosure ℚ_[p]) F
      have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField ℚ_[p]
        (AlgebraicClosure ℚ_[p]) F
      have := TauCeti.finiteIntermediateField_valuativeExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) F
      TauCeti.ramificationIndex ℚ_[p] F) := by unfold bzFieldRamificationIdx; rfl

/-- Unfolding lemma for `Field.bzFieldInertiaDeg`. -/
theorem bzFieldInertiaDeg_def (p : ℕ) [Fact p.Prime]
    (F : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [Module.Finite ℚ_[p] F] :
    bzFieldInertiaDeg p F =
      (let _ := TauCeti.finiteIntermediateFieldValuativeRel ℚ_[p] (AlgebraicClosure ℚ_[p]) F
      let _ := TauCeti.finiteIntermediateFieldTopology ℚ_[p] (AlgebraicClosure ℚ_[p]) F
      have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField ℚ_[p]
        (AlgebraicClosure ℚ_[p]) F
      have := TauCeti.finiteIntermediateField_valuativeExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) F
      TauCeti.inertiaDegree ℚ_[p] F) := by unfold bzFieldInertiaDeg; rfl

private lemma bzField_pos_and_mul {p : ℕ} [Fact p.Prime]
    (F : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [Module.Finite ℚ_[p] F] :
    0 < bzFieldRamificationIdx p F ∧ 0 < bzFieldInertiaDeg p F ∧
      bzFieldRamificationIdx p F * bzFieldInertiaDeg p F = Module.finrank ℚ_[p] F := by
  rw [bzFieldRamificationIdx_def, bzFieldInertiaDeg_def]
  let _ := TauCeti.finiteIntermediateFieldValuativeRel ℚ_[p] (AlgebraicClosure ℚ_[p]) F
  let _ := TauCeti.finiteIntermediateFieldTopology ℚ_[p] (AlgebraicClosure ℚ_[p]) F
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField ℚ_[p]
    (AlgebraicClosure ℚ_[p]) F
  have := TauCeti.finiteIntermediateField_valuativeExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) F
  exact ⟨TauCeti.ramificationIndex_pos, TauCeti.inertiaDegree_pos,
    TauCeti.ramificationIndex_mul_inertiaDegree ℚ_[p] F⟩

/-- The local ramification index $e_p$ of `L` at `p`, defined on `p ∈ bombieriZannierLocalPrimes L`
as `bzFieldRamificationIdx p (bzLocalClosure ι)` and defaulted to `0` off `S(L)`. -/
noncomputable def bzLocalRamificationIdx (L : Type*) [Field L] [Algebra ℚ L] (p : ℕ) : ℕ := by
  classical
  exact if h : p ∈ bombieriZannierLocalPrimes L then
    let _ : Fact p.Prime := ⟨h.1⟩
    let _ : Module.Finite ℚ_[p] h.2.choose := h.2.choose_spec.1
    bzFieldRamificationIdx p (bzLocalClosure (Classical.choice h.2.choose_spec.2).toRingHom)
  else 0

/-- The local inertia degree $f_p$ of `L` at `p`, defined on `p ∈ bombieriZannierLocalPrimes L`
as `bzFieldInertiaDeg p (bzLocalClosure ι)` and defaulted to `0` off `S(L)`. -/
noncomputable def bzLocalInertiaDeg (L : Type*) [Field L] [Algebra ℚ L] (p : ℕ) : ℕ := by
  classical
  exact if h : p ∈ bombieriZannierLocalPrimes L then
    let _ : Fact p.Prime := ⟨h.1⟩
    let _ : Module.Finite ℚ_[p] h.2.choose := h.2.choose_spec.1
    bzFieldInertiaDeg p (bzLocalClosure (Classical.choice h.2.choose_spec.2).toRingHom)
  else 0

/-- Unfolding lemma for `Field.bzLocalRamificationIdx` on `p ∈ bombieriZannierLocalPrimes L`. -/
theorem bzLocalRamificationIdx_def {L : Type*} [Field L] [Algebra ℚ L]
    {p : ℕ} (h : p ∈ bombieriZannierLocalPrimes L) :
    bzLocalRamificationIdx L p =
      (let _ : Fact p.Prime := ⟨h.1⟩
      let _ : Module.Finite ℚ_[p] h.2.choose := h.2.choose_spec.1
      bzFieldRamificationIdx p
        (bzLocalClosure (Classical.choice h.2.choose_spec.2).toRingHom)) := by
  classical
  unfold bzLocalRamificationIdx; exact dite_eq_left h

/-- Unfolding lemma for `Field.bzLocalInertiaDeg` on `p ∈ bombieriZannierLocalPrimes L`. -/
theorem bzLocalInertiaDeg_def {L : Type*} [Field L] [Algebra ℚ L]
    {p : ℕ} (h : p ∈ bombieriZannierLocalPrimes L) :
    bzLocalInertiaDeg L p =
      (let _ : Fact p.Prime := ⟨h.1⟩
      let _ : Module.Finite ℚ_[p] h.2.choose := h.2.choose_spec.1
      bzFieldInertiaDeg p
        (bzLocalClosure (Classical.choice h.2.choose_spec.2).toRingHom)) := by
  classical
  unfold bzLocalInertiaDeg; exact dite_eq_left h

@[simp] theorem bzLocalRamificationIdx_of_notMem {L : Type*} [Field L] [Algebra ℚ L]
    {p : ℕ} (h : p ∉ bombieriZannierLocalPrimes L) :
    bzLocalRamificationIdx L p = 0 := by
  classical
  unfold bzLocalRamificationIdx; exact dite_eq_right h

@[simp] theorem bzLocalInertiaDeg_of_notMem {L : Type*} [Field L] [Algebra ℚ L]
    {p : ℕ} (h : p ∉ bombieriZannierLocalPrimes L) :
    bzLocalInertiaDeg L p = 0 := by
  classical
  unfold bzLocalInertiaDeg; exact dite_eq_right h

theorem bzLocalRamificationIdx_pos {L : Type*} [Field L] [Algebra ℚ L]
    {p : ℕ} (h : p ∈ bombieriZannierLocalPrimes L) : 0 < bzLocalRamificationIdx L p := by
  rw [bzLocalRamificationIdx_def h]
  let _ : Fact p.Prime := ⟨h.1⟩; let _ : Module.Finite ℚ_[p] h.2.choose := h.2.choose_spec.1
  exact (bzField_pos_and_mul _).1

theorem one_le_bzLocalRamificationIdx {L : Type*} [Field L] [Algebra ℚ L]
    {p : ℕ} (h : p ∈ bombieriZannierLocalPrimes L) : 1 ≤ bzLocalRamificationIdx L p :=
  bzLocalRamificationIdx_pos h

theorem bzLocalInertiaDeg_pos {L : Type*} [Field L] [Algebra ℚ L]
    {p : ℕ} (h : p ∈ bombieriZannierLocalPrimes L) : 0 < bzLocalInertiaDeg L p := by
  rw [bzLocalInertiaDeg_def h]
  let _ : Fact p.Prime := ⟨h.1⟩; let _ : Module.Finite ℚ_[p] h.2.choose := h.2.choose_spec.1
  exact (bzField_pos_and_mul _).2.1

theorem one_le_bzLocalInertiaDeg {L : Type*} [Field L] [Algebra ℚ L]
    {p : ℕ} (h : p ∈ bombieriZannierLocalPrimes L) : 1 ≤ bzLocalInertiaDeg L p :=
  bzLocalInertiaDeg_pos h

private lemma range_eq_of_normal {L Ω : Type*} [Field L] [Algebra ℚ L] [Normal ℚ L]
    [Field Ω] [Algebra ℚ Ω] (j₁ j₂ : L →ₐ[ℚ] Ω) : Set.range j₁ = Set.range j₂ := by
  have hle : ∀ f g : L →ₐ[ℚ] Ω, ∀ x : L, g x ∈ Set.range f := fun f g x ↦ by
    have hroots : ((minpoly ℚ x).map (algebraMap ℚ L)).roots.map f.toRingHom =
        ((minpoly ℚ x).map (algebraMap ℚ Ω)).roots := by
      simpa [Polynomial.map_map] using Polynomial.roots_map_of_injective_of_card_eq_natDegree
        f.injective (Normal.splits' (F := ℚ) x).natDegree_eq_card_roots.symm
    have hgx : g x ∈ ((minpoly ℚ x).map (algebraMap ℚ Ω)).roots := by
      rw [Polynomial.mem_roots (Polynomial.map_ne_zero
          (minpoly.ne_zero (Algebra.IsIntegral.isIntegral x))),
        Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def,
        Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    exact (Multiset.mem_map.mp (hroots ▸ hgx)).elim fun z hz ↦ ⟨z, hz.2⟩
  ext y; exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ hle j₂ j₁ x, fun ⟨x, hx⟩ ↦ hx ▸ hle j₁ j₂ x⟩

/-- For a Galois extension `L / ℚ`, the local closure `bzLocalClosure ι` is independent of the
choice of embedding `ι : L →+* E`. -/
theorem bzLocalField_eq_of_isGalois {L : Type*} [Field L] [Algebra ℚ L] [IsGalois ℚ L]
    {p : ℕ} [Fact p.Prime] {E₁ E₂ : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])}
    (ι₁ : L →+* E₁) (ι₂ : L →+* E₂) : bzLocalClosure ι₁ = bzLocalClosure ι₂ := by
  simp only [bzLocalClosure_def]; congr 1
  exact range_eq_of_normal (E₁.val.toRingHom.comp ι₁).toRatAlgHom
    (E₂.val.toRingHom.comp ι₂).toRatAlgHom

private lemma bzFieldRamificationIdx_congr {p : ℕ} [Fact p.Prime]
    {F₁ F₂ : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])}
    [Module.Finite ℚ_[p] F₁] [Module.Finite ℚ_[p] F₂] (hF : F₁ = F₂) :
    bzFieldRamificationIdx p F₁ = bzFieldRamificationIdx p F₂ := by subst hF; rfl

private lemma bzFieldInertiaDeg_congr {p : ℕ} [Fact p.Prime]
    {F₁ F₂ : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])}
    [Module.Finite ℚ_[p] F₁] [Module.Finite ℚ_[p] F₂] (hF : F₁ = F₂) :
    bzFieldInertiaDeg p F₁ = bzFieldInertiaDeg p F₂ := by subst hF; rfl

/-- **Canonical embedding invariance of $e_p$**: for a Galois extension `L / ℚ`, any prime `p`, any
finite intermediate extension `E / ℚ_[p]` inside `AlgebraicClosure ℚ_[p]`, and any embedding
`ι : L →+* E`, `bzLocalRamificationIdx L p = bzFieldRamificationIdx p (bzLocalClosure ι)`. -/
theorem bzLocalRamificationIdx_eq_of_embedding {L : Type*} [Field L] [Algebra ℚ L] [IsGalois ℚ L]
    {p : ℕ} [Fact p.Prime] (E : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
    [Module.Finite ℚ_[p] E] (ι : L →+* E) :
    bzLocalRamificationIdx L p = bzFieldRamificationIdx p (bzLocalClosure ι) := by
  have hp : p ∈ bombieriZannierLocalPrimes L :=
    ⟨Fact.out, fun {_} ↦ ⟨E, inferInstance, ⟨ι.toRatAlgHom⟩⟩⟩
  rw [bzLocalRamificationIdx_def hp]; let _ : Module.Finite ℚ_[p] hp.2.choose := hp.2.choose_spec.1
  exact bzFieldRamificationIdx_congr (bzLocalField_eq_of_isGalois _ ι)

/-- **Canonical embedding invariance of $f_p$**: for a Galois extension `L / ℚ`, any prime `p`, any
finite intermediate extension `E / ℚ_[p]` inside `AlgebraicClosure ℚ_[p]`, and any embedding
`ι : L →+* E`, `bzLocalInertiaDeg L p = bzFieldInertiaDeg p (bzLocalClosure ι)`. -/
theorem bzLocalInertiaDeg_eq_of_embedding {L : Type*} [Field L] [Algebra ℚ L] [IsGalois ℚ L]
    {p : ℕ} [Fact p.Prime] (E : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
    [Module.Finite ℚ_[p] E] (ι : L →+* E) :
    bzLocalInertiaDeg L p = bzFieldInertiaDeg p (bzLocalClosure ι) := by
  have hp : p ∈ bombieriZannierLocalPrimes L :=
    ⟨Fact.out, fun {_} ↦ ⟨E, inferInstance, ⟨ι.toRatAlgHom⟩⟩⟩
  rw [bzLocalInertiaDeg_def hp]; let _ : Module.Finite ℚ_[p] hp.2.choose := hp.2.choose_spec.1
  exact bzFieldInertiaDeg_congr (bzLocalField_eq_of_isGalois _ ι)

/-- The local Bombieri–Zannier series term $\frac{\log p}{e_p (p^{f_p} + 1)}$ at `p : ℕ`.
Off `bombieriZannierLocalPrimes L`, `bzLocalRamificationIdx L p = 0`, so this term equals `0`. -/
noncomputable def bzLocalTerm (L : Type*) [Field L] [Algebra ℚ L] (p : ℕ) : ℝ :=
  Real.log p / (bzLocalRamificationIdx L p * (p ^ bzLocalInertiaDeg L p + 1))

/-- Unfolding lemma for `Field.bzLocalTerm`. -/
theorem bzLocalTerm_def (L : Type*) [Field L] [Algebra ℚ L] (p : ℕ) :
    bzLocalTerm L p =
      Real.log p / (bzLocalRamificationIdx L p * (p ^ bzLocalInertiaDeg L p + 1)) := by
  unfold bzLocalTerm; rfl

@[simp] theorem bzLocalTerm_of_notMem {L : Type*} [Field L] [Algebra ℚ L]
    {p : ℕ} (hp : p ∉ bombieriZannierLocalPrimes L) : bzLocalTerm L p = 0 := by
  rw [bzLocalTerm_def, bzLocalRamificationIdx_of_notMem hp, Nat.cast_zero, zero_mul, div_zero]

theorem bzLocalTerm_nonneg (L : Type*) [Field L] [Algebra ℚ L] (p : ℕ) :
    0 ≤ bzLocalTerm L p := by
  by_cases hp : p ∈ bombieriZannierLocalPrimes L
  · rw [bzLocalTerm_def]
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.1.one_lt.le); positivity
  · rw [bzLocalTerm_of_notMem hp]

theorem bzLocalTerm_pos {L : Type*} [Field L] [Algebra ℚ L] {p : ℕ}
    (hp : p ∈ bombieriZannierLocalPrimes L) : 0 < bzLocalTerm L p := by
  rw [bzLocalTerm_def]
  have he : 0 < (bzLocalRamificationIdx L p : ℝ) := by exact_mod_cast bzLocalRamificationIdx_pos hp
  exact div_pos (Real.log_pos (by exact_mod_cast hp.1.one_lt)) (mul_pos he (by positivity))

theorem summable_bzLocalTerm_subtype_iff (L : Type*) [Field L] [Algebra ℚ L] :
    Summable (fun p : bombieriZannierLocalPrimes L ↦ bzLocalTerm L p.val) ↔
      Summable (bzLocalTerm L) := by
  rw [show (fun p : bombieriZannierLocalPrimes L ↦ bzLocalTerm L p.val) =
      bzLocalTerm L ∘ Subtype.val
    from rfl, summable_subtype_iff_indicator]
  exact summable_congr fun p ↦ by by_cases hp : p ∈ bombieriZannierLocalPrimes L <;> simp [hp]

theorem tsum_ennreal_bzLocalTerm_eq_top_iff (L : Type*) [Field L] [Algebra ℚ L] :
    (∑' p : bombieriZannierLocalPrimes L, ENNReal.ofReal (bzLocalTerm L p.val)) = ⊤ ↔
      ¬ Summable (fun p : bombieriZannierLocalPrimes L ↦ bzLocalTerm L p.val) := by
  let g : bombieriZannierLocalPrimes L → NNReal := fun p ↦ Real.toNNReal (bzLocalTerm L p.val)
  have hsum : Summable g ↔
      Summable (fun p : bombieriZannierLocalPrimes L ↦ bzLocalTerm L p.val) := by
    rw [← NNReal.summable_coe]
    exact summable_congr fun p ↦ Real.coe_toNNReal _ (bzLocalTerm_nonneg L p.val)
  rw [show (∑' p : bombieriZannierLocalPrimes L, ENNReal.ofReal (bzLocalTerm L p.val)) =
      ∑' p : bombieriZannierLocalPrimes L, (g p : ℝ≥0∞) from rfl,
    ← not_iff_not, not_not, ← Ne, ENNReal.tsum_coe_ne_top_iff_summable, hsum]

theorem tsum_ennreal_bzLocalTerm_eq_ofReal {L : Type*} [Field L] [Algebra ℚ L]
    (hsum : Summable (fun p : bombieriZannierLocalPrimes L ↦ bzLocalTerm L p.val)) :
    (∑' p : bombieriZannierLocalPrimes L, ENNReal.ofReal (bzLocalTerm L p.val)) =
      ENNReal.ofReal (∑' p : bombieriZannierLocalPrimes L, bzLocalTerm L p.val) :=
  (ENNReal.ofReal_tsum_of_nonneg (f := fun p : bombieriZannierLocalPrimes L ↦ bzLocalTerm L p.val)
    (fun p ↦ bzLocalTerm_nonneg L p.val) hsum).symm

end LocalInvariants

/-! ### 3. Vandermonde–Hadamard + Pigeonhole Proof of Bombieri–Zannier's Local Criterion -/

section LocalCriterion

private lemma card_filter_lt_and_eq_ge {N : ℕ} {β : Type*} [Fintype β] [Nonempty β]
    [DecidableEq β] (g : Fin N → β) :
    (1 / 2 : ℝ) * ((N : ℝ) ^ 2 / (Fintype.card β : ℝ) - N) ≤
      ((Finset.univ.filter fun q : Fin N × Fin N ↦ q.1 < q.2 ∧ g q.1 = g q.2).card : ℝ) := by
  let S := Finset.univ.filter fun q : Fin N × Fin N ↦ q.1 < q.2 ∧ g q.1 = g q.2
  let Sswap := Finset.univ.filter fun q : Fin N × Fin N ↦ q.2 < q.1 ∧ g q.1 = g q.2
  let Sdiag := Finset.univ.filter fun q : Fin N × Fin N ↦ q.1 = q.2
  let Peq := Finset.univ.filter fun q : Fin N × Fin N ↦ g q.1 = g q.2
  have hSswap : Sswap.card = S.card :=
    Finset.card_bij (fun q _ ↦ q.swap) (fun q hq ↦ by simp_all [Sswap, S])
      (fun _ _ _ _ h ↦ Prod.swap_inj.mp h) (fun q hq ↦ ⟨q.swap, by simp_all [Sswap, S], by simp⟩)
  have hSdiag : Sdiag.card = N := (Finset.card_bij (fun q _ ↦ q.1) (fun _ _ ↦ Finset.mem_univ _)
    (fun q₁ h₁ q₂ h₂ h ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      exact Prod.ext h ((h₁.symm.trans h).trans h₂))
    (fun i _ ↦ ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)).trans
    (Finset.card_fin N)
  have hdisj₁ : Disjoint S Sswap := Finset.disjoint_left.mpr fun q h₁ h₂ ↦ by
    simp only [S, Sswap, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    exact (lt_asymm h₁.1 h₂.1).elim
  have hdisj₂ : Disjoint (S ∪ Sswap) Sdiag := Finset.disjoint_left.mpr fun q h₁ h₂ ↦ by
    simp only [S, Sswap, Sdiag, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and] at h₁ h₂
    rcases h₁ with h | h <;> [exact h.1.ne h₂; exact h.1.ne' h₂]
  have hPeq_eq : Peq = (S ∪ Sswap) ∪ Sdiag := by
    ext ⟨i, j⟩
    simp only [Peq, S, Sswap, Sdiag, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases lt_trichotomy i j with h | rfl | h <;> simp_all [lt_asymm, ne_of_lt, eq_comm]
  have hPeq_card : Peq.card = 2 * S.card + N := by
    rw [hPeq_eq, Finset.card_union_of_disjoint hdisj₂, Finset.card_union_of_disjoint hdisj₁,
      hSswap, hSdiag]; omega
  let fiber : β → Finset (Fin N) := fun b ↦ Finset.univ.filter fun i ↦ g i = b
  have hsum_fiber : ∑ b : β, (fiber b).card = N := by
    simpa [fiber] using (Finset.card_eq_sum_card_fiberwise (f := g) (s := Finset.univ)
      (t := Finset.univ) fun i _ ↦ Finset.mem_univ (g i)).symm
  have hPeq_fiber : Peq.card = ∑ b : β, (fiber b).card ^ 2 := by
    have hbij : Peq = Finset.univ.biUnion fun b : β ↦ fiber b ×ˢ fiber b := by
      ext ⟨i, j⟩; simp only [Peq, fiber, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_product]
      exact ⟨fun h ↦ ⟨g i, rfl, h.symm⟩, fun ⟨b, hi, hj⟩ ↦ hi.trans hj.symm⟩
    rw [hbij, Finset.card_biUnion fun b₁ _ b₂ _ hne ↦ Finset.disjoint_left.mpr fun q h₁ h₂ ↦ by
      simp only [fiber, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      exact hne (h₁.1.symm.trans h₂.1)]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [Finset.card_product, sq]
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset β))
    (f := fun b ↦ ((fiber b).card : ℝ))
  rw [show ∑ b : β, ((fiber b).card : ℝ) = N from by exact_mod_cast hsum_fiber,
    show ∑ b : β, ((fiber b).card : ℝ) ^ 2 = 2 * (S.card : ℝ) + N from by
      exact_mod_cast hPeq_fiber.symm.trans hPeq_card, Finset.card_univ] at hcs
  have hdiv : (N : ℝ) ^ 2 / (Fintype.card β : ℝ) ≤ 2 * (S.card : ℝ) + N :=
    (div_le_iff₀ (by exact_mod_cast Fintype.card_pos : (0 : ℝ) < Fintype.card β)).mpr (by linarith)
  linarith

private lemma mem_integerRing_iff_norm_le_one' {p : ℕ} [Fact p.Prime]
    (F : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
    [ValuativeRel F] [ValuativeExtension ℚ_[p] F] (x : F) :
    x ∈ 𝒪[F] ↔ ‖(x : AlgebraicClosure ℚ_[p])‖ ≤ 1 := by
  let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] F
  rw [Valuation.mem_integer_iff, ← map_one (ValuativeRel.valuation F),
    ← (ValuativeRel.valuation F).vle_iff_le,
    TauCeti.vle_iff_algebraicExtensionNormedField_norm_le ℚ_[p], norm_one,
    TauCeti.algebraicExtensionNormedField_padicAlgCl_norm_eq F x]

private lemma mem_maximalIdeal_iff_norm_lt_one {p : ℕ} [Fact p.Prime]
    (F : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [ValuativeExtension ℚ_[p] F] (y : 𝒪[F]) :
    y ∈ IsLocalRing.maximalIdeal 𝒪[F] ↔ ‖((y : F) : AlgebraicClosure ℚ_[p])‖ < 1 := by
  let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] F
  have hle : ValuativeRel.valuation F (y : F) ≤ 1 := (Valuation.mem_integer_iff _ _).mp y.property
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    (Valuation.Integers.isUnit_iff_valuation_eq_one (Valuation.integer.integers _)).not]
  change ¬ ValuativeRel.valuation F (y : F) = 1 ↔ _
  rw [show (¬ ValuativeRel.valuation F (y : F) = 1) ↔
      ¬ (1 : ValuativeRel.ValueGroupWithZero F) ≤ ValuativeRel.valuation F (y : F) from
    not_congr ⟨fun h ↦ h.ge, fun h ↦ le_antisymm hle h⟩,
    ← map_one (ValuativeRel.valuation F), ← (ValuativeRel.valuation F).vle_iff_le,
    TauCeti.vle_iff_algebraicExtensionNormedField_norm_le ℚ_[p],
    TauCeti.algebraicExtensionNormedField_padicAlgCl_norm_eq F,
    TauCeti.algebraicExtensionNormedField_padicAlgCl_norm_eq F, OneMemClass.coe_one, norm_one,
    not_le]

private lemma padicAlgCl_norm_le_of_mem_maximalIdeal {p : ℕ} [Fact p.Prime]
    (F : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [ValuativeExtension ℚ_[p] F]
    (y : 𝒪[F]) (hy : y ∈ IsLocalRing.maximalIdeal 𝒪[F]) :
    ‖((y : F) : AlgebraicClosure ℚ_[p])‖ ≤
      (p : ℝ) ^ (-(1 / (TauCeti.ramificationIndex ℚ_[p] F : ℝ))) := by
  let e : ℕ := TauCeti.ramificationIndex ℚ_[p] F
  have he_pos : 0 < e := TauCeti.ramificationIndex_pos
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  rcases eq_or_ne (y : F) 0 with hy0 | hy0
  · rw [hy0, ZeroMemClass.coe_zero, norm_zero]; exact Real.rpow_nonneg hp_pos.le _
  · let yu : Fˣ := Units.mk0 (y : F) hy0
    have hval_ne : ValuativeRel.valuation F (yu : F) ≠ 1 := fun h ↦
      ((IsLocalRing.mem_maximalIdeal _).mp hy)
        ((Valuation.Integers.isUnit_iff_valuation_eq_one (Valuation.integer.integers _)).mpr h)
    have hnval_pos : 1 ≤ (TauCeti.normalizedValuation F yu).toAdd := by
      have hn := (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg yu).mp y.property
      have hne0 : (TauCeti.normalizedValuation F yu).toAdd ≠ 0 :=
        fun h0 ↦ (TauCeti.normalizedValuation_eq_one_iff yu).not.mpr hval_ne (toAdd_eq_zero.mp h0)
      omega
    let pu : ℚ_[p]ˣ := Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    have hpuF_val : (TauCeti.normalizedValuation F
        (Units.map (algebraMap ℚ_[p] F : ℚ_[p] →* F) pu)).toAdd = (e : ℤ) := by
      rw [TauCeti.toAdd_normalizedValuation_algebraMap,
        Padic.toAdd_normalizedValuation_eq_valuation, Units.val_mk0, Padic.valuation_p, mul_one]
    have hvle : (yu : F) ^ e ≤ᵥ (p : F) := by
      rw [(ValuativeRel.valuation F).vle_iff_le]
      have hyue : (e : ℤ) ≤ (TauCeti.normalizedValuation F (yu ^ e)).toAdd := by
        rw [map_pow, toAdd_pow, nsmul_eq_mul]
        exact le_mul_of_one_le_right (Int.natCast_nonneg e) hnval_pos
      simpa [yu, pu, Units.val_pow_eq_pow_val] using
        (TauCeti.toAdd_normalizedValuation_le_iff_valuation_le
          (Units.map (algebraMap ℚ_[p] F : ℚ_[p] →* F) pu) (yu ^ e)).mp (hpuF_val ▸ hyue)
    let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] F
    have hnorm_pow : ‖((y : F) : AlgebraicClosure ℚ_[p])‖ ^ e ≤ (p : ℝ)⁻¹ := by
      have h1 : ‖((y : F) ^ e : F)‖ ≤ ‖(p : F)‖ := by
        rw [← TauCeti.vle_iff_algebraicExtensionNormedField_norm_le ℚ_[p]]; exact hvle
      rw [TauCeti.algebraicExtensionNormedField_padicAlgCl_norm_eq F,
        TauCeti.algebraicExtensionNormedField_padicAlgCl_norm_eq F,
        IntermediateField.coe_pow, norm_pow] at h1
      have hp_eq : ((p : F) : AlgebraicClosure ℚ_[p]) = ((p : ℚ_[p]) : PadicAlgCl p) := by simp
      rwa [hp_eq, PadicAlgCl.norm_extends, Padic.norm_p] at h1
    have hpow_rpow : (‖((y : F) : AlgebraicClosure ℚ_[p])‖ ^ e) ^ (1 / (e : ℝ)) =
        ‖((y : F) : AlgebraicClosure ℚ_[p])‖ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel
        (Nat.cast_ne_zero.mpr he_pos.ne'), Real.rpow_one]
    calc ‖((y : F) : AlgebraicClosure ℚ_[p])‖
        = (‖((y : F) : AlgebraicClosure ℚ_[p])‖ ^ e) ^ (1 / (e : ℝ)) := hpow_rpow.symm
      _ ≤ ((p : ℝ)⁻¹) ^ (1 / (e : ℝ)) :=
          Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) _) hnorm_pow (by positivity)
      _ = (p : ℝ) ^ (-(1 / (e : ℝ))) := by
          rw [Real.inv_rpow hp_pos.le, ← Real.rpow_neg hp_pos.le]

private lemma padicAlgCl_norm_sub_le_of_same_bin {p : ℕ} [Fact p.Prime]
    (F : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [ValuativeExtension ℚ_[p] F] {z₁ z₂ : F}
    (hbin :
      (if h : ‖(z₁ : AlgebraicClosure ℚ_[p])‖ ≤ 1 then
        some (IsLocalRing.residue 𝒪[F] ⟨z₁, (mem_integerRing_iff_norm_le_one' F z₁).mpr h⟩)
      else none) =
      (if h : ‖(z₂ : AlgebraicClosure ℚ_[p])‖ ≤ 1 then
        some (IsLocalRing.residue 𝒪[F] ⟨z₂, (mem_integerRing_iff_norm_le_one' F z₂).mpr h⟩)
      else none)) :
    ‖((z₁ - z₂ : F) : AlgebraicClosure ℚ_[p])‖ ≤
      (p : ℝ) ^ (-(1 / (TauCeti.ramificationIndex ℚ_[p] F : ℝ))) *
        max 1 ‖(z₁ : AlgebraicClosure ℚ_[p])‖ * max 1 ‖(z₂ : AlgebraicClosure ℚ_[p])‖ := by
  have hpow_nonneg : 0 ≤ (p : ℝ) ^ (-(1 / (TauCeti.ramificationIndex ℚ_[p] F : ℝ))) :=
    Real.rpow_nonneg (Nat.cast_nonneg p) _
  by_cases h₁ : ‖(z₁ : AlgebraicClosure ℚ_[p])‖ ≤ 1 <;>
    by_cases h₂ : ‖(z₂ : AlgebraicClosure ℚ_[p])‖ ≤ 1
  · simp only [h₁, h₂, ↓reduceDIte, Option.some.injEq] at hbin
    let y₁ : 𝒪[F] := ⟨z₁, (mem_integerRing_iff_norm_le_one' F z₁).mpr h₁⟩
    let y₂ : 𝒪[F] := ⟨z₂, (mem_integerRing_iff_norm_le_one' F z₂).mpr h₂⟩
    have hdiff : y₁ - y₂ ∈ IsLocalRing.maximalIdeal 𝒪[F] := by
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]; exact hbin
    have hnorm : ‖((z₁ - z₂ : F) : AlgebraicClosure ℚ_[p])‖ ≤
        (p : ℝ) ^ (-(1 / (TauCeti.ramificationIndex ℚ_[p] F : ℝ))) * 1 * 1 := by
      simpa using padicAlgCl_norm_le_of_mem_maximalIdeal F (y₁ - y₂) hdiff
    exact hnorm.trans (mul_le_mul (mul_le_mul_of_nonneg_left (le_max_left 1 _) hpow_nonneg)
      (le_max_left 1 _) zero_le_one (by positivity))
  · simp [h₁, h₂] at hbin
  · simp [h₁, h₂] at hbin
  · have hz₁gt : 1 < ‖(z₁ : AlgebraicClosure ℚ_[p])‖ := lt_of_not_ge h₁
    have hz₂gt : 1 < ‖(z₂ : AlgebraicClosure ℚ_[p])‖ := lt_of_not_ge h₂
    have hz₁ne : z₁ ≠ 0 := fun h ↦ by
      rw [h, ZeroMemClass.coe_zero, norm_zero] at hz₁gt; exact zero_lt_one.not_gt hz₁gt
    have hz₂ne : z₂ ≠ 0 := fun h ↦ by
      rw [h, ZeroMemClass.coe_zero, norm_zero] at hz₂gt; exact zero_lt_one.not_gt hz₂gt
    have hinv₁_lt : ‖((z₁⁻¹ : F) : AlgebraicClosure ℚ_[p])‖ < 1 := by
      rw [IntermediateField.coe_inv, norm_inv]; exact inv_lt_one_of_one_lt₀ hz₁gt
    have hinv₂_lt : ‖((z₂⁻¹ : F) : AlgebraicClosure ℚ_[p])‖ < 1 := by
      rw [IntermediateField.coe_inv, norm_inv]; exact inv_lt_one_of_one_lt₀ hz₂gt
    let y₁ : 𝒪[F] := ⟨z₁⁻¹, (mem_integerRing_iff_norm_le_one' F _).mpr hinv₁_lt.le⟩
    let y₂ : 𝒪[F] := ⟨z₂⁻¹, (mem_integerRing_iff_norm_le_one' F _).mpr hinv₂_lt.le⟩
    have hnorm_inv := padicAlgCl_norm_le_of_mem_maximalIdeal F (y₂ - y₁)
      ((IsLocalRing.maximalIdeal 𝒪[F]).sub_mem
        ((mem_maximalIdeal_iff_norm_lt_one F y₂).mpr hinv₂_lt)
        ((mem_maximalIdeal_iff_norm_lt_one F y₁).mpr hinv₁_lt))
    change ‖((z₂⁻¹ - z₁⁻¹ : F) : AlgebraicClosure ℚ_[p])‖ ≤ _ at hnorm_inv
    rw [show z₁ - z₂ = z₁ * z₂ * (z₂⁻¹ - z₁⁻¹) by field_simp [hz₁ne, hz₂ne]]
    simp only [IntermediateField.coe_mul, norm_mul]
    calc ‖(z₁ : AlgebraicClosure ℚ_[p])‖ * ‖(z₂ : AlgebraicClosure ℚ_[p])‖ *
            ‖((z₂⁻¹ - z₁⁻¹ : F) : AlgebraicClosure ℚ_[p])‖
        ≤ ‖(z₁ : AlgebraicClosure ℚ_[p])‖ * ‖(z₂ : AlgebraicClosure ℚ_[p])‖ *
            (p : ℝ) ^ (-(1 / (TauCeti.ramificationIndex ℚ_[p] F : ℝ))) := by gcongr
      _ = (p : ℝ) ^ (-(1 / (TauCeti.ramificationIndex ℚ_[p] F : ℝ))) *
            ‖(z₁ : AlgebraicClosure ℚ_[p])‖ * ‖(z₂ : AlgebraicClosure ℚ_[p])‖ := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (le_max_right 1 _) hpow_nonneg)
            (le_max_right 1 _) (norm_nonneg _) (by positivity)

private lemma padicAlgCl_norm_integer_le_one {M : Type*} [Field M] [NumberField M] {p : ℕ}
    [Fact p.Prime] (F : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) (j : M →+* F)
    (y : 𝓞 M) : ‖((j (y : M) : F) : AlgebraicClosure ℚ_[p])‖ ≤ 1 := by
  rw [← TauCeti.mem_integralClosure_padicAlgCl_iff_norm_le_one]
  obtain ⟨P, hP_monic, hP_eval⟩ := y.isIntegral_coe
  refine ⟨P.map (Int.castRingHom ℤ_[p]), hP_monic.map _, ?_⟩
  have hcast : ((P.map (Int.castRingHom ℤ_[p])).eval₂ (algebraMap ℤ_[p] (AlgebraicClosure ℚ_[p]))
      ((j (y : M) : F) : AlgebraicClosure ℚ_[p])) =
      ((F.val.toRingHom.comp j) (P.eval₂ (algebraMap ℤ M) (y : M))) := by
    rw [Polynomial.eval₂_map]
    simp only [Polynomial.eval₂_eq_sum_range, map_sum, map_mul, map_pow, RingHom.comp_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by congr 1; simp [eq_intCast]
  rw [hcast, hP_eval, map_zero]

private lemma exists_hom_adicAbv_eq {M : Type*} [Field M] [NumberField M]
    [IsGalois ℚ M] {p : ℕ} [Fact p.Prime]
    (F : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeExtension ℚ_[p] F] (j₀ : M →+* F) {w : HeightOneSpectrum (𝓞 M)}
    (hw : w ∈ primesOverNat M p) :
    ∃ ι' : M →+* F, ∀ x : M,
      HeightOneSpectrum.adicAbv M w x =
        ‖(ι' x : AlgebraicClosure ℚ_[p])‖ ^ (ramificationIdxNat M p w * inertiaDegNat M p w) := by
  let j₀_int : 𝓞 M →+* 𝒪[F] :=
    { toFun := fun y ↦ ⟨j₀ (y : M), (mem_integerRing_iff_norm_le_one' F _).mpr
        (padicAlgCl_norm_integer_le_one F j₀ y)⟩
      map_one' := Subtype.ext (by simp), map_mul' := fun _ _ ↦ Subtype.ext (by simp),
      map_zero' := Subtype.ext (by simp), map_add' := fun _ _ ↦ Subtype.ext (by simp) }
  let 𝔭₀ : Ideal (𝓞 M) := (IsLocalRing.maximalIdeal 𝒪[F]).comap j₀_int
  have h𝔭₀_prime : 𝔭₀.IsPrime := (IsLocalRing.maximalIdeal.isMaximal 𝒪[F]).isPrime.comap j₀_int
  have hp_mem : (p : 𝓞 M) ∈ 𝔭₀ := by
    rw [Ideal.mem_comap, mem_maximalIdeal_iff_norm_lt_one F]
    have hcoe : (((j₀_int (p : 𝓞 M) : 𝒪[F]) : F) : AlgebraicClosure ℚ_[p]) =
        ((p : ℚ_[p]) : PadicAlgCl p) := by simp [j₀_int]
    rw [hcoe, PadicAlgCl.norm_extends, Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have hp_ne0 : (p : 𝓞 M) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  let w₀ : HeightOneSpectrum (𝓞 M) :=
    ⟨𝔭₀, h𝔭₀_prime, fun hbot ↦ hp_ne0 (by simpa [hbot] using hp_mem)⟩
  have hw₀_lies : w₀.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) := by
    refine ⟨?_⟩; change Ideal.span ({(p : ℤ)} : Set ℤ) = 𝔭₀.under ℤ
    have hle : Ideal.span ({(p : ℤ)} : Set ℤ) ≤ 𝔭₀.under ℤ := by
      rw [Ideal.span_singleton_le_iff_mem, Ideal.under_def, Ideal.mem_comap]; simpa using hp_mem
    have hmax : (Ideal.span ({(p : ℤ)} : Set ℤ)).IsMaximal :=
      ((Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)).mpr
        (Nat.prime_iff_prime_int.mp Fact.out)).isMaximal
        (by simpa [Ideal.span_singleton_eq_bot] using (Fact.out : p.Prime).ne_zero)
    exact hmax.eq_of_le (h𝔭₀_prime.under ℤ).ne_top hle
  have hw_lies : w.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) := mem_primesOverNat_iff.mp hw
  have : IsGaloisGroup (M ≃ₐ[ℚ] M) ℤ (𝓞 M) := IsGaloisGroup.of_isFractionRing _ _ _ ℚ M
  obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup
    (Ideal.span ({(p : ℤ)} : Set ℤ)) w.asIdeal w₀.asIdeal (M ≃ₐ[ℚ] M)
  let ι' : M →+* F := j₀.comp σ.toRingHom
  refine ⟨ι', fun x ↦ ?_⟩
  have hmem_iff : ∀ y : 𝓞 M, y ∈ w.asIdeal ↔ ‖(ι' (y : M) : AlgebraicClosure ℚ_[p])‖ < 1 := by
    intro y
    rw [show y ∈ w.asIdeal ↔ σ • y ∈ w₀.asIdeal by
      rw [← hσ, Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_smul_smul]]
    change j₀_int (σ • y) ∈ IsLocalRing.maximalIdeal 𝒪[F] ↔ _
    rw [mem_maximalIdeal_iff_norm_lt_one F (j₀_int (σ • y))]
    have hsmul := NumberField.algebraMap_smul_eq_apply σ y
    rw [← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap] at hsmul
    rw [show (((j₀_int (σ • y) : 𝒪[F]) : F) : AlgebraicClosure ℚ_[p]) =
        (ι' (y : M) : AlgebraicClosure ℚ_[p]) by
      change ((j₀ ((σ • y : 𝓞 M) : M) : F) : AlgebraicClosure ℚ_[p]) = _; rw [hsmul]; rfl]
  let v₂ : AbsoluteValue M ℝ :=
    { toFun := fun z ↦ ‖(ι' z : AlgebraicClosure ℚ_[p])‖, map_mul' := fun _ _ ↦ by simp,
      nonneg' := fun _ ↦ norm_nonneg _, eq_zero' := fun _ ↦ by simp,
      add_le' := fun _ _ ↦ by
        simpa only [map_add, IntermediateField.coe_add] using norm_add_le _ _ }
  have hv₁_nontriv : (FinitePlace.mk w).val.IsNontrivial := by
    obtain ⟨z, hz_mem, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
    exact ⟨z, RingOfIntegers.coe_ne_zero_iff.mpr hz_ne,
      ((FinitePlace.norm_lt_one_iff_mem M w z).mpr hz_mem).ne⟩
  have hequiv : (FinitePlace.mk w).val.IsEquiv v₂ := by
    refine AbsoluteValue.isEquiv_of_lt_one_imp hv₁_nontriv fun z hz ↦ ?_
    obtain ⟨n, d, hnd⟩ := w.exists_primeCompl_mul_eq_of_integer z
      ((FinitePlace.mk_apply_le_one_iff w z).mp hz.le)
    have hd_one : (FinitePlace.mk w) ((d : 𝓞 M) : M) = 1 :=
      (FinitePlace.norm_eq_one_iff_notMem M w (d : 𝓞 M)).mpr d.property
    have hn_mem : n ∈ w.asIdeal := by
      rw [← FinitePlace.norm_lt_one_iff_mem M w n, ← hnd, map_mul, norm_mul,
        ← RingOfIntegers.coe_eq_algebraMap, ← FinitePlace.mk_apply, ← FinitePlace.mk_apply,
        hd_one, mul_one]; exact hz
    have hvd_eq : v₂ ((d : 𝓞 M) : M) = 1 := le_antisymm (padicAlgCl_norm_integer_le_one F ι' d)
      (not_lt.mp fun hlt ↦ d.property ((hmem_iff d).mpr hlt))
    have hmul_eq : v₂ z * v₂ ((d : 𝓞 M) : M) = v₂ (n : M) := by
      rw [← map_mul, RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, hnd]
    rw [hvd_eq, mul_one] at hmul_eq; exact hmul_eq.symm ▸ (hmem_iff n).mp hn_mem
  obtain ⟨c, _, hc_eq⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp hequiv.symm
  have hcp : v₂ (p : M) = (p : ℝ)⁻¹ := by
    change ‖(ι' (p : M) : AlgebraicClosure ℚ_[p])‖ = (p : ℝ)⁻¹
    have hcoe : (ι' (p : M) : AlgebraicClosure ℚ_[p]) = ((p : ℚ_[p]) : PadicAlgCl p) := by simp
    rw [hcoe, PadicAlgCl.norm_extends, Padic.norm_p]
  have hw_p : (FinitePlace.mk w) (p : M) =
      (p : ℝ) ^ (-((ramificationIdxNat M p w * inertiaDegNat M p w : ℕ) : ℝ)) := by
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding, HeightOneSpectrum.adicAbv_def,
      WithZeroMulInt.toNNReal_neg_apply _ ((w.valuation M).ne_zero_iff.mpr
        (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))]
    push_cast; rw [absNorm_eq_pow_inertiaDegNat hw, Nat.cast_pow]
    have hlogp : WithZero.log (w.valuation M (p : M)) = -(ramificationIdxNat M p w : ℤ) := by
      rw [show (p : M) = algebraMap (𝓞 M) M (p : 𝓞 M) by simp,
        HeightOneSpectrum.valuation_of_algebraMap]
      let k := idealVal w (p : 𝓞 M)
      have hk : k = ramificationIdxNat M p w := idealVal_natCast_eq_ramificationIdxNat w p
      have hle_k := (w.intValuation_le_pow_iff_mem (p : 𝓞 M) k).mpr
        ((mem_pow_iff_le_idealVal w hp_ne0 k).mpr le_rfl)
      have hgt_k : ¬ w.intValuation (p : 𝓞 M) ≤ WithZero.exp (-((k + 1 : ℕ) : ℤ)) := fun h ↦ by
        have := (mem_pow_iff_le_idealVal w hp_ne0 (k + 1)).mp
          ((w.intValuation_le_pow_iff_mem (p : 𝓞 M) (k + 1)).mp h); omega
      rw [← WithZero.exp_log (w.intValuation_ne_zero (p : 𝓞 M) hp_ne0),
        WithZero.exp_le_exp] at hle_k hgt_k
      have hlog_eq : WithZero.log (w.intValuation (p : 𝓞 M)) = -(k : ℤ) := by omega
      rw [hlog_eq, hk]
    rw [hlogp, ← Real.rpow_natCast, ← Real.rpow_intCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
    congr 1; push_cast; ring
  have hc_val : c = ((ramificationIdxNat M p w * inertiaDegNat M p w : ℕ) : ℝ) := by
    have h1 := funext_iff.mp hc_eq (p : M); change v₂ (p : M) ^ c = (FinitePlace.mk w) (p : M) at h1
    rw [hcp, hw_p, Real.inv_rpow (Nat.cast_nonneg p), ← Real.rpow_neg (Nat.cast_nonneg p)] at h1
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    linarith [(Real.rpow_right_inj (zero_lt_one.trans hp_gt1) hp_gt1.ne').mp h1]
  have hfun := funext_iff.mp hc_eq x; change v₂ x ^ c = (FinitePlace.mk w) x at hfun
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding] at hfun
  rw [← hfun, hc_val, Real.rpow_natCast]; rfl

private lemma prod_Ioi_eq_prod_filter {N : ℕ} (h : Fin N → Fin N → ℝ) :
    (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, h i j) =
      ∏ q ∈ Finset.univ.filter (fun q : Fin N × Fin N ↦ q.1 < q.2), h q.1 q.2 := by
  classical
  simp_rw [show ∀ i : Fin N, Finset.Ioi i = Finset.univ.filter (i < ·) from
    fun i ↦ by ext j; simp [Finset.mem_Ioi], Finset.prod_filter]
  exact (Fintype.prod_prod_type
    (fun q : Fin N × Fin N ↦ if q.1 < q.2 then h q.1 q.2 else 1)).symm

private lemma prod_Ioi_mul_eq_prod_pow {N : ℕ} (f : Fin N → ℝ) :
    (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, f i * f j) = ∏ i : Fin N, f i ^ (N - 1) := by
  classical
  let pairs := Finset.univ.filter (fun q : Fin N × Fin N ↦ q.1 < q.2)
  have hright : (∏ q ∈ pairs, f q.2) = ∏ j : Fin N, f j ^ (Finset.Iio j).card := by
    have h1 : (∏ j : Fin N, ∏ _i ∈ Finset.Iio j, f j) =
        ∏ q : Fin N × Fin N, if q.2 < q.1 then f q.1 else 1 := by
      simp_rw [show ∀ j : Fin N, Finset.Iio j = Finset.univ.filter (· < j) from
        fun j ↦ by ext i; simp [Finset.mem_Iio], Finset.prod_filter]
      exact (Fintype.prod_prod_type (fun q : Fin N × Fin N ↦ if q.2 < q.1 then f q.1 else 1)).symm
    have h2 : (∏ q : Fin N × Fin N, if q.2 < q.1 then f q.1 else 1) = ∏ q ∈ pairs, f q.2 := by
      rw [Finset.prod_filter]
      exact Fintype.prod_equiv (Equiv.prodComm (Fin N) (Fin N)) _ _ fun _ ↦ rfl
    exact (h1.trans h2).symm.trans (Finset.prod_congr rfl fun j _ ↦ Finset.prod_const _)
  rw [prod_Ioi_eq_prod_filter (fun i j ↦ f i * f j), Finset.prod_mul_distrib,
    ← prod_Ioi_eq_prod_filter (fun i _ ↦ f i), hright]
  simp_rw [Finset.prod_const]; rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_; rw [← pow_add]; congr 1
  have hdisj : Disjoint (Finset.Ioi k) (Finset.Iio k) := Finset.disjoint_left.mpr fun j h₁ h₂ ↦
    (lt_asymm (Finset.mem_Ioi.mp h₁) (Finset.mem_Iio.mp h₂)).elim
  have hunion : Finset.Ioi k ∪ Finset.Iio k = Finset.univ.erase k := by
    ext j; simp only [Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio, Finset.mem_erase,
      Finset.mem_univ, and_true, ne_iff_lt_or_gt, or_comm]
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ k),
    Finset.card_fin]

private lemma max_le_max_one_mul {x y : ℝ} (hy : 0 ≤ y) : max x y ≤ max x 1 * max y 1 := by
  rcases max_choice x y with hm | hm
  · rw [hm]; simpa only [mul_one] using mul_le_mul (le_max_left _ _) (le_max_right _ _)
      (zero_le_one : (0 : ℝ) ≤ 1) (le_trans zero_le_one (le_max_right _ _))
  · rw [hm]; simpa only [one_mul] using mul_le_mul (le_max_right _ _) (le_max_left _ _)
      hy (le_trans zero_le_one (le_max_right _ _))

private lemma exists_place_bin_bound {L : Type*} [Field L] [Algebra ℚ L] [IsGalois ℚ L]
    {M : Type*} [Field M] [NumberField M] [IsGalois ℚ M]
    {N : ℕ} (a : Fin N → M) (jM : M →+* L) {p : ℕ} [Fact p.Prime]
    {E : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])} [Module.Finite ℚ_[p] E]
    (ι₀ : L →+* E) (g h : FinitePlace M → ℝ)
    (hg_def : ∀ v, g v = ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, v (a i - a j))
    (hh_def : ∀ v, h v = ∏ i : Fin N, max (v (a i)) 1 ^ (N - 1))
    {w : HeightOneSpectrum (𝓞 M)} (hw : w ∈ primesOverNat M p) :
    ∃ m_w : ℕ,
      (1 / 2 : ℝ) * ((N : ℝ) ^ 2 / ((p : ℝ) ^ bzLocalInertiaDeg L p + 1) - (N : ℝ)) ≤ m_w ∧
      g (FinitePlace.mk w) ≤
        ((p : ℝ) ^ (-(1 / (bzLocalRamificationIdx L p : ℝ)))) ^
            (ramificationIdxNat M p w * inertiaDegNat M p w * m_w) *
          h (FinitePlace.mk w) := by
  classical
  let F := bzLocalClosure ι₀
  let _ := TauCeti.finiteIntermediateFieldValuativeRel ℚ_[p] (AlgebraicClosure ℚ_[p]) F
  let _ := TauCeti.finiteIntermediateFieldTopology ℚ_[p] (AlgebraicClosure ℚ_[p]) F
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField ℚ_[p]
    (AlgebraicClosure ℚ_[p]) F
  have := TauCeti.finiteIntermediateField_valuativeExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) F
  let _ : Fintype 𝓀[F] := Fintype.ofFinite _
  have he_eq : bzLocalRamificationIdx L p = TauCeti.ramificationIndex ℚ_[p] F :=
    (bzLocalRamificationIdx_eq_of_embedding E ι₀).trans (bzFieldRamificationIdx_def p F)
  have hf_eq : bzLocalInertiaDeg L p = TauCeti.inertiaDegree ℚ_[p] F :=
    (bzLocalInertiaDeg_eq_of_embedding E ι₀).trans (bzFieldInertiaDeg_def p F)
  let j₀ : M →+* F := RingHom.comp
    { toFun := fun x ↦ ⟨(ι₀ x : AlgebraicClosure ℚ_[p]),
        IntermediateField.subset_adjoin ℚ_[p] _ ⟨x, rfl⟩⟩,
      map_one' := Subtype.ext (by simp), map_mul' := fun _ _ ↦ Subtype.ext (by simp),
      map_zero' := Subtype.ext (by simp), map_add' := fun _ _ ↦ Subtype.ext (by simp) } jM
  have hcard_bin : Fintype.card (Option 𝓀[F]) = p ^ bzLocalInertiaDeg L p + 1 := by
    rw [Fintype.card_option, ← Nat.card_eq_fintype_card,
      TauCeti.natCard_residueField ℚ_[p] F, Padic.natCard_residueField p, hf_eq]
  obtain ⟨ι', hι'⟩ := exists_hom_adicAbv_eq F j₀ hw
  let bin : Fin N → Option 𝓀[F] := fun i ↦
    if h : ‖(ι' (a i) : AlgebraicClosure ℚ_[p])‖ ≤ 1 then
      some (IsLocalRing.residue 𝒪[F] ⟨ι' (a i), (mem_integerRing_iff_norm_le_one' F _).mpr h⟩)
    else none
  let Ssame := Finset.univ.filter fun q : Fin N × Fin N ↦ q.1 < q.2 ∧ bin q.1 = bin q.2
  refine ⟨Ssame.card, ?_, ?_⟩
  · have hcs := card_filter_lt_and_eq_ge bin
    rwa [hcard_bin, Nat.cast_add, Nat.cast_pow, Nat.cast_one] at hcs
  · let c_p : ℝ := (p : ℝ) ^ (-(1 / (bzLocalRamificationIdx L p : ℝ)))
    let ewf : ℕ := ramificationIdxNat M p w * inertiaDegNat M p w
    have hpair : ∀ i : Fin N, ∀ j ∈ Finset.Ioi i, FinitePlace.mk w (a i - a j) ≤
        (if bin i = bin j then c_p ^ ewf else 1) *
          (max (FinitePlace.mk w (a i)) 1 * max (FinitePlace.mk w (a j)) 1) := fun i j _ ↦ by
      have hmk_eq : ∀ x : M, FinitePlace.mk w x = ‖(ι' x : AlgebraicClosure ℚ_[p])‖ ^ ewf :=
        fun x ↦ by rw [FinitePlace.mk_apply, FinitePlace.norm_embedding, hι' x]
      by_cases hij : bin i = bin j
      · rw [ite_eq_left hij, hmk_eq (a i - a j), hmk_eq (a i), hmk_eq (a j)]
        have hnorm_sub := padicAlgCl_norm_sub_le_of_same_bin F hij
        rw [← he_eq, ← map_sub] at hnorm_sub
        have hpow_le := pow_le_pow_left₀ (norm_nonneg _) hnorm_sub ewf
        have hmax_pow : ∀ r : ℝ, 0 ≤ r → max 1 r ^ ewf = max (r ^ ewf) 1 := fun r hr ↦ by
          rcases le_total r 1 with h | h
          · rw [max_eq_left h, one_pow, max_eq_right (pow_le_one₀ hr h)]
          · rw [max_eq_right h, max_eq_left (one_le_pow₀ h)]
        rw [mul_pow, mul_pow, hmax_pow _ (norm_nonneg _), hmax_pow _ (norm_nonneg _)] at hpow_le
        simpa only [mul_assoc] using hpow_le
      · rw [ite_eq_right hij, one_mul]
        calc FinitePlace.mk w (a i - a j)
            ≤ max (FinitePlace.mk w (a i)) (FinitePlace.mk w (a j)) := by
              rw [sub_eq_add_neg]; simpa [map_neg_eq_map] using
                FinitePlace.add_le (FinitePlace.mk w) (a i) (-a j)
          _ ≤ _ := max_le_max_one_mul (apply_nonneg _ _)
    have hprod_le : g (FinitePlace.mk w) ≤
        (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, if bin i = bin j then c_p ^ ewf else 1) *
          (∏ i : Fin N, ∏ j ∈ Finset.Ioi i,
            max (FinitePlace.mk w (a i)) 1 * max (FinitePlace.mk w (a j)) 1) := by
      rw [hg_def, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ apply_nonneg _ _)
        fun i _ ↦ ?_
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ apply_nonneg _ _) fun j hj ↦ hpair i j hj
    have hprod_c : (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, if bin i = bin j then c_p ^ ewf else 1) =
        c_p ^ (ewf * Ssame.card) := by
      rw [prod_Ioi_eq_prod_filter (fun i j ↦ if bin i = bin j then c_p ^ ewf else 1),
        Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, ← pow_mul,
        show {x ∈ Finset.univ.filter (fun q : Fin N × Fin N ↦ q.1 < q.2) | bin x.1 = bin x.2} =
          Ssame from by ext ⟨i, j⟩; simp [Ssame]]
    rwa [hprod_c, prod_Ioi_mul_eq_prod_pow (fun i ↦ max (FinitePlace.mk w (a i)) 1), ← hh_def]
      at hprod_le

private lemma finitePlace_prod_sub_le_at_prime {L : Type*} [Field L] [Algebra ℚ L] [IsGalois ℚ L]
    {M : Type*} [Field M] [NumberField M] [IsGalois ℚ M]
    {N : ℕ} (a : Fin N → M) (jM : M →+* L) {p : ℕ} (hp_mem : p ∈ bombieriZannierLocalPrimes L)
    (g h : FinitePlace M → ℝ)
    (hg_def : ∀ v, g v = ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, v (a i - a j))
    (hh_def : ∀ v, h v = ∏ i : Fin N, max (v (a i)) 1 ^ (N - 1)) :
    ∏ w ∈ primesOverNat M p, g (FinitePlace.mk w) ≤
      (p : ℝ) ^ (-(Module.finrank ℚ M : ℝ) * (1 / 2 : ℝ) *
        ((N : ℝ) ^ 2 / ((p : ℝ) ^ bzLocalInertiaDeg L p + 1) - (N : ℝ)) /
          (bzLocalRamificationIdx L p : ℝ)) *
        ∏ w ∈ primesOverNat M p, h (FinitePlace.mk w) := by
  classical
  have : Fact p.Prime := ⟨hp_mem.1⟩
  let hE := (mem_bombieriZannierLocalPrimes_iff.mp hp_mem).2; let E := hE.choose
  let _ : Module.Finite ℚ_[p] E := hE.choose_spec.1
  let ι₀ : L →+* E := (Classical.choice hE.choose_spec.2).toRingHom
  have hw_bound : ∀ w ∈ primesOverNat M p, ∃ m_w : ℕ,
      (1 / 2 : ℝ) * ((N : ℝ) ^ 2 / ((p : ℝ) ^ bzLocalInertiaDeg L p + 1) - (N : ℝ)) ≤ m_w ∧
      g (FinitePlace.mk w) ≤
        ((p : ℝ) ^ (-(1 / (bzLocalRamificationIdx L p : ℝ)))) ^
            (ramificationIdxNat M p w * inertiaDegNat M p w * m_w) *
          h (FinitePlace.mk w) :=
    fun w hw ↦ exists_place_bin_bound a jM ι₀ g h hg_def hh_def hw
  choose m hm_ge hm_le using hw_bound
  have hc_p_pos : (0 : ℝ) < (p : ℝ) ^ (-(1 / (bzLocalRamificationIdx L p : ℝ))) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have hw_term_le : ∀ w (hw : w ∈ primesOverNat M p),
      ((p : ℝ) ^ (-(1 / (bzLocalRamificationIdx L p : ℝ)))) ^
          (ramificationIdxNat M p w * inertiaDegNat M p w * m w hw) ≤
        (p : ℝ) ^ (-((ramificationIdxNat M p w * inertiaDegNat M p w : ℕ) : ℝ) * (1 / 2 : ℝ) *
          ((N : ℝ) ^ 2 / ((p : ℝ) ^ bzLocalInertiaDeg L p + 1) - (N : ℝ)) /
            (bzLocalRamificationIdx L p : ℝ)) := fun w hw ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
    refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) ?_
    have hm_mul := mul_le_mul_of_nonneg_left (hm_ge w hw)
      (Nat.cast_nonneg (ramificationIdxNat M p w * inertiaDegNat M p w))
    have he_posR : (0 : ℝ) < (bzLocalRamificationIdx L p : ℝ) := by
      exact_mod_cast bzLocalRamificationIdx_pos hp_mem
    have hdiv := neg_le_neg (div_le_div_of_nonneg_right hm_mul he_posR.le)
    push_cast at hdiv ⊢; ring_nf at hdiv ⊢; exact hdiv
  have h1 : ∏ w ∈ primesOverNat M p, g (FinitePlace.mk w) ≤ ∏ w ∈ (primesOverNat M p).attach,
      (((p : ℝ) ^ (-(1 / (bzLocalRamificationIdx L p : ℝ)))) ^
          (ramificationIdxNat M p w.val * inertiaDegNat M p w.val * m w.val w.property) *
        h (FinitePlace.mk w.val)) := by
    rw [← Finset.prod_attach (primesOverNat M p) (fun w ↦ g (FinitePlace.mk w))]
    refine Finset.prod_le_prod₀ (fun w _ ↦ ?_) (fun w _ ↦ hm_le w.val w.property)
    rw [hg_def]; exact Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ apply_nonneg _ _
  rw [Finset.prod_mul_distrib,
    Finset.prod_attach (primesOverNat M p) (fun w ↦ h (FinitePlace.mk w))] at h1
  have h2 : ∏ w ∈ (primesOverNat M p).attach,
      ((p : ℝ) ^ (-(1 / (bzLocalRamificationIdx L p : ℝ)))) ^
          (ramificationIdxNat M p w.val * inertiaDegNat M p w.val * m w.val w.property) ≤
      ∏ w ∈ primesOverNat M p,
        (p : ℝ) ^ (-((ramificationIdxNat M p w * inertiaDegNat M p w : ℕ) : ℝ) * (1 / 2 : ℝ) *
          ((N : ℝ) ^ 2 / ((p : ℝ) ^ bzLocalInertiaDeg L p + 1) - (N : ℝ)) /
            (bzLocalRamificationIdx L p : ℝ)) := by
    rw [← Finset.prod_attach (primesOverNat M p)]
    exact Finset.prod_le_prod₀
        (fun _ _ ↦ pow_nonneg hc_p_pos.le _) fun w _ ↦ hw_term_le w.val w.property
  refine (h1.trans (mul_le_mul_of_nonneg_right h2 (Finset.prod_nonneg fun _ _ ↦ by
    rw [hh_def]; exact Finset.prod_nonneg fun _ _ ↦
      pow_nonneg (le_trans zero_le_one (le_max_right _ _)) _))).trans_eq ?_
  congr 1; rw [← Real.rpow_sum_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos)]; congr 1
  have hsum_ef : (∑ w ∈ primesOverNat M p,
      ((ramificationIdxNat M p w * inertiaDegNat M p w : ℕ) : ℝ)) = (Module.finrank ℚ M : ℝ) := by
    exact_mod_cast sum_ramificationIdxNat_mul_inertiaDegNat M p
  rw [show (∑ w ∈ primesOverNat M p,
      (-((ramificationIdxNat M p w * inertiaDegNat M p w : ℕ) : ℝ) * (1 / 2 : ℝ) *
        ((N : ℝ) ^ 2 / ((p : ℝ) ^ bzLocalInertiaDeg L p + 1) - (N : ℝ)) /
          (bzLocalRamificationIdx L p : ℝ))) =
      (∑ w ∈ primesOverNat M p, ((ramificationIdxNat M p w * inertiaDegNat M p w : ℕ) : ℝ)) *
        (-(1 / 2 : ℝ) * ((N : ℝ) ^ 2 / ((p : ℝ) ^ bzLocalInertiaDeg L p + 1) - (N : ℝ)) /
          (bzLocalRamificationIdx L p : ℝ)) by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    hsum_ef]
  ring

private lemma finitePlace_prod_sub_le {L : Type*} [Field L] [Algebra ℚ L] [IsGalois ℚ L]
    {M : Type*} [Field M] [NumberField M] [IsGalois ℚ M]
    {N : ℕ} (a : Fin N → M) (ha_inj : Function.Injective a)
    (T : Finset ℕ) (hT : ∀ p ∈ T, p ∈ bombieriZannierLocalPrimes L) (jM : M →+* L) :
    ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ∏ᶠ v : FinitePlace M, v (a i - a j) ≤
      (∏ p ∈ T, (p : ℝ) ^ (-(Module.finrank ℚ M : ℝ) * (1 / 2 : ℝ) *
        ((N : ℝ) ^ 2 / ((p : ℝ) ^ bzLocalInertiaDeg L p + 1) - (N : ℝ)) /
          (bzLocalRamificationIdx L p : ℝ))) *
        ∏ i : Fin N, (∏ᶠ v : FinitePlace M, max (v (a i)) 1) ^ (N - 1) := by
  classical
  have hsub_ne : ∀ i : Fin N, ∀ j ∈ Finset.Ioi i, a i - a j ≠ 0 := fun i j hj ↦
    sub_ne_zero.mpr (fun h ↦ (Finset.mem_Ioi.mp hj).ne (ha_inj h))
  let g : FinitePlace M → ℝ := fun v ↦ ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, v (a i - a j)
  let h : FinitePlace M → ℝ := fun v ↦ ∏ i : Fin N, max (v (a i)) 1 ^ (N - 1)
  have hg_supp : (Function.mulSupport g).Finite :=
    (Set.finite_iUnion fun i : Fin N ↦ (Finset.Ioi i).finite_toSet.biUnion fun j hj ↦
      FinitePlace.hasFiniteMulSupport (hsub_ne i j hj)).subset fun v hv ↦ by
      by_contra hnot; apply hv
      exact Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun j hj ↦ by
        by_contra hne1; exact hnot (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion₂.mpr ⟨j, hj, hne1⟩⟩)
  have hh_supp : (Function.mulSupport h).Finite :=
    (Set.finite_iUnion fun i : Fin N ↦
      FinitePlace.hasFiniteMulSupport_max_one (a i)).subset fun v hv ↦ by
      by_contra hnot; apply hv; refine Finset.prod_eq_one fun i _ ↦ ?_
      rw [show max (v (a i)) 1 = 1 from by
        by_contra hne1; exact hnot (Set.mem_iUnion.mpr ⟨i, hne1⟩), one_pow]
  let S_places : Finset (FinitePlace M) :=
    T.biUnion fun p ↦ (primesOverNat M p).image FinitePlace.mk
  let U : Finset (FinitePlace M) := S_places ∪ hg_supp.toFinset ∪ hh_supp.toFinset
  have hU_g : ∏ᶠ v : FinitePlace M, g v = ∏ v ∈ U, g v := finprod_eq_prod_of_mulSupport_subset g
    fun v hv ↦ Finset.mem_union_left _ (Finset.mem_union_right _ (hg_supp.mem_toFinset.mpr hv))
  have hU_h : ∏ᶠ v : FinitePlace M, h v = ∏ v ∈ U, h v := finprod_eq_prod_of_mulSupport_subset h
    fun v hv ↦ Finset.mem_union_right _ (hh_supp.mem_toFinset.mpr hv)
  have hswap_g : ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ∏ᶠ v : FinitePlace M, v (a i - a j) =
      ∏ᶠ v : FinitePlace M, g v := by
    simp_rw [fun i ↦ prod_finprod_comm (Finset.Ioi i) (fun j (v : FinitePlace M) ↦ v (a i - a j))
      fun j hj ↦ FinitePlace.hasFiniteMulSupport (hsub_ne i j hj)]
    refine prod_finprod_comm Finset.univ
      (fun i (v : FinitePlace M) ↦ ∏ j ∈ Finset.Ioi i, v (a i - a j)) fun i _ ↦
      ((Finset.Ioi i).finite_toSet.biUnion fun j hj ↦
        FinitePlace.hasFiniteMulSupport (hsub_ne i j hj)).subset fun v hv ↦ by
        by_contra hnot; apply hv; exact Finset.prod_eq_one fun j hj ↦ by
          by_contra hne1; exact hnot (Set.mem_iUnion₂.mpr ⟨j, hj, hne1⟩)
  have hswap_h : ∏ i : Fin N, (∏ᶠ v : FinitePlace M, max (v (a i)) 1) ^ (N - 1) =
      ∏ᶠ v : FinitePlace M, h v := by
    simp_rw [fun i ↦ finprod_pow (FinitePlace.hasFiniteMulSupport_max_one (a i)) (N - 1)]
    exact prod_finprod_comm Finset.univ (fun i (v : FinitePlace M) ↦ max (v (a i)) 1 ^ (N - 1))
      fun i _ ↦ (FinitePlace.hasFiniteMulSupport_max_one (a i)).subset fun v hv h1 ↦
        hv (by simp [h1])
  have hg_le_h : ∀ v : FinitePlace M, g v ≤ h v := fun v ↦
    (Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ apply_nonneg v _) fun i _ ↦
      Finset.prod_le_prod₀ (fun _ _ ↦ apply_nonneg v _) fun j _ ↦ by
        calc v (a i - a j) ≤ max (v (a i)) (v (a j)) := by
              rw [sub_eq_add_neg]; simpa [map_neg_eq_map] using FinitePlace.add_le v (a i) (-a j)
          _ ≤ max (v (a i)) 1 * max (v (a j)) 1 := max_le_max_one_mul (apply_nonneg v _)).trans_eq
      (prod_Ioi_mul_eq_prod_pow (fun i ↦ max (v (a i)) 1))
  have hdisj_S : (T : Set ℕ).PairwiseDisjoint fun p ↦ (primesOverNat M p).image FinitePlace.mk := by
    intro p₁ _ p₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    rintro v hv₁ hv₂; simp only [Finset.mem_image] at hv₁ hv₂
    obtain ⟨w₁, hw₁, rfl⟩ := hv₁; obtain ⟨w₂, hw₂, hw_eq⟩ := hv₂
    have hw_eq' : w₁ = w₂ := FinitePlace.mk_eq_iff.mp hw_eq.symm; subst hw_eq'
    have hspan := (mem_primesOverNat_iff.mp hw₁).over.trans (mem_primesOverNat_iff.mp hw₂).over.symm
    rw [Ideal.span_singleton_eq_span_singleton] at hspan
    exact hne (by simpa using Int.associated_iff_natAbs.mp hspan)
  have hS_prod : ∀ φ : FinitePlace M → ℝ,
      ∏ v ∈ S_places, φ v = ∏ p ∈ T, ∏ w ∈ primesOverNat M p, φ (FinitePlace.mk w) := fun φ ↦ by
    rw [Finset.prod_biUnion hdisj_S]
    exact Finset.prod_congr rfl fun p _ ↦ Finset.prod_image fun _ _ _ _ hw ↦
      FinitePlace.mk_eq_iff.mp hw
  have hg_nn : ∀ v, 0 ≤ g v := fun v ↦
    Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ apply_nonneg v _
  have hS_places_le : ∏ v ∈ S_places, g v ≤
      (∏ p ∈ T, (p : ℝ) ^ (-(Module.finrank ℚ M : ℝ) * (1 / 2 : ℝ) *
        ((N : ℝ) ^ 2 / ((p : ℝ) ^ bzLocalInertiaDeg L p + 1) - (N : ℝ)) /
          (bzLocalRamificationIdx L p : ℝ))) * ∏ v ∈ S_places, h v := by
    rw [hS_prod g, hS_prod h, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hg_nn _)
      fun p hp ↦ finitePlace_prod_sub_le_at_prime a jM (hT p hp) g h (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hU_sub : S_places ⊆ U := Finset.subset_union_left.trans Finset.subset_union_left
  have hh_nn : ∀ v, 0 ≤ h v := fun v ↦
    Finset.prod_nonneg fun _ _ ↦ pow_nonneg (le_trans zero_le_one (le_max_right _ _)) _
  rw [hswap_g, hU_g, hswap_h, hU_h, ← Finset.prod_sdiff hU_sub, ← Finset.prod_sdiff hU_sub]
  exact ((mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun v _ ↦ hg_nn v) fun v _ ↦ hg_le_h v)
    (Finset.prod_nonneg fun v _ ↦ hg_nn v)).trans (mul_le_mul_of_nonneg_left hS_places_le
      (Finset.prod_nonneg fun v _ ↦ hh_nn v))).trans_eq (by ring)

private lemma infinitePlace_prod_sub_le {M : Type*} [Field M] [NumberField M]
    {N : ℕ} (a : Fin N → M) :
    ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ∏ v : InfinitePlace M, v (a i - a j) ^ v.mult ≤
      (N : ℝ) ^ ((Module.finrank ℚ M : ℝ) * (N : ℝ) / 2) *
        ∏ i : Fin N, (∏ v : InfinitePlace M, max (v (a i)) 1 ^ v.mult) ^ (N - 1) := by
  classical
  have hfib : ∀ (f : ℝ → ℝ) (x : M),
      ∏ v : InfinitePlace M, f (v x) ^ v.mult = ∏ φ : M →+* ℂ, f ‖φ x‖ := fun f x ↦ by
    rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ : M →+* ℂ ↦ f ‖φ x‖)]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    have hcon : ∏ φ ∈ Finset.univ.filter (fun φ : M →+* ℂ ↦ InfinitePlace.mk φ = v), f ‖φ x‖ =
        ∏ _φ ∈ Finset.univ.filter (fun φ : M →+* ℂ ↦ InfinitePlace.mk φ = v), f (v x) :=
      Finset.prod_congr rfl fun φ hφ ↦ by rw [← (Finset.mem_filter.mp hφ).2, InfinitePlace.apply]
    rw [hcon, Finset.prod_const, InfinitePlace.card_filter_mk_eq]
  have h1 : ∀ i : Fin N, ∏ j ∈ Finset.Ioi i, ∏ v : InfinitePlace M, v (a i - a j) ^ v.mult =
      ∏ j ∈ Finset.Ioi i, ∏ φ : M →+* ℂ, ‖φ (a i) - φ (a j)‖ := fun i ↦
    Finset.prod_congr rfl fun j _ ↦ by simpa [map_sub] using hfib id (a i - a j)
  have hlhs : ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ∏ v : InfinitePlace M, v (a i - a j) ^ v.mult =
      ∏ φ : M →+* ℂ, ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ‖φ (a i) - φ (a j)‖ := by
    simp_rw [h1]; rw [Finset.prod_comm]; exact Finset.prod_congr rfl fun _ _ ↦ Finset.prod_comm
  have h2 : ∀ i : Fin N, (∏ v : InfinitePlace M, max (v (a i)) 1 ^ v.mult) ^ (N - 1) =
      ∏ φ : M →+* ℂ, max 1 ‖φ (a i)‖ ^ (N - 1) := fun i ↦ by
    rw [hfib (max · 1) (a i), Finset.prod_pow]; simp_rw [max_comm]
  have hrhs_N : (N : ℝ) ^ ((Module.finrank ℚ M : ℝ) * (N : ℝ) / 2) =
      ∏ _φ : M →+* ℂ, (N : ℝ) ^ ((N : ℝ) / 2) := by
    rw [Finset.prod_const, Finset.card_univ, Embeddings.card M ℂ, ← Real.rpow_natCast,
      ← Real.rpow_mul (Nat.cast_nonneg N)]; congr 1; ring
  rw [hlhs, hrhs_N, show ∏ i : Fin N, (∏ v : InfinitePlace M, max (v (a i)) 1 ^ v.mult) ^ (N - 1) =
      ∏ φ : M →+* ℂ, ∏ i : Fin N, max 1 ‖φ (a i)‖ ^ (N - 1) by simp_rw [h2]; exact Finset.prod_comm,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
    Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    fun φ _ ↦ Matrix.prod_norm_sub_le_vandermonde_hadamard (fun i ↦ φ (a i))

private lemma exists_nat_ge_two_log_div_lt {ε C : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 2 ≤ N ∧ Real.log N / (2 * (N : ℝ)) + C / (2 * (N : ℝ)) < ε := by
  let N : ℕ := max 2 (Nat.ceil (4 / ε ^ 2) + Nat.ceil (C / ε) + 1)
  have hN2 : 2 ≤ N := le_max_left 2 _
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le zero_lt_two hN2)
  have hN_ge : (Nat.ceil (4 / ε ^ 2) : ℝ) + Nat.ceil (C / ε) + 1 ≤ N := by
    exact_mod_cast le_max_right 2 _
  have hsqrtN : 2 / ε < Real.sqrt N := by
    have h1 : 4 / ε ^ 2 < (N : ℝ) :=
      (Nat.le_ceil _).trans_lt (by linarith [show (0 : ℝ) ≤ Nat.ceil (C / ε) by positivity])
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 / ε)]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith [show (2 / ε) ^ 2 = 4 / ε ^ 2 by ring])
  have hlogN : Real.log N / (2 * (N : ℝ)) < ε / 2 := by
    have hlogN_le : Real.log N ≤ 2 * Real.sqrt N := by
      have hlog_sqrt := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hNpos)
      calc Real.log N = Real.log ((Real.sqrt N) ^ 2) := by rw [Real.sq_sqrt hNpos.le]
        _ = 2 * Real.log (Real.sqrt N) := by rw [Real.log_pow]; norm_num
        _ ≤ 2 * Real.sqrt N := by linarith
    have h1 : Real.log N / (2 * (N : ℝ)) ≤ 1 / Real.sqrt N := by
      rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr hNpos)]
      calc Real.log N * Real.sqrt N ≤ (2 * Real.sqrt N) * Real.sqrt N := by gcongr
        _ = 1 * (2 * (N : ℝ)) := by rw [mul_assoc, Real.mul_self_sqrt hNpos.le]; ring
    have h2 : 1 / Real.sqrt N < ε / 2 := by
      rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr hNpos) two_pos]
      have hmul := mul_lt_mul_of_pos_right hsqrtN hε
      rw [div_mul_cancel₀ _ hε.ne'] at hmul; linarith
    exact h1.trans_lt h2
  have hCT_N : C / (2 * (N : ℝ)) < ε / 2 := by
    have h1 : C / ε < (N : ℝ) :=
      (Nat.le_ceil _).trans_lt (by linarith [show (0 : ℝ) ≤ Nat.ceil (4 / ε ^ 2) by positivity])
    rw [div_lt_iff₀ (by positivity)]
    have hmul := mul_lt_mul_of_pos_right h1 hε; rw [div_mul_cancel₀ _ hε.ne'] at hmul; linarith
  exact ⟨N, hN2, (add_lt_add hlogN hCT_N).trans_eq (add_halves ε)⟩

/-- **Bombieri–Zannier finite-subset height bound**: if `L / ℚ` is Galois, `T` is a finite set
of primes in `bombieriZannierLocalPrimes L`, and `{α : L | NumberField.absMulHeight₁ α ≤ X}` is
infinite, then `(1 / 2 : ℝ) * ∑ p ∈ T, bzLocalTerm L p ≤ Real.log X`. -/
theorem half_sum_bzLocalTerm_le_log_of_infinite {L : Type*} [Field L] [CharZero L]
    [IsGalois ℚ L] {T : Finset ℕ} (hT : (T : Set ℕ) ⊆ bombieriZannierLocalPrimes L)
    {X : ℝ} (hinf : {α : L | NumberField.absMulHeight₁ α ≤ X}.Infinite) :
    (1 / 2 : ℝ) * ∑ p ∈ T, bzLocalTerm L p ≤ Real.log X := by
  obtain ⟨α₀, hα₀⟩ := hinf.nonempty
  have hX1 : 1 ≤ X := (one_le_absMulHeight₁ α₀).trans hα₀
  have hXpos : 0 < X := zero_lt_one.trans_le hX1
  let C_T : ℝ := ∑ p ∈ T, Real.log p / (bzLocalRamificationIdx L p : ℝ)
  have hbound_N : ∀ N : ℕ, 2 ≤ N →
      (1 / 2 : ℝ) * ∑ p ∈ T, bzLocalTerm L p ≤
        Real.log X + Real.log N / (2 * (N : ℝ)) + C_T / (2 * (N : ℝ)) := by
    intro N hN
    obtain ⟨S, hS_sub, hS_card⟩ := hinf.exists_subset_card_eq N
    let α : Fin N → L := fun i ↦ (S.equivFin.symm (Fin.cast hS_card.symm i)).val
    have hα_inj : Function.Injective α := fun i j hij ↦
      Fin.cast_injective hS_card.symm ((S.equivFin.symm).injective (Subtype.ext hij))
    let M : FiniteGaloisIntermediateField ℚ L :=
      FiniteGaloisIntermediateField.adjoin ℚ (Set.range α)
    let K : IntermediateField ℚ L := M.toIntermediateField
    let _ : NumberField K := FiniteGaloisIntermediateField.instNumberField M
    have hgalK : @IsGalois ℚ _ (↥K) _ DivisionRing.toRatAlgebra :=
      (@Subsingleton.elim (Algebra ℚ ↥K) _ DivisionRing.toRatAlgebra K.algebra) ▸ M.isGalois
    let a : Fin N → K := fun i ↦ ⟨α i, FiniteGaloisIntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
    have ha_inj : Function.Injective a := fun i j hij ↦
      hα_inj (congrArg (fun x : K ↦ (x : L)) hij)
    let D : ℕ := @Module.finrank ℚ K _ _ DivisionRing.toRatAlgebra.toModule
    have hD_pos : 0 < D := by
      have h1 : D = @Module.finrank ℚ K _ _ K.algebra.toModule :=
        congrArg (fun x : Algebra ℚ ↥K ↦ @Module.finrank ℚ K _ _ x.toModule) (Subsingleton.elim _ _)
      rw [h1]; exact @Module.finrank_pos ℚ K _ _ K.algebra.toModule _ M.finiteDimensional _ _ _
    have hD_posR : (0 : ℝ) < D := by exact_mod_cast hD_pos
    have hN_posR : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le zero_lt_two hN)
    have hprod_one : (1 : ℝ) =
        (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ∏ v : InfinitePlace K, v (a i - a j) ^ v.mult) *
          (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ∏ᶠ v : FinitePlace K, v (a i - a j)) := by
      have h1 : ∀ i : Fin N, ∀ j ∈ Finset.Ioi i,
          (∏ v : InfinitePlace K, v (a i - a j) ^ v.mult) * ∏ᶠ v : FinitePlace K, v (a i - a j) =
            1 := fun i j hj ↦
        NumberField.prod_abs_eq_one (sub_ne_zero.mpr fun h ↦ (Finset.mem_Ioi.mp hj).ne (ha_inj h))
      calc (1 : ℝ) = ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (1 : ℝ) := by simp
        _ = ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ((∏ v : InfinitePlace K, v (a i - a j) ^ v.mult) *
              ∏ᶠ v : FinitePlace K, v (a i - a j)) :=
            Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j hj ↦ (h1 i j hj).symm
        _ = _ := by simp_rw [Finset.prod_mul_distrib]
    have hinf_le := infinitePlace_prod_sub_le a
    have hfin_le := @finitePlace_prod_sub_le L _ _ _ K _ _ hgalK
      N a ha_inj T (fun p hp ↦ hT hp) K.toSubfield.subtype
    have hmul_height :
        (∏ i : Fin N, (∏ v : InfinitePlace K, max (v (a i)) 1 ^ v.mult) ^ (N - 1)) *
          (∏ i : Fin N, (∏ᶠ v : FinitePlace K, max (v (a i)) 1) ^ (N - 1)) =
          ∏ i : Fin N, Height.mulHeight₁ (a i) ^ (N - 1) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [← mul_pow, ← NumberField.mulHeight₁_eq]
    have hheight_le : ∏ i : Fin N, Height.mulHeight₁ (a i) ^ (N - 1) ≤ X ^ (D * N ^ 2) := by
      have h_each : ∀ i : Fin N, Height.mulHeight₁ (a i) ^ (N - 1) ≤ X ^ (D * (N - 1)) := fun i ↦ by
        have h_abs : NumberField.absMulHeight₁ (a i) ≤ X := by
          simpa [a] using (NumberField.absMulHeight₁_map K.toSubfield.subtype (a i)).symm.trans_le
            (hS_sub (S.equivFin.symm (Fin.cast hS_card.symm i)).property)
        rw [show Height.mulHeight₁ (a i) = NumberField.absMulHeight₁ (a i) ^ D by
          rw [NumberField.absMulHeight₁_eq_rpow,
            Real.rpow_inv_natCast_pow (Height.mulHeight₁_nonneg _) hD_pos.ne'], ← pow_mul]
        exact pow_le_pow_left₀ (zero_le_one.trans (one_le_absMulHeight₁ (a i))) h_abs (D * (N - 1))
      calc ∏ i : Fin N, Height.mulHeight₁ (a i) ^ (N - 1)
          ≤ ∏ _i : Fin N, X ^ (D * (N - 1)) := Finset.prod_le_prod₀
            (fun i _ ↦ pow_nonneg (Height.mulHeight₁_nonneg _) _) fun i _ ↦ h_each i
        _ = X ^ (D * (N - 1) * N) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
        _ ≤ X ^ (D * N ^ 2) := pow_le_pow_right₀ hX1
            ((Nat.mul_le_mul_right N (Nat.mul_le_mul_left D (Nat.sub_le N 1))).trans_eq (by ring))
    let P_T : ℝ := ∏ p ∈ T, (p : ℝ) ^ (-(D : ℝ) * (1 / 2 : ℝ) *
      ((N : ℝ) ^ 2 / ((p : ℝ) ^ bzLocalInertiaDeg L p + 1) - (N : ℝ)) /
        (bzLocalRamificationIdx L p : ℝ))
    have hPT_pos : 0 < P_T := Finset.prod_pos fun p hp ↦
      Real.rpow_pos_of_pos (by exact_mod_cast (hT hp).1.pos) _
    have hcomb : (1 : ℝ) ≤ (N : ℝ) ^ ((D : ℝ) * (N : ℝ) / 2) * P_T * X ^ (D * N ^ 2) := by
      have h2 : 0 ≤ ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ∏ᶠ v : FinitePlace K, v (a i - a j) :=
        Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
          finprod_nonneg fun _ ↦ apply_nonneg _ _
      calc (1 : ℝ) = _ := hprod_one
        _ ≤ ((N : ℝ) ^ ((D : ℝ) * (N : ℝ) / 2) *
              ∏ i : Fin N, (∏ v : InfinitePlace K, max (v (a i)) 1 ^ v.mult) ^ (N - 1)) *
              (P_T * ∏ i : Fin N, (∏ᶠ v : FinitePlace K, max (v (a i)) 1) ^ (N - 1)) :=
            mul_le_mul hinf_le hfin_le h2 (by positivity)
        _ = (N : ℝ) ^ ((D : ℝ) * (N : ℝ) / 2) * P_T *
              ∏ i : Fin N, Height.mulHeight₁ (a i) ^ (N - 1) := by rw [← hmul_height]; ring
        _ ≤ (N : ℝ) ^ ((D : ℝ) * (N : ℝ) / 2) * P_T * X ^ (D * N ^ 2) := by gcongr
    have hlog := Real.log_le_log zero_lt_one hcomb
    rw [Real.log_one, Real.log_mul (mul_pos (Real.rpow_pos_of_pos hN_posR _) hPT_pos).ne'
        (pow_pos hXpos _).ne',
      Real.log_mul (Real.rpow_pos_of_pos hN_posR _).ne' hPT_pos.ne', Real.log_rpow hN_posR,
      Real.log_pow, Real.log_prod fun p hp ↦ (Real.rpow_pos_of_pos
        (by exact_mod_cast (hT hp).1.pos) _).ne'] at hlog
    have hlog_PT : ∑ p ∈ T, Real.log ((p : ℝ) ^ (-(D : ℝ) * (1 / 2 : ℝ) *
        ((N : ℝ) ^ 2 / ((p : ℝ) ^ bzLocalInertiaDeg L p + 1) - (N : ℝ)) /
          (bzLocalRamificationIdx L p : ℝ))) =
        -(D : ℝ) * (N : ℝ) ^ 2 * ((1 / 2 : ℝ) * ∑ p ∈ T, bzLocalTerm L p) +
          (D : ℝ) * (N : ℝ) / 2 * C_T := by
      trans ∑ p ∈ T, (-(D : ℝ) * (N : ℝ) ^ 2 * ((1 / 2 : ℝ) * bzLocalTerm L p) +
        (D : ℝ) * (N : ℝ) / 2 * (Real.log p / (bzLocalRamificationIdx L p : ℝ)))
      · refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [Real.log_rpow (by exact_mod_cast (hT hp).1.pos), bzLocalTerm_def]
        have he_ne : (bzLocalRamificationIdx L p : ℝ) ≠ 0 :=
          (Nat.cast_pos.mpr (bzLocalRamificationIdx_pos (hT hp))).ne'
        have hp_ne : (p : ℝ) ^ bzLocalInertiaDeg L p + 1 ≠ 0 := by positivity
        field_simp [he_ne, hp_ne]; ring
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hlog_PT, ← sub_nonneg] at hlog
    have hdiv := div_nonneg hlog (by positivity : (0 : ℝ) ≤ (D : ℝ) * (N : ℝ) ^ 2)
    rw [show ((D : ℝ) * (N : ℝ) / 2 * Real.log N +
        (-(D : ℝ) * (N : ℝ) ^ 2 * ((1 / 2 : ℝ) * ∑ p ∈ T, bzLocalTerm L p) +
          (D : ℝ) * (N : ℝ) / 2 * C_T) + ↑(D * N ^ 2) * Real.log X - 0) /
        ((D : ℝ) * (N : ℝ) ^ 2) =
        Real.log X + Real.log N / (2 * (N : ℝ)) + C_T / (2 * (N : ℝ)) -
          (1 / 2 : ℝ) * ∑ p ∈ T, bzLocalTerm L p by
      push_cast; field_simp [hD_posR.ne', hN_posR.ne']; ring] at hdiv
    linarith
  exact le_of_forall_pos_lt_add fun ε hε ↦
    let ⟨N, hN2, hNlt⟩ := exists_nat_ge_two_log_div_lt (C := C_T) hε
    (hbound_N N hN2).trans_lt (by linarith)

/-- For any finite subset `T ⊆ bombieriZannierLocalPrimes L` and any threshold
`X < Real.exp ((1 / 2 : ℝ) * ∑ p ∈ T, bzLocalTerm L p)`, only finitely many elements of `L` have
absolute height at most `X`. -/
theorem finite_setOfPred_absMulHeight₁_le_of_lt_exp_half_sum {L : Type*} [Field L] [CharZero L]
    [IsGalois ℚ L] {T : Finset ℕ} (hT : (T : Set ℕ) ⊆ bombieriZannierLocalPrimes L)
    {X : ℝ} (hX : X < Real.exp ((1 / 2 : ℝ) * ∑ p ∈ T, bzLocalTerm L p)) :
    {α : L | NumberField.absMulHeight₁ α ≤ X}.Finite := by
  by_contra hinf
  obtain ⟨α₀, hα₀⟩ := Set.Infinite.nonempty hinf
  exact (Real.exp_le_exp.mpr (half_sum_bzLocalTerm_le_log_of_infinite hT hinf)).not_gt
    (by rwa [Real.exp_log (zero_lt_one.trans_le ((one_le_absMulHeight₁ α₀).trans hα₀))])

/-- **Bombieri–Zannier local criterion (`EReal` unified form)**: for any Galois extension `L / ℚ`,
$$\liminf_{\alpha \in L} H(\alpha) \ge
  \exp\left(\frac{1}{2} \sum_{p \in S(L)} \frac{\log p}{e_p (p^{f_p} + 1)}\right)$$
in `EReal`, valid whether the series converges or diverges. -/
theorem erealExp_half_tsum_bzLocalTerm_le_liminf {L : Type*} [Field L] [CharZero L]
    [IsGalois ℚ L] :
    erealExp (((2⁻¹ : ℝ≥0∞) *
        ∑' p : bombieriZannierLocalPrimes L, ENNReal.ofReal (bzLocalTerm L p.val) : ℝ≥0∞) : EReal) ≤
      Filter.liminf (fun α : L ↦ (NumberField.absMulHeight₁ α : EReal)) Filter.cofinite := by
  let S_enn : ℝ≥0∞ :=
    (2⁻¹ : ℝ≥0∞) * ∑' p : bombieriZannierLocalPrimes L, ENNReal.ofReal (bzLocalTerm L p.val)
  have hfin_lt : ∀ X : ℝ, (X : EReal) < erealExp (S_enn : EReal) →
      {α : L | NumberField.absMulHeight₁ α ≤ X}.Finite := by
    intro X hX
    by_cases hX1 : 1 ≤ X
    · have hXpos : 0 < X := zero_lt_one.trans_le hX1
      have hlog_lt_sup : ENNReal.ofReal (Real.log X) < S_enn := by
        cases hS : S_enn with
        | top => simp
        | coe s =>
          rw [show (S_enn : EReal) = ((s : ℝ) : EReal) from hS ▸ EReal.coe_nnreal_eq_coe_real s,
            erealExp_coe, EReal.coe_lt_coe_iff] at hX
          rw [ENNReal.ofReal_lt_coe_iff (Real.log_nonneg hX1)]
          exact (Real.log_lt_iff_lt_exp hXpos).mpr hX
      rw [show S_enn = ⨆ T : Finset (bombieriZannierLocalPrimes L),
          (2⁻¹ : ℝ≥0∞) * ∑ p ∈ T, ENNReal.ofReal (bzLocalTerm L p.val) from by
        simp only [S_enn, tsum_eq_iSup_sum, ENNReal.mul_iSup], lt_iSup_iff] at hlog_lt_sup
      obtain ⟨T₀, hT₀⟩ := hlog_lt_sup
      refine finite_setOfPred_absMulHeight₁_le_of_lt_exp_half_sum
        (T := T₀.image Subtype.val) (fun p hp ↦ (Finset.mem_image.mp hp).elim
          fun q hq ↦ hq.2 ▸ q.property) ?_
      rw [show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) from by
          rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat],
        (ENNReal.ofReal_sum_of_nonneg fun p _ ↦ bzLocalTerm_nonneg L p.val).symm,
        ← ENNReal.ofReal_mul (by positivity)] at hT₀
      have hlt_real := (ENNReal.ofReal_lt_ofReal_iff (by
        by_cases h0 : (1 / 2 : ℝ) * ∑ p ∈ T₀, bzLocalTerm L p.val = 0
        · rw [h0, ENNReal.ofReal_zero] at hT₀; exact absurd hT₀ (not_lt_of_ge zero_le)
        · exact lt_of_le_of_ne (mul_nonneg (by positivity)
            (Finset.sum_nonneg fun p _ ↦ bzLocalTerm_nonneg L p.val)) (Ne.symm h0))).mp hT₀
      rw [Finset.sum_image fun _ _ _ _ hab ↦ Subtype.ext hab]
      exact (Real.log_lt_iff_lt_exp hXpos).mp hlt_real
    · exact finite_setOfPred_absMulHeight₁_le_of_lt_exp_half_sum (T := ∅) (by simp)
        (by simpa using not_le.mp hX1)
  refine (Filter.le_liminf_iff' (by isBoundedDefault) (by isBoundedDefault)).mpr fun b hb ↦ ?_
  cases b with
  | bot => exact Filter.Eventually.of_forall fun _ ↦ bot_le
  | top => exact absurd hb (not_lt_of_ge le_top)
  | coe r =>
    filter_upwards [(hfin_lt r hb).compl_mem_cofinite] with α hα
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hα; exact EReal.coe_le_coe hα.le

/-- **Bombieri–Zannier local criterion (`EReal` convergent `Real.exp` form)**: when the local
series is summable, its exponential bounds the cofinite `liminf` of `absMulHeight₁` in `EReal`. -/
theorem exp_half_tsum_bzLocalTerm_le_liminf_ereal {L : Type*} [Field L] [CharZero L]
    [IsGalois ℚ L]
    (hsum : Summable (fun p : bombieriZannierLocalPrimes L ↦ bzLocalTerm L p.val)) :
    (Real.exp ((1 / 2 : ℝ) * ∑' p : bombieriZannierLocalPrimes L, bzLocalTerm L p.val) : EReal) ≤
      Filter.liminf (fun α : L ↦ (NumberField.absMulHeight₁ α : EReal)) Filter.cofinite := by
  have h := erealExp_half_tsum_bzLocalTerm_le_liminf (L := L)
  have heq : (2⁻¹ : ℝ≥0∞) *
      ∑' p : bombieriZannierLocalPrimes L, ENNReal.ofReal (bzLocalTerm L p.val) =
      ENNReal.ofReal ((1 / 2 : ℝ) * ∑' p : bombieriZannierLocalPrimes L, bzLocalTerm L p.val) := by
    rw [tsum_ennreal_bzLocalTerm_eq_ofReal hsum, show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) by
      rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_mul (by positivity)]
  have hnn : 0 ≤ (1 / 2 : ℝ) * ∑' p : bombieriZannierLocalPrimes L, bzLocalTerm L p.val :=
    mul_nonneg (by positivity) (tsum_nonneg fun p ↦ bzLocalTerm_nonneg L p.val)
  rwa [heq, show ((ENNReal.ofReal ((1 / 2 : ℝ) *
      ∑' p : bombieriZannierLocalPrimes L, bzLocalTerm L p.val) : ℝ≥0∞) : EReal) =
      ((1 / 2 : ℝ) * ∑' p : bombieriZannierLocalPrimes L, bzLocalTerm L p.val : ℝ) by
    rw [EReal.coe_ennreal_ofReal, max_eq_left hnn], erealExp_coe] at h

/-- **Bombieri–Zannier local criterion (`ℝ` convergent form, guarded)**: when the local series is
summable and `absMulHeight₁` is cobounded from below along `Filter.cofinite` (so `ℝ`-valued
`Filter.liminf` does not return the unbounded junk value `0`), the real `liminf` is bounded below
by `Real.exp ((1 / 2) * ∑' ..., bzLocalTerm L p)`. -/
theorem exp_half_tsum_bzLocalTerm_le_liminf {L : Type*} [Field L] [CharZero L]
    [IsGalois ℚ L]
    (hsum : Summable (fun p : bombieriZannierLocalPrimes L ↦ bzLocalTerm L p.val))
    (hcob : Filter.cofinite.IsCoboundedUnder (· ≥ ·) (NumberField.absMulHeight₁ : L → ℝ)) :
    Real.exp ((1 / 2 : ℝ) * ∑' p : bombieriZannierLocalPrimes L, bzLocalTerm L p.val) ≤
      Filter.liminf (fun α : L ↦ NumberField.absMulHeight₁ α) Filter.cofinite := by
  rw [Filter.le_liminf_iff hcob (Filter.isBoundedUnder_of ⟨1, NumberField.one_le_absMulHeight₁⟩)]
  exact fun y hy ↦ (Filter.eventually_lt_of_lt_liminf ((EReal.coe_lt_coe_iff.mpr hy).trans_le
    (exp_half_tsum_bzLocalTerm_le_liminf_ereal hsum)) (by isBoundedDefault)).mono
    fun _ hα ↦ EReal.coe_lt_coe_iff.mp hα

/-- **Bombieri–Zannier Northcott criterion (divergent series implies Property (N))**: if
`L / ℚ` is Galois and the local series diverges, then every height sublevel set in `L` is
finite. -/
theorem finite_setOfPred_absMulHeight₁_le_of_not_summable {L : Type*} [Field L] [CharZero L]
    [IsGalois ℚ L]
    (hdiv : ¬ Summable (fun p : bombieriZannierLocalPrimes L ↦ bzLocalTerm L p.val)) (X : ℝ) :
    {α : L | NumberField.absMulHeight₁ α ≤ X}.Finite := by
  by_contra hinf
  refine hdiv (summable_of_sum_le (c := 2 * Real.log X)
    (fun p ↦ bzLocalTerm_nonneg L p.val) fun T ↦ ?_)
  have hlog := half_sum_bzLocalTerm_le_log_of_infinite (T := T.image Subtype.val)
    (fun p hp ↦ by obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp; exact q.property) hinf
  rw [Finset.sum_image fun _ _ _ _ hab ↦ Subtype.ext hab] at hlog; linarith

/-- Divergent Bombieri–Zannier criterion (`Filter.Tendsto` form). -/
theorem tendsto_absMulHeight₁_cofinite_atTop_of_not_summable {L : Type*} [Field L] [CharZero L]
    [IsGalois ℚ L]
    (hdiv : ¬ Summable (fun p : bombieriZannierLocalPrimes L ↦ bzLocalTerm L p.val)) :
    Filter.Tendsto (fun α : L ↦ NumberField.absMulHeight₁ α) Filter.cofinite Filter.atTop :=
  Filter.tendsto_atTop.mpr fun X ↦ Filter.mem_cofinite.mpr
    ((finite_setOfPred_absMulHeight₁_le_of_not_summable hdiv X).subset fun (α : L) hα ↦ by
      rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hα; exact hα.le)

/-- Divergent Bombieri–Zannier criterion (`Filter.liminf = ⊤` form). -/
theorem liminf_absMulHeight₁_eq_top_of_not_summable {L : Type*} [Field L] [CharZero L]
    [IsGalois ℚ L]
    (hdiv : ¬ Summable (fun p : bombieriZannierLocalPrimes L ↦ bzLocalTerm L p.val)) :
    Filter.liminf (fun α : L ↦ (NumberField.absMulHeight₁ α : EReal)) Filter.cofinite = ⊤ := by
  have h := erealExp_half_tsum_bzLocalTerm_le_liminf (L := L)
  rw [(tsum_ennreal_bzLocalTerm_eq_top_iff L).mpr hdiv,
    ENNReal.mul_top (by norm_num : (2⁻¹ : ℝ≥0∞) ≠ 0), EReal.coe_ennreal_top, erealExp_top] at h
  exact top_unique h

/-- Divergent Bombieri–Zannier criterion stated via `ENNReal` `tsum = ⊤`. -/
theorem liminf_absMulHeight₁_eq_top_of_tsum_ennreal_eq_top {L : Type*} [Field L] [CharZero L]
    [IsGalois ℚ L]
    (hdiv : ∑' p : bombieriZannierLocalPrimes L, ENNReal.ofReal (bzLocalTerm L p.val) = ⊤) :
    Filter.liminf (fun α : L ↦ (NumberField.absMulHeight₁ α : EReal)) Filter.cofinite = ⊤ :=
  liminf_absMulHeight₁_eq_top_of_not_summable ((tsum_ennreal_bzLocalTerm_eq_top_iff L).mp hdiv)

end LocalCriterion

/-! ### 4. Concrete `[Nontrivial]` Witness (`L = ℚ`) -/

section RatWitness

/-- Over `ℚ`, every prime `p` belongs to `bombieriZannierLocalPrimes ℚ`. -/
@[simp] theorem bombieriZannierLocalPrimes_rat :
    bombieriZannierLocalPrimes ℚ = {p : ℕ | p.Prime} := by
  ext p; simp only [mem_bombieriZannierLocalPrimes_iff, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ h.1, fun hp ↦ ⟨hp, fun {_} ↦ ?_⟩⟩
  let E : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]) := ⊥
  exact ⟨E, Module.finite_of_finrank_eq_succ IntermediateField.finrank_bot,
    ⟨(Rat.castHom E).toRatAlgHom⟩⟩

private lemma bzLocal_rat_ram_inertia_eq_one {p : ℕ} (hp : p.Prime) :
    bzLocalRamificationIdx ℚ p = 1 ∧ bzLocalInertiaDeg ℚ p = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  let E : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]) := ⊥; let ι : ℚ →+* E := Rat.castHom E
  have hF : bzLocalClosure ι = ⊥ := by
    rw [bzLocalClosure_def, eq_bot_iff, IntermediateField.adjoin_le_iff]
    rintro _ ⟨q, rfl⟩; dsimp only
    rw [show (ι q : AlgebraicClosure ℚ_[p]) = (q : AlgebraicClosure ℚ_[p]) from map_ratCast _ q,
      ← show algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (q : ℚ_[p]) =
        (q : AlgebraicClosure ℚ_[p]) from map_ratCast _ q]
    exact IntermediateField.algebraMap_mem ⊥ (q : ℚ_[p])
  let _ : Module.Finite ℚ_[p] (⊥ : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) :=
    Module.finite_of_finrank_eq_succ IntermediateField.finrank_bot
  have hprod := (bzField_pos_and_mul (⊥ : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))).2.2
  rw [IntermediateField.finrank_bot] at hprod
  exact ⟨(bzLocalRamificationIdx_eq_of_embedding E ι).trans
      ((bzFieldRamificationIdx_congr hF).trans (mul_eq_one.mp hprod).1),
    (bzLocalInertiaDeg_eq_of_embedding E ι).trans
      ((bzFieldInertiaDeg_congr hF).trans (mul_eq_one.mp hprod).2)⟩

/-- Over `ℚ`, `e_p = 1` for every prime `p`. -/
@[simp] theorem bzLocalRamificationIdx_rat {p : ℕ} (hp : p.Prime) :
    bzLocalRamificationIdx ℚ p = 1 := (bzLocal_rat_ram_inertia_eq_one hp).1

/-- Over `ℚ`, `f_p = 1` for every prime `p`. -/
@[simp] theorem bzLocalInertiaDeg_rat {p : ℕ} (hp : p.Prime) :
    bzLocalInertiaDeg ℚ p = 1 := (bzLocal_rat_ram_inertia_eq_one hp).2

/-- Over `ℚ`, the Bombieri–Zannier local term at a prime `p` is `Real.log p / (p + 1)`. -/
@[simp] theorem bzLocalTerm_rat {p : ℕ} (hp : p.Prime) :
    bzLocalTerm ℚ p = Real.log p / (p + 1) := by
  rw [bzLocalTerm_def, bzLocalRamificationIdx_rat hp, bzLocalInertiaDeg_rat hp]; simp

/-- Divergence witness over `ℚ`: the Bombieri–Zannier local series over `S(ℚ)` diverges. -/
theorem not_summable_bzLocalTerm_rat :
    ¬ Summable (fun p : bombieriZannierLocalPrimes ℚ ↦ bzLocalTerm ℚ p.val) := by
  intro hsum
  have hsumP : Summable (fun p : Nat.Primes ↦ bzLocalTerm ℚ p.val) :=
    ((Set.equivOfEq bombieriZannierLocalPrimes_rat.symm).summable_iff).mpr hsum
  have hle : ∀ p : Nat.Primes, (Real.log 2 / 2) * ((1 : ℝ) / p.val) ≤ bzLocalTerm ℚ p.val := by
    intro p; rw [bzLocalTerm_rat p.property]
    have hp2 : (2 : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast p.property.two_le
    calc (Real.log 2 / 2) * ((1 : ℝ) / p.val) = Real.log 2 / (2 * (p.val : ℝ)) := by ring
      _ ≤ Real.log p.val / (2 * (p.val : ℝ)) := by gcongr
      _ ≤ Real.log p.val / ((p.val : ℝ) + 1) :=
          div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) (by positivity) (by linarith)
  exact Nat.Primes.not_summable_one_div (by
    simpa only [← mul_assoc, inv_mul_cancel₀ (by positivity : Real.log 2 / 2 ≠ 0), one_mul] using
      (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle hsumP).mul_left (Real.log 2 / 2)⁻¹)

/-- Concrete Northcott witness over `ℚ` derived from the Bombieri–Zannier local criterion. -/
theorem finite_setOfPred_absMulHeight₁_le_rat (X : ℝ) :
    {q : ℚ | NumberField.absMulHeight₁ q ≤ X}.Finite :=
  finite_setOfPred_absMulHeight₁_le_of_not_summable not_summable_bzLocalTerm_rat X

/-- Concrete `Filter.Tendsto` witness over `ℚ`: `absMulHeight₁ q → ∞` as `q` ranges over
cofinite subsets of `ℚ`. -/
theorem tendsto_absMulHeight₁_rat_cofinite_atTop :
    Filter.Tendsto (fun q : ℚ ↦ NumberField.absMulHeight₁ q) Filter.cofinite Filter.atTop :=
  tendsto_absMulHeight₁_cofinite_atTop_of_not_summable not_summable_bzLocalTerm_rat

/-- Concrete `liminf = ⊤` witness over `ℚ`. -/
theorem liminf_absMulHeight₁_rat_eq_top :
    Filter.liminf (fun q : ℚ ↦ (NumberField.absMulHeight₁ q : EReal)) Filter.cofinite = ⊤ :=
  liminf_absMulHeight₁_eq_top_of_not_summable not_summable_bzLocalTerm_rat
end RatWitness
end Field
