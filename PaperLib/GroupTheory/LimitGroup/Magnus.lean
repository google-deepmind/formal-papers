module

public import PaperLib.GroupTheory.MarkedGroup.Orderable
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import TauCeti.GroupTheory.FreeGroup.Syllables
public import TauCeti.RingTheory.WordSeries.Basic

import Mathlib.Data.List.Shortlex

/-!
# Magnus Formal Power Series, Brzozowski Derivatives, and Bi-Orderability of Free Groups

This module develops Brzozowski left derivatives and unipotent Magnus unit subgroups on
noncommutative formal word series (`TauCeti.WordSeries`), establishes normal-syllable vanishing and
carrier-word evaluation for the Magnus homomorphism over arbitrary alphabets (without decidability
or countability assumptions), proves Magnus's injectivity theorem, and constructs the shortlex
bi-positive cone yielding bi-orderability of Magnus unit groups and free groups of arbitrary rank.

## Main declarations

- `TauCeti.WordSeries.leftDeriv`, `TauCeti.WordSeries.leftDeriv_mul`, `TauCeti.WordSeries.invOne`,
  `TauCeti.WordSeries.unitOfConstantCoeffEqOne`, `TauCeti.WordSeries.magnusUnitSubgroup`,
  `TauCeti.WordSeries.MagnusUnitGroup`, `TauCeti.WordSeries.magnusUnitOfConstantCoeffEqOne`,
  `TauCeti.WordSeries.existsUnique_magnusUnitSubgroup_of_constantCoeff_eq_one`,
  `TauCeti.WordSeries.isUnit_iff_isUnit_constantCoeff`, `TauCeti.WordSeries.magnusElemUnit`,
  `FreeGroup.magnusHom`: Brzozowski left derivatives, formal inverses, Magnus unit subgroup,
  elementary Magnus units, and the Magnus homomorphism.
- `FreeGroup.coeff_magnusHom_syllableProd_eq_zero_of_length_lt`,
  `FreeGroup.coeff_magnusHom_syllableProd_carrier`,
  `FreeGroup.coeff_magnusHom_int_syllableProd_carrier`, `FreeGroup.magnusHom_injective`,
  `FreeGroup.magnusHom_int_injective`: normal-syllable vanishing, carrier evaluation, and Magnus's
  injectivity theorem.
- `TauCeti.WordSeries.magnusBiPositiveCone`,
  `TauCeti.WordSeries.isBiOrderable_magnusUnitSubgroup`,
  `TauCeti.WordSeries.isBiOrderable_magnusUnitGroup`, `FreeGroup.isBiOrderable`,
  `IsFreeGroup.isBiOrderable`: shortlex bi-positive cone and bi-orderability of Magnus unit groups
  and free groups.
- `TauCeti.WordSeries.instNontrivialMagnusUnitGroupFinTwo`,
  `FreeGroup.magnusHom_int_of_zero_ne_one`, `FreeGroup.magnusHom_int_of_zero_ne_of_one`,
  `FreeGroup.isBiOrderable_fin_two_witness`: concrete `[Nontrivial]` non-vacuity witnesses on
  `MagnusUnitGroup (Fin 2)` and the nonabelian free group `FreeGroup (Fin 2)`.
-/

public section

/-! ### 1. Brzozowski Left Derivatives, Magnus Units, and the Magnus Homomorphism -/

namespace TauCeti.WordSeries

section LeftDeriv
variable {ι R : Type*}

/-- Brzozowski left derivative $\partial_a f$ of a formal word series $f \in R\langle\langle \iota
\rangle\rangle$, shifting word coefficients by $(\partial_a f)(w) = f(a w)$. -/
def leftDeriv (a : ι) (f : WordSeries ι R) : WordSeries ι R :=
  mk fun w ↦ coeff (FreeMonoid.of a * w) f

/-- Definitional formula for `leftDeriv`. -/
theorem leftDeriv_def (a : ι) (f : WordSeries ι R) :
    leftDeriv a f = mk fun w ↦ coeff (FreeMonoid.of a * w) f := by rfl

@[simp, grind =] theorem coeff_leftDeriv (a : ι) (f : WordSeries ι R) (w : FreeMonoid ι) :
    coeff w (leftDeriv a f) = coeff (FreeMonoid.of a * w) f := by rw [leftDeriv_def, coeff_mk]

@[simp, grind =] theorem leftDeriv_zero [Zero R] (a : ι) :
    leftDeriv a (0 : WordSeries ι R) = 0 := by ext w; simp

@[simp, grind =] theorem leftDeriv_add [AddCommMonoid R] (a : ι) (f g : WordSeries ι R) :
    leftDeriv a (f + g) = leftDeriv a f + leftDeriv a g := by ext w; simp

@[simp, grind =] theorem leftDeriv_neg [AddCommGroup R] (a : ι) (f : WordSeries ι R) :
    leftDeriv a (-f) = -leftDeriv a f := by ext w; simp

@[simp, grind =] theorem leftDeriv_sub [AddCommGroup R] (a : ι) (f g : WordSeries ι R) :
    leftDeriv a (f - g) = leftDeriv a f - leftDeriv a g := by ext w; simp [sub_eq_add_neg]

@[simp, grind =] theorem leftDeriv_smul {S : Type*} [Semiring S] [AddCommMonoid R] [Module S R]
    (a : ι) (s : S) (f : WordSeries ι R) : leftDeriv a (s • f) = s • leftDeriv a f := by
  ext w; simp

@[simp, grind =] theorem leftDeriv_C [Semiring R] (a : ι) (r : R) :
    leftDeriv a (C r : WordSeries ι R) = 0 := by classical ext w; simp [FreeMonoid.ext_iff]

@[simp, grind =] theorem leftDeriv_one [Semiring R] (a : ι) :
    leftDeriv a (1 : WordSeries ι R) = 0 := by rw [← map_one C, leftDeriv_C]

/-- Kronecker-delta formula for the Brzozowski left derivative of `X b` under `[DecidableEq ι]`. -/
theorem leftDeriv_X [DecidableEq ι] [Semiring R] (a b : ι) :
    leftDeriv a (X b : WordSeries ι R) = if a = b then 1 else 0 := by
  ext w; rw [coeff_leftDeriv, coeff_X]
  split_ifs with h1 h2 h2
  · subst h2; simp [mul_left_cancel (h1.trans (mul_one _).symm)]
  · have hl := congrArg FreeMonoid.toList h1
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
      List.cons.injEq] at hl
    exact (h2 hl.1).elim
  · subst h2; rw [coeff_one, ite_eq_right fun hw ↦ h1 (by simp [hw])]
  · rw [coeff_zero]

@[simp, grind =] theorem leftDeriv_X_self [Semiring R] (a : ι) :
    leftDeriv a (X a : WordSeries ι R) = 1 := by classical simp [leftDeriv_X]

@[simp, grind =] theorem leftDeriv_X_of_ne [Semiring R] {a b : ι} (h : a ≠ b) :
    leftDeriv a (X b : WordSeries ι R) = 0 := by classical simp [leftDeriv_X, h]

/-- **Brzozowski derivative product rule**: $\partial_a(f * g) = C(f(\varepsilon)) \cdot
\partial_a g + (\partial_a f) * g$. -/
theorem leftDeriv_mul [Semiring R] (a : ι) (f g : WordSeries ι R) :
    leftDeriv a (f * g) = C (constantCoeff f) * leftDeriv a g + leftDeriv a f * g := by
  ext w
  rw [coeff_leftDeriv, coeff_mul, FreeMonoid.sum_mulAntidiagonal, FreeMonoid.toList_mul,
    FreeMonoid.toList_of, List.singleton_append, List.length_cons, Finset.sum_range_succ']
  simp only [List.take_zero, List.drop_zero, FreeMonoid.ofList_nil, List.take_succ_cons,
    List.drop_succ_cons, FreeMonoid.ofList_cons]
  rw [coeff_add, coeff_C_mul, coeff_leftDeriv, coeff_mul, FreeMonoid.sum_mulAntidiagonal, add_comm]
  exact congrArg₂ (· + ·) (by rw [← constantCoeff_apply, FreeMonoid.ofList_toList])
    (Finset.sum_congr rfl fun k _ ↦ by rw [coeff_leftDeriv])

private theorem ext_coeff_one_leftDeriv {f g : WordSeries ι R}
    (h1 : coeff 1 f = coeff 1 g) (hd : ∀ a, leftDeriv a f = leftDeriv a g) : f = g := by
  ext w; rw [← FreeMonoid.ofList_toList w]
  rcases w.toList with _ | ⟨a, l⟩
  · exact h1
  · simpa only [FreeMonoid.ofList_cons, coeff_leftDeriv] using
      congrArg (coeff (FreeMonoid.ofList l)) (hd a)
end LeftDeriv

section MagnusUnits
private def invOneList {ι R : Type*} [Ring R] (f : WordSeries ι R) : List ι → R
  | [] => 1
  | a :: w => -(Finset.range (w.length + 1)).attach.sum fun p ↦
      coeff (FreeMonoid.of a * FreeMonoid.ofList (w.take p.val)) f * invOneList f (w.drop p.val)
termination_by w => w.length
decreasing_by
  have hp := Finset.mem_range.mp p.property; simp only [List.length_cons, List.length_drop]; omega

/-- Explicit formal inverse series for any word series $f \in R\langle\langle \iota \rangle\rangle$
with constant coefficient $1$, defined recursively by $f^{-1}(\varepsilon) = 1$ and
$\partial_a(f^{-1}) = -(\partial_a f) * f^{-1}$. -/
noncomputable def invOne {ι R : Type*} [Ring R] (f : WordSeries ι R) : WordSeries ι R :=
  mk fun w ↦ invOneList f w.toList

/-- Defining recurrence characterizing `invOne f` via its constant coefficient `1` and Brzozowski
left derivatives. -/
theorem invOne_def {ι R : Type*} [Ring R] (f : WordSeries ι R) :
    constantCoeff (invOne f) = 1 ∧ ∀ a, leftDeriv a (invOne f) = -leftDeriv a f * invOne f := by
  refine ⟨by rw [constantCoeff_apply, invOne, coeff_mk, FreeMonoid.toList_one, invOneList],
    fun a ↦ WordSeries.ext fun w ↦ ?_⟩
  rw [coeff_leftDeriv, invOne, coeff_mk, FreeMonoid.toList_mul, FreeMonoid.toList_of,
    List.singleton_append, invOneList,
    Finset.sum_attach _ (fun k ↦ coeff (FreeMonoid.of a * FreeMonoid.ofList (w.toList.take k)) f *
      invOneList f (w.toList.drop k)),
    neg_mul, coeff_neg, coeff_mul, FreeMonoid.sum_mulAntidiagonal]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun k _ ↦ by simp only [coeff_leftDeriv, coeff_mk])

@[simp, grind =] theorem constantCoeff_invOne {ι R : Type*} [Ring R] (f : WordSeries ι R) :
    constantCoeff (invOne f) = 1 := (invOne_def f).1

@[simp, grind =] theorem leftDeriv_invOne {ι R : Type*} [Ring R] (a : ι) (f : WordSeries ι R) :
    leftDeriv a (invOne f) = -leftDeriv a f * invOne f := (invOne_def f).2 a

/-- Right inverse identity $f * f^{-1} = 1$ for any word series $f$ with constant term $1$. -/
theorem mul_invOne {ι R : Type*} [Ring R] {f : WordSeries ι R} (hf : constantCoeff f = 1) :
    f * invOne f = 1 :=
  ext_coeff_one_leftDeriv
    (by rw [← constantCoeff_apply, ← constantCoeff_apply, map_mul, hf, constantCoeff_invOne,
      map_one, mul_one])
    fun a ↦ by rw [leftDeriv_mul, hf, map_one, one_mul, leftDeriv_invOne, neg_mul, neg_add_cancel,
      leftDeriv_one]

/-- Left inverse identity $f^{-1} * f = 1$ for any word series $f$ with constant term $1$. -/
theorem invOne_mul {ι R : Type*} [Ring R] {f : WordSeries ι R} (hf : constantCoeff f = 1) :
    invOne f * f = 1 := by
  have h1 := mul_invOne hf; have h2 := mul_invOne (constantCoeff_invOne f)
  have hf_eq : f = invOne (invOne f) := by
    calc f = f * (invOne f * invOne (invOne f)) := by rw [h2, mul_one]
      _ = invOne (invOne f) := by rw [← mul_assoc, h1, one_mul]
  calc invOne f * f = invOne f * invOne (invOne f) := by rw [← hf_eq]
    _ = 1 := h2

/-- Bundled two-sided unit of `WordSeries ι R` constructed from $f$ with `constantCoeff f = 1`. -/
noncomputable def unitOfConstantCoeffEqOne {ι R : Type*} [Ring R] (f : WordSeries ι R)
    (hf : constantCoeff f = 1) : (WordSeries ι R)ˣ :=
  ⟨f, invOne f, mul_invOne hf, invOne_mul hf⟩

/-- Definitional formula for `unitOfConstantCoeffEqOne`. -/
theorem unitOfConstantCoeffEqOne_def {ι R : Type*} [Ring R] (f : WordSeries ι R)
    (hf : constantCoeff f = 1) :
    unitOfConstantCoeffEqOne f hf = ⟨f, invOne f, mul_invOne hf, invOne_mul hf⟩ := by rfl

@[simp, grind =] theorem val_unitOfConstantCoeffEqOne {ι R : Type*} [Ring R] (f : WordSeries ι R)
    (hf : constantCoeff f = 1) :
    ((unitOfConstantCoeffEqOne f hf : (WordSeries ι R)ˣ) : WordSeries ι R) = f := by rfl

@[simp, grind =] theorem val_inv_unitOfConstantCoeffEqOne {ι R : Type*} [Ring R]
    (f : WordSeries ι R) (hf : constantCoeff f = 1) :
    (((unitOfConstantCoeffEqOne f hf)⁻¹ : (WordSeries ι R)ˣ) : WordSeries ι R) =
      invOne f := by rfl

/-- A formal word series over a ring $R$ is a unit iff its constant coefficient is a unit in $R$. -/
theorem isUnit_iff_isUnit_constantCoeff {ι R : Type*} [Ring R] {f : WordSeries ι R} :
    IsUnit f ↔ IsUnit (constantCoeff f) := by
  refine ⟨fun hf ↦ hf.map constantCoeff, fun ⟨u, hu⟩ ↦ ?_⟩
  let uinv : R := ((u⁻¹ : Rˣ) : R)
  have h1 : f * (C uinv * invOne (f * C uinv)) = 1 := by
    rw [← mul_assoc]; exact mul_invOne (by rw [map_mul, ← hu, constantCoeff_C, Units.mul_inv])
  have h2 : (invOne (C uinv * f) * C uinv) * f = 1 := by
    rw [mul_assoc]; exact invOne_mul (by rw [map_mul, ← hu, constantCoeff_C, Units.inv_mul])
  have heq : C uinv * invOne (f * C uinv) = invOne (C uinv * f) * C uinv := by
    rw [← one_mul (C uinv * _), ← h2, mul_assoc, h1, mul_one]
  exact ⟨⟨f, C uinv * invOne (f * C uinv), h1, heq ▸ h2⟩, rfl⟩

/-- The **Magnus unit subgroup** $U_1(\iota, R) \le (R\langle\langle \iota \rangle\rangle)^\times$
consisting of all unit word series whose constant term equals $1$. -/
noncomputable def magnusUnitSubgroup (ι R : Type*) [Ring R] : Subgroup (WordSeries ι R)ˣ :=
  (Units.map constantCoeff.toMonoidHom).ker

/-- Definitional formula for `magnusUnitSubgroup`. -/
theorem magnusUnitSubgroup_def (ι R : Type*) [Ring R] :
    magnusUnitSubgroup ι R = (Units.map constantCoeff.toMonoidHom).ker := by rfl

/-- The **integral Magnus unit group** $U_1(\iota) = U_1(\iota, \mathbb{Z})$. -/
noncomputable abbrev MagnusUnitGroup (ι : Type*) : Subgroup (WordSeries ι ℤ)ˣ :=
  magnusUnitSubgroup ι ℤ

@[simp, grind =] theorem mem_magnusUnitSubgroup_iff {ι R : Type*} [Ring R]
    {u : (WordSeries ι R)ˣ} :
    u ∈ magnusUnitSubgroup ι R ↔ constantCoeff (u : WordSeries ι R) = 1 := by
  rw [magnusUnitSubgroup_def, MonoidHom.mem_ker, Units.ext_iff]; rfl

@[simp, grind =] theorem constantCoeff_coe_magnusUnitSubgroup {ι R : Type*} [Ring R]
    (u : magnusUnitSubgroup ι R) :
    constantCoeff ((u : (WordSeries ι R)ˣ) : WordSeries ι R) = 1 :=
  mem_magnusUnitSubgroup_iff.mp u.property

@[simp, grind =] theorem coeff_one_coe_magnusUnitSubgroup {ι R : Type*} [Ring R]
    (u : magnusUnitSubgroup ι R) :
    coeff 1 ((u : (WordSeries ι R)ˣ) : WordSeries ι R) = 1 := by
  rw [← constantCoeff_apply, constantCoeff_coe_magnusUnitSubgroup]

/-- Lift a formal word series $f$ with `constantCoeff f = 1` to `magnusUnitSubgroup ι R`. -/
noncomputable def magnusUnitOfConstantCoeffEqOne {ι R : Type*} [Ring R] (f : WordSeries ι R)
    (hf : constantCoeff f = 1) : magnusUnitSubgroup ι R :=
  ⟨unitOfConstantCoeffEqOne f hf, mem_magnusUnitSubgroup_iff.mpr (by simpa using hf)⟩

/-- Definitional formula for `magnusUnitOfConstantCoeffEqOne`. -/
theorem magnusUnitOfConstantCoeffEqOne_def {ι R : Type*} [Ring R] (f : WordSeries ι R)
    (hf : constantCoeff f = 1) : magnusUnitOfConstantCoeffEqOne f hf =
      ⟨unitOfConstantCoeffEqOne f hf,
        mem_magnusUnitSubgroup_iff.mpr (by simpa using hf)⟩ := by rfl

@[simp, grind =] theorem coe_magnusUnitOfConstantCoeffEqOne {ι R : Type*} [Ring R]
    (f : WordSeries ι R) (hf : constantCoeff f = 1) :
    (((magnusUnitOfConstantCoeffEqOne f hf : magnusUnitSubgroup ι R) : (WordSeries ι R)ˣ) :
      WordSeries ι R) = f := by
  rw [magnusUnitOfConstantCoeffEqOne_def, val_unitOfConstantCoeffEqOne]

@[simp, grind =] theorem val_inv_coe_magnusUnitOfConstantCoeffEqOne {ι R : Type*} [Ring R]
    (f : WordSeries ι R) (hf : constantCoeff f = 1) :
    (((((magnusUnitOfConstantCoeffEqOne f hf : magnusUnitSubgroup ι R) :
      (WordSeries ι R)ˣ))⁻¹ : (WordSeries ι R)ˣ) : WordSeries ι R) = invOne f := by
  rw [magnusUnitOfConstantCoeffEqOne_def, val_inv_unitOfConstantCoeffEqOne]

/-- Underlying formal word series of the subgroup inverse of `magnusUnitOfConstantCoeffEqOne f hf`
equals `invOne f`. -/
theorem coe_inv_magnusUnitOfConstantCoeffEqOne {ι R : Type*} [Ring R]
    (f : WordSeries ι R) (hf : constantCoeff f = 1) :
    ((((magnusUnitOfConstantCoeffEqOne f hf)⁻¹ : magnusUnitSubgroup ι R) :
      (WordSeries ι R)ˣ) : WordSeries ι R) = invOne f := by simp

/-- Every formal word series $f$ with `constantCoeff f = 1` lifts uniquely to
`magnusUnitSubgroup ι R`. -/
theorem existsUnique_magnusUnitSubgroup_of_constantCoeff_eq_one {ι R : Type*} [Ring R]
    {f : WordSeries ι R} (hf : constantCoeff f = 1) :
    ∃! v : magnusUnitSubgroup ι R, ((v : (WordSeries ι R)ˣ) : WordSeries ι R) = f :=
  ⟨magnusUnitOfConstantCoeffEqOne f hf, by simp, fun _ hu ↦ Subtype.ext (Units.ext hu)⟩

/-- For every $u \in U_1(\iota, R)$, the underlying series of $u^{-1}$ equals `invOne ↑u`. -/
theorem coe_inv_eq_invOne {ι R : Type*} [Ring R] (u : magnusUnitSubgroup ι R) :
    (((u⁻¹ : magnusUnitSubgroup ι R) : (WordSeries ι R)ˣ) : WordSeries ι R) =
      invOne ((u : (WordSeries ι R)ˣ) : WordSeries ι R) := by
  have hu : u = magnusUnitOfConstantCoeffEqOne _ (constantCoeff_coe_magnusUnitSubgroup u) :=
    Subtype.ext (Units.ext (by simp))
  conv_lhs => rw [hu]
  exact coe_inv_magnusUnitOfConstantCoeffEqOne _ _

/-- Recursive Brzozowski left-derivative formula $\partial_a(u^{-1}) = -(\partial_a u) * u^{-1}$
for any Magnus unit $u \in U_1(\iota, R)$. -/
theorem leftDeriv_coe_inv_magnusUnitSubgroup {ι R : Type*} [Ring R] (a : ι)
    (u : magnusUnitSubgroup ι R) :
    leftDeriv a (((u⁻¹ : magnusUnitSubgroup ι R) : (WordSeries ι R)ˣ) : WordSeries ι R) =
      -leftDeriv a ((u : (WordSeries ι R)ˣ) : WordSeries ι R) *
        (((u⁻¹ : magnusUnitSubgroup ι R) : (WordSeries ι R)ˣ) : WordSeries ι R) := by
  rw [coe_inv_eq_invOne, leftDeriv_invOne]

/-- The **elementary Magnus unit** $E_+(x) = 1 + X_x \in U_1(\iota, R)$. -/
noncomputable def magnusElemUnit {ι R : Type*} [Ring R] (x : ι) : magnusUnitSubgroup ι R :=
  magnusUnitOfConstantCoeffEqOne (1 + X x) (by simp)

/-- Definitional formula for `magnusElemUnit`. -/
theorem magnusElemUnit_def {ι R : Type*} [Ring R] (x : ι) :
    magnusElemUnit (R := R) x = magnusUnitOfConstantCoeffEqOne (1 + X x) (by simp) := by rfl

@[simp, grind =] theorem coe_magnusElemUnit {ι R : Type*} [Ring R] (x : ι) :
    (((magnusElemUnit x : magnusUnitSubgroup ι R) : (WordSeries ι R)ˣ) : WordSeries ι R) =
      1 + X x := by rw [magnusElemUnit_def, coe_magnusUnitOfConstantCoeffEqOne]

/-- Explicit alternating geometric-series formula for the inverse $E_-(x) = (1 + X_x)^{-1}$:
$E_-(x)(w) = (-1)^{|w|}$ if every letter of $w$ equals $x$, and $0$ otherwise. -/
theorem coeff_inv_magnusElemUnit {ι R : Type*} [Ring R] (x : ι) (w : FreeMonoid ι) :
    coeff w ((((magnusElemUnit x)⁻¹ : magnusUnitSubgroup ι R) : (WordSeries ι R)ˣ) :
      WordSeries ι R) =
      by classical exact if ∀ y ∈ w.toList, y = x then (-1 : R) ^ w.toList.length else 0 := by
  classical
  let g : WordSeries ι R :=
    mk fun v ↦ if ∀ y ∈ v.toList, y = x then (-1 : R) ^ v.toList.length else 0
  let uinv : WordSeries ι R :=
    ((((magnusElemUnit x)⁻¹ : magnusUnitSubgroup ι R) : (WordSeries ι R)ˣ) : WordSeries ι R)
  have hg_mul : (1 + X x) * g = 1 := by
    refine ext_coeff_one_leftDeriv ?_ fun a ↦ ?_
    · rw [← constantCoeff_apply, ← constantCoeff_apply, map_mul,
        show constantCoeff (1 + X x : WordSeries ι R) = 1 by simp,
        show constantCoeff g = 1 by simp [constantCoeff_apply, g], map_one, mul_one]
    · rw [leftDeriv_mul, leftDeriv_one, show constantCoeff (1 + X x : WordSeries ι R) = 1 by simp,
        map_one, one_mul, leftDeriv_add, leftDeriv_one, zero_add]
      by_cases hax : a = x
      · subst hax; rw [leftDeriv_X_self, one_mul]; ext v
        simp only [coeff_add, coeff_leftDeriv, coeff_zero, g, coeff_mk, FreeMonoid.toList_mul,
          FreeMonoid.toList_of, List.singleton_append, List.mem_cons, forall_eq_or_imp, true_and,
          List.length_cons]
        split_ifs; · rw [pow_succ', neg_one_mul, neg_add_cancel]
        · simp
      · rw [leftDeriv_X_of_ne hax, zero_mul, add_zero]; ext v
        simp [g, hax]
  have heq : uinv = g := by
    calc uinv = uinv * ((1 + X x) * g) := by rw [hg_mul, mul_one]
      _ = (((((magnusElemUnit x)⁻¹ * magnusElemUnit x : magnusUnitSubgroup ι R) :
            (WordSeries ι R)ˣ) : WordSeries ι R)) * g := by
          rw [Subgroup.coe_mul, Units.val_mul, coe_magnusElemUnit, mul_assoc]
      _ = g := by simp
  change coeff w uinv = _; rw [heq]; simp [g]
end MagnusUnits

end TauCeti.WordSeries

namespace FreeGroup

/-- The **Magnus homomorphism** $\mu_R : F(X) \to U_1(X, R)$ sending each free generator $x \in X$
to the elementary Magnus unit $E_+(x) = 1 + X_x$. -/
noncomputable def magnusHom {X : Type*} (R : Type*) [Ring R] :
    FreeGroup X →* TauCeti.WordSeries.magnusUnitSubgroup X R :=
  FreeGroup.lift TauCeti.WordSeries.magnusElemUnit

/-- Definitional formula for `FreeGroup.magnusHom`. -/
theorem magnusHom_def {X : Type*} (R : Type*) [Ring R] :
    magnusHom (X := X) R = FreeGroup.lift TauCeti.WordSeries.magnusElemUnit := by rfl

@[simp, grind =] theorem magnusHom_of {X : Type*} (R : Type*) [Ring R] (x : X) :
    magnusHom R (FreeGroup.of x) = TauCeti.WordSeries.magnusElemUnit x := by
  rw [magnusHom_def, FreeGroup.lift_apply_of]

/-- Underlying formal word series $1 + X_x$ of `FreeGroup.magnusHom` on a generator $x \in X$. -/
@[grind =] theorem coe_magnusHom_of {X : Type*} (R : Type*) [Ring R] (x : X) :
    (((magnusHom R (FreeGroup.of x) : TauCeti.WordSeries.magnusUnitSubgroup X R) :
      (TauCeti.WordSeries X R)ˣ) : TauCeti.WordSeries X R) =
      1 + TauCeti.WordSeries.X x := by simp

/-! ### 2. Magnus's Injectivity Theorem and Bi-Orderability of Free Groups -/

section MagnusInjectivity
open TauCeti TauCeti.WordSeries

private abbrev uVal {X R : Type*} [Ring R] (u : magnusUnitSubgroup X R) : WordSeries X R :=
  ((u : (WordSeries X R)ˣ) : WordSeries X R)

private lemma uVal_one {X R : Type*} [Ring R] :
    uVal (1 : magnusUnitSubgroup X R) = 1 := rfl

private lemma uVal_mul {X R : Type*} [Ring R] (u v : magnusUnitSubgroup X R) :
    uVal (u * v) = uVal u * uVal v := rfl

private noncomputable def singleLetterHom {X R : Type*} [Ring R] (x : X) :
    magnusUnitSubgroup X R →* Multiplicative R where
  toFun u := Multiplicative.ofAdd (coeff (FreeMonoid.of x) (uVal u))
  map_one' := by
    classical change Multiplicative.ofAdd (coeff (FreeMonoid.of x) (1 : WordSeries X R)) = 1
    simp
  map_mul' u v := by
    change Multiplicative.ofAdd (coeff (FreeMonoid.of x * 1) (uVal u * uVal v)) = _
    rw [← coeff_leftDeriv, leftDeriv_mul, coeff_add, coeff_C_mul,
      constantCoeff_coe_magnusUnitSubgroup, one_mul, coeff_leftDeriv, mul_one,
      coeff_mul, Finset.sum_eq_single (1, 1), coeff_leftDeriv, mul_one,
      coeff_one_coe_magnusUnitSubgroup, mul_one, add_comm, ofAdd_add]
    · intro p hp hne
      have hp2 := List.append_eq_nil_iff.mp (congrArg FreeMonoid.toList
        (Finset.mem_mulAntidiagonal.mp hp))
      exact (hne (Prod.ext (FreeMonoid.ext hp2.1) (FreeMonoid.ext hp2.2))).elim
    · simp

private lemma coeff_of_magnusElemUnit_zpow {X R : Type*} [Ring R] (x : X) (e : ℤ) :
    coeff (FreeMonoid.of x) (uVal (magnusElemUnit x ^ e)) = (e : R) := by
  have h1 : singleLetterHom (R := R) x (magnusElemUnit x) = Multiplicative.ofAdd (1 : R) := by
    classical change Multiplicative.ofAdd (coeff (FreeMonoid.of x) (1 + WordSeries.X x)) = _
    simp
  have hz := map_zpow (singleLetterHom (R := R) x) (magnusElemUnit x) e
  rw [h1, ← ofAdd_zsmul, zsmul_one] at hz; exact Multiplicative.toAdd.congr_arg hz

private def IsSupportedOnLetter {X R : Type*} [Zero R] (x : X) (f : WordSeries X R) : Prop :=
  ∀ w : FreeMonoid X, (∃ y ∈ w.toList, y ≠ x) → coeff w f = 0

private lemma isSupportedOnLetter_one {X R : Type*} [Semiring R] (x : X) :
    IsSupportedOnLetter x (1 : WordSeries X R) := by
  classical rintro w ⟨y, hy, _⟩; rw [coeff_one]
  exact ite_eq_right fun hw1 ↦ by rw [hw1, FreeMonoid.toList_one] at hy; simp at hy

private lemma isSupportedOnLetter_mul {X R : Type*} [Semiring R] {x : X}
    {f g : WordSeries X R} (hf : IsSupportedOnLetter x f) (hg : IsSupportedOnLetter x g) :
    IsSupportedOnLetter x (f * g) := fun w ⟨y, hy, hyx⟩ ↦ by
  rw [coeff_mul]; refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hlist := congrArg FreeMonoid.toList (Finset.mem_mulAntidiagonal.mp hp)
  rw [← hlist, FreeMonoid.toList_mul, List.mem_append] at hy
  rcases hy with hy1 | hy2
  · rw [hf p.1 ⟨y, hy1, hyx⟩, zero_mul]
  · rw [hg p.2 ⟨y, hy2, hyx⟩, mul_zero]

private lemma isSupportedOnLetter_magnusElemUnit_zpow {X R : Type*} [Ring R] (x : X) (e : ℤ) :
    IsSupportedOnLetter x (uVal (magnusElemUnit (R := R) x ^ e)) := by
  have hpos : ∀ n : ℕ,
      IsSupportedOnLetter x (uVal (magnusElemUnit (R := R) x ^ n)) := fun n ↦ by
    induction n with
    | zero => simpa [uVal_one] using isSupportedOnLetter_one x
    | succ k ih =>
      rw [pow_succ, uVal_mul]
      refine isSupportedOnLetter_mul ih fun w ⟨y, hy, hyx⟩ ↦ ?_
      classical
      change coeff w (((magnusElemUnit x : magnusUnitSubgroup X R) : (WordSeries X R)ˣ) :
        WordSeries X R) = 0
      rw [coe_magnusElemUnit, coeff_add, isSupportedOnLetter_one x w ⟨y, hy, hyx⟩,
        zero_add, coeff_X, ite_eq_right]
      intro hwx; rw [hwx, FreeMonoid.toList_of, List.mem_singleton] at hy; exact hyx hy
  have hneg : ∀ n : ℕ, IsSupportedOnLetter x (uVal ((magnusElemUnit (R := R) x)⁻¹ ^ n)) :=
    fun n ↦ by
      induction n with
      | zero => simpa [uVal_one] using isSupportedOnLetter_one x
      | succ k ih =>
        rw [pow_succ, uVal_mul]
        refine isSupportedOnLetter_mul ih fun w ⟨y, hy, hyx⟩ ↦ ?_
        classical
        change coeff w ((((magnusElemUnit x)⁻¹ : magnusUnitSubgroup X R) :
          (WordSeries X R)ˣ) : WordSeries X R) = 0
        rw [coeff_inv_magnusElemUnit]
        exact ite_eq_right fun hall ↦ (hyx (hall y hy)).elim
  cases e with
  | ofNat n => simpa using hpos n
  | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact hneg (n + 1)

private lemma leftDeriv_eq_zero_of_isSupportedOnLetter {X R : Type*} [Zero R] {x y : X}
    (hyx : y ≠ x) {f : WordSeries X R} (hf : IsSupportedOnLetter x f) : leftDeriv y f = 0 := by
  ext w; rw [coeff_leftDeriv, coeff_zero]; exact hf (FreeMonoid.of y * w) ⟨y, by simp, hyx⟩

private lemma leftDeriv_leftDeriv_eq_zero_of_isSupportedOnLetter {X R : Type*} [Zero R] {x y : X}
    (hyx : y ≠ x) {f : WordSeries X R} (hf : IsSupportedOnLetter x f) :
    leftDeriv y (leftDeriv x f) = 0 :=
  WordSeries.ext fun w ↦ by
    rw [coeff_leftDeriv, coeff_leftDeriv, coeff_zero]; exact hf _ ⟨y, by simp, hyx⟩

private lemma coeff_magnusElemUnit_zpow_mul_of_ne {X R : Type*} [Ring R] (x : X) (e : ℤ)
    {y : X} (hyx : y ≠ x) (w : List X) (G : WordSeries X R) :
    coeff (FreeMonoid.ofList (y :: w)) (uVal (magnusElemUnit x ^ e) * G) =
      coeff (FreeMonoid.ofList (y :: w)) G := by
  rw [FreeMonoid.ofList_cons, ← coeff_leftDeriv, leftDeriv_mul,
    constantCoeff_coe_magnusUnitSubgroup, _root_.map_one, one_mul,
    leftDeriv_eq_zero_of_isSupportedOnLetter hyx (isSupportedOnLetter_magnusElemUnit_zpow x e),
    zero_mul, add_zero, coeff_leftDeriv]

private lemma coeff_magnusElemUnit_zpow_mul_of_eq_ne {X R : Type*} [Ring R] (x : X) (e : ℤ)
    {y : X} (hyx : y ≠ x) (w : List X) (G : WordSeries X R) :
    coeff (FreeMonoid.ofList (x :: y :: w)) (uVal (magnusElemUnit x ^ e) * G) =
      coeff (FreeMonoid.ofList (x :: y :: w)) G +
        (e : R) * coeff (FreeMonoid.ofList (y :: w)) G := by
  set f : WordSeries X R := uVal (magnusElemUnit x ^ e)
  have hf_supp : IsSupportedOnLetter x f := isSupportedOnLetter_magnusElemUnit_zpow x e
  have hf_cst : constantCoeff (leftDeriv x f) = (e : R) := by
    rw [constantCoeff_apply, coeff_leftDeriv, mul_one]; exact coeff_of_magnusElemUnit_zpow x e
  rw [FreeMonoid.ofList_cons, FreeMonoid.ofList_cons, ← coeff_leftDeriv, ← coeff_leftDeriv,
    leftDeriv_mul, constantCoeff_coe_magnusUnitSubgroup, _root_.map_one, one_mul, leftDeriv_add,
    leftDeriv_mul, hf_cst, leftDeriv_leftDeriv_eq_zero_of_isSupportedOnLetter hyx hf_supp,
    zero_mul, add_zero, coeff_add, coeff_leftDeriv, coeff_leftDeriv, coeff_C_mul, coeff_leftDeriv]

private theorem coeff_magnusHom_syllableProd_aux {X R : Type*} [Ring R] :
    ∀ (s : List (X × ℤ)), IsSyllableNormal s →
      (∀ (v : List X), v.IsChain (· ≠ ·) → s.length < v.length →
        coeff (FreeMonoid.ofList v) (uVal (magnusHom R (syllableProd s))) = 0) ∧
      coeff (FreeMonoid.ofList (s.map Prod.fst)) (uVal (magnusHom R (syllableProd s))) =
        (s.map fun p ↦ (p.2 : R)).prod
  | [], _ => ⟨fun v _ hv ↦ by
      classical rcases v with _ | ⟨y, v'⟩; · simp at hv
      rw [syllableProd_nil, _root_.map_one, uVal_one, coeff_one,
        ite_eq_right fun h1 ↦ by
          have hlen := congrArg (fun u : FreeMonoid X ↦ u.toList.length) h1; simp at hlen],
    by simp⟩
  | (x, e) :: s', hs => by
    obtain ⟨hs0, hsc⟩ := isSyllableNormal_iff.mp hs
    have hs' : IsSyllableNormal s' :=
      isSyllableNormal_iff.mpr ⟨fun a ha ↦ hs0 a (List.mem_cons_of_mem _ ha), hsc.tail⟩
    obtain ⟨ih_zero, ih_prod⟩ := coeff_magnusHom_syllableProd_aux (R := R) s' hs'
    have hmul_s : uVal (magnusHom R (syllableProd ((x, e) :: s'))) =
        uVal (magnusElemUnit x ^ e) * uVal (magnusHom R (syllableProd s')) := by
      rw [syllableProd_cons, _root_.map_mul, _root_.map_zpow, magnusHom_of, uVal_mul]
    refine ⟨fun v hv_chain hv_len ↦ ?_, ?_⟩
    · rcases v with _ | ⟨y₁, _ | ⟨y₂, w⟩⟩
      · simp at hv_len
      · simp at hv_len
      · have hy12 : y₁ ≠ y₂ := (List.isChain_cons_cons.mp hv_chain).1
        have hv_len' : s'.length < (y₁ :: y₂ :: w).length := by
          simp only [List.length_cons] at hv_len ⊢; omega
        have hv'_len' : s'.length < (y₂ :: w).length := by
          simp only [List.length_cons] at hv_len ⊢; omega
        rw [hmul_s]
        by_cases hy1x : y₁ = x
        · subst hy1x
          rw [coeff_magnusElemUnit_zpow_mul_of_eq_ne y₁ e hy12.symm w,
            ih_zero (y₁ :: y₂ :: w) hv_chain hv_len',
            ih_zero (y₂ :: w) hv_chain.tail hv'_len', mul_zero, add_zero]
        · rw [coeff_magnusElemUnit_zpow_mul_of_ne x e hy1x (y₂ :: w),
            ih_zero (y₁ :: y₂ :: w) hv_chain hv_len']
    · rw [hmul_s]
      rcases s' with _ | ⟨⟨x₂, e₂⟩, s''⟩
      · simp only [syllableProd_nil, _root_.map_one, uVal_one, mul_one,
          List.map, List.prod_cons, List.prod_nil]
        simpa [FreeMonoid.ofList_singleton] using coeff_of_magnusElemUnit_zpow (R := R) x e
      · have hx12 : x ≠ x₂ := (List.isChain_cons_cons.mp hsc).1
        have hmap_chain : (x :: x₂ :: s''.map Prod.fst).IsChain (· ≠ ·) := by
          simpa using List.isChain_map_of_isChain Prod.fst (fun _ _ h ↦ h) hsc
        simp only [List.map_cons, List.prod_cons] at ih_prod ⊢
        rw [coeff_magnusElemUnit_zpow_mul_of_eq_ne x e hx12.symm (s''.map Prod.fst),
          ih_zero (x :: x₂ :: s''.map Prod.fst) hmap_chain (by simp), zero_add, ih_prod]

/-- Vanishing of the Magnus series of a normal syllable product $w = x_1^{e_1} \cdots x_r^{e_r}$
on every alternating word $v = y_1 \cdots y_m$ of length $m > r$. -/
theorem coeff_magnusHom_syllableProd_eq_zero_of_length_lt {X R : Type*} [Ring R]
    {s : List (X × ℤ)} (hs : IsSyllableNormal s) {v : List X} (hv : v.IsChain (· ≠ ·))
    (hlen : s.length < v.length) :
    coeff (FreeMonoid.ofList v)
      (((magnusHom R (syllableProd s) : magnusUnitSubgroup X R) : (WordSeries X R)ˣ) :
        WordSeries X R) = 0 :=
  (coeff_magnusHom_syllableProd_aux (R := R) s hs).1 v hv hlen

/-- Exact evaluation of the Magnus series of a normal syllable product
$w = x_1^{e_1} \cdots x_r^{e_r}$ at its syllable carrier word $x_1 x_2 \cdots x_r$:
$\mu_R(x_1^{e_1} \cdots x_r^{e_r})(x_1 \cdots x_r) = \prod_{i=1}^r e_i$. -/
theorem coeff_magnusHom_syllableProd_carrier {X R : Type*} [Ring R]
    {s : List (X × ℤ)} (hs : IsSyllableNormal s) :
    coeff (FreeMonoid.ofList (s.map Prod.fst))
      (((magnusHom R (syllableProd s) : magnusUnitSubgroup X R) : (WordSeries X R)ˣ) :
        WordSeries X R) = (s.map fun p ↦ (p.2 : R)).prod :=
  (coeff_magnusHom_syllableProd_aux (R := R) s hs).2

/-- Specialization of `FreeGroup.coeff_magnusHom_syllableProd_carrier` to $R = \mathbb{Z}$. -/
theorem coeff_magnusHom_int_syllableProd_carrier {X : Type*} {s : List (X × ℤ)}
    (hs : IsSyllableNormal s) :
    coeff (FreeMonoid.ofList (s.map Prod.fst))
      (((magnusHom ℤ (syllableProd s) : MagnusUnitGroup X) : (WordSeries X ℤ)ˣ) :
        WordSeries X ℤ) = (s.map Prod.snd).prod := by
  simpa using coeff_magnusHom_syllableProd_carrier (R := ℤ) hs

/-- **Magnus's injectivity theorem**: over any characteristic-zero ring without zero divisors $R$
and any alphabet $X$, the Magnus homomorphism $\mu_R : F(X) \to U_1(X, R)$ is injective. -/
theorem magnusHom_injective {X : Type*} (R : Type*) [Ring R] [CharZero R] [NoZeroDivisors R] :
    Function.Injective (magnusHom (X := X) R) := by
  refine (injective_iff_map_eq_one _).mpr fun w hw ↦ ?_
  obtain ⟨s, hs, rfl⟩ := exists_isSyllableNormal w
  rcases s with _ | ⟨⟨x, e⟩, s'⟩; · exact syllableProd_nil
  exfalso
  have hcoeff := coeff_magnusHom_syllableProd_carrier (R := R) hs
  have hprod_ne : (((x, e) :: s').map fun p ↦ (p.2 : R)).prod ≠ 0 :=
    List.prod_ne_zero fun h0 ↦ by
      obtain ⟨a, ha, ha0⟩ := List.mem_map.mp h0
      exact Int.cast_ne_zero.mpr ((isSyllableNormal_iff.mp hs).1 a ha) ha0
  have hcoeff_zero : coeff (FreeMonoid.ofList (((x, e) :: s').map Prod.fst))
      (uVal (magnusHom R (syllableProd ((x, e) :: s')))) = 0 := by
    classical rw [hw, uVal_one, coeff_one, ite_eq_right]
    intro h1; have hlen := congrArg (fun u : FreeMonoid X ↦ u.toList.length) h1; simp at hlen
  exact hprod_ne (hcoeff.symm.trans hcoeff_zero)

/-- **Magnus's injectivity theorem** over $\mathbb{Z}$: for every alphabet $X$, the integral Magnus
homomorphism $\mu : F(X) \to U_1(X)$ is injective. -/
theorem magnusHom_int_injective (X : Type*) :
    Function.Injective (magnusHom (X := X) ℤ) := magnusHom_injective ℤ
end MagnusInjectivity

end FreeGroup

namespace TauCeti.WordSeries

section ShortlexBiOrder
private abbrev wordShortlex {X : Type*} : FreeMonoid X → FreeMonoid X → Prop :=
  InvImage (List.Shortlex (WellOrderingRel (α := X))) FreeMonoid.toList

private lemma wordShortlex_trans {X : Type*} {u v w : FreeMonoid X}
    (huv : wordShortlex u v) (hvw : wordShortlex v w) : wordShortlex u w :=
  have : IsStrictTotalOrder (List X) (List.Lex (WellOrderingRel (α := X))) :=
    { isStrictWeakOrder_of_isOrderConnected with }
  trans_of (Prod.Lex (· < ·) (List.Lex (WellOrderingRel (α := X)))) huv hvw

private lemma length_le_of_not_wordShortlex {X : Type*} {u v : FreeMonoid X}
    (h : ¬ wordShortlex v u) : u.toList.length ≤ v.toList.length :=
  by_contra fun hlt ↦ h (List.Shortlex.of_length_lt (Nat.lt_of_not_ge hlt))

private lemma length_add_of_mem_mulAntidiagonal {X : Type*} {p : FreeMonoid X × FreeMonoid X}
    {w : FreeMonoid X} (hp : p ∈ Finset.mulAntidiagonal w) :
    p.1.toList.length + p.2.toList.length = w.toList.length := by
  simpa using congrArg (fun v : FreeMonoid X ↦ v.toList.length) (Finset.mem_mulAntidiagonal.mp hp)

private lemma length_pos_of_ne_one {X : Type*} {w : FreeMonoid X} (hw : w ≠ 1) :
    0 < w.toList.length :=
  List.length_pos_iff.mpr fun hnil ↦ hw (FreeMonoid.ext hnil)

private lemma coeff_mul_eq_zero_of_wordShortlex {X R : Type*} [Ring R] {H f : WordSeries X R}
    {u₀ p : FreeMonoid X} (hf : ∀ w, wordShortlex w u₀ → coeff w f = 0)
    (hp : p.toList.length < u₀.toList.length) : coeff p (H * f) = 0 := by
  rw [coeff_mul]; refine Finset.sum_eq_zero fun q hq ↦ ?_
  have hqlen := length_add_of_mem_mulAntidiagonal hq
  rw [hf q.2 (List.Shortlex.of_length_lt (by omega)), mul_zero]

private lemma coeff_mul_le_wordShortlex {X R : Type*} [Ring R] {f g : WordSeries X R}
    (hf1 : coeff 1 f = 1) (hg1 : coeff 1 g = 1) {u₀ : FreeMonoid X} (hu₀ : u₀ ≠ 1)
    (hf : ∀ w, wordShortlex w u₀ → w ≠ 1 → coeff w f = 0)
    (hg : ∀ w, wordShortlex w u₀ → w ≠ 1 → coeff w g = 0) :
    (∀ w, wordShortlex w u₀ → w ≠ 1 → coeff w (f * g) = 0) ∧
      coeff u₀ (f * g) = coeff u₀ f + coeff u₀ g := by
  classical
  have hsum : ∀ w, ¬ wordShortlex u₀ w → w ≠ 1 →
      coeff w (f * g) = coeff w f + coeff w g := fun w hw_le hw1 ↦ by
    have hlen_le := length_le_of_not_wordShortlex hw_le
    have hne12 : ((1 : FreeMonoid X), w) ≠ (w, 1) := fun h ↦ hw1 (congrArg Prod.fst h).symm
    rw [coeff_mul, ← Finset.add_sum_erase _ _ (by simp : ((1 : FreeMonoid X), w) ∈ _),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne12.symm, by simp⟩)]
    simp only [hf1, hg1, one_mul, mul_one]
    have hrest : ∑ p ∈ ((Finset.mulAntidiagonal w).erase (1, w)).erase (w, 1),
        coeff p.1 f * coeff p.2 g = 0 := Finset.sum_eq_zero fun p hp ↦ by
      rcases Finset.mem_erase.mp hp with ⟨hpw, hp'⟩
      rcases Finset.mem_erase.mp hp' with ⟨hp1, hpm⟩
      have hmul := Finset.mem_mulAntidiagonal.mp hpm
      have hp1_ne : p.1 ≠ 1 := fun h0 ↦ hp1 (Prod.ext h0 (by simpa [h0] using hmul))
      have hp2_pos := length_pos_of_ne_one fun h0 ↦ hpw (Prod.ext (by simpa [h0] using hmul) h0)
      have hlen_eq := length_add_of_mem_mulAntidiagonal hpm
      rw [hf p.1 (List.Shortlex.of_length_lt (by omega)) hp1_ne, zero_mul]
    rw [hrest, add_zero, add_comm]
  exact ⟨fun w hw hw1 ↦ by
      rw [hsum w (fun h ↦ _root_.asymm hw h) hw1, hf w hw hw1, hg w hw hw1, add_zero],
    hsum u₀ (irrefl_of wordShortlex u₀) hu₀⟩

private abbrev unitSeries {X R : Type*} [Ring R] (u : magnusUnitSubgroup X R) : WordSeries X R :=
  ((u : (WordSeries X R)ˣ) : WordSeries X R)

private lemma coeff_inv_eq_zero_of_wordShortlex {X R : Type*} [Ring R]
    {u : magnusUnitSubgroup X R} {u₀ : FreeMonoid X}
    (hu₀_min : ∀ w, wordShortlex w u₀ → w ≠ 1 → coeff w (unitSeries u) = 0) :
    ∀ w, wordShortlex w u₀ → w ≠ 1 → coeff w (unitSeries u⁻¹) = 0 := fun w ↦
  (InvImage.wf FreeMonoid.toList (List.Shortlex.wf WellOrderingRel.isWellOrder.wf)).induction
    (C := fun w ↦ wordShortlex w u₀ → w ≠ 1 → coeff w (unitSeries u⁻¹) = 0)
    w fun w ih hw_lt hw1 ↦ by
      classical
      have hprod1 : coeff w (unitSeries u * unitSeries u⁻¹) = 0 := by
        change coeff w (unitSeries (u * u⁻¹)) = 0; rw [mul_inv_cancel]
        change coeff w (1 : WordSeries X R) = 0; simp [hw1]
      rw [coeff_mul, ← Finset.add_sum_erase _ _ (by simp : ((1 : FreeMonoid X), w) ∈ _)]
        at hprod1
      have herase0 : ∑ p ∈ (Finset.mulAntidiagonal w).erase (1, w),
          coeff p.1 (unitSeries u) * coeff p.2 (unitSeries u⁻¹) = 0 :=
        Finset.sum_eq_zero fun p hp ↦ by
          rcases Finset.mem_erase.mp hp with ⟨hp1, hpm⟩
          have hmul := Finset.mem_mulAntidiagonal.mp hpm
          have hp1_pos := length_pos_of_ne_one fun h0 ↦
            hp1 (Prod.ext h0 (by simpa [h0] using hmul))
          have hlen_eq := length_add_of_mem_mulAntidiagonal hpm
          by_cases hp2_eq : p.2 = 1
          · rw [(by simpa [hp2_eq] using hmul : p.1 = w), hu₀_min w hw_lt hw1, zero_mul]
          · have hp2_lt : wordShortlex p.2 w := List.Shortlex.of_length_lt (by omega)
            rw [ih p.2 hp2_lt (wordShortlex_trans hp2_lt hw_lt) hp2_eq, mul_zero]
      rw [herase0, add_zero] at hprod1
      simpa [coeff_one_coe_magnusUnitSubgroup u] using hprod1

private lemma coeff_conj_aux {X R : Type*} [Ring R] {H Hinv f_plus : WordSeries X R}
    (hH1 : coeff 1 H = 1) (hHinv1 : coeff 1 Hinv = 1) {u₀ w : FreeMonoid X}
    (hf_min : ∀ v, wordShortlex v u₀ → coeff v f_plus = 0) (hw_le : ¬ wordShortlex u₀ w) :
    coeff w (H * f_plus * Hinv) =
      by classical exact if w = u₀ then coeff u₀ f_plus else 0 := by
  classical
  have hw_len := length_le_of_not_wordShortlex hw_le
  rw [coeff_mul]; split_ifs with hwu₀
  · subst hwu₀
    rw [← Finset.add_sum_erase _ _ (by simp : (w, (1 : FreeMonoid X)) ∈ _), hHinv1, mul_one]
    have hr_zero : ∑ p ∈ (Finset.mulAntidiagonal w).erase (w, 1),
        coeff p.1 (H * f_plus) * coeff p.2 Hinv = 0 := Finset.sum_eq_zero fun p hp ↦ by
      rcases Finset.mem_erase.mp hp with ⟨hpu, hpm⟩
      have hmul := Finset.mem_mulAntidiagonal.mp hpm
      have hp2_pos := length_pos_of_ne_one fun h0 ↦ hpu (Prod.ext (by simpa [h0] using hmul) h0)
      have hlen_eq := length_add_of_mem_mulAntidiagonal hpm
      rw [coeff_mul_eq_zero_of_wordShortlex hf_min (by omega), zero_mul]
    rw [hr_zero, add_zero, coeff_mul,
      ← Finset.add_sum_erase _ _ (by simp : ((1 : FreeMonoid X), w) ∈ _), hH1, one_mul]
    have hl_zero : ∑ q ∈ (Finset.mulAntidiagonal w).erase (1, w),
        coeff q.1 H * coeff q.2 f_plus = 0 := Finset.sum_eq_zero fun q hq ↦ by
      rcases Finset.mem_erase.mp hq with ⟨hqu, hqm⟩
      have hqmul := Finset.mem_mulAntidiagonal.mp hqm
      have hq1_pos := length_pos_of_ne_one fun h0 ↦ hqu (Prod.ext h0 (by simpa [h0] using hqmul))
      have hqlen := length_add_of_mem_mulAntidiagonal hqm
      rw [hf_min q.2 (List.Shortlex.of_length_lt (by omega)), mul_zero]
    rw [hl_zero, add_zero]
  · refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hpmul := Finset.mem_mulAntidiagonal.mp hp
    have hplen := length_add_of_mem_mulAntidiagonal hp
    have hHf_zero : coeff p.1 (H * f_plus) = 0 := by
      rw [coeff_mul]; refine Finset.sum_eq_zero fun q hq ↦ ?_
      have hqmul := Finset.mem_mulAntidiagonal.mp hq
      have hqlen := length_add_of_mem_mulAntidiagonal hq
      by_cases hq2_lt : wordShortlex q.2 u₀
      · rw [hf_min q.2 hq2_lt, mul_zero]
      · exfalso
        have hq2_ge := length_le_of_not_wordShortlex hq2_lt
        have hq1_eq : q.1 = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega))
        have hp2_eq : p.2 = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega))
        have hq2_eq_w : q.2 = w := by simpa [hq1_eq, hp2_eq, ← hqmul] using hpmul
        rcases trichotomous_of (List.Shortlex (WellOrderingRel (α := X))) w.toList u₀.toList with
          hw_lt | hweq | hu₀_lt
        · exact hq2_lt (hq2_eq_w.symm ▸ hw_lt)
        · exact hwu₀ (FreeMonoid.ext hweq)
        · exact hw_le hu₀_lt
    rw [hHf_zero, zero_mul]

/-- Explicit shortlex bi-positive cone on `magnusUnitSubgroup X R` over any strictly ordered ring
$R$: a nonidentity unit $u \in U_1(X, R)$ is positive when its coefficient at the shortlex-least
nonempty word $u_0$ with $u(u_0) \neq 0$ (under `WellOrderingRel` on $X$) is strictly positive. -/
noncomputable def magnusBiPositiveCone (X R : Type*) [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] : Group.BiPositiveCone (magnusUnitSubgroup X R) where
  carrier := {u | ∃ u₀ : FreeMonoid X, u₀ ≠ 1 ∧
    (∀ w, wordShortlex w u₀ → w ≠ 1 → coeff w (unitSeries u) = 0) ∧
    0 < coeff u₀ (unitSeries u)}
  one_notMem' := by
    classical rintro ⟨u₀, hu₀, _, hpos⟩
    have h0 : coeff u₀ (unitSeries (1 : magnusUnitSubgroup X R)) = 0 := by
      change coeff u₀ (1 : WordSeries X R) = 0; simp [hu₀]
    exact lt_irrefl (0 : R) (h0 ▸ hpos)
  mul_mem' {u v} := by
    rintro ⟨u₁, hu₁, hmin₁, hpos₁⟩ ⟨u₂, hu₂, hmin₂, hpos₂⟩
    have hu1 := coeff_one_coe_magnusUnitSubgroup u
    have hv1 := coeff_one_coe_magnusUnitSubgroup v
    rcases trichotomous_of (List.Shortlex (WellOrderingRel (α := X))) u₁.toList u₂.toList with
      h12 | heq | h21
    · obtain ⟨hmin_mul, hval⟩ := coeff_mul_le_wordShortlex hu1 hv1 hu₁ hmin₁
        fun w hw hw1 ↦ hmin₂ w (wordShortlex_trans hw h12) hw1
      exact ⟨u₁, hu₁, hmin_mul, by
        change 0 < coeff u₁ (unitSeries u * unitSeries v)
        rwa [hval, hmin₂ u₁ h12 hu₁, add_zero]⟩
    · obtain rfl := FreeMonoid.ext heq
      obtain ⟨hmin_mul, hval⟩ := coeff_mul_le_wordShortlex hu1 hv1 hu₁ hmin₁ hmin₂
      exact ⟨u₁, hu₁, hmin_mul, by
        change 0 < coeff u₁ (unitSeries u * unitSeries v)
        rw [hval]; exact add_pos hpos₁ hpos₂⟩
    · obtain ⟨hmin_mul, hval⟩ := coeff_mul_le_wordShortlex hu1 hv1 hu₂
        (fun w hw hw1 ↦ hmin₁ w (wordShortlex_trans hw h21) hw1) hmin₂
      exact ⟨u₂, hu₂, hmin_mul, by
        change 0 < coeff u₂ (unitSeries u * unitSeries v)
        rwa [hval, hmin₁ u₂ h21 hu₂, zero_add]⟩
  trichotomy' u := by
    by_cases hu1_eq : u = 1; · exact Or.inl hu1_eq
    right
    let S : Set (FreeMonoid X) := {w | w ≠ 1 ∧ coeff w (unitSeries u) ≠ 0}
    have hSne : S.Nonempty := by
      by_contra hS; rw [Set.not_nonempty_iff_eq_empty] at hS
      refine hu1_eq (Subtype.ext (Units.ext (WordSeries.ext fun w ↦ ?_)))
      classical rw [Subgroup.coe_one, Units.val_one, coeff_one]
      split_ifs with hw1
      · subst hw1; exact coeff_one_coe_magnusUnitSubgroup u
      · exact by_contra fun hne0 ↦ by
          have hwS : w ∈ S := ⟨hw1, hne0⟩; rw [hS] at hwS; exact hwS
    have hwf : WellFounded (wordShortlex (X := X)) :=
      InvImage.wf FreeMonoid.toList (List.Shortlex.wf WellOrderingRel.isWellOrder.wf)
    let u₀ : FreeMonoid X := hwf.min S hSne
    have hu₀_mem : u₀ ∈ S := hwf.min_mem S hSne
    have hu₀_min : ∀ w, wordShortlex w u₀ → w ≠ 1 → coeff w (unitSeries u) = 0 :=
      fun w hw hw1 ↦ by_contra fun hne0 ↦ hwf.not_lt_min S ⟨hw1, hne0⟩ hw
    have hinv_min := coeff_inv_eq_zero_of_wordShortlex hu₀_min
    obtain ⟨_, hval_inv⟩ := coeff_mul_le_wordShortlex (coeff_one_coe_magnusUnitSubgroup u)
      (coeff_one_coe_magnusUnitSubgroup u⁻¹) hu₀_mem.1 hu₀_min hinv_min
    have hprod_u₀ : coeff u₀ (unitSeries u * unitSeries u⁻¹) = 0 := by
      classical change coeff u₀ (unitSeries (u * u⁻¹)) = 0; rw [mul_inv_cancel]
      change coeff u₀ (1 : WordSeries X R) = 0; simp [hu₀_mem.1]
    have hsum_zero := hval_inv.symm.trans hprod_u₀
    rcases lt_trichotomy 0 (coeff u₀ (unitSeries u)) with hpos | heq0 | hneg
    · exact Or.inl ⟨u₀, hu₀_mem.1, hu₀_min, hpos⟩
    · exact (hu₀_mem.2 heq0.symm).elim
    · exact Or.inr ⟨u₀, hu₀_mem.1, hinv_min,
        (eq_neg_of_add_eq_zero_right hsum_zero).symm ▸ neg_pos.mpr hneg⟩
  conj_mem' h {u} := by
    rintro ⟨u₀, hu₀, hmin, hpos⟩
    classical
    let f_plus : WordSeries X R := unitSeries u - 1
    have hf_min : ∀ w, wordShortlex w u₀ → coeff w f_plus = 0 := fun w hw ↦ by
      by_cases hw1 : w = 1
      · subst hw1; simp [f_plus, sub_eq_add_neg, coeff_one_coe_magnusUnitSubgroup u]
      · simp [f_plus, sub_eq_add_neg, hmin w hw hw1, hw1]
    have hHHinv : unitSeries h * unitSeries h⁻¹ = 1 := by
      change unitSeries (h * h⁻¹) = 1; rw [mul_inv_cancel]; rfl
    have hconj_eq :
        unitSeries (h * u * h⁻¹) = 1 + unitSeries h * f_plus * unitSeries h⁻¹ := by
      change unitSeries h * unitSeries u * unitSeries h⁻¹ = _
      rw [show unitSeries u = 1 + f_plus by simp [f_plus], mul_add, mul_one, add_mul, hHHinv]
    refine ⟨u₀, hu₀, fun w hw hw1 ↦ ?_, ?_⟩
    · rw [hconj_eq, coeff_add, coeff_one, ite_eq_right hw1, zero_add,
        coeff_conj_aux (coeff_one_coe_magnusUnitSubgroup h)
          (coeff_one_coe_magnusUnitSubgroup h⁻¹) hf_min (fun hc ↦ _root_.asymm hw hc),
        ite_eq_right fun heq : w = u₀ ↦ irrefl_of wordShortlex u₀ (heq ▸ hw)]
    · rw [hconj_eq, coeff_add, coeff_one, ite_eq_right hu₀, zero_add,
        coeff_conj_aux (coeff_one_coe_magnusUnitSubgroup h)
          (coeff_one_coe_magnusUnitSubgroup h⁻¹) hf_min (irrefl_of wordShortlex u₀),
        ite_eq_left rfl]
      simpa [f_plus, sub_eq_add_neg, hu₀] using hpos

/-- Every Magnus unit group `magnusUnitSubgroup X R` over a strictly ordered ring $R$ is
bi-orderable. -/
theorem isBiOrderable_magnusUnitSubgroup (X R : Type*) [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] : Group.IsBiOrderable (magnusUnitSubgroup X R) :=
  Group.isBiOrderable_iff_nonempty_biPositiveCone.mpr ⟨magnusBiPositiveCone X R⟩

/-- Every integral Magnus unit group `MagnusUnitGroup X` is bi-orderable. -/
theorem isBiOrderable_magnusUnitGroup (X : Type*) :
    Group.IsBiOrderable (MagnusUnitGroup X) :=
  isBiOrderable_magnusUnitSubgroup X ℤ
end ShortlexBiOrder

end TauCeti.WordSeries

namespace FreeGroup

/-- Every free group `FreeGroup X` over an arbitrary alphabet $X$ is bi-orderable. -/
theorem isBiOrderable (X : Type*) : Group.IsBiOrderable (FreeGroup X) :=
  (TauCeti.WordSeries.isBiOrderable_magnusUnitGroup X).of_injective (magnusHom ℤ)
    (magnusHom_int_injective X)

end FreeGroup

namespace IsFreeGroup

/-- Every group admitting a free basis (`IsFreeGroup F`) is bi-orderable. -/
theorem isBiOrderable {F : Type*} [Group F] [IsFreeGroup F] : Group.IsBiOrderable F :=
  (FreeGroup.isBiOrderable (Generators F)).of_injective (toFreeGroup F).toMonoidHom
    (toFreeGroup F).injective

end IsFreeGroup

/-! ### 3. Non-Vacuity Witnesses on `FreeGroup (Fin 2)` and `MagnusUnitGroup (Fin 2)` -/

section Witnesses

/-- The integral Magnus homomorphism sends generator `0` of `FreeGroup (Fin 2)` to a nonidentity
element of `MagnusUnitGroup (Fin 2)`. -/
theorem FreeGroup.magnusHom_int_of_zero_ne_one :
    FreeGroup.magnusHom ℤ (FreeGroup.of (0 : Fin 2)) ≠ 1 := fun h ↦
  (by decide : FreeGroup.of (0 : Fin 2) ≠ 1)
    (FreeGroup.magnusHom_int_injective (Fin 2)
      (h.trans (_root_.map_one (FreeGroup.magnusHom ℤ)).symm))

/-- The integral Magnus homomorphism separates the two distinct generators `0` and `1` of
`FreeGroup (Fin 2)` inside `MagnusUnitGroup (Fin 2)`. -/
theorem FreeGroup.magnusHom_int_of_zero_ne_of_one :
    FreeGroup.magnusHom ℤ (FreeGroup.of (0 : Fin 2)) ≠
      FreeGroup.magnusHom ℤ (FreeGroup.of (1 : Fin 2)) := fun h ↦
  (by decide : FreeGroup.of (0 : Fin 2) ≠ FreeGroup.of (1 : Fin 2))
    (FreeGroup.magnusHom_int_injective (Fin 2) h)

/-- The integral Magnus unit group `MagnusUnitGroup (Fin 2)` is nontrivial. -/
instance TauCeti.WordSeries.instNontrivialMagnusUnitGroupFinTwo :
    Nontrivial (TauCeti.WordSeries.MagnusUnitGroup (Fin 2)) :=
  ⟨⟨FreeGroup.magnusHom ℤ (FreeGroup.of (0 : Fin 2)), 1,
    FreeGroup.magnusHom_int_of_zero_ne_one⟩⟩

/-- Domain-authentic `[Nontrivial]` non-vacuity witness on `FreeGroup (Fin 2)`: the rank-two free
group is nontrivial, nonabelian, and bi-orderable via the Magnus embedding. -/
theorem FreeGroup.isBiOrderable_fin_two_witness :
    Nontrivial (FreeGroup (Fin 2)) ∧
      ¬ IsMulCommutative (FreeGroup (Fin 2)) ∧
      Group.IsBiOrderable (FreeGroup (Fin 2)) :=
  ⟨⟨⟨FreeGroup.of 0, 1, by decide⟩⟩,
    fun h ↦ (by decide : FreeGroup.of (0 : Fin 2) * FreeGroup.of 1 ≠
        FreeGroup.of 1 * FreeGroup.of 0) (h.is_comm.comm _ _),
    FreeGroup.isBiOrderable (Fin 2)⟩

end Witnesses
