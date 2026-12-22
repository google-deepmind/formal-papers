module

public import PaperLib.NumberTheory.Kloosterman.HyperKloosterman
public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.BorelDwork
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Trace.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Canonical Finite-Field Model, Character Reduction, and Cyclotomic Trace Bridge

Provides the canonical finite-field infrastructure and algebraic trace bridge for Deligne's
hyper-Kloosterman bound:

1. **Trivial `n = 1` bound** (`Dwork.deligne_hyperKloosterman_bound_one`).
2. **Canonical finite subfields** `Dwork.FqSubfield p d m ⊆ AlgebraicClosure (ZMod p)` of
   cardinality `p ^ (d * m)` (for `1 ≤ d`, `1 ≤ m`), inclusions `Dwork.fqSubfieldIncl`,
   absolute trace `Dwork.fqTrace`, canonical additive characters `Dwork.canonicalAddChar`,
   primitive `p`-th root `Dwork.expTwoPiI`, and full character reduction
   `Dwork.exists_canonical_hyperKloostermanSum`.
3. **Cyclotomic trace bridge** (`Dwork.exists_complex_roots_of_padic_matrix_trace`):
   transfers `Matrix.trace (M₀ ^ m) = (-1)^{n-1} Kl_n^{(ω_p)}(m; a₀)` in `ℂ_[p]` across
   `ℚ(ζ_p)` to complex roots `α : Fin n → ℂ` satisfying
   `∑ r, (α r) ^ m = (-1)^{n-1} Kl_n^{(ω_c)}(m; a₀)`.
-/

@[expose] public section

noncomputable section

namespace Dwork

open scoped BigOperators

/-! ### Part 1: Trivial `n = 1` Bound and Canonical Finite-Field Model -/

section CanonicalFiniteField

/-- Trivial Deligne bound for `n = 1`: `‖Kl_1(ψ; a)‖ = ‖ψ(a)‖ = 1 = 1 * |E|^{(1 - 1)/2}`. -/
theorem deligne_hyperKloosterman_bound_one {E : Type*} [Field E] [Fintype E] [Fintype Eˣ]
    {ψ : AddChar E ℂ} (a : Eˣ) :
    ‖AddChar.hyperKloostermanSum ψ 1 a‖ ≤
      (1 : ℝ) * (Fintype.card E : ℝ) ^ (((1 : ℝ) - 1) / 2) := by
  rw [AddChar.hyperKloostermanSum_one, ψ.norm_apply]
  norm_num

/-- Canonical finite subfield `𝔽_{p^{d m}} ⊆ AlgebraicClosure (ZMod p)` cut out by
`x ^ (p ^ (max 1 d * max 1 m)) = x`. For `1 ≤ d` and `1 ≤ m`, this is the unique subfield of
cardinality `p ^ (d * m)`. -/
abbrev FqSubfield (p d : ℕ) [Fact p.Prime] (m : ℕ) :
    Subfield (AlgebraicClosure (ZMod p)) where
  carrier := {x | x ^ (p ^ (max 1 d * max 1 m)) = x}
  mul_mem' {x y} hx hy := by
    change (x * y) ^ (p ^ (max 1 d * max 1 m)) = x * y
    rw [mul_pow, hx, hy]
  one_mem' := one_pow _
  add_mem' {x y} hx hy := by
    change (x + y) ^ (p ^ (max 1 d * max 1 m)) = x + y
    rw [add_pow_char_pow, hx, hy]
  zero_mem' := zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  neg_mem' {x} hx := by
    change (-x) ^ (p ^ (max 1 d * max 1 m)) = -x
    have h := add_pow_char_pow (-x) x p (max 1 d * max 1 m)
    rw [neg_add_cancel, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), hx] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  inv_mem' {x} hx := by
    change x⁻¹ ^ (p ^ (max 1 d * max 1 m)) = x⁻¹
    rw [inv_pow, hx]

lemma mem_fqSubfield {p d m : ℕ} [Fact p.Prime] {x : AlgebraicClosure (ZMod p)} :
    x ∈ FqSubfield p d m ↔ x ^ (p ^ (max 1 d * max 1 m)) = x :=
  Iff.rfl

lemma mem_fqSubfield_of_pos {p d m : ℕ} [Fact p.Prime] (hd : 1 ≤ d) (hm : 1 ≤ m)
    {x : AlgebraicClosure (ZMod p)} :
    x ∈ FqSubfield p d m ↔ x ^ (p ^ (d * m)) = x := by
  rw [mem_fqSubfield, max_eq_right hd, max_eq_right hm]

/-- `FqSubfield p d m` has characteristic `p`. -/
instance instCharPFqSubfield (p d m : ℕ) [Fact p.Prime] : CharP (FqSubfield p d m) p :=
  (RingHom.charP_iff_charP (FqSubfield p d m).subtype p).mpr inferInstance

/-- Canonical `ZMod p`-algebra structure on `FqSubfield p d m`. -/
instance instAlgebraZModFqSubfield (p d m : ℕ) [Fact p.Prime] :
    Algebra (ZMod p) (FqSubfield p d m) :=
  ZMod.algebra (FqSubfield p d m) p

private lemma pow_char_pow_mul_eq {K : Type*} [CommMonoid K] {x : K} {q : ℕ}
    (hx : x ^ q = x) : ∀ t : ℕ, 1 ≤ t → x ^ (q ^ t) = x := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => simpa using hx
  | succ k hk ih => rw [pow_succ, pow_mul, ih, hx]

private lemma card_roots_X_pow_sub_X (p k : ℕ) [Fact p.Prime]
    [DecidableEq (AlgebraicClosure (ZMod p))] (hk : 1 ≤ k) :
    ((Polynomial.X ^ (p ^ k) - Polynomial.X :
      Polynomial (AlgebraicClosure (ZMod p))).roots.toFinset).card = p ^ k := by
  let P : Polynomial (AlgebraicClosure (ZMod p)) := Polynomial.X ^ (p ^ k) - Polynomial.X
  have h1 : 1 < p ^ k := one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega)
  have hderiv : Polynomial.derivative P = -1 := by
    rw [map_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X]
    have hpk : ((p ^ k : ℕ) : AlgebraicClosure (ZMod p)) = 0 :=
      (CharP.cast_eq_zero_iff (AlgebraicClosure (ZMod p)) p (p ^ k)).mpr
        (dvd_pow_self p (by omega))
    rw [hpk, map_zero, zero_mul, zero_sub]
  have hsep : P.Separable := by
    rw [Polynomial.Separable, hderiv]
    exact ⟨0, -1, by ring⟩
  rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
    ← (IsAlgClosed.splits P).natDegree_eq_card_roots, Polynomial.natDegree_X_pow_sub_X h1]

instance instFiniteFqSubfield (p d m : ℕ) [Fact p.Prime] : Finite (FqSubfield p d m) := by
  classical
  let N := max 1 d * max 1 m
  have hN : 1 ≤ N := Nat.mul_pos (le_max_left 1 d) (le_max_left 1 m)
  let P : Polynomial (AlgebraicClosure (ZMod p)) := Polynomial.X ^ (p ^ N) - Polynomial.X
  have hP0 : P ≠ 0 :=
    Polynomial.X_pow_sub_X_ne_zero (one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega))
  refine Finite.of_injective
    (fun x : FqSubfield p d m => (⟨x.val, by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
      exact x.property⟩ : P.roots.toFinset)) ?_
  intro x y h
  exact Subtype.ext (congr_arg (fun z : P.roots.toFinset => z.val) h)

noncomputable instance instFintypeFqSubfield (p d m : ℕ) [Fact p.Prime] :
    Fintype (FqSubfield p d m) :=
  Fintype.ofFinite _

noncomputable instance instFintypeFqSubfieldUnits (p d m : ℕ) [Fact p.Prime] :
    Fintype (FqSubfield p d m)ˣ :=
  Fintype.ofFinite _

/-- Exact cardinality of `FqSubfield p d m` for all `d, m : ℕ`. -/
theorem card_fqSubfield_eq (p d m : ℕ) [Fact p.Prime] :
    Fintype.card (FqSubfield p d m) = p ^ (max 1 d * max 1 m) := by
  classical
  let N := max 1 d * max 1 m
  have hN : 1 ≤ N := Nat.mul_pos (le_max_left 1 d) (le_max_left 1 m)
  let P : Polynomial (AlgebraicClosure (ZMod p)) := Polynomial.X ^ (p ^ N) - Polynomial.X
  have hP0 : P ≠ 0 :=
    Polynomial.X_pow_sub_X_ne_zero (one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega))
  let e : FqSubfield p d m ≃ P.roots.toFinset :=
    { toFun := fun x => ⟨x.val, by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
        simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
        exact x.property⟩
      invFun := fun y => ⟨y.val, by
        have hy := y.property
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def] at hy
        simpa [P, sub_eq_zero] using hy⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  rw [Fintype.card_congr e, Fintype.card_coe]
  exact card_roots_X_pow_sub_X p N hN

/-- Cardinality of `FqSubfield p d m` is `p ^ (d * m)` whenever `1 ≤ d` and `1 ≤ m`. -/
theorem card_fqSubfield (p d m : ℕ) [Fact p.Prime] (hd : 1 ≤ d) (hm : 1 ≤ m) :
    Fintype.card (FqSubfield p d m) = p ^ (d * m) := by
  rw [card_fqSubfield_eq, max_eq_right hd, max_eq_right hm]

/-- Canonical field inclusion `FqSubfield p d 1 →+* FqSubfield p d m`. -/
def fqSubfieldIncl (p d m : ℕ) [Fact p.Prime] :
    FqSubfield p d 1 →+* FqSubfield p d m where
  toFun x := ⟨x.val, by
    change x.val ^ (p ^ (max 1 d * max 1 m)) = x.val
    rw [pow_mul]
    have hx : x.val ^ (p ^ max 1 d) = x.val := by
      have h := x.property
      simp only [mem_fqSubfield, max_self, mul_one] at h
      exact h
    induction (max 1 m), (le_max_left 1 m) using Nat.le_induction with
    | base => simpa using hx
    | succ t _ ih => rw [pow_succ, pow_mul, ih, hx]⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp]
lemma fqSubfieldIncl_coe (p d m : ℕ) [Fact p.Prime] (x : FqSubfield p d 1) :
    ((fqSubfieldIncl p d m x : FqSubfield p d m) : AlgebraicClosure (ZMod p)) =
      (x : AlgebraicClosure (ZMod p)) :=
  rfl

/-- Canonical embedding of `ZMod p` into `FqSubfield p d m`. -/
def zmodInFq (p d m : ℕ) [Fact p.Prime] (c : ZMod p) : FqSubfield p d m :=
  ⟨algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) c, by
    change (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) c) ^ (p ^ (max 1 d * max 1 m)) = _
    rw [← map_pow]
    have hc : c ^ (p ^ (max 1 d * max 1 m)) = c := by
      induction (max 1 d * max 1 m),
          (Nat.mul_pos (le_max_left 1 d) (le_max_left 1 m)) using Nat.le_induction with
      | base => simp
      | succ t _ ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card c]
    rw [hc]⟩

@[simp]
lemma zmodInFq_coe (p d m : ℕ) [Fact p.Prime] (c : ZMod p) :
    ((zmodInFq p d m c : FqSubfield p d m) : AlgebraicClosure (ZMod p)) =
      algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) c :=
  rfl

/-- Canonical embedding of `(ZMod p)ˣ` into `(FqSubfield p d m)ˣ`. -/
def zmodUnitInFq (p d m : ℕ) [Fact p.Prime] (c : (ZMod p)ˣ) : (FqSubfield p d m)ˣ :=
  Units.mk0 (zmodInFq p d m (c : ZMod p)) fun h0 =>
    c.ne_zero ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
      ((congr_arg Subtype.val h0).trans (map_zero _).symm))

@[simp]
lemma zmodUnitInFq_coe (p d m : ℕ) [Fact p.Prime] (c : (ZMod p)ˣ) :
    (((zmodUnitInFq p d m c : (FqSubfield p d m)ˣ) : FqSubfield p d m) :
      AlgebraicClosure (ZMod p)) =
      algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (c : ZMod p) :=
  rfl

/-- Absolute trace `FqSubfield p d m →+ ZMod p`, defined as
`Algebra.trace (ZMod p) (FqSubfield p d m)`. -/
def fqTrace (p d m : ℕ) [Fact p.Prime] : FqSubfield p d m →+ ZMod p :=
  (Algebra.trace (ZMod p) (FqSubfield p d m)).toAddMonoidHom

@[simp]
theorem fqTrace_eq_algebra_trace (p d m : ℕ) [Fact p.Prime] (x : FqSubfield p d m) :
    fqTrace p d m x = Algebra.trace (ZMod p) (FqSubfield p d m) x :=
  rfl

/-- Explicit Frobenius-sum formula for `fqTrace p d m` inside `AlgebraicClosure (ZMod p)`. -/
theorem algebraMap_fqTrace (p d m : ℕ) [Fact p.Prime] (x : FqSubfield p d m) :
    algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (fqTrace p d m x) =
      ∑ j ∈ Finset.range (max 1 d * max 1 m), x.val ^ (p ^ j) := by
  have hfin : ∀ (inst : Module (ZMod p) (FqSubfield p d m)),
      @Module.finrank (ZMod p) (FqSubfield p d m) _ _ inst = max 1 d * max 1 m := fun inst => by
    have hcard := @Module.card_eq_pow_finrank (ZMod p) (FqSubfield p d m) _ _ inst _ _
    rw [ZMod.card, card_fqSubfield_eq] at hcard
    exact (Nat.pow_right_injective (Fact.out : p.Prime).two_le hcard).symm
  have htr := FiniteField.algebraMap_trace_eq_sum_pow (ZMod p) (FqSubfield p d m) x
  rw [hfin _, Nat.card_eq_fintype_card, ZMod.card] at htr
  have hsub := congr_arg (FqSubfield p d m).subtype htr
  have hcomp : (FqSubfield p d m).subtype.comp (algebraMap (ZMod p) (FqSubfield p d m)) =
      algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) := Subsingleton.elim _ _
  have hmap : ((algebraMap (ZMod p) (FqSubfield p d m) (fqTrace p d m x) : FqSubfield p d m) :
      AlgebraicClosure (ZMod p)) =
      algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (fqTrace p d m x) :=
    RingHom.congr_fun hcomp (fqTrace p d m x)
  rw [← hmap]
  simpa [fqTrace, map_sum, map_pow] using hsub

lemma fqTrace_mul_zmod (p d m : ℕ) [Fact p.Prime] (c : ZMod p) (x : FqSubfield p d m) :
    fqTrace p d m (zmodInFq p d m c * x) = c * fqTrace p d m x := by
  apply (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
  rw [RingHom.map_mul, algebraMap_fqTrace, algebraMap_fqTrace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) c * x.val) ^ (p ^ j) = _
  rw [mul_pow, ← map_pow]
  have hc : c ^ (p ^ j) = c := by
    cases j with
    | zero => simp
    | succ k => exact pow_char_pow_mul_eq (ZMod.pow_card c) (k + 1) (Nat.succ_pos k)
  rw [hc]

/-- Tower scaling of `fqTrace`: for `r ∣ m` (`1 ≤ r`, `1 ≤ m`), the `m`-trace of an element in
`FqSubfield p d r` equals `(m / r : ZMod p)` times its `r`-trace. -/
theorem fqTrace_tower {p d r m : ℕ} [Fact p.Prime] (hr : 1 ≤ r) (hm : 1 ≤ m)
    (hdvd : r ∣ m) (x : FqSubfield p d r) (y : FqSubfield p d m) (hxy : x.val = y.val) :
    fqTrace p d m y = ((m / r : ℕ) : ZMod p) * fqTrace p d r x := by
  apply (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
  rw [map_mul, map_natCast, algebraMap_fqTrace, algebraMap_fqTrace, ← hxy]
  let d' := max 1 d
  have h1 : max 1 d * max 1 r = d' * r := by simp [d', max_eq_right hr]
  have h2 : max 1 d * max 1 m = (m / r) * (d' * r) := by
    rw [max_eq_right hm]
    calc
      d' * m = d' * (r * (m / r)) := by rw [Nat.mul_div_cancel' hdvd]
      _ = (m / r) * (d' * r) := by ring
  rw [h1, h2]
  have hperiod : ∀ t j : ℕ, x.val ^ (p ^ (t * (d' * r) + j)) = x.val ^ (p ^ j) := by
    intro t j
    induction t with
    | zero => simp
    | succ s ih =>
      have hexp : (s + 1) * (d' * r) + j = (s * (d' * r) + j) + d' * r := by ring
      rw [hexp, pow_add, pow_mul, ih, ← pow_mul, mul_comm (p ^ j), pow_mul]
      have hx : x.val ^ (p ^ (d' * r)) = x.val := by
        have h := x.property
        rw [mem_fqSubfield, h1] at h
        exact h
      rw [hx]
  have hsplit : ∀ q : ℕ,
      (∑ i ∈ Finset.range (q * (d' * r)), x.val ^ (p ^ i)) =
        (q : AlgebraicClosure (ZMod p)) * ∑ j ∈ Finset.range (d' * r), x.val ^ (p ^ j) := by
    intro q
    induction q with
    | zero => simp
    | succ s ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
      congr 1
      exact Finset.sum_congr rfl fun j _ => hperiod s j
  exact hsplit (m / r)

/-- Frobenius invariance of `fqTrace`: raising to the `p ^ max 1 d`-th power preserves `fqTrace`. -/
theorem fqTrace_frob_eq {p d m : ℕ} [Fact p.Prime]
    (x y : FqSubfield p d m) (hxy : y.val = x.val ^ (p ^ max 1 d)) :
    fqTrace p d m y = fqTrace p d m x := by
  apply (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
  have hpow : (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (fqTrace p d m x)) ^
      (p ^ max 1 d) = algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (fqTrace p d m x) := by
    rw [← map_pow, pow_char_pow_mul_eq (ZMod.pow_card _) _ (le_max_left 1 d)]
  rw [← hpow, algebraMap_fqTrace, algebraMap_fqTrace, sum_pow_char_pow]
  refine Finset.sum_congr rfl fun j _ => by rw [hxy, ← pow_mul, ← pow_mul, mul_comm (p ^ max 1 d)]

lemma exists_fqTrace_ne_zero (p d m : ℕ) [Fact p.Prime] :
    ∃ x : FqSubfield p d m, fqTrace p d m x ≠ 0 := by
  have htr := (traceForm_nondegenerate (ZMod p) (FqSubfield p d m)).1 1
  simp_rw [Algebra.traceForm_apply, one_mul, ← fqTrace_eq_algebra_trace] at htr
  by_contra hall
  push Not at hall
  exact one_ne_zero (htr hall)

/-- Canonical additive character `x ↦ ω ^ (fqTrace p d m x).val` on `FqSubfield p d m` for any
field `F` and `p`-th root of unity `ω : F`. -/
def canonicalAddChar (p d m : ℕ) [Fact p.Prime] {F : Type*} [Field F]
    (ω : F) (hω : ω ^ p = 1) : AddChar (FqSubfield p d m) F where
  toFun x := ω ^ (fqTrace p d m x).val
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    rw [map_add, ZMod.val_add]
    have hmod : ∀ n : ℕ, ω ^ (n % p) = ω ^ n := fun n => by
      conv_rhs => rw [(Nat.div_add_mod n p).symm, pow_add, pow_mul, hω, one_pow, one_mul]
    rw [hmod, pow_add]

@[simp]
lemma canonicalAddChar_apply (p d m : ℕ) [Fact p.Prime] {F : Type*} [Field F]
    (ω : F) (hω : ω ^ p = 1) (x : FqSubfield p d m) :
    canonicalAddChar p d m ω hω x = ω ^ (fqTrace p d m x).val :=
  rfl

lemma canonicalAddChar_inv (p d m : ℕ) [Fact p.Prime] {F : Type*} [Field F]
    (ω : F) (hω : ω ^ p = 1) :
    canonicalAddChar p d m ω⁻¹ (by rw [inv_pow, hω, inv_one]) =
      (canonicalAddChar p d m ω hω)⁻¹ := by
  ext x
  rw [AddChar.inv_apply, AddChar.map_neg_eq_inv, canonicalAddChar_apply, canonicalAddChar_apply,
    inv_pow]

lemma canonicalAddChar_ne_one (p d m : ℕ) [Fact p.Prime] {F : Type*} [Field F]
    {ω : F} (hω : ω ^ p = 1) (hω1 : ω ≠ 1) :
    canonicalAddChar p d m ω hω ≠ 1 := by
  obtain ⟨x, hx⟩ := exists_fqTrace_ne_zero p d m
  let y : FqSubfield p d m := zmodInFq p d m (fqTrace p d m x)⁻¹ * x
  intro heq
  have hy := congr_arg (fun ψ : AddChar (FqSubfield p d m) F => ψ y) heq
  simp only [canonicalAddChar_apply, one_apply, y, fqTrace_mul_zmod,
    inv_mul_cancel₀ hx, ZMod.val_one, pow_one] at hy
  exact hω1 hy

/-- Standard complex primitive `p`-th root of unity `exp(2πi / p)`. -/
def expTwoPiI (p : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / p)

@[simp]
lemma expTwoPiI_pow {p : ℕ} (hp : p ≠ 0) : (expTwoPiI p) ^ p = 1 := by
  rw [expTwoPiI, ← Complex.exp_natCast_mul]
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have hmul : (p : ℂ) * (2 * Real.pi * Complex.I / p) = 2 * Real.pi * Complex.I := by
    field_simp [hpC]
  rw [hmul, Complex.exp_two_pi_mul_I]

lemma expTwoPiI_ne_one {p : ℕ} (hp : 1 < p) : expTwoPiI p ≠ 1 := by
  rw [expTwoPiI, ne_eq, Complex.exp_eq_one_iff]
  rintro ⟨k, hk⟩
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : (p : ℂ)⁻¹ = (k : ℂ) :=
    mul_right_cancel₀ hpi (by simpa [div_eq_inv_mul] using hk)
  have h2 : (1 : ℂ) = (k : ℂ) * (p : ℂ) := by rw [← h1, inv_mul_cancel₀ hpC]
  have h3 : (1 : ℤ) = k * (p : ℤ) := by exact_mod_cast h2
  have hdvd : (p : ℤ) ∣ 1 := ⟨k, by linarith⟩
  have hp_le : p ≤ 1 := by
    have := Int.le_of_dvd zero_lt_one hdvd
    omega
  omega

@[simp]
lemma star_expTwoPiI (p : ℕ) : star (expTwoPiI p) = (expTwoPiI p)⁻¹ := by
  rw [expTwoPiI, RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

private lemma hyperKloostermanSum_mulShift {R S : Type*} [CommRing R] [Fintype Rˣ]
    [CommSemiring S] (ψ : AddChar R S) (c : Rˣ) (n : ℕ) (b : Rˣ) :
    AddChar.hyperKloostermanSum (ψ.mulShift (c : R)) n b =
      AddChar.hyperKloostermanSum ψ n (c ^ n * b) := by
  classical
  rw [AddChar.hyperKloostermanSum_def, AddChar.hyperKloostermanSum_def]
  refine Finset.sum_bij (fun u _ i => c * u i) (fun u hu => ?_)
    (fun _ _ _ _ h => funext fun i => mul_left_cancel (congr_fun h i))
    (fun v hv => ?_) (fun u _ => by simp only [AddChar.mulShift_apply, Finset.mul_sum,
      Units.val_mul])
  · rw [Units.mem_hyperbolaFinset] at hu ⊢
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hu]
  · rw [Units.mem_hyperbolaFinset] at hv
    refine ⟨fun i => c⁻¹ * v i, ?_, funext fun i => mul_inv_cancel_left c (v i)⟩
    rw [Units.mem_hyperbolaFinset, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, hv, ← mul_assoc, ← mul_pow, inv_mul_cancel, one_pow, one_mul]

/-- **Character reduction on finite fields**: every nontrivial finite-field hyper-Kloosterman sum
equals a canonical hyper-Kloosterman sum over `FqSubfield p d 1` with `ω_ℂ = exp(2πi / p)`. -/
theorem exists_canonical_hyperKloostermanSum {E : Type*} [Field E] [Fintype E] [Fintype Eˣ]
    {ψ : AddChar E ℂ} (hψ : ψ ≠ 1) (n : ℕ) (a : Eˣ) :
    ∃ (p d : ℕ) (hp : Fact p.Prime), 1 ≤ d ∧ Fintype.card E = p ^ d ∧
      ∃ a₀ : (FqSubfield p d 1)ˣ,
        AddChar.hyperKloostermanSum ψ n a =
          AddChar.hyperKloostermanSum
            (canonicalAddChar p d 1 (expTwoPiI p) (expTwoPiI_pow hp.out.ne_zero)) n a₀ := by
  classical
  obtain ⟨p, _, d, hp_prime, hcard⟩ := FiniteField.card' E
  have hp : Fact p.Prime := ⟨hp_prime⟩
  have hd : 1 ≤ (d : ℕ) := d.pos
  let e : E ≃+* FqSubfield p (d : ℕ) 1 :=
    FiniteField.ringEquivOfCardEq (by rw [hcard, card_fqSubfield p d 1 hd le_rfl, mul_one])
  let ψ' : AddChar (FqSubfield p (d : ℕ) 1) ℂ := ψ.compAddMonoidHom e.symm.toAddMonoidHom
  have hψ_eq : ψ = ψ'.compAddMonoidHom e.toAddMonoidHom := by ext x; simp [ψ']
  have hψ'_ne : ψ' ≠ 1 := fun h1 => hψ (by rw [hψ_eq, h1]; ext x; simp)
  let ψ₀ := canonicalAddChar p (d : ℕ) 1 (expTwoPiI p) (expTwoPiI_pow hp_prime.ne_zero)
  have hψ₀_ne : ψ₀ ≠ 1 := canonicalAddChar_ne_one p (d : ℕ) 1
    (expTwoPiI_pow hp_prime.ne_zero) (expTwoPiI_ne_one hp_prime.one_lt)
  have hshift_bij : Function.Bijective (fun c : FqSubfield p (d : ℕ) 1 => ψ₀.mulShift c) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨AddChar.to_mulShift_inj_of_isPrimitive (AddChar.IsPrimitive.of_ne_one hψ₀_ne),
       AddChar.card_eq.symm⟩
  obtain ⟨c, hc⟩ := hshift_bij.2 ψ'
  have hc0 : c ≠ 0 := fun h0 => by
    subst h0; dsimp only at hc; rw [AddChar.mulShift_zero] at hc; exact hψ'_ne hc.symm
  let cu : (FqSubfield p (d : ℕ) 1)ˣ := Units.mk0 c hc0
  refine ⟨p, (d : ℕ), hp, hd, hcard, cu ^ n * Units.mapEquiv e.toMulEquiv a, ?_⟩
  rw [hψ_eq, AddChar.hyperKloostermanSum_ringEquiv e ψ' n a, ← hc]
  exact hyperKloostermanSum_mulShift ψ₀ cu n (Units.mapEquiv e.toMulEquiv a)

end CanonicalFiniteField

/-! ### Part 2: Cyclotomic Trace Bridge -/

section CyclotomicTraceBridge

private lemma exists_end_eigenvalues_trace_pow {K : Type*} [Field K] [IsAlgClosed K] :
    ∀ (n : ℕ) (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (_hdim : Module.finrank K V = n) (f : Module.End K V),
      ∃ β : Fin n → K, ∀ m : ℕ, 1 ≤ m →
        LinearMap.trace K V (f ^ m) = ∑ r : Fin n, (β r) ^ m := by
  intro n
  induction n with
  | zero =>
    intro V _ _ _ hdim f
    refine ⟨Fin.elim0, fun m _ => ?_⟩
    have hsub : Subsingleton V := Module.finrank_zero_iff.mp hdim
    have h0 : f ^ m = 0 := LinearMap.ext fun v => Subsingleton.elim _ _
    simp [h0]
  | succ k ih =>
    intro V _ _ _ hdim f
    have : Nontrivial V := Module.finrank_pos_iff.mp (by rw [hdim]; exact Nat.succ_pos k)
    obtain ⟨μ₀, hμ₀⟩ := Module.End.exists_eigenvalue f
    obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ₀
    have hfv : f v = μ₀ • v := Module.End.mem_eigenspace_iff.mp hv_mem
    let L : Submodule K V := K ∙ v
    obtain ⟨W, hLW⟩ := Submodule.exists_isCompl L
    let e : (L × W) ≃ₗ[K] V := Submodule.prodEquivOfIsCompl L W hLW
    let T : Module.End K (L × W) := e.symm.conj f
    let inl : L →ₗ[K] L × W := LinearMap.inl K L W
    let inr : W →ₗ[K] L × W := LinearMap.inr K L W
    let fst : L × W →ₗ[K] L := LinearMap.fst K L W
    let snd : L × W →ₗ[K] W := LinearMap.snd K L W
    have hT_inl : ∀ x : L, T (inl x) = inl (μ₀ • x) := by
      intro x
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp x.property
      have hfx : f x.val = μ₀ • x.val := by rw [← ha, map_smul, hfv, smul_comm]
      have h1 : f (e (inl x)) = e (inl (μ₀ • x)) := by
        have he_inl : ∀ y : L, e (inl y) = y.val := fun y => by
          change (L.subtype.coprod W.subtype) (y, 0) = y.val
          simp
        rw [he_inl, he_inl, hfx, SetLike.val_smul]
      simpa [T, LinearEquiv.conj_apply] using congr_arg e.symm h1
    have hbot : ∀ x : L, snd (T (inl x)) = 0 := fun x => by
      rw [hT_inl]; simp [snd, inl]
    let T₁ : Module.End K L := fst.comp (T.comp inl)
    let T₂ : Module.End K W := snd.comp (T.comp inr)
    have hT₁_eq : T₁ = μ₀ • (1 : Module.End K L) := by
      ext x
      change (fst (T (inl x)) : V) = (μ₀ • x : L).val
      rw [hT_inl]; simp [fst, inl]
    have hdecomp : ∀ g : Module.End K (L × W),
        g = inl.comp (fst.comp g) + inr.comp (snd.comp g) := fun g => by
      ext ⟨x, y⟩ <;> simp [inl, inr, fst, snd]
    have hxy_decomp : ∀ z : L × W, z = inl (fst z) + inr (snd z) := fun ⟨x, y⟩ => by
      simp [inl, inr, fst, snd]
    have hpow_blocks : ∀ m : ℕ,
        (∀ x : L, snd ((T ^ m) (inl x)) = 0) ∧
        fst.comp ((T ^ m).comp inl) = T₁ ^ m ∧
        snd.comp ((T ^ m).comp inr) = T₂ ^ m := by
      intro m
      induction m with
      | zero =>
        exact ⟨fun x => by simp [snd, inl],
          by ext x; simp [fst, inl], by ext y; simp [snd, inr]⟩
      | succ s ihs =>
        have hstep : ∀ z : L × W, (T ^ (s + 1)) z = T ((T ^ s) z) := fun z => by
          rw [pow_succ', mul_apply_eq_comp]
        have hT_z : ∀ z : L × W, T z = T (inl (fst z)) + T (inr (snd z)) := fun z => by
          conv_lhs => rw [hxy_decomp z, map_add]
        refine ⟨fun x => ?_, ?_, ?_⟩
        · rw [hstep, hT_z, map_add, ihs.1 x, map_zero, map_zero, map_zero, add_zero, hbot]
        · ext x
          change (fst ((T ^ (s + 1)) (inl x)) : V) = ((T₁ ^ (s + 1)) x : L).val
          rw [hstep, hT_z, map_add, ihs.1 x, map_zero, map_zero, map_zero, add_zero, pow_succ',
            mul_apply_eq_comp, ← ihs.2.1]
          rfl
        · ext y
          change (snd ((T ^ (s + 1)) (inr y)) : V) = ((T₂ ^ (s + 1)) y : W).val
          rw [hstep, hT_z, map_add, hbot, zero_add, pow_succ', mul_apply_eq_comp, ← ihs.2.2]
          rfl
    have hdimL : Module.finrank K L = 1 := finrank_span_singleton hv0
    have hdimW : Module.finrank K W = k := by
      have := Submodule.finrank_add_eq_of_isCompl hLW; omega
    obtain ⟨β', hβ'⟩ := ih W hdimW T₂
    refine ⟨Fin.cons μ₀ β', fun m hm => ?_⟩
    have hconj : ∀ m : ℕ, T ^ m = e.symm.conj (f ^ m) := by
      intro m
      induction m with
      | zero =>
        change (1 : Module.End K (L × W)) = e.symm.conj 1
        ext ⟨x, y⟩ <;> simp [LinearEquiv.conj_apply]
      | succ s ihs =>
        rw [pow_succ', pow_succ', ihs, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
        exact (LinearEquiv.conj_comp e.symm (f ^ s) f).symm
    have htr_conj : LinearMap.trace K V (f ^ m) = LinearMap.trace K (L × W) (T ^ m) := by
      rw [hconj m, LinearMap.trace_conj']
    have htr_split : LinearMap.trace K (L × W) (T ^ m) =
        LinearMap.trace K L (fst.comp ((T ^ m).comp inl)) +
        LinearMap.trace K W (snd.comp ((T ^ m).comp inr)) := by
      conv_lhs => rw [hdecomp (T ^ m)]
      rw [map_add, LinearMap.trace_comp_comm' (fst.comp (T ^ m)) inl,
        LinearMap.trace_comp_comm' (snd.comp (T ^ m)) inr, LinearMap.comp_assoc,
        LinearMap.comp_assoc]
    rw [htr_conj, htr_split, (hpow_blocks m).2.1, (hpow_blocks m).2.2, hβ' m hm, hT₁_eq,
      smul_pow, one_pow, map_smul, Module.End.one_eq_id, LinearMap.trace_id, hdimL, smul_eq_mul,
      Nat.cast_one, mul_one, Fin.sum_univ_succ]
    simp

private lemma exists_matrix_eigenvalues_trace_pow {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    (M₀ : Matrix (Fin n) (Fin n) K) :
    ∃ β : Fin n → K, ∀ m : ℕ, 1 ≤ m → Matrix.trace (M₀ ^ m) = ∑ r : Fin n, (β r) ^ m := by
  obtain ⟨β, hβ⟩ := exists_end_eigenvalues_trace_pow n (Fin n → K)
    (Module.finrank_fin_fun K) M₀.mulVecLin
  refine ⟨β, fun m hm => by rw [← Matrix.trace_mulVecLin_eq, Matrix.mulVecLin_pow]; exact hβ m hm⟩

private lemma coeff_X_mul_derivative_eq {R : Type*} [CommSemiring R] (F : PowerSeries R) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.X * PowerSeries.derivative F) =
      (k : R) * PowerSeries.coeff k F := by
  cases k with
  | zero =>
    rw [Nat.cast_zero, zero_mul, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      PowerSeries.constantCoeff_X, zero_mul]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, mul_comm, Nat.cast_succ]

private lemma X_mul_derivative_one_sub_C_mul_X {R : Type*} [CommRing R] (β : R) :
    PowerSeries.X * PowerSeries.derivative (1 - PowerSeries.C β * PowerSeries.X) =
      -(PowerSeries.mk fun m => if m = 0 then 0 else β ^ m) *
        (1 - PowerSeries.C β * PowerSeries.X) := by
  ext k
  cases k with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ m =>
    rw [coeff_X_mul_derivative_eq, map_sub, PowerSeries.coeff_one,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    conv_rhs =>
      rw [neg_mul, map_neg, mul_sub, mul_one, map_sub, PowerSeries.coeff_mk,
        mul_comm (PowerSeries.mk _) (PowerSeries.C β * PowerSeries.X), mul_assoc,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
    cases m with
    | zero => simp
    | succ r => simp only [Nat.succ_ne_zero, ↓reduceIte, pow_succ', sub_self, neg_zero, mul_zero,
        Nat.succ_inj]

private lemma powerSeries_eq_of_X_mul_derivative {K : Type*} [Field K] [CharZero K]
    (L F₁ F₂ : PowerSeries K) (h1 : PowerSeries.constantCoeff F₁ = 1)
    (h2 : PowerSeries.constantCoeff F₂ = 1) (hL0 : PowerSeries.constantCoeff L = 0)
    (hd1 : PowerSeries.X * PowerSeries.derivative F₁ = L * F₁)
    (hd2 : PowerSeries.X * PowerSeries.derivative F₂ = L * F₂) :
    F₁ = F₂ := by
  ext k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, h1, h2]
    | succ n =>
      apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n) : ((n + 1 : ℕ) : K) ≠ 0)
      rw [← coeff_X_mul_derivative_eq, ← coeff_X_mul_derivative_eq, hd1, hd2,
        PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      by_cases hp1 : p.1 = 0
      · rw [hp1, PowerSeries.coeff_zero_eq_constantCoeff_apply, hL0, zero_mul, zero_mul]
      · have hp2 : p.2 < n + 1 := by have := Finset.mem_antidiagonal.mp hp; omega
        rw [ih p.2 hp2]

private lemma map_X_mul_derivative {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (F : PowerSeries R) :
    PowerSeries.map φ (PowerSeries.X * PowerSeries.derivative F) =
      PowerSeries.X * PowerSeries.derivative (PowerSeries.map φ F) := by
  ext k
  rw [PowerSeries.coeff_map, coeff_X_mul_derivative_eq, coeff_X_mul_derivative_eq,
    map_mul, map_natCast, PowerSeries.coeff_map]

private def expNegCoeffField {K : Type*} [Field K] (s : ℕ → K) : ℕ → K
  | 0 => 1
  | n + 1 =>
    -(((n + 1 : ℕ) : K)⁻¹ * ∑ j : Fin (n + 1), s (j.val + 1) * expNegCoeffField s (n - j.val))
termination_by n => n

private lemma expNegCoeffField_series {K : Type*} [Field K] [CharZero K] (s : ℕ → K) :
    PowerSeries.constantCoeff (PowerSeries.mk (expNegCoeffField s)) = 1 ∧
    PowerSeries.X * PowerSeries.derivative (PowerSeries.mk (expNegCoeffField s)) =
      -(PowerSeries.mk fun m => if m = 0 then 0 else s m) *
        PowerSeries.mk (expNegCoeffField s) := by
  constructor
  · simp [expNegCoeffField]
  · ext m
    cases m with
    | zero =>
      simp [PowerSeries.coeff_zero_eq_constantCoeff]
    | succ r =>
      rw [coeff_X_mul_derivative_eq, PowerSeries.coeff_mk, expNegCoeffField, mul_neg,
        mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)),
        neg_mul, map_neg, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ']
      simp only [PowerSeries.coeff_mk, ↓reduceIte, zero_mul, add_zero, Nat.succ_ne_zero]
      congr 1
      rw [Fin.sum_univ_eq_sum_range (fun j => s (j + 1) * expNegCoeffField s (r - j)) (r + 1)]
      exact Finset.sum_congr rfl fun j _ => by congr 2; omega

private lemma eval_cyclotomic_prime_eq_zero {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    [CharZero K] {ω : K} (hω : ω ^ p = 1) (hω1 : ω ≠ 1) :
    (Polynomial.cyclotomic p ℚ).eval₂ (algebraMap ℚ K) ω = 0 := by
  have hmul : (Polynomial.cyclotomic p ℚ * (Polynomial.X - 1)).eval₂ (algebraMap ℚ K) ω = 0 := by
    rw [Polynomial.cyclotomic_prime_mul_X_sub_one, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_one, hω, sub_self]
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_one] at hmul
  exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hω1)

/-- **Cyclotomic trace bridge**: given a matrix `M₀ : Matrix (Fin n) (Fin n) ℂ_[p]` whose power
traces equal `(-1)^{n-1} Kl_n^{(ω_p)}(m; a₀)` for all `m ≥ 1`, there exist complex roots
`α : Fin n → ℂ` whose power sums equal `(-1)^{n-1} Kl_n^{(ω_c)}(m; a₀)` for all `m ≥ 1`. -/
theorem exists_complex_roots_of_padic_matrix_trace
    {p d n : ℕ} [Fact p.Prime] (_hd : 1 ≤ d)
    (a₀ : (FqSubfield p d 1)ˣ)
    {ω_p : ℂ_[p]} (hω_p : ω_p ^ p = 1) (hω_p1 : ω_p ≠ 1)
    {ω_c : ℂ} (hω_c : ω_c ^ p = 1) (hω_c1 : ω_c ≠ 1)
    (M₀ : Matrix (Fin n) (Fin n) ℂ_[p])
    (htrace : ∀ m : ℕ, 1 ≤ m →
      Matrix.trace (M₀ ^ m) = (-1 : ℂ_[p]) ^ (n - 1) *
        AddChar.hyperKloostermanSum (canonicalAddChar p d m ω_p hω_p) n
          (Units.map (fqSubfieldIncl p d m).toMonoidHom a₀)) :
    ∃ α : Fin n → ℂ, ∀ m : ℕ, 1 ≤ m →
      ∑ r : Fin n, (α r) ^ m = (-1 : ℂ) ^ (n - 1) *
        AddChar.hyperKloostermanSum (canonicalAddChar p d m ω_c hω_c) n
          (Units.map (fqSubfieldIncl p d m).toMonoidHom a₀) := by
  have hirr : Fact (Irreducible (Polynomial.cyclotomic p ℚ)) :=
    ⟨Polynomial.cyclotomic.irreducible_rat (Fact.out : p.Prime).pos⟩
  let Kp := AdjoinRoot (Polynomial.cyclotomic p ℚ)
  have hcharKp : CharZero Kp :=
    charZero_of_injective_algebraMap (algebraMap ℚ Kp).injective
  let ζ : Kp := AdjoinRoot.root (Polynomial.cyclotomic p ℚ)
  have hζ_pow : ζ ^ p = 1 := by
    have h0 : Polynomial.aeval ζ (Polynomial.cyclotomic p ℚ) = 0 :=
      AdjoinRoot.eval₂_root (Polynomial.cyclotomic p ℚ)
    have hmul : Polynomial.aeval ζ (Polynomial.cyclotomic p ℚ * (Polynomial.X - 1)) = 0 := by
      rw [map_mul, h0, zero_mul]
    rw [Polynomial.cyclotomic_prime_mul_X_sub_one, map_sub, map_pow, map_one,
      Polynomial.aeval_X] at hmul
    exact sub_eq_zero.mp hmul
  let ι_p : Kp →+* ℂ_[p] :=
    AdjoinRoot.lift (algebraMap ℚ ℂ_[p]) ω_p (eval_cyclotomic_prime_eq_zero hω_p hω_p1)
  let ι_c : Kp →+* ℂ :=
    AdjoinRoot.lift (algebraMap ℚ ℂ) ω_c (eval_cyclotomic_prime_eq_zero hω_c hω_c1)
  have hι_p_ζ : ι_p ζ = ω_p := AdjoinRoot.lift_root _
  have hι_c_ζ : ι_c ζ = ω_c := AdjoinRoot.lift_root _
  let s : ℕ → Kp := fun m =>
    (-1 : Kp) ^ (n - 1) *
      AddChar.hyperKloostermanSum (canonicalAddChar p d m ζ hζ_pow) n
        (Units.map (fqSubfieldIncl p d m).toMonoidHom a₀)
  have hs_map : ∀ {F : Type} [Field F] (ι : Kp →+* F) {ω : F} (hω : ω ^ p = 1)
      (hιω : ι ζ = ω) (m : ℕ),
      ι (s m) = (-1 : F) ^ (n - 1) *
        AddChar.hyperKloostermanSum (canonicalAddChar p d m ω hω) n
          (Units.map (fqSubfieldIncl p d m).toMonoidHom a₀) := by
    intro F _ ι ω hω hιω m
    simp only [s, map_mul, map_pow, map_neg, map_one, RingHom.map_hyperKloostermanSum]
    congr 1
    have hchar : ι.toMonoidHom.compAddChar (canonicalAddChar p d m ζ hζ_pow) =
        canonicalAddChar p d m ω hω := by ext x; simp [canonicalAddChar_apply, hιω]
    rw [hchar]
  obtain ⟨β, hβ⟩ := exists_matrix_eigenvalues_trace_pow M₀
  let P_p : Polynomial ℂ_[p] := ∏ r : Fin n, (1 - Polynomial.C (β r) * Polynomial.X)
  have hPp_deg : P_p.natDegree ≤ n := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have hle : ∀ r ∈ (Finset.univ : Finset (Fin n)),
        (1 - Polynomial.C (β r) * Polynomial.X).natDegree ≤ 1 := fun r _ =>
      (Polynomial.natDegree_sub_le _ _).trans
        (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
    exact (Finset.sum_le_sum hle).trans (by simp)
  have hPp_coe : (P_p : PowerSeries ℂ_[p]) =
      ∏ r : Fin n, (1 - PowerSeries.C (β r) * PowerSeries.X) := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
    exact Finset.prod_congr rfl fun _ _ => by simp [Polynomial.coeToPowerSeries.ringHom_apply]
  have hPp_deriv : PowerSeries.X * PowerSeries.derivative (P_p : PowerSeries ℂ_[p]) =
      -(PowerSeries.mk fun m => if m = 0 then 0 else ι_p (s m)) * (P_p : PowerSeries ℂ_[p]) := by
    rw [hPp_coe, X_mul_derivative_prod_eq Finset.univ
      (fun r : Fin n => 1 - PowerSeries.C (β r) * PowerSeries.X)
      (fun r : Fin n => -(PowerSeries.mk fun m => if m = 0 then 0 else (β r) ^ m))
      (fun r _ => X_mul_derivative_one_sub_C_mul_X (β r))]
    congr 1; ext m
    simp only [map_sum, map_neg, PowerSeries.coeff_mk]
    cases m with
    | zero => simp
    | succ r =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Finset.sum_neg_distrib]
      rw [neg_inj, ← hβ (r + 1) (Nat.succ_pos r), htrace (r + 1) (Nat.succ_pos r),
        hs_map ι_p hω_p hι_p_ζ (r + 1)]
  let F₀ : PowerSeries Kp := PowerSeries.mk (expNegCoeffField s)
  have ⟨hF₀_0, hF₀_deriv⟩ := expNegCoeffField_series s
  have hmap_eq : PowerSeries.map ι_p F₀ = (P_p : PowerSeries ℂ_[p]) := by
    refine powerSeries_eq_of_X_mul_derivative
      (-(PowerSeries.mk fun m => if m = 0 then 0 else ι_p (s m))) _ _
      (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hF₀_0, map_one])
      (by rw [hPp_coe, map_prod]; exact Finset.prod_eq_one fun _ _ => by simp)
      (by simp) ?_ hPp_deriv
    have hm := congr_arg (PowerSeries.map ι_p) hF₀_deriv
    rw [map_X_mul_derivative, map_mul, map_neg] at hm
    rw [hm]; congr 2; ext m
    simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk]; split_ifs <;> simp
  have hF₀_zero : ∀ k > n, PowerSeries.coeff k F₀ = 0 := fun k hk =>
    ι_p.injective (by
      rw [map_zero, ← PowerSeries.coeff_map, hmap_eq, Polynomial.coeff_coe,
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hPp_deg hk)])
  let P₀ : Polynomial Kp := PowerSeries.trunc (n + 1) F₀
  let P_c : Polynomial ℂ := P₀.map ι_c
  have hPc_coe : (P_c : PowerSeries ℂ) = PowerSeries.map ι_c F₀ := by
    ext k
    rw [Polynomial.coeff_coe, Polynomial.coeff_map, PowerSeries.coeff_trunc, PowerSeries.coeff_map]
    split_ifs with hlt
    · rfl
    · rw [hF₀_zero k (by omega), map_zero]
  have hPc_0 : P_c.coeff 0 = 1 := by
    have h := congr_arg (PowerSeries.coeff 0) hPc_coe
    rw [Polynomial.coeff_coe, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      hF₀_0, map_one] at h
    exact h
  have hPc_deg : P_c.natDegree ≤ n :=
    Polynomial.natDegree_map_le.trans (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      fun k hk => by
        rw [PowerSeries.coeff_trunc, ite_eq_right]
        intro h; omega)
  have hPc_ne : P_c ≠ 0 := fun h0 => by
    rw [h0, Polynomial.coeff_zero] at hPc_0; exact zero_ne_one hPc_0
  have hsplit := IsAlgClosed.splits P_c
  have hroot_ne : ∀ r ∈ P_c.roots, r ≠ 0 := fun r hr hr0 => by
    subst hr0
    have hev := (Polynomial.mem_roots hPc_ne).mp hr
    rw [Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero, hPc_0] at hev
    exact one_ne_zero hev
  have hPc_factor : P_c = (P_c.roots.map fun r => 1 - Polynomial.C r⁻¹ * Polynomial.X).prod := by
    have hprod_eq : (P_c.roots.map fun r => Polynomial.X - Polynomial.C r).prod =
        (P_c.roots.map fun r => Polynomial.C (-r)).prod *
          (P_c.roots.map fun r => 1 - Polynomial.C r⁻¹ * Polynomial.X).prod := by
      rw [← Multiset.prod_map_mul]
      refine congr_arg Multiset.prod (Multiset.map_congr rfl fun r hr => ?_)
      simp only [mul_sub, mul_one, ← mul_assoc, ← map_mul, neg_mul,
        mul_inv_cancel₀ (hroot_ne r hr), map_neg, map_one]; ring
    have hC_prod : Polynomial.C (P_c.roots.map fun r => -r).prod =
        (P_c.roots.map fun r => Polynomial.C (-r)).prod := by
      rw [map_multiset_prod, Multiset.map_map]; rfl
    have hQ_eq : P_c = Polynomial.C (P_c.leadingCoeff * (P_c.roots.map fun r => -r).prod) *
        (P_c.roots.map fun r => 1 - Polynomial.C r⁻¹ * Polynomial.X).prod := by
      rw [map_mul, hC_prod, mul_assoc, ← hprod_eq, ← hsplit.eq_prod_roots]
    have hev0 := congr_arg (Polynomial.eval 0) hQ_eq
    have hprod_one : ((P_c.roots.map fun r => 1 - Polynomial.C r⁻¹ * Polynomial.X).map
        (Polynomial.eval 0)).prod = 1 :=
      Multiset.prod_eq_one fun x hx => by
        obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hx
        obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hq
        simp
    rw [← Polynomial.coeff_zero_eq_eval_zero, hPc_0, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_multiset_prod, hprod_one, mul_one] at hev0
    conv_lhs => rw [hQ_eq, ← hev0, map_one, one_mul]
  let l : List ℂ := (P_c.roots.map Inv.inv).toList
  have hl_len : l.length ≤ n := by
    rw [Multiset.length_toList, Multiset.card_map, ← hsplit.natDegree_eq_card_roots]; exact hPc_deg
  let α : Fin n → ℂ := fun i => if h : i.val < l.length then l.get ⟨i.val, h⟩ else 0
  have hPc_prod_ps : (P_c : PowerSeries ℂ) =
      ∏ r : Fin n, (1 - PowerSeries.C (α r) * PowerSeries.X) := by
    have hfin_prod : (∏ r : Fin n, (1 - PowerSeries.C (α r) * PowerSeries.X)) =
        ∏ r : Fin l.length, (1 - PowerSeries.C (l.get r) * PowerSeries.X) := by
      let g : ℕ → PowerSeries ℂ := fun j =>
        if h : j < l.length then 1 - PowerSeries.C (l.get ⟨j, h⟩) * PowerSeries.X else 1
      have hα_g : ∀ r : Fin n, 1 - PowerSeries.C (α r) * PowerSeries.X = g r.val := fun r => by
        dsimp [α, g]; split_ifs <;> simp
      have hl_g : ∀ r : Fin l.length, 1 - PowerSeries.C (l.get r) * PowerSeries.X = g r.val :=
        fun r => by simp [g, r.isLt]
      simp_rw [hα_g, hl_g, Fin.prod_univ_eq_prod_range g]
      symm
      refine Finset.prod_subset (Finset.range_mono hl_len) fun j _ hj => ?_
      have hnot : ¬ j < l.length := by simpa [Finset.mem_range] using hj
      simp [g, hnot]
    rw [hfin_prod]
    conv_lhs => rw [hPc_factor]
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_multiset_prod, Multiset.map_map]
    have hms : (Multiset.map (Polynomial.coeToPowerSeries.ringHom ∘
        fun r : ℂ => 1 - Polynomial.C r⁻¹ * Polynomial.X) P_c.roots).prod =
        (l.map fun z : ℂ => (1 - PowerSeries.C z * PowerSeries.X : PowerSeries ℂ)).prod := by
      rw [← Multiset.prod_coe, ← Multiset.map_coe]
      congr 1
      simp only [l, Multiset.coe_toList, Multiset.map_map]
      exact Multiset.map_congr rfl fun _ _ => by simp [Polynomial.coeToPowerSeries.ringHom_apply]
    rw [hms, ← List.prod_ofFn]
    congr 1; exact List.ext_get (by simp) fun i _ _ => by simp
  have hPc_deriv_1 : PowerSeries.X * PowerSeries.derivative (P_c : PowerSeries ℂ) =
      -(PowerSeries.mk fun m => if m = 0 then 0 else ι_c (s m)) * (P_c : PowerSeries ℂ) := by
    rw [hPc_coe]
    have hm := congr_arg (PowerSeries.map ι_c) hF₀_deriv
    rw [map_X_mul_derivative, map_mul, map_neg] at hm
    rw [hm]
    congr 2
    ext m
    simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    split_ifs <;> simp
  have hPc_deriv_2 : PowerSeries.X * PowerSeries.derivative (P_c : PowerSeries ℂ) =
      -(PowerSeries.mk fun m => if m = 0 then 0 else ∑ r : Fin n, (α r) ^ m) *
        (P_c : PowerSeries ℂ) := by
    rw [hPc_prod_ps, X_mul_derivative_prod_eq Finset.univ
      (fun r : Fin n => 1 - PowerSeries.C (α r) * PowerSeries.X)
      (fun r : Fin n => -(PowerSeries.mk fun m => if m = 0 then 0 else (α r) ^ m))
      (fun r _ => X_mul_derivative_one_sub_C_mul_X (α r))]
    congr 1; ext m
    simp only [map_sum, map_neg, PowerSeries.coeff_mk]
    cases m with
    | zero => simp
    | succ r => simp [Finset.sum_neg_distrib]
  have hPc_unit : IsUnit (P_c : PowerSeries ℂ) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, hPc_0]
      exact isUnit_one)
  have hL_eq : (PowerSeries.mk fun m => if m = 0 then 0 else ∑ r : Fin n, (α r) ^ m) =
      (PowerSeries.mk fun m => if m = 0 then 0 else ι_c (s m)) :=
    neg_inj.mp (hPc_unit.mul_right_cancel (hPc_deriv_2.symm.trans hPc_deriv_1))
  refine ⟨α, fun m hm => ?_⟩
  have hcoeff := congr_arg (PowerSeries.coeff m) hL_eq
  simp only [PowerSeries.coeff_mk, Nat.ne_of_gt hm, ↓reduceIte] at hcoeff
  rw [hcoeff, hs_map ι_c hω_c hι_c_ζ m]

end CyclotomicTraceBridge

end Dwork

end
