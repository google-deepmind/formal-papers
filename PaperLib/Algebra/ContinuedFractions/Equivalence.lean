module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.ContinuedFractions.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Group.Action.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
import Mathlib.Algebra.ContinuedFractions.TerminatedStable
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Equivalence Gauge Transformations and Canonical Simple Normalization of Continued Fractions

Distinct generalized continued fractions can share the exact same sequence of convergents.
Clearing denominators in nested partial fractions scales the `0`-th partial numerator-denominator
pair `(a₀, b₀)` by a factor `c₀` and each subsequent pair `(aₙ₊₁, bₙ₊₁)` by `(cₙ₊₁ cₙ, cₙ₊₁)`.
This file develops the classical equivalence gauge transformation on generalized continued
fractions, its monoid and unit-sequence group actions, its continuant scaling law and
unconditional preservation of both recursive and direct convergents over fields, and the
canonical reduction sending any generalized continued fraction with nonvanishing partial
numerators to an equivalent simple continued fraction.

## Main declarations

* `GenContFract.equivTransform`: equivalence gauge transformation scaling a generalized continued
  fraction `g` over a multiplicative type `α` by a sequence `c : ℕ → α`, mapping `(a₀, b₀)` to
  `(c₀ a₀, c₀ b₀)` and `(aₙ₊₁, bₙ₊₁)` to `(cₙ₊₁ (cₙ aₙ₊₁), cₙ₊₁ bₙ₊₁)`.
* `GenContFract.equivTransform_one`, `GenContFract.equivTransform_mul`: identity and monoid
  composition laws over a commutative monoid.
* `GenContFract.instMulActionUnitsEquivTransform`, `GenContFract.units_smul_def`,
  `GenContFract.equivTransform_inv_cancel`: left group action of `ℕ → αˣ` on `GenContFract α`
  via equivalence gauge transformations.
* `GenContFract.conts_equivTransform`, `GenContFract.nums_equivTransform`,
  `GenContFract.dens_equivTransform`: continuant scaling by `∏ i ∈ Finset.range n, c i` prior to
  termination over a field.
* `GenContFract.convs_equivTransform`, `GenContFract.convs'_equivTransform`,
  `GenContFract.convs_equivTransform_eq`, `GenContFract.convs'_equivTransform_eq`: unconditional
  invariance of both recursive (`convs`) and direct (`convs'`) convergents whenever active scaling
  factors are nonzero.
* `GenContFract.simpScale`, `GenContFract.toSimp`: canonical normalizing gauge sequence and
  associated equivalence transformation to a simple continued fraction over a field.
* `GenContFract.simpScale_ne_zero_of_lt`, `GenContFract.convs_toSimp_of_lt`,
  `GenContFract.convs'_toSimp_of_lt`, `GenContFract.isSimpContFract_toSimp`,
  `GenContFract.convs_toSimp`, `GenContFract.convs'_toSimp`: simplicity and convergent-invariance
  theorems for `toSimp` when active partial numerators are nonzero.
* `GenContFract.IsSimpContFract.simpScale_eq_one`, `GenContFract.IsSimpContFract.toSimp`:
  triviality of `simpScale` and idempotence of `toSimp` on simple continued fractions.
* `GenContFract.exists_not_isSimpContFract_toSimp_rat`,
  `GenContFract.exists_isSimpContFract_rat`: domain-authentic rational witnesses exhibiting
  nontrivial simple normalization alongside preservation of `convs` and `convs'`.

## References

* Xiaodong Cao, Hongmin Xu, Xu You, *Multiple-correction and Faster Approximation*,
  arXiv:1409.0968 (2014) (source licensed under CC BY 3.0).
-/

public section

namespace GenContFract

/-! ### Equivalence gauge transformation over a multiplicative type -/

section Mul

variable {α : Type*} [Mul α]

/-- The equivalence gauge transformation of a generalized continued fraction `g` over a type `α`
with multiplication by a scaling sequence `c : ℕ → α`. It preserves the head term `g.h` and scales
the `0`-th active pair `(a₀, b₀)` to `(c 0 * a₀, c 0 * b₀)` and the `(n + 1)`-st active pair
`(aₙ₊₁, bₙ₊₁)` to `(c (n + 1) * (c n * aₙ₊₁), c (n + 1) * bₙ₊₁)`. -/
def equivTransform (g : GenContFract α) (c : ℕ → α) : GenContFract α :=
  ⟨g.h, g.s.enum.map fun (n, gp) ↦
    match n with
    | 0 => ⟨c 0 * gp.a, c 0 * gp.b⟩
    | k + 1 => ⟨c (k + 1) * (c k * gp.a), c (k + 1) * gp.b⟩⟩

/-- Explicit constructor characterization of `GenContFract.equivTransform`. -/
theorem equivTransform_def (g : GenContFract α) (c : ℕ → α) :
    g.equivTransform c =
      ⟨g.h, g.s.enum.map fun (n, gp) ↦
        match n with
        | 0 => ⟨c 0 * gp.a, c 0 * gp.b⟩
        | k + 1 => ⟨c (k + 1) * (c k * gp.a), c (k + 1) * gp.b⟩⟩ := by
  rfl

/-- An equivalence transformation preserves the head term `g.h`. -/
@[simp, grind =]
theorem equivTransform_h (g : GenContFract α) (c : ℕ → α) :
    (g.equivTransform c).h = g.h := by
  rfl

/-- Equivalence transformation of a pure head continued fraction `ofInteger a` leaves it
unchanged. -/
@[simp, grind =]
theorem equivTransform_ofInteger (a : α) (c : ℕ → α) :
    (ofInteger a).equivTransform c = ofInteger a := by
  ext <;> simp [equivTransform, ofInteger]

/-- An equivalence transformation terminates at index `n` if and only if the original generalized
continued fraction terminates at `n`. -/
@[simp, grind =]
theorem terminatedAt_equivTransform (g : GenContFract α) (c : ℕ → α) (n : ℕ) :
    (g.equivTransform c).TerminatedAt n ↔ g.TerminatedAt n := by
  simp [equivTransform, TerminatedAt, Stream'.Seq.TerminatedAt]

/-- An equivalence transformation terminates if and only if the original generalized continued
fraction terminates. -/
@[simp, grind =]
theorem terminates_equivTransform (g : GenContFract α) (c : ℕ → α) :
    (g.equivTransform c).Terminates ↔ g.Terminates := by
  simp [Terminates, Stream'.Seq.Terminates, ← terminatedAt_iff_s_terminatedAt]

/-- The `0`-th partial pair of `g.equivTransform c` scales both components of `g.s.get? 0` by
`c 0`. -/
@[simp, grind =]
theorem equivTransform_s_zero (g : GenContFract α) (c : ℕ → α) :
    (g.equivTransform c).s.get? 0 =
      (g.s.get? 0).map fun gp ↦ ⟨c 0 * gp.a, c 0 * gp.b⟩ := by
  simp only [equivTransform, Stream'.Seq.map_get?, Stream'.Seq.get?_enum]
  rcases g.s.get? 0 with _ | gp <;> rfl

/-- The `(n + 1)`-st partial pair of `g.equivTransform c` maps `(a, b)` in `g.s.get? (n + 1)` to
`(c (n + 1) * (c n * a), c (n + 1) * b)`. -/
@[simp, grind =]
theorem equivTransform_s_succ (g : GenContFract α) (c : ℕ → α) (n : ℕ) :
    (g.equivTransform c).s.get? (n + 1) =
      (g.s.get? (n + 1)).map fun gp ↦ ⟨c (n + 1) * (c n * gp.a), c (n + 1) * gp.b⟩ := by
  simp only [equivTransform, Stream'.Seq.map_get?, Stream'.Seq.get?_enum]
  rcases g.s.get? (n + 1) with _ | gp <;> rfl

/-- The `0`-th partial numerator of `g.equivTransform c` multiplies `g.partNums.get? 0` on the
left by `c 0`. -/
@[simp, grind =]
theorem partNum_equivTransform_zero (g : GenContFract α) (c : ℕ → α) :
    (g.equivTransform c).partNums.get? 0 = (g.partNums.get? 0).map (c 0 * ·) := by
  rw [partNums, partNums, Stream'.Seq.map_get?, Stream'.Seq.map_get?, equivTransform_s_zero]
  rcases g.s.get? 0 with _ | gp <;> rfl

/-- The `(n + 1)`-st partial numerator of `g.equivTransform c` maps `a` in
`g.partNums.get? (n + 1)` to `c (n + 1) * (c n * a)`. -/
@[simp, grind =]
theorem partNum_equivTransform_succ (g : GenContFract α) (c : ℕ → α) (n : ℕ) :
    (g.equivTransform c).partNums.get? (n + 1) =
      (g.partNums.get? (n + 1)).map fun a ↦ c (n + 1) * (c n * a) := by
  rw [partNums, partNums, Stream'.Seq.map_get?, Stream'.Seq.map_get?, equivTransform_s_succ]
  rcases g.s.get? (n + 1) with _ | gp <;> rfl

/-- The `0`-th partial denominator of `g.equivTransform c` multiplies `g.partDens.get? 0` on the
left by `c 0`. -/
@[simp, grind =]
theorem partDen_equivTransform_zero (g : GenContFract α) (c : ℕ → α) :
    (g.equivTransform c).partDens.get? 0 = (g.partDens.get? 0).map (c 0 * ·) := by
  rw [partDens, partDens, Stream'.Seq.map_get?, Stream'.Seq.map_get?, equivTransform_s_zero]
  rcases g.s.get? 0 with _ | gp <;> rfl

/-- The `(n + 1)`-st partial denominator of `g.equivTransform c` multiplies
`g.partDens.get? (n + 1)` on the left by `c (n + 1)`. -/
@[simp, grind =]
theorem partDen_equivTransform_succ (g : GenContFract α) (c : ℕ → α) (n : ℕ) :
    (g.equivTransform c).partDens.get? (n + 1) =
      (g.partDens.get? (n + 1)).map (c (n + 1) * ·) := by
  rw [partDens, partDens, Stream'.Seq.map_get?, Stream'.Seq.map_get?, equivTransform_s_succ]
  rcases g.s.get? (n + 1) with _ | gp <;> rfl

end Mul

/-! ### Gauge monoid composition and unit-sequence group action -/

section CommMonoid

variable {α : Type*} [CommMonoid α]

/-- Scaling a generalized continued fraction over a commutative monoid by the constant unit
sequence `1` acts as the identity. -/
@[simp]
theorem equivTransform_one (g : GenContFract α) : g.equivTransform 1 = g := by
  ext (_ | n) : 2
  · rfl
  · rcases h0 : g.s.get? 0 with _ | ⟨a₀, b₀⟩ <;> simp [equivTransform_s_zero, h0]
  · rcases hn : g.s.get? (n + 1) with _ | ⟨aₙ, bₙ⟩ <;> simp [equivTransform_s_succ, hn]

/-- Over a commutative monoid, equivalence gauge transformations compose multiplicatively under
pointwise multiplication of scaling sequences: `g.equivTransform (c * d)` equals
`(g.equivTransform d).equivTransform c`. -/
theorem equivTransform_mul (g : GenContFract α) (c d : ℕ → α) :
    g.equivTransform (c * d) = (g.equivTransform d).equivTransform c := by
  ext (_ | n) : 2
  · rfl
  · rcases h0 : g.s.get? 0 with _ | ⟨a₀, b₀⟩ <;> simp [equivTransform_s_zero, h0, mul_assoc]
  · rcases hn : g.s.get? (n + 1) with _ | ⟨aₙ, bₙ⟩ <;>
      simp [equivTransform_s_succ, hn, mul_assoc, mul_left_comm]

/-- Left group action of sequences of units `ℕ → αˣ` on `GenContFract α` over a commutative monoid
`α` via equivalence gauge transformations. -/
scoped instance instMulActionUnitsEquivTransform :
    MulAction (ℕ → αˣ) (GenContFract α) where
  smul u g := g.equivTransform fun n ↦ (u n : α)
  one_smul g := equivTransform_one g
  mul_smul u v g := equivTransform_mul g (fun n ↦ (u n : α)) (fun n ↦ (v n : α))

open scoped GenContFract

/-- Scalar multiplication of a generalized continued fraction `g` by a unit sequence `u : ℕ → αˣ`
is `g.equivTransform (fun n ↦ (u n : α))`. -/
@[simp, grind =]
theorem units_smul_def (u : ℕ → αˣ) (g : GenContFract α) :
    u • g = g.equivTransform fun n ↦ (u n : α) := by
  rfl

/-- Applying an equivalence transformation by a sequence of units `u : ℕ → αˣ` followed by its
pointwise inverse recovers the original generalized continued fraction. -/
@[simp]
theorem equivTransform_inv_cancel (g : GenContFract α) (u : ℕ → αˣ) :
    (g.equivTransform fun n ↦ (u n : α)).equivTransform (fun n ↦ (((u n)⁻¹ : αˣ) : α)) = g :=
  inv_smul_smul u g

end CommMonoid

/-! ### Continuant scaling, convergent invariance, and canonical simple normalization -/

section Field

variable {K : Type*} [Field K]

/-- Over a field `K`, if `n = 0` or `g` has not terminated at `n - 1`, then the `n`-th continuant
pair of `g.equivTransform c` is scaled componentwise by `∏ i ∈ Finset.range n, c i`. -/
theorem conts_equivTransform {g : GenContFract K} (c : ℕ → K) {n : ℕ}
    (h : n = 0 ∨ ¬g.TerminatedAt (n - 1)) :
    (g.equivTransform c).conts n =
      ⟨(∏ i ∈ Finset.range n, c i) * (g.conts n).a,
        (∏ i ∈ Finset.range n, c i) * (g.conts n).b⟩ := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 =>
      have hn0 : ¬g.TerminatedAt 0 := h.resolve_left Nat.one_ne_zero
      obtain ⟨gp, hs0⟩ := Option.ne_none_iff_exists'.mp hn0
      have hs0' : (g.equivTransform c).s.get? 0 = some ⟨c 0 * gp.a, c 0 * gp.b⟩ := by
        simp [equivTransform_s_zero, hs0]
      rw [first_cont_eq hs0', first_cont_eq hs0]
      simp only [Finset.prod_range_one, equivTransform_h, Pair.mk.injEq, and_true]
      ring
    | n + 2 =>
      have hn1 : ¬g.TerminatedAt (n + 1) := h.resolve_left (Nat.succ_ne_zero _)
      have hn0 : ¬g.TerminatedAt n := mt (terminated_stable n.le_succ) hn1
      obtain ⟨gp, hs⟩ := Option.ne_none_iff_exists'.mp hn1
      have hs' :
          (g.equivTransform c).s.get? (n + 1) =
            some ⟨c (n + 1) * (c n * gp.a), c (n + 1) * gp.b⟩ := by
        simp [equivTransform_s_succ, hs]
      have ih_n := ih n (by omega) (by
        cases n with
        | zero => exact Or.inl rfl
        | succ k => exact Or.inr (mt (terminated_stable k.le_succ) hn0))
      have ih_n1 := ih (n + 1) (by omega) (Or.inr hn0)
      rw [conts_recurrence hs' ih_n ih_n1, conts_recurrence hs rfl rfl]
      simp only [Finset.prod_range_succ, Pair.mk.injEq]
      constructor <;> ring

/-- Over a field `K`, if `n = 0` or `g` has not terminated at `n - 1`, then the `n`-th numerator
continuant of `g.equivTransform c` equals `(∏ i ∈ Finset.range n, c i) * g.nums n`. -/
theorem nums_equivTransform {g : GenContFract K} (c : ℕ → K) {n : ℕ}
    (h : n = 0 ∨ ¬g.TerminatedAt (n - 1)) :
    (g.equivTransform c).nums n = (∏ i ∈ Finset.range n, c i) * g.nums n := by
  rw [num_eq_conts_a, num_eq_conts_a, conts_equivTransform c h]

/-- Over a field `K`, if `n = 0` or `g` has not terminated at `n - 1`, then the `n`-th denominator
continuant of `g.equivTransform c` equals `(∏ i ∈ Finset.range n, c i) * g.dens n`. -/
theorem dens_equivTransform {g : GenContFract K} (c : ℕ → K) {n : ℕ}
    (h : n = 0 ∨ ¬g.TerminatedAt (n - 1)) :
    (g.equivTransform c).dens n = (∏ i ∈ Finset.range n, c i) * g.dens n := by
  rw [den_eq_conts_b, den_eq_conts_b, conts_equivTransform c h]

private lemma finset_prod_range_ne_zero {c : ℕ → K} {m : ℕ} (hcm : ∀ i < m, c i ≠ 0) :
    ∏ i ∈ Finset.range m, c i ≠ 0 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ]
    exact mul_ne_zero (ih fun i hi ↦ hcm i (Nat.lt_succ_of_lt hi)) (hcm k (Nat.lt_succ_self k))

/-- Over a field `K`, the `n`-th recursive convergent `convs` of `g.equivTransform c` coincides
with `g.convs n` whenever `c i ≠ 0` for all `i < n`, without any non-termination or nonvanishing
denominator assumption on `g`. -/
theorem convs_equivTransform {g : GenContFract K} {c : ℕ → K} {n : ℕ}
    (hc : ∀ i < n, c i ≠ 0) :
    (g.equivTransform c).convs n = g.convs n := by
  classical
  have hvalid : ∀ m, (m = 0 ∨ ¬g.TerminatedAt (m - 1)) → (∀ i < m, c i ≠ 0) →
      (g.equivTransform c).convs m = g.convs m := by
    intro m hm hcm
    have hprod : ∏ i ∈ Finset.range m, c i ≠ 0 := finset_prod_range_ne_zero hcm
    rw [conv_eq_num_div_den, conv_eq_num_div_den, nums_equivTransform c hm,
      dens_equivTransform c hm, mul_div_mul_left _ _ hprod]
  by_cases hn : n = 0 ∨ ¬g.TerminatedAt (n - 1)
  · exact hvalid n hn hc
  · push Not at hn
    obtain ⟨hn0, hterm⟩ := hn
    have hex : ∃ m, g.TerminatedAt m := ⟨n - 1, hterm⟩
    let m₀ := Nat.find hex
    have hm₀_term : g.TerminatedAt m₀ := Nat.find_spec hex
    have hm₀_le : m₀ ≤ n - 1 := Nat.find_min' hex hterm
    have hm₀_lt : m₀ < n :=
      Nat.lt_of_le_of_lt hm₀_le (Nat.sub_lt (Nat.pos_of_ne_zero hn0) zero_lt_one)
    have hm₀_valid : m₀ = 0 ∨ ¬g.TerminatedAt (m₀ - 1) := by
      rcases eq_or_ne m₀ 0 with hm₀0 | hm₀0
      · exact Or.inl hm₀0
      · exact Or.inr (Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hm₀0) zero_lt_one))
    have hm₀_term' : (g.equivTransform c).TerminatedAt m₀ :=
      (terminatedAt_equivTransform g c m₀).mpr hm₀_term
    rw [convs_stable_of_terminated hm₀_lt.le hm₀_term',
      convs_stable_of_terminated hm₀_lt.le hm₀_term]
    exact hvalid m₀ hm₀_valid fun i hi ↦ hc i (hi.trans hm₀_lt)

/-- Auxiliary scaled pair sequence `Σ(u, c, s)` with extra initial numerator multiplier `u`, used
to establish tail-inductive invariance of `convs'Aux`. -/
private def scaleSeq (u : K) (c : ℕ → K) (s : Stream'.Seq (Pair K)) : Stream'.Seq (Pair K) :=
  s.enum.map fun (n, gp) ↦
    match n with
    | 0 => ⟨c 0 * (u * gp.a), c 0 * gp.b⟩
    | k + 1 => ⟨c (k + 1) * (c k * gp.a), c (k + 1) * gp.b⟩

private lemma scaleSeq_head (u : K) (c : ℕ → K) (s : Stream'.Seq (Pair K)) :
    (scaleSeq u c s).head =
      s.head.map fun gp ↦ ⟨c 0 * (u * gp.a), c 0 * gp.b⟩ := by
  change (scaleSeq u c s).get? 0 = (s.get? 0).map fun gp ↦ ⟨c 0 * (u * gp.a), c 0 * gp.b⟩
  simp only [scaleSeq, Stream'.Seq.map_get?, Stream'.Seq.get?_enum]
  rcases s.get? 0 with _ | gp <;> rfl

private lemma scaleSeq_tail (u : K) (c : ℕ → K) (s : Stream'.Seq (Pair K)) :
    (scaleSeq u c s).tail = scaleSeq (c 0) (fun k ↦ c (k + 1)) s.tail := by
  ext (_ | k) : 1
  · simp only [Stream'.Seq.get?_tail, scaleSeq, Stream'.Seq.map_get?, Stream'.Seq.get?_enum]
    rcases s.get? 1 with _ | gp <;> rfl
  · simp only [Stream'.Seq.get?_tail, scaleSeq, Stream'.Seq.map_get?, Stream'.Seq.get?_enum]
    rcases s.get? (k + 2) with _ | gp <;> rfl

private lemma convs'Aux_scaleSeq (u : K) (c : ℕ → K) (s : Stream'.Seq (Pair K)) :
    ∀ m, (∀ i < m, c i ≠ 0) → convs'Aux (scaleSeq u c s) m = u * convs'Aux s m
  | 0, _ => by simp
  | m + 1, hc => by
    rcases hs : s.head with _ | gp
    · have hs' : (scaleSeq u c s).head = none := by simp [scaleSeq_head, hs]
      simp [convs'Aux_succ_none hs, convs'Aux_succ_none hs']
    · have hs' : (scaleSeq u c s).head = some ⟨c 0 * (u * gp.a), c 0 * gp.b⟩ := by
        simp [scaleSeq_head, hs]
      have hc0 : c 0 ≠ 0 := hc 0 (Nat.zero_lt_succ m)
      have hctail : ∀ j < m, c (j + 1) ≠ 0 := fun j hj ↦ hc (j + 1) (Nat.succ_lt_succ hj)
      rw [convs'Aux_succ_some hs', convs'Aux_succ_some hs, scaleSeq_tail,
        convs'Aux_scaleSeq (c 0) (fun k ↦ c (k + 1)) s.tail m hctail, ← mul_add,
        mul_div_mul_left _ _ hc0, mul_div_assoc]

private lemma scaleSeq_one_eq (g : GenContFract K) (c : ℕ → K) :
    scaleSeq 1 c g.s = (g.equivTransform c).s := by
  ext (_ | k) : 1
  · simp only [scaleSeq, equivTransform_s_zero, Stream'.Seq.map_get?, Stream'.Seq.get?_enum,
      one_mul]
    rcases g.s.get? 0 with _ | gp <;> rfl
  · simp only [scaleSeq, equivTransform_s_succ, Stream'.Seq.map_get?, Stream'.Seq.get?_enum]
    rcases g.s.get? (k + 1) with _ | gp <;> rfl

/-- Over a field `K`, the `n`-th direct convergent `convs'` of `g.equivTransform c` coincides with
`g.convs' n` whenever `c i ≠ 0` for all `i < n`, without any non-termination or nonvanishing
denominator assumption on `g`. -/
theorem convs'_equivTransform {g : GenContFract K} {c : ℕ → K} {n : ℕ}
    (hc : ∀ i < n, c i ≠ 0) :
    (g.equivTransform c).convs' n = g.convs' n := by
  simp only [convs', equivTransform_h, ← scaleSeq_one_eq, convs'Aux_scaleSeq 1 c g.s n hc, one_mul]

/-- If every scaling factor `c i` is nonzero, `g.equivTransform c` has the exact same recursive
convergent stream `convs` as `g`. -/
theorem convs_equivTransform_eq {g : GenContFract K} {c : ℕ → K} (hc : ∀ i, c i ≠ 0) :
    (g.equivTransform c).convs = g.convs :=
  funext fun _ ↦ convs_equivTransform fun i _ ↦ hc i

/-- If every scaling factor `c i` is nonzero, `g.equivTransform c` has the exact same direct
convergent sequence `convs'` as `g`. -/
theorem convs'_equivTransform_eq {g : GenContFract K} {c : ℕ → K} (hc : ∀ i, c i ≠ 0) :
    (g.equivTransform c).convs' = g.convs' :=
  funext fun _ ↦ convs'_equivTransform fun i _ ↦ hc i

/-- Canonical normalizing gauge sequence `σ(g) : ℕ → K` of a generalized continued fraction `g`
over a field `K`, defined recursively by `σ₀ = ã₀⁻¹` and `σₙ₊₁ = (σₙ ãₙ₊₁)⁻¹`, where `ãₖ` is the
`k`-th partial numerator of `g` if active and `1` if `g` has terminated at `k`. -/
def simpScale (g : GenContFract K) : ℕ → K
  | 0 => ((g.partNums.get? 0).getD 1)⁻¹
  | n + 1 => (simpScale g n * (g.partNums.get? (n + 1)).getD 1)⁻¹

/-- Explicit recursive formula for `GenContFract.simpScale`. -/
theorem simpScale_def (g : GenContFract K) (n : ℕ) :
    g.simpScale n =
      match n with
      | 0 => ((g.partNums.get? 0).getD 1)⁻¹
      | k + 1 => (g.simpScale k * (g.partNums.get? (k + 1)).getD 1)⁻¹ := by
  cases n <;> rfl

/-- Initial value `simpScale g 0 = ((g.partNums.get? 0).getD 1)⁻¹`. -/
@[simp, grind =]
theorem simpScale_zero (g : GenContFract K) :
    g.simpScale 0 = ((g.partNums.get? 0).getD 1)⁻¹ := by
  rfl

/-- Recurrence step `simpScale g (n + 1) = (simpScale g n * (g.partNums.get? (n + 1)).getD 1)⁻¹`. -/
@[simp, grind =]
theorem simpScale_succ (g : GenContFract K) (n : ℕ) :
    g.simpScale (n + 1) = (g.simpScale n * (g.partNums.get? (n + 1)).getD 1)⁻¹ := by
  rfl

/-- Canonical equivalence gauge reduction `g.toSimp := g.equivTransform g.simpScale` normalizing
active nonzero partial numerators of `g` to `1`. -/
def toSimp (g : GenContFract K) : GenContFract K :=
  g.equivTransform g.simpScale

/-- Explicit definition of `GenContFract.toSimp` in terms of `equivTransform` and `simpScale`. -/
theorem toSimp_def (g : GenContFract K) :
    g.toSimp = g.equivTransform g.simpScale := by
  rfl

/-- `toSimp` preserves the head term `g.h`. -/
@[simp, grind =]
theorem toSimp_h (g : GenContFract K) : g.toSimp.h = g.h := by
  rfl

/-- `g.toSimp` terminates at index `n` if and only if `g` terminates at `n`. -/
@[simp, grind =]
theorem terminatedAt_toSimp (g : GenContFract K) (n : ℕ) :
    g.toSimp.TerminatedAt n ↔ g.TerminatedAt n :=
  terminatedAt_equivTransform g g.simpScale n

/-- `g.toSimp` terminates if and only if `g` terminates. -/
@[simp, grind =]
theorem terminates_toSimp (g : GenContFract K) :
    g.toSimp.Terminates ↔ g.Terminates :=
  terminates_equivTransform g g.simpScale

private lemma partNum_getD_one_ne_zero {g : GenContFract K} {i : ℕ}
    (hi : ∀ a, g.partNums.get? i = some a → a ≠ 0) :
    (g.partNums.get? i).getD 1 ≠ 0 := by
  rcases h : g.partNums.get? i with _ | a
  · exact one_ne_zero
  · exact hi a h

/-- If every active partial numerator of `g` at indices `i < n` is nonzero, then `g.simpScale i ≠ 0`
for all `i < n`. -/
theorem simpScale_ne_zero_of_lt {g : GenContFract K} {n : ℕ}
    (ha : ∀ i < n, ∀ a, g.partNums.get? i = some a → a ≠ 0) :
    ∀ i < n, g.simpScale i ≠ 0 := by
  intro i hi
  induction i with
  | zero =>
    rw [simpScale_zero]
    exact inv_ne_zero (partNum_getD_one_ne_zero (ha 0 hi))
  | succ k ih =>
    rw [simpScale_succ]
    exact inv_ne_zero (mul_ne_zero (ih (Nat.lt_of_succ_lt hi))
      (partNum_getD_one_ne_zero (ha (k + 1) hi)))

/-- If every active partial numerator of `g` at indices `i < n` is nonzero, then `g.toSimp` has the
same `n`-th recursive convergent `convs` as `g`. -/
theorem convs_toSimp_of_lt {g : GenContFract K} {n : ℕ}
    (ha : ∀ i < n, ∀ a, g.partNums.get? i = some a → a ≠ 0) :
    g.toSimp.convs n = g.convs n :=
  convs_equivTransform (simpScale_ne_zero_of_lt ha)

/-- If every active partial numerator of `g` at indices `i < n` is nonzero, then `g.toSimp` has the
same `n`-th direct convergent `convs'` as `g`. -/
theorem convs'_toSimp_of_lt {g : GenContFract K} {n : ℕ}
    (ha : ∀ i < n, ∀ a, g.partNums.get? i = some a → a ≠ 0) :
    g.toSimp.convs' n = g.convs' n :=
  convs'_equivTransform (simpScale_ne_zero_of_lt ha)

/-- If every active partial numerator of `g` is nonzero, then `g.toSimp` is a simple continued
fraction (`IsSimpContFract`). -/
theorem isSimpContFract_toSimp {g : GenContFract K}
    (ha : ∀ n a, g.partNums.get? n = some a → a ≠ 0) :
    g.toSimp.IsSimpContFract := by
  intro n a' hn
  rw [toSimp_def] at hn
  cases n with
  | zero =>
    rw [partNum_equivTransform_zero] at hn
    rcases h0 : g.partNums.get? 0 with _ | a
    · simp [h0] at hn
    · rw [h0, Option.map_some, Option.some.injEq] at hn
      rw [← hn, simpScale_zero, h0, Option.getD_some, inv_mul_cancel₀ (ha 0 a h0)]
  | succ k =>
    rw [partNum_equivTransform_succ] at hn
    rcases hk : g.partNums.get? (k + 1) with _ | a
    · simp [hk] at hn
    · rw [hk, Option.map_some, Option.some.injEq] at hn
      have hσ : g.simpScale k ≠ 0 :=
        simpScale_ne_zero_of_lt (n := k + 1) (fun i _ ↦ ha i) k (Nat.lt_succ_self k)
      rw [← hn, simpScale_succ, hk, Option.getD_some,
        inv_mul_cancel₀ (mul_ne_zero hσ (ha (k + 1) a hk))]

/-- If every active partial numerator of `g` is nonzero, then `g.toSimp` has the exact same
recursive convergent stream `convs` as `g`. -/
theorem convs_toSimp {g : GenContFract K}
    (ha : ∀ n a, g.partNums.get? n = some a → a ≠ 0) :
    g.toSimp.convs = g.convs :=
  funext fun _ ↦ convs_toSimp_of_lt fun i _ ↦ ha i

/-- If every active partial numerator of `g` is nonzero, then `g.toSimp` has the exact same direct
convergent sequence `convs'` as `g`. -/
theorem convs'_toSimp {g : GenContFract K}
    (ha : ∀ n a, g.partNums.get? n = some a → a ≠ 0) :
    g.toSimp.convs' = g.convs' :=
  funext fun _ ↦ convs'_toSimp_of_lt fun i _ ↦ ha i

/-- If `g` is already a simple continued fraction, its canonical normalizing sequence `simpScale` is
identically `1`. -/
theorem IsSimpContFract.simpScale_eq_one {g : GenContFract K} (hg : g.IsSimpContFract) :
    g.simpScale = 1 := by
  ext n
  induction n with
  | zero =>
    rw [Pi.one_apply, simpScale_zero]
    rcases h0 : g.partNums.get? 0 with _ | a
    · simp
    · simp [hg 0 a h0]
  | succ k ih =>
    rw [Pi.one_apply, simpScale_succ, ih]
    rcases hk : g.partNums.get? (k + 1) with _ | a
    · simp
    · simp [hg (k + 1) a hk]

/-- Canonical simple normalization `toSimp` is idempotent: if `g` is already a simple continued
fraction, then `g.toSimp = g`. -/
@[simp]
protected theorem IsSimpContFract.toSimp {g : GenContFract K} (hg : g.IsSimpContFract) :
    g.toSimp = g := by
  rw [toSimp_def, hg.simpScale_eq_one, equivTransform_one]

end Field

/-! ### Domain-authentic rational witnesses -/

section Witnesses

private lemma partNum_witness_ne_zero :
    ∀ n (a : ℚ),
      (⟨0, Stream'.Seq.ofList [⟨2, 3⟩, ⟨4, 5⟩]⟩ : GenContFract ℚ).partNums.get? n = some a →
        a ≠ 0 := by
  rintro (_ | _ | n) a ha
  · have h2 : (2 : ℚ) = a := by simpa [partNums] using ha
    exact h2 ▸ by norm_num
  · have h4 : (4 : ℚ) = a := by simpa [partNums] using ha
    exact h4 ▸ by norm_num
  · simp [partNums] at ha

/-- Non-vacuity witness over `ℚ`: the generalized continued fraction `[0; (2, 3), (4, 5)]` is not
simple, whereas its canonical gauge normalization `toSimp` is a simple continued fraction sharing
both its recursive and direct convergent sequences. -/
theorem exists_not_isSimpContFract_toSimp_rat :
    ∃ g : GenContFract ℚ,
      ¬g.IsSimpContFract ∧ g.toSimp.IsSimpContFract ∧
        g.toSimp.convs = g.convs ∧ g.toSimp.convs' = g.convs' := by
  refine ⟨⟨0, Stream'.Seq.ofList [⟨2, 3⟩, ⟨4, 5⟩]⟩, ?_,
    isSimpContFract_toSimp partNum_witness_ne_zero,
    convs_toSimp partNum_witness_ne_zero,
    convs'_toSimp partNum_witness_ne_zero⟩
  intro h
  have h0 := h 0 2 (by simp [partNums])
  norm_num at h0

/-- Positive witness over `ℚ`: there exists a non-terminating-at-`0` simple continued fraction
`[0; (1, 3), (1, 5)]` over `ℚ` fixed by `toSimp`. -/
theorem exists_isSimpContFract_rat :
    ∃ g : GenContFract ℚ, ¬g.TerminatedAt 0 ∧ g.IsSimpContFract ∧ g.toSimp = g := by
  refine ⟨⟨0, Stream'.Seq.ofList [⟨1, 3⟩, ⟨1, 5⟩]⟩, ?_, ?_, ?_⟩
  · simp [TerminatedAt, Stream'.Seq.TerminatedAt]
  · rintro (_ | _ | n) a ha <;> simp [partNums] at ha <;> exact ha.symm
  · refine IsSimpContFract.toSimp ?_
    rintro (_ | _ | n) a ha <;> simp [partNums] at ha <;> exact ha.symm

end Witnesses

end GenContFract
