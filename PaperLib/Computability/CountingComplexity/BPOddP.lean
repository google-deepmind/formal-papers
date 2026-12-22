module

public import PaperLib.Computability.CountingComplexity.Basic
public import PaperLib.Computability.CountingComplexity.ValiantVazirani

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Randomized Parity Complexity Operator $\mathrm{BP}\cdot\oplus\mathrm{P}$

This module introduces the two-sided-error randomized parity operator
$\mathrm{BP}\cdot\oplus\mathrm{P}$ (`Computability.HasBPOddP`) over finite-alphabet encodings in
pure natural-number counting form and establishes its core closure properties using the
combinatorial Valiant--Vazirani isolation theorem from
`PaperLib.Computability.CountingComplexity.ValiantVazirani`:

- **Operator definition**: `Computability.HasBPOddP`, `Computability.hasBPOddP_def`,
  `Computability.hasBPOddP_iff`.
- **Closure properties**: inclusion of $\oplus\mathrm{P}$ (`Computability.HasBPOddP.of_inOddP`)
  and $\mathrm{P}$ (`Computability.HasBPOddP.of_inP`), complement closure
  (`Computability.HasBPOddP.compl`), existential bit-string quantifier elimination
  (`Computability.HasBPOddP.exists_bits`) via Valiant--Vazirani isolation, error amplification from
  error $1/8$ (`Computability.HasBPOddP.of_one_eighth_error`), and downward closure under
  polynomial-time many-one reductions (`Computability.HasBPOddP.of_manyOneReducible`).
- **Concrete non-vacuity witness**: `Computability.exists_hasBPOddP_witness`.

All results are proved directly under standard Lean axioms.

## Main declarations

- **Operator**: `Computability.HasBPOddP`, `Computability.hasBPOddP_def`,
  `Computability.hasBPOddP_iff`.
- **Closure laws**: `Computability.HasBPOddP.of_inOddP`, `Computability.HasBPOddP.of_inP`,
  `Computability.HasBPOddP.compl`, `Computability.HasBPOddP.exists_bits`,
  `Computability.HasBPOddP.of_one_eighth_error`, `Computability.HasBPOddP.of_manyOneReducible`.
- **Witness**: `Computability.exists_hasBPOddP_witness`.

## References

* Christian Ikenmeyer, Igor Pak, Greta Panova, *Positivity of the Symmetric Group Characters Is
  as Hard as the Polynomial Time Hierarchy*, arXiv:2207.05423 (2023) (source licensed under CC
  BY 4.0).
-/

public section

namespace Computability

/-! ### Section 1: The $\mathrm{BP}\cdot\oplus\mathrm{P}$ Operator -/

section Definition

/-- Randomized parity complexity operator $\mathrm{BP}\cdot\oplus\mathrm{P}_{e_\alpha}$: for every
error polynomial `e : Polynomial ℕ`, there exist a randomness-length polynomial `r : Polynomial ℕ`
and a `#P` counting function `f : α × List Bool → ℕ` such that for every `x : α`, at most a
$2^{-e(|e_\alpha(x)|)}$ fraction of length-$r(|e_\alpha(x)|)$ binary random strings give the wrong
parity of `f (x, u)`. -/
def HasBPOddP {α αΓ : Type} (ea : α → List αΓ) (L : Set α) : Prop :=
  ∀ e : Polynomial ℕ, ∃ (r : Polynomial ℕ) (f : α × List Bool → ℕ),
    InExactSharpP (encodeProdList ea id) f ∧
    ∀ x : α,
      let R := r.eval (ea x).length
      let E := e.eval (ea x).length
      (x ∈ L → 2 ^ E * Nat.card {u : List Bool // u.length = R ∧ Even (f (x, u))} ≤ 2 ^ R) ∧
      (x ∉ L → 2 ^ E * Nat.card {u : List Bool // u.length = R ∧ Odd (f (x, u))} ≤ 2 ^ R)

/-- Definitional unfolding of `HasBPOddP`. -/
lemma hasBPOddP_def {α αΓ : Type} (ea : α → List αΓ) (L : Set α) :
    HasBPOddP ea L =
      (∀ e : Polynomial ℕ, ∃ (r : Polynomial ℕ) (f : α × List Bool → ℕ),
        InExactSharpP (encodeProdList ea id) f ∧
        ∀ x : α,
          let R := r.eval (ea x).length
          let E := e.eval (ea x).length
          (x ∈ L → 2 ^ E * Nat.card {u : List Bool // u.length = R ∧ Even (f (x, u))} ≤ 2 ^ R) ∧
          (x ∉ L → 2 ^ E * Nat.card {u : List Bool // u.length = R ∧ Odd (f (x, u))} ≤ 2 ^ R)) := by
  rfl

/-- Characterization of `HasBPOddP`. -/
@[simp, grind =] lemma hasBPOddP_iff {α αΓ : Type} {ea : α → List αΓ} {L : Set α} :
    HasBPOddP ea L ↔
      ∀ e : Polynomial ℕ, ∃ (r : Polynomial ℕ) (f : α × List Bool → ℕ),
        InExactSharpP (encodeProdList ea id) f ∧
        ∀ x : α,
          let R := r.eval (ea x).length
          let E := e.eval (ea x).length
          (x ∈ L → 2 ^ E * Nat.card {u : List Bool // u.length = R ∧ Even (f (x, u))} ≤ 2 ^ R) ∧
          (x ∉ L → 2 ^ E * Nat.card {u : List Bool // u.length = R ∧ Odd (f (x, u))} ≤ 2 ^ R) := by
  exact Iff.rfl

end Definition

/-! ### Section 2: Internal Polynomial-Time, `#P`, and Counting Helpers -/

section Helpers

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma finite_of_polyTime {f : α → β} (hf : ComputableInPolyTime ea eb f) : Finite αΓ := by
  rcases computableInPolyTime_iff.mp hf with ⟨M⟩
  let _ := M.tm.Γk₀Fin; exact Finite.of_equiv _ M.inputAlphabet

private lemma finite_fst_of_polyTime_prod {f : α × β → Bool}
    (hf : ComputableInPolyTime (encodeProdList ea eb) encodeBool f) : Finite αΓ := by
  have _ : Finite (αΓ ⊕ βΓ) := finite_of_polyTime hf
  exact Finite.of_injective (Sum.inl : αΓ → αΓ ⊕ βΓ) Sum.inl_injective

private lemma finite_of_inSharpP {f : α → ℕ} (hf : InExactSharpP ea f) : Finite αΓ := by
  rcases inExactSharpP_iff.mp hf with ⟨_, _, hVP, _⟩; exact finite_fst_of_polyTime_prod hVP

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma pslice {w : α → List Bool} {start len : α → ℕ}
    (hw : ComputableInPolyTime ea (id : List Bool → List Bool) w)
    (hstart : ComputableInPolyTime ea unaryUnit start)
    (hlen : ComputableInPolyTime ea unaryUnit len) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ ((w x).drop (start x)).take (len x)) := by
  have _ : Finite αΓ := finite_of_polyTime hw
  have hrem := psub (hw.comp (computableInPolyTime_length (id : List Bool → List Bool))) hstart
  have hmin : ComputableInPolyTime ea unaryUnit (fun x ↦ min (len x) ((w x).length - start x)) :=
    (ComputableInPolyTime.ite (ple hlen hrem) hlen hrem).of_eq fun x ↦ by
      by_cases h : len x ≤ (w x).length - start x
      · simp [h]
      · simp [h, min_eq_right (Nat.le_of_not_le h)]
  refine (hmin.build_bool_list
    (pgetD (pfst.comp hw) (padd (pfst.comp hstart) psnd))).of_eq fun x ↦ ?_
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [List.length_map, List.length_range, lt_min_iff] at hi
  simp [List.getElem_take, List.getElem_drop, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show start x + i < (w x).length by omega)]

private lemma nat_card_fixed_eq_finset_card_prop (n : ℕ) (P : List Bool → Prop)
    [DecidablePred fun v : Fin n → Bool ↦ P (List.ofFn v)] :
    Nat.card {w : List Bool // w.length = n ∧ P w} =
      (Finset.univ.filter fun v : Fin n → Bool ↦ P (List.ofFn v)).card := by
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_congr
    { toFun := fun ⟨w, hw, hP⟩ ↦ ⟨fun i ↦ w[i.val]'(hw.symm ▸ i.isLt), by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hof : List.ofFn (fun i : Fin n ↦ w[i.val]'(hw.symm ▸ i.isLt)) = w :=
          List.ext_getElem (by simp [hw]) fun i hi _ ↦ by simp
        rwa [hof]⟩
      invFun := fun ⟨v, hv⟩ ↦ ⟨List.ofFn v, List.length_ofFn, by
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hv⟩
      left_inv := fun ⟨w, hw, _⟩ ↦
        Subtype.ext (List.ext_getElem (by simp [hw]) fun i hi _ ↦ by simp)
      right_inv := fun ⟨v, _⟩ ↦ Subtype.ext (funext fun i ↦ by simp) }

private lemma inSharpP_prod_range_of_le {f : α × ℕ → ℕ} {tFn : α → ℕ} (tPoly : Polynomial ℕ)
    (hf : InExactSharpP (encodeProdList ea unaryUnit) f)
    (htFn : ComputableInPolyTime ea unaryUnit tFn)
    (htle : ∀ x, tFn x ≤ tPoly.eval (ea x).length) :
    InExactSharpP ea (fun x ↦ ∏ i ∈ Finset.range (tFn x), f (x, i)) := by
  have _ : Finite αΓ := finite_of_polyTime htFn
  have hlt : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool
      (fun p : α × ℕ ↦ decide (p.2 < tFn p.1)) := plt psnd (pfst.comp htFn)
  have hmasked : InExactSharpP (encodeProdList ea unaryUnit)
      (fun p : α × ℕ ↦ if p.2 < tFn p.1 then f p else 1) :=
    (((inSharpP_indicator hlt).mul hf).add (inSharpP_indicator hlt.not)).of_eq fun p ↦ by
      by_cases h : p.2 < tFn p.1 <;> simp [h]
  refine (hmasked.prod_range tPoly).of_eq fun x ↦ ?_
  rw [← Finset.prod_subset (Finset.range_mono (htle x)) fun i _ hi ↦ by
    simp only [Finset.mem_range] at hi; simp [hi]]
  exact Finset.prod_congr rfl fun i hi ↦ by simp [Finset.mem_range.mp hi]

private lemma inSharpP_sum_bits_of_le {f : α × List Bool → ℕ} {mFn : α → ℕ} (mPoly : Polynomial ℕ)
    (hf : InExactSharpP (encodeProdList ea id) f)
    (hmFn : ComputableInPolyTime ea unaryUnit mFn)
    (hmle : ∀ x, mFn x ≤ mPoly.eval (ea x).length) :
    InExactSharpP ea (fun x ↦ ∑ w : Fin (mFn x) → Bool, f (x, List.ofFn w)) := by
  have _ : Finite αΓ := finite_of_polyTime hmFn
  let enc := encodeProdList ea (id : List Bool → List Bool)
  have hlenW : ComputableInPolyTime enc unaryUnit (fun p : α × List Bool ↦ p.2.length) :=
    psnd.comp (computableInPolyTime_length (id : List Bool → List Bool))
  have htail : ComputableInPolyTime enc encodeBool
      (fun p : α × List Bool ↦ (List.range p.2.length).all fun j ↦
        decide (j < mFn p.1) || !(p.2.getD j false)) :=
    hlenW.forall_lt ((plt psnd (pfst.comp (pfst.comp hmFn))).or (pgetD (pfst.comp psnd) psnd).not)
  have hpref : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : α × List Bool ↦ p.2.take (mFn p.1)) :=
    (pslice psnd (pconst 0) (pfst.comp hmFn)).of_eq fun p ↦ by simp
  have hinner : InExactSharpP enc
      (fun p : α × List Bool ↦
        (if ((List.range p.2.length).all fun j ↦
            decide (j < mFn p.1) || !(p.2.getD j false)) = true then 1 else 0) *
          f (p.1, p.2.take (mFn p.1))) :=
    (inSharpP_indicator htail).mul (hf.comp (pfst.prodMk hpref))
  refine (hinner.sum_bits mPoly).of_eq fun x ↦ ?_
  dsimp only
  set m := mFn x; set M := mPoly.eval (ea x).length
  have hmM : m ≤ M := hmle x
  let pad : (Fin m → Bool) → (Fin M → Bool) :=
      fun w i ↦ if h : i.val < m then w ⟨i.val, h⟩ else false
  have hpad_inj : Function.Injective pad := fun w₁ w₂ h ↦ funext fun i ↦ by
    have hi := congrFun h ⟨i.val, lt_of_lt_of_le i.isLt hmM⟩; simpa [pad, i.isLt] using hi
  have htake : ∀ w : Fin m → Bool, (List.ofFn (pad w)).take m = List.ofFn w := fun w ↦
    List.ext_getElem (by simp [hmM]) fun i hi _ ↦ by
      simp only [List.length_take, List.length_ofFn, min_eq_left hmM] at hi; simp [pad, hi]
  have hsupp : ∀ z : Fin M → Bool, z ∉ Finset.univ.image pad →
      (if ((List.range (List.ofFn z).length).all fun j ↦
          decide (j < m) || !((List.ofFn z).getD j false)) = true then 1 else 0) *
        f (x, (List.ofFn z).take m) = 0 := fun z hz ↦ by
    have hnot : ¬ ((List.range (List.ofFn z).length).all fun j ↦
        decide (j < m) || !((List.ofFn z).getD j false)) = true := by
      intro hall
      simp only [List.length_ofFn, List.all_eq_true, List.mem_range, Bool.or_eq_true,
        decide_eq_true_eq, Bool.not_eq_true'] at hall
      refine hz (Finset.mem_image.mpr ⟨fun i ↦ z ⟨i.val, lt_of_lt_of_le i.isLt hmM⟩,
        Finset.mem_univ _, funext fun i ↦ ?_⟩)
      by_cases hi : i.val < m
      · simp [pad, hi]
      · simp only [pad, hi, ↓reduceDIte]
        rcases hall i.val i.isLt with hlt | hfalse
        · exact (hi hlt).elim
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [i.isLt])] at hfalse
          simpa using hfalse.symm
    rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim, zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ _) (fun z _ hz ↦ hsupp z hz),
    Finset.sum_image (fun _ _ _ _ h ↦ hpad_inj h)]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hall : ((List.range (List.ofFn (pad w)).length).all fun j ↦
      decide (j < m) || !((List.ofFn (pad w)).getD j false)) = true := by
    simp only [List.length_ofFn, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      decide_eq_true_eq, Bool.not_eq_true']
    intro j hj; by_cases hjm : j < m
    · exact Or.inl hjm
    · right; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hj])]
      simp [pad, hjm]
  simp only [hall, ↓reduceIte, one_mul, htake w]

private lemma odd_sum_iff_odd_card_filter {ι : Type*} (s : Finset ι)
    (f : ι → ℕ) (P : ι → Prop) [DecidablePred P] (hP : ∀ a ∈ s, Odd (f a) ↔ P a) :
    Odd (∑ a ∈ s, f a) ↔ Odd (s.filter P).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.filter_insert]
    have ih' := ih fun b hb ↦ hP b (Finset.mem_insert_of_mem hb)
    have haP := hP a (Finset.mem_insert_self a s)
    by_cases hPa : P a
    · have hfa : Odd (f a) := haP.mpr hPa
      have hni : a ∉ s.filter P := by simp [ha]
      simp only [hPa, ↓reduceIte, Finset.card_insert_of_notMem hni, Nat.odd_add,
        ← Nat.not_odd_iff_even]
      have h1 : Odd (1 : ℕ) := odd_one; tauto
    · have hfa : ¬ Odd (f a) := mt haP.mp hPa
      simp only [hPa, ↓reduceIte, Nat.odd_add, ← Nat.not_odd_iff_even]; tauto

private lemma odd_prod_iff {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    Odd (∏ a ∈ s, f a) ↔ ∀ a ∈ s, Odd (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.odd_mul, ih, Finset.forall_mem_insert]

private def listAffineHashEval (U : List Bool) (base k m : ℕ) (w : List Bool) : Bool :=
  (List.range k).all fun i ↦
    decide (((List.range m).filter fun c ↦
      U.getD (base + i * (m + 1) + c) false && w.getD c false).length % 2 = 1) ==
    U.getD (base + i * (m + 1) + m) false

private lemma plistAffineHashEval {U w : α → List Bool} {base k m : α → ℕ}
    (hU : ComputableInPolyTime ea (id : List Bool → List Bool) U)
    (hbase : ComputableInPolyTime ea unaryUnit base)
    (hk : ComputableInPolyTime ea unaryUnit k)
    (hm : ComputableInPolyTime ea unaryUnit m)
    (hw : ComputableInPolyTime ea (id : List Bool → List Bool) w) :
    ComputableInPolyTime ea encodeBool
      (fun x ↦ listAffineHashEval (U x) (base x) (k x) (m x) (w x)) := by
  have _ : Finite αΓ := finite_of_polyTime hU
  let encI := encodeProdList ea unaryUnit
  have hrowBase : ComputableInPolyTime encI unaryUnit
      (fun p : α × ℕ ↦ base p.1 + p.2 * (m p.1 + 1)) :=
    padd (pfst.comp hbase)
      (pmul psnd ((pfst.comp hm).comp computableInPolyTime_succ_unary))
  have hbitProd : ComputableInPolyTime (encodeProdList encI unaryUnit) encodeBool
      (fun q : (α × ℕ) × ℕ ↦
        (U q.1.1).getD (base q.1.1 + q.1.2 * (m q.1.1 + 1) + q.2) false &&
          (w q.1.1).getD q.2 false) :=
    (pgetD ((pfst.comp pfst).comp hU) (padd (pfst.comp hrowBase) psnd)).and
      (pgetD ((pfst.comp pfst).comp hw) psnd)
  have hdot : ComputableInPolyTime encI encodeBool
      (fun p : α × ℕ ↦
        decide (((List.range (m p.1)).filter fun c ↦
          (U p.1).getD (base p.1 + p.2 * (m p.1 + 1) + c) false &&
            (w p.1).getD c false).length % 2 = 1)) :=
    peq (pmod ((pfst.comp hm).count_lt hbitProd) (pconst 2)) (pconst 1)
  have hoff : ComputableInPolyTime encI encodeBool
      (fun p : α × ℕ ↦ (U p.1).getD (base p.1 + p.2 * (m p.1 + 1) + m p.1) false) :=
    pgetD (pfst.comp hU) (padd hrowBase (pfst.comp hm))
  exact hk.forall_lt (hdot.beq_bool hoff)

private def equivAddBits (a b : ℕ) : (Fin (a + b) → Bool) ≃ (Fin a → Bool) × (Fin b → Bool) where
  toFun z := (fun i ↦ z ⟨i.val, by omega⟩, fun j ↦ z ⟨a + j.val, by omega⟩)
  invFun p i := if h : i.val < a then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - a, by omega⟩
  left_inv z := funext fun i ↦ by
    by_cases h : i.val < a
    · simp [h]
    · simp only [h, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
  right_inv p := Prod.ext (funext fun i ↦ by simp [i.isLt]) (funext fun j ↦ by simp)

private lemma length_filter_range_eq_card (n : ℕ) (p : ℕ → Bool) :
    ((List.range n).filter p).length = (Finset.univ.filter fun i : Fin n ↦ p i.val =
        true).card := by
  have hmap : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  rw [← hmap, List.filter_map, List.length_map,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1; ext i; simp

private lemma take_ofFn_addBits {a b : ℕ} (W : Fin (a + b) → Bool) :
    (List.ofFn W).take a = List.ofFn (equivAddBits a b W).1 :=
  List.ext_getElem (by simp) fun _ hi _ ↦ by
    simp only [List.length_take, List.length_ofFn, min_eq_left (Nat.le_add_right a b)] at hi
    simp [equivAddBits]

private lemma drop_take_ofFn_addBits {a b : ℕ} (W : Fin (a + b) → Bool) :
    ((List.ofFn W).drop a).take b = List.ofFn (equivAddBits a b W).2 :=
  List.ext_getElem (by simp) fun _ hi _ ↦ by
    simp only [List.length_take, List.length_drop, List.length_ofFn,
      Nat.add_sub_cancel_left, min_self] at hi
    simp [equivAddBits]

private def equivMulBits (a b : ℕ) : (Fin (a * b) → Bool) ≃ (Fin a → Fin b → Bool) where
  toFun z i j := z ⟨i.val * b + j.val, by
    have := Nat.mul_le_mul_right b (Nat.succ_le_of_lt i.isLt)
    rw [Nat.add_one_mul] at this; omega⟩
  invFun f k :=
    have hb : 0 < b := Nat.pos_of_ne_zero fun h0 ↦ by have hk := k.isLt; simp [h0] at hk
    f ⟨k.val / b, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq k.isLt (mul_comm a b))⟩
      ⟨k.val % b, Nat.mod_lt k.val hb⟩
  left_inv z := funext fun k ↦ by
    have hb : 0 < b := Nat.pos_of_ne_zero fun h0 ↦ by have hk := k.isLt; simp [h0] at hk
    dsimp only; congr 1; apply Fin.ext; dsimp only
    rw [mul_comm]; exact Nat.div_add_mod k.val b
  right_inv f := funext fun i ↦ funext fun j ↦ by
    have hb : 0 < b := Nat.zero_lt_of_lt j.isLt
    have hd : (i.val * b + j.val) / b = i.val := by
      rw [mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    have hm : (i.val * b + j.val) % b = j.val := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    dsimp only; congr 1 <;> exact Fin.ext (by assumption)

private def equivRowBits (m : ℕ) : (Fin (m + 1) → Bool) ≃ (Fin m → Bool) × Bool where
  toFun v := (fun c ↦ v ⟨c.val, by omega⟩, v ⟨m, by omega⟩)
  invFun p j := if h : j.val < m then p.1 ⟨j.val, h⟩ else p.2
  left_inv v := funext fun j ↦ by
    by_cases h : j.val < m
    · simp [h]
    · simp only [h, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
  right_inv p := Prod.ext (funext fun c ↦ by simp [c.isLt]) (by simp)

private def unpackHashSpace (R_S m T : ℕ) :
    (Fin (R_S + (m + 1) * T * ((m + 1) * (m + 1))) → Bool) ≃
      (Fin R_S → Bool) ×
        (Fin (m + 1) → Fin T → Fin (m + 1) → (Fin m → Bool) × Bool) :=
  (equivAddBits R_S ((m + 1) * T * ((m + 1) * (m + 1)))).trans
    (Equiv.prodCongr (Equiv.refl _)
      ((equivMulBits ((m + 1) * T) ((m + 1) * (m + 1))).trans
        ((Equiv.arrowCongr (finProdFinEquiv.symm)
          ((equivMulBits (m + 1) (m + 1)).trans
            (Equiv.piCongrRight fun _ ↦ equivRowBits m))).trans
          (Equiv.curry (Fin (m + 1)) (Fin T) _))))

private lemma listAffineHashEval_unpack (R_S m T : ℕ) (hT : 0 < T)
    (z : Fin (R_S + (m + 1) * T * ((m + 1) * (m + 1))) → Bool)
    (idx : ℕ) (hidx : idx < (m + 1) * T) (w : Fin m → Bool) :
    let H := (unpackHashSpace R_S m T z).2
    let ℓ : Fin (m + 1) := ⟨idx / T, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hidx (mul_comm _ _))⟩
    let t : Fin T := ⟨idx % T, Nat.mod_lt idx hT⟩
    listAffineHashEval (List.ofFn z) (R_S + idx * ((m + 1) * (m + 1))) (ℓ.val + 1) m (List.ofFn w) =
      affineHashEval (ℓ.val + 1) m (fun i : Fin (ℓ.val + 1) ↦ H ℓ t ⟨i.val, by omega⟩) w := by
  intro H ℓ t
  apply Bool.eq_iff_iff.mpr
  simp only [listAffineHashEval, affineHashEval_def, List.all_eq_true, List.mem_range, beq_iff_eq,
    decide_eq_true_eq]
  have hdivmod : t.val + T * ℓ.val = idx := by
    dsimp only [ℓ, t]; rw [add_comm]; exact Nat.div_add_mod idx T
  have hget : ∀ (i : ℕ) (hi : i < ℓ.val + 1) (c : ℕ) (hc : c < m + 1),
      R_S + idx * ((m + 1) * (m + 1)) + i * (m + 1) + c <
        R_S + (m + 1) * T * ((m + 1) * (m + 1)) := fun i hi c hc ↦ by
    have h1 : i * (m + 1) + c < (m + 1) * (m + 1) := by
      have := Nat.mul_le_mul_right (m + 1) (show i + 1 ≤ m + 1 by omega)
      rw [Nat.add_one_mul] at this; omega
    have h2 : (idx + 1) * ((m + 1) * (m + 1)) ≤ (m + 1) * T * ((m + 1) * (m + 1)) :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hidx)
    rw [Nat.add_one_mul] at h2; omega
  have hrow_c : ∀ (i : Fin (ℓ.val + 1)) (c : Fin m),
      (List.ofFn z).getD (R_S + idx * ((m + 1) * (m + 1)) + i.val * (m + 1) + c.val) false =
        (H ℓ t ⟨i.val, by omega⟩).1 c := fun i c ↦ by
    have hlt := hget i.val i.isLt c.val (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hlt])]
    simp only [Option.getD_some, List.getElem_ofFn, H, unpackHashSpace, Equiv.trans_apply,
      Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, equivAddBits, equivMulBits,
      equivRowBits, Equiv.curry_apply, Equiv.coe_fn_mk]
    congr 1; apply Fin.ext; dsimp only [Equiv.arrowCongr]
    rw [Equiv.symm_symm]; simp only [finProdFinEquiv, Equiv.coe_fn_mk]; rw [hdivmod]; omega
  have hrow_b : ∀ i : Fin (ℓ.val + 1),
      (List.ofFn z).getD (R_S + idx * ((m + 1) * (m + 1)) + i.val * (m + 1) + m) false =
        (H ℓ t ⟨i.val, by omega⟩).2 := fun i ↦ by
    have hlt := hget i.val i.isLt m (Nat.lt_succ_self m)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hlt])]
    simp only [Option.getD_some, List.getElem_ofFn, H, unpackHashSpace, Equiv.trans_apply,
      Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, equivAddBits, equivMulBits,
      equivRowBits, Equiv.curry_apply, Equiv.coe_fn_mk]
    congr 1; apply Fin.ext; dsimp only [Equiv.arrowCongr]
    rw [Equiv.symm_symm]; simp only [finProdFinEquiv, Equiv.coe_fn_mk]; rw [hdivmod]; omega
  have hcnt : ∀ i : Fin (ℓ.val + 1),
      ((List.range m).filter fun c ↦
        (List.ofFn z).getD (R_S + idx * ((m + 1) * (m + 1)) + i.val * (m + 1) + c) false &&
          (List.ofFn w).getD c false).length =
        (Finset.univ.filter fun c : Fin m ↦ ((H ℓ t ⟨i.val, by omega⟩).1 c && w c) =
            true).card := by
    intro i; rw [length_filter_range_eq_card]; congr 1; ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hrow_c i c, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [c.isLt])]; simp
  constructor
  · intro hall i; have hi := hall i.val i.isLt
    rw [boolDot_def, ← hcnt i, ← hrow_b i]; exact hi
  · intro hall i hi; have hi' := hall ⟨i, hi⟩
    rw [boolDot_def] at hi'
    rw [hcnt ⟨i, hi⟩, hrow_b ⟨i, hi⟩]; exact hi'

private lemma pad_rows_isolation {k m : ℕ} (hk : k ≤ m + 1) (S : Finset (Fin m → Bool))
    (hiso : Fintype.card (Fin k → (Fin m → Bool) × Bool) ≤
      8 * (Finset.univ.filter fun h : Fin k → (Fin m → Bool) × Bool ↦
        (S.filter fun w ↦ affineHashEval k m h w = true).card = 1).card) :
    Fintype.card (Fin (m + 1) → (Fin m → Bool) × Bool) ≤
      8 * (Finset.univ.filter fun M : Fin (m + 1) → (Fin m → Bool) × Bool ↦
        (S.filter fun w ↦
          affineHashEval k m (fun i : Fin k ↦ M ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) w = true).card =
        1).card := by
  let R := (Fin m → Bool) × Bool
  let e : (Fin (m + 1) → R) ≃ (Fin k → R) × (Fin (m + 1 - k) → R) :=
    { toFun := fun M ↦
        (fun i ↦ M ⟨i.val, lt_of_lt_of_le i.isLt hk⟩, fun j ↦ M ⟨k + j.val, by omega⟩)
      invFun := fun p i ↦ if h : i.val < k then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - k, by omega⟩
      left_inv := fun M ↦ funext fun i ↦ by
        by_cases h : i.val < k
        · simp [h]
        · simp only [h, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
      right_inv := fun p ↦ Prod.ext (funext fun i ↦ by simp [i.isLt]) (funext fun j ↦ by simp) }
  have hgood : (Finset.univ.filter fun M : Fin (m + 1) → R ↦
      (S.filter fun w ↦
        affineHashEval k m (fun i : Fin k ↦ M ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) w =
            true).card = 1).card
      = (Finset.univ.filter fun h : Fin k → R ↦
          (S.filter fun w ↦ affineHashEval k m h w = true).card = 1).card *
        Fintype.card (Fin (m + 1 - k) → R) := by
    rw [← Finset.card_univ (α := Fin (m + 1 - k) → R), ← Finset.card_product]
    refine Finset.card_bij (fun M _ ↦ e M) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
    · intro M hM; simpa [e] using hM
    · intro p hp; refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      simpa [e] using hp
  rw [hgood, Fintype.card_congr e, Fintype.card_prod, ← mul_assoc]
  exact Nat.mul_le_mul_right _ hiso

private lemma bad_trials_exp_bound {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (hgood : Fintype.card α ≤ 8 * (Finset.univ.filter P).card) (E : ℕ) :
    2 ^ (E + 1) * (Finset.univ.filter fun f : Fin (6 * (E + 1)) → α ↦
      ∀ t, ¬ P (f t)).card ≤ Fintype.card (Fin (6 * (E + 1)) → α) := by
  set T := 6 * (E + 1)
  have hcompl : (Finset.univ.filter fun a : α ↦ ¬ P a).card + (Finset.univ.filter P).card =
      Fintype.card α := by
    rw [add_comm]; exact Finset.card_filter_add_card_filter_not P
  have hbad1 : 8 * (Finset.univ.filter fun a : α ↦ ¬ P a).card ≤ 7 * Fintype.card α := by omega
  have hpi : (Finset.univ.filter fun f : Fin T → α ↦ ∀ t, ¬ P (f t)).card =
      (Finset.univ.filter fun a : α ↦ ¬ P a).card ^ T := by
    have hset : (Finset.univ.filter fun f : Fin T → α ↦ ∀ t, ¬ P (f t)) =
        Fintype.piFinset fun _ : Fin T ↦ Finset.univ.filter fun a : α ↦ ¬ P a := by
      ext f; simp
    rw [hset, Fintype.card_piFinset_const]
  have hstep : 2 * 7 ^ 6 ≤ 8 ^ 6 := by decide
  have hexp : 2 ^ (E + 1) * 7 ^ T ≤ 8 ^ T := by
    calc 2 ^ (E + 1) * 7 ^ (6 * (E + 1))
        = (2 * 7 ^ 6) ^ (E + 1) := by rw [mul_pow, ← pow_mul]
      _ ≤ (8 ^ 6) ^ (E + 1) := Nat.pow_le_pow_left hstep _
      _ = 8 ^ (6 * (E + 1)) := by rw [← pow_mul]
  rw [hpi, Fintype.card_fun, Fintype.card_fin]
  have hmul : 8 ^ T * (2 ^ (E + 1) * (Finset.univ.filter fun a : α ↦ ¬ P a).card ^ T) ≤
      8 ^ T * Fintype.card α ^ T := by
    calc 8 ^ T * (2 ^ (E + 1) * (Finset.univ.filter fun a : α ↦ ¬ P a).card ^ T)
        = 2 ^ (E + 1) * (8 * (Finset.univ.filter fun a : α ↦ ¬ P a).card) ^ T := by
          rw [mul_pow]; ring
      _ ≤ 2 ^ (E + 1) * (7 * Fintype.card α) ^ T :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbad1 T)
      _ = (2 ^ (E + 1) * 7 ^ T) * Fintype.card α ^ T := by rw [mul_pow]; ring
      _ ≤ 8 ^ T * Fintype.card α ^ T := Nat.mul_le_mul_right _ hexp
  exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by decide : 0 < 8))

private lemma coord_filter_bound {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]
    (i₀ : ι) (Q : β → Prop) [DecidablePred Q] {c : ℕ}
    (hQ : c * (Finset.univ.filter Q).card ≤ Fintype.card β) :
    c * (Finset.univ.filter fun f : ι → β ↦ Q (f i₀)).card ≤ Fintype.card (ι → β) := by
  let e : (ι → β) ≃ β × ({i : ι // i ≠ i₀} → β) :=
    { toFun := fun f ↦ (f i₀, fun i ↦ f i.val)
      invFun := fun p i ↦ if h : i = i₀ then p.1 else p.2 ⟨i, h⟩
      left_inv := fun f ↦ funext fun i ↦ by by_cases h : i = i₀ <;> simp [h]
      right_inv := fun p ↦ Prod.ext (by simp) (funext fun i ↦ by simp [i.property]) }
  have hcard : (Finset.univ.filter fun f : ι → β ↦ Q (f i₀)).card =
      (Finset.univ.filter Q).card * Fintype.card ({i : ι // i ≠ i₀} → β) := by
    rw [← Finset.card_univ (α := {i : ι // i ≠ i₀} → β), ← Finset.card_product]
    refine Finset.card_bij (fun f _ ↦ e f) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
    · intro f hf; simpa [e] using hf
    · intro p hp; refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      simpa [e] using hp
  rw [hcard, Fintype.card_congr e, Fintype.card_prod, ← mul_assoc]
  exact Nat.mul_le_mul_right _ hQ

private lemma majority_bad_tuples_bound {β : Type*} [Fintype β] [DecidableEq β]
    (bad : Finset β) (M : ℕ) (hbad : 8 * bad.card ≤ Fintype.card β) :
    2 ^ (M + 2) * (Finset.univ.filter fun u : Fin (2 * M + 1) → β ↦
      M + 1 ≤ (Finset.univ.filter fun i ↦ u i ∈ bad).card).card ≤
      Fintype.card (Fin (2 * M + 1) → β) := by
  set T := 2 * M + 1
  let bigSets : Finset (Finset (Fin T)) :=
    Finset.univ.filter fun A : Finset (Fin T) ↦ M + 1 ≤ A.card
  let cover (A : Finset (Fin T)) : Finset (Fin T → β) :=
    Fintype.piFinset fun i : Fin T ↦ if i ∈ A then bad else Finset.univ
  have hsub : (Finset.univ.filter fun u : Fin T → β ↦
      M + 1 ≤ (Finset.univ.filter fun i ↦ u i ∈ bad).card) ⊆ bigSets.biUnion cover := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    refine Finset.mem_biUnion.mpr ⟨Finset.univ.filter fun i ↦ u i ∈ bad, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
    · simp only [cover, Fintype.mem_piFinset]
      intro i; by_cases hi : u i ∈ bad <;> simp [hi]
  have hA_bound : ∀ A ∈ bigSets, 8 ^ (M + 1) * (cover A).card ≤ Fintype.card β ^ T := by
    intro A hA
    have hAM : M + 1 ≤ A.card := (Finset.mem_filter.mp hA).2
    have hcov : (cover A).card = bad.card ^ A.card * Fintype.card β ^ Aᶜ.card := by
      rw [Fintype.card_piFinset]
      have hsplit := Finset.prod_mul_prod_compl A
        (fun i : Fin T ↦ (if i ∈ A then bad else Finset.univ).card)
      rw [← hsplit]
      congr 1
      · calc ∏ i ∈ A, (if i ∈ A then bad else Finset.univ).card
            = ∏ _i ∈ A, bad.card := Finset.prod_congr rfl fun i hi ↦ by simp [hi]
          _ = bad.card ^ A.card := by simp
      · calc ∏ i ∈ Aᶜ, (if i ∈ A then bad else Finset.univ).card
            = ∏ _i ∈ Aᶜ, Fintype.card β :=
              Finset.prod_congr rfl fun i hi ↦ by simp [Finset.mem_compl.mp hi]
          _ = Fintype.card β ^ Aᶜ.card := by simp
    have hble : bad.card ≤ Fintype.card β := Finset.card_le_univ bad
    have hAc : A.card + Aᶜ.card = T := by simp [Fintype.card_fin]
    have hpowA : bad.card ^ A.card = bad.card ^ (M + 1) * bad.card ^ (A.card - (M + 1)) := by
      rw [← pow_add, Nat.add_sub_of_le hAM]
    rw [hcov, hpowA]
    calc 8 ^ (M + 1) *
            (bad.card ^ (M + 1) * bad.card ^ (A.card - (M + 1)) * Fintype.card β ^ Aᶜ.card)
        = (8 * bad.card) ^ (M + 1) * bad.card ^ (A.card - (M + 1)) * Fintype.card β ^ Aᶜ.card := by
          rw [mul_pow]; ring
      _ ≤ Fintype.card β ^ (M + 1) * Fintype.card β ^ (A.card - (M + 1)) *
            Fintype.card β ^ Aᶜ.card :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_left hbad _)
            (Nat.pow_le_pow_left hble _))
      _ = Fintype.card β ^ T := by
          rw [← pow_add, ← pow_add, Nat.add_sub_of_le hAM, hAc]
  have hsum : 8 ^ (M + 1) * (Finset.univ.filter fun u : Fin T → β ↦
      M + 1 ≤ (Finset.univ.filter fun i ↦ u i ∈ bad).card).card ≤
      2 ^ T * Fintype.card β ^ T := by
    calc 8 ^ (M + 1) * (Finset.univ.filter fun u : Fin T → β ↦
            M + 1 ≤ (Finset.univ.filter fun i ↦ u i ∈ bad).card).card
        ≤ 8 ^ (M + 1) * (bigSets.biUnion cover).card :=
          Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
      _ ≤ 8 ^ (M + 1) * ∑ A ∈ bigSets, (cover A).card :=
          Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ A ∈ bigSets, 8 ^ (M + 1) * (cover A).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _A ∈ bigSets, Fintype.card β ^ T := Finset.sum_le_sum hA_bound
      _ = bigSets.card * Fintype.card β ^ T := by simp
      _ ≤ 2 ^ T * Fintype.card β ^ T := by
          refine Nat.mul_le_mul_right _ ?_
          calc bigSets.card ≤ (Finset.univ : Finset (Finset (Fin T))).card :=
                Finset.card_le_univ _
            _ = 2 ^ T := by simp [Fintype.card_finset, Fintype.card_fin]
  have h8 : 8 ^ (M + 1) = 2 ^ T * 2 ^ (M + 2) := by
    rw [show (8 : ℕ) = 2 ^ 3 by rfl, ← pow_mul, ← pow_add]; congr 1; omega
  rw [h8, mul_assoc] at hsum
  rw [Fintype.card_fun, Fintype.card_fin]
  exact Nat.le_of_mul_le_mul_left hsum (Nat.two_pow_pos T)

end Helpers

/-! ### Section 3: Closure Properties of `HasBPOddP` -/

section Closure

variable {α β αΓ βΓ : Type}

/-- Every exact $\oplus\mathrm{P}$ language (`x ∈ L ↔ Odd (f x)` for `f ∈ InExactSharpP ea`) belongs
to `HasBPOddP ea` with zero randomness (`r = 0`) and zero error. -/
theorem HasBPOddP.of_inOddP {ea : α → List αΓ} {L : Set α} {f : α → ℕ}
    (hf : InExactSharpP ea f) (hL : ∀ x, x ∈ L ↔ Odd (f x)) : HasBPOddP ea L := by
  have _ : Finite αΓ := finite_of_inSharpP hf
  intro e
  refine ⟨0, fun p ↦ f p.1, hf.comp pfst, fun x ↦ ?_⟩
  dsimp only; rw [Polynomial.eval_zero, pow_zero]
  constructor
  · intro hx
    have hodd : Odd (f x) := (hL x).mp hx
    have hempty : IsEmpty {u : List Bool // u.length = 0 ∧ Even (f x)} :=
      ⟨fun ⟨_, _, hev⟩ ↦ (Nat.not_odd_iff_even.mpr hev) hodd⟩
    rw [Nat.card_eq_zero.mpr (Or.inl hempty)]; simp
  · intro hx
    have hnodd : ¬ Odd (f x) := fun h ↦ hx ((hL x).mpr h)
    have hempty : IsEmpty {u : List Bool // u.length = 0 ∧ Odd (f x)} :=
      ⟨fun ⟨_, _, ho⟩ ↦ hnodd ho⟩
    rw [Nat.card_eq_zero.mpr (Or.inl hempty)]; simp

/-- Inclusion $\mathrm{P} \subseteq \mathrm{BP}\cdot\oplus\mathrm{P}$: every language in `InP ea`
belongs to `HasBPOddP ea`. -/
theorem HasBPOddP.of_inP {ea : α → List αΓ} {L : Set α} (hL : InP ea L) : HasBPOddP ea L := by
  rcases inP_iff.mp hL with ⟨d, hdL, hdP⟩
  refine HasBPOddP.of_inOddP (inSharpP_indicator hdP) fun x ↦ ?_
  rw [hdL x]; cases d x <;> simp

/-- Complement closure of $\mathrm{BP}\cdot\oplus\mathrm{P}$: if `L` lies in `HasBPOddP ea`, then
so does `Lᶜ`. -/
theorem HasBPOddP.compl {ea : α → List αΓ} {L : Set α} (hL : HasBPOddP ea L) :
    HasBPOddP ea Lᶜ := by
  intro e
  rcases hL e with ⟨r, f, hf, hbound⟩
  have _ : Finite (αΓ ⊕ Bool) := finite_of_inSharpP hf
  refine ⟨r, fun p ↦ f p + 1, hf.add (InExactSharpP.const _ 1), fun x ↦ ?_⟩
  rcases hbound x with ⟨hmem, hnmem⟩
  dsimp only at hmem hnmem ⊢
  constructor
  · intro hx
    have heq : Nat.card {u : List Bool // u.length = r.eval (ea x).length ∧ Even (f (x, u) + 1)} =
        Nat.card {u : List Bool // u.length = r.eval (ea x).length ∧ Odd (f (x, u))} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ by
        simp [Nat.even_add_one, Nat.not_even_iff_odd])
    rw [heq]; exact hnmem hx
  · intro hx
    have hmemx : x ∈ L := by simpa using hx
    have heq : Nat.card {u : List Bool // u.length = r.eval (ea x).length ∧ Odd (f (x, u) + 1)} =
        Nat.card {u : List Bool // u.length = r.eval (ea x).length ∧ Even (f (x, u))} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ by
        simp [Nat.odd_add, Nat.not_odd_iff_even])
    rw [heq]; exact hmem hmemx

/-- Existential quantifier elimination for $\mathrm{BP}\cdot\oplus\mathrm{P}$ via the
Valiant--Vazirani isolation theorem: if `S ⊆ α × List Bool` lies in `HasBPOddP` and `L` is the
projection `x ∈ L ↔ ∃ w, w.length = q(|ea x|) ∧ (x, w) ∈ S`, then `L` lies in `HasBPOddP ea`. -/
theorem HasBPOddP.exists_bits {ea : α → List αΓ} {q : Polynomial ℕ}
    {S : Set (α × List Bool)} {L : Set α}
    (hS : HasBPOddP (encodeProdList ea id) S)
    (hL : ∀ x, x ∈ L ↔ ∃ w : List Bool, w.length = q.eval (ea x).length ∧ (x, w) ∈ S) :
    HasBPOddP ea L := by
  classical
  intro e
  let eS : Polynomial ℕ := q + e + Polynomial.C 1
  rcases hS eS with ⟨rS, fS, hfS, hSbound⟩
  have _ : Finite ((αΓ ⊕ Bool) ⊕ Bool) := finite_of_inSharpP hfS
  have _ : Finite (αΓ ⊕ Bool) :=
    Finite.of_injective (Sum.inl : (αΓ ⊕ Bool) → (αΓ ⊕ Bool) ⊕ Bool) Sum.inl_injective
  have _ : Finite αΓ := Finite.of_injective (Sum.inl : αΓ → αΓ ⊕ Bool) Sum.inl_injective
  let rBase : Polynomial ℕ := rS.comp (Polynomial.X + q)
  let tPoly : Polynomial ℕ := Polynomial.C 6 * (e + Polynomial.C 1)
  let slotsPoly : Polynomial ℕ := (q + Polynomial.C 1) * tPoly
  let widthPoly : Polynomial ℕ := (q + Polynomial.C 1) * (q + Polynomial.C 1)
  let rTot : Polynomial ℕ := rBase + slotsPoly * widthPoly
  let encXU := encodeProdList ea (id : List Bool → List Bool)
  let encXUI := encodeProdList encXU unaryUnit
  let encXUIW := encodeProdList encXUI (id : List Bool → List Bool)
  have hpoly_w : ∀ P : Polynomial ℕ, ComputableInPolyTime encXUIW unaryUnit
      (fun p : ((α × List Bool) × ℕ) × List Bool ↦ P.eval (ea p.1.1.1).length) := fun P ↦
    ((pfst.comp pfst).comp pfst).comp (computableInPolyTime_evalPoly_unary ea P)
  have hbase_w := padd (hpoly_w rBase) (pmul (pfst.comp psnd) (hpoly_w widthPoly))
  have hk_w := (pdiv (pfst.comp psnd) (hpoly_w tPoly)).comp computableInPolyTime_succ_unary
  have hhash := plistAffineHashEval ((pfst.comp pfst).comp psnd) hbase_w hk_w (hpoly_w q) psnd
  have hu_w : ComputableInPolyTime encXUIW (id : List Bool → List Bool)
      (fun p : ((α × List Bool) × ℕ) × List Bool ↦
        p.1.1.2.take (rBase.eval (ea p.1.1.1).length)) :=
    (pslice ((pfst.comp pfst).comp psnd) (pconst 0) (hpoly_w rBase)).of_eq fun _ ↦ by simp
  have hfS_w := hfS.comp ((((pfst.comp pfst).comp pfst).prodMk psnd).prodMk hu_w)
  let g : (α × List Bool) × ℕ → ℕ := fun p ↦
    ∑ w : Fin (q.eval (ea p.1.1).length) → Bool,
      (if listAffineHashEval p.1.2
          (rBase.eval (ea p.1.1).length + p.2 * widthPoly.eval (ea p.1.1).length)
          (p.2 / tPoly.eval (ea p.1.1).length + 1) (q.eval (ea p.1.1).length) (List.ofFn w) = true
        then 1 else 0) * fS ((p.1.1, List.ofFn w), p.1.2.take (rBase.eval (ea p.1.1).length))
  have hg : InExactSharpP encXUI g :=
    inSharpP_sum_bits_of_le q ((inSharpP_indicator hhash).mul hfS_w)
      ((pfst.comp pfst).comp (computableInPolyTime_evalPoly_unary ea q))
      fun p ↦ q.monotone_eval_nat (by simp; omega)
  let F : α × List Bool → ℕ := fun p ↦
    1 + ∏ idx ∈ Finset.range (slotsPoly.eval (ea p.1).length), (1 + g (p, idx))
  have hF : InExactSharpP encXU F :=
    (InExactSharpP.const encXU 1).add
      (inSharpP_prod_range_of_le slotsPoly ((InExactSharpP.const encXUI 1).add hg)
        (pfst.comp (computableInPolyTime_evalPoly_unary ea slotsPoly))
        fun p ↦ slotsPoly.monotone_eval_nat (by simp [encXU]))
  refine ⟨rTot, F, hF, fun x ↦ ?_⟩
  dsimp only
  set n := (ea x).length; set m := q.eval n; set E := e.eval n
  set R_S := rBase.eval n; set T := tPoly.eval n; set R := rTot.eval n
  have hT_eq : T = 6 * (E + 1) := by simp [T, tPoly, E]
  have hT_pos : 0 < T := by omega
  have hslots : slotsPoly.eval n = (m + 1) * T := by simp [slotsPoly, m, T]
  have hwidth : widthPoly.eval n = (m + 1) * (m + 1) := by simp [widthPoly, m]
  have hR_eq : R = R_S + (m + 1) * T * ((m + 1) * (m + 1)) := by
    simp [R, rTot, R_S, hslots, hwidth]
  -- Bound bad `u : Fin R_S → Bool` via union bound over `w : Fin m → Bool`
  let badU : Finset (Fin R_S → Bool) := Finset.univ.filter fun u : Fin R_S → Bool ↦
    ∃ w : Fin m → Bool,
      ((x, List.ofFn w) ∈ S ∧ Even (fS ((x, List.ofFn w), List.ofFn u))) ∨
      ((x, List.ofFn w) ∉ S ∧ Odd (fS ((x, List.ofFn w), List.ofFn u)))
  have hbadU : 2 ^ (E + 1) * badU.card ≤ 2 ^ R_S := by
    let badW (w : Fin m → Bool) : Finset (Fin R_S → Bool) := Finset.univ.filter fun u ↦
      ((x, List.ofFn w) ∈ S ∧ Even (fS ((x, List.ofFn w), List.ofFn u))) ∨
      ((x, List.ofFn w) ∉ S ∧ Odd (fS ((x, List.ofFn w), List.ofFn u)))
    have hsub : badU ⊆ Finset.univ.biUnion badW := by
      intro u hu; rcases (Finset.mem_filter.mp hu).2 with ⟨w, hw⟩
      exact Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ w, by simp [badW, hw]⟩
    have hw_bound : ∀ w : Fin m → Bool, 2 ^ (m + (E + 1)) * (badW w).card ≤ 2 ^ R_S := by
      intro w
      have hlen : (encodeProdList ea id (x, List.ofFn w)).length = n + m := by simp [n, m]
      have hRS_w' : rS.eval (encodeProdList ea id (x, List.ofFn w)).length = R_S := by
        rw [hlen]; simp [R_S, rBase, n, m]
      have heS_ge : m + (E + 1) ≤ eS.eval (encodeProdList ea id (x, List.ofFn w)).length := by
        rw [hlen]
        have hm1 : eS.eval n ≤ eS.eval (n + m) := eS.monotone_eval_nat (Nat.le_add_right n m)
        simpa [eS, m, E, add_assoc] using hm1
      rcases hSbound (x, List.ofFn w) with ⟨hmem, hnmem⟩
      rw [hRS_w'] at hmem hnmem
      have hpow_le :
          2 ^ (m + (E + 1)) ≤ 2 ^ eS.eval (encodeProdList ea id (x, List.ofFn w)).length :=
        Nat.pow_le_pow_right (by decide : 0 < 2) heS_ge
      by_cases hxw : (x, List.ofFn w) ∈ S
      · have hfilt : (badW w).card =
            Nat.card {u : List Bool // u.length = R_S ∧ Even (fS ((x, List.ofFn w), u))} := by
          rw [nat_card_fixed_eq_finset_card_prop]; congr 1; ext u; simp [badW, hxw]
        rw [hfilt]; exact (Nat.mul_le_mul_right _ hpow_le).trans (hmem hxw)
      · have hfilt : (badW w).card =
            Nat.card {u : List Bool // u.length = R_S ∧ Odd (fS ((x, List.ofFn w), u))} := by
          rw [nat_card_fixed_eq_finset_card_prop]; congr 1; ext u; simp [badW, hxw]
        rw [hfilt]; exact (Nat.mul_le_mul_right _ hpow_le).trans (hnmem hxw)
    have hmul : 2 ^ m * (2 ^ (E + 1) * badU.card) ≤ 2 ^ m * 2 ^ R_S := by
      calc 2 ^ m * (2 ^ (E + 1) * badU.card)
          = 2 ^ (m + (E + 1)) * badU.card := by rw [← mul_assoc, ← pow_add]
        _ ≤ 2 ^ (m + (E + 1)) * (Finset.univ.biUnion badW).card :=
            Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
        _ ≤ 2 ^ (m + (E + 1)) * ∑ w : Fin m → Bool, (badW w).card :=
            Nat.mul_le_mul_left _ Finset.card_biUnion_le
        _ = ∑ w : Fin m → Bool, 2 ^ (m + (E + 1)) * (badW w).card := Finset.mul_sum _ _ _
        _ ≤ ∑ _w : Fin m → Bool, 2 ^ R_S := Finset.sum_le_sum fun w _ ↦ hw_bound w
        _ = 2 ^ m * 2 ^ R_S := by simp
    exact Nat.le_of_mul_le_mul_left hmul (Nat.two_pow_pos m)
  -- Parity of `g` when `u ∉ badU`
  let Sx : Finset (Fin m → Bool) := Finset.univ.filter fun w : Fin m → Bool ↦ (x, List.ofFn w) ∈ S
  let R' := R_S + (m + 1) * T * ((m + 1) * (m + 1))
  let unpack := unpackHashSpace R_S m T
  have hg_parity : ∀ (z : Fin R' → Bool) (idx : ℕ) (hidx : idx < (m + 1) * T),
      (unpack z).1 ∉ badU →
      (Odd (g ((x, List.ofFn z), idx)) ↔
        Odd (Sx.filter fun w : Fin m → Bool ↦
          affineHashEval (idx / T + 1) m
            (fun i : Fin (idx / T + 1) ↦
              (unpack z).2 ⟨idx / T, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hidx (mul_comm _ _))⟩
                ⟨idx % T, Nat.mod_lt idx hT_pos⟩ ⟨i.val, by
                  have := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hidx (mul_comm _ _)); omega⟩)
            w = true).card) := by
    intro z idx hidx hgood
    have hgood' : ∀ w : Fin m → Bool,
        Odd (fS ((x, List.ofFn w), List.ofFn (unpack z).1)) ↔ (x, List.ofFn w) ∈ S := by
      intro w
      have hnot :
          ¬ (((x, List.ofFn w) ∈ S ∧ Even (fS ((x, List.ofFn w), List.ofFn (unpack z).1))) ∨
            ((x, List.ofFn w) ∉ S ∧ Odd (fS ((x, List.ofFn w), List.ofFn (unpack z).1)))) := by
        intro hbad; exact hgood (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨w, hbad⟩⟩)
      constructor
      · intro hodd; by_contra hnm; exact hnot (Or.inr ⟨hnm, hodd⟩)
      · intro hm; by_contra hno
        exact hnot (Or.inl ⟨hm, Nat.not_odd_iff_even.mp hno⟩)
    have htake : (List.ofFn z).take R_S = List.ofFn (unpack z).1 :=
      List.ext_getElem (by simp [R']) fun i hi _ ↦ by
        simp only [List.length_take, List.length_ofFn] at hi
        simp [unpack, unpackHashSpace, equivAddBits]
    dsimp only [g]
    rw [show q.eval (ea x).length = m from rfl, show rBase.eval (ea x).length = R_S from rfl,
      show tPoly.eval (ea x).length = T from rfl, hwidth, htake]
    let ℓ : Fin (m + 1) := ⟨idx / T, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hidx (mul_comm _ _))⟩
    let t : Fin T := ⟨idx % T, Nat.mod_lt idx hT_pos⟩
    let h_idx : Fin (ℓ.val + 1) → (Fin m → Bool) × Bool :=
      fun i ↦ (unpack z).2 ℓ t ⟨i.val, by omega⟩
    have heval : ∀ w : Fin m → Bool,
        listAffineHashEval (List.ofFn z) (R_S + idx * ((m + 1) * (m + 1))) (ℓ.val + 1) m
          (List.ofFn w) = affineHashEval (ℓ.val + 1) m h_idx w := fun w ↦
      listAffineHashEval_unpack R_S m T hT_pos z idx hidx w
    rw [odd_sum_iff_odd_card_filter Finset.univ _
      (fun w : Fin m → Bool ↦ (x, List.ofFn w) ∈ S ∧ affineHashEval (ℓ.val + 1) m h_idx w = true)]
    · have hfilt : (Finset.univ.filter fun w : Fin m → Bool ↦
          (x, List.ofFn w) ∈ S ∧ affineHashEval (ℓ.val + 1) m h_idx w = true) =
          Sx.filter fun w : Fin m → Bool ↦ affineHashEval (ℓ.val + 1) m h_idx w = true := by
        ext w; simp [Sx]
      rw [hfilt]
    · intro w _
      rw [heval w, Nat.odd_mul, hgood' w]
      cases affineHashEval (ℓ.val + 1) m h_idx w <;> simp
  -- Convert `Nat.card` on length `R` to `Finset.card` on `Fin R' → Bool`
  have hcard_eq : ∀ P : List Bool → Prop,
      [DecidablePred fun z : Fin R' → Bool ↦ P (List.ofFn z)] →
      Nat.card {u : List Bool // u.length = R ∧ P u} =
        (Finset.univ.filter fun z : Fin R' → Bool ↦ P (List.ofFn z)).card := fun P _ ↦ by
    rw [hR_eq]; exact nat_card_fixed_eq_finset_card_prop R' P
  let HType := Fin (m + 1) → Fin T → Fin (m + 1) → (Fin m → Bool) × Bool
  have hcardH : 2 ^ R_S * Fintype.card HType = 2 ^ R := by
    have h1 : Fintype.card (Fin R' → Bool) = 2 ^ R_S * Fintype.card HType := by
      rw [Fintype.card_congr unpack, Fintype.card_prod,
        show Fintype.card (Fin R_S → Bool) = 2 ^ R_S by simp]
    rw [← h1, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hR_eq]
  constructor
  · -- Case `x ∈ L`: `Sx` is nonempty, so some level `ℓ*` isolates with prob ≥ 1/8
    intro hx
    have hSx_ne : Sx.Nonempty := by
      rcases (hL x).mp hx with ⟨w, hw, hxw⟩
      refine ⟨fun i ↦ w[i.val]'(hw.symm ▸ i.isLt), ?_⟩
      simp only [Sx, Finset.mem_filter, Finset.mem_univ, true_and]
      have hof : List.ofFn (fun i : Fin m ↦ w[i.val]'(hw.symm ▸ i.isLt)) = w :=
        List.ext_getElem (by simp [hw, m, n]) fun i hi _ ↦ by simp
      rwa [hof]
    rcases valiantVazirani_isolation_exists m Sx hSx_ne with ⟨k, hk1, hkm, hiso⟩
    let ℓ0 : Fin (m + 1) := ⟨k - 1, by omega⟩
    have hk_eq : ℓ0.val + 1 = k := by dsimp [ℓ0]; omega
    let isoPred : (Fin (m + 1) → (Fin m → Bool) × Bool) → Prop := fun M ↦
      (Sx.filter fun w ↦
        affineHashEval (ℓ0.val + 1) m
          (fun i : Fin (ℓ0.val + 1) ↦ M ⟨i.val, by omega⟩) w = true).card = 1
    have hiso_pad : Fintype.card (Fin (m + 1) → (Fin m → Bool) × Bool) ≤
        8 * (Finset.univ.filter isoPred).card := by
      have hgen : ∀ k' (hk' : k' ≤ m + 1), k' = k →
          Fintype.card (Fin (m + 1) → (Fin m → Bool) × Bool) ≤
            8 * (Finset.univ.filter fun M : Fin (m + 1) → (Fin m → Bool) × Bool ↦
              (Sx.filter fun w ↦
                affineHashEval k' m
                  (fun i : Fin k' ↦ M ⟨i.val, lt_of_lt_of_le i.isLt hk'⟩) w = true).card =
                      1).card := by
        rintro _ _ rfl; exact pad_rows_isolation hkm Sx hiso
      exact hgen (ℓ0.val + 1) (by omega) hk_eq
    let badQ : (Fin T → Fin (m + 1) → (Fin m → Bool) × Bool) → Prop := fun f ↦
      ∀ t : Fin T, ¬ isoPred (f t)
    let badH : Finset HType := Finset.univ.filter fun H : HType ↦ badQ (H ℓ0)
    have hbadH : 2 ^ (E + 1) * badH.card ≤ Fintype.card HType := by
      have htr : 2 ^ (E + 1) * (Finset.univ.filter badQ).card ≤
          Fintype.card (Fin T → (Fin (m + 1) → (Fin m → Bool) × Bool)) := by
        have hgen : ∀ T' : ℕ, T' = 6 * (E + 1) →
            2 ^ (E + 1) * (Finset.univ.filter fun f : Fin T' →
              (Fin (m + 1) → (Fin m → Bool) × Bool) ↦ ∀ t, ¬ isoPred (f t)).card ≤
              Fintype.card (Fin T' → (Fin (m + 1) → (Fin m → Bool) × Bool)) := by
          rintro _ rfl; exact bad_trials_exp_bound isoPred hiso_pad E
        exact hgen T hT_eq
      exact coord_filter_bound ℓ0 badQ htr
    -- If `u ∉ badU` and `H ∉ badH`, then `F (x, List.ofFn z)` is odd
    have heven_sub :
        (Finset.univ.filter fun z : Fin R' → Bool ↦ Even (F (x, List.ofFn z))).card ≤
          badU.card * Fintype.card HType + 2 ^ R_S * badH.card := by
      let Sbad : Finset ((Fin R_S → Bool) × HType) :=
        (badU ×ˢ Finset.univ) ∪ (Finset.univ ×ˢ badH)
      have hcard_Sbad : Sbad.card ≤ badU.card * Fintype.card HType + 2 ^ R_S * badH.card :=
        (Finset.card_union_le _ _).trans (by simp [Finset.card_product])
      refine (Finset.card_le_card_of_injOn unpack (fun z hz ↦ ?_)
        (fun _ _ _ _ h ↦ unpack.injective h)).trans hcard_Sbad
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      by_cases hu : (unpack z).1 ∈ badU
      · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hu, Finset.mem_univ _⟩)
      · refine Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩)
        by_contra hH
        simp only [badH, badQ, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
          not_not] at hH
        rcases hH with ⟨t0, ht0⟩
        set idx0 := ℓ0.val * T + t0.val
        have hidx0 : idx0 < (m + 1) * T := by
          have := Nat.mul_le_mul_right T (Nat.succ_le_of_lt ℓ0.isLt)
          rw [Nat.add_one_mul] at this; omega
        have hd0 : idx0 / T = ℓ0.val := by
          dsimp only [idx0]
          rw [mul_comm, Nat.mul_add_div hT_pos, Nat.div_eq_of_lt t0.isLt, Nat.add_zero]
        have hm0 : idx0 % T = t0.val := by
          dsimp only [idx0]; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt t0.isLt]
        have hodd_g : Odd (g ((x, List.ofFn z), idx0)) := by
          rw [hg_parity z idx0 hidx0 hu]
          have hcard1 : (Sx.filter fun w : Fin m → Bool ↦
              affineHashEval (idx0 / T + 1) m
                (fun i : Fin (idx0 / T + 1) ↦
                  (unpack z).2 ⟨idx0 / T, Nat.div_lt_of_lt_mul
                      (lt_of_lt_of_eq hidx0 (mul_comm _ _))⟩
                    ⟨idx0 % T, Nat.mod_lt idx0 hT_pos⟩ ⟨i.val, by
                      have := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hidx0 (mul_comm _ _))
                      omega⟩)
                w = true).card = 1 := by
            have hgen : ∀ (a : Fin (m + 1)) (b : Fin T), a = ℓ0 → b = t0 →
                (Sx.filter fun w : Fin m → Bool ↦
                  affineHashEval (a.val + 1) m
                    (fun i : Fin (a.val + 1) ↦ (unpack z).2 a b ⟨i.val, by omega⟩) w = true).card =
                1 := by
              rintro _ _ rfl rfl; exact ht0
            exact hgen ⟨idx0 / T, _⟩ ⟨idx0 % T, _⟩ (Fin.ext hd0) (Fin.ext hm0)
          rw [hcard1]; exact odd_one
        have heven_fac : Even (1 + g ((x, List.ofFn z), idx0)) := Odd.add_odd odd_one hodd_g
        have hnot_odd_prod : ¬ Odd (∏ idx ∈ Finset.range (slotsPoly.eval n),
            (1 + g ((x, List.ofFn z), idx))) := by
          rw [odd_prod_iff]; intro hall
          exact (Nat.not_odd_iff_even.mpr heven_fac)
            (hall idx0 (Finset.mem_range.mpr (hslots.symm ▸ hidx0)))
        have hodd_F : Odd (F (x, List.ofFn z)) := by
          dsimp only [F]; rw [Nat.odd_add]
          exact ⟨fun _ ↦ Nat.not_odd_iff_even.mp hnot_odd_prod, fun _ ↦ odd_one⟩
        exact (Nat.not_odd_iff_even.mpr hz) hodd_F
    rw [hcard_eq]
    have h2 : 2 * (2 ^ E * (Finset.univ.filter fun z : Fin R' → Bool ↦
        Even (F (x, List.ofFn z))).card) ≤ 2 * 2 ^ R := by
      calc 2 * (2 ^ E * (Finset.univ.filter fun z : Fin R' → Bool ↦
              Even (F (x, List.ofFn z))).card)
          = 2 ^ (E + 1) * (Finset.univ.filter fun z : Fin R' → Bool ↦
              Even (F (x, List.ofFn z))).card := by rw [pow_succ']; ring
        _ ≤ 2 ^ (E + 1) * (badU.card * Fintype.card HType + 2 ^ R_S * badH.card) :=
            Nat.mul_le_mul_left _ heven_sub
        _ = (2 ^ (E + 1) * badU.card) * Fintype.card HType +
              2 ^ R_S * (2 ^ (E + 1) * badH.card) := by ring
        _ ≤ 2 ^ R_S * Fintype.card HType + 2 ^ R_S * Fintype.card HType :=
            Nat.add_le_add (Nat.mul_le_mul_right _ hbadU) (Nat.mul_le_mul_left _ hbadH)
        _ = 2 * 2 ^ R := by rw [hcardH]; ring
    exact Nat.le_of_mul_le_mul_left h2 (by decide : 0 < 2)
  · -- Case `x ∉ L`: `Sx = ∅`, so whenever `u ∉ badU`, every `g` is even, hence `F` is even
    intro hx
    have hSx_empty : Sx = ∅ := by
      ext w; simp only [Sx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      intro hxw; exact hx ((hL x).mpr ⟨List.ofFn w, List.length_ofFn, hxw⟩)
    have hodd_sub : (Finset.univ.filter fun z : Fin R' → Bool ↦ Odd (F (x, List.ofFn z))).card ≤
        badU.card * Fintype.card HType := by
      have hcard_prod : (badU ×ˢ (Finset.univ : Finset HType)).card =
          badU.card * Fintype.card HType := by simp [Finset.card_product]
      rw [← hcard_prod]
      refine Finset.card_le_card_of_injOn unpack (fun z hz ↦ ?_)
        (fun _ _ _ _ h ↦ unpack.injective h)
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
      by_contra hu
      have hodd_prod : Odd (∏ idx ∈ Finset.range (slotsPoly.eval n),
          (1 + g ((x, List.ofFn z), idx))) := by
        rw [odd_prod_iff]; intro idx hidx
        have hidx' : idx < (m + 1) * T := hslots ▸ Finset.mem_range.mp hidx
        have hng : ¬ Odd (g ((x, List.ofFn z), idx)) := by
          rw [hg_parity z idx hidx' hu, hSx_empty]; simp
        rw [Nat.odd_add]; exact ⟨fun _ ↦ Nat.not_odd_iff_even.mp hng, fun _ ↦ odd_one⟩
      have hev_F : ¬ Odd (F (x, List.ofFn z)) := by
        dsimp only [F]; rw [Nat.odd_add]
        intro h; exact (Nat.not_even_iff_odd.mpr hodd_prod) (h.mp odd_one)
      exact hev_F hz
    rw [hcard_eq]
    calc 2 ^ E * (Finset.univ.filter fun z : Fin R' → Bool ↦ Odd (F (x, List.ofFn z))).card
        ≤ 2 ^ (E + 1) * (badU.card * Fintype.card HType) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ E)) hodd_sub
      _ = (2 ^ (E + 1) * badU.card) * Fintype.card HType := by ring
      _ ≤ 2 ^ R_S * Fintype.card HType := Nat.mul_le_mul_right _ hbadU
      _ = 2 ^ R := hcardH

/-- Error amplification for $\mathrm{BP}\cdot\oplus\mathrm{P}$: if a language `L` is decided by a
single `#P` parity predicate with two-sided error at most $1/8$, then `L` belongs to `HasBPOddP ea`
with exponentially small error $2^{-e(|e_\alpha(x)|)}$ for every polynomial `e`. -/
theorem HasBPOddP.of_one_eighth_error {ea : α → List αΓ} {L : Set α}
    {r₀ : Polynomial ℕ} {f₀ : α × List Bool → ℕ}
    (hf₀ : InExactSharpP (encodeProdList ea id) f₀)
    (hbound : ∀ x : α,
      let R₀ := r₀.eval (ea x).length
      (x ∈ L → 8 * Nat.card {u : List Bool // u.length = R₀ ∧ Even (f₀ (x, u))} ≤ 2 ^ R₀) ∧
      (x ∉ L → 8 * Nat.card {u : List Bool // u.length = R₀ ∧ Odd (f₀ (x, u))} ≤ 2 ^ R₀)) :
    HasBPOddP ea L := by
  classical
  have _ : Finite (αΓ ⊕ Bool) := finite_of_inSharpP hf₀
  have _ : Finite αΓ := Finite.of_injective (Sum.inl : αΓ → αΓ ⊕ Bool) Sum.inl_injective
  intro e
  let mPoly : Polynomial ℕ := e + Polynomial.C 1
  let tPoly : Polynomial ℕ := Polynomial.C 2 * mPoly + Polynomial.C 1
  let uLenPoly : Polynomial ℕ := tPoly * r₀
  let encXU := encodeProdList ea (id : List Bool → List Bool)
  let encXUS := encodeProdList encXU (id : List Bool → List Bool)
  let encXUSI := encodeProdList encXUS unaryUnit
  -- Majority witness relation `Srel` in exact `⊕P`, then eliminate `∃ S` via `exists_bits`
  let Srel : Set ((α × List Bool) × List Bool) := {p |
    mPoly.eval (ea p.1.1).length + 1 ≤
      ((List.range (tPoly.eval (ea p.1.1).length)).filter fun i ↦ p.2.getD i false).length ∧
    ∀ i < tPoly.eval (ea p.1.1).length, p.2.getD i false = true →
      Odd (f₀ (p.1.1, (p.1.2.drop (i * r₀.eval (ea p.1.1).length)).take
        (r₀.eval (ea p.1.1).length)))}
  have hM_s : ComputableInPolyTime encXUS unaryUnit _ :=
    ((pfst.comp pfst).comp (computableInPolyTime_evalPoly_unary ea mPoly)).comp
      computableInPolyTime_succ_unary
  have hT_s : ComputableInPolyTime encXUS unaryUnit _ :=
    (pfst.comp pfst).comp (computableInPolyTime_evalPoly_unary ea tPoly)
  have hcnt_s := hT_s.count_lt (pgetD (pfst.comp psnd) psnd)
  have hR0_i : ComputableInPolyTime encXUSI unaryUnit _ :=
    ((pfst.comp pfst).comp pfst).comp (computableInPolyTime_evalPoly_unary ea r₀)
  have hslice_i := pslice ((pfst.comp pfst).comp psnd) (pmul psnd hR0_i) hR0_i
  have hbit_i : ComputableInPolyTime encXUSI encodeBool _ := pgetD (pfst.comp psnd) psnd
  have hf_i : InExactSharpP encXUSI (fun q : ((α × List Bool) × List Bool) × ℕ ↦
      if q.1.2.getD q.2 false then
        f₀ (q.1.1.1, (q.1.1.2.drop (q.2 * r₀.eval (ea q.1.1.1).length)).take
          (r₀.eval (ea q.1.1.1).length))
      else 1) :=
    (((inSharpP_indicator hbit_i).mul
      (hf₀.comp (((pfst.comp pfst).comp pfst).prodMk hslice_i))).add
      (inSharpP_indicator hbit_i.not)).of_eq fun q ↦ by
        dsimp only [Function.comp_apply]
        by_cases h : q.1.2.getD q.2 false = true
        · simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, one_mul, add_zero]
        · simp only [Bool.eq_false_iff.mpr h, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
            zero_mul, zero_add]
  let fRel : (α × List Bool) × List Bool → ℕ := fun p ↦
    (if decide (mPoly.eval (ea p.1.1).length + 1 ≤
        ((List.range (tPoly.eval (ea p.1.1).length)).filter fun i ↦ p.2.getD i false).length)
      then 1 else 0) *
    ∏ i ∈ Finset.range (tPoly.eval (ea p.1.1).length),
      if p.2.getD i false then
        f₀ (p.1.1, (p.1.2.drop (i * r₀.eval (ea p.1.1).length)).take (r₀.eval (ea p.1.1).length))
      else 1
  have hfRel : InExactSharpP encXUS fRel :=
    (inSharpP_indicator (ple hM_s hcnt_s)).mul (inSharpP_prod_range_of_le tPoly hf_i hT_s
      fun p ↦ tPoly.monotone_eval_nat (by simp [encXUS, encXU]; omega))
  have hSrel_bp : HasBPOddP encXUS Srel := by
    refine HasBPOddP.of_inOddP hfRel fun p ↦ ?_
    simp only [Srel, Set.mem_ofPred_eq, fRel]; rw [Nat.odd_mul, odd_prod_iff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by simp only [h1, decide_true, ↓reduceIte, odd_one], fun i hi ↦ ?_⟩
      have hi' := Finset.mem_range.mp hi
      cases hbit : p.2.getD i false
      · simp
      · simp only [↓reduceIte]; exact h2 i hi' hbit
    · rintro ⟨h1, h2⟩
      have hcnt : mPoly.eval (ea p.1.1).length + 1 ≤
          ((List.range (tPoly.eval (ea p.1.1).length)).filter fun i ↦ p.2.getD i false).length := by
        by_contra hle
        simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte] at h1
        exact Nat.not_odd_zero h1
      refine ⟨hcnt, fun i hi hbit ↦ ?_⟩
      have hi' := h2 i (Finset.mem_range.mpr hi)
      simp only [hbit, ↓reduceIte] at hi'; exact hi'
  let Lmaj : Set (α × List Bool) :=
    {p | ∃ w : List Bool, w.length = tPoly.eval (encXU p).length ∧ (p, w) ∈ Srel}
  have hLmaj_bp : HasBPOddP encXU Lmaj := HasBPOddP.exists_bits hSrel_bp (fun _ ↦ Iff.rfl)
  rcases hLmaj_bp (e + Polynomial.C 1) with ⟨rMaj, fMaj, hfMaj, hMajBound⟩
  let rMajB : Polynomial ℕ := rMaj.comp (Polynomial.X + uLenPoly)
  let rFinal : Polynomial ℕ := uLenPoly + rMajB
  have hUlen : ComputableInPolyTime encXU unaryUnit _ :=
    pfst.comp (computableInPolyTime_evalPoly_unary ea uLenPoly)
  have hRmaj : ComputableInPolyTime encXU unaryUnit _ :=
    pfst.comp (computableInPolyTime_evalPoly_unary ea rMajB)
  have hUslice : ComputableInPolyTime encXU (id : List Bool → List Bool)
      (fun p : α × List Bool ↦ p.2.take (uLenPoly.eval (ea p.1).length)) :=
    (pslice psnd (pconst 0) hUlen).of_eq fun _ ↦ by simp
  let fFinal : α × List Bool → ℕ := fun p ↦
    fMaj ((p.1, p.2.take (uLenPoly.eval (ea p.1).length)),
      (p.2.drop (uLenPoly.eval (ea p.1).length)).take (rMajB.eval (ea p.1).length))
  have hfFinal : InExactSharpP encXU fFinal :=
    hfMaj.comp ((pfst.prodMk hUslice).prodMk (pslice psnd hUlen hRmaj))
  refine ⟨rFinal, fFinal, hfFinal, fun x ↦ ?_⟩
  dsimp only
  set n := (ea x).length; set E := e.eval n; set M := E + 1
  set T := 2 * M + 1; set R₀ := r₀.eval n; set Ulen := T * R₀; set Rmaj := rMajB.eval n
  have hM_eq : mPoly.eval n = M := by simp [mPoly, M, E]
  have hT_eq : tPoly.eval n = T := by simp [tPoly, T, hM_eq]
  have hUlen_eq : uLenPoly.eval n = Ulen := by simp [uLenPoly, Ulen, hT_eq, R₀]
  have hRfin : rFinal.eval n = Ulen + Rmaj := by simp [rFinal, hUlen_eq, Rmaj]
  -- Characterize `(x, List.ofFn U) ∈ Lmaj` via `Fin T → Fin R₀ → Bool`
  have hLmaj_iff : ∀ u : Fin T → Fin R₀ → Bool,
      let U := (equivMulBits T R₀).symm u
      (x, List.ofFn U) ∈ Lmaj ↔
        M + 1 ≤ (Finset.univ.filter fun i : Fin T ↦ Odd (f₀ (x, List.ofFn (u i)))).card := by
    intro u U
    have hslice : ∀ i : Fin T,
        ((List.ofFn U).drop (i.val * R₀)).take R₀ = List.ofFn (u i) := fun i ↦
      List.ext_getElem (by
        simp only [List.length_take, List.length_drop, List.length_ofFn]
        have := Nat.mul_le_mul_right R₀ (Nat.succ_le_of_lt i.isLt)
        rw [Nat.add_one_mul] at this; omega) fun j hj _ ↦ by
        simp only [List.length_take, List.length_drop, List.length_ofFn, lt_min_iff] at hj
        have hR0p : 0 < R₀ := Nat.zero_lt_of_lt hj.1
        have hd : (i.val * R₀ + j) / R₀ = i.val := by
          rw [mul_comm, Nat.mul_add_div hR0p, Nat.div_eq_of_lt hj.1, Nat.add_zero]
        have hm : (i.val * R₀ + j) % R₀ = j := by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj.1]
        simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, U, equivMulBits,
          Equiv.coe_fn_symm_mk]
        congr 1 <;> exact Fin.ext (by assumption)
    constructor
    · rintro ⟨w, _, hcnt, hall⟩
      dsimp only [Srel] at hcnt hall; rw [hM_eq, hT_eq] at hcnt; rw [hT_eq] at hall
      rw [length_filter_range_eq_card] at hcnt
      refine hcnt.trans (Finset.card_le_card fun i hi ↦ ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have ho := hall i.val i.isLt hi; rwa [hslice i] at ho
    · intro hmaj
      set Llen := tPoly.eval (encXU (x, List.ofFn U)).length
      have hTL : T ≤ Llen := by
        rw [← hT_eq]; exact tPoly.monotone_eval_nat (by simp [encXU, n])
      let w : List Bool := (List.range Llen).map fun i ↦
        if hi : i < T then decide (Odd (f₀ (x, List.ofFn (u ⟨i, hi⟩)))) else false
      refine ⟨w, by simp [w, Llen], ?_, ?_⟩
      · dsimp only [Srel]; rw [hM_eq, hT_eq, length_filter_range_eq_card]
        have hfl : (Finset.univ.filter fun i : Fin T ↦ w.getD i.val false = true) =
            Finset.univ.filter fun i : Fin T ↦ Odd (f₀ (x, List.ofFn (u i))) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hilt : i.val < w.length := by simp [w]; omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt]; simp [w, i.isLt]
        rwa [hfl]
      · dsimp only [Srel]; intro i hi hbit
        rw [hT_eq] at hi
        have hilt : i < w.length := by simp [w]; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt] at hbit
        simp only [Option.getD_some, w, List.getElem_map, List.getElem_range, hi, ↓reduceDIte,
          decide_eq_true_eq] at hbit
        rwa [hslice ⟨i, hi⟩]
  -- Combine `U` (length `Ulen`) and `V` (length `Rmaj`) bounds
  have hcombine : ∀ (P : ℕ → Prop) [DecidablePred P] (target : Prop) [Decidable target],
      (2 ^ (E + 1) * (Finset.univ.filter fun U : Fin Ulen → Bool ↦
          ((x, List.ofFn U) ∈ Lmaj) ≠ target).card ≤ 2 ^ Ulen) →
      (∀ U : Fin Ulen → Bool, ((x, List.ofFn U) ∈ Lmaj) = target →
        2 ^ (E + 1) * (Finset.univ.filter fun V : Fin Rmaj → Bool ↦
          P (fMaj ((x, List.ofFn U), List.ofFn V))).card ≤ 2 ^ Rmaj) →
      2 ^ E * Nat.card {W : List Bool // W.length = rFinal.eval n ∧ P (fFinal (x, W))} ≤
        2 ^ rFinal.eval n := by
    intro P _ target _ hUbad hVbad
    rw [hRfin, nat_card_fixed_eq_finset_card_prop]
    let eW := equivAddBits Ulen Rmaj
    have hsplit : (Finset.univ.filter fun W : Fin (Ulen + Rmaj) → Bool ↦
        P (fFinal (x, List.ofFn W))).card =
        ∑ U : Fin Ulen → Bool, (Finset.univ.filter fun V : Fin Rmaj → Bool ↦
          P (fMaj ((x, List.ofFn U), List.ofFn V))).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun W _ ↦ ⟨(eW W).1, (eW W).2⟩) ?_
        (fun _ _ _ _ h ↦ eW.injective (Prod.ext (congrArg Sigma.fst h)
          (eq_of_heq (Sigma.mk.inj_iff.mp h).2))) ?_
      · intro W hW
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma] at hW ⊢
        dsimp only [fFinal] at hW
        rw [show uLenPoly.eval (ea x).length = Ulen from hUlen_eq,
          show rMajB.eval (ea x).length = Rmaj from rfl,
          take_ofFn_addBits W, drop_take_ofFn_addBits W] at hW
        exact hW
      · rintro ⟨U, V⟩ hUV
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hUV
        refine ⟨eW.symm (U, V), ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [fFinal]
        rw [show uLenPoly.eval (ea x).length = Ulen from hUlen_eq,
          show rMajB.eval (ea x).length = Rmaj from rfl,
          take_ofFn_addBits (eW.symm (U, V)), drop_take_ofFn_addBits (eW.symm (U, V))]
        simpa [eW] using hUV
    rw [hsplit]
    have h2 : 2 * (2 ^ E * ∑ U : Fin Ulen → Bool, (Finset.univ.filter fun V : Fin Rmaj → Bool ↦
        P (fMaj ((x, List.ofFn U), List.ofFn V))).card) ≤ 2 * 2 ^ (Ulen + Rmaj) := by
      have hsum_le : ∑ U : Fin Ulen → Bool,
          2 ^ (E + 1) * (Finset.univ.filter fun V : Fin Rmaj → Bool ↦
            P (fMaj ((x, List.ofFn U), List.ofFn V))).card ≤
          (Finset.univ.filter fun U : Fin Ulen → Bool ↦
            ((x, List.ofFn U) ∈ Lmaj) ≠ target).card * (2 ^ (E + 1) * 2 ^ Rmaj) +
          2 ^ Ulen * 2 ^ Rmaj := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun U : Fin Ulen → Bool ↦ ((x, List.ofFn U) ∈ Lmaj) ≠ target)]
        refine Nat.add_le_add ?_ ?_
        · calc ∑ U ∈ Finset.univ.filter (fun U ↦ ((x, List.ofFn U) ∈ Lmaj) ≠ target),
                2 ^ (E + 1) * (Finset.univ.filter fun V : Fin Rmaj → Bool ↦
                  P (fMaj ((x, List.ofFn U), List.ofFn V))).card
              ≤ ∑ _U ∈ Finset.univ.filter (fun U ↦ ((x, List.ofFn U) ∈ Lmaj) ≠ target),
                  2 ^ (E + 1) * 2 ^ Rmaj :=
                Finset.sum_le_sum fun _ _ ↦ Nat.mul_le_mul_left _ (by
                  calc (Finset.univ.filter _).card ≤
                        (Finset.univ : Finset (Fin Rmaj → Bool)).card :=
                        Finset.card_le_univ _
                    _ = 2 ^ Rmaj := by simp)
            _ = _ := by simp
        · calc ∑ U ∈ Finset.univ.filter (fun U ↦ ¬ (((x, List.ofFn U) ∈ Lmaj) ≠ target)),
                2 ^ (E + 1) * (Finset.univ.filter fun V : Fin Rmaj → Bool ↦
                  P (fMaj ((x, List.ofFn U), List.ofFn V))).card
              ≤ ∑ _U ∈ Finset.univ.filter (fun U ↦ ¬ (((x, List.ofFn U) ∈ Lmaj) ≠ target)),
                  2 ^ Rmaj :=
                Finset.sum_le_sum fun U hU ↦
                  hVbad U (not_not.mp (Finset.mem_filter.mp hU).2)
            _ ≤ ∑ _U : Fin Ulen → Bool, 2 ^ Rmaj :=
                Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
            _ = 2 ^ Ulen * 2 ^ Rmaj := by simp
      calc 2 * (2 ^ E * ∑ U : Fin Ulen → Bool, (Finset.univ.filter fun V : Fin Rmaj → Bool ↦
              P (fMaj ((x, List.ofFn U), List.ofFn V))).card)
          = ∑ U : Fin Ulen → Bool, 2 ^ (E + 1) * (Finset.univ.filter fun V : Fin Rmaj → Bool ↦
              P (fMaj ((x, List.ofFn U), List.ofFn V))).card := by
            rw [← Finset.mul_sum, ← mul_assoc, ← pow_succ']
        _ ≤ (Finset.univ.filter fun U : Fin Ulen → Bool ↦
              ((x, List.ofFn U) ∈ Lmaj) ≠ target).card * (2 ^ (E + 1) * 2 ^ Rmaj) +
            2 ^ Ulen * 2 ^ Rmaj := hsum_le
        _ = (2 ^ (E + 1) * (Finset.univ.filter fun U : Fin Ulen → Bool ↦
              ((x, List.ofFn U) ∈ Lmaj) ≠ target).card) * 2 ^ Rmaj + 2 ^ Ulen * 2 ^ Rmaj := by
            ring
        _ ≤ 2 ^ Ulen * 2 ^ Rmaj + 2 ^ Ulen * 2 ^ Rmaj :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ hUbad) _
        _ = 2 * 2 ^ (Ulen + Rmaj) := by rw [pow_add]; ring
    exact Nat.le_of_mul_le_mul_left h2 (by decide : 0 < 2)
  have hRmaj_len : ∀ U : Fin Ulen → Bool,
      rMaj.eval (encXU (x, List.ofFn U)).length = Rmaj := fun U ↦ by
    simp [encXU, Rmaj, rMajB, hUlen_eq, n]
  have hEmaj_ge : ∀ U : Fin Ulen → Bool,
      E + 1 ≤ (e + Polynomial.C 1).eval (encXU (x, List.ofFn U)).length := fun U ↦ by
    have h1 := (e + Polynomial.C 1).monotone_eval_nat (show n ≤ (encXU (x, List.ofFn U)).length by
      simp [encXU, n])
    simpa [E] using h1
  constructor
  · intro hx
    refine hcombine Even True ?_ ?_
    · have hbad0 : 8 * (Finset.univ.filter fun u : Fin R₀ → Bool ↦
          Even (f₀ (x, List.ofFn u))).card ≤ Fintype.card (Fin R₀ → Bool) := by
        simpa [nat_card_fixed_eq_finset_card_prop] using (hbound x).1 hx
      have hmaj := majority_bad_tuples_bound
        (Finset.univ.filter fun u : Fin R₀ → Bool ↦ Even (f₀ (x, List.ofFn u))) M hbad0
      have hcard_eq' : (Finset.univ.filter fun U : Fin Ulen → Bool ↦
          ((x, List.ofFn U) ∈ Lmaj) ≠ True).card ≤
          (Finset.univ.filter fun u : Fin T → Fin R₀ → Bool ↦
            M + 1 ≤ (Finset.univ.filter fun i ↦
              u i ∈ Finset.univ.filter fun v : Fin R₀ → Bool ↦
                Even (f₀ (x, List.ofFn v))).card).card := by
        refine Finset.card_le_card_of_injOn (equivMulBits T R₀) (fun U hU ↦ ?_)
          (fun _ _ _ _ h ↦ (equivMulBits T R₀).injective h)
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
          eq_iff_iff, iff_true] at hU ⊢
        have hnot : ¬ M + 1 ≤ (Finset.univ.filter fun i : Fin T ↦
            Odd (f₀ (x, List.ofFn (equivMulBits T R₀ U i)))).card := by
          intro hm; exact hU (by
            have := (hLmaj_iff (equivMulBits T R₀ U)).mpr hm
            simpa using this)
        have hsum := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin T)))
          (fun i : Fin T ↦ Odd (f₀ (x, List.ofFn (equivMulBits T R₀ U i))))
        have hconv : (Finset.univ.filter fun i : Fin T ↦
            ¬ Odd (f₀ (x, List.ofFn (equivMulBits T R₀ U i)))).card =
            (Finset.univ.filter fun i : Fin T ↦
              Even (f₀ (x, List.ofFn (equivMulBits T R₀ U i)))).card := by
          congr 1; ext i; simp [Nat.not_odd_iff_even]
        rw [hconv, Finset.card_univ, Fintype.card_fin] at hsum; omega
      calc 2 ^ (E + 1) * (Finset.univ.filter fun U : Fin Ulen → Bool ↦
              ((x, List.ofFn U) ∈ Lmaj) ≠ True).card
          ≤ 2 ^ (M + 2) * (Finset.univ.filter fun u : Fin T → Fin R₀ → Bool ↦
              M + 1 ≤ (Finset.univ.filter fun i ↦ u i ∈ Finset.univ.filter fun v : Fin R₀ → Bool ↦
                Even (f₀ (x, List.ofFn v))).card).card :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)) hcard_eq'
        _ ≤ Fintype.card (Fin T → Fin R₀ → Bool) := hmaj
        _ = 2 ^ Ulen := by simp [Ulen, ← pow_mul, mul_comm]
    · intro U hU
      have hmem : (x, List.ofFn U) ∈ Lmaj := by simpa using hU
      have hb := (hMajBound (x, List.ofFn U)).1 hmem
      rw [hRmaj_len U, nat_card_fixed_eq_finset_card_prop] at hb
      exact (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by decide : 0 < 2) (hEmaj_ge U))).trans hb
  · intro hx
    refine hcombine Odd False ?_ ?_
    · have hbad0 : 8 * (Finset.univ.filter fun u : Fin R₀ → Bool ↦
          Odd (f₀ (x, List.ofFn u))).card ≤ Fintype.card (Fin R₀ → Bool) := by
        simpa [nat_card_fixed_eq_finset_card_prop] using (hbound x).2 hx
      have hmaj := majority_bad_tuples_bound
        (Finset.univ.filter fun u : Fin R₀ → Bool ↦ Odd (f₀ (x, List.ofFn u))) M hbad0
      have hcard_eq' : (Finset.univ.filter fun U : Fin Ulen → Bool ↦
          ((x, List.ofFn U) ∈ Lmaj) ≠ False).card ≤
          (Finset.univ.filter fun u : Fin T → Fin R₀ → Bool ↦
            M + 1 ≤ (Finset.univ.filter fun i ↦
              u i ∈ Finset.univ.filter fun v : Fin R₀ → Bool ↦
                Odd (f₀ (x, List.ofFn v))).card).card := by
        refine Finset.card_le_card_of_injOn (equivMulBits T R₀) (fun U hU ↦ ?_)
          (fun _ _ _ _ h ↦ (equivMulBits T R₀).injective h)
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
          eq_iff_iff, iff_false, not_not] at hU ⊢
        have hm := (hLmaj_iff (equivMulBits T R₀ U)).mp (by simpa using hU)
        simpa using hm
      calc 2 ^ (E + 1) * (Finset.univ.filter fun U : Fin Ulen → Bool ↦
              ((x, List.ofFn U) ∈ Lmaj) ≠ False).card
          ≤ 2 ^ (M + 2) * (Finset.univ.filter fun u : Fin T → Fin R₀ → Bool ↦
              M + 1 ≤ (Finset.univ.filter fun i ↦ u i ∈ Finset.univ.filter fun v : Fin R₀ → Bool ↦
                Odd (f₀ (x, List.ofFn v))).card).card :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)) hcard_eq'
        _ ≤ Fintype.card (Fin T → Fin R₀ → Bool) := hmaj
        _ = 2 ^ Ulen := by simp [Ulen, ← pow_mul, mul_comm]
    · intro U hU
      have hnmem : (x, List.ofFn U) ∉ Lmaj := by simpa using hU
      have hb := (hMajBound (x, List.ofFn U)).2 hnmem
      rw [hRmaj_len U, nat_card_fixed_eq_finset_card_prop] at hb
      exact (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by decide : 0 < 2) (hEmaj_ge U))).trans hb

/-- Downward closure of $\mathrm{BP}\cdot\oplus\mathrm{P}$ under polynomial-time many-one
reductions. -/
theorem HasBPOddP.of_manyOneReducible {ea : α → List αΓ} {eb : β → List βΓ}
    {L₁ : Set α} {L₂ : Set β}
    (hred : PolyTimeManyOneReducible ea eb L₁ L₂) (h₂ : HasBPOddP eb L₂) :
    HasBPOddP ea L₁ := by
  classical
  rcases polyTimeManyOneReducible_iff.mp hred with ⟨h, hhP, hhL⟩
  have _ : Finite αΓ := finite_of_polyTime hhP
  rcases hhP.exists_output_length_poly with ⟨B, hB⟩
  rcases h₂ (Polynomial.C 3) with ⟨r₂, f₂, hf₂, h₂bound⟩
  have _ : Finite (βΓ ⊕ Bool) := finite_of_inSharpP hf₂
  have _ : Finite βΓ := Finite.of_injective (Sum.inl : βΓ → βΓ ⊕ Bool) Sum.inl_injective
  let encXU := encodeProdList ea (id : List Bool → List Bool)
  have hr₂_len : ComputableInPolyTime encXU unaryUnit
      (fun p : α × List Bool ↦ r₂.eval (eb (h p.1)).length) :=
    (pfst.comp hhP).comp (computableInPolyTime_evalPoly_unary eb r₂)
  have hpref : ComputableInPolyTime encXU (id : List Bool → List Bool)
      (fun p : α × List Bool ↦ p.2.take (r₂.eval (eb (h p.1)).length)) :=
    (pslice psnd (pconst 0) hr₂_len).of_eq fun _ ↦ by simp
  let f₀ : α × List Bool → ℕ := fun p ↦ f₂ (h p.1, p.2.take (r₂.eval (eb (h p.1)).length))
  have hf₀ : InExactSharpP encXU f₀ := hf₂.comp ((pfst.comp hhP).prodMk hpref)
  refine HasBPOddP.of_one_eighth_error (r₀ := r₂.comp B) hf₀ fun x ↦ ?_
  dsimp only
  set R₂ := r₂.eval (eb (h x)).length
  set R₀ := (r₂.comp B).eval (ea x).length
  have hle : R₂ ≤ R₀ := by
    rw [show R₀ = r₂.eval (B.eval (ea x).length) by simp [R₀]]
    exact r₂.monotone_eval_nat (hB x)
  have hpad : ∀ P : ℕ → Prop,
      [DecidablePred fun u : Fin R₀ → Bool ↦ P (f₀ (x, List.ofFn u))] →
      [DecidablePred fun u : Fin R₂ → Bool ↦ P (f₂ (h x, List.ofFn u))] →
      Nat.card {u : List Bool // u.length = R₀ ∧ P (f₀ (x, u))} =
        Nat.card {u : List Bool // u.length = R₂ ∧ P (f₂ (h x, u))} * 2 ^ (R₀ - R₂) := by
    intro P _ _
    rw [nat_card_fixed_eq_finset_card_prop, nat_card_fixed_eq_finset_card_prop]
    let e : (Fin R₀ → Bool) ≃ (Fin R₂ → Bool) × (Fin (R₀ - R₂) → Bool) :=
      { toFun := fun u ↦ (fun i ↦ u ⟨i.val, lt_of_lt_of_le i.isLt hle⟩, fun j ↦ u ⟨R₂ +
          j.val, by omega⟩)
        invFun := fun p i ↦ if hi : i.val < R₂ then p.1 ⟨i.val, hi⟩ else p.2 ⟨i.val - R₂, by omega⟩
        left_inv := fun u ↦ funext fun i ↦ by
          by_cases hi : i.val < R₂
          · simp [hi]
          · simp only [hi, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
        right_inv := fun p ↦ Prod.ext (funext fun i ↦ by simp [i.isLt]) (funext fun j ↦ by simp) }
    rw [show 2 ^ (R₀ - R₂) = (Finset.univ : Finset (Fin (R₀ - R₂) → Bool)).card by simp,
      ← Finset.card_product]
    refine Finset.card_bij (fun u _ ↦ e u) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hu ⊢
      have ht : (List.ofFn u).take R₂ = List.ofFn (e u).1 :=
        List.ext_getElem (by simp [hle]) fun i hi _ ↦ by
          simp only [List.length_take, List.length_ofFn, min_eq_left hle] at hi; simp [e]
      dsimp only [f₀] at hu
      rw [show r₂.eval (eb (h x)).length = R₂ from rfl, ht] at hu
      exact ⟨hu, trivial⟩
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have ht : (List.ofFn (e.symm p)).take R₂ = List.ofFn p.1 :=
        List.ext_getElem (by simp [hle]) fun i hi _ ↦ by
          simp only [List.length_take, List.length_ofFn, min_eq_left hle] at hi; simp [e, hi]
      dsimp only [f₀]
      rw [show r₂.eval (eb (h x)).length = R₂ from rfl, ht]
      exact hp.1
  rcases h₂bound (h x) with ⟨hmem, hnmem⟩
  rw [Polynomial.eval_C] at hmem hnmem
  have hpow : 2 ^ R₂ * 2 ^ (R₀ - R₂) = 2 ^ R₀ := by rw [← pow_add, Nat.add_sub_of_le hle]
  constructor
  · intro hx
    rw [hpad Even, ← mul_assoc, ← hpow]
    exact Nat.mul_le_mul_right _ (hmem ((hhL x).mp hx))
  · intro hx
    rw [hpad Odd, ← mul_assoc, ← hpow]
    exact Nat.mul_le_mul_right _ (hnmem (mt (hhL x).mpr hx))

end Closure

/-! ### Section 4: Concrete Non-Vacuity Witness -/

section Witness

/-- Concrete non-vacuity witness for `HasBPOddP`: `{w : List Bool | Odd w.length}` belongs to
`HasBPOddP id` and separates `[true]` (member) from `[]` (non-member). -/
theorem exists_hasBPOddP_witness :
    ∃ L : Set (List Bool), HasBPOddP (id : List Bool → List Bool) L ∧ [true] ∈ L ∧ [] ∉ L :=
  ⟨{w : List Bool | Odd w.length},
    HasBPOddP.of_inOddP inSharpP_length_bool fun _ ↦ Iff.rfl,
    odd_one, by simp⟩

end Witness

end Computability
