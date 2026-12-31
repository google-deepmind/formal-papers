/-
Copyright (c) 2026 Caius Folkerts. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Caius Folkerts
-/
module

public import PaperLib.RepresentationTheory.SymmetricGroup.GarsiaHaiman.ColumnVanishing
public import PaperLib.RepresentationTheory.SymmetricGroup.GarsiaHaiman.HaglundSigned
import Mathlib.Algebra.MvPolynomial.Funext
import PaperLib.RepresentationTheory.SymmetricGroup.GarsiaHaiman.HaglundFrobenius
import PaperLib.RepresentationTheory.SymmetricGroup.GarsiaHaiman.HaglundSupport
import TauCeti.Data.Fintype.Fiber

/-!
# Column tests for Haglund's filling formula

The character of the ordinary filling sum determines its values on signed
alphabets. Substitution of `(u-1)Z` multiplies the cycle factors by `u^k-1`.
The coefficient indexed by a column-length sequence is a nonzero multiple
of a sum over the column subgroup. The two specializations of the signed
filling sum therefore give the column vanishing conditions.

Interpolation extends the character formula to signed alphabets. Strict
increase of content under dominance converts the support bounds of Haglund,
Haiman and Loehr to column tests.

## References

* J. Haglund, M. Haiman and N. Loehr, *A combinatorial formula for Macdonald polynomials*,
  J. Amer. Math. Soc. **18** (2005), §§4–5, Proposition 4.3 and Lemmas 5.1–5.2.
-/

public section

open YoungDiagram PaperLib.YoungDiagram

namespace PaperLib.GarsiaHaiman

open Equiv Finset Function TauCeti

noncomputable section

/-! ### Interpolation on signed alphabets

The ordinary alphabet determines the signed alphabet by interpolation.
If more distinct positive weights are present than the degree, the polynomial
in one negative weight is determined by setting it equal to those positive
weights and canceling a pair of letters. An extra positive letter with a
fresh weight supplies an additional interpolation point. Specializing its
weight to zero recovers the original alphabet.
-/

section

open Polynomial

private def posValues {α : Type} [Fintype α] (neg : α → Bool) (z : α → ℂ) :=
  (univ.filter fun i ↦ neg i = false).image z

private lemma posValues_insert {α : Type} [Fintype α] (neg : α → Bool) (z : α → ℂ) (x : ℂ) :
    posValues (fun a : Option α ↦ a.elim false neg) (fun a ↦ a.elim x z) =
      insert x (posValues neg z) := by
  ext y
  simp [posValues, Option.exists, @eq_comm ℂ x y]

private lemma haglundSigned_polynomial (μ : YoungDiagram) (t q : ℂ)
    {α : Type} [Fintype α] (neg : α → Bool) (z : α → ℂ) (b : Bool) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ μ.card ∧ ∀ x : ℂ,
      P.eval x = μ.haglundSigned t q (fun a : Option α ↦ a.elim b neg) (fun a ↦ a.elim x z) := by
  obtain ⟨w, hw⟩ := μ.haglundSigned_expansion t q (fun a : Option α ↦ a.elim b neg)
  let Z (a : Option α) : Polynomial ℂ := a.elim X (C ∘ z)
  refine ⟨∑ σ, C (w σ) * ∏ u, Z (σ u), ?_, fun x ↦ ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun σ _ ↦
      (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
    calc
      _ ≤ ∑ _u : ↥μ.cells, 1 := sum_le_sum fun u _ ↦ by cases σ u <;> simp [Z]
      _ = μ.card := by simp
  · have he (a : Option α) : evalRingHom x (Z a) = a.elim x z := by cases a <;> simp [Z]
    rw [hw, ← coe_evalRingHom]
    simp only [map_sum, map_mul, map_prod, he]
    simp

variable (n : ℕ) (G : ∀ {α : Type}, [Fintype α] → (α → Bool) → (α → ℂ) → ℂ)
    (he : ∀ {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (neg : β → Bool) (z : β → ℂ),
      G (neg ∘ e) (z ∘ e) = G neg z)
    (hz : ∀ {α : Type} [Fintype α] (neg : α → Bool) (z : α → ℂ) (b : Bool),
      G (fun a : Option α ↦ a.elim b neg) (fun a ↦ a.elim 0 z) = G neg z)
    (hc : ∀ {α : Type} [Fintype α] (neg : α → Bool) (z : α → ℂ) (x : ℂ),
      G (fun a : Option (Option α) ↦ a.elim true (fun b ↦ b.elim false neg))
        (fun a ↦ a.elim x (fun b ↦ b.elim x z)) = G neg z)
    (hp : ∀ {α : Type} [Fintype α] (neg : α → Bool) (z : α → ℂ) (b : Bool),
      ∃ P : Polynomial ℂ, P.natDegree ≤ n ∧ ∀ x : ℂ,
        P.eval x = G (fun a : Option α ↦ a.elim b neg) (fun a ↦ a.elim x z))

include hz hp in
private lemma pad_positive (m : ℕ)
    (h : ∀ {α : Type} [Fintype α] (neg : α → Bool) (z : α → ℂ),
      occCount neg true ≤ m → n < (posValues neg z).card → G neg z = 0)
    {α : Type} [Fintype α] (neg : α → Bool) (z : α → ℂ)
    (hm : occCount neg true ≤ m) : G neg z = 0 := by
  induction hk : n + 1 - (posValues neg z).card using Nat.strong_induction_on generalizing α with
  | ind k ih =>
    by_cases hlt : n < (posValues neg z).card
    · exact h neg z hm hlt
    obtain ⟨p, _, hP⟩ := hp neg z false
    suffices he : p = 0 by rw [← hz neg z false, ← hP, he, eval_zero]
    apply p.eq_zero_of_infinite_isRoot
    apply (posValues neg z).finite_toSet.infinite_compl.mono
    intro x hx
    rw [Set.mem_ofPred_eq, IsRoot.def, hP]
    apply ih _ _ _ _ _ rfl
    · rw [posValues_insert, card_insert_of_notMem hx]
      omega
    · rw [occCount_eq_sum, Fintype.sum_option]
      simpa only [occCount_eq_sum, Option.elim_none, Option.elim_some, Bool.false_eq_true,
        ↓reduceIte, zero_add] using! hm

include he hc in
private lemma cancel_at {α : Type} [Fintype α] [DecidableEq α]
    (neg : α → Bool) (z : α → ℂ) (i : α) (hi : neg i = false) :
    G (fun a : Option α ↦ a.elim true neg) (fun a ↦ a.elim (z i) z) =
      G (fun a : {j // j ≠ i} ↦ neg a.val) (fun a ↦ z a.val) := by
  let e := Equiv.optionCongr (Equiv.optionSubtypeNe i)
  rw [← he e, ← hc (fun a : {j // j ≠ i} ↦ neg a.val) (fun a ↦ z a.val) (z i)]
  congr 1 <;> funext a <;> rcases a with _ | (_ | j) <;>
    simp [e, Equiv.optionSubtypeNe, hi]

include he hz hc hp in
private lemma signed_zero
    (ha : ∀ (d : ℕ) (z : Fin d → ℂ), G (fun _ ↦ false) z = 0)
    {α : Type} [Fintype α] (neg : α → Bool) (z : α → ℂ) : G neg z = 0 := by
  classical
  suffices ∀ m : ℕ, occCount neg true ≤ m → G neg z = 0 from this _ le_rfl
  intro m
  induction m generalizing α with
  | zero =>
    intro hm
    have h : neg = fun _ ↦ false := by
      funext i
      exact Bool.eq_false_iff.mpr fun hi ↦ hm.not_gt ((occCount_pos neg true).mpr ⟨i, hi⟩)
    rw [h, ← he (Fintype.equivFin α).symm]
    exact ha _ _
  | succ m ih =>
    refine pad_positive n G hz hp (m + 1) ?_ neg z
    intro β _ b y hm hpos
    by_cases h : occCount b true ≤ m
    · exact ih b y h
    obtain ⟨i, hi⟩ := (occCount_pos b true).mp ((Nat.zero_le m).trans_lt (not_le.mp h))
    let b' (j : {j // j ≠ i}) := b j.val
    let y' (j : {j // j ≠ i}) := y j.val
    have hm' : occCount b' true ≤ m := Nat.le_of_lt_succ <|
      lt_of_lt_of_le (occCount_lt_of_comp (.subtype _) (fun _ ↦ rfl) hi (fun j ↦ j.property)) hm
    obtain ⟨p, hd, hP⟩ := hp b' y' true
    have hroot (x : ℂ) (hx : x ∈ posValues b y) : p.eval x = 0 := by
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
      have hb := (mem_filter.mp hj).2
      let k : {j // j ≠ i} := ⟨j, fun e ↦ by subst j; simp [hi] at hb⟩
      rw [hP, show y j = y' k from rfl, cancel_at G he hc b' y' k hb]
      exact ih _ _ ((occCount_le_of_comp (.subtype _) (fun _ ↦ rfl) true).trans hm')
    have hzero := p.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ hroot (hd.trans_lt hpos)
    rw [← he (Equiv.optionSubtypeNe i)]
    have hb : b ∘ Equiv.optionSubtypeNe i = fun a ↦ a.elim true b' := by
      funext a
      cases a <;> simp [Equiv.optionSubtypeNe, hi, b']
    have hy : y ∘ Equiv.optionSubtypeNe i = fun a ↦ a.elim (y i) y' := by
      funext a
      cases a <;> rfl
    rw [hb, hy, ← hP, hzero, eval_zero]

end

/-! ### Power sums on signed alphabets -/

variable {μ ν : YoungDiagram} {t q : ℝ} {n d : ℕ}

private def signedFrob (f : Perm (Fin n) → ℂ) {α : Type} [Fintype α]
    (neg : α → Bool) (z : α → ℂ) : ℂ :=
  (n.factorial : ℂ)⁻¹ * ∑ σ, f σ *
    (σ.partition.parts.map fun k ↦ ∑ i, (if neg i then -1 else 1) * z i ^ k).prod

open Polynomial in
private lemma signedFrob_polynomial (f : Perm (Fin n) → ℂ) {α : Type} [Fintype α]
    (neg : α → Bool) (z : α → ℂ) (b : Bool) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ n ∧ ∀ x : ℂ,
      P.eval x = signedFrob f (fun a : Option α ↦ a.elim b neg) (fun a ↦ a.elim x z) := by
  let p (k : ℕ) := C (if b then (-1 : ℂ) else 1) * X ^ k +
    C (∑ i, (if neg i then -1 else 1) * z i ^ k)
  have hp (k) : (p k).natDegree ≤ k := by
    refine (natDegree_add_le _ _).trans (max_le ?_ (by rw [natDegree_C]; exact Nat.zero_le _))
    exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow k).le
  refine ⟨C (n.factorial : ℂ)⁻¹ * ∑ σ, C (f σ) * (σ.partition.parts.map p).prod,
    (natDegree_C_mul_le _ _).trans (natDegree_sum_le_of_forall_le _ _ fun σ _ ↦
      (natDegree_C_mul_le _ _).trans ((natDegree_multiset_prod_le _).trans ?_)), fun x ↦ ?_⟩
  · rw [Multiset.map_map]
    exact (Multiset.sum_map_le_sum_map _ id (fun i _ ↦ hp i)).trans
      (by rw [Multiset.map_id, σ.partition.parts_sum, Fintype.card_fin])
  · simp only [eval_mul, eval_finsetSum, eval_multiset_prod, Multiset.map_map, Function.comp_def,
      signedFrob, Fintype.sum_option, p, eval_C, eval_add, eval_pow, eval_X, Option.elim_none,
      Option.elim_some]
    rfl

variable {f : Perm (Fin μ.card) → ℂ}
  (hF : ∀ (d : ℕ) (z : Fin d → ℂ),
    μ.haglundSigned (t : ℂ) q (fun _ ↦ false) z =
      (μ.card.factorial : ℂ)⁻¹ * ∑ σ, f σ *
        (σ.partition.parts.map fun k ↦ ∑ i, z i ^ k).prod)

include hF in
private lemma haglundSigned_eq_signedFrob {α : Type} [Fintype α] (neg : α → Bool) (z : α → ℂ) :
    μ.haglundSigned (t : ℂ) q neg z = signedFrob f neg z := by
  apply sub_eq_zero.mp
  refine signed_zero μ.card (fun b x ↦ μ.haglundSigned t q b x - signedFrob f b x)
    ?_ ?_ ?_ ?_ ?_ neg z
  · intro α β _ _ e b x
    have h (k : ℕ) := e.sum_comp (fun i ↦ (if b i then -1 else 1) * x i ^ k)
    rw [haglundSigned_equiv]
    simp only [signedFrob, Function.comp_apply, h]
  · intro α _ b x c
    rw [haglundSigned_option_zero, sub_right_inj]
    unfold signedFrob
    congr 1
    refine sum_congr rfl fun σ _ ↦ congrArg (f σ * ·) (congrArg Multiset.prod ?_)
    refine Multiset.map_congr rfl fun k hk ↦ ?_
    simp only [Fintype.sum_option, Option.elim_none, Option.elim_some,
      zero_pow (σ.partition.parts_pos hk).ne', mul_zero, zero_add]
    rfl
  · intro α _ b x y
    rw [haglundSigned_cancel]
    simp only [signedFrob, Fintype.sum_option, Option.elim_none, Option.elim_some,
      Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul, neg_add_cancel_left]
    rfl
  · intro α _ b x c
    obtain ⟨p, hd, hP⟩ := haglundSigned_polynomial μ t q b x c
    obtain ⟨r, hr, hR⟩ := signedFrob_polynomial f b x c
    exact ⟨p - r, (Polynomial.natDegree_sub_le p r).trans (max_le hd hr), fun y ↦ by
      rw [Polynomial.eval_sub, hP, hR]⟩
  · intro d z
    simp [hF, signedFrob]

include hF in
private lemma haglundSigned_sub_one (u : ℝ) (z : Fin d → ℂ) :
    μ.haglundSigned (t : ℂ) q Prod.snd
      (fun p : Fin d × Bool ↦ if p.2 then z p.1 else u * z p.1) =
      (μ.card.factorial : ℂ)⁻¹ * ∑ σ, f σ * cycleFactor u σ *
        (σ.partition.parts.map fun k ↦ ∑ i, z i ^ k).prod := by
  rw [haglundSigned_eq_signedFrob hF, signedFrob]
  congr 1
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [cycleFactor_def, mul_assoc, ← Multiset.prod_map_mul]
  refine congrArg (f σ * ·) (congrArg Multiset.prod (Multiset.map_congr rfl fun k _ ↦ ?_))
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, mul_pow]
  ring

/-! ### Extracting the coefficient of a column word -/

open MvPolynomial

/-- Two words of the same content have conjugate stabilizers. -/
private lemma stabilizer_sum_eq (g : Perm (Fin n) → ℂ)
    (hg : g ∈ ClassFunction ℂ _) {x y : Fin n → Fin d}
    (hy : occCount y = occCount x) :
    (∑ σ : Perm (Fin n), if ∀ i, y (σ i) = y i then g σ else 0) =
      ∑ σ : Perm (Fin n), if ∀ i, x (σ i) = x i then g σ else 0 := by
  obtain ⟨π, hπ⟩ := Function.exists_perm_of_occCount_eq (congrFun hy)
  refine Fintype.sum_equiv (MulAut.conj π).toEquiv _ _ fun σ ↦ ?_
  refine if_congr ?_ (ClassFunction.mem_iff.mp hg σ π).symm rfl
  symm
  rw [← π.forall_congr_right, ← hπ]
  simp

/-- Extracting the coefficient of a word in the characteristic map counts its
rearrangements, each weighted by the same sum over the stabilizer. -/
private lemma coeff_stabilizer (g : Perm (Fin n) → ℂ)
    (hg : g ∈ ClassFunction ℂ _) (x : Fin n → Fin d) :
    (∑ σ, C (g σ) * psumPart (Fin d) ℂ σ.partition).coeff
      (Finsupp.equivFunOnFinite.symm (occCount x)) =
    ((univ.filter fun y : Fin n → Fin d ↦ occCount y = occCount x).card : ℂ) *
      ∑ σ : Perm (Fin n), if ∀ i, x (σ i) = x i then g σ else 0 := by
  rw [coeff_sum, ← nsmul_eq_mul, ← sum_const]
  let S := univ.filter fun y : Fin n → Fin d ↦ occCount y = occCount x
  calc
    _ = ∑ σ : Perm (Fin n), ∑ y ∈ S, if ∀ i, y (σ i) = y i then g σ else 0 := by
      refine sum_congr rfl fun σ _ ↦ ?_
      rw [coeff_C_mul, coeff_psumPart_partition, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      congr 3
      ext y
      simp [S, funext_iff, ← occCount_eq_card_filter, and_comm]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun y hy ↦ stabilizer_sum_eq g hg (mem_filter.mp hy).2

/-- A missing content in the filling expansion gives a vanishing sum over
the stabilizer of any word of that content. -/
private lemma stabilizer_sum_zero (g : Perm (Fin n) → ℂ)
    (hg : g ∈ ClassFunction ℂ _) (x : Fin n → Fin d)
    (w : (↥μ.cells → Fin d) → ℂ)
    (he : ∀ z : Fin d → ℂ, (n.factorial : ℂ)⁻¹ * ∑ σ, g σ *
      (σ.partition.parts.map fun k ↦ ∑ i, z i ^ k).prod =
      ∑ y, w y * ∏ i, z (y i))
    (hw : ∀ y, w y ≠ 0 → occCount y ≠ occCount x) :
    (∑ σ : Perm (Fin n), if ∀ i, x (σ i) = x i then g σ else 0) = 0 := by
  let c := Finsupp.equivFunOnFinite (α := Fin d) (M := ℕ)
  have h : C (n.factorial : ℂ)⁻¹ * ∑ σ, C (g σ) * psumPart (Fin d) ℂ σ.partition =
      ∑ y, monomial (c.symm (occCount y)) (w y) := by
    refine MvPolynomial.funext fun z ↦ ?_
    simp only [map_mul, eval_C, map_sum, eval_psumPart, he]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
    exact congrArg (w y * ·) (prod_occCount_pow y (fun _ ↦ mem_univ _) z).symm
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hm : ((univ.filter fun y : Fin n → Fin d ↦ occCount y = occCount x).card : ℂ) ≠ 0 := by
    rw [Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero, card_pos]
    exact ⟨x, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  apply mul_left_cancel₀ hm
  rw [mul_zero, ← coeff_stabilizer g hg]
  apply mul_left_cancel₀ (inv_ne_zero hn)
  rw [mul_zero, ← coeff_C_mul, h, coeff_sum]
  refine sum_eq_zero fun y _ ↦ ?_
  rw [coeff_monomial]
  split
  · next hy => exact not_ne_iff.mp fun h ↦ hw y h (c.symm.injective hy).symm
  · rfl

include hF in
private lemma column_sum_zero (hclass : f ∈ ClassFunction ℂ _)
    (u : ℝ) (e : Fin μ.card ≃ ↥ν.cells)
    (w : (↥μ.cells → Fin ν.card) → ℂ)
    (he : ∀ z : Fin ν.card → ℂ, μ.haglundSigned (t : ℂ) q Prod.snd
      (fun p : Fin ν.card × Bool ↦ if p.2 then z p.1 else u * z p.1) =
      ∑ y, w y * ∏ v, z (y v))
    (hw : ∀ y, w y ≠ 0 → ∀ π : ↥μ.cells ≃ ↥ν.cells, ¬∀ v, (π v).val.2 = (y v).val) :
    (∑ σ : Perm (Fin μ.card), if ∀ i, (e (σ i)).val.2 = (e i).val.2
      then f σ * cycleFactor u σ else 0) = 0 := by
  let x (i : Fin μ.card) : Fin ν.card :=
    ⟨(e i).val.2, (mem_iff_lt_rowLen.mp (e i).property).trans_le (ν.rowLen_le_card _)⟩
  let g (σ : Perm (Fin μ.card)) := f σ * cycleFactor u σ
  have hg : g ∈ ClassFunction ℂ _ := mul_cycleFactor_mem hclass u
  have hw' (y) (hy : w y ≠ 0) : occCount y ≠ occCount x := by
    intro h
    obtain ⟨π, hπ⟩ := Function.exists_equiv_of_occCount_eq (congrFun h)
    exact hw y hy (π.trans e) fun v ↦ congrArg Fin.val (congrFun hπ v)
  have hz := stabilizer_sum_zero g hg x w
    (fun z ↦ (haglundSigned_sub_one hF u z).symm.trans (he z)) hw'
  simpa only [g, x, Fin.mk.injEq] using hz

/-- The two triangularity conditions for the character of the
Haglund–Haiman–Loehr filling sum, in column form. -/
theorem columnVanishing_haglund {μ : YoungDiagram} {t q : ℝ} (hq : q ≠ 0)
    {f : Perm (Fin μ.card) → ℂ}
    (hclass : f ∈ ClassFunction ℂ _)
    (hF : ∀ (d : ℕ) (z : Fin d → ℂ),
      μ.haglundSigned (t : ℂ) q (fun _ ↦ false) z =
        (μ.card.factorial : ℂ)⁻¹ * ∑ σ, f σ *
          (σ.partition.parts.map fun k ↦ ∑ i, z i ^ k).prod) :
    ColumnVanishing μ q f ∧ ColumnVanishing μ.transpose t f := by
  rw [columnVanishing_iff, columnVanishing_iff]
  constructor
  · intro ν e hne hle
    obtain ⟨w, he, hw⟩ := μ.haglundSigned_q_sub_one t q ν.card
    refine column_sum_zero hF hclass q e w he fun y hy π hπ ↦ ?_
    apply hle.not_gt
    refine contentSum_lt_of_injective (Equiv.refl _) π ?_ hne.symm
    intro i j h
    obtain ⟨hr, hc⟩ := Prod.mk.inj h
    exact hw y hy i j hr (Fin.ext ((hπ i).symm.trans (hc.trans (hπ j))))
  · intro ν e hne hle
    obtain ⟨w, he, hw⟩ := μ.haglundSigned_t_sub_one t q (by exact_mod_cast hq) ν.card
    refine column_sum_zero hF hclass t e w he fun y hy π hπ ↦ ?_
    exact hle.not_gt (contentSum_lt_of_row_le_col π (fun i ↦ (hw y hy i).trans_eq (hπ i).symm) hne)

end

end PaperLib.GarsiaHaiman
