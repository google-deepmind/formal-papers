module

public import PaperLib.Computability.CountingComplexity.Stockmeyer
public import PaperLib.Computability.CountingComplexity.BPOddP

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Toda's Part 1, Modulus-Amplifying Polynomials, and Tarui's Theorem

This module proves Toda's randomized parity inclusion ($\mathrm{PH} \subseteq
\mathrm{BP}\cdot\oplus\mathrm{P}$), develops Toda's modulus-amplifying polynomial
$P(y) = 3 y^4 + 4 y^3$ and the closure of `#P` under $O(\log n)$-fold iteration of $P$ via
breadth-first 4-ary witness trees, constructs the `#P` representation of MSB-first binary values
`valMSB` and a polynomial-time binary pair codec, and establishes **Tarui's theorem**
($\mathrm{PH} \subseteq \mathrm{NP}^{\mathrm{C}_{=}\mathrm{P}}$) together with its collapse
corollary ($\mathrm{C}_{=}\mathrm{P} \subseteq \mathrm{coNP} \implies \mathrm{PH} =
\Sigma_2^{\mathrm{p}}$). All results are proved under standard Lean axioms.

## Main declarations

- **Toda Part 1**: `Computability.inSigmaPAlt_hasBPOddP`, `Computability.inPH_hasBPOddP`.
- **Modulus amplification**: `Computability.todaPoly`, `Computability.todaPoly_def`,
  `Computability.todaPoly_zero`, `Computability.todaPoly_dvd_of_dvd`,
  `Computability.todaPoly_succ_dvd_of_succ_dvd`, `Computability.todaPoly_iter_even`,
  `Computability.todaPoly_iter_odd`, `Computability.exists_toda_sharpP_witness`.
- **Binary values & pair codec**: `Computability.valMSB`, `Computability.valMSB_def`,
  `Computability.valMSB_nil`, `Computability.valMSB_cons`, `Computability.valMSB_append`,
  `Computability.valMSB_replicate_false`, `Computability.valMSB_append_replicate_false`,
  `Computability.valMSB_lt_two_pow`, `Computability.exists_valMSB_eq`,
  `Computability.valMSB_div_pow_mod_two`, `Computability.valMSB_inj_of_length_eq`,
  `Computability.inSharpP_valMSB`, `Computability.encPairBool`, `Computability.encPairBool_def`,
  `Computability.decPairBoolFst`, `Computability.decPairBoolSnd`,
  `Computability.decPairBoolFst_encPairBool`, `Computability.decPairBoolSnd_encPairBool`,
  `Computability.computableInPolyTime_encPairBool`,
  `Computability.computableInPolyTime_decPairBoolFst`,
  `Computability.computableInPolyTime_decPairBoolSnd`.
- **Tarui's theorem, collapse & witness**: `Computability.inPH_inNPOracleClass_CeqP`,
  `Computability.inPH_iff_inSigmaP_two_of_ceqP_sub_coNP`, `Computability.exists_tarui_witness`.

## References

* Christian Ikenmeyer, Igor Pak, Greta Panova, *Positivity of the Symmetric Group Characters Is
  as Hard as the Polynomial Time Hierarchy*, arXiv:2207.05423 (2023) (source licensed under CC
  BY 4.0).
-/

public section
namespace Computability
/-! ### Section 1: Toda Part 1 ($\mathrm{PH} \subseteq \mathrm{BP}\cdot\oplus\mathrm{P}$) -/
section TodaPartOne
/-- Every alternating level `InSigmaPAlt ea k` lies in `HasBPOddP ea`. -/
theorem inSigmaPAlt_hasBPOddP {α αΓ : Type} {ea : α → List αΓ} {k : ℕ} {L : Set α}
    (hL : InSigmaPAlt ea k L) : HasBPOddP ea L := by
  induction k generalizing α αΓ with
  | zero => exact HasBPOddP.of_inP (inSigmaPAlt_zero.mp hL)
  | succ k ih =>
    rcases inSigmaPAlt_succ.mp hL with ⟨q, S, hSc, hL⟩
    exact HasBPOddP.exists_bits (by simpa only [compl_compl] using (ih hSc).compl) hL

/-- Toda's Theorem (Part 1): $\mathrm{PH} \subseteq \mathrm{BP}\cdot\oplus\mathrm{P}$ over any
finite-alphabet encoding `ea`. -/
theorem inPH_hasBPOddP {α αΓ : Type} {ea : α → List αΓ} {L : Set α} (hL : InPH ea L) :
    HasBPOddP ea L :=
  let ⟨_, hk⟩ := inPH_iff.mp hL; inSigmaPAlt_hasBPOddP (inSigmaP_iff_inSigmaPAlt.mp hk)
end TodaPartOne
/-! ### Section 2: Toda's Modulus-Amplifying Polynomial -/
section ModulusAmplification
/-- Toda's modulus-amplifying polynomial $P(y) = 3 y^4 + 4 y^3$. -/
def todaPoly (y : ℕ) : ℕ := 3 * y ^ 4 + 4 * y ^ 3

/-- Definitional unfolding of `todaPoly`. -/
lemma todaPoly_def (y : ℕ) : todaPoly y = 3 * y ^ 4 + 4 * y ^ 3 := by rfl

@[simp, grind =] lemma todaPoly_zero : todaPoly 0 = 0 := by rfl

/-- Zero-congruence squaring: $2^k \mid y \implies 2^{2k} \mid P(y)$. -/
theorem todaPoly_dvd_of_dvd {k y : ℕ} (h : 2 ^ k ∣ y) : 2 ^ (2 * k) ∣ todaPoly y := by
  rcases h with ⟨m, rfl⟩
  refine ⟨3 * (2 ^ k) ^ 2 * m ^ 4 + 4 * 2 ^ k * m ^ 3, ?_⟩
  rw [todaPoly_def, show 2 * k = k * 2 by omega, pow_mul]; ring

/-- Minus-one congruence squaring: $2^k \mid y + 1 \implies 2^{2k} \mid P(y) + 1$. -/
theorem todaPoly_succ_dvd_of_succ_dvd {k y : ℕ} (h : 2 ^ k ∣ y + 1) :
    2 ^ (2 * k) ∣ todaPoly y + 1 := by
  rcases h with ⟨m, hm⟩; rw [← Int.ofNat_dvd]
  have hz : ((todaPoly y + 1 : ℕ) : ℤ) =
      (((y + 1 : ℕ) : ℤ) ^ 2) * (3 * (y : ℤ) ^ 2 - 2 * (y : ℤ) + 1) := by
    simp only [todaPoly_def]; push_cast; ring
  rw [hz, hm]; refine ⟨(m : ℤ) ^ 2 * (3 * (y : ℤ) ^ 2 - 2 * (y : ℤ) + 1), ?_⟩
  push_cast; rw [show 2 * k = k * 2 by omega, pow_mul]; ring

/-- Iterated modulus amplification on even integers: $2^{2^d} \mid P^{[d]}(y)$. -/
theorem todaPoly_iter_even (d : ℕ) {y : ℕ} (hy : Even y) : 2 ^ (2 ^ d) ∣ todaPoly^[d] y := by
  induction d with
  | zero => simpa using even_iff_two_dvd.mp hy
  | succ d ih => rw [Function.iterate_succ_apply', pow_succ']; exact todaPoly_dvd_of_dvd ih

/-- Iterated modulus amplification on odd integers: $2^{2^d} \mid P^{[d]}(y) + 1$. -/
theorem todaPoly_iter_odd (d : ℕ) {y : ℕ} (hy : Odd y) : 2 ^ (2 ^ d) ∣ todaPoly^[d] y + 1 := by
  induction d with
  | zero => rcases hy with ⟨m, rfl⟩; exact ⟨m + 1, by simp; omega⟩
  | succ d ih =>
    rw [Function.iterate_succ_apply', pow_succ']; exact todaPoly_succ_dvd_of_succ_dvd ih
end ModulusAmplification
/-! ### Section 3: Internal Polynomial-Time Helpers and 4-ary Witness Trees -/
section PolyHelpers
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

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

private lemma pappend {f g : α → List Bool}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea (id : List Bool → List Bool) g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

private lemma pslice [Finite αΓ] {w : α → List Bool} {start len : α → ℕ}
    (hw : ComputableInPolyTime ea (id : List Bool → List Bool) w)
    (hstart : ComputableInPolyTime ea unaryUnit start)
    (hlen : ComputableInPolyTime ea unaryUnit len) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ ((w x).drop (start x)).take (len x)) := by
  have hrem := psub (hw.comp (computableInPolyTime_length (id : List Bool → List Bool))) hstart
  have hmin : ComputableInPolyTime ea unaryUnit (fun x ↦ min (len x) ((w x).length - start x)) :=
    (ComputableInPolyTime.ite (ple hlen hrem) hlen hrem).of_eq fun x ↦ by
      by_cases h : len x ≤ (w x).length - start x <;> simp [h]; omega
  refine (hmin.build_bool_list
    (pgetD (pfst.comp hw) (padd (pfst.comp hstart) psnd))).of_eq fun x ↦ ?_
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [List.length_map, List.length_range, lt_min_iff] at hi
  simp [List.getElem_take, List.getElem_drop, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show start x + i < (w x).length by omega)]

private lemma pow2_clog_le_two_mul (m : ℕ) (hm : 1 ≤ m) : 2 ^ Nat.clog 2 m ≤ 2 * m := by
  set d := Nat.clog 2 m
  rcases Nat.eq_zero_or_pos d with hd | hd
  · rw [hd, pow_zero]; omega
  · have hlt : 2 ^ (d - 1) < m := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (by omega)
    have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
    omega

private lemma computableInPolyTime_pow2_clog :
    ComputableInPolyTime unaryUnit unaryUnit (fun m ↦ 2 ^ Nat.clog 2 m) := by
  let encS := encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool)
  let step : (ℕ × ℕ) × List Bool → List Bool :=
    fun p ↦ if p.2.length < p.1.1 then p.2 ++ p.2 else p.2
  have hstep : ComputableInPolyTime encS (id : List Bool → List Bool) step :=
    (ComputableInPolyTime.ite
      (plt (psnd.comp (computableInPolyTime_length id)) (pfst.comp pfst))
      (pappend psnd psnd) psnd).of_eq fun _ ↦ by simp [step]
  have hinv : ∀ m k : ℕ, (iterUnary step (fun _ ↦ [true]) m k).length =
      2 ^ min k (Nat.clog 2 m) := fun m k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterUnary_succ]; dsimp only [step]
      by_cases hk : k < Nat.clog 2 m
      · have h1 : min k (Nat.clog 2 m) = k := min_eq_left hk.le
        have h2 : min (k + 1) (Nat.clog 2 m) = k + 1 := min_eq_left hk
        have hlt : 2 ^ k < m := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp hk
        rw [ih, h1, h2, ite_eq_left hlt, List.length_append, ih, h1, pow_succ]; omega
      · have hge : Nat.clog 2 m ≤ k := Nat.le_of_not_lt hk
        have h1 : min k (Nat.clog 2 m) = Nat.clog 2 m := min_eq_right hge
        have h2 : min (k + 1) (Nat.clog 2 m) = Nat.clog 2 m := min_eq_right (by omega)
        rw [ih, h1, h2, ite_eq_right (Nat.not_lt.mpr (Nat.le_pow_clog (by decide) m)), ih, h1]
  have hiter := (computableInPolyTime_id unaryUnit).iterate_unary (pconst [true]) hstep
    (Polynomial.C 2 * Polynomial.X + Polynomial.C 1) fun m j _ ↦ by
      rw [hinv m j]; simp only [length_unaryUnit, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · exact (Nat.pow_le_pow_right (by decide) (min_le_right j _)).trans
          ((pow2_clog_le_two_mul m hm).trans (Nat.le_succ _))
  refine (hiter.comp (computableInPolyTime_length id)).of_eq fun m ↦ ?_
  dsimp only [Function.comp_apply, id_eq]; rw [hinv m m, min_eq_right
    ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.le_of_lt Nat.lt_two_pow_self))]

/-! #### 4-ary BFS internal-tree polynomial identity (bottom-layer stripping) -/

private def nInt : ℕ → ℕ | 0 => 0 | d + 1 => 4 * nInt d + 1

private lemma three_mul_nInt (d : ℕ) : 3 * nInt d + 1 = 4 ^ d := by
  induction d with | zero => rfl | succ d ih => simp only [nInt, pow_succ']; omega

private lemma nInt_eq_div (d : ℕ) : nInt d = (4 ^ d - 1) / 3 := by have := three_mul_nInt d; omega

private lemma nInt_succ_eq_add_pow (d : ℕ) : nInt (d + 1) = nInt d + 4 ^ d := by
  have := three_mul_nInt d; simp only [nInt]; omega

private lemma nInt_le_pow (d : ℕ) : nInt d ≤ 4 ^ d := by have := three_mul_nInt d; omega

private lemma nInt_pos_succ (d : ℕ) : 0 < nInt (d + 1) := by simp [nInt]

private lemma nInt_lt_succ {d x : ℕ} (h : x < nInt d) : x < nInt (d + 1) := by
  have := nInt_succ_eq_add_pow d; have h4 : 0 < 4 ^ d := Nat.pow_pos (by decide); omega

private def chValid (c : Fin 3 → Bool) : Bool := !(c 0 && c 1 && c 2)

private def chZero (c : Fin 3 → Bool) : Bool := !(c 0) && !(c 1) && !(c 2)

private def chFour (c : Fin 3 → Bool) : Bool := !(c 0) && !(c 1 && c 2)

private lemma sum_chValid_weight (Y : ℕ) :
    ∑ c ∈ (Finset.univ.filter fun c : Fin 3 → Bool ↦ chValid c = true),
      (if chFour c then Y ^ 4 else Y ^ 3) = todaPoly Y := by
  have h1 : (Finset.univ.filter fun c : Fin 3 → Bool ↦ chValid c = true ∧ chFour c = true).card =
      3 := by decide
  have h2 : (Finset.univ.filter fun c : Fin 3 → Bool ↦ chValid c = true ∧ chFour c = false).card =
      4 := by decide
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun c ↦ chFour c = true)]
  have s1 : ∑ c ∈ (Finset.univ.filter fun c : Fin 3 → Bool ↦ chValid c = true).filter
      (fun c ↦ chFour c = true), (if chFour c then Y ^ 4 else Y ^ 3) = 3 * Y ^ 4 := by
    rw [Finset.sum_congr rfl fun c hc ↦ ite_eq_left (Finset.mem_filter.mp hc).2,
      Finset.sum_const, smul_eq_mul, Finset.filter_filter, h1]
  have s2 : ∑ c ∈ (Finset.univ.filter fun c : Fin 3 → Bool ↦ chValid c = true).filter
      (fun c ↦ ¬ chFour c = true), (if chFour c then Y ^ 4 else Y ^ 3) = 4 * Y ^ 3 := by
    rw [Finset.sum_congr rfl fun c hc ↦ ite_eq_right (Finset.mem_filter.mp hc).2,
      Finset.sum_const, smul_eq_mul, Finset.filter_filter]
    have heq : (Finset.univ.filter fun c : Fin 3 → Bool ↦ chValid c = true ∧ ¬ chFour c = true) =
        Finset.univ.filter fun c : Fin 3 → Bool ↦ chValid c = true ∧ chFour c = false := by
      ext c; simp
    rw [heq, h2]
  rw [s1, s2, todaPoly_def]

private lemma card_chZero_eq_one :
    (Finset.univ.filter fun c : Fin 3 → Bool ↦ chZero c = true).card = 1 := by decide

private abbrev IntState (d : ℕ) : Type :=
  (Fin (nInt (d + 1)) → Bool) × (Fin (nInt d) → Fin 3 → Bool)

private abbrev ValidInt (d : ℕ) (t : IntState d) : Prop :=
  t.1 ⟨0, nInt_pos_succ d⟩ = true ∧
  (∀ v : Fin (nInt d),
    if t.1 ⟨v.val, nInt_lt_succ v.isLt⟩ then chValid (t.2 v) = true else chZero (t.2 v) = true) ∧
  (∀ v : Fin (nInt (d + 1)), (hv : 0 < v.val) →
    t.1 v = (t.1 ⟨(v.val - 1) / 4, by have := v.isLt; simp only [nInt] at this ⊢; omega⟩ &&
      (decide ((v.val - 1) % 4 < 3) ||
        chFour (t.2 ⟨(v.val - 1) / 4, by have := v.isLt; simp only [nInt] at this; omega⟩))))

private def leafCount (d : ℕ) (act : Fin (nInt (d + 1)) → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin (4 ^ d) ↦
    act ⟨nInt d + i.val, by have := nInt_succ_eq_add_pow d; omega⟩ = true).card

private lemma prod_sum_piFinset {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → Finset β) (g : ι → β → ℕ) :
    ∑ f ∈ Fintype.piFinset s, ∏ i : ι, g i (f i) = ∏ i : ι, ∑ b ∈ s i, g i b := by
  classical
  symm
  calc
    ∏ i : ι, ∑ b ∈ s i, g i b = ∏ i : ι, ∑ b : s i, g i b.val :=
      Finset.prod_congr rfl fun i _ ↦ (Finset.sum_coe_sort (s i) (g i)).symm
    _ = ∑ f : ∀ i : ι, s i, ∏ i : ι, g i (f i).val := Fintype.prod_sum fun i (b : s i) ↦ g i b.val
    _ = ∑ f ∈ Fintype.piFinset s, ∏ i : ι, g i (f i) :=
      Finset.sum_bij (fun f _ i ↦ (f i).val)
        (fun f _ ↦ Fintype.mem_piFinset.mpr fun i ↦ (f i).property)
        (fun _ _ _ _ h ↦ funext fun i ↦ Subtype.ext (congrFun h i))
        (fun f hf ↦ ⟨fun i ↦ ⟨f i, Fintype.mem_piFinset.mp hf i⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)

private lemma sum_validInt_pow_leafCount (d Y : ℕ) :
    ∑ t ∈ Finset.univ.filter (ValidInt d), Y ^ leafCount d t.1 = todaPoly^[d] Y := by
  induction d generalizing Y with
  | zero =>
    let z : IntState 0 := (fun _ ↦ true, fun v ↦ Fin.elim0 v)
    have hset : Finset.univ.filter (ValidInt 0) = {z} := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun h ↦ Prod.ext (funext fun i ↦ by fin_cases i; exact h.1)
        (funext fun v ↦ Fin.elim0 v), fun h ↦ h ▸ ⟨rfl, fun v ↦ Fin.elim0 v,
        fun v hv ↦ by fin_cases v; simp at hv⟩⟩
    rw [hset, Finset.sum_singleton]
    have hlc : leafCount 0 z.1 = 1 := by decide
    simp [hlc]
  | succ d ih =>
    rw [Function.iterate_succ_apply]
    let validCh : Finset (Fin 3 → Bool) := Finset.univ.filter fun c ↦ chValid c = true
    let zeroCh : Finset (Fin 3 → Bool) := Finset.univ.filter fun c ↦ chZero c = true
    let botChoice (act : Fin (nInt (d + 1)) → Bool) : Finset (Fin (4 ^ d) → Fin 3 → Bool) :=
      Fintype.piFinset fun i : Fin (4 ^ d) ↦
        if act ⟨nInt d + i.val, by have := nInt_succ_eq_add_pow d; omega⟩ then validCh else zeroCh
    let extState (t : IntState d) (cb : Fin (4 ^ d) → Fin 3 → Bool) : IntState (d + 1) :=
      (fun v ↦ if h : v.val < nInt (d + 1) then t.1 ⟨v.val, h⟩
        else
          have hv2 : v.val < nInt (d + 1) + 4 ^ (d + 1) := by
            have := nInt_succ_eq_add_pow (d + 1); have := v.isLt; omega
          let m := v.val - nInt (d + 1)
          have hi : m / 4 < 4 ^ d := by rw [pow_succ'] at hv2; omega
          t.1 ⟨nInt d + m / 4, by have := nInt_succ_eq_add_pow d; omega⟩ &&
            (decide (m % 4 < 3) || chFour (cb ⟨m / 4, hi⟩)),
       fun v ↦ if h : v.val < nInt d then t.2 ⟨v.val, h⟩
        else cb ⟨v.val - nInt d, by have := nInt_succ_eq_add_pow d; have := v.isLt; omega⟩)
    have hlc_ext : ∀ (t : IntState d) (cb : Fin (4 ^ d) → Fin 3 → Bool),
        leafCount (d + 1) (extState t cb).1 = ∑ i : Fin (4 ^ d),
          if t.1 ⟨nInt d + i.val, by have := nInt_succ_eq_add_pow d; omega⟩ then
            if chFour (cb i) then 4 else 3
          else 0 := fun t cb ↦ by
      let e : Fin (4 ^ (d + 1)) ≃ Fin (4 ^ d) × Fin 4 :=
        { toFun := fun m ↦ (⟨m.val / 4, Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using m.isLt)⟩,
            ⟨m.val % 4, Nat.mod_lt _ (by decide)⟩)
          invFun := fun p ↦ ⟨4 * p.1.val + p.2.val, by
            rw [pow_succ']; have := p.1.isLt; have := p.2.isLt; omega⟩
          left_inv := fun m ↦ Fin.ext (by dsimp only; omega)
          right_inv := fun p ↦ Prod.ext (Fin.ext (by dsimp only; have := p.2.isLt; omega))
            (Fin.ext (by dsimp only; have := p.2.isLt; omega)) }
      rw [leafCount]
      have hcard : (Finset.univ.filter fun m : Fin (4 ^ (d + 1)) ↦
          (extState t cb).1 ⟨nInt (d + 1) + m.val, by
            have := nInt_succ_eq_add_pow (d + 1); omega⟩ = true).card =
          ∑ i : Fin (4 ^ d), (Finset.univ.filter fun k : Fin 4 ↦
            (t.1 ⟨nInt d + i.val, by have := nInt_succ_eq_add_pow d; omega⟩ &&
              (decide (k.val < 3) || chFour (cb i))) = true).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun m _ ↦ ⟨(e m).1, (e m).2⟩) ?_ ?_ ?_
        · intro m hm; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
          exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, by simpa [extState, e] using hm⟩
        · intro m₁ _ m₂ _ h
          exact e.injective (Prod.ext (congrArg Sigma.fst h) (eq_of_heq (Sigma.mk.inj_iff.mp h).2))
        · intro ⟨i, k⟩ hp; rcases Finset.mem_sigma.mp hp with ⟨_, hk⟩
          refine ⟨e.symm (i, k), ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          have h4 : (4 * i.val + k.val) / 4 = i.val := by have := k.isLt; omega
          have hm4 : (4 * i.val + k.val) % 4 = k.val := by have := k.isLt; omega
          simpa [extState, e, h4, hm4] using hk
      rw [hcard]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      cases t.1 ⟨nInt d + i.val, by have := nInt_succ_eq_add_pow d; omega⟩ <;>
        cases chFour (cb i) <;> decide
    have hbij : ∑ t' ∈ Finset.univ.filter (ValidInt (d + 1)), Y ^ leafCount (d + 1) t'.1 =
        ∑ p ∈ (Finset.univ.filter (ValidInt d)).sigma (fun t ↦ botChoice t.1),
          Y ^ leafCount (d + 1) (extState p.1 p.2).1 := by
      symm
      refine Finset.sum_bij (fun p _ ↦ extState p.1 p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · rintro ⟨t, cb⟩ hp
        rcases Finset.mem_sigma.mp hp with ⟨ht, hcb⟩
        have ht' : ValidInt d t := (Finset.mem_filter.mp ht).2
        have hcb' := Fintype.mem_piFinset.mp hcb
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun v ↦ ?_, fun v hv ↦ ?_⟩
        · simp [extState, nInt_pos_succ d, ht'.1]
        · by_cases hv : v.val < nInt d
          · simp only [extState, v.isLt, hv, ↓reduceDIte]; exact ht'.2.1 ⟨v.val, hv⟩
          · have hi : v.val - nInt d < 4 ^ d := by
              have := nInt_succ_eq_add_pow d; have := v.isLt; omega
            have hbi := hcb' ⟨v.val - nInt d, hi⟩
            have hact : t.1 ⟨nInt d + (v.val - nInt d), by have := nInt_succ_eq_add_pow d; omega⟩ =
                t.1 v := congrArg t.1 (Fin.ext (by dsimp only; omega))
            simp only [extState, v.isLt, hv, ↓reduceDIte]; rw [hact] at hbi
            cases ha : t.1 v <;> simp only [ha, ↓reduceIte, Bool.false_eq_true] at hbi ⊢
            · exact (Finset.mem_filter.mp hbi).2
            · exact (Finset.mem_filter.mp hbi).2
        · by_cases hv1 : v.val < nInt (d + 1)
          · have hpd : (v.val - 1) / 4 < nInt d := by simp only [nInt] at hv1; omega
            have hp1 : (v.val - 1) / 4 < nInt (d + 1) := nInt_lt_succ hpd
            simp only [extState, hv1, hp1, hpd, ↓reduceDIte]; exact ht'.2.2 ⟨v.val, hv1⟩ hv
          · have hpar_eq : (v.val - 1) / 4 = nInt d + (v.val - nInt (d + 1)) / 4 := by
              simp only [nInt] at hv1 ⊢; omega
            have hmod_eq : (v.val - 1) % 4 = (v.val - nInt (d + 1)) % 4 := by
              simp only [nInt] at hv1 ⊢; omega
            have hp_lt : (v.val - 1) / 4 < nInt (d + 1) := by
              have := v.isLt; simp only [nInt] at this ⊢; omega
            simp only [extState, hv1, hp_lt, show ¬ (v.val - 1) / 4 < nInt d by omega, ↓reduceDIte,
              hmod_eq]
            have ha : t.1 ⟨nInt d + (v.val - nInt (d + 1)) / 4, by
                have := nInt_succ_eq_add_pow d; have := v.isLt; simp only [nInt] at this; omega⟩ =
                t.1 ⟨(v.val - 1) / 4, hp_lt⟩ := congrArg t.1 (Fin.ext hpar_eq.symm)
            have hc : cb ⟨(v.val - nInt (d + 1)) / 4, by
                have := v.isLt; have :=
                    nInt_succ_eq_add_pow (d + 1); rw [pow_succ'] at this; omega⟩ =
                cb ⟨(v.val - 1) / 4 - nInt d, by have := nInt_succ_eq_add_pow d; omega⟩ :=
              congrArg cb (Fin.ext (by dsimp only; omega))
            rw [ha, hc]
      · rintro ⟨t₁, cb₁⟩ _ ⟨t₂, cb₂⟩ _ heq
        have ht1 : t₁ = t₂ := Prod.ext
          (funext fun v ↦ by
            simpa [extState, v.isLt] using congrFun
                (congrArg Prod.fst heq) ⟨v.val, nInt_lt_succ v.isLt⟩)
          (funext fun v ↦ by
            simpa [extState, v.isLt] using congrFun
                (congrArg Prod.snd heq) ⟨v.val, nInt_lt_succ v.isLt⟩)
        have hcb : cb₁ = cb₂ := funext fun i ↦ by
          have := congrFun (congrArg Prod.snd heq)
            ⟨nInt d + i.val, by have := nInt_succ_eq_add_pow d; omega⟩
          simpa [extState, show ¬ nInt d + i.val < nInt d by omega] using this
        cases ht1; cases hcb; rfl
      · intro t' ht'
        have hv' : ValidInt (d + 1) t' := (Finset.mem_filter.mp ht').2
        let t : IntState d :=
          (fun v ↦ t'.1 ⟨v.val, nInt_lt_succ v.isLt⟩, fun v ↦ t'.2 ⟨v.val, nInt_lt_succ v.isLt⟩)
        let cb : Fin (4 ^ d) → Fin 3 → Bool :=
          fun i ↦ t'.2 ⟨nInt d + i.val, by have := nInt_succ_eq_add_pow d; omega⟩
        refine ⟨⟨t, cb⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨hv'.1, fun v ↦ hv'.2.1 ⟨v.val, nInt_lt_succ v.isLt⟩,
              fun v hv ↦ hv'.2.2 ⟨v.val, nInt_lt_succ v.isLt⟩ hv⟩⟩,
            Fintype.mem_piFinset.mpr fun i ↦ ?_⟩, ?_⟩
        · have h : (if t.1 ⟨nInt d + i.val, by have := nInt_succ_eq_add_pow d; omega⟩ then
              chValid (cb i) = true else chZero (cb i) = true) :=
            hv'.2.1 ⟨nInt d + i.val, by have := nInt_succ_eq_add_pow d; omega⟩
          cases ha : t.1 ⟨nInt d + i.val, by have := nInt_succ_eq_add_pow d; omega⟩ <;>
            simp only [ha, Bool.false_eq_true, ↓reduceIte, validCh, zeroCh, Finset.mem_filter,
              Finset.mem_univ, true_and] at h ⊢ <;> exact h
        · refine Prod.ext (funext fun v ↦ ?_) (funext fun v ↦ ?_)
          · by_cases hv1 : v.val < nInt (d + 1)
            · simp [extState, hv1, t]
            · simp only [extState, hv1, ↓reduceDIte, t, cb]
              have hpar := hv'.2.2 v (by have := nInt_pos_succ d; omega)
              have hpar_eq : (v.val - 1) / 4 = nInt d + (v.val - nInt (d + 1)) / 4 := by
                simp only [nInt] at hv1 ⊢; omega
              have hmod_eq : (v.val - 1) % 4 = (v.val - nInt (d + 1)) % 4 := by
                simp only [nInt] at hv1 ⊢; omega
              have ha : t'.1 ⟨nInt d + (v.val - nInt (d + 1)) / 4, by
                  have := v.isLt; simp only [nInt] at this ⊢; omega⟩ =
                  t'.1 ⟨(v.val - 1) / 4, by have := v.isLt; simp only [nInt] at this ⊢; omega⟩ :=
                congrArg t'.1 (Fin.ext hpar_eq.symm)
              have hc : t'.2 ⟨nInt d + (v.val - nInt (d + 1)) / 4, by
                  have := v.isLt; simp only [nInt] at this ⊢; omega⟩ =
                  t'.2 ⟨(v.val - 1) / 4, by have := v.isLt; simp only [nInt] at this ⊢; omega⟩ :=
                congrArg t'.2 (Fin.ext hpar_eq.symm)
              rw [hpar, hmod_eq, ha, hc]
          · by_cases hv1 : v.val < nInt d
            · simp [extState, hv1, t]
            · simp only [extState, hv1, ↓reduceDIte, cb]
              exact congrArg t'.2 (Fin.ext (by dsimp only; omega))
    rw [hbij, Finset.sum_sigma]
    have hinner : ∀ t ∈ Finset.univ.filter (ValidInt d),
        ∑ cb ∈ botChoice t.1, Y ^ leafCount (d + 1) (extState t cb).1 =
          (todaPoly Y) ^ leafCount d t.1 := fun t _ ↦ by
      have hpow : ∀ cb, Y ^ leafCount (d + 1) (extState t cb).1 =
          ∏ i : Fin (4 ^ d),
            if t.1 ⟨nInt d + i.val, by have := nInt_succ_eq_add_pow d; omega⟩ then
              if chFour (cb i) then Y ^ 4 else Y ^ 3
            else 1 := fun cb ↦ by
        rw [hlc_ext, ← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        cases t.1 ⟨nInt d + i.val, by have := nInt_succ_eq_add_pow d; omega⟩ <;>
          cases chFour (cb i) <;> simp
      simp_rw [hpow]
      have hps :
          ∑ cb ∈ botChoice t.1, ∏ i : Fin (4 ^ d),
            (if t.1 ⟨nInt d + i.val, by have := nInt_succ_eq_add_pow d; omega⟩ then
              if chFour (cb i) then Y ^ 4 else Y ^ 3 else 1) =
          ∏ i : Fin (4 ^ d), ∑ c ∈ (if t.1 ⟨nInt d + i.val,
              by have := nInt_succ_eq_add_pow d; omega⟩ then validCh else zeroCh),
            (if t.1 ⟨nInt d + i.val, by have := nInt_succ_eq_add_pow d; omega⟩ then
              if chFour c then Y ^ 4 else Y ^ 3 else 1) := by
        convert prod_sum_piFinset
          (fun i : Fin (4 ^ d) ↦
            if t.1 ⟨nInt d + i.val, by have := nInt_succ_eq_add_pow d; omega⟩ then
              validCh else zeroCh)
          (fun i c ↦
            if t.1 ⟨nInt d + i.val, by have := nInt_succ_eq_add_pow d; omega⟩ then
              if chFour c then Y ^ 4 else Y ^ 3 else 1)
      rw [hps]
      have hfac : ∀ i : Fin (4 ^ d),
          (∑ c ∈ (if t.1 ⟨nInt d + i.val, by have := nInt_succ_eq_add_pow d; omega⟩ then
              validCh else zeroCh),
            if t.1 ⟨nInt d + i.val, by have := nInt_succ_eq_add_pow d; omega⟩ then
              if chFour c then Y ^ 4 else Y ^ 3
            else 1) =
          if t.1 ⟨nInt d + i.val, by have := nInt_succ_eq_add_pow d; omega⟩ then
            todaPoly Y
          else 1 :=
        fun i ↦ by
          cases t.1 ⟨nInt d + i.val, by have := nInt_succ_eq_add_pow d; omega⟩
          · simp [zeroCh, card_chZero_eq_one]
          · simp [validCh, sum_chValid_weight]
      simp_rw [hfac]; rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]; rfl
    rw [Finset.sum_congr rfl hinner, ih (todaPoly Y)]

/-! #### Flat witness packing and `#P` closure under $O(\log n)$-iterated `todaPoly` -/

private def checkTreeFlat (L Nint Ntot Q : ℕ) (V : List Bool → Bool) (w : List Bool) : Bool :=
  let offCh := Ntot; let offLw := Ntot + 3 * Nint; let totLen := offLw + L * Q
  w.getD 0 false &&
  ((List.range Nint).all fun v ↦
    let b0 := w.getD (offCh + 3 * v) false
    let b1 := w.getD (offCh + 3 * v + 1) false
    let b2 := w.getD (offCh + 3 * v + 2) false
    if w.getD v false then !(b0 && b1 && b2) else !b0 && !b1 && !b2) &&
  ((List.range Ntot).all fun v ↦
    decide (v = 0) ||
      (w.getD v false == (w.getD ((v - 1) / 4) false &&
        (decide ((v - 1) % 4 < 3) ||
          (!(w.getD (offCh + 3 * ((v - 1) / 4)) false) &&
            !(w.getD (offCh + 3 * ((v - 1) / 4) + 1) false &&
              w.getD (offCh + 3 * ((v - 1) / 4) + 2) false)))))) &&
  ((List.range L).all fun i ↦
    if w.getD (Nint + i) false then V ((w.drop (offLw + i * Q)).take Q)
    else (List.range Q).all fun j ↦ !(w.getD (offLw + i * Q + j) false)) &&
  ((List.range w.length).all fun j ↦ decide (j < totLen) || !(w.getD j false))

private def unpackIntFlat (d Q W : ℕ) (hW : nInt (d + 1) + 3 * nInt d + 4 ^ d * Q ≤ W)
    (w : Fin W → Bool) : IntState d :=
  (fun v ↦ w ⟨v.val, by have := v.isLt; omega⟩,
   fun v c ↦ w ⟨nInt (d + 1) + 3 * v.val + c.val, by have := v.isLt; have := c.isLt; omega⟩)

private def unpackLwFlat (d Q W : ℕ) (hW : nInt (d + 1) + 3 * nInt d + 4 ^ d * Q ≤ W)
    (w : Fin W → Bool) : Fin (4 ^ d) → Fin Q → Bool := fun i j ↦
  w ⟨nInt (d + 1) + 3 * nInt d + i.val * Q + j.val, by
    have := Nat.mul_le_mul_right Q (Nat.succ_le_of_lt i.isLt)
    rw [Nat.add_one_mul] at this; have := j.isLt; omega⟩

private lemma getD_ofFn_eq {W : ℕ} (w : Fin W → Bool) {k : ℕ} (hk : k < W) :
    (List.ofFn w).getD k false = w ⟨k, hk⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hk])]; simp

private lemma checkTreeFlat_iff (d Q W : ℕ) (V : List Bool → Bool)
    (hW : nInt (d + 1) + 3 * nInt d + 4 ^ d * Q ≤ W) (w : Fin W → Bool) :
    checkTreeFlat (4 ^ d) (nInt d) (nInt (d + 1)) Q V (List.ofFn w) = true ↔
      ValidInt d (unpackIntFlat d Q W hW w) ∧
      (∀ i : Fin (4 ^ d),
        if (unpackIntFlat d Q W hW w).1 ⟨nInt d + i.val, by have := nInt_succ_eq_add_pow d; omega⟩
        then V (List.ofFn (unpackLwFlat d Q W hW w i)) = true
        else unpackLwFlat d Q W hW w i = fun _ ↦ false) ∧
      (∀ j : Fin W, nInt (d + 1) + 3 * nInt d + 4 ^ d * Q ≤ j.val → w j = false) := by
  have hslice : ∀ i : Fin (4 ^ d),
      ((List.ofFn w).drop (nInt (d + 1) + 3 * nInt d + i.val * Q)).take Q =
        List.ofFn (unpackLwFlat d Q W hW w i) := fun i ↦ by
    have hmul : (i.val + 1) * Q ≤ 4 ^ d * Q := Nat.mul_le_mul_right Q (Nat.succ_le_of_lt i.isLt)
    rw [Nat.add_one_mul] at hmul
    refine List.ext_getElem (by simp; omega) fun j hj _ ↦ ?_
    simp only [List.length_take, List.length_drop, List.length_ofFn, lt_min_iff] at hj
    simp [unpackLwFlat, Nat.add_assoc]
  simp only [checkTreeFlat, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.length_ofFn, ValidInt]
  constructor
  · rintro ⟨⟨⟨⟨hroot, hch⟩, hpar⟩, hlw⟩, hpad⟩
    refine ⟨⟨?_, fun v ↦ ?_, fun v hv ↦ ?_⟩, fun i ↦ ?_, fun j hj ↦ ?_⟩
    · rw [getD_ofFn_eq w (by have := nInt_pos_succ d; omega)] at hroot; exact hroot
    · have h := hch v.val v.isLt; have hv1 : v.val < W := by have := v.isLt; omega
      rw [getD_ofFn_eq w hv1, getD_ofFn_eq w (by have := v.isLt; omega),
        getD_ofFn_eq w (by have := v.isLt; omega), getD_ofFn_eq w (by have := v.isLt; omega)] at h
      cases ha : w ⟨v.val, hv1⟩ <;> simpa [unpackIntFlat, chValid, chZero, ha] using h
    · rcases hpar v.val v.isLt with hz | heq
      · omega
      · have hv1 : v.val < W := by have := v.isLt; omega
        have hpv : (v.val - 1) / 4 < nInt d := by have := v.isLt; simp only [nInt] at this; omega
        rw [getD_ofFn_eq w hv1, getD_ofFn_eq w (by omega), getD_ofFn_eq w (by omega),
          getD_ofFn_eq w (by omega), getD_ofFn_eq w (by omega)] at heq
        simpa [unpackIntFlat, chFour] using heq
    · have h := hlw i.val i.isLt
      have ha : nInt d + i.val < W := by have := nInt_succ_eq_add_pow d; omega
      rw [getD_ofFn_eq w ha] at h
      cases hact : w ⟨nInt d + i.val, ha⟩
      · simp only [hact, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, List.mem_range,
          Bool.not_eq_true'] at h
        change if w ⟨nInt d + i.val, ha⟩ = true then _ else _
        rw [hact]; simp only [Bool.false_eq_true, ↓reduceIte]; funext j
        have hjw : nInt (d + 1) + 3 * nInt d + i.val * Q + j.val < W := by
          have := Nat.mul_le_mul_right Q (Nat.succ_le_of_lt i.isLt)
          rw [Nat.add_one_mul] at this; have := j.isLt; omega
        have h' := h j.val j.isLt; rw [getD_ofFn_eq w hjw] at h'; exact h'
      · simp only [hact, ↓reduceIte] at h
        change if w ⟨nInt d + i.val, ha⟩ = true then _ else _
        rw [hact]; simp only [↓reduceIte]; rwa [hslice i] at h
    · rcases hpad j.val j.isLt with hlt | hfl
      · omega
      · rwa [getD_ofFn_eq w j.isLt] at hfl
  · rintro ⟨⟨hroot, hch, hpar⟩, hlw, hpad⟩
    refine ⟨⟨⟨⟨?_, fun v hv ↦ ?_⟩, fun v hv ↦ ?_⟩, fun i hi ↦ ?_⟩, fun j hj ↦ ?_⟩
    · rw [getD_ofFn_eq w (by have := nInt_pos_succ d; omega)]; exact hroot
    · have h := hch ⟨v, hv⟩; have hv1 : v < W := by omega
      rw [getD_ofFn_eq w hv1, getD_ofFn_eq w (by omega), getD_ofFn_eq w (by omega),
        getD_ofFn_eq w (by omega)]
      cases ha : w ⟨v, hv1⟩ <;> simpa [unpackIntFlat, chValid, chZero, ha] using h
    · rcases Nat.eq_zero_or_pos v with rfl | hvpos
      · exact Or.inl rfl
      · right; have h := hpar ⟨v, hv⟩ hvpos; have hv1 : v < W := by omega
        have hpv : (v - 1) / 4 < nInt d := by simp only [nInt] at hv; omega
        rw [getD_ofFn_eq w hv1, getD_ofFn_eq w (by omega), getD_ofFn_eq w (by omega),
          getD_ofFn_eq w (by omega), getD_ofFn_eq w (by omega)]
        simpa [unpackIntFlat, chFour] using h
    · have h := hlw ⟨i, hi⟩
      have ha : nInt d + i < W := by have := nInt_succ_eq_add_pow d; omega
      rw [getD_ofFn_eq w ha]
      change if w ⟨nInt d + i, ha⟩ = true then _ else _ at h
      cases hact : w ⟨nInt d + i, ha⟩ <;> simp only [hact, Bool.false_eq_true, ↓reduceIte] at h ⊢
      · rw [List.all_eq_true]; intro j hj; rw [List.mem_range] at hj
        have hjw : nInt (d + 1) + 3 * nInt d + i * Q + j < W := by
          have := Nat.mul_le_mul_right Q (Nat.succ_le_of_lt hi)
          rw [Nat.add_one_mul] at this; omega
        rw [getD_ofFn_eq w hjw]
        have hf : w ⟨nInt (d + 1) + 3 * nInt d + i * Q + j, hjw⟩ = false := congrFun h ⟨j, hj⟩
        simp [hf]
      · rwa [hslice ⟨i, hi⟩]
    · by_cases hlt : j < nInt (d + 1) + 3 * nInt d + 4 ^ d * Q
      · exact Or.inl hlt
      · right; rw [getD_ofFn_eq w hj]; exact hpad ⟨j, hj⟩ (Nat.le_of_not_lt hlt)

private lemma card_checkTreeFlat_eq (d Q W : ℕ) (V : List Bool → Bool)
    (hW : nInt (d + 1) + 3 * nInt d + 4 ^ d * Q ≤ W) :
    (Finset.univ.filter fun w : Fin W → Bool ↦
      checkTreeFlat (4 ^ d) (nInt d) (nInt (d + 1)) Q V (List.ofFn w) = true).card =
      todaPoly^[d] (Finset.univ.filter fun u : Fin Q → Bool ↦ V (List.ofFn u) = true).card := by
  let L := 4 ^ d; let Nint := nInt d; let Ntot := nInt (d + 1)
  let offLw := Ntot + 3 * Nint; let totLen := offLw + L * Q
  let goodLeaf : Finset (Fin Q → Bool) := Finset.univ.filter fun u ↦ V (List.ofFn u) = true
  let zeroLeaf : Finset (Fin Q → Bool) := {fun _ ↦ false}
  let leafSet (t : IntState d) : Finset (Fin L → Fin Q → Bool) :=
    Fintype.piFinset fun i : Fin L ↦
      if t.1 ⟨Nint + i.val, by have := nInt_succ_eq_add_pow d; omega⟩ then goodLeaf else zeroLeaf
  let pack (t : IntState d) (lw : Fin L → Fin Q → Bool) : Fin W → Bool := fun j ↦
    if h1 : j.val < Ntot then t.1 ⟨j.val, h1⟩
    else if h2 : j.val < offLw then
      t.2 ⟨(j.val - Ntot) / 3, by omega⟩ ⟨(j.val - Ntot) % 3, Nat.mod_lt _ (by decide)⟩
    else if h3 : j.val < totLen then
      have hQpos : 0 < Q := Nat.pos_of_ne_zero fun hQ0 ↦ by simp [totLen, hQ0] at h3; omega
      lw ⟨(j.val - offLw) / Q, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩
        ⟨(j.val - offLw) % Q, Nat.mod_lt _ hQpos⟩
    else false
  have hleft_int : ∀ t lw, unpackIntFlat d Q W hW (pack t lw) = t := fun t lw ↦ Prod.ext
    (funext fun v ↦ by
      dsimp only [unpackIntFlat, pack, Ntot, Nint, offLw, totLen, L]
      rw [dite_eq_left v.isLt])
    (funext fun v ↦ funext fun c ↦ by
      have h1 : ¬ nInt (d + 1) + 3 * v.val + c.val < nInt (d + 1) := by omega
      have h2 : nInt (d + 1) + 3 * v.val + c.val < nInt (d + 1) + 3 * nInt d := by
        have := v.isLt; have := c.isLt; omega
      dsimp only [unpackIntFlat, pack, Ntot, Nint, offLw, totLen, L]
      rw [dite_eq_right h1, dite_eq_left h2]
      exact congrArg₂ t.2 (Fin.ext (by dsimp only; have := c.isLt; omega))
        (Fin.ext (by dsimp only; have := c.isLt; omega)))
  have hleft_lw : ∀ t lw, unpackLwFlat d Q W hW (pack t lw) = lw := fun t lw ↦
    funext fun i ↦ funext fun j ↦ by
      have hQpos : 0 < Q := Nat.zero_lt_of_lt j.isLt
      have hmul : (i.val + 1) * Q ≤ 4 ^ d * Q := Nat.mul_le_mul_right Q (Nat.succ_le_of_lt i.isLt)
      rw [Nat.add_one_mul] at hmul
      have h1 : ¬ nInt (d + 1) + 3 * nInt d + i.val * Q + j.val < nInt (d + 1) := by omega
      have h2 : ¬ nInt (d + 1) + 3 * nInt d + i.val * Q + j.val < nInt (d + 1) + 3 * nInt d := by
          omega
      have h3 : nInt (d + 1) + 3 * nInt d + i.val * Q + j.val <
          nInt (d + 1) + 3 * nInt d + 4 ^ d * Q := by have := j.isLt; omega
      have hsub : nInt (d + 1) + 3 * nInt d + i.val * Q + j.val - (nInt (d + 1) + 3 * nInt d) =
          j.val + Q * i.val := by rw [Nat.add_assoc, Nat.add_sub_cancel_left, mul_comm, add_comm]
      dsimp only [unpackLwFlat, pack, Ntot, Nint, offLw, totLen, L]
      rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]
      exact congrArg₂ lw
        (Fin.ext (by
          dsimp only; rw [hsub, Nat.add_mul_div_left _ _ hQpos, Nat.div_eq_of_lt j.isLt, zero_add]))
        (Fin.ext (by dsimp only; rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]))
  have hmem_leaf : ∀ (w : Fin W → Bool),
      unpackLwFlat d Q W hW w ∈ leafSet (unpackIntFlat d Q W hW w) ↔
      ∀ i : Fin L,
        if (unpackIntFlat d Q W hW w).1 ⟨Nint + i.val, by have := nInt_succ_eq_add_pow d; omega⟩
        then V (List.ofFn (unpackLwFlat d Q W hW w i)) = true
        else unpackLwFlat d Q W hW w i = fun _ ↦ false := fun w ↦ by
    simp only [leafSet, Fintype.mem_piFinset]
    refine forall_congr' fun i ↦ ?_
    cases (unpackIntFlat d Q W hW w).1 ⟨Nint + i.val, by have := nInt_succ_eq_add_pow d; omega⟩ <;>
      simp [goodLeaf, zeroLeaf]
  have hbij : (Finset.univ.filter fun w : Fin W → Bool ↦
        checkTreeFlat L Nint Ntot Q V (List.ofFn w) = true).card =
      ((Finset.univ.filter (ValidInt d)).sigma leafSet).card := by
    refine Finset.card_bij (fun w _ ↦ ⟨unpackIntFlat d Q W hW w, unpackLwFlat d Q W hW w⟩)
      ?_ ?_ ?_
    · intro w hw
      obtain ⟨h1, h2, _⟩ := (checkTreeFlat_iff d Q W V hW w).mp (Finset.mem_filter.mp hw).2
      exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
        (hmem_leaf w).mpr h2⟩
    · intro w₁ hw₁ w₂ hw₂ heq
      have hp1 := ((checkTreeFlat_iff d Q W V hW w₁).mp (Finset.mem_filter.mp hw₁).2).2.2
      have hp2 := ((checkTreeFlat_iff d Q W V hW w₂).mp (Finset.mem_filter.mp hw₂).2).2.2
      have hi : unpackIntFlat d Q W hW w₁ = unpackIntFlat d Q W hW w₂ := congrArg Sigma.fst heq
      have hl : unpackLwFlat d Q W hW w₁ = unpackLwFlat d Q W hW w₂ :=
        eq_of_heq (Sigma.mk.inj_iff.mp heq).2
      funext j
      by_cases h1 : j.val < Ntot
      · exact congrFun (congrArg Prod.fst hi) ⟨j.val, h1⟩
      · by_cases h2 : j.val < offLw
        · have hc := congrFun (congrFun (congrArg Prod.snd hi) ⟨(j.val - Ntot) / 3, by omega⟩)
            ⟨(j.val - Ntot) % 3, Nat.mod_lt _ (by decide)⟩
          have hidx : nInt (d + 1) + 3 * ((j.val - Ntot) / 3) + (j.val - Ntot) % 3 = j.val := by
            dsimp only [Ntot] at h1 ⊢; omega
          simpa [unpackIntFlat, hidx] using hc
        · by_cases h3 : j.val < totLen
          · have hQpos : 0 < Q := Nat.pos_of_ne_zero fun hQ0 ↦ by simp [totLen, hQ0] at h3; omega
            have hlw := congrFun (congrFun hl
              ⟨(j.val - offLw) / Q,
                Nat.div_lt_of_lt_mul (by dsimp only [totLen, L] at h3; rw [mul_comm]; omega)⟩)
              ⟨(j.val - offLw) % Q, Nat.mod_lt _ hQpos⟩
            have hidx : offLw + ((j.val - offLw) / Q) * Q + (j.val - offLw) % Q = j.val := by
              have := Nat.div_add_mod (j.val - offLw) Q; rw [mul_comm] at this; omega
            simpa [unpackLwFlat, offLw, Ntot, Nint, hidx] using hlw
          · rw [hp1 j (Nat.le_of_not_lt h3), hp2 j (Nat.le_of_not_lt h3)]
    · intro ⟨t, lw⟩ hp
      rcases Finset.mem_sigma.mp hp with ⟨ht, hlw⟩
      refine ⟨pack t lw, ?_, Sigma.ext (hleft_int t lw) (heq_of_eq (hleft_lw t lw))⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (checkTreeFlat_iff d Q W V hW _).mpr ?_⟩
      refine ⟨by rw [hleft_int]; exact (Finset.mem_filter.mp ht).2,
        (hmem_leaf (pack t lw)).mp (by rwa [hleft_int, hleft_lw]), fun j hj ↦ ?_⟩
      dsimp only [pack, Ntot, Nint, offLw, totLen, L]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
  rw [hbij, Finset.card_sigma]
  have hleaf : ∀ t ∈ Finset.univ.filter (ValidInt d),
      (leafSet t).card = goodLeaf.card ^ leafCount d t.1 := fun t _ ↦ by
    rw [Fintype.card_piFinset]
    have hcard : ∀ i : Fin L,
        (if t.1 ⟨Nint + i.val, by have := nInt_succ_eq_add_pow d; omega⟩ = true then goodLeaf
          else zeroLeaf).card =
        if t.1 ⟨Nint + i.val, by have := nInt_succ_eq_add_pow d; omega⟩ = true then goodLeaf.card
        else 1 := fun i ↦ by
      cases t.1 ⟨Nint + i.val, by have := nInt_succ_eq_add_pow d; omega⟩ <;> simp [zeroLeaf]
    simp_rw [hcard]; rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]; rfl
  rw [Finset.sum_congr rfl hleaf]
  exact sum_validInt_pow_leafCount d goodLeaf.card

private lemma inSharpP_iter_todaPoly {f : List Bool × List Bool → ℕ}
    (hf : InExactSharpP (encodeProdList (id : List Bool → List Bool) id) f) (r : Polynomial ℕ) :
    InExactSharpP (encodeProdList (id : List Bool → List Bool) id)
      (fun p ↦ todaPoly^[Nat.clog 2 (r.eval p.1.length + 1)] (f p)) := by
  rcases inSharpP_iff_fin.mp hf with ⟨qf, Vf, hVfP, hVf⟩
  let encXU := encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
  let encXUW := encodeProdList encXU (id : List Bool → List Bool)
  let encXUWI := encodeProdList encXUW unaryUnit
  have hP2 : ComputableInPolyTime encXUW unaryUnit
      (fun q : (List Bool × List Bool) × List Bool ↦
        2 ^ Nat.clog 2 (r.eval q.1.1.length + 1)) :=
    (((pfst.comp pfst).comp (computableInPolyTime_evalPoly_unary id (r + Polynomial.C 1))).comp
      computableInPolyTime_pow2_clog).of_eq fun _ ↦ by simp
  have hL := pmul hP2 hP2
  have hNint := pdiv (psub hL (pconst 1)) (pconst 3)
  have hNtot := padd hNint hL
  have hQ : ComputableInPolyTime encXUW unaryUnit
      (fun q : (List Bool × List Bool) × List Bool ↦ qf.eval (encXU q.1).length) :=
    pfst.comp (computableInPolyTime_evalPoly_unary encXU qf)
  have hoffLw := padd hNtot (pmul (pconst 3) hNint)
  have htotLen := padd hoffLw (pmul hL hQ)
  have hlenW : ComputableInPolyTime encXUW unaryUnit
      (fun q : (List Bool × List Bool) × List Bool ↦ q.2.length) :=
    psnd.comp (computableInPolyTime_length id)
  have hroot : ComputableInPolyTime encXUW encodeBool
      (fun q : (List Bool × List Bool) × List Bool ↦ q.2.getD 0 false) :=
    pgetD psnd (pconst 0)
  have hch := by
    have base : ComputableInPolyTime encXUWI unaryUnit
        (fun s : ((List Bool × List Bool) × List Bool) × ℕ ↦
          ((2 ^ Nat.clog 2 (r.eval s.1.1.1.length + 1) *
            2 ^ Nat.clog 2 (r.eval s.1.1.1.length + 1) - 1) / 3 +
            2 ^ Nat.clog 2 (r.eval s.1.1.1.length + 1) *
            2 ^ Nat.clog 2 (r.eval s.1.1.1.length + 1)) + 3 * s.2) :=
      padd (pfst.comp hNtot) (pmul (pconst 3) psnd)
    have hb0 := pgetD (pfst.comp psnd) base
    have hb1 := pgetD (pfst.comp psnd) (padd base (pconst 1))
    have hb2 := pgetD (pfst.comp psnd) (padd base (pconst 2))
    exact hNint.forall_lt (ComputableInPolyTime.ite (pgetD (pfst.comp psnd) psnd)
      ((hb0.and hb1).and hb2).not ((hb0.not.and hb1.not).and hb2.not))
  have hpar := by
    have hparIdx : ComputableInPolyTime encXUWI unaryUnit
        (fun s : ((List Bool × List Bool) × List Bool) × ℕ ↦ (s.2 - 1) / 4) :=
      pdiv (psub psnd (pconst 1)) (pconst 4)
    have hmodIdx : ComputableInPolyTime encXUWI unaryUnit
        (fun s : ((List Bool × List Bool) × List Bool) × ℕ ↦ (s.2 - 1) % 4) :=
      pmod (psub psnd (pconst 1)) (pconst 4)
    have base := padd (pfst.comp hNtot) (pmul (pconst 3) hparIdx)
    have hb0 := pgetD (pfst.comp psnd) base
    have hb1 := pgetD (pfst.comp psnd) (padd base (pconst 1))
    have hb2 := pgetD (pfst.comp psnd) (padd base (pconst 2))
    exact hNtot.forall_lt ((peq psnd (pconst 0)).or
      ((pgetD (pfst.comp psnd) psnd).beq_bool
        ((pgetD (pfst.comp psnd) hparIdx).and
          ((plt hmodIdx (pconst 3)).or (hb0.not.and (hb1.and hb2).not)))))
  have hlw := by
    have hstart := padd (pfst.comp hoffLw) (pmul psnd (pfst.comp hQ))
    have hact := pgetD (pfst.comp psnd) (padd (pfst.comp hNint) psnd)
    have hbrT := ((pfst.comp pfst).prodMk (pslice (pfst.comp psnd) hstart (pfst.comp hQ))).comp hVfP
    have hbrF := (pfst.comp hQ).forall_lt
      (pgetD ((pfst.comp pfst).comp psnd) (padd (pfst.comp hstart) psnd)).not
    exact hL.forall_lt (ComputableInPolyTime.ite hact hbrT hbrF)
  have hpad := hlenW.forall_lt ((plt psnd (pfst.comp htotLen)).or (pgetD (pfst.comp psnd) psnd).not)
  let Vtree : (List Bool × List Bool) × List Bool → Bool := fun q ↦
    let P2 := 2 ^ Nat.clog 2 (r.eval q.1.1.length + 1)
    let L := P2 * P2; let Nint := (L - 1) / 3
    checkTreeFlat L Nint (Nint + L) (qf.eval (encXU q.1).length) (fun w ↦ Vf (q.1, w)) q.2
  have hVtreeP : ComputableInPolyTime encXUW encodeBool Vtree :=
    ((((hroot.and hch).and hpar).and hlw).and hpad).of_eq fun _ ↦ rfl
  let WPoly : Polynomial ℕ := (Polynomial.C 5 + qf) * Polynomial.C 4 * (r + Polynomial.C 1) ^ 2
  refine inSharpP_iff_fin.mpr ⟨WPoly, Vtree, hVtreeP, fun p ↦ ?_⟩
  set d := Nat.clog 2 (r.eval p.1.length + 1)
  have h4d : 2 ^ d * 2 ^ d = 4 ^ d := by
    rw [← pow_add, show d + d = 2 * d by omega, pow_mul]; rfl
  have hWle : nInt (d + 1) + 3 * nInt d + 4 ^ d * qf.eval (encXU p).length ≤
      WPoly.eval (encXU p).length := by
    have hrle : r.eval p.1.length + 1 ≤ r.eval (encXU p).length + 1 :=
      Nat.add_le_add_right (r.monotone_eval_nat (by simp [encXU])) 1
    have hp2 : 2 ^ d ≤ 2 * (r.eval (encXU p).length + 1) :=
      (pow2_clog_le_two_mul _ (by omega)).trans (Nat.mul_le_mul_left 2 hrle)
    have h4le : 4 ^ d ≤ 4 * (r.eval (encXU p).length + 1) ^ 2 := by
      rw [← h4d]; calc 2 ^ d * 2 ^ d
          ≤ (2 * (r.eval (encXU p).length + 1)) * (2 * (r.eval (encXU p).length + 1)) :=
            Nat.mul_le_mul hp2 hp2
        _ = 4 * (r.eval (encXU p).length + 1) ^ 2 := by ring
    have hni := nInt_le_pow d
    have hnt : nInt (d + 1) ≤ 2 * 4 ^ d := by rw [nInt_succ_eq_add_pow]; omega
    simp only [WPoly, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_pow]; nlinarith
  have hfilt : (Finset.univ.filter fun w : Fin (WPoly.eval (encXU p).length) → Bool ↦
      Vtree (p, List.ofFn w) = true) =
      Finset.univ.filter fun w : Fin (WPoly.eval (encXU p).length) → Bool ↦
        checkTreeFlat (4 ^ d) (nInt d) (nInt (d + 1)) (qf.eval (encXU p).length)
          (fun u ↦ Vf (p, u)) (List.ofFn w) = true :=
    Finset.filter_congr fun w _ ↦ by
      simp only [Vtree, d, h4d, ← nInt_eq_div, ← nInt_succ_eq_add_pow]
  rw [hfilt, card_checkTreeFlat_eq d (qf.eval (encXU p).length) (WPoly.eval (encXU p).length)
    (fun u ↦ Vf (p, u)) hWle, ← hVf p]

end PolyHelpers

section TodaSharpPWitness

/-- Toda's `#P` modulus-amplified counting witness for any binary language `L ∈ InPH id`:
there exist polynomials `r, B` and a counting function `H ∈ InExactSharpP id` such that for every
input `x`, `H x + k` is divisible by `2 ^ (r(|x|) + 1)` for a count `k ≤ 2 ^ r(|x|)` that is
at least `3 * 2 ^ (r(|x|) - 2)` when `x ∈ L` and at most `2 ^ (r(|x|) - 2)` when `x ∉ L`,
while `H x + 2 ^ r(|x|) < 2 ^ B(|x|)`. -/
theorem exists_toda_sharpP_witness {L : Set (List Bool)}
    (hL : InPH (id : List Bool → List Bool) L) :
    ∃ (r B : Polynomial ℕ) (H : List Bool → ℕ),
      InExactSharpP (id : List Bool → List Bool) H ∧
      (∀ n, 2 ≤ r.eval n ∧ r.eval n + 1 < B.eval n) ∧
      ∀ x : List Bool,
        let R := r.eval x.length
        ∃ k : ℕ,
          k ≤ 2 ^ R ∧
          2 ^ (R + 1) ∣ H x + k ∧
          H x + 2 ^ R < 2 ^ (B.eval x.length) ∧
          (x ∈ L → 3 * 2 ^ (R - 2) ≤ k) ∧
          (x ∉ L → k ≤ 2 ^ (R - 2)) := by
  classical
  rcases hasBPOddP_iff.mp (inPH_hasBPOddP hL) (Polynomial.C 2) with ⟨r₀, f₀, hf₀, hbound₀⟩
  let r : Polynomial ℕ := r₀ + Polynomial.C 2
  let encXU := encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
  let trim : List Bool × List Bool → List Bool × List Bool :=
    fun p ↦ (p.1, p.2.take (r₀.eval p.1.length))
  have htrimP : ComputableInPolyTime encXU encXU trim :=
    pfst.prodMk ((pslice psnd (pconst 0)
      (pfst.comp (computableInPolyTime_evalPoly_unary id r₀))).of_eq fun _ ↦ by simp)
  let f : List Bool × List Bool → ℕ := f₀ ∘ trim
  let G : List Bool × List Bool → ℕ :=
    fun p ↦ todaPoly^[Nat.clog 2 (r.eval p.1.length + 1)] (f p)
  let H : List Bool → ℕ := fun x ↦ ∑ u : Fin (r.eval x.length) → Bool, G (x, List.ofFn u)
  have hH : InExactSharpP (id : List Bool → List Bool) H :=
    (inSharpP_iter_todaPoly (hf₀.comp htrimP) r).sum_bits r
  rcases inSharpP_iff_fin.mp hH with ⟨qH, VH, _, hVH⟩
  let B : Polynomial ℕ := qH + r + Polynomial.C 2
  refine ⟨r, B, H, hH, fun n ↦ by simp [r, B]; omega, fun x ↦ ?_⟩
  dsimp only
  set R₀ := r₀.eval x.length with hR₀; set R := r.eval x.length
  have hR : R = R₀ + 2 := by simp [R, r, R₀]
  set d := Nat.clog 2 (R + 1)
  let k := (Finset.univ.filter fun u : Fin R → Bool ↦ Odd (f (x, List.ofFn u))).card
  have hk_le : k ≤ 2 ^ R := (Finset.card_le_univ _).trans (by simp)
  have hdvd : 2 ^ (R + 1) ∣ H x + k := by
    have hpow : R + 1 ≤ 2 ^ d := Nat.le_pow_clog (by decide : 1 < 2) (R + 1)
    have hsum : H x + k = ∑ u : Fin R → Bool,
        (G (x, List.ofFn u) + if Odd (f (x, List.ofFn u)) then 1 else 0) := by
      rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.sum_const_zero, add_zero]
    rw [hsum]; refine Finset.dvd_sum fun u _ ↦ ?_
    have h2dvd : 2 ^ (R + 1) ∣ 2 ^ (2 ^ d) := Nat.pow_dvd_pow 2 hpow
    by_cases ho : Odd (f (x, List.ofFn u))
    · simp only [ho, ↓reduceIte]; exact h2dvd.trans (todaPoly_iter_odd d ho)
    · simp only [ho, ↓reduceIte, add_zero]
      exact h2dvd.trans (todaPoly_iter_even d (Nat.not_odd_iff_even.mp ho))
  have hHlt : H x + 2 ^ R < 2 ^ (B.eval x.length) := by
    have hHle : H x ≤ 2 ^ (qH.eval x.length) := by
      rw [hVH x]; exact (Finset.card_le_univ _).trans (by simp)
    have hB : B.eval x.length = qH.eval x.length + R + 2 := by simp [B, R]
    have h1 : 2 ^ (qH.eval x.length) ≤ 2 ^ (qH.eval x.length + R) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
    have h2 : 2 ^ R ≤ 2 ^ (qH.eval x.length + R) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)
    rw [hB, pow_succ, pow_succ]
    have := Nat.two_pow_pos (qH.eval x.length + R); omega
  let hsplit : (Fin R → Bool) ≃ (Fin R₀ → Bool) × (Fin 2 → Bool) :=
    { toFun := fun u ↦ (fun i ↦ u ⟨i.val, by omega⟩, fun j ↦ u ⟨R₀ + j.val, by omega⟩)
      invFun := fun p i ↦ if h : i.val < R₀ then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - R₀, by omega⟩
      left_inv := fun u ↦ funext fun i ↦ by
        by_cases h : i.val < R₀
        · simp [h]
        · simp only [h, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
      right_inv := fun p ↦ Prod.ext (funext fun i ↦ by simp [i.isLt])
        (funext fun j ↦ by simp [show ¬ R₀ + j.val < R₀ by omega]) }
  have htake_u : ∀ u : Fin R → Bool, (List.ofFn u).take R₀ = List.ofFn (hsplit u).1 := fun u ↦
    List.ext_getElem (by simp [hR]; omega) fun i hi _ ↦ by
      simp only [List.length_take, List.length_ofFn, min_eq_left (show R₀ ≤ R by omega)] at hi
      simp [hsplit]
  have hcard_pad : ∀ (Q : ℕ → Prop) [DecidablePred Q],
      (Finset.univ.filter fun u : Fin R → Bool ↦ Q (f (x, List.ofFn u))).card =
        4 * Nat.card {u₀ : List Bool // u₀.length = R₀ ∧ Q (f₀ (x, u₀))} := fun Q _ ↦ by
    have hbij : (Finset.univ.filter fun u : Fin R → Bool ↦ Q (f (x, List.ofFn u))).card =
        (Finset.univ.filter fun u₀ : Fin R₀ → Bool ↦ Q (f₀ (x, List.ofFn u₀))).card *
          Fintype.card (Fin 2 → Bool) := by
      rw [← Finset.card_univ (α := Fin 2 → Bool), ← Finset.card_product]
      refine Finset.card_bij (fun u _ ↦ hsplit u) ?_ (fun _ _ _ _ h ↦ hsplit.injective h) ?_
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
          and_true] at hu ⊢
        simpa [f, trim, ← hR₀, htake_u u] using hu
      · intro p hp
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp
        refine ⟨hsplit.symm p, ?_, hsplit.apply_symm_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, trim, Function.comp_apply,
          ← hR₀, htake_u, hsplit.apply_symm_apply]
        exact hp
    rw [hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, mul_comm]
    congr 1; rw [← Nat.card_eq_finsetCard]
    refine Nat.card_congr
      { toFun := fun ⟨v, hv⟩ ↦ ⟨List.ofFn v, List.length_ofFn, (Finset.mem_filter.mp hv).2⟩
        invFun := fun ⟨w, hw, hQ⟩ ↦ ⟨fun i ↦ w[i.val]'(hw.symm ▸ i.isLt), by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hof : List.ofFn (fun i : Fin R₀ ↦ w[i.val]'(hw.symm ▸ i.isLt)) = w :=
            List.ext_getElem (by simp [hw]) fun _ _ _ ↦ by simp
          rwa [hof]⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (funext fun _ ↦ by simp)
        right_inv := fun ⟨w, hw, _⟩ ↦
          Subtype.ext (List.ext_getElem (by simp [hw]) fun _ _ _ ↦ by simp) }
  rcases hbound₀ x with ⟨hmem₀, hnmem₀⟩
  simp only [id_eq, Polynomial.eval_C, ← hR₀] at hmem₀ hnmem₀
  have hR2 : R - 2 = R₀ := by omega
  have hpowR : 2 ^ R = 4 * 2 ^ R₀ := by rw [hR, pow_add]; ring
  refine ⟨k, hk_le, hdvd, hHlt, fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hev : (Finset.univ.filter fun u : Fin R → Bool ↦ Even (f (x, List.ofFn u))).card + k =
        2 ^ R := by
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin R → Bool))) (p := fun u ↦ Odd (f (x, List.ofFn u)))
      have hne : (Finset.univ.filter fun u : Fin R → Bool ↦ ¬ Odd (f (x, List.ofFn u))) =
          Finset.univ.filter fun u : Fin R → Bool ↦ Even (f (x, List.ofFn u)) := by
        ext u; simp [Nat.not_odd_iff_even]
      rw [hne] at htot; simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin] at htot; omega
    have hbad := hcard_pad Even; have hmem' := hmem₀ hx; rw [hR2]; omega
  · have hbad := hcard_pad Odd; have hnmem' := hnmem₀ hx; rw [hR2]; dsimp only [k] at hbad ⊢; omega
end TodaSharpPWitness
/-! ### Section 4: MSB-First Binary Values `valMSB` and Binary Pair Codec -/
section ValMSBAndPairCodec
/-- Unsigned integer value of a bit-string in most-significant-bit-first order. -/
def valMSB : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 2 ^ bs.length else 0) + valMSB bs

/-- Definitional unfolding of `valMSB`. -/
lemma valMSB_def (bs : List Bool) :
    valMSB bs = match bs with
      | [] => 0 | b :: bs => (if b then 2 ^ bs.length else 0) + valMSB bs := by cases bs <;> rfl

@[simp, grind =] lemma valMSB_nil : valMSB [] = 0 := by rfl

@[simp, grind =] lemma valMSB_cons (b : Bool) (bs : List Bool) :
    valMSB (b :: bs) = (if b then 2 ^ bs.length else 0) + valMSB bs := by rfl

/-- Concatenation law for `valMSB`: `valMSB (a ++ b) = valMSB a * 2 ^ b.length + valMSB b`. -/
theorem valMSB_append (a b : List Bool) :
    valMSB (a ++ b) = valMSB a * 2 ^ b.length + valMSB b := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, valMSB_cons, List.length_append, ih, pow_add]
    cases x <;> [simp; (simp; ring)]

@[simp, grind =] lemma valMSB_replicate_false (n : ℕ) :
    valMSB (List.replicate n false) = 0 := by
  induction n with | zero => rfl | succ n ih => simp [List.replicate_succ, ih]

/-- Appending `n` trailing `false` bits multiplies `valMSB` by `2 ^ n`. -/
@[simp, grind =] theorem valMSB_append_replicate_false (a : List Bool) (n : ℕ) :
    valMSB (a ++ List.replicate n false) = valMSB a * 2 ^ n := by
  rw [valMSB_append, valMSB_replicate_false, List.length_replicate, add_zero]

/-- Strict upper bound `valMSB bs < 2 ^ bs.length`. -/
theorem valMSB_lt_two_pow (bs : List Bool) : valMSB bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp
  | cons b bs ih => simp only [valMSB_cons, List.length_cons, pow_succ]; cases b <;> simp <;> omega

/-- Every `n < 2 ^ L` admits a length-`L` MSB-first binary representation. -/
theorem exists_valMSB_eq (n L : ℕ) (h : n < 2 ^ L) :
    ∃ bs : List Bool, bs.length = L ∧ valMSB bs = n := by
  induction L generalizing n with
  | zero => exact ⟨[], rfl, by simp at h; rw [valMSB_nil]; omega⟩
  | succ L ih =>
    have hdiv : n / 2 < 2 ^ L := by rw [pow_succ] at h; omega
    rcases ih (n / 2) hdiv with ⟨xs, hxs, hval⟩
    refine ⟨xs ++ [decide (n % 2 = 1)], by simp [hxs], ?_⟩
    rw [valMSB_append, hval]
    simp only [List.length_cons, List.length_nil, valMSB_cons, pow_zero, valMSB_nil, add_zero]
    rcases Nat.mod_two_eq_zero_or_one n with hm | hm <;> simp [hm] <;> omega

/-- Bit extraction for `valMSB`: for `j < bs.length`, `(valMSB bs / 2 ^ j) % 2` equals the bit
at index `bs.length - 1 - j`. -/
theorem valMSB_div_pow_mod_two (bs : List Bool) (j : ℕ) (hj : j < bs.length) :
    (valMSB bs / 2 ^ j) % 2 = if bs.getD (bs.length - 1 - j) false then 1 else 0 := by
  let idx := bs.length - 1 - j; have hidx : idx < bs.length := by omega
  let p := bs.take idx; let b := bs[idx]'hidx; let s := bs.drop (idx + 1)
  have hsplit : bs = p ++ b :: s := by
    have h1 := List.take_append_drop idx bs; rw [← List.drop_eq_getElem_cons hidx]; exact h1.symm
  have hs_len : s.length = j := by simp [s, idx]; omega
  have hval : valMSB bs = 2 ^ j * (2 * valMSB p + if b then 1 else 0) + valMSB s := by
    conv_lhs => rw [hsplit]
    rw [valMSB_append, valMSB_cons, List.length_cons, hs_len, pow_succ]; cases b <;> (simp; ring)
  have hslt : valMSB s < 2 ^ j := by rw [← hs_len]; exact valMSB_lt_two_pow s
  have hdiv : valMSB bs / 2 ^ j = 2 * valMSB p + if b then 1 else 0 := by
    rw [hval, Nat.mul_add_div (Nat.two_pow_pos j), Nat.div_eq_of_lt hslt, add_zero]
  have hget : bs.getD idx false = b := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; rfl
  rw [hdiv, hget]; cases b <;> simp

/-- Injectivity of `valMSB` on bit-strings of equal length. -/
theorem valMSB_inj_of_length_eq {a b : List Bool} (hlen : a.length = b.length)
    (hval : valMSB a = valMSB b) : a = b := by
  induction a generalizing b with
  | nil => cases b with | nil => rfl | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      have hlen' : xs.length = ys.length := by simpa using hlen
      have hxlt := valMSB_lt_two_pow xs; rw [hlen'] at hxlt; have hylt := valMSB_lt_two_pow ys
      simp only [valMSB_cons, hlen'] at hval
      cases x <;> cases y
      · exact congrArg (false :: ·) (ih hlen' (by simpa using hval))
      · exfalso; simp at hval; omega
      · exfalso; simp at hval; omega
      · exact congrArg (true :: ·) (ih hlen' (by simpa using hval))

private def lexLtBool (w t : List Bool) : Bool :=
  (List.range t.length).any fun i ↦
    ((List.range i).all fun j ↦ w.getD j false == t.getD j false) &&
      !(w.getD i false) && t.getD i false

private lemma lexLtBool_eq_true_iff {w t : List Bool} (hlen : w.length = t.length) :
    lexLtBool w t = true ↔ valMSB w < valMSB t := by
  induction t generalizing w with
  | nil => cases w with | nil => simp [lexLtBool] | cons _ _ => simp at hlen
  | cons a ts ih =>
    cases w with
    | nil => simp at hlen
    | cons b ws =>
      have hlen' : ws.length = ts.length := by simpa using hlen
      have hlt_ws := valMSB_lt_two_pow ws; rw [hlen'] at hlt_ws; have hlt_ts := valMSB_lt_two_pow ts
      have hstep : lexLtBool (b :: ws) (a :: ts) = true ↔
          (b = false ∧ a = true) ∨ (b = a ∧ lexLtBool ws ts = true) := by
        simp only [lexLtBool, List.length_cons, List.any_eq_true, List.mem_range, Bool.and_eq_true,
          List.all_eq_true, beq_iff_eq, Bool.not_eq_true']
        constructor
        · rintro ⟨i, hi, ⟨hall, hbi⟩, hai⟩
          cases i with
          | zero => exact Or.inl ⟨by simpa using hbi, by simpa using hai⟩
          | succ i =>
            refine Or.inr ⟨by simpa using hall 0 (Nat.zero_lt_succ i), i, by omega,
              ⟨fun j hj ↦ by simpa using hall (j + 1) (Nat.succ_lt_succ hj),
                by simpa using hbi⟩, by simpa using hai⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, i, hi, ⟨hall, hbi⟩, hai⟩)
          · exact ⟨0, Nat.zero_lt_succ _, ⟨fun _ h ↦ (Nat.not_lt_zero _ h).elim, rfl⟩, rfl⟩
          · refine ⟨i + 1, Nat.succ_lt_succ hi, ⟨fun j hj ↦ ?_, by simpa using hbi⟩,
              by simpa using hai⟩
            cases j with | zero => rfl | succ j => exact hall j (Nat.lt_of_succ_lt_succ hj)
      rw [hstep, ih hlen']; simp only [valMSB_cons, hlen']; cases b <;> cases a <;> simp <;> omega

private noncomputable def mkValMSB (n L : ℕ) (h : n < 2 ^ L) : List Bool :=
  Classical.choose (exists_valMSB_eq n L h)

private lemma mkValMSB_spec (n L : ℕ) (h : n < 2 ^ L) :
    (mkValMSB n L h).length = L ∧ valMSB (mkValMSB n L h) = n :=
  Classical.choose_spec (exists_valMSB_eq n L h)

/-- MSB-first binary evaluation `valMSB : List Bool → ℕ` belongs to `InExactSharpP id`. -/
theorem inSharpP_valMSB : InExactSharpP (id : List Bool → List Bool) valMSB := by
  let enc := encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
  let encI := encodeProdList enc unaryUnit
  have hlenT : ComputableInPolyTime enc unaryUnit (fun p : List Bool × List Bool ↦ p.1.length) :=
    pfst.comp (computableInPolyTime_length id)
  have hbody : ComputableInPolyTime encI encodeBool
      (fun q : (List Bool × List Bool) × ℕ ↦
        ((List.range q.2).all fun j ↦ q.1.2.getD j false == q.1.1.getD j false) &&
          !(q.1.2.getD q.2 false) && q.1.1.getD q.2 false) :=
    ((psnd.forall_lt ((pgetD ((pfst.comp pfst).comp psnd) psnd).beq_bool
        (pgetD ((pfst.comp pfst).comp pfst) psnd))).and
      (pgetD (pfst.comp psnd) psnd).not).and (pgetD (pfst.comp pfst) psnd)
  refine inExactSharpP_iff.mpr ⟨Polynomial.X, fun p ↦ lexLtBool p.2 p.1, hlenT.exists_lt hbody,
    fun t ↦ ?_⟩
  simp only [id_eq, Polynomial.eval_X]
  rw [show valMSB t = Nat.card (Fin (valMSB t)) by simp]
  refine (Nat.card_congr
    { toFun := fun ⟨w, hw, hlt⟩ ↦ ⟨valMSB w, (lexLtBool_eq_true_iff hw).mp hlt⟩
      invFun := fun k ↦
        let hlt := lt_trans k.isLt (valMSB_lt_two_pow t)
        ⟨mkValMSB k.val t.length hlt, (mkValMSB_spec k.val t.length hlt).1,
          (lexLtBool_eq_true_iff (mkValMSB_spec k.val t.length hlt).1).mpr
            (by rw [(mkValMSB_spec k.val t.length hlt).2]; exact k.isLt)⟩
      left_inv := fun ⟨w, hw, hlt⟩ ↦ by
        have hlt' : valMSB w < 2 ^ t.length :=
          lt_trans ((lexLtBool_eq_true_iff hw).mp hlt) (valMSB_lt_two_pow t)
        exact Subtype.ext (valMSB_inj_of_length_eq
          ((mkValMSB_spec (valMSB w) t.length hlt').1.trans hw.symm)
          (mkValMSB_spec (valMSB w) t.length hlt').2)
      right_inv := fun k ↦
        Fin.ext (mkValMSB_spec k.val t.length (lt_trans k.isLt (valMSB_lt_two_pow t))).2 }).symm

/-! #### Bit-doubling binary pair encoder and decoder -/

/-- Delimited binary pair encoding: doubles each bit of `a`, appends the delimiter
`[true, false]`, and appends `b`. -/
def encPairBool (a b : List Bool) : List Bool :=
  (List.range (2 * a.length)).map (fun i ↦ a.getD (i / 2) false) ++ [true, false] ++ b

/-- Definitional unfolding of `encPairBool`. -/
lemma encPairBool_def (a b : List Bool) :
    encPairBool a b =
      (List.range (2 * a.length)).map (fun i ↦ a.getD (i / 2) false) ++ [true, false] ++ b := by
  rfl

private def sepIdxBool (w : List Bool) : ℕ :=
  ((List.range (w.length / 2)).filter fun i ↦
    (List.range (i + 1)).all fun j ↦ w.getD (2 * j) false == w.getD (2 * j + 1) false).length

/-- First projection decoder for `encPairBool`. -/
def decPairBoolFst (w : List Bool) : List Bool :=
  (List.range (sepIdxBool w)).map fun i ↦ w.getD (2 * i) false

/-- Second projection decoder for `encPairBool`. -/
def decPairBoolSnd (w : List Bool) : List Bool :=
  (w.drop (2 * sepIdxBool w + 2)).take w.length

private lemma list_range_add_tarui (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, ih, List.range_succ,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc]

private lemma sepIdxBool_encPairBool (a b : List Bool) :
    sepIdxBool (encPairBool a b) = a.length := by
  let dbl := (List.range (2 * a.length)).map (fun i ↦ a.getD (i / 2) false)
  let W := encPairBool a b
  have hW : W = dbl ++ (true :: false :: b) := by simp [W, encPairBool, dbl]
  have hdbl_len : dbl.length = 2 * a.length := by simp [dbl]
  have hW_len : W.length = 2 * a.length + 2 + b.length := by rw [hW]; simp [hdbl_len]; omega
  have hget_dbl : ∀ k < 2 * a.length, W.getD k false = a.getD (k / 2) false := fun k hk ↦ by
    rw [hW, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
    simp [dbl, List.getElem?_map, List.getElem?_range hk]
  have hget_sep0 : W.getD (2 * a.length) false = true := by
    rw [hW, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]; simp [hdbl_len]
  have hget_sep1 : W.getD (2 * a.length + 1) false = false := by
    rw [hW, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
    simp [hdbl_len, show 2 * a.length + 1 - 2 * a.length = 1 by omega]
  have hpred : ∀ i ∈ List.range (W.length / 2),
      ((List.range (i + 1)).all fun j ↦ W.getD (2 * j) false == W.getD (2 * j + 1) false) =
        decide (i < a.length) := fun i _ ↦ Bool.eq_iff_iff.mpr <| by
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq]
    refine ⟨fun h ↦ ?_, fun hi j hj ↦ ?_⟩
    · by_contra hge; have := h a.length (by omega); rw [hget_sep0, hget_sep1] at this; cases this
    · rw [hget_dbl (2 * j) (by omega), hget_dbl (2 * j + 1) (by omega)]
      simp [show 2 * j / 2 = j by omega, show (2 * j + 1) / 2 = j by omega]
  rw [sepIdxBool, List.filter_congr hpred,
    show W.length / 2 = a.length + (W.length / 2 - a.length) by omega,
    list_range_add_tarui, List.filter_append, List.length_append]
  have h1 : ((List.range a.length).filter fun i ↦ decide (i < a.length)).length = a.length := by
    rw [List.filter_eq_self.mpr fun i hi ↦ by simp [List.mem_range.mp hi], List.length_range]
  have h2 : (((List.range (W.length / 2 - a.length)).map (a.length + ·)).filter
      fun i ↦ decide (i < a.length)).length = 0 :=
    List.length_eq_zero_iff.mpr (List.filter_eq_nil_iff.mpr fun i hi ↦ by
      rcases List.mem_map.mp hi with ⟨_, _, rfl⟩; simp)
  omega

/-- Left-inverse law for `decPairBoolFst` on `encPairBool`. -/
@[simp, grind =] theorem decPairBoolFst_encPairBool (a b : List Bool) :
    decPairBoolFst (encPairBool a b) = a := by
  rw [decPairBoolFst, sepIdxBool_encPairBool]
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [List.length_map, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_range]
  let dbl := (List.range (2 * a.length)).map (fun k ↦ a.getD (k / 2) false)
  have hW : encPairBool a b = dbl ++ (true :: false :: b) := by simp [encPairBool, dbl]
  rw [hW, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [dbl]; omega)]
  simp only [dbl, List.getElem?_map, List.getElem?_range (show 2 * i < 2 * a.length by omega),
    Option.map_some, Option.getD_some, show 2 * i / 2 = i by omega]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

/-- Left-inverse law for `decPairBoolSnd` on `encPairBool`. -/
@[simp, grind =] theorem decPairBoolSnd_encPairBool (a b : List Bool) :
    decPairBoolSnd (encPairBool a b) = b := by
  rw [decPairBoolSnd, sepIdxBool_encPairBool]
  let dbl := (List.range (2 * a.length)).map (fun k ↦ a.getD (k / 2) false)
  have hW : encPairBool a b = (dbl ++ [true, false]) ++ b := rfl
  have hlen : (dbl ++ [true, false]).length = 2 * a.length + 2 := by simp [dbl]
  have hdrop : (encPairBool a b).drop (2 * a.length + 2) = b := by
    rw [hW, List.drop_append_of_le_length (by omega), ← hlen, List.drop_length, List.nil_append]
  rw [hdrop, List.take_of_length_le (by rw [hW, List.length_append]; omega)]

/-- `encPairBool` is computable in polynomial time. -/
theorem computableInPolyTime_encPairBool :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) id)
      (id : List Bool → List Bool) (fun p ↦ encPairBool p.1 p.2) := by
  have hdbl : ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) id)
      (id : List Bool → List Bool)
      (fun p : List Bool × List Bool ↦
        (List.range (2 * p.1.length)).map (fun i ↦ p.1.getD (i / 2) false)) :=
    (pmul (pconst 2) (pfst.comp (computableInPolyTime_length id))).build_bool_list
      (pgetD (pfst.comp pfst) (pdiv psnd (pconst 2)))
  exact pappend (pappend hdbl (pconst [true, false])) psnd

private lemma computableInPolyTime_sepIdxBool :
    ComputableInPolyTime (id : List Bool → List Bool) unaryUnit sepIdxBool :=
  (pdiv (computableInPolyTime_length id) (pconst 2)).count_lt
    ((psnd.comp computableInPolyTime_succ_unary).forall_lt
      ((pgetD (pfst.comp pfst) (pmul (pconst 2) psnd)).beq_bool
        (pgetD (pfst.comp pfst) (padd (pmul (pconst 2) psnd) (pconst 1)))))

/-- `decPairBoolFst` is computable in polynomial time. -/
theorem computableInPolyTime_decPairBoolFst :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) decPairBoolFst :=
  computableInPolyTime_sepIdxBool.build_bool_list (pgetD pfst (pmul (pconst 2) psnd))

/-- `decPairBoolSnd` is computable in polynomial time. -/
theorem computableInPolyTime_decPairBoolSnd :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) decPairBoolSnd :=
  pslice (computableInPolyTime_id id)
    (padd (pmul (pconst 2) computableInPolyTime_sepIdxBool) (pconst 2))
    (computableInPolyTime_length id)
end ValMSBAndPairCodec

/-! ### Section 5: Tarui's Theorem and Collapse Corollary -/

section TaruiMain

private def inTaruiRange (kBits : List Bool) (R : ℕ) : Bool :=
  if kBits.getD 0 false then (List.range R).all fun j ↦ !(kBits.getD (j + 1) false)
  else kBits.getD 1 false && kBits.getD 2 false

private lemma valMSB_eq_zero_iff (l : List Bool) :
    valMSB l = 0 ↔ ∀ i < l.length, l.getD i false = false := by
  induction l with
  | nil => simp
  | cons c cs ih =>
    constructor
    · intro hv i hi
      cases c
      · cases i with
        | zero => rfl
        | succ i => exact (ih.mp (by simpa using hv)) i (Nat.lt_of_succ_lt_succ hi)
      · simp only [valMSB_cons, ↓reduceIte] at hv; have := Nat.two_pow_pos cs.length; omega
    · intro hl
      have hc : c = false := by simpa using hl 0 (Nat.zero_lt_succ _)
      subst hc; simp [ih.mpr fun j hj ↦ by simpa using hl (j + 1) (Nat.succ_lt_succ hj)]

private lemma inTaruiRange_iff {kBits : List Bool} {R : ℕ} (hR : 2 ≤ R)
    (hlen : kBits.length = R + 1) :
    inTaruiRange kBits R = true ↔ 3 * 2 ^ (R - 2) ≤ valMSB kBits ∧ valMSB kBits ≤ 2 ^ R := by
  rcases kBits with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, rest⟩⟩⟩
  · simp at hlen
  · simp at hlen; omega
  · simp at hlen; omega
  · have hrest : rest.length = R - 2 := by simp at hlen; omega
    have hrlt := valMSB_lt_two_pow rest; rw [hrest] at hrlt
    have hpow2 : 2 ^ R = 4 * 2 ^ (R - 2) := by
      conv_lhs => rw [show R = (R - 2) + 2 by omega, pow_add]
      ring
    have hpow1 : 2 ^ (R - 1) = 2 * 2 ^ (R - 2) := by
      conv_lhs => rw [show R - 1 = (R - 2) + 1 by omega, pow_add]
      ring
    have hval : valMSB (b0 :: b1 :: b2 :: rest) =
        (if b0 then 4 * 2 ^ (R - 2) else 0) + (if b1 then 2 * 2 ^ (R - 2) else 0) +
          (if b2 then 2 ^ (R - 2) else 0) + valMSB rest := by
      simp only [valMSB_cons, List.length_cons, hrest]
      rw [show R - 2 + 1 + 1 = R by omega, show R - 2 + 1 = R - 1 by omega, hpow2, hpow1]; ring
    have hzero_tail : ((List.range R).all fun j ↦
        !((b0 :: b1 :: b2 :: rest).getD (j + 1) false)) = true ↔
        b1 = false ∧ b2 = false ∧ valMSB rest = 0 := by
      simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', valMSB_eq_zero_iff]
      refine ⟨fun h ↦ ⟨by simpa using h 0 (by omega), by simpa using h 1 (by omega),
        fun j hj ↦ by simpa using h (j + 2) (by omega)⟩, ?_⟩
      rintro ⟨rfl, rfl, hvr⟩ j hj
      match j with
      | 0 => rfl
      | 1 => rfl
      | j + 2 => simpa using hvr j (by omega)
    rw [hval, hpow2]
    cases b0
    · simp only [inTaruiRange, List.getD_cons_zero, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true, List.getD_cons_succ, zero_add]
      cases b1 <;> cases b2 <;> simp <;> omega
    · simp only [inTaruiRange, List.getD_cons_zero, ↓reduceIte, hzero_tail]
      cases b1 <;> cases b2 <;> simp <;> omega

private lemma inPH_inNPOracleClass_CeqP_bool {L : Set (List Bool)}
    (hL : InPH (id : List Bool → List Bool) L) :
    InNPOracleClass (id : List Bool → List Bool)
      {A : Set (List Bool) | InCeqP (id : List Bool → List Bool) A} L := by
  rcases exists_toda_sharpP_witness hL with ⟨r, B, H, hH, hRB, hspec⟩
  let fX := decPairBoolFst
  let fQ : List Bool → List Bool := fun w ↦ decPairBoolFst (decPairBoolSnd w)
  let fK : List Bool → List Bool := fun w ↦ decPairBoolSnd (decPairBoolSnd w)
  let fShifted : List Bool → List Bool :=
    fun w ↦ fQ w ++ List.replicate (r.eval (fX w).length + 1) false
  have hfXP : ComputableInPolyTime id id fX := computableInPolyTime_decPairBoolFst
  have hfQP : ComputableInPolyTime id id fQ :=
    computableInPolyTime_decPairBoolSnd.comp computableInPolyTime_decPairBoolFst
  have hfKP : ComputableInPolyTime id id fK :=
    computableInPolyTime_decPairBoolSnd.comp computableInPolyTime_decPairBoolSnd
  have hfMP : ComputableInPolyTime (id : List Bool → List Bool) unaryUnit
      (fun w ↦ r.eval (fX w).length + 1) :=
    (hfXP.comp (computableInPolyTime_evalPoly_unary id (r + Polynomial.C 1))).of_eq fun _ ↦ by simp
  have hfShiftedP : ComputableInPolyTime id id fShifted :=
    pappend hfQP ((hfMP.prodMk (pconst false)).comp computableInPolyTime_list_replicate)
  let g : List Bool → ℤ := fun w ↦
    ((H (fX w) + valMSB (fK w) : ℕ) : ℤ) - (valMSB (fShifted w) : ℤ)
  let A : Set (List Bool) := {w : List Bool | g w = 0}
  have hA : InCeqP (id : List Bool → List Bool) A := inCeqP_iff.mpr ⟨g, inExactGapP_iff.mpr
    ⟨fun w ↦ H (fX w) + valMSB (fK w), fun w ↦ valMSB (fShifted w),
      (hH.comp hfXP).add (inSharpP_valMSB.comp hfKP), inSharpP_valMSB.comp hfShiftedP,
      fun _ ↦ rfl⟩, fun _ ↦ Iff.rfl⟩
  refine inNPOracleClass_iff.mpr ⟨A, hA, inNPOracle_iff.mpr ⟨B + (r + Polynomial.C 1), ?_, ?_, ?_⟩⟩
  · exact fun p ↦
      let qBits := p.2.take (B.eval p.1.length)
      let kBits := (p.2.drop (B.eval p.1.length)).take (r.eval p.1.length + 1)
      inTaruiRange kBits (r.eval p.1.length) &&
        setOracle A (encPairBool p.1 (encPairBool qBits kBits))
  · let enc := encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
    have hBp := pfst (ea := (id : List Bool → List Bool)) (eb := (id : List Bool → List Bool))
      |>.comp (computableInPolyTime_evalPoly_unary id B)
    have hRp := pfst (ea := (id : List Bool → List Bool)) (eb := (id : List Bool → List Bool))
      |>.comp (computableInPolyTime_evalPoly_unary id r)
    have hMp : ComputableInPolyTime enc unaryUnit
        (fun p : List Bool × List Bool ↦ r.eval p.1.length + 1) :=
      (pfst.comp (computableInPolyTime_evalPoly_unary id (r + Polynomial.C 1))).of_eq fun _ ↦ by
        simp
    have hqBits : ComputableInPolyTime enc id (fun p : List Bool × List Bool ↦
        p.2.take (B.eval p.1.length)) := (pslice psnd (pconst 0) hBp).of_eq fun _ ↦ by simp
    have hkBits : ComputableInPolyTime enc id (fun p : List Bool × List Bool ↦
        (p.2.drop (B.eval p.1.length)).take (r.eval p.1.length + 1)) := pslice psnd hBp hMp
    have hrangeP := ComputableInPolyTime.ite (pgetD hkBits (pconst 0))
      (hRp.forall_lt (pgetD (pfst.comp hkBits) (padd psnd (pconst 1))).not)
      ((pgetD hkBits (pconst 1)).and (pgetD hkBits (pconst 2)))
    have hqryP := (pfst.prodMk ((hqBits.prodMk hkBits).comp computableInPolyTime_encPairBool)).comp
      computableInPolyTime_encPairBool
    exact (hrangeP.toOracle (setOracle A)).and
      ((hqryP.toOracle (setOracle A)).comp (OracleComputableInPolyTime.singleQuery _))
  · intro x
    rcases hspec x with ⟨k, hkle, hdvd, hHlt, hmem, hnmem⟩
    rcases hRB x.length with ⟨hR2, _⟩
    set R := r.eval x.length; set Bv := B.eval x.length
    simp only [id_eq, Polynomial.eval_add, Polynomial.eval_C, Bool.and_eq_true,
      setOracle_eq_true_iff]
    constructor
    · intro hx
      rcases hdvd with ⟨q, hq⟩
      have hqlt : q < 2 ^ Bv := by
        have hqmul : q * 2 ^ (R + 1) = H x + k := by rw [hq, mul_comm]
        have hle : q ≤ q * 2 ^ (R + 1) := Nat.le_mul_of_pos_right q Nat.one_le_two_pow
        omega
      have hklt : k < 2 ^ (R + 1) := by rw [pow_succ]; have := Nat.two_pow_pos R; omega
      rcases exists_valMSB_eq q Bv hqlt with ⟨qBits, hqlen, hqval⟩
      rcases exists_valMSB_eq k (R + 1) hklt with ⟨kBits, hklen, hkval⟩
      have htake : (qBits ++ kBits).take Bv = qBits := by
        rw [List.take_append_of_le_length (by omega), ← hqlen, List.take_length]
      have hdrop : ((qBits ++ kBits).drop Bv).take (R + 1) = kBits := by
        rw [List.drop_append_of_le_length (by omega), ← hqlen, List.drop_length, List.nil_append,
          ← hklen, List.take_length]
      refine ⟨qBits ++ kBits, by simp [hqlen, hklen, Bv, R], ?_, ?_⟩
      · rw [hdrop, inTaruiRange_iff hR2 hklen, hkval]; exact ⟨hmem hx, hkle⟩
      · rw [htake, hdrop]; change g (encPairBool x (encPairBool qBits kBits)) = 0
        simp only [g, fX, fQ, fK, fShifted, decPairBoolFst_encPairBool, decPairBoolSnd_encPairBool,
          valMSB_append_replicate_false, hqval, hkval, sub_eq_zero]
        exact_mod_cast (show H x + k = q * 2 ^ (R + 1) by rw [hq, mul_comm])
    · rintro ⟨u, hu, hrange, hmemA⟩
      let qBits := u.take Bv; let kBits := (u.drop Bv).take (R + 1)
      have hklen : kBits.length = R + 1 := by simp [kBits, hu]; omega
      obtain ⟨hk'lo, hk'hi⟩ := (inTaruiRange_iff hR2 hklen).mp hrange
      have hgeq : g (encPairBool x (encPairBool qBits kBits)) = 0 := hmemA
      simp only [g, fX, fQ, fK, fShifted, decPairBoolFst_encPairBool, decPairBoolSnd_encPairBool,
        valMSB_append_replicate_false, sub_eq_zero] at hgeq
      have hnat : H x + valMSB kBits = valMSB qBits * 2 ^ (R + 1) := by exact_mod_cast hgeq
      by_contra hnx
      have hkhi : k ≤ 2 ^ (R - 2) := hnmem hnx
      have hpow2 : 2 ^ R = 4 * 2 ^ (R - 2) := by
        conv_lhs => rw [show R = (R - 2) + 2 by omega, pow_add]
        ring
      have hpow3 : 2 ^ (R + 1) = 8 * 2 ^ (R - 2) := by rw [pow_succ, hpow2]; ring
      have hpos : 0 < 2 ^ (R - 2) := Nat.two_pow_pos _
      have hdvd' : 2 ^ (R + 1) ∣ H x + valMSB kBits := ⟨valMSB qBits, by rw [hnat, mul_comm]⟩
      have hdiff : 2 ^ (R + 1) ∣ valMSB kBits - k := by
        have hsum : (H x + k) + (valMSB kBits - k) = H x + valMSB kBits := by omega
        exact (Nat.dvd_add_right hdvd).mp (hsum ▸ hdvd')
      rcases hdiff with ⟨m, hm⟩
      cases m with
      | zero => simp at hm; omega
      | succ m =>
        have hge : 2 ^ (R + 1) ≤ 2 ^ (R + 1) * (m + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos m)
        omega

/-- **Tarui's Theorem**: $\mathrm{PH} \subseteq \mathrm{NP}^{\mathrm{C}_{=}\mathrm{P}}$ over
any finite-alphabet encoding `ea`. -/
theorem inPH_inNPOracleClass_CeqP {α αΓ : Type} {ea : α → List αΓ} {L : Set α}
    (hL : InPH ea L) :
    InNPOracleClass ea {A : Set (List Bool) | InCeqP (id : List Bool → List Bool) A} L := by
  rcases inPH_iff.mp hL with ⟨k, hk⟩
  rcases (inSigmaP_iff_inSigmaPAlt.mp hk).exists_bool_pushforward with ⟨enc, B, henc, hBalt, hLB⟩
  have hBPH : InPH (id : List Bool → List Bool) B :=
    inPH_iff.mpr ⟨k, inSigmaP_iff_inSigmaPAlt.mpr hBalt⟩
  rcases inNPOracleClass_iff.mp (inPH_inNPOracleClass_CeqP_bool hBPH) with ⟨A, hA, hBA⟩
  exact inNPOracleClass_iff.mpr
    ⟨A, hA, hBA.of_manyOneReducible (polyTimeManyOneReducible_iff.mpr ⟨enc, henc, hLB⟩)⟩

/-- **Tarui Collapse Corollary**: if $\mathrm{C}_{=}\mathrm{P} \subseteq \mathrm{coNP}$ on
binary languages, then the polynomial hierarchy collapses to its second level
$\mathrm{PH} = \Sigma_2^{\mathrm{p}}$ over every finite-alphabet encoding. -/
theorem inPH_iff_inSigmaP_two_of_ceqP_sub_coNP
    (hcol : ∀ A : Set (List Bool),
      InCeqP (id : List Bool → List Bool) A → InCoNP (id : List Bool → List Bool) A)
    {α αΓ : Type} {ea : α → List αΓ} {L : Set α} :
    InPH ea L ↔ InSigmaP ea 2 L := by
  refine ⟨fun hL ↦ ?_, fun h2 ↦ inPH_iff.mpr ⟨2, h2⟩⟩
  rcases inNPOracleClass_iff.mp (inPH_inNPOracleClass_CeqP hL) with ⟨A, hA, hLA⟩
  exact inNPOracleClass_coNP_iff_inSigmaP_two.mp (inNPOracleClass_iff.mpr ⟨A, hcol A hA, hLA⟩)

/-- Concrete non-vacuity witness for Tarui's theorem: `{w : List Bool | w.length = 1}` belongs
to both `InPH id` and `InNPOracleClass id {A | InCeqP id A}`, separating `[true]` from `[]`. -/
theorem exists_tarui_witness :
    ∃ L : Set (List Bool),
      InPH (id : List Bool → List Bool) L ∧
      InNPOracleClass (id : List Bool → List Bool)
        {A : Set (List Bool) | InCeqP (id : List Bool → List Bool) A} L ∧
      [true] ∈ L ∧ [] ∉ L := by
  have hP : InP (id : List Bool → List Bool) {w : List Bool | w.length = 1} :=
    inP_iff.mpr ⟨fun w ↦ decide (w.length = 1), fun _ ↦ by simp,
      peq (computableInPolyTime_length (id : List Bool → List Bool)) (pconst 1)⟩
  have hPH : InPH (id : List Bool → List Bool) {w : List Bool | w.length = 1} :=
    inPH_iff.mpr ⟨0, inSigmaP_zero.mpr hP⟩
  exact ⟨{w : List Bool | w.length = 1}, hPH, inPH_inNPOracleClass_CeqP hPH, rfl, by simp⟩

end TaruiMain

end Computability
