module

public import PaperLib.Computability.Complexity.BPP
public import PaperLib.Computability.Complexity.PolynomialHierarchy
public import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# The Complement Class `coAM`, `AM ∩ coAM`, and `NP ⊆ coAM` Collapse

This module defines the Arthur–Merlin class `AM`, its complement class `coAM`, and the intersection
class `AMInterCoAM` ($\mathrm{AM} \cap \mathrm{coAM}$) on top of `PaperLib`'s polynomial-time
multi-stack Turing machine stack, establishes their complement dualities, fundamental inclusions
from `P`, `NP`, `coNP`, and `BPP`, closure under polynomial-time many-one reductions, placement
inside the second level of the polynomial hierarchy ($\mathrm{AM} \subseteq \Pi_2^{\mathrm{P}}$,
$\mathrm{coAM} \subseteq \Sigma_2^{\mathrm{P}}$, $\mathrm{AM} \cap \mathrm{coAM} \subseteq
\Sigma_2^{\mathrm{P}} \cap \Pi_2^{\mathrm{P}}$), and the Boppana–Håstad–Zachos collapse
consequence of $\mathrm{NP} \subseteq \mathrm{coAM}$. All results are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Computability.Complexity.AM`: single-round Arthur–Merlin class over an injective binary
  encoding `enc : α ↪ List Bool`.
* `PaperLib.Computability.Complexity.coAM`: the complement class $\{A \mid A^c \in \mathrm{AM}\}$.
* `PaperLib.Computability.Complexity.AMInterCoAM`: the intersection class
  $\mathrm{AM} \cap \mathrm{coAM}$.

## Main results

* `PaperLib.Computability.Complexity.mem_coAM_iff`,
  `PaperLib.Computability.Complexity.coAM_eq_preimage_compl_AM`,
  `PaperLib.Computability.Complexity.compl_mem_coAM_iff`: complement dualities.
* `PaperLib.Computability.Complexity.coNP_subset_coAM`,
  `PaperLib.Computability.Complexity.BPP_subset_coAM`,
  `PaperLib.Computability.Complexity.P_subset_coAM`,
  `PaperLib.Computability.Complexity.P_subset_AM`,
  `PaperLib.Computability.Complexity.P_subset_AMInterCoAM`,
  `PaperLib.Computability.Complexity.BPP_subset_AMInterCoAM`: basic complexity inclusions.
* `PaperLib.Computability.Complexity.PolyTimeReducible.mem_coAM`,
  `PaperLib.Computability.Complexity.PolyTimeReducible.mem_AMInterCoAM`: closure under
  polynomial-time many-one reductions.
* `PaperLib.Computability.Complexity.coAM_subset_SigmaP_two`,
  `PaperLib.Computability.Complexity.AMInterCoAM_subset_SigmaP_two_inter_PiP_two`: placement in
  $\Sigma_2^{\mathrm{P}} \cap \Pi_2^{\mathrm{P}}$.
* `PaperLib.Computability.Complexity.coNP_subset_AM_iff_NP_subset_coAM`,
  `PaperLib.Computability.Complexity.PH_eq_SigmaP_two_of_NP_subset_coAM`,
  `PaperLib.Computability.Complexity.SigmaP_two_eq_PiP_two_of_NP_subset_coAM`,
  `PaperLib.Computability.Complexity.PH_eq_SigmaP_two_of_NPComplete_mem_coAM`:
  Boppana–Håstad–Zachos collapse.

## References

* L. Babai, *Trading group theory for randomness*, STOC 1985, 421–429.
* R. B. Boppana, J. Håstad, and S. Zachos, *Does co-NP have short interactive proofs?*,
  Information Processing Letters 25(2), 1987, 127–132.
* S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University
  Press, 2009, Section 8.2.
-/

public section

namespace PaperLib.Computability.Complexity

open _root_.Computability PaperLib.Computability
open scoped BigOperators

/-! ### 1. Complexity Classes, Polynomial Hierarchy, and `AM` -/

/-- Deterministic polynomial time for an injective binary encoding. -/
@[expose] def P {α : Type} (enc : α ↪ List Bool) : Set (Set α) := {A | InP enc A}
/-- Nondeterministic polynomial time for an injective binary encoding. -/
@[expose] def NP {α : Type} (enc : α ↪ List Bool) : Set (Set α) := {A | InNP enc A}
/-- Co-nondeterministic polynomial time for an injective binary encoding. -/
@[expose] def coNP {α : Type} (enc : α ↪ List Bool) : Set (Set α) := {A | InCoNP enc A}
/-- Bounded-error probabilistic polynomial time for an injective binary encoding. -/
@[expose] def BPP {α : Type} (enc : α ↪ List Bool) : Set (Set α) := {A | InBPP enc A}
/-- Polynomial-time many-one reducibility between injective binary encodings. -/
@[expose] def PolyTimeReducible {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (A : Set α) (B : Set β) : Prop := PolyTimeManyOneReducible encA encB A B
/-- Universal `NP`-hardness across all injective binary encodings. -/
@[expose] def NPHard {β : Type} (encB : β ↪ List Bool) (B : Set β) : Prop :=
  ∀ {γ : Type} (encC : γ ↪ List Bool) (A : Set γ), A ∈ NP encC → PolyTimeReducible encC encB A B
/-- Universal `NP`-completeness across all injective binary encodings. -/
@[expose] def NPComplete {β : Type} (encB : β ↪ List Bool) (B : Set β) : Prop :=
  B ∈ NP encB ∧ NPHard encB B
/-- The `k`-th existential level `Σₖᴾ` of the polynomial-time hierarchy. -/
@[expose] def SigmaP : ℕ → ∀ {α : Type}, (α ↪ List Bool) → Set (Set α)
  | 0, _, enc => P enc
  | k + 1, α, enc =>
    {A | ∃ (q : Polynomial ℕ) (B : Set (α × List Bool)),
      Bᶜ ∈ SigmaP k (encPair enc encBits) ∧
      ∀ x : α, x ∈ A ↔ ∃ w : List Bool, w.length ≤ q.eval (enc x).length ∧ (x, w) ∈ B}
/-- The `k`-th universal level `Πₖᴾ` of the polynomial-time hierarchy. -/
@[expose] def PiP (k : ℕ) {α : Type} (enc : α ↪ List Bool) : Set (Set α) := {A | Aᶜ ∈ SigmaP k enc}
/-- The polynomial-time hierarchy `PH = ⋃ k, Σₖᴾ`. -/
@[expose] def PH {α : Type} (enc : α ↪ List Bool) : Set (Set α) := ⋃ k : ℕ, SigmaP k enc

/-- Accepting Arthur coin tapes for an `AM` verifier `V` on input `x` with `m` coins and proof
bound `ℓ`. -/
noncomputable def amAcceptCoins {α : Type} (V : (α × List Bool) × List Bool → Bool)
    (x : α) (m ℓ : ℕ) : Finset (Fin m → Bool) :=
  letI := Classical.decPred (fun coins : Fin m → Bool ↦
    ∃ proof : List Bool, proof.length ≤ ℓ ∧ V ((x, List.ofFn coins), proof) = true)
  Finset.univ.filter fun coins : Fin m → Bool ↦
    ∃ proof : List Bool, proof.length ≤ ℓ ∧ V ((x, List.ofFn coins), proof) = true

/-- Single-round Arthur–Merlin class `AM` over an injective binary encoding `enc`. -/
@[expose] def AM {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (r w : Polynomial ℕ) (V : (α × List Bool) × List Bool → Bool),
    ComputableInPolyTime (encodeProdList (encodeProdList enc (id : List Bool → List Bool))
      (id : List Bool → List Bool)) encodeBool V ∧
      ∀ x : α,
        let m := r.eval (enc x).length
        let ℓ := w.eval (enc x).length
        (x ∈ A → 2 * 2 ^ m ≤ 3 * (amAcceptCoins V x m ℓ).card) ∧
        (x ∉ A → 3 * (amAcceptCoins V x m ℓ).card ≤ 2 ^ m)}

/-! ### 2. Fixed-Width Witness Slot Encoding and Combinatorial Amplification Helpers -/

private lemma mem_amAcceptCoins {α : Type} {V : (α × List Bool) × List Bool → Bool} {x : α}
    {m ℓ : ℕ} {c : Fin m → Bool} :
    c ∈ amAcceptCoins V x m ℓ ↔
      ∃ proof : List Bool, proof.length ≤ ℓ ∧ V ((x, List.ofFn c), proof) = true := by
  simp [amAcceptCoins]

private lemma polynomial_eval_mono (p : Polynomial ℕ) : Monotone p.eval := by
  intro a b hab
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simpa only [Polynomial.eval_add] using Nat.add_le_add ihp ihq
  | monomial n c =>
    simpa only [Polynomial.eval_monomial] using Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab n)

private lemma frameBits_length (w : List Bool) : (frameBits w).length = 2 * w.length + 1 := by
  induction w with
  | nil => simp [frameBits]
  | cons _ _ ih => simp only [frameBits_cons, List.length_cons, ih]; omega

private def slotEncode (ℓ : ℕ) (y : List Bool) : List Bool :=
  (List.replicate y.length true ++ List.replicate (ℓ - y.length) false) ++
    (y ++ List.replicate (ℓ - y.length) false)

private def slotDecode (ℓ : ℕ) (s : List Bool) : List Bool :=
  (s.drop ℓ).take ((List.range ℓ).filter fun i ↦ s.getD i false).length

private lemma length_slotEncode {ℓ : ℕ} {y : List Bool} (hy : y.length ≤ ℓ) :
    (slotEncode ℓ y).length = 2 * ℓ := by
  simp only [slotEncode, List.length_append, List.length_replicate]; omega

private lemma length_slotDecode_le (ℓ : ℕ) (s : List Bool) :
    (slotDecode ℓ s).length ≤ ℓ := by
  dsimp only [slotDecode]
  have h1 : ((List.range ℓ).filter fun i ↦ s.getD i false).length ≤ ℓ := by
    simpa [List.length_range] using List.length_filter_le (fun i ↦ s.getD i false) (List.range ℓ)
  exact (List.length_take_le _ _).trans h1

private lemma slotDecode_slotEncode {ℓ : ℕ} {y : List Bool} (hy : y.length ≤ ℓ) :
    slotDecode ℓ (slotEncode ℓ y) = y := by
  dsimp only [slotDecode]
  have hpre_len :
      (List.replicate y.length true ++ List.replicate (ℓ - y.length) false).length = ℓ := by
    simp; omega
  have hget (i : ℕ) (hi : i < ℓ) : (slotEncode ℓ y).getD i false = decide (i < y.length) := by
    rw [slotEncode, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [hpre_len]; exact hi)]
    by_cases hiy : i < y.length
    · rw [List.getElem?_append_left (by simp [hiy]), List.getElem?_replicate]; simp [hiy]
    · rw [List.getElem?_append_right (by simp; omega), List.getElem?_replicate]
      simp [hiy, show i - y.length < ℓ - y.length by omega]
  have hflt : ((List.range ℓ).filter fun i ↦ (slotEncode ℓ y).getD i false) =
      (List.range ℓ).filter fun i ↦ decide (i < y.length) :=
    List.filter_congr fun i hi ↦ hget i (List.mem_range.mp hi)
  have hcnt : ((List.range ℓ).filter fun i ↦ decide (i < y.length)).length = y.length := by
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    have hset : ((List.range ℓ).filter fun i ↦ decide (i < y.length)).toFinset =
        Finset.range y.length := by
      ext i; simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
        Finset.mem_range]; omega
    rw [hset, Finset.card_range]
  have hdrop : (slotEncode ℓ y).drop ℓ = y ++ List.replicate (ℓ - y.length) false := by
    rw [slotEncode, List.drop_append_of_le_length (le_of_eq hpre_len.symm),
      List.drop_of_length_le (le_of_eq hpre_len), List.nil_append]
  rw [hflt, hcnt, hdrop, List.take_left]

private lemma computableInPolyTime_slotDecode {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fℓ : α → ℕ} {fs : α → List Bool}
    (hℓ : ComputableInPolyTime ea unaryUnit fℓ)
    (hs : ComputableInPolyTime ea (id : List Bool → List Bool) fs) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ slotDecode (fℓ x) (fs x)) := by
  have hpred : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool
      (fun p : α × ℕ ↦ (fs p.1).getD p.2 false) :=
    polyTime_list_getD ((computableInPolyTime_fst ea unaryUnit).comp hs)
      (computableInPolyTime_snd ea unaryUnit)
  exact ((polyTime_list_drop hs hℓ).prodMk (hℓ.count_lt hpred)).comp computableInPolyTime_list_take

private lemma length_flatMap_fixed {K W : ℕ} (f : ℕ → List Bool)
    (hf : ∀ j < K, (f j).length = W) :
    ((List.range K).flatMap f).length = K * W := by
  have haux : ∀ m ≤ K, ((List.range m).flatMap f).length = m * W := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
        ih (by omega), hf m (by omega), Nat.succ_mul]
  exact haux K le_rfl

private lemma drop_take_flatMap_fixed {K W : ℕ} (f : ℕ → List Bool)
    (hf : ∀ j < K, (f j).length = W) {j : ℕ} (hj : j < K) :
    (((List.range K).flatMap f).drop (j * W)).take W = f j := by
  have hsplit :
      List.range K = List.range j ++ (j :: (List.range (K - (j + 1))).map (· + (j + 1))) := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      simp only [List.getElem_range]
      by_cases h1 : i < j
      · rw [List.getElem_append_left (by simp [h1]), List.getElem_range]
      · rw [List.getElem_append_right (by simp; omega)]
        by_cases h2 : i = j
        · subst h2; simp
        · have hidx : i - (List.range j).length = (i - j - 1) + 1 := by
            simp only [List.length_range]; omega
          simp only [hidx, List.getElem_cons_succ, List.getElem_map, List.getElem_range]; omega
  have hpre : ((List.range j).flatMap f).length = j * W :=
    length_flatMap_fixed f (fun i hi ↦ hf i (lt_trans hi hj))
  rw [hsplit, List.flatMap_append, List.flatMap_cons,
    List.drop_append_of_le_length (le_of_eq hpre.symm),
    List.drop_of_length_le (le_of_eq hpre), List.nil_append,
    List.take_append_of_le_length (le_of_eq (hf j hj).symm),
    List.take_of_length_le (le_of_eq (hf j hj))]

private lemma card_filter_take_eq_mul {n m : ℕ} (hnm : n ≤ m) (P : List Bool → Prop)
    [DecidablePred P] :
    (Finset.univ.filter fun r : Fin m → Bool ↦ P ((List.ofFn r).take n)).card =
      2 ^ (m - n) * (Finset.univ.filter fun u : Fin n → Bool ↦ P (List.ofFn u)).card := by
  let e : (Fin m → Bool) ≃ (Fin n → Bool) × (Fin (m - n) → Bool) :=
    { toFun := fun r ↦ (fun i ↦ r ⟨i.val, lt_of_lt_of_le i.isLt hnm⟩,
        fun j ↦ r ⟨n + j.val, by omega⟩)
      invFun := fun uv k ↦ if hk : k.val < n then uv.1 ⟨k.val, hk⟩ else uv.2 ⟨k.val - n, by omega⟩
      left_inv := fun r ↦ by
        funext k; by_cases hk : k.val < n
        · simp [hk]
        · simp only [hk, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
      right_inv := fun ⟨u, v⟩ ↦ by
        apply Prod.ext
        · funext i; simp [i.isLt]
        · funext j; have hnot : ¬ (n + j.val < n) := by omega
          simp only [hnot, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega }
  have htake (r : Fin m → Bool) : (List.ofFn r).take n = List.ofFn (e r).1 := by
    apply List.ext_getElem
    · simp [hnm]
    · intro i _ _; simp [e]
  have hbij : (Finset.univ.filter fun r : Fin m → Bool ↦ P ((List.ofFn r).take n)).card =
      ((Finset.univ.filter fun u : Fin n → Bool ↦ P (List.ofFn u)) ×ˢ
        (Finset.univ : Finset (Fin (m - n) → Bool))).card := by
    refine Finset.card_bij (fun r _ ↦ e r) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rw [htake r] at hr; simp [Finset.mem_product, hr]
    · intro uv huv
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at huv
      refine ⟨e.symm uv, ?_, e.apply_symm_apply uv⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [htake, e.apply_symm_apply]; exact huv
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, mul_comm]

private lemma majority_bad_count_le {m d : ℕ} {Bad : Finset (Fin m → Bool)}
    (hBad : 3 * Bad.card ≤ 2 ^ m) :
    9 ^ d * (Finset.univ.filter fun F : Fin (2 * d) → Fin m → Bool ↦
        d ≤ (Finset.univ.filter fun j : Fin (2 * d) ↦ F j ∈ Bad).card).card ≤
      8 ^ d * (2 ^ m) ^ (2 * d) := by
  let S (F : Fin (2 * d) → Fin m → Bool) : ℕ :=
    (Finset.univ.filter fun j : Fin (2 * d) ↦ F j ∈ Bad).card
  have hmarkov : 2 ^ d * (Finset.univ.filter fun F : Fin (2 * d) → Fin m → Bool ↦
      d ≤ S F).card ≤ ∑ F : Fin (2 * d) → Fin m → Bool, 2 ^ S F := by
    calc 2 ^ d * (Finset.univ.filter fun F ↦ d ≤ S F).card
        = ∑ _F ∈ Finset.univ.filter (fun F ↦ d ≤ S F), 2 ^ d := by simp [mul_comm]
      _ ≤ ∑ F ∈ Finset.univ.filter (fun F ↦ d ≤ S F), 2 ^ S F :=
          Finset.sum_le_sum fun F hF ↦
            Nat.pow_le_pow_right (by norm_num) (Finset.mem_filter.mp hF).2
      _ ≤ ∑ F : Fin (2 * d) → Fin m → Bool, 2 ^ S F :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have hprod_id (F : Fin (2 * d) → Fin m → Bool) :
      2 ^ S F = ∏ j : Fin (2 * d), (if F j ∈ Bad then 2 else 1) := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  have hsum_eq : (∑ F : Fin (2 * d) → Fin m → Bool, 2 ^ S F) = (2 ^ m + Bad.card) ^ (2 * d) := by
    simp_rw [hprod_id]
    rw [← Fintype.prod_sum (fun (_ : Fin (2 * d)) (c : Fin m → Bool) ↦ if c ∈ Bad then 2 else 1)]
    have hinner : (∑ c : Fin m → Bool, if c ∈ Bad then 2 else 1) = 2 ^ m + Bad.card := by
      have hite (c : Fin m → Bool) :
          (if c ∈ Bad then 2 else 1) = 1 + (if c ∈ Bad then 1 else 0) := by split_ifs <;> rfl
      simp_rw [hite, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_bool, smul_eq_mul, mul_one, Finset.sum_boole,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
      simp
    simp only [hinner, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hmul : 2 ^ d * (9 ^ d * (Finset.univ.filter fun F ↦ d ≤ S F).card) ≤
      2 ^ d * (8 ^ d * (2 ^ m) ^ (2 * d)) := by
    have h9 : 3 ^ (2 * d) = 9 ^ d := by rw [pow_mul]; norm_num
    have h16 : 4 ^ (2 * d) = 2 ^ d * 8 ^ d := by
      rw [pow_mul, show (4 ^ 2 : ℕ) = 2 * 8 by norm_num, mul_pow]
    calc 2 ^ d * (9 ^ d * (Finset.univ.filter fun F ↦ d ≤ S F).card)
        = 3 ^ (2 * d) * (2 ^ d * (Finset.univ.filter fun F ↦ d ≤ S F).card) := by rw [h9]; ring
      _ ≤ 3 ^ (2 * d) * (2 ^ m + Bad.card) ^ (2 * d) :=
          Nat.mul_le_mul_left _ (hsum_eq ▸ hmarkov)
      _ = (3 * (2 ^ m + Bad.card)) ^ (2 * d) := (mul_pow _ _ _).symm
      _ ≤ (4 * 2 ^ m) ^ (2 * d) := Nat.pow_le_pow_left (by omega) _
      _ = 2 ^ d * (8 ^ d * (2 ^ m) ^ (2 * d)) := by rw [mul_pow, h16]; ring
  exact Nat.le_of_mul_le_mul_left hmul (by positivity)

private lemma amplify_exp_of_AM {α : Type} {enc : α ↪ List Bool} {A : Set α}
    (r w : Polynomial ℕ) (V : (α × List Bool) × List Bool → Bool)
    (hVP : ComputableInPolyTime (encodeProdList (encodeProdList enc (id : List Bool → List Bool))
      (id : List Bool → List Bool)) encodeBool V)
    (hVL : ∀ x : α,
      let m := r.eval (enc x).length
      let ℓ := w.eval (enc x).length
      (x ∈ A → 2 * 2 ^ m ≤ 3 * (amAcceptCoins V x m ℓ).card) ∧
      (x ∉ A → 3 * (amAcceptCoins V x m ℓ).card ≤ 2 ^ m))
    (q : Polynomial ℕ) :
    ∃ (w₀ : Polynomial ℕ) (V₀ : (α × List Bool) × List Bool → Bool),
      ComputableInPolyTime (encodeProdList (encodeProdList enc (id : List Bool → List Bool))
        (id : List Bool → List Bool)) encodeBool V₀ ∧
      ∀ x : α,
        let M := ((Polynomial.C 12 * q + Polynomial.C 2) * r).eval (enc x).length
        let L := w₀.eval (enc x).length
        (x ∈ A → 2 ^ q.eval (enc x).length * (2 ^ M - (amAcceptCoins V₀ x M L).card) ≤ 2 ^ M) ∧
        (x ∉ A → 2 ^ q.eval (enc x).length * (amAcceptCoins V₀ x M L).card ≤ 2 ^ M) := by
  let r₀ : Polynomial ℕ := (Polynomial.C 12 * q + Polynomial.C 2) * r
  let w₀ : Polynomial ℕ := (Polynomial.C 12 * q + Polynomial.C 2) * (Polynomial.C 2 * w)
  let V₀ : (α × List Bool) × List Bool → Bool := fun z ↦
    let n := (enc z.1.1).length
    let d := 6 * q.eval n + 1
    let m := r.eval n
    let ℓ := w.eval n
    let cnt := ((List.range (2 * d)).filter fun j ↦
      V ((z.1.1, (z.1.2.drop (j * m)).take m),
         slotDecode ℓ ((z.2.drop (j * (2 * ℓ))).take (2 * ℓ)))).length
    decide (d ≤ cnt)
  have hV₀P : ComputableInPolyTime
      (encodeProdList (encodeProdList enc (id : List Bool → List Bool))
        (id : List Bool → List Bool)) encodeBool V₀ := by
    let e1 := encodeProdList enc (id : List Bool → List Bool)
    let e2 := encodeProdList e1 (id : List Bool → List Bool)
    have hz1 := computableInPolyTime_fst e1 (id : List Bool → List Bool)
    have hx := hz1.comp (computableInPolyTime_fst enc (id : List Bool → List Bool))
    have hc := hz1.comp (computableInPolyTime_snd enc (id : List Bool → List Bool))
    have hp := computableInPolyTime_snd e1 (id : List Bool → List Bool)
    have hd := polyTime_add (polyTime_mul (computableInPolyTime_const e2 unaryUnit 6)
      (hx.comp (computableInPolyTime_evalPoly_unary enc q)))
      (computableInPolyTime_const e2 unaryUnit 1)
    have hK := polyTime_mul (computableInPolyTime_const e2 unaryUnit 2) hd
    have hm := hx.comp (computableInPolyTime_evalPoly_unary enc r)
    have hℓ := hx.comp (computableInPolyTime_evalPoly_unary enc w)
    have hpred : ComputableInPolyTime (encodeProdList e2 unaryUnit) encodeBool
        (fun u : ((α × List Bool) × List Bool) × ℕ ↦
          V ((u.1.1.1, (u.1.1.2.drop (u.2 * r.eval (enc u.1.1.1).length)).take
                (r.eval (enc u.1.1.1).length)),
             slotDecode (w.eval (enc u.1.1.1).length)
               ((u.1.2.drop (u.2 * (2 * w.eval (enc u.1.1.1).length))).take
                 (2 * w.eval (enc u.1.1.1).length)))) := by
      have hu1 := computableInPolyTime_fst e2 unaryUnit
      have hj := computableInPolyTime_snd e2 unaryUnit
      have hcblk := ((polyTime_list_drop (hu1.comp hc) (polyTime_mul hj (hu1.comp hm))).prodMk
        (hu1.comp hm)).comp computableInPolyTime_list_take
      have h2ℓ := polyTime_mul (computableInPolyTime_const _ unaryUnit 2) (hu1.comp hℓ)
      have hpblk := ((polyTime_list_drop (hu1.comp hp) (polyTime_mul hj h2ℓ)).prodMk h2ℓ).comp
        computableInPolyTime_list_take
      exact (((hu1.comp hx).prodMk hcblk).prodMk
        (computableInPolyTime_slotDecode (hu1.comp hℓ) hpblk)).comp hVP
    exact polyTime_le hd (hK.count_lt hpred)
  refine ⟨w₀, V₀, hV₀P, fun x ↦ ?_⟩
  set n := (enc x).length; set qv := q.eval n; set d := 6 * qv + 1; set K := 2 * d
  set m := r.eval n; set ℓ := w.eval n
  have hKpos : 0 < K := by omega
  have hM_eq : r₀.eval n = K * m := by
    simp only [r₀, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, K, d, qv, m]; ring
  have hL_eq : w₀.eval n = K * (2 * ℓ) := by
    simp only [w₀, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, K, d, qv, ℓ]; ring
  let splitEquiv : (Fin (K * m) → Bool) ≃ (Fin K → Fin m → Bool) :=
    { toFun := fun u j k ↦ u ⟨j.val * m + k.val, by
        calc j.val * m + k.val < j.val * m + m := Nat.add_lt_add_left k.isLt _
          _ = (j.val + 1) * m := by ring
          _ ≤ K * m := Nat.mul_le_mul_right m j.isLt⟩
      invFun := fun F idx ↦
        have hm0 : 0 < m := Nat.pos_of_ne_zero fun h ↦ by have := idx.isLt; simp [h] at this
        F ⟨idx.val / m, Nat.div_lt_of_lt_mul (mul_comm K m ▸ idx.isLt)⟩
          ⟨idx.val % m, Nat.mod_lt idx.val hm0⟩
      left_inv := fun u ↦ by
        funext idx; dsimp only; congr 1; apply Fin.ext; dsimp only
        rw [Nat.mul_comm, Nat.div_add_mod]
      right_inv := fun F ↦ by
        funext j k; have hm0 : 0 < m := Nat.zero_lt_of_lt k.isLt; dsimp only; congr 1
        · apply Fin.ext; dsimp only
          rw [Nat.mul_comm, Nat.mul_add_div hm0, Nat.div_eq_of_lt k.isLt, Nat.add_zero]
        · apply Fin.ext; dsimp only
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt] }
  have hblock (u : Fin (K * m) → Bool) (j : Fin K) :
      ((List.ofFn u).drop (j.val * m)).take m = List.ofFn (splitEquiv u j) := by
    apply List.ext_getElem
    · have hle : j.val * m + m ≤ K * m := by
        calc j.val * m + m = (j.val + 1) * m := by ring
          _ ≤ K * m := Nat.mul_le_mul_right m j.isLt
      simp only [List.length_take, List.length_drop, List.length_ofFn]; omega
    · intro k _ _; simp [splitEquiv]
  let Good : Finset (Fin m → Bool) := amAcceptCoins V x m ℓ
  have hacc_iff (u : Fin (K * m) → Bool) :
      (∃ P : List Bool, P.length ≤ K * (2 * ℓ) ∧ V₀ ((x, List.ofFn u), P) = true) ↔
        d ≤ (Finset.univ.filter fun j : Fin K ↦ splitEquiv u j ∈ Good).card := by
    constructor
    · rintro ⟨P, _, hP⟩
      dsimp only [V₀] at hP; rw [decide_eq_true_eq] at hP
      refine le_trans hP ?_
      rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
      refine Finset.card_le_card_of_injOn (fun j ↦ if h : j < K then ⟨j, h⟩ else ⟨0, hKpos⟩) ?_ ?_
      · intro j hj
        have hjm := List.mem_filter.mp (List.mem_toFinset.mp hj)
        have hlt : j < K := List.mem_range.mp hjm.1
        simp only [hlt, ↓reduceDIte, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        exact mem_amAcceptCoins.mpr ⟨slotDecode ℓ ((P.drop (j * (2 * ℓ))).take (2 * ℓ)),
          length_slotDecode_le _ _, by rw [← hblock u ⟨j, hlt⟩]; exact hjm.2⟩
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1 : j₁ < K := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hj₁)).1
        have h2 : j₂ < K := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hj₂)).1
        simp only [h1, h2, ↓reduceDIte, Fin.mk.injEq] at heq; exact heq
    · intro hcard
      let pick (j : ℕ) : List Bool :=
        if hj : j < K then
          if h : splitEquiv u ⟨j, hj⟩ ∈ Good then Classical.choose (mem_amAcceptCoins.mp h) else []
        else []
      have hpick_len (j : ℕ) : (pick j).length ≤ ℓ := by
        dsimp only [pick]; split_ifs with hj h
        · exact (Classical.choose_spec (mem_amAcceptCoins.mp h)).1
        · exact Nat.zero_le _
        · exact Nat.zero_le _
      let P : List Bool := (List.range K).flatMap fun j ↦ slotEncode ℓ (pick j)
      refine ⟨P, by rw [length_flatMap_fixed _ fun j _ ↦ length_slotEncode (hpick_len j)], ?_⟩
      dsimp only [V₀]; rw [decide_eq_true_eq]
      refine le_trans hcard ?_
      rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
      refine Finset.card_le_card_of_injOn (fun j : Fin K ↦ j.val) ?_
        (fun _ _ _ _ heq ↦ Fin.ext heq)
      intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, List.mem_range]
      refine ⟨j.isLt, ?_⟩
      rw [hblock u j, drop_take_flatMap_fixed _ (fun k _ ↦ length_slotEncode (hpick_len k)) j.isLt,
        slotDecode_slotEncode (hpick_len j.val)]
      have hp_eq : pick j.val = Classical.choose (mem_amAcceptCoins.mp hj) := by
        simp [pick, j.isLt, hj]
      rw [hp_eq]; exact (Classical.choose_spec (mem_amAcceptCoins.mp hj)).2
  have hpow_step : 2 ^ qv * 8 ^ d ≤ 9 ^ d := by
    have h6 : 2 * 8 ^ 6 ≤ 9 ^ 6 := by norm_num
    have h1 : 2 ^ qv * 8 ^ (6 * qv) ≤ 9 ^ (6 * qv) := by
      calc 2 ^ qv * 8 ^ (6 * qv) = (2 * 8 ^ 6) ^ qv := by rw [mul_pow, ← pow_mul]
        _ ≤ (9 ^ 6) ^ qv := Nat.pow_le_pow_left h6 qv
        _ = 9 ^ (6 * qv) := by rw [← pow_mul]
    change 2 ^ qv * 8 ^ (6 * qv + 1) ≤ 9 ^ (6 * qv + 1)
    rw [pow_succ, pow_succ, ← mul_assoc]
    exact Nat.mul_le_mul h1 (by norm_num)
  have hmain_card :
      (amAcceptCoins V₀ x (r₀.eval n) (w₀.eval n)).card =
        (Finset.univ.filter fun F : Fin K → Fin m → Bool ↦
          d ≤ (Finset.univ.filter fun j : Fin K ↦ F j ∈ Good).card).card := by
    let e : (Fin (r₀.eval n) → Bool) ≃ (Fin K → Fin m → Bool) :=
      (Equiv.arrowCongr (finCongr hM_eq) (Equiv.refl Bool)).trans splitEquiv
    have hof (c : Fin (r₀.eval n) → Bool) :
        List.ofFn c = List.ofFn (splitEquiv.symm (e c)) := by
      apply List.ext_getElem
      · simp [hM_eq]
      · intro i hi1 _; simp [e]
    refine Finset.card_bij (fun c _ ↦ e c) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
    · intro c hc
      simp only [mem_amAcceptCoins, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      rw [hof c, hL_eq] at hc
      simpa only [Equiv.apply_symm_apply] using (hacc_iff (splitEquiv.symm (e c))).mp hc
    · intro F hF
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hF
      refine ⟨e.symm F, ?_, e.apply_symm_apply F⟩
      rw [mem_amAcceptCoins, hof (e.symm F), e.apply_symm_apply, hL_eq]
      exact (hacc_iff (splitEquiv.symm F)).mpr (by simpa using hF)
  have h2M : 2 ^ (r₀.eval n) = (2 ^ m) ^ K := by rw [hM_eq, ← pow_mul, mul_comm]
  obtain ⟨hyes, hno⟩ := hVL x
  constructor
  · intro hxA
    have hBad : 3 * (Goodᶜ : Finset (Fin m → Bool)).card ≤ 2 ^ m := by
      have hcard := Finset.card_compl Good
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hcard
      have hle : Good.card ≤ 2 ^ m := by
        simpa [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using Finset.card_le_univ Good
      have h1 : 2 * 2 ^ m ≤ 3 * Good.card := hyes hxA
      omega
    have hsub : 2 ^ (r₀.eval n) - (amAcceptCoins V₀ x (r₀.eval n) (w₀.eval n)).card ≤
        (Finset.univ.filter fun F : Fin K → Fin m → Bool ↦
          d ≤ (Finset.univ.filter fun j : Fin K ↦ F j ∈ Goodᶜ).card).card := by
      rw [hmain_card, h2M]
      have hcompl_card : (2 ^ m) ^ K -
          (Finset.univ.filter fun F : Fin K → Fin m → Bool ↦
            d ≤ (Finset.univ.filter fun j : Fin K ↦ F j ∈ Good).card).card =
          (Finset.univ.filter fun F : Fin K → Fin m → Bool ↦
            d ≤ (Finset.univ.filter fun j : Fin K ↦ F j ∈ Good).card)ᶜ.card := by
        rw [Finset.card_compl, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, Fintype.card_bool]
      rw [hcompl_card]
      refine Finset.card_le_card fun F hF ↦ ?_
      simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hF ⊢
      have hpart : (Finset.univ.filter fun j : Fin K ↦ F j ∈ Good).card +
          (Finset.univ.filter fun j : Fin K ↦ F j ∉ Good).card = 2 * d := by
        have hd : Disjoint (Finset.univ.filter fun j : Fin K ↦ F j ∈ Good)
            (Finset.univ.filter fun j : Fin K ↦ F j ∉ Good) :=
          Finset.disjoint_left.mpr fun j h1 h2 ↦
            (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        have hu : (Finset.univ.filter fun j : Fin K ↦ F j ∈ Good) ∪
            (Finset.univ.filter fun j : Fin K ↦ F j ∉ Good) = Finset.univ := by
          ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            iff_true]; exact em _
        rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
      omega
    have hmaj := majority_bad_count_le (d := d) hBad
    have hmul : 9 ^ d * (2 ^ qv * (2 ^ (r₀.eval n) -
        (amAcceptCoins V₀ x (r₀.eval n) (w₀.eval n)).card)) ≤ 9 ^ d * (2 ^ m) ^ K := by
      calc 9 ^ d * (2 ^ qv * (2 ^ (r₀.eval n) - (amAcceptCoins V₀ x (r₀.eval n) (w₀.eval n)).card))
          ≤ 2 ^ qv * (9 ^ d * (Finset.univ.filter fun F : Fin K → Fin m → Bool ↦
              d ≤ (Finset.univ.filter fun j : Fin K ↦ F j ∈ Goodᶜ).card).card) := by
            rw [mul_left_comm]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsub)
        _ ≤ 2 ^ qv * (8 ^ d * (2 ^ m) ^ K) := Nat.mul_le_mul_left _ hmaj
        _ = (2 ^ qv * 8 ^ d) * (2 ^ m) ^ K := by ring
        _ ≤ 9 ^ d * (2 ^ m) ^ K := Nat.mul_le_mul_right _ hpow_step
    rw [← h2M] at hmul
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  · intro hxA
    have hmaj := majority_bad_count_le (d := d) (hno hxA)
    rw [hmain_card, h2M]
    have hmul : 9 ^ d * (2 ^ qv * (Finset.univ.filter fun F : Fin K → Fin m → Bool ↦
        d ≤ (Finset.univ.filter fun j : Fin K ↦ F j ∈ Good).card).card) ≤
        9 ^ d * (2 ^ m) ^ K := by
      calc 9 ^ d * (2 ^ qv * _) = 2 ^ qv * (9 ^ d * _) := by ring
        _ ≤ 2 ^ qv * (8 ^ d * (2 ^ m) ^ K) := Nat.mul_le_mul_left _ hmaj
        _ = (2 ^ qv * 8 ^ d) * (2 ^ m) ^ K := by ring
        _ ≤ 9 ^ d * (2 ^ m) ^ K := Nat.mul_le_mul_right _ hpow_step
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)

/-! ### 3. Polynomial Hierarchy Equivalence with `InNP`, `InCoNP`, `InSigma2P`, `InPi2P` -/

private lemma inP_reencode_prod {α : Type} {enc : α ↪ List Bool} {B : Set (α × List Bool)} :
    B ∈ P (encPair enc encBits) ↔ InP (encodeProdList enc (id : List Bool → List Bool)) B := by
  have hb : HasCslibEncoding (encodeProdList enc (id : List Bool → List Bool))
      (encPair enc encBits) := inferInstance
  constructor
  · intro hB; rcases inP_iff.mp hB with ⟨d, hd, hdp⟩
    exact inP_iff.mpr ⟨d, hd, hb.to_cslib.comp hdp⟩
  · intro hB; rcases inP_iff.mp hB with ⟨d, hd, hdp⟩
    exact inP_iff.mpr ⟨d, hd, hb.of_cslib.comp hdp⟩

private lemma SigmaP_one_eq_NP {α : Type} (enc : α ↪ List Bool) : SigmaP 1 enc = NP enc := by
  ext A
  change (∃ (q : Polynomial ℕ) (B : Set (α × List Bool)),
      Bᶜ ∈ P (encPair enc encBits) ∧
      ∀ x : α, x ∈ A ↔ ∃ w : List Bool, w.length ≤ q.eval (enc x).length ∧ (x, w) ∈ B) ↔
    InNP enc A
  rw [inNP_iff]
  constructor
  · rintro ⟨q, B, hBc, hA⟩
    have hB : InP (encodeProdList enc (id : List Bool → List Bool)) B := by
      simpa only [compl_compl] using (inP_reencode_prod.mp hBc).compl
    rcases inP_iff.mp hB with ⟨V, hV, hVP⟩
    exact ⟨q, V, hVP, fun x ↦ by simpa only [← hV] using hA x⟩
  · rintro ⟨q, V, hVP, hA⟩
    exact ⟨q, {p | V p = true},
      inP_reencode_prod.mpr (inP_iff.mpr ⟨V, fun _ ↦ Iff.rfl, hVP⟩).compl, hA⟩

private lemma mem_SigmaP_two_iff_inSigma2P {α : Type} {enc : α ↪ List Bool} {A : Set α} :
    A ∈ SigmaP 2 enc ↔ InSigma2P enc A := by
  constructor
  · rintro ⟨q₁, B, hBc, hA⟩
    rw [SigmaP_one_eq_NP] at hBc
    rcases inNP_iff.mp hBc with ⟨q₂, V, hVP, hVB⟩
    have hb : HasCslibEncoding (encodeProdList enc (id : List Bool → List Bool))
        (encPair enc encBits) := inferInstance
    let s : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + Polynomial.C 1 + q₁
    let q₂' : Polynomial ℕ := q₂.comp s
    let V' : (α × List Bool) × List Bool → Bool := fun z ↦
      if decide (z.2.length ≤ q₂.eval (encPair enc encBits z.1).length) then !(V (z.1, z.2))
      else true
    have hV'P : ComputableInPolyTime
        (encodeProdList (encodeProdList enc (id : List Bool → List Bool))
          (id : List Bool → List Bool)) encodeBool V' := by
      let e1 := encodeProdList enc (id : List Bool → List Bool)
      let e2 := encodeProdList e1 (id : List Bool → List Bool)
      have hp := computableInPolyTime_fst e1 (id : List Bool → List Bool)
      have hv := computableInPolyTime_snd e1 (id : List Bool → List Bool)
      have hvp := (((hp.comp hb.to_cslib).prodMk hv).comp hVP).not
      have hcond := polyTime_le (hv.comp (computableInPolyTime_length (id : List Bool → List Bool)))
        ((hp.comp hb.to_cslib).comp (computableInPolyTime_evalPoly_unary (encPair enc encBits) q₂))
      exact ComputableInPolyTime.ite hcond hvp (computableInPolyTime_const e2 encodeBool true)
    refine inSigma2P_iff.mpr ⟨q₁, q₂', V', hV'P, fun x ↦ ?_⟩
    rw [hA x]
    constructor
    · rintro ⟨u, hu, huB⟩
      refine ⟨u, hu, fun v _ ↦ ?_⟩
      dsimp only [V']; split_ifs with hv
      · rw [decide_eq_true_eq] at hv
        have hfalse : V ((x, u), v) = false := by
          by_contra hne
          have htrue : V ((x, u), v) = true := by cases h : V ((x, u), v) <;> simp_all
          exact (show (x, u) ∉ Bᶜ from fun hc ↦ hc huB) ((hVB (x, u)).mpr ⟨v, hv, htrue⟩)
        simp [hfalse]
      · rfl
    · rintro ⟨u, hu, huv⟩
      refine ⟨u, hu, ?_⟩
      by_contra hnotB
      obtain ⟨v, hv, hVt⟩ := (hVB (x, u)).mp hnotB
      have hlen_pair : (encPair enc encBits (x, u)).length ≤ s.eval (enc x).length := by
        simp only [encPair_apply, List.length_append, frameBits_length, encBits,
          Function.Embedding.refl_apply, s, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X]
        omega
      have hv' : v.length ≤ q₂'.eval (enc x).length := by
        rw [Polynomial.eval_comp]; exact hv.trans (polynomial_eval_mono q₂ hlen_pair)
      have hres := huv v hv'; dsimp only [V'] at hres
      simp only [hv, decide_true, ↓reduceIte, hVt] at hres; cases hres
  · intro hA
    rcases inSigma2P_iff.mp hA with ⟨q₁, q₂, V, hVP, hAV⟩
    have hb : HasCslibEncoding (encodeProdList enc (id : List Bool → List Bool))
        (encPair enc encBits) := inferInstance
    let B : Set (α × List Bool) :=
      {p | ∀ v : List Bool, v.length ≤ q₂.eval (enc p.1).length → V (p, v) = true}
    refine ⟨q₁, B, ?_, hAV⟩
    rw [SigmaP_one_eq_NP]
    let e2 := encodeProdList (encPair enc encBits) (id : List Bool → List Bool)
    have hV' : ComputableInPolyTime e2 encodeBool
        (fun z : (α × List Bool) × List Bool ↦
          decide (z.2.length ≤ q₂.eval (enc z.1.1).length) && !(V z)) := by
      have hp := computableInPolyTime_fst (encPair enc encBits) (id : List Bool → List Bool)
      have hv := computableInPolyTime_snd (encPair enc encBits) (id : List Bool → List Bool)
      have hp_prod := hp.comp hb.of_cslib
      have hx := hp_prod.comp (computableInPolyTime_fst enc (id : List Bool → List Bool))
      have hcond := polyTime_le (hv.comp (computableInPolyTime_length (id : List Bool → List Bool)))
        (hx.comp (computableInPolyTime_evalPoly_unary enc q₂))
      exact hcond.and (((hp_prod.prodMk hv).comp hVP).not)
    refine inNP_iff.mpr ⟨q₂, fun z ↦ decide (z.2.length ≤ q₂.eval (enc z.1.1).length) && !(V z),
      hV', fun p ↦ ?_⟩
    have hlen_le : (enc p.1).length ≤ (encPair enc encBits p).length := by
      simp only [encPair_apply, List.length_append, frameBits_length]; omega
    change (¬ ∀ v : List Bool, v.length ≤ q₂.eval (enc p.1).length → V (p, v) = true) ↔ _
    push Not
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
    constructor
    · rintro ⟨v, hv, hne⟩
      refine ⟨v, hv.trans (polynomial_eval_mono q₂ hlen_le), hv, ?_⟩
      cases h : V (p, v) <;> simp_all
    · rintro ⟨v, _, hv, hf⟩
      exact ⟨v, hv, by simp [hf]⟩

private lemma mem_PiP_two_iff_inPi2P {α : Type} {enc : α ↪ List Bool} {A : Set α} :
    A ∈ PiP 2 enc ↔ InPi2P enc A := by
  rw [inPi2P_iff_compl_inSigma2P, ← mem_SigmaP_two_iff_inSigma2P]; rfl

private lemma SigmaP_subset_SigmaP_succ (k : ℕ) :
    ∀ {α : Type} (enc : α ↪ List Bool), SigmaP k enc ⊆ SigmaP (k + 1) enc := by
  induction k with
  | zero => intro α enc A hA; rw [SigmaP_one_eq_NP]; exact hA.inNP
  | succ k ih =>
    intro α enc A hA
    rcases hA with ⟨q, B, hBc, hAB⟩
    exact ⟨q, B, ih (encPair enc encBits) hBc, hAB⟩

private lemma SigmaP_mono {j k : ℕ} (hjk : j ≤ k) {α : Type} (enc : α ↪ List Bool) :
    SigmaP j enc ⊆ SigmaP k enc := by
  induction hjk with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans (SigmaP_subset_SigmaP_succ _ enc)

private lemma SigmaP_two_collapse_step
    (h2 : ∀ {γ : Type} (encC : γ ↪ List Bool), SigmaP 2 encC = PiP 2 encC)
    {k : ℕ}
    (ih : ∀ {γ : Type} (encC : γ ↪ List Bool), SigmaP k encC ⊆ SigmaP 2 encC) :
    ∀ {α : Type} (enc : α ↪ List Bool), SigmaP (k + 1) enc ⊆ SigmaP 2 enc := by
  intro α enc A hA
  rcases hA with ⟨q, B, hBc, hAB⟩
  have hBc2 : Bᶜ ∈ SigmaP 2 (encPair enc encBits) := ih (encPair enc encBits) hBc
  rw [h2 (encPair enc encBits)] at hBc2
  have hB2 : B ∈ SigmaP 2 (encPair enc encBits) := by
    change Bᶜᶜ ∈ SigmaP 2 (encPair enc encBits) at hBc2
    simpa only [compl_compl] using hBc2
  rcases inSigma2P_iff.mp (mem_SigmaP_two_iff_inSigma2P.mp hB2) with ⟨q₁, q₂, V, hVP, hBV⟩
  have hb : HasCslibEncoding (encodeProdList enc (id : List Bool → List Bool))
      (encPair enc encBits) := inferInstance
  let s : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + Polynomial.C 1 + q
  let q₁' : Polynomial ℕ := q₁.comp s
  let q₂' : Polynomial ℕ := q₂.comp s
  let qz : Polynomial ℕ := Polynomial.C 2 * q + Polynomial.C 2 * q₁'
  let V' : (α × List Bool) × List Bool → Bool := fun z ↦
    let n := (enc z.1.1).length
    let ℓ₁ := q.eval n
    let ℓ₂ := q₁'.eval n
    let w := slotDecode ℓ₁ (z.1.2.take (2 * ℓ₁))
    let u := slotDecode ℓ₂ ((z.1.2.drop (2 * ℓ₁)).take (2 * ℓ₂))
    let plen := (encPair enc encBits (z.1.1, w)).length
    decide (u.length ≤ q₁.eval plen) &&
      (if decide (z.2.length ≤ q₂.eval plen) then V (((z.1.1, w), u), z.2) else true)
  have hV'P : ComputableInPolyTime
      (encodeProdList (encodeProdList enc (id : List Bool → List Bool))
        (id : List Bool → List Bool)) encodeBool V' := by
    let e1 := encodeProdList enc (id : List Bool → List Bool)
    let e2 := encodeProdList e1 (id : List Bool → List Bool)
    have hz1 := computableInPolyTime_fst e1 (id : List Bool → List Bool)
    have hx := hz1.comp (computableInPolyTime_fst enc (id : List Bool → List Bool))
    have hwc := hz1.comp (computableInPolyTime_snd enc (id : List Bool → List Bool))
    have hv := computableInPolyTime_snd e1 (id : List Bool → List Bool)
    have hℓ₁ := hx.comp (computableInPolyTime_evalPoly_unary enc q)
    have hℓ₂ := hx.comp (computableInPolyTime_evalPoly_unary enc q₁')
    have h2ℓ₁ := polyTime_mul (computableInPolyTime_const e2 unaryUnit 2) hℓ₁
    have h2ℓ₂ := polyTime_mul (computableInPolyTime_const e2 unaryUnit 2) hℓ₂
    have hw := computableInPolyTime_slotDecode hℓ₁
      ((hwc.prodMk h2ℓ₁).comp computableInPolyTime_list_take)
    have hu := computableInPolyTime_slotDecode hℓ₂
      (((polyTime_list_drop hwc h2ℓ₁).prodMk h2ℓ₂).comp computableInPolyTime_list_take)
    have hpair := (hx.prodMk hw).comp hb.to_cslib
    have hcu := polyTime_le (hu.comp (computableInPolyTime_length (id : List Bool → List Bool)))
      (hpair.comp (computableInPolyTime_evalPoly_unary (encPair enc encBits) q₁))
    have hcv := polyTime_le (hv.comp (computableInPolyTime_length (id : List Bool → List Bool)))
      (hpair.comp (computableInPolyTime_evalPoly_unary (encPair enc encBits) q₂))
    exact hcu.and (ComputableInPolyTime.ite hcv (((hpair.prodMk hu).prodMk hv).comp hVP)
      (computableInPolyTime_const e2 encodeBool true))
  refine mem_SigmaP_two_iff_inSigma2P.mpr (inSigma2P_iff.mpr ⟨qz, q₂', V', hV'P, fun x ↦ ?_⟩)
  rw [hAB x]
  set n := (enc x).length; set ℓ₁ := q.eval n; set ℓ₂ := q₁'.eval n
  have hpair_le {w : List Bool} (hw : w.length ≤ ℓ₁) :
      (encPair enc encBits (x, w)).length ≤ s.eval n := by
    simp only [encPair_apply, List.length_append, frameBits_length, encBits,
      Function.Embedding.refl_apply, s, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, ℓ₁] at hw ⊢; omega
  constructor
  · rintro ⟨w, hw, hwB⟩
    obtain ⟨u, hu, huv⟩ := (hBV (x, w)).mp hwB
    have hu2 : u.length ≤ ℓ₂ := by
      simpa only [ℓ₂, q₁', Polynomial.eval_comp] using
        hu.trans (polynomial_eval_mono q₁ (hpair_le hw))
    let wc := slotEncode ℓ₁ w ++ slotEncode ℓ₂ u
    have hwc_len : wc.length ≤ qz.eval n := by
      simp only [wc, List.length_append, length_slotEncode hw, length_slotEncode hu2, qz,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, ℓ₁, ℓ₂]; omega
    have hw_dec : slotDecode ℓ₁ (wc.take (2 * ℓ₁)) = w := by
      rw [show wc.take (2 * ℓ₁) = slotEncode ℓ₁ w by
        rw [List.take_append_of_le_length (le_of_eq (length_slotEncode hw).symm),
          List.take_of_length_le (le_of_eq (length_slotEncode hw))]]
      exact slotDecode_slotEncode hw
    have hu_dec : slotDecode ℓ₂ ((wc.drop (2 * ℓ₁)).take (2 * ℓ₂)) = u := by
      rw [show (wc.drop (2 * ℓ₁)).take (2 * ℓ₂) = slotEncode ℓ₂ u by
        rw [List.drop_append_of_le_length (le_of_eq (length_slotEncode hw).symm),
          List.drop_of_length_le (le_of_eq (length_slotEncode hw)), List.nil_append,
          List.take_of_length_le (le_of_eq (length_slotEncode hu2))]]
      exact slotDecode_slotEncode hu2
    refine ⟨wc, hwc_len, fun v _ ↦ ?_⟩
    dsimp only [V']; rw [hw_dec, hu_dec]; simp only [hu, decide_true, Bool.true_and]
    split_ifs with hv
    · exact huv v (decide_eq_true_eq.mp hv)
    · rfl
  · rintro ⟨wc, _, hwv⟩
    let w := slotDecode ℓ₁ (wc.take (2 * ℓ₁))
    let u := slotDecode ℓ₂ ((wc.drop (2 * ℓ₁)).take (2 * ℓ₂))
    have hw_len : w.length ≤ ℓ₁ := length_slotDecode_le _ _
    have hnil := hwv [] (Nat.zero_le _); dsimp only [V'] at hnil
    have hu_len : u.length ≤ q₁.eval (encPair enc encBits (x, w)).length :=
      decide_eq_true_eq.mp ((Bool.and_eq_true _ _).mp hnil).1
    refine ⟨w, hw_len, (hBV (x, w)).mpr ⟨u, hu_len, fun v hv ↦ ?_⟩⟩
    have hv' : v.length ≤ q₂'.eval n := by
      simpa only [q₂', Polynomial.eval_comp] using
        hv.trans (polynomial_eval_mono q₂ (hpair_le hw_len))
    have hres := hwv v hv'; dsimp only [V'] at hres
    have h2 := ((Bool.and_eq_true _ _).mp hres).2
    dsimp only [w, u, n, ℓ₁, ℓ₂] at hv ⊢
    simpa only [hv, decide_true, ↓reduceIte] using h2

private lemma PH_eq_SigmaP_two_of_SigmaP_two_eq_PiP_two
    (h2 : ∀ {γ : Type} (encC : γ ↪ List Bool), SigmaP 2 encC = PiP 2 encC)
    {α : Type} (enc : α ↪ List Bool) :
    PH enc = SigmaP 2 enc := by
  have hall : ∀ (k : ℕ) (γ : Type) (encC : γ ↪ List Bool), SigmaP k encC ⊆ SigmaP 2 encC := by
    intro k
    induction k with
    | zero => intro γ encC; exact SigmaP_mono (Nat.zero_le 2) encC
    | succ k ih =>
      by_cases hk : 2 ≤ k
      · intro γ encC; exact SigmaP_two_collapse_step h2 (fun e ↦ ih _ e) encC
      · intro γ encC; exact SigmaP_mono (show k + 1 ≤ 2 by omega) encC
  exact Set.Subset.antisymm (Set.iUnion_subset fun k ↦ hall k α enc)
    (Set.subset_iUnion (fun k ↦ SigmaP k enc) 2)

/-! ### 4. Core `AM` Theorems: Inclusions, Reductions, `AM ⊆ Π₂`, and Collapse -/

private theorem P_subset_NP {α : Type} {enc : α ↪ List Bool} : P enc ⊆ NP enc := fun _ hA ↦ hA.inNP
private theorem P_subset_coNP {α : Type} {enc : α ↪ List Bool} : P enc ⊆ coNP enc :=
  fun _ hA ↦ hA.inCoNP

private theorem NP_subset_AM {α : Type} {enc : α ↪ List Bool} : NP enc ⊆ AM enc := by
  intro A hA
  rcases inNP_iff.mp hA with ⟨q, V, hVP, hVA⟩
  let e1 := encodeProdList enc (id : List Bool → List Bool)
  let V' : (α × List Bool) × List Bool → Bool := fun z ↦ V (z.1.1, z.2)
  have hV'P : ComputableInPolyTime (encodeProdList e1 (id : List Bool → List Bool)) encodeBool V' :=
    (((computableInPolyTime_fst e1 (id : List Bool → List Bool)).comp
        (computableInPolyTime_fst enc (id : List Bool → List Bool))).prodMk
      (computableInPolyTime_snd e1 (id : List Bool → List Bool))).comp hVP
  refine ⟨0, q, V', hV'P, fun x ↦ ?_⟩
  set m := (0 : Polynomial ℕ).eval (enc x).length
  have hm0 : m = 0 := Polynomial.eval_zero
  constructor
  · intro hx
    have huniv : amAcceptCoins V' x m (q.eval (enc x).length) = Finset.univ := by
      ext c; simp only [mem_amAcceptCoins, Finset.mem_univ, iff_true, V']; exact (hVA x).mp hx
    rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, hm0]
    norm_num
  · intro hx
    have hemp : amAcceptCoins V' x m (q.eval (enc x).length) = ∅ := by
      ext c; simp only [mem_amAcceptCoins, Finset.notMem_empty, iff_false, V']
      exact mt (hVA x).mpr hx
    rw [hemp]; simp

private theorem BPP_subset_AM {α : Type} {enc : α ↪ List Bool} : BPP enc ⊆ AM enc := by
  intro A hA
  rcases inBPP_iff.mp hA with ⟨r, V, hVP, hVA⟩
  let e1 := encodeProdList enc (id : List Bool → List Bool)
  let V' : (α × List Bool) × List Bool → Bool := fun z ↦ V z.1
  have hV'P : ComputableInPolyTime (encodeProdList e1 (id : List Bool → List Bool)) encodeBool V' :=
    (computableInPolyTime_fst e1 (id : List Bool → List Bool)).comp hVP
  refine ⟨r, 0, V', hV'P, fun x ↦ ?_⟩
  have heq : amAcceptCoins V' x (r.eval (enc x).length) ((0 : Polynomial ℕ).eval (enc x).length) =
      acceptCoinFinset V x (r.eval (enc x).length) := by
    ext c; simp only [mem_amAcceptCoins, mem_acceptCoinFinset, Polynomial.eval_zero, V']
    exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨[], Nat.zero_le _, h⟩⟩
  simpa only [heq] using hVA x

private theorem PolyTimeReducible.compl {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {A : Set α} {B : Set β} (h : PolyTimeReducible encA encB A B) :
    PolyTimeReducible encA encB Aᶜ Bᶜ := by
  rcases polyTimeManyOneReducible_iff.mp h with ⟨f, hf, hiff⟩
  exact polyTimeManyOneReducible_iff.mpr ⟨f, hf, fun x ↦ not_congr (hiff x)⟩

private theorem PolyTimeReducible.mem_AM {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {A : Set α} {B : Set β} (h : PolyTimeReducible encA encB A B) (hB : B ∈ AM encB) :
    A ∈ AM encA := by
  rcases polyTimeManyOneReducible_iff.mp h with ⟨f, hfP, hfAB⟩
  rcases hB with ⟨r, w, V, hVP, hVB⟩
  rcases hfP.exists_output_length_poly with ⟨pf, hpf⟩
  let r' : Polynomial ℕ := r.comp pf
  let w' : Polynomial ℕ := w.comp pf
  let e1A := encodeProdList encA (id : List Bool → List Bool)
  let V' : (α × List Bool) × List Bool → Bool := fun z ↦
    decide (z.2.length ≤ w.eval (encB (f z.1.1)).length) &&
      V ((f z.1.1, z.1.2.take (r.eval (encB (f z.1.1)).length)), z.2)
  have hV'P : ComputableInPolyTime (encodeProdList e1A (id : List Bool → List Bool)) encodeBool
      V' := by
    have hz1 := computableInPolyTime_fst e1A (id : List Bool → List Bool)
    have hx := hz1.comp (computableInPolyTime_fst encA (id : List Bool → List Bool))
    have hc := hz1.comp (computableInPolyTime_snd encA (id : List Bool → List Bool))
    have hp := computableInPolyTime_snd e1A (id : List Bool → List Bool)
    have hfx := hx.comp hfP
    have hlen := polyTime_le (hp.comp (computableInPolyTime_length (id : List Bool → List Bool)))
      (hfx.comp (computableInPolyTime_evalPoly_unary encB w))
    have htake := (hc.prodMk (hfx.comp (computableInPolyTime_evalPoly_unary encB r))).comp
      computableInPolyTime_list_take
    exact hlen.and (((hfx.prodMk htake).prodMk hp).comp hVP)
  refine ⟨r', w', V', hV'P, fun x ↦ ?_⟩
  set m := r.eval (encB (f x)).length; set M := r'.eval (encA x).length
  set ℓ := w.eval (encB (f x)).length; set L := w'.eval (encA x).length
  have hmM : m ≤ M := by
    rw [show M = r.eval (pf.eval (encA x).length) from Polynomial.eval_comp]
    exact polynomial_eval_mono r (hpf x)
  have hℓL : ℓ ≤ L := by
    rw [show L = w.eval (pf.eval (encA x).length) from Polynomial.eval_comp]
    exact polynomial_eval_mono w (hpf x)
  have hcard_eq :
      (amAcceptCoins V' x M L).card = 2 ^ (M - m) * (amAcceptCoins V (f x) m ℓ).card := by
    classical
    let P : List Bool → Prop := fun u ↦
      ∃ proof : List Bool, proof.length ≤ ℓ ∧ V ((f x, u), proof) = true
    have h1 : amAcceptCoins V' x M L =
        Finset.univ.filter fun c : Fin M → Bool ↦ P ((List.ofFn c).take m) := by
      ext c; simp only [mem_amAcceptCoins, Finset.mem_filter, Finset.mem_univ, true_and, V',
        Bool.and_eq_true, decide_eq_true_eq, P]
      exact ⟨fun ⟨p, _, hpℓ, hV⟩ ↦ ⟨p, hpℓ, hV⟩, fun ⟨p, hpℓ, hV⟩ ↦ ⟨p, hpℓ.trans hℓL, hpℓ, hV⟩⟩
    have h2 : amAcceptCoins V (f x) m ℓ =
        Finset.univ.filter fun u : Fin m → Bool ↦ P (List.ofFn u) := by
      ext u; simp [mem_amAcceptCoins, P]
    rw [h1, h2, card_filter_take_eq_mul hmM P]
  have h2M : 2 ^ M = 2 ^ (M - m) * 2 ^ m := by rw [← pow_add, Nat.sub_add_cancel hmM]
  obtain ⟨hyes, hno⟩ := hVB (f x)
  dsimp only
  rw [hcard_eq, h2M]
  constructor
  · intro hxA
    calc 2 * (2 ^ (M - m) * 2 ^ m) = 2 ^ (M - m) * (2 * 2 ^ m) := by ring
      _ ≤ 2 ^ (M - m) * (3 * (amAcceptCoins V (f x) m ℓ).card) :=
          Nat.mul_le_mul_left _ (hyes ((hfAB x).mp hxA))
      _ = 3 * (2 ^ (M - m) * (amAcceptCoins V (f x) m ℓ).card) := by ring
  · intro hxA
    calc 3 * (2 ^ (M - m) * (amAcceptCoins V (f x) m ℓ).card)
        = 2 ^ (M - m) * (3 * (amAcceptCoins V (f x) m ℓ).card) := by ring
      _ ≤ 2 ^ (M - m) * 2 ^ m := Nat.mul_le_mul_left _ (hno (mt (hfAB x).mpr hxA))

private lemma poly_lt_pow_two_shift (m : ℕ) : 12 * m ^ 2 + 122 * m + 2 < 2 ^ (m + 10) := by
  have hm2 : m ^ 2 ≤ 4 * 2 ^ m := by
    induction m with
    | zero => norm_num
    | succ k ih =>
      rcases le_or_gt k 3 with hk | hk
      · interval_cases k <;> norm_num
      · have hk2 : 2 * k + 1 ≤ k ^ 2 := by nlinarith
        calc (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
          _ ≤ k ^ 2 + k ^ 2 := Nat.add_le_add_left hk2 _
          _ ≤ 4 * 2 ^ k + 4 * 2 ^ k := Nat.add_le_add ih ih
          _ = 4 * 2 ^ (k + 1) := by rw [pow_succ]; ring
  have hm : m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
  have hpow : 2 ^ (m + 10) = 1024 * 2 ^ m := by rw [pow_add]; ring
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  nlinarith

private lemma lautemann_yes {M : ℕ} {S : Finset (Fin M → Bool)}
    (hS : (M + 1) * (2 ^ M - S.card) < 2 ^ M) (s : Fin (M + 1) → Fin M → Bool) :
    ∃ u : Fin M → Bool, ∀ i : Fin (M + 1), (fun k ↦ xor (u k) (s i k)) ∈ S := by
  let badAt (i : Fin (M + 1)) : Finset (Fin M → Bool) :=
    Finset.univ.filter fun u ↦ (fun k ↦ xor (u k) (s i k)) ∉ S
  have hcard_i (i : Fin (M + 1)) : (badAt i).card = 2 ^ M - S.card := by
    let e : (Fin M → Bool) ≃ (Fin M → Bool) :=
      { toFun := fun u k ↦ xor (u k) (s i k)
        invFun := fun v k ↦ xor (v k) (s i k)
        left_inv := fun u ↦ by funext k; dsimp only; cases u k <;> cases s i k <;> rfl
        right_inv := fun v ↦ by funext k; dsimp only; cases v k <;> cases s i k <;> rfl }
    have hbij : (badAt i).card = (Sᶜ : Finset (Fin M → Bool)).card := by
      refine Finset.card_bij (fun u _ ↦ e u) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
      · intro u hu; exact Finset.mem_compl.mpr (Finset.mem_filter.mp hu).2
      · intro v hv
        refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
        simp only [badAt, Finset.mem_filter, Finset.mem_univ, true_and]
        have heq : (fun k ↦ xor (e.symm v k) (s i k)) = v := e.apply_symm_apply v
        rw [heq]; exact Finset.mem_compl.mp hv
    rw [hbij, Finset.card_compl, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  have hlt : (Finset.univ.biUnion badAt).card < (Finset.univ : Finset (Fin M → Bool)).card := by
    calc (Finset.univ.biUnion badAt).card ≤ ∑ i : Fin (M + 1), (badAt i).card :=
          Finset.card_biUnion_le
      _ = (M + 1) * (2 ^ M - S.card) := by simp [hcard_i]
      _ < 2 ^ M := hS
      _ = (Finset.univ : Finset (Fin M → Bool)).card := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  obtain ⟨u, _, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨u, fun i ↦ by_contra fun hnot ↦ hu (Finset.mem_biUnion.mpr
    ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hnot⟩⟩)⟩

private lemma lautemann_no {M : ℕ} {S : Finset (Fin M → Bool)} (hS : 2 * S.card ≤ 2 ^ M) :
    ∃ s : Fin (M + 1) → Fin M → Bool,
      ∀ u : Fin M → Bool, ¬ ∀ i : Fin (M + 1), (fun k ↦ xor (u k) (s i k)) ∈ S := by
  let hit (u : Fin M → Bool) : Finset (Fin (M + 1) → Fin M → Bool) :=
    Finset.univ.filter fun s ↦ ∀ i : Fin (M + 1), (fun k ↦ xor (u k) (s i k)) ∈ S
  have hcard_u (u : Fin M → Bool) : (hit u).card = S.card ^ (M + 1) := by
    let e : (Fin (M + 1) → Fin M → Bool) ≃ (Fin (M + 1) → Fin M → Bool) :=
      { toFun := fun s i k ↦ xor (u k) (s i k)
        invFun := fun t i k ↦ xor (u k) (t i k)
        left_inv := fun s ↦ by funext i k; dsimp only; cases u k <;> cases s i k <;> rfl
        right_inv := fun t ↦ by funext i k; dsimp only; cases u k <;> cases t i k <;> rfl }
    have hbij : (hit u).card = (Fintype.piFinset (fun _ : Fin (M + 1) ↦ S)).card := by
      refine Finset.card_bij (fun s _ ↦ e s) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
      · intro s hs; exact Fintype.mem_piFinset.mpr (Finset.mem_filter.mp hs).2
      · intro t ht
        refine ⟨e.symm t, ?_, e.apply_symm_apply t⟩
        simp only [hit, Finset.mem_filter, Finset.mem_univ, true_and]
        intro i
        have heq : (fun k ↦ xor (u k) (e.symm t i k)) = t i := congrFun (e.apply_symm_apply t) i
        rw [heq]; exact Fintype.mem_piFinset.mp ht i
    rw [hbij, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  let allHit := Finset.univ.biUnion hit
  have hle : allHit.card ≤ 2 ^ M * S.card ^ (M + 1) := by
    calc allHit.card ≤ ∑ u : Fin M → Bool, (hit u).card := Finset.card_biUnion_le
      _ = 2 ^ M * S.card ^ (M + 1) := by simp [hcard_u]
  have hlt : allHit.card < (Finset.univ : Finset (Fin (M + 1) → Fin M → Bool)).card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_bool]
    have hmul : 2 ^ (M + 1) * allHit.card < 2 ^ (M + 1) * (2 ^ M) ^ (M + 1) := by
      have hpos : 0 < (2 ^ M) ^ (M + 1) := by positivity
      have hpow : 2 ^ M < 2 ^ (M + 1) := by
        rw [pow_succ]; linarith [Nat.one_le_two_pow (n := M)]
      calc 2 ^ (M + 1) * allHit.card
          ≤ 2 ^ (M + 1) * (2 ^ M * S.card ^ (M + 1)) := Nat.mul_le_mul_left _ hle
        _ = 2 ^ M * (2 * S.card) ^ (M + 1) := by rw [mul_pow]; ring
        _ ≤ 2 ^ M * (2 ^ M) ^ (M + 1) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hS (M + 1))
        _ < 2 ^ (M + 1) * (2 ^ M) ^ (M + 1) := Nat.mul_lt_mul_of_pos_right hpow hpos
    exact Nat.lt_of_mul_lt_mul_left hmul
  obtain ⟨s, _, hs⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨s, fun u hu ↦ hs (Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u,
    Finset.mem_filter.mpr ⟨Finset.mem_univ s, hu⟩⟩)⟩

private theorem AM_subset_PiP_two {α : Type} {enc : α ↪ List Bool} : AM enc ⊆ PiP 2 enc := by
  intro A hA
  rcases hA with ⟨r, w, V, hVP, hVL⟩
  let q : Polynomial ℕ := r + Polynomial.C 10
  let r₀ : Polynomial ℕ := (Polynomial.C 12 * q + Polynomial.C 2) * r
  rcases amplify_exp_of_AM r w V hVP hVL q with ⟨w₀, V₀, hV₀P, hV₀A⟩
  let q₁ : Polynomial ℕ := (r₀ + Polynomial.C 1) * r₀
  let q₂ : Polynomial ℕ := r₀ + (r₀ + Polynomial.C 1) * (Polynomial.C 2 * w₀)
  let W : (α × List Bool) × List Bool → Bool := fun z ↦
    let M := r₀.eval (enc z.1.1).length
    let L := w₀.eval (enc z.1.1).length
    let cnt := ((List.range (M + 1)).filter fun i ↦
      let uXorS := (List.range M).map fun k ↦
        xor (z.2.getD k false) (z.1.2.getD (i * M + k) false)
      V₀ ((z.1.1, uXorS), slotDecode L ((z.2.drop (M + i * (2 * L))).take (2 * L)))).length
    decide (cnt = M + 1)
  have hWP : ComputableInPolyTime
      (encodeProdList (encodeProdList enc (id : List Bool → List Bool))
        (id : List Bool → List Bool)) encodeBool W := by
    let e1 := encodeProdList enc (id : List Bool → List Bool)
    let e2 := encodeProdList e1 (id : List Bool → List Bool)
    have hz1 := computableInPolyTime_fst e1 (id : List Bool → List Bool)
    have hx := hz1.comp (computableInPolyTime_fst enc (id : List Bool → List Bool))
    have hsh := hz1.comp (computableInPolyTime_snd enc (id : List Bool → List Bool))
    have hwit := computableInPolyTime_snd e1 (id : List Bool → List Bool)
    have hM := hx.comp (computableInPolyTime_evalPoly_unary enc r₀)
    have hL := hx.comp (computableInPolyTime_evalPoly_unary enc w₀)
    have hM1 := polyTime_add hM (computableInPolyTime_const e2 unaryUnit 1)
    have hpred : ComputableInPolyTime (encodeProdList e2 unaryUnit) encodeBool
        (fun p : ((α × List Bool) × List Bool) × ℕ ↦
          let M := r₀.eval (enc p.1.1.1).length
          let L := w₀.eval (enc p.1.1.1).length
          let uXorS := (List.range M).map fun k ↦
            xor (p.1.2.getD k false) (p.1.1.2.getD (p.2 * M + k) false)
          V₀ ((p.1.1.1, uXorS), slotDecode L ((p.1.2.drop (M + p.2 * (2 * L))).take (2 * L)))) := by
      have hp1 := computableInPolyTime_fst e2 unaryUnit
      have hi := computableInPolyTime_snd e2 unaryUnit
      have hMp := hp1.comp hM; have hLp := hp1.comp hL
      have hbit : ComputableInPolyTime (encodeProdList (encodeProdList e2 unaryUnit) unaryUnit)
          encodeBool (fun q : (((α × List Bool) × List Bool) × ℕ) × ℕ ↦
            xor (q.1.1.2.getD q.2 false)
              (q.1.1.1.2.getD (q.1.2 * r₀.eval (enc q.1.1.1.1).length + q.2) false)) := by
        have hq1 := computableInPolyTime_fst (encodeProdList e2 unaryUnit) unaryUnit
        have hk := computableInPolyTime_snd (encodeProdList e2 unaryUnit) unaryUnit
        have hb1 := polyTime_list_getD ((hq1.comp hp1).comp hwit) hk
        have hb2 := polyTime_list_getD ((hq1.comp hp1).comp hsh)
          (polyTime_add (polyTime_mul (hq1.comp hi) (hq1.comp hMp)) hk)
        exact (hb1.prodMk hb2).comp
          (computableInPolyTime_iff.mpr ⟨Turing.binaryBoolComputableInPolyTime xor⟩)
      have h2L := polyTime_mul (computableInPolyTime_const _ unaryUnit 2) hLp
      have hslot := ((polyTime_list_drop (hp1.comp hwit)
        (polyTime_add hMp (polyTime_mul hi h2L))).prodMk h2L).comp computableInPolyTime_list_take
      exact (((hp1.comp hx).prodMk (hMp.build_bool_list hbit)).prodMk
        (computableInPolyTime_slotDecode hLp hslot)).comp hV₀P
    exact polyTime_eq (hM1.count_lt hpred) hM1
  refine mem_PiP_two_iff_inPi2P.mpr (inPi2P_iff.mpr ⟨q₁, q₂, W, hWP, fun x ↦ ?_⟩)
  set n := (enc x).length; set M := r₀.eval n; set L := w₀.eval n
  set S : Finset (Fin M → Bool) := amAcceptCoins V₀ x M L
  have hq1_eq : q₁.eval n = (M + 1) * M := by simp [q₁, M]
  have hq2_eq : q₂.eval n = M + (M + 1) * (2 * L) := by simp [q₂, M, L]
  have hM_lt : M + 2 < 2 ^ q.eval n := by
    have hMeq : M = 12 * (r.eval n) ^ 2 + 122 * r.eval n := by
      simp only [M, r₀, q, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C]; ring
    have hqeq : q.eval n = r.eval n + 10 := by simp [q]
    rw [hMeq, hqeq]; exact poly_lt_pow_two_shift (r.eval n)
  obtain ⟨hyes0, hno0⟩ := hV₀A x
  constructor
  · intro hxA shifts _
    have hS_yes : (M + 1) * (2 ^ M - S.card) < 2 ^ M := by
      have h1 : 2 ^ q.eval n * (2 ^ M - S.card) ≤ 2 ^ M := hyes0 hxA
      by_cases h0 : 2 ^ M - S.card = 0
      · rw [h0, mul_zero]; positivity
      · exact lt_of_lt_of_le
          (Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pos_of_ne_zero h0)) h1
    let s : Fin (M + 1) → Fin M → Bool := fun i k ↦ shifts.getD (i.val * M + k.val) false
    obtain ⟨u, hu⟩ := lautemann_yes hS_yes s
    let pick (i : ℕ) : List Bool :=
      if hi : i < M + 1 then Classical.choose (mem_amAcceptCoins.mp (hu ⟨i, hi⟩)) else []
    have hpick_len (i : ℕ) : (pick i).length ≤ L := by
      dsimp only [pick]; split_ifs with hi
      · exact (Classical.choose_spec (mem_amAcceptCoins.mp (hu ⟨i, hi⟩))).1
      · exact Nat.zero_le _
    let wit : List Bool := List.ofFn u ++ (List.range (M + 1)).flatMap fun i ↦ slotEncode L (pick i)
    refine ⟨wit, by rw [hq2_eq, List.length_append, List.length_ofFn,
      length_flatMap_fixed _ fun i _ ↦ length_slotEncode (hpick_len i)], ?_⟩
    dsimp only [W]; rw [decide_eq_true_eq]
    have hall : ∀ i ∈ List.range (M + 1),
        V₀ ((x, (List.range M).map fun k ↦ xor (wit.getD k false) (shifts.getD (i * M + k) false)),
          slotDecode L ((wit.drop (M + i * (2 * L))).take (2 * L))) = true := by
      intro i hi; have hilt : i < M + 1 := List.mem_range.mp hi
      have huXor : ((List.range M).map fun k ↦
          xor (wit.getD k false) (shifts.getD (i * M + k) false)) =
          List.ofFn (fun k : Fin M ↦ xor (u k) (s ⟨i, hilt⟩ k)) := by
        apply List.ext_getElem
        · simp
        · intro k hk1 _; simp only [List.length_map, List.length_range] at hk1
          simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, s]
          have hget : wit.getD k false = u ⟨k, hk1⟩ := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hk1])]
            simp [hk1]
          rw [hget]
      have hyi : slotDecode L ((wit.drop (M + i * (2 * L))).take (2 * L)) = pick i := by
        have hdrop : wit.drop (M + i * (2 * L)) =
            ((List.range (M + 1)).flatMap fun j ↦ slotEncode L (pick j)).drop (i * (2 * L)) := by
          rw [← List.drop_drop]
          have h1 : wit.drop M = (List.range (M + 1)).flatMap fun j ↦ slotEncode L (pick j) := by
            rw [List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp),
              List.nil_append]
          rw [h1]
        rw [hdrop, drop_take_flatMap_fixed _ (fun j _ ↦ length_slotEncode (hpick_len j)) hilt,
          slotDecode_slotEncode (hpick_len i)]
      rw [huXor, hyi]
      have hpeq : pick i = Classical.choose (mem_amAcceptCoins.mp (hu ⟨i, hilt⟩)) := by
        dsimp only [pick]; split_ifs; rfl
      rw [hpeq]; exact (Classical.choose_spec (mem_amAcceptCoins.mp (hu ⟨i, hilt⟩))).2
    rw [List.filter_eq_self.mpr hall, List.length_range]
  · intro hpi; by_contra hxA
    have hS_no : 2 * S.card ≤ 2 ^ M :=
      (Nat.mul_le_mul_right S.card (show 2 ≤ 2 ^ q.eval n by omega)).trans (hno0 hxA)
    obtain ⟨s, hs⟩ := lautemann_no hS_no
    let shifts : List Bool := (List.range (M + 1)).flatMap fun i ↦
      if hi : i < M + 1 then List.ofFn (s ⟨i, hi⟩) else []
    have hshifts_len : shifts.length ≤ q₁.eval n := by
      rw [hq1_eq, length_flatMap_fixed]; intro i hi; simp [hi]
    obtain ⟨wit, _, hW⟩ := hpi shifts hshifts_len
    dsimp only [W] at hW; rw [decide_eq_true_eq] at hW
    have hall : ∀ i ∈ List.range (M + 1),
        V₀ ((x, (List.range M).map fun k ↦ xor (wit.getD k false) (shifts.getD (i * M + k) false)),
          slotDecode L ((wit.drop (M + i * (2 * L))).take (2 * L))) = true := by
      have hlen_eq : ((List.range (M + 1)).filter fun i ↦
          V₀ ((x, (List.range M).map fun k ↦
              xor (wit.getD k false) (shifts.getD (i * M + k) false)),
            slotDecode L ((wit.drop (M + i * (2 * L))).take (2 * L)))).length =
          (List.range (M + 1)).length := by simpa [List.length_range] using hW
      exact List.filter_eq_self.mp (List.Sublist.eq_of_length List.filter_sublist hlen_eq)
    apply hs (fun k ↦ wit.getD k.val false)
    intro i
    have hiV := hall i.val (List.mem_range.mpr i.isLt)
    have hsh_get (k : Fin M) : shifts.getD (i.val * M + k.val) false = s i k := by
      have hblk := drop_take_flatMap_fixed (K := M + 1) (W := M)
        (fun j ↦ if hj : j < M + 1 then List.ofFn (s ⟨j, hj⟩) else [])
        (fun j hj ↦ by simp [hj]) i.isLt
      have h1 : ((shifts.drop (i.val * M)).take M).getD k.val false = s i k := by
        rw [hblk]; simp [i.isLt, List.getD_eq_getElem?_getD]
      have h2 : ((shifts.drop (i.val * M)).take M).getD k.val false =
          shifts.getD (i.val * M + k.val) false := by
        simp [List.getD_eq_getElem?_getD, k.isLt, List.getElem?_drop]
      rw [← h2, h1]
    have huXor : ((List.range M).map fun k ↦
        xor (wit.getD k false) (shifts.getD (i.val * M + k) false)) =
        List.ofFn (fun k : Fin M ↦ xor (wit.getD k.val false) (s i k)) := by
      apply List.ext_getElem
      · simp
      · intro k hk1 _; simp only [List.length_map, List.length_range] at hk1
        simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]; rw [hsh_get ⟨k, hk1⟩]
    rw [huXor] at hiV
    exact mem_amAcceptCoins.mpr ⟨slotDecode L ((wit.drop (M + i.val * (2 * L))).take (2 * L)),
      length_slotDecode_le _ _, hiV⟩

private lemma card_bool_lists_le (k : ℕ) :
    ∃ S : Finset (List Bool), (∀ u : List Bool, u.length ≤ k ↔ u ∈ S) ∧ S.card < 2 ^ (k + 1) := by
  let S : Finset (List Bool) :=
    (Finset.range (k + 1)).biUnion fun j ↦ (Finset.univ : Finset (Fin j → Bool)).image List.ofFn
  refine ⟨S, fun u ↦ ?_, ?_⟩
  · simp only [S, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun hu ↦ ⟨u.length, by omega, fun i ↦ u[i.val], List.ofFn_getElem⟩,
      fun ⟨j, hj, _, h⟩ ↦ by subst h; simp; omega⟩
  · calc S.card ≤ ∑ j ∈ Finset.range (k + 1),
            ((Finset.univ : Finset (Fin j → Bool)).image List.ofFn).card := Finset.card_biUnion_le
      _ ≤ ∑ j ∈ Finset.range (k + 1), 2 ^ j := Finset.sum_le_sum fun j _ ↦ by
          calc ((Finset.univ : Finset (Fin j → Bool)).image List.ofFn).card
              ≤ (Finset.univ : Finset (Fin j → Bool)).card := Finset.card_image_le
            _ = 2 ^ j := by
                rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
      _ < 2 ^ (k + 1) := by
          clear S; induction k with
          | zero => simp
          | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega

private theorem SigmaP_two_subset_AM_of_coNP_subset_AM
    (h : ∀ {γ : Type} (encC : γ ↪ List Bool), coNP encC ⊆ AM encC)
    {α : Type} (enc : α ↪ List Bool) :
    SigmaP 2 enc ⊆ AM enc := by
  intro A hA
  rcases hA with ⟨p, B, hBc, hAB⟩
  rw [SigmaP_one_eq_NP] at hBc
  rcases h (encPair enc encBits) (inCoNP_iff_compl_inNP.mpr hBc) with ⟨r, w, V, hVP, hVB⟩
  let qAmp : Polynomial ℕ := p + Polynomial.C 3
  let r₀ : Polynomial ℕ := (Polynomial.C 12 * qAmp + Polynomial.C 2) * r
  rcases amplify_exp_of_AM r w V hVP hVB qAmp with ⟨w₀, V₀, hV₀P, hV₀B⟩
  let s : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + Polynomial.C 1 + p
  let rMax : Polynomial ℕ := r₀.comp s
  let wMax : Polynomial ℕ := w₀.comp s
  let wTot : Polynomial ℕ := Polynomial.C 2 * p + Polynomial.C 2 * wMax
  have hb : HasCslibEncoding (encodeProdList enc (id : List Bool → List Bool))
      (encPair enc encBits) := inferInstance
  let V' : (α × List Bool) × List Bool → Bool := fun z ↦
    let n := (enc z.1.1).length
    let k := p.eval n
    let Lmax := wMax.eval n
    let u := slotDecode k (z.2.take (2 * k))
    let y := slotDecode Lmax ((z.2.drop (2 * k)).take (2 * Lmax))
    let plen := (encPair enc encBits (z.1.1, u)).length
    decide (y.length ≤ w₀.eval plen) && V₀ (((z.1.1, u), z.1.2.take (r₀.eval plen)), y)
  have hV'P : ComputableInPolyTime
      (encodeProdList (encodeProdList enc (id : List Bool → List Bool))
        (id : List Bool → List Bool)) encodeBool V' := by
    let e1 := encodeProdList enc (id : List Bool → List Bool)
    let e2 := encodeProdList e1 (id : List Bool → List Bool)
    have hz1 := computableInPolyTime_fst e1 (id : List Bool → List Bool)
    have hx := hz1.comp (computableInPolyTime_fst enc (id : List Bool → List Bool))
    have hc := hz1.comp (computableInPolyTime_snd enc (id : List Bool → List Bool))
    have hprf := computableInPolyTime_snd e1 (id : List Bool → List Bool)
    have hk := hx.comp (computableInPolyTime_evalPoly_unary enc p)
    have hLmax := hx.comp (computableInPolyTime_evalPoly_unary enc wMax)
    have h2k := polyTime_mul (computableInPolyTime_const e2 unaryUnit 2) hk
    have h2L := polyTime_mul (computableInPolyTime_const e2 unaryUnit 2) hLmax
    have hu := computableInPolyTime_slotDecode hk
      ((hprf.prodMk h2k).comp computableInPolyTime_list_take)
    have hy := computableInPolyTime_slotDecode hLmax
      (((polyTime_list_drop hprf h2k).prodMk h2L).comp computableInPolyTime_list_take)
    have hpair := (hx.prodMk hu).comp hb.to_cslib
    have hylen := polyTime_le (hy.comp (computableInPolyTime_length (id : List Bool → List Bool)))
      (hpair.comp (computableInPolyTime_evalPoly_unary (encPair enc encBits) w₀))
    have hctake := (hc.prodMk
      (hpair.comp (computableInPolyTime_evalPoly_unary (encPair enc encBits) r₀))).comp
        computableInPolyTime_list_take
    exact hylen.and (((hpair.prodMk hctake).prodMk hy).comp hV₀P)
  refine ⟨rMax, wTot, V', hV'P, fun x ↦ ?_⟩
  set n := (enc x).length; set k := p.eval n; set M := rMax.eval n; set Lmax := wMax.eval n
  have hpair_le {u : List Bool} (hu : u.length ≤ k) :
      (encPair enc encBits (x, u)).length ≤ s.eval n := by
    simp only [encPair_apply, List.length_append, frameBits_length, encBits,
      Function.Embedding.refl_apply, s, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, k] at hu ⊢; omega
  have hqAmp_ge (u : List Bool) : k + 3 ≤ qAmp.eval (encPair enc encBits (x, u)).length := by
    have hge : n ≤ (encPair enc encBits (x, u)).length := by
      simp only [encPair_apply, List.length_append, frameBits_length, n]; omega
    have h1 : p.eval n ≤ p.eval (encPair enc encBits (x, u)).length := polynomial_eval_mono p hge
    simp only [qAmp, Polynomial.eval_add, Polynomial.eval_C, k]; omega
  constructor
  · intro hxA
    obtain ⟨u, hu, huB⟩ := (hAB x).mp hxA
    set plen := (encPair enc encBits (x, u)).length
    set mu := r₀.eval plen; set Lu := w₀.eval plen
    have hmuM : mu ≤ M := by
      simpa only [M, rMax, Polynomial.eval_comp] using polynomial_eval_mono r₀ (hpair_le hu)
    have hLuL : Lu ≤ Lmax := by
      simpa only [Lmax, wMax, Polynomial.eval_comp] using polynomial_eval_mono w₀ (hpair_le hu)
    classical
    let Pu : List Bool → Prop := fun v ↦ ∃ y : List Bool, y.length ≤ Lu ∧ V₀ (((x, u), v), y) = true
    have hsub : (Finset.univ.filter fun c : Fin M → Bool ↦ Pu ((List.ofFn c).take mu)) ⊆
        amAcceptCoins V' x M (wTot.eval n) := by
      intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pu] at hc
      rcases hc with ⟨y, hy, hVy⟩
      let prf := slotEncode k u ++ slotEncode Lmax y
      refine mem_amAcceptCoins.mpr ⟨prf, ?_, ?_⟩
      · have hlen1 := length_slotEncode hu
        have hlen2 := length_slotEncode (hy.trans hLuL)
        have hwTot : wTot.eval n = 2 * k + 2 * Lmax := by simp [wTot, k, Lmax]
        rw [hwTot, List.length_append, hlen1, hlen2]
      · dsimp only [V']
        have hu_dec : slotDecode k (prf.take (2 * k)) = u := by
          rw [show prf.take (2 * k) = slotEncode k u by
            rw [List.take_append_of_le_length (le_of_eq (length_slotEncode hu).symm),
              List.take_of_length_le (le_of_eq (length_slotEncode hu))]]
          exact slotDecode_slotEncode hu
        have hy_dec : slotDecode Lmax ((prf.drop (2 * k)).take (2 * Lmax)) = y := by
          rw [show (prf.drop (2 * k)).take (2 * Lmax) = slotEncode Lmax y by
            rw [List.drop_append_of_le_length (le_of_eq (length_slotEncode hu).symm),
              List.drop_of_length_le (le_of_eq (length_slotEncode hu)), List.nil_append,
              List.take_of_length_le (le_of_eq (length_slotEncode (hy.trans hLuL)))]]
          exact slotDecode_slotEncode (hy.trans hLuL)
        rw [hu_dec, hy_dec, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hy, hVy⟩
    have hcard_ge := Finset.card_le_card hsub
    rw [card_filter_take_eq_mul hmuM Pu] at hcard_ge
    have hPu_eq : (Finset.univ.filter fun v : Fin mu → Bool ↦ Pu (List.ofFn v)) =
        amAcceptCoins V₀ (x, u) mu Lu := by ext v; simp [mem_amAcceptCoins, Pu]
    rw [hPu_eq] at hcard_ge
    have h8 : 8 ≤ 2 ^ qAmp.eval plen := by
      have hq3 : k + 3 ≤ qAmp.eval plen := hqAmp_ge u
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ qAmp.eval plen := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hgood_u : 2 * 2 ^ mu ≤ 3 * (amAcceptCoins V₀ (x, u) mu Lu).card := by
      have hyes_u : 2 ^ qAmp.eval plen * (2 ^ mu - (amAcceptCoins V₀ (x, u) mu Lu).card) ≤ 2 ^ mu :=
        (hV₀B (x, u)).1 huB
      have hbad : 8 * (2 ^ mu - (amAcceptCoins V₀ (x, u) mu Lu).card) ≤ 2 ^ mu :=
        (Nat.mul_le_mul_right _ h8).trans hyes_u
      have hle : (amAcceptCoins V₀ (x, u) mu Lu).card ≤ 2 ^ mu := by
        simpa [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using
          Finset.card_le_univ (amAcceptCoins V₀ (x, u) mu Lu)
      omega
    have h2M : 2 ^ M = 2 ^ (M - mu) * 2 ^ mu := by rw [← pow_add, Nat.sub_add_cancel hmuM]
    rw [h2M]
    calc 2 * (2 ^ (M - mu) * 2 ^ mu) = 2 ^ (M - mu) * (2 * 2 ^ mu) := by ring
      _ ≤ 2 ^ (M - mu) * (3 * (amAcceptCoins V₀ (x, u) mu Lu).card) := Nat.mul_le_mul_left _ hgood_u
      _ = 3 * (2 ^ (M - mu) * (amAcceptCoins V₀ (x, u) mu Lu).card) := by ring
      _ ≤ 3 * (amAcceptCoins V' x M (wTot.eval n)).card := Nat.mul_le_mul_left _ hcard_ge
  · intro hxA
    classical
    obtain ⟨Uset, hUmem, hUcard⟩ := card_bool_lists_le k
    let hitU (u : List Bool) : Finset (Fin M → Bool) :=
      Finset.univ.filter fun c : Fin M → Bool ↦
        ∃ y : List Bool, y.length ≤ w₀.eval (encPair enc encBits (x, u)).length ∧
          V₀ (((x, u), (List.ofFn c).take (r₀.eval (encPair enc encBits (x, u)).length)), y) = true
    have hsub : amAcceptCoins V' x M (wTot.eval n) ⊆ Uset.biUnion hitU := by
      intro c hc
      rw [mem_amAcceptCoins] at hc
      rcases hc with ⟨prf, _, hV'⟩
      dsimp only [V'] at hV'
      rw [Bool.and_eq_true, decide_eq_true_eq] at hV'
      refine Finset.mem_biUnion.mpr ⟨slotDecode k (prf.take (2 * k)),
        (hUmem _).mp (length_slotDecode_le _ _),
        Finset.mem_filter.mpr ⟨Finset.mem_univ c, ⟨_, hV'.1, hV'.2⟩⟩⟩
    have hterm (u : List Bool) (huU : u ∈ Uset) : 2 ^ (k + 3) * (hitU u).card ≤ 2 ^ M := by
      have hu : u.length ≤ k := (hUmem u).mpr huU
      set plen := (encPair enc encBits (x, u)).length
      set mu := r₀.eval plen; set Lu := w₀.eval plen
      have hmuM : mu ≤ M := by
        simpa only [M, rMax, Polynomial.eval_comp] using polynomial_eval_mono r₀ (hpair_le hu)
      let Pu : List Bool → Prop := fun v ↦
        ∃ y : List Bool, y.length ≤ Lu ∧ V₀ (((x, u), v), y) = true
      have hcard_u : (hitU u).card = 2 ^ (M - mu) * (amAcceptCoins V₀ (x, u) mu Lu).card := by
        have h1 : hitU u =
            Finset.univ.filter fun c : Fin M → Bool ↦ Pu ((List.ofFn c).take mu) := by
          ext c; simp [hitU, Pu, mu, Lu, plen]
        have h2 : amAcceptCoins V₀ (x, u) mu Lu =
            Finset.univ.filter fun v : Fin mu → Bool ↦ Pu (List.ofFn v) := by
          ext v; simp [mem_amAcceptCoins, Pu]
        rw [h1, h2, card_filter_take_eq_mul hmuM Pu]
      have h2M : 2 ^ M = 2 ^ (M - mu) * 2 ^ mu := by rw [← pow_add, Nat.sub_add_cancel hmuM]
      rw [hcard_u, h2M]
      calc 2 ^ (k + 3) * (2 ^ (M - mu) * (amAcceptCoins V₀ (x, u) mu Lu).card)
          = 2 ^ (M - mu) * (2 ^ (k + 3) * (amAcceptCoins V₀ (x, u) mu Lu).card) := by ring
        _ ≤ 2 ^ (M - mu) * (2 ^ qAmp.eval plen * (amAcceptCoins V₀ (x, u) mu Lu).card) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
              (Nat.pow_le_pow_right (by norm_num) (hqAmp_ge u)))
        _ ≤ 2 ^ (M - mu) * 2 ^ mu :=
            Nat.mul_le_mul_left _ ((hV₀B (x, u)).2 fun hB ↦ hxA ((hAB x).mpr ⟨u, hu, hB⟩))
    have hsum : 2 ^ (k + 3) * (amAcceptCoins V' x M (wTot.eval n)).card ≤ Uset.card * 2 ^ M := by
      calc 2 ^ (k + 3) * (amAcceptCoins V' x M (wTot.eval n)).card
          ≤ 2 ^ (k + 3) * (Uset.biUnion hitU).card :=
            Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
        _ ≤ 2 ^ (k + 3) * ∑ u ∈ Uset, (hitU u).card :=
            Nat.mul_le_mul_left _ Finset.card_biUnion_le
        _ = ∑ u ∈ Uset, 2 ^ (k + 3) * (hitU u).card := Finset.mul_sum _ _ _
        _ ≤ ∑ _u ∈ Uset, 2 ^ M := Finset.sum_le_sum hterm
        _ = Uset.card * 2 ^ M := by simp
    have hpow4 : 4 * 2 ^ (k + 1) = 2 ^ (k + 3) := by
      rw [show k + 3 = (k + 1) + 2 by omega, pow_add]; ring
    have hmul : 2 ^ (k + 1) * (3 * (amAcceptCoins V' x M (wTot.eval n)).card) ≤
        2 ^ (k + 1) * 2 ^ M := by
      calc 2 ^ (k + 1) * (3 * (amAcceptCoins V' x M (wTot.eval n)).card)
          ≤ 4 * 2 ^ (k + 1) * (amAcceptCoins V' x M (wTot.eval n)).card := by
            have : 0 ≤ 2 ^ (k + 1) * (amAcceptCoins V' x M (wTot.eval n)).card := Nat.zero_le _
            nlinarith
        _ = 2 ^ (k + 3) * (amAcceptCoins V' x M (wTot.eval n)).card := by rw [hpow4]
        _ ≤ Uset.card * 2 ^ M := hsum
        _ ≤ 2 ^ (k + 1) * 2 ^ M := Nat.mul_le_mul_right _ (Nat.le_of_lt hUcard)
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)

private theorem PiP_two_eq_SigmaP_two_of_coNP_subset_AM
    (h : ∀ {γ : Type} (encC : γ ↪ List Bool), coNP encC ⊆ AM encC)
    {α : Type} (enc : α ↪ List Bool) :
    PiP 2 enc = SigmaP 2 enc := by
  have hsub : ∀ {γ : Type} (encC : γ ↪ List Bool), SigmaP 2 encC ⊆ PiP 2 encC :=
    fun encC ↦ (SigmaP_two_subset_AM_of_coNP_subset_AM h encC).trans AM_subset_PiP_two
  refine Set.Subset.antisymm (fun A hA ↦ ?_) (hsub enc)
  have h1 : Aᶜ ∈ PiP 2 enc := hsub enc hA
  change Aᶜᶜ ∈ SigmaP 2 enc at h1
  simpa only [compl_compl] using h1

private theorem PH_eq_SigmaP_two_of_coNP_subset_AM
    (h : ∀ {γ : Type} (encC : γ ↪ List Bool), coNP encC ⊆ AM encC)
    {α : Type} (enc : α ↪ List Bool) :
    PH enc = SigmaP 2 enc :=
  PH_eq_SigmaP_two_of_SigmaP_two_eq_PiP_two
    (fun encC ↦ (PiP_two_eq_SigmaP_two_of_coNP_subset_AM h encC).symm) enc

/-! ### 5. `coAM`, `AMInterCoAM`, and Main Results -/

variable {α β : Type} {enc : α ↪ List Bool} {A : Set α}

/-- The complement Arthur–Merlin class `coAM`: a decision problem `A` lies in `coAM enc` if and
only if its complement `Aᶜ` lies in `AM enc`. -/
@[expose] def coAM (enc : α ↪ List Bool) : Set (Set α) := {A | Aᶜ ∈ AM enc}
/-- Membership in `coAM` is membership of the complement in `AM`. -/
theorem mem_coAM_iff : A ∈ coAM enc ↔ Aᶜ ∈ AM enc := Iff.rfl
/-- `coAM` is the preimage of `AM` under set complementation. -/
theorem coAM_eq_preimage_compl_AM (enc : α ↪ List Bool) : coAM enc = compl ⁻¹' AM enc := rfl
/-- Complement duality: `Aᶜ ∈ coAM enc ↔ A ∈ AM enc`. -/
theorem compl_mem_coAM_iff : Aᶜ ∈ coAM enc ↔ A ∈ AM enc := by rw [mem_coAM_iff, compl_compl]
/-- Complement duality: `Aᶜ ∈ AM enc ↔ A ∈ coAM enc`. -/
theorem compl_mem_AM_iff : Aᶜ ∈ AM enc ↔ A ∈ coAM enc := Iff.rfl
/-- The intersection class `AM ∩ coAM` with respect to an encoding `enc`. -/
@[expose] def AMInterCoAM (enc : α ↪ List Bool) : Set (Set α) := AM enc ∩ coAM enc
/-- Membership in `AMInterCoAM` unfolds to simultaneous membership in `AM` and `coAM`. -/
theorem mem_AMInterCoAM_iff : A ∈ AMInterCoAM enc ↔ A ∈ AM enc ∧ A ∈ coAM enc := Iff.rfl
/-- `AM ∩ coAM` is closed under set complementation. -/
theorem compl_mem_AMInterCoAM_iff : Aᶜ ∈ AMInterCoAM enc ↔ A ∈ AMInterCoAM enc := by
  rw [mem_AMInterCoAM_iff, mem_AMInterCoAM_iff, compl_mem_AM_iff, compl_mem_coAM_iff, and_comm]
/-- **`coNP ⊆ coAM`**: complements of `NP` problems lie in `coAM`. -/
theorem coNP_subset_coAM : coNP enc ⊆ coAM enc := fun _ hA ↦
  NP_subset_AM (inCoNP_iff_compl_inNP.mp hA)
/-- **`P ⊆ AM`**: every polynomial-time decidable problem lies in `AM`. -/
theorem P_subset_AM : P enc ⊆ AM enc := P_subset_NP.trans NP_subset_AM
/-- **`P ⊆ coAM`**: every polynomial-time decidable problem lies in `coAM`. -/
theorem P_subset_coAM : P enc ⊆ coAM enc := P_subset_coNP.trans coNP_subset_coAM
/-- **`BPP ⊆ coAM`**: since `BPP` is closed under complements and `BPP ⊆ AM`, `BPP ⊆ coAM`. -/
theorem BPP_subset_coAM : BPP enc ⊆ coAM enc := fun _ hA ↦ BPP_subset_AM hA.compl
/-- **`P ⊆ AM ∩ coAM`**. -/
theorem P_subset_AMInterCoAM : P enc ⊆ AMInterCoAM enc := fun _ hA ↦
  ⟨P_subset_AM hA, P_subset_coAM hA⟩
/-- **`BPP ⊆ AM ∩ coAM`**. -/
theorem BPP_subset_AMInterCoAM : BPP enc ⊆ AMInterCoAM enc := fun _ hA ↦
  ⟨BPP_subset_AM hA, BPP_subset_coAM hA⟩
/-- The empty language belongs to `AM ∩ coAM`. -/
theorem empty_mem_AMInterCoAM : (∅ : Set α) ∈ AMInterCoAM enc :=
  P_subset_AMInterCoAM (InP.empty enc)
/-- The universal language belongs to `AM ∩ coAM`. -/
theorem univ_mem_AMInterCoAM : (Set.univ : Set α) ∈ AMInterCoAM enc :=
  P_subset_AMInterCoAM (InP.univ enc)
/-- **`coAM` is closed under polynomial-time many-one reductions**. -/
theorem PolyTimeReducible.mem_coAM {encB : β ↪ List Bool} {B : Set β}
    (h : PolyTimeReducible enc encB A B) (hB : B ∈ coAM encB) : A ∈ coAM enc :=
  h.compl.mem_AM hB
/-- **`AM ∩ coAM` is closed under polynomial-time many-one reductions**. -/
theorem PolyTimeReducible.mem_AMInterCoAM {encB : β ↪ List Bool} {B : Set β}
    (h : PolyTimeReducible enc encB A B) (hB : B ∈ AMInterCoAM encB) :
    A ∈ AMInterCoAM enc :=
  ⟨h.mem_AM hB.1, PolyTimeReducible.mem_coAM h hB.2⟩
/-- **`coAM ⊆ Σ₂`**: complements of `AM ⊆ Π₂` problems lie in `Σ₂`. -/
theorem coAM_subset_SigmaP_two : coAM enc ⊆ SigmaP 2 enc := fun A hA ↦ by
  have h1 : Aᶜ ∈ PiP 2 enc := AM_subset_PiP_two hA
  change Aᶜᶜ ∈ SigmaP 2 enc at h1
  simpa only [compl_compl] using h1
/-- **`AM ∩ coAM ⊆ Σ₂ ∩ Π₂`**. -/
theorem AMInterCoAM_subset_SigmaP_two_inter_PiP_two :
    AMInterCoAM enc ⊆ SigmaP 2 enc ∩ PiP 2 enc := fun _ hA ↦
  ⟨coAM_subset_SigmaP_two hA.2, AM_subset_PiP_two hA.1⟩
/-- **`coAM ⊆ PH`**. -/
theorem coAM_subset_PH : coAM enc ⊆ PH enc := fun _ hA ↦
  Set.mem_iUnion.mpr ⟨2, coAM_subset_SigmaP_two hA⟩
/-- Global equivalence between `coNP ⊆ AM` and `NP ⊆ coAM` across all encodings. -/
theorem coNP_subset_AM_iff_NP_subset_coAM :
    (∀ {γ : Type} (encC : γ ↪ List Bool), coNP encC ⊆ AM encC) ↔
      (∀ {γ : Type} (encC : γ ↪ List Bool), NP encC ⊆ coAM encC) := by
  constructor
  · intro h γ encC A hA
    rw [mem_coAM_iff]
    exact h encC (inCoNP_iff_compl_inNP.mpr (by rwa [compl_compl]))
  · intro h γ encC A hA
    have h' : Aᶜ ∈ coAM encC := h encC (inCoNP_iff_compl_inNP.mp hA)
    rwa [compl_mem_coAM_iff] at h'
/-- **Boppana–Håstad–Zachos collapse (`NP ⊆ coAM` form)**: if `NP ⊆ coAM` for all encodings,
then `PH = Σ₂`. -/
theorem PH_eq_SigmaP_two_of_NP_subset_coAM
    (h : ∀ {γ : Type} (encC : γ ↪ List Bool), NP encC ⊆ coAM encC) :
    PH enc = SigmaP 2 enc :=
  PH_eq_SigmaP_two_of_coNP_subset_AM (coNP_subset_AM_iff_NP_subset_coAM.mpr h) enc
/-- If `NP ⊆ coAM` for all encodings, then `Σ₂ = Π₂`. -/
theorem SigmaP_two_eq_PiP_two_of_NP_subset_coAM
    (h : ∀ {γ : Type} (encC : γ ↪ List Bool), NP encC ⊆ coAM encC) :
    SigmaP 2 enc = PiP 2 enc :=
  (PiP_two_eq_SigmaP_two_of_coNP_subset_AM (coNP_subset_AM_iff_NP_subset_coAM.mpr h) enc).symm
/-- If an `NP`-hard problem `B` belongs to `coAM`, then `NP ⊆ coAM` for every encoding. -/
theorem NP_subset_coAM_of_NPHard_mem_coAM {encB : β ↪ List Bool} {B : Set β}
    (hHard : NPHard encB B) (hB : B ∈ coAM encB) {γ : Type} (encC : γ ↪ List Bool) :
    NP encC ⊆ coAM encC := fun A hA ↦
  PolyTimeReducible.mem_coAM (hHard encC A hA) hB
/-- **Collapse from an `NP`-complete problem in `coAM` (or `AM ∩ coAM`)**: if an `NP`-complete
problem lies in `coAM`, then `PH = Σ₂`. -/
theorem PH_eq_SigmaP_two_of_NPComplete_mem_coAM {encB : β ↪ List Bool} {B : Set β}
    (hB : NPComplete encB B) (hCoAM : B ∈ coAM encB) :
    PH enc = SigmaP 2 enc :=
  PH_eq_SigmaP_two_of_NP_subset_coAM (NP_subset_coAM_of_NPHard_mem_coAM hB.2 hCoAM)

end PaperLib.Computability.Complexity
