module

public import PaperLib.Combinatorics.Ramsey.FiniteSums
public import PaperLib.Computability.TuringDegree.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.NumberTheory.Padics.PadicVal.Defs

import PaperLib.Computability.TuringDegree.EffectiveHindmanUpperBound
import PaperLib.Computability.TuringDegree.SingleOracle.Substitution
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import TauCeti.Computability.Approximation.Jump
import TauCeti.Computability.Primrec.Bitwise
import TauCeti.Computability.Primrec.List
import TauCeti.Computability.SingleOracle.Recursion

/-!
# Effective Ramsey Theory of Hindman's Finite Sums Theorem

This module develops the effective Turing-degree analysis of Hindman's Finite Sums Theorem
following Andreas R. Blass, Jeffry L. Hirst, and Stephen G. Simpson, *Logical analysis of some
theorems of combinatorics and topological dynamics*, Contemporary Mathematics **65** (1987),
125–156, together with the effective apartness thinning construction after Neil Hindman, *Finite
sums from sequences within cells of a partition of N*, Journal of Combinatorial Theory, Series A
**17** (1974), 1–11.

## Main declarations

All declarations live in `namespace PaperLib.Computability`:

- `turingReducible_omegaJump`, `turingEquivalent_omegaJump`, `turingReducible_omegaJump_jump`,
  `turingEquivalent_omegaJump_jump`: monotonicity and Turing-equivalence invariance of the
  $\omega$-jump and $(\omega + 1)$-jump operators under Turing reducibility, proved under standard
  Lean axioms via syntactic oracle substitution.
- `exists_isHindmanSolution_computablePred_of_le_one`,
  `exists_isHindmanSolution_omegaJump_of_le_one`: unconditional base-case existence of computable
  positive Hindman solutions for colorings into palettes of size $r \le 1$, proved under standard
  Lean axioms.
- `exists_strictMono_computableIn_apartness_finiteSums_subset`,
  `exists_isHindmanSolution_apartness_turingReducible`: effective Hindman apartness thinning
  producing, relative to the oracle of any infinite set $A \subseteq \mathbb{N}$, a strictly
  increasing sequence $(b_k)_{k \in \mathbb{N}}$ of positive integers computable in $A$ such that
  $\lfloor \log_2 b_k \rfloor < \nu_2(b_{k+1})$, $\mathrm{FS}(\{b_k\}) \subseteq \mathrm{FS}(A)$,
  and $\{b_k\}_{k \in \mathbb{N}} \le_T A$, proved under standard Lean axioms.
- `exists_computableIn_isHindmanSolution_jump_le`, `exists_computable_isHindmanSolution_jump_le`,
  `exists_computable_no_low_isHindmanSolution`,
  `exists_computable_no_computablePred_isHindmanSolution`: relativized Blass–Hirst–Simpson jump
  lower bound constructing a $Z$-computable $2$-coloring of $\mathbb{N}$ whose every Hindman
  solution $H$ satisfies $Z' \le_T Z \oplus H$ (and hence $\emptyset' \le_T H$, refuting low and
  computable Hindman solutions), proved under standard Lean axioms.
- `blassHirstSimpson_omegaPlusOne_upperBound`: Blass–Hirst–Simpson $(\omega + 1)$-jump upper
  bound (Blass, Hirst, and Simpson 1987, Theorem 1.1; proved under standard Lean axioms via Henry
  Towsner, *A Simple Proof and Some Difficult Examples for Hindman's Theorem*, Notre Dame Journal
  of Formal Logic **53** (2012), no. 1, 53–65, Section 2) asserting that every $r$-coloring $c$ of
  $\mathbb{N}$ admits an infinite positive Hindman solution Turing reducible to $c^{(\omega + 1)}$,
  together with the corollaries
  `exists_isHindmanSolution_turingReducible_omegaJump_jump_computable`,
  `exists_isRestrictedHindmanSolution_turingReducible_omegaJump_jump`, and
  `exists_isRestrictedHindmanSolution_turingReducible_omegaJump_jump_computable`.
-/

public section

open scoped Computability

namespace PaperLib.Computability

open Encodable Denumerable TauCeti.Oracle.Single PaperLib.Oracle.Single

/-! ### 1. Monotonicity of the $\omega$-jump under Turing reducibility -/

private lemma pfun_bind_some {α β : Type} (a : α) (f : α →. β) :
    (Part.some a >>= f) = f a :=
  Part.bind_some a (fun x ↦ f x)

/-- Primitive recursive index map translating diagonal halting queries relative to a substituted
program `ofNat Code p.unpair.1` into diagonal halting queries in the base oracle. -/
private def jumpIndexMap (p : ℕ) : ℕ :=
  encode (Code.comp (Code.substOracle (ofNat Code p.unpair.2) (ofNat Code p.unpair.1))
    (Nat.Partrec.Code.const p.unpair.2).toSingleOracleCode)

private lemma primrec_jumpIndexMap : Primrec jumpIndexMap := by
  have hd : Primrec fun p : ℕ ↦ ofNat Code p.unpair.1 :=
    (Primrec.ofNat Code).comp (Primrec.fst.comp Primrec.unpair)
  have he : Primrec fun p : ℕ ↦ p.unpair.2 := Primrec.snd.comp Primrec.unpair
  have hc : Primrec fun p : ℕ ↦ ofNat Code p.unpair.2 := (Primrec.ofNat Code).comp he
  have hsub : Primrec fun p : ℕ ↦
      Code.substOracle (ofNat Code p.unpair.2) (ofNat Code p.unpair.1) :=
    Code.primrec₂_substOracle.comp hc hd
  have hconst : Primrec fun p : ℕ ↦ (Nat.Partrec.Code.const p.unpair.2).toSingleOracleCode :=
    Nat.Partrec.Code.primrec_toSingleOracleCode.comp (Nat.Partrec.Code.primrec_const.comp he)
  exact Primrec.encode.comp (Code.primrec₂_comp.comp hsub hconst)

private lemma jumpIndexMap_pair_mem_jump_iff {X Y : Set ℕ} {d : Code}
    (hd : Code.eval Y.oracle d = X.oracle) (e : ℕ) :
    jumpIndexMap (Nat.pair (encode d) e) ∈ Y.jump ↔ e ∈ X.jump := by
  dsimp only [jumpIndexMap]
  rw [Nat.unpair_pair, ofNat_encode, Set.mem_jump, ofNat_encode, Code.eval_comp,
    Code.eval_toSingleOracleCode, Nat.Partrec.Code.eval_const, pfun_bind_some,
    Code.eval_substOracle, hd, Set.mem_jump]

/-- The $\omega$-jump operator `Set.omegaJump` is monotone with respect to Turing reducibility. -/
theorem turingReducible_omegaJump {A B : Set ℕ} (h : A.oracle ≤ᵀ B.oracle) :
    A.omegaJump.oracle ≤ᵀ B.omegaJump.oracle := by
  obtain ⟨d₀, hd₀⟩ := Code.turingReducible_iff_exists_code.mp h
  obtain ⟨cm, hcm⟩ :=
    Code.exists_forall_eval_eq_of_partrec (Partrec.nat_iff.mp primrec_jumpIndexMap.to_comp)
  let step : Code → Code := fun d ↦ Code.comp Code.oracle (Code.curry cm (encode d))
  have hstep_prim : Primrec step :=
    Code.primrec₂_comp.comp (Primrec.const Code.oracle)
      (Code.primrec₂_curry.comp (Primrec.const cm) Primrec.encode)
  have hstep_eval : ∀ {X Y : Set ℕ} {d : Code},
      Code.eval Y.oracle d = X.oracle → Code.eval Y.jump.oracle (step d) = X.jump.oracle := by
    intro X Y d hd
    ext e y
    dsimp only [step]
    rw [Code.eval_comp, Code.eval_curry, hcm Y.jump.oracle]
    change y ∈ (Part.some (jumpIndexMap (Nat.pair (encode d) e)) >>=
      Code.eval Y.jump.oracle Code.oracle) ↔ _
    rw [pfun_bind_some, Code.eval_oracle, Set.oracle_apply, Set.oracle_apply]
    by_cases he : e ∈ X.jump
    · have hyj : jumpIndexMap (Nat.pair (encode d) e) ∈ Y.jump :=
        (jumpIndexMap_pair_mem_jump_iff hd e).mpr he
      simp [he, hyj]
    · have hyj : jumpIndexMap (Nat.pair (encode d) e) ∉ Y.jump :=
        mt (jumpIndexMap_pair_mem_jump_iff hd e).mp he
      simp [he, hyj]
  let dSeq : ℕ → Code := fun n ↦ Nat.rec d₀ (fun _ prev ↦ step prev) n
  have hdSeq_comp : Computable dSeq :=
    Computable.nat_rec Computable.id (Computable.const d₀)
      (hstep_prim.to_comp.comp (Computable.snd.comp Computable.snd)).to₂
  have hdSeq_eval : ∀ n, Code.eval (Set.jump^[n] B).oracle (dSeq n) = (Set.jump^[n] A).oracle := by
    intro n
    induction n with
    | zero => exact hd₀
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hstep_eval ih
  let sliceCode : ℕ → Code := fun n ↦
    Code.comp Code.oracle (Code.curry (Code.pair Code.left Code.right) n)
  have hslice_prim : Primrec sliceCode :=
    Code.primrec₂_comp.comp (Primrec.const Code.oracle)
      (Code.primrec₂_curry.comp (Primrec.const (Code.pair Code.left Code.right)) Primrec.id)
  have hslice_eval : ∀ n, Code.eval B.omegaJump.oracle (sliceCode n) =
      (Set.jump^[n] B).oracle := by
    intro n
    ext x y
    dsimp only [sliceCode]
    rw [Code.eval_comp, Code.eval_curry, Code.eval_pair, Code.eval_left, Code.eval_right,
      Code.eval_oracle]
    simp only [Seq.seq, Part.map_eq_map, Part.map_some, Part.bind_some]
    rw [pfun_bind_some, Nat.unpair_pair, Set.oracle_apply, Set.oracle_apply]
    by_cases hx : x ∈ Set.jump^[n] B
    · have hmem : Nat.pair n x ∈ B.omegaJump := (B.pair_mem_omegaJump n x).mpr hx
      simp [hx, hmem]
    · have hmem : Nat.pair n x ∉ B.omegaJump := mt (B.pair_mem_omegaJump n x).mp hx
      simp [hx, hmem]
  let c : ℕ → Code := fun n ↦ Code.substOracle (dSeq n) (sliceCode n)
  have hc_comp : Computable c :=
    Code.primrec₂_substOracle.to_comp.comp hdSeq_comp hslice_prim.to_comp
  rw [Set.omegaJump_def]
  refine Set.uniformJoin_turingReducible_of_uniform hc_comp.computableIn fun n ↦ ?_
  rw [Code.eval_substOracle, hslice_eval n, hdSeq_eval n]

/-- Turing-equivalent sets have Turing-equivalent $\omega$-jumps. -/
theorem turingEquivalent_omegaJump {A B : Set ℕ} (h : A.oracle ≡ᵀ B.oracle) :
    A.omegaJump.oracle ≡ᵀ B.omegaJump.oracle :=
  ⟨turingReducible_omegaJump h.1, turingReducible_omegaJump h.2⟩

/-- The $(\omega + 1)$-jump `Z ↦ Z.omegaJump.jump` is monotone under Turing reducibility. -/
theorem turingReducible_omegaJump_jump {A B : Set ℕ} (h : A.oracle ≤ᵀ B.oracle) :
    A.omegaJump.jump.oracle ≤ᵀ B.omegaJump.jump.oracle :=
  Set.turingReducible_jump_jump (turingReducible_omegaJump h)

/-- Turing-equivalent sets have Turing-equivalent $(\omega + 1)$-jumps. -/
theorem turingEquivalent_omegaJump_jump {A B : Set ℕ} (h : A.oracle ≡ᵀ B.oracle) :
    A.omegaJump.jump.oracle ≡ᵀ B.omegaJump.jump.oracle :=
  Set.turingEquivalent_jump_jump (turingEquivalent_omegaJump h)

/-! ### 2. Base case (`r ≤ 1`) under standard Lean axioms -/

/-- For palette sizes `r ≤ 1`, every coloring `c : ℕ → Fin r` admits a computable infinite Hindman
solution consisting of strictly positive integers. -/
theorem exists_isHindmanSolution_computablePred_of_le_one {r : ℕ} (hr : r ≤ 1)
    (c : ℕ → Fin r) :
    ∃ H : Set ℕ, (∀ x ∈ H, 0 < x) ∧ Combinatorics.IsHindmanSolution c H ∧
      ComputablePred (· ∈ H) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl
  · exact (c 0).elim0
  · let H : Set ℕ := {x : ℕ | 0 < x}
    have hHc : Hᶜ = {0} := by
      ext x
      simp [H, Nat.pos_iff_ne_zero]
    have hinf : H.Infinite :=
      Set.infinite_of_forall_exists_gt fun n ↦ ⟨n + 1, Nat.succ_pos n, Nat.lt_succ_self n⟩
    have hcomp : ComputablePred (· ∈ H) :=
      Set.computablePred_of_cofinite (hHc ▸ Set.finite_singleton 0)
    refine ⟨H, fun _ hx ↦ hx,
      Combinatorics.isHindmanSolution_iff.mpr ⟨hinf, ⟨0, Nat.zero_lt_one⟩, fun x _ ↦ ?_⟩, hcomp⟩
    exact Fin.ext (Nat.lt_one_iff.mp (c x).isLt)

/-- Unconditional `r ≤ 1` base case of the $(\omega + 1)$-jump upper bound for Hindman's theorem:
every coloring `c : ℕ → Fin r` with `r ≤ 1` admits an infinite positive Hindman solution Turing
reducible to `(Set.funGraph fun n ↦ (c n).1).omegaJump.jump`. -/
theorem exists_isHindmanSolution_omegaJump_of_le_one {r : ℕ} (hr : r ≤ 1) (c : ℕ → Fin r) :
    ∃ H : Set ℕ, (∀ x ∈ H, 0 < x) ∧ Combinatorics.IsHindmanSolution c H ∧
      H.oracle ≤ᵀ (Set.funGraph fun n ↦ (c n).val).omegaJump.jump.oracle := by
  obtain ⟨H, hpos, hsol, hcomp⟩ := exists_isHindmanSolution_computablePred_of_le_one hr c
  refine ⟨H, hpos, hsol, ?_⟩
  exact ((Set.turingReducible_empty_iff H).mpr hcomp).trans (Set.empty_turingReducible _)

/-! ### 3. Binary bit-index and oracle-computability helpers -/

private lemma primrec_cond_nat (t f : ℕ) : Primrec (fun b : Bool ↦ cond b t f) :=
  Primrec.cond Primrec.id (Primrec.const t) (Primrec.const f)

private lemma primrec_list_sum : Primrec (List.sum : List ℕ → ℕ) := by
  have hf : Primrec (fun l : List ℕ ↦ l.foldr (· + ·) 0) :=
    Primrec.list_foldr Primrec.id (Primrec.const 0)
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  refine hf.of_eq fun l ↦ ?_
  induction l with
  | nil => rfl
  | cons a rest ih => simp [ih]

private lemma primrec_list_any_id : Primrec (fun bs : List Bool ↦ bs.any id) := by
  have hp : PrimrecPred (fun bs : List Bool ↦ ∃ b ∈ bs, b = true) :=
    PrimrecPred.exists_mem_list (PrimrecRel.comp Primrec.eq Primrec.id (Primrec.const true))
  refine (PrimrecPred.decide hp).of_eq fun bs ↦ ?_
  apply Bool.eq_iff_iff.2
  simp

private lemma computableIn_mono_oracle {α σ : Type*} [Primcodable α] [Primcodable σ]
    {f g : ℕ →. ℕ} {h : α → σ} (hfg : f ≤ᵀ g) (hh : ComputableIn {f} h) :
    ComputableIn {g} h :=
  hh.subst fun _ hk ↦ Set.mem_singleton_iff.mp hk ▸ hfg

private lemma computableIn_find_nat {O : Set (ℕ →. ℕ)} {P : ℕ → ℕ → Bool}
    (hP : ComputableIn₂ O P) (hex : ∀ a : ℕ, ∃ n : ℕ, P a n = true) :
    ComputableIn O
      (fun a : ℕ ↦ @Nat.find (fun n ↦ P a n = true) (fun _ ↦ inferInstance) (hex a)) := by
  let g : ℕ → ℕ := fun q ↦ cond (P q.unpair.1 q.unpair.2) 0 1
  have hg_comp : ComputableIn O g :=
    (primrec_cond_nat 0 1).computableIn.comp (hP.comp Primrec.unpair.computableIn)
  have hg_rec : Nat.RecursiveIn O (fun q ↦ Part.some (g q)) := RecursiveIn.iff_nat.mp hg_comp
  have hrf : Nat.RecursiveIn O
      (fun a ↦ Nat.rfind fun n ↦ (fun m ↦ m = 0) <$> Part.some (g (Nat.pair a n))) :=
    hg_rec.rfind
  refine RecursiveIn.iff_nat.mpr (hrf.of_eq_tot fun a ↦ ?_)
  let k : ℕ := @Nat.find (fun n ↦ P a n = true) (fun _ ↦ inferInstance) (hex a)
  let fpred : ℕ →. Bool := fun n ↦ (fun m ↦ decide (m = 0)) <$> Part.some (g (Nat.pair a n))
  change k ∈ Nat.rfind fpred
  rw [Nat.mem_rfind]
  refine ⟨?_, fun {m} hm ↦ ?_⟩
  · have hk : P a k = true := @Nat.find_spec (fun n ↦ P a n = true) _ (hex a)
    simp [fpred, g, hk]
  · have hm' : P a m = false :=
      Bool.eq_false_iff.mpr (@Nat.find_min (fun n ↦ P a n = true) _ (hex a) m hm)
    simp [fpred, g, hm']

private lemma computableIn_list_map {α β γ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable γ] {O : Set (ℕ →. ℕ)} {L : α → List β} {F : α → β → γ} (d : β)
    (hL : ComputableIn O L) (hF : ComputableIn₂ O F) :
    ComputableIn O (fun a : α ↦ (L a).map (F a)) := by
  have hget : ComputableIn₂ O (fun (a : α) (i : ℕ) ↦ F a ((L a)[i]?.getD d)) := by
    have hopt : ComputableIn O (fun p : α × ℕ ↦ (L p.1)[p.2]?) :=
      Primrec.list_getElem?.computableIn.comp ((hL.comp ComputableIn.fst).pair ComputableIn.snd)
    have hval : ComputableIn O (fun p : α × ℕ ↦ ((L p.1)[p.2]?).getD d) :=
      Primrec.option_getD.computableIn.comp (hopt.pair (ComputableIn.const d))
    exact hF.comp (ComputableIn.fst.pair hval)
  have hrng : ComputableIn O (fun a : α ↦
      (List.range (L a).length).map fun i ↦ F a ((L a)[i]?.getD d)) :=
    (ComputableIn₂.list_range_map hget).comp
      (ComputableIn.id.pair (Primrec.list_length.computableIn.comp hL))
  refine hrng.of_eq fun a ↦ congr_arg Part.some ?_
  apply List.ext_getElem
  · simp
  · intro i hi₁ _
    simp only [List.length_map, List.length_range] at hi₁
    simp [List.getElem?_eq_getElem hi₁]

private lemma two_pow_dvd_iff_le_padicValNat {k x : ℕ} (hx : x ≠ 0) :
    2 ^ k ∣ x ↔ k ≤ padicValNat 2 x := by
  rw [Nat.padicValNat_def]
  exact Nat.pow_dvd_iff_le_multiplicity (by decide) hx

private lemma bitIndices_ne_nil_of_pos {x : ℕ} (hx : 0 < x) : x.bitIndices ≠ [] := by
  intro hnil
  have hsum := Nat.sum_map_two_pow_bitIndices x
  rw [hnil, List.map_nil, List.sum_nil] at hsum
  omega

private lemma bitIndices_pos_cons {x : ℕ} (hx : 0 < x) :
    ∃ rest : List ℕ, x.bitIndices = padicValNat 2 x :: rest ∧
      ∀ a ∈ x.bitIndices, padicValNat 2 x ≤ a := by
  let v : ℕ := padicValNat 2 x
  obtain ⟨q, hxq⟩ : 2 ^ v ∣ x := (two_pow_dvd_iff_le_padicValNat hx.ne').mpr le_rfl
  have hq_not_dvd : ¬ 2 ∣ q := by
    rintro ⟨m, rfl⟩
    have hdvd : 2 ^ (v + 1) ∣ x := ⟨m, by rw [hxq, pow_succ, mul_assoc]⟩
    have hle : v + 1 ≤ v := (two_pow_dvd_iff_le_padicValNat hx.ne').mp hdvd
    omega
  have hq_odd : q = 2 * (q / 2) + 1 := by
    have hmod := Nat.div_add_mod q 2
    have hrem : q % 2 = 1 := by omega
    omega
  have hbits : x.bitIndices = v :: (((q / 2).bitIndices.map (· + 1)).map (· + v)) := by
    rw [hxq, Nat.bitIndices_two_pow_mul]
    nth_rw 1 [hq_odd]
    rw [Nat.bitIndices_two_mul_add_one, List.map_cons, zero_add]
  refine ⟨((q / 2).bitIndices.map (· + 1)).map (· + v), hbits, ?_⟩
  intro a ha
  rw [hbits, List.mem_cons] at ha
  rcases ha with rfl | ha
  · exact le_rfl
  · obtain ⟨u, -, rfl⟩ := List.mem_map.mp ha
    exact Nat.le_add_left v u

private lemma le_getLast_of_pairwise_lt {l : List ℕ} (hne : l ≠ []) (hp : l.Pairwise (· < ·)) :
    ∀ a ∈ l, a ≤ l.getLast hne := by
  induction l with
  | nil => exact absurd rfl hne
  | cons b tail ih =>
    rcases tail with _ | ⟨c, rest⟩
    · intro a ha
      simp [List.mem_singleton.mp ha]
    · rw [List.pairwise_cons] at hp
      intro a ha
      have hne' : c :: rest ≠ [] := List.cons_ne_nil c rest
      rw [List.getLast_cons hne']
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact (hp.1 c List.mem_cons_self).le.trans (ih hne' hp.2 c List.mem_cons_self)
      · exact ih hne' hp.2 a ha'

private lemma mem_bitIndices_log_two {x : ℕ} (hx : 0 < x) : Nat.log 2 x ∈ x.bitIndices := by
  have hle : 2 ^ Nat.log 2 x ≤ x := Nat.pow_log_le_self 2 hx.ne'
  have hlt : x < 2 ^ (Nat.log 2 x + 1) := Nat.lt_pow_succ_log_self (by decide) x
  have hdiv : x / 2 ^ Nat.log 2 x = 1 := by
    have hpow_pos : 0 < 2 ^ Nat.log 2 x := Nat.pos_of_ne_zero (by positivity)
    have hge1 : 1 ≤ x / 2 ^ Nat.log 2 x := (Nat.le_div_iff_mul_le hpow_pos).mpr (by simpa using hle)
    have hlt2 : x / 2 ^ Nat.log 2 x < 2 := by
      rw [Nat.div_lt_iff_lt_mul hpow_pos]
      rw [pow_succ, mul_comm] at hlt
      exact hlt
    omega
  rw [Nat.mem_bitIndices, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
  rfl

private lemma getLast_bitIndices {x : ℕ} (hx : 0 < x) :
    x.bitIndices.getLast (bitIndices_ne_nil_of_pos hx) = Nat.log 2 x := by
  let hne := bitIndices_ne_nil_of_pos hx
  have hm_mem : x.bitIndices.getLast hne ∈ x.bitIndices := List.getLast_mem hne
  have hm_le : x.bitIndices.getLast hne ≤ Nat.log 2 x :=
    Nat.le_log_of_pow_le (by decide) (Nat.two_pow_le_of_mem_bitIndices hm_mem)
  have hlog_le : Nat.log 2 x ≤ x.bitIndices.getLast hne :=
    le_getLast_of_pairwise_lt hne (List.sortedLT_iff_pairwise.mp Nat.bitIndices_sorted)
      (Nat.log 2 x) (mem_bitIndices_log_two hx)
  exact le_antisymm hm_le hlog_le

private lemma le_log_two_of_mem_bitIndices {x a : ℕ} (ha : a ∈ x.bitIndices) :
    a ≤ Nat.log 2 x :=
  Nat.le_log_of_pow_le (by decide) (Nat.two_pow_le_of_mem_bitIndices ha)

private lemma padicValNat_two_le_log_two {x : ℕ} (hx : 0 < x) :
    padicValNat 2 x ≤ Nat.log 2 x := by
  obtain ⟨rest, hbits, -⟩ := bitIndices_pos_cons hx
  have hmem : padicValNat 2 x ∈ x.bitIndices := by simp [hbits]
  exact le_log_two_of_mem_bitIndices hmem

private lemma bitIndices_add_of_log_lt_padicValNat {x y : ℕ} (hy : 0 < y)
    (hlt : Nat.log 2 x < padicValNat 2 y) :
    (x + y).bitIndices = x.bitIndices ++ y.bitIndices := by
  obtain ⟨_, -, hy_lb⟩ := bitIndices_pos_cons hy
  have hp : (x.bitIndices ++ y.bitIndices).SortedLT := by
    rw [List.sortedLT_iff_pairwise, List.pairwise_append]
    refine ⟨List.sortedLT_iff_pairwise.mp Nat.bitIndices_sorted,
      List.sortedLT_iff_pairwise.mp Nat.bitIndices_sorted, fun a ha b hb ↦ ?_⟩
    exact lt_of_le_of_lt (le_log_two_of_mem_bitIndices ha) (lt_of_lt_of_le hlt (hy_lb b hb))
  have hsum : ((x.bitIndices ++ y.bitIndices).map (fun i ↦ 2 ^ i)).sum = x + y := by
    rw [List.map_append, List.sum_append, Nat.sum_map_two_pow_bitIndices,
      Nat.sum_map_two_pow_bitIndices]
  rw [← hsum, Nat.bitIndices_sum_map_two_pow hp]

private lemma primrec_log_two : Primrec (Nat.log 2) := by
  have hf : Primrec (fun x : ℕ ↦ (x.bitIndices.reverse.head?).getD 0) :=
    Primrec.option_getD.comp (Primrec.list_head?.comp (Primrec.list_reverse.comp
      Primrec.nat_bitIndices)) (Primrec.const 0)
  refine hf.of_eq fun x ↦ ?_
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · have hne := bitIndices_ne_nil_of_pos hx
    rw [List.head?_reverse, List.getLast?_eq_some_getLast hne, Option.getD_some,
      getLast_bitIndices hx]

/-! ### 4. Effective Hindman apartness thinning under standard Lean axioms -/

private lemma list_sum_map_range (g : ℕ → ℕ) (d : ℕ) :
    ((List.range d).map g).sum = ∑ i ∈ Finset.range d, g i := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, Finset.sum_range_succ, ih]

private def blockSum (a : ℕ → ℕ) (idx p q : ℕ) : ℕ :=
  ((List.range (q - p)).map fun i ↦ a (idx + p + i)).sum

private lemma blockSum_eq_sum_Ico (a : ℕ → ℕ) (idx : ℕ) {p q : ℕ} (hpq : p ≤ q) :
    blockSum a idx p q = ∑ j ∈ Finset.Ico (idx + p) (idx + q), a j := by
  dsimp only [blockSum]
  rw [list_sum_map_range, Finset.sum_Ico_eq_sum_range]
  have hlen : (idx + q) - (idx + p) = q - p := by omega
  rw [hlen]

private lemma computableIn_blockSum {O : Set (ℕ →. ℕ)} {a : ℕ → ℕ} (ha : ComputableIn O a) :
    ComputableIn O (fun x : ℕ × ℕ × ℕ ↦ blockSum a x.1 x.2.1 x.2.2) := by
  have hidx_prim : Primrec fun p : (ℕ × ℕ × ℕ) × ℕ ↦ p.1.1 + p.1.2.1 + p.2 :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
      Primrec.snd
  have hterm : ComputableIn₂ O (fun (x : ℕ × ℕ × ℕ) (i : ℕ) ↦ a (x.1 + x.2.1 + i)) :=
    RecursiveIn.of_eq (ha.comp hidx_prim.computableIn) fun _ ↦ rfl
  have hmap := ComputableIn₂.list_range_map hterm
  have hlen : Primrec fun x : ℕ × ℕ × ℕ ↦ x.2.2 - x.2.1 :=
    Primrec.nat_sub.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)
  have hlist := hmap.comp (ComputableIn.id.pair hlen.computableIn)
  have hsum := primrec_list_sum.computableIn.comp hlist
  exact RecursiveIn.of_eq hsum fun _ ↦ rfl

private lemma exists_pigeonhole_blockSum (a : ℕ → ℕ) (idx M : ℕ) :
    ∃ r : ℕ, (decide (r.unpair.1 < r.unpair.2) && decide (r.unpair.2 ≤ 2 ^ M) &&
      decide (blockSum a idx r.unpair.1 r.unpair.2 % 2 ^ M = 0)) = true := by
  let N : ℕ := 2 ^ M
  have hN : 0 < N := by positivity
  let pref : ℕ → ℕ := fun j ↦ ∑ i ∈ Finset.range j, a (idx + i)
  let f : Fin (N + 1) → Fin N := fun j ↦ ⟨pref j.val % N, Nat.mod_lt _ hN⟩
  obtain ⟨j₁, j₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hmod_eq : pref j₁.val % N = pref j₂.val % N := congr_arg Fin.val hfeq
  have hwlog : ∃ p q : ℕ, p < q ∧ q ≤ N ∧ pref p % N = pref q % N := by
    rcases lt_trichotomy j₁.val j₂.val with hlt | heq | hgt
    · exact ⟨j₁.val, j₂.val, hlt, Nat.le_of_lt_succ j₂.isLt, hmod_eq⟩
    · exact absurd (Fin.ext heq) hne
    · exact ⟨j₂.val, j₁.val, hgt, Nat.le_of_lt_succ j₁.isLt, hmod_eq.symm⟩
  obtain ⟨p, q, hpq, hqN, hrem⟩ := hwlog
  have hsplit : pref q = pref p + blockSum a idx p q := by
    dsimp only [pref]
    rw [← Finset.sum_range_add_sum_Ico _ hpq.le, blockSum_eq_sum_Ico a idx hpq.le,
      Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
    have h1 : (idx + q) - (idx + p) = q - p := by omega
    rw [h1]
    exact congr_arg (pref p + ·) (Finset.sum_congr rfl fun i _ ↦ congr_arg a (by omega))
  have hdvd : N ∣ blockSum a idx p q := by
    have hd1 := Nat.div_add_mod (pref q) N
    have hd2 := Nat.div_add_mod (pref p) N
    have hq_ge : N * (pref p / N) ≤ N * (pref q / N) := by omega
    refine ⟨pref q / N - pref p / N, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    omega
  refine ⟨Nat.pair p q, ?_⟩
  have hzero : blockSum a idx p q % N = 0 := Nat.mod_eq_zero_of_dvd hdvd
  simp [Nat.unpair_pair, hpq, hqN, N, hzero]

/-- **Effective Hindman Apartness Thinning** (after Hindman 1974 and Blass, Hirst, and Simpson
1987): for every infinite subset `A ⊆ ℕ`, there exists a strictly increasing sequence `b : ℕ → ℕ`
of strictly positive integers computable in `A.oracle` satisfying the binary apartness condition
`Nat.log 2 (b k) < padicValNat 2 (b (k + 1))` for all `k`, with `(Set.range b).finiteSums ⊆
A.finiteSums` and `(Set.range b).oracle ≤ᵀ A.oracle`. -/
theorem exists_strictMono_computableIn_apartness_finiteSums_subset {A : Set ℕ}
    (hA : A.Infinite) :
    ∃ b : ℕ → ℕ, StrictMono b ∧ ComputableIn {A.oracle} b ∧ (∀ k, 0 < b k) ∧
      (∀ k, Nat.log 2 (b k) < padicValNat 2 (b (k + 1))) ∧
      (Set.range b).finiteSums ⊆ A.finiteSums ∧
      (Set.range b).oracle ≤ᵀ A.oracle := by
  -- Step 1: Enumerate an infinite positive subset of `A` in strictly increasing order via `A`.
  let Pnext : ℕ → ℕ → Bool := fun bd m ↦ decide (bd < m) && decide (A.indicator 1 m = 1)
  have hPnext_comp : ComputableIn₂ {A.oracle} Pnext := by
    have h1 : Primrec fun p : ℕ × ℕ ↦ decide (p.1 < p.2) :=
      PrimrecRel.decide (R := (· < ·)) Primrec.nat_lt
    have h2 : ComputableIn {A.oracle} (fun p : ℕ × ℕ ↦ decide (A.indicator 1 p.2 = 1)) :=
      (PrimrecRel.decide (R := (· = ·)) Primrec.eq).computableIn.comp
        ((A.computableIn_indicator.comp ComputableIn.snd).pair (ComputableIn.const 1))
    exact Primrec.and.computableIn.comp (h1.computableIn.pair h2)
  have hex_next : ∀ bd : ℕ, ∃ m : ℕ, Pnext bd m = true := by
    intro bd
    obtain ⟨m, hmA, hlt⟩ := hA.exists_gt bd
    exact ⟨m, by simp [Pnext, hlt, Set.indicator_of_mem hmA]⟩
  let nextA : ℕ → ℕ := fun bd ↦
    @Nat.find (fun m ↦ Pnext bd m = true) (fun _ ↦ inferInstance) (hex_next bd)
  have hnextA_comp : ComputableIn {A.oracle} nextA := computableIn_find_nat hPnext_comp hex_next
  have hnextA_spec : ∀ bd, bd < nextA bd ∧ nextA bd ∈ A := by
    intro bd
    have hsp : Pnext bd (nextA bd) = true :=
      @Nat.find_spec (fun m ↦ Pnext bd m = true) _ (hex_next bd)
    simp only [Pnext, Bool.and_eq_true, decide_eq_true_eq] at hsp
    refine ⟨hsp.1, ?_⟩
    by_contra hnot
    have hind : A.indicator 1 (nextA bd) = 0 := Set.indicator_of_notMem hnot 1
    omega
  let a : ℕ → ℕ := fun n ↦ Nat.rec (nextA 0) (fun _ prev ↦ nextA prev) n
  have ha_step : ComputableIn₂ {A.oracle} (fun (_ : ℕ) (q : ℕ × ℕ) ↦ nextA q.2) :=
    hnextA_comp.comp (ComputableIn.snd.comp ComputableIn.snd)
  have ha_comp : ComputableIn {A.oracle} a :=
    ComputableIn.nat_rec ComputableIn.id (ComputableIn.const (nextA 0)) ha_step
  have ha_lt : ∀ n, a n < a (n + 1) := fun n ↦ (hnextA_spec (a n)).1
  have ha_mono : StrictMono a := strictMono_nat_of_lt_succ ha_lt
  have ha_pos : ∀ n, 0 < a n := fun n ↦
    lt_of_lt_of_le (hnextA_spec 0).1 (ha_mono.monotone (Nat.zero_le n))
  have ha_mem : ∀ n, a n ∈ A := by
    intro n
    cases n with
    | zero => exact (hnextA_spec 0).2
    | succ n => exact (hnextA_spec (a n)).2
  -- Step 2: Computably extract disjoint block sums divisible by `2 ^ M`.
  let Ppair : ℕ → ℕ → Bool := fun u r ↦
    decide (r.unpair.1 < r.unpair.2) && decide (r.unpair.2 ≤ 2 ^ u.unpair.2) &&
      decide (blockSum a u.unpair.1 r.unpair.1 r.unpair.2 % 2 ^ u.unpair.2 = 0)
  have hPpair_comp : ComputableIn₂ {A.oracle} Ppair := by
    have hp : Primrec fun q : ℕ × ℕ ↦ q.2.unpair.1 :=
      Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
    have hq : Primrec fun q : ℕ × ℕ ↦ q.2.unpair.2 :=
      Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
    have hidx : Primrec fun q : ℕ × ℕ ↦ q.1.unpair.1 :=
      Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)
    have hM : Primrec fun q : ℕ × ℕ ↦ q.1.unpair.2 :=
      Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)
    have hpow : Primrec fun q : ℕ × ℕ ↦ 2 ^ q.1.unpair.2 :=
      Primrec.nat_pow.comp (Primrec.const 2) hM
    have hc1 : Primrec fun q : ℕ × ℕ ↦ decide (q.2.unpair.1 < q.2.unpair.2) :=
      (PrimrecRel.decide (R := (· < ·)) Primrec.nat_lt).comp hp hq
    have hc2 : Primrec fun q : ℕ × ℕ ↦ decide (q.2.unpair.2 ≤ 2 ^ q.1.unpair.2) :=
      (PrimrecRel.decide (R := (· ≤ ·)) Primrec.nat_le).comp hq hpow
    have hbs : ComputableIn {A.oracle}
        (fun q : ℕ × ℕ ↦ blockSum a q.1.unpair.1 q.2.unpair.1 q.2.unpair.2) :=
      RecursiveIn.of_eq
        ((computableIn_blockSum ha_comp).comp
          (hidx.computableIn.pair (hp.computableIn.pair hq.computableIn)))
        fun _ ↦ rfl
    have hmod : ComputableIn {A.oracle}
        (fun q : ℕ × ℕ ↦ blockSum a q.1.unpair.1 q.2.unpair.1 q.2.unpair.2 % 2 ^ q.1.unpair.2) :=
      RecursiveIn.of_eq (Primrec.nat_mod.computableIn.comp (hbs.pair hpow.computableIn)) fun _ ↦ rfl
    have hc3 : ComputableIn {A.oracle}
        (fun q : ℕ × ℕ ↦
          decide (blockSum a q.1.unpair.1 q.2.unpair.1 q.2.unpair.2 % 2 ^ q.1.unpair.2 = 0)) :=
      RecursiveIn.of_eq
        ((PrimrecRel.decide (R := (· = ·)) Primrec.eq).computableIn.comp
          (hmod.pair (ComputableIn.const 0)))
        fun _ ↦ rfl
    exact RecursiveIn.of_eq
      (Primrec.and.computableIn.comp ((Primrec.and.comp hc1 hc2).computableIn.pair hc3))
      fun _ ↦ rfl
  have hex_pair : ∀ u : ℕ, ∃ r : ℕ, Ppair u r = true :=
    fun u ↦ exists_pigeonhole_blockSum a u.unpair.1 u.unpair.2
  let choosePair : ℕ → ℕ := fun u ↦
    @Nat.find (fun r ↦ Ppair u r = true) (fun _ ↦ inferInstance) (hex_pair u)
  have hchoose_comp : ComputableIn {A.oracle} choosePair :=
    computableIn_find_nat hPpair_comp hex_pair
  have hchoose_spec : ∀ idx M : ℕ,
      let r := choosePair (Nat.pair idx M)
      r.unpair.1 < r.unpair.2 ∧ r.unpair.2 ≤ 2 ^ M ∧
        blockSum a idx r.unpair.1 r.unpair.2 % 2 ^ M = 0 := by
    intro idx M
    have hsp : Ppair (Nat.pair idx M) (choosePair (Nat.pair idx M)) = true :=
      @Nat.find_spec (fun r ↦ Ppair (Nat.pair idx M) r = true) _ (hex_pair (Nat.pair idx M))
    simp only [Ppair, Nat.unpair_pair, Bool.and_eq_true, decide_eq_true_eq] at hsp
    exact ⟨hsp.1.1, hsp.1.2, hsp.2⟩
  -- Step 3: Recursively build `(nextIdx, b k)`.
  let stepFn : ℕ × ℕ → ℕ × ℕ := fun st ↦
    let M := Nat.log 2 st.2 + 1
    let r := choosePair (Nat.pair st.1 M)
    (st.1 + 2 ^ M, blockSum a st.1 r.unpair.1 r.unpair.2)
  have hstepFn_comp : ComputableIn {A.oracle} stepFn := by
    have hM : Primrec fun st : ℕ × ℕ ↦ Nat.log 2 st.2 + 1 :=
      Primrec.succ.comp (primrec_log_two.comp Primrec.snd)
    have hr : ComputableIn {A.oracle}
        (fun st : ℕ × ℕ ↦ choosePair (Nat.pair st.1 (Nat.log 2 st.2 + 1))) :=
      RecursiveIn.of_eq
        (hchoose_comp.comp (Primrec₂.natPair.computableIn.comp
          (ComputableIn.fst.pair hM.computableIn)))
        fun _ ↦ rfl
    have hnextIdx : Primrec fun st : ℕ × ℕ ↦ st.1 + 2 ^ (Nat.log 2 st.2 + 1) :=
      Primrec.nat_add.comp Primrec.fst (Primrec.nat_pow.comp (Primrec.const 2) hM)
    have hr₁ : ComputableIn {A.oracle}
        (fun st : ℕ × ℕ ↦ (choosePair (Nat.pair st.1 (Nat.log 2 st.2 + 1))).unpair.1) :=
      RecursiveIn.of_eq ((Primrec.fst.comp Primrec.unpair).computableIn.comp hr) fun _ ↦ rfl
    have hr₂ : ComputableIn {A.oracle}
        (fun st : ℕ × ℕ ↦ (choosePair (Nat.pair st.1 (Nat.log 2 st.2 + 1))).unpair.2) :=
      RecursiveIn.of_eq ((Primrec.snd.comp Primrec.unpair).computableIn.comp hr) fun _ ↦ rfl
    have hbs : ComputableIn {A.oracle} (fun st : ℕ × ℕ ↦
        let r := choosePair (Nat.pair st.1 (Nat.log 2 st.2 + 1))
        blockSum a st.1 r.unpair.1 r.unpair.2) :=
      RecursiveIn.of_eq
        ((computableIn_blockSum ha_comp).comp (ComputableIn.fst.pair (hr₁.pair hr₂)))
        fun _ ↦ rfl
    exact RecursiveIn.of_eq (hnextIdx.computableIn.pair hbs) fun _ ↦ rfl
  let r₀ : ℕ := choosePair (Nat.pair 0 1)
  let initSt : ℕ × ℕ := (2 ^ 1, blockSum a 0 r₀.unpair.1 r₀.unpair.2)
  let state : ℕ → ℕ × ℕ := fun k ↦ Nat.rec initSt (fun _ st ↦ stepFn st) k
  have hstate_step : ComputableIn₂ {A.oracle} (fun (_ : ℕ) (q : ℕ × (ℕ × ℕ)) ↦ stepFn q.2) :=
    hstepFn_comp.comp (ComputableIn.snd.comp ComputableIn.snd)
  have hstate_comp : ComputableIn {A.oracle} state :=
    ComputableIn.nat_rec ComputableIn.id (ComputableIn.const initSt) hstate_step
  let b : ℕ → ℕ := fun k ↦ (state k).2
  have hb_comp : ComputableIn {A.oracle} b := ComputableIn.snd.comp hstate_comp
  let startIdx : ℕ → ℕ
    | 0 => 0
    | k + 1 => (state k).1
  let expAt : ℕ → ℕ
    | 0 => 1
    | k + 1 => Nat.log 2 (b k) + 1
  have hstart_succ : ∀ k, startIdx (k + 1) = startIdx k + 2 ^ expAt k := by
    intro k
    cases k with
    | zero => simp [startIdx, expAt, state, initSt]
    | succ k => rfl
  have hstart_mono : Monotone startIdx :=
    monotone_nat_of_le_succ fun k ↦ by rw [hstart_succ]; exact Nat.le_add_right _ _
  let pairAt : ℕ → ℕ := fun k ↦ choosePair (Nat.pair (startIdx k) (expAt k))
  have hb_eq : ∀ k, b k =
      blockSum a (startIdx k) (pairAt k).unpair.1 (pairAt k).unpair.2 := by
    intro k
    cases k <;> rfl
  have hpair_spec : ∀ k,
      (pairAt k).unpair.1 < (pairAt k).unpair.2 ∧
        (pairAt k).unpair.2 ≤ 2 ^ expAt k ∧
        blockSum a (startIdx k) (pairAt k).unpair.1 (pairAt k).unpair.2 % 2 ^ expAt k = 0 :=
    fun k ↦ hchoose_spec (startIdx k) (expAt k)
  have hb_pos : ∀ k, 0 < b k := by
    intro k
    obtain ⟨hpq, -, -⟩ := hpair_spec k
    rw [hb_eq k, blockSum_eq_sum_Ico a (startIdx k) hpq.le]
    have hmem : startIdx k + (pairAt k).unpair.1 ∈
        Finset.Ico (startIdx k + (pairAt k).unpair.1) (startIdx k + (pairAt k).unpair.2) :=
      Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    exact lt_of_lt_of_le (ha_pos _) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem)
  have hb_apart : ∀ k, Nat.log 2 (b k) < padicValNat 2 (b (k + 1)) := by
    intro k
    obtain ⟨-, -, hmod⟩ := hpair_spec (k + 1)
    have hdvd : 2 ^ expAt (k + 1) ∣ b (k + 1) := by
      rw [hb_eq (k + 1)]
      exact Nat.dvd_of_mod_eq_zero hmod
    have hle : expAt (k + 1) ≤ padicValNat 2 (b (k + 1)) :=
      (two_pow_dvd_iff_le_padicValNat (hb_pos (k + 1)).ne').mp hdvd
    exact lt_of_lt_of_le (Nat.lt_succ_self (Nat.log 2 (b k))) hle
  have hb_mono : StrictMono b := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    have hlt_log : Nat.log 2 (b k) < Nat.log 2 (b (k + 1)) :=
      lt_of_lt_of_le (hb_apart k) (padicValNat_two_le_log_two (hb_pos (k + 1)))
    by_contra! hle
    exact not_le_of_gt hlt_log (Nat.log_mono_right hle)
  -- Step 4: Verify `(Set.range b).finiteSums ⊆ A.finiteSums`.
  let I : ℕ → Finset ℕ := fun k ↦
    Finset.Ico (startIdx k + (pairAt k).unpair.1) (startIdx k + (pairAt k).unpair.2)
  let F : ℕ → Finset ℕ := fun k ↦ (I k).image a
  have hF_sub : ∀ k, (F k : Set ℕ) ⊆ A := by
    rintro k x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
    exact ha_mem j
  have hF_ne : ∀ k, (F k).Nonempty := by
    intro k
    obtain ⟨hpq, -, -⟩ := hpair_spec k
    exact ⟨a (startIdx k + (pairAt k).unpair.1),
      Finset.mem_image_of_mem a (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)⟩
  have hF_sum : ∀ k, ∑ x ∈ F k, x = b k := by
    intro k
    obtain ⟨hpq, -, -⟩ := hpair_spec k
    rw [Finset.sum_image (fun _ _ _ _ h ↦ ha_mono.injective h), hb_eq k,
      blockSum_eq_sum_Ico a (startIdx k) hpq.le]
  have hF_disj_lt : ∀ {k₁ k₂ : ℕ}, k₁ < k₂ → Disjoint (F k₁) (F k₂) := by
    intro k₁ k₂ hlt
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨j₂, hj₂, heq⟩ := Finset.mem_image.mp hx₂
    have hj_eq : j₁ = j₂ := ha_mono.injective heq.symm
    have h1 := Finset.mem_Ico.mp hj₁
    have h2 := Finset.mem_Ico.mp hj₂
    obtain ⟨-, hq_le, -⟩ := hpair_spec k₁
    have hstep_le : startIdx (k₁ + 1) ≤ startIdx k₂ := hstart_mono (Nat.succ_le_of_lt hlt)
    have hsucc_eq := hstart_succ k₁
    omega
  have hfs_sub : (Set.range b).finiteSums ⊆ A.finiteSums := by
    intro s hs
    obtain ⟨G, hGb, hGne, rfl⟩ := Set.mem_finiteSums_iff.mp hs
    classical
    let idxB : ℕ → ℕ := fun y ↦ if hy : y ∈ Set.range b then hy.choose else 0
    have hidxB_spec : ∀ y ∈ G, b (idxB y) = y := by
      intro y hyG
      have hy : y ∈ Set.range b := hGb hyG
      dsimp only [idxB]
      split_ifs
      exact hy.choose_spec
    have hidxB_inj : Set.InjOn idxB G := by
      intro y₁ hy₁ y₂ hy₂ heq
      rw [← hidxB_spec y₁ hy₁, ← hidxB_spec y₂ hy₂, heq]
    let K : Finset ℕ := G.image idxB
    have hK_disj : (K : Set ℕ).PairwiseDisjoint F := by
      intro k₁ _ k₂ _ hne
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · exact hF_disj_lt hlt
      · exact absurd rfl hne
      · exact (hF_disj_lt hgt).symm
    refine Set.mem_finiteSums_iff.mpr ⟨K.biUnion F, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨k, -, hxF⟩ := Finset.mem_biUnion.mp hx
      exact hF_sub k hxF
    · obtain ⟨y₀, hy₀⟩ := hGne
      obtain ⟨x₀, hx₀⟩ := hF_ne (idxB y₀)
      exact ⟨x₀, Finset.mem_biUnion.mpr ⟨idxB y₀, Finset.mem_image_of_mem idxB hy₀, hx₀⟩⟩
    · rw [Finset.sum_biUnion hK_disj, Finset.sum_congr rfl fun k _ ↦ hF_sum k,
        Finset.sum_image hidxB_inj]
      exact Finset.sum_congr rfl fun y hy ↦ hidxB_spec y hy
  -- Step 5: Verify `(Set.range b).oracle ≤ᵀ A.oracle`.
  have hrange_red : (Set.range b).oracle ≤ᵀ A.oracle := by
    rw [Set.turingReducible_iff_computableIn_indicator]
    have hb_snd : ComputableIn₂ {A.oracle} (fun (_ : ℕ) (k : ℕ) ↦ b k) :=
      hb_comp.comp ComputableIn.snd
    have hlist : ComputableIn {A.oracle} (fun x : ℕ ↦ (List.range (x + 1)).map b) :=
      (ComputableIn₂.list_range_map hb_snd).comp
        ((ComputableIn.const 0).pair ComputableIn.succ)
    let containsNat : List ℕ → ℕ → Bool := fun l x ↦ decide (∃ y ∈ l, y = x)
    have hmem_prim : Primrec₂ containsNat :=
      PrimrecRel.decide (PrimrecRel.exists_mem_list Primrec.eq)
    have hmem_bool : ComputableIn {A.oracle}
        (fun x : ℕ ↦ containsNat ((List.range (x + 1)).map b) x) :=
      hmem_prim.computableIn.comp (hlist.pair ComputableIn.id)
    have hind_comp : ComputableIn {A.oracle}
        (fun x : ℕ ↦ cond (containsNat ((List.range (x + 1)).map b) x) 1 0) :=
      (primrec_cond_nat 1 0).computableIn.comp hmem_bool
    refine hind_comp.of_eq fun x ↦ congr_arg Part.some ?_
    have hiff : (∃ y ∈ (List.range (x + 1)).map b, y = x) ↔ x ∈ Set.range b := by
      simp only [List.mem_map, List.mem_range]
      constructor
      · rintro ⟨_, ⟨k, -, rfl⟩, rfl⟩
        exact ⟨k, rfl⟩
      · rintro ⟨k, rfl⟩
        exact ⟨b k, ⟨k, Nat.lt_succ_of_le (hb_mono.id_le k), rfl⟩, rfl⟩
    by_cases hx : x ∈ Set.range b
    · have hc : containsNat ((List.range (x + 1)).map b) x = true :=
        decide_eq_true (hiff.mpr hx)
      simp [hx, hc]
    · have hc : containsNat ((List.range (x + 1)).map b) x = false :=
        decide_eq_false (mt hiff.mp hx)
      simp [hx, hc]
  exact ⟨b, hb_mono, hb_comp, hb_pos, hb_apart, hfs_sub, hrange_red⟩

/-- Every Hindman solution `H` for a coloring `c : ℕ → κ` can be effectively thinned relative to
`H.oracle` to a strictly increasing positive apartness sequence `b : ℕ → ℕ` whose range remains a
Hindman solution for `c` and satisfies `(Set.range b).oracle ≤ᵀ H.oracle`. -/
theorem exists_isHindmanSolution_apartness_turingReducible {κ : Type*} {c : ℕ → κ} {H : Set ℕ}
    (hH : Combinatorics.IsHindmanSolution c H) :
    ∃ b : ℕ → ℕ, StrictMono b ∧ ComputableIn {H.oracle} b ∧ (∀ k, 0 < b k) ∧
      (∀ k, Nat.log 2 (b k) < padicValNat 2 (b (k + 1))) ∧
      Combinatorics.IsHindmanSolution c (Set.range b) ∧
      (Set.range b).oracle ≤ᵀ H.oracle := by
  obtain ⟨b, hb_mono, hb_comp, hb_pos, hb_apart, hfs_sub, hred⟩ :=
    exists_strictMono_computableIn_apartness_finiteSums_subset hH.infinite
  exact ⟨b, hb_mono, hb_comp, hb_pos, hb_apart,
    hH.of_finiteSums_subset hfs_sub (Set.infinite_range_of_injective hb_mono.injective), hred⟩

/-! ### 5. Blass–Hirst–Simpson jump lower bound and sharpness witnesses -/

private def countAdj (R : ℕ → ℕ → Bool) : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (if R a b then 1 else 0) + countAdj R (b :: rest)

private lemma countAdj_eq_sum_zip (R : ℕ → ℕ → Bool) :
    ∀ l : List ℕ, countAdj R l = ((List.zip l l.tail).map fun p ↦ if R p.1 p.2 then 1 else 0).sum
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    have ih := countAdj_eq_sum_zip R (b :: rest)
    simp only [countAdj, List.tail_cons, List.zip_cons_cons, List.map_cons, List.sum_cons]
    rw [ih]
    rfl

private lemma countAdj_append_cons (R : ℕ → ℕ → Bool) :
    ∀ {l₁ : List ℕ} (hl₁ : l₁ ≠ []) (c : ℕ) (rest₂ : List ℕ),
      countAdj R (l₁ ++ c :: rest₂) =
        countAdj R l₁ + (if R (l₁.getLast hl₁) c then 1 else 0) + countAdj R (c :: rest₂)
  | [], hl₁, _, _ => absurd rfl hl₁
  | [a], _, c, rest₂ => by
    cases h : R a c <;> simp [countAdj, h]
  | a :: b :: tail, _, c, rest₂ => by
    have hne : b :: tail ≠ [] := List.cons_ne_nil b tail
    have ih := countAdj_append_cons R hne c rest₂
    rw [List.cons_append] at ih
    simp only [List.cons_append, countAdj, List.getLast_cons hne]
    rw [ih]
    omega

private lemma countAdj_eq_zero_of_forall {R : ℕ → ℕ → Bool} :
    ∀ {l : List ℕ}, (∀ u ∈ l, ∀ v ∈ l, R u v = false) → countAdj R l = 0
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, h => by
    have hab : R a b = false := h a List.mem_cons_self b (List.mem_cons_of_mem _ List.mem_cons_self)
    have htail : countAdj R (b :: rest) = 0 :=
      countAdj_eq_zero_of_forall fun u hu v hv ↦
        h u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv)
    simp [countAdj, hab, htail]

private def stepApproxPred (approx : ℕ → ℕ → ℕ) (n₀ u v : ℕ) : Bool :=
  (List.range (n₀ + 1)).any fun e ↦ decide (approx u e = 0) && decide (approx v e = 1)

private def rawApproxCount (approx : ℕ → ℕ → ℕ) (x : ℕ) : ℕ :=
  match x.bitIndices with
  | [] => 0
  | n₀ :: rest => countAdj (stepApproxPred approx n₀) (n₀ :: rest)

private def approxColoring (approx : ℕ → ℕ → ℕ) (x : ℕ) : Fin 2 :=
  if rawApproxCount approx x % 2 = 0 then 0 else 1

private lemma computableIn_approxColoring {O : Set (ℕ →. ℕ)} {approx : ℕ → ℕ → ℕ}
    (happrox : ComputableIn₂ O approx) : ComputableIn O (approxColoring approx) := by
  have hq₁ : Primrec fun q : (ℕ × ℕ × ℕ) × ℕ ↦ q.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hq₂ : Primrec fun q : (ℕ × ℕ × ℕ) × ℕ ↦ q.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hu : ComputableIn O (fun q : (ℕ × ℕ × ℕ) × ℕ ↦ approx q.1.2.1 q.2) :=
    RecursiveIn.of_eq (happrox.comp (hq₁.computableIn.pair ComputableIn.snd)) fun _ ↦ rfl
  have hv : ComputableIn O (fun q : (ℕ × ℕ × ℕ) × ℕ ↦ approx q.1.2.2 q.2) :=
    RecursiveIn.of_eq (happrox.comp (hq₂.computableIn.pair ComputableIn.snd)) fun _ ↦ rfl
  have h0 : ComputableIn O (fun q : (ℕ × ℕ × ℕ) × ℕ ↦ decide (approx q.1.2.1 q.2 = 0)) :=
    RecursiveIn.of_eq
      ((PrimrecRel.decide (R := (· = ·)) Primrec.eq).computableIn.comp
        (hu.pair (ComputableIn.const 0)))
      fun _ ↦ rfl
  have h1 : ComputableIn O (fun q : (ℕ × ℕ × ℕ) × ℕ ↦ decide (approx q.1.2.2 q.2 = 1)) :=
    RecursiveIn.of_eq
      ((PrimrecRel.decide (R := (· = ·)) Primrec.eq).computableIn.comp
        (hv.pair (ComputableIn.const 1)))
      fun _ ↦ rfl
  have hstep : ComputableIn₂ O (fun (t : ℕ × ℕ × ℕ) (e : ℕ) ↦
      decide (approx t.2.1 e = 0) && decide (approx t.2.2 e = 1)) :=
    RecursiveIn.of_eq (Primrec.and.computableIn.comp (h0.pair h1)) fun _ ↦ rfl
  have hpred : ComputableIn O
      (fun t : ℕ × ℕ × ℕ ↦ stepApproxPred approx t.1 t.2.1 t.2.2) := by
    have hlist : ComputableIn O
        (fun t : ℕ × ℕ × ℕ ↦ (List.range (t.1 + 1)).map fun e ↦
          decide (approx t.2.1 e = 0) && decide (approx t.2.2 e = 1)) :=
      RecursiveIn.of_eq
        ((ComputableIn₂.list_range_map hstep).comp
          (ComputableIn.id.pair (Primrec.succ.comp Primrec.fst).computableIn))
        fun _ ↦ rfl
    refine (primrec_list_any_id.computableIn.comp hlist).of_eq fun ⟨n₀, u, v⟩ ↦
      congr_arg Part.some ?_
    simp [stepApproxPred, List.any_map]
  have hpairVal : ComputableIn₂ O (fun (x : ℕ) (uv : ℕ × ℕ) ↦
      if stepApproxPred approx (x.bitIndices.head?.getD 0) uv.1 uv.2 then (1 : ℕ) else 0) := by
    have hn₀ : Primrec fun p : ℕ × (ℕ × ℕ) ↦ (p.1.bitIndices.head?).getD 0 :=
      Primrec.option_getD.comp (Primrec.list_head?.comp
        (Primrec.nat_bitIndices.comp Primrec.fst)) (Primrec.const 0)
    have hsp : ComputableIn O (fun p : ℕ × (ℕ × ℕ) ↦
        stepApproxPred approx ((p.1.bitIndices.head?).getD 0) p.2.1 p.2.2) :=
      RecursiveIn.of_eq (hpred.comp (hn₀.computableIn.pair ComputableIn.snd)) fun _ ↦ rfl
    refine ((primrec_cond_nat 1 0).computableIn.comp hsp).of_eq fun p ↦ congr_arg Part.some ?_
    cases h : stepApproxPred approx ((p.1.bitIndices.head?).getD 0) p.2.1 p.2.2 <;> simp [h]
  have hzip : Primrec (fun x : ℕ ↦ List.zip x.bitIndices x.bitIndices.tail) := by
    have hlen : Primrec fun x : ℕ ↦ x.bitIndices.tail.length :=
      Primrec.list_length.comp (Primrec.list_tail.comp Primrec.nat_bitIndices)
    have hitem : Primrec₂ (fun (x : ℕ) (i : ℕ) ↦
        ((x.bitIndices[i]?).getD 0, (x.bitIndices.tail[i]?).getD 0)) :=
      (Primrec.option_getD.comp
        (Primrec.list_getElem?.comp (Primrec.nat_bitIndices.comp Primrec.fst) Primrec.snd)
        (Primrec.const 0)).pair
      (Primrec.option_getD.comp
        (Primrec.list_getElem?.comp
          (Primrec.list_tail.comp (Primrec.nat_bitIndices.comp Primrec.fst)) Primrec.snd)
        (Primrec.const 0))
    have hrng : Primrec (fun x : ℕ ↦ (List.range x.bitIndices.tail.length).map fun i ↦
        ((x.bitIndices[i]?).getD 0, (x.bitIndices.tail[i]?).getD 0)) :=
      Primrec.list_map (Primrec.list_range.comp hlen) hitem
    have hzip_list : ∀ l : List ℕ,
        (List.range l.tail.length).map (fun i ↦ (l[i]?.getD 0, l.tail[i]?.getD 0)) =
          List.zip l l.tail := by
      intro l
      cases l with
      | nil => simp
      | cons a rest =>
        apply List.ext_getElem
        · simp
        · intro i hi₁ _
          simp only [List.tail_cons, List.length_map, List.length_range] at hi₁
          have hi_all : i < (a :: rest).length := by simp; omega
          simp [List.getElem?_eq_getElem hi_all, List.getElem?_eq_getElem hi₁]
    exact hrng.of_eq fun x ↦ hzip_list x.bitIndices
  have hraw : ComputableIn O (rawApproxCount approx) := by
    have hsum : ComputableIn O (fun x : ℕ ↦
        ((List.zip x.bitIndices x.bitIndices.tail).map fun uv ↦
          if stepApproxPred approx (x.bitIndices.head?.getD 0) uv.1 uv.2 then 1 else 0).sum) :=
      primrec_list_sum.computableIn.comp
        (computableIn_list_map (0, 0) hzip.computableIn hpairVal)
    refine hsum.of_eq fun x ↦ congr_arg Part.some ?_
    rcases hx : x.bitIndices with _ | ⟨n₀, rest⟩
    · simp [rawApproxCount, hx]
    · simp [rawApproxCount, hx, countAdj_eq_sum_zip]
  have htoFin2 : Primrec (fun m : ℕ ↦ (if m % 2 = 0 then 0 else 1 : Fin 2)) :=
    Primrec.ite
      (PrimrecRel.comp Primrec.eq (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
        (Primrec.const 0))
      (Primrec.const 0) (Primrec.const 1)
  exact htoFin2.computableIn.comp hraw

private noncomputable def bhsColoring (Z : Set ℕ) : ℕ → Fin 2 :=
  approxColoring Z.jumpApproximation

private lemma val_bhsColoring (Z : Set ℕ) (x : ℕ) :
    (bhsColoring Z x).val = rawApproxCount Z.jumpApproximation x % 2 := by
  dsimp only [bhsColoring, approxColoring]
  split_ifs with h
  · exact h.symm
  · have hlt : rawApproxCount Z.jumpApproximation x % 2 < 2 := Nat.mod_lt _ Nat.zero_lt_two
    change 1 = rawApproxCount Z.jumpApproximation x % 2
    omega

private lemma jumpApproximation_eq_zero_or_one (Z : Set ℕ) (s e : ℕ) :
    Z.jumpApproximation s e = 0 ∨ Z.jumpApproximation s e = 1 := by
  rw [Set.jumpApproximation_def]
  cases Code.evaln (Code.setAnswers Z) s (ofNat Code e) e <;> simp

private lemma mem_jump_of_jumpApproximation_eq_one {Z : Set ℕ} {s e : ℕ}
    (h1 : Z.jumpApproximation s e = 1) : e ∈ Z.jump := by
  rw [Set.jumpApproximation_eq_one_iff] at h1
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp h1
  exact Set.mem_jump.mpr (Part.dom_iff_mem.mpr ⟨d.output, Code.evaln_sound hd (by simp)⟩)

private lemma exists_jumpApproximation_eq_one_of_mem_jump {Z : Set ℕ} {e : ℕ}
    (he : e ∈ Z.jump) : ∃ s₀ : ℕ, ∀ s ≥ s₀, Z.jumpApproximation s e = 1 := by
  obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp (Set.mem_jump.mp he)
  obtain ⟨s₀, d, hd, -⟩ :=
    Code.exists_evaln_eq_some_of_mem_eval (σ := Code.setAnswers Z) (by simp) hy
  refine ⟨s₀, fun s hs ↦ ?_⟩
  rw [Set.jumpApproximation_eq_one_iff]
  exact Option.isSome_iff_exists.mpr ⟨d, Code.evaln_mono hs hd⟩

private lemma stepApproxPred_jump_iff {Z : Set ℕ} {n₀ u v : ℕ} :
    stepApproxPred Z.jumpApproximation n₀ u v = true ↔
      ∃ e ≤ n₀, Z.jumpApproximation u e = 0 ∧ Z.jumpApproximation v e = 1 := by
  simp only [stepApproxPred, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨e, he, h0, h1⟩
    exact ⟨e, Nat.lt_succ_iff.mp he, h0, h1⟩
  · rintro ⟨e, he, h0, h1⟩
    exact ⟨e, Nat.lt_succ_iff.mpr he, h0, h1⟩

/-- **Blass–Hirst–Simpson Relativized Jump Lower Bound** (Blass, Hirst, and Simpson 1987): for
every oracle set `Z : Set ℕ`, there exists a `2`-coloring `c : ℕ → Fin 2` computable in `Z.oracle`
such that every Hindman solution `H` for `c` satisfies `Z.jump.oracle ≤ᵀ (Z.join H).oracle`. -/
theorem exists_computableIn_isHindmanSolution_jump_le (Z : Set ℕ) :
    ∃ c : ℕ → Fin 2, ComputableIn {Z.oracle} c ∧
      ∀ H : Set ℕ, Combinatorics.IsHindmanSolution c H → Z.jump.oracle ≤ᵀ (Z.join H).oracle := by
  refine ⟨bhsColoring Z, computableIn_approxColoring Z.computableIn₂_jumpApproximation,
    fun H hH ↦ ?_⟩
  obtain ⟨b, hb_mono, hb_comp, hb_pos, hb_apart, hsolB, -⟩ :=
    exists_isHindmanSolution_apartness_turingReducible hH
  obtain ⟨-, col, hcol⟩ := Combinatorics.isHindmanSolution_iff.mp hsolB
  -- Growth bounds on `Nat.log 2 (b k)` and `padicValNat 2 (b (k + 1))`.
  have hlog_ge_id : ∀ k, k ≤ Nat.log 2 (b k) := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      exact Nat.succ_le_of_lt
        (lt_of_le_of_lt ih (lt_of_lt_of_le (hb_apart k) (padicValNat_two_le_log_two (hb_pos _))))
  have hpadic_ge_succ : ∀ k, k + 1 ≤ padicValNat 2 (b (k + 1)) := fun k ↦
    Nat.succ_le_of_lt (lt_of_le_of_lt (hlog_ge_id k) (hb_apart k))
  have hapart_lt : ∀ {i j : ℕ}, i < j → Nat.log 2 (b i) < padicValNat 2 (b j) := by
    intro i j hij
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
    induction d with
    | zero => simpa using hb_apart i
    | succ d ih =>
      have h1 : Nat.log 2 (b i) < padicValNat 2 (b (i + d + 1)) := ih (by omega)
      have h2 : padicValNat 2 (b (i + d + 1)) ≤ Nat.log 2 (b (i + d + 1)) :=
        padicValNat_two_le_log_two (hb_pos _)
      have h3 : Nat.log 2 (b (i + d + 1)) < padicValNat 2 (b (i + (d + 1) + 1)) := by
        simpa [Nat.add_assoc] using hb_apart (i + d + 1)
      exact lt_trans (lt_of_lt_of_le h1 h2) h3
  -- Core stabilization claim: at block `b i`, `Z.jumpApproximation (Nat.log 2 (b i))` has already
  -- stabilized on every index `e ≤ padicValNat 2 (b i)`.
  have hstab : ∀ (i e : ℕ), e ≤ padicValNat 2 (b i) →
      (e ∈ Z.jump ↔ Z.jumpApproximation (Nat.log 2 (b i)) e = 1) := by
    intro i e₀ he₀
    refine ⟨fun he₀_mem ↦ ?_, mem_jump_of_jumpApproximation_eq_one⟩
    by_contra hnot1
    have h0 : Z.jumpApproximation (Nat.log 2 (b i)) e₀ = 0 := by
      rcases jumpApproximation_eq_zero_or_one Z (Nat.log 2 (b i)) e₀ with h0 | h1
      · exact h0
      · exact absurd h1 hnot1
    classical
    let n₀ : ℕ := padicValNat 2 (b i)
    let stageOf : ℕ → ℕ := fun e ↦
      if he : e ∈ Z.jump then (exists_jumpApproximation_eq_one_of_mem_jump he).choose else 0
    have hstageOf : ∀ {e s : ℕ}, e ∈ Z.jump → stageOf e ≤ s → Z.jumpApproximation s e = 1 := by
      intro e s he hs
      have hspec := (exists_jumpApproximation_eq_one_of_mem_jump he).choose_spec
      dsimp only [stageOf] at hs
      rw [dite_eq_left_of_eq_true (eq_true he)] at hs
      exact hspec s hs
    let S : ℕ := (Finset.range (n₀ + 1)).sup stageOf
    have hS_bound : ∀ {e s : ℕ}, e ≤ n₀ → e ∈ Z.jump → S ≤ s → Z.jumpApproximation s e = 1 := by
      intro e s he_le he_in hs
      have hle_sup : stageOf e ≤ S :=
        Finset.le_sup (f := stageOf) (Finset.mem_range.mpr (Nat.lt_succ_of_le he_le))
      exact hstageOf he_in (hle_sup.trans hs)
    let j : ℕ := max (i + 1) (S + 1)
    have hij : i < j := lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_left _ _)
    have hSj : S ≤ padicValNat 2 (b j) := by
      have hj_pos : 1 ≤ j := le_trans (Nat.succ_le_succ (Nat.zero_le S)) (le_max_right _ _)
      have hj_eq : (j - 1) + 1 = j := by omega
      have hpad := hpadic_ge_succ (j - 1)
      rw [hj_eq] at hpad
      have hS1 : S + 1 ≤ j := le_max_right _ _
      omega
    have hap : Nat.log 2 (b i) < padicValNat 2 (b j) := hapart_lt hij
    obtain ⟨rest_i, hbits_i, -⟩ := bitIndices_pos_cons (hb_pos i)
    obtain ⟨rest_j, hbits_j, hlb_j⟩ := bitIndices_pos_cons (hb_pos j)
    have hbits_sum : (b i + b j).bitIndices = (b i).bitIndices ++ (b j).bitIndices :=
      bitIndices_add_of_log_lt_padicValNat (hb_pos j) hap
    have hne_i : (b i).bitIndices ≠ [] := bitIndices_ne_nil_of_pos (hb_pos i)
    have hraw_i : rawApproxCount Z.jumpApproximation (b i) =
        countAdj (stepApproxPred Z.jumpApproximation n₀) (b i).bitIndices := by
      dsimp only [rawApproxCount, n₀]
      rw [hbits_i]
    have hraw_sum : rawApproxCount Z.jumpApproximation (b i + b j) =
        countAdj (stepApproxPred Z.jumpApproximation n₀)
          ((b i).bitIndices ++ (b j).bitIndices) := by
      have hhead : (b i).bitIndices ++ (b j).bitIndices =
          n₀ :: (rest_i ++ (b j).bitIndices) := by
        dsimp only [n₀]
        rw [hbits_i, List.cons_append]
      dsimp only [rawApproxCount]
      rw [hbits_sum, hhead]
    have hbridge : stepApproxPred Z.jumpApproximation n₀ ((b i).bitIndices.getLast hne_i)
        (padicValNat 2 (b j)) = true := by
      rw [getLast_bitIndices (hb_pos i), stepApproxPred_jump_iff]
      exact ⟨e₀, he₀, h0, hS_bound he₀ he₀_mem hSj⟩
    have htail_zero : countAdj (stepApproxPred Z.jumpApproximation n₀) (b j).bitIndices = 0 := by
      refine countAdj_eq_zero_of_forall fun u hu v _ ↦ ?_
      rw [Bool.eq_false_iff]
      intro htrue
      obtain ⟨e, he_le, hu0, hv1⟩ := stepApproxPred_jump_iff.mp htrue
      have he_jump : e ∈ Z.jump := mem_jump_of_jumpApproximation_eq_one hv1
      have hSu : S ≤ u := hSj.trans (hlb_j u hu)
      have hu1 : Z.jumpApproximation u e = 1 := hS_bound he_le he_jump hSu
      omega
    have hcount_eq : rawApproxCount Z.jumpApproximation (b i + b j) =
        rawApproxCount Z.jumpApproximation (b i) + 1 := by
      rw [hraw_sum, hbits_j, countAdj_append_cons _ hne_i, ← hbits_j, hbridge, htail_zero, hraw_i]
      simp
    have hbi_mem : b i ∈ (Set.range b).finiteSums := Set.mem_finiteSums_of_mem ⟨i, rfl⟩
    have hsum_mem : b i + b j ∈ (Set.range b).finiteSums :=
      Set.add_mem_finiteSums ⟨i, rfl⟩ ⟨j, rfl⟩ (hb_mono.injective.ne hij.ne)
    have hcol_eq : bhsColoring Z (b i + b j) = bhsColoring Z (b i) :=
      (hcol _ hsum_mem).trans (hcol _ hbi_mem).symm
    have hmod_eq : rawApproxCount Z.jumpApproximation (b i + b j) % 2 =
        rawApproxCount Z.jumpApproximation (b i) % 2 := by
      rw [← val_bhsColoring, ← val_bhsColoring, hcol_eq]
    rw [hcount_eq] at hmod_eq
    omega
  -- Conclude `Z.jump.oracle ≤ᵀ (Z.join H).oracle` via
  -- `e ↦ Z.jumpApproximation (Nat.log 2 (b (e + 1))) e`.
  rw [Set.turingReducible_iff_computableIn_indicator]
  have hZ_join : Z.oracle ≤ᵀ (Z.join H).oracle := Set.turingReducible_join_left
  have hH_join : H.oracle ≤ᵀ (Z.join H).oracle := Set.turingReducible_join_right
  have hb_join : ComputableIn {(Z.join H).oracle} b := computableIn_mono_oracle hH_join hb_comp
  have hjapprox_join : ComputableIn₂ {(Z.join H).oracle} Z.jumpApproximation :=
    computableIn_mono_oracle hZ_join Z.computableIn₂_jumpApproximation
  have hdec : ComputableIn {(Z.join H).oracle}
      (fun e : ℕ ↦ Z.jumpApproximation (Nat.log 2 (b (e + 1))) e) :=
    RecursiveIn.of_eq
      (hjapprox_join.comp
        ((primrec_log_two.computableIn.comp (hb_join.comp ComputableIn.succ)).pair ComputableIn.id))
      fun _ ↦ rfl
  refine hdec.of_eq fun e ↦ congr_arg Part.some ?_
  have he_le : e ≤ padicValNat 2 (b (e + 1)) :=
    (Nat.le_succ e).trans (hpadic_ge_succ e)
  by_cases he : e ∈ Z.jump
  · dsimp only
    rw [Set.indicator_of_mem he, Pi.one_apply, (hstab (e + 1) e he_le).mp he]
  · dsimp only
    rw [Set.indicator_of_notMem he]
    have hnot1 : Z.jumpApproximation (Nat.log 2 (b (e + 1))) e ≠ 1 :=
      mt (hstab (e + 1) e he_le).mpr he
    rcases jumpApproximation_eq_zero_or_one Z (Nat.log 2 (b (e + 1))) e with h0 | h1
    · exact h0
    · exact absurd h1 hnot1

/-- **Blass–Hirst–Simpson Computable Jump Lower Bound**: there exists a computable `2`-coloring
`c : ℕ → Fin 2` such that every Hindman solution `H` for `c` computes both the halting problem
`(∅ : Set ℕ).jump` and the jump `(Set.funGraph fun n ↦ (c n).1).jump` of `c`. -/
theorem exists_computable_isHindmanSolution_jump_le :
    ∃ c : ℕ → Fin 2, Computable c ∧ ∀ H : Set ℕ, Combinatorics.IsHindmanSolution c H →
      (∅ : Set ℕ).jump.oracle ≤ᵀ H.oracle ∧
        (Set.funGraph fun n ↦ (c n).val).jump.oracle ≤ᵀ H.oracle := by
  obtain ⟨c, hc_in, hc_low⟩ := exists_computableIn_isHindmanSolution_jump_le ∅
  have hc : Computable c := by
    rw [Set.oracle_empty] at hc_in
    exact RecursiveIn.partrec_of_const hc_in
  have hc_val : Computable (fun n : ℕ ↦ (c n).val) := Primrec.fin_val.to_comp.comp hc
  have hfg_comp : ComputablePred (· ∈ Set.funGraph fun n ↦ (c n).val) := by
    rw [← Set.partrec_oracle_iff]
    have hred := Set.oracle_funGraph_turingReducible (fun n ↦ (c n).val)
    exact RecursiveIn.partrec_of_oracle
      (fun g hg ↦ Set.mem_singleton_iff.mp hg ▸ hc_val) hred
  have hfg_jump_le :
      (Set.funGraph fun n ↦ (c n).val).jump.oracle ≤ᵀ (∅ : Set ℕ).jump.oracle :=
    Set.low_iff_jump_turingReducible.mp (Set.low_of_computablePred hfg_comp)
  refine ⟨c, hc, fun H hH ↦ ?_⟩
  have hjoin_le : ((∅ : Set ℕ).join H).oracle ≤ᵀ H.oracle :=
    Set.join_turingReducible (Set.empty_turingReducible H.oracle) (TuringReducible.refl H.oracle)
  have h0_le : (∅ : Set ℕ).jump.oracle ≤ᵀ H.oracle := (hc_low H hH).trans hjoin_le
  exact ⟨h0_le, hfg_jump_le.trans h0_le⟩

/-- **Sharpness Witness against Low Hindman Solutions**: there exists a computable `2`-coloring of
`ℕ` that admits no low Hindman solution `H` (`H.Low`). -/
theorem exists_computable_no_low_isHindmanSolution :
    ∃ c : ℕ → Fin 2, Computable c ∧
      ∀ H : Set ℕ, H.Low → ¬ Combinatorics.IsHindmanSolution c H := by
  obtain ⟨c, hc, hle⟩ := exists_computable_isHindmanSolution_jump_le
  exact ⟨c, hc, fun H hlow hsol ↦ hlow.not_jump_empty_turingReducible (hle H hsol).1⟩

/-- **Sharpness Witness against Computable Hindman Solutions**: there exists a computable
`2`-coloring of `ℕ` that admits no computable Hindman solution `H` (`ComputablePred (· ∈ H)`). -/
theorem exists_computable_no_computablePred_isHindmanSolution :
    ∃ c : ℕ → Fin 2, Computable c ∧
      ∀ H : Set ℕ, ComputablePred (· ∈ H) → ¬ Combinatorics.IsHindmanSolution c H := by
  obtain ⟨c, hc, hnolow⟩ := exists_computable_no_low_isHindmanSolution
  exact ⟨c, hc, fun H hcomp ↦ hnolow H (Set.low_of_computablePred hcomp)⟩

/-! ### 6. Blass–Hirst–Simpson $(\omega + 1)$-jump upper bound and corollaries -/

/-- **Blass–Hirst–Simpson $(\omega + 1)$-Jump Upper Bound for Hindman's Theorem**
(Andreas R. Blass, Jeffry L. Hirst, and Stephen G. Simpson, *Logical analysis of some theorems of
combinatorics and topological dynamics*, Contemporary Mathematics, vol. 65, American Mathematical
Society, 1987, pp. 125–156; effective proof following Henry Towsner, *A Simple Proof and Some
Difficult Examples for Hindman's Theorem*, Notre Dame Journal of Formal Logic **53** (2012),
no. 1, 53–65, Section 2): for every finite palette size `r : ℕ` and every coloring
`c : ℕ → Fin r`, there exists a subset `H : Set ℕ` of strictly positive integers that is a Hindman
solution for `c` and is Turing reducible to the $(\omega + 1)$-th Turing jump
`(Set.funGraph fun n ↦ (c n).1).omegaJump.jump` of `c`. -/
theorem blassHirstSimpson_omegaPlusOne_upperBound (r : ℕ) (c : ℕ → Fin r) :
    ∃ H : Set ℕ, (∀ x ∈ H, 0 < x) ∧ Combinatorics.IsHindmanSolution c H ∧
      H.oracle ≤ᵀ (Set.funGraph fun n ↦ (c n).val).omegaJump.jump.oracle :=
  blassHirstSimpson_omegaPlusOne_upperBound_proved r c

/-- Every computable coloring `c : ℕ → Fin r` admits an infinite positive Hindman solution Turing
reducible to `(∅ : Set ℕ).omegaJump.jump`. -/
theorem exists_isHindmanSolution_turingReducible_omegaJump_jump_computable {r : ℕ}
    {c : ℕ → Fin r} (hc : Computable c) :
    ∃ H : Set ℕ, (∀ x ∈ H, 0 < x) ∧ Combinatorics.IsHindmanSolution c H ∧
      H.oracle ≤ᵀ (∅ : Set ℕ).omegaJump.jump.oracle := by
  obtain ⟨H, hpos, hsol, hred⟩ := blassHirstSimpson_omegaPlusOne_upperBound r c
  have hc_val : Computable (fun n : ℕ ↦ (c n).val) := Primrec.fin_val.to_comp.comp hc
  have hfg_comp : ComputablePred (· ∈ Set.funGraph fun n ↦ (c n).val) := by
    rw [← Set.partrec_oracle_iff]
    exact RecursiveIn.partrec_of_oracle
      (fun g hg ↦ Set.mem_singleton_iff.mp hg ▸ hc_val)
      (Set.oracle_funGraph_turingReducible fun n ↦ (c n).val)
  have hfg_le_empty : (Set.funGraph fun n ↦ (c n).val).oracle ≤ᵀ (∅ : Set ℕ).oracle :=
    (Set.turingReducible_empty_iff _).mpr hfg_comp
  exact ⟨H, hpos, hsol, hred.trans (turingReducible_omegaJump_jump hfg_le_empty)⟩

/-- For every palette size `r : ℕ`, sum-length bound `k : ℕ`, and coloring `c : ℕ → Fin r`, there
exists an infinite positive `k`-restricted Hindman solution Turing reducible to
`(Set.funGraph fun n ↦ (c n).1).omegaJump.jump`. -/
theorem exists_isRestrictedHindmanSolution_turingReducible_omegaJump_jump (r k : ℕ)
    (c : ℕ → Fin r) :
    ∃ H : Set ℕ, (∀ x ∈ H, 0 < x) ∧ Combinatorics.IsRestrictedHindmanSolution k c H ∧
      H.oracle ≤ᵀ (Set.funGraph fun n ↦ (c n).val).omegaJump.jump.oracle := by
  obtain ⟨H, hpos, hsol, hred⟩ := blassHirstSimpson_omegaPlusOne_upperBound r c
  exact ⟨H, hpos, hsol.isRestrictedHindmanSolution k, hred⟩

/-- Every computable coloring `c : ℕ → Fin r` admits an infinite positive `k`-restricted Hindman
solution Turing reducible to `(∅ : Set ℕ).omegaJump.jump`. -/
theorem exists_isRestrictedHindmanSolution_turingReducible_omegaJump_jump_computable {r : ℕ}
    {c : ℕ → Fin r} (k : ℕ) (hc : Computable c) :
    ∃ H : Set ℕ, (∀ x ∈ H, 0 < x) ∧ Combinatorics.IsRestrictedHindmanSolution k c H ∧
      H.oracle ≤ᵀ (∅ : Set ℕ).omegaJump.jump.oracle := by
  obtain ⟨H, hpos, hsol, hred⟩ :=
    exists_isHindmanSolution_turingReducible_omegaJump_jump_computable hc
  exact ⟨H, hpos, hsol.isRestrictedHindmanSolution k, hred⟩

end PaperLib.Computability
