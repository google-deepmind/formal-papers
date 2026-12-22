module

public import Mathlib.Data.Set.Finite.Basic
public import TauCeti.Computability.Hierarchy.Basic
public import TauCeti.Computability.SingleOracle.Code
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Lattice
import PaperLib.Computability.TuringDegree.PostTheorem
import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.Hierarchy.FiniteDomain
import TauCeti.Computability.Hierarchy.One
import TauCeti.Computability.SingleOracle.Padding
import TauCeti.Computability.SingleOracle.Recursion
import TauCeti.Computability.SingleOracle.Relative

/-!
# The cofinite-domain index set (`COF`)

For an oracle `Z : Set ℕ`, `cofiniteDomain Z` (`COF` relative to `Z`) is the set of program numbers
`e` whose computation relative to `Z.oracle` halts on all but finitely many inputs, i.e., whose
halting domain has finite complement.

This file establishes the exact arithmetical classification and completeness of `cofiniteDomain Z`
(Soare, Theorem IV.3.2) under standard Lean axioms:
* `cofiniteDomain Z` belongs to `Σ⁰₃(Z)` (`isSigma_three_cofiniteDomain`).
* Every `Σ⁰₃(Z)` predicate on any primitive-codable type reduces one-one to `cofiniteDomain Z`
  via an ordinary computable injection (`oneOneReducible_cofiniteDomain`), using an injury-free
  stage enumeration that skips `e` currently unenumerated elements whenever the `e`-th infinite-
  domain witness grows.
* Consequently `cofiniteDomain Z` is one-one and many-one `Σ⁰₃(Z)`-complete, and belongs neither
  to `Π⁰₃(Z)` nor to `Σ⁰₂(Z)`.
* At the empty oracle, `cofiniteDomain ∅` is one-one equivalent to the cofinite-domain predicate on
  ordinary `Nat.Partrec.Code` programs.

## Main definitions

* `PaperLib.Computability.cofiniteDomain`: the index set `COF` of oracle programs with cofinite
  halting domain relative to `Z`.

## Main results

* `PaperLib.Computability.isSigma_three_cofiniteDomain`: upper classification in `Σ⁰₃(Z)`.
* `PaperLib.Computability.oneOneReducible_cofiniteDomain`,
  `PaperLib.Computability.isSigma_three_iff_manyOneReducible_cofiniteDomain`,
  `PaperLib.Computability.isSigma_three_iff_oneOneReducible_cofiniteDomain`: one-one and many-one
  `Σ⁰₃(Z)`-completeness of `cofiniteDomain Z`.
* `PaperLib.Computability.not_isPi_three_cofiniteDomain`,
  `PaperLib.Computability.not_isSigma_two_cofiniteDomain`: strictness in the arithmetical
  hierarchy.
* `PaperLib.Computability.oneOneEquiv_cofinite_dom_eval_cofiniteDomain_empty`,
  `PaperLib.Computability.isSigma_three_empty_iff_manyOneReducible_cofinite_dom_eval`:
  one-one equivalence and completeness for ordinary `Nat.Partrec.Code` programs.

## References

* R. I. Soare, *Recursively Enumerable Sets and Degrees*, Springer, 1987, Chapter IV.3
  (Theorem IV.3.2).
* Jinwoo Kim, *Program Synthesis is $\Sigma_3^0$-Complete*, arXiv:2405.16997 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open Encodable Denumerable TauCeti.ArithmeticalHierarchy TauCeti.Oracle.Single

namespace PaperLib.Computability

variable {Z : Set ℕ} {α : Type*} [Primcodable α] {p : α → Prop}

/-! ### Definition and basic characterizations -/

/-- The **cofinite-domain index set** (`COF` relative to `Z`): the numbers `e` of single-oracle
programs whose halting domain relative to `Z.oracle` has finite complement. -/
def cofiniteDomain (Z : Set ℕ) : Set ℕ :=
  {e | {x | (Code.eval Z.oracle (ofNat Code e) x).Dom}ᶜ.Finite}

/-- A number belongs to `cofiniteDomain Z` precisely when the numbered program diverges on only
finitely many inputs relative to `Z`. -/
@[simp]
theorem mem_cofiniteDomain {e : ℕ} :
    e ∈ cofiniteDomain Z ↔ {x | (Code.eval Z.oracle (ofNat Code e) x).Dom}ᶜ.Finite :=
  Iff.rfl

/-- A program number lies in `cofiniteDomain Z` if and only if its program halts on all inputs
from some threshold onward. -/
theorem mem_cofiniteDomain_iff_exists_bound {e : ℕ} :
    e ∈ cofiniteDomain Z ↔
      ∃ m : ℕ, ∀ x : ℕ, m ≤ x → (Code.eval Z.oracle (ofNat Code e) x).Dom := by
  rw [mem_cofiniteDomain, Set.finite_iff_bddAbove, bddAbove_def]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b + 1, fun x hbx ↦ ?_⟩
    by_contra hndom
    have hle : x ≤ b := hb x hndom
    omega
  · rintro ⟨m, hm⟩
    refine ⟨m, fun x hndom ↦ ?_⟩
    by_contra hgt
    exact hndom (hm x (by omega))

/-- Membership in `cofiniteDomain Z` depends only on the halting domain of the evaluated program. -/
theorem mem_cofiniteDomain_congr {d e : ℕ}
    (h : ∀ x, (Code.eval Z.oracle (ofNat Code d) x).Dom ↔
      (Code.eval Z.oracle (ofNat Code e) x).Dom) :
    d ∈ cofiniteDomain Z ↔ e ∈ cofiniteDomain Z := by
  have hset : {x | (Code.eval Z.oracle (ofNat Code d) x).Dom}ᶜ =
      {x | (Code.eval Z.oracle (ofNat Code e) x).Dom}ᶜ :=
    Set.ext fun x ↦ (h x).not
  simp [mem_cofiniteDomain, hset]

/-- Query-free codes retain their cofinite-domain property under any oracle `Z`. -/
theorem encode_toSingleOracleCode_mem_cofiniteDomain_iff (Z : Set ℕ) (c : Nat.Partrec.Code) :
    encode c.toSingleOracleCode ∈ cofiniteDomain Z ↔ {x | (c.eval x).Dom}ᶜ.Finite := by
  simp [mem_cofiniteDomain]

/-- The constant-zero program halts on every input, so its code belongs to `cofiniteDomain Z`. -/
theorem encode_zero_mem_cofiniteDomain (Z : Set ℕ) :
    encode Code.zero ∈ cofiniteDomain Z := by
  rw [mem_cofiniteDomain, ofNat_encode]
  have h : {x | (Code.eval Z.oracle Code.zero x).Dom}ᶜ = ∅ := by
    ext x
    simp
  rw [h]
  exact Set.finite_empty

/-- The everywhere-divergent program does not belong to `cofiniteDomain Z`. -/
theorem encode_rfind'_succ_zero_notMem_cofiniteDomain (Z : Set ℕ) :
    encode (Code.rfind' (Code.comp Code.succ Code.zero)) ∉ cofiniteDomain Z := by
  have hfin := encode_rfind'_succ_zero_mem_finiteDomain Z
  rw [mem_finiteDomain] at hfin
  intro hcof
  rw [mem_cofiniteDomain] at hcof
  exact Set.infinite_univ (by simpa [Set.union_compl_self] using hfin.union hcof)

/-! ### Upper classification in Σ⁰₃(Z) -/

/-- **Upper classification of `COF`.** The cofinite-domain index set relative to `Z` belongs to
`Σ⁰₃(Z)`. -/
theorem isSigma_three_cofiniteDomain : IsSigma Z 3 (· ∈ cofiniteDomain Z) := by
  have hlt : IsSigma Z 1 (fun a : (ℕ × ℕ) × ℕ ↦ a.2 < a.1.2) := by
    refine (isSigma_zero_iff.2 ⟨fun a : (ℕ × ℕ) × ℕ ↦ decide (a.2 < a.1.2), ?_,
      fun _ ↦ decide_eq_true_iff⟩).one_of_zero
    exact (Primrec.nat_lt.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).decide.computableIn
  have hdom : IsSigma Z 1 (fun a : (ℕ × ℕ) × ℕ ↦
      (Code.eval Z.oracle (ofNat Code a.1.1) a.2).Dom) := by
    have hpair : Primrec fun a : (ℕ × ℕ) × ℕ ↦ Nat.pair a.1.1 a.2 :=
      Primrec₂.natPair.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
    refine ((isSigma_one_dom_eval Code.universal).preimage hpair.computableIn).of_eq fun a ↦ ?_
    rw [Z.oracle_eq_indicator, Code.eval_universal]
  have hpi2 : IsPi Z 2 (fun q : ℕ × ℕ ↦
      ∀ x : ℕ, x < q.2 ∨ (Code.eval Z.oracle (ofNat Code q.1) x).Dom) :=
    isPi_succ_iff.2 ⟨_, hlt.or hdom, fun _ ↦ Iff.rfl⟩
  refine isSigma_succ_iff.2 ⟨_, hpi2, fun e ↦ ?_⟩
  rw [mem_cofiniteDomain_iff_exists_bound]
  refine exists_congr fun m ↦ forall_congr' fun x ↦ ?_
  rcases lt_or_ge x m with hxm | hmx
  · simp [hxm, not_le.2 hxm]
  · simp [not_lt.2 hmx, hmx]

/-! ### Injury-free stage enumeration for Σ⁰₃(Z)-completeness -/

/-- The sorted list of elements below `l.length + k` missing from `l`. -/
private def missingPrefix (l : List ℕ) (k : ℕ) : List ℕ :=
  (List.range (l.length + k)).filter (fun n ↦ decide (n ∉ l))

/-- The `e`-th natural number (0-indexed) missing from `l`. -/
private def nthNotIn (l : List ℕ) (e : ℕ) : ℕ :=
  ((missingPrefix l (e + 1))[e]?).getD 0

private theorem missingPrefix_pairwise_lt (l : List ℕ) (k : ℕ) :
    (missingPrefix l k).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

private theorem mem_missingPrefix {l : List ℕ} {k n : ℕ} :
    n ∈ missingPrefix l k ↔ n < l.length + k ∧ n ∉ l := by
  simp [missingPrefix]

private theorem le_length_missingPrefix (l : List ℕ) (k : ℕ) :
    k ≤ (missingPrefix l k).length := by
  have hnodup : (missingPrefix l k).Nodup :=
    (missingPrefix_pairwise_lt l k).imp (fun h ↦ ne_of_lt h)
  have hsub : Finset.range (l.length + k) ⊆ (missingPrefix l k).toFinset ∪ l.toFinset := by
    intro n hn
    rw [Finset.mem_range] at hn
    rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset]
    by_cases hnl : n ∈ l
    · exact Or.inr hnl
    · exact Or.inl (mem_missingPrefix.2 ⟨hn, hnl⟩)
  have hcard : l.length + k ≤ (missingPrefix l k).toFinset.card + l.toFinset.card := by
    calc l.length + k = (Finset.range (l.length + k)).card := (Finset.card_range _).symm
      _ ≤ ((missingPrefix l k).toFinset ∪ l.toFinset).card := Finset.card_le_card hsub
      _ ≤ (missingPrefix l k).toFinset.card + l.toFinset.card := Finset.card_union_le _ _
  have h1 : (missingPrefix l k).toFinset.card = (missingPrefix l k).length :=
    List.toFinset_card_of_nodup hnodup
  have h2 : l.toFinset.card ≤ l.length := List.toFinset_card_le l
  omega

private theorem nthNotIn_eq_getElem (l : List ℕ) (e : ℕ) :
    nthNotIn l e = (missingPrefix l (e + 1))[e]'(by
      have := le_length_missingPrefix l (e + 1)
      omega) := by
  have hlt : e < (missingPrefix l (e + 1)).length := by
    have := le_length_missingPrefix l (e + 1)
    omega
  simp [nthNotIn, List.getElem?_eq_getElem hlt]

private theorem nthNotIn_notMem (l : List ℕ) (e : ℕ) : nthNotIn l e ∉ l := by
  rw [nthNotIn_eq_getElem]
  exact (mem_missingPrefix.1 (List.getElem_mem _)).2

private theorem card_missing_lt_getElem (l : List ℕ) (k : ℕ) (i : ℕ)
    (hi : i < (missingPrefix l k).length) :
    ((Finset.range ((missingPrefix l k)[i])).filter (· ∉ l)).card = i := by
  let mp := missingPrefix l k
  have hpw : mp.Pairwise (· < ·) := missingPrefix_pairwise_lt l k
  have hlt_map : ∀ a b : Fin i, a < b →
      mp[a.val]'(a.isLt.trans hi) < mp[b.val]'(b.isLt.trans hi) := by
    intro a b hab
    exact List.pairwise_iff_getElem.1 hpw a.val b.val (a.isLt.trans hi) (b.isLt.trans hi) hab
  let f : Fin i → ℕ := fun a ↦ mp[a.val]'(a.isLt.trans hi)
  have hinj : Function.Injective f := by
    intro a b hab
    rcases lt_trichotomy a b with h | rfl | h
    · exact absurd hab (ne_of_lt (hlt_map a b h))
    · rfl
    · exact absurd hab.symm (ne_of_lt (hlt_map b a h))
  have himg : (Finset.univ.image f) = (Finset.range mp[i]).filter (· ∉ l) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨List.pairwise_iff_getElem.1 hpw a.val i (a.isLt.trans hi) hi a.isLt, ?_⟩
      exact (mem_missingPrefix.1 (List.getElem_mem _)).2
    · rintro ⟨hxlt, hxnot⟩
      have hmp_lt : mp[i] < l.length + k := (mem_missingPrefix.1 (List.getElem_mem _)).1
      have hxmem : x ∈ mp := mem_missingPrefix.2 ⟨hxlt.trans hmp_lt, hxnot⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hxmem
      have hji : j < i := by
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.1 hge) with rfl | hij
        · exact lt_irrefl _ hxlt
        · have := List.pairwise_iff_getElem.1 hpw i j hi hj hij
          omega
      exact ⟨⟨j, hji⟩, rfl⟩
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_fin]

private theorem card_missing_lt_nthNotIn (l : List ℕ) (e : ℕ) :
    ((Finset.range (nthNotIn l e)).filter (· ∉ l)).card = e := by
  rw [nthNotIn_eq_getElem]
  exact card_missing_lt_getElem l (e + 1) e _

private theorem nthNotIn_le_of_missing_finset {l : List ℕ} {e M : ℕ} {S : Finset ℕ}
    (hcard : e + 1 ≤ S.card) (hnot : ∀ a ∈ S, a ∉ l) (hle : ∀ a ∈ S, a ≤ M) :
    nthNotIn l e ≤ M := by
  by_contra hgt
  have hsub : S ⊆ (Finset.range (nthNotIn l e)).filter (· ∉ l) := by
    intro a ha
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, hnot a ha⟩
    have := hle a ha
    omega
  have hle' := Finset.card_le_card hsub
  rw [card_missing_lt_nthNotIn] at hle'
  omega

private theorem nthNotIn_notMem_take_missingPrefix {l₀ l : List ℕ} {k e : ℕ}
    (hsub : ∀ x ∈ l₀, x ∈ l) (hke : k ≤ e) :
    nthNotIn l e ∉ (missingPrefix l₀ k).take k := by
  intro hmem
  obtain ⟨j, hj, hju⟩ := List.mem_iff_getElem.1 hmem
  have hjk : j < k := by
    rw [List.length_take] at hj
    omega
  have hjmp : j < (missingPrefix l₀ k).length := hjk.trans_le (le_length_missingPrefix l₀ k)
  rw [List.getElem_take] at hju
  have hsubF : (Finset.range (nthNotIn l e)).filter (· ∉ l) ⊆
      (Finset.range ((missingPrefix l₀ k)[j]'hjmp)).filter (· ∉ l₀) := by
    intro x hx
    rw [Finset.mem_filter, Finset.mem_range] at hx ⊢
    exact ⟨hju ▸ hx.1, fun hxl₀ ↦ hx.2 (hsub x hxl₀)⟩
  have hcard := Finset.card_le_card hsubF
  rw [card_missing_lt_nthNotIn, card_missing_lt_getElem l₀ k j hjmp] at hcard
  omega

private def memListNat (n : ℕ) (l : List ℕ) : Bool :=
  decide (n ∈ l)

private theorem memListNat_eq_true {n : ℕ} {l : List ℕ} :
    memListNat n l = true ↔ n ∈ l :=
  decide_eq_true_iff

private theorem primrec_mem_list_nat : Primrec (fun p : ℕ × List ℕ ↦ memListNat p.1 p.2) := by
  have heq : (fun p : ℕ × List ℕ ↦ memListNat p.1 p.2) =
      fun p ↦ p.2.foldl (fun acc b ↦ acc || decide (p.1 = b)) false := by
    funext ⟨n, l⟩
    suffices ∀ init : Bool, l.foldl (fun acc b ↦ acc || decide (n = b)) init =
        (init || decide (n ∈ l)) by
      simpa [memListNat] using (this false).symm
    induction l with
    | nil => intro init; simp
    | cons a as ih =>
      intro init
      simp only [List.foldl_cons, ih, List.mem_cons]
      by_cases h : n = a <;> simp [h]
  rw [heq]
  have hstep : Primrec₂ (fun (p : ℕ × List ℕ) (q : Bool × ℕ) ↦ q.1 || decide (p.1 = q.2)) :=
    Primrec.or.comp (Primrec.fst.comp Primrec.snd)
      ((Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)).decide)
  exact Primrec.list_foldl Primrec.snd (Primrec.const false) hstep

private theorem primrec₂_mem_list_nat : Primrec₂ memListNat :=
  primrec_mem_list_nat

private theorem primrec₂_nthNotIn : Primrec₂ nthNotIn := by
  have hlen : Primrec (fun p : List ℕ × ℕ ↦ p.1.length + (p.2 + 1)) :=
    Primrec.nat_add.comp (Primrec.list_length.comp Primrec.fst)
      (Primrec.succ.comp Primrec.snd)
  have hfilter : Primrec (fun p : List ℕ × ℕ ↦ missingPrefix p.1 (p.2 + 1)) := by
    unfold missingPrefix
    have hfold : (fun p : List ℕ × ℕ ↦
        (List.range (p.1.length + (p.2 + 1))).filter (fun n ↦ decide (n ∉ p.1))) =
        fun p ↦ (List.range (p.1.length + (p.2 + 1))).foldr
          (fun n acc ↦ bif !memListNat n p.1 then n :: acc else acc) [] := by
      funext p
      generalize List.range (p.1.length + (p.2 + 1)) = xs
      induction xs with
      | nil => rfl
      | cons a as ih =>
        simp only [List.filter_cons, List.foldr_cons]
        rw [ih]
        have hdec : decide (a ∉ p.1) = !memListNat a p.1 := by
          simp [memListNat, decide_not]
        rw [hdec]
        cases !memListNat a p.1 <;> rfl
    rw [hfold]
    have hstep : Primrec₂ (fun (p : List ℕ × ℕ) (q : ℕ × List ℕ) ↦
        bif !memListNat q.1 p.1 then q.1 :: q.2 else q.2) :=
      Primrec.cond
        (Primrec.not.comp (primrec₂_mem_list_nat.comp
          (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)))
        (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)
    exact Primrec.list_foldr (Primrec.list_range.comp hlen) (Primrec.const []) hstep
  have hget : Primrec (fun p : List ℕ × ℕ ↦ (missingPrefix p.1 (p.2 + 1))[p.2]?) :=
    Primrec.list_getElem?.comp hfilter Primrec.snd
  exact Primrec.option_getD.comp hget (Primrec.const 0)

/-- Stage `s` encodes `(e, y, k)`: `e` acts at `s` iff program `h (Nat.pair x e)` halts on `y`
at exact minimal fuel `k + 1`. -/
private noncomputable def cofAct (Z : Set ℕ) (h : ℕ → ℕ) (x s : ℕ) : Bool :=
  let e := s.unpair.1
  let y := s.unpair.2.unpair.1
  let k := s.unpair.2.unpair.2
  let code := ofNat Code (h (Nat.pair x e))
  (Code.evaln (fun u ↦ some (Z.indicator 1 u)) (k + 1) code y).isSome &&
    !(Code.evaln (fun u ↦ some (Z.indicator 1 u)) k code y).isSome

/-- Cumulative list of elements enumerated up to stage `s` in the injury-free `COF` reduction. -/
private noncomputable def cofStageList (Z : Set ℕ) (h : ℕ → ℕ) (x s : ℕ) : List ℕ :=
  Nat.rec [] (fun t acc ↦ bif cofAct Z h x t then nthNotIn acc t.unpair.1 :: acc else acc) s

private theorem computableIn_cofAct {h : ℕ → ℕ} (hh : Computable h) :
    ComputableIn {Z.oracle} (fun n : ℕ ↦ cofAct Z h n.unpair.1 n.unpair.2) := by
  have hσ : ComputableIn₂ {Z.oracle} (fun (_ : ℕ) u ↦ Z.indicator 1 u) :=
    Z.computableIn_indicator.comp ComputableIn.snd
  have hcode : ComputableIn {Z.oracle} (fun n : ℕ ↦
      ofNat Code (h (Nat.pair n.unpair.1 n.unpair.2.unpair.1))) :=
    (Primrec.ofNat Code).computableIn.comp <|
      hh.computableIn.comp
        (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.unpair)
          (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))).computableIn
  have hy : ComputableIn {Z.oracle} (fun n : ℕ ↦ n.unpair.2.unpair.2.unpair.1) :=
    (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp
      (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))))).computableIn
  have hk : ComputableIn {Z.oracle} (fun n : ℕ ↦ n.unpair.2.unpair.2.unpair.2) :=
    (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp
      (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))))).computableIn
  have he1 : ComputableIn {Z.oracle} (fun n : ℕ ↦
      (Code.evaln (fun u ↦ some (Z.indicator 1 u)) (n.unpair.2.unpair.2.unpair.2 + 1)
        (ofNat Code (h (Nat.pair n.unpair.1 n.unpair.2.unpair.1)))
        n.unpair.2.unpair.2.unpair.1).isSome) :=
    Primrec.option_isSome.computableIn.comp <|
      (Code.computableIn_evaln hσ).comp
        ((ComputableIn.const 0).pair ((ComputableIn.succ.comp hk).pair (hcode.pair hy)))
  have he0 : ComputableIn {Z.oracle} (fun n : ℕ ↦
      !(Code.evaln (fun u ↦ some (Z.indicator 1 u)) n.unpair.2.unpair.2.unpair.2
        (ofNat Code (h (Nat.pair n.unpair.1 n.unpair.2.unpair.1)))
        n.unpair.2.unpair.2.unpair.1).isSome) :=
    Primrec.not.computableIn.comp <| Primrec.option_isSome.computableIn.comp <|
      (Code.computableIn_evaln hσ).comp
        ((ComputableIn.const 0).pair (hk.pair (hcode.pair hy)))
  exact Primrec.and.computableIn.comp (he1.pair he0)

private theorem computableIn_cofStageList {h : ℕ → ℕ} (hh : Computable h) :
    ComputableIn {Z.oracle} (fun n : ℕ ↦ cofStageList Z h n.unpair.1 n.unpair.2) := by
  have hact_comp := computableIn_cofAct (Z := Z) hh
  have ha0 : ComputableIn {Z.oracle} (fun p : ℕ × (ℕ × List ℕ) ↦
      cofAct Z h (Nat.pair p.1.unpair.1 p.2.1).unpair.1 (Nat.pair p.1.unpair.1 p.2.1).unpair.2) :=
    hact_comp.comp
      (Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))
        (Primrec.fst.comp Primrec.snd)).computableIn
  have ha : ComputableIn {Z.oracle} (fun p : ℕ × (ℕ × List ℕ) ↦ cofAct Z h p.1.unpair.1 p.2.1) :=
    ha0.of_eq fun p ↦ by simp only [Nat.unpair_pair]
  have hnth : ComputableIn {Z.oracle} (fun p : ℕ × (ℕ × List ℕ) ↦
      nthNotIn p.2.2 p.2.1.unpair.1 :: p.2.2) :=
    ((Primrec.list_cons (α := ℕ)).comp
      (primrec₂_nthNotIn.comp (Primrec.snd.comp Primrec.snd)
        (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.snd))))
      (Primrec.snd.comp Primrec.snd)).computableIn
  have hcond : Primrec (fun t : Bool × List ℕ × List ℕ ↦ bif t.1 then t.2.1 else t.2.2) :=
    Primrec.cond Primrec.fst (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  have hstep : ComputableIn₂ {Z.oracle} (fun (n : ℕ) (q : ℕ × List ℕ) ↦
      bif cofAct Z h n.unpair.1 q.1 then nthNotIn q.2 q.1.unpair.1 :: q.2 else q.2) :=
    hcond.computableIn.comp (ha.pair (hnth.pair (ComputableIn.snd.comp ComputableIn.snd)))
  exact ComputableIn.nat_rec (Primrec.snd.comp Primrec.unpair).computableIn
    (ComputableIn.const ([] : List ℕ)) hstep

private theorem computableIn_mem_cofStageList {h : ℕ → ℕ} (hh : Computable h) :
    ComputableIn₂ {Z.oracle} (fun (a s : ℕ) ↦
      memListNat a.unpair.2 (cofStageList Z h a.unpair.1 s)) := by
  have hst := computableIn_cofStageList (Z := Z) hh
  have hst_nat0 : ComputableIn {Z.oracle} (fun n : ℕ ↦
      cofStageList Z h (Nat.pair n.unpair.1.unpair.1 n.unpair.2).unpair.1
        (Nat.pair n.unpair.1.unpair.1 n.unpair.2).unpair.2) :=
    hst.comp (Primrec₂.natPair.comp
      (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))
      (Primrec.snd.comp Primrec.unpair)).computableIn
  have hst_nat : ComputableIn {Z.oracle} (fun n : ℕ ↦
      cofStageList Z h n.unpair.1.unpair.1 n.unpair.2) :=
    hst_nat0.of_eq fun n ↦ by simp only [Nat.unpair_pair]
  have hcoord : ComputableIn {Z.oracle} (fun n : ℕ ↦ n.unpair.1.unpair.2) :=
    (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))).computableIn
  have hmem_nat := primrec_mem_list_nat.computableIn.comp (hcoord.pair hst_nat)
  have hpair : ComputableIn {Z.oracle} (fun b : ℕ × ℕ ↦ Nat.pair b.1 b.2) :=
    (Primrec₂.natPair.comp Primrec.fst Primrec.snd).computableIn
  exact RecursiveIn.of_eq (hmem_nat.comp hpair) fun b ↦ by
    dsimp only [Function.comp_def]
    simp only [Nat.unpair_pair]

/-- **One-one `Σ⁰₃(Z)`-completeness of `COF`** (Soare, Theorem IV.3.2): every predicate in
`Σ⁰₃(Z)` on any primitive-codable type reduces one-one to `cofiniteDomain Z` via an ordinary
computable injection. -/
theorem oneOneReducible_cofiniteDomain (hp : IsSigma Z 3 p) :
    OneOneReducible p (· ∈ cofiniteDomain Z) := by
  classical
  obtain ⟨q, hq, hpq⟩ := isSigma_succ_iff.1 hp
  obtain ⟨h₀, hh₀, -, hh₀q⟩ := hq.oneOneReducible_infiniteDomain
  let h : ℕ → ℕ := fun m ↦
    Option.casesOn (decode (α := α) m.unpair.1) 0 (fun x ↦ h₀ (x, m.unpair.2))
  have hh : Computable h := by
    have hdec : Computable (fun m : ℕ ↦ decode (α := α) m.unpair.1) :=
      (Primrec.decode.comp (Primrec.fst.comp Primrec.unpair)).to_comp
    have hsome : Computable₂ (fun (m : ℕ) (x : α) ↦ h₀ (x, m.unpair.2)) :=
      hh₀.comp (Computable.snd.pair (Computable.snd.comp (Computable.unpair.comp Computable.fst)))
    exact Computable.option_casesOn hdec (Computable.const 0) hsome
  have hhq : ∀ (x : α) (e : ℕ), q (x, e) ↔ h (Nat.pair (encode x) e) ∈ infiniteDomain Z := by
    intro x e
    simpa [h, encodek] using hh₀q (x, e)
  let act := cofAct Z h
  let stageList := cofStageList Z h
  have hstage_mono : ∀ x {s₁ s₂ : ℕ}, s₁ ≤ s₂ → ∀ z ∈ stageList x s₁, z ∈ stageList x s₂ := by
    intro x s₁ s₂ hle
    induction hle with
    | refl => exact fun _ hz ↦ hz
    | step _ ih =>
      intro z hz
      have hz' := ih z hz
      change z ∈ bif act x _ then _ :: stageList x _ else stageList x _
      cases act x _
      · exact hz'
      · exact List.mem_cons_of_mem _ hz'
  have hZans : ∀ z y, some (Z.indicator 1 z) = some y ↔ y ∈ Z.oracle z := by
    simp [eq_comm]
  have hact_inf_iff : ∀ (x : α) (e : ℕ),
      {s : ℕ | s.unpair.1 = e ∧ act (encode x) s = true}.Infinite ↔
        h (Nat.pair (encode x) e) ∈ infiniteDomain Z := by
    intro x e
    rw [mem_infiniteDomain]
    let domSet := {y : ℕ | (Code.eval Z.oracle (ofNat Code (h (Nat.pair (encode x) e))) y).Dom}
    let actSet := {s : ℕ | s.unpair.1 = e ∧ act (encode x) s = true}
    have hact_to_dom : ∀ s ∈ actSet, s.unpair.2.unpair.1 ∈ domSet := by
      intro s hs
      obtain ⟨rfl, hact⟩ := hs
      simp only [act, cofAct, Bool.and_eq_true, Bool.not_eq_true'] at hact
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hact.1
      exact Part.dom_iff_mem.2 ⟨d.output, (Code.mem_eval_iff_exists_evaln hZans).2 ⟨_, d, hd, rfl⟩⟩
    have hact_inj : Set.InjOn (fun s : ℕ ↦ s.unpair.2.unpair.1) actSet := by
      intro s₁ hs₁ s₂ hs₂ hy
      dsimp only at hy
      obtain ⟨he1, ha1⟩ := hs₁
      obtain ⟨he2, ha2⟩ := hs₂
      simp only [act, cofAct, he1, he2, Bool.and_eq_true, Bool.not_eq_true'] at ha1 ha2
      have hk : s₁.unpair.2.unpair.2 = s₂.unpair.2.unpair.2 := by
        rcases lt_trichotomy s₁.unpair.2.unpair.2 s₂.unpair.2.unpair.2 with hlt | heq | hgt
        · exfalso
          obtain ⟨d₁, hd₁⟩ := Option.isSome_iff_exists.1 ha1.1
          rw [hy] at hd₁
          have hmono := Code.evaln_mono (Nat.succ_le_of_lt hlt) hd₁
          simp [hmono] at ha2
        · exact heq
        · exfalso
          obtain ⟨d₂, hd₂⟩ := Option.isSome_iff_exists.1 ha2.1
          rw [← hy] at hd₂
          have hmono := Code.evaln_mono (Nat.succ_le_of_lt hgt) hd₂
          simp [hmono] at ha1
      have h2 : s₁.unpair.2 = s₂.unpair.2 := by
        rw [← Nat.pair_unpair s₁.unpair.2, ← Nat.pair_unpair s₂.unpair.2, hy, hk]
      rw [← Nat.pair_unpair s₁, ← Nat.pair_unpair s₂, he1, he2, h2]
    have hdom_to_act : ∀ y ∈ domSet, ∃ s ∈ actSet, s.unpair.2.unpair.1 = y := by
      intro y hy
      obtain ⟨v, hv⟩ := Part.dom_iff_mem.1 hy
      have hex : ∃ t, (Code.evaln (fun u ↦ some (Z.indicator 1 u)) t
          (ofNat Code (h (Nat.pair (encode x) e))) y).isSome = true := by
        obtain ⟨t, dt, hdt, -⟩ := (Code.mem_eval_iff_exists_evaln hZans).1 hv
        exact ⟨t, by simp [hdt]⟩
      let t₀ := Nat.find hex
      have ht₀_spec : (Code.evaln (fun u ↦ some (Z.indicator 1 u)) t₀
          (ofNat Code (h (Nat.pair (encode x) e))) y).isSome = true := Nat.find_spec hex
      have ht₀_pos : 0 < t₀ := by
        by_contra h0
        have : t₀ = 0 := by omega
        simp [this] at ht₀_spec
      let k := t₀ - 1
      have hk1 : k + 1 = t₀ := by omega
      have hk_none : (Code.evaln (fun u ↦ some (Z.indicator 1 u)) k
          (ofNat Code (h (Nat.pair (encode x) e))) y).isSome = false := by
        cases hres : (Code.evaln (fun u ↦ some (Z.indicator 1 u)) k
            (ofNat Code (h (Nat.pair (encode x) e))) y).isSome
        · rfl
        · exfalso
          exact Nat.find_min hex (by omega : k < t₀) hres
      refine ⟨Nat.pair e (Nat.pair y k), ⟨by simp, ?_⟩, by simp⟩
      simpa [act, cofAct, hk1, ht₀_spec] using hk_none
    constructor
    · intro hinf
      exact (hinf.image hact_inj).mono fun y hy ↦ by
        obtain ⟨s, hs, rfl⟩ := hy
        exact hact_to_dom s hs
    · intro hinf
      have himg : domSet ⊆ (fun s : ℕ ↦ s.unpair.2.unpair.1) '' actSet := by
        intro y hy
        obtain ⟨s, hs, rfl⟩ := hdom_to_act y hy
        exact ⟨s, hs, rfl⟩
      by_contra hfin
      exact hinf ((Set.not_infinite.1 hfin).image _ |>.subset himg)
  have hsigma1 : IsSigma Z 1 (fun m : ℕ ↦ ∃ s, m.unpair.2 ∈ stageList m.unpair.1 s) :=
    isSigma_one_iff.2 ⟨_, computableIn_mem_cofStageList (Z := Z) hh,
      fun _ ↦ exists_congr fun _ ↦ memListNat_eq_true.symm⟩
  obtain ⟨c, hc⟩ := isSigma_one_iff_exists_code.1 hsigma1
  let f : α → ℕ := fun x ↦ encode (Code.curry c (encode x))
  have hf : Primrec f :=
    Primrec.encode.comp (Code.primrec₂_curry.comp (Primrec.const c) Primrec.encode)
  refine ⟨f, hf.to_comp, fun x₁ x₂ hEq ↦
    encode_injective (Code.curry_inj.mp (encode_injective hEq)).2, fun x ↦ ?_⟩
  dsimp only
  rw [hpq x, mem_cofiniteDomain]
  have hdomEq : {z : ℕ | (Code.eval Z.oracle (ofNat Code (f x)) z).Dom} =
      {z : ℕ | ∃ s, z ∈ stageList (encode x) s} := by
    ext z
    simp only [f, ofNat_encode, Code.eval_curry, Set.mem_ofPred_eq]
    have hcxz := hc (Nat.pair (encode x) z)
    simp only [encode_nat, Nat.unpair_pair] at hcxz
    exact hcxz.symm
  rw [hdomEq]
  constructor
  · rintro ⟨e₀, he₀⟩
    have hinf : {s : ℕ | s.unpair.1 = e₀ ∧ act (encode x) s = true}.Infinite :=
      (hact_inf_iff x e₀).2 ((hhq x e₀).1 he₀)
    by_contra hcomp_inf
    rw [Set.not_finite] at hcomp_inf
    obtain ⟨S, hSsub, hScard⟩ := hcomp_inf.exists_subset_card_eq (e₀ + 1)
    have hSnonempty : S.Nonempty := Finset.card_pos.1 (by omega)
    let M : ℕ := S.max' hSnonempty
    have hSnot : ∀ s, ∀ a ∈ S, a ∉ stageList (encode x) s := by
      intro s a ha has
      exact hSsub ha ⟨s, has⟩
    have hSle : ∀ a ∈ S, a ≤ M := fun a ha ↦ Finset.le_max' S a ha
    let g : ℕ → ℕ := fun s ↦ nthNotIn (stageList (encode x) s) e₀
    have hg_maps : ∀ s ∈ {s : ℕ | s.unpair.1 = e₀ ∧ act (encode x) s = true},
        g s ∈ Finset.range (M + 1) := by
      intro s _
      exact Finset.mem_range.2 (Nat.lt_succ_of_le
        (nthNotIn_le_of_missing_finset (by omega) (hSnot s) hSle))
    have hg_inj : Set.InjOn g {s : ℕ | s.unpair.1 = e₀ ∧ act (encode x) s = true} := by
      intro s₁ hs₁ s₂ hs₂ hEq
      rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
      · exfalso
        have hmem1 : g s₁ ∈ stageList (encode x) (s₁ + 1) := by
          change nthNotIn (stageList (encode x) s₁) e₀ ∈
            bif act (encode x) s₁ then
              nthNotIn (stageList (encode x) s₁) s₁.unpair.1 :: stageList (encode x) s₁
            else stageList (encode x) s₁
          rw [hs₁.2, hs₁.1]
          exact List.mem_cons_self
        have hmem2 : g s₁ ∈ stageList (encode x) s₂ :=
          hstage_mono (encode x) (Nat.succ_le_of_lt hlt) _ hmem1
        rw [hEq] at hmem2
        exact nthNotIn_notMem (stageList (encode x) s₂) e₀ hmem2
      · rfl
      · exfalso
        have hmem2 : g s₂ ∈ stageList (encode x) (s₂ + 1) := by
          change nthNotIn (stageList (encode x) s₂) e₀ ∈
            bif act (encode x) s₂ then
              nthNotIn (stageList (encode x) s₂) s₂.unpair.1 :: stageList (encode x) s₂
            else stageList (encode x) s₂
          rw [hs₂.2, hs₂.1]
          exact List.mem_cons_self
        have hmem1 : g s₂ ∈ stageList (encode x) s₁ :=
          hstage_mono (encode x) (Nat.succ_le_of_lt hgt) _ hmem2
        rw [← hEq] at hmem1
        exact nthNotIn_notMem (stageList (encode x) s₁) e₀ hmem1
    have hfin_range : (↑(Finset.range (M + 1)) : Set ℕ).Finite := Finset.finite_toSet _
    exact (hinf.image hg_inj) (hfin_range.subset fun y hy ↦ by
      obtain ⟨s, hs, rfl⟩ := hy
      exact hg_maps s hs)
  · intro hcof
    by_contra hno
    push Not at hno
    have hfin_each : ∀ e : ℕ, {s : ℕ | s.unpair.1 = e ∧ act (encode x) s = true}.Finite := by
      intro e
      have hnotinf : h (Nat.pair (encode x) e) ∉ infiniteDomain Z :=
        fun hmem ↦ hno e ((hhq x e).2 hmem)
      exact Set.not_infinite.1 fun hinf ↦ hnotinf ((hact_inf_iff x e).1 hinf)
    have hex_card : ∀ k : ℕ, ∃ F : Finset ℕ, F.card = k ∧
        (↑F : Set ℕ) ⊆ {z : ℕ | ∃ s, z ∈ stageList (encode x) s}ᶜ := by
      intro k
      have hunion : (⋃ e ∈ (↑(Finset.range k) : Set ℕ),
          {s : ℕ | s.unpair.1 = e ∧ act (encode x) s = true}).Finite :=
        Set.Finite.biUnion (Finset.finite_toSet (Finset.range k)) fun e _ ↦ hfin_each e
      obtain ⟨S, hS⟩ := Set.finite_iff_bddAbove.1 hunion
      let S₀ := S + 1
      have hquiet : ∀ s ≥ S₀, act (encode x) s = true → k ≤ s.unpair.1 := by
        intro s hs hact
        by_contra hlt
        have hmem : s ∈ ⋃ e ∈ (↑(Finset.range k) : Set ℕ),
            {t : ℕ | t.unpair.1 = e ∧ act (encode x) t = true} :=
          Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 (not_le.1 hlt))) ⟨rfl, hact⟩
        have hle : s ≤ S := hS hmem
        omega
      let pref := (missingPrefix (stageList (encode x) S₀) k).take k
      have hpref_len : pref.length = k := by
        rw [List.length_take, Nat.min_eq_left (le_length_missingPrefix _ k)]
      have hpref_nodup : pref.Nodup :=
        ((missingPrefix_pairwise_lt (stageList (encode x) S₀) k).imp (fun h ↦ ne_of_lt h)).take
      have hsurvive : ∀ n : ℕ, ∀ a ∈ pref, a ∉ stageList (encode x) (S₀ + n) := by
        intro n
        induction n with
        | zero =>
          intro a ha
          have ha' : a ∈ missingPrefix (stageList (encode x) S₀) k := List.mem_of_mem_take ha
          simpa using (mem_missingPrefix.1 ha').2
        | succ n ih =>
          intro a ha
          change a ∉ bif act (encode x) (S₀ + n) then
            nthNotIn (stageList (encode x) (S₀ + n)) (S₀ + n).unpair.1 ::
              stageList (encode x) (S₀ + n)
            else stageList (encode x) (S₀ + n)
          cases hact : act (encode x) (S₀ + n)
          · exact ih a ha
          · intro hcons
            rcases List.mem_cons.1 hcons with rfl | hprev
            · exact nthNotIn_notMem_take_missingPrefix
                (hstage_mono (encode x) (Nat.le_add_right S₀ n))
                (hquiet (S₀ + n) (Nat.le_add_right S₀ n) hact) ha
            · exact ih a ha hprev
      refine ⟨pref.toFinset, by rw [List.toFinset_card_of_nodup hpref_nodup, hpref_len], ?_⟩
      intro a ha
      rw [Finset.mem_coe, List.mem_toFinset] at ha
      rintro ⟨s, hs⟩
      by_cases hle : s ≤ S₀
      · exact hsurvive 0 a ha (hstage_mono (encode x) hle a hs)
      · have : S₀ + (s - S₀) = s := by omega
        exact hsurvive (s - S₀) a ha (this.symm ▸ hs)
    obtain ⟨F, hFcard, hFsub⟩ := hex_card (hcof.toFinset.card + 1)
    have hle : F.card ≤ hcof.toFinset.card :=
      Finset.card_le_card fun a ha ↦ hcof.mem_toFinset.2 (hFsub ha)
    omega

/-- Every `Σ⁰₃(Z)` predicate reduces many-one to `cofiniteDomain Z`. -/
theorem manyOneReducible_cofiniteDomain (hp : IsSigma Z 3 p) :
    ManyOneReducible p (· ∈ cofiniteDomain Z) :=
  (oneOneReducible_cofiniteDomain hp).to_many_one

/-- Many-one reducibility to `cofiniteDomain Z` characterizes `Σ⁰₃(Z)`. -/
theorem isSigma_three_iff_manyOneReducible_cofiniteDomain :
    IsSigma Z 3 p ↔ ManyOneReducible p (· ∈ cofiniteDomain Z) := by
  refine ⟨manyOneReducible_cofiniteDomain, ?_⟩
  rintro ⟨f, hf, hpf⟩
  exact (isSigma_three_cofiniteDomain.preimage hf.computableIn).of_eq fun x ↦ (hpf x).symm

/-- One-one reducibility to `cofiniteDomain Z` characterizes `Σ⁰₃(Z)`. -/
theorem isSigma_three_iff_oneOneReducible_cofiniteDomain :
    IsSigma Z 3 p ↔ OneOneReducible p (· ∈ cofiniteDomain Z) :=
  ⟨oneOneReducible_cofiniteDomain,
    fun h ↦ isSigma_three_iff_manyOneReducible_cofiniteDomain.2 h.to_many_one⟩

/-! ### Exactness and strictness in the arithmetical hierarchy -/

/-- `cofiniteDomain Z` does not belong to `Π⁰₃(Z)`. -/
theorem not_isPi_three_cofiniteDomain : ¬IsPi Z 3 (· ∈ cofiniteDomain Z) :=
  not_isPi_of_manyOneHard_sigma (n := 2) fun _ hq ↦ manyOneReducible_cofiniteDomain hq

/-- `cofiniteDomain Z` does not belong to `Σ⁰₂(Z)`. -/
theorem not_isSigma_two_cofiniteDomain : ¬IsSigma Z 2 (· ∈ cofiniteDomain Z) :=
  fun h ↦ not_isPi_three_cofiniteDomain h.pi_succ

/-- `cofiniteDomain Z` does not belong to `Δ⁰₃(Z)`. -/
theorem not_isDelta_three_cofiniteDomain : ¬IsDelta Z 3 (· ∈ cofiniteDomain Z) :=
  fun h ↦ not_isPi_three_cofiniteDomain (isDelta_iff.1 h).2

/-! ### Ordinary partial recursive codes at the empty oracle -/

/-- Every unrelativized `Σ⁰₃` predicate reduces one-one to the cofinite-domain predicate on
ordinary `Nat.Partrec.Code` programs. -/
theorem oneOneReducible_cofinite_dom_eval (hp : IsSigma ∅ 3 p) :
    OneOneReducible p (fun c : Nat.Partrec.Code ↦ {x | (c.eval x).Dom}ᶜ.Finite) := by
  classical
  obtain ⟨f, hf, hinj, hiff⟩ := oneOneReducible_cofiniteDomain hp
  -- Translate single-oracle code `ofNat Code (f x)` at empty oracle `∅` to an ordinary
  -- `Nat.Partrec.Code` via a uniform single-oracle interpreter at `∅`.
  have hdom_re : REPred (fun a : ℕ × ℕ ↦ (Code.eval (∅ : Set ℕ).oracle (ofNat Code a.1) a.2).Dom)
    := by
    have hsig : IsSigma ∅ 1 (fun a : ℕ × ℕ ↦
        (Code.eval (∅ : Set ℕ).oracle (ofNat Code a.1) a.2).Dom) := by
      refine ((isSigma_one_dom_eval Code.universal).preimage
        Primrec₂.natPair.computableIn).of_eq fun a ↦ ?_
      rw [(∅ : Set ℕ).oracle_eq_indicator, Code.eval_universal]
    exact isSigma_one_empty_iff_rePred.1 hsig
  obtain ⟨u, hu⟩ := Nat.Partrec.Code.exists_code.1 hdom_re
  let g : α → Nat.Partrec.Code := fun x ↦ u.curry (f x)
  have hg : Computable g :=
    Nat.Partrec.Code.primrec₂_curry.to_comp.comp (Computable.const u) hf
  refine ⟨g, hg, fun x₁ x₂ hEq ↦ hinj (Nat.Partrec.Code.curry_inj hEq).2, fun x ↦ ?_⟩
  rw [hiff x]
  dsimp only
  rw [mem_cofiniteDomain]
  have hset : {y : ℕ | ((g x).eval y).Dom} =
      {y : ℕ | (Code.eval (∅ : Set ℕ).oracle (ofNat Code (f x)) y).Dom} := by
    ext y
    simp only [g, Nat.Partrec.Code.eval_curry, Set.mem_ofPred_eq]
    have huy := congrFun hu (encode (f x, y))
    rw [encodek, encode_prod_val, encode_nat, encode_nat] at huy
    simp [huy, Part.assert]
  rw [hset]

/-- The cofinite-domain predicate on ordinary `Nat.Partrec.Code` programs is one-one equivalent
to `cofiniteDomain ∅`. -/
theorem oneOneEquiv_cofinite_dom_eval_cofiniteDomain_empty :
    OneOneEquiv (fun c : Nat.Partrec.Code ↦ {x | (c.eval x).Dom}ᶜ.Finite)
      (· ∈ cofiniteDomain ∅) :=
  ⟨⟨fun c ↦ encode c.toSingleOracleCode,
    (Primrec.encode.comp Nat.Partrec.Code.primrec_toSingleOracleCode).to_comp,
    encode_injective.comp Nat.Partrec.Code.toSingleOracleCode_injective,
    fun c ↦ (encode_toSingleOracleCode_mem_cofiniteDomain_iff ∅ c).symm⟩,
    oneOneReducible_cofinite_dom_eval isSigma_three_cofiniteDomain⟩

/-- Unrelativized `Σ⁰₃` predicates are characterized by many-one reducibility to the
cofinite-domain predicate on ordinary `Nat.Partrec.Code` programs. -/
theorem isSigma_three_empty_iff_manyOneReducible_cofinite_dom_eval :
    IsSigma ∅ 3 p ↔
      ManyOneReducible p (fun c : Nat.Partrec.Code ↦ {x | (c.eval x).Dom}ᶜ.Finite) :=
  ⟨fun hp ↦ (oneOneReducible_cofinite_dom_eval hp).to_many_one,
    fun h ↦ isSigma_three_iff_manyOneReducible_cofiniteDomain.2
      (h.trans oneOneEquiv_cofinite_dom_eval_cofiniteDomain_empty.1.to_many_one)⟩

end PaperLib.Computability
