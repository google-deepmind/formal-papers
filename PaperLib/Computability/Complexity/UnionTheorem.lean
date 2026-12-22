module

public import PaperLib.Computability.Complexity.BlumMeasure
public import PaperLib.Computability.Complexity.WordBlumMeasure

import Mathlib.Algebra.Order.SuccPred.PartialSups
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.SuccPred.Nat
import TauCeti.Computability.Partrec.List
import TauCeti.Computability.RE

/-!
# The Monotone and Simultaneous McCreight–Meyer Union Theorems

This module proves the McCreight–Meyer Union Theorem, its non-decreasing refinement (McCreight and
Meyer 1969, Theorem 5.5 and Remark 5.13), and the simultaneous non-decreasing union theorem for
finite collections of Blum complexity measures, both for natural-number Blum measures
(`PaperLib.Computability.IsBlumMeasure`) and for word-level Blum measures
(`PaperLib.Computability.WordBlumMeasure`) over finite alphabets, under standard Lean axioms.

The monotonicity refinement proceeds through a general computable tail-minimum construction: given
a total computable bound `t₀ : ℕ → ℕ` minorized pointwise by a total computable, non-decreasing,
unbounded function `b : ℕ → ℕ`, the tail minimum `t(n) = min_{m ≥ n} t₀(m)` truncates at the least
`M` satisfying `t₀(n) ≤ b(M)`, yielding a total computable non-decreasing bound `t ≤ t₀` that still
dominates almost everywhere every non-decreasing function dominated almost everywhere by `t₀`.

## Main results

- `PaperLib.Computability.exists_computable_monotone_tailMin`: computable non-decreasing tail
  minimum `t(n) = min_{m ≥ n} t₀(m)` preserving almost-everywhere lower bounds by non-decreasing
  functions.
- `PaperLib.Computability.exists_computable_diagonal_union_bound`,
  `PaperLib.Computability.exists_computable_monotone_diagonal_union_bound`: abstract computable and
  non-decreasing McCreight–Meyer diagonal union bounds for any countable family of computable
  antitone-threshold violation predicates.
- `PaperLib.Computability.blumMeasure_union_theorem_monotone`,
  `PaperLib.Computability.blumMeasure_finite_union_theorem_monotone`: non-decreasing single-measure
  and finite-family McCreight–Meyer Union Theorems for `PaperLib.Computability.IsBlumMeasure`.
- `PaperLib.Computability.WordBlumMeasure.union_theorem`,
  `PaperLib.Computability.WordBlumMeasure.union_theorem_monotone`,
  `PaperLib.Computability.WordBlumMeasure.finite_union_theorem_monotone`,
  `PaperLib.Computability.WordBlumMeasure.finite_langClass_union_theorem_monotone`: standard,
  non-decreasing, and simultaneous finite-family McCreight–Meyer Union Theorems for
  `WordBlumMeasure` complexity and language classes.

## References

- M. Blum, *A machine-independent theory of the complexity of recursive functions*, J. ACM **14**
  (1967), no. 2, 322–336, `doi:10.1145/321386.321395`.
- E. M. McCreight and A. R. Meyer, *Classes of computable functions defined by bounds on
  computation: Preliminary report*, Proc. 1st Annual ACM Symposium on Theory of Computing
  (STOC '69), 1969, pp. 79–88, `doi:10.1145/800169.805423`.
- P. Odifreddi, *Classical Recursion Theory, Volume II*, Studies in Logic and the Foundations of
  Mathematics **143**, North-Holland, Amsterdam, 1999, Theorem VII.3.7, `ISBN 978-0-444-50205-6`.
- D. Kozen, *Theory of Computation*, Springer-Verlag, London, 2006, Theorem J.3,
  `ISBN 978-1-84628-297-3`.
-/

public section

namespace PaperLib.Computability

open Filter

/-! ### Computable non-decreasing tail minimum and finite pointwise minimum -/

private lemma foldr_min_le_init (l : List ℕ) (a : ℕ) : l.foldr min a ≤ a := by
  induction l with
  | nil => exact le_rfl
  | cons x xs ih => exact (min_le_right x _).trans ih

private lemma foldr_min_le_of_mem {l : List ℕ} {x : ℕ} (hx : x ∈ l) (a : ℕ) :
    l.foldr min a ≤ x := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact min_le_left x _
    · exact (min_le_right y _).trans (ih hmem)

private lemma foldr_min_eq_init_or_mem (l : List ℕ) (a : ℕ) :
    l.foldr min a = a ∨ l.foldr min a ∈ l := by
  induction l with
  | nil => exact Or.inl rfl
  | cons y ys ih =>
    change min y (ys.foldr min a) = a ∨ min y (ys.foldr min a) ∈ y :: ys
    rcases le_total y (ys.foldr min a) with hle | hle
    · rw [min_eq_left hle]
      exact Or.inr List.mem_cons_self
    · rw [min_eq_right hle]
      rcases ih with h0 | hm
      · exact Or.inl h0
      · exact Or.inr (List.mem_cons_of_mem y hm)

/-- **Computable non-decreasing tail minimum.** If `t₀ : ℕ → ℕ` is total computable and pointwise
minorized by a total computable, non-decreasing, unbounded function `b : ℕ → ℕ`, then the tail
minimum `t(n) = min_{m ≥ n} t₀(m)` is total computable, non-decreasing, satisfies `t(n) ≤ t₀(n)`
for all `n`, and preserves every almost-everywhere lower bound `f ≤ᶠ[atTop] t₀` for non-decreasing
functions `f : ℕ → ℕ`. -/
theorem exists_computable_monotone_tailMin {t₀ b : ℕ → ℕ}
    (ht₀ : Computable t₀) (hb : Computable b) (hb_mono : Monotone b)
    (hb_unbdd : ∀ B : ℕ, ∃ m : ℕ, B ≤ b m) (hbt : ∀ m : ℕ, b m ≤ t₀ m) :
    ∃ t : ℕ → ℕ,
      Computable t ∧
      Monotone t ∧
      (∀ n : ℕ, t n ≤ t₀ n) ∧
      (∀ n : ℕ, ∃ m ≥ n, t n = t₀ m) ∧
      ∀ f : ℕ → ℕ, Monotone f → f ≤ᶠ[atTop] t₀ → f ≤ᶠ[atTop] t := by
  have hdom : ∀ n : ℕ, (Nat.rfind fun m ↦ Part.some (decide (t₀ n ≤ b m))).Dom := fun n ↦ by
    obtain ⟨m, hm⟩ := hb_unbdd (t₀ n)
    obtain ⟨k, hk, -⟩ :=
      Nat.rfind_min' (p := fun m ↦ decide (t₀ n ≤ b m)) (m := m) (decide_eq_true hm)
    exact Part.dom_iff_mem.mpr ⟨k, hk⟩
  let cutoff : ℕ → ℕ := fun n ↦ (Nat.rfind fun m ↦ Part.some (decide (t₀ n ≤ b m))).get (hdom n)
  have hcutoff_spec : ∀ n : ℕ, t₀ n ≤ b (cutoff n) := fun n ↦ by
    have hmem := Part.get_mem (hdom n)
    exact of_decide_eq_true (Part.mem_some_iff.mp (Nat.mem_rfind.mp hmem).1).symm
  have hcutoff_comp : Computable cutoff := by
    have hp : Partrec₂ fun n m : ℕ ↦ Part.some (decide (t₀ n ≤ b m)) :=
      Computable.partrec (Primrec.nat_le.decide.to_comp.comp
        (ht₀.comp Computable.fst) (hb.comp Computable.snd))
    exact (Partrec.rfind hp).of_eq_tot fun n ↦ Part.get_mem (hdom n)
  let window : ℕ → List ℕ := fun n ↦ List.range' n (cutoff n + 1 - n)
  have hwindow_comp : Computable window := by
    have hlen : Computable fun n : ℕ ↦ cutoff n + 1 - n :=
      Primrec.nat_sub.to_comp.comp (Computable.succ.comp hcutoff_comp) Computable.id
    have hrange : Primrec₂ fun s k : ℕ ↦ List.range' s k :=
      (Primrec.list_map (Primrec.list_range.comp Primrec.snd)
        (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).of_eq
        fun ⟨s, k⟩ ↦ by simp [List.range'_eq_map_range]
    exact hrange.to_comp.comp Computable.id hlen
  let t : ℕ → ℕ := fun n ↦ ((window n).map t₀).foldr min (t₀ n)
  have hfold_prim : Primrec₂ fun (l : List ℕ) (init : ℕ) ↦ l.foldr min init :=
    (Primrec.list_foldr Primrec.fst Primrec.snd
      (Primrec.nat_min.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd)).to₂).to₂
  have ht_comp : Computable t :=
    hfold_prim.to_comp.comp
      (Computable.list_map hwindow_comp (ht₀.comp Computable.snd).to₂)
      ht₀
  have ht_le_all : ∀ {n m : ℕ}, n ≤ m → t n ≤ t₀ m := by
    intro n m hnm
    rcases le_or_gt m (cutoff n) with hmc | hmc
    · have hmem : m ∈ window n := List.mem_range'_1.mpr ⟨hnm, by omega⟩
      exact foldr_min_le_of_mem (List.mem_map.mpr ⟨m, hmem, rfl⟩) (t₀ n)
    · calc
        t n ≤ t₀ n := foldr_min_le_init _ _
        _ ≤ b (cutoff n) := hcutoff_spec n
        _ ≤ b m := hb_mono hmc.le
        _ ≤ t₀ m := hbt m
  have ht_attains : ∀ n : ℕ, ∃ m ≥ n, t n = t₀ m := by
    intro n
    rcases foldr_min_eq_init_or_mem ((window n).map t₀) (t₀ n) with h0 | hm
    · exact ⟨n, le_rfl, h0⟩
    · obtain ⟨m, hmwin, hval⟩ := List.mem_map.mp hm
      exact ⟨m, (List.mem_range'_1.mp hmwin).1, hval.symm⟩
  have ht_mono : Monotone t := by
    intro n₁ n₂ h12
    obtain ⟨m, hm, hval⟩ := ht_attains n₂
    rw [hval]
    exact ht_le_all (h12.trans hm)
  refine ⟨t, ht_comp, ht_mono, fun n ↦ ht_le_all le_rfl, ht_attains, fun f hf hft ↦ ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hft
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨m, hnm, hval⟩ := ht_attains n
  rw [hval]
  exact (hf hnm).trans (hN m (hn.trans hnm))

/-- **Pointwise minimum of a finite family of computable non-decreasing bounds.** Given a baseline
function `tBase : ℕ → ℕ` and a finite family `ts : Fin ℓ → ℕ → ℕ` of total computable,
non-decreasing functions each dominating a family `F`, their pointwise minimum (taking `tBase` when
`ℓ = 0`) is total computable, non-decreasing, bounded above by every `ts i`, and still dominates
every member of `F` almost everywhere. -/
theorem exists_computable_fin_min {ι : Type*} {ℓ : ℕ} {F : ι → ℕ → ℕ}
    {tBase : ℕ → ℕ} (hBase_comp : Computable tBase) (hBase_mono : Monotone tBase)
    (hBase_dom : ∀ j : ι, F j ≤ᶠ[atTop] tBase)
    {ts : Fin ℓ → ℕ → ℕ} (hts_comp : ∀ i : Fin ℓ, Computable (ts i))
    (hts_mono : ∀ i : Fin ℓ, Monotone (ts i))
    (hts_dom : ∀ (i : Fin ℓ) (j : ι), F j ≤ᶠ[atTop] ts i) :
    ∃ t : ℕ → ℕ,
      Computable t ∧
      Monotone t ∧
      (∀ j : ι, F j ≤ᶠ[atTop] t) ∧
      (∀ i : Fin ℓ, ∀ n : ℕ, t n ≤ ts i n) := by
  induction ℓ with
  | zero =>
    exact ⟨tBase, hBase_comp, hBase_mono, hBase_dom, fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    rcases m with _ | m'
    · refine ⟨ts 0, hts_comp 0, hts_mono 0, hts_dom 0, fun i n ↦ ?_⟩
      rw [Fin.eq_zero i]
    · obtain ⟨t', ht'_comp, ht'_mono, ht'_dom, ht'_le⟩ :=
        ih (fun i ↦ hts_comp i.succ) (fun i ↦ hts_mono i.succ) (fun i ↦ hts_dom i.succ)
      refine ⟨fun n ↦ min (ts 0 n) (t' n),
        Primrec.nat_min.to_comp.comp (hts_comp 0) ht'_comp,
        fun a b hab ↦ min_le_min (hts_mono 0 hab) (ht'_mono hab),
        fun j ↦ (hts_dom 0 j).and (ht'_dom j) |>.mono fun _ ⟨h1, h2⟩ ↦ le_min h1 h2,
        fun i n ↦ ?_⟩
      refine Fin.cases (min_le_left _ _) (fun k ↦ (min_le_right _ _).trans (ht'_le k n)) i

/-! ### Partial-suprema regularization of almost-everywhere monotone sequences -/

private lemma computable₂_partialSups {F : ℕ → ℕ → ℕ} (hF : Computable₂ F) :
    Computable₂ fun i n : ℕ ↦ partialSups (fun k ↦ F k n) i := by
  refine (Computable.nat_rec (f := fun p : ℕ × ℕ ↦ p.1) (g := fun p ↦ F 0 p.2)
    (h := fun p q ↦ max q.2 (F (q.1 + 1) p.2)) Computable.fst
    (hF.comp (Computable.const 0) Computable.snd)
    (Primrec.nat_max.to_comp.comp (Computable.snd.comp Computable.snd)
      (hF.comp (Computable.succ.comp (Computable.fst.comp Computable.snd))
        (Computable.snd.comp Computable.fst))).to₂).of_eq fun ⟨i, n⟩ ↦ ?_
  induction i with
  | zero => exact (partialSups_zero _).symm
  | succ i ih =>
    dsimp only at ih ⊢
    rw [partialSups_add_one (ι := ℕ), ← ih]

private lemma partialSups_eventuallyEq_of_eventually_le {F : ℕ → ℕ → ℕ}
    (hF : ∀ ⦃i j : ℕ⦄, i ≤ j → F i ≤ᶠ[atTop] F j) (i : ℕ) :
    (fun n ↦ partialSups (fun k ↦ F k n) i) =ᶠ[atTop] F i := by
  have hall : ∀ᶠ n in atTop, ∀ k ∈ Finset.range (i + 1), F k n ≤ F i n :=
    (Filter.eventually_all_finset (Finset.range (i + 1))).mpr fun k hk ↦
      hF (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  refine hall.mono fun n hn ↦ le_antisymm ?_ (le_partialSups (fun k ↦ F k n) i)
  exact partialSups_le (fun k ↦ F k n) i _ fun k hk ↦ hn k (Finset.mem_range.mpr (by omega))

private lemma monotone_partialSups_of_monotone {F : ℕ → ℕ → ℕ}
    (hmono : ∀ i : ℕ, Monotone (F i)) (i : ℕ) :
    Monotone fun n ↦ partialSups (fun k ↦ F k n) i := by
  induction i with
  | zero =>
    intro a b hab
    simpa only [partialSups_zero] using hmono 0 hab
  | succ i ih =>
    intro a b hab
    simpa only [partialSups_add_one (ι := ℕ)] using max_le_max (ih hab) (hmono (i + 1) hab)

/-! ### Elementary finite-injury cancellation scheme -/

private def cancPick (E : ℕ → ℕ → Bool) (y : ℕ) (seen : List ℕ) : Option ℕ :=
  (List.range (y + 1)).foldl
    (fun acc p ↦ match acc with
      | some q => some q
      | none => if !(seen.any (· == p)) && E p y then some p else none)
    none

private lemma foldl_first_option (P : ℕ → Bool) (l : List ℕ) (acc : Option ℕ) :
    l.foldl
      (fun a p ↦ match a with | some q => some q | none => if P p then some p else none) acc =
    match acc with | some q => some q | none => l.find? P := by
  induction l generalizing acc with
  | nil => cases acc <;> rfl
  | cons x xs ih =>
    cases acc with
    | some q => simpa using ih (some q)
    | none =>
      simp only [List.foldl_cons, List.find?_cons]
      cases hPx : P x <;> simpa using ih _

private lemma cancPick_eq_find? (E : ℕ → ℕ → Bool) (y : ℕ) (seen : List ℕ) :
    cancPick E y seen = (List.range (y + 1)).find? fun p ↦ !(seen.any (· == p)) && E p y :=
  foldl_first_option _ _ none

private def cancState (E : ℕ → ℕ → Bool) : ℕ → Option ℕ × List ℕ
  | 0 => (none, [])
  | y + 1 =>
    let seen := (cancState E y).2
    match cancPick E y seen with
    | none => (none, seen)
    | some p => (some p, p :: seen)

private def cancRun (E : ℕ → ℕ → Bool) (y : ℕ) : Option ℕ :=
  (cancState E (y + 1)).1

private lemma mem_cancState_snd_iff (E : ℕ → ℕ → Bool) (y q : ℕ) :
    q ∈ (cancState E y).2 ↔ ∃ z < y, cancRun E z = some q := by
  induction y with
  | zero => simp [cancState]
  | succ y ih =>
    dsimp only [cancState]
    cases h : cancPick E y (cancState E y).2 with
    | none =>
      simp only [ih]
      constructor
      · rintro ⟨z, hz, hcz⟩; exact ⟨z, Nat.lt_succ_of_lt hz, hcz⟩
      · rintro ⟨z, hz, hcz⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hz with hlt | rfl
        · exact ⟨z, hlt, hcz⟩
        · simp [cancRun, cancState, h] at hcz
    | some p =>
      simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨z, hz, hcz⟩)
        · exact ⟨y, Nat.lt_succ_self y, by simp [cancRun, cancState, h]⟩
        · exact ⟨z, Nat.lt_succ_of_lt hz, hcz⟩
      · rintro ⟨z, hz, hcz⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hz with hlt | rfl
        · exact Or.inr ⟨z, hlt, hcz⟩
        · simp [cancRun, cancState, h] at hcz
          exact Or.inl hcz.symm

private lemma cancRun_spec {E : ℕ → ℕ → Bool} {y p : ℕ} (h : cancRun E y = some p) :
    p ≤ y ∧ E p y = true ∧ ∀ z < y, cancRun E z ≠ some p := by
  have hpick : cancPick E y (cancState E y).2 = some p := by
    simp only [cancRun, cancState] at h
    cases hc : cancPick E y (cancState E y).2 with
    | none => simp [hc] at h
    | some q =>
      simp only [hc] at h
      exact congrArg some (Option.some.inj h)
  rw [cancPick_eq_find?] at hpick
  have hmem : p ∈ List.range (y + 1) := List.mem_of_find?_eq_some hpick
  have hcond := List.find?_some hpick
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hcond
  refine ⟨Nat.lt_succ_iff.mp (List.mem_range.mp hmem), hcond.2, fun z hz hcz ↦ ?_⟩
  exact hcond.1 p ((mem_cancState_snd_iff E y p).mpr ⟨z, hz, hcz⟩) rfl

private lemma cancRun_inj {E : ℕ → ℕ → Bool} {y₁ y₂ p : ℕ}
    (h1 : cancRun E y₁ = some p) (h2 : cancRun E y₂ = some p) : y₁ = y₂ := by
  rcases lt_trichotomy y₁ y₂ with hlt | rfl | hgt
  · exact ((cancRun_spec h2).2.2 y₁ hlt h1).elim
  · rfl
  · exact ((cancRun_spec h1).2.2 y₂ hgt h2).elim

private lemma eventually_cancRun_ne (E : ℕ → ℕ → Bool) (P : ℕ) :
    ∀ᶠ y in atTop, ∀ p < P, cancRun E y ≠ some p := by
  classical
  let f : ℕ → ℕ := fun p ↦ if h : ∃ y, cancRun E y = some p then h.choose + 1 else 0
  refine eventually_atTop.mpr ⟨(Finset.range P).sup f, fun y hy p hp hrun ↦ ?_⟩
  have hex : ∃ z, cancRun E z = some p := ⟨y, hrun⟩
  have hcho : hex.choose = y := cancRun_inj hex.choose_spec hrun
  have hle : f p ≤ (Finset.range P).sup f := Finset.le_sup (Finset.mem_range.mpr hp)
  have hfp : f p = y + 1 := by simp [f, hex, hcho]
  omega

private lemma find?_range_le {P : ℕ → Bool} {n p q : ℕ}
    (hq : (List.range n).find? P = some q) (hp : p < n) (hPp : P p = true) : q ≤ p := by
  obtain ⟨_, as, bs, hrange, hnot⟩ := List.find?_eq_some_iff_append.mp hq
  have hlen : as.length < (List.range n).length := by
    rw [hrange]
    simp
  have hq_eq : q = as.length := by
    have hget : (List.range n)[as.length]'hlen = q := by
      simp [hrange]
    simpa [List.getElem_range] using hget.symm
  by_contra hlt
  have hp_as : p < as.length := by omega
  have hgetp : as[p]'hp_as = p := by
    have h1 : (List.range n)[p]'(by simp [hp]) =
        (as ++ q :: bs)[p]'(by rw [← hrange]; simp [hp]) := by
      simp [hrange]
    rw [List.getElem_range, List.getElem_append_left hp_as] at h1
    exact h1.symm
  have hmem : p ∈ as := hgetp ▸ List.getElem_mem hp_as
  have hfalse : P p = false := by
    simpa using hnot p hmem
  exact Bool.false_ne_true (hfalse.symm.trans hPp)

private lemma eventually_not_eligible_cancRun {E : ℕ → ℕ → Bool} {p : ℕ}
    (hnone : ∀ y : ℕ, cancRun E y ≠ some p) :
    ∀ᶠ y in atTop, E p y = false := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_cancRun_ne E p)
  refine eventually_atTop.mpr ⟨max N p, fun y hy ↦ ?_⟩
  by_contra hne
  have hE : E p y = true := Bool.eq_true_of_not_eq_false hne
  have hnotmem : p ∉ (cancState E y).2 := by
    rw [mem_cancState_snd_iff]
    rintro ⟨z, -, hcz⟩
    exact hnone z hcz
  have hP : (!((cancState E y).2.any (· == p)) && E p y) = true := by
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
    exact ⟨fun x hx hxp ↦ hnotmem (hxp ▸ hx), hE⟩
  have hfind_ne :
      (List.range (y + 1)).find? (fun q ↦ !((cancState E y).2.any (· == q)) && E q y) ≠ none := by
    intro hfn
    have hmem : p ∈ List.range (y + 1) := List.mem_range.mpr (by omega)
    have hfalse := List.find?_eq_none.mp hfn p hmem
    exact hfalse hP
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hfind_ne
  have hrun : cancRun E y = some q := by
    simp [cancRun, cancState, cancPick_eq_find?, hq]
  have hqle : q ≤ p := find?_range_le hq (by omega) hP
  rcases lt_or_eq_of_le hqle with hlt | rfl
  · exact hN y ((le_max_left N p).trans hy) q hlt hrun
  · exact hnone y hrun

private lemma computable_cancRun {E : ℕ → ℕ → Bool} (hE : Computable₂ E) :
    Computable (cancRun E) := by
  have hpick : Computable fun s : ℕ × List ℕ ↦ cancPick E s.1 s.2 := by
    have hrange : Computable fun s : ℕ × List ℕ ↦ List.range (s.1 + 1) :=
      Primrec.list_range.to_comp.comp (Computable.succ.comp Computable.fst)
    have hmem : Computable fun t : (ℕ × List ℕ) × (Option ℕ × ℕ) ↦
        t.1.2.any (· == t.2.2) :=
      (Primrec.list_any (Primrec.snd.comp Primrec.fst)
        (Primrec.beq.comp Primrec.snd
          (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).to₂).to_comp
    have hcond : Computable fun t : (ℕ × List ℕ) × (Option ℕ × ℕ) ↦
        !(t.1.2.any (· == t.2.2)) && E t.2.2 t.1.1 :=
      Primrec.and.to_comp.comp (Primrec.not.to_comp.comp hmem)
        (hE.comp (Computable.snd.comp Computable.snd) (Computable.fst.comp Computable.fst))
    have hnone : Computable fun t : (ℕ × List ℕ) × (Option ℕ × ℕ) ↦
        if !(t.1.2.any (· == t.2.2)) && E t.2.2 t.1.1 then some t.2.2 else none :=
      (Computable.cond hcond
        (Computable.option_some.comp (Computable.snd.comp Computable.snd))
        (Computable.const none)).of_eq fun t ↦ by
          cases (!(t.1.2.any (· == t.2.2)) && E t.2.2 t.1.1) <;> rfl
    have hstep : Computable₂ fun (s : ℕ × List ℕ) (ap : Option ℕ × ℕ) ↦
        match ap.1 with
        | some q => some q
        | none => if !(s.2.any (· == ap.2)) && E ap.2 s.1 then some ap.2 else none :=
      (Computable.option_casesOn (Computable.fst.comp Computable.snd) hnone
        (Computable.option_some.comp Computable.snd).to₂).of_eq fun t ↦ by
          cases h : t.2.1 <;> simp [h]
    exact Computable.list_foldl hrange (Computable.const none) hstep
  have hstate : Computable (cancState E) := by
    have hstep : Computable fun q : ℕ × (Option ℕ × List ℕ) ↦
        match cancPick E q.1 q.2.2 with
        | none => (none, q.2.2)
        | some p => (some p, p :: q.2.2) :=
      (Computable.option_casesOn
        (hpick.comp (Computable.pair Computable.fst (Computable.snd.comp Computable.snd)))
        (Computable.pair (Computable.const none) (Computable.snd.comp Computable.snd))
        (Computable.pair (Computable.option_some.comp Computable.snd)
          (Primrec.list_cons.to_comp.comp Computable.snd
            (Computable.snd.comp (Computable.snd.comp Computable.fst)))).to₂).of_eq fun q ↦ by
        cases cancPick E q.1 q.2.2 <;> rfl
    refine (Computable.nat_rec Computable.id (Computable.const (none, []))
      (hstep.comp Computable.snd).to₂).of_eq fun y ↦ ?_
    induction y with
    | zero => rfl
    | succ y ih =>
      dsimp only [id_eq] at ih ⊢
      simp only [cancState, ih]
  exact Computable.fst.comp (hstate.comp Computable.succ)

/-! ### Abstract McCreight–Meyer diagonal union bounds -/

private lemma exists_pointwise_diagonal_union_bound {H : ℕ → ℕ → ℕ}
    (hH : Computable₂ H) (hH_idx : ∀ i n : ℕ, H i n ≤ H (i + 1) n)
    {viol : ℕ → ℕ → ℕ → Bool}
    (hviol : Computable fun p : ℕ × ℕ × ℕ ↦ viol p.1 p.2.1 p.2.2) :
    ∃ t₀ : ℕ → ℕ,
      Computable t₀ ∧
      (∀ n : ℕ, H 0 n ≤ t₀ n) ∧
      (∀ i : ℕ, H i ≤ᶠ[atTop] t₀) ∧
      ∀ r : ℕ, (∀ᶠ n in atTop, viol r n (t₀ n) = false) →
        ∃ i : ℕ, ∀ᶠ n in atTop, viol r n (H i n) = false := by
  let elig : ℕ → ℕ → Bool := fun p y ↦
    decide (p.unpair.1 ≤ p.unpair.2) && viol p.unpair.1 y (H p.unpair.2 y)
  have helig : Computable₂ elig := by
    have hu : Computable fun q : ℕ × ℕ ↦ q.1.unpair :=
      Primrec.unpair.to_comp.comp Computable.fst
    have hle : Computable fun q : ℕ × ℕ ↦ decide (q.1.unpair.1 ≤ q.1.unpair.2) :=
      Primrec.nat_le.decide.to_comp.comp (Computable.fst.comp hu) (Computable.snd.comp hu)
    have harg : Computable fun q : ℕ × ℕ ↦
        (q.1.unpair.1, q.2, H q.1.unpair.2 q.2) :=
      Computable.pair (Computable.fst.comp hu)
        (Computable.pair Computable.snd (hH.comp (Computable.snd.comp hu) Computable.snd))
    have hv : Computable fun q : ℕ × ℕ ↦ viol q.1.unpair.1 q.2 (H q.1.unpair.2 q.2) :=
      Computable.of_eq (hviol.comp harg) fun _ ↦ rfl
    exact (Primrec.and.to_comp.comp hle hv).to₂
  let run : ℕ → Option ℕ := cancRun elig
  let idx : ℕ → ℕ := fun y ↦ ((run y).map fun p ↦ p.unpair.2).getD y
  have hrun_comp : Computable run := computable_cancRun helig
  have hidx_comp : Computable idx :=
    Computable.option_getD
      (Computable.option_map hrun_comp
        (Computable.snd.comp (Primrec.unpair.to_comp.comp Computable.snd)).to₂)
      Computable.id
  have hmono_idx : ∀ n : ℕ, Monotone (H · n) := fun n ↦ monotone_nat_of_le_succ (hH_idx · n)
  have hev_idx : ∀ I : ℕ, ∀ᶠ y in atTop, I ≤ idx y := fun I ↦ by
    filter_upwards [eventually_cancRun_ne elig (Nat.pair I I), eventually_ge_atTop I] with y hy hIy
    dsimp only [idx]
    cases h : run y with
    | none => exact hIy
    | some p =>
      rw [Option.map_some, Option.getD_some]
      by_contra! hlt
      have hE := (cancRun_spec h).2.1
      have hji : p.unpair.1 ≤ p.unpair.2 := of_decide_eq_true (Bool.and_eq_true_iff.mp hE).1
      refine hy p ?_ h
      rw [← Nat.pair_unpair p]
      exact (Nat.pair_lt_pair_left _ (hji.trans_lt hlt)).trans (Nat.pair_lt_pair_right _ hlt)
  let t₀ : ℕ → ℕ := fun n ↦ H (idx n) n
  refine ⟨t₀, hH.comp hidx_comp Computable.id,
    fun n ↦ hmono_idx n (Nat.zero_le _),
    fun i ↦ (hev_idx i).mono fun n hn ↦ hmono_idx n hn,
    fun r hr ↦ ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hr
  by_contra hne
  let i := r + N
  let p := Nat.pair r i
  have hup : p.unpair = (r, i) := Nat.unpair_pair r i
  have hfreq : ∃ᶠ y in atTop, viol r y (H i y) = true := by
    have hnot : ∃ᶠ y in atTop, viol r y (H i y) ≠ false :=
      Filter.not_eventually.mp fun h ↦ hne ⟨i, h⟩
    exact hnot.mono fun _ h ↦ Bool.eq_true_of_not_eq_false h
  obtain ⟨y, hy⟩ : ∃ y : ℕ, run y = some p := by
    by_contra! hnone
    obtain ⟨y, hy1, hy2⟩ := (hfreq.and_eventually (eventually_not_eligible_cancRun hnone)).exists
    have helig_true : elig p y = true := by
      simp [elig, hup, hy1, i]
    exact Bool.false_ne_true (hy2.symm.trans helig_true)
  have hNy : N ≤ y :=
    (Nat.le_add_left N r).trans ((Nat.right_le_pair r i).trans (cancRun_spec hy).1)
  have hidx_eq : idx y = i := by simp [idx, hy, hup]
  have hE := (Bool.and_eq_true_iff.mp (cancRun_spec hy).2.1).2
  rw [hup] at hE
  have hfalse : viol r y (H i y) = false := hidx_eq ▸ hN y hNy
  exact Bool.false_ne_true (hfalse.symm.trans hE)

/-- **Abstract McCreight–Meyer diagonal union bound.** For any uniformly computable,
almost-everywhere index-increasing family `F : ℕ → ℕ → ℕ` and any computable violation predicate
`viol : ℕ → ℕ → ℕ → Bool`, there exists a total computable bound `t : ℕ → ℕ` dominating every
`F i` almost everywhere such that every requirement `r` eventually free of violations at threshold
`t n` is already eventually free of violations at threshold `F i n` for some fixed `i : ℕ`. -/
theorem exists_computable_diagonal_union_bound {F : ℕ → ℕ → ℕ}
    (hF : Computable₂ F) (hF_le : ∀ ⦃i j : ℕ⦄, i ≤ j → F i ≤ᶠ[atTop] F j)
    {viol : ℕ → ℕ → ℕ → Bool}
    (hviol : Computable fun p : ℕ × ℕ × ℕ ↦ viol p.1 p.2.1 p.2.2) :
    ∃ t : ℕ → ℕ,
      Computable t ∧
      (∀ i : ℕ, F i ≤ᶠ[atTop] t) ∧
      ∀ r : ℕ, (∀ᶠ n in atTop, viol r n (t n) = false) →
        ∃ i : ℕ, ∀ᶠ n in atTop, viol r n (F i n) = false := by
  let G : ℕ → ℕ → ℕ := fun i n ↦ partialSups (fun k ↦ F k n) i
  obtain ⟨t, ht, -, hdom, hunion⟩ :=
    exists_pointwise_diagonal_union_bound (computable₂_partialSups hF)
      (fun i n ↦ partialSups_monotone (fun k ↦ F k n) (Nat.le_succ i)) hviol
  refine ⟨t, ht,
    fun i ↦ (hdom i).mono fun n hn ↦ (le_partialSups (fun k ↦ F k n) i).trans hn,
    fun r hr ↦ ?_⟩
  obtain ⟨i, hi⟩ := hunion r hr
  refine ⟨i, ?_⟩
  filter_upwards [hi, partialSups_eventuallyEq_of_eventually_le hF_le i] with n hvn heq
  exact heq ▸ hvn

/-- **Abstract non-decreasing McCreight–Meyer diagonal union bound** (McCreight and Meyer 1969,
Remark 5.13). If `F : ℕ → ℕ → ℕ` is uniformly computable, almost-everywhere increasing in its
index, pointwise non-decreasing in its argument, and contains at least one unbounded member, then
for any computable violation predicate `viol r n B` whose non-violation `viol r n B = false` is
monotone in the threshold `B`, there exists a total computable **non-decreasing** bound `t : ℕ → ℕ`
dominating every `F i` almost everywhere and satisfying the diagonal union property for all
requirements `r : ℕ`. -/
theorem exists_computable_monotone_diagonal_union_bound {F : ℕ → ℕ → ℕ}
    (hF : Computable₂ F) (hF_le : ∀ ⦃i j : ℕ⦄, i ≤ j → F i ≤ᶠ[atTop] F j)
    (hF_mono : ∀ i : ℕ, Monotone (F i))
    (hF_unbdd : ∃ i : ℕ, ∀ B : ℕ, ∃ n : ℕ, B ≤ F i n)
    {viol : ℕ → ℕ → ℕ → Bool}
    (hviol : Computable fun p : ℕ × ℕ × ℕ ↦ viol p.1 p.2.1 p.2.2)
    (hviol_mono : ∀ {r n B₁ B₂ : ℕ}, B₁ ≤ B₂ → viol r n B₁ = false → viol r n B₂ = false) :
    ∃ t : ℕ → ℕ,
      Computable t ∧
      Monotone t ∧
      (∀ i : ℕ, F i ≤ᶠ[atTop] t) ∧
      ∀ r : ℕ, (∀ᶠ n in atTop, viol r n (t n) = false) →
        ∃ i : ℕ, ∀ᶠ n in atTop, viol r n (F i n) = false := by
  obtain ⟨i₀, hi₀⟩ := hF_unbdd
  let G : ℕ → ℕ → ℕ := fun i n ↦ partialSups (fun k ↦ F k n) i
  let H : ℕ → ℕ → ℕ := fun i n ↦ G (i + i₀) n
  have hG_comp : Computable₂ G := computable₂_partialSups hF
  have hH_comp : Computable₂ H :=
    hG_comp.comp (Primrec.nat_add.to_comp.comp Computable.fst (Computable.const i₀)) Computable.snd
  have hH_idx : ∀ i n : ℕ, H i n ≤ H (i + 1) n := fun i n ↦
    partialSups_monotone (fun k ↦ F k n) (by omega)
  have hH_mono : ∀ i : ℕ, Monotone (H i) := fun i ↦
    monotone_partialSups_of_monotone hF_mono (i + i₀)
  have hH0_unbdd : ∀ B : ℕ, ∃ n : ℕ, B ≤ H 0 n := fun B ↦ by
    obtain ⟨n, hn⟩ := hi₀ B
    refine ⟨n, hn.trans ?_⟩
    simpa [H, G] using le_partialSups (fun k ↦ F k n) i₀
  obtain ⟨t₀, ht₀_comp, hH0_le, hH_dom, hunion⟩ :=
    exists_pointwise_diagonal_union_bound hH_comp hH_idx hviol
  obtain ⟨t, ht_comp, ht_mono, ht_le_t₀, -, htail_dom⟩ :=
    exists_computable_monotone_tailMin ht₀_comp
      (hH_comp.comp (Computable.const 0) Computable.id)
      (hH_mono 0) hH0_unbdd hH0_le
  refine ⟨t, ht_comp, ht_mono, fun i ↦ ?_, fun r hr ↦ ?_⟩
  · have hFi : F i ≤ᶠ[atTop] H i := Eventually.of_forall fun n ↦
      (le_partialSups (fun k ↦ F k n) i).trans
        (partialSups_monotone (fun k ↦ F k n) (Nat.le_add_right i i₀))
    exact hFi.trans (htail_dom (H i) (hH_mono i) (hH_dom i))
  · obtain ⟨i, hi⟩ := hunion r (hr.mono fun n hvn ↦ hviol_mono (ht_le_t₀ n) hvn)
    refine ⟨i + i₀, ?_⟩
    filter_upwards [hi, partialSups_eventuallyEq_of_eventually_le hF_le (i + i₀)] with n hvn heq
    exact heq ▸ hvn

/-! ### Monotone and finite-family Union Theorems for `IsBlumMeasure` -/

/-- **Non-decreasing McCreight–Meyer Union Theorem** for `PaperLib.Computability.IsBlumMeasure`
(McCreight and Meyer 1969, Theorem 5.5 and Remark 5.13). -/
theorem blumMeasure_union_theorem_monotone (Φ : Nat.Partrec.Code → ℕ →. ℕ) [IsBlumMeasure Φ]
    {F : ℕ → ℕ → ℕ}
    (hF : Computable₂ F) (hF_le : ∀ ⦃i j : ℕ⦄, i ≤ j → F i ≤ᶠ[atTop] F j)
    (hF_mono : ∀ i : ℕ, Monotone (F i))
    (hF_unbdd : ∃ i : ℕ, ∀ B : ℕ, ∃ n : ℕ, B ≤ F i n) :
    ∃ t : ℕ → ℕ,
      Computable t ∧
      Monotone t ∧
      (∀ i : ℕ, F i ≤ᶠ[atTop] t) ∧
      complexityClass Φ t = ⋃ i : ℕ, complexityClass Φ (F i) := by
  classical
  have hle : Computable fun q : (Nat.Partrec.Code × ℕ) × ℕ ↦
      decide (∃ m ≤ q.2, m ∈ Φ q.1.1 q.1.2) :=
    (IsBlumMeasure.computablePred_le Φ).decide
  let b : ℕ × ℕ × ℕ → Bool := fun p ↦
    !decide (∃ m ≤ p.2.2, m ∈ Φ (Denumerable.ofNat Nat.Partrec.Code p.1) p.2.1)
  have hb_comp : Computable b :=
    (Primrec.not.to_comp.comp <| hle.comp <|
      Computable.pair
        (Computable.pair
          ((Computable.ofNat Nat.Partrec.Code).comp Computable.fst)
          (Computable.fst.comp Computable.snd))
        (Computable.snd.comp Computable.snd)).of_eq fun _ ↦ rfl
  have hb_false : ∀ (r n B : ℕ),
      b (r, n, B) = false ↔
        ∃ m ≤ B, m ∈ Φ (Denumerable.ofNat Nat.Partrec.Code r) n := fun r n B ↦ by
    simp [b]
  obtain ⟨t, ht_comp, ht_mono, ht_dom, hunion⟩ :=
    exists_computable_monotone_diagonal_union_bound hF hF_le hF_mono hF_unbdd
      (viol := fun r n B ↦ b (r, n, B)) hb_comp
      (fun {r n B₁ B₂} hB hv ↦ by
        obtain ⟨m, hle, hm⟩ := (hb_false r n B₁).mp hv
        exact (hb_false r n B₂).mpr ⟨m, hle.trans hB, hm⟩)
  refine ⟨t, ht_comp, ht_mono, ht_dom,
    Set.Subset.antisymm ?_
      (Set.iUnion_subset fun i ↦ complexityClass_mono_ae (eventually_atTop.mp (ht_dom i)))⟩
  intro g hg
  obtain ⟨c, hcg, hrun⟩ := mem_complexityClass_iff.mp hg
  obtain ⟨hdom, hev⟩ := runsWithinAE_iff_eventually.mp hrun
  have hcost : ∀ᶠ n in atTop, b (Encodable.encode c, n, t n) = false := by
    refine hev.mono fun n hn ↦ (hb_false (Encodable.encode c) n (t n)).mpr ?_
    rwa [Denumerable.ofNat_encode]
  obtain ⟨i, hi⟩ := hunion (Encodable.encode c) hcost
  refine Set.mem_iUnion.mpr ⟨i, mem_complexityClass_iff.mpr
    ⟨c, hcg, runsWithinAE_iff_eventually.mpr ⟨hdom, hi.mono fun n hn ↦ ?_⟩⟩⟩
  have hex := (hb_false (Encodable.encode c) n (F i n)).mp hn
  rwa [Denumerable.ofNat_encode] at hex

/-- **Simultaneous non-decreasing McCreight–Meyer Union Theorem** for a finite family
`Φ : Fin ℓ → Nat.Partrec.Code → ℕ →. ℕ` of Blum complexity measures. -/
theorem blumMeasure_finite_union_theorem_monotone {ℓ : ℕ}
    (Φ : Fin ℓ → Nat.Partrec.Code → ℕ →. ℕ) [∀ i, IsBlumMeasure (Φ i)]
    {F : ℕ → ℕ → ℕ}
    (hF : Computable₂ F) (hF_le : ∀ ⦃i j : ℕ⦄, i ≤ j → F i ≤ᶠ[atTop] F j)
    (hF_mono : ∀ i : ℕ, Monotone (F i))
    (hF_unbdd : ∃ i : ℕ, ∀ B : ℕ, ∃ n : ℕ, B ≤ F i n) :
    ∃ t : ℕ → ℕ,
      Computable t ∧
      Monotone t ∧
      (∀ j : ℕ, F j ≤ᶠ[atTop] t) ∧
      ∀ i : Fin ℓ, complexityClass (Φ i) t = ⋃ j : ℕ, complexityClass (Φ i) (F j) := by
  obtain ⟨tBase, hBase_comp, hBase_mono, hBase_dom, -⟩ :=
    exists_computable_monotone_diagonal_union_bound hF hF_le hF_mono hF_unbdd
      (viol := fun _ _ _ ↦ false) (Computable.const false) (fun _ h ↦ h)
  have hsingle := fun i : Fin ℓ ↦
    blumMeasure_union_theorem_monotone (Φ i) hF hF_le hF_mono hF_unbdd
  choose ts hts_comp hts_mono hts_dom hts_eq using hsingle
  obtain ⟨t, ht_comp, ht_mono, ht_dom, ht_le⟩ :=
    exists_computable_fin_min hBase_comp hBase_mono hBase_dom hts_comp hts_mono hts_dom
  refine ⟨t, ht_comp, ht_mono, ht_dom, fun i ↦ Set.Subset.antisymm ?_
    (Set.iUnion_subset fun j ↦ complexityClass_mono_ae (eventually_atTop.mp (ht_dom j)))⟩
  rw [← hts_eq i]
  exact complexityClass_mono (ht_le i)

/-! ### Standard, monotone, and finite-family Union Theorems for `WordBlumMeasure` -/

section WordEnumeration

private noncomputable def wordsOfLength (α : Type*) [Fintype α] : ℕ → List (List α)
  | 0 => [[]]
  | n + 1 => (Finset.univ : Finset α).toList.flatMap fun a ↦ (wordsOfLength α n).map (a :: ·)

private lemma mem_wordsOfLength_iff (α : Type*) [Fintype α] {n : ℕ} {x : List α} :
    x ∈ wordsOfLength α n ↔ x.length = n := by
  induction n generalizing x with
  | zero =>
    simp [wordsOfLength, List.length_eq_zero_iff]
  | succ n ih =>
    rcases x with _ | ⟨a, xs⟩
    · simp [wordsOfLength]
    · simp [wordsOfLength, Finset.mem_univ, ih]

private lemma computable_wordsOfLength (α : Type*) [Fintype α] [Primcodable α] :
    Computable (wordsOfLength α) := by
  let step : List (List α) → List (List α) := fun ws ↦
    (Finset.univ : Finset α).toList.foldr (fun a acc ↦ ws.map (a :: ·) ++ acc) []
  have hmap : Primrec₂ fun (ws : List (List α)) (a : α) ↦ ws.map (a :: ·) :=
    Primrec.list_map Primrec.fst
      (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
  have hstep : Primrec step :=
    Primrec.list_foldr (Primrec.const (Finset.univ : Finset α).toList) (Primrec.const [])
      (Primrec.list_append.comp
        (hmap.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)).to₂
  refine (Primrec.nat_iterate Primrec.id (Primrec.const [[]])
    (hstep.comp Primrec.snd).to₂).to_comp.of_eq fun n ↦ ?_
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [id_eq] at ih ⊢
    rw [Function.iterate_succ_apply', ih]
    have hflat : ∀ (l : List α) (ws : List (List α)),
        l.foldr (fun a acc ↦ ws.map (a :: ·) ++ acc) [] = l.flatMap fun a ↦ ws.map (a :: ·) := by
      intro l ws
      induction l with
      | nil => rfl
      | cons a as iha => simp [List.flatMap_cons, iha]
    exact hflat (Finset.univ : Finset α).toList (wordsOfLength α n)

private lemma exists_wordViol (α : Type*) [Finite α] [Primcodable α]
    {φ : AcceptableNumbering α} (Φ : WordBlumMeasure φ) :
    ∃ viol : ℕ → ℕ → ℕ → Bool,
      Computable (fun p : ℕ × ℕ × ℕ ↦ viol p.1 p.2.1 p.2.2) ∧
      ∀ (e n B : ℕ),
        viol e n B = false ↔ ∀ x : List α, x.length = n → ∃ m ∈ Φ.cost e x, m ≤ B := by
  cases nonempty_fintype α
  classical
  let ok : ℕ × List α × ℕ → Bool := fun p ↦ decide (∃ m ∈ Φ.cost p.1 p.2.1, m ≤ p.2.2)
  have hok : Computable ok := Φ.computablePred_cost_le.decide
  let viol : ℕ → ℕ → ℕ → Bool := fun e n B ↦
    ((wordsOfLength α n).map fun x ↦ !ok (e, x, B)).foldr (· || ·) false
  have hor : Primrec fun l : List Bool ↦ l.foldr (· || ·) false :=
    Primrec.list_foldr Primrec.id (Primrec.const false)
      (Primrec.or.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  have hviol_comp : Computable fun p : ℕ × ℕ × ℕ ↦ viol p.1 p.2.1 p.2.2 := by
    have hws : Computable fun p : ℕ × ℕ × ℕ ↦ wordsOfLength α p.2.1 :=
      (computable_wordsOfLength α).comp (Computable.fst.comp Computable.snd)
    have hnot : Computable₂ fun (p : ℕ × ℕ × ℕ) (x : List α) ↦ !ok (p.1, x, p.2.2) :=
      (Primrec.not.to_comp.comp (hok.comp (Computable.pair
        (Computable.fst.comp Computable.fst)
        (Computable.pair Computable.snd
          (Computable.snd.comp (Computable.snd.comp Computable.fst)))))).to₂
    exact hor.to_comp.comp (Computable.list_map hws hnot)
  have hfold_false : ∀ (l : List (List α)) (e B : ℕ),
      (l.map fun x ↦ !ok (e, x, B)).foldr (· || ·) false = false ↔
        ∀ x ∈ l, ok (e, x, B) = true := by
    intro l e B
    induction l with
    | nil => simp
    | cons x xs ih => simp [ih]
  refine ⟨viol, hviol_comp, fun e n B ↦ ?_⟩
  rw [hfold_false]
  constructor
  · intro h x hx
    exact of_decide_eq_true (h x ((mem_wordsOfLength_iff α).mpr hx))
  · intro h x hx
    exact decide_eq_true (h x ((mem_wordsOfLength_iff α).mp hx))

end WordEnumeration

namespace WordBlumMeasure

variable {α : Type*} [Finite α] [Primcodable α] {φ : AcceptableNumbering α}
  (Φ : WordBlumMeasure φ)

/-- **Standard McCreight–Meyer Union Theorem** (McCreight and Meyer 1969, Theorem 5.5; Kozen 2006,
Theorem J.3) for a word-level Blum complexity measure `Φ` over a finite alphabet `α` and a
uniformly computable, almost-everywhere index-increasing family `F : ℕ → ℕ → ℕ`. -/
theorem union_theorem {F : ℕ → ℕ → ℕ}
    (hF : Computable₂ F) (hF_le : ∀ ⦃i j : ℕ⦄, i ≤ j → F i ≤ᶠ[atTop] F j) :
    ∃ t : ℕ → ℕ,
      Computable t ∧
      (∀ i : ℕ, F i ≤ᶠ[atTop] t) ∧
      Φ.complexityClass t = ⋃ i : ℕ, Φ.complexityClass (F i) := by
  obtain ⟨viol, hviol_comp, hviol_iff⟩ := exists_wordViol α Φ
  obtain ⟨t, ht_comp, ht_dom, hunion⟩ :=
    exists_computable_diagonal_union_bound hF hF_le hviol_comp
  refine ⟨t, ht_comp, ht_dom,
    Set.Subset.antisymm ?_ (Set.iUnion_subset fun i ↦ Φ.complexityClass_mono (ht_dom i))⟩
  intro g hg
  obtain ⟨e, rfl, hev⟩ := Φ.mem_complexityClass_iff.mp hg
  have hlen : ∀ᶠ n in atTop, viol e n (t n) = false :=
    (eventually_atTop_forall_length_of_cofinite hev).mono fun n hn ↦
      (hviol_iff e n (t n)).mpr fun x hx ↦ hx ▸ hn x hx
  obtain ⟨i, hi⟩ := hunion e hlen
  refine Set.mem_iUnion.mpr ⟨i, Φ.mem_complexityClass_iff.mpr ⟨e, rfl, ?_⟩⟩
  exact (eventually_cofinite_of_eventually_atTop_length (α := α) hi).mono fun x hx ↦
    (hviol_iff e x.length (F i x.length)).mp hx x rfl

/-- **Non-decreasing McCreight–Meyer Union Theorem** (McCreight and Meyer 1969, Theorem 5.5 and
Remark 5.13) for a word-level Blum complexity measure `Φ` over a finite alphabet `α`: when every
`F i` is non-decreasing and some `F i` is unbounded, the union bound `t` can be chosen
non-decreasing as well as total computable. The pointwise index conclusion holds for arbitrary
(possibly partial) programs `e : ℕ`. -/
theorem exists_monotone_union_bound {F : ℕ → ℕ → ℕ}
    (hF : Computable₂ F) (hF_le : ∀ ⦃i j : ℕ⦄, i ≤ j → F i ≤ᶠ[atTop] F j)
    (hF_mono : ∀ i : ℕ, Monotone (F i))
    (hF_unbdd : ∃ i : ℕ, ∀ B : ℕ, ∃ n : ℕ, B ≤ F i n) :
    ∃ t : ℕ → ℕ,
      Computable t ∧
      Monotone t ∧
      (∀ i : ℕ, F i ≤ᶠ[atTop] t) ∧
      ∀ e : ℕ, (∀ᶠ x : List α in cofinite, ∃ m ∈ Φ.cost e x, m ≤ t x.length) →
        ∃ i : ℕ, ∀ᶠ x : List α in cofinite, ∃ m ∈ Φ.cost e x, m ≤ F i x.length := by
  obtain ⟨viol, hviol_comp, hviol_iff⟩ := exists_wordViol α Φ
  obtain ⟨t, ht_comp, ht_mono, ht_dom, hunion⟩ :=
    exists_computable_monotone_diagonal_union_bound hF hF_le hF_mono hF_unbdd hviol_comp
      (fun {e n B₁ B₂} hB hv ↦ (hviol_iff e n B₂).mpr fun x hx ↦ by
        obtain ⟨m, hm, hle⟩ := (hviol_iff e n B₁).mp hv x hx
        exact ⟨m, hm, hle.trans hB⟩)
  refine ⟨t, ht_comp, ht_mono, ht_dom, fun e hev ↦ ?_⟩
  have hlen : ∀ᶠ n in atTop, viol e n (t n) = false :=
    (eventually_atTop_forall_length_of_cofinite hev).mono fun n hn ↦
      (hviol_iff e n (t n)).mpr fun x hx ↦ hx ▸ hn x hx
  obtain ⟨i, hi⟩ := hunion e hlen
  refine ⟨i, (eventually_cofinite_of_eventually_atTop_length (α := α) hi).mono fun x hx ↦
    (hviol_iff e x.length (F i x.length)).mp hx x rfl⟩

/-- **Non-decreasing McCreight–Meyer Union Theorem** at the level of Blum function classes
`Φ.complexityClass`. -/
theorem union_theorem_monotone {F : ℕ → ℕ → ℕ}
    (hF : Computable₂ F) (hF_le : ∀ ⦃i j : ℕ⦄, i ≤ j → F i ≤ᶠ[atTop] F j)
    (hF_mono : ∀ i : ℕ, Monotone (F i))
    (hF_unbdd : ∃ i : ℕ, ∀ B : ℕ, ∃ n : ℕ, B ≤ F i n) :
    ∃ t : ℕ → ℕ,
      Computable t ∧
      Monotone t ∧
      (∀ i : ℕ, F i ≤ᶠ[atTop] t) ∧
      Φ.complexityClass t = ⋃ i : ℕ, Φ.complexityClass (F i) := by
  obtain ⟨t, ht_comp, ht_mono, ht_dom, hunion⟩ :=
    Φ.exists_monotone_union_bound hF hF_le hF_mono hF_unbdd
  refine ⟨t, ht_comp, ht_mono, ht_dom,
    Set.Subset.antisymm ?_ (Set.iUnion_subset fun i ↦ Φ.complexityClass_mono (ht_dom i))⟩
  intro g hg
  obtain ⟨e, rfl, hev⟩ := Φ.mem_complexityClass_iff.mp hg
  obtain ⟨i, hi⟩ := hunion e hev
  exact Set.mem_iUnion.mpr ⟨i, Φ.mem_complexityClass_iff.mpr ⟨e, rfl, hi⟩⟩

/-- **Simultaneous non-decreasing McCreight–Meyer Union Theorem** for any finite collection of
word-level Blum complexity measures `Φ : (i : Fin ℓ) → WordBlumMeasure (φ i)` (even over distinct
acceptable word numberings `φ i` and distinct finite alphabets `α i`). -/
theorem finite_union_theorem_monotone {ℓ : ℕ}
    {αs : Fin ℓ → Type*} [∀ i, Finite (αs i)] [∀ i, Primcodable (αs i)]
    {φs : (i : Fin ℓ) → AcceptableNumbering (αs i)}
    (Φs : (i : Fin ℓ) → WordBlumMeasure (φs i))
    {F : ℕ → ℕ → ℕ}
    (hF : Computable₂ F) (hF_le : ∀ ⦃i j : ℕ⦄, i ≤ j → F i ≤ᶠ[atTop] F j)
    (hF_mono : ∀ i : ℕ, Monotone (F i))
    (hF_unbdd : ∃ i : ℕ, ∀ B : ℕ, ∃ n : ℕ, B ≤ F i n) :
    ∃ t : ℕ → ℕ,
      Computable t ∧
      Monotone t ∧
      (∀ j : ℕ, F j ≤ᶠ[atTop] t) ∧
      ∀ i : Fin ℓ, (Φs i).complexityClass t = ⋃ j : ℕ, (Φs i).complexityClass (F j) := by
  obtain ⟨tBase, hBase_comp, hBase_mono, hBase_dom, -⟩ :=
    exists_computable_monotone_diagonal_union_bound hF hF_le hF_mono hF_unbdd
      (viol := fun _ _ _ ↦ false) (Computable.const false) (fun _ h ↦ h)
  have hsingle := fun i : Fin ℓ ↦ (Φs i).union_theorem_monotone hF hF_le hF_mono hF_unbdd
  choose ts hts_comp hts_mono hts_dom hts_eq using hsingle
  obtain ⟨t, ht_comp, ht_mono, ht_dom, ht_le⟩ :=
    exists_computable_fin_min hBase_comp hBase_mono hBase_dom hts_comp hts_mono hts_dom
  refine ⟨t, ht_comp, ht_mono, ht_dom, fun i ↦ Set.Subset.antisymm ?_
    (Set.iUnion_subset fun j ↦ (Φs i).complexityClass_mono (ht_dom j))⟩
  rw [← hts_eq i]
  exact (Φs i).complexityClass_mono_of_le (ht_le i)

/-- **Simultaneous non-decreasing McCreight–Meyer Union Theorem** for the Blum language complexity
classes `(Φs i).langClass s₀ s₁` of a finite collection of Blum measures over a finite alphabet
`α`. -/
theorem finite_langClass_union_theorem_monotone {ℓ : ℕ} (s₀ s₁ : α)
    {φs : Fin ℓ → AcceptableNumbering α}
    (Φs : (i : Fin ℓ) → WordBlumMeasure (φs i))
    {F : ℕ → ℕ → ℕ}
    (hF : Computable₂ F) (hF_le : ∀ ⦃i j : ℕ⦄, i ≤ j → F i ≤ᶠ[atTop] F j)
    (hF_mono : ∀ i : ℕ, Monotone (F i))
    (hF_unbdd : ∃ i : ℕ, ∀ B : ℕ, ∃ n : ℕ, B ≤ F i n) :
    ∃ t : ℕ → ℕ,
      Computable t ∧
      Monotone t ∧
      (∀ j : ℕ, F j ≤ᶠ[atTop] t) ∧
      ∀ i : Fin ℓ, (Φs i).langClass s₀ s₁ t = ⋃ j : ℕ, (Φs i).langClass s₀ s₁ (F j) := by
  obtain ⟨t, ht_comp, ht_mono, ht_dom, heq⟩ :=
    finite_union_theorem_monotone Φs hF hF_le hF_mono hF_unbdd
  exact ⟨t, ht_comp, ht_mono, ht_dom, fun i ↦
    (Φs i).langClass_eq_iUnion_of_complexityClass_eq (heq i)⟩

end WordBlumMeasure

end PaperLib.Computability
