module

public import PaperLib.Computability.Circuit.RandomRestriction
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Håstad's multi-switching lemma for families of bounded-width DNFs

This module formalizes Håstad's multi-switching lemma for families of bounded-width DNFs via
greedy whole-term common partial decision trees and an injective Razborov-style multi-round
encoding, together with the resulting expected binomial moment bound for the common partial tree
depth under `p`-random restrictions.

## Main definitions

* `PaperLib.Computability.commonPartialTree`: greedy whole-term common partial decision tree for a
  family of DNFs at depth threshold `q ≥ 1`.

## Main results

* `PaperLib.Computability.ptreeValid_commonPartialTree`: every leaf of `commonPartialTree` reduces
  every DNF in the family to canonical path length `< q`.
* `PaperLib.Computability.depth_commonPartialTree_le_card_free`: depth of `commonPartialTree` is at
  most `#ρ.free`.
* `PaperLib.Computability.sum_randomRestrictionWeight_commonPartialTree_depth_ge_le`: Håstad's
  multi-switching tail bound `Pr_{ρ ~ R_p}[depth(T(ρ)) ≥ s] ≤ 2 · 2^{-s}` at `p = 1 / (256 * w)`.
* `PaperLib.Computability.sum_randomRestrictionWeight_choose_commonPartialTree_depth_le`: expected
  binomial moment `E_{ρ ~ R_p}[C(depth(T(ρ)), j)] ≤ (3 * q)^j`.

## References

* J. Håstad, *On the correlation of parity and small-depth circuits*, SIAM Journal on Computing
  43(5), 2014, 1699–1708, doi:10.1137/120897432.
* A. Tal, *Tight Bounds on the Fourier Spectrum of AC⁰*, Proceedings of the 32nd Computational
  Complexity Conference (CCC 2017), LIPIcs 79, 2017, doi:10.4230/LIPIcs.CCC.2017.15.
-/

public section

noncomputable section

open Finset PaperLib.BooleanFunction
open scoped BigOperators

namespace PaperLib.Computability

section MultiSwitching

private lemma mem_free_iff {ι : Type*} [Fintype ι] {ρ : PartialAssignment ι} {i : ι} :
    i ∈ ρ.free ↔ ρ i = none := by simp [PartialAssignment.free]

private lemma assign_of_mem {ι : Type*} [DecidableEq ι] {ρ : PartialAssignment ι} {S : Finset ι}
    {i : ι} (hi : i ∈ S) (x : ι → Bool) : ρ.assign S x i = some (x i) := by
  simp [PartialAssignment.assign, hi]

private lemma assign_of_notMem {ι : Type*} [DecidableEq ι] {ρ : PartialAssignment ι} {S : Finset ι}
    {i : ι} (hi : i ∉ S) (x : ι → Bool) : ρ.assign S x i = ρ i := by
  simp [PartialAssignment.assign, hi]

private def paUnassign {ι : Type*} [DecidableEq ι] (ρ : PartialAssignment ι) (S : Finset ι) :
    PartialAssignment ι := fun i ↦ if i ∈ S then none else ρ i

private lemma paUnassign_of_mem {ι : Type*} [DecidableEq ι] {ρ : PartialAssignment ι}
    {S : Finset ι} {i : ι} (hi : i ∈ S) : paUnassign ρ S i = none := by simp [paUnassign, hi]

private lemma paUnassign_of_notMem {ι : Type*} [DecidableEq ι] {ρ : PartialAssignment ι}
    {S : Finset ι} {i : ι} (hi : i ∉ S) : paUnassign ρ S i = ρ i := by simp [paUnassign, hi]

private lemma extends_refl {ι : Type*} (ρ : PartialAssignment ι) : ρ.Extends ρ := fun _ _ h ↦ h

private lemma extends_trans {ι : Type*} {ρ₁ ρ₂ ρ₃ : PartialAssignment ι}
    (h₁ : ρ₁.Extends ρ₂) (h₂ : ρ₂.Extends ρ₃) : ρ₁.Extends ρ₃ :=
  fun i b h ↦ h₁ i b (h₂ i b h)

private lemma extends_assign {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : PartialAssignment ι}
    {S : Finset ι} (hS : S ⊆ ρ.free) (x : ι → Bool) : (ρ.assign S x).Extends ρ := fun i b hi ↦ by
  have hni : i ∉ S := fun h ↦ by have := mem_free_iff.mp (hS h); rw [hi] at this; cases this
  rw [assign_of_notMem hni, hi]

private def termSatisfying {ι : Type*} [DecidableEq ι] (t : Term ι) (v : ι) : Bool :=
  (t.lookup v).getD false

private lemma mem_freeVars_iff {ι : Type*} {t : Term ι} {ρ : PartialAssignment ι} {v : ι} :
    v ∈ t.freeVars ρ ↔ ∃ b, (v, b) ∈ t ∧ ρ v = none := by
  simp [Term.freeVars]

private lemma term_falsified_iff {ι : Type*} {t : Term ι} {ρ : PartialAssignment ι} :
    t.falsified ρ = true ↔ ∃ l ∈ t, ρ l.1 = some (!l.2) := by
  simp [Term.falsified]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Algebraic weight-ratio identity for shifting `#ρ.free = ℓ` to `ℓ - s`. -/
private lemma weight_ratio_mul {p q c : ℝ} (hq : 0 < q) {s ℓ m : ℕ}
    (hsℓ : s ≤ ℓ) (hℓm : ℓ ≤ m) :
    c ^ s * (p ^ ℓ * q ^ (m - ℓ)) = (p / q * c) ^ s * (p ^ (ℓ - s) * q ^ (m - (ℓ - s))) := by
  have hp : p ^ ℓ = p ^ s * p ^ (ℓ - s) := by rw [← pow_add, Nat.add_sub_cancel' hsℓ]
  have hq' : q ^ (m - (ℓ - s)) = q ^ s * q ^ (m - ℓ) := by
    rw [← pow_add]; congr 1; omega
  rw [hp, hq', mul_pow, div_pow]
  field_simp [hq.ne']

/-! ### Greedy whole-term common partial decision tree and multi-round encoding -/

/-- One round of whole-term queries of `F` along `y` from `ρ`, continuing until at least `q`
variables have been queried (or `F` becomes constant). -/
private def roundVars (F : DNF ι) (q : ℕ) (ρ : PartialAssignment ι) (y : ι → Bool) : List ι :=
  if q = 0 then []
  else if h : F.queried ρ = [] then []
  else
    have := DNF.card_free_assign_lt h y
    F.queried ρ ++ roundVars F (q - (F.queried ρ).length) (ρ.assign (F.queried ρ).toFinset y) y
termination_by #ρ.free
decreasing_by exact this

private lemma roundVars_zero (F : DNF ι) (ρ : PartialAssignment ι) (y : ι → Bool) :
    roundVars F 0 ρ y = [] := by
  rw [roundVars, ite_eq_left rfl]

private lemma roundVars_of_queried_eq_nil {F : DNF ι} {ρ : PartialAssignment ι}
    (h : F.queried ρ = []) (q : ℕ) (y : ι → Bool) : roundVars F q ρ y = [] := by
  rw [roundVars]
  split_ifs <;> rfl

private lemma roundVars_step {F : DNF ι} {q : ℕ} (hq : q ≠ 0) {ρ : PartialAssignment ι}
    (h : F.queried ρ ≠ []) (y : ι → Bool) :
    roundVars F q ρ y =
      F.queried ρ ++
        roundVars F (q - (F.queried ρ).length) (ρ.assign (F.queried ρ).toFinset y) y := by
  rw [roundVars, ite_eq_right hq, dite_eq_right h]

private lemma toFinset_roundVars_subset_free (F : DNF ι) (q : ℕ) (ρ : PartialAssignment ι)
    (y : ι → Bool) : (roundVars F q ρ y).toFinset ⊆ ρ.free := by
  by_cases hq : q = 0
  · rw [hq, roundVars_zero]; simp
  by_cases h : F.queried ρ = []
  · rw [roundVars_of_queried_eq_nil h]; simp
  rw [roundVars_step hq h, List.toFinset_append]
  refine union_subset DNF.toFinset_queried_subset_free ?_
  have hrec := toFinset_roundVars_subset_free F (q - (F.queried ρ).length)
    (ρ.assign (F.queried ρ).toFinset y) y
  rw [PartialAssignment.free_assign] at hrec
  exact hrec.trans sdiff_subset
termination_by #ρ.free
decreasing_by exact DNF.card_free_assign_lt h y

private lemma roundVars_nodup {F : DNF ι} (hnd : ∀ t ∈ F, (t.map Prod.fst).Nodup)
    (q : ℕ) (ρ : PartialAssignment ι) (y : ι → Bool) : (roundVars F q ρ y).Nodup := by
  by_cases hq : q = 0
  · rw [hq, roundVars_zero]; simp
  by_cases h : F.queried ρ = []
  · rw [roundVars_of_queried_eq_nil h]; simp
  rw [roundVars_step hq h, List.nodup_append]
  have hndq : (F.queried ρ).Nodup := by
    unfold DNF.queried
    cases ht : F.firstTerm ρ with
    | none => simp
    | some t =>
      simpa [Term.freeVars] using
        ((List.filter_sublist (l := t)).map Prod.fst).nodup (hnd t (List.mem_of_find?_eq_some ht))
  refine ⟨hndq, roundVars_nodup hnd _ _ y, fun a ha b hb hab ↦ ?_⟩
  subst hab
  have hmem := toFinset_roundVars_subset_free F (q - (F.queried ρ).length)
    (ρ.assign (F.queried ρ).toFinset y) y (List.mem_toFinset.2 hb)
  rw [PartialAssignment.free_assign, mem_sdiff] at hmem
  exact hmem.2 (List.mem_toFinset.2 ha)
termination_by #ρ.free
decreasing_by exact DNF.card_free_assign_lt h y

private lemma length_roundVars_ge {F : DNF ι} {q : ℕ} {ρ : PartialAssignment ι} {y : ι → Bool}
    (h : q ≤ F.pathLength ρ y) : q ≤ (roundVars F q ρ y).length := by
  by_cases hq : q = 0
  · omega
  by_cases hnil : F.queried ρ = []
  · rw [DNF.pathLength_of_queried_eq_nil hnil] at h; omega
  rw [DNF.pathLength_of_queried_ne_nil hnil] at h
  rw [roundVars_step hq hnil, List.length_append]
  have hrec := length_roundVars_ge (F := F) (q := q - (F.queried ρ).length)
    (ρ := ρ.assign (F.queried ρ).toFinset y) (y := y) (by omega)
  omega
termination_by #ρ.free
decreasing_by exact DNF.card_free_assign_lt hnil y

private lemma card_free_assign_roundVars_lt {F : DNF ι} {q : ℕ} (hq : 1 ≤ q)
    {ρ : PartialAssignment ι} {y : ι → Bool} (h : q ≤ F.pathLength ρ y) (a : ι → Bool) :
    #(ρ.assign (roundVars F q ρ y).toFinset a).free < #ρ.free := by
  have hlen : 1 ≤ (roundVars F q ρ y).length := hq.trans (length_roundVars_ge h)
  have hne : roundVars F q ρ y ≠ [] := fun hn ↦ by simp [hn] at hlen
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hne
  rw [PartialAssignment.free_assign]
  exact card_lt_card (sdiff_ssubset (toFinset_roundVars_subset_free F q ρ y)
    ⟨v, List.mem_toFinset.2 hv⟩)

/-- Branch sequentially on a list of variables `W`, passing the updated partial assignment to
`cont` at each leaf. -/
private def graftPartial :
    List ι → (PartialAssignment ι → DecisionTree ι Unit) → PartialAssignment ι →
      DecisionTree ι Unit
  | [], cont, ρ => cont ρ
  | v :: vs, cont, ρ =>
    .node v (graftPartial vs cont (Function.update ρ v (some false)))
      (graftPartial vs cont (Function.update ρ v (some true)))

omit [Fintype ι] in
private lemma assign_empty (ρ : PartialAssignment ι) (a : ι → Bool) :
    ρ.assign ∅ a = ρ := by
  funext i; simp [PartialAssignment.assign]

private lemma ptreeValid_graftPartial {P : PartialAssignment ι → Prop}
    {W : List ι} (hnd : W.Nodup) {ρ : PartialAssignment ι} (hsub : W.toFinset ⊆ ρ.free)
    {cont : PartialAssignment ι → DecisionTree ι Unit}
    (hcont : ∀ a : ι → Bool, PTreeValid P (cont (ρ.assign W.toFinset a)) (ρ.assign W.toFinset a)) :
    PTreeValid P (graftPartial W cont ρ) ρ := by
  induction W generalizing ρ with
  | nil =>
    simpa [graftPartial, assign_empty] using hcont (fun _ ↦ false)
  | cons v vs ih =>
    obtain ⟨hv_not, hvs_nd⟩ := List.nodup_cons.1 hnd
    have hv_free : ρ v = none :=
      mem_free_iff.1 (hsub (List.mem_toFinset.2 List.mem_cons_self))
    have hsub_upd (b : Bool) :
        vs.toFinset ⊆ PartialAssignment.free (Function.update ρ v (some b)) := by
      intro w hw
      have hw_ne : w ≠ v := fun h ↦ hv_not (h ▸ List.mem_toFinset.1 hw)
      have hw_free : ρ w = none := mem_free_iff.1
        (hsub (List.mem_toFinset.2 (List.mem_cons_of_mem v (List.mem_toFinset.1 hw))))
      exact mem_free_iff.2 (by simp [hw_ne, hw_free])
    have hass (b : Bool) (a : ι → Bool) :
        PartialAssignment.assign (Function.update ρ v (some b)) vs.toFinset a =
          ρ.assign (v :: vs).toFinset (Function.update a v b) := by
      funext i
      by_cases hiv : i = v
      · subst hiv
        have hivs : i ∉ vs.toFinset := by simpa using hv_not
        rw [assign_of_notMem hivs,
          assign_of_mem (List.mem_toFinset.2 List.mem_cons_self)]
        simp
      · by_cases hivs : i ∈ vs.toFinset
        · rw [assign_of_mem hivs,
            assign_of_mem
              (List.mem_toFinset.2 (List.mem_cons_of_mem v (List.mem_toFinset.1 hivs)))]
          simp [hiv]
        · have hi_all : i ∉ (v :: vs).toFinset := by simp [hiv, List.mem_toFinset.not.1 hivs]
          rw [assign_of_notMem hivs, assign_of_notMem hi_all]
          simp [hiv]
    refine ⟨hv_free, ?_, ?_⟩
    · refine ih hvs_nd (hsub_upd false) fun a ↦ ?_
      rw [hass false a]; exact hcont (Function.update a v false)
    · refine ih hvs_nd (hsub_upd true) fun a ↦ ?_
      rw [hass true a]; exact hcont (Function.update a v true)

omit [Fintype ι] in
private lemma exists_branch_of_le_depth_graftPartial {W : List ι} (hnd : W.Nodup)
    {ρ : PartialAssignment ι} {cont : PartialAssignment ι → DecisionTree ι Unit}
    {s : ℕ} (hs : s ≤ (graftPartial W cont ρ).depth) :
    ∃ a : ι → Bool, s - W.length ≤ (cont (ρ.assign W.toFinset a)).depth := by
  induction W generalizing ρ s with
  | nil =>
    exact ⟨fun _ ↦ false, by simpa [graftPartial, assign_empty] using hs⟩
  | cons v vs ih =>
    obtain ⟨hv_not, hvs_nd⟩ := List.nodup_cons.1 hnd
    simp only [graftPartial, DecisionTree.depth] at hs
    have hbranch : ∃ b : Bool,
        s - 1 ≤ (graftPartial vs cont (Function.update ρ v (some b))).depth := by
      rcases le_total
        (graftPartial vs cont (Function.update ρ v (some false))).depth
        (graftPartial vs cont (Function.update ρ v (some true))).depth with hle | hle
      · exact ⟨true, by rw [max_eq_right hle] at hs; omega⟩
      · exact ⟨false, by rw [max_eq_left hle] at hs; omega⟩
    obtain ⟨b, hb⟩ := hbranch
    obtain ⟨a, ha⟩ := ih hvs_nd hb
    refine ⟨Function.update a v b, ?_⟩
    have hass : PartialAssignment.assign (Function.update ρ v (some b)) vs.toFinset a =
        ρ.assign (v :: vs).toFinset (Function.update a v b) := by
      funext i
      by_cases hiv : i = v
      · subst hiv; have hivs : i ∉ vs.toFinset := by simpa using hv_not
        rw [assign_of_notMem hivs,
          assign_of_mem (List.mem_toFinset.2 List.mem_cons_self)]
        simp
      · by_cases hivs : i ∈ vs.toFinset
        · rw [assign_of_mem hivs,
            assign_of_mem
              (List.mem_toFinset.2 (List.mem_cons_of_mem v (List.mem_toFinset.1 hivs)))]
          simp [hiv]
        · have hi_all : i ∉ (v :: vs).toFinset := by simp [hiv, List.mem_toFinset.not.1 hivs]
          rw [assign_of_notMem hivs, assign_of_notMem hi_all]
          simp [hiv]
    rw [← hass]
    simpa [List.length_cons, Nat.sub_sub, Nat.add_comm] using ha

/-- Greedy whole-term **common partial decision tree** for a family `ℱ : Fin m → DNF ι` at depth
threshold `q ≥ 1`. At every leaf `ρ'`, every `ℱ r` has canonical path lengths `< q`. -/
def commonPartialTree {m : ℕ} (ℱ : Fin m → DNF ι) (q : ℕ)
    (ρ : PartialAssignment ι) : DecisionTree ι Unit :=
  @dite _ (∃ r : Fin m, ∃ y : ι → Bool, q ≤ (ℱ r).pathLength ρ y) (Classical.propDecidable _)
    (fun h ↦
      let r := Classical.choose h
      let y := Classical.choose (Classical.choose_spec h)
      let W := roundVars (ℱ r) q ρ y
      graftPartial W (fun σ ↦
        if _hlt : #σ.free < #ρ.free then commonPartialTree ℱ q σ else .leaf ()) ρ)
    (fun _ ↦ .leaf ())
termination_by #ρ.free

theorem ptreeValid_commonPartialTree {m : ℕ} {ℱ : Fin m → DNF ι}
    (hnd : ∀ r, ∀ t ∈ ℱ r, (t.map Prod.fst).Nodup) {q : ℕ} (hq : 1 ≤ q)
    (ρ : PartialAssignment ι) :
    PTreeValid (fun ρ' ↦ ∀ r y, (ℱ r).pathLength ρ' y < q) (commonPartialTree ℱ q ρ) ρ := by
  classical
  rw [commonPartialTree]
  split_ifs with h
  · let r := Classical.choose h
    let y := Classical.choose (Classical.choose_spec h)
    have hry : q ≤ (ℱ r).pathLength ρ y := Classical.choose_spec (Classical.choose_spec h)
    refine ptreeValid_graftPartial (roundVars_nodup (hnd r) q ρ y)
      (toFinset_roundVars_subset_free (ℱ r) q ρ y) fun a ↦ ?_
    have hlt := card_free_assign_roundVars_lt hq hry a
    rw [dite_eq_left hlt]
    exact ptreeValid_commonPartialTree hnd hq _
  · push Not at h
    exact h
termination_by #ρ.free
decreasing_by exact hlt

/-- Depth of `commonPartialTree ℱ q ρ` is at most `#ρ.free`. -/
theorem depth_commonPartialTree_le_card_free {m : ℕ} {ℱ : Fin m → DNF ι}
    (hnd : ∀ r, ∀ t ∈ ℱ r, (t.map Prod.fst).Nodup) {q : ℕ} (hq : 1 ≤ q)
    (ρ : PartialAssignment ι) :
    (commonPartialTree ℱ q ρ).depth ≤ #ρ.free := by
  classical
  rw [commonPartialTree]
  split_ifs with h
  · let r := Classical.choose h
    let y := Classical.choose (Classical.choose_spec h)
    have hry : q ≤ (ℱ r).pathLength ρ y := Classical.choose_spec (Classical.choose_spec h)
    set W := roundVars (ℱ r) q ρ y
    have hndW : W.Nodup := roundVars_nodup (hnd r) q ρ y
    have hsubW : W.toFinset ⊆ ρ.free := toFinset_roundVars_subset_free (ℱ r) q ρ y
    have hlenW : W.length = #W.toFinset := (List.toFinset_card_of_nodup hndW).symm
    have hleW : W.length ≤ #ρ.free := hlenW ▸ card_le_card hsubW
    have hstep : ∀ (L : List ι) (hLnd : L.Nodup) (σ : PartialAssignment ι)
      (hLsub : L.toFinset ⊆ σ.free)
        (cont : PartialAssignment ι → DecisionTree ι Unit) (d : ℕ),
        (∀ a : ι → Bool, (cont (σ.assign L.toFinset a)).depth ≤ d) →
        (graftPartial L cont σ).depth ≤ L.length + d := by
      intro L
      induction L with
      | nil =>
        intro _ σ _ cont d hd
        simpa [graftPartial, assign_empty] using hd (fun _ ↦ false)
      | cons v vs ih =>
        intro hLnd σ hLsub cont d hd
        obtain ⟨hv_not, hvs_nd⟩ := List.nodup_cons.1 hLnd
        simp only [graftPartial, DecisionTree.depth, List.length_cons]
        have hsub_upd (b : Bool) :
            vs.toFinset ⊆ PartialAssignment.free (Function.update σ v (some b)) := by
          intro u hu
          have huv : u ≠ v := fun h' ↦ hv_not (h' ▸ List.mem_toFinset.1 hu)
          have huf : σ u = none := mem_free_iff.1
            (hLsub (List.mem_toFinset.2 (List.mem_cons_of_mem v (List.mem_toFinset.1 hu))))
          exact mem_free_iff.2 (by simp [huv, huf])
        have hass (b : Bool) (a : ι → Bool) :
            PartialAssignment.assign (Function.update σ v (some b)) vs.toFinset a =
              σ.assign (v :: vs).toFinset (Function.update a v b) := by
          funext i
          by_cases hiv : i = v
          · subst hiv; have hivs : i ∉ vs.toFinset := by simpa using hv_not
            rw [assign_of_notMem hivs,
              assign_of_mem (List.mem_toFinset.2 List.mem_cons_self)]
            simp
          · by_cases hivs : i ∈ vs.toFinset
            · rw [assign_of_mem hivs,
                assign_of_mem
                  (List.mem_toFinset.2 (List.mem_cons_of_mem v (List.mem_toFinset.1 hivs)))]
              simp [hiv]
            · have hi_all : i ∉ (v :: vs).toFinset := by simp [hiv, List.mem_toFinset.not.1 hivs]
              rw [assign_of_notMem hivs,
                assign_of_notMem hi_all]
              simp [hiv]
        have h0 := ih hvs_nd (Function.update σ v (some false)) (hsub_upd false) cont d
          (fun a ↦ by rw [hass false a]; exact hd (Function.update a v false))
        have h1 := ih hvs_nd (Function.update σ v (some true)) (hsub_upd true) cont d
          (fun a ↦ by rw [hass true a]; exact hd (Function.update a v true))
        omega
    refine (hstep W hndW ρ hsubW _ (#ρ.free - W.length) fun a ↦ ?_).trans (by omega)
    have hlt := card_free_assign_roundVars_lt hq hry a
    rw [dite_eq_left hlt]
    refine (depth_commonPartialTree_le_card_free hnd hq _).trans_eq ?_
    rw [PartialAssignment.free_assign, card_sdiff_of_subset hsubW, ← hlenW]
  · simp [DecisionTree.depth]
termination_by #ρ.free
decreasing_by exact hlt

/-- One-round code letter: `(position in term, y-value, end-of-term flag, branch a-value)`. -/
private abbrev MLetter := ℕ × Bool × Bool × Bool

private def stageCodeA (t : Term ι) (y a : ι → Bool) : List ι → List MLetter
  | [] => []
  | v :: W => ((t.map Prod.fst).idxOf v, y v, W.isEmpty, a v) :: stageCodeA t y a W

omit [Fintype ι] in
private lemma length_stageCodeA (t : Term ι) (y a : ι → Bool) (W : List ι) :
    (stageCodeA t y a W).length = W.length := by
  induction W <;> simp_all [stageCodeA]

omit [Fintype ι] in
private lemma fst_lt_of_mem_stageCodeA {t : Term ι} {y a : ι → Bool} {W : List ι}
    (hW : ∀ v ∈ W, v ∈ t.map Prod.fst) {e : MLetter} (he : e ∈ stageCodeA t y a W) :
    e.1 < t.length := by
  induction W with
  | nil => simp [stageCodeA] at he
  | cons v W ih =>
    rcases List.mem_cons.1 he with rfl | he
    · simpa using List.idxOf_lt_length_iff.2 (hW v List.mem_cons_self)
    · exact ih (fun w hw ↦ hW w (List.mem_cons_of_mem _ hw)) he

omit [Fintype ι] in
private lemma satisfying_of_mem {t : Term ι} (hndt : (t.map Prod.fst).Nodup) {l : Literal ι}
    (hl : l ∈ t) : (termSatisfying t) l.1 = l.2 := by
  induction t with
  | nil => simp at hl
  | cons u ts ih =>
    obtain ⟨w, c⟩ := u
    obtain ⟨hwt, hts⟩ := List.nodup_cons.1 hndt
    rcases List.mem_cons.1 hl with rfl | hl'
    · simp [termSatisfying]
    · simpa [termSatisfying, List.lookup_cons, beq_eq_false_iff_ne.2 fun h ↦
        hwt (List.mem_map.2 ⟨l, hl', h⟩)] using ih hts hl'

omit [Fintype ι] in
private lemma firstTerm_eq_of_extends_of_sat {F : DNF ι} (hnd : ∀ t ∈ F, (t.map Prod.fst).Nodup)
    {ρ θ : PartialAssignment ι} {t : Term ι} (ht : F.firstTerm ρ = some t)
    (hext : θ.Extends ρ) (hsat : ∀ v ∈ F.queried ρ, θ v = some ((termSatisfying t) v)) :
    F.firstTerm θ = some t := by
  rw [DNF.firstTerm, List.find?_eq_some_iff_append] at ht ⊢
  obtain ⟨hnotf, as, bs, rfl, has⟩ := ht
  have ht_mem : t ∈ as ++ t :: bs := by simp
  refine ⟨?_, as, bs, rfl, fun a ha ↦ ?_⟩
  · rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, term_falsified_iff]
    rintro ⟨l, hl, hθl⟩
    cases hρl : ρ l.1 with
    | none =>
      have hv : l.1 ∈ DNF.queried (as ++ t :: bs) ρ := by
        have hft : DNF.firstTerm (as ++ t :: bs) ρ = some t := by
          rw [DNF.firstTerm, List.find?_eq_some_iff_append]
          exact ⟨hnotf, as, bs, rfl, has⟩
        simp only [DNF.queried, hft]
        exact mem_freeVars_iff.2 ⟨l.2, hl, hρl⟩
      have htsat : termSatisfying t l.1 = l.2 := satisfying_of_mem (hnd t ht_mem) hl
      rw [hsat l.1 hv, htsat] at hθl
      simp at hθl
    | some c =>
      have hc : c = !l.2 := by
        have h1 := hext l.1 c hρl
        rw [hθl] at h1
        exact Option.some.inj h1.symm
      have hfals : t.falsified ρ = true := term_falsified_iff.mpr ⟨l, hl, hc ▸ hρl⟩
      simp [hfals] at hnotf
  · have haρ : a.falsified ρ = true := by simpa using has a ha
    obtain ⟨l, hl, hρl⟩ := term_falsified_iff.mp haρ
    have haθ : a.falsified θ = true := term_falsified_iff.mpr ⟨l, hl, hext l.1 (!l.2) hρl⟩
    simp [haθ]

private def encodeRound (F : DNF ι) (q : ℕ) (ρ : PartialAssignment ι) (y a : ι → Bool)
    (θ_tail : PartialAssignment ι) : PartialAssignment ι × List MLetter :=
  if q = 0 then (θ_tail, [])
  else if h : F.queried ρ = [] then (θ_tail, [])
  else
    have := DNF.card_free_assign_lt h y
    let V := F.queried ρ
    let t := (F.firstTerm ρ).getD []
    let recRes := encodeRound F (q - V.length) (ρ.assign V.toFinset y) y a θ_tail
    (recRes.1.assign V.toFinset (termSatisfying t), stageCodeA t y a V ++ recRes.2)
termination_by #ρ.free
decreasing_by exact this

private def decodeRoundAux (F : DNF ι) :
    Option (Term ι) → PartialAssignment ι → (ι → Bool) → Finset ι → List MLetter →
      PartialAssignment ι × Finset ι
  | _, θ, aMap, Q, [] => (θ.assign Q aMap, Q)
  | cur, θ, aMap, Q, (j, yb, e, ab) :: c =>
    let t := cur.getD ((F.firstTerm θ).getD [])
    match (t.map Prod.fst)[j]? with
    | none => (θ, Q)
    | some v =>
      decodeRoundAux F (if e then none else some t)
        (Function.update θ v (some yb)) (Function.update aMap v ab) (insert v Q) c

private def decodeRound (F : DNF ι) (θ : PartialAssignment ι) (c : List MLetter) :
    PartialAssignment ι × Finset ι :=
  decodeRoundAux F none θ (fun _ ↦ false) ∅ c

omit [Fintype ι] in
private lemma decodeRoundAux_stageCodeA {F : DNF ι} {t : Term ι} {V : List ι}
    (hV : ∀ v ∈ V, v ∈ t.map Prod.fst) (hne : V ≠ []) (y a : ι → Bool)
    (θ : PartialAssignment ι) (aMap : ι → Bool) (Q : Finset ι) (c : List MLetter) :
    decodeRoundAux F (some t) θ aMap Q (stageCodeA t y a V ++ c) =
      decodeRoundAux F none (θ.assign V.toFinset y)
        (V.toFinset.piecewise a aMap) (Q ∪ V.toFinset) c := by
  induction V generalizing θ aMap Q with
  | nil => exact absurd rfl hne
  | cons v vs ih =>
    rw [stageCodeA, List.cons_append]
    have hidx : (t.map Prod.fst)[(t.map Prod.fst).idxOf v]? = some v :=
      List.getElem?_idxOf (hV v List.mem_cons_self)
    simp only [decodeRoundAux, Option.getD_some, hidx]
    have hass (W : List ι) :
        PartialAssignment.assign (Function.update θ v (some (y v))) W.toFinset y =
          θ.assign (v :: W).toFinset y := by
      funext i
      by_cases hi : i ∈ W.toFinset
      · rw [assign_of_mem hi,
          assign_of_mem
            (List.mem_toFinset.2 (List.mem_cons_of_mem v (List.mem_toFinset.1 hi)))]
      · rcases eq_or_ne i v with rfl | hne'
        · rw [assign_of_notMem hi,
            assign_of_mem (List.mem_toFinset.2 List.mem_cons_self)]
          simp
        · have hi' : i ∉ (v :: W).toFinset := by simp [hne', List.mem_toFinset.not.1 hi]
          rw [assign_of_notMem hi, assign_of_notMem hi']
          simp [hne']
    have hmap (W : List ι) :
        W.toFinset.piecewise a (Function.update aMap v (a v)) =
          (v :: W).toFinset.piecewise a aMap := by
      funext i
      by_cases hi : i ∈ W.toFinset
      · simp [Finset.piecewise, hi]
      · rcases eq_or_ne i v with rfl | hne'
        · simp [Finset.piecewise, hi]
        · simp [Finset.piecewise, hi, hne']
    have hset (W : List ι) : insert v Q ∪ W.toFinset = Q ∪ (v :: W).toFinset := by
      rw [List.toFinset_cons, union_insert, insert_union]
    cases vs with
    | nil =>
      have h1 : Function.update θ v (some (y v)) = θ.assign [v].toFinset y := by
        simpa only [List.toFinset_nil, assign_empty] using hass []
      have h2 : Function.update aMap v (a v) = [v].toFinset.piecewise a aMap := by
        rw [← hmap []]; funext i; simp [Finset.piecewise]
      have h3 : insert v Q = Q ∪ [v].toFinset := by
        simpa only [List.toFinset_nil, union_empty] using hset []
      simp only [List.isEmpty_nil, ↓reduceIte, stageCodeA, List.nil_append, h1, h2, h3]
    | cons w ws =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      rw [ih (fun u hu ↦ hV u (List.mem_cons_of_mem _ hu)) (List.cons_ne_nil _ _),
        hass (w :: ws), hmap (w :: ws), hset (w :: ws)]

private lemma encodeRound_eq_outside {F : DNF ι} {q : ℕ} {ρ : PartialAssignment ι}
    {y a : ι → Bool} {θ_tail : PartialAssignment ι} {i : ι}
    (hi : i ∉ (roundVars F q ρ y).toFinset) :
    (encodeRound F q ρ y a θ_tail).1 i = θ_tail i := by
  by_cases hq : q = 0
  · rw [encodeRound, ite_eq_left hq]
  by_cases h : F.queried ρ = []
  · rw [encodeRound, ite_eq_right hq, dite_eq_left h]
  rw [roundVars_step hq h, List.toFinset_append, mem_union, not_or] at hi
  rw [encodeRound, ite_eq_right hq, dite_eq_right h]
  dsimp only
  rw [assign_of_notMem hi.1]
  exact encodeRound_eq_outside hi.2
termination_by #ρ.free
decreasing_by exact DNF.card_free_assign_lt h y

private lemma encodeRound_mem_isSome {F : DNF ι} {q : ℕ} {ρ : PartialAssignment ι}
    {y a : ι → Bool} {θ_tail : PartialAssignment ι} {i : ι}
    (hi : i ∈ (roundVars F q ρ y).toFinset) :
    ((encodeRound F q ρ y a θ_tail).1 i).isSome := by
  by_cases hq : q = 0
  · rw [hq, roundVars_zero] at hi; simp at hi
  by_cases h : F.queried ρ = []
  · rw [roundVars_of_queried_eq_nil h] at hi; simp at hi
  rw [roundVars_step hq h, List.toFinset_append, mem_union] at hi
  rw [encodeRound, ite_eq_right hq, dite_eq_right h]
  dsimp only
  rcases hi with hiV | hiR
  · simp [assign_of_mem hiV]
  · by_cases hiV : i ∈ (F.queried ρ).toFinset
    · simp [assign_of_mem hiV]
    · rw [assign_of_notMem hiV]
      exact encodeRound_mem_isSome hiR
termination_by #ρ.free
decreasing_by exact DNF.card_free_assign_lt h y

private lemma encodeRound_extends {F : DNF ι} {q : ℕ} {ρ : PartialAssignment ι}
    {y a : ι → Bool} {θ_tail : PartialAssignment ι} (hext : θ_tail.Extends ρ) :
    (encodeRound F q ρ y a θ_tail).1.Extends ρ := by
  intro i b hb
  have hi_not : i ∉ (roundVars F q ρ y).toFinset := fun hi ↦ by
    have hf := mem_free_iff.1 (toFinset_roundVars_subset_free F q ρ y hi)
    simp [hb] at hf
  rw [encodeRound_eq_outside hi_not]
  exact hext i b hb

private lemma card_free_encodeRound {F : DNF ι} {q : ℕ} {ρ : PartialAssignment ι}
    {y a : ι → Bool} {θ_tail : PartialAssignment ι}
    (hext : θ_tail.Extends (ρ.assign (roundVars F q ρ y).toFinset a)) :
    #(encodeRound F q ρ y a θ_tail).1.free = #θ_tail.free := by
  congr 1
  ext i
  simp only [mem_free_iff]
  by_cases hi : i ∈ (roundVars F q ρ y).toFinset
  · have h1 : (encodeRound F q ρ y a θ_tail).1 i ≠ none :=
      Option.isSome_iff_ne_none.1 (encodeRound_mem_isSome hi)
    have h2 : θ_tail i = some (a i) :=
      hext i (a i) (by simp [assign_of_mem hi])
    simp [h1, h2]
  · rw [encodeRound_eq_outside hi]

private lemma length_encodeRound (F : DNF ι) (q : ℕ) (ρ : PartialAssignment ι)
    (y a : ι → Bool) (θ_tail : PartialAssignment ι) :
    (encodeRound F q ρ y a θ_tail).2.length = (roundVars F q ρ y).length := by
  by_cases hq : q = 0
  · rw [hq, roundVars_zero, encodeRound, ite_eq_left rfl]
    rfl
  by_cases h : F.queried ρ = []
  · rw [roundVars_of_queried_eq_nil h, encodeRound, ite_eq_right hq, dite_eq_left h]
    rfl
  rw [roundVars_step hq h, encodeRound, ite_eq_right hq, dite_eq_right h]
  have hrec := length_encodeRound F (q - (F.queried ρ).length)
    (ρ.assign (F.queried ρ).toFinset y) y a θ_tail
  simp only [List.length_append, length_stageCodeA, hrec]
termination_by #ρ.free
decreasing_by exact DNF.card_free_assign_lt h y

private lemma fst_lt_of_mem_encodeRound {F : DNF ι} {w : ℕ} (hk : ∀ t ∈ F, t.length ≤ w)
    (q : ℕ) (ρ : PartialAssignment ι) (y a : ι → Bool) (θ_tail : PartialAssignment ι)
    {e : MLetter} (he : e ∈ (encodeRound F q ρ y a θ_tail).2) : e.1 < w := by
  by_cases hq : q = 0
  · rw [encodeRound, ite_eq_left hq] at he; simp at he
  by_cases h : F.queried ρ = []
  · rw [encodeRound, ite_eq_right hq, dite_eq_left h] at he; simp at he
  rw [encodeRound, ite_eq_right hq, dite_eq_right h] at he
  dsimp only at he
  rcases List.mem_append.1 he with he1 | he2
  · cases ht : F.firstTerm ρ with
    | none => simp [DNF.queried, ht] at h
    | some t =>
      rw [ht, Option.getD_some] at he1
      have hV : ∀ v ∈ F.queried ρ, v ∈ t.map Prod.fst := by
        intro v hv
        simp only [DNF.queried, ht] at hv
        obtain ⟨b, hb, -⟩ := mem_freeVars_iff.1 hv
        exact List.mem_map.2 ⟨_, hb, rfl⟩
      exact (fst_lt_of_mem_stageCodeA hV he1).trans_le (hk t (List.mem_of_find?_eq_some ht))
  · exact fst_lt_of_mem_encodeRound hk _ _ y a θ_tail he2
termination_by #ρ.free
decreasing_by exact DNF.card_free_assign_lt h y

private lemma decodeRoundAux_encodeRound {F : DNF ι} (hnd : ∀ t ∈ F, (t.map Prod.fst).Nodup)
    (q : ℕ) (ρ : PartialAssignment ι) (y a : ι → Bool) (θ_tail : PartialAssignment ι)
    (hext : θ_tail.Extends ρ) (aMap : ι → Bool) (Q : Finset ι) :
    decodeRoundAux F none (encodeRound F q ρ y a θ_tail).1 aMap Q
        (encodeRound F q ρ y a θ_tail).2 =
      (θ_tail.assign (Q ∪ (roundVars F q ρ y).toFinset)
          ((roundVars F q ρ y).toFinset.piecewise a aMap),
        Q ∪ (roundVars F q ρ y).toFinset) := by
  by_cases hq : q = 0
  · subst hq
    rw [encodeRound, ite_eq_left rfl, roundVars_zero]
    rw [show ([].toFinset : Finset ι).piecewise a aMap = aMap by funext i; simp [Finset.piecewise]]
    simp only [decodeRoundAux, List.toFinset_nil, union_empty]
  by_cases h : F.queried ρ = []
  · rw [encodeRound, ite_eq_right hq, dite_eq_left h, roundVars_of_queried_eq_nil h]
    rw [show ([].toFinset : Finset ι).piecewise a aMap = aMap by funext i; simp [Finset.piecewise]]
    simp only [decodeRoundAux, List.toFinset_nil, union_empty]
  cases ht : F.firstTerm ρ with
  | none => simp [DNF.queried, ht] at h
  | some t =>
    set V := F.queried ρ
    set ρ' := ρ.assign V.toFinset y
    set θ_rec := (encodeRound F (q - V.length) ρ' y a θ_tail).1
    set c_rec := (encodeRound F (q - V.length) ρ' y a θ_tail).2
    have hstep_enc : encodeRound F q ρ y a θ_tail =
        (θ_rec.assign V.toFinset (termSatisfying t), stageCodeA t y a V ++ c_rec) := by
      rw [encodeRound, ite_eq_right hq, dite_eq_right h, ht, Option.getD_some]
    rw [hstep_enc]
    have hV_mem : ∀ v ∈ V, v ∈ t.map Prod.fst := by
      intro v hv
      simp only [V, DNF.queried, ht] at hv
      obtain ⟨b, hb, -⟩ := mem_freeVars_iff.1 hv
      exact List.mem_map.2 ⟨_, hb, rfl⟩
    have hhead_ne : stageCodeA t y a V ++ c_rec ≠ [] := by
      intro hnil
      have := congrArg List.length hnil
      simp only [List.length_append, length_stageCodeA, List.length_nil] at this
      exact h (List.eq_nil_of_length_eq_zero (by omega))
    have hft : F.firstTerm (θ_rec.assign V.toFinset (termSatisfying t)) = some t := by
      refine firstTerm_eq_of_extends_of_sat hnd ht ?_ (fun v hv ↦
        assign_of_mem (List.mem_toFinset.2 hv) (termSatisfying t))
      intro i b hb
      have hiV : i ∉ V.toFinset := fun hiV ↦ by
        have := mem_free_iff.mp (DNF.toFinset_queried_subset_free hiV)
        simp [hb] at this
      rw [assign_of_notMem hiV]
      have hiR : i ∉ (roundVars F (q - V.length) ρ' y).toFinset := fun hiR ↦ by
        have hf := toFinset_roundVars_subset_free F (q - V.length) ρ' y hiR
        rw [PartialAssignment.free_assign, mem_sdiff] at hf
        have := mem_free_iff.1 hf.1
        simp [hb] at this
      dsimp only [θ_rec]
      rw [encodeRound_eq_outside hiR]
      exact hext i b hb
    have hnone_step : ∀ (θ₀ : PartialAssignment ι) (c₀ : List MLetter), c₀ ≠ [] →
        decodeRoundAux F none θ₀ aMap Q c₀ =
          decodeRoundAux F (some ((F.firstTerm θ₀).getD [])) θ₀ aMap Q c₀ := by
      intro θ₀ c₀ hc₀
      obtain ⟨⟨j, yb, e, ab⟩, c₁, rfl⟩ := List.exists_cons_of_ne_nil hc₀
      simp [decodeRoundAux]
    have hassign_assign : (θ_rec.assign V.toFinset (termSatisfying t)).assign V.toFinset y =
        θ_rec.assign V.toFinset y := by
      funext i; by_cases hi : i ∈ V.toFinset <;> simp [PartialAssignment.assign, hi]
    rw [hnone_step _ _ hhead_ne, hft, Option.getD_some,
      decodeRoundAux_stageCodeA hV_mem h y a _ aMap Q c_rec, hassign_assign]
    let θ_mid := θ_tail.assign V.toFinset y
    have hV_disj : Disjoint V.toFinset (roundVars F (q - V.length) ρ' y).toFinset := by
      rw [disjoint_left]
      intro v hv1 hv2
      have hf := toFinset_roundVars_subset_free F (q - V.length) ρ' y hv2
      rw [PartialAssignment.free_assign, mem_sdiff] at hf
      exact hf.2 hv1
    have hθ_eq : θ_rec.assign V.toFinset y =
        (encodeRound F (q - V.length) ρ' y a θ_mid).1 := by
      have hrec_congr : ∀ (q' : ℕ) (σ τ₁ τ₂ : PartialAssignment ι),
          (∀ i, i ∉ V.toFinset → τ₁ i = τ₂ i) →
          ∀ i, i ∉ V.toFinset →
            (encodeRound F q' σ y a τ₁).1 i = (encodeRound F q' σ y a τ₂).1 i := by
        intro q' σ τ₁ τ₂ hτ i hi
        by_cases hiR : i ∈ (roundVars F q' σ y).toFinset
        · clear hτ
          induction hcard : #σ.free using Nat.strong_induction_on generalizing q' σ with
          | ind n ihn =>
            by_cases hq' : q' = 0
            · rw [hq', roundVars_zero] at hiR; simp at hiR
            by_cases hnil' : F.queried σ = []
            · rw [roundVars_of_queried_eq_nil hnil'] at hiR; simp at hiR
            rw [roundVars_step hq' hnil', List.toFinset_append, mem_union] at hiR
            rw [encodeRound, ite_eq_right hq', dite_eq_right hnil',
              encodeRound, ite_eq_right hq', dite_eq_right hnil']
            dsimp only
            by_cases hiq : i ∈ (F.queried σ).toFinset
            · simp [assign_of_mem hiq]
            · rw [assign_of_notMem hiq, assign_of_notMem hiq]
              exact ihn _ (hcard ▸ DNF.card_free_assign_lt hnil' y) _ _ (hiR.resolve_left hiq) rfl
        · rw [encodeRound_eq_outside hiR, encodeRound_eq_outside hiR, hτ i hi]
      funext i
      by_cases hiV : i ∈ V.toFinset
      · have hiR : i ∉ (roundVars F (q - V.length) ρ' y).toFinset :=
          disjoint_left.1 hV_disj hiV
        rw [assign_of_mem hiV, encodeRound_eq_outside hiR]
        simp [θ_mid, assign_of_mem hiV]
      · rw [assign_of_notMem hiV]
        exact hrec_congr _ _ _ _ (fun j hj ↦ by simp [θ_mid,
          assign_of_notMem hj]) i hiV
    have hc_eq : c_rec = (encodeRound F (q - V.length) ρ' y a θ_mid).2 := by
      have hcongr : ∀ (q' : ℕ) (σ τ₁ τ₂ : PartialAssignment ι),
          (encodeRound F q' σ y a τ₁).2 = (encodeRound F q' σ y a τ₂).2 := by
        intro q' σ τ₁ τ₂
        induction hcard : #σ.free using Nat.strong_induction_on generalizing q' σ with
        | ind n ihn =>
          by_cases hq' : q' = 0
          · rw [encodeRound, ite_eq_left hq', encodeRound, ite_eq_left hq']
          by_cases hnil' : F.queried σ = []
          · rw [encodeRound, ite_eq_right hq', dite_eq_left hnil',
              encodeRound, ite_eq_right hq', dite_eq_left hnil']
          rw [encodeRound, ite_eq_right hq', dite_eq_right hnil',
            encodeRound, ite_eq_right hq', dite_eq_right hnil']
          dsimp only
          congr 1
          exact ihn _ (hcard ▸ DNF.card_free_assign_lt hnil' y) _ _ rfl
      exact hcongr _ _ _ _
    have hext_mid : θ_mid.Extends ρ' := by
      intro i b hb
      by_cases hiV : i ∈ V.toFinset
      · simp only [ρ', assign_of_mem hiV] at hb
        simp [θ_mid, assign_of_mem hiV, hb]
      · simp only [ρ', assign_of_notMem hiV] at hb
        dsimp only [θ_mid]
        rw [assign_of_notMem hiV]
        exact hext i b hb
    rw [hθ_eq, hc_eq,
      decodeRoundAux_encodeRound hnd (q - V.length) ρ' y a θ_mid hext_mid
        (V.toFinset.piecewise a aMap) (Q ∪ V.toFinset)]
    have hW_eq : (roundVars F q ρ y).toFinset =
        V.toFinset ∪ (roundVars F (q - V.length) ρ' y).toFinset := by
      rw [roundVars_step hq h, List.toFinset_append]
    rw [hW_eq, union_assoc]
    congr 1
    funext i
    by_cases hiW : i ∈ Q ∪ (V.toFinset ∪ (roundVars F (q - V.length) ρ' y).toFinset)
    · rw [assign_of_mem hiW, assign_of_mem hiW]
      congr 1
      by_cases hiR : i ∈ (roundVars F (q - V.length) ρ' y).toFinset
      · simp [Finset.piecewise, hiR]
      · by_cases hiV : i ∈ V.toFinset <;> simp [Finset.piecewise, hiR, hiV]
    · rw [assign_of_notMem hiW, assign_of_notMem hiW]
      have hiV : i ∉ V.toFinset := fun hV ↦ hiW (mem_union_right _ (mem_union_left _ hV))
      simp [θ_mid, assign_of_notMem hiV]
termination_by #ρ.free
decreasing_by exact DNF.card_free_assign_lt h y

private lemma decodeRound_encodeRound {F : DNF ι} (hnd : ∀ t ∈ F, (t.map Prod.fst).Nodup)
    (q : ℕ) (ρ : PartialAssignment ι) (y a : ι → Bool) (θ_tail : PartialAssignment ι)
    (hext : θ_tail.Extends (ρ.assign (roundVars F q ρ y).toFinset a)) :
    decodeRound F (encodeRound F q ρ y a θ_tail).1 (encodeRound F q ρ y a θ_tail).2 =
      (θ_tail, (roundVars F q ρ y).toFinset) := by
  have hextρ : θ_tail.Extends ρ :=
    extends_trans hext (extends_assign (toFinset_roundVars_subset_free F q ρ y) a)
  rw [decodeRound, decodeRoundAux_encodeRound hnd q ρ y a θ_tail hextρ (fun _ ↦ false) ∅,
    empty_union]
  congr 1
  funext i
  by_cases hi : i ∈ (roundVars F q ρ y).toFinset
  · rw [assign_of_mem hi, Finset.piecewise_eq_of_mem _ _ _ hi]
    exact (hext i (a i) (assign_of_mem hi a)).symm
  · rw [assign_of_notMem hi]

private noncomputable def encodeMulti {m : ℕ} (ℱ : Fin m → DNF ι)
    (hnd : ∀ r, ∀ t ∈ ℱ r, (t.map Prod.fst).Nodup) (q : ℕ) (hq : 1 ≤ q)
    (s : ℕ) (ρ : PartialAssignment ι) :
    PartialAssignment ι × List (Fin m × List MLetter) :=
  if hs : s = 0 then (ρ, [])
  else @dite _ (∃ r : Fin m, ∃ y : ι → Bool, q ≤ (ℱ r).pathLength ρ y) (Classical.propDecidable _)
    (fun h ↦
      let r := Classical.choose h
      let y := Classical.choose (Classical.choose_spec h)
      let W := roundVars (ℱ r) q ρ y
      if hd : s ≤ (commonPartialTree ℱ q ρ).depth then
        have hry : q ≤ (ℱ r).pathLength ρ y := Classical.choose_spec (Classical.choose_spec h)
        have htree_eq : commonPartialTree ℱ q ρ =
            graftPartial W (fun σ ↦
              if _hlt : #σ.free < #ρ.free then commonPartialTree ℱ q σ else .leaf ()) ρ := by
          rw [commonPartialTree, dite_eq_left h]
        have hbranch : ∃ a : ι → Bool,
            s - W.length ≤ (commonPartialTree ℱ q (ρ.assign W.toFinset a)).depth := by
          rw [htree_eq] at hd
          obtain ⟨a, ha⟩ :=
            exists_branch_of_le_depth_graftPartial (roundVars_nodup (hnd r) q ρ y) hd
          have hlt := card_free_assign_roundVars_lt hq hry a
          rw [dite_eq_left hlt] at ha
          exact ⟨a, ha⟩
        let a := Classical.choose hbranch
        have hlt : #(ρ.assign W.toFinset a).free < #ρ.free :=
          card_free_assign_roundVars_lt hq hry a
        let recRes := encodeMulti ℱ hnd q hq (s - W.length) (ρ.assign W.toFinset a)
        let roundRes := encodeRound (ℱ r) q ρ y a recRes.1
        (roundRes.1, (r, roundRes.2) :: recRes.2)
      else (ρ, []))
    (fun _ ↦ (ρ, []))
termination_by #ρ.free
decreasing_by exact hlt

private def decodeMulti {m : ℕ} (ℱ : Fin m → DNF ι) :
    PartialAssignment ι → List (Fin m × List MLetter) → PartialAssignment ι
  | θ, [] => θ
  | θ, (r, c) :: rest =>
    let p := decodeRound (ℱ r) θ c
    paUnassign (decodeMulti ℱ p.1 rest) p.2

private def totalCodeLen {m : ℕ} : List (Fin m × List MLetter) → ℕ
  | [] => 0
  | (_, c) :: rest => c.length + totalCodeLen rest

private lemma encodeMulti_specs {m : ℕ} {ℱ : Fin m → DNF ι} {w : ℕ}
    (hk : ∀ r, ∀ t ∈ ℱ r, t.length ≤ w) (hnd : ∀ r, ∀ t ∈ ℱ r, (t.map Prod.fst).Nodup)
    {q : ℕ} (hq : 1 ≤ q) (s : ℕ) (ρ : PartialAssignment ι)
    (hs : s ≤ (commonPartialTree ℱ q ρ).depth) :
    let res := encodeMulti ℱ hnd q hq s ρ
    decodeMulti ℱ res.1 res.2 = ρ ∧
    res.1.Extends ρ ∧
    s ≤ totalCodeLen res.2 ∧
    totalCodeLen res.2 ≤ #ρ.free ∧
    #res.1.free = #ρ.free - totalCodeLen res.2 ∧
    (∀ p ∈ res.2, q ≤ p.2.length ∧ ∀ e ∈ p.2, e.1 < w) := by
  classical
  by_cases hs0 : s = 0
  · subst hs0
    rw [encodeMulti, dite_eq_left rfl]
    simp [decodeMulti, totalCodeLen, extends_refl]
  have hex : ∃ r : Fin m, ∃ y : ι → Bool, q ≤ (ℱ r).pathLength ρ y := by
    by_contra hno
    have hleaf : commonPartialTree ℱ q ρ = .leaf () := by
      rw [commonPartialTree, dite_eq_right hno]
    rw [hleaf, DecisionTree.depth] at hs
    omega
  rw [encodeMulti, dite_eq_right hs0, dite_eq_left hex, dite_eq_left hs]
  dsimp only
  let r := Classical.choose hex
  let y := Classical.choose (Classical.choose_spec hex)
  have hry : q ≤ (ℱ r).pathLength ρ y := Classical.choose_spec (Classical.choose_spec hex)
  let W := roundVars (ℱ r) q ρ y
  have htree_eq : commonPartialTree ℱ q ρ =
      graftPartial W (fun σ ↦
        if _hlt : #σ.free < #ρ.free then commonPartialTree ℱ q σ else .leaf ()) ρ := by
    rw [commonPartialTree, dite_eq_left hex]
  have hbranch : ∃ a : ι → Bool,
      s - W.length ≤ (commonPartialTree ℱ q (ρ.assign W.toFinset a)).depth := by
    have hd' := hs
    rw [htree_eq] at hd'
    obtain ⟨a, ha⟩ := exists_branch_of_le_depth_graftPartial (roundVars_nodup (hnd r) q ρ y) hd'
    have hlt := card_free_assign_roundVars_lt hq hry a
    rw [dite_eq_left hlt] at ha
    exact ⟨a, ha⟩
  let a := Classical.choose hbranch
  have ha : s - W.length ≤ (commonPartialTree ℱ q (ρ.assign W.toFinset a)).depth :=
    Classical.choose_spec hbranch
  have hlt : #(ρ.assign W.toFinset a).free < #ρ.free := card_free_assign_roundVars_lt hq hry a
  have hrec := encodeMulti_specs hk hnd hq (s - W.length) (ρ.assign W.toFinset a) ha
  obtain ⟨hdec_rec, hext_rec, hs_rec, hle_rec, hfree_rec, hmem_rec⟩ := hrec
  let θ_tail := (encodeMulti ℱ hnd q hq (s - W.length) (ρ.assign W.toFinset a)).1
  let rest := (encodeMulti ℱ hnd q hq (s - W.length) (ρ.assign W.toFinset a)).2
  have hs_rec' : s - W.length ≤ totalCodeLen rest := hs_rec
  have hle_rec' : totalCodeLen rest ≤ #(ρ.assign W.toFinset a).free := hle_rec
  have hfree_rec' : #θ_tail.free = #(ρ.assign W.toFinset a).free - totalCodeLen rest := hfree_rec
  have hW_card : #W.toFinset = W.length :=
    List.toFinset_card_of_nodup (roundVars_nodup (hnd r) q ρ y)
  have hW_sub : W.toFinset ⊆ ρ.free := toFinset_roundVars_subset_free (ℱ r) q ρ y
  have hW_le : W.length ≤ #ρ.free := hW_card ▸ card_le_card hW_sub
  have hρ1_free : #(ρ.assign W.toFinset a).free = #ρ.free - W.length := by
    rw [PartialAssignment.free_assign, card_sdiff_of_subset hW_sub, hW_card]
  have hdec_round := decodeRound_encodeRound (hnd r) q ρ y a θ_tail hext_rec
  have hlen_round : (encodeRound (ℱ r) q ρ y a θ_tail).2.length = W.length :=
    length_encodeRound (ℱ r) q ρ y a θ_tail
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change paUnassign (decodeMulti ℱ (decodeRound (ℱ r) (encodeRound (ℱ r) q ρ y a θ_tail).1
        (encodeRound (ℱ r) q ρ y a θ_tail).2).1 rest)
      (decodeRound (ℱ r) (encodeRound (ℱ r) q ρ y a θ_tail).1
        (encodeRound (ℱ r) q ρ y a θ_tail).2).2 = ρ
    rw [hdec_round, hdec_rec]
    funext i
    by_cases hi : i ∈ W.toFinset
    · rw [paUnassign_of_mem hi]
      exact (mem_free_iff.1 (hW_sub hi)).symm
    · rw [paUnassign_of_notMem hi, assign_of_notMem hi]
  · exact encodeRound_extends (extends_trans hext_rec (extends_assign hW_sub a))
  · change s ≤ (encodeRound (ℱ r) q ρ y a θ_tail).2.length + totalCodeLen rest
    rw [hlen_round]; omega
  · change (encodeRound (ℱ r) q ρ y a θ_tail).2.length + totalCodeLen rest ≤ #ρ.free
    rw [hlen_round]; omega
  · change #(encodeRound (ℱ r) q ρ y a θ_tail).1.free =
      #ρ.free - ((encodeRound (ℱ r) q ρ y a θ_tail).2.length + totalCodeLen rest)
    rw [card_free_encodeRound hext_rec, hfree_rec', hρ1_free, hlen_round]; omega
  · intro p hp
    rcases List.mem_cons.1 hp with rfl | hp'
    · exact ⟨hlen_round.symm ▸ length_roundVars_ge hry,
        fun e he ↦ fst_lt_of_mem_encodeRound (hk r) q ρ y a θ_tail he⟩
    · exact hmem_rec p hp'
termination_by #ρ.free
decreasing_by exact hlt

private def flattenRounds {m : ℕ} :
    List (Fin m × List MLetter) → List (MLetter × Bool) × List (Fin m)
  | [] => ([], [])
  | (r, c) :: rest =>
    let recRes := flattenRounds rest
    let tagged : List (MLetter × Bool) :=
      match c.reverse with
      | [] => []
      | last :: initRev => (initRev.reverse.map (·, false)) ++ [(last, true)]
    (tagged ++ recRes.1, r :: recRes.2)

private def unflattenRounds {m : ℕ} :
    List (MLetter × Bool) → List (Fin m) → List MLetter → List (Fin m × List MLetter)
  | [], _, _ => []
  | (e, b) :: rest, rs, acc =>
    if b then
      match rs with
      | [] => []
      | r :: rs' => (r, (e :: acc).reverse) :: unflattenRounds rest rs' []
    else unflattenRounds rest rs (e :: acc)

private lemma unflattenRounds_flattenRounds_append {m : ℕ}
    (rounds : List (Fin m × List MLetter)) (extra : List (Fin m))
    (hne : ∀ p ∈ rounds, p.2 ≠ []) :
    unflattenRounds (flattenRounds rounds).1 ((flattenRounds rounds).2 ++ extra) [] = rounds := by
  have haux : ∀ (c : List MLetter) (hc : c ≠ []) (r : Fin m)
      (tail : List (MLetter × Bool)) (rs : List (Fin m)) (acc : List MLetter),
      unflattenRounds
        ((match c.reverse with
          | [] => []
          | last :: initRev => (initRev.reverse.map (·, false)) ++ [(last, true)]) ++ tail)
        (r :: rs) acc =
        (r, acc.reverse ++ c) :: unflattenRounds tail rs [] := by
    intro c hc r tail rs acc
    cases hrev : c.reverse with
    | nil => exact absurd (List.reverse_eq_nil_iff.1 hrev) hc
    | cons last initRev =>
      have hc_eq : c = initRev.reverse ++ [last] := by
        calc c = c.reverse.reverse := (List.reverse_reverse c).symm
          _ = (last :: initRev).reverse := by rw [hrev]
          _ = initRev.reverse ++ [last] := List.reverse_cons
      rw [hc_eq]
      dsimp only
      rw [List.append_assoc, List.singleton_append]
      generalize initRev.reverse = init
      induction init generalizing acc with
      | nil => simp [unflattenRounds]
      | cons x xs ih =>
        simp only [List.map_cons, List.cons_append, unflattenRounds, Bool.false_eq_true, ↓reduceIte]
        rw [ih (x :: acc)]
        simp [List.append_assoc]
  induction rounds with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨r, c⟩
    have hc : c ≠ [] := hne (r, c) List.mem_cons_self
    have hrest : ∀ q ∈ rest, q.2 ≠ [] := fun q hq ↦ hne q (List.mem_cons_of_mem _ hq)
    simp only [flattenRounds, List.cons_append]
    rw [haux c hc r _ _ [], List.reverse_nil, List.nil_append, ih hrest]

private lemma flattenRounds_lengths {m w q : ℕ} (hq : 1 ≤ q)
    (rounds : List (Fin m × List MLetter))
    (hvalid : ∀ p ∈ rounds, q ≤ p.2.length ∧ ∀ e ∈ p.2, e.1 < w) :
    (flattenRounds rounds).1.length = totalCodeLen rounds ∧
    q * (flattenRounds rounds).2.length ≤ totalCodeLen rounds ∧
    (∀ x ∈ (flattenRounds rounds).1, x.1.1 < w) := by
  induction rounds with
  | nil => simp [flattenRounds, totalCodeLen]
  | cons p rest ih =>
    rcases p with ⟨r, c⟩
    have hp := hvalid (r, c) List.mem_cons_self
    have hrest := ih fun x hx ↦ hvalid x (List.mem_cons_of_mem _ hx)
    have hc_ne : c ≠ [] := fun h0 ↦ by simp [h0] at hp; omega
    cases hrev : c.reverse with
    | nil => exact absurd (List.reverse_eq_nil_iff.1 hrev) hc_ne
    | cons last initRev =>
      have hc_eq : c = initRev.reverse ++ [last] := by
        calc c = c.reverse.reverse := (List.reverse_reverse c).symm
          _ = (last :: initRev).reverse := by rw [hrev]
          _ = initRev.reverse ++ [last] := List.reverse_cons
      have hlen_c : c.length = initRev.reverse.length + 1 := by
        rw [hc_eq, List.length_append, List.length_singleton]
      simp only [flattenRounds, hrev, List.length_append, List.length_map,
        List.length_cons, List.length_nil, totalCodeLen] at hrest ⊢
      refine ⟨by omega, ?_, fun x hx ↦ ?_⟩
      · have hq1 : q ≤ c.length := hp.1
        have hq2 : q * (flattenRounds rest).2.length ≤ totalCodeLen rest := hrest.2.1
        nlinarith
      · rcases List.mem_append.1 hx with hx1 | hx2
        · rcases List.mem_append.1 hx1 with h1 | h2
          · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h1
            exact hp.2 e (hc_eq ▸ List.mem_append_left _ he)
          · rw [List.mem_singleton] at h2
            subst h2
            exact hp.2 last (hc_eq ▸ List.mem_append_right _ List.mem_cons_self)
        · exact hrest.2.2 x hx2

private lemma card_filter_encodeMulti_len_le {m w q : ℕ} (hm : m ≤ 2 ^ q) (hq : 1 ≤ q)
    {ℱ : Fin m → DNF ι} (hk : ∀ r, ∀ t ∈ ℱ r, t.length ≤ w)
    (hnd : ∀ r, ∀ t ∈ ℱ r, (t.map Prod.fst).Nodup) (ρ₀ : PartialAssignment ι) (ℓ s S : ℕ)
    (hS : 1 ≤ S) :
    #((ρ₀.extensions ℓ).filter fun ρ ↦
        s ≤ (commonPartialTree ℱ q ρ).depth ∧
        totalCodeLen (encodeMulti ℱ hnd q hq s ρ).2 = S) ≤
      #(ρ₀.extensions (ℓ - S)) * (32 * w) ^ S := by
  classical
  by_cases hm0 : m = 0
  · subst hm0
    have hemp : (ρ₀.extensions ℓ).filter (fun ρ ↦
        s ≤ (commonPartialTree ℱ q ρ).depth ∧
        totalCodeLen (encodeMulti ℱ hnd q hq s ρ).2 = S) = ∅ := by
      rw [filter_eq_empty_iff]
      intro ρ _ ⟨hs, hlen⟩
      have hleaf : commonPartialTree ℱ q ρ = .leaf () := by
        rw [commonPartialTree, dite_eq_right (by rintro ⟨r, _⟩; exact r.elim0)]
      rw [hleaf, DecisionTree.depth] at hs
      have hs0 : s = 0 := by omega
      rw [hs0, encodeMulti, dite_eq_left rfl] at hlen
      simp [totalCodeLen] at hlen
      omega
    rw [hemp, card_empty]; exact Nat.zero_le _
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  let r₀ : Fin m := ⟨0, hm_pos⟩
  by_cases hw0 : w = 0
  · subst hw0
    have hemp : (ρ₀.extensions ℓ).filter (fun ρ ↦
        s ≤ (commonPartialTree ℱ q ρ).depth ∧
        totalCodeLen (encodeMulti ℱ hnd q hq s ρ).2 = S) = ∅ := by
      rw [filter_eq_empty_iff]
      intro ρ _ ⟨hs, hlen⟩
      obtain ⟨-, -, -, -, -, hmem⟩ := encodeMulti_specs hk hnd hq s ρ hs
      cases hc : (encodeMulti ℱ hnd q hq s ρ).2 with
      | nil => rw [hc, totalCodeLen] at hlen; omega
      | cons p rest =>
        have hp := hmem p (hc ▸ List.mem_cons_self)
        have hne : p.2 ≠ [] := fun h0 ↦ by simp [h0] at hp; omega
        obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hne
        exact Nat.not_lt_zero e.1 (hp.2 e he)
    rw [hemp, card_empty]; exact Nat.zero_le _
  have hw_pos : 0 < w := Nat.pos_of_ne_zero hw0
  let A := Fin w × Bool × Bool × Bool × Bool
  let target := ρ₀.extensions (ℓ - S) ×ˢ
    ((univ : Finset (Fin S → A)) ×ˢ (univ : Finset (Fin (S / q) → Fin m)))
  let enc : PartialAssignment ι →
      PartialAssignment ι × (Fin S → A) × (Fin (S / q) → Fin m) := fun ρ ↦
    let res := encodeMulti ℱ hnd q hq s ρ
    let fl := flattenRounds res.2
    let fA : Fin S → A := fun i ↦
      match fl.1[i.val]? with
      | none => (⟨0, hw_pos⟩, false, false, false, false)
      | some ((j, yb, et, ab), er) =>
        (if hj : j < w then ⟨j, hj⟩ else ⟨0, hw_pos⟩, yb, et, ab, er)
    let fM : Fin (S / q) → Fin m := fun i ↦
      (fl.2[i.val]?).getD r₀
    (res.1, fA, fM)
  let dec : PartialAssignment ι × (Fin S → A) × (Fin (S / q) → Fin m) → PartialAssignment ι :=
    fun ⟨θ, fA, fM⟩ ↦
      let flatList : List (MLetter × Bool) :=
        List.ofFn fun i : Fin S ↦
          let (j, yb, et, ab, er) := fA i
          ((j.val, yb, et, ab), er)
      let rList : List (Fin m) := List.ofFn fM
      decodeMulti ℱ θ (unflattenRounds flatList rList [])
  have hdec_enc : ∀ ρ ∈ (ρ₀.extensions ℓ).filter (fun ρ ↦
      s ≤ (commonPartialTree ℱ q ρ).depth ∧
      totalCodeLen (encodeMulti ℱ hnd q hq s ρ).2 = S),
      dec (enc ρ) = ρ := by
    intro ρ hρ
    obtain ⟨_, hs, hS_eq⟩ := mem_filter.1 hρ
    obtain ⟨hdec, -, -, -, -, hmem⟩ := encodeMulti_specs hk hnd hq s ρ hs
    set res := encodeMulti ℱ hnd q hq s ρ
    obtain ⟨hlen1, hlen2, hlt_w⟩ := flattenRounds_lengths hq res.2 hmem
    have hflat_eq : (List.ofFn fun i : Fin S ↦
        let (j, yb, et, ab, er) := (enc ρ).2.1 i
        ((j.val, yb, et, ab), er)) = (flattenRounds res.2).1 := by
      refine List.ext_getElem (by simp [hlen1, hS_eq]) fun i hi1 hi2 ↦ ?_
      simp only [List.getElem_ofFn, enc, res]
      rw [List.getElem?_eq_getElem hi2]
      rcases hget : (flattenRounds res.2).1[i] with ⟨⟨j, yb, et, ab⟩, er⟩
      have hj : j < w := hlt_w _ (hget ▸ List.getElem_mem hi2)
      simp [hj]
    have htake : (List.ofFn (enc ρ).2.2).take (flattenRounds res.2).2.length =
        (flattenRounds res.2).2 := by
      have hk_le : (flattenRounds res.2).2.length ≤ S / q := by
        rw [Nat.le_div_iff_mul_le (by omega), mul_comm]
        omega
      refine List.ext_getElem (by simp [hk_le]) fun i hi1 hi2 ↦ ?_
      simp only [List.getElem_take, List.getElem_ofFn, enc, res]
      rw [List.getElem?_eq_getElem hi2, Option.getD_some]
    have hrlist_eq : List.ofFn (enc ρ).2.2 =
        (flattenRounds res.2).2 ++ (List.ofFn (enc ρ).2.2).drop (flattenRounds res.2).2.length := by
      conv_lhs =>
        rw [← List.take_append_drop (flattenRounds res.2).2.length (List.ofFn (enc ρ).2.2)]
      rw [htake]
    have hne_rounds : ∀ p ∈ res.2, p.2 ≠ [] := fun p hp h0 ↦ by
      have := (hmem p hp).1; simp [h0] at this; omega
    dsimp only [dec]
    rw [hflat_eq, hrlist_eq, unflattenRounds_flattenRounds_append res.2 _ hne_rounds]
    exact hdec
  have hmem_target : ∀ ρ ∈ (ρ₀.extensions ℓ).filter (fun ρ ↦
      s ≤ (commonPartialTree ℱ q ρ).depth ∧
      totalCodeLen (encodeMulti ℱ hnd q hq s ρ).2 = S),
      enc ρ ∈ target := by
    intro ρ hρ
    obtain ⟨hρe, hs, hS_eq⟩ := mem_filter.1 hρ
    obtain ⟨hext₀, hℓ_eq⟩ := PartialAssignment.mem_extensions.1 hρe
    obtain ⟨-, hext_res, -, -, hfree_res, -⟩ := encodeMulti_specs hk hnd hq s ρ hs
    refine mem_product.2 ⟨PartialAssignment.mem_extensions.2 ⟨extends_trans hext_res hext₀, ?_⟩,
      mem_product.2 ⟨mem_univ _, mem_univ _⟩⟩
    rw [hfree_res, hℓ_eq, hS_eq]
  have hcard_le : #((ρ₀.extensions ℓ).filter fun ρ ↦
      s ≤ (commonPartialTree ℱ q ρ).depth ∧
      totalCodeLen (encodeMulti ℱ hnd q hq s ρ).2 = S) ≤ #target := by
    refine card_le_card_of_injOn enc hmem_target fun ρ₁ h₁ ρ₂ h₂ heq ↦ ?_
    rw [← hdec_enc ρ₁ h₁, ← hdec_enc ρ₂ h₂, heq]
  refine hcard_le.trans ?_
  have hcard_A : Fintype.card A = 16 * w := by
    simp only [A, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    ring
  have htarget_card : #target = #(ρ₀.extensions (ℓ - S)) * ((16 * w) ^ S * m ^ (S / q)) := by
    simp only [target, card_product, card_univ, Fintype.card_fun, Fintype.card_fin, hcard_A]
  rw [htarget_card]
  have hm_pow : m ^ (S / q) ≤ 2 ^ S := by
    calc m ^ (S / q) ≤ (2 ^ q) ^ (S / q) := Nat.pow_le_pow_left hm _
      _ = 2 ^ (q * (S / q)) := (pow_mul 2 q (S / q)).symm
      _ ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) (Nat.mul_div_le S q)
  calc #(ρ₀.extensions (ℓ - S)) * ((16 * w) ^ S * m ^ (S / q))
      ≤ #(ρ₀.extensions (ℓ - S)) * ((16 * w) ^ S * 2 ^ S) := by gcongr
    _ = #(ρ₀.extensions (ℓ - S)) * (32 * w) ^ S := by
      congr 1; rw [← mul_pow]; congr 1; ring

/-- **Håstad's Multi-Switching Lemma (weighted tail bound)**:
for `m ≤ 2^q` width-`w` DNFs (`w, q ≥ 1`) with nodup terms and `p = 1 / (256 * w)`,
`∑_{ρ : s ≤ (commonPartialTree ℱ q ρ).depth} randomRestrictionWeight p ρ₀ ρ ≤ 2 * (1 / 2)^s`
for all `s ≥ 1`. -/
theorem sum_randomRestrictionWeight_commonPartialTree_depth_ge_le {m w q : ℕ} (hm : m ≤ 2 ^ q)
    (hw : 1 ≤ w) (hq : 1 ≤ q) {ℱ : Fin m → DNF ι} (hk : ∀ r, ∀ t ∈ ℱ r, t.length ≤ w)
    (hnd : ∀ r, ∀ t ∈ ℱ r, (t.map Prod.fst).Nodup) (ρ₀ : PartialAssignment ι) {s : ℕ}
    (hs : 1 ≤ s) :
    ∑ ρ : PartialAssignment ι with s ≤ (commonPartialTree ℱ q ρ).depth,
        randomRestrictionWeight (1 / (256 * (w : ℝ))) ρ₀ ρ ≤ 2 * (1 / 2 : ℝ) ^ s := by
  classical
  set p : ℝ := 1 / (256 * (w : ℝ))
  have hw_pos : (0 : ℝ) < w := by exact_mod_cast hw
  have hp_pos : 0 < p := by positivity
  have hp_le : p ≤ 1 / 256 := by
    dsimp [p]
    have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hp_le1 : p ≤ 1 := by linarith
  have h1mp_pos : 0 < (1 - p) / 2 := by linarith
  have hratio : p / ((1 - p) / 2) * (32 * (w : ℝ)) ≤ 1 / 2 := by
    have h1 : (1 / 4 : ℝ) ≤ (1 - p) / 2 := by linarith
    have h2 : p / ((1 - p) / 2) ≤ 4 * p := by
      rw [div_le_iff₀ h1mp_pos]; nlinarith
    have h3 : 4 * p * (32 * (w : ℝ)) = 1 / 2 := by
      dsimp [p]; field_simp [hw_pos.ne']; ring
    calc p / ((1 - p) / 2) * (32 * (w : ℝ))
        ≤ 4 * p * (32 * (w : ℝ)) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 1 / 2 := h3
  have hbyS (S : ℕ) (hS_lo : s ≤ S) :
      ∑ ρ : PartialAssignment ι with
          s ≤ (commonPartialTree ℱ q ρ).depth ∧
          totalCodeLen (encodeMulti ℱ hnd q hq s ρ).2 = S,
        randomRestrictionWeight p ρ₀ ρ ≤ (1 / 2 : ℝ) ^ S := by
    have hS1 : 1 ≤ S := hs.trans hS_lo
    have hpart : ∑ ρ : PartialAssignment ι with
            s ≤ (commonPartialTree ℱ q ρ).depth ∧
            totalCodeLen (encodeMulti ℱ hnd q hq s ρ).2 = S, randomRestrictionWeight p ρ₀ ρ =
        ∑ ℓ ∈ range (#ρ₀.free + 1),
          ∑ ρ ∈ (ρ₀.extensions ℓ).filter (fun ρ ↦
            s ≤ (commonPartialTree ℱ q ρ).depth ∧
            totalCodeLen (encodeMulti ℱ hnd q hq s ρ).2 = S),
            randomRestrictionWeight p ρ₀ ρ := by
      symm
      rw [← sum_biUnion]
      · refine sum_subset (fun ρ hρ ↦ ?_) (fun ρ hρ hnot ↦ ?_)
        · obtain ⟨ℓ, _, hρℓ⟩ := mem_biUnion.1 hρ
          exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hρℓ).2⟩
        · have hext : ¬ ρ.Extends ρ₀ := by
            intro he
            apply hnot
            refine mem_biUnion.2 ⟨#ρ.free,
              mem_range.2 (Nat.lt_succ_of_le (card_le_card he.free_subset)),
              mem_filter.2 ⟨PartialAssignment.mem_extensions.2 ⟨he, rfl⟩, (mem_filter.1 hρ).2⟩⟩
          exact randomRestrictionWeight_eq_zero_of_not_extends hext
      · intro ℓ₁ _ ℓ₂ _ hne
        change Disjoint _ _
        rw [disjoint_left]
        intro ρ h1 h2
        have c1 := (PartialAssignment.mem_extensions.1 (mem_filter.1 h1).1).2
        have c2 := (PartialAssignment.mem_extensions.1 (mem_filter.1 h2).1).2
        exact hne (c1.symm.trans c2)
    rw [hpart]
    have hlayer (ℓ : ℕ) (hℓ : ℓ ∈ range (#ρ₀.free + 1)) :
        ∑ ρ ∈ (ρ₀.extensions ℓ).filter (fun ρ ↦
            s ≤ (commonPartialTree ℱ q ρ).depth ∧
            totalCodeLen (encodeMulti ℱ hnd q hq s ρ).2 = S), randomRestrictionWeight p ρ₀ ρ ≤
          if S ≤ ℓ then (1 / 2 : ℝ) ^ S *
            ∑ θ ∈ ρ₀.extensions (ℓ - S), randomRestrictionWeight p ρ₀ θ else 0 := by
      have hℓ_le : ℓ ≤ #ρ₀.free := Nat.lt_succ_iff.1 (mem_range.1 hℓ)
      split_ifs with hSℓ
      · have hconst_lhs : ∀ ρ ∈ (ρ₀.extensions ℓ).filter (fun ρ ↦
            s ≤ (commonPartialTree ℱ q ρ).depth ∧
            totalCodeLen (encodeMulti ℱ hnd q hq s ρ).2 = S),
            randomRestrictionWeight p ρ₀ ρ = p ^ ℓ * ((1 - p) / 2) ^ (#ρ₀.free - ℓ) := by
          intro ρ hρ
          obtain ⟨hext, hcard⟩ := PartialAssignment.mem_extensions.1 (mem_filter.1 hρ).1
          rw [randomRestrictionWeight_eq_of_extends hext, hcard]
        have hconst_rhs : ∀ θ ∈ ρ₀.extensions (ℓ - S),
            randomRestrictionWeight p ρ₀ θ =
              p ^ (ℓ - S) * ((1 - p) / 2) ^ (#ρ₀.free - (ℓ - S)) := by
          intro θ hθ
          obtain ⟨hext, hcard⟩ := PartialAssignment.mem_extensions.1 hθ
          rw [randomRestrictionWeight_eq_of_extends hext, hcard]
        rw [sum_congr rfl hconst_lhs, sum_const, nsmul_eq_mul,
          sum_congr rfl hconst_rhs, sum_const, nsmul_eq_mul]
        have hcard_le : (#((ρ₀.extensions ℓ).filter fun ρ ↦
            s ≤ (commonPartialTree ℱ q ρ).depth ∧
            totalCodeLen (encodeMulti ℱ hnd q hq s ρ).2 = S) : ℝ) ≤
            (#(ρ₀.extensions (ℓ - S)) : ℝ) * (32 * (w : ℝ)) ^ S := by
          exact_mod_cast card_filter_encodeMulti_len_le hm hq hk hnd ρ₀ ℓ s S hS1
        calc (#((ρ₀.extensions ℓ).filter fun ρ ↦
                s ≤ (commonPartialTree ℱ q ρ).depth ∧
                totalCodeLen (encodeMulti ℱ hnd q hq s ρ).2 = S) : ℝ) *
              (p ^ ℓ * ((1 - p) / 2) ^ (#ρ₀.free - ℓ))
            ≤ (#(ρ₀.extensions (ℓ - S)) : ℝ) * (32 * (w : ℝ)) ^ S *
                (p ^ ℓ * ((1 - p) / 2) ^ (#ρ₀.free - ℓ)) :=
              mul_le_mul_of_nonneg_right hcard_le (by positivity)
          _ = (#(ρ₀.extensions (ℓ - S)) : ℝ) *
                ((32 * (w : ℝ)) ^ S * (p ^ ℓ * ((1 - p) / 2) ^ (#ρ₀.free - ℓ))) := by ring
          _ = (p / ((1 - p) / 2) * (32 * (w : ℝ))) ^ S *
                ((#(ρ₀.extensions (ℓ - S)) : ℝ) *
                  (p ^ (ℓ - S) * ((1 - p) / 2) ^ (#ρ₀.free - (ℓ - S)))) := by
              rw [weight_ratio_mul h1mp_pos hSℓ hℓ_le]; ring
          _ ≤ (1 / 2 : ℝ) ^ S *
                ((#(ρ₀.extensions (ℓ - S)) : ℝ) *
                  (p ^ (ℓ - S) * ((1 - p) / 2) ^ (#ρ₀.free - (ℓ - S)))) := by gcongr
      · refine (sum_eq_zero fun ρ hρ ↦ ?_).le
        obtain ⟨hρe, hd, hS_eq⟩ := mem_filter.1 hρ
        obtain ⟨-, -, -, hle_free, -, -⟩ := encodeMulti_specs hk hnd hq s ρ hd
        rw [(PartialAssignment.mem_extensions.1 hρe).2, hS_eq] at hle_free
        omega
    calc ∑ ℓ ∈ range (#ρ₀.free + 1), _
        ≤ ∑ ℓ ∈ range (#ρ₀.free + 1),
            if S ≤ ℓ then (1 / 2 : ℝ) ^ S *
              ∑ θ ∈ ρ₀.extensions (ℓ - S), randomRestrictionWeight p ρ₀ θ else 0 :=
          sum_le_sum hlayer
      _ = (1 / 2 : ℝ) ^ S * ∑ ℓ ∈ (range (#ρ₀.free + 1)).filter (S ≤ ·),
            ∑ θ ∈ ρ₀.extensions (ℓ - S), randomRestrictionWeight p ρ₀ θ := by
          rw [← sum_filter, mul_sum]
      _ = (1 / 2 : ℝ) ^ S * ∑ θ ∈ ((range (#ρ₀.free + 1)).filter (S ≤ ·)).biUnion
            (fun ℓ ↦ ρ₀.extensions (ℓ - S)), randomRestrictionWeight p ρ₀ θ := by
          congr 1; symm
          refine sum_biUnion fun ℓ₁ h1 ℓ₂ h2 hne ↦ ?_
          change Disjoint _ _
          rw [disjoint_left]; intro θ ht1 ht2
          have c1 := (PartialAssignment.mem_extensions.1 ht1).2
          have c2 := (PartialAssignment.mem_extensions.1 ht2).2
          have s1 := (mem_filter.1 h1).2
          have s2 := (mem_filter.1 h2).2
          omega
      _ ≤ (1 / 2 : ℝ) ^ S * ∑ θ : PartialAssignment ι, randomRestrictionWeight p ρ₀ θ := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
            fun θ _ _ ↦ randomRestrictionWeight_nonneg hp_pos.le hp_le1 ρ₀ θ) (by positivity)
      _ = (1 / 2 : ℝ) ^ S := by rw [sum_randomRestrictionWeight, mul_one]
  have hpartS : ∑ ρ : PartialAssignment ι with s ≤ (commonPartialTree ℱ q ρ).depth,
        randomRestrictionWeight p ρ₀ ρ =
      ∑ S ∈ Icc s (#ρ₀.free),
        ∑ ρ : PartialAssignment ι with
            s ≤ (commonPartialTree ℱ q ρ).depth ∧
            totalCodeLen (encodeMulti ℱ hnd q hq s ρ).2 = S,
          randomRestrictionWeight p ρ₀ ρ := by
    symm
    rw [← sum_biUnion]
    · refine sum_subset (fun ρ hρ ↦ ?_) (fun ρ hρ hnot ↦ ?_)
      · obtain ⟨S, _, hρS⟩ := mem_biUnion.1 hρ
        exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hρS).2.1⟩
      · have hext : ¬ ρ.Extends ρ₀ := by
          intro he
          have hd := (mem_filter.1 hρ).2
          obtain ⟨-, -, hs_le, hle_free, -, -⟩ := encodeMulti_specs hk hnd hq s ρ hd
          apply hnot
          refine mem_biUnion.2 ⟨totalCodeLen (encodeMulti ℱ hnd q hq s ρ).2,
            mem_Icc.2 ⟨hs_le, hle_free.trans (card_le_card he.free_subset)⟩,
            mem_filter.2 ⟨mem_univ _, hd, rfl⟩⟩
        exact randomRestrictionWeight_eq_zero_of_not_extends hext
    · intro S₁ _ S₂ _ hne
      change Disjoint _ _
      rw [disjoint_left]; intro ρ h1 h2
      exact hne ((mem_filter.1 h1).2.2.symm.trans (mem_filter.1 h2).2.2)
  rw [hpartS]
  calc ∑ S ∈ Icc s (#ρ₀.free), _
      ≤ ∑ S ∈ Icc s (#ρ₀.free), (1 / 2 : ℝ) ^ S :=
        sum_le_sum fun S hS ↦ hbyS S (mem_Icc.1 hS).1
    _ ≤ 2 * (1 / 2 : ℝ) ^ s := by
        by_cases hMs : s ≤ #ρ₀.free
        · have hexact : ∀ K : ℕ, s ≤ K →
              ∑ S ∈ Icc s K, (1 / 2 : ℝ) ^ S = 2 * (1 / 2 : ℝ) ^ s - (1 / 2 : ℝ) ^ K := by
            intro K hK
            induction K, hK using Nat.le_induction with
            | base => simp; ring
            | succ K hK ihK =>
              have h2 : Icc s (K + 1) = insert (K + 1) (Icc s K) := by
                ext x; simp only [mem_Icc, mem_insert]; omega
              rw [h2, sum_insert (by simp), ihK, pow_succ]
              ring
          rw [hexact (#ρ₀.free) hMs]
          linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (#ρ₀.free)]
        · have hemp : Icc s (#ρ₀.free) = ∅ := by ext x; simp; omega
          rw [hemp, sum_empty]; positivity

/-- Expected binomial moment of the common partial tree depth under `ρ ~ R_p(ρ₀)`:
`∑ ρ, randomRestrictionWeight p ρ₀ ρ * C((commonPartialTree ℱ q ρ).depth, j) ≤ (3 * q)^j`. -/
theorem sum_randomRestrictionWeight_choose_commonPartialTree_depth_le {m w q : ℕ}
    (hm : m ≤ 2 ^ q) (hw : 1 ≤ w) (hq : 1 ≤ q) {ℱ : Fin m → DNF ι}
    (hk : ∀ r, ∀ t ∈ ℱ r, t.length ≤ w) (hnd : ∀ r, ∀ t ∈ ℱ r, (t.map Prod.fst).Nodup)
    (ρ₀ : PartialAssignment ι) (j : ℕ) :
    ∑ ρ : PartialAssignment ι,
        randomRestrictionWeight (1 / (256 * (w : ℝ))) ρ₀ ρ *
          (Nat.choose (commonPartialTree ℱ q ρ).depth j : ℝ) ≤
      (3 * (q : ℝ)) ^ j := by
  set p : ℝ := 1 / (256 * (w : ℝ))
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hw_pos : (0 : ℝ) < w := by linarith
  have hp_pos : 0 < p := by positivity
  have hp_le : p ≤ 1 := by
    dsimp [p]; rw [div_le_one (by positivity)]; linarith
  cases j with
  | zero =>
    simp [sum_randomRestrictionWeight]
  | succ j =>
    have hpt (ρ : PartialAssignment ι) :
        (Nat.choose (commonPartialTree ℱ q ρ).depth (j + 1) : ℝ) ≤
          (Nat.choose q (j + 1) : ℝ) +
            ∑ t ∈ Icc (q + 1) (Fintype.card ι),
              if t ≤ (commonPartialTree ℱ q ρ).depth then (Nat.choose (t - 1) j : ℝ) else 0 := by
      have h1 : (Nat.choose (commonPartialTree ℱ q ρ).depth (j + 1) : ℝ) ≤
          (Nat.choose q (j + 1) : ℝ) +
            ∑ t ∈ Icc (q + 1) (commonPartialTree ℱ q ρ).depth, (Nat.choose (t - 1) j : ℝ) := by
        exact_mod_cast choose_le_choose_add_sum_Icc (D := (commonPartialTree ℱ q ρ).depth)
          (q := q) (Nat.succ_pos j)
      refine h1.trans (add_le_add le_rfl ?_)
      rw [← sum_filter]
      have hD_le : (commonPartialTree ℱ q ρ).depth ≤ Fintype.card ι :=
        (depth_commonPartialTree_le_card_free hnd hq ρ).trans (card_le_univ _)
      have hsub : Icc (q + 1) (commonPartialTree ℱ q ρ).depth ⊆
          (Icc (q + 1) (Fintype.card ι)).filter (fun t ↦ t ≤
            (commonPartialTree ℱ q ρ).depth) := by
        intro t ht
        obtain ⟨ht1, ht2⟩ := mem_Icc.1 ht
        exact mem_filter.2 ⟨mem_Icc.2 ⟨ht1, ht2.trans hD_le⟩, ht2⟩
      exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    have hsum_le : ∑ ρ : PartialAssignment ι,
          randomRestrictionWeight p ρ₀ ρ *
            (Nat.choose (commonPartialTree ℱ q ρ).depth (j + 1) : ℝ) ≤
        (Nat.choose q (j + 1) : ℝ) + 2 := by
      calc ∑ ρ, randomRestrictionWeight p ρ₀ ρ *
              (Nat.choose (commonPartialTree ℱ q ρ).depth (j + 1) : ℝ)
          ≤ ∑ ρ, randomRestrictionWeight p ρ₀ ρ * ((Nat.choose q (j + 1) : ℝ) +
              ∑ t ∈ Icc (q + 1) (Fintype.card ι),
                if t ≤ (commonPartialTree ℱ q ρ).depth then (Nat.choose (t - 1) j : ℝ) else 0) :=
            sum_le_sum fun ρ _ ↦
              mul_le_mul_of_nonneg_left (hpt ρ)
                (randomRestrictionWeight_nonneg hp_pos.le hp_le ρ₀ ρ)
        _ = (Nat.choose q (j + 1) : ℝ) * (∑ ρ, randomRestrictionWeight p ρ₀ ρ) +
              ∑ t ∈ Icc (q + 1) (Fintype.card ι), (Nat.choose (t - 1) j : ℝ) *
                ∑ ρ with t ≤ (commonPartialTree ℱ q ρ).depth,
                  randomRestrictionWeight p ρ₀ ρ := by
            simp_rw [mul_add, sum_add_distrib, ← sum_mul, mul_comm _ (Nat.choose q (j + 1) : ℝ)]
            congr 1
            simp_rw [mul_sum]
            rw [sum_comm]
            refine sum_congr rfl fun t _ ↦ ?_
            rw [sum_filter]
            refine sum_congr rfl fun ρ _ ↦ ?_
            split_ifs <;> ring
        _ ≤ (Nat.choose q (j + 1) : ℝ) +
              ∑ t ∈ Icc (q + 1) (Fintype.card ι),
                (Nat.choose (t - 1) j : ℝ) * (2 * (1 / 2 : ℝ) ^ t) := by
            rw [sum_randomRestrictionWeight, mul_one]
            refine add_le_add le_rfl (sum_le_sum fun t ht ↦ ?_)
            have ht1 : 1 ≤ t := by have := (mem_Icc.1 ht).1; omega
            exact mul_le_mul_of_nonneg_left
              (sum_randomRestrictionWeight_commonPartialTree_depth_ge_le hm hw hq hk hnd ρ₀ ht1)
              (Nat.cast_nonneg _)
        _ ≤ (Nat.choose q (j + 1) : ℝ) + 2 := by
            refine add_le_add le_rfl ?_
            have hfac : ∑ t ∈ Icc (q + 1) (Fintype.card ι),
                  (Nat.choose (t - 1) j : ℝ) * (2 * (1 / 2 : ℝ) ^ t) =
                2 * ∑ t ∈ Icc (q + 1) (Fintype.card ι),
                  (Nat.choose (t - 1) j : ℝ) * (1 / 2 : ℝ) ^ t := by
              rw [mul_sum]; refine sum_congr rfl fun _ _ ↦ by ring
            rw [hfac]
            have hsub_Icc : ∑ t ∈ Icc (q + 1) (Fintype.card ι),
                  (Nat.choose (t - 1) j : ℝ) * (1 / 2 : ℝ) ^ t ≤
                ∑ t ∈ Icc (j + 1) (Fintype.card ι),
                  (Nat.choose (t - 1) j : ℝ) * (1 / 2 : ℝ) ^ t := by
              by_cases hqj : j + 1 ≤ q + 1
              · refine sum_le_sum_of_subset_of_nonneg (fun t ht ↦ ?_) (fun _ _ _ ↦ by positivity)
                simp only [mem_Icc] at ht ⊢; omega
              · have hsplit : ∀ t ∈ Icc (q + 1) (Fintype.card ι),
                    t < j + 1 → (Nat.choose (t - 1) j : ℝ) * (1 / 2 : ℝ) ^ t = 0 := by
                  intro t _ hlt
                  rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
                calc ∑ t ∈ Icc (q + 1) (Fintype.card ι),
                        (Nat.choose (t - 1) j : ℝ) * (1 / 2 : ℝ) ^ t
                    = ∑ t ∈ (Icc (q + 1) (Fintype.card ι)).filter (j + 1 ≤ ·),
                        (Nat.choose (t - 1) j : ℝ) * (1 / 2 : ℝ) ^ t := by
                      symm; refine sum_subset (filter_subset _ _) fun t ht hnot ↦ ?_
                      have hlt : t < j + 1 :=
                        Nat.lt_of_not_le fun hle ↦ hnot (mem_filter.2 ⟨ht, hle⟩)
                      exact hsplit t ht hlt
                  _ ≤ ∑ t ∈ Icc (j + 1) (Fintype.card ι),
                        (Nat.choose (t - 1) j : ℝ) * (1 / 2 : ℝ) ^ t := by
                      refine sum_le_sum_of_subset_of_nonneg (fun t ht ↦ ?_)
                        (fun _ _ _ ↦ by positivity)
                      obtain ⟨ht1, ht2⟩ := mem_filter.1 ht
                      exact mem_Icc.2 ⟨ht2, (mem_Icc.1 ht1).2⟩
            have h1 : ∑ t ∈ Icc (j + 1) (Fintype.card ι),
                (Nat.choose (t - 1) j : ℝ) * (1 / 2 : ℝ) ^ t ≤ 1 := by
              simpa only [Nat.add_sub_cancel] using
                sum_choose_mul_inv_two_pow_le (j + 1) (Fintype.card ι) (Nat.succ_pos j)
            linarith
    refine hsum_le.trans ?_
    have hch : (Nat.choose q (j + 1) : ℝ) ≤ (q : ℝ) ^ (j + 1) := by
      exact_mod_cast Nat.choose_le_pow q (j + 1)
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hqpow : (1 : ℝ) ≤ (q : ℝ) ^ (j + 1) := one_le_pow₀ hq1
    have h3pow : (3 : ℝ) ≤ (3 : ℝ) ^ (j + 1) := by
      calc (3 : ℝ) = 3 ^ 1 := (pow_one 3).symm
        _ ≤ 3 ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (Nat.succ_pos j)
    rw [mul_pow]
    nlinarith

end MultiSwitching

end PaperLib.Computability
