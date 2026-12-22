module

public import PaperLib.ModelTheory.FiniteModelTheory.PosetStructure

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Incidence Cycles and High-Girth Relational Structures (Sparse Incomparability)

This module defines incidence cycles (Berge cycles in the bipartite vertex-tuple incidence
multigraph, including length-`1` self-loops arising from repeated coordinates in a single active
tuple) and girth for Boolean relational structures, and proves the Feder--Vardi / Nešetřil--Rödl
sparse incomparability theorem under standard Lean axioms: for every finite signature `σ`, all
finite Boolean `σ`-structures `G` and `H` with `G ↛ H`, and every `l : ℕ`, there exists a finite
Boolean `σ`-structure `G'` admitting a homomorphism `G' → G`, admitting no homomorphism `G' → H`,
and containing no incidence cycle of length strictly less than `l`. As an immediate corollary, if
`G` is a finite core containing an incidence cycle and `G ↛ H`, there exists `G'` strictly below `G`
in the homomorphism preorder (`G' → G` and `G ↛ G'`) with `G' ↛ H`.

## Main definitions

* `PaperLib.RelStruct.Hyperedge`: tagged active tuples `⟨r, t⟩` of a Boolean relational structure
  with `G.interp r t = true`.
* `PaperLib.RelStruct.HasIncidenceCycle`: existence of an incidence (Berge) cycle of length `m ≥ 1`
  in a Boolean relational structure.
* `PaperLib.RelStruct.HasCycle`: existence of an incidence cycle of some length `m ≥ 1`.
* `PaperLib.RelStruct.HasGirthAtLeast`: absence of all incidence cycles of length strictly less than
  `l`.

## Main results

* `PaperLib.RelStruct.hasIncidenceCycle_one_iff`: a length-`1` incidence cycle is equivalently an
  active tuple with a repeated coordinate (`¬ Function.Injective t`).
* `PaperLib.RelStruct.hasIncidenceCycle_iff_of_two_le`: for `m ≥ 2`, an incidence cycle of length
  `m` is equivalently `m` distinct vertices `x₀, ..., x_{m-1}` and `m` distinct active tuples
  `e₀, ..., e_{m-1}` with `x_j, x_{(j+1) mod m} ∈ Set.range e_j` for all `j`.
* `PaperLib.RelStruct.HasIncidenceCycle.of_injective_hom`: injective homomorphisms preserve
  incidence cycles of every length.
* `PaperLib.FinRelStruct.exists_highGirth_hom_and_not_hom`: sparse incomparability lemma for finite
  Boolean relational structures (via the probabilistic method with deletion on random `N`-lifts).
* `PaperLib.FinRelStruct.exists_highGirth_hom_iff`: for any finite Boolean `σ`-structures `G, H` and
  `l : ℕ`, there exists `G'` of girth at least `l` with `G' → G` and `(G' → H ↔ G → H)`.
* `PaperLib.FinRelStruct.exists_strict_hom_below_of_isCore_of_hasCycle`: a finite Boolean core with
  an incidence cycle and `G ↛ H` admits `G'` with `G' → G`, `G ↛ G'`, and `G' ↛ H`.

## References

* T. Feder and M. Y. Vardi, *The computational structure of monotone monadic SNP and constraint
  satisfaction: A study through Datalog and group theory*, SIAM Journal on Computing 28(1):57--104,
  1998, doi:10.1137/S0097539794266766 (Theorem 5).
* J. Nešetřil and V. Rödl, *Chromatically optimal rigid graphs*, Journal of Combinatorial Theory,
  Series B 46(2):133--141, 1989, doi:10.1016/0095-8956(89)90039-7.
* P. Hell and J. Nešetřil, *Graphs and Homomorphisms*, Oxford University Press, 2004,
  ISBN 978-0-19-852817-3 (Section 3.7).
* Alexey Barsukov, Mamadou Moustapha Kanté, *Generalisations of Matrix Partitions : Complexity
  and Obstructions*, arXiv:2107.13809 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

open Function
open scoped BigOperators

namespace RelStruct

section IncidenceCycles

variable {ι : Type*} {ar : ι → ℕ} {V W : Type*}

/-- A tagged active tuple of a Boolean relational structure `G`, recording a relation symbol
`sym : ι`, a tuple `tuple : Fin (ar sym) → V`, and a proof `active` that
`G.interp sym tuple = true`. -/
@[ext]
structure Hyperedge (G : RelStruct ar Bool V) where
  /-- Relation symbol index. -/
  sym : ι
  /-- Vertex tuple of arity `ar sym`. -/
  tuple : Fin (ar sym) → V
  /-- Proof that `tuple` lies in the active relation `G.interp sym`. -/
  active : G.interp sym tuple = true

/-- Push an active tuple forward along a Boolean homomorphism. -/
@[expose] def Hom.mapHyperedge {G : RelStruct ar Bool V} {H : RelStruct ar Bool W}
    (f : G.Hom H) (e : G.Hyperedge) : H.Hyperedge where
  sym := e.sym
  tuple := f ∘ e.tuple
  active := f.map_bool e.active

/-- An injective Boolean homomorphism induces an injective map on `Hyperedge`. -/
theorem Hom.mapHyperedge_injective {G : RelStruct ar Bool V} {H : RelStruct ar Bool W}
    (f : G.Hom H) (hf : Injective f) : Injective f.mapHyperedge := by
  rintro ⟨r₁, t₁, h₁⟩ ⟨r₂, t₂, h₂⟩ heq
  have hr : r₁ = r₂ := congrArg Hyperedge.sym heq
  subst hr
  have ht : f ∘ t₁ = f ∘ t₂ := by
    simpa [Hom.mapHyperedge] using heq
  have : t₁ = t₂ := funext fun i ↦ hf (congrFun ht i)
  subst this
  rfl

/-- Cyclic successor index `(j + 1) mod m` in `Fin m`. -/
@[expose] def cycleNext {m : ℕ} (j : Fin m) : Fin m :=
  ⟨(j.val + 1) % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos j).ne')⟩

@[simp] theorem cycleNext_val {m : ℕ} (j : Fin m) : (cycleNext j).val = (j.val + 1) % m := rfl

/-- For `m ≥ 2`, `cycleNext j ≠ j` for every `j : Fin m`. -/
theorem cycleNext_ne_self {m : ℕ} (hm : 2 ≤ m) (j : Fin m) : cycleNext j ≠ j := by
  intro heq
  have hval : (j.val + 1) % m = j.val := congrArg Fin.val heq
  by_cases hlast : j.val + 1 < m
  · rw [Nat.mod_eq_of_lt hlast] at hval; omega
  · have : j.val + 1 = m := by omega
    rw [this, Nat.mod_self] at hval; omega

/-- A Boolean relational structure `G` contains an **incidence cycle** (Berge cycle) of length `m`
if `m ≥ 1` and there exist `m` pairwise distinct vertices `x : Fin m → V`, `m` pairwise distinct
active tuples `e : Fin m → G.Hyperedge`, and distinct coordinate positions `p j ≠ q j` in each
`e j` connecting `x j` to `x ((j + 1) mod m)`. For `m = 1` this captures active tuples with a
repeated vertex (self-loops); for `m ≥ 2` it captures classical Berge cycles of length `m`. -/
@[expose] def HasIncidenceCycle (G : RelStruct ar Bool V) (m : ℕ) : Prop :=
  ∃ (_ : 1 ≤ m) (x : Fin m → V) (e : Fin m → G.Hyperedge)
    (p q : ∀ j : Fin m, Fin (ar (e j).sym)),
    Injective x ∧ Injective e ∧
    ∀ j : Fin m, p j ≠ q j ∧ (e j).tuple (p j) = x j ∧ (e j).tuple (q j) = x (cycleNext j)

/-- No structure contains an incidence cycle of length `0`. -/
@[simp] theorem not_hasIncidenceCycle_zero (G : RelStruct ar Bool V) :
    ¬ G.HasIncidenceCycle 0 := by
  rintro ⟨h, _⟩; omega

/-- Every active tuple appearing in an incidence cycle has arity at least `2`. -/
theorem two_le_arity_of_ne_fin {k : ℕ} (p q : Fin k) (hpq : p ≠ q) : 2 ≤ k := by
  have : p.val ≠ q.val := fun h ↦ hpq (Fin.ext h)
  omega

/-- A length-`1` incidence cycle is equivalently an active tuple with a repeated coordinate. -/
theorem hasIncidenceCycle_one_iff (G : RelStruct ar Bool V) :
    G.HasIncidenceCycle 1 ↔ ∃ (r : ι) (t : Fin (ar r) →
      V), G.interp r t = true ∧ ¬ Injective t := by
  constructor
  · rintro ⟨_, x, e, p, q, _, _, h⟩
    obtain ⟨hpq, hp, hq⟩ := h 0
    have h0 : cycleNext (0 : Fin 1) = 0 := Subsingleton.elim _ _
    rw [h0] at hq
    exact ⟨(e 0).sym, (e 0).tuple, (e 0).active, fun hinj ↦ hpq (hinj (hp.trans hq.symm))⟩
  · rintro ⟨r, t, ht, hninj⟩
    rw [Function.Injective] at hninj
    push Not at hninj
    obtain ⟨p₀, q₀, hpq_eq, hpq_ne⟩ := hninj
    refine ⟨le_rfl, fun _ ↦ t p₀, fun _ ↦ ⟨r, t, ht⟩, fun _ ↦ p₀, fun _ ↦ q₀,
      Function.injective_of_subsingleton _, Function.injective_of_subsingleton _, fun _ ↦ ?_⟩
    exact ⟨hpq_ne, rfl, hpq_eq.symm⟩

/-- For `m ≥ 2`, `G.HasIncidenceCycle m` holds iff there exist `m` distinct vertices `x` and `m`
distinct active tuples `e` such that each `e j` contains both `x j` and `x (cycleNext j)`. -/
theorem hasIncidenceCycle_iff_of_two_le (G : RelStruct ar Bool V) {m : ℕ} (hm : 2 ≤ m) :
    G.HasIncidenceCycle m ↔
      ∃ (x : Fin m → V) (e : Fin m → G.Hyperedge),
        Injective x ∧ Injective e ∧
        ∀ j : Fin m, x j ∈ Set.range (e j).tuple ∧ x (cycleNext j) ∈ Set.range (e j).tuple := by
  constructor
  · rintro ⟨_, x, e, p, q, hx, he, h⟩
    exact ⟨x, e, hx, he, fun j ↦ ⟨⟨p j, (h j).2.1⟩, ⟨q j, (h j).2.2⟩⟩⟩
  · rintro ⟨x, e, hx, he, hmem⟩
    choose p hp using fun j ↦ (hmem j).1
    choose q hq using fun j ↦ (hmem j).2
    refine ⟨by omega, x, e, p, q, hx, he, fun j ↦ ⟨?_, hp j, hq j⟩⟩
    intro heq
    have hxeq : x j = x (cycleNext j) := by rw [← hp j, heq, hq j]
    exact cycleNext_ne_self hm j (hx hxeq).symm

/-- A Boolean structure `G` **has a cycle** if it contains an incidence cycle of some length
`m ≥ 1`. -/
@[expose] def HasCycle (G : RelStruct ar Bool V) : Prop :=
  ∃ m : ℕ, G.HasIncidenceCycle m

/-- A Boolean structure `G` has **girth at least `l`** if it contains no incidence cycle of length
strictly less than `l`. -/
@[expose] def HasGirthAtLeast (G : RelStruct ar Bool V) (l : ℕ) : Prop :=
  ∀ m : ℕ, m < l → ¬ G.HasIncidenceCycle m

/-- Monotonicity of `HasGirthAtLeast` in the girth threshold. -/
theorem HasGirthAtLeast.mono {G : RelStruct ar Bool V} {l₁ l₂ : ℕ}
    (h : G.HasGirthAtLeast l₂) (hle : l₁ ≤ l₂) : G.HasGirthAtLeast l₁ :=
  fun m hm ↦ h m (hm.trans_le hle)

/-- Injective Boolean homomorphisms push incidence cycles forward, preserving their length. -/
theorem HasIncidenceCycle.of_injective_hom {G : RelStruct ar Bool V} {H : RelStruct ar Bool W}
    {m : ℕ} (hc : G.HasIncidenceCycle m) (f : G.Hom H) (hf : Injective f) :
    H.HasIncidenceCycle m := by
  rcases hc with ⟨hm, x, e, p, q, hx, he, h⟩
  refine ⟨hm, f ∘ x, f.mapHyperedge ∘ e, p, q, hf.comp hx,
    (f.mapHyperedge_injective hf).comp he, fun j ↦ ?_⟩
  rcases h j with ⟨hpq, hp, hq⟩
  exact ⟨hpq, congrArg f hp, congrArg f hq⟩

/-- Relational isomorphisms preserve incidence cycles of every length. -/
theorem Iso.hasIncidenceCycle_iff {G : RelStruct ar Bool V} {H : RelStruct ar Bool W}
    (e : G.Iso H) (m : ℕ) : G.HasIncidenceCycle m ↔ H.HasIncidenceCycle m :=
  ⟨fun h ↦ h.of_injective_hom e.toHom e.toEquiv.injective,
   fun h ↦ h.of_injective_hom e.symm.toHom e.symm.toEquiv.injective⟩

/-- Relational isomorphisms preserve `HasGirthAtLeast`. -/
theorem Iso.hasGirthAtLeast_iff {G : RelStruct ar Bool V} {H : RelStruct ar Bool W}
    (e : G.Iso H) (l : ℕ) : G.HasGirthAtLeast l ↔ H.HasGirthAtLeast l :=
  forall₂_congr fun m _ ↦ not_congr (e.hasIncidenceCycle_iff m)

/-- A structure in which all active tuples have arity at most `1` has no incidence cycles. -/
theorem not_hasIncidenceCycle_of_arity_le_one {G : RelStruct ar Bool V}
    (har : ∀ r t, G.interp r t = true → ar r ≤ 1) (m : ℕ) : ¬ G.HasIncidenceCycle m := by
  rintro ⟨hm, _, e, p, q, _, _, h⟩
  let j0 : Fin m := ⟨0, hm⟩
  have h2 : 2 ≤ ar (e j0).sym := two_le_arity_of_ne_fin (p j0) (q j0) (h j0).1
  have h1 : ar (e j0).sym ≤ 1 := har (e j0).sym (e j0).tuple (e j0).active
  omega

/-- Substructure of `G` retaining only active tuples of arity at most `1`. -/
def unaryPart (G : RelStruct ar Bool V) : RelStruct ar Bool V where
  interp r t := decide (ar r ≤ 1) && G.interp r t

/-- The identity map is a homomorphism `G.unaryPart → G`. -/
def unaryPartHom (G : RelStruct ar Bool V) : G.unaryPart.Hom G where
  toFun := id
  map_rel' r t := by
    rw [Bool.le_iff_imp]
    simp only [unaryPart, Bool.and_eq_true]
    exact And.right

/-- `G.unaryPart` contains no incidence cycle of any length, hence has girth at least `l` for every
`l`. -/
theorem hasGirthAtLeast_unaryPart (G : RelStruct ar Bool V) (l : ℕ) :
    G.unaryPart.HasGirthAtLeast l := by
  intro m _
  refine not_hasIncidenceCycle_of_arity_le_one (fun r t ht ↦ ?_) m
  simp only [unaryPart, Bool.and_eq_true, decide_eq_true_eq] at ht
  exact ht.1

end IncidenceCycles

end RelStruct

/-! ### Independent Bernoulli Product Weights on Finite Types -/

section BernoulliWeights

/-- Product probability weight of a Boolean configuration `ω : α → Bool` with independent marginal
probabilities `p : α → ℚ`. -/
private def bernWt {α : Type*} [Fintype α] (p : α → ℚ) (ω : α → Bool) : ℚ :=
  ∏ a : α, if ω a then p a else 1 - p a

private theorem bernWt_nonneg {α : Type*} [Fintype α] {p : α → ℚ}
    (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∀ a, p a ≤ 1) (ω : α → Bool) : 0 ≤ bernWt p ω :=
  Finset.prod_nonneg fun a _ ↦ by split_ifs <;> linarith [hp0 a, hp1 a]

/-- Factorization of expectation of a multiplicative observable under independent Bernoulli weights.
-/
private theorem sum_bernWt_mul_prod {α : Type*} [Fintype α] [DecidableEq α] (p : α → ℚ)
    (f : α → Bool → ℚ) :
    (∑ ω : α → Bool, bernWt p ω * ∏ a : α, f a (ω a)) =
      ∏ a : α, (p a * f a true + (1 - p a) * f a false) := by
  have hmul : ∀ ω : α → Bool,
      bernWt p ω * (∏ a : α, f a (ω a)) =
        ∏ a : α, ((if ω a then p a else 1 - p a) * f a (ω a)) :=
    fun ω ↦ Finset.prod_mul_distrib.symm
  simp_rw [hmul]
  rw [← Fintype.prod_sum (f := fun a (b : Bool) ↦ (if b = true then p a else 1 - p a) * f a b)]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  simp [Fintype.univ_bool]

private theorem sum_bernWt {α : Type*} [Fintype α] [DecidableEq α] (p : α → ℚ) :
    (∑ ω : α → Bool, bernWt p ω) = 1 := by
  have h := sum_bernWt_mul_prod p (fun _ _ ↦ 1)
  simp only [Finset.prod_const_one, mul_one, add_sub_cancel] at h
  exact h

private theorem sum_bernWt_all_true {α : Type*} [Fintype α] [DecidableEq α] (p : α → ℚ)
    (S : Finset α) :
    (∑ ω : α → Bool, if ∀ a ∈ S, ω a = true then bernWt p ω else 0) = ∏ a ∈ S, p a := by
  have hind : ∀ ω : α → Bool,
      (if ∀ a ∈ S, ω a = true then bernWt p ω else 0) =
        bernWt p ω * ∏ a : α, (if a ∈ S then (if ω a then (1 : ℚ) else 0) else 1) := by
    intro ω
    split_ifs with hS
    · have hprod : (∏ a : α, if a ∈ S then (if ω a then (1 : ℚ) else 0) else 1) = 1 :=
        Finset.prod_eq_one fun a _ ↦ by
          by_cases ha : a ∈ S
          · simp [ha, hS a ha]
          · simp [ha]
      rw [hprod, mul_one]
    · push Not at hS
      obtain ⟨a₀, ha₀, hω₀⟩ := hS
      have hzero : (∏ a : α, if a ∈ S then (if ω a then (1 : ℚ) else 0) else 1) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ a₀) (by
          have hf : ω a₀ = false := Bool.eq_false_iff.mpr hω₀
          simp [ha₀, hf])
      rw [hzero, mul_zero]
  simp_rw [hind]
  rw [sum_bernWt_mul_prod p (fun a b ↦ if a ∈ S then (if b = true then (1 : ℚ) else 0) else 1)]
  have hprod : (∏ a : α, (p a * (if a ∈ S then if true = true then (1 : ℚ) else 0 else 1) +
        (1 - p a) * (if a ∈ S then if false = true then (1 : ℚ) else 0 else 1))) =
      ∏ a : α, if a ∈ S then p a else 1 :=
    Finset.prod_congr rfl fun a _ ↦ by by_cases ha : a ∈ S <;> simp [ha]
  rw [hprod, ← Finset.prod_filter]
  congr 1
  ext a; simp

/-- Rational moment tail bound for the sum of independent Bernoulli variables on a subset `S` with
common probability `q ∈ [0, 1]`: `Pr[|{a ∈ S | ω a = true}| ≤ D] ≤ 2 ^ D * (1 - q / 2) ^ |S|`. -/
private theorem sum_bernWt_card_true_le {α : Type*} [Fintype α] [DecidableEq α] {p : α → ℚ}
    (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∀ a, p a ≤ 1) (S : Finset α) {q : ℚ}
    (hSq : ∀ a ∈ S, p a = q) (D : ℕ) :
    (∑ ω : α → Bool, if (S.filter fun a ↦ ω a = true).card ≤ D then bernWt p ω else 0) ≤
      (2 : ℚ) ^ D * (1 - q / 2) ^ S.card := by
  let f : α → Bool → ℚ := fun a b ↦ if a ∈ S then (if b then 1 / 2 else 1) else 1
  have hpoint : ∀ ω : α → Bool,
      (if (S.filter fun a ↦ ω a = true).card ≤ D then bernWt p ω else 0) ≤
        (2 : ℚ) ^ D * (bernWt p ω * ∏ a : α, f a (ω a)) := by
    intro ω
    have hw : 0 ≤ bernWt p ω := bernWt_nonneg hp0 hp1 ω
    have hprod_eq : (∏ a : α, f a (ω a)) =
        (1 / 2 : ℚ) ^ (S.filter fun a ↦ ω a = true).card := by
      have h1 : (∏ a : α, f a (ω a)) =
          ∏ a ∈ S.filter (fun a ↦ ω a = true), (1 / 2 : ℚ) := by
        have hflt : (Finset.univ.filter fun a : α ↦ a ∈ S ∧ ω a = true) =
            S.filter (fun a ↦ ω a = true) := by ext a; simp
        rw [← hflt, Finset.prod_filter]
        refine Finset.prod_congr rfl fun a _ ↦ ?_
        by_cases ha : a ∈ S <;> cases hω : ω a <;> simp [f, ha]
      rw [h1, Finset.prod_const]
    split_ifs with hle
    · rw [hprod_eq]
      let c := (S.filter fun a ↦ ω a = true).card
      have hge1 : (1 : ℚ) ≤ (2 : ℚ) ^ D * (1 / 2 : ℚ) ^ c := by
        have hpow : (2 : ℚ) ^ c ≤ (2 : ℚ) ^ D :=
          pow_le_pow_right₀ (by norm_num) hle
        have hmul : (2 : ℚ) ^ c * (1 / 2 : ℚ) ^ c = 1 := by
          rw [← mul_pow]; norm_num
        calc (1 : ℚ) = (2 : ℚ) ^ c * (1 / 2 : ℚ) ^ c := hmul.symm
          _ ≤ (2 : ℚ) ^ D * (1 / 2 : ℚ) ^ c := mul_le_mul_of_nonneg_right hpow (by positivity)
      calc bernWt p ω = bernWt p ω * 1 := (mul_one _).symm
        _ ≤ bernWt p ω * ((2 : ℚ) ^ D * (1 / 2 : ℚ) ^ c) := mul_le_mul_of_nonneg_left hge1 hw
        _ = (2 : ℚ) ^ D * (bernWt p ω * (1 / 2 : ℚ) ^ c) := by ring
    · rw [hprod_eq]; positivity
  calc (∑ ω : α → Bool, if (S.filter fun a ↦ ω a = true).card ≤ D then bernWt p ω else 0)
      ≤ ∑ ω : α → Bool, (2 : ℚ) ^ D * (bernWt p ω * ∏ a : α, f a (ω a)) :=
        Finset.sum_le_sum fun ω _ ↦ hpoint ω
    _ = (2 : ℚ) ^ D * ∏ a : α, (p a * f a true + (1 - p a) * f a false) := by
        rw [← Finset.mul_sum, sum_bernWt_mul_prod]
    _ = (2 : ℚ) ^ D * (1 - q / 2) ^ S.card := by
        congr 1
        have hfac : ∀ a : α,
            p a * f a true + (1 - p a) * f a false = if a ∈ S then 1 - q / 2 else 1 := by
          intro a
          by_cases ha : a ∈ S
          · have hft : f a true = 1 / 2 := by simp [f, ha]
            have hff : f a false = 1 := by simp [f, ha]
            rw [hft, hff, hSq a ha]; simp [ha]; ring
          · simp [f, ha]
        simp_rw [hfac, ← Finset.prod_filter]
        have : Finset.univ.filter (· ∈ S) = S := by ext a; simp
        rw [this, Finset.prod_const]

/-- Pure rational decay bound `(1 - u) ^ Q ≤ (1 / 2) ^ d` via Bernoulli's inequality whenever
`0 ≤ u ≤ 1`, `1 ≤ t * u`, and `d * t ≤ Q`. -/
private theorem one_sub_pow_le_half_pow {u : ℚ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {t d Q : ℕ} (htu : 1 ≤ (t : ℚ) * u) (hdQ : d * t ≤ Q) :
    (1 - u) ^ Q ≤ (1 / 2 : ℚ) ^ d := by
  have h1u_pos : 0 < 1 + u := by linarith
  by_cases hu_eq1 : u = 1
  · subst hu_eq1
    have ht1 : 1 ≤ t := by
      rcases t with _ | t'
      · norm_num at htu
      · omega
    rcases d with _ | d'
    · rcases Q with _ | Q' <;> simp
    · have hQ1 : Q ≠ 0 := by
        have : 1 * 1 ≤ (d' + 1) * t := Nat.mul_le_mul (by omega) ht1
        omega
      simp [zero_pow hQ1]
  have h1mu_pos : 0 < 1 - u := by
    have : u < 1 := lt_of_le_of_ne hu1 hu_eq1; linarith
  have hinv : 1 - u ≤ (1 + u)⁻¹ := by
    rw [← one_div, le_div_iff₀ h1u_pos]
    nlinarith [sq_nonneg u]
  have hbern : (2 : ℚ) ≤ (1 + u) ^ t := by
    calc (2 : ℚ) ≤ 1 + (t : ℚ) * u := by linarith
      _ ≤ (1 + u) ^ t := one_add_mul_le_pow (by linarith) t
  have ht_half : (1 - u) ^ t ≤ 1 / 2 := by
    calc (1 - u) ^ t ≤ ((1 + u)⁻¹) ^ t := pow_le_pow_left₀ h1mu_pos.le hinv t
      _ = ((1 + u) ^ t)⁻¹ := inv_pow _ _
      _ ≤ (2 : ℚ)⁻¹ := inv_anti₀ (by norm_num) hbern
      _ = 1 / 2 := by norm_num
  calc (1 - u) ^ Q ≤ (1 - u) ^ (d * t) :=
        pow_le_pow_of_le_one h1mu_pos.le (by linarith) hdQ
    _ = ((1 - u) ^ t) ^ d := by rw [mul_comm, pow_mul]
    _ ≤ (1 / 2 : ℚ) ^ d := pow_le_pow_left₀ (by positivity) ht_half d

/-- Markov's inequality for nonnegative observables on finite Bernoulli product spaces. -/
private theorem sum_bernWt_ge_le {α : Type*} [Fintype α] [DecidableEq α] {p : α → ℚ}
    (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∀ a, p a ≤ 1) (X : (α → Bool) → ℚ) (hX : ∀ ω, 0 ≤ X ω)
    {t : ℚ} (ht : 0 < t) [∀ ω, Decidable (t ≤ X ω)] :
    (∑ ω : α → Bool, if t ≤ X ω then bernWt p ω else 0) ≤
      (∑ ω : α → Bool, bernWt p ω * X ω) / t := by
  rw [le_div_iff₀ ht, Finset.sum_mul]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  have hw := bernWt_nonneg hp0 hp1 ω
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left h hw
  · rw [zero_mul]; exact mul_nonneg hw (hX ω)

end BernoulliWeights

/-! ### Probabilistic Random-Lift Construction for Sparse Incomparability -/

section SparseIncomparabilityProof

/-- Number of tuples `t : Fin k → W` taking prescribed values at two distinct indices `p ≠ q` is at
most `|W| ^ (k - 2)`. -/
private theorem card_tuples_fixing_two {W : Type*} [Fintype W] [DecidableEq W] {k : ℕ}
    (p q : Fin k) (hpq : p ≠ q) (u v : W) :
    (Finset.univ.filter fun t : Fin k → W ↦ t p = u ∧ t q = v).card ≤
      (Fintype.card W) ^ (k - 2) := by
  let S : Finset (Fin k) := (Finset.univ.erase p).erase q
  have hScard : S.card = k - 2 := by
    have hq_mem : q ∈ Finset.univ.erase p :=
      Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩
    rw [Finset.card_erase_of_mem hq_mem, Finset.card_erase_of_mem (Finset.mem_univ p),
      Finset.card_fin]
    omega
  let T : Finset (Fin k → W) := Finset.univ.filter fun t : Fin k → W ↦ t p = u ∧ t q = v
  let restrict : T → (S → W) := fun t s ↦ t.val s.val
  have hinj : Injective restrict := by
    rintro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ heq
    have h₁ : t₁ p = u ∧ t₁ q = v := (Finset.mem_filter.mp ht₁).2
    have h₂ : t₂ p = u ∧ t₂ q = v := (Finset.mem_filter.mp ht₂).2
    apply Subtype.ext; ext s; change t₁ s = t₂ s
    by_cases hsp : s = p
    · rw [hsp, h₁.1, h₂.1]
    · by_cases hsq : s = q
      · rw [hsq, h₁.2, h₂.2]
      · have hsS : s ∈ S :=
          Finset.mem_erase.mpr ⟨hsq, Finset.mem_erase.mpr ⟨hsp, Finset.mem_univ _⟩⟩
        exact congrFun heq ⟨s, hsS⟩
  calc T.card = Fintype.card T := (Fintype.card_coe T).symm
    _ ≤ Fintype.card (S → W) := Fintype.card_le_of_injective restrict hinj
    _ = (Fintype.card W) ^ (k - 2) := by rw [Fintype.card_fun, Fintype.card_coe, hScard]

/-- Pigeonhole principle on `Fin N → Fin h`: some fiber has size times `h` at least `N`. -/
private theorem exists_large_color_fiber {N h : ℕ} (hh : 1 ≤ h) (c : Fin N → Fin h) :
    ∃ y : Fin h, N ≤ (Finset.univ.filter fun a : Fin N ↦ c a = y).card * h := by
  by_contra hall
  push Not at hall
  have hsum : (∑ y : Fin h, (Finset.univ.filter fun a : Fin N ↦ c a = y).card) = N := by
    rw [← Finset.card_biUnion]
    · convert Finset.card_fin N
      ext a; simp
    · intro y₁ _ y₂ _ hne
      exact Finset.disjoint_left.mpr fun a h1 h2 ↦ hne <| by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact h1.symm.trans h2
  have hmul : (∑ y : Fin h, (Finset.univ.filter fun a : Fin N ↦ c a = y).card * h) <
      ∑ _y : Fin h, N :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, hh⟩, Finset.mem_univ _⟩ fun y _ ↦ hall y
  rw [← Finset.sum_mul, hsum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_comm] at hmul
  exact lt_irrefl _ hmul

/-- Candidate lifted higher-arity injective tuples in the `N`-lift `Fin G.numVerts × Fin N` of `G`.
-/
private abbrev LiftCand {σ : FinSignature} (G : FinRelStruct σ Bool) (N : ℕ) : Type :=
  { e : Σ i : Fin σ.numRels, Fin (σ.arity i) → Fin G.numVerts × Fin N //
      2 ≤ σ.arity e.1 ∧ Injective e.2 ∧ G.struct.interp e.1 (Prod.fst ∘ e.2) = true }

private noncomputable instance instFintypeLiftCand {σ : FinSignature} (G : FinRelStruct σ Bool)
    (N : ℕ) : Fintype (LiftCand G N) := by
  classical
  exact Subtype.fintype _

private instance instDecidableEqLiftCand {σ : FinSignature} (G : FinRelStruct σ Bool) (N : ℕ) :
    DecidableEq (LiftCand G N) :=
  inferInstance

/-- Boolean structure on `Fin G.numVerts × Fin N` realized by a Bernoulli configuration `ω` on
`LiftCand G N`, including all arity-`≤ 1` lifted active tuples deterministically. -/
private def liftStruct {σ : FinSignature} (G : FinRelStruct σ Bool) (N : ℕ)
    (ω : LiftCand G N → Bool) : RelStruct σ.arity Bool (Fin G.numVerts × Fin N) where
  interp i t :=
    if h1 : σ.arity i ≤ 1 then
      G.struct.interp i (Prod.fst ∘ t)
    else if hinj : Injective t then
      if hG : G.struct.interp i (Prod.fst ∘ t) = true then
        ω ⟨⟨i, t⟩, by dsimp only; omega, hinj, hG⟩
      else false
    else false

/-- First-coordinate projection is a homomorphism `liftStruct G N ω → G.struct`. -/
private def liftProjHom {σ : FinSignature} (G : FinRelStruct σ Bool) (N : ℕ)
    (ω : LiftCand G N → Bool) : (liftStruct G N ω).Hom G.struct where
  toFun := Prod.fst
  map_rel' i t := by
    rw [Bool.le_iff_imp]
    intro ht
    simp only [liftStruct] at ht
    split_ifs at ht with h1 hinj hG
    · exact ht
    · exact hG

/-- Every `liftStruct G N ω` is free of length-`1` incidence cycles because all active tuples of
arity `≥ 2` are injective. -/
private theorem not_hasIncidenceCycle_one_liftStruct {σ : FinSignature} (G : FinRelStruct σ Bool)
    (N : ℕ) (ω : LiftCand G N → Bool) : ¬ (liftStruct G N ω).HasIncidenceCycle 1 := by
  rw [RelStruct.hasIncidenceCycle_one_iff]
  rintro ⟨i, t, ht, hninj⟩
  by_cases h1 : σ.arity i ≤ 1
  · exact hninj fun p q _ ↦ Fin.ext (by omega)
  · by_cases hinj : Injective t
    · exact hninj hinj
    · simp [liftStruct, h1, hinj] at ht

/-- A candidate short cycle of length `2 ≤ m < L` in the `N`-lift of `G`. -/
private abbrev ShortCycle {σ : FinSignature} (G : FinRelStruct σ Bool) (N L : ℕ) : Type :=
  Σ m : { m : Fin L // 2 ≤ m.val },
    { d : (Fin m.val.val → Fin G.numVerts × Fin N) × (Fin m.val.val → LiftCand G N) //
      Injective d.1 ∧ Injective d.2 ∧
      ∀ j : Fin m.val.val, d.1 j ∈ Set.range (d.2 j).val.2 ∧
        d.1 (RelStruct.cycleNext j) ∈ Set.range (d.2 j).val.2 }

private noncomputable instance instFintypeShortCycle {σ : FinSignature} (G : FinRelStruct σ Bool)
    (N L : ℕ) : Fintype (ShortCycle G N L) := by
  classical
  exact Sigma.instFintype

private noncomputable instance instDecidableEqShortCycle {σ : FinSignature}
    (G : FinRelStruct σ Bool) (N L : ℕ) : DecidableEq (ShortCycle G N L) :=
  Classical.decEq _

private def shortCycleActive {σ : FinSignature} {G : FinRelStruct σ Bool} {N L : ℕ}
    (c : ShortCycle G N L) (ω : LiftCand G N → Bool) : Bool :=
  decide (∀ j : Fin c.1.val.val, ω (c.2.val.2 j) = true)

/-- First edge of a `ShortCycle`, deleted in the alteration step. -/
private def shortCycleFirstEdge {σ : FinSignature} {G : FinRelStruct σ Bool} {N L : ℕ}
    (c : ShortCycle G N L) : LiftCand G N :=
  c.2.val.2 ⟨0, by have := c.1.property; omega⟩

/-- Marked candidate edge joining prescribed vertices `u` and `v` at distinct positions `p ≠ q`. -/
private abbrev MarkedEdge {σ : FinSignature} (G : FinRelStruct σ Bool) (N : ℕ)
    (u v : Fin G.numVerts × Fin N) : Type :=
  { z : Σ e : LiftCand G N, Fin (σ.arity e.val.1) × Fin (σ.arity e.val.1) //
    z.2.1 ≠ z.2.2 ∧ z.1.val.2 z.2.1 = u ∧ z.1.val.2 z.2.2 = v }

/-- Sum of edge probabilities `M / N^(ar - 1)` over all marked candidate edges between two fixed
vertices `u, v` is at most `B * M / N`. -/
private theorem sum_markedEdge_prob_le {σ : FinSignature} (G : FinRelStruct σ Bool) {N M : ℕ}
    (hN : 1 ≤ N) (u v : Fin G.numVerts × Fin N) :
    let p : LiftCand G N → ℚ := fun e ↦ (M : ℚ) / ((N : ℚ) ^ (σ.arity e.val.1 - 1))
    let B : ℕ := ∑ i : Fin σ.numRels, (σ.arity i) ^ 2 * G.numVerts ^ (σ.arity i - 2)
    (∑ z : MarkedEdge G N u v, p z.val.1) ≤ (B : ℚ) * (M : ℚ) / (N : ℚ) := by
  classical
  intro p B
  have hNpos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hN
  let fiberSum (i : Fin σ.numRels) : ℚ :=
    if h2 : 2 ≤ σ.arity i then
      ∑ pq : { pq : Fin (σ.arity i) × Fin (σ.arity i) // pq.1 ≠ pq.2 },
        ∑ _t ∈ Finset.univ.filter
            (fun t : Fin (σ.arity i) → Fin G.numVerts × Fin N ↦ t pq.val.1 = u ∧ t pq.val.2 = v),
          (M : ℚ) / ((N : ℚ) ^ (σ.arity i - 1))
    else 0
  have hsplit : (∑ z : MarkedEdge G N u v, p z.val.1) ≤ ∑ i : Fin σ.numRels, fiberSum i := by
    have hpart : (∑ z : MarkedEdge G N u v, p z.val.1) =
        ∑ i : Fin σ.numRels,
          ∑ z ∈ Finset.univ.filter (fun z : MarkedEdge G N u v ↦ z.val.1.val.1 = i), p z.val.1 := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr (by ext z; simp) fun _ _ ↦ rfl
      · intro i₁ _ i₂ _ hne
        exact Finset.disjoint_left.mpr fun z h1 h2 ↦ hne <| by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact h1.symm.trans h2
    rw [hpart]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases h2 : 2 ≤ σ.arity i
    · simp only [fiberSum, h2, ↓reduceDIte, Finset.sum_const, nsmul_eq_mul]
      have hconst : ∀ z ∈ Finset.univ.filter (fun z : MarkedEdge G N u v ↦ z.val.1.val.1 = i),
          p z.val.1 = (M : ℚ) / ((N : ℚ) ^ (σ.arity i - 1)) := by
        intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        simp only [p, hz]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast (by
        let F : Finset (MarkedEdge G N u v) :=
          Finset.univ.filter fun z : MarkedEdge G N u v ↦ z.val.1.val.1 = i
        let Target := Σ pq : { pq : Fin (σ.arity i) × Fin (σ.arity i) // pq.1 ≠ pq.2 },
          (Finset.univ.filter fun t : Fin (σ.arity i) → Fin G.numVerts × Fin N ↦
            t pq.val.1 = u ∧ t pq.val.2 = v)
        let emb : F → Target :=
          fun ⟨⟨⟨⟨⟨j, t⟩, _⟩, p₀, q₀⟩, hpq, hp, hq⟩, hz⟩ ↦ by
            have hj : j = i := (Finset.mem_filter.mp hz).2
            subst hj
            refine ⟨⟨(p₀, q₀), hpq⟩, ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, hq⟩⟩⟩
        have hinj : Injective emb := by
          rintro ⟨⟨⟨⟨⟨j₁, t₁⟩, h₁⟩, p₁, q₁⟩, hc₁⟩, hz₁⟩
            ⟨⟨⟨⟨⟨j₂, t₂⟩, h₂⟩, p₂, q₂⟩, hc₂⟩, hz₂⟩ heq
          have hj₁ : j₁ = i := (Finset.mem_filter.mp hz₁).2
          have hj₂ : j₂ = i := (Finset.mem_filter.mp hz₂).2
          subst hj₁; subst hj₂
          simp only [emb] at heq
          rcases Sigma.mk.inj heq with ⟨hpq_eq, ht_eq⟩
          cases hpq_eq
          have ht' : t₁ = t₂ := congrArg Subtype.val (eq_of_heq ht_eq)
          subst ht'
          rfl
        calc F.card = Fintype.card F := (Fintype.card_coe F).symm
          _ ≤ Fintype.card Target := Fintype.card_le_of_injective emb hinj
          _ = ∑ pq : { pq : Fin (σ.arity i) × Fin (σ.arity i) // pq.1 ≠ pq.2 },
                (Finset.univ.filter
                  (fun t : Fin (σ.arity i) → Fin G.numVerts × Fin N ↦
                    t pq.val.1 = u ∧ t pq.val.2 = v)).card := by
              rw [Fintype.card_sigma]
              exact Finset.sum_congr rfl fun pq _ ↦ Fintype.card_coe _ :
          (Finset.univ.filter (fun z : MarkedEdge G N u v ↦ z.val.1.val.1 = i)).card ≤ _)
    · simp only [fiberSum, h2, ↓reduceDIte]
      have hempty : Finset.univ.filter (fun z : MarkedEdge G N u v ↦ z.val.1.val.1 = i) = ∅ := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro rfl
        exact h2 z.val.1.property.1
      rw [hempty, Finset.sum_empty]
  refine hsplit.trans ?_
  have hB : (B : ℚ) * (M : ℚ) / (N : ℚ) =
      ∑ i : Fin σ.numRels,
        ((σ.arity i : ℚ) ^ 2 * (G.numVerts : ℚ) ^ (σ.arity i - 2)) * ((M : ℚ) / (N : ℚ)) := by
    simp only [B, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, ← Finset.sum_mul, mul_div_assoc]
  rw [hB]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases h2 : 2 ≤ σ.arity i
  · simp only [fiberSum, h2, ↓reduceDIte, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
    have hcard_sum :
        (∑ pq : { pq : Fin (σ.arity i) × Fin (σ.arity i) // pq.1 ≠ pq.2 },
          (Finset.univ.filter
            (fun t : Fin (σ.arity i) → Fin G.numVerts × Fin N ↦
              t pq.val.1 = u ∧ t pq.val.2 = v)).card) ≤
        (σ.arity i) ^ 2 * (G.numVerts * N) ^ (σ.arity i - 2) := by
      have hstep : ∀ pq : { pq : Fin (σ.arity i) × Fin (σ.arity i) // pq.1 ≠ pq.2 },
          (Finset.univ.filter
            (fun t : Fin (σ.arity i) → Fin G.numVerts × Fin N ↦
              t pq.val.1 = u ∧ t pq.val.2 = v)).card ≤
          (G.numVerts * N) ^ (σ.arity i - 2) := by
        intro pq
        simpa [Fintype.card_prod, Fintype.card_fin] using
          card_tuples_fixing_two pq.val.1 pq.val.2 pq.property u v
      have hpq_card : Fintype.card { pq : Fin (σ.arity i) × Fin (σ.arity i) // pq.1 ≠ pq.2 } ≤
          (σ.arity i) ^ 2 := by
        calc Fintype.card { pq : Fin (σ.arity i) × Fin (σ.arity i) // pq.1 ≠ pq.2 }
            ≤ Fintype.card (Fin (σ.arity i) × Fin (σ.arity i)) := Fintype.card_subtype_le _
          _ = (σ.arity i) ^ 2 := by simp [Fintype.card_prod, sq]
      calc _ ≤ ∑ _pq : { pq : Fin (σ.arity i) × Fin (σ.arity i) // pq.1 ≠ pq.2 },
                (G.numVerts * N) ^ (σ.arity i - 2) := Finset.sum_le_sum fun pq _ ↦ hstep pq
        _ = Fintype.card { pq : Fin (σ.arity i) × Fin (σ.arity i) // pq.1 ≠ pq.2 } *
              (G.numVerts * N) ^ (σ.arity i - 2) := by simp
        _ ≤ (σ.arity i) ^ 2 * (G.numVerts * N) ^ (σ.arity i - 2) := Nat.mul_le_mul_right _ hpq_card
    have hcard_r :
        (∑ pq : { pq : Fin (σ.arity i) × Fin (σ.arity i) // pq.1 ≠ pq.2 },
          ((Finset.univ.filter
            (fun t : Fin (σ.arity i) → Fin G.numVerts × Fin N ↦
              t pq.val.1 = u ∧ t pq.val.2 = v)).card : ℚ)) ≤
        (σ.arity i : ℚ) ^ 2 * (G.numVerts : ℚ) ^ (σ.arity i - 2) *
          (N : ℚ) ^ (σ.arity i - 2) := by
      have : ((σ.arity i) ^ 2 * (G.numVerts * N) ^ (σ.arity i - 2) : ℚ) =
          (σ.arity i : ℚ) ^ 2 * (G.numVerts : ℚ) ^ (σ.arity i - 2) *
            (N : ℚ) ^ (σ.arity i - 2) := by rw [mul_pow]; ring
      rw [← this]
      exact_mod_cast hcard_sum
    have hpow : (N : ℚ) ^ (σ.arity i - 1) = (N : ℚ) ^ (σ.arity i - 2) * (N : ℚ) := by
      rw [← pow_succ]; congr 1; omega
    calc _ ≤ ((σ.arity i : ℚ) ^ 2 * (G.numVerts : ℚ) ^ (σ.arity i - 2) *
              (N : ℚ) ^ (σ.arity i - 2)) * ((M : ℚ) / (N : ℚ) ^ (σ.arity i - 1)) :=
          mul_le_mul_of_nonneg_right hcard_r (by positivity)
      _ = ((σ.arity i : ℚ) ^ 2 * (G.numVerts : ℚ) ^ (σ.arity i - 2)) * ((M : ℚ) / (N : ℚ)) := by
          rw [hpow]
          have hNp : (N : ℚ) ^ (σ.arity i - 2) ≠ 0 := pow_ne_zero _ hNpos.ne'
          field_simp [hNp, hNpos.ne']
  · simp only [fiberSum, h2, ↓reduceDIte]; positivity

/-- Expected number of active short cycles of length `2 ≤ m < L` in the random `N`-lift is at most
`L * (g * B + 1) ^ L * M ^ L`. -/
private theorem expected_shortCycles_le {σ : FinSignature} (G : FinRelStruct σ Bool)
    {N M L : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) :
    let p : LiftCand G N → ℚ := fun e ↦ (M : ℚ) / ((N : ℚ) ^ (σ.arity e.val.1 - 1))
    let B : ℕ := ∑ i : Fin σ.numRels, (σ.arity i) ^ 2 * G.numVerts ^ (σ.arity i - 2)
    let C₀ : ℕ := L * (G.numVerts * B + 1) ^ L
    (∑ ω : LiftCand G N → Bool,
      bernWt p ω * ((Finset.univ.filter fun c : ShortCycle G N L ↦
        shortCycleActive c ω = true).card : ℚ)) ≤
      (C₀ : ℚ) * (M : ℚ) ^ L := by
  classical
  intro p B C₀
  have hNpos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hN
  have hswap : (∑ ω : LiftCand G N → Bool,
      bernWt p ω * ((Finset.univ.filter fun c : ShortCycle G N L ↦
        shortCycleActive c ω = true).card : ℚ)) =
      ∑ c : ShortCycle G N L, ∏ j : Fin c.1.val.val, p (c.2.val.2 j) := by
    have hcard : ∀ ω : LiftCand G N → Bool,
        bernWt p ω * ((Finset.univ.filter fun c : ShortCycle G N L ↦
          shortCycleActive c ω = true).card : ℚ) =
        ∑ c : ShortCycle G N L, if shortCycleActive c ω = true then bernWt p ω else 0 := by
      intro ω
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    simp_rw [hcard]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    let S : Finset (LiftCand G N) := Finset.univ.image c.2.val.2
    have hact : ∀ ω, (shortCycleActive c ω = true) ↔ (∀ e ∈ S, ω e = true) := by
      intro ω; simp [shortCycleActive, S]
    simp_rw [hact, sum_bernWt_all_true p S]
    exact Finset.prod_image fun j₁ _ j₂ _ h ↦ c.2.property.2.1 h
  rw [hswap, Fintype.sum_sigma]
  have hterm : ∀ m : { m : Fin L // 2 ≤ m.val },
      (∑ d : { d : (Fin m.val.val → Fin G.numVerts × Fin N) × (Fin m.val.val → LiftCand G N) //
          Injective d.1 ∧ Injective d.2 ∧
          ∀ j : Fin m.val.val, d.1 j ∈ Set.range (d.2 j).val.2 ∧
            d.1 (RelStruct.cycleNext j) ∈ Set.range (d.2 j).val.2 },
        ∏ j : Fin m.val.val, p (d.val.2 j)) ≤
      ((G.numVerts * B + 1 : ℕ) : ℚ) ^ L * (M : ℚ) ^ L := by
    intro m
    let FullM := Σ x : Fin m.val.val → Fin G.numVerts × Fin N,
      ∀ j : Fin m.val.val, MarkedEdge G N (x j) (x (RelStruct.cycleNext j))
    let liftD : { d : (Fin m.val.val → Fin G.numVerts × Fin N) × (Fin m.val.val → LiftCand G N) //
        Injective d.1 ∧ Injective d.2 ∧
        ∀ j : Fin m.val.val, d.1 j ∈ Set.range (d.2 j).val.2 ∧
          d.1 (RelStruct.cycleNext j) ∈ Set.range (d.2 j).val.2 } → FullM := fun d ↦
      ⟨d.val.1, fun j ↦ by
        let pj := (d.property.2.2 j).1.choose
        let qj := (d.property.2.2 j).2.choose
        have hpj : (d.val.2 j).val.2 pj = d.val.1 j := (d.property.2.2 j).1.choose_spec
        have hqj : (d.val.2 j).val.2 qj = d.val.1 (RelStruct.cycleNext j) :=
            (d.property.2.2 j).2.choose_spec
        have hne : pj ≠ qj := by
          intro heq
          have : d.val.1 j = d.val.1 (RelStruct.cycleNext j) := by rw [← hpj, heq, hqj]
          exact RelStruct.cycleNext_ne_self m.property j (d.property.1 this).symm
        exact ⟨⟨d.val.2 j, pj, qj⟩, hne, hpj, hqj⟩⟩
    have hlift_inj : Injective liftD := by
      rintro ⟨⟨x₁, e₁⟩, h₁⟩ ⟨⟨x₂, e₂⟩, h₂⟩ heq
      rcases Sigma.mk.inj heq with ⟨rfl, hme⟩
      have hme' := eq_of_heq hme
      have he : e₁ = e₂ := funext fun j ↦ congrArg (fun z : MarkedEdge G N _ _ ↦ z.val.1)
        (congrFun hme' j)
      subst he; rfl
    let CycM := { d : (Fin m.val.val → Fin G.numVerts × Fin N) × (Fin m.val.val → LiftCand G N) //
        Injective d.1 ∧ Injective d.2 ∧
        ∀ j : Fin m.val.val, d.1 j ∈ Set.range (d.2 j).val.2 ∧
          d.1 (RelStruct.cycleNext j) ∈ Set.range (d.2 j).val.2 }
    have hle_full : (∑ d : CycM, ∏ j : Fin m.val.val, p (d.val.2 j)) ≤
        ∑ z : FullM, ∏ j : Fin m.val.val, p (z.2 j).val.1 := by
      let img := Finset.univ.image liftD
      have himg : (∑ d : CycM, ∏ j : Fin m.val.val, p (d.val.2 j)) =
          ∑ z ∈ img, ∏ j : Fin m.val.val, p (z.2 j).val.1 :=
        (Finset.sum_image (f := fun z : FullM ↦ ∏ j : Fin m.val.val, p (z.2 j).val.1)
          fun _ _ _ _ h ↦ hlift_inj h).symm
      rw [himg]
      exact Finset.sum_le_univ_sum_of_nonneg fun z ↦ Finset.prod_nonneg fun j _ ↦ by positivity
    refine hle_full.trans ?_
    rw [Fintype.sum_sigma]
    have hx_bound : ∀ x : Fin m.val.val → Fin G.numVerts × Fin N,
        (∑ f : ∀ j : Fin m.val.val, MarkedEdge G N (x j) (x (RelStruct.cycleNext j)),
          ∏ j : Fin m.val.val, p (f j).val.1) ≤ ((B : ℚ) * (M : ℚ) / (N : ℚ)) ^ m.val.val := by
      intro x
      rw [← Fintype.prod_sum
        (f := fun j (z : MarkedEdge G N (x j) (x (RelStruct.cycleNext j))) ↦ p z.val.1)]
      calc (∏ j : Fin m.val.val, ∑ z : MarkedEdge G N (x j) (x (RelStruct.cycleNext j)), p z.val.1)
          ≤ ∏ _j : Fin m.val.val, ((B : ℚ) * (M : ℚ) / (N : ℚ)) := by
            have h0 : ∀ j : Fin m.val.val,
                (0 : ℚ) ≤ ∑ z : MarkedEdge G N (x j) (x (RelStruct.cycleNext j)), p z.val.1 :=
              fun _ ↦ Finset.sum_nonneg fun _ _ ↦
                div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
            refine Finset.induction_on Finset.univ (by simp) fun j s hjs ih ↦ ?_
            rw [Finset.prod_insert hjs, Finset.prod_insert hjs]
            exact mul_le_mul (sum_markedEdge_prob_le G hN (x j) (x (RelStruct.cycleNext j)))
              ih (Finset.prod_nonneg fun k _ ↦ h0 k) (by positivity)
        _ = ((B : ℚ) * (M : ℚ) / (N : ℚ)) ^ m.val.val := by simp [div_pow]
    calc (∑ x : Fin m.val.val → Fin G.numVerts × Fin N,
            ∑ f : ∀ j : Fin m.val.val, MarkedEdge G N (x j) (x (RelStruct.cycleNext j)),
              ∏ j : Fin m.val.val, p (f j).val.1)
        ≤ ∑ _x : Fin m.val.val → Fin G.numVerts × Fin N,
            ((B : ℚ) * (M : ℚ) / (N : ℚ)) ^ m.val.val := Finset.sum_le_sum fun x _ ↦ hx_bound x
      _ = ((G.numVerts : ℚ) * (N : ℚ)) ^ m.val.val * ((B : ℚ) * (M : ℚ) / (N : ℚ)) ^ m.val.val := by
          simp [Fintype.card_prod, Fintype.card_fin]
      _ = ((G.numVerts * B : ℕ) : ℚ) ^ m.val.val * (M : ℚ) ^ m.val.val := by
          have hNp : (N : ℚ) ^ m.val.val ≠ 0 := pow_ne_zero _ hNpos.ne'
          rw [mul_pow, div_pow, mul_pow, Nat.cast_mul, mul_pow]
          field_simp [hNp]
      _ ≤ ((G.numVerts * B + 1 : ℕ) : ℚ) ^ L * (M : ℚ) ^ L := by
          have hmL : m.val.val ≤ L := m.val.isLt.le
          have h1 : ((G.numVerts * B : ℕ) : ℚ) ^ m.val.val ≤
              ((G.numVerts * B + 1 : ℕ) : ℚ) ^ L := by
            exact_mod_cast (Nat.pow_le_pow_left (Nat.le_succ _) m.val.val).trans
              (Nat.pow_le_pow_right (Nat.succ_pos _) hmL)
          have h2 : (M : ℚ) ^ m.val.val ≤ (M : ℚ) ^ L := by
            exact_mod_cast Nat.pow_le_pow_right hM hmL
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hcard_m : Fintype.card { m : Fin L // 2 ≤ m.val } ≤ L :=
    (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin L)
  calc _ ≤ ∑ _m : { m : Fin L // 2 ≤ m.val },
            ((G.numVerts * B + 1 : ℕ) : ℚ) ^ L * (M : ℚ) ^ L :=
        Finset.sum_le_sum fun m _ ↦ hterm m
    _ = (Fintype.card { m : Fin L // 2 ≤ m.val } : ℚ) *
          (((G.numVerts * B + 1 : ℕ) : ℚ) ^ L * (M : ℚ) ^ L) := by simp
    _ ≤ (L : ℚ) * (((G.numVerts * B + 1 : ℕ) : ℚ) ^ L * (M : ℚ) ^ L) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_m) (by positivity)
    _ = (C₀ : ℚ) * (M : ℚ) ^ L := by simp only [C₀, Nat.cast_mul, Nat.cast_pow, mul_assoc]

/-- Construct at least `(N / (2 * h * k)) ^ k` candidate lifted tuples in `LiftCand G N` all
violated by a coloring `φ` that respects deterministic arity-`≤ 1` tuples. -/
private theorem exists_bad_liftCand_finset {σ : FinSignature} {G H : FinRelStruct σ Bool}
    (hGH : ¬ Nonempty (G.struct.Hom H.struct)) {N K : ℕ}
    (hh : 2 ≤ H.numVerts) (hK2 : 2 ≤ K) (hK : ∀ i, σ.arity i ≤ K) (hNK : 4 * H.numVerts * K ≤ N)
    (φ : Fin G.numVerts × Fin N → Fin H.numVerts)
    (hφ_unary : ∀ (i : Fin σ.numRels), σ.arity i ≤ 1 →
      ∀ t : Fin (σ.arity i) → Fin G.numVerts × Fin N,
        G.struct.interp i (Prod.fst ∘ t) = true → H.struct.interp i (φ ∘ t) = true) :
    ∃ (i : Fin σ.numRels) (S : Finset (LiftCand G N)),
      2 ≤ σ.arity i ∧
      (∀ e ∈ S, e.val.1 = i ∧ H.struct.interp e.val.1 (φ ∘ e.val.2) = false) ∧
      ((N : ℚ) / ((4 * H.numVerts * K : ℕ) : ℚ)) ^ σ.arity i ≤ (S.card : ℚ) := by
  classical
  have hh1 : 1 ≤ H.numVerts := by omega
  choose f hf using fun v : Fin G.numVerts ↦ exists_large_color_fiber hh1 (fun a ↦ φ (v, a))
  have hnot_hom : ¬ ∀ (i : Fin σ.numRels) (t : Fin (σ.arity i) → Fin G.numVerts),
      G.struct.interp i t = true → H.struct.interp i (f ∘ t) = true := by
    intro hall
    exact hGH ⟨⟨f, fun i t ↦ Bool.le_iff_imp.mpr (hall i t)⟩⟩
  push Not at hnot_hom
  obtain ⟨i, t, htG, htH⟩ := hnot_hom
  have htH_false : H.struct.interp i (f ∘ t) = false := Bool.eq_false_iff.mpr htH
  have hi2 : 2 ≤ σ.arity i := by
    by_contra hlt
    have hi1 : σ.arity i ≤ 1 := by omega
    have ha_exists : ∀ v : Fin G.numVerts, ∃ a : Fin N, φ (v, a) = f v := by
      intro v
      have hpos : 0 < (Finset.univ.filter fun a : Fin N ↦ φ (v, a) = f v).card := by
        have hfv := hf v
        have hN1 : 1 ≤ N := (by nlinarith : 1 ≤ 4 * H.numVerts * K).trans hNK
        by_contra h0; push Not at h0
        have : (Finset.univ.filter fun a : Fin N ↦ φ (v, a) = f v).card = 0 := by omega
        rw [this, zero_mul] at hfv; omega
      obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
      exact ⟨a, (Finset.mem_filter.mp ha).2⟩
    let t' : Fin (σ.arity i) → Fin G.numVerts × Fin N :=
      fun s ↦ (t s, (ha_exists (t s)).choose)
    have hfst : Prod.fst ∘ t' = t := funext fun _ ↦ rfl
    have hcomp : φ ∘ t' = f ∘ t := funext fun s ↦ (ha_exists (t s)).choose_spec
    have htrue := hφ_unary i hi1 t' (hfst.symm ▸ htG)
    rw [hcomp] at htrue
    exact htH htrue
  let k := σ.arity i
  have hkK : k ≤ K := hK i
  have hK2 : 2 ≤ K := hi2.trans hkK
  let m₀ : ℕ := N / (2 * H.numVerts * k)
  have hm₀_mul : ∀ v : Fin G.numVerts,
      k * m₀ ≤ (Finset.univ.filter fun a : Fin N ↦ φ (v, a) = f v).card := by
    intro v
    have h1 : (k * m₀) * H.numVerts ≤ N := by
      calc (k * m₀) * H.numVerts ≤ (2 * (k * m₀)) * H.numVerts :=
            Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by norm_num))
        _ = m₀ * (2 * H.numVerts * k) := by ring
        _ ≤ N := Nat.div_mul_le_self N _
    have h2 := hf v
    exact Nat.le_of_mul_le_mul_right (h1.trans h2) (by omega)
  let pick (v : Fin G.numVerts) (idx : Fin (k * m₀)) : Fin N :=
    ((Finset.univ.filter fun a : Fin N ↦ φ (v, a) = f v).sort (· ≤ ·)).get
      ⟨idx.val, by rw [Finset.length_sort]; exact idx.isLt.trans_le (hm₀_mul v)⟩
  have hpick_color : ∀ v idx, φ (v, pick v idx) = f v := by
    intro v idx
    have hmem : pick v idx ∈ ((Finset.univ.filter fun a : Fin N ↦ φ (v, a) = f v).sort (· ≤ ·)) :=
      List.get_mem _ _
    rw [Finset.mem_sort] at hmem
    exact (Finset.mem_filter.mp hmem).2
  have hpick_inj : ∀ v, Injective (pick v) := by
    intro v idx₁ idx₂ heq
    have hnodup := (Finset.univ.filter fun a : Fin N ↦ φ (v, a) = f v).sort_nodup (· ≤ ·)
    have := (List.Nodup.get_inj_iff hnodup).mp heq
    exact Fin.ext (by simpa using congrArg Fin.val this)
  have hbound : ∀ (s : Fin k) (c : Fin m₀), s.val * m₀ + c.val < k * m₀ := fun s c ↦ by
    calc s.val * m₀ + c.val < s.val * m₀ + m₀ := Nat.add_lt_add_left c.isLt _
      _ = (s.val + 1) * m₀ := by ring
      _ ≤ k * m₀ := Nat.mul_le_mul_right m₀ s.isLt
  let mkCand (α : Fin k → Fin m₀) : LiftCand G N :=
    let t' : Fin k → Fin G.numVerts × Fin N := fun s ↦
      (t s, pick (t s) ⟨s.val * m₀ + (α s).val, hbound s (α s)⟩)
    have hinj : Injective t' := by
      intro s₁ s₂ heq
      have htv : t s₁ = t s₂ := congrArg Prod.fst heq
      have hpa : pick (t s₁) ⟨s₁.val * m₀ + (α s₁).val, hbound s₁ (α s₁)⟩ =
          pick (t s₂) ⟨s₂.val * m₀ + (α s₂).val, hbound s₂ (α s₂)⟩ := congrArg Prod.snd heq
      have hidx : s₁.val * m₀ + (α s₁).val = s₂.val * m₀ + (α s₂).val := by
        have hpa' : pick (t s₁) ⟨s₁.val * m₀ + (α s₁).val, hbound s₁ (α s₁)⟩ =
            pick (t s₁) ⟨s₂.val * m₀ + (α s₂).val, hbound s₂ (α s₂)⟩ := by
          rw [← htv] at hpa; exact hpa
        exact congrArg Fin.val (hpick_inj (t s₁) hpa')
      have hm₀_pos : 0 < m₀ :=
        Nat.div_pos ((by nlinarith : 2 * H.numVerts * k ≤ 4 * H.numVerts * K).trans hNK)
          (by positivity)
      have hs_eq : s₁.val = s₂.val := by
        have h1 : (s₁.val * m₀ + (α s₁).val) / m₀ = s₁.val := by
          rw [mul_comm s₁.val m₀, Nat.mul_add_div hm₀_pos, Nat.div_eq_of_lt (α s₁).isLt, add_zero]
        have h2 : (s₂.val * m₀ + (α s₂).val) / m₀ = s₂.val := by
          rw [mul_comm s₂.val m₀, Nat.mul_add_div hm₀_pos, Nat.div_eq_of_lt (α s₂).isLt, add_zero]
        rw [← h1, hidx, h2]
      exact Fin.ext hs_eq
    ⟨⟨i, t'⟩, hi2, hinj, htG⟩
  have hmk_inj : Injective mkCand := by
    intro α₁ α₂ heq
    have hsig := congrArg Subtype.val heq
    have ht_eq : (mkCand α₁).val.2 = (mkCand α₂).val.2 := eq_of_heq (Sigma.mk.inj hsig).2
    ext s
    have hps : pick (t s) ⟨s.val * m₀ + (α₁ s).val, hbound s (α₁ s)⟩ =
        pick (t s) ⟨s.val * m₀ + (α₂ s).val, hbound s (α₂ s)⟩ :=
      congrArg Prod.snd (congrFun ht_eq s)
    have hidx : s.val * m₀ + (α₁ s).val = s.val * m₀ + (α₂ s).val :=
      congrArg Fin.val (hpick_inj (t s) hps)
    exact Nat.add_left_cancel hidx
  let S : Finset (LiftCand G N) := Finset.univ.image mkCand
  refine ⟨i, S, hi2, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_image.mp he with ⟨α, _, rfl⟩
    refine ⟨rfl, ?_⟩
    have hcomp : φ ∘ (mkCand α).val.2 = f ∘ t := funext fun s ↦ hpick_color (t s) _
    rw [hcomp]; exact htH_false
  · have hScard : S.card = m₀ ^ k := by
      rw [Finset.card_image_of_injective _ hmk_inj, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin]
    rw [hScard, Nat.cast_pow]
    refine pow_le_pow_left₀ (by positivity : (0 : ℚ) ≤ (N : ℚ) / ((4 * H.numVerts * K : ℕ) : ℚ))
      ?_ k
    have h4pos : (0 : ℚ) < ((4 * H.numVerts * K : ℕ) : ℚ) := by positivity
    rw [div_le_iff₀ h4pos]
    have hdiv : N < (m₀ + 1) * (2 * H.numVerts * k) := by
      have hpos : 0 < 2 * H.numVerts * k := by positivity
      have := Nat.div_add_mod N (2 * H.numVerts * k)
      have := Nat.mod_lt N hpos
      change N < (N / (2 * H.numVerts * k) + 1) * (2 * H.numVerts * k)
      nlinarith
    have hm₀1 : 1 ≤ m₀ :=
      Nat.div_pos ((by nlinarith : 2 * H.numVerts * k ≤ 4 * H.numVerts * K).trans hNK)
        (by positivity)
    have hnat : N ≤ m₀ * (4 * H.numVerts * K) := by
      calc N ≤ (m₀ + 1) * (2 * H.numVerts * k) := hdiv.le
        _ ≤ (2 * m₀) * (2 * H.numVerts * K) :=
            Nat.mul_le_mul (by omega) (by nlinarith)
        _ = m₀ * (4 * H.numVerts * K) := by ring
    exact_mod_cast hnat

end SparseIncomparabilityProof

namespace FinRelStruct

/-- **Feder--Vardi / Nešetřil--Rödl sparse incomparability theorem**: for any finite signature `σ`,
any finite Boolean `σ`-structures `G` and `H` with `G ↛ H`, and any `l : ℕ`, there exists a finite
Boolean `σ`-structure `G'` admitting a homomorphism `G' → G`, admitting no homomorphism `G' → H`,
and having girth at least `l` (no incidence cycles of length strictly less than `l`). -/
theorem exists_highGirth_hom_and_not_hom {σ : FinSignature} (G H : FinRelStruct σ Bool)
    (hGH : ¬ Nonempty (G.struct.Hom H.struct)) (l : ℕ) :
    ∃ G' : FinRelStruct σ Bool,
      Nonempty (G'.struct.Hom G.struct) ∧
      ¬ Nonempty (G'.struct.Hom H.struct) ∧
      G'.struct.HasGirthAtLeast l := by
  classical
  -- Edge case 1: arity-≤1 constraints already forbid any homomorphism into `H`
  -- (this also covers `G.numVerts = 0` and `H.numVerts = 0`).
  by_cases hunary : ¬ Nonempty (G.struct.unaryPart.Hom H.struct)
  · exact ⟨⟨G.numVerts, G.struct.unaryPart⟩, ⟨G.struct.unaryPartHom⟩, hunary,
      G.struct.hasGirthAtLeast_unaryPart l⟩
  push Not at hunary
  obtain ⟨f₀⟩ := hunary
  have hg1 : 1 ≤ G.numVerts := by
    by_contra hg0
    have hg : G.numVerts = 0 := by omega
    refine hGH ⟨⟨fun v ↦ (Nat.not_lt_zero v.val (hg ▸ v.isLt)).elim, fun i t ↦ ?_⟩⟩
    by_cases hi : σ.arity i ≤ 1
    · have hcomp : (fun v : Fin G.numVerts ↦ (Nat.not_lt_zero v.val (hg ▸ v.isLt)).elim) ∘ t =
          f₀ ∘ t := funext fun s ↦ (Nat.not_lt_zero (t s).val (hg ▸ (t s).isLt)).elim
      rw [Bool.le_iff_imp, hcomp]
      intro ht
      exact f₀.map_bool (by simp [RelStruct.unaryPart, hi, ht])
    · have hv := (t ⟨0, by omega⟩).isLt
      omega
  have hh1 : 1 ≤ H.numVerts := by
    have v₀ : Fin G.numVerts := ⟨0, hg1⟩
    exact Nat.pos_of_ne_zero (Fin.pos (f₀ v₀)).ne'
  -- Edge case 2: `H.numVerts = 1`, solved by a single injective active tuple of `G`.
  by_cases hh_eq1 : H.numVerts = 1
  · have hnot : ¬ ∀ i t, G.struct.interp i t = true →
        H.struct.interp i ((fun _ ↦ ⟨0, hh1⟩) ∘ t) = true := by
      intro hall
      exact hGH ⟨⟨fun _ ↦ ⟨0, hh1⟩, fun i t ↦ Bool.le_iff_imp.mpr (hall i t)⟩⟩
    push Not at hnot
    obtain ⟨i₀, t₀, htG, htH⟩ := hnot
    let G' : FinRelStruct σ Bool :=
      { numVerts := σ.arity i₀
        struct :=
          { interp := fun i t ↦ decide (∃ h : i = i₀, t = id ∘ Fin.cast (congrArg σ.arity h)) } }
    refine ⟨G', ⟨⟨t₀, fun i t ↦ ?_⟩⟩, ?_, ?_⟩
    · rw [Bool.le_iff_imp]
      simp only [G', decide_eq_true_eq]
      rintro ⟨rfl, rfl⟩
      exact htG
    · rintro ⟨φ⟩
      have htrue : G'.struct.interp i₀ id = true := by simp [G']
      have hmap := φ.map_bool htrue
      have hφ : φ ∘ id = (fun _ ↦ ⟨0, hh1⟩) ∘ t₀ :=
        funext fun s ↦ Fin.ext (by have := (φ s).isLt; omega)
      rw [hφ] at hmap
      exact htH hmap
    · intro m _
      rintro ⟨hm1, x, e, p, q, hx, he, hcyc⟩
      have he_eq : ∀ j : Fin m, e j = ⟨i₀, id, by simp [G']⟩ := by
        intro j
        rcases e j with ⟨ij, tj, htj⟩
        have htj' : ∃ h : ij = i₀, tj = id ∘ Fin.cast (congrArg σ.arity h) := by
          simpa [G'] using htj
        rcases htj' with ⟨rfl, rfl⟩
        rfl
      by_cases hm2 : 2 ≤ m
      · have h01 : (⟨0, by omega⟩ : Fin m) = ⟨1, by omega⟩ :=
          he ((he_eq _).trans (he_eq _).symm)
        have h01v : (0 : ℕ) = 1 := congrArg Fin.val h01
        omega
      · have hm_eq1 : m = 1 := by omega
        subst hm_eq1
        obtain ⟨hpq, hp, hq⟩ := hcyc 0
        have hcn : RelStruct.cycleNext (0 : Fin 1) = 0 := Subsingleton.elim _ _
        rw [hcn] at hq
        have hteq : (e 0).tuple (p 0) = (e 0).tuple (q 0) := hp.trans hq.symm
        have hid : ∀ a b, (e 0).tuple a = (e 0).tuple b → a = b := by
          rw [he_eq 0]; exact fun _ _ h ↦ h
        exact hpq (hid _ _ hteq)
  -- Main probabilistic case: `g ≥ 1`, `h ≥ 2`, `L = max l 2 ≥ 2`.
  have hh2 : 2 ≤ H.numVerts := by omega
  let g := G.numVerts
  let h := H.numVerts
  let L : ℕ := l ⊔ 2
  have hL2 : 2 ≤ L := le_max_right l 2
  let K : ℕ := (Finset.univ.sup σ.arity) ⊔ 2
  have hK2 : 2 ≤ K := le_max_right _ 2
  have hK : ∀ i : Fin σ.numRels, σ.arity i ≤ K :=
    fun i ↦ (Finset.le_sup (f := σ.arity) (Finset.mem_univ i)).trans (le_max_left _ 2)
  let B : ℕ := ∑ i : Fin σ.numRels, (σ.arity i) ^ 2 * g ^ (σ.arity i - 2)
  let C₀ : ℕ := L * (g * B + 1) ^ L
  let denom : ℕ := 4 * (4 * h * K) ^ K
  let M : ℕ := denom * (h * g + 2 * C₀ + 2) + 2
  set N : ℕ := M ^ (2 * L) with hN_eq
  clear_value N
  have hdenom_pos : 1 ≤ denom := by
    have : 1 ≤ 4 * h * K := by nlinarith
    exact Nat.le_trans (Nat.one_le_pow K _ this) (by omega)
  have hM2 : 2 ≤ M := by omega
  have hMN : M ≤ N := by rw [hN_eq]; exact Nat.le_self_pow (by omega) M
  have hN1 : 1 ≤ N := by omega
  have hNK : 4 * h * K ≤ N := by
    have h1 : 4 * h * K ≤ (4 * h * K) ^ K := Nat.le_self_pow (by omega) _
    have h2 : (4 * h * K) ^ K ≤ denom := by simp [denom]; omega
    have h3 : denom ≤ M := by
      calc denom = denom * 1 := (mul_one _).symm
        _ ≤ denom * (h * g + 2 * C₀ + 2) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ M := by omega
    exact ((h1.trans h2).trans h3).trans hMN
  let p : LiftCand G N → ℚ := fun e ↦ (M : ℚ) / ((N : ℚ) ^ (σ.arity e.val.1 - 1))
  have hp0 : ∀ e, 0 ≤ p e := fun e ↦ by positivity
  have hp1 : ∀ e, p e ≤ 1 := fun e ↦ by
    have h1 : 1 ≤ σ.arity e.val.1 - 1 := by have := e.property.1; omega
    have hle : M ≤ N ^ (σ.arity e.val.1 - 1) := calc
      M ≤ N := hMN
      _ = N ^ 1 := (pow_one N).symm
      _ ≤ N ^ (σ.arity e.val.1 - 1) := Nat.pow_le_pow_right hN1 h1
    exact div_le_one_of_le₀ (by exact_mod_cast hle) (by positivity)
  set D : ℕ := 2 * C₀ * M ^ L with hD_eq
  clear_value D
  -- Bad event 1: strictly more than `D` active short cycles (probability < 1/2 by Markov).
  let badCyc (ω : LiftCand G N → Bool) : Prop :=
    D + 1 ≤ (Finset.univ.filter fun c : ShortCycle G N L ↦ shortCycleActive c ω = true).card
  have hprob_cyc :
      (∑ ω : LiftCand G N → Bool, if badCyc ω then bernWt p ω else 0) < 1 / 2 := by
    let X : (LiftCand G N → Bool) → ℚ := fun ω ↦
      ((Finset.univ.filter fun c : ShortCycle G N L ↦ shortCycleActive c ω = true).card : ℚ)
    have hiff : ∀ ω, badCyc ω ↔ ((D + 1 : ℕ) : ℚ) ≤ X ω := fun ω ↦ Nat.cast_le.symm
    simp_rw [hiff]
    have ht : (0 : ℚ) < ((D + 1 : ℕ) : ℚ) := by positivity
    calc (∑ ω, if ((D + 1 : ℕ) : ℚ) ≤ X ω then bernWt p ω else 0)
        ≤ (∑ ω, bernWt p ω * X ω) / ((D + 1 : ℕ) : ℚ) :=
          sum_bernWt_ge_le hp0 hp1 X (fun _ ↦ by positivity) ht
      _ ≤ ((C₀ : ℚ) * (M : ℚ) ^ L) / ((D + 1 : ℕ) : ℚ) :=
          div_le_div_of_nonneg_right (expected_shortCycles_le G hN1 (by omega)) ht.le
      _ < 1 / 2 := by
          rw [div_lt_div_iff₀ ht (by norm_num)]
          have : ((D + 1 : ℕ) : ℚ) = 2 * (C₀ : ℚ) * (M : ℚ) ^ L + 1 := by
            simp [hD_eq, mul_assoc]
          linarith
  -- Bad event 2: some coloring preserving arity-≤1 tuples violates at most `D` active candidates.
  let ValidCol := { φ : Fin g × Fin N → Fin h //
    ∀ (i : Fin σ.numRels), σ.arity i ≤ 1 →
      ∀ t : Fin (σ.arity i) → Fin g × Fin N,
        G.struct.interp i (Prod.fst ∘ t) = true → H.struct.interp i (φ ∘ t) = true }
  let colSurvives (φ : ValidCol) (ω : LiftCand G N → Bool) : Prop :=
    (Finset.univ.filter fun e : LiftCand G N ↦
      ω e = true ∧ H.struct.interp e.val.1 (φ.val ∘ e.val.2) = false).card ≤ D
  let badCol (ω : LiftCand G N → Bool) : Prop := ∃ φ : ValidCol, colSurvives φ ω
  let dExp : ℕ := h * g * N + D + 2
  have hprob_col :
      (∑ ω : LiftCand G N → Bool, if badCol ω then bernWt p ω else 0) < 1 / 2 := by
    have hD_le : D ≤ 2 * C₀ * N := by
      rw [hD_eq, hN_eq]
      exact Nat.mul_le_mul_left (2 * C₀) (Nat.pow_le_pow_right (by omega) (by omega : L ≤ 2 * L))
    have hdExp_le : dExp ≤ (h * g + 2 * C₀ + 2) * N := by
      have : 2 ≤ 2 * N := by omega
      dsimp [dExp]; nlinarith
    have hper : ∀ φ : ValidCol,
        (∑ ω : LiftCand G N → Bool, if colSurvives φ ω then bernWt p ω else 0) ≤
          (2 : ℚ) ^ D * (1 / 2 : ℚ) ^ dExp := by
      intro φ
      obtain ⟨i, S, hi2, hSbad, hScard⟩ :=
        exists_bad_liftCand_finset hGH hh2 hK2 hK hNK φ.val φ.property
      let q : ℚ := (M : ℚ) / ((N : ℚ) ^ (σ.arity i - 1))
      have hSq : ∀ e ∈ S, p e = q := fun e he ↦ by simp [p, q, (hSbad e he).1]
      have hmono : ∀ ω, colSurvives φ ω → (S.filter fun e ↦ ω e = true).card ≤ D := by
        intro ω hsurv
        refine (Finset.card_le_card fun e he ↦ ?_).trans hsurv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        exact ⟨he.2, (hSbad e he.1).2⟩
      let tStep : ℕ := 2 * N ^ (σ.arity i - 1) / M + 1
      have hq_le1 : q ≤ 1 := by
        have hle : M ≤ N ^ (σ.arity i - 1) := calc
          M ≤ N := hMN
          _ = N ^ 1 := (pow_one N).symm
          _ ≤ N ^ (σ.arity i - 1) := Nat.pow_le_pow_right hN1 (by omega)
        exact div_le_one_of_le₀ (by exact_mod_cast hle) (by positivity)
      have htu : (1 : ℚ) ≤ (tStep : ℚ) * (q / 2) := by
        have hdiv : 2 * N ^ (σ.arity i - 1) < tStep * M := by
          have := Nat.div_add_mod (2 * N ^ (σ.arity i - 1)) M
          have := Nat.mod_lt (2 * N ^ (σ.arity i - 1)) (by omega : 0 < M)
          dsimp [tStep]; nlinarith
        have hqr : (2 * (N : ℚ) ^ (σ.arity i - 1)) ≤ (tStep : ℚ) * (M : ℚ) := by
          exact_mod_cast hdiv.le
        have hden : (0 : ℚ) < 2 * (N : ℚ) ^ (σ.arity i - 1) := by positivity
        have heq : (tStep : ℚ) * (q / 2) =
            ((tStep : ℚ) * (M : ℚ)) / (2 * (N : ℚ) ^ (σ.arity i - 1)) := by
          dsimp [q]; ring
        rw [heq, one_le_div hden]; exact hqr
      have hdQ : dExp * tStep ≤ S.card := by
        have ht_le : tStep * M ≤ 4 * N ^ (σ.arity i - 1) := by
          have h1 : (2 * N ^ (σ.arity i - 1) / M) * M ≤ 2 * N ^ (σ.arity i - 1) :=
            Nat.div_mul_le_self _ _
          have h2 : M ≤ 2 * N ^ (σ.arity i - 1) := by
            have : M ≤ N ^ (σ.arity i - 1) := calc
              M ≤ N := hMN
              _ = N ^ 1 := (pow_one N).symm
              _ ≤ N ^ (σ.arity i - 1) := Nat.pow_le_pow_right hN1 (by omega)
            omega
          dsimp [tStep]; nlinarith
        have hpowK : ((4 * h * K : ℕ) : ℚ) ^ σ.arity i ≤ ((4 * h * K : ℕ) : ℚ) ^ K := by
          exact_mod_cast Nat.pow_le_pow_right (by nlinarith) (hK i)
        have hpowN : (N : ℚ) ^ σ.arity i = (N : ℚ) * (N : ℚ) ^ (σ.arity i - 1) := by
          rw [mul_comm, ← pow_succ]; congr 1; omega
        have hq_le : ((dExp * tStep : ℕ) : ℚ) ≤ (S.card : ℚ) := by
          have ht_q : (tStep : ℚ) ≤ 4 * (N : ℚ) ^ (σ.arity i - 1) / (M : ℚ) := by
            rw [le_div_iff₀ (by positivity : (0 : ℚ) < (M : ℚ))]
            exact_mod_cast ht_le
          have hM_lb : (4 : ℚ) * ((4 * h * K : ℕ) : ℚ) ^ K *
              ((h * g + 2 * C₀ + 2 : ℕ) : ℚ) ≤ (M : ℚ) := by
            exact_mod_cast (by simp [M, denom] : denom * (h * g + 2 * C₀ + 2) ≤ M)
          calc ((dExp * tStep : ℕ) : ℚ)
              = (dExp : ℚ) * (tStep : ℚ) := Nat.cast_mul _ _
            _ ≤ (((h * g + 2 * C₀ + 2 : ℕ) : ℚ) * (N : ℚ)) *
                  (4 * (N : ℚ) ^ (σ.arity i - 1) / (M : ℚ)) := by
                refine mul_le_mul ?_ ht_q (by positivity) (by positivity)
                exact_mod_cast hdExp_le
            _ = (4 * ((h * g + 2 * C₀ + 2 : ℕ) : ℚ) * (N : ℚ) ^ σ.arity i) / (M : ℚ) := by
                rw [hpowN]; ring
            _ ≤ (4 * ((h * g + 2 * C₀ + 2 : ℕ) : ℚ) * (N : ℚ) ^ σ.arity i) /
                  (4 * ((4 * h * K : ℕ) : ℚ) ^ K * ((h * g + 2 * C₀ + 2 : ℕ) : ℚ)) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hM_lb
            _ = (N : ℚ) ^ σ.arity i / ((4 * h * K : ℕ) : ℚ) ^ K := by
                have hc : ((h * g + 2 * C₀ + 2 : ℕ) : ℚ) ≠ 0 := by positivity
                have hKp : ((4 * h * K : ℕ) : ℚ) ^ K ≠ 0 := by positivity
                field_simp [hc, hKp]
            _ ≤ (N : ℚ) ^ σ.arity i / ((4 * h * K : ℕ) : ℚ) ^ σ.arity i :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hpowK
            _ = ((N : ℚ) / ((4 * h * K : ℕ) : ℚ)) ^ σ.arity i := (div_pow _ _ _).symm
            _ ≤ (S.card : ℚ) := hScard
        exact_mod_cast hq_le
      calc (∑ ω, if colSurvives φ ω then bernWt p ω else 0)
          ≤ ∑ ω, if (S.filter fun e ↦ ω e = true).card ≤ D then bernWt p ω else 0 :=
            Finset.sum_le_sum fun ω _ ↦ by
              have hw := bernWt_nonneg hp0 hp1 ω
              by_cases hc : colSurvives φ ω
              · simp [hc, hmono ω hc]
              · simp only [hc, ↓reduceIte]; split_ifs <;> linarith
        _ ≤ (2 : ℚ) ^ D * (1 - q / 2) ^ S.card := sum_bernWt_card_true_le hp0 hp1 S hSq D
        _ ≤ (2 : ℚ) ^ D * (1 / 2 : ℚ) ^ dExp :=
            mul_le_mul_of_nonneg_left
              (one_sub_pow_le_half_pow (by positivity) (by linarith) htu hdQ) (by positivity)
    have hunion : (∑ ω, if badCol ω then bernWt p ω else 0) ≤
        ∑ φ : ValidCol, ∑ ω, if colSurvives φ ω then bernWt p ω else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun ω _ ↦ ?_
      by_cases hb : badCol ω
      · simp only [hb, ↓reduceIte]
        obtain ⟨φ₀, hφ₀⟩ := hb
        calc bernWt p ω = (if colSurvives φ₀ ω then bernWt p ω else 0) := by simp [hφ₀]
          _ ≤ ∑ φ : ValidCol, if colSurvives φ ω then bernWt p ω else 0 :=
              Finset.single_le_sum (f := fun φ ↦ if colSurvives φ ω then bernWt p ω else 0)
                (fun φ _ ↦ by
                  split_ifs
                  · exact bernWt_nonneg hp0 hp1 ω
                  · exact le_rfl)
                (Finset.mem_univ φ₀)
      · simp only [hb, ↓reduceIte]
        exact Finset.sum_nonneg fun φ _ ↦ by
          split_ifs
          · exact bernWt_nonneg hp0 hp1 ω
          · exact le_rfl
    have hcard_col : (Fintype.card ValidCol : ℚ) ≤ (2 : ℚ) ^ (h * g * N) := by
      have h1 : Fintype.card ValidCol ≤ (2 ^ h) ^ (g * N) := by
        calc Fintype.card ValidCol ≤ Fintype.card (Fin g × Fin N → Fin h) :=
              Fintype.card_subtype_le _
          _ = h ^ (g * N) := by simp [Fintype.card_prod, Fintype.card_fin]
          _ ≤ (2 ^ h) ^ (g * N) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      rw [← pow_mul, ← mul_assoc] at h1
      exact_mod_cast h1
    have hprod_eq : (2 : ℚ) ^ (h * g * N) * ((2 : ℚ) ^ D * (1 / 2 : ℚ) ^ dExp) = 1 / 4 := by
      dsimp [dExp]
      rw [pow_add, pow_add, ← mul_assoc]
      have h1 : (2 : ℚ) ^ (h * g * N) * (2 : ℚ) ^ D *
          ((1 / 2 : ℚ) ^ (h * g * N) * (1 / 2 : ℚ) ^ D) = 1 := by
        have ha : (2 : ℚ) ^ (h * g * N) * (1 / 2 : ℚ) ^ (h * g * N) = 1 := by
          rw [← mul_pow]; norm_num
        have hb : (2 : ℚ) ^ D * (1 / 2 : ℚ) ^ D = 1 := by rw [← mul_pow]; norm_num
        calc _ = ((2 : ℚ) ^ (h * g * N) * (1 / 2 : ℚ) ^ (h * g * N)) *
                  ((2 : ℚ) ^ D * (1 / 2 : ℚ) ^ D) := by ring
          _ = 1 := by rw [ha, hb, mul_one]
      calc (2 : ℚ) ^ (h * g * N) * (2 : ℚ) ^ D *
              ((1 / 2 : ℚ) ^ (h * g * N) * (1 / 2 : ℚ) ^ D * (1 / 2 : ℚ) ^ 2)
          = ((2 : ℚ) ^ (h * g * N) * (2 : ℚ) ^ D *
              ((1 / 2 : ℚ) ^ (h * g * N) * (1 / 2 : ℚ) ^ D)) * (1 / 2 : ℚ) ^ 2 := by ring
        _ = 1 / 4 := by rw [h1]; norm_num
    calc (∑ ω, if badCol ω then bernWt p ω else 0)
        ≤ ∑ _φ : ValidCol, (2 : ℚ) ^ D * (1 / 2 : ℚ) ^ dExp :=
          hunion.trans (Finset.sum_le_sum fun φ _ ↦ hper φ)
      _ = (Fintype.card ValidCol : ℚ) * ((2 : ℚ) ^ D * (1 / 2 : ℚ) ^ dExp) := by simp
      _ ≤ (2 : ℚ) ^ (h * g * N) * ((2 : ℚ) ^ D * (1 / 2 : ℚ) ^ dExp) :=
          mul_le_mul_of_nonneg_right hcard_col (by positivity)
      _ = 1 / 4 := hprod_eq
      _ < 1 / 2 := by norm_num
  -- Combine both bounds to obtain a good configuration `ω₀`.
  have hexists_good : ∃ ω : LiftCand G N → Bool, ¬ badCyc ω ∧ ¬ badCol ω := by
    by_contra hnone
    push Not at hnone
    have h1 : (1 : ℚ) ≤
        (∑ ω, if badCyc ω then bernWt p ω else 0) +
          (∑ ω, if badCol ω then bernWt p ω else 0) := by
      rw [← sum_bernWt p, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ω _ ↦ ?_
      have hw := bernWt_nonneg hp0 hp1 ω
      by_cases hc : badCyc ω
      · simp only [hc, ↓reduceIte]; split_ifs <;> linarith
      · have hbc := hnone ω hc
        simp only [hc, hbc, ↓reduceIte, zero_add, le_rfl]
    linarith
  obtain ⟨ω₀, hncyc, hncol⟩ := hexists_good
  -- Alteration: delete the first edge of each active short cycle in `ω₀`.
  let actCyc : Finset (ShortCycle G N L) :=
    Finset.univ.filter fun c ↦ shortCycleActive c ω₀ = true
  have hact_le : actCyc.card ≤ D := by
    dsimp only [actCyc]
    simp only [badCyc, not_le] at hncyc
    omega
  let del : Finset (LiftCand G N) := actCyc.image shortCycleFirstEdge
  have hdel_le : del.card ≤ D := Finset.card_image_le.trans hact_le
  let ω' : LiftCand G N → Bool := fun e ↦ ω₀ e && decide (e ∉ del)
  let S' := liftStruct G N ω'
  have hS'_no_hom : ¬ Nonempty (S'.Hom H.struct) := by
    rintro ⟨φ⟩
    let hφ_val : ValidCol := ⟨φ, fun i hi1 t htG ↦ by
      have hs : S'.interp i t = true := by simp [S', liftStruct, hi1, htG]
      exact φ.map_bool hs⟩
    refine hncol ⟨hφ_val, ?_⟩
    have hsub : (Finset.univ.filter fun e : LiftCand G N ↦
        ω₀ e = true ∧ H.struct.interp e.val.1 (φ ∘ e.val.2) = false) ⊆ del := by
      intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      by_contra hndel
      have hω' : ω' e = true := by simp [ω', he.1, hndel]
      have hs : S'.interp e.val.1 e.val.2 = true := by
        have hnot1 : ¬ σ.arity e.val.1 ≤ 1 := by have := e.property.1; omega
        simp [S', liftStruct, hnot1, e.property.2.1, e.property.2.2, hω']
      have htrue := φ.map_bool hs
      rw [he.2] at htrue
      exact Bool.false_ne_true htrue
    exact (Finset.card_le_card hsub).trans hdel_le
  have hS'_girth : S'.HasGirthAtLeast L := by
    intro m hm hc
    rcases m with _ | _ | m'
    · exact RelStruct.not_hasIncidenceCycle_zero S' hc
    · exact not_hasIncidenceCycle_one_liftStruct G N ω' hc
    · have hm2 : 2 ≤ m' + 2 := by omega
      rw [RelStruct.hasIncidenceCycle_iff_of_two_le S' hm2] at hc
      obtain ⟨x, e, hx, he, hmem⟩ := hc
      have hnot1_e : ∀ j : Fin (m' + 2), 2 ≤ σ.arity (e j).sym := by
        intro j
        by_contra hlt
        obtain ⟨p₀, hp₀⟩ := (hmem j).1
        obtain ⟨q₀, hq₀⟩ := (hmem j).2
        have hpq : p₀ = q₀ := Fin.ext (by omega)
        exact RelStruct.cycleNext_ne_self hm2 j (hx (hp₀.symm.trans (hpq ▸ hq₀))).symm
      have he_props : ∀ j : Fin (m' + 2),
          Injective (e j).tuple ∧ G.struct.interp (e j).sym (Prod.fst ∘ (e j).tuple) = true ∧
          ω' ⟨⟨(e j).sym, (e j).tuple⟩, hnot1_e j,
            by
              have htj := (e j).active
              have hn1 : ¬ σ.arity (e j).sym ≤ 1 := by have := hnot1_e j; omega
              simp only [S', liftStruct, hn1, ↓reduceDIte] at htj
              by_cases hi : Injective (e j).tuple
              · exact hi
              · simp [hi] at htj,
            by
              have htj := (e j).active
              have hn1 : ¬ σ.arity (e j).sym ≤ 1 := by have := hnot1_e j; omega
              simp only [S', liftStruct, hn1, ↓reduceDIte] at htj
              split_ifs at htj with hi hG
              exact hG⟩ = true := by
        intro j
        have htj := (e j).active
        have hn1 : ¬ σ.arity (e j).sym ≤ 1 := by have := hnot1_e j; omega
        simp only [S', liftStruct, hn1, ↓reduceDIte] at htj
        by_cases hi : Injective (e j).tuple
        · simp only [hi, ↓reduceDIte] at htj
          by_cases hG : G.struct.interp (e j).sym (Prod.fst ∘ (e j).tuple) = true
          · simp only [hG, ↓reduceDIte] at htj
            exact ⟨hi, hG, htj⟩
          · simp [hG] at htj
        · simp [hi] at htj
      let toCand (j : Fin (m' + 2)) : LiftCand G N :=
        ⟨⟨(e j).sym, (e j).tuple⟩, hnot1_e j, (he_props j).1, (he_props j).2.1⟩
      have htoCand_ω' : ∀ j, ω' (toCand j) = true := fun j ↦ (he_props j).2.2
      have htoCand_inj : Injective toCand := fun j₁ j₂ h ↦ by
        have hsig : (⟨(e j₁).sym, (e j₁).tuple⟩ : Σ r, Fin (σ.arity r) → _) =
            ⟨(e j₂).sym, (e j₂).tuple⟩ := congrArg Subtype.val h
        cases he1 : e j₁ with
        | mk s₁ t₁ a₁ =>
          cases he2 : e j₂ with
          | mk s₂ t₂ a₂ =>
            rw [he1, he2] at hsig
            rcases Sigma.mk.inj hsig with ⟨rfl, hteq⟩
            cases eq_of_heq hteq
            exact he (by rw [he1, he2])
      let sc : ShortCycle G N L :=
        ⟨⟨⟨m' + 2, hm⟩, hm2⟩, ⟨(x, toCand), hx, htoCand_inj, fun j ↦ hmem j⟩⟩
      have hsc_act : sc ∈ actCyc := by
        simp only [actCyc, Finset.mem_filter, Finset.mem_univ, true_and, shortCycleActive,
          decide_eq_true_eq]
        intro j
        have := htoCand_ω' j
        simp only [ω', Bool.and_eq_true] at this
        exact this.1
      have hdel0 : shortCycleFirstEdge sc ∈ del := Finset.mem_image_of_mem _ hsc_act
      have hω'0 := htoCand_ω' ⟨0, by omega⟩
      simp only [ω', Bool.and_eq_true, decide_eq_true_eq] at hω'0
      exact hω'0.2 hdel0
  -- Reindex `Fin g × Fin N` to `Fin (g * N)` via `finProdFinEquiv`.
  let eqv : Fin g × Fin N ≃ Fin (g * N) := finProdFinEquiv
  let G' : FinRelStruct σ Bool :=
    { numVerts := g * N
      struct := { interp := fun i t ↦ S'.interp i (eqv.symm ∘ t) } }
  let iso : S'.Iso G'.struct :=
    { toEquiv := eqv
      map_rel' := fun i t ↦ by
        have : eqv.symm ∘ (eqv ∘ t) = t := funext fun s ↦ eqv.symm_apply_apply (t s)
        simp [G', this] }
  exact ⟨G',
    ⟨(liftProjHom G N ω').comp iso.symm.toHom⟩,
    fun h ↦ hS'_no_hom ((RelStruct.hom_iff_of_iso_left iso).mpr h),
    ((iso.hasGirthAtLeast_iff L).mp hS'_girth).mono (le_max_left l 2)⟩

/-- **High-girth homomorphism preservation theorem (Feder--Vardi 1998)**: for any finite signature
`σ`, any finite Boolean `σ`-structures `G` and `H`, and any `l : ℕ`, there exists a finite Boolean
`σ`-structure `G'` admitting a homomorphism `G' → G`, having girth at least `l`, and satisfying
`Nonempty (G'.struct.Hom H.struct) ↔ Nonempty (G.struct.Hom H.struct)`. -/
theorem exists_highGirth_hom_iff {σ : FinSignature} (G H : FinRelStruct σ Bool) (l : ℕ) :
    ∃ G' : FinRelStruct σ Bool,
      Nonempty (G'.struct.Hom G.struct) ∧
      G'.struct.HasGirthAtLeast l ∧
      (Nonempty (G'.struct.Hom H.struct) ↔ Nonempty (G.struct.Hom H.struct)) := by
  by_cases hGH : Nonempty (G.struct.Hom H.struct)
  · obtain ⟨f⟩ := hGH
    refine ⟨⟨G.numVerts, G.struct.unaryPart⟩, ⟨G.struct.unaryPartHom⟩,
      G.struct.hasGirthAtLeast_unaryPart l, ?_⟩
    exact iff_of_true ⟨f.comp G.struct.unaryPartHom⟩ ⟨f⟩
  · obtain ⟨G', hG'G, hG'H, hgirth⟩ := exists_highGirth_hom_and_not_hom G H hGH l
    exact ⟨G', hG'G, hgirth, iff_of_false hG'H hGH⟩

/-- Every finite Boolean core structure `G` containing an incidence cycle and admitting no
homomorphism to `H` lies strictly above another non-`H`-colorable finite Boolean structure `G'`
(`G' → G`, `G ↛ G'`, and `G' ↛ H`). -/
theorem exists_strict_hom_below_of_isCore_of_hasCycle {σ : FinSignature}
    (G H : FinRelStruct σ Bool) (hcore : G.struct.IsCore) (hcyc : G.struct.HasCycle)
    (hGH : ¬ Nonempty (G.struct.Hom H.struct)) :
    ∃ G' : FinRelStruct σ Bool,
      Nonempty (G'.struct.Hom G.struct) ∧
      ¬ Nonempty (G.struct.Hom G'.struct) ∧
      ¬ Nonempty (G'.struct.Hom H.struct) := by
  obtain ⟨m, hm⟩ := hcyc
  obtain ⟨G', ⟨π⟩, hG'H, hgirth⟩ := exists_highGirth_hom_and_not_hom G H hGH (m + 1)
  refine ⟨G', ⟨π⟩, ?_, hG'H⟩
  rintro ⟨f⟩
  have hbij : Bijective (π.comp f) := hcore (π.comp f)
  have hf_inj : Injective f := Injective.of_comp hbij.injective
  exact hgirth m (Nat.lt_succ_self m) (hm.of_injective_hom f hf_inj)

end FinRelStruct

/-! ### Private Sanity and Non-Vacuity Witnesses -/

/-- The directed triangle `C₃` has an incidence cycle of length `3` and admits a high-girth
non-`K₂`-colorable cover. -/
private example :
    let C3 : FinRelStruct FinSignature.dirGraphSig Bool :=
      { numVerts := 3
        struct := { interp := fun _ t ↦ decide ((t 0).val + 1 = (t 1).val ∨ (t 0 = 2 ∧ t 1 = 0)) } }
    let K2 : FinRelStruct FinSignature.dirGraphSig Bool :=
      { numVerts := 2
        struct := { interp := fun _ t ↦ decide (t 0 ≠ t 1) } }
    C3.struct.HasCycle ∧
      ∃ G' : FinRelStruct FinSignature.dirGraphSig Bool,
        Nonempty (G'.struct.Hom C3.struct) ∧
        ¬ Nonempty (G'.struct.Hom K2.struct) ∧
        G'.struct.HasGirthAtLeast 5 := by
  intro C3 K2
  have hcyc : C3.struct.HasCycle := by
    refine ⟨3, (RelStruct.hasIncidenceCycle_iff_of_two_le C3.struct (by decide)).mpr ?_⟩
    let e : Fin 3 → C3.struct.Hyperedge
      | 0 => ⟨0, ![0, 1], by decide⟩
      | 1 => ⟨0, ![1, 2], by decide⟩
      | 2 => ⟨0, ![2, 0], by decide⟩
    refine ⟨id, e, injective_id, ?_, ?_⟩
    · intro i j h
      fin_cases i <;> fin_cases j <;> first | rfl | simp [e] at h
    · intro j
      fin_cases j
      · exact ⟨⟨0, rfl⟩, ⟨1, by decide⟩⟩
      · exact ⟨⟨0, rfl⟩, ⟨1, by decide⟩⟩
      · exact ⟨⟨0, rfl⟩, ⟨1, by decide⟩⟩
  have hno : ¬ Nonempty (C3.struct.Hom K2.struct) := by
    rintro ⟨f⟩
    have h01 : f 0 ≠ f 1 := by
      have := f.map_bool (r := 0) (t := ![0, 1]) (by decide)
      simpa [K2] using this
    have h12 : f 1 ≠ f 2 := by
      have := f.map_bool (r := 0) (t := ![1, 2]) (by decide)
      simpa [K2] using this
    have h20 : f 2 ≠ f 0 := by
      have := f.map_bool (r := 0) (t := ![2, 0]) (by decide)
      simpa [K2] using this
    have : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by omega
    rcases this (f 0) with hf0 | hf0 <;> rcases this (f 1) with hf1 | hf1 <;>
      rcases this (f 2) with hf2 | hf2 <;> simp_all
  exact ⟨hcyc, FinRelStruct.exists_highGirth_hom_and_not_hom C3 K2 hno 5⟩

end PaperLib
