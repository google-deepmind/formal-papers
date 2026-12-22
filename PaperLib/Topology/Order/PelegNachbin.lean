module

public import PaperLib.Topology.Order.Nachbin
public import Mathlib.Analysis.Normed.Group.FunctionSeries

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Peleg–Debreu and Nachbin Continuous Order Representations

This module establishes continuous real-valued strict order representation theorems and compact
order-density vacuity results, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Countable order-dense subsets (`Order.IsOrderDenseSub`)**:
   definition and characterization of countable order-dense subsets for strict relations,
   together with the rational witness `Order.isOrderDenseSub_rat` on `ℝ` and vacuity of closed
   order-dense strict partial orders on compact topological spaces
   (`Order.empty_of_isClosed_strictOrder_orderDense_compact` and
   `Order.empty_of_isClosed_strictOrder_isOrderDenseSub_compact`).
2. **Peleg–Debreu continuous strict representation (`Order.peleg_debreu_continuous_strictMono`)**:
   existence of a continuous strictly `r`-monotone real-valued function on any topological space
   equipped with a strict partial order having open lower contours, spaciousness
   `closure {z | r z x} ⊆ {z | r z y}` whenever `r x y`, and a countable order-dense subset.
3. **Nachbin compact representation (`Order.nachbin_debreu_continuous_strictMono`)**:
   existence of a continuous strictly monotone real-valued function on any second-countable
   compact partially ordered space with an order-closed topology, proved via Nachbin's monotone
   Urysohn separation theorem.

## Main declarations

- `Order.IsOrderDenseSub`, `Order.isOrderDenseSub_def`, `Order.isOrderDenseSub_iff`,
  `Order.isOrderDenseSub_rat`
- `Order.empty_of_isClosed_strictOrder_orderDense_compact`,
  `Order.empty_of_isClosed_strictOrder_isOrderDenseSub_compact`
- `Order.peleg_debreu_continuous_strictMono`
- `Order.nachbin_debreu_continuous_strictMono`

## References

* Shravan Luckraz, *Time Structure in Infinite Extensive Games*, arXiv:2606.26582 (2026) (source
  licensed under CC BY 4.0).
-/

public section

namespace Order

open Filter Metric Set Topology

/-- A subset `D ⊆ V` is a *countable order-dense subset* for a strict relation `r` on `V` if `D`
is countable and for every `x, y : V` with `r x y`, there exists `d ∈ D` such that `r x d` and
`r d y`. -/
def IsOrderDenseSub {V : Type*} (r : V → V → Prop) (D : Set V) : Prop :=
  D.Countable ∧ ∀ x y : V, r x y → ∃ d ∈ D, r x d ∧ r d y

/-- Definitional expansion of `Order.IsOrderDenseSub`. -/
lemma isOrderDenseSub_def {V : Type*} (r : V → V → Prop) (D : Set V) :
    IsOrderDenseSub r D = (D.Countable ∧ ∀ x y : V, r x y → ∃ d ∈ D, r x d ∧ r d y) := by
  unfold IsOrderDenseSub; rfl

/-- Characterization of `Order.IsOrderDenseSub`. -/
@[simp, grind =]
theorem isOrderDenseSub_iff {V : Type*} {r : V → V → Prop} {D : Set V} :
    IsOrderDenseSub r D ↔ D.Countable ∧ ∀ x y : V, r x y → ∃ d ∈ D, r x d ∧ r d y := by
  unfold IsOrderDenseSub; rfl

/-- Base witness: the rational numbers form a countable order-dense subset of `ℝ` under
`(· < ·)`. -/
theorem isOrderDenseSub_rat :
    IsOrderDenseSub (· < · : ℝ → ℝ → Prop) (Set.range ((↑) : ℚ → ℝ)) := by
  refine isOrderDenseSub_iff.mpr ⟨Set.countable_range _, fun x y hxy ↦ ?_⟩
  obtain ⟨q, hxq, hqy⟩ := exists_rat_btwn hxy
  exact ⟨(q : ℝ), ⟨q, rfl⟩, hxq, hqy⟩

/-- Vacuity of closed order-dense strict partial orders on compact spaces: if `V` is compact and a
strict partial order `r` is closed in `V × V` and order-dense, then `r` is empty. -/
theorem empty_of_isClosed_strictOrder_orderDense_compact {V : Type*} [TopologicalSpace V]
    [CompactSpace V] {r : V → V → Prop} [IsStrictOrder V r]
    (hcl : IsClosed {p : V × V | r p.1 p.2})
    (hdense : ∀ x y : V, r x y → ∃ d : V, r x d ∧ r d y) :
    ∀ x y : V, ¬ r x y := by
  classical
  intro x₀ y₀ hr₀
  let S : Set V := {z : V | r z y₀}
  have hS_closed : IsClosed S :=
    hcl.preimage (continuous_id.prodMk continuous_const)
  let leR : V → V → Prop := fun a b ↦ a = b ∨ r a b
  have hleR_refl : ∀ a, leR a a := fun _ ↦ Or.inl rfl
  have hleR_trans : ∀ {a b c}, leR a b → leR b c → leR a c := by
    intro a b c hab hbc
    rcases hab with rfl | hab <;> rcases hbc with rfl | hbc
    · exact Or.inl rfl
    · exact Or.inr hbc
    · exact Or.inr hab
    · exact Or.inr (_root_.trans hab hbc)
  have hleR_anti : ∀ {a b}, leR a b → leR b a → a = b := by
    intro a b hab hba
    rcases hab with rfl | hab
    · rfl
    · rcases hba with rfl | hba
      · rfl
      · exact False.elim (irrefl a (_root_.trans hab hba))
  have hchain : ∀ c ⊆ S, IsChain leR c → ∀ y ∈ c, ∃ ub ∈ S, ∀ z ∈ c, leR z ub := by
    intro c hcS hc y hy
    by_cases hmax : ∃ m ∈ c, ∀ z ∈ c, leR z m
    · obtain ⟨m, hm, hmb⟩ := hmax
      exact ⟨m, hcS hm, hmb⟩
    · push Not at hmax
      have htot : ∀ {u v}, u ∈ c → v ∈ c → leR u v ∨ leR v u := fun {u v} hu hv ↦ by
        by_cases heq : u = v
        · exact Or.inl (heq ▸ hleR_refl u)
        · exact hc hu hv heq
      have hstep : ∀ m ∈ c, ∃ z ∈ c, r m z := fun m hm ↦ by
        obtain ⟨z, hz, hnot⟩ := hmax m hm
        rcases htot hm hz with hmz | hzm
        · exact ⟨z, hz, hmz.resolve_left (fun heq ↦ hnot (heq ▸ hleR_refl m))⟩
        · exact False.elim (hnot hzm)
      let F : c → Set V := fun z ↦ S ∩ {w : V | r z.val w}
      have hF_closed : ∀ z : c, IsClosed (F z) := fun z ↦
        hS_closed.inter (hcl.preimage (continuous_const.prodMk continuous_id))
      have hF_fip : ∀ t : Finset c, (⋂ z ∈ t, F z).Nonempty := by
        intro t
        have hfin_max : ∀ s : Finset c, s.Nonempty →
            ∃ z₀ ∈ s, ∀ z ∈ s, leR z.val z₀.val := by
          intro s
          induction s using Finset.induction with
          | empty => intro hs; exact (Finset.not_nonempty_empty hs).elim
          | @insert a s ha ih =>
            intro _
            rcases s.eq_empty_or_nonempty with rfl | hsne
            · exact ⟨a, Finset.mem_insert_self a ∅, fun z hz ↦ by
                simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hz
                subst hz; exact hleR_refl _⟩
            · obtain ⟨z₀, hz₀, hle⟩ := ih hsne
              rcases htot a.property z₀.property with haz | hza
              · exact ⟨z₀, Finset.mem_insert_of_mem hz₀, fun z hz ↦ by
                  rcases Finset.mem_insert.mp hz with rfl | hzs
                  · exact haz
                  · exact hle z hzs⟩
              · exact ⟨a, Finset.mem_insert_self a s, fun z hz ↦ by
                  rcases Finset.mem_insert.mp hz with rfl | hzs
                  · exact hleR_refl _
                  · exact hleR_trans (hle z hzs) hza⟩
        rcases t.eq_empty_or_nonempty with rfl | htne
        · exact ⟨x₀, by simp⟩
        · obtain ⟨z₀, -, hz₀_max⟩ := hfin_max t htne
          obtain ⟨w, hw_c, hzw⟩ := hstep z₀.val z₀.property
          refine ⟨w, Set.mem_iInter₂.mpr fun z hz ↦ ⟨hcS hw_c, ?_⟩⟩
          rcases hz₀_max z hz with heq | hlt
          · exact heq ▸ hzw
          · exact _root_.trans hlt hzw
      have hnonempty : (⋂ z : c, F z).Nonempty :=
        isCompact_univ.inter_iInter_nonempty F hF_closed (fun t ↦ by
          obtain ⟨w, hw⟩ := hF_fip t
          exact ⟨w, Set.mem_univ w, by simpa using hw⟩) |>.imp fun w hw ↦ hw.2
      obtain ⟨ub, hub⟩ := hnonempty
      rw [Set.mem_iInter] at hub
      refine ⟨ub, (hub ⟨y, hy⟩).1, fun z hz ↦ Or.inr (hub ⟨z, hz⟩).2⟩
  let _ : PartialOrder V :=
    { le := leR
      le_refl := hleR_refl
      le_trans := fun _ _ _ ↦ hleR_trans
      le_antisymm := fun _ _ ↦ hleR_anti }
  obtain ⟨m, -, hmmax⟩ := zorn_le_nonempty₀ S hchain x₀ hr₀
  have hmS : r m y₀ := hmmax.prop
  obtain ⟨d, hmd, hdy⟩ := hdense m y₀ hmS
  have hd_le : leR m d := Or.inr hmd
  have hdm : leR d m := hmmax.le_of_ge hdy hd_le
  rcases hdm with heq | hdm_r
  · exact irrefl m (heq ▸ hmd)
  · exact irrefl m (_root_.trans hmd hdm_r)

/-- Vacuity of closed strict partial orders admitting a countable order-dense subset on compact
spaces. -/
theorem empty_of_isClosed_strictOrder_isOrderDenseSub_compact {V : Type*} [TopologicalSpace V]
    [CompactSpace V] {r : V → V → Prop} [IsStrictOrder V r]
    (hcl : IsClosed {p : V × V | r p.1 p.2})
    {D : Set V} (hD : IsOrderDenseSub r D) :
    ∀ x y : V, ¬ r x y :=
  empty_of_isClosed_strictOrder_orderDense_compact hcl fun x y hxy ↦
    let ⟨d, _, hxd, hdy⟩ := (isOrderDenseSub_iff.mp hD).2 x y hxy
    ⟨d, hxd, hdy⟩

section PelegDebreuAux

private noncomputable def dyadicChain {V : Type*} (r : V → V → Prop)
    (hdense : ∀ x y : V, r x y → ∃ d : V, r x d ∧ r d y)
    (d₁ d₂ : V) (hd : r d₁ d₂) :
    ∀ n : ℕ, PSigma fun f : ℕ → V ↦
      f 0 = d₁ ∧ f (2 ^ n) = d₂ ∧ ∀ i < 2 ^ n, r (f i) (f (i + 1))
  | 0 =>
    ⟨fun k ↦ if k = 0 then d₁ else d₂, rfl, rfl, fun i hi ↦ by
      have hi0 : i = 0 := Nat.lt_one_iff.mp hi
      subst hi0; exact hd⟩
  | n + 1 =>
    let prev := dyadicChain r hdense d₁ d₂ hd n
    let f := prev.1
    let hf0 := prev.2.1
    let hf2 := prev.2.2.1
    let hfstep := prev.2.2.2
    let g : ℕ → V := fun k ↦
      if k % 2 = 0 then f (k / 2)
      else if h : k / 2 < 2 ^ n then
        (hdense (f (k / 2)) (f (k / 2 + 1)) (hfstep _ h)).choose
      else d₂
    ⟨g, by simpa [g] using hf0, by
      have hm : (2 ^ (n + 1)) % 2 = 0 := by rw [Nat.pow_succ]; omega
      have hd2 : (2 ^ (n + 1)) / 2 = 2 ^ n := by rw [Nat.pow_succ]; omega
      simpa [g, hm, hd2] using hf2,
      fun i hi ↦ by
        rw [Nat.pow_succ] at hi
        by_cases heven : i % 2 = 0
        · have hj : i / 2 < 2 ^ n := by omega
          have h1 : (i + 1) % 2 ≠ 0 := by omega
          have h2 : (i + 1) / 2 = i / 2 := by omega
          have hg1 : g i = f (i / 2) := by simp [g, heven]
          have hg2 : g (i + 1) =
              (hdense (f (i / 2)) (f (i / 2 + 1)) (hfstep (i / 2) hj)).choose := by
            simp [g, h1, h2, hj]
          rw [hg1, hg2]
          exact (hdense (f (i / 2)) (f (i / 2 + 1)) (hfstep (i / 2) hj)).choose_spec.1
        · have hj : i / 2 < 2 ^ n := by omega
          have h1 : (i + 1) % 2 = 0 := by omega
          have h2 : (i + 1) / 2 = i / 2 + 1 := by omega
          have hg1 : g i =
              (hdense (f (i / 2)) (f (i / 2 + 1)) (hfstep (i / 2) hj)).choose := by
            simp [g, heven, hj]
          have hg2 : g (i + 1) = f (i / 2 + 1) := by simp [g, h1, h2]
          rw [hg1, hg2]
          exact (hdense (f (i / 2)) (f (i / 2 + 1)) (hfstep (i / 2) hj)).choose_spec.2⟩

private noncomputable def dyadicNode {V : Type*} (r : V → V → Prop)
    (hdense : ∀ x y : V, r x y → ∃ d : V, r x d ∧ r d y)
    (d₁ d₂ : V) (hd : r d₁ d₂) (n k : ℕ) : V :=
  (dyadicChain r hdense d₁ d₂ hd n).1 k

private lemma dyadicNode_zero {V : Type*} (r : V → V → Prop)
    (hdense : ∀ x y : V, r x y → ∃ d : V, r x d ∧ r d y)
    (d₁ d₂ : V) (hd : r d₁ d₂) (n : ℕ) :
    dyadicNode r hdense d₁ d₂ hd n 0 = d₁ :=
  (dyadicChain r hdense d₁ d₂ hd n).2.1

private lemma dyadicNode_pow {V : Type*} (r : V → V → Prop)
    (hdense : ∀ x y : V, r x y → ∃ d : V, r x d ∧ r d y)
    (d₁ d₂ : V) (hd : r d₁ d₂) (n : ℕ) :
    dyadicNode r hdense d₁ d₂ hd n (2 ^ n) = d₂ :=
  (dyadicChain r hdense d₁ d₂ hd n).2.2.1

private lemma dyadicNode_succ_double {V : Type*} (r : V → V → Prop)
    (hdense : ∀ x y : V, r x y → ∃ d : V, r x d ∧ r d y)
    (d₁ d₂ : V) (hd : r d₁ d₂) (n k : ℕ) :
    dyadicNode r hdense d₁ d₂ hd (n + 1) (2 * k) = dyadicNode r hdense d₁ d₂ hd n k := by
  dsimp [dyadicNode, dyadicChain]
  have hm : (2 * k) % 2 = 0 := by omega
  have hd2 : (2 * k) / 2 = k := by omega
  simp [hm, hd2]

private lemma dyadicNode_add_mul_pow {V : Type*} (r : V → V → Prop)
    (hdense : ∀ x y : V, r x y → ∃ d : V, r x d ∧ r d y)
    (d₁ d₂ : V) (hd : r d₁ d₂) (n m k : ℕ) :
    dyadicNode r hdense d₁ d₂ hd (n + m) (k * 2 ^ m) = dyadicNode r hdense d₁ d₂ hd n k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, Nat.pow_succ, ← mul_assoc, mul_comm (k * 2 ^ m) 2,
      dyadicNode_succ_double, ih]

private lemma dyadicNode_mono_nat {V : Type*} {r : V → V → Prop} [IsStrictOrder V r]
    (hdense : ∀ x y : V, r x y → ∃ d : V, r x d ∧ r d y)
    (d₁ d₂ : V) (hd : r d₁ d₂) (n : ℕ) {j k : ℕ} (hjk : j < k) (hk : k ≤ 2 ^ n) :
    r (dyadicNode r hdense d₁ d₂ hd n j) (dyadicNode r hdense d₁ d₂ hd n k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hjk
  clear hjk
  induction m with
  | zero => exact (dyadicChain r hdense d₁ d₂ hd n).2.2.2 j (by omega)
  | succ m ih =>
    have hk' : j + m + 1 ≤ 2 ^ n := by omega
    exact _root_.trans (ih hk') ((dyadicChain r hdense d₁ d₂ hd n).2.2.2 (j + m + 1) (by omega))

private lemma dyadicNode_mono_real {V : Type*} {r : V → V → Prop} [IsStrictOrder V r]
    (hdense : ∀ x y : V, r x y → ∃ d : V, r x d ∧ r d y)
    (d₁ d₂ : V) (hd : r d₁ d₂) {n₁ k₁ n₂ k₂ : ℕ} (hk₂ : k₂ ≤ 2 ^ n₂)
    (hlt : (k₁ : ℝ) / (2 : ℝ) ^ n₁ < (k₂ : ℝ) / (2 : ℝ) ^ n₂) :
    r (dyadicNode r hdense d₁ d₂ hd n₁ k₁) (dyadicNode r hdense d₁ d₂ hd n₂ k₂) := by
  let m := max n₁ n₂
  have hm₁ : n₁ ≤ m := le_max_left _ _
  have hm₂ : n₂ ≤ m := le_max_right _ _
  obtain ⟨a₁, ha₁⟩ := Nat.exists_eq_add_of_le hm₁
  obtain ⟨a₂, ha₂⟩ := Nat.exists_eq_add_of_le hm₂
  have h1 : dyadicNode r hdense d₁ d₂ hd n₁ k₁ =
      dyadicNode r hdense d₁ d₂ hd m (k₁ * 2 ^ a₁) := by
    rw [ha₁, dyadicNode_add_mul_pow]
  have h2 : dyadicNode r hdense d₁ d₂ hd n₂ k₂ =
      dyadicNode r hdense d₁ d₂ hd m (k₂ * 2 ^ a₂) := by
    rw [ha₂, dyadicNode_add_mul_pow]
  have hk_lt : k₁ * 2 ^ a₁ < k₂ * 2 ^ a₂ := by
    have hpow1 : (0 : ℝ) < (2 : ℝ) ^ n₁ := by positivity
    have hpow2 : (0 : ℝ) < (2 : ℝ) ^ n₂ := by positivity
    have hpowm : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have heq1 : ((k₁ * 2 ^ a₁ : ℕ) : ℝ) / (2 : ℝ) ^ m = (k₁ : ℝ) / (2 : ℝ) ^ n₁ := by
      push_cast; rw [ha₁, pow_add]; field_simp
    have heq2 : ((k₂ * 2 ^ a₂ : ℕ) : ℝ) / (2 : ℝ) ^ m = (k₂ : ℝ) / (2 : ℝ) ^ n₂ := by
      push_cast; rw [ha₂, pow_add]; field_simp
    rw [← heq1, ← heq2] at hlt
    have hrl : ((k₁ * 2 ^ a₁ : ℕ) : ℝ) < ((k₂ * 2 ^ a₂ : ℕ) : ℝ) :=
      (div_lt_div_iff_of_pos_right hpowm).mp hlt
    exact_mod_cast hrl
  have hk_le : k₂ * 2 ^ a₂ ≤ 2 ^ m := by
    rw [ha₂, pow_add]
    exact Nat.mul_le_mul_right _ hk₂
  rw [h1, h2]
  exact dyadicNode_mono_nat hdense d₁ d₂ hd m hk_lt hk_le

private lemma peleg_single_pair {V : Type*} [TopologicalSpace V] {r : V → V → Prop}
    [IsStrictOrder V r] (hopen : ∀ y : V, IsOpen {x : V | r x y})
    (hspac : ∀ ⦃x y : V⦄, r x y → closure {z : V | r z x} ⊆ {z : V | r z y})
    (hdense : ∀ x y : V, r x y → ∃ d : V, r x d ∧ r d y)
    {d₁ d₂ : V} (hd : r d₁ d₂) :
    ∃ u : V → ℝ, Continuous u ∧ (∀ x, 0 ≤ u x ∧ u x ≤ 1) ∧
      (∀ ⦃x y : V⦄, r x y → u x ≤ u y) ∧
      (∀ x, r x d₁ → u x = 0) ∧ (∀ x, ¬ r x d₂ → u x = 1) := by
  let c := dyadicNode r hdense d₁ d₂ hd
  let q : ℕ → ℕ → ℝ := fun n k ↦ (k : ℝ) / (2 : ℝ) ^ n
  let S : V → Set ℝ := fun x ↦
    insert (1 : ℝ) {t : ℝ | ∃ n k : ℕ, k ≤ 2 ^ n ∧ t = q n k ∧ r x (c n k)}
  let u : V → ℝ := fun x ↦ sInf (S x)
  have hS_ne : ∀ x, (S x).Nonempty := fun x ↦ ⟨1, Set.mem_insert _ _⟩
  have hS_bdd : ∀ x, BddBelow (S x) := fun x ↦ ⟨0, fun t ht ↦ by
    rcases ht with rfl | ⟨n, k, _, rfl, _⟩
    · exact zero_le_one
    · positivity⟩
  have hu_bounds : ∀ x, 0 ≤ u x ∧ u x ≤ 1 := fun x ↦
    ⟨le_csInf (hS_ne x) (fun t ht ↦ by
      rcases ht with rfl | ⟨n, k, _, rfl, _⟩
      · exact zero_le_one
      · positivity), csInf_le (hS_bdd x) (Set.mem_insert _ _)⟩
  have hu_mono : ∀ ⦃x y : V⦄, r x y → u x ≤ u y := fun x y hxy ↦ by
    refine csInf_le_csInf (hS_bdd x) (hS_ne y) fun t ht ↦ ?_
    rcases ht with rfl | ⟨n, k, hk, rfl, hy⟩
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨n, k, hk, rfl, _root_.trans hxy hy⟩
  have hu_zero : ∀ x, r x d₁ → u x = 0 := fun x hx ↦ by
    refine le_antisymm ?_ (hu_bounds x).1
    have h0mem : (0 : ℝ) ∈ S x := Set.mem_insert_of_mem _ ⟨0, 0, by norm_num, by simp [q], by
      simpa [c, dyadicNode_zero] using hx⟩
    exact csInf_le (hS_bdd x) h0mem
  have hu_one : ∀ x, ¬ r x d₂ → u x = 1 := fun x hx ↦ by
    refine le_antisymm (hu_bounds x).2 (le_csInf (hS_ne x) fun t ht ↦ ?_)
    rcases ht with rfl | ⟨n, k, hk, rfl, hxc⟩
    · exact le_rfl
    · exfalso
      apply hx
      rcases lt_or_eq_of_le hk with hlt | rfl
      · have hcd : r (c n k) (c n (2 ^ n)) :=
          dyadicNode_mono_nat hdense d₁ d₂ hd n hlt le_rfl
        dsimp [c] at hcd
        rw [dyadicNode_pow] at hcd
        exact _root_.trans hxc hcd
      · simpa [c, dyadicNode_pow] using hxc
  have hopen_lt : ∀ a : ℝ, IsOpen {x : V | u x < a} := fun a ↦ by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨t, htS, hta⟩ := (csInf_lt_iff (hS_bdd x) (hS_ne x)).mp hx
    rcases htS with rfl | ⟨n, k, hk, rfl, hxc⟩
    · refine ⟨Set.univ, fun z _ ↦ (hu_bounds z).2.trans_lt hta, isOpen_univ, Set.mem_univ x⟩
    · refine ⟨{z : V | r z (c n k)}, fun z hz ↦ ?_, hopen (c n k), hxc⟩
      have hmem : q n k ∈ S z := Set.mem_insert_of_mem _ ⟨n, k, hk, rfl, hz⟩
      exact (csInf_le (hS_bdd z) hmem).trans_lt hta
  have hopen_gt : ∀ a : ℝ, IsOpen {x : V | a < u x} := fun a ↦ by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    by_cases ha0 : a < 0
    · refine ⟨Set.univ, fun z _ ↦ ha0.trans_le (hu_bounds z).1, isOpen_univ, Set.mem_univ x⟩
    · push Not at ha0
      have hpos : 0 < u x - a := sub_pos.mpr hx
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hpos) one_half_lt_one
      have h2N : (2 : ℝ) / (2 : ℝ) ^ N < u x - a := by
        have h1 : ((1 / 2 : ℝ) ^ N) = 1 / (2 : ℝ) ^ N := by simp
        rw [h1] at hN
        rw [show (2 : ℝ) / (2 : ℝ) ^ N = 2 * (1 / (2 : ℝ) ^ N) by ring]
        linarith
      let k : ℕ := Nat.floor (a * (2 : ℝ) ^ N) + 1
      have hk_cast : (k : ℝ) = (Nat.floor (a * (2 : ℝ) ^ N) : ℝ) + 1 := by simp [k]
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
      have hk1 : a < q N k := by
        have hfl : a * (2 : ℝ) ^ N < (k : ℝ) := by
          rw [hk_cast]; exact Nat.lt_floor_add_one (a * (2 : ℝ) ^ N)
        exact (lt_div_iff₀ hpow_pos).mpr hfl
      have hk2 : q N (k + 1) < u x := by
        have hfl : (k : ℝ) ≤ a * (2 : ℝ) ^ N + 1 := by
          rw [hk_cast]
          linarith [Nat.floor_le (mul_nonneg ha0 hpow_pos.le)]
        have hle : q N (k + 1) ≤ a + 2 / (2 : ℝ) ^ N := by
          dsimp [q]
          rw [Nat.cast_add, Nat.cast_one, div_le_iff₀ hpow_pos, add_mul,
            div_mul_cancel₀ _ hpow_pos.ne']
          linarith
        linarith
      have hk_le : k + 1 ≤ 2 ^ N := by
        have hlt1 : q N (k + 1) < 1 := hk2.trans_le (hu_bounds x).2
        dsimp [q] at hlt1
        have hlt2 : ((k + 1 : ℕ) : ℝ) < ((2 ^ N : ℕ) : ℝ) := by
          simpa using (div_lt_one hpow_pos).mp hlt1
        exact (Nat.cast_lt (α := ℝ).mp hlt2).le
      let U : Set V := (closure {z : V | r z (c N k)})ᶜ
      have hUx : x ∈ U := by
        intro hxcl
        have hrc : r (c N k) (c N (k + 1)) :=
          dyadicNode_mono_nat hdense d₁ d₂ hd N (Nat.lt_succ_self k) hk_le
        have hxnext : r x (c N (k + 1)) := hspac hrc hxcl
        have hmem : q N (k + 1) ∈ S x := Set.mem_insert_of_mem _ ⟨N, k + 1, hk_le, rfl, hxnext⟩
        exact absurd (csInf_le (hS_bdd x) hmem) (not_le_of_gt hk2)
      refine ⟨U, fun z hz ↦ ?_, isClosed_closure.isOpen_compl, hUx⟩
      have hnot : ¬ r z (c N k) := fun hrz ↦ hz (subset_closure hrz)
      have hq_le1 : q N k ≤ 1 := (div_le_one hpow_pos).mpr <| by
        exact_mod_cast (Nat.le_of_succ_le hk_le)
      have hle_z : q N k ≤ u z := by
        refine le_csInf (hS_ne z) fun t ht ↦ ?_
        rcases ht with rfl | ⟨m, j, _, rfl, hzj⟩
        · exact hq_le1
        · by_contra hlt_mj; push Not at hlt_mj
          have hcm : r (c m j) (c N k) :=
            dyadicNode_mono_real hdense d₁ d₂ hd (by omega) hlt_mj
          exact hnot (_root_.trans hzj hcm)
      exact hk1.trans_le hle_z
  have hcont : Continuous u := continuous_iff_continuousAt.mpr fun x ↦ by
    rw [ContinuousAt, tendsto_order]
    exact ⟨fun a ha ↦ (hopen_gt a).mem_nhds ha, fun a ha ↦ (hopen_lt a).mem_nhds ha⟩
  exact ⟨u, hcont, hu_bounds, hu_mono, hu_zero, hu_one⟩

end PelegDebreuAux

/-- **Peleg–Debreu Continuous Strict Representation**: on any topological space with open lower
contours `{x | r x y}`, spaciousness `closure {z | r z x} ⊆ {z | r z y}` whenever `r x y`, and a
countable order-dense subset `D`, there exists a continuous strictly `r`-monotone function
`f : V → ℝ`. -/
theorem peleg_debreu_continuous_strictMono {V : Type*} [TopologicalSpace V] {r : V → V → Prop}
    [IsStrictOrder V r] (hopen : ∀ y : V, IsOpen {x : V | r x y})
    (hspac : ∀ ⦃x y : V⦄, r x y → closure {z : V | r z x} ⊆ {z : V | r z y})
    {D : Set V} (hD : IsOrderDenseSub r D) :
    ∃ f : V → ℝ, Continuous f ∧ ∀ ⦃x y : V⦄, r x y → f x < f y := by
  classical
  obtain ⟨hD_count, hD_dense⟩ := isOrderDenseSub_iff.mp hD
  have hdense : ∀ x y : V, r x y → ∃ d : V, r x d ∧ r d y := fun x y hxy ↦
    let ⟨d, _, hxd, hdy⟩ := hD_dense x y hxy; ⟨d, hxd, hdy⟩
  let I : Type _ := {p : D × D // r p.1.val p.2.val}
  by_cases hI : Nonempty I
  · have : Countable D := hD_count.to_subtype
    have : Countable I := Subtype.countable
    obtain ⟨enum, henum⟩ := exists_surjective_nat I
    choose u hu_cont hu_bnd hu_mono hu_zero hu_one using fun n : ℕ ↦
      peleg_single_pair hopen hspac hdense (enum n).property
    let f : V → ℝ := fun x ↦ ∑' n : ℕ, (2⁻¹ : ℝ) ^ (n + 1) * u n x
    have hsum_w : Summable (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1)) := by
      have heq : (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1)) = fun n ↦ (2⁻¹ : ℝ) * (1 / 2 : ℝ) ^ n := by
        ext n; rw [pow_succ']; norm_num
      rw [heq]
      exact summable_geometric_two.mul_left _
    have hsum_x : ∀ x : V, Summable (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1) * u n x) := fun x ↦
      Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (by positivity) (hu_bnd n x).1)
        (fun n ↦ mul_le_of_le_one_right (by positivity) (hu_bnd n x).2) hsum_w
    have hf_cont : Continuous f :=
      continuous_tsum (fun n ↦ continuous_const.mul (hu_cont n)) hsum_w fun n x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (hu_bnd n x).1)]
        exact mul_le_of_le_one_right (by positivity) (hu_bnd n x).2
    refine ⟨f, hf_cont, fun x y hxy ↦ ?_⟩
    obtain ⟨d₁, hd₁D, hxd₁, hd₁y⟩ := hD_dense x y hxy
    obtain ⟨d₂, hd₂D, hd₁d₂, hd₂y⟩ := hD_dense d₁ y hd₁y
    obtain ⟨n₀, hn₀⟩ := henum ⟨(⟨d₁, hd₁D⟩, ⟨d₂, hd₂D⟩), hd₁d₂⟩
    have hn₀x : u n₀ x = 0 := by
      refine hu_zero n₀ x ?_
      simpa [hn₀] using hxd₁
    have hn₀y : u n₀ y = 1 := by
      refine hu_one n₀ y ?_
      have hnot : ¬ r y d₂ := fun hyd₂ ↦ irrefl y (_root_.trans hyd₂ hd₂y)
      simpa [hn₀] using hnot
    refine (hsum_x y).tsum_lt_tsum_of_nonneg (i := n₀)
      (fun n ↦ mul_nonneg (by positivity) (hu_bnd n x).1)
      (fun n ↦ mul_le_mul_of_nonneg_left (hu_mono n hxy) (by positivity)) ?_
    rw [hn₀x, hn₀y, mul_zero, mul_one]
    positivity
  · refine ⟨fun _ ↦ 0, continuous_const, fun x y hxy ↦ ?_⟩
    obtain ⟨d₁, hd₁D, _, hd₁y⟩ := hD_dense x y hxy
    obtain ⟨d₂, hd₂D, hd₁d₂, _⟩ := hD_dense d₁ y hd₁y
    exact False.elim (hI ⟨⟨(⟨d₁, hd₁D⟩, ⟨d₂, hd₂D⟩), hd₁d₂⟩⟩)

/-- **Nachbin Compact Representation**: any second-countable compact partially ordered space with
an order-closed topology admits a continuous strictly monotone function `f : V → ℝ`. -/
theorem nachbin_debreu_continuous_strictMono (V : Type*) [PartialOrder V] [TopologicalSpace V]
    [CompactSpace V] [SecondCountableTopology V] [OrderClosedTopology V] :
    ∃ f : V → ℝ, Continuous f ∧ StrictMono f := by
  classical
  let B := TopologicalSpace.countableBasis V
  have hBc : B.Countable := TopologicalSpace.countable_countableBasis V
  have hBbasis := TopologicalSpace.isBasis_countableBasis V
  let P : Type _ :=
    {p : B × B // Disjoint (lowerClosure (closure p.1.val) : Set V)
      (upperClosure (closure p.2.val) : Set V)}
  have hsep : ∀ ⦃x y : V⦄, x < y → ∃ p : P, x ∈ p.val.1.val ∧ y ∈ p.val.2.val := by
    intro x y hxy
    obtain ⟨φ, hφy, hφx⟩ :=
      Order.exists_continuousOrderHom_Icc_one_zero_of_not_le (not_le_of_gt hxy)
    let U₀ : Set V := φ ⁻¹' Iio ⟨1 / 3, by norm_num⟩
    let U₁ : Set V := φ ⁻¹' Ioi ⟨2 / 3, by norm_num⟩
    have hU₀ : IsOpen U₀ := isOpen_Iio.preimage φ.continuous_toFun
    have hU₁ : IsOpen U₁ := isOpen_Ioi.preimage φ.continuous_toFun
    have hxU₀ : x ∈ U₀ := by
      change φ x < ⟨1 / 3, _⟩; rw [hφx, ← Subtype.coe_lt_coe]; norm_num
    have hyU₁ : y ∈ U₁ := by
      change ⟨2 / 3, _⟩ < φ y; rw [hφy, ← Subtype.coe_lt_coe]; norm_num
    obtain ⟨B₁, hB₁, hxB₁, hB₁U⟩ := hBbasis.exists_subset_of_mem_open hxU₀ hU₀
    obtain ⟨B₂, hB₂, hyB₂, hB₂U⟩ := hBbasis.exists_subset_of_mem_open hyU₁ hU₁
    have hcl₁ : closure B₁ ⊆ φ ⁻¹' Iic ⟨1 / 3, by norm_num⟩ :=
      (isClosed_Iic.preimage φ.continuous_toFun).closure_subset_iff.mpr
        (hB₁U.trans fun _ hz ↦ le_of_lt hz)
    have hcl₂ : closure B₂ ⊆ φ ⁻¹' Ici ⟨2 / 3, by norm_num⟩ :=
      (isClosed_Ici.preimage φ.continuous_toFun).closure_subset_iff.mpr
        (hB₂U.trans fun _ hz ↦ le_of_lt hz)
    have hdisj : Disjoint (lowerClosure (closure B₁) : Set V)
        (upperClosure (closure B₂) : Set V) := by
      rw [Set.disjoint_left]
      rintro z hz1 hz2
      obtain ⟨b₁, hb₁, hzb₁⟩ := mem_lowerClosure.mp hz1
      obtain ⟨b₂, hb₂, hb₂z⟩ := mem_upperClosure.mp hz2
      have hle1 : (φ z : ℝ) ≤ 1 / 3 :=
        (Subtype.coe_le_coe.mpr (φ.monotone' hzb₁)).trans (hcl₁ hb₁)
      have hle2 : (2 / 3 : ℝ) ≤ (φ z : ℝ) :=
        (hcl₂ hb₂).trans (Subtype.coe_le_coe.mpr (φ.monotone' hb₂z))
      linarith
    exact ⟨⟨(⟨B₁, hB₁⟩, ⟨B₂, hB₂⟩), hdisj⟩, hxB₁, hyB₂⟩
  by_cases hP : Nonempty P
  · have : Countable B := hBc.to_subtype
    have : Countable P := Subtype.countable
    obtain ⟨enum, henum⟩ := exists_surjective_nat P
    have hex_hom : ∀ p : P, ∃ g : ContinuousOrderHom V (Icc (0 : ℝ) 1),
        (∀ x ∈ p.val.1.val, g x = 0) ∧ (∀ x ∈ p.val.2.val, g x = 1) := fun p ↦ by
      obtain ⟨g, hg0, hg1⟩ := Order.IsNormallyOrderedSpace.exists_continuousOrderHom_Icc
        isClosed_closure.isCompact.isClosed_lowerClosure (LowerSet.lower _)
        isClosed_closure.isCompact.isClosed_upperClosure (UpperSet.upper _) p.property
      exact ⟨g, fun x hx ↦ hg0 x (subset_lowerClosure (subset_closure hx)),
        fun x hx ↦ hg1 x (subset_upperClosure (subset_closure hx))⟩
    choose g hg0 hg1 using fun n : ℕ ↦ hex_hom (enum n)
    let f : V → ℝ := fun x ↦ ∑' n : ℕ, (2⁻¹ : ℝ) ^ (n + 1) * (g n x : ℝ)
    have hsum_w : Summable (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1)) := by
      have heq : (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1)) = fun n ↦ (2⁻¹ : ℝ) * (1 / 2 : ℝ) ^ n := by
        ext n; rw [pow_succ']; norm_num
      rw [heq]
      exact summable_geometric_two.mul_left _
    have hsum_x : ∀ x : V, Summable (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1) * (g n x : ℝ)) := fun x ↦
      Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (by positivity) (g n x).property.1)
        (fun n ↦ mul_le_of_le_one_right (by positivity) (g n x).property.2) hsum_w
    have hf_cont : Continuous f :=
      continuous_tsum
        (fun n ↦ continuous_const.mul (continuous_subtypeVal.comp (g n).continuous_toFun))
        hsum_w fun n x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (g n x).property.1)]
          exact mul_le_of_le_one_right (by positivity) (g n x).property.2
    refine ⟨f, hf_cont, fun x y hxy ↦ ?_⟩
    obtain ⟨p₀, hx0, hy0⟩ := hsep hxy
    obtain ⟨n₀, hn₀⟩ := henum p₀
    have hn₀x : (g n₀ x : ℝ) = 0 := congrArg Subtype.val (hg0 n₀ x (hn₀.symm ▸ hx0))
    have hn₀y : (g n₀ y : ℝ) = 1 := congrArg Subtype.val (hg1 n₀ y (hn₀.symm ▸ hy0))
    refine (hsum_x y).tsum_lt_tsum_of_nonneg (i := n₀)
      (fun n ↦ mul_nonneg (by positivity) (g n x).property.1)
      (fun n ↦ mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.mpr ((g n).monotone' hxy.le))
        (by positivity)) ?_
    rw [hn₀x, hn₀y, mul_zero, mul_one]
    positivity
  · exact ⟨fun _ ↦ 0, continuous_const, fun x y hxy ↦
      let ⟨p, _⟩ := hsep hxy; False.elim (hP ⟨p⟩)⟩

end Order
