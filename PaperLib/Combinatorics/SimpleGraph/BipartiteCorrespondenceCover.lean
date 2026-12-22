module

public import PaperLib.Combinatorics.SimpleGraph.CoverGraph
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Logic.Equiv.Defs

import PaperLib.GroupTheory.AsymptoticRigidity.OsajdaGroup.LocalLemma
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bipartite Correspondence Covers and Independent Transversal Thresholds

Formalizes the optimal asymptotic list/correspondence-size threshold for independent transversals
in bipartite-cover correspondence-cover graphs of maximum degree $D$ (Cambie--Kang 2022, extending
Haxell 1995/2001 and Král'--Pangrác--Voss 2005) under standard Lean axioms:

1. **Negative-correlation coupon collector bound** (`SimpleGraph.card_filter_forall_hit_le`):
   given partial matchings `hit : Fin n → Fin k → Option (Fin k)` in which each target `y` has
   at most one preimage per coordinate `i`, the probability that a uniform random choice function
   `f : Fin n → Fin k` hits every `y ∈ T` is at most $\prod_{y \in T} (1 - (1 - 1/k)^{d(y)})$.
2. **Upper bound via the Asymmetric Lovász Local Lemma**
   (`SimpleGraph.exists_threshold_forall_hasIndepTransversal_of_bipartiteCorrespondenceCover`):
   for every $\varepsilon > 0$ and sufficiently large $D$, every bipartite correspondence-cover
   graph $H$ of maximum degree at most $D$ with parts of size
   $\lceil (1 + \varepsilon) D / \ln D \rceil$ admits an independent transversal.
3. **First-moment lower bound** (`SimpleGraph.permCorrespondenceCover`,
   `SimpleGraph.exists_permCorrespondenceCover_not_hasIndepTransversal`,
   `SimpleGraph.exists_threshold_exists_bipartiteCorrespondenceCover_not_hasIndepTransversal`):
   for every $0 < \varepsilon < 1/2$ and sufficiently large $D$, there exists a $D$-regular
   bipartite correspondence-cover of $K_{D, D}$ with part size
   $\lceil (1/2 - \varepsilon) D / \ln D \rceil$ admitting no independent transversal.

## Main declarations

- `SimpleGraph.card_filter_forall_hit_le`
- `SimpleGraph.exists_threshold_forall_hasIndepTransversal_of_bipartiteCorrespondenceCover`
- `SimpleGraph.permCorrespondenceCover`, `SimpleGraph.permCorrespondencePartition`
- `SimpleGraph.permCorrespondenceCover_isBipartiteCoverGraph`,
  `SimpleGraph.permCorrespondenceCover_isCorrespondenceCoverGraph`,
  `SimpleGraph.permCorrespondenceCover_degree`, `SimpleGraph.permCorrespondenceCover_maxDegree`
- `SimpleGraph.exists_permCorrespondenceCover_not_hasIndepTransversal`
- `SimpleGraph.exists_threshold_exists_bipartiteCorrespondenceCover_not_hasIndepTransversal`

## References

* Stijn Cambie, Penny Haxell, Ross J. Kang, Ronen Wdowinski, *A precise condition for
  independent transversals in bipartite covers*, arXiv:2308.14778 (2023) (source licensed under
  CC BY 4.0).
-/

public section

namespace SimpleGraph

section CouponCollector

private lemma prod_add_sum_mul_erase_le_prod_add {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (p q : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i) :
    (∏ i ∈ s, p i) + ∑ i ∈ s, q i * ∏ j ∈ s.erase i, p j ≤ ∏ i ∈ s, (p i + q i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hp_a : 0 ≤ p a := hp a (Finset.mem_insert_self a s)
    have hq_a : 0 ≤ q a := hq a (Finset.mem_insert_self a s)
    have hp_s : ∀ i ∈ s, 0 ≤ p i := fun i hi ↦ hp i (Finset.mem_insert_of_mem hi)
    have hq_s : ∀ i ∈ s, 0 ≤ q i := fun i hi ↦ hq i (Finset.mem_insert_of_mem hi)
    have hih := ih hp_s hq_s
    have hS_nonneg : 0 ≤ ∑ i ∈ s, q i * ∏ j ∈ s.erase i, p j :=
      Finset.sum_nonneg fun i hi ↦
        mul_nonneg (hq_s i hi)
          (Finset.prod_nonneg fun j hj ↦ hp_s j (Finset.erase_subset i s hj))
    have hsum_eq : ∑ i ∈ insert a s, q i * ∏ j ∈ (insert a s).erase i, p j =
        q a * ∏ j ∈ s, p j + p a * ∑ i ∈ s, q i * ∏ j ∈ s.erase i, p j := by
      rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
      have herase : (insert a s).erase i = insert a (s.erase i) := by
        ext j
        simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hji, rfl | hjs⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hji, hjs⟩
        · rintro (rfl | ⟨hji, hjs⟩)
          · exact ⟨hne, Or.inl rfl⟩
          · exact ⟨hji, Or.inr hjs⟩
      have ha_not : a ∉ s.erase i := fun hmem ↦ ha (Finset.erase_subset i s hmem)
      rw [herase, Finset.prod_insert ha_not]
      ring
    rw [Finset.prod_insert ha, hsum_eq, Finset.prod_insert ha]
    have hP_le : ∏ i ∈ s, p i ≤ ∏ i ∈ s, (p i + q i) :=
      le_trans (le_add_of_nonneg_right hS_nonneg) hih
    calc
      p a * ∏ i ∈ s, p i +
          (q a * ∏ j ∈ s, p j + p a * ∑ i ∈ s, q i * ∏ j ∈ s.erase i, p j)
          = p a * (∏ i ∈ s, p i + ∑ i ∈ s, q i * ∏ j ∈ s.erase i, p j) +
              q a * ∏ i ∈ s, p i := by ring
      _ ≤ p a * ∏ i ∈ s, (p i + q i) + q a * ∏ i ∈ s, (p i + q i) := by gcongr
      _ = (p a + q a) * ∏ i ∈ s, (p i + q i) := by ring

/-- **Negative-correlation coupon collector bound** on finite product spaces `Fin n → Fin k`:
given partial matchings `hit : Fin n → Fin k → Option (Fin k)` where each target `y : Fin k`
has at most one preimage `x : Fin k` in every coordinate `i : Fin n`, the number of choice
functions `f : Fin n → Fin k` hitting every `y ∈ T` is at most
`k ^ n * ∏ y ∈ T, (1 - (1 - 1 / (k : ℝ)) ^ d y)`, where `d y` is the total number of pairs
`(i, x) : Fin n × Fin k` with `hit i x = some y`. -/
theorem card_filter_forall_hit_le {n k : ℕ} (hk : 1 ≤ k)
    (hit : Fin n → Fin k → Option (Fin k))
    (hinj : ∀ (i : Fin n) (x₁ x₂ y : Fin k),
      hit i x₁ = some y → hit i x₂ = some y → x₁ = x₂)
    (T : Finset (Fin k)) :
    ((Finset.univ.filter fun f : Fin n → Fin k ↦
        ∀ y ∈ T, ∃ i : Fin n, hit i (f i) = some y).card : ℝ) ≤
      (k : ℝ) ^ n * ∏ y ∈ T, (1 - (1 - 1 / (k : ℝ)) ^
        ((Finset.univ.filter fun p : Fin n × Fin k ↦ hit p.1 p.2 = some y).card)) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hbase_nn : 0 ≤ 1 - 1 / (k : ℝ) := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ this (by positivity)
    linarith
  have hbase_le : 1 - 1 / (k : ℝ) ≤ 1 := by
    linarith [show (0 : ℝ) ≤ 1 / (k : ℝ) by positivity]
  induction n generalizing T with
  | zero =>
    by_cases hT : T.Nonempty
    · obtain ⟨y₀, hy₀⟩ := hT
      have hcard0 : (Finset.univ.filter fun f : Fin 0 → Fin k ↦
          ∀ y ∈ T, ∃ i : Fin 0, hit i (f i) = some y).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro f _ hf
        obtain ⟨i, _⟩ := hf y₀ hy₀
        exact i.elim0
      have hd0 :
          (Finset.univ.filter fun p : Fin 0 × Fin k ↦ hit p.1 p.2 = some y₀).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p _ _
        exact p.1.elim0
      rw [hcard0, Nat.cast_zero]
      have hprod0 : ∏ y ∈ T, (1 - (1 - 1 / (k : ℝ)) ^
          ((Finset.univ.filter fun p : Fin 0 × Fin k ↦ hit p.1 p.2 = some y).card)) = 0 :=
        Finset.prod_eq_zero hy₀ (by rw [hd0, pow_zero, sub_self])
      rw [hprod0, mul_zero]
    · rw [Finset.not_nonempty_iff_eq_empty] at hT
      subst hT
      simp
  | succ n ih =>
    let hit' : Fin n → Fin k → Option (Fin k) := fun i x ↦ hit i.succ x
    have hinj' : ∀ (i : Fin n) (x₁ x₂ y : Fin k),
        hit' i x₁ = some y → hit' i x₂ = some y → x₁ = x₂ :=
      fun i ↦ hinj i.succ
    let S : Fin k → Finset (Fin k) := fun x ↦
      match hit 0 x with
      | none => T
      | some y₀ => T.erase y₀
    have hsplit : ∀ (x : Fin k) (f₀ : Fin n → Fin k),
        (∀ y ∈ T, ∃ i : Fin (n + 1),
          hit i (Fin.cons (α := fun _ ↦ Fin k) x f₀ i) = some y) ↔
          (∀ y ∈ S x, ∃ i : Fin n, hit' i (f₀ i) = some y) := by
      intro x f₀
      constructor
      · intro h y hy
        cases hx : hit 0 x with
        | none =>
          obtain ⟨i, hi⟩ := h y (by simpa [S, hx] using hy)
          refine Fin.cases (fun h0 ↦ ?_) (fun j hj ↦ ⟨j, hj⟩) i hi
          change hit 0 x = some y at h0
          rw [hx] at h0
          cases h0
        | some y₀ =>
          have hyE : y ∈ T.erase y₀ := by simpa [S, hx] using hy
          obtain ⟨i, hi⟩ := h y (Finset.erase_subset y₀ T hyE)
          refine Fin.cases (fun h0 ↦ ?_) (fun j hj ↦ ⟨j, hj⟩) i hi
          change hit 0 x = some y at h0
          rw [hx] at h0
          exact ((Finset.mem_erase.mp hyE).1 (Option.some.inj h0).symm).elim
      · intro h y hyT
        cases hx : hit 0 x with
        | none =>
          obtain ⟨j, hj⟩ := h y (by simpa [S, hx] using hyT)
          exact ⟨j.succ, hj⟩
        | some y₀ =>
          by_cases hyy₀ : y = y₀
          · exact hyy₀ ▸ ⟨0, hx⟩
          · obtain ⟨j, hj⟩ := h y (by simpa [S, hx] using Finset.mem_erase.mpr ⟨hyy₀, hyT⟩)
            exact ⟨j.succ, hj⟩
    let F_succ := Finset.univ.filter fun f : Fin (n + 1) → Fin k ↦
      ∀ y ∈ T, ∃ i : Fin (n + 1), hit i (f i) = some y
    let F_sub : Fin k → Finset (Fin n → Fin k) := fun x ↦
      Finset.univ.filter fun f₀ : Fin n → Fin k ↦
        ∀ y ∈ S x, ∃ i : Fin n, hit' i (f₀ i) = some y
    have hcard_split : F_succ.card = ∑ x : Fin k, (F_sub x).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun f _ ↦ ⟨f 0, fun i ↦ f i.succ⟩) ?_ ?_ ?_
      · intro f hf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, F_succ] at hf
        refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, F_sub]
        refine (hsplit (f 0) (fun i ↦ f i.succ)).mp fun y hy ↦ ?_
        obtain ⟨i, hi⟩ := hf y hy
        exact ⟨i, Fin.cases (fun h ↦ h) (fun _ h ↦ h) i hi⟩
      · intro f₁ _ f₂ _ h
        have h0 : f₁ 0 = f₂ 0 := congrArg Sigma.fst h
        have htail : (fun i : Fin n ↦ f₁ i.succ) = (fun i : Fin n ↦ f₂ i.succ) := by
          simpa using eq_of_heq (Sigma.ext_iff.mp h).2
        funext i
        exact Fin.cases h0 (fun j ↦ congrFun htail j) i
      · rintro ⟨x, f₀⟩ hmem
        have hf₀ := (Finset.mem_sigma.mp hmem).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, F_sub] at hf₀
        refine ⟨Fin.cons x f₀, ?_, Sigma.ext rfl (heq_of_eq rfl)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, F_succ]
        exact (hsplit x f₀).mpr hf₀
    let d : Fin k → ℕ := fun y ↦
      (Finset.univ.filter fun p : Fin (n + 1) × Fin k ↦ hit p.1 p.2 = some y).card
    let d' : Fin k → ℕ := fun y ↦
      (Finset.univ.filter fun p : Fin n × Fin k ↦ hit' p.1 p.2 = some y).card
    let p : Fin k → ℝ := fun y ↦ 1 - (1 - 1 / (k : ℝ)) ^ d' y
    have hp_nn : ∀ y : Fin k, 0 ≤ p y := fun y ↦ by
      have : (1 - 1 / (k : ℝ)) ^ d' y ≤ 1 := pow_le_one₀ hbase_nn hbase_le
      dsimp [p]; linarith
    have hp_le1 : ∀ y : Fin k, p y ≤ 1 := fun y ↦ by
      have : 0 ≤ (1 - 1 / (k : ℝ)) ^ d' y := pow_nonneg hbase_nn _
      dsimp [p]; linarith
    have hsum_ih : (F_succ.card : ℝ) ≤ (k : ℝ) ^ n * ∑ x : Fin k, ∏ y ∈ S x, p y := by
      rw [hcard_split, Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ ↦ ih hit' hinj' (S x)
    let U : Finset (Fin k) := T.filter fun y ↦ ∃ x : Fin k, hit 0 x = some y
    have hd_succ : ∀ y : Fin k,
        d y = (Finset.univ.filter fun x : Fin k ↦ hit 0 x = some y).card + d' y := by
      intro y
      simp only [d, d', hit', Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_succ]
    have hd_U : ∀ y ∈ U, d y = d' y + 1 := by
      intro y hy
      obtain ⟨x₀, hx₀⟩ := (Finset.mem_filter.mp hy).2
      have hflt : (Finset.univ.filter fun x : Fin k ↦ hit 0 x = some y) = {x₀} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hx ↦ hinj 0 x x₀ y hx hx₀, fun hx ↦ hx ▸ hx₀⟩
      rw [hd_succ y, hflt, Finset.card_singleton, Nat.add_comm]
    have hd_notU : ∀ y ∉ U, y ∈ T → d y = d' y := by
      intro y hyU hyT
      have hflt : (Finset.univ.filter fun x : Fin k ↦ hit 0 x = some y) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        exact fun hx ↦ hyU (Finset.mem_filter.mpr ⟨hyT, ⟨x, hx⟩⟩)
      rw [hd_succ y, hflt, Finset.card_empty, Nat.zero_add]
    let X₁ : Finset (Fin k) := Finset.univ.filter fun x : Fin k ↦ ∃ y ∈ U, hit 0 x = some y
    let X₀ : Finset (Fin k) := Finset.univ.filter fun x : Fin k ↦ ¬ ∃ y ∈ U, hit 0 x = some y
    have hX₀_val : ∑ x ∈ X₀, ∏ y ∈ S x, p y = (X₀.card : ℝ) * ∏ y ∈ T, p y := by
      have hconst : ∀ x ∈ X₀, ∏ y ∈ S x, p y = ∏ y ∈ T, p y := by
        intro x hx
        have hno := (Finset.mem_filter.mp hx).2
        cases h0 : hit 0 x with
        | none => simp [S, h0]
        | some y₀ =>
          have hy₀T : y₀ ∉ T := fun hT ↦ hno ⟨y₀, Finset.mem_filter.mpr ⟨hT, ⟨x, h0⟩⟩, h0⟩
          simp [S, h0, Finset.erase_eq_of_notMem hy₀T]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hX₁_card : X₁.card = U.card := by
      refine Finset.card_bij (fun x hx ↦ ((Finset.mem_filter.mp hx).2).choose)
        (fun x hx ↦ ((Finset.mem_filter.mp hx).2).choose_spec.1) ?_ ?_
      · intro x₁ hx₁ x₂ hx₂ heq
        exact hinj 0 x₁ x₂ _ ((Finset.mem_filter.mp hx₁).2).choose_spec.2
          (heq ▸ ((Finset.mem_filter.mp hx₂).2).choose_spec.2)
      · intro y hy
        obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hy).2
        have hxX₁ : x ∈ X₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ x, y, hy, hx⟩
        exact ⟨x, hxX₁,
          Option.some.inj (((Finset.mem_filter.mp hxX₁).2).choose_spec.2.symm.trans hx)⟩
    have hX₀_card : (X₀.card : ℝ) = (k : ℝ) - (U.card : ℝ) := by
      have hsum_card : X₁.card + X₀.card = k := by
        simpa [X₁, X₀] using Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin k)))
          (fun x : Fin k ↦ ∃ y ∈ U, hit 0 x = some y)
      rw [hX₁_card] at hsum_card
      have hR : (U.card : ℝ) + (X₀.card : ℝ) = (k : ℝ) := by exact_mod_cast hsum_card
      linarith
    have hX₁_val : ∑ x ∈ X₁, ∏ y ∈ S x, p y = ∑ y ∈ U, ∏ z ∈ T.erase y, p z := by
      refine Finset.sum_bij (fun x hx ↦ ((Finset.mem_filter.mp hx).2).choose)
        (fun x hx ↦ ((Finset.mem_filter.mp hx).2).choose_spec.1) ?_ ?_ ?_
      · intro x₁ hx₁ x₂ hx₂ heq
        exact hinj 0 x₁ x₂ _ ((Finset.mem_filter.mp hx₁).2).choose_spec.2
          (heq ▸ ((Finset.mem_filter.mp hx₂).2).choose_spec.2)
      · intro y hy
        obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hy).2
        have hxX₁ : x ∈ X₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ x, y, hy, hx⟩
        exact ⟨x, hxX₁,
          Option.some.inj (((Finset.mem_filter.mp hxX₁).2).choose_spec.2.symm.trans hx)⟩
      · intro x hx
        have h0 : hit 0 x = some ((Finset.mem_filter.mp hx).2).choose :=
          ((Finset.mem_filter.mp hx).2).choose_spec.2
        have hS : S x = T.erase ((Finset.mem_filter.mp hx).2).choose := by
          conv_lhs => dsimp [S]; rw [h0]
        rw [hS]
    have hUT : U ⊆ T := Finset.filter_subset _ T
    have hprod_T : ∏ y ∈ T, p y = (∏ y ∈ T \ U, p y) * ∏ y ∈ U, p y := by
      rw [← Finset.prod_sdiff hUT]
    have hprod_erase : ∀ y ∈ U,
        ∏ z ∈ T.erase y, p z = (∏ z ∈ T \ U, p z) * ∏ z ∈ U.erase y, p z := by
      intro y hy
      have hsub : U.erase y ⊆ T.erase y := Finset.erase_subset_erase y hUT
      have hsdiff : (T.erase y) \ (U.erase y) = T \ U := by
        ext z
        simp only [Finset.mem_sdiff, Finset.mem_erase]
        exact ⟨fun ⟨⟨hne, hzT⟩, hzU⟩ ↦ ⟨hzT, fun hz ↦ hzU ⟨hne, hz⟩⟩,
          fun ⟨hzT, hzU⟩ ↦ ⟨⟨fun hzy ↦ hzU (hzy ▸ hy), hzT⟩, fun h ↦ hzU h.2⟩⟩
      rw [← Finset.prod_sdiff hsub, hsdiff]
    have halgebra :
        ((k : ℝ) - (U.card : ℝ)) * (∏ y ∈ U, p y) + ∑ y ∈ U, ∏ z ∈ U.erase y, p z =
          (k : ℝ) *
            ((∏ y ∈ U, p y) + ∑ y ∈ U, ((1 - p y) / (k : ℝ)) * ∏ z ∈ U.erase y, p z) := by
      have hterm : ∑ y ∈ U, ((1 - p y) / (k : ℝ)) * ∏ z ∈ U.erase y, p z =
          (1 / (k : ℝ)) *
            (∑ y ∈ U, ∏ z ∈ U.erase y, p z - (U.card : ℝ) * ∏ z ∈ U, p z) := by
        have h1 : ∀ y ∈ U, ((1 - p y) / (k : ℝ)) * ∏ z ∈ U.erase y, p z =
            (1 / (k : ℝ)) * (∏ z ∈ U.erase y, p z - ∏ z ∈ U, p z) := fun y hy ↦ by
          rw [← Finset.mul_prod_erase U p hy]; ring
        rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
          nsmul_eq_mul]
      rw [hterm]
      field_simp [hk_pos.ne']
      ring
    have hneg_assoc :
        (∏ y ∈ U, p y) + ∑ y ∈ U, ((1 - p y) / (k : ℝ)) * ∏ z ∈ U.erase y, p z ≤
          ∏ y ∈ U, (p y + (1 - p y) / (k : ℝ)) :=
      prod_add_sum_mul_erase_le_prod_add U p (fun y ↦ (1 - p y) / (k : ℝ))
        (fun y _ ↦ hp_nn y) (fun y _ ↦ div_nonneg (sub_nonneg.mpr (hp_le1 y)) hk_pos.le)
    have hU_new :
        ∀ y ∈ U, p y + (1 - p y) / (k : ℝ) = 1 - (1 - 1 / (k : ℝ)) ^ d y := fun y hy ↦ by
      rw [hd_U y hy, pow_succ']; dsimp [p]; ring
    have hTU_new : ∀ y ∈ T \ U, p y = 1 - (1 - 1 / (k : ℝ)) ^ d y := fun y hy ↦ by
      rw [hd_notU y (Finset.mem_sdiff.mp hy).2 (Finset.mem_sdiff.mp hy).1]
    have hsplit_X : ∑ x : Fin k, ∏ y ∈ S x, p y =
        (∑ x ∈ X₀, ∏ y ∈ S x, p y) + ∑ x ∈ X₁, ∏ y ∈ S x, p y := by
      rw [add_comm]
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun x : Fin k ↦ ∃ y ∈ U, hit 0 x = some y) (fun x ↦ ∏ y ∈ S x, p y)).symm
    have hfactor_sum : ∑ x : Fin k, ∏ y ∈ S x, p y ≤
        (k : ℝ) * ∏ y ∈ T, (1 - (1 - 1 / (k : ℝ)) ^ d y) := by
      rw [hsplit_X, hX₀_val, hX₀_card, hX₁_val]
      have hsum_er : ∑ y ∈ U, ∏ z ∈ T.erase y, p z =
          (∏ z ∈ T \ U, p z) * ∑ y ∈ U, ∏ z ∈ U.erase y, p z := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl hprod_erase
      rw [hprod_T, hsum_er]
      have hTU_nn : 0 ≤ ∏ z ∈ T \ U, p z := Finset.prod_nonneg fun z _ ↦ hp_nn z
      calc
        ((k : ℝ) - (U.card : ℝ)) * ((∏ z ∈ T \ U, p z) * ∏ z ∈ U, p z) +
            (∏ z ∈ T \ U, p z) * ∑ y ∈ U, ∏ z ∈ U.erase y, p z
            = (∏ z ∈ T \ U, p z) * (((k : ℝ) - (U.card : ℝ)) * (∏ y ∈ U, p y) +
                ∑ y ∈ U, ∏ z ∈ U.erase y, p z) := by ring
        _ = (∏ z ∈ T \ U, p z) * ((k : ℝ) *
              ((∏ y ∈ U, p y) + ∑ y ∈ U, ((1 - p y) / (k : ℝ)) * ∏ z ∈ U.erase y, p z)) := by
              rw [halgebra]
        _ ≤ (∏ z ∈ T \ U, p z) * ((k : ℝ) * ∏ y ∈ U, (p y + (1 - p y) / (k : ℝ))) := by gcongr
        _ = (k : ℝ) * ((∏ z ∈ T \ U, (1 - (1 - 1 / (k : ℝ)) ^ d z)) *
              ∏ y ∈ U, (1 - (1 - 1 / (k : ℝ)) ^ d y)) := by
              rw [Finset.prod_congr rfl hTU_new, Finset.prod_congr rfl hU_new]; ring
        _ = (k : ℝ) * ∏ y ∈ T, (1 - (1 - 1 / (k : ℝ)) ^ d y) := by rw [Finset.prod_sdiff hUT]
    calc
      (F_succ.card : ℝ) ≤ (k : ℝ) ^ n * ∑ x : Fin k, ∏ y ∈ S x, p y := hsum_ih
      _ ≤ (k : ℝ) ^ n * ((k : ℝ) * ∏ y ∈ T, (1 - (1 - 1 / (k : ℝ)) ^ d y)) := by gcongr
      _ = (k : ℝ) ^ (n + 1) * ∏ y ∈ T, (1 - (1 - 1 / (k : ℝ)) ^ d y) := by
            rw [pow_succ]; ring

end CouponCollector

section UpperBound

private lemma log_natCast_le_half_mul_of_sq_le {c : ℝ} (hc : 0 < c) {D : ℕ}
    (hD : (4 / c) ^ 2 ≤ (D : ℝ)) : Real.log (D : ℝ) ≤ (c / 2) * D := by
  have hD_pos : (0 : ℝ) < D := lt_of_lt_of_le (by positivity) hD
  have hlog_half : Real.log (D : ℝ) ≤ (D : ℝ) ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) :=
    Real.log_natCast_le_rpow_div D (by norm_num)
  have hsq : ((4 / c : ℝ) ^ 2) ^ (1 / 2 : ℝ) ≤ (D : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hD (by norm_num)
  rw [← Real.rpow_natCast (4 / c) 2, ← Real.rpow_mul (by positivity)] at hsq
  norm_num at hsq
  have hmul : (4 : ℝ) ≤ c * (D : ℝ) ^ (1 / 2 : ℝ) := by
    have := mul_le_mul_of_nonneg_left hsq hc.le
    rwa [mul_div_cancel₀ _ hc.ne'] at this
  have hD_eq : (D : ℝ) = (D : ℝ) ^ (1 / 2 : ℝ) * (D : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hD_pos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
  calc
    Real.log (D : ℝ) ≤ 2 * (D : ℝ) ^ (1 / 2 : ℝ) := by linarith
    _ ≤ ((c / 2) * (D : ℝ) ^ (1 / 2 : ℝ)) * (D : ℝ) ^ (1 / 2 : ℝ) := by gcongr; linarith
    _ = (c / 2) * D := by rw [mul_assoc, ← hD_eq]

private lemma one_sub_inv_succ_pow_ge_one_third (M : ℕ) :
    (1 / 3 : ℝ) ≤ (1 - 1 / ((M : ℝ) + 1)) ^ M := by
  by_cases hM : M = 0
  · subst hM; norm_num
  · have hM_pos : (0 : ℝ) < M := by positivity
    have hbase : 1 - 1 / ((M : ℝ) + 1) = (1 + 1 / (M : ℝ))⁻¹ := by
      field_simp [hM_pos.ne']; ring
    have hpow : (1 + 1 / (M : ℝ)) ^ M ≤ Real.exp 1 := by
      have h1 : 1 + 1 / (M : ℝ) ≤ Real.exp (1 / (M : ℝ)) := by
        linarith [Real.add_one_le_exp (1 / (M : ℝ))]
      calc
        (1 + 1 / (M : ℝ)) ^ M ≤ (Real.exp (1 / (M : ℝ))) ^ M := by gcongr
        _ = Real.exp ((M : ℝ) * (1 / (M : ℝ))) := by rw [← Real.exp_natCast_mul]
        _ = Real.exp 1 := by congr 1; field_simp [hM_pos.ne']
    have hlt3 : (1 + 1 / (M : ℝ)) ^ M ≤ 3 :=
      hpow.trans (by linarith [Real.exp_one_lt_d9])
    rw [hbase, inv_pow]
    simpa [one_div] using inv_anti₀ (by positivity : 0 < (1 + 1 / (M : ℝ)) ^ M) hlt3

private lemma analytic_lll_threshold (ε : ℝ) (hε : 0 < ε) :
    ∃ D₀ : ℕ, 3 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
      let k := ⌈(1 + ε) * (D : ℝ) / Real.log (D : ℝ)⌉₊
      2 ≤ k ∧
        (1 - (1 - 1 / (k : ℝ)) ^ D) ^ k ≤ 1 / (3 * (((k * D : ℕ) : ℝ) ^ 2 + 1)) := by
  let η : ℝ := (ε / 2) / (1 + ε / 2)
  have hη_pos : 0 < η := by positivity
  let m : ℕ := ⌈10 / η⌉₊
  have hm_pos : (0 : ℝ) < m := by
    have : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
      have : (10 : ℝ) / η ≤ 0 := by simpa [m, h0] using Nat.le_ceil (10 / η)
      linarith [show (0 : ℝ) < 10 / η by positivity]
    positivity
  have hm_η : (5 : ℝ) ≤ (m : ℝ) * (η / 2) := by
    have : 10 ≤ (m : ℝ) * η := (div_le_iff₀ hη_pos).mp (Nat.le_ceil _)
    linarith
  let c₁ : ℝ := (η / (2 * (m : ℝ))) ^ m
  have hc₁_pos : 0 < c₁ := by positivity
  let C : ℝ := 3 * (4 * (1 + ε) ^ 2 + 1)
  have hC_pos : 0 < C := by positivity
  let D₀ : ℕ := max 3 (max (⌈(4 / ε) ^ 2⌉₊ + 1) (⌈C / c₁⌉₊ + 1))
  refine ⟨D₀, le_max_left _ _, fun D hD ↦ ?_⟩
  have hD3 : 3 ≤ D := le_trans (le_max_left _ _) hD
  have hD_sqrt : (⌈(4 / ε) ^ 2⌉₊ + 1 : ℕ) ≤ D :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hD
  have hD_poly : (⌈C / c₁⌉₊ + 1 : ℕ) ≤ D :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hD
  have hD_pos : (0 : ℝ) < D := by positivity
  have hD_ge3 : (3 : ℝ) ≤ D := by exact_mod_cast hD3
  have hlog_gt_one : 1 < Real.log (D : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlog_pos : 0 < Real.log (D : ℝ) := by linarith
  have hlog_le_eps : Real.log (D : ℝ) ≤ (ε / 2) * D :=
    log_natCast_le_half_mul_of_sq_le hε <|
      (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_of_succ_le hD_sqrt))
  set k : ℕ := ⌈(1 + ε) * (D : ℝ) / Real.log (D : ℝ)⌉₊
  have hk_ge_real : (1 + ε) * (D : ℝ) / Real.log (D : ℝ) ≤ k := Nat.le_ceil _
  have hk_lt_real : (k : ℝ) < (1 + ε) * (D : ℝ) / Real.log (D : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hk_sub_ge : (1 + ε / 2) * (D : ℝ) / Real.log (D : ℝ) ≤ (k : ℝ) - 1 := by
    have h1 : 1 ≤ (ε / 2) * (D : ℝ) / Real.log (D : ℝ) := (one_le_div hlog_pos).mpr hlog_le_eps
    linarith [show (1 + ε) * (D : ℝ) / Real.log (D : ℝ) =
      (1 + ε / 2) * (D : ℝ) / Real.log (D : ℝ) + (ε / 2) * (D : ℝ) / Real.log (D : ℝ) by ring]
  have hk_ge2 : 2 ≤ k := by
    have hgt1 : (1 : ℝ) < (1 + ε / 2) * (D : ℝ) / Real.log (D : ℝ) := by
      rw [one_lt_div hlog_pos]
      have hlog_lt_D : Real.log (D : ℝ) < D := by linarith [Real.log_le_sub_one_of_pos hD_pos]
      nlinarith
    exact_mod_cast (show (2 : ℝ) < k by linarith).le
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk_ge2
    linarith
  have hk_le_D : (k : ℝ) ≤ 2 * (1 + ε) * D := by
    have hdiv_le : (1 + ε) * (D : ℝ) / Real.log (D : ℝ) ≤ (1 + ε) * D :=
      div_le_self (by positivity) hlog_gt_one.le
    have h1_le : (1 : ℝ) ≤ (1 + ε) * D := by nlinarith
    linarith
  have hratio : (D : ℝ) / ((k : ℝ) - 1) ≤ (1 - η) * Real.log (D : ℝ) := by
    have h1mη : 1 - η = 1 / (1 + ε / 2) := by
      dsimp [η]; field_simp [show 1 + ε / 2 ≠ 0 by positivity]; ring
    rw [h1mη, div_le_iff₀ hk1_pos]
    have hmul := mul_le_mul_of_nonneg_right hk_sub_ge
      (div_nonneg hlog_pos.le (by positivity : (0 : ℝ) ≤ 1 + ε / 2))
    have hsimp : (1 + ε / 2) * (D : ℝ) / Real.log (D : ℝ) *
        (Real.log (D : ℝ) / (1 + ε / 2)) = D := by
      field_simp [hlog_pos.ne', show 1 + ε / 2 ≠ 0 by positivity]
    have hsimp2 : (1 : ℝ) / (1 + ε / 2) * Real.log (D : ℝ) =
        Real.log (D : ℝ) / (1 + ε / 2) := by ring
    rw [hsimp2]; linarith
  have h1sub_exp : Real.exp (-1 / ((k : ℝ) - 1)) ≤ 1 - 1 / (k : ℝ) := by
    have h1mk_pos : 0 < 1 - 1 / (k : ℝ) := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk_ge2
      have : 1 / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
      linarith
    have hrecip : (1 - 1 / (k : ℝ))⁻¹ = 1 + 1 / ((k : ℝ) - 1) := by
      field_simp [hk_pos.ne', hk1_pos.ne']; ring
    have hexp_le : (1 - 1 / (k : ℝ))⁻¹ ≤ Real.exp (1 / ((k : ℝ) - 1)) := by
      rw [hrecip]; linarith [Real.add_one_le_exp (1 / ((k : ℝ) - 1))]
    calc
      Real.exp (-1 / ((k : ℝ) - 1)) = (Real.exp (1 / ((k : ℝ) - 1)))⁻¹ := by
        rw [neg_div, Real.exp_neg]
      _ ≤ ((1 - 1 / (k : ℝ))⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr h1mk_pos) hexp_le
      _ = 1 - 1 / (k : ℝ) := inv_inv _
  have hp_ge : (D : ℝ) ^ (-(1 - η)) ≤ (1 - 1 / (k : ℝ)) ^ D := by
    have hpow1 : (Real.exp (-1 / ((k : ℝ) - 1))) ^ D ≤ (1 - 1 / (k : ℝ)) ^ D :=
      pow_le_pow_left₀ (Real.exp_pos _).le h1sub_exp D
    have hpow2 : Real.exp (-(D : ℝ) / ((k : ℝ) - 1)) = (Real.exp (-1 / ((k : ℝ) - 1))) ^ D := by
      rw [← Real.exp_natCast_mul]; congr 1; ring
    have hexp_ge :
        Real.exp (-((1 - η) * Real.log (D : ℝ))) ≤ Real.exp (-(D : ℝ) / ((k : ℝ) - 1)) := by
      refine Real.exp_le_exp.mpr ?_; rw [neg_div]; linarith [hratio]
    have hrpow_eq : (D : ℝ) ^ (-(1 - η)) = Real.exp (-((1 - η) * Real.log (D : ℝ))) := by
      rw [Real.rpow_def_of_pos hD_pos]; congr 1; ring
    rw [hrpow_eq]
    exact hexp_ge.trans (hpow2 ▸ hpow1)
  have hkp_ge : (η / 2) * (D : ℝ) ^ (η / 2) ≤ (k : ℝ) * (1 - 1 / (k : ℝ)) ^ D := by
    have hk_ge_Dlog : (D : ℝ) / Real.log (D : ℝ) ≤ k :=
      (div_le_div_of_nonneg_right (by linarith) hlog_pos.le).trans hk_ge_real
    have hlog_eta : Real.log (D : ℝ) ≤ (D : ℝ) ^ (η / 2) / (η / 2) :=
      Real.log_natCast_le_rpow_div D (half_pos hη_pos)
    have hstep1 : (D : ℝ) ^ η / Real.log (D : ℝ) ≤ (k : ℝ) * (1 - 1 / (k : ℝ)) ^ D := by
      have hrpow_mul : (D : ℝ) * (D : ℝ) ^ (-(1 - η)) = (D : ℝ) ^ η := by
        calc
          (D : ℝ) * (D : ℝ) ^ (-(1 - η)) = (D : ℝ) ^ (1 : ℝ) * (D : ℝ) ^ (-(1 - η)) := by
            rw [Real.rpow_one]
          _ = (D : ℝ) ^ ((1 : ℝ) + -(1 - η)) := by rw [← Real.rpow_add hD_pos]
          _ = (D : ℝ) ^ η := by congr 1; ring
      calc
        (D : ℝ) ^ η / Real.log (D : ℝ)
            = ((D : ℝ) / Real.log (D : ℝ)) * (D : ℝ) ^ (-(1 - η)) := by
              rw [div_mul_eq_mul_div, hrpow_mul]
        _ ≤ (k : ℝ) * (1 - 1 / (k : ℝ)) ^ D := by gcongr
    have hD_eta : (D : ℝ) ^ η = (D : ℝ) ^ (η / 2) * (D : ℝ) ^ (η / 2) := by
      rw [← Real.rpow_add hD_pos]; congr 1; ring
    have hstep2 : (η / 2) * (D : ℝ) ^ (η / 2) ≤ (D : ℝ) ^ η / Real.log (D : ℝ) := by
      rw [le_div_iff₀ hlog_pos, hD_eta]
      have hlog_mul : (η / 2) * Real.log (D : ℝ) ≤ (D : ℝ) ^ (η / 2) := by
        have := mul_le_mul_of_nonneg_left hlog_eta (half_pos hη_pos).le
        rwa [mul_div_cancel₀ _ (half_pos hη_pos).ne'] at this
      calc
        (η / 2) * (D : ℝ) ^ (η / 2) * Real.log (D : ℝ)
            = (D : ℝ) ^ (η / 2) * ((η / 2) * Real.log (D : ℝ)) := by ring
        _ ≤ (D : ℝ) ^ (η / 2) * (D : ℝ) ^ (η / 2) := by gcongr
    exact hstep2.trans hstep1
  let u : ℝ := (η / 2) * (D : ℝ) ^ (η / 2)
  have hexp_u_ge : c₁ * (D : ℝ) ^ 5 ≤ Real.exp u := by
    have h1 : (u / (m : ℝ)) ^ m ≤ Real.exp u := by
      have hle : u / (m : ℝ) ≤ Real.exp (u / (m : ℝ)) := by
        linarith [Real.add_one_le_exp (u / (m : ℝ))]
      calc
        (u / (m : ℝ)) ^ m ≤ (Real.exp (u / (m : ℝ))) ^ m := by gcongr
        _ = Real.exp ((m : ℝ) * (u / (m : ℝ))) := by rw [← Real.exp_natCast_mul]
        _ = Real.exp u := by congr 1; field_simp [hm_pos.ne']
    have h2 : (u / (m : ℝ)) ^ m = c₁ * (D : ℝ) ^ ((m : ℝ) * (η / 2)) := by
      dsimp [u, c₁]
      rw [show (η / 2) * (D : ℝ) ^ (η / 2) / (m : ℝ) = (η / (2 * (m : ℝ))) * (D : ℝ) ^ (η / 2) by
        ring, mul_pow, ← Real.rpow_natCast ((D : ℝ) ^ (η / 2)) m, ← Real.rpow_mul hD_pos.le]
      congr 2; ring
    have h3 : (D : ℝ) ^ 5 ≤ (D : ℝ) ^ ((m : ℝ) * (η / 2)) := by
      rw [← Real.rpow_natCast (D : ℝ) 5]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) hm_η
    calc
      c₁ * (D : ℝ) ^ 5 ≤ c₁ * (D : ℝ) ^ ((m : ℝ) * (η / 2)) := by gcongr
      _ = (u / (m : ℝ)) ^ m := h2.symm
      _ ≤ Real.exp u := h1
  have hpoly_le : 3 * (((k * D : ℕ) : ℝ) ^ 2 + 1) ≤ c₁ * (D : ℝ) ^ 5 := by
    have hC_le : C ≤ c₁ * (D : ℝ) := by
      have h1 : C / c₁ ≤ D := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le hD_poly)
      exact (div_le_iff₀ hc₁_pos).mp h1 |>.trans_eq (mul_comm _ _)
    have hkd_sq : (((k * D : ℕ) : ℝ) ^ 2 + 1) ≤ (4 * (1 + ε) ^ 2 + 1) * (D : ℝ) ^ 4 := by
      have hkd : ((k * D : ℕ) : ℝ) ≤ 2 * (1 + ε) * (D : ℝ) ^ 2 := by
        push_cast; nlinarith [hk_le_D]
      have h1_le_D4 : (1 : ℝ) ≤ (D : ℝ) ^ 4 := one_le_pow₀ (by linarith)
      have hkd2 : ((k * D : ℕ) : ℝ) ^ 2 ≤ 4 * (1 + ε) ^ 2 * (D : ℝ) ^ 4 := by
        calc
          ((k * D : ℕ) : ℝ) ^ 2 ≤ (2 * (1 + ε) * (D : ℝ) ^ 2) ^ 2 := by gcongr
          _ = 4 * (1 + ε) ^ 2 * (D : ℝ) ^ 4 := by ring
      linarith
    calc
      3 * (((k * D : ℕ) : ℝ) ^ 2 + 1)
          ≤ 3 * ((4 * (1 + ε) ^ 2 + 1) * (D : ℝ) ^ 4) := by gcongr
      _ = C * (D : ℝ) ^ 4 := by dsimp [C]; ring
      _ ≤ (c₁ * (D : ℝ)) * (D : ℝ) ^ 4 := by gcongr
      _ = c₁ * (D : ℝ) ^ 5 := by ring
  have hmain_bound :
      (1 - (1 - 1 / (k : ℝ)) ^ D) ^ k ≤ 1 / (3 * (((k * D : ℕ) : ℝ) ^ 2 + 1)) := by
    have h1p_nn : 0 ≤ 1 - (1 - 1 / (k : ℝ)) ^ D := by
      have h1mk_le : 1 - 1 / (k : ℝ) ≤ 1 := by linarith [show (0 : ℝ) ≤ 1 / k by positivity]
      have h1mk_nn : 0 ≤ 1 - 1 / (k : ℝ) := by
        have : 1 / (k : ℝ) ≤ 1 :=
          div_le_one_of_le₀ (by exact_mod_cast hk_ge2.trans' (by omega)) hk_pos.le
        linarith
      linarith [pow_le_one₀ h1mk_nn h1mk_le (n := D)]
    have hexp_bound : (1 - (1 - 1 / (k : ℝ)) ^ D) ^ k ≤ Real.exp (-u) := by
      have h1_le : 1 - (1 - 1 / (k : ℝ)) ^ D ≤ Real.exp (-((1 - 1 / (k : ℝ)) ^ D)) := by
        linarith [Real.add_one_le_exp (-((1 - 1 / (k : ℝ)) ^ D))]
      calc
        (1 - (1 - 1 / (k : ℝ)) ^ D) ^ k
            ≤ (Real.exp (-((1 - 1 / (k : ℝ)) ^ D))) ^ k := pow_le_pow_left₀ h1p_nn h1_le k
        _ = Real.exp (-((k : ℝ) * (1 - 1 / (k : ℝ)) ^ D)) := by
              rw [← Real.exp_natCast_mul]; congr 1; ring
        _ ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by dsimp [u]; linarith [hkp_ge])
    calc
      (1 - (1 - 1 / (k : ℝ)) ^ D) ^ k ≤ Real.exp (-u) := hexp_bound
      _ = (Real.exp u)⁻¹ := Real.exp_neg u
      _ ≤ (3 * (((k * D : ℕ) : ℝ) ^ 2 + 1))⁻¹ :=
            inv_anti₀ (by positivity) (hpoly_le.trans hexp_u_ge)
      _ = 1 / (3 * (((k * D : ℕ) : ℝ) ^ 2 + 1)) := (one_div _).symm
  exact ⟨hk_ge2, hmain_bound⟩

/-- **Cambie--Kang (2022) upper bound**: for every `ε > 0`, there exists a degree threshold
`D₀ ≥ 2` such that for all `D ≥ D₀`, every bipartite correspondence-cover graph `H` of `G` with
maximum degree at most `D` and every part `L v` of size `⌈(1 + ε) * D / Real.log D⌉₊` admits an
independent transversal. -/
theorem exists_threshold_forall_hasIndepTransversal_of_bipartiteCorrespondenceCover
    (ε : ℝ) (hε : 0 < ε) :
    ∃ D₀ : ℕ, 2 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
      ∀ {V W : Type*} [Finite V] [Fintype W]
        {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V}
        {A_G B_G : Set V} {A_H B_H : Set W} {L : V → Set W},
        H.IsBipartiteCoverGraph G A_G B_G A_H B_H L →
        H.IsCorrespondenceCoverGraph G L →
        (∀ v : V, (L v).ncard = ⌈(1 + ε) * (D : ℝ) / Real.log (D : ℝ)⌉₊) →
        H.maxDegree ≤ D →
        H.HasIndepTransversal L := by
  classical
  obtain ⟨D₀, hD₀3, hanalytic⟩ := analytic_lll_threshold ε hε
  refine ⟨D₀, by omega, fun D hD {V W} _ _ {H} _ {G A_G B_G A_H B_H L} hbip hcorr hk_card
      hmaxDeg ↦ ?_⟩
  obtain ⟨hk_ge2, hprob_bound⟩ := hanalytic D hD
  set k : ℕ := ⌈(1 + ε) * (D : ℝ) / Real.log (D : ℝ)⌉₊
  have hk_ge1 : 1 ≤ k := by omega
  obtain ⟨hcov, hG_bip, hG_univ, hH_bip, _, hLA, hLB⟩ := isBipartiteCoverGraph_iff.mp hbip
  obtain ⟨_, hmatch⟩ := isCorrespondenceCoverGraph_iff.mp hcorr
  have hpart : IsPartitionMap L := (isCoverGraph_iff.mp hcov).1
  let instFV : Fintype V := Fintype.ofFinite V
  let α := {v : V // v ∈ A_G}
  let I := {w : V // w ∈ B_G}
  let LvFin : V → Finset W := fun v ↦ (Set.toFinite (L v)).toFinset
  have hLv_card : ∀ v : V, (LvFin v).card = k := fun v ↦ by
    rw [← Set.ncard_eq_toFinset_card (L v) (Set.toFinite (L v)), hk_card v]
  let eL : ∀ v : V, Fin k ≃ LvFin v := fun v ↦ (Finset.equivFinOfCardEq (hLv_card v)).symm
  let pick : V → Fin k → W := fun v j ↦ (eL v j).val
  have hpick_mem : ∀ v j, pick v j ∈ L v := fun v j ↦
    (Set.Finite.mem_toFinset _).mp (eL v j).property
  have hpick_inj : ∀ v, Function.Injective (pick v) := fun v _ _ h ↦
    (eL v).injective (Subtype.ext h)
  have hne_AB : ∀ (v : α) (w : I), v.val ≠ w.val := fun v w h ↦
    Set.disjoint_left.mp hG_bip.disjoint v.property (h ▸ w.property)
  let supp : I → Finset α := fun w ↦
    Finset.univ.filter fun v : α ↦ (minCoveredGraph H L).Adj v.val w.val
  let bad : I → (α → Fin k) → Prop := fun w f ↦
    ∀ j : Fin k, ∃ v : α, H.Adj (pick v.val (f v)) (pick w.val j)
  let dep : I → Finset I := fun w ↦
    Finset.univ.filter fun w' : I ↦ w' ≠ w ∧ ¬ Disjoint (supp w) (supp w')
  have hloc : ∀ w f g, (∀ v ∈ supp w, f v = g v) → (bad w f ↔ bad w g) := by
    intro w f g hfg
    constructor <;> intro h j <;> obtain ⟨v, hv⟩ := h j
    · have hvsupp : v ∈ supp w := Finset.mem_filter.mpr ⟨Finset.mem_univ v,
        minCoveredGraph_adj.mpr ⟨hne_AB v w, pick v.val (f v), hpick_mem _ _,
          pick w.val j, hpick_mem _ _, hv⟩⟩
      exact ⟨v, hfg v hvsupp ▸ hv⟩
    · have hvsupp : v ∈ supp w := Finset.mem_filter.mpr ⟨Finset.mem_univ v,
        minCoveredGraph_adj.mpr ⟨hne_AB v w, pick v.val (g v), hpick_mem _ _,
          pick w.val j, hpick_mem _ _, hv⟩⟩
      exact ⟨v, (hfg v hvsupp).symm ▸ hv⟩
  have hdep : ∀ w w', w' ≠ w → w' ∉ dep w → Disjoint (supp w) (supp w') := fun w w' hne hnot ↦ by
    by_contra hndisj
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ w', hne, hndisj⟩)
  have hmin_deg : ∀ v : V, (minCoveredGraph H L).degree v ≤ k * D := fun v ↦
    @minCoveredGraph_degree_le V W instFV _ H _ L hpart _ v k D
      (hk_card v).le fun x _ ↦ (H.degree_le_maxDegree x).trans hmaxDeg
  have hsupp_card : ∀ w : I, (supp w).card ≤ k * D := by
    intro w
    have hsub : (supp w).image Subtype.val ⊆ (minCoveredGraph H L).neighborFinset w.val := by
      rintro u hu
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
      rw [SimpleGraph.mem_neighborFinset]
      exact ((Finset.mem_filter.mp hv).2).symm
    calc
      (supp w).card = ((supp w).image Subtype.val).card :=
        (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ ((minCoveredGraph H L).neighborFinset w.val).card := Finset.card_le_card hsub
      _ = (minCoveredGraph H L).degree w.val := SimpleGraph.card_neighborFinset_eq_degree _ _
      _ ≤ k * D := hmin_deg w.val
  have hdep_card : ∀ w : I, (dep w).card ≤ (k * D) ^ 2 := by
    intro w
    let N := (supp w).biUnion fun v : α ↦ (minCoveredGraph H L).neighborFinset v.val
    have hsub : (dep w).image Subtype.val ⊆ N := by
      rintro u hu
      obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨v, hv1, hv2⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hw').2.2
      refine Finset.mem_biUnion.mpr ⟨v, hv1, ?_⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact (Finset.mem_filter.mp hv2).2
    calc
      (dep w).card = ((dep w).image Subtype.val).card :=
        (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ N.card := Finset.card_le_card hsub
      _ ≤ ∑ v ∈ supp w, ((minCoveredGraph H L).neighborFinset v.val).card := Finset.card_biUnion_le
      _ = ∑ v ∈ supp w, (minCoveredGraph H L).degree v.val :=
            Finset.sum_congr rfl fun v _ ↦ SimpleGraph.card_neighborFinset_eq_degree _ _
      _ ≤ ∑ _v ∈ supp w, (k * D) := Finset.sum_le_sum fun v _ ↦ hmin_deg v.val
      _ = (supp w).card * (k * D) := by simp
      _ ≤ (k * D) * (k * D) := Nat.mul_le_mul_right _ (hsupp_card w)
      _ = (k * D) ^ 2 := by ring
  let M : ℕ := (k * D) ^ 2
  let x : I → ℝ := fun _ ↦ 1 / ((M : ℝ) + 1)
  have hx0 : ∀ w : I, 0 ≤ x w := fun _ ↦ by positivity
  have hx1 : ∀ w : I, x w < 1 := fun _ ↦ by
    have hM1 : 1 ≤ M := by
      have : 1 ≤ D := by omega
      dsimp [M]
      exact Nat.one_le_pow _ _ (Nat.mul_pos hk_ge1 this)
    dsimp [x]
    rw [div_lt_one (by positivity)]
    have hM1R : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    linarith
  have hlll : ∀ w : I, Finset.uniformProb (bad w) ≤ x w * ∏ w' ∈ dep w, (1 - x w') := by
    intro w
    let n : ℕ := Fintype.card α
    let eA : α ≃ Fin n := Fintype.equivFin α
    let hit : Fin n → Fin k → Option (Fin k) := fun i c ↦
      if h : ∃ j : Fin k, H.Adj (pick (eA.symm i).val c) (pick w.val j)
      then some h.choose
      else none
    have hhit_iff :
        ∀ i c j, hit i c = some j ↔ H.Adj (pick (eA.symm i).val c) (pick w.val j) := by
      intro i c j
      constructor
      · intro h
        dsimp [hit] at h
        split_ifs at h with hex
        · exact (Option.some.inj h) ▸ hex.choose_spec
      · intro hadj
        dsimp [hit]
        split
        · rename_i h
          congr 1
          exact hpick_inj w.val (hmatch (hne_AB (eA.symm i) w) (pick (eA.symm i).val c)
            (hpick_mem _ c) (pick w.val h.choose) (hpick_mem _ _) (pick w.val j)
            (hpick_mem _ _) h.choose_spec hadj)
        · rename_i h
          exact (h ⟨j, hadj⟩).elim
    have hinj_hit : ∀ (i : Fin n) (c₁ c₂ j : Fin k),
        hit i c₁ = some j → hit i c₂ = some j → c₁ = c₂ := fun i c₁ c₂ j h₁ h₂ ↦
      hpick_inj _ (hmatch (hne_AB (eA.symm i) w).symm (pick w.val j) (hpick_mem _ _)
        (pick (eA.symm i).val c₁) (hpick_mem _ _) (pick (eA.symm i).val c₂) (hpick_mem _ _)
        ((hhit_iff i c₁ j).mp h₁).symm ((hhit_iff i c₂ j).mp h₂).symm)
    have hd_le_D : ∀ j : Fin k,
        (Finset.univ.filter fun p : Fin n × Fin k ↦ hit p.1 p.2 = some j).card ≤ D := by
      intro j
      let S_j := Finset.univ.filter fun p : Fin n × Fin k ↦ hit p.1 p.2 = some j
      let φ : Fin n × Fin k → W := fun p ↦ pick (eA.symm p.1).val p.2
      have hφ_inj : Function.Injective φ := by
        rintro ⟨i₁, c₁⟩ ⟨i₂, c₂⟩ h
        have hmem : pick (eA.symm i₁).val c₁ ∈ L (eA.symm i₂).val := by
          simpa [φ, h] using hpick_mem (eA.symm i₂).val c₂
        have hi : (eA.symm i₁).val = (eA.symm i₂).val :=
          hpart.eq_of_mem (hpick_mem _ c₁) hmem
        have hi' : i₁ = i₂ := eA.symm.injective (Subtype.ext hi)
        subst hi'
        exact Prod.ext rfl (hpick_inj _ h)
      have hsub : S_j.image φ ⊆ H.neighborFinset (pick w.val j) := by
        rintro u hu
        obtain ⟨⟨i, c⟩, hp, rfl⟩ := Finset.mem_image.mp hu
        rw [SimpleGraph.mem_neighborFinset]
        exact ((hhit_iff i c j).mp (Finset.mem_filter.mp hp).2).symm
      calc
        S_j.card = (S_j.image φ).card := (Finset.card_image_of_injective _ hφ_inj).symm
        _ ≤ (H.neighborFinset (pick w.val j)).card := Finset.card_le_card hsub
        _ = H.degree (pick w.val j) := SimpleGraph.card_neighborFinset_eq_degree _ _
        _ ≤ H.maxDegree := H.degree_le_maxDegree _
        _ ≤ D := hmaxDeg
    have hcard_bad :
        (Finset.univ.filter (bad w)).card =
          (Finset.univ.filter fun g : Fin n → Fin k ↦
            ∀ j ∈ (Finset.univ : Finset (Fin k)), ∃ i : Fin n, hit i (g i) = some j).card := by
      refine Finset.card_bij (fun f _ i ↦ f (eA.symm i)) ?_ ?_ ?_
      · intro f hf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
        intro j _
        obtain ⟨v, hv⟩ := hf j
        exact ⟨eA v, (hhit_iff (eA v) _ j).mpr (by simpa using hv)⟩
      · intro f₁ _ f₂ _ h
        funext v
        simpa using congrFun h (eA v)
      · intro g hg
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
        refine ⟨fun v ↦ g (eA v), ?_, funext fun i ↦ by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro j
        obtain ⟨i, hi⟩ := hg j trivial
        exact ⟨eA.symm i, by simpa using (hhit_iff i (g i) j).mp hi⟩
    have hcoupon := card_filter_forall_hit_le hk_ge1 hit hinj_hit Finset.univ
    have hprob_le_prod :
        Finset.uniformProb (bad w) ≤ ∏ j : Fin k, (1 - (1 - 1 / (k : ℝ)) ^
          ((Finset.univ.filter fun p : Fin n × Fin k ↦ hit p.1 p.2 = some j).card)) := by
      have hup : Finset.uniformProb (bad w) =
          ((Finset.univ.filter (bad w)).card : ℝ) / (Fintype.card (α → Fin k) : ℝ) := rfl
      rw [hup, hcard_bad, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      exact (div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) ^ n)).mpr
        (by simpa [mul_comm] using hcoupon)
    have hprod_le_pow :
        ∏ j : Fin k, (1 - (1 - 1 / (k : ℝ)) ^
            ((Finset.univ.filter fun p : Fin n × Fin k ↦ hit p.1 p.2 = some j).card)) ≤
          (1 - (1 - 1 / (k : ℝ)) ^ D) ^ k := by
      have h1mk_nn : 0 ≤ 1 - 1 / (k : ℝ) := by
        have : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk_ge1) (by positivity)
        linarith
      have h1mk_le : 1 - 1 / (k : ℝ) ≤ 1 := by
        linarith [show (0 : ℝ) ≤ 1 / (k : ℝ) by positivity]
      calc
        ∏ j : Fin k, (1 - (1 - 1 / (k : ℝ)) ^
            ((Finset.univ.filter fun p : Fin n × Fin k ↦ hit p.1 p.2 = some j).card))
            ≤ ∏ _j : Fin k, (1 - (1 - 1 / (k : ℝ)) ^ D) := by
              refine Finset.prod_le_prod₀ (fun j _ ↦ ?_) (fun j _ ↦ ?_)
              · have := pow_le_one₀ h1mk_nn h1mk_le (n := (Finset.univ.filter fun
                  p : Fin n × Fin k ↦ hit p.1 p.2 = some j).card)
                linarith
              · have := pow_le_pow_of_le_one h1mk_nn h1mk_le (hd_le_D j)
                linarith
        _ = (1 - (1 - 1 / (k : ℝ)) ^ D) ^ k := by simp
    have hrhs_ge : 1 / (3 * (((k * D : ℕ) : ℝ) ^ 2 + 1)) ≤ x w * ∏ w' ∈ dep w, (1 - x w') := by
      have hprod_ge : (1 / 3 : ℝ) ≤ ∏ w' ∈ dep w, (1 - x w') := by
        have h1mx_nn : 0 ≤ 1 - 1 / ((M : ℝ) + 1) := by
          have : 1 / ((M : ℝ) + 1) ≤ 1 :=
            div_le_one_of_le₀ (by linarith [show (0 : ℝ) ≤ (M : ℝ) by positivity]) (by positivity)
          linarith
        have h1mx_le : 1 - 1 / ((M : ℝ) + 1) ≤ 1 := by
          linarith [show (0 : ℝ) ≤ 1 / ((M : ℝ) + 1) by positivity]
        calc
          (1 / 3 : ℝ) ≤ (1 - 1 / ((M : ℝ) + 1)) ^ M := one_sub_inv_succ_pow_ge_one_third M
          _ ≤ (1 - 1 / ((M : ℝ) + 1)) ^ (dep w).card :=
                pow_le_pow_of_le_one h1mx_nn h1mx_le (hdep_card w)
          _ = ∏ w' ∈ dep w, (1 - x w') := by simp [x]
      have hx_eq : x w * (1 / 3 : ℝ) = 1 / (3 * (((k * D : ℕ) : ℝ) ^ 2 + 1)) := by
        dsimp [x, M]; push_cast; rw [one_div, one_div, one_div, ← mul_inv]; congr 1; ring
      calc
        1 / (3 * (((k * D : ℕ) : ℝ) ^ 2 + 1)) = x w * (1 / 3 : ℝ) := hx_eq.symm
        _ ≤ x w * ∏ w' ∈ dep w, (1 - x w') := by gcongr
    exact hprob_le_prod.trans (hprod_le_pow.trans (hprob_bound.trans hrhs_ge))
  have : Nonempty (Fin k) := ⟨⟨0, hk_ge1⟩⟩
  obtain ⟨f, hf⟩ :=
    Finset.exists_forall_not_of_asymmetricLLL supp bad dep x hloc hdep hx0 hx1 hlll
  have hgood_w : ∀ w : I, ∃ j : Fin k, ∀ v : α, ¬ H.Adj (pick v.val (f v)) (pick w.val j) := by
    intro w
    have hnot := hf w
    dsimp [bad] at hnot
    push Not at hnot
    exact hnot
  choose jw hjw using hgood_w
  have mem_B_of_not_A : ∀ v : V, v ∉ A_G → v ∈ B_G := fun v hv ↦
    (Set.mem_union _ _ _).mp (hG_univ ▸ Set.mem_univ v) |>.resolve_left hv
  let choice : V → W := fun v ↦
    if hv : v ∈ A_G then pick v (f ⟨v, hv⟩)
    else pick v (jw ⟨v, mem_B_of_not_A v hv⟩)
  rw [hasIndepTransversal_iff_exists_choice hpart.pairwiseDisjoint]
  refine ⟨choice, fun v ↦ ?_, fun u v hadj ↦ ?_⟩
  · dsimp [choice]; split_ifs <;> exact hpick_mem _ _
  · by_cases hu : u ∈ A_G <;> by_cases hv : v ∈ A_G
    · have huA : choice u ∈ A_H := by
        dsimp [choice]; split_ifs; exact hLA u hu (hpick_mem u _)
      have hvA : choice v ∈ A_H := by
        dsimp [choice]; split_ifs; exact hLA v hv (hpick_mem v _)
      rcases hH_bip.mem_of_adj hadj with ⟨_, h⟩ | ⟨h, _⟩
      · exact Set.disjoint_left.mp hH_bip.disjoint hvA h
      · exact Set.disjoint_left.mp hH_bip.disjoint huA h
    · exact hjw ⟨v, mem_B_of_not_A v hv⟩ ⟨u, hu⟩ (by simpa [choice, hu, hv] using hadj)
    · exact hjw ⟨u, mem_B_of_not_A u hu⟩ ⟨v, hv⟩ (by simpa [choice, hu, hv] using hadj.symm)
    · have huBH : choice u ∈ B_H := by
        dsimp [choice]; split_ifs; exact hLB u (mem_B_of_not_A u hu) (hpick_mem u _)
      have hvBH : choice v ∈ B_H := by
        dsimp [choice]; split_ifs; exact hLB v (mem_B_of_not_A v hv) (hpick_mem v _)
      rcases hH_bip.mem_of_adj hadj with ⟨h, _⟩ | ⟨_, h⟩
      · exact Set.disjoint_right.mp hH_bip.disjoint huBH h
      · exact Set.disjoint_right.mp hH_bip.disjoint hvBH h

end UpperBound

section LowerBound

/-- Canonical permutation-matched correspondence cover on `(Fin D ⊕ Fin D) × Fin k` over the
complete bipartite graph `K_{D, D}`: across `(Sum.inl i, Sum.inr j)`, vertex `(Sum.inl i, x)` is
adjacent precisely to `(Sum.inr j, π (i, j) x)`. -/
def permCorrespondenceCover {D k : ℕ} (π : Fin D × Fin D → Equiv.Perm (Fin k)) :
    SimpleGraph ((Fin D ⊕ Fin D) × Fin k) where
  Adj p q := match p.1, q.1 with
    | Sum.inl i, Sum.inr j => π (i, j) p.2 = q.2
    | Sum.inr j, Sum.inl i => π (i, j) q.2 = p.2
    | _, _ => False
  symm := ⟨by
    rintro ⟨u, x⟩ ⟨v, y⟩ h
    cases u <;> cases v <;> exact h⟩
  loopless := ⟨by
    rintro ⟨u, x⟩ h
    cases u <;> simp at h⟩

/-- Definitional expansion of `SimpleGraph.permCorrespondenceCover`. -/
lemma permCorrespondenceCover_def {D k : ℕ} (π : Fin D × Fin D → Equiv.Perm (Fin k))
    (p q : (Fin D ⊕ Fin D) × Fin k) :
    (permCorrespondenceCover π).Adj p q =
      match p.1, q.1 with
      | Sum.inl i, Sum.inr j => π (i, j) p.2 = q.2
      | Sum.inr j, Sum.inl i => π (i, j) q.2 = p.2
      | _, _ => False := by
  unfold permCorrespondenceCover
  rfl

/-- Adjacency characterization for `SimpleGraph.permCorrespondenceCover`. -/
@[simp, grind =]
theorem permCorrespondenceCover_adj {D k : ℕ} (π : Fin D × Fin D → Equiv.Perm (Fin k))
    (p q : (Fin D ⊕ Fin D) × Fin k) :
    (permCorrespondenceCover π).Adj p q ↔
      match p.1, q.1 with
      | Sum.inl i, Sum.inr j => π (i, j) p.2 = q.2
      | Sum.inr j, Sum.inl i => π (i, j) q.2 = p.2
      | _, _ => False := by
  unfold permCorrespondenceCover
  rfl

/-- Canonical vertex-fiber partition of `(Fin D ⊕ Fin D) × Fin k` indexed by `Fin D ⊕ Fin D`. -/
def permCorrespondencePartition (D k : ℕ) (v : Fin D ⊕ Fin D) :
    Set ((Fin D ⊕ Fin D) × Fin k) :=
  {p | p.1 = v}

/-- Definitional expansion of `SimpleGraph.permCorrespondencePartition`. -/
lemma permCorrespondencePartition_def (D k : ℕ) (v : Fin D ⊕ Fin D) :
    permCorrespondencePartition D k v = {p : (Fin D ⊕ Fin D) × Fin k | p.1 = v} := by
  unfold permCorrespondencePartition
  rfl

/-- Membership characterization for `SimpleGraph.permCorrespondencePartition`. -/
@[simp, grind =]
theorem mem_permCorrespondencePartition {D k : ℕ} {v : Fin D ⊕ Fin D}
    {p : (Fin D ⊕ Fin D) × Fin k} :
    p ∈ permCorrespondencePartition D k v ↔ p.1 = v := by
  unfold permCorrespondencePartition
  rfl

/-- Each part of `permCorrespondencePartition D k` has cardinality `k`. -/
theorem ncard_permCorrespondencePartition (D k : ℕ) (v : Fin D ⊕ Fin D) :
    (permCorrespondencePartition D k v).ncard = k := by
  have hfin : (Set.toFinite (permCorrespondencePartition D k v)).toFinset =
      Finset.univ.map ⟨fun x : Fin k ↦ (v, x), fun x y h ↦ by simpa using h⟩ := by
    ext p
    simp only [Set.Finite.mem_toFinset, mem_permCorrespondencePartition, Finset.mem_map,
      Finset.mem_univ, true_and]
    exact ⟨fun hp ↦ ⟨p.2, Prod.ext hp.symm rfl⟩, fun ⟨x, hx⟩ ↦ by subst hx; rfl⟩
  rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _), hfin, Finset.card_map, Finset.card_univ,
    Fintype.card_fin]

/-- `permCorrespondencePartition D k` is a partition map whenever `1 ≤ k`. -/
theorem isPartitionMap_permCorrespondencePartition {D k : ℕ} (hk : 1 ≤ k) :
    IsPartitionMap (permCorrespondencePartition D k) := by
  rw [isPartitionMap_iff]
  refine ⟨fun u v huv ↦ Set.disjoint_left.mpr fun p hpu hpv ↦ huv (hpu.symm.trans hpv),
    fun v ↦ ⟨(v, ⟨0, hk⟩), rfl⟩, ?_⟩
  ext p; simp

/-- `permCorrespondenceCover π` is a bipartite-cover graph of `completeBipartiteGraph (Fin D)
(Fin D)` with respect to `permCorrespondencePartition D k`. -/
theorem permCorrespondenceCover_isBipartiteCoverGraph {D k : ℕ} (hk : 1 ≤ k)
    (π : Fin D × Fin D → Equiv.Perm (Fin k)) :
    (permCorrespondenceCover π).IsBipartiteCoverGraph
      (completeBipartiteGraph (Fin D) (Fin D))
      (Set.range Sum.inl) (Set.range Sum.inr)
      {p | p.1 ∈ Set.range Sum.inl} {p | p.1 ∈ Set.range Sum.inr}
      (permCorrespondencePartition D k) := by
  rw [isBipartiteCoverGraph_iff]
  refine ⟨?_, IsBipartiteWith.completeBipartiteGraph (Fin D) (Fin D), ?_, ?_, ?_, ?_, ?_⟩
  · rw [isCoverGraph_iff]
    refine ⟨isPartitionMap_permCorrespondencePartition hk, fun u v huv x hx y hy hadj ↦ ?_⟩
    rw [mem_permCorrespondencePartition] at hx hy
    rw [permCorrespondenceCover_adj] at hadj
    subst hx hy
    rcases x with ⟨u', _⟩; rcases y with ⟨v', _⟩
    rcases u' with i | j <;> rcases v' with i' | j'
    · exact hadj
    · exact huv (by simp)
    · exact huv (by simp)
    · exact hadj
  · ext v; cases v <;> simp
  · refine ⟨Set.disjoint_left.mpr fun p ⟨i, hi⟩ ⟨j, hj⟩ ↦ Sum.inl_ne_inr (hi.trans hj.symm), ?_⟩
    rintro ⟨u, x⟩ ⟨v, y⟩ hadj
    rw [permCorrespondenceCover_adj] at hadj
    rcases u with i | j <;> rcases v with i' | j'
    · exact False.elim hadj
    · exact Or.inl ⟨⟨i, rfl⟩, ⟨j', rfl⟩⟩
    · exact Or.inr ⟨⟨j, rfl⟩, ⟨i', rfl⟩⟩
    · exact False.elim hadj
  · ext ⟨u, x⟩; cases u <;> simp
  · intro v hv p hp; rw [mem_permCorrespondencePartition] at hp; simpa [hp] using hv
  · intro w hw p hp; rw [mem_permCorrespondencePartition] at hp; simpa [hp] using hw

/-- `permCorrespondenceCover π` is a correspondence-cover graph of `completeBipartiteGraph (Fin D)
(Fin D)` with respect to `permCorrespondencePartition D k`. -/
theorem permCorrespondenceCover_isCorrespondenceCoverGraph {D k : ℕ} (hk : 1 ≤ k)
    (π : Fin D × Fin D → Equiv.Perm (Fin k)) :
    (permCorrespondenceCover π).IsCorrespondenceCoverGraph
      (completeBipartiteGraph (Fin D) (Fin D)) (permCorrespondencePartition D k) := by
  rw [isCorrespondenceCoverGraph_iff]
  refine ⟨(permCorrespondenceCover_isBipartiteCoverGraph hk π).isCoverGraph,
    fun u v _ x hx y₁ hy₁ y₂ hy₂ h₁ h₂ ↦ ?_⟩
  rw [mem_permCorrespondencePartition] at hx hy₁ hy₂
  rw [permCorrespondenceCover_adj] at h₁ h₂
  rcases x with ⟨ux, cx⟩; rcases y₁ with ⟨uy₁, cy₁⟩; rcases y₂ with ⟨uy₂, cy₂⟩
  change ux = u at hx; change uy₁ = v at hy₁; change uy₂ = v at hy₂
  have hu12 : uy₁ = uy₂ := hy₁.trans hy₂.symm
  rw [← hu12] at h₂ ⊢
  rcases ux with i | j <;> rcases uy₁ with i' | j'
  · cases h₁
  · dsimp at h₁ h₂; exact Prod.ext rfl (h₁.symm.trans h₂)
  · dsimp at h₁ h₂; exact Prod.ext rfl ((π (i', j)).injective (h₁.trans h₂.symm))
  · cases h₁

/-- Every vertex of `permCorrespondenceCover π` has degree `D`. -/
theorem permCorrespondenceCover_degree {D k : ℕ} (π : Fin D × Fin D → Equiv.Perm (Fin k))
    [DecidableRel (permCorrespondenceCover π).Adj] (p : (Fin D ⊕ Fin D) × Fin k) :
    (permCorrespondenceCover π).degree p = D := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  rcases p with ⟨u, x⟩
  cases u with
  | inl i =>
    have hcard :
        ((permCorrespondenceCover π).neighborFinset (Sum.inl i, x)).card =
          (Finset.univ : Finset (Fin D)).card := by
      refine Finset.card_bij
        (fun q _ ↦ match q.1 with | Sum.inr j => j | Sum.inl _ => i)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · rintro ⟨v₁, y₁⟩ h₁ ⟨v₂, y₂⟩ h₂ heq
        rw [SimpleGraph.mem_neighborFinset, permCorrespondenceCover_adj] at h₁ h₂
        rcases v₁ with _ | j₁ <;> rcases v₂ with _ | j₂ <;> simp_all
      · intro j _
        exact ⟨(Sum.inr j, π (i, j) x),
          by rw [SimpleGraph.mem_neighborFinset, permCorrespondenceCover_adj], rfl⟩
    simpa using hcard
  | inr j =>
    have hcard :
        ((permCorrespondenceCover π).neighborFinset (Sum.inr j, x)).card =
          (Finset.univ : Finset (Fin D)).card := by
      refine Finset.card_bij
        (fun q _ ↦ match q.1 with | Sum.inl i => i | Sum.inr _ => j)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · rintro ⟨v₁, y₁⟩ h₁ ⟨v₂, y₂⟩ h₂ heq
        rw [SimpleGraph.mem_neighborFinset, permCorrespondenceCover_adj] at h₁ h₂
        rcases v₁ with i₁ | _ <;> rcases v₂ with i₂ | _
        · dsimp at h₁ h₂ heq; subst heq
          exact Prod.ext rfl ((π (i₁, j)).injective (h₁.trans h₂.symm))
        · cases h₂
        · cases h₁
        · cases h₁
      · intro i _
        exact ⟨(Sum.inl i, (π (i, j)).symm x),
          by rw [SimpleGraph.mem_neighborFinset, permCorrespondenceCover_adj]; simp, rfl⟩
    simpa using hcard

/-- For `1 ≤ D` and `1 ≤ k`, `permCorrespondenceCover π` is `D`-regular of maximum degree `D`. -/
theorem permCorrespondenceCover_maxDegree {D k : ℕ} (hD : 1 ≤ D) (hk : 1 ≤ k)
    (π : Fin D × Fin D → Equiv.Perm (Fin k)) [DecidableRel (permCorrespondenceCover π).Adj] :
    (permCorrespondenceCover π).maxDegree = D := by
  have : Nonempty ((Fin D ⊕ Fin D) × Fin k) := ⟨(Sum.inl ⟨0, hD⟩, ⟨0, hk⟩)⟩
  exact (show (permCorrespondenceCover π).IsRegularOfDegree D from
    permCorrespondenceCover_degree π).maxDegree_eq

private lemma card_perm_ne_mul_eq {k : ℕ} (hk : 1 ≤ k) (a b : Fin k) :
    k * (Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦ σ a ≠ b).card =
      (k - 1) * Fintype.card (Equiv.Perm (Fin k)) := by
  classical
  let S : Fin k → Finset (Equiv.Perm (Fin k)) := fun c ↦
    Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦ σ a = c
  have hS_const : ∀ b₁ b₂ : Fin k, (S b₁).card = (S b₂).card := fun b₁ b₂ ↦
    Finset.card_bij (fun σ _ ↦ Equiv.swap b₁ b₂ * σ)
      (fun σ hσ ↦ by simp [S, Equiv.Perm.mul_apply, (Finset.mem_filter.mp hσ).2])
      (fun _ _ _ _ h ↦ mul_left_cancel h)
      (fun σ hσ ↦ ⟨Equiv.swap b₁ b₂ * σ,
        by simp [S, Equiv.Perm.mul_apply, (Finset.mem_filter.mp hσ).2],
        by rw [← mul_assoc, Equiv.swap_mul_self, one_mul]⟩)
  have hS_sum : ∑ c : Fin k, (S c).card = Fintype.card (Equiv.Perm (Fin k)) := by
    rw [← Finset.card_biUnion]
    · have huniv : Finset.univ.biUnion S = Finset.univ := by ext σ; simp [S]
      rw [huniv, Finset.card_univ]
    · intro c₁ _ c₂ _ hc
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      exact fun σ h₁ h₂ ↦ hc ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  have hk_mul_S : k * (S b).card = Fintype.card (Equiv.Perm (Fin k)) := by
    have h1 : ∑ c : Fin k, (S c).card = ∑ _c : Fin k, (S b).card :=
      Finset.sum_congr rfl fun c _ ↦ hS_const c b
    rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hS_sum
    exact hS_sum
  have hsplit : (Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦ σ a ≠ b).card + (S b).card =
      Fintype.card (Equiv.Perm (Fin k)) := by
    simpa [S] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Equiv.Perm (Fin k)))) (fun σ ↦ σ a ≠ b)
  have hmul :
      k * (Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦ σ a ≠ b).card + k * (S b).card =
        k * Fintype.card (Equiv.Perm (Fin k)) := by
    rw [← Nat.mul_add, hsplit]
  rw [hk_mul_S] at hmul
  have hsub : k * Fintype.card (Equiv.Perm (Fin k)) - Fintype.card (Equiv.Perm (Fin k)) =
      (k - 1) * Fintype.card (Equiv.Perm (Fin k)) := by
    cases k with
    | zero => omega
    | succ k' => simp [Nat.succ_mul]
  omega

/-- **First-moment lower bound criterion**: whenever
`(k : ℝ) ^ (2 * D) * (1 - 1 / (k : ℝ)) ^ (D ^ 2) < 1` (with `1 ≤ k`), there exists an assignment
`π : Fin D × Fin D → Equiv.Perm (Fin k)` whose `permCorrespondenceCover π` has no independent
transversal. -/
theorem exists_permCorrespondenceCover_not_hasIndepTransversal {D k : ℕ}
    (hk : 1 ≤ k) (hbound : (k : ℝ) ^ (2 * D) * (1 - 1 / (k : ℝ)) ^ (D ^ 2) < 1) :
    ∃ π : Fin D × Fin D → Equiv.Perm (Fin k),
      ¬ (permCorrespondenceCover π).HasIndepTransversal (permCorrespondencePartition D k) := by
  classical
  by_contra h_all
  push Not at h_all
  let Ω := Fin D × Fin D → Equiv.Perm (Fin k)
  let C := (Fin D → Fin k) × (Fin D → Fin k)
  let Avoids : Ω → C → Prop := fun π fg ↦ ∀ e : Fin D × Fin D, π e (fg.1 e.1) ≠ fg.2 e.2
  have hexists_fg : ∀ π : Ω, ∃ fg : C, Avoids π fg := by
    intro π
    obtain ⟨choice, hmem, hindep⟩ :=
      (hasIndepTransversal_iff_exists_choice
        (isPartitionMap_permCorrespondencePartition hk).pairwiseDisjoint).mp (h_all π)
    refine ⟨(fun i ↦ (choice (Sum.inl i)).2, fun j ↦ (choice (Sum.inr j)).2), fun ⟨i, j⟩ h ↦ ?_⟩
    refine hindep (i := Sum.inl i) (j := Sum.inr j) ?_
    rw [permCorrespondenceCover_adj, hmem (Sum.inl i), hmem (Sum.inr j)]
    exact h
  have hpi_ge_one :
      ∀ π : Ω, (1 : ℝ) ≤ ((Finset.univ.filter fun fg : C ↦ Avoids π fg).card : ℝ) := by
    intro π
    obtain ⟨fg, hfg⟩ := hexists_fg π
    exact_mod_cast Finset.card_pos.mpr ⟨fg, Finset.mem_filter.mpr ⟨Finset.mem_univ fg, hfg⟩⟩
  have hfg_card : ∀ fg : C,
      ((Finset.univ.filter fun π : Ω ↦ Avoids π fg).card : ℝ) =
        (1 - 1 / (k : ℝ)) ^ (D ^ 2) * (Fintype.card Ω : ℝ) := by
    intro fg
    have hprod_nat :
        (Finset.univ.filter fun π : Ω ↦ Avoids π fg).card =
          ∏ e : Fin D × Fin D,
            (Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦ σ (fg.1 e.1) ≠ fg.2 e.2).card := by
      rw [← Fintype.card_subtype (fun π : Ω ↦ Avoids π fg),
        Fintype.card_congr (Equiv.subtypePiEquivPi (p := fun (e : Fin D × Fin D)
          (σ : Equiv.Perm (Fin k)) ↦ σ (fg.1 e.1) ≠ fg.2 e.2)),
        Fintype.card_pi]
      exact Finset.prod_congr rfl fun e _ ↦
        Fintype.card_subtype (fun σ : Equiv.Perm (Fin k) ↦ σ (fg.1 e.1) ≠ fg.2 e.2)
    have hfactor_real : ∀ e : Fin D × Fin D,
        ((Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦ σ (fg.1 e.1) ≠ fg.2 e.2).card : ℝ) =
          (1 - 1 / (k : ℝ)) * (Fintype.card (Equiv.Perm (Fin k)) : ℝ) := fun e ↦ by
      have hnat := card_perm_ne_mul_eq hk (fg.1 e.1) (fg.2 e.2)
      have hk_pos : (0 : ℝ) < k := by positivity
      have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
      have hreal : (k : ℝ) * ((Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦
          σ (fg.1 e.1) ≠ fg.2 e.2).card : ℝ) =
          ((k : ℝ) - 1) * (Fintype.card (Equiv.Perm (Fin k)) : ℝ) := by
        rw [← hk1]; exact_mod_cast hnat
      field_simp [hk_pos.ne']; linarith
    rw [hprod_nat, Nat.cast_prod, Finset.prod_congr rfl fun e _ ↦ hfactor_real e,
      Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      show D * D = D ^ 2 by ring, mul_pow]
    have hcard_Omega :
        (Fintype.card Ω : ℝ) = (Fintype.card (Equiv.Perm (Fin k)) : ℝ) ^ (D ^ 2) := by
      exact_mod_cast (show Fintype.card Ω = Fintype.card (Equiv.Perm (Fin k)) ^ (D ^ 2) by
        rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, show D * D = D ^ 2 by ring])
    rw [hcard_Omega]
  have hdouble :
      ∑ π : Ω, (Finset.univ.filter fun fg : C ↦ Avoids π fg).card =
        ∑ fg : C, (Finset.univ.filter fun π : Ω ↦ Avoids π fg).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hsum_le : (Fintype.card Ω : ℝ) ≤
      ((k : ℝ) ^ (2 * D) * (1 - 1 / (k : ℝ)) ^ (D ^ 2)) * (Fintype.card Ω : ℝ) := by
    have hcard_C : (Fintype.card C : ℝ) = (k : ℝ) ^ (2 * D) := by
      exact_mod_cast (show Fintype.card C = k ^ (2 * D) by
        dsimp [C]
        simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
        rw [← pow_add, show D + D = 2 * D by ring])
    calc
      (Fintype.card Ω : ℝ) = ∑ _π : Ω, (1 : ℝ) := by simp
      _ ≤ ∑ π : Ω, ((Finset.univ.filter fun fg : C ↦ Avoids π fg).card : ℝ) :=
            Finset.sum_le_sum fun π _ ↦ hpi_ge_one π
      _ = ∑ fg : C, ((Finset.univ.filter fun π : Ω ↦ Avoids π fg).card : ℝ) := by
            exact_mod_cast hdouble
      _ = ((k : ℝ) ^ (2 * D) * (1 - 1 / (k : ℝ)) ^ (D ^ 2)) * (Fintype.card Ω : ℝ) := by
            rw [Finset.sum_congr rfl fun fg _ ↦ hfg_card fg, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul, hcard_C, mul_assoc]
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by
    have : Nonempty Ω := ⟨fun _ ↦ 1⟩
    exact_mod_cast Fintype.card_pos (α := Ω)
  have h1_le : 1 ≤ (k : ℝ) ^ (2 * D) * (1 - 1 / (k : ℝ)) ^ (D ^ 2) :=
    (mul_le_mul_iff_left₀ hΩ_pos).mp (by simpa using hsum_le)
  linarith

private lemma analytic_lower_threshold (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ D₀ : ℕ, 3 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
      let k := ⌈(1 / 2 - ε) * (D : ℝ) / Real.log (D : ℝ)⌉₊
      1 ≤ k ∧ (k : ℝ) ^ (2 * D) * (1 - 1 / (k : ℝ)) ^ (D ^ 2) < 1 := by
  let c : ℝ := 1 / 2 - ε
  have hc_pos : 0 < c := by dsimp [c]; linarith
  let c' : ℝ := 1 / 2 - ε / 2
  have hc'_pos : 0 < c' := by dsimp [c']; linarith
  let δ : ℝ := min (ε / 2) c
  have hδ_pos : 0 < δ := lt_min (half_pos hε0) hc_pos
  let D₀ : ℕ := max 3 (⌈(4 / δ) ^ 2⌉₊ + 1)
  refine ⟨D₀, le_max_left _ _, fun D hD ↦ ?_⟩
  have hD3 : 3 ≤ D := le_trans (le_max_left _ _) hD
  have hD_sqrt : (⌈(4 / δ) ^ 2⌉₊ + 1 : ℕ) ≤ D := le_trans (le_max_right _ _) hD
  have hD_pos : (0 : ℝ) < D := by positivity
  have hD_ge3 : (3 : ℝ) ≤ D := by exact_mod_cast hD3
  have hlog_gt_one : 1 < Real.log (D : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlog_pos : 0 < Real.log (D : ℝ) := by linarith
  have hlog_le_delta : Real.log (D : ℝ) ≤ (δ / 2) * D :=
    log_natCast_le_half_mul_of_sq_le hδ_pos <|
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le hD_sqrt)
  set k : ℕ := ⌈c * (D : ℝ) / Real.log (D : ℝ)⌉₊
  have hk_pos_real : 1 ≤ c * (D : ℝ) / Real.log (D : ℝ) := by
    rw [one_le_div hlog_pos]
    nlinarith [min_le_right (ε / 2) c]
  have hk_ge1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
    have : c * (D : ℝ) / Real.log (D : ℝ) ≤ 0 := by
      simpa [k, h0] using Nat.le_ceil (c * (D : ℝ) / Real.log (D : ℝ))
    linarith
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk_lt_real : (k : ℝ) < c * (D : ℝ) / Real.log (D : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hk_le_c' : (k : ℝ) ≤ c' * (D : ℝ) / Real.log (D : ℝ) := by
    have h1_le : 1 ≤ (ε / 2) * (D : ℝ) / Real.log (D : ℝ) := by
      rw [one_le_div hlog_pos]
      nlinarith [min_le_left (ε / 2) c]
    have hsum_eq : c' * (D : ℝ) / Real.log (D : ℝ) =
        c * (D : ℝ) / Real.log (D : ℝ) + (ε / 2) * (D : ℝ) / Real.log (D : ℝ) := by
      dsimp [c, c']; ring
    linarith
  have hk_le_D : (k : ℝ) ≤ D := by
    have h1 : c' * (D : ℝ) / Real.log (D : ℝ) ≤ c' * D :=
      div_le_self (by positivity) hlog_gt_one.le
    have h2 : c' * (D : ℝ) ≤ D := by dsimp [c']; nlinarith
    exact hk_le_c'.trans (h1.trans h2)
  have hlog_k_le : Real.log (k : ℝ) ≤ Real.log (D : ℝ) := Real.log_le_log hk_pos hk_le_D
  have h1mk_nn : 0 ≤ 1 - 1 / (k : ℝ) := by
    have : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk_ge1) hk_pos.le
    linarith
  have hk_pow_eq : (k : ℝ) ^ (2 * D) = Real.exp ((2 * (D : ℝ)) * Real.log (k : ℝ)) := by
    rw [← Real.rpow_natCast (k : ℝ) (2 * D), Real.rpow_def_of_pos hk_pos]
    congr 1; push_cast; ring
  have h1mk_pow_le : (1 - 1 / (k : ℝ)) ^ (D ^ 2) ≤ Real.exp (-((D : ℝ) ^ 2 / (k : ℝ))) := by
    have h1 : 1 - 1 / (k : ℝ) ≤ Real.exp (-1 / (k : ℝ)) := by
      rw [neg_div]; linarith [Real.add_one_le_exp (-(1 / (k : ℝ)))]
    calc
      (1 - 1 / (k : ℝ)) ^ (D ^ 2)
          ≤ (Real.exp (-1 / (k : ℝ))) ^ (D ^ 2) := pow_le_pow_left₀ h1mk_nn h1 _
      _ = Real.exp (-((D : ℝ) ^ 2 / (k : ℝ))) := by
            rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hdiv_ge : (1 / c') * (D : ℝ) * Real.log (D : ℝ) ≤ (D : ℝ) ^ 2 / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos]
    calc
      (1 / c') * (D : ℝ) * Real.log (D : ℝ) * (k : ℝ)
          ≤ (1 / c') * (D : ℝ) * Real.log (D : ℝ) * (c' * (D : ℝ) / Real.log (D : ℝ)) := by gcongr
      _ = (D : ℝ) ^ 2 := by field_simp [hc'_pos.ne', hlog_pos.ne']
  have hexp_neg : (2 * (D : ℝ)) * Real.log (k : ℝ) - (D : ℝ) ^ 2 / (k : ℝ) < 0 := by
    have hmul_log : (2 * (D : ℝ)) * Real.log (k : ℝ) ≤ (2 * (D : ℝ)) * Real.log (D : ℝ) := by
      gcongr
    have h2_lt : 2 < 1 / c' := by rw [lt_div_iff₀ hc'_pos]; dsimp [c']; linarith
    have hDlog_pos : 0 < (D : ℝ) * Real.log (D : ℝ) := mul_pos hD_pos hlog_pos
    nlinarith
  have hfinal : (k : ℝ) ^ (2 * D) * (1 - 1 / (k : ℝ)) ^ (D ^ 2) < 1 := by
    calc
      (k : ℝ) ^ (2 * D) * (1 - 1 / (k : ℝ)) ^ (D ^ 2)
          ≤ Real.exp ((2 * (D : ℝ)) * Real.log (k : ℝ)) *
              Real.exp (-((D : ℝ) ^ 2 / (k : ℝ))) := by rw [hk_pow_eq]; gcongr
      _ = Real.exp ((2 * (D : ℝ)) * Real.log (k : ℝ) - (D : ℝ) ^ 2 / (k : ℝ)) := by
            rw [← Real.exp_add, ← sub_eq_add_neg]
      _ < Real.exp 0 := Real.exp_lt_exp.mpr hexp_neg
      _ = 1 := Real.exp_zero
  exact ⟨hk_ge1, hfinal⟩

/-- **Lower bound (`Kr\'al'--Pangr\'ac--Voss 2005` / `Cambie--Kang 2022`)**: for every
`0 < ε < 1 / 2`, there exists a threshold `D₀ ≥ 2` such that for every `D ≥ D₀`, there exists a
bipartite correspondence-cover graph `H` of maximum degree exactly `D` with every part of size
`⌈(1 / 2 - ε) * D / Real.log D⌉₊` admitting no independent transversal. -/
theorem exists_threshold_exists_bipartiteCorrespondenceCover_not_hasIndepTransversal
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ D₀ : ℕ, 2 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
      ∃ (V W : Type*) (_ : Fintype V) (_ : Fintype W)
        (G : SimpleGraph V) (H : SimpleGraph W) (_ : DecidableRel H.Adj)
        (A_G B_G : Set V) (A_H B_H : Set W) (L : V → Set W),
        H.IsBipartiteCoverGraph G A_G B_G A_H B_H L ∧
        H.IsCorrespondenceCoverGraph G L ∧
        H.maxDegree = D ∧
        (∀ v : V, (L v).ncard = ⌈(1 / 2 - ε) * (D : ℝ) / Real.log (D : ℝ)⌉₊) ∧
        ¬ H.HasIndepTransversal L := by
  obtain ⟨D₀, hD₀3, hanalytic⟩ := analytic_lower_threshold ε hε0 hε1
  refine ⟨D₀, by omega, fun D hD ↦ ?_⟩
  obtain ⟨hk_ge1, hbound⟩ := hanalytic D hD
  set k : ℕ := ⌈(1 / 2 - ε) * (D : ℝ) / Real.log (D : ℝ)⌉₊
  obtain ⟨π, hnoIT⟩ := exists_permCorrespondenceCover_not_hasIndepTransversal hk_ge1 hbound
  classical
  let V₀ := Fin D ⊕ Fin D
  let W₀ := (Fin D ⊕ Fin D) × Fin k
  let G₀ := completeBipartiteGraph (Fin D) (Fin D)
  let H₀ := permCorrespondenceCover π
  let L₀ := permCorrespondencePartition D k
  let A_G₀ : Set V₀ := Set.range Sum.inl
  let B_G₀ : Set V₀ := Set.range Sum.inr
  let A_H₀ : Set W₀ := {p | p.1 ∈ Set.range Sum.inl}
  let B_H₀ : Set W₀ := {p | p.1 ∈ Set.range Sum.inr}
  let V := ULift V₀
  let W := ULift W₀
  let G : SimpleGraph V := SimpleGraph.comap ULift.down G₀
  let H : SimpleGraph W := SimpleGraph.comap ULift.down H₀
  let eH : H ≃g H₀ := ⟨Equiv.ulift, by intro a b; rfl⟩
  let A_G : Set V := ULift.up '' A_G₀
  let B_G : Set V := ULift.up '' B_G₀
  let A_H : Set W := ULift.up '' A_H₀
  let B_H : Set W := ULift.up '' B_H₀
  let L : V → Set W := fun v ↦ ULift.up '' L₀ v.down
  obtain ⟨hcov₀, hGbip₀, hGuniv₀, hHbip₀, hHuniv₀, hLA₀, hLB₀⟩ :=
    isBipartiteCoverGraph_iff.mp (permCorrespondenceCover_isBipartiteCoverGraph hk_ge1 π)
  obtain ⟨_, hmatch₀⟩ := isCorrespondenceCoverGraph_iff.mp
    (permCorrespondenceCover_isCorrespondenceCoverGraph hk_ge1 π)
  have hpart₀ : IsPartitionMap L₀ := (isCoverGraph_iff.mp hcov₀).1
  have hpart : IsPartitionMap L := by
    rw [isPartitionMap_iff]
    refine ⟨fun u v huv ↦ Set.disjoint_image_of_injective ULift.up_injective
        (hpart₀.pairwiseDisjoint fun h ↦ huv (ULift.ext h)),
      fun v ↦ (hpart₀.nonempty v.down).image ULift.up, ?_⟩
    ext ⟨p⟩
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true, L]
    obtain ⟨i, hi, _⟩ := hpart₀.existsUnique_mem p
    exact ⟨ULift.up i, p, hi, rfl⟩
  have hcov : H.IsCoverGraph G L := by
    rw [isCoverGraph_iff]
    refine ⟨hpart, fun u v huv x ⟨x₀, hx₀, hx⟩ y ⟨y₀, hy₀, hy⟩ hadj ↦ ?_⟩
    subst hx hy
    exact (isCoverGraph_iff.mp hcov₀).2 huv x₀ hx₀ y₀ hy₀ hadj
  have hbip : H.IsBipartiteCoverGraph G A_G B_G A_H B_H L := by
    rw [isBipartiteCoverGraph_iff]
    refine ⟨hcov, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨Set.disjoint_image_of_injective ULift.up_injective hGbip₀.disjoint, ?_⟩
      rintro ⟨u⟩ ⟨v⟩ huv
      rcases hGbip₀.mem_of_adj huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact Or.inl ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩
      · exact Or.inr ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩
    · ext ⟨u⟩
      simp only [Set.mem_union, Set.mem_image, Set.mem_univ, iff_true, A_G, B_G]
      rcases (show u ∈ A_G₀ ∪ B_G₀ by rw [hGuniv₀]; trivial) with hu | hu
      · exact Or.inl ⟨u, hu, rfl⟩
      · exact Or.inr ⟨u, hu, rfl⟩
    · refine ⟨Set.disjoint_image_of_injective ULift.up_injective hHbip₀.disjoint, ?_⟩
      rintro ⟨x⟩ ⟨y⟩ hxy
      rcases hHbip₀.mem_of_adj hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact Or.inl ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩
      · exact Or.inr ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩
    · ext ⟨x⟩
      simp only [Set.mem_union, Set.mem_image, Set.mem_univ, iff_true, A_H, B_H]
      rcases (show x ∈ A_H₀ ∪ B_H₀ by rw [hHuniv₀]; trivial) with hx | hx
      · exact Or.inl ⟨x, hx, rfl⟩
      · exact Or.inr ⟨x, hx, rfl⟩
    · rintro ⟨u⟩ ⟨u₀, hu₀, hup⟩ x ⟨x₀, hx₀, rfl⟩
      have hu_eq : u = u₀ := ULift.up.inj hup.symm
      subst hu_eq; exact ⟨x₀, hLA₀ u hu₀ hx₀, rfl⟩
    · rintro ⟨w⟩ ⟨w₀, hw₀, hwp⟩ y ⟨y₀, hy₀, rfl⟩
      have hw_eq : w = w₀ := ULift.up.inj hwp.symm
      subst hw_eq; exact ⟨y₀, hLB₀ w hw₀ hy₀, rfl⟩
  have hcorr : H.IsCorrespondenceCoverGraph G L := by
    rw [isCorrespondenceCoverGraph_iff]
    refine ⟨hcov, fun u v huv x ⟨x₀, hx₀, hx⟩ y₁ ⟨y₁₀, hy₁₀, hy₁⟩ y₂ ⟨y₂₀, hy₂₀, hy₂⟩ h₁ h₂ ↦ ?_⟩
    subst hx hy₁ hy₂
    exact congrArg ULift.up
      (hmatch₀ (fun h ↦ huv (ULift.ext h)) x₀ hx₀ y₁₀ hy₁₀ y₂₀ hy₂₀ h₁ h₂)
  have hmax : H.maxDegree = D := by
    rw [eH.maxDegree_eq]
    exact permCorrespondenceCover_maxDegree (by omega) hk_ge1 π
  have hcard : ∀ v : V, (L v).ncard = k := fun v ↦ by
    rw [show L v = ULift.up '' L₀ v.down from rfl,
      Set.ncard_image_of_injective _ ULift.up_injective]
    exact ncard_permCorrespondencePartition D k v.down
  have hno : ¬ H.HasIndepTransversal L := by
    intro hIT
    have hIT' : H₀.HasIndepTransversal (L₀ ∘ Equiv.ulift) := by
      have h1 := (eH.hasIndepTransversal_iff L).mp hIT
      have heq : (fun v : V ↦ eH '' L v) = L₀ ∘ Equiv.ulift := by
        funext v; ext p
        dsimp [eH, L]
        constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
          exact (show x = p from h) ▸ hx
        · intro hp
          exact ⟨ULift.up p, ⟨p, hp, rfl⟩, rfl⟩
      exact heq ▸ h1
    exact hnoIT ((hasIndepTransversal_comp_equiv_iff (Equiv.ulift : V ≃ V₀)).mp hIT')
  exact ⟨V, W, inferInstance, inferInstance, G, H, inferInstance, A_G, B_G, A_H, B_H, L,
    hbip, hcorr, hmax, hcard, hno⟩

end LowerBound

end SimpleGraph
