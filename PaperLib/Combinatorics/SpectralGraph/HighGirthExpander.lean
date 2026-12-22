module

public import PaperLib.Combinatorics.ExpanderRouting.Basic
public import PaperLib.Combinatorics.SimpleGraph.GraphBurning
public import Mathlib.Combinatorics.SimpleGraph.Girth

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Bounds

/-!
# High-Girth Bounded-Degree Edge Expanders and Ball Growth Bounds

This module proves under standard Lean axioms the existence of bounded-degree finite simple
edge-expander graphs of arbitrarily large girth and arbitrarily large vertex count, together with
the elementary exponential upper bound on closed metric balls in bounded-degree graphs:

1. **Closed-ball volume bound**: for any finite `G : SimpleGraph V` with maximum degree at most
   `D : ℕ`, every closed `r`-ball `G.closedBallFinset v r` (and its `Set.ncard` equivalents via
   `G.edist` and `G.dist`) has cardinality at most `(D + 1) ^ r`.
2. **High-girth bounded-degree edge expanders**: for every `g N₀ : ℕ`, there exist `n ≥ N₀` and
   `G : SimpleGraph (Fin n)` with `(g : ℕ∞) < G.egirth`, `0 < G.girth ∧ g < G.girth`, uniform
   degree bounds `10 ≤ G.degree v ≤ 20`, and `G.IsEdgeExpander (1 / 2)`. The proof uses finite
   counting over `20`-tuples of permutations on `Fin M`, removing parallel-edge and short-cycle
   vertices followed by `10`-core pruning.
3. **Non-vacuity and sharpness witnesses**: concrete instantiations on `⊤ : SimpleGraph (Fin 4)`,
   `⊥ : SimpleGraph (Fin 3)`, and `exists_girth_gt_isEdgeExpander` at `g = 4, N₀ = 1`.

## Main declarations

* `SimpleGraph.card_closedBall_le_of_degree_le`,
  `SimpleGraph.ncard_setOf_edist_le_of_degree_le`,
  `SimpleGraph.ncard_setOf_dist_le_of_degree_le`,
  `SimpleGraph.Connected.ncard_setOf_dist_le_of_degree_le`: closed `r`-ball volume bounds.
* `SimpleGraph.exists_highGirth_isEdgeExpander`, `SimpleGraph.exists_girth_gt_isEdgeExpander`:
  existence of high-girth bounded-degree `(1 / 2)`-edge-expanders on `Fin n`.
* `SimpleGraph.card_closedBall_le_witness`,
  `SimpleGraph.exists_highGirth_isEdgeExpander_witness`: non-vacuity and sharpness witnesses.

## References

* Luis Alvarez, Cristine Pinto, *A maximal inequality for local empirical processes under weak
  dependence*, arXiv:2307.01328 (2023) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped BigOperators Nat

namespace SimpleGraph

/-! ### 1. Bounded-Degree Closed-Ball Volume Upper Bound -/

section ClosedBallBound

/-- In any finite simple graph `G` whose vertices all have degree at most `D`, every closed
`r`-ball `G.closedBallFinset v r` has cardinality at most `(D + 1) ^ r`. -/
theorem card_closedBall_le_of_degree_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {D : ℕ} (hD : ∀ v : V, G.degree v ≤ D) (v : V) (r : ℕ) :
    #(G.closedBallFinset v r) ≤ (D + 1) ^ r := by
  classical
  induction r with
  | zero => simp
  | succ r ih =>
    have hsub : G.closedBallFinset v (r + 1) ⊆
        (G.closedBallFinset v r).biUnion fun u ↦ insert u (G.neighborFinset u) := by
      intro w hw; rw [mem_closedBallFinset, edist_comm] at hw
      obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top
        (ne_top_of_le_ne_top (ENat.natCast_ne_top (r + 1)) hw)
      have hlen : p.length ≤ r + 1 := Nat.cast_le.mp (hp.trans_le hw)
      cases p with
      | nil => exact Finset.mem_biUnion.mpr ⟨v, G.self_mem_closedBallFinset v r, by simp⟩
      | @cons _ u _ hadj q =>
        have hqlen : q.length ≤ r := by simp only [Walk.length_cons] at hlen; omega
        exact Finset.mem_biUnion.mpr ⟨u, by
          rw [mem_closedBallFinset, edist_comm]; exact q.edist_le.trans (Nat.cast_le.mpr hqlen),
          Finset.mem_insert_of_mem ((G.mem_neighborFinset u w).mpr hadj.symm)⟩
    calc #(G.closedBallFinset v (r + 1))
        ≤ #((G.closedBallFinset v r).biUnion fun u ↦ insert u (G.neighborFinset u)) :=
          Finset.card_le_card hsub
      _ ≤ ∑ u ∈ G.closedBallFinset v r, #(insert u (G.neighborFinset u)) := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ G.closedBallFinset v r, (D + 1) := Finset.sum_le_sum fun u _ ↦
          (Finset.card_insert_le u _).trans (by
            rw [G.card_neighborFinset_eq_degree]; exact Nat.add_le_add_right (hD u) 1)
      _ = #(G.closedBallFinset v r) * (D + 1) := by simp
      _ ≤ (D + 1) ^ (r + 1) := by rw [pow_succ]; exact Nat.mul_le_mul_right (D + 1) ih

/-- `Set.ncard` form of `SimpleGraph.card_closedBall_le_of_degree_le` for extended graph
distance `G.edist v w ≤ r`. -/
theorem ncard_setOf_edist_le_of_degree_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {D : ℕ} (hD : ∀ v : V, G.degree v ≤ D) (v : V) (r : ℕ) :
    ({w : V | G.edist v w ≤ r} : Set V).ncard ≤ (D + 1) ^ r := by
  rw [← coe_closedBallFinset_eq_setOf_edist_le G v r, Set.ncard_coe_finset]
  exact card_closedBall_le_of_degree_le G hD v r

/-- `Set.ncard` form of `SimpleGraph.card_closedBall_le_of_degree_le` for reachable vertices at
graph distance `G.dist v w ≤ r`. -/
theorem ncard_setOf_dist_le_of_degree_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {D : ℕ} (hD : ∀ v : V, G.degree v ≤ D) (v : V) (r : ℕ) :
    ({w : V | G.Reachable v w ∧ G.dist v w ≤ r} : Set V).ncard ≤ (D + 1) ^ r := by
  have hEq : ({w : V | G.Reachable v w ∧ G.dist v w ≤ r} : Set V) =
      {w : V | G.edist v w ≤ r} := by
    ext w; simp only [Set.mem_ofPred_eq]; refine ⟨fun ⟨hr, hd⟩ ↦ ?_, fun hed ↦ ?_⟩
    · rw [← hr.coe_dist_eq_edist]; exact Nat.cast_le.mpr hd
    · have hr := reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top r) hed)
      refine ⟨hr, ?_⟩; rwa [← hr.coe_dist_eq_edist, Nat.cast_le] at hed
  rw [hEq]; exact ncard_setOf_edist_le_of_degree_le G hD v r

/-- On a connected finite simple graph with degree bound `D`, `{w : V | G.dist v w ≤ r}` has
`Set.ncard` at most `(D + 1) ^ r`. -/
theorem Connected.ncard_setOf_dist_le_of_degree_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {D : ℕ}
    (hD : ∀ v : V, G.degree v ≤ D) (v : V) (r : ℕ) :
    ({w : V | G.dist v w ≤ r} : Set V).ncard ≤ (D + 1) ^ r := by
  rw [← hG.coe_closedBallFinset_eq_setOf_dist_le v r, Set.ncard_coe_finset]
  exact card_closedBall_le_of_degree_le G hD v r

end ClosedBallBound

/-! ### 2. Permutation Fiber Counting and Elementary Binomial Bounds -/

section Counting

private lemma nat_add_one_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with | zero => norm_num | succ k ih => rw [pow_succ']; omega

private lemma pow_self_le_three_pow_mul_factorial (k : ℕ) : k ^ k ≤ 3 ^ k * k ! := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases k with _ | k
    · norm_num
    · have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have h1 : (1 : ℝ) + 1 / ((k + 1 : ℕ) : ℝ) ≤ Real.exp (1 / ((k + 1 : ℕ) : ℝ)) := by
        simpa [add_comm] using Real.add_one_le_exp (1 / ((k + 1 : ℕ) : ℝ))
      have hexp : (Real.exp (1 / ((k + 1 : ℕ) : ℝ))) ^ (k + 1) = Real.exp 1 := by
        rw [← Real.exp_natCast_mul]; congr 1; field_simp [ne_of_gt hkpos]
      have hexp3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      have hlt3 := (pow_le_pow_left₀ (by positivity) h1 (k + 1)).trans (hexp ▸ hexp3)
      have hnat : (k + 2) ^ (k + 1) ≤ 3 * (k + 1) ^ (k + 1) := by
        rw [← show ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 + 1 / ((k + 1 : ℕ) : ℝ) by
          push_cast; field_simp [ne_of_gt hkpos]; ring, div_pow, div_le_iff₀ (pow_pos hkpos _)]
          at hlt3
        exact_mod_cast hlt3
      calc (k + 2) ^ (k + 2) = (k + 2) * (k + 2) ^ (k + 1) := by rw [pow_succ']
        _ ≤ (k + 2) * (3 * (3 ^ (k + 1) * (k + 1)!)) :=
            Nat.mul_le_mul_left _ (hnat.trans (Nat.mul_le_mul_left _ ih))
        _ = 3 ^ (k + 2) * (k + 2)! := by
            rw [Nat.factorial_succ (k + 1), pow_succ' 3 (k + 1)]; ring

private lemma nat_choose_le_three_mul_div_pow {n k : ℕ} (hk : 1 ≤ k) :
    (n.choose k : ℝ) ≤ (3 * (n : ℝ) / (k : ℝ)) ^ k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h1 : n.choose k * k ! ≤ n ^ k := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow n k
  have h4 : n.choose k * k ^ k * k ! ≤ (3 * n) ^ k * k ! := calc
    _ = (n.choose k * k !) * k ^ k := by ring
    _ ≤ n ^ k * (3 ^ k * k !) := Nat.mul_le_mul h1 (pow_self_le_three_pow_mul_factorial k)
    _ = (3 * n) ^ k * k ! := by rw [mul_pow]; ring
  have h3r : (n.choose k : ℝ) * (k : ℝ) ^ k ≤ (3 * (n : ℝ)) ^ k := by
    exact_mod_cast Nat.le_of_mul_le_mul_right h4 (Nat.factorial_pos k)
  rwa [div_pow, le_div_iff₀ (pow_pos hkpos k)]

private lemma descFactorial_mul_pow_le {b M r : ℕ} (hb : b ≤ M) :
    b.descFactorial r * M ^ r ≤ b ^ r * M.descFactorial r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ', pow_succ']
    have hstep : (b - r) * M ≤ b * (M - r) := by
      by_cases hbr : b ≤ r
      · simp [Nat.sub_eq_zero_of_le hbr]
      · have hrb : r < b := Nat.lt_of_not_ge hbr
        zify [hrb.le, hrb.le.trans hb]; nlinarith [Int.ofNat_le.mpr hb]
    calc (b - r) * b.descFactorial r * (M * M ^ r)
        = ((b - r) * M) * (b.descFactorial r * M ^ r) := by ring
      _ ≤ (b * (M - r)) * (b ^ r * M.descFactorial r) := Nat.mul_le_mul hstep ih
      _ = b * b ^ r * ((M - r) * M.descFactorial r) := by ring

private lemma factorial_sub_mul_pow_le {M g r : ℕ} (hr : r ≤ g) (hM : 2 * g ≤ M) :
    (M - r)! * M ^ r ≤ 2 ^ r * M ! := by
  have hpow : M ^ r ≤ 2 ^ r * M.descFactorial r := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', pow_succ', Nat.descFactorial_succ]
      calc M * M ^ r ≤ (2 * (M - r)) * (2 ^ r * M.descFactorial r) :=
            Nat.mul_le_mul (by omega) (ih (Nat.le_of_succ_le hr))
        _ = 2 * 2 ^ r * ((M - r) * M.descFactorial r) := by ring
  calc (M - r)! * M ^ r ≤ 2 ^ r * ((M - r)! * M.descFactorial r) := by
        nlinarith [Nat.mul_le_mul_left (M - r)! hpow]
    _ = 2 ^ r * M ! := by rw [Nat.factorial_mul_descFactorial (hr.trans (by omega))]

private def permAgreeEquiv {M : ℕ} (S T : Finset (Fin M)) (f : S ≃ T) :
    {σ : Equiv.Perm (Fin M) // ∀ x : S, σ x.val = (f x).val} ≃
      ({x : Fin M // x ∉ S} ≃ {y : Fin M // y ∉ T}) where
  toFun σ :=
    { toFun := fun x ↦ ⟨σ.val x.val, fun hT ↦ by
        obtain ⟨x', hx'⟩ := f.surjective ⟨σ.val x.val, hT⟩
        exact x.property (σ.val.injective ((σ.property x').trans
            (congrArg Subtype.val hx')) ▸ x'.property)⟩
      invFun := fun y ↦ ⟨σ.val.symm y.val, fun hS ↦ by
        have h := σ.property ⟨σ.val.symm y.val, hS⟩; rw [Equiv.apply_symm_apply] at h
        exact y.property (h ▸ (f ⟨σ.val.symm y.val, hS⟩).property)⟩
      left_inv := fun x ↦ Subtype.ext (Equiv.symm_apply_apply σ.val x.val)
      right_inv := fun y ↦ Subtype.ext (Equiv.apply_symm_apply σ.val y.val) }
  invFun g :=
    { val :=
        { toFun := fun x ↦ if hx : x ∈ S then (f ⟨x, hx⟩).val else (g ⟨x, hx⟩).val
          invFun := fun y ↦ if hy : y ∈ T then (f.symm ⟨y, hy⟩).val else (g.symm ⟨y, hy⟩).val
          left_inv := fun x ↦ by
            by_cases hx : x ∈ S <;> [simp [hx, (f ⟨x, hx⟩).property]; simp [hx,
                (g ⟨x, hx⟩).property]]
          right_inv := fun y ↦ by
            by_cases hy : y ∈ T <;>
              [simp [hy, (f.symm ⟨y, hy⟩).property]; simp [hy, (g.symm ⟨y, hy⟩).property]] }
      property := fun x ↦ by simp [x.property] }
  left_inv σ := by
    ext x; by_cases hx : x ∈ S <;> [simp [hx, (σ.property ⟨x, hx⟩).symm]; simp [hx]]
  right_inv g := by ext x; simp [x.property]

private lemma card_perm_agree {M : ℕ} (S T : Finset (Fin M)) (f : S ≃ T) :
    #(Finset.univ.filter fun σ : Equiv.Perm (Fin M) ↦ ∀ x : S, σ x.val = (f x).val) =
      (M - #S)! := by
  have hcompl : Fintype.card {x : Fin M // x ∉ S} = Fintype.card {y : Fin M // y ∉ T} := by
    have hcardST : #S = #T := by simpa [Fintype.card_coe] using Fintype.card_congr f
    simp only [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hcardST]
  rw [← Fintype.card_subtype, Fintype.card_congr (permAgreeEquiv S T f),
    Fintype.card_equiv (Fintype.equivOfCardEq hcompl),
    Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]

private lemma card_perm_agree_of_injOn {M : ℕ} {ι : Type*} (s : Finset ι)
    (u v : ι → Fin M) (hu : Set.InjOn u s) (hv : Set.InjOn v s) :
    #(Finset.univ.filter fun σ : Equiv.Perm (Fin M) ↦ ∀ m ∈ s, σ (u m) = v m) ≤ (M - #s)! := by
  let S := s.image u; let T := s.image v
  let toT : S → T := fun x ↦ ⟨v (Finset.mem_image.mp x.property).choose,
    Finset.mem_image_of_mem _ (Finset.mem_image.mp x.property).choose_spec.1⟩
  have htoT : ∀ (m : ι) (hm : m ∈ s), (toT ⟨u m, Finset.mem_image_of_mem _ hm⟩).val = v m :=
    fun m hm ↦ congrArg v (hu (Finset.mem_image.mp (Finset.mem_image_of_mem u hm)).choose_spec.1
      hm (Finset.mem_image.mp (Finset.mem_image_of_mem u hm)).choose_spec.2)
  have hfBij : Function.Bijective toT :=
    ⟨fun ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hEq ↦ by
        obtain ⟨m₁, hm₁, rfl⟩ := Finset.mem_image.mp hx₁
        obtain ⟨m₂, hm₂, rfl⟩ := Finset.mem_image.mp hx₂
        have hmEq := hv hm₁ hm₂ (by
          have := congrArg Subtype.val hEq; rwa [htoT m₁ hm₁, htoT m₂ hm₂] at this)
        subst hmEq; rfl,
     fun ⟨_, hy⟩ ↦ by
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hy
        exact ⟨⟨u m, Finset.mem_image_of_mem _ hm⟩, Subtype.ext (htoT m hm)⟩⟩
  refine (Finset.card_le_card fun σ hσ ↦ ?_).trans_eq (by
    rw [card_perm_agree S T (Equiv.ofBijective toT hfBij), Finset.card_image_of_injOn hu])
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ⟨_, hx⟩ ↦ ?_⟩
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
  exact ((Finset.mem_filter.mp hσ).2 m hm).trans (htoT m hm).symm

private lemma card_perm_mapsTo {M : ℕ} (S B : Finset (Fin M)) :
    #(Finset.univ.filter fun σ : Equiv.Perm (Fin M) ↦ ∀ x ∈ S, σ x ∈ B) =
      (#B).descFactorial #S * (M - #S)! := by
  let fiber : (S ↪ B) → Finset (Equiv.Perm (Fin M)) := fun f ↦
    Finset.univ.filter fun σ : Equiv.Perm (Fin M) ↦ ∀ x : S, σ x.val = (f x).val
  have hpart : (Finset.univ.filter fun σ : Equiv.Perm (Fin M) ↦ ∀ x ∈ S, σ x ∈ B) =
      Finset.univ.biUnion fiber := by
    ext σ; simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun h ↦ ⟨⟨fun x ↦ ⟨σ x.val, h x.val x.property⟩,
        fun _ _ e ↦ Subtype.ext (σ.injective (congrArg Subtype.val e))⟩, fun _ ↦ rfl⟩,
      fun ⟨f, hf⟩ x hx ↦ hf ⟨x, hx⟩ ▸ (f ⟨x, hx⟩).property⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (S ↪ B)) : Set (S ↪ B)) fiber :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ hne <| DFunLike.ext _ _ fun x ↦
      Subtype.ext <| ((Finset.mem_filter.mp h₁).2 x).symm.trans ((Finset.mem_filter.mp h₂).2 x)
  have hterm : ∀ f : S ↪ B, #(fiber f) = (M - #S)! := fun f ↦ by
    let fEmb : S ↪ Fin M := ⟨fun x ↦ (f x).val, fun _ _ h ↦ f.injective (Subtype.ext h)⟩
    exact card_perm_agree S (Finset.univ.map fEmb) (Equiv.ofBijective
      (fun x ↦ ⟨fEmb x, Finset.mem_map_of_mem fEmb (Finset.mem_univ x)⟩)
      ⟨fun _ _ h ↦ fEmb.injective (congrArg
          (Subtype.val : {y : Fin M // y ∈ Finset.univ.map fEmb} → Fin M) h), fun ⟨_, hy⟩ ↦ by
        obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hy; exact ⟨x, rfl⟩⟩)
  rw [hpart, Finset.card_biUnion hdisj]; simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_embedding_eq]
  simp only [Fintype.card_coe]

private abbrev PermTuple (M : ℕ) := Fin 20 → Equiv.Perm (Fin M)

private lemma card_permTuple {M : ℕ} : Fintype.card (PermTuple M) = (M !) ^ 20 := by
  simp [PermTuple, Fintype.card_pi, Fintype.card_perm]

private lemma card_permTuple_pos {M : ℕ} : 0 < Fintype.card (PermTuple M) := by
  rw [card_permTuple]; exact pow_pos (Nat.factorial_pos M) 20

private lemma card_permTuple_mapsTo_mul_pow_le {M : ℕ} (E₀ : Finset (Fin 20 × Fin M))
    (B : Finset (Fin M)) :
    #(Finset.univ.filter fun π : PermTuple M ↦ ∀ ju ∈ E₀, π ju.1 ju.2 ∈ B) * M ^ #E₀ ≤
      (#B) ^ #E₀ * Fintype.card (PermTuple M) := by
  let S : Fin 20 → Finset (Fin M) := fun j ↦ Finset.univ.filter fun u ↦ (j, u) ∈ E₀
  have hsumS : ∑ j : Fin 20, #(S j) = #E₀ := by
    simp_rw [S, Finset.card_filter]; rw [← Fintype.sum_prod_type']; simp [Finset.sum_ite_mem]
  have hfilter : (Finset.univ.filter fun π : PermTuple M ↦ ∀ ju ∈ E₀, π ju.1 ju.2 ∈ B) =
      Fintype.piFinset fun j : Fin 20 ↦
        Finset.univ.filter fun σ : Equiv.Perm (Fin M) ↦ ∀ u ∈ S j, σ u ∈ B := by
    ext π; simp [Fintype.mem_piFinset, S]
  rw [hfilter, Fintype.card_piFinset, card_permTuple,
    show M ^ #E₀ = ∏ j : Fin 20, M ^ #(S j) from by rw [← hsumS, ← Finset.prod_pow_eq_pow_sum],
    show (#B) ^ #E₀ = ∏ j : Fin 20, (#B) ^ #(S j) from by
      rw [← hsumS, ← Finset.prod_pow_eq_pow_sum],
    show (M !) ^ 20 = ∏ _j : Fin 20, (M !) from by simp,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun j _ ↦ ?_; rw [card_perm_mapsTo]
  calc (#B).descFactorial #(S j) * (M - #(S j))! * M ^ #(S j)
      = ((#B).descFactorial #(S j) * M ^ #(S j)) * (M - #(S j))! := by ring
    _ ≤ ((#B) ^ #(S j) * M.descFactorial #(S j)) * (M - #(S j))! :=
        Nat.mul_le_mul_right _ (descFactorial_mul_pow_le (by simpa using Finset.card_le_univ B))
    _ = (#B) ^ #(S j) * M ! := by
        rw [mul_assoc, mul_comm (M.descFactorial #(S j)),
          Nat.factorial_mul_descFactorial (by simpa using Finset.card_le_univ (S j))]


/-! ### 3. Bipartite Base Graph, Bad Vertices, and Markov Bound -/

private def baseGraph {M : ℕ} (π : PermTuple M) : SimpleGraph (Fin M ⊕ Fin M) where
  Adj x y := match x, y with
    | Sum.inl u, Sum.inr v => ∃ j : Fin 20, π j u = v
    | Sum.inr v, Sum.inl u => ∃ j : Fin 20, π j u = v
    | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h ↦ by cases x <;> exact h⟩

private lemma baseGraph_degree_le {M : ℕ} (π : PermTuple M) (x : Fin M ⊕ Fin M)
    [DecidableRel (baseGraph π).Adj] : (baseGraph π).degree x ≤ 20 := by
  rw [← card_neighborFinset_eq_degree]
  cases x with
  | inl u =>
    refine (Finset.card_le_card (t := Finset.univ.image fun j : Fin 20 ↦ Sum.inr (π j u))
      fun y hy ↦ ?_).trans (Finset.card_image_le.trans (by simp))
    rcases y with _ | v
    · exact ((mem_neighborFinset ..).mp hy).elim
    · obtain ⟨j, hj⟩ := (mem_neighborFinset ..).mp hy
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, by simp [hj]⟩
  | inr v =>
    refine (Finset.card_le_card (t := Finset.univ.image fun j : Fin 20 ↦ Sum.inl ((π j)⁻¹ v))
      fun y hy ↦ ?_).trans (Finset.card_image_le.trans (by simp))
    rcases y with u | _
    · obtain ⟨j, hj⟩ := (mem_neighborFinset ..).mp hy
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, by simp [← hj]⟩
    · exact ((mem_neighborFinset ..).mp hy).elim

private def parallelBadVerts {M : ℕ} (π : PermTuple M) : Finset (Fin M ⊕ Fin M) :=
  (Finset.univ.filter fun p : Fin M × Fin 20 × Fin 20 ↦
      p.2.1 < p.2.2 ∧ π p.2.1 p.1 = π p.2.2 p.1).biUnion
    fun p ↦ {Sum.inl p.1, Sum.inr (π p.2.1 p.1)}

private lemma inj_of_inl_notMem_parallelBadVerts {M : ℕ} {π : PermTuple M} {u : Fin M}
    (hu : Sum.inl u ∉ parallelBadVerts π) : Function.Injective (fun j : Fin 20 ↦ π j u) := by
  intro j₁ j₂ hEq; by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hu (Finset.mem_biUnion.mpr ⟨(u, j₁, j₂),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hEq⟩, by simp⟩)
  · exact hu (Finset.mem_biUnion.mpr ⟨(u, j₂, j₁),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hEq.symm⟩, by simp⟩)

private lemma inj_inv_of_inr_notMem_parallelBadVerts {M : ℕ} {π : PermTuple M} {v : Fin M}
    (hv : Sum.inr v ∉ parallelBadVerts π) :
    Function.Injective (fun j : Fin 20 ↦ (π j)⁻¹ v) := by
  intro j₁ j₂ hEq; by_contra hne; let u := (π j₁)⁻¹ v
  have hu2 : (π j₂)⁻¹ v = u := hEq.symm
  have h1 : π j₁ u = v := Equiv.apply_symm_apply (π j₁) v
  have h2 : π j₂ u = v := by rw [← hu2]; exact Equiv.apply_symm_apply (π j₂) v
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hv (Finset.mem_biUnion.mpr ⟨(u, j₁, j₂),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, h1.trans h2.symm⟩, by simp [h1]⟩)
  · exact hv (Finset.mem_biUnion.mpr ⟨(u, j₂, j₁),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, h2.trans h1.symm⟩, by simp [h2]⟩)

private lemma card_neighborFinset_baseGraph_eq_twenty {M : ℕ} {π : PermTuple M}
    {x : Fin M ⊕ Fin M} (hx : x ∉ parallelBadVerts π) [DecidableRel (baseGraph π).Adj] :
    #((baseGraph π).neighborFinset x) = 20 := by
  cases x with
  | inl u =>
    have hEq : (baseGraph π).neighborFinset (Sum.inl u) =
        (Finset.univ : Finset (Fin 20)).image (fun j ↦ Sum.inr (π j u)) := by
      ext y; rw [mem_neighborFinset]; cases y with
      | inl _ => simp [baseGraph] | inr v => simp [baseGraph, eq_comm]
    rw [hEq, Finset.card_image_of_injective _ fun _ _ h ↦
      inj_of_inl_notMem_parallelBadVerts hx (Sum.inr.inj h), Finset.card_univ, Fintype.card_fin]
  | inr v =>
    have hEq : (baseGraph π).neighborFinset (Sum.inr v) =
        (Finset.univ : Finset (Fin 20)).image (fun j ↦ Sum.inl ((π j)⁻¹ v)) := by
      ext y; rw [mem_neighborFinset]; cases y with
      | inl u =>
        simp only [baseGraph, Finset.mem_image, Finset.mem_univ, true_and, Sum.inl.injEq]
        exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, by rw [← hj, Equiv.Perm.inv_def, Equiv.symm_apply_apply]⟩,
          fun ⟨j, hj⟩ ↦ ⟨j, by rw [← hj, Equiv.Perm.inv_def, Equiv.apply_symm_apply]⟩⟩
      | inr _ => simp [baseGraph]
    rw [hEq, Finset.card_image_of_injective _ fun _ _ h ↦
      inj_inv_of_inr_notMem_parallelBadVerts hx (Sum.inl.inj h), Finset.card_univ, Fintype.card_fin]

private lemma sum_card_parallelBadVerts_le {M : ℕ} (hM : 0 < M) :
    ∑ π : PermTuple M, #(parallelBadVerts π) ≤ 800 * Fintype.card (PermTuple M) := by
  let P := (Finset.univ : Finset (Fin M × Fin 20 × Fin 20)).filter fun q ↦ q.2.1 < q.2.2
  have hle : ∀ π : PermTuple M, #(parallelBadVerts π) ≤
      ∑ p ∈ P, if π p.2.1 p.1 = π p.2.2 p.1 then 2 else 0 := fun π ↦
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_le_two)).trans_eq
      (by rw [← Finset.sum_filter, Finset.filter_filter])
  have hP : #P ≤ M * 400 := by
    simpa [P, Fintype.card_prod, Fintype.card_fin, mul_assoc] using Finset.card_filter_le
      (Finset.univ : Finset (Fin M × Fin 20 × Fin 20)) (fun q ↦ q.2.1 < q.2.2)
  have hfib : ∀ p ∈ P,
      #(Finset.univ.filter fun π : PermTuple M ↦ π p.2.1 p.1 = π p.2.2 p.1) ≤
        Fintype.card (PermTuple M) / M := fun p hp ↦ (Nat.le_div_iff_mul_le hM).mpr <| by
    have hlt : p.2.1 < p.2.2 := (Finset.mem_filter.mp hp).2
    let E₀ : Finset (Fin 20 × Fin M) := {(p.2.1, p.1), (p.2.2, p.1)}
    have hpart : (Finset.univ.filter fun π : PermTuple M ↦ π p.2.1 p.1 = π p.2.2 p.1) =
        Finset.univ.biUnion fun v : Fin M ↦
          Finset.univ.filter fun π : PermTuple M ↦ ∀ ju ∈ E₀, π ju.1 ju.2 ∈ ({v} : Finset _) := by
      ext π; simp [E₀, eq_comm]
    rw [hpart]; refine (Nat.mul_le_mul_right M Finset.card_biUnion_le).trans ?_
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum fun v _ ↦
      (Nat.le_div_iff_mul_le (y := Fintype.card (PermTuple M)) hM).mpr ?_).trans ?_
    · have h := card_permTuple_mapsTo_mul_pow_le E₀ {v}
      rwa [Finset.card_pair fun hEq ↦ hlt.ne (Prod.ext_iff.mp hEq).1,
        Finset.card_singleton, one_pow, one_mul, pow_two, ← mul_assoc] at h
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      exact Nat.mul_div_le _ M
  calc ∑ π : PermTuple M, #(parallelBadVerts π)
      ≤ ∑ π : PermTuple M, ∑ p ∈ P, if π p.2.1 p.1 = π p.2.2 p.1 then 2 else 0 :=
        Finset.sum_le_sum fun π _ ↦ hle π
    _ = ∑ p ∈ P, 2 * #(Finset.univ.filter fun π : PermTuple M ↦ π p.2.1 p.1 = π p.2.2 p.1) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp [Finset.sum_ite, mul_comm]
    _ ≤ ∑ _p ∈ P, 2 * (Fintype.card (PermTuple M) / M) :=
        Finset.sum_le_sum fun p hp ↦ Nat.mul_le_mul_left 2 (hfib p hp)
    _ ≤ 800 * Fintype.card (PermTuple M) := by
        rw [Finset.sum_const, smul_eq_mul]
        calc #P * (2 * (Fintype.card (PermTuple M) / M))
            ≤ (M * 400) * (2 * (Fintype.card (PermTuple M) / M)) := Nat.mul_le_mul_right _ hP
          _ = 800 * (M * (Fintype.card (PermTuple M) / M)) := by ring
          _ ≤ 800 * Fintype.card (PermTuple M) := Nat.mul_le_mul_left 800 (Nat.mul_div_le _ _)

private abbrev IsAltCycleTuple {M k : ℕ} (π : PermTuple M)
    (u v : Fin k → Fin M) (j : Fin (2 * k) → Fin 20) : Prop :=
  (∀ a b : Fin k, u a = u b → a = b) ∧ (∀ a b : Fin k, v a = v b → a = b) ∧
    ∀ i : Fin k,
      π (j ⟨2 * i.val, by omega⟩) (u i) = v i ∧
      π (j ⟨2 * i.val + 1, by omega⟩) (u ⟨(i.val + 1) % k, Nat.mod_lt _ i.pos⟩) = v i

private def altInput {M k : ℕ} (hk : 0 < k) (u : Fin k → Fin M) (m : Fin (2 * k)) : Fin M :=
  if m.val % 2 = 0 then u ⟨m.val / 2, by omega⟩
  else u ⟨(m.val / 2 + 1) % k, Nat.mod_lt _ hk⟩

private def altOutput {M k : ℕ} (v : Fin k → Fin M) (m : Fin (2 * k)) : Fin M :=
  v ⟨m.val / 2, by omega⟩

private lemma isAltCycleTuple_iff_forall {M k : ℕ} (hk : 0 < k) (π : PermTuple M)
    (u v : Fin k → Fin M) (j : Fin (2 * k) → Fin 20) :
    IsAltCycleTuple π u v j ↔
      u.Injective ∧ v.Injective ∧
        ∀ m : Fin (2 * k), π (j m) (altInput hk u m) = altOutput v m := by
  refine ⟨fun ⟨hu, hv, h⟩ ↦ ⟨fun _ _ e ↦ hu _ _ e, fun _ _ e ↦ hv _ _ e, fun m ↦ ?_⟩,
      fun ⟨hu, hv, h⟩ ↦ ⟨fun _ _ e ↦ hu e, fun _ _ e ↦ hv e, fun i ↦ ?_⟩⟩
  · by_cases hmod : m.val % 2 = 0
    · have hm : m = ⟨2 * (m.val / 2), by omega⟩ := Fin.ext (by dsimp; omega)
      simpa [altInput, altOutput, hmod, ← hm] using (h ⟨m.val / 2, by omega⟩).1
    · have hm : m = ⟨2 * (m.val / 2) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      simpa [altInput, altOutput, hmod, ← hm] using (h ⟨m.val / 2, by omega⟩).2
  · have h1 := h ⟨2 * i.val, by omega⟩; have h2 := h ⟨2 * i.val + 1, by omega⟩
    simp only [altInput, altOutput, show (2 * i.val) % 2 = 0 by omega, ↓reduceIte,
      show (2 * i.val) / 2 = i.val by omega, show (2 * i.val + 1) % 2 = 1 by omega, one_ne_zero,
      show (2 * i.val + 1) / 2 = i.val by omega, Fin.eta] at h1 h2
    exact ⟨h1, h2⟩

private lemma eq_of_altInput_eq_of_altOutput_eq {M k : ℕ} (hk : 2 ≤ k)
    {u v : Fin k → Fin M} (hu : u.Injective) (hv : v.Injective) {m₁ m₂ : Fin (2 * k)}
    (hinp : altInput (by omega) u m₁ = altInput (by omega) u m₂)
    (hout : altOutput v m₁ = altOutput v m₂) : m₁ = m₂ := by
  have hd : m₁.val / 2 = m₂.val / 2 := congrArg Fin.val (hv hout)
  have hcontra : ∀ {a b : Fin (2 * k)}, a.val / 2 = b.val / 2 → a.val % 2 = 0 → b.val % 2 ≠ 0 →
      altInput (by omega) u a = altInput (by omega) u b → False := fun {a b} hab ha hb hin ↦ by
    simp only [altInput, ha, ↓reduceIte, hb] at hin
    have hfin := Fin.ext_iff.mp (hu hin); dsimp only at hfin; rw [← hab] at hfin
    rcases lt_or_eq_of_le (show a.val / 2 + 1 ≤ k by omega) with hlt | heq <;>
      [rw [Nat.mod_eq_of_lt hlt] at hfin; rw [heq, Nat.mod_self] at hfin] <;> omega
  by_cases h1 : m₁.val % 2 = 0 <;> by_cases h2 : m₂.val % 2 = 0
  · exact Fin.ext (by omega)
  · exact False.elim (hcontra hd h1 h2 hinp)
  · exact False.elim (hcontra hd.symm h2 h1 hinp.symm)
  · exact Fin.ext (by omega)

private lemma card_permTuple_isAltCycleTuple_mul_pow_le {M g k : ℕ} (hk2 : 2 ≤ k)
    (hkg : 2 * k ≤ g) (hMg : 2 * g ≤ M) (u v : Fin k → Fin M) (j : Fin (2 * k) → Fin 20) :
    #(Finset.univ.filter fun π : PermTuple M ↦ IsAltCycleTuple π u v j) * M ^ (2 * k) ≤
      4 ^ k * Fintype.card (PermTuple M) := by
  have hk0 : 0 < k := by omega
  by_cases hne : (Finset.univ.filter fun π : PermTuple M ↦ IsAltCycleTuple π u v j).Nonempty
  · obtain ⟨π₀, hπ₀⟩ := hne
    obtain ⟨hu, hv, hπ₀_all⟩ :=
      (isAltCycleTuple_iff_forall hk0 π₀ u v j).mp (Finset.mem_filter.mp hπ₀).2
    let idx : Fin 20 → Finset (Fin (2 * k)) := fun j₀ ↦ Finset.univ.filter fun m ↦ j m = j₀
    have hsum_idx : ∑ j₀ : Fin 20, #(idx j₀) = 2 * k :=
      (Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin (2 * k))))
        fun m _ ↦ Finset.mem_univ (j m)).symm.trans (by simp)
    have hinjOn : ∀ j₀ : Fin 20,
        Set.InjOn (altInput hk0 u) (idx j₀) ∧ Set.InjOn (altOutput v) (idx j₀) := fun j₀ ↦
      ⟨fun m₁ hm₁ m₂ hm₂ hinp ↦ eq_of_altInput_eq_of_altOutput_eq hk2 hu hv hinp
          (by rw [← hπ₀_all m₁, ← hπ₀_all m₂, (Finset.mem_filter.mp hm₁).2,
            (Finset.mem_filter.mp hm₂).2, hinp]),
       fun m₁ hm₁ m₂ hm₂ hout ↦ eq_of_altInput_eq_of_altOutput_eq hk2 hu hv
         ((π₀ j₀).injective <| by
           have hm1 : (π₀ j₀) (altInput hk0 u m₁) = altOutput v m₁ :=
             (Finset.mem_filter.mp hm₁).2 ▸ hπ₀_all m₁
           have hm2 : (π₀ j₀) (altInput hk0 u m₂) = altOutput v m₂ :=
             (Finset.mem_filter.mp hm₂).2 ▸ hπ₀_all m₂
           exact hm1.trans (hout.trans hm2.symm)) hout⟩
    have hsub : (Finset.univ.filter fun π : PermTuple M ↦ IsAltCycleTuple π u v j) ⊆
        Fintype.piFinset fun j₀ : Fin 20 ↦ Finset.univ.filter fun σ : Equiv.Perm (Fin M) ↦
          ∀ m ∈ idx j₀, σ (altInput hk0 u m) = altOutput v m := fun π hπ ↦ by
      obtain ⟨_, _, hπ_all⟩ :=
        (isAltCycleTuple_iff_forall hk0 π u v j).mp (Finset.mem_filter.mp hπ).2
      rw [Fintype.mem_piFinset]; intro j₀; rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, fun m hm ↦ by rw [← (Finset.mem_filter.mp hm).2]; exact hπ_all m⟩
    have hprod : #(Finset.univ.filter fun π : PermTuple M ↦ IsAltCycleTuple π u v j) ≤
        ∏ j₀ : Fin 20, (M - #(idx j₀))! :=
      (Finset.card_le_card hsub).trans (by
        rw [Fintype.card_piFinset]; exact Finset.prod_le_prod fun j₀ _ ↦ by
          convert card_perm_agree_of_injOn (idx j₀) _ _ (hinjOn j₀).1 (hinjOn j₀).2)
    rw [card_permTuple]; conv_lhs => rhs; rw [← hsum_idx, ← Finset.prod_pow_eq_pow_sum]
    calc #(Finset.univ.filter fun π : PermTuple M ↦ IsAltCycleTuple π u v j) *
            ∏ j₀ : Fin 20, M ^ #(idx j₀)
        ≤ ∏ j₀ : Fin 20, (M - #(idx j₀))! * M ^ #(idx j₀) := by
          rw [Finset.prod_mul_distrib]; exact Nat.mul_le_mul_right _ hprod
      _ ≤ ∏ j₀ : Fin 20, 2 ^ #(idx j₀) * M ! := Finset.prod_le_prod fun j₀ _ ↦
          factorial_sub_mul_pow_le
            (((Finset.card_le_univ (idx j₀)).trans_eq (by simp)).trans hkg) hMg
      _ = 4 ^ k * (M !) ^ 20 := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin, hsum_idx,
            show (4 : ℕ) ^ k = 2 ^ (2 * k) by rw [pow_mul]; norm_num]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

private def cycleBadVerts {M : ℕ} (π : PermTuple M) (g : ℕ) : Finset (Fin M ⊕ Fin M) :=
  (Finset.Icc 2 (g / 2)).biUnion fun k ↦
    (Finset.univ.filter fun uvj : (Fin k → Fin M) × (Fin k → Fin M) × (Fin (2 * k) → Fin 20) ↦
        IsAltCycleTuple π uvj.1 uvj.2.1 uvj.2.2).biUnion
      fun uvj ↦ Finset.univ.image (Sum.inl ∘ uvj.1) ∪ Finset.univ.image (Sum.inr ∘ uvj.2.1)

private def badVerts {M : ℕ} (π : PermTuple M) (g : ℕ) : Finset (Fin M ⊕ Fin M) :=
  parallelBadVerts π ∪ cycleBadVerts π g

private def badVertsExpectedBound (g : ℕ) : ℕ :=
  800 + ∑ k ∈ Finset.Icc 2 (g / 2), 2 * k * 1600 ^ k

private lemma sum_card_cycleBadVerts_le {M g : ℕ} (hM0 : 0 < M) (hMg : 2 * g ≤ M) :
    ∑ π : PermTuple M, #(cycleBadVerts π g) ≤
      (∑ k ∈ Finset.Icc 2 (g / 2), 2 * k * 1600 ^ k) * Fintype.card (PermTuple M) := by
  have hle : ∀ π : PermTuple M, #(cycleBadVerts π g) ≤
      ∑ k ∈ Finset.Icc 2 (g / 2),
        ∑ uvj : (Fin k → Fin M) × (Fin k → Fin M) × (Fin (2 * k) → Fin 20),
          if IsAltCycleTuple π uvj.1 uvj.2.1 uvj.2.2 then 2 * k else 0 := fun π ↦
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ ↦
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun uvj _ ↦
        (Finset.card_union_le _ _).trans (by
          have h1 : #(Finset.univ.image (Sum.inl ∘ uvj.1 : Fin k → Fin M ⊕ Fin M)) ≤ k :=
            Finset.card_image_le.trans (by simp)
          have h2 : #(Finset.univ.image (Sum.inr ∘ uvj.2.1 : Fin k → Fin M ⊕ Fin M)) ≤ k :=
            Finset.card_image_le.trans (by simp)
          omega))).trans_eq (Finset.sum_filter _ _))
  calc ∑ π : PermTuple M, #(cycleBadVerts π g)
      ≤ ∑ π : PermTuple M, ∑ k ∈ Finset.Icc 2 (g / 2),
          ∑ uvj : (Fin k → Fin M) × (Fin k → Fin M) × (Fin (2 * k) → Fin 20),
            if IsAltCycleTuple π uvj.1 uvj.2.1 uvj.2.2 then 2 * k else 0 :=
        Finset.sum_le_sum fun π _ ↦ hle π
    _ = ∑ k ∈ Finset.Icc 2 (g / 2),
          ∑ uvj : (Fin k → Fin M) × (Fin k → Fin M) × (Fin (2 * k) → Fin 20),
            2 * k * #(Finset.univ.filter fun π : PermTuple M ↦
              IsAltCycleTuple π uvj.1 uvj.2.1 uvj.2.2) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp [Finset.sum_ite, mul_comm]
    _ ≤ ∑ k ∈ Finset.Icc 2 (g / 2), (2 * k * 1600 ^ k) * Fintype.card (PermTuple M) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_; rw [Finset.mem_Icc] at hk
        refine Nat.le_of_mul_le_mul_right ?_ (pow_pos hM0 (2 * k)); rw [Finset.sum_mul]
        calc ∑ uvj : (Fin k → Fin M) × (Fin k → Fin M) × (Fin (2 * k) → Fin 20),
                2 * k * #(Finset.univ.filter fun π : PermTuple M ↦
                  IsAltCycleTuple π uvj.1 uvj.2.1 uvj.2.2) * M ^ (2 * k)
            ≤ ∑ _uvj : (Fin k → Fin M) × (Fin k → Fin M) × (Fin (2 * k) → Fin 20),
                2 * k * (4 ^ k * Fintype.card (PermTuple M)) := Finset.sum_le_sum fun uvj _ ↦ by
              rw [mul_assoc]; exact Nat.mul_le_mul_left _
                (card_permTuple_isAltCycleTuple_mul_pow_le hk.1 (by omega) hMg _ _ _)
          _ = (2 * k * 1600 ^ k) * Fintype.card (PermTuple M) * M ^ (2 * k) := by
              simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod,
                Fintype.card_pi, Finset.prod_const, Fintype.card_fin]
              rw [show (20 : ℕ) ^ (2 * k) = 400 ^ k by rw [pow_mul]; norm_num,
                show (1600 : ℕ) ^ k = (400 * 4) ^ k by norm_num, mul_pow,
                show M ^ (2 * k) = M ^ k * M ^ k by rw [two_mul, pow_add]]; ring
    _ = (∑ k ∈ Finset.Icc 2 (g / 2), 2 * k * 1600 ^ k) * Fintype.card (PermTuple M) :=
        (Finset.sum_mul _ _ _).symm

private lemma four_mul_card_badVerts_gt_lt {M g : ℕ} (hM0 : 0 < M) (hMg : 2 * g ≤ M) :
    4 * #(Finset.univ.filter fun π : PermTuple M ↦
        4 * badVertsExpectedBound g < #(badVerts π g)) < Fintype.card (PermTuple M) := by
  let S := Finset.univ.filter fun π : PermTuple M ↦ 4 * badVertsExpectedBound g < #(badVerts π g)
  have hB : 0 < badVertsExpectedBound g := by rw [badVertsExpectedBound]; omega
  by_cases hS : #S = 0
  · rw [hS, mul_zero]; exact card_permTuple_pos
  · have hsum_bv : ∑ π : PermTuple M, #(badVerts π g) ≤
        badVertsExpectedBound g * Fintype.card (PermTuple M) := by
      refine ((Finset.sum_le_sum fun _ _ ↦ Finset.card_union_le _ _).trans_eq
        Finset.sum_add_distrib).trans ?_
      rw [badVertsExpectedBound, add_mul]
      exact Nat.add_le_add (sum_card_parallelBadVerts_le hM0) (sum_card_cycleBadVerts_le hM0 hMg)
    have hsum : #S * (4 * badVertsExpectedBound g + 1) ≤ ∑ π : PermTuple M, #(badVerts π g) :=
      ((by simp : #S * (4 * badVertsExpectedBound g + 1) =
          ∑ _π ∈ S, (4 * badVertsExpectedBound g + 1)).trans_le
        (Finset.sum_le_sum fun _ hπ ↦ (Finset.mem_filter.mp hπ).2)).trans
        (Finset.sum_le_sum_of_subset (Finset.subset_univ S))
    have hSpos : 0 < #S := Nat.pos_of_ne_zero hS
    exact Nat.lt_of_mul_lt_mul_right (by nlinarith [hsum.trans hsum_bv] :
      4 * #S * badVertsExpectedBound g < Fintype.card (PermTuple M) * badVertsExpectedBound g)


/-! ### 4. Small-Set Density and Large-Set Cut Bounds -/

private def multiEdgesIn {M : ℕ} (π : PermTuple M) (A B : Finset (Fin M)) :
    Finset (Fin 20 × Fin M) :=
  Finset.univ.filter fun ju ↦ ju.2 ∈ A ∧ π ju.1 ju.2 ∈ B

private def multiCut {M : ℕ} (π : PermTuple M) (A B : Finset (Fin M)) :
    Finset (Fin 20 × Fin M) :=
  Finset.univ.filter fun ju ↦ (ju.2 ∈ A ∧ π ju.1 ju.2 ∉ B) ∨ (ju.2 ∉ A ∧ π ju.1 ju.2 ∈ B)

private lemma card_filter_permTuple_snd_mem {M : ℕ} (π : PermTuple M) (B : Finset (Fin M)) :
    #(Finset.univ.filter fun ju : Fin 20 × Fin M ↦ π ju.1 ju.2 ∈ B) = 20 * #B := by
  let e : (Finset.univ.filter fun ju : Fin 20 × Fin M ↦ π ju.1 ju.2 ∈ B) ≃ Fin 20 × B :=
    { toFun := fun ⟨⟨j, _⟩, h⟩ ↦ ⟨j, ⟨_, (Finset.mem_filter.mp h).2⟩⟩
      invFun := fun ⟨j, ⟨v, hv⟩⟩ ↦ ⟨⟨j, (π j)⁻¹ v⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hv⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ by simp }
  rw [← Fintype.card_coe, Fintype.card_congr e]
  simp [Fintype.card_coe]

private lemma card_multiCut_add_two_mul_card_multiEdgesIn {M : ℕ} (π : PermTuple M)
    (A B : Finset (Fin M)) :
    #(multiCut π A B) + 2 * #(multiEdgesIn π A B) = 20 * #A + 20 * #B := by
  simp only [multiCut, multiEdgesIn, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hpt : ∀ ju : Fin 20 × Fin M,
      (if (ju.2 ∈ A ∧ π ju.1 ju.2 ∉ B) ∨ (ju.2 ∉ A ∧ π ju.1 ju.2 ∈ B) then 1 else 0) +
        2 * (if ju.2 ∈ A ∧ π ju.1 ju.2 ∈ B then 1 else 0) =
      (if ju.2 ∈ A then 1 else 0) + (if π ju.1 ju.2 ∈ B then 1 else 0) := fun ju ↦ by
    by_cases ju.2 ∈ A <;> by_cases π ju.1 ju.2 ∈ B <;> simp [*]
  rw [Finset.sum_congr rfl fun ju _ ↦ hpt ju, Finset.sum_add_distrib, ← Finset.card_filter,
    ← Finset.card_filter, card_filter_permTuple_snd_mem,
    show (Finset.univ.filter fun ju : Fin 20 × Fin M ↦ ju.2 ∈ A) = Finset.univ ×ˢ A from by
      ext ⟨_, _⟩; simp, Finset.card_product, Finset.card_univ, Fintype.card_fin]

private lemma card_exists_ab_multiEdgesIn_le {M a b r : ℕ} :
    (#(Finset.univ.filter fun π : PermTuple M ↦
        ∃ A B : Finset (Fin M), #A = a ∧ #B = b ∧ r ≤ #(multiEdgesIn π A B)) : ℝ) *
        (M : ℝ) ^ r ≤
      (M.choose a : ℝ) * (M.choose b : ℝ) * ((20 * a).choose r : ℝ) * (b : ℝ) ^ r *
        (Fintype.card (PermTuple M) : ℝ) := by
  let badAB : Finset (Fin M) → Finset (Fin M) → Finset (PermTuple M) := fun A B ↦
    (Finset.powersetCard r ((Finset.univ : Finset (Fin 20)) ×ˢ A)).biUnion fun E₀ ↦
      Finset.univ.filter fun π : PermTuple M ↦ ∀ ju ∈ E₀, π ju.1 ju.2 ∈ B
  have hcover : (Finset.univ.filter fun π : PermTuple M ↦
      ∃ A B : Finset (Fin M), #A = a ∧ #B = b ∧ r ≤ #(multiEdgesIn π A B)) ⊆
      (Finset.univ.powersetCard a).biUnion fun A ↦
        (Finset.univ.powersetCard b).biUnion fun B ↦ badAB A B := fun π hπ ↦ by
    obtain ⟨A, B, hA, hB, hr⟩ := (Finset.mem_filter.mp hπ).2
    obtain ⟨E₀, hE₀_sub, hE₀_card⟩ := Finset.exists_subset_card_eq hr
    exact Finset.mem_biUnion.mpr ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA⟩,
      Finset.mem_biUnion.mpr ⟨B, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hB⟩,
        Finset.mem_biUnion.mpr ⟨E₀, Finset.mem_powersetCard.mpr ⟨fun ju hju ↦
          Finset.mem_product.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (hE₀_sub hju)).2.1⟩,
          hE₀_card⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, fun ju hju ↦ (Finset.mem_filter.mp (hE₀_sub hju)).2.2⟩⟩⟩⟩
  have hsingle : ∀ A B : Finset (Fin M), #A = a → #B = b →
      #(badAB A B) * M ^ r ≤ (20 * a).choose r * b ^ r * Fintype.card (PermTuple M) := by
    intro A B hA hB
    calc #(badAB A B) * M ^ r
        ≤ ∑ E₀ ∈ Finset.powersetCard r ((Finset.univ : Finset (Fin 20)) ×ˢ A),
            #(Finset.univ.filter fun π : PermTuple M ↦ ∀ ju ∈ E₀, π ju.1 ju.2 ∈ B) * M ^ r := by
          rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ ≤ ∑ _E₀ ∈ Finset.powersetCard r ((Finset.univ : Finset (Fin 20)) ×ˢ A),
            b ^ r * Fintype.card (PermTuple M) := Finset.sum_le_sum fun E₀ hE₀ ↦ by
          rw [← hB, ← (Finset.mem_powersetCard.mp hE₀).2]
          exact card_permTuple_mapsTo_mul_pow_le E₀ B
      _ = (20 * a).choose r * b ^ r * Fintype.card (PermTuple M) := by
          simp [Finset.card_powersetCard, hA, mul_assoc]
  have hcard := (Finset.card_le_card hcover).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le))
  suffices hnat : #(Finset.univ.filter fun π : PermTuple M ↦
      ∃ A B : Finset (Fin M), #A = a ∧ #B = b ∧ r ≤ #(multiEdgesIn π A B)) * M ^ r ≤
      M.choose a * M.choose b * (20 * a).choose r * b ^ r * Fintype.card (PermTuple M) by
    exact_mod_cast hnat
  calc _ ≤ ∑ A ∈ Finset.univ.powersetCard a, ∑ B ∈ Finset.univ.powersetCard b,
          #(badAB A B) * M ^ r := by
        simpa [Finset.sum_mul] using Nat.mul_le_mul_right (M ^ r) hcard
    _ ≤ ∑ _A ∈ Finset.univ.powersetCard a, ∑ _B ∈ Finset.univ.powersetCard b,
          (20 * a).choose r * b ^ r * Fintype.card (PermTuple M) := Finset.sum_le_sum fun A hA ↦
        Finset.sum_le_sum fun B hB ↦
          hsingle A B (Finset.mem_powersetCard.mp hA).2 (Finset.mem_powersetCard.mp hB).2
    _ = M.choose a * M.choose b * (20 * a).choose r * b ^ r * Fintype.card (PermTuple M) := by
        simp [Finset.card_powersetCard]; ring

private def failSmallSet (M : ℕ) : Finset (PermTuple M) :=
  Finset.univ.filter fun π ↦
    ∃ A B : Finset (Fin M), 1 ≤ #A + #B ∧ #A + #B ≤ M / 2048 ∧
      4 * (#A + #B) + 1 ≤ #(multiEdgesIn π A B)

private lemma failSmall_ab_le {M a b : ℕ} (hM : 2048 ≤ M) (hs1 : 1 ≤ a + b)
    (hsM : a + b ≤ M / 2048) :
    (#(Finset.univ.filter fun π : PermTuple M ↦
        ∃ A B : Finset (Fin M), #A = a ∧ #B = b ∧
          4 * (a + b) + 1 ≤ #(multiEdgesIn π A B)) : ℝ) ≤
      (Fintype.card (PermTuple M) : ℝ) * (1 / 2 : ℝ) ^ (9 * (a + b) + 11) := by
  let s := a + b; let r := 4 * s + 1
  have hhmul : ∀ n k : ℕ, n.choose k * k ! ≤ n ^ k := fun n k ↦ by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow n k
  have hchooseAB : M.choose a * M.choose b * s ! ≤ 2 ^ s * M ^ s := by
    have hfac : s ! ≤ 2 ^ s * (a ! * b !) := calc s ! = (a + b).choose b * a ! * b ! :=
          (Nat.add_choose_mul_factorial_mul_factorial a b).symm
      _ ≤ 2 ^ s * (a ! * b !) := by
          nlinarith [Nat.mul_le_mul_right (a ! * b !) (Nat.choose_le_two_pow s b)]
    calc M.choose a * M.choose b * s ! ≤ 2 ^ s * ((M.choose a * a !) * (M.choose b * b !)) := by
          nlinarith [Nat.mul_le_mul_left (M.choose a * M.choose b) hfac]
      _ ≤ 2 ^ s * (M ^ a * M ^ b) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (hhmul M a) (hhmul M b))
      _ = 2 ^ s * M ^ s := by rw [← pow_add]
  have h20a : (20 * a).choose r ≤ 2 ^ (20 * s) :=
    (Nat.choose_le_two_pow (20 * a) r).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hss : s ^ r ≤ 3 ^ s * s ! * s ^ (3 * s + 1) := by
    rw [show r = s + (3 * s + 1) by omega, pow_add]
    exact Nat.mul_le_mul_right _ (pow_self_le_three_pow_mul_factorial s)
  have hMs : 2 ^ (11 * (3 * s + 1)) * s ^ (3 * s + 1) ≤ M ^ (3 * s + 1) := by
    rw [pow_mul, ← mul_pow]; norm_num; exact Nat.pow_le_pow_left (by omega : 2048 * s ≤ M) _
  have hstep2 : M.choose a * M.choose b * (20 * a).choose r * b ^ r ≤
      2 ^ (21 * s) * 3 ^ s * M ^ s * s ^ (3 * s + 1) := by
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.factorial_pos s)
    calc M.choose a * M.choose b * (20 * a).choose r * b ^ r * s !
        ≤ (M.choose a * M.choose b * s !) * (20 * a).choose r * s ^ r := by
          have := Nat.pow_le_pow_left (by omega : b ≤ s) r
          nlinarith [Nat.mul_le_mul_left (M.choose a * M.choose b * (20 * a).choose r) this]
      _ ≤ (2 ^ s * M ^ s) * 2 ^ (20 * s) * (3 ^ s * s ! * s ^ (3 * s + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul hchooseAB h20a) hss
      _ = 2 ^ (21 * s) * 3 ^ s * M ^ s * s ^ (3 * s + 1) * s ! := by
          rw [show 21 * s = s + 20 * s by omega, pow_add]; ring
  have h3le4 : 3 ^ s ≤ 2 ^ (2 * s) :=
    (Nat.pow_le_pow_left (by decide : 3 ≤ 4) s).trans (by rw [pow_mul]; norm_num)
  have hnat_bound :
      M.choose a * M.choose b * (20 * a).choose r * b ^ r * 2 ^ (9 * s + 11) ≤ M ^ r := by
    calc M.choose a * M.choose b * (20 * a).choose r * b ^ r * 2 ^ (9 * s + 11)
        ≤ M ^ s * ((2 ^ (21 * s) * 2 ^ (2 * s) * 2 ^ (9 * s + 11)) * s ^ (3 * s + 1)) := by
          have := Nat.mul_le_mul_right (2 ^ (9 * s + 11)) (hstep2.trans (Nat.mul_le_mul_right _
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3le4))))
          linarith
      _ ≤ M ^ s * (2 ^ (11 * (3 * s + 1)) * s ^ (3 * s + 1)) := Nat.mul_le_mul_left _
          (Nat.mul_le_mul_right _ (by
            rw [← pow_add, ← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)))
      _ ≤ M ^ s * M ^ (3 * s + 1) := Nat.mul_le_mul_left _ hMs
      _ = M ^ r := by rw [← pow_add]; congr 1; omega
  have hreal : (M.choose a : ℝ) * (M.choose b : ℝ) * ((20 * a).choose r : ℝ) * (b : ℝ) ^ r ≤
      (M : ℝ) ^ r * (1 / 2 : ℝ) ^ (9 * s + 11) := by
    have hcast : ((M.choose a : ℝ) * (M.choose b : ℝ) * ((20 * a).choose r : ℝ) * (b : ℝ) ^ r) *
        (2 : ℝ) ^ (9 * s + 11) ≤ (M : ℝ) ^ r := by exact_mod_cast hnat_bound
    rwa [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right
    ((card_exists_ab_multiEdgesIn_le (M := M) (a := a) (b := b) (r := r)).trans
      ((mul_le_mul_of_nonneg_right hreal (Nat.cast_nonneg _)).trans_eq (by ring)))
    (pow_pos (by exact_mod_cast (by omega : 0 < M) : (0 : ℝ) < M) r)

private lemma sixteen_mul_card_failSmallSet_lt {M : ℕ} (hM : 2048 ≤ M) :
    16 * #(failSmallSet M) < Fintype.card (PermTuple M) := by
  let K := M / 2048
  have hcover : failSmallSet M ⊆
      (Finset.Icc 1 K).biUnion fun s ↦ (Finset.range (s + 1)).biUnion fun a ↦
        Finset.univ.filter fun π : PermTuple M ↦
          ∃ A B : Finset (Fin M), #A = a ∧ #B = s - a ∧ 4 * s + 1 ≤ #(multiEdgesIn π A B) :=
    fun π hπ ↦ by
      obtain ⟨A, B, hs1, hsK, hed⟩ := (Finset.mem_filter.mp hπ).2
      exact Finset.mem_biUnion.mpr ⟨#A + #B, Finset.mem_Icc.mpr ⟨hs1, hsK⟩,
        Finset.mem_biUnion.mpr ⟨#A, Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, A, B, rfl, by omega, hed⟩⟩⟩
  have hcard : (#(failSmallSet M) : ℝ) ≤ (Fintype.card (PermTuple M) : ℝ) *
      ∑ s ∈ Finset.Icc 1 K, (s + 1 : ℝ) * (1 / 2 : ℝ) ^ (9 * s + 11) := by
    have hnat := (Finset.card_le_card hcover).trans
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le))
    have hcast : (#(failSmallSet M) : ℝ) ≤ ∑ s ∈ Finset.Icc 1 K, ∑ a ∈ Finset.range (s + 1),
        (#(Finset.univ.filter fun π : PermTuple M ↦ ∃ A B : Finset (Fin M),
          #A = a ∧ #B = s - a ∧ 4 * s + 1 ≤ #(multiEdgesIn π A B)) : ℝ) := by exact_mod_cast hnat
    refine hcast.trans ((Finset.sum_le_sum fun s hs ↦ ?_).trans_eq (Finset.mul_sum _ _ _).symm)
    rw [Finset.mem_Icc] at hs; dsimp only [K] at hs
    calc _ ≤ ∑ _a ∈ Finset.range (s + 1),
            (Fintype.card (PermTuple M) : ℝ) * (1 / 2 : ℝ) ^ (9 * s + 11) :=
          Finset.sum_le_sum fun a ha ↦ by
            rw [Finset.mem_range] at ha
            have hb := failSmall_ab_le hM (a := a) (b := s - a) (by omega) (by omega)
            rwa [show a + (s - a) = s by omega] at hb
      _ = _ := by simp [Finset.sum_const]; ring
  have hsum_le : ∑ s ∈ Finset.Icc 1 K, (s + 1 : ℝ) * (1 / 2 : ℝ) ^ (9 * s + 11) < 1 / 16 := by
    have h1 : ∑ s ∈ Finset.Icc 1 K, (s + 1 : ℝ) * (1 / 2 : ℝ) ^ (9 * s + 11) ≤
        (1 / 2 : ℝ) ^ 18 * ∑ s ∈ Finset.range (K + 1), (1 / 2 : ℝ) ^ s := by
      calc ∑ s ∈ Finset.Icc 1 K, (s + 1 : ℝ) * (1 / 2 : ℝ) ^ (9 * s + 11)
          ≤ ∑ s ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ 18 * (1 / 2 : ℝ) ^ s :=
            Finset.sum_le_sum fun s hs ↦ by
              have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
              calc (s + 1 : ℝ) * (1 / 2 : ℝ) ^ (9 * s + 11)
                  ≤ (2 : ℝ) ^ s * (1 / 2 : ℝ) ^ (2 * s + 18) := mul_le_mul
                    (by exact_mod_cast nat_add_one_le_two_pow s)
                    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
                    (by positivity) (by positivity)
                _ = (1 / 2 : ℝ) ^ 18 * (1 / 2 : ℝ) ^ s * ((2 : ℝ) ^ s * (1 / 2 : ℝ) ^ s) := by
                    rw [show 2 * s + 18 = 18 + s + s by omega, pow_add, pow_add]; ring
                _ = (1 / 2 : ℝ) ^ 18 * (1 / 2 : ℝ) ^ s := by rw [← mul_pow]; norm_num
        _ = (1 / 2 : ℝ) ^ 18 * ∑ s ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ s := (Finset.mul_sum _ _ _).symm
        _ ≤ (1 / 2 : ℝ) ^ 18 * ∑ s ∈ Finset.range (K + 1), (1 / 2 : ℝ) ^ s :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
              (fun s hs ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hs; omega))
              (fun _ _ _ ↦ by positivity)) (by positivity)
    have hgeom : ∑ s ∈ Finset.range (K + 1), (1 / 2 : ℝ) ^ s < 2 := by
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (K + 1) := by positivity
      linarith [show ((1 / 2 : ℝ) ^ (K + 1) - 1) / (1 / 2 - 1) =
        2 - 2 * (1 / 2 : ℝ) ^ (K + 1) by ring]
    exact h1.trans_lt ((mul_lt_mul_of_pos_left hgeom (by positivity)).trans_le (by norm_num))
  exact_mod_cast (show (16 : ℝ) * (#(failSmallSet M) : ℝ) < (Fintype.card (PermTuple M) : ℝ) by
    nlinarith [mul_lt_mul_of_pos_left hsum_le
      (by exact_mod_cast card_permTuple_pos (M := M) : (0 : ℝ) < Fintype.card (PermTuple M))])

private def failLargeSet (M : ℕ) : Finset (PermTuple M) :=
  Finset.univ.filter fun π ↦
    ∃ A B : Finset (Fin M), M / 2048 < #A + #B ∧ #A + #B ≤ M ∧
      10 * #(multiCut π A B) < 9 * (#A + #B)

private def failLargeHalfSet (M : ℕ) : Finset (PermTuple M) :=
  Finset.univ.filter fun π ↦
    ∃ A B : Finset (Fin M), M / 2048 < #A + #B ∧ #A + #B ≤ M ∧ #A ≤ #B ∧
      9 * #B < 11 * #A ∧ 19 * #A ≤ #(multiEdgesIn π A B)

private lemma failLargeSet_subset_union_inv (M : ℕ) :
    failLargeSet M ⊆ failLargeHalfSet M ∪
      (failLargeHalfSet M).image (fun π : PermTuple M ↦ fun j ↦ (π j)⁻¹) := by
  intro π hπ; obtain ⟨A, B, hs1, hs2, hcut⟩ := (Finset.mem_filter.mp hπ).2
  have hdet := card_multiCut_add_two_mul_card_multiEdgesIn π A B
  by_cases hAB : #A ≤ #B
  · have hleA : #(multiEdgesIn π A B) ≤ 20 * #A :=
      (Finset.card_le_card fun ⟨_, u⟩ hju ↦ Finset.mem_product.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hju).2.1⟩).trans_eq (by simp)
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, A, B, hs1, hs2, hAB, by omega, by omega⟩)
  · have hleB : #(multiEdgesIn π A B) ≤ 20 * #B :=
      (Finset.card_le_card fun ju hju ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hju).2.2⟩).trans_eq
        (card_filter_permTuple_snd_mem π B)
    let π' : PermTuple M := fun j ↦ (π j)⁻¹
    have hed' : #(multiEdgesIn π' B A) = #(multiEdgesIn π A B) := Finset.card_bij
      (fun ju _ ↦ (ju.1, (π ju.1)⁻¹ ju.2))
      (fun ⟨j, v⟩ hv ↦ by
        simp only [multiEdgesIn, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        exact ⟨hv.2, by simpa [π'] using hv.1⟩)
      (fun ⟨j₁, _⟩ _ ⟨_, _⟩ _ hEq ↦ by
        cases (Prod.ext_iff.mp hEq).1
        exact Prod.ext rfl ((π j₁)⁻¹.injective (Prod.ext_iff.mp hEq).2))
      (fun ⟨j, u⟩ hu ↦ by
        simp only [multiEdgesIn, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        exact ⟨⟨j, π j u⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.2,
          by simpa [π'] using hu.1⟩, by simp⟩)
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨π', Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, B, A, by omega, by omega, by omega, by omega, by omega⟩,
      by ext j u; simp [π']⟩)

private lemma failLarge_ab_le {M a b : ℕ} (ha1 : 1 ≤ a) (hab : a ≤ b) (hbal : 9 * b < 11 * a)
    (hMsum : a + b ≤ M) :
    (#(Finset.univ.filter fun π : PermTuple M ↦
        ∃ A B : Finset (Fin M), #A = a ∧ #B = b ∧ 19 * a ≤ #(multiEdgesIn π A B)) : ℝ) ≤
      (Fintype.card (PermTuple M) : ℝ) * (1 / 7 : ℝ) ^ a := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (ha1.trans hab)
  have hMa : (M.choose a : ℝ) ≤ (11 / 3 * ((M : ℝ) / (b : ℝ))) ^ a := by
    refine (nat_choose_le_three_mul_div_pow (n := M) (k := a) ha1).trans
      (pow_le_pow_left₀ (by positivity) ?_ a)
    have hbalR : (9 : ℝ) * (b : ℝ) ≤ 11 * (a : ℝ) := by exact_mod_cast hbal.le
    rw [div_le_iff₀ hapos, show 3 * (M : ℝ) = ((M : ℝ) / (b : ℝ)) * (3 * (b : ℝ)) by
      field_simp [ne_of_gt hbpos]]
    nlinarith [div_nonneg (Nat.cast_nonneg M) hbpos.le]
  have hMb : (M.choose b : ℝ) ≤ (9 * ((M : ℝ) / (b : ℝ)) ^ 2) ^ a := by
    have hge1 : (1 : ℝ) ≤ 3 * (M : ℝ) / (b : ℝ) := by
      rw [le_div_iff₀ hbpos]; have : (b : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : b ≤ M)
      linarith
    refine (nat_choose_le_three_mul_div_pow (n := M) (k := b) (ha1.trans hab)).trans
      ((pow_le_pow_right₀ hge1 (by omega : b ≤ 2 * a)).trans_eq (by rw [pow_mul]; ring))
  have h20a : ((20 * a).choose (19 * a) : ℝ) ≤ 60 ^ a := by
    rw [← Nat.choose_symm (by omega : 19 * a ≤ 20 * a), show 20 * a - 19 * a = a by omega]
    refine (nat_choose_le_three_mul_div_pow (n := 20 * a) (k := a) ha1).trans_eq ?_
    congr 1; push_cast; field_simp [ne_of_gt hapos]; norm_num
  have hbase : 1980 * ((b : ℝ) / (M : ℝ)) ^ 16 ≤ 1 / 7 := by
    have hx : (b : ℝ) / (M : ℝ) ≤ 11 / 20 := by
      rw [div_le_iff₀ hMpos]
      have : (20 : ℝ) * (b : ℝ) ≤ 11 * (M : ℝ) := by exact_mod_cast (by omega : 20 * b ≤ 11 * M)
      linarith
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx 16)
      (by norm_num)).trans (by norm_num)
  have hprod : (M.choose a : ℝ) * (M.choose b : ℝ) * ((20 * a).choose (19 * a) : ℝ) *
      ((b : ℝ) / (M : ℝ)) ^ (19 * a) ≤ (1 / 7 : ℝ) ^ a := by
    calc (M.choose a : ℝ) * (M.choose b : ℝ) * ((20 * a).choose (19 * a) : ℝ) *
          ((b : ℝ) / (M : ℝ)) ^ (19 * a)
        ≤ (11 / 3 * ((M : ℝ) / (b : ℝ))) ^ a * (9 * ((M : ℝ) / (b : ℝ)) ^ 2) ^ a *
            60 ^ a * (((b : ℝ) / (M : ℝ)) ^ 19) ^ a := by
          rw [← pow_mul]
          exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul hMa hMb (by positivity)
            (by positivity)) h20a (by positivity) (by positivity)) (by positivity)
      _ = (1980 * ((b : ℝ) / (M : ℝ)) ^ 16) ^ a := by
          rw [← mul_pow, ← mul_pow, ← mul_pow]
          congr 1; field_simp [ne_of_gt hbpos, ne_of_gt hMpos]; ring
      _ ≤ (1 / 7 : ℝ) ^ a := pow_le_pow_left₀ (by positivity) hbase a
  refine le_of_mul_le_mul_right
    ((card_exists_ab_multiEdgesIn_le (M := M) (a := a) (b := b) (r := 19 * a)).trans ?_)
    (pow_pos hMpos (19 * a))
  calc (M.choose a : ℝ) * (M.choose b : ℝ) * ((20 * a).choose (19 * a) : ℝ) *
        (b : ℝ) ^ (19 * a) * (Fintype.card (PermTuple M) : ℝ)
      = ((M.choose a : ℝ) * (M.choose b : ℝ) * ((20 * a).choose (19 * a) : ℝ) *
          ((b : ℝ) / (M : ℝ)) ^ (19 * a)) *
          ((Fintype.card (PermTuple M) : ℝ) * (M : ℝ) ^ (19 * a)) := by
        rw [div_pow]; field_simp [ne_of_gt hMpos]
    _ ≤ (1 / 7 : ℝ) ^ a * ((Fintype.card (PermTuple M) : ℝ) * (M : ℝ) ^ (19 * a)) :=
        mul_le_mul_of_nonneg_right hprod (by positivity)
    _ = _ := by ring

private lemma sixteen_mul_card_failLargeSet_lt {M : ℕ} (hM : 2 ^ 14 ≤ M) :
    16 * #(failLargeSet M) < Fintype.card (PermTuple M) := by
  have hcover : failLargeHalfSet M ⊆
      (Finset.Icc 5 M).biUnion fun a ↦
        ((Finset.Icc a (2 * a)).filter fun b ↦ a + b ≤ M ∧ 9 * b < 11 * a).biUnion fun b ↦
          Finset.univ.filter fun π : PermTuple M ↦
            ∃ A B : Finset (Fin M), #A = a ∧ #B = b ∧ 19 * a ≤ #(multiEdgesIn π A B) :=
    fun π hπ ↦ by
      obtain ⟨A, B, hs1, hs2, hAB, hbal, hed⟩ := (Finset.mem_filter.mp hπ).2
      have hMdiv : 8 ≤ M / 2048 := by omega
      exact Finset.mem_biUnion.mpr ⟨#A, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        Finset.mem_biUnion.mpr ⟨#B, Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hAB, by omega⟩, hs2, hbal⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, A, B, rfl, rfl, hed⟩⟩⟩
  have hhalf_le : (#(failLargeHalfSet M) : ℝ) ≤
      (Fintype.card (PermTuple M) : ℝ) * ∑ a ∈ Finset.Icc 5 M, (2 / 7 : ℝ) ^ a := by
    have hcard_le := (Finset.card_le_card hcover).trans
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le))
    have hcast : (#(failLargeHalfSet M) : ℝ) ≤ ∑ a ∈ Finset.Icc 5 M,
        ∑ b ∈ (Finset.Icc a (2 * a)).filter fun b ↦ a + b ≤ M ∧ 9 * b < 11 * a,
          (#(Finset.univ.filter fun π : PermTuple M ↦
            ∃ A B : Finset (Fin M), #A = a ∧ #B = b ∧ 19 * a ≤ #(multiEdgesIn π A B)) : ℝ) :=
      by exact_mod_cast hcard_le
    refine hcast.trans ?_; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun a ha ↦ ?_
    have ha1 : 1 ≤ a := by rw [Finset.mem_Icc] at ha; omega
    have hinner := Finset.sum_le_sum (s := (Finset.Icc a (2 * a)).filter fun b ↦
        a + b ≤ M ∧ 9 * b < 11 * a)
      fun b hb ↦ by
        obtain ⟨hbI, hsumM, hbal⟩ := Finset.mem_filter.mp hb
        exact failLarge_ab_le ha1 (Finset.mem_Icc.mp hbI).1 hbal hsumM
    have hfc : (#((Finset.Icc a (2 * a)).filter fun b ↦ a + b ≤ M ∧ 9 * b < 11 * a) : ℝ) ≤
        (2 : ℝ) ^ a := by
      have h1 : #((Finset.Icc a (2 * a)).filter fun b ↦ a + b ≤ M ∧ 9 * b < 11 * a) ≤ a + 1 :=
        (Finset.card_filter_le _ _).trans_eq (by rw [Nat.card_Icc]; omega)
      exact_mod_cast h1.trans (nat_add_one_le_two_pow a)
    refine hinner.trans ?_; rw [Finset.sum_const, nsmul_eq_mul]
    calc _ ≤ (2 : ℝ) ^ a * ((Fintype.card (PermTuple M) : ℝ) * (1 / 7 : ℝ) ^ a) :=
          mul_le_mul_of_nonneg_right hfc (by positivity)
      _ = (Fintype.card (PermTuple M) : ℝ) * (2 / 7 : ℝ) ^ a := by
          rw [show (2 / 7 : ℝ) = 2 * (1 / 7) by ring, mul_pow]; ring
  have hsum_lt : ∑ a ∈ Finset.Icc 5 M, (2 / 7 : ℝ) ^ a < 1 / 32 := by
    have hsubIcc : Finset.Icc 5 M ⊆ (Finset.range (M + 1)).image (· + 5) := fun a ha ↦ by
      rw [Finset.mem_Icc] at ha
      exact Finset.mem_image.mpr ⟨a - 5, Finset.mem_range.mpr (by omega), by omega⟩
    have h1 : ∑ a ∈ Finset.Icc 5 M, (2 / 7 : ℝ) ^ a ≤
        (2 / 7 : ℝ) ^ 5 * ∑ k ∈ Finset.range (M + 1), (2 / 7 : ℝ) ^ k := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsubIcc fun _ _ _ ↦ by positivity).trans ?_
      rw [Finset.sum_image (fun _ _ _ _ h ↦ by omega), Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦ le_of_eq (by rw [add_comm k 5, pow_add])
    have hgeom : ∑ k ∈ Finset.range (M + 1), (2 / 7 : ℝ) ^ k < 7 / 5 := by
      rw [geom_sum_eq (by norm_num : (2 / 7 : ℝ) ≠ 1)]
      have hpos : (0 : ℝ) < (2 / 7 : ℝ) ^ (M + 1) := by positivity
      linarith [show ((2 / 7 : ℝ) ^ (M + 1) - 1) / (2 / 7 - 1) =
        7 / 5 - 7 / 5 * (2 / 7 : ℝ) ^ (M + 1) by ring]
    exact h1.trans_lt ((mul_lt_mul_of_pos_left hgeom (by positivity)).trans (by norm_num))
  have hfl_le : (#(failLargeSet M) : ℝ) ≤ 2 * (#(failLargeHalfSet M) : ℝ) := by
    have h1 := (Finset.card_le_card (failLargeSet_subset_union_inv M)).trans
      (Finset.card_union_le _ _)
    have h2 : #((failLargeHalfSet M).image fun π : PermTuple M ↦ fun j ↦ (π j)⁻¹) ≤
        #(failLargeHalfSet M) := Finset.card_image_le
    exact_mod_cast h1.trans (by omega)
  exact_mod_cast (show (16 : ℝ) * (#(failLargeSet M) : ℝ) < (Fintype.card (PermTuple M) : ℝ) by
    nlinarith [mul_lt_mul_of_pos_left hsum_lt
      (by exact_mod_cast card_permTuple_pos (M := M) : (0 : ℝ) < Fintype.card (PermTuple M))])

private lemma exists_good_permTuple (g M : ℕ) (hM : 2 ^ 14 ≤ M) (hMg : 2 * g ≤ M) :
    ∃ π : PermTuple M,
      #(badVerts π g) ≤ 4 * badVertsExpectedBound g ∧
        π ∉ failSmallSet M ∧ π ∉ failLargeSet M := by
  let E₁ := Finset.univ.filter fun π : PermTuple M ↦ 4 * badVertsExpectedBound g < #(badVerts π g)
  let E₂ := failSmallSet M; let E₃ := failLargeSet M
  have h1 : 4 * #E₁ < Fintype.card (PermTuple M) :=
    four_mul_card_badVerts_gt_lt (M := M) (g := g) (by omega) hMg
  have h2 : 16 * #E₂ < Fintype.card (PermTuple M) :=
    sixteen_mul_card_failSmallSet_lt (M := M) (by omega)
  have h3 : 16 * #E₃ < Fintype.card (PermTuple M) := sixteen_mul_card_failLargeSet_lt hM
  have hlt : #(E₁ ∪ E₂ ∪ E₃) < Fintype.card (PermTuple M) := by
    have := (Finset.card_union_le (E₁ ∪ E₂) E₃).trans
      (Nat.add_le_add_right (Finset.card_union_le E₁ E₂) _)
    omega
  obtain ⟨π, hπ⟩ : (Finset.univ \ (E₁ ∪ E₂ ∪ E₃)).Nonempty :=
    Finset.ne_empty_iff_nonempty.mp fun heq ↦ by
      have := congrArg Finset.card heq
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Finset.card_empty] at this
      omega
  rw [Finset.mem_sdiff] at hπ
  have hnot1 : π ∉ E₁ := fun h ↦ hπ.2 (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  simp only [E₁, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot1
  exact ⟨π, hnot1, fun h ↦ hπ.2 (Finset.mem_union_left _ (Finset.mem_union_right _ h)),
    fun h ↦ hπ.2 (Finset.mem_union_right _ h)⟩


/-! ### 5. 10-Core Pruning, Girth and Expansion Verification -/

private def leftPart {M : ℕ} (S : Finset (Fin M ⊕ Fin M)) : Finset (Fin M) :=
  Finset.univ.filter fun u ↦ Sum.inl u ∈ S

private def rightPart {M : ℕ} (S : Finset (Fin M ⊕ Fin M)) : Finset (Fin M) :=
  Finset.univ.filter fun v ↦ Sum.inr v ∈ S

private lemma card_leftPart_add_card_rightPart {M : ℕ} (S : Finset (Fin M ⊕ Fin M)) :
    #(leftPart S) + #(rightPart S) = #S := by
  have hpart : S = (leftPart S).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      (rightPart S).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext x; cases x <;> simp [leftPart, rightPart]
  have hdisj : Disjoint ((leftPart S).map ⟨Sum.inl, Sum.inl_injective⟩)
      ((rightPart S).map ⟨Sum.inr, Sum.inr_injective⟩) :=
    Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h1; obtain ⟨_, _, hEq⟩ := Finset.mem_map.mp h2
      cases hEq
  conv_rhs => rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

private lemma card_multiEdgesIn_insert_ge {M : ℕ} (π : PermTuple M)
    [DecidableRel (baseGraph π).Adj] (D : Finset (Fin M ⊕ Fin M)) {x : Fin M ⊕ Fin M}
    (hxD : x ∉ D) (hxpar : x ∉ parallelBadVerts π)
    (hlt : #((baseGraph π).neighborFinset x \ D) < 10) :
    #(multiEdgesIn π (leftPart D) (rightPart D)) + 11 ≤
      #(multiEdgesIn π (leftPart (insert x D)) (rightPart (insert x D))) := by
  have hinter : 11 ≤ #((baseGraph π).neighborFinset x ∩ D) := by
    have := card_neighborFinset_baseGraph_eq_twenty hxpar
    have := Finset.card_sdiff_add_card_inter ((baseGraph π).neighborFinset x) D; omega
  have hsub : multiEdgesIn π (leftPart D) (rightPart D) ⊆
      multiEdgesIn π (leftPart (insert x D)) (rightPart (insert x D)) := fun ju hju ↦ by
    simp only [multiEdgesIn, leftPart, rightPart, Finset.mem_filter, Finset.mem_univ,
      Finset.mem_insert, true_and] at hju ⊢
    exact ⟨Or.inr hju.1, Or.inr hju.2⟩
  cases x with
  | inl u =>
    let J := Finset.univ.filter fun j : Fin 20 ↦ π j u ∈ rightPart D
    let K := J.map ⟨fun j ↦ (j, u), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩
    have hN : (baseGraph π).neighborFinset (Sum.inl u) ∩ D ⊆
        J.image (fun j ↦ Sum.inr (π j u)) := fun y hy ↦ by
      obtain ⟨hyN, hyD⟩ := Finset.mem_inter.mp hy; rw [mem_neighborFinset] at hyN
      rcases y with _ | v
      · exact hyN.elim
      · obtain ⟨j, hj⟩ := hyN
        exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa [rightPart, hj] using hyD⟩, by simp [hj]⟩
    have hK : 11 ≤ #K := by
      simpa [K] using hinter.trans ((Finset.card_le_card hN).trans Finset.card_image_le)
    have hK_sub : K ⊆
        multiEdgesIn π (leftPart (insert (Sum.inl u) D)) (rightPart (insert (Sum.inl u) D)) :=
      fun ju hju ↦ by
        obtain ⟨j, hj, hjEq⟩ := Finset.mem_map.mp hju
        change (j, u) = ju at hjEq; subst hjEq; have hjR := (Finset.mem_filter.mp hj).2
        simp only [multiEdgesIn, leftPart, rightPart, Finset.mem_filter, Finset.mem_univ,
          Finset.mem_insert, true_and] at hjR ⊢
        exact ⟨Or.inl trivial, Or.inr hjR⟩
    have hK_disj : Disjoint K (multiEdgesIn π (leftPart D) (rightPart D)) :=
      Finset.disjoint_left.mpr fun ju h1 h2 ↦ by
        obtain ⟨j, _, hjEq⟩ := Finset.mem_map.mp h1; change (j, u) = ju at hjEq; subst hjEq
        exact hxD (by simpa [leftPart] using (Finset.mem_filter.mp h2).2.1)
    have hU := (Finset.card_union_of_disjoint hK_disj).symm.trans_le
      (Finset.card_le_card (Finset.union_subset hK_sub hsub))
    omega
  | inr v =>
    let J := Finset.univ.filter fun j : Fin 20 ↦ (π j)⁻¹ v ∈ leftPart D
    let K := J.map ⟨fun j ↦ (j, (π j)⁻¹ v), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩
    have hN : (baseGraph π).neighborFinset (Sum.inr v) ∩ D ⊆
        J.image (fun j ↦ Sum.inl ((π j)⁻¹ v)) := fun y hy ↦ by
      obtain ⟨hyN, hyD⟩ := Finset.mem_inter.mp hy; rw [mem_neighborFinset] at hyN
      rcases y with u | _
      · obtain ⟨j, hj⟩ := hyN
        exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa [leftPart, ← hj, Equiv.Perm.inv_def] using hyD⟩, by simp [← hj]⟩
      · exact hyN.elim
    have hK : 11 ≤ #K := by
      simpa [K] using hinter.trans ((Finset.card_le_card hN).trans Finset.card_image_le)
    have hK_sub : K ⊆
        multiEdgesIn π (leftPart (insert (Sum.inr v) D)) (rightPart (insert (Sum.inr v) D)) :=
      fun ju hju ↦ by
        obtain ⟨j, hj, hjEq⟩ := Finset.mem_map.mp hju
        change (j, (π j)⁻¹ v) = ju at hjEq; subst hjEq; have hjL := (Finset.mem_filter.mp hj).2
        simp only [multiEdgesIn, leftPart, rightPart, Finset.mem_filter, Finset.mem_univ,
          Finset.mem_insert, true_and] at hjL ⊢
        exact ⟨Or.inr hjL, Or.inl (by simp)⟩
    have hK_disj : Disjoint K (multiEdgesIn π (leftPart D) (rightPart D)) :=
      Finset.disjoint_left.mpr fun ju h1 h2 ↦ by
        obtain ⟨j, _, hjEq⟩ := Finset.mem_map.mp h1; change (j, (π j)⁻¹ v) = ju at hjEq; subst hjEq
        exact hxD (by simpa [rightPart, Equiv.Perm.inv_def] using (Finset.mem_filter.mp h2).2.2)
    have hU := (Finset.card_union_of_disjoint hK_disj).symm.trans_le
      (Finset.card_le_card (Finset.union_subset hK_sub hsub))
    omega

private lemma exists_pruned_core {M g : ℕ} (π : PermTuple M) [DecidableRel (baseGraph π).Adj]
    (hbad : #(badVerts π g) ≤ 4 * badVertsExpectedBound g) (hsmall : π ∉ failSmallSet M)
    (hBM : 8 * badVertsExpectedBound g + 1 ≤ M / 2048) :
    ∃ D : Finset (Fin M ⊕ Fin M), badVerts π g ⊆ D ∧ #D ≤ 8 * badVertsExpectedBound g ∧
      ∀ x ∉ D, 10 ≤ #((baseGraph π).neighborFinset x \ D) := by
  let ℱ := (Finset.univ : Finset (Finset (Fin M ⊕ Fin M))).filter fun D ↦
    badVerts π g ⊆ D ∧ #D ≤ 8 * badVertsExpectedBound g ∧
      11 * (#D - #(badVerts π g)) ≤ #(multiEdgesIn π (leftPart D) (rightPart D))
  obtain ⟨D, hDℱ, hDmax⟩ := Finset.exists_max_image ℱ Finset.card
    ⟨badVerts π g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subset.rfl, by omega, by simp⟩⟩
  obtain ⟨hDsub, hDcard, hDinv⟩ := (Finset.mem_filter.mp hDℱ).2
  refine ⟨D, hDsub, hDcard, fun x hxD ↦ ?_⟩; by_contra hlt; rw [not_le] at hlt
  have hcardD' := Finset.card_insert_of_notMem hxD
  have hbad_le := Finset.card_le_card hDsub
  have hed' : 11 * (#(insert x D) - #(badVerts π g)) ≤
      #(multiEdgesIn π (leftPart (insert x D)) (rightPart (insert x D))) := by
    have hstep := card_multiEdgesIn_insert_ge π D hxD
      (fun h ↦ hxD (hDsub (Finset.mem_union_left _ h))) hlt
    rw [hcardD', show #D + 1 - #(badVerts π g) = (#D - #(badVerts π g)) + 1 by omega, mul_add]
    omega
  have hnot_fail : #(multiEdgesIn π (leftPart (insert x D)) (rightPart (insert x D))) ≤
      4 * #(insert x D) := by
    by_contra hgt; apply hsmall; refine Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, leftPart (insert x D), rightPart (insert x D), ?_⟩
    rw [card_leftPart_add_card_rightPart]; exact ⟨by omega, by omega, by omega⟩
  have hle := hDmax (insert x D) (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hDsub.trans (Finset.subset_insert x D), by omega, hed'⟩)
  omega

private def inducedCoreGraph {M : ℕ} (π : PermTuple M) (D : Finset (Fin M ⊕ Fin M)) :
    SimpleGraph {x : Fin M ⊕ Fin M // x ∉ D} :=
  (baseGraph π).induce {x : Fin M ⊕ Fin M | x ∉ D}

private lemma inducedCoreGraph_degree_bounds {M : ℕ} {π : PermTuple M}
    {D : Finset (Fin M ⊕ Fin M)} [DecidableRel (baseGraph π).Adj]
    (hdeg : ∀ x ∉ D, 10 ≤ #((baseGraph π).neighborFinset x \ D))
    [DecidableRel (inducedCoreGraph π D).Adj] (v : {x : Fin M ⊕ Fin M // x ∉ D}) :
    10 ≤ (inducedCoreGraph π D).degree v ∧ (inducedCoreGraph π D).degree v ≤ 20 := by
  have hbij : #((inducedCoreGraph π D).neighborFinset v) =
      #((baseGraph π).neighborFinset v.val \ D) := Finset.card_bij (fun w _ ↦ w.val)
    (fun w hw ↦ Finset.mem_sdiff.mpr ⟨(mem_neighborFinset (baseGraph π) v.val w.val).mpr
      ((mem_neighborFinset (inducedCoreGraph π D) v w).mp hw), w.property⟩)
    (fun _ _ _ _ hEq ↦ Subtype.ext hEq)
    (fun y hy ↦ ⟨⟨y, (Finset.mem_sdiff.mp hy).2⟩,
      (mem_neighborFinset (inducedCoreGraph π D) v ⟨y, (Finset.mem_sdiff.mp hy).2⟩).mpr
        ((mem_neighborFinset (baseGraph π) v.val y).mp (Finset.mem_sdiff.mp hy).1), rfl⟩)
  rw [← card_neighborFinset_eq_degree, hbij]
  exact ⟨hdeg v.val v.property, (Finset.card_le_card Finset.sdiff_subset).trans
    (by rw [card_neighborFinset_eq_degree]; exact baseGraph_degree_le π v.val)⟩

private lemma inducedCoreGraph_egirth_gt {M g : ℕ} {π : PermTuple M}
    {D : Finset (Fin M ⊕ Fin M)} (hsub : badVerts π g ⊆ D) :
    (g : ℕ∞) < (inducedCoreGraph π D).egirth := by
  have hsucc : ((g + 1 : ℕ) : ℕ∞) ≤ (inducedCoreGraph π D).egirth := by
    rw [SimpleGraph.le_egirth]; intro x p hp; rw [Nat.cast_le]; by_contra hlt
    have hpg : p.length ≤ g := by omega
    have hp3 : 3 ≤ p.length := hp.three_le_length
    let x₀ : {z : Fin M ⊕ Fin M // z ∉ D} := match x.val with | Sum.inl _ => x | Sum.inr _ => p.snd
    have hx₀_supp : x₀ ∈ p.support := by rcases hx : x.val with u | v <;> simp [x₀, hx]
    let c := p.rotate x₀ hx₀_supp; have hc_cyc : c.IsCycle := (Walk.isCycle_rotate hx₀_supp).mpr hp
    let q : (baseGraph π).Walk x₀.val x₀.val := c.map ⟨Subtype.val, fun h ↦ h⟩
    have hq_len : q.length = p.length := by simp [q, c]
    have hx₀_inl : ∃ u₀ : Fin M, x₀.val = Sum.inl u₀ := by
      rcases hx : x.val with u | v
      · exact ⟨u, by simp [x₀, hx]⟩
      · have hadj : (baseGraph π).Adj (Sum.inr v) p.snd.val := hx ▸ p.adj_snd hp.not_nil
        cases h2 : p.snd.val with
        | inl u => exact ⟨u, by simp [x₀, hx, h2]⟩ | inr _ => rw [h2] at hadj; exact hadj.elim
    obtain ⟨u₀, hu₀⟩ := hx₀_inl
    have hparity : ∀ n ≤ q.length,
        (n % 2 = 0 → ∃ u, q.getVert n = Sum.inl u) ∧
        (n % 2 = 1 → ∃ v, q.getVert n = Sum.inr v) := fun n hn ↦ by
      induction n with
      | zero => simp [hu₀]
      | succ n ih =>
        obtain ⟨heven, hodd⟩ := ih (Nat.le_of_succ_le hn)
        have hadj := q.adj_getVert_succ (by omega : n < q.length); constructor
        · intro _; obtain ⟨v, hv⟩ := hodd (by omega); rw [hv] at hadj
          cases hnext : q.getVert (n + 1) with
          | inl u => exact ⟨u, rfl⟩ | inr _ => rw [hnext] at hadj; exact hadj.elim
        · intro _; obtain ⟨u, hu⟩ := heven (by omega); rw [hu] at hadj
          cases hnext : q.getVert (n + 1) with
          | inl _ => rw [hnext] at hadj; exact hadj.elim | inr v => exact ⟨v, rfl⟩
    have hq_even : q.length % 2 = 0 := by
      by_contra hne; obtain ⟨v, hv⟩ := (hparity q.length le_rfl).2 (by omega)
      rw [Walk.getVert_length, hu₀] at hv; cases hv
    let k := q.length / 2; have hk2 : 2 ≤ k := by omega
    let u : Fin k → Fin M := fun i ↦ match q.getVert (2 * i.val) with | Sum.inl u => u | _ => u₀
    let v : Fin k → Fin M := fun i ↦ match q.getVert (2 * i.val + 1) with | Sum.inr v => v | _ => u₀
    have hu_eq : ∀ i : Fin k, q.getVert (2 * i.val) = Sum.inl (u i) := fun i ↦ by
      obtain ⟨w, hw⟩ := (hparity (2 * i.val) (by omega)).1 (by omega); simp [u, hw]
    have hv_eq : ∀ i : Fin k, q.getVert (2 * i.val + 1) = Sum.inr (v i) := fun i ↦ by
      obtain ⟨w, hw⟩ := (hparity (2 * i.val + 1) (by omega)).2 (by omega); simp [v, hw]
    have hq_inj : Set.InjOn q.getVert (Set.Iio q.length) := fun i₁ hi₁ i₂ hi₂ hEq ↦ by
      dsimp only [q] at hEq; rw [Walk.getVert_map, Walk.getVert_map] at hEq
      exact hc_cyc.getVert_injOn' (by simpa [q] using hi₁) (by simpa [q] using hi₂)
        (Subtype.val_injective hEq)
    have hu_inj : u.Injective := fun i₁ i₂ hEq ↦ Fin.ext (by
      have := hq_inj (by change 2 * i₁.val < q.length; omega)
        (by change 2 * i₂.val < q.length; omega) (by rw [hu_eq i₁, hu_eq i₂, hEq]); omega)
    have hv_inj : v.Injective := fun i₁ i₂ hEq ↦ Fin.ext (by
      have := hq_inj (by change 2 * i₁.val + 1 < q.length; omega)
        (by change 2 * i₂.val + 1 < q.length; omega) (by rw [hv_eq i₁, hv_eq i₂, hEq]); omega)
    have hadj_even : ∀ i : Fin k, ∃ j₀ : Fin 20, π j₀ (u i) = v i := fun i ↦ by
      have hadj := q.adj_getVert_succ (by omega : 2 * i.val < q.length)
      rwa [hu_eq i, hv_eq i] at hadj
    have hadj_odd : ∀ i : Fin k,
        ∃ j₁ : Fin 20, π j₁ (u ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) = v i := fun i ↦ by
      have hadj := q.adj_getVert_succ (by omega : 2 * i.val + 1 < q.length)
      have hnext : q.getVert (2 * i.val + 1 + 1) =
          Sum.inl (u ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) := by
        by_cases hlast : i.val + 1 = k
        · rw [show 2 * i.val + 1 + 1 = q.length by omega, Walk.getVert_length]
          simpa [show (i.val + 1) % k = 0 by rw [hlast, Nat.mod_self]] using
            (by simpa [mul_zero, Walk.getVert_zero] using hu_eq ⟨0, by omega⟩)
        · have hlt_k : i.val + 1 < k := by omega
          simpa [Nat.mod_eq_of_lt hlt_k, show 2 * i.val + 1 + 1 = 2 * (i.val + 1) by omega] using
            hu_eq ⟨i.val + 1, hlt_k⟩
      rwa [hv_eq i, hnext] at hadj
    let j : Fin (2 * k) → Fin 20 := fun m ↦ if m.val % 2 = 0 then
      (hadj_even ⟨m.val / 2, by omega⟩).choose else (hadj_odd ⟨m.val / 2, by omega⟩).choose
    have halt : IsAltCycleTuple π u v j := ⟨fun _ _ e ↦ hu_inj e, fun _ _ e ↦ hv_inj e, fun i ↦
      ⟨by simpa [j, show (2 * i.val) % 2 = 0 by omega, show (2 * i.val) / 2 = i.val by omega] using
          (hadj_even i).choose_spec,
       by simpa [j, show (2 * i.val + 1) % 2 = 1 by omega, show (2 * i.val + 1) / 2 =
           i.val by omega]
          using (hadj_odd i).choose_spec⟩⟩
    have hin_bad : Sum.inl (u ⟨0, by omega⟩) ∈ cycleBadVerts π g := Finset.mem_biUnion.mpr
      ⟨k, Finset.mem_Icc.mpr ⟨hk2, by omega⟩, Finset.mem_biUnion.mpr
        ⟨(u, v, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, halt⟩,
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩⟩
    exact x₀.property (hsub (Finset.mem_union_right _
      ((by simpa [q] using (hu_eq ⟨0, by omega⟩).symm : Sum.inl (u ⟨0, by omega⟩) = x₀.val) ▸
        hin_bad)))
  exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self g) hsucc

private lemma inducedCoreGraph_isEdgeExpander {M g : ℕ} {π : PermTuple M}
    {D : Finset (Fin M ⊕ Fin M)} (hsub : badVerts π g ⊆ D)
    (hD : #D ≤ 8 * badVertsExpectedBound g) [DecidableRel (baseGraph π).Adj]
    (hdeg : ∀ x ∉ D, 10 ≤ #((baseGraph π).neighborFinset x \ D))
    (hsmall : π ∉ failSmallSet M) (hlarge : π ∉ failLargeSet M)
    (hML : 2048 * (400 * badVertsExpectedBound g + 1) ≤ M)
    [DecidableRel (inducedCoreGraph π D).Adj] :
    (inducedCoreGraph π D).IsEdgeExpander (1 / 2) := by
  intro S hSpos hShalf
  let V' := {x : Fin M ⊕ Fin M // x ∉ D}
  let S₀ : Finset (Fin M ⊕ Fin M) := S.map ⟨Subtype.val, Subtype.val_injective⟩
  let A := leftPart S₀; let B := rightPart S₀
  have hAB_card : #A + #B = #S := (card_leftPart_add_card_rightPart S₀).trans (Finset.card_map _)
  have hV'_card : Fintype.card V' + #D = 2 * M := by
    rw [Fintype.card_subtype_compl, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    have := Finset.card_le_univ D; rw [Fintype.card_sum, Fintype.card_fin] at this; omega
  have hSM : #S ≤ M := by dsimp only [V'] at hV'_card; omega
  by_cases hsmallS : #S ≤ M / 2048
  · let edgePairs := (A ×ˢ B).filter fun uv : Fin M × Fin M ↦ ∃ j : Fin 20, π j uv.1 = uv.2
    have hcard_ind : #((inducedCoreGraph π D).induce (S : Set V')).edgeFinset ≤ #edgePairs := by
      let f : Sym2 {x : V' // x ∈ S} ↪ Sym2 (Fin M ⊕ Fin M) :=
        ⟨Sym2.map fun x ↦ x.val.val, Sym2.map.injective fun _ _ h ↦ Subtype.ext (Subtype.ext h)⟩
      have hsub_img : ((inducedCoreGraph π D).induce (S : Set V')).edgeFinset.map f ⊆
          edgePairs.image (fun uv ↦ s(Sum.inl uv.1, Sum.inr uv.2)) := by
        intro p hp; obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hp
        induction e using Sym2.inductionOn with | _ x y =>
          rw [mem_edgeFinset] at he; have hadj : (baseGraph π).Adj x.val.val y.val.val := he
          have hxS : x.val.val ∈ S₀ := Finset.mem_map.mpr ⟨x.val, x.property, rfl⟩
          have hyS : y.val.val ∈ S₀ := Finset.mem_map.mpr ⟨y.val, y.property, rfl⟩
          cases hx : x.val.val <;> cases hy : y.val.val <;> rw [hx, hy] at hadj
          · exact hadj.elim
          · exact Finset.mem_image.mpr ⟨(_, _), Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx ▸ hxS⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy ▸ hyS⟩⟩, hadj⟩,
              by simp [f, hx, hy]⟩
          · exact Finset.mem_image.mpr ⟨(_, _), Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy ▸ hyS⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx ▸ hxS⟩⟩, hadj⟩,
              by simp [f, hx, hy, Sym2.eq_swap]⟩
          · exact hadj.elim
      rw [← Finset.card_map f]; exact (Finset.card_le_card hsub_img).trans Finset.card_image_le
    have hcard_ep : #edgePairs ≤ #(multiEdgesIn π A B) := by
      let pick : Fin M × Fin M → Fin 20 × Fin M := fun uv ↦
        if h : ∃ j : Fin 20, π j uv.1 = uv.2 then (h.choose, uv.1) else (0, uv.1)
      refine Finset.card_le_card_of_injOn pick (fun uv huv ↦ ?_) (fun uv₁ h₁ uv₂ h₂ hEq ↦ ?_)
      · obtain ⟨hAB, hex⟩ := Finset.mem_filter.mp huv; have hAB' := Finset.mem_product.mp hAB
        simp only [pick, hex, ↓reduceDIte]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAB'.1,
          by rw [hex.choose_spec]; exact hAB'.2⟩
      · have hm₁ := (Finset.mem_filter.mp h₁).2; have hm₂ := (Finset.mem_filter.mp h₂).2
        simp only [pick, hm₁, hm₂, ↓reduceDIte, Prod.mk.injEq] at hEq
        exact Prod.ext hEq.2 (by rw [← hm₁.choose_spec, hEq.1, hEq.2, hm₂.choose_spec])
    have hed_bound : #(multiEdgesIn π A B) ≤ 4 * #S := by
      by_contra hgt; apply hsmall
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, A, B, by omega, by omega, by omega⟩
    have hsum_deg := sum_degree_eq_two_mul_card_induce_add_card_edgeBoundaryFinset
      (inducedCoreGraph π D) S
    have h10S : 10 * #S ≤ ∑ v ∈ S, (inducedCoreGraph π D).degree v := by
      calc 10 * #S = ∑ _v ∈ S, 10 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ S, (inducedCoreGraph π D).degree v :=
            Finset.sum_le_sum fun v _ ↦ (inducedCoreGraph_degree_bounds hdeg v).1
    have hreal : (#S : ℝ) ≤ 2 * (#((inducedCoreGraph π D).edgeBoundaryFinset S) : ℝ) := by
      exact_mod_cast (by omega : #S ≤ 2 * #((inducedCoreGraph π D).edgeBoundaryFinset S))
    linarith
  · have hcut_mult : 9 * #S ≤ 10 * #(multiCut π A B) := by
      by_contra hlt; apply hlarge
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, A, B, by omega, by omega, by omega⟩
    let kill := (multiCut π A B).filter fun ju ↦ Sum.inl ju.2 ∈ D ∨ Sum.inr (π ju.1 ju.2) ∈ D
    let surv := (multiCut π A B).filter fun ju ↦ Sum.inl ju.2 ∉ D ∧ Sum.inr (π ju.1 ju.2) ∉ D
    have hsplit : #(multiCut π A B) ≤ #kill + #surv := by
      refine (Finset.card_le_card fun ju hju ↦ ?_).trans (Finset.card_union_le _ _)
      by_cases hc : Sum.inl ju.2 ∈ D ∨ Sum.inr (π ju.1 ju.2) ∈ D
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hju, hc⟩)
      · rw [not_or] at hc; exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hju, hc⟩)
    have hkill : #kill ≤ 20 * #D := by
      have hsub : kill ⊆ (Finset.univ.filter fun ju : Fin 20 × Fin M ↦ ju.2 ∈ leftPart D) ∪
          (Finset.univ.filter fun ju : Fin 20 × Fin M ↦ π ju.1 ju.2 ∈ rightPart D) := fun ju hju ↦
        (Finset.mem_filter.mp hju).2.elim
          (fun hL ↦ Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩⟩))
          (fun hR ↦ Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR⟩⟩))
      have hL : #(Finset.univ.filter fun ju : Fin 20 × Fin M ↦ ju.2 ∈ leftPart D) =
          20 * #(leftPart D) := by
        rw [show (Finset.univ.filter fun ju : Fin 20 × Fin M ↦ ju.2 ∈ leftPart D) =
            Finset.univ ×ˢ leftPart D by ext ⟨j, u⟩; simp,
          Finset.card_product, Finset.card_univ, Fintype.card_fin]
      calc #kill ≤ 20 * #(leftPart D) + 20 * #(rightPart D) := by
            simpa [hL, card_filter_permTuple_snd_mem] using
              (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        _ = 20 * #D := by rw [← mul_add, card_leftPart_add_card_rightPart]
    have hsurv : #surv ≤ #((inducedCoreGraph π D).edgeBoundaryFinset S) := by
      let emb : Sym2 V' ↪ Sym2 (Fin M ⊕ Fin M) :=
        ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
      rw [← Finset.card_map emb]
      refine Finset.card_le_card_of_injOn (fun ju ↦ s(Sum.inl ju.2, Sum.inr (π ju.1 ju.2)))
        (fun ju hju ↦ ?_) (fun ju₁ h₁ ju₂ h₂ hEq ↦ ?_)
      · obtain ⟨hcut, h1, h2⟩ := Finset.mem_filter.mp hju
        let x : V' := ⟨Sum.inl ju.2, h1⟩; let y : V' := ⟨Sum.inr (π ju.1 ju.2), h2⟩
        have hxS : x ∈ S ↔ ju.2 ∈ A := by
          simp only [A, leftPart, S₀, Finset.mem_filter, Finset.mem_univ, Finset.mem_map,
            Function.Embedding.coeFn_mk, true_and]
          exact ⟨fun h ↦ ⟨x, h, rfl⟩, fun ⟨w, hw, hEq⟩ ↦ (Subtype.ext hEq : w = x) ▸ hw⟩
        have hyS : y ∈ S ↔ π ju.1 ju.2 ∈ B := by
          simp only [B, rightPart, S₀, Finset.mem_filter, Finset.mem_univ, Finset.mem_map,
            Function.Embedding.coeFn_mk, true_and]
          exact ⟨fun h ↦ ⟨y, h, rfl⟩, fun ⟨w, hw, hEq⟩ ↦ (Subtype.ext hEq : w = y) ▸ hw⟩
        refine Finset.mem_map.mpr ⟨s(x, y), ?_, rfl⟩
        rw [sym2_mem_edgeBoundaryFinset_iff]; refine ⟨⟨ju.1, rfl⟩, ?_⟩
        rcases (Finset.mem_filter.mp hcut).2 with ⟨hL, hR⟩ | ⟨hL, hR⟩ <;>
          simp [hxS, hyS, hL, hR]
      · have hnotD : Sum.inl ju₁.2 ∉ parallelBadVerts π :=
          fun h ↦ (Finset.mem_filter.mp h₁).2.1 (hsub (Finset.mem_union_left _ h))
        rcases Sym2.eq_iff.mp hEq with ⟨hL, hR⟩ | ⟨hL, _⟩
        · have hu : ju₁.2 = ju₂.2 := Sum.inl.inj hL
          exact Prod.ext (inj_of_inl_notMem_parallelBadVerts hnotD
            (by simpa [hu] using Sum.inr.inj hR)) hu
        · cases hL
    have h4S : 200 * #D ≤ 4 * #S := by omega
    have hreal : (#S : ℝ) ≤ 2 * (#((inducedCoreGraph π D).edgeBoundaryFinset S) : ℝ) := by
      exact_mod_cast (by omega : #S ≤ 2 * #((inducedCoreGraph π D).edgeBoundaryFinset S))
    linarith

end Counting

/-! ### 6. Main Theorems and Non-Vacuity Witnesses -/

section MainTheorems

/-- For every target girth bound `g : ℕ` and vertex lower bound `N₀ : ℕ`, there exist a vertex
count `n ≥ N₀` and a finite simple graph `G : SimpleGraph (Fin n)` with `(g : ℕ∞) < G.egirth`,
every vertex degree between `10` and `20`, and `G.IsEdgeExpander (1 / 2)`. -/
theorem exists_highGirth_isEdgeExpander (g N₀ : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      N₀ ≤ n ∧ (g : ℕ∞) < G.egirth ∧
        (∀ [DecidableRel G.Adj] (v : Fin n), 10 ≤ G.degree v ∧ G.degree v ≤ 20) ∧
        (∀ [DecidableRel G.Adj], G.IsEdgeExpander (1 / 2)) := by
  classical
  let B := badVertsExpectedBound g
  let M := max (max (2 ^ 14) (2 * g)) (max (N₀ + 8 * B) (2048 * (400 * B + 1)))
  obtain ⟨π, hbad, hsmall, hlarge⟩ := exists_good_permTuple g M
    (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hBM : 8 * B + 1 ≤ M / 2048 := by
    have : 2048 * (400 * B + 1) ≤ M := le_trans (le_max_right _ _) (le_max_right _ _); omega
  obtain ⟨D, hDsub, hDcard, hdeg⟩ := exists_pruned_core π hbad hsmall hBM
  let V' := {x : Fin M ⊕ Fin M // x ∉ D}; let G' := inducedCoreGraph π D; let n := Fintype.card V'
  have hN₀ : N₀ ≤ n := by
    have hV' : n + #D = 2 * M := by
      dsimp [n, V']
      rw [Fintype.card_subtype_compl, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
      have := Finset.card_le_univ D; rw [Fintype.card_sum, Fintype.card_fin] at this; omega
    have hM1 : N₀ + 8 * B ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
    omega
  let G := G'.overFin (rfl : Fintype.card V' = n)
  let φ := G'.overFinIso (rfl : Fintype.card V' = n)
  refine ⟨n, G, hN₀, by rw [← φ.egirth_eq]; exact inducedCoreGraph_egirth_gt hDsub,
    @fun inst v ↦ by
      rw [← φ.apply_symm_apply v, φ.degree_eq]
      exact inducedCoreGraph_degree_bounds hdeg (φ.symm v),
    @fun inst ↦ φ.isEdgeExpander (inducedCoreGraph_isEdgeExpander hDsub hDcard hdeg hsmall hlarge
      (le_trans (le_max_right _ _) (le_max_right _ _)))⟩

/-- Natural-number girth corollary of `SimpleGraph.exists_highGirth_isEdgeExpander`: there exist
`n ≥ N₀` and `G : SimpleGraph (Fin n)` with `0 < G.girth`, `g < G.girth`, `10 ≤ G.degree v ≤ 20`,
and `G.IsEdgeExpander (1 / 2)`. -/
theorem exists_girth_gt_isEdgeExpander (g N₀ : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      N₀ ≤ n ∧ 0 < G.girth ∧ g < G.girth ∧
        (∀ [DecidableRel G.Adj] (v : Fin n), 10 ≤ G.degree v ∧ G.degree v ≤ 20) ∧
        (∀ [DecidableRel G.Adj], G.IsEdgeExpander (1 / 2)) := by
  classical
  obtain ⟨n, G, hN₀, heg, hdeg, hexp⟩ := exists_highGirth_isEdgeExpander g (max N₀ 1)
  have h1 : 1 ≤ n := le_trans (le_max_right N₀ 1) hN₀
  have : Nonempty (Fin n) := ⟨⟨0, h1⟩⟩
  have hnotAcyc : ¬ G.IsAcyclic := fun hac ↦ by
    have hac_card := hac.ncard_edgeSet_add_one_le_card
    have hsum : 10 * n ≤ 2 * #G.edgeFinset := by
      rw [← sum_degrees_eq_twice_card_edges]
      calc 10 * n = ∑ _v : Fin n, 10 := by simp; ring
        _ ≤ ∑ v : Fin n, G.degree v := Finset.sum_le_sum fun v _ ↦ (hdeg v).1
    have hncard : G.edgeSet.ncard = #G.edgeFinset := by rw [← coe_edgeFinset, Set.ncard_coe_finset]
    rw [hncard, Nat.card_eq_fintype_card, Fintype.card_fin] at hac_card; omega
  obtain ⟨_, _, hwc, hwlen⟩ := G.exists_girth_eq_length.mpr hnotAcyc
  exact ⟨n, G, le_trans (le_max_left N₀ 1) hN₀,
    lt_of_lt_of_le (by decide) (three_le_girth hnotAcyc),
    Nat.cast_lt.mp (heg.trans_le (hwlen ▸ hwc.egirth_le_length)), hdeg, hexp⟩

/-- Non-vacuity and sharpness witness for `SimpleGraph.card_closedBall_le_of_degree_le` on the
complete graph `⊤ : SimpleGraph (Fin 4)` (`D = 3`, `r = 1`, exact equality `4 = (3 + 1) ^ 1`)
and the edgeless graph `⊥ : SimpleGraph (Fin 3)` (`D = 0`, `r = 2`, exact equality
`1 = (0 + 1) ^ 2`). -/
theorem card_closedBall_le_witness :
    (∀ v : Fin 4, (⊤ : SimpleGraph (Fin 4)).degree v ≤ 3) ∧
      #((⊤ : SimpleGraph (Fin 4)).closedBallFinset 0 1) = (3 + 1) ^ 1 ∧
      (∀ v : Fin 3, (⊥ : SimpleGraph (Fin 3)).degree v ≤ 0) ∧
      #((⊥ : SimpleGraph (Fin 3)).closedBallFinset 0 2) = (0 + 1) ^ 2 := by
  refine ⟨fun v ↦ by simp, ?_, fun v ↦ by simp, ?_⟩
  · rw [closedBallFinset_top_of_pos 0 (by decide), Finset.card_univ, Fintype.card_fin]; norm_num
  · rw [closedBallFinset_bot 0 2, Finset.card_singleton]; norm_num

/-- Non-vacuity witness instantiating `SimpleGraph.exists_girth_gt_isEdgeExpander` at
`g = 4, N₀ = 1` (producing a nonempty bounded-degree `(1 / 2)`-edge-expander of girth `> 4`),
contrasted with `(⊤ : SimpleGraph (Fin 4))` which is a `(1 / 2)`-edge-expander of girth `3`. -/
theorem exists_highGirth_isEdgeExpander_witness :
    (∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      Nonempty (Fin n) ∧ 4 < G.girth ∧
        (∀ [DecidableRel G.Adj] (v : Fin n), 10 ≤ G.degree v ∧ G.degree v ≤ 20) ∧
        (∀ [DecidableRel G.Adj], G.IsEdgeExpander (1 / 2))) ∧
      ((⊤ : SimpleGraph (Fin 4)).girth = 3 ∧
        (⊤ : SimpleGraph (Fin 4)).IsEdgeExpander (1 / 2)) := by
  obtain ⟨n, G, hn, _, hg, hdeg, hexp⟩ := exists_girth_gt_isEdgeExpander 4 1
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact ⟨⟨n, G, inferInstance, hg, hdeg, hexp⟩, girth_top (by simp; norm_num),
    (isEdgeExpander_top_one (V := Fin 4) (by simp)).mono (by norm_num)⟩

end MainTheorems

end SimpleGraph
