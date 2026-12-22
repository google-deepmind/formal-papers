module

public import PaperLib.GroupTheory.Growth.CarnotSandwich
public import PaperLib.GroupTheory.Growth.TwoStepBall
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reverse Ball Sandwich via Step-2 Block Compression

This module proves the Breuillard–Le Donne reverse ball sandwich for torsion-free nilpotent groups
of arbitrary step $r \ge 1$: every lattice point lying in the continuous Carnot ball
$B_{\mathrm{Carnot}}(R)$ belongs to the discrete word ball
$B_S(\lfloor R \rfloor + \lceil C R^{1 - 2/(3r)} \rceil)$.

The proof proceeds in four stages:
1. **Weight-$\le 2$ projection**: the sheared projection of the Carnot group $G_\infty$ onto its
   weight-$1$ and weight-$2$ coordinates is a group homomorphism onto a symmetric 2-step Lie model
   `TwoStepLaw`, so `exists_bounded_pieces` compresses any continuous ray list to at most
   $k(\dim + 1)$ pieces without changing total cost or any weight-$\le 2$ coordinate.
2. **Greedy block decomposition**: any nonnegative ray list of cost $\le R$ splits into at most
   $3 R^{1/3}$ blocks, each either a singleton or of cost $\le R^{2/3}$.
3. **Block-compression and floor-rounding bounds**: compressing all small blocks and rounding every
   piece duration down to $\lfloor t \rfloor$ perturbs each weight-$w$ coordinate by at most
   $O(R^{w - 2/3})$.
4. **Reverse sandwich**: combining the coordinate error with `coordReal_sub_evalCarnot_le`,
   `mulReal_inv_diff_bound`, and the discrete Ball–Box theorem yields the word-ball containment.

## Main Results

* `PaperLib.GroupTheory.Growth.HallGroup.exists_bounded_pieces_wt_le_two`:
  exact weight-$\le 2$ Carnot compression to at most $k(\dim + 1)$ pieces.
* `PaperLib.GroupTheory.Growth.HallGroup.mem_wordBall_of_mem_carnotBall`:
  reverse sandwich $G \cap B_{\mathrm{Carnot}}(R) \subseteq B_S(\lfloor R \rfloor +
  \lceil C R^{1 - 2/(3r)} \rceil)$.

## References

* E. Breuillard and E. Le Donne, "On the rate of convergence to the asymptotic cone for nilpotent
  groups and subFinsler geometry", *Proc. Natl. Acad. Sci. USA* **110** (2013), no. 48,
  19220–19226.
* M. Stoll, "On the asymptotics of the growth of 2-step nilpotent groups",
  *J. London Math. Soc. (2)* **58** (1998), no. 1, 38–48.
-/

public section

open scoped BigOperators

namespace PaperLib.GroupTheory.Growth

section WeightTwoProjection

/-- **Exact weight-$\le 2$ Carnot piece compression**: any nonnegative piecewise-ray list `l`
can be replaced by a nonnegative list `l'` of length at most `k * (M.sys.dim + 1)` having the
same total cost `contCost` and the exact same Carnot evaluation on every coordinate of weight
at most `2`. -/
theorem HallGroup.exists_bounded_pieces_wt_le_two {G : Type*} [Group G] {r : ℕ}
    (M : HallGroup G r) {k : ℕ} (s : Fin k → G)
    (l : List (Fin k × ℝ)) (hnn : ∀ p ∈ l, 0 ≤ p.2) :
    ∃ l' : List (Fin k × ℝ), l'.length ≤ k * (M.sys.dim + 1) ∧
      (∀ p ∈ l', 0 ≤ p.2) ∧ contCost l' = contCost l ∧
      (∀ j : Fin M.sys.dim, M.sys.wt j ≤ 2 → M.evalCarnot s l' j = M.evalCarnot s l j) := by
  classical
  let I₁ := {j : Fin M.sys.dim // M.sys.wt j = 1}
  let I₂ := {j : Fin M.sys.dim // M.sys.wt j = 2}
  let a : ℕ := Fintype.card I₁
  let b : ℕ := Fintype.card I₂
  let e₁ : Fin a ≃ I₁ := (Fintype.equivFin I₁).symm
  let e₂ : Fin b ≃ I₂ := (Fintype.equivFin I₂).symm
  have hb_le : b ≤ M.sys.dim := by
    dsimp only [b, I₂]
    simpa [Fintype.card_fin] using Fintype.card_subtype_le (fun j : Fin M.sys.dim ↦ M.sys.wt j = 2)
  have hbil : ∀ β : Fin b, ∃ c : Fin M.sys.dim → Fin M.sys.dim → ℚ,
      (∀ i j, c i j ≠ 0 → M.sys.wt i = 1 ∧ M.sys.wt j = 1) ∧
      M.polyMul (e₂ β).val =
          MvPolynomial.X (Sum.inl (e₂ β).val) + MvPolynomial.X (Sum.inr (e₂ β).val) +
        ∑ i : Fin M.sys.dim, ∑ j : Fin M.sys.dim,
          MvPolynomial.C (c i j) * MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j) :=
    fun β ↦ M.polyMul_wt_two_bilinear (e₂ β).val (e₂ β).property
  choose c_raw hc_wt hc_poly using hbil
  let Bmat (β : Fin b) (u v : Fin a → ℝ) : ℝ :=
    ∑ p : Fin a, ∑ q : Fin a, (c_raw β (e₁ p).val (e₁ q).val : ℝ) * u p * v q
  have hBmat_add_left (β : Fin b) (u₁ u₂ v : Fin a → ℝ) :
      Bmat β (u₁ + u₂) v = Bmat β u₁ v + Bmat β u₂ v := by
    simp only [Bmat, ← Finset.sum_add_distrib, Pi.add_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hBmat_add_right (β : Fin b) (u v₁ v₂ : Fin a → ℝ) :
      Bmat β u (v₁ + v₂) = Bmat β u v₁ + Bmat β u v₂ := by
    simp only [Bmat, ← Finset.sum_add_distrib, Pi.add_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hBmat_smul_left (β : Fin b) (t : ℝ) (u v : Fin a → ℝ) :
      Bmat β (t • u) v = t * Bmat β u v := by
    simp only [Bmat, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hBmat_smul_right (β : Fin b) (t : ℝ) (u v : Fin a → ℝ) :
      Bmat β u (t • v) = t * Bmat β u v := by
    simp only [Bmat, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hBmat_zero (β : Fin b) : Bmat β 0 0 = 0 := by simp [Bmat]
  have hcarnot_wt2 (x y : Fin M.sys.dim → ℝ) (β : Fin b) :
      M.carnotMul x y (e₂ β).val =
        x (e₂ β).val + y (e₂ β).val + Bmat β (fun p ↦ x (e₁ p).val) (fun q ↦ y (e₁ q).val) := by
    dsimp only [HallGroup.carnotMul_def]
    rw [M.carnotPoly_eq_polyMul_of_wt_le_two (e₂ β).val (by rw [(e₂ β).property]), hc_poly β]
    simp only [map_add, map_sum, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      Sum.elim_inl, Sum.elim_inr]
    congr 1
    have hrc : ∀ q : ℚ, (algebraMap ℚ ℝ) q = (q : ℝ) := fun _ ↦ rfl
    simp_rw [hrc]
    dsimp only [Bmat]
    have hsum_inner : ∀ i : Fin M.sys.dim,
        (∑ j : Fin M.sys.dim, (c_raw β i j : ℝ) * x i * y j) =
        ∑ q : Fin a, (c_raw β i (e₁ q).val : ℝ) * x i * y (e₁ q).val := fun i ↦ by
      rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun j : Fin M.sys.dim ↦ M.sys.wt j = 1)
        (Finset.subset_univ _)]
      · refine Finset.sum_bij (fun j hj ↦ e₁.symm ⟨j, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun j₁ hj₁ j₂ hj₂ heq ↦ by
            have := congrArg Subtype.val (e₁.symm.injective heq)
            simpa using this)
          (fun q _ ↦ ⟨(e₁ q).val, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (e₁ q).property⟩, by simp⟩)
          (fun j hj ↦ by simp)
      · intro j _ hj
        have hne1 : M.sys.wt j ≠ 1 := by simpa [Finset.mem_filter] using hj
        have hc0 : c_raw β i j = 0 := by
          by_contra hne; exact hne1 (hc_wt β i j hne).2
        simp [hc0]
    simp_rw [hsum_inner]
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun i : Fin M.sys.dim ↦ M.sys.wt i = 1)
      (Finset.subset_univ _)]
    · refine Finset.sum_bij (fun i hi ↦ e₁.symm ⟨i, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun i₁ hi₁ i₂ hi₂ heq ↦ by
          have := congrArg Subtype.val (e₁.symm.injective heq)
          simpa using this)
        (fun p _ ↦ ⟨(e₁ p).val, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (e₁ p).property⟩, by simp⟩)
        (fun i hi ↦ by simp)
    · intro i _ hi
      have hne1 : M.sys.wt i ≠ 1 := by simpa [Finset.mem_filter] using hi
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      have hc0 : c_raw β i (e₁ q).val = 0 := by
        by_contra hne; exact hne1 (hc_wt β i (e₁ q).val hne).1
      simp [hc0]
  let L2 : TwoStepLaw a b :=
    { ω :=
        { toFun := fun u ↦
            { toFun := fun v β ↦ Bmat β u v - Bmat β v u
              map_add' := fun v₁ v₂ ↦ funext fun β ↦ by
                simp only [Pi.add_apply, hBmat_add_right, hBmat_add_left]; ring
              map_smul' := fun t v ↦ funext fun β ↦ by
                simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, hBmat_smul_right,
                  hBmat_smul_left]; ring }
          map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ funext fun β ↦ by
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
              hBmat_add_left, hBmat_add_right]; ring
          map_smul' := fun t u ↦ LinearMap.ext fun v ↦ funext fun β ↦ by
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
              smul_eq_mul, RingHom.id_apply, hBmat_smul_left, hBmat_smul_right]; ring }
      skew := fun u ↦ funext fun β ↦ sub_self _ }
  let π : (Fin M.sys.dim → ℝ) → (Fin a → ℝ) × (Fin b → ℝ) := fun x ↦
    (fun p ↦ x (e₁ p).val,
     fun β ↦ x (e₂ β).val - (1 / 2 : ℝ) * Bmat β (fun p ↦ x (e₁ p).val) (fun p ↦ x (e₁ p).val))
  have hπ_zero : π 0 = (0, 0) := by
    apply Prod.ext
    · ext p; rfl
    · ext β
      change (0 : ℝ) - (1 / 2 : ℝ) * Bmat β 0 0 = 0
      rw [hBmat_zero]; ring
  have hπ_mul (x y : Fin M.sys.dim → ℝ) : π (M.carnotMul x y) = L2.mul (π x) (π y) := by
    apply Prod.ext
    · ext p
      simp only [π, TwoStepLaw.mul_def, Pi.add_apply]
      exact M.carnotMul_wt_one (e₁ p).val (e₁ p).property x y
    · ext β
      simp only [π, TwoStepLaw.mul_def, L2, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        LinearMap.coe_mk, AddHom.coe_mk]
      have hwt1 : (fun p : Fin a ↦ M.carnotMul x y (e₁ p).val) =
          (fun p : Fin a ↦ x (e₁ p).val) + (fun p : Fin a ↦ y (e₁ p).val) :=
        funext fun p ↦ M.carnotMul_wt_one (e₁ p).val (e₁ p).property x y
      rw [hwt1, hcarnot_wt2 x y β, hBmat_add_left, hBmat_add_right, hBmat_add_right]
      ring
  let eGen : Fin k → (Fin a → ℝ) := fun i p ↦ M.coordReal (s i) (e₁ p).val
  have hπ_ray (i : Fin k) (t : ℝ) : π (M.carnotRay (s i) t) = (t • eGen i, 0) := by
    apply Prod.ext
    · ext p
      simp only [π, eGen, Pi.smul_apply, smul_eq_mul]
      rw [M.carnotRay_wt_one (s i) t (e₁ p).val (e₁ p).property]
      dsimp only [HallGroup.coordReal_def]; ring
    · ext β
      simp only [π, Pi.zero_apply]
      have hadd := congrFun (M.carnotRay_add (s i) t t) (e₂ β).val
      rw [hcarnot_wt2] at hadd
      have hdoub : M.carnotRay (s i) (t + t) (e₂ β).val = 4 * M.carnotRay (s i) t (e₂ β).val := by
        dsimp only [HallGroup.carnotRay_def]
        rw [(e₂ β).property]; ring
      rw [hdoub] at hadd
      linarith
  have hπ_eval (xs : List (Fin k × ℝ)) :
      π (M.evalCarnot s xs) = evalCont L2 eGen (fun _ _ ↦ 0) xs := by
    induction xs with
    | nil => rw [M.evalCarnot_nil, evalCont_nil, hπ_zero]
    | cons p rest ih =>
      rw [M.evalCarnot_cons, evalCont_cons, hπ_mul, ih, hπ_ray]
      congr 1; exact Prod.ext rfl (by ext β; simp)
  obtain ⟨l', hl'_len, hl'_nn, hl'_cost, hl'_eval⟩ :=
    exists_bounded_pieces L2 eGen (fun _ _ ↦ 0) l hnn
  have hπ_eq : π (M.evalCarnot s l') = π (M.evalCarnot s l) := by
    rw [hπ_eval l', hπ_eval l, hl'_eval]
  refine ⟨l', hl'_len.trans (Nat.mul_le_mul_left k (Nat.add_le_add_right hb_le 1)),
    hl'_nn, hl'_cost, fun j hj ↦ ?_⟩
  have hw_pos := M.sys.wt_pos j
  by_cases hw1 : M.sys.wt j = 1
  · let p : Fin a := e₁.symm ⟨j, hw1⟩
    have h1 := congrFun (congrArg Prod.fst hπ_eq) p
    simpa [π, p] using h1
  · have hw2 : M.sys.wt j = 2 := by omega
    let β : Fin b := e₂.symm ⟨j, hw2⟩
    have h1 : (fun p : Fin a ↦ M.evalCarnot s l' (e₁ p).val) =
        (fun p : Fin a ↦ M.evalCarnot s l (e₁ p).val) := congrArg Prod.fst hπ_eq
    have h2 := congrFun (congrArg Prod.snd hπ_eq) β
    simp only [π, h1, β, Equiv.apply_symm_apply] at h2
    linarith

end WeightTwoProjection

section GreedyChopper

/-- Prepend a single ray piece to an existing list of blocks, merging into the head block when
doing so keeps its total cost `≤ B`. -/
private noncomputable def addElem {k : ℕ} (B : ℝ) (p : Fin k × ℝ) :
    List (List (Fin k × ℝ)) → List (List (Fin k × ℝ))
  | [] => [[p]]
  | blk :: rest =>
      if p.2 + contCost blk ≤ B then (p :: blk) :: rest
      else [p] :: blk :: rest

/-- Greedy block partition of a piecewise-ray list at threshold `B`. -/
private noncomputable def chopList {k : ℕ} (B : ℝ) :
    List (Fin k × ℝ) → List (List (Fin k × ℝ))
  | [] => []
  | p :: rest => addElem B p (chopList B rest)

/-- Adjacent blocks in a list have combined cost strictly exceeding `B`. -/
private def AdjGt {k : ℕ} (B : ℝ) : List (List (Fin k × ℝ)) → Prop
  | [] => True
  | [_] => True
  | b₁ :: b₂ :: rest => B < contCost b₁ + contCost b₂ ∧ AdjGt B (b₂ :: rest)

private lemma contCost_nonneg {k : ℕ} (l : List (Fin k × ℝ)) (hnn : ∀ p ∈ l, 0 ≤ p.2) :
    0 ≤ contCost l := by
  induction l with
  | nil => simp [contCost_def]
  | cons p rest ih =>
    rw [contCost_cons]
    exact add_nonneg (hnn p (by simp)) (ih fun q hq ↦ hnn q (by simp [hq]))

private lemma contCost_flatten {k : ℕ} (bs : List (List (Fin k × ℝ))) :
    contCost bs.flatten = (bs.map contCost).sum := by
  induction bs with
  | nil => simp [contCost_def]
  | cons b rest ih =>
    rw [List.flatten_cons, contCost_append, List.map_cons, List.sum_cons, ih]

private lemma contCost_map_floor_le {k : ℕ} : ∀ l : List (Fin k × ℝ),
    (∀ p ∈ l, 0 ≤ p.2) →
    contCost (l.map fun p ↦ (p.1, (⌊p.2⌋₊ : ℝ))) ≤ contCost l
  | [], _ => by simp [contCost]
  | p :: rest, hnn => by
    simp only [List.map_cons, contCost_cons]
    exact add_le_add (Nat.floor_le (hnn p (by simp)))
      (contCost_map_floor_le rest fun q hq ↦ hnn q (by simp [hq]))

private lemma contCost_map_natCast {k : ℕ} : ∀ L : List (Fin k × ℕ),
    contCost (L.map fun p ↦ (p.1, (p.2 : ℝ))) = ((L.map Prod.snd).sum : ℝ)
  | [] => by simp [contCost]
  | p :: rest => by
    simp only [List.map_cons, contCost_cons, List.sum_cons, Nat.cast_add]
    rw [contCost_map_natCast rest]

private lemma addElem_flatten {k : ℕ} (B : ℝ) (p : Fin k × ℝ) (bs : List (List (Fin k × ℝ))) :
    (addElem B p bs).flatten = p :: bs.flatten := by
  cases bs with
  | nil => simp [addElem]
  | cons blk rest =>
    dsimp only [addElem]
    split_ifs <;> simp

private lemma chopList_flatten {k : ℕ} (B : ℝ) (l : List (Fin k × ℝ)) :
    (chopList B l).flatten = l := by
  induction l with
  | nil => simp [chopList]
  | cons p rest ih => simp [chopList, addElem_flatten, ih]

private lemma addElem_mem {k : ℕ} (B : ℝ) (p : Fin k × ℝ) (hp : 0 ≤ p.2)
    (bs : List (List (Fin k × ℝ)))
    (hbs : ∀ blk ∈ bs, (∀ q ∈ blk, 0 ≤ q.2) ∧ (contCost blk ≤ B ∨ ∃ q, blk = [q])) :
    ∀ blk ∈ addElem B p bs, (∀ q ∈ blk, 0 ≤ q.2) ∧ (contCost blk ≤ B ∨ ∃ q, blk = [q]) := by
  cases bs with
  | nil =>
    intro blk hblk
    simp only [addElem, List.mem_singleton] at hblk
    subst hblk
    exact ⟨fun q hq ↦ by simpa using (List.mem_singleton.mp hq) ▸ hp, Or.inr ⟨p, rfl⟩⟩
  | cons b rest =>
    dsimp only [addElem]
    split_ifs with hle
    · intro blk hblk
      rcases List.mem_cons.mp hblk with rfl | hrest
      · refine ⟨fun q hq ↦ ?_, Or.inl (by simpa [contCost_cons] using hle)⟩
        rcases List.mem_cons.mp hq with rfl | hqb
        · exact hp
        · exact (hbs b (by simp)).1 q hqb
      · exact hbs blk (List.mem_cons_of_mem _ hrest)
    · intro blk hblk
      rcases List.mem_cons.mp hblk with rfl | hrest
      · exact ⟨fun q hq ↦ by simpa using (List.mem_singleton.mp hq) ▸ hp, Or.inr ⟨p, rfl⟩⟩
      · exact hbs blk hrest

private lemma chopList_mem {k : ℕ} (B : ℝ) (l : List (Fin k × ℝ)) (hnn : ∀ p ∈ l, 0 ≤ p.2) :
    ∀ blk ∈ chopList B l, (∀ q ∈ blk, 0 ≤ q.2) ∧ (contCost blk ≤ B ∨ ∃ q, blk = [q]) := by
  induction l with
  | nil => simp [chopList]
  | cons p rest ih =>
    exact addElem_mem B p (hnn p (by simp)) (chopList B rest)
      (ih fun q hq ↦ hnn q (by simp [hq]))

private lemma addElem_adjGt {k : ℕ} (B : ℝ) (p : Fin k × ℝ) (hp : 0 ≤ p.2)
    (bs : List (List (Fin k × ℝ))) (hch : AdjGt B bs) :
    AdjGt B (addElem B p bs) := by
  cases bs with
  | nil => trivial
  | cons b rest =>
    dsimp only [addElem]
    split_ifs with hle
    · cases rest with
      | nil => trivial
      | cons b₂ rest' =>
        dsimp only [AdjGt] at hch ⊢
        refine ⟨?_, hch.2⟩
        rw [contCost_cons]
        linarith [hch.1]
    · refine ⟨?_, hch⟩
      have hcost_p : contCost [p] = p.2 := by simp [contCost_def]
      rw [hcost_p]
      linarith

private lemma chopList_adjGt {k : ℕ} (B : ℝ) (l : List (Fin k × ℝ)) (hnn : ∀ p ∈ l, 0 ≤ p.2) :
    AdjGt B (chopList B l) := by
  induction l with
  | nil => trivial
  | cons p rest ih =>
    exact addElem_adjGt B p (hnn p (by simp)) (chopList B rest)
      (ih fun q hq ↦ hnn q (by simp [hq]))

private lemma length_mul_le_of_adjGt {k : ℕ} (B : ℝ) (hB : 0 ≤ B) :
    ∀ bs : List (List (Fin k × ℝ)),
      AdjGt B bs → (∀ blk ∈ bs, 0 ≤ contCost blk) →
      (bs.length : ℝ) * B ≤ 2 * (bs.map contCost).sum + B
  | [], _, _ => by simp; linarith
  | [b], _, hnn => by
    simp only [List.length_singleton, Nat.cast_one, one_mul, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    linarith [hnn b (by simp)]
  | b₁ :: b₂ :: rest, hch, hnn => by
    dsimp only [AdjGt] at hch
    have hch_rest : AdjGt B rest := by
      cases rest with
      | nil => trivial
      | cons b₃ rest' => exact hch.2.2
    have ih := length_mul_le_of_adjGt B hB rest hch_rest fun blk hblk ↦
      hnn blk (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hblk))
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons] at ih ⊢
    linarith [hch.1]

private lemma chopList_length_le {k : ℕ} {B R : ℝ} (hR : 1 ≤ R) (hB : B = R ^ ((2 : ℝ) / 3))
    (l : List (Fin k × ℝ)) (hnn : ∀ p ∈ l, 0 ≤ p.2) (hcost : contCost l ≤ R) :
    ((chopList B l).length : ℝ) ≤ 3 * R ^ ((1 : ℝ) / 3) := by
  have hR_pos : 0 < R := by linarith
  have hB_pos : 0 < B := by rw [hB]; exact Real.rpow_pos_of_pos hR_pos _
  have hchain := chopList_adjGt B l hnn
  have hmem := chopList_mem B l hnn
  have hnn_blk : ∀ blk ∈ chopList B l, 0 ≤ contCost blk := fun blk hblk ↦
    contCost_nonneg blk (hmem blk hblk).1
  have hle := length_mul_le_of_adjGt B hB_pos.le (chopList B l) hchain hnn_blk
  rw [← contCost_flatten, chopList_flatten] at hle
  have hR_split : R = R ^ ((1 : ℝ) / 3) * B := by
    rw [hB, ← Real.rpow_add hR_pos]
    norm_num
  have h1_le : 1 ≤ R ^ ((1 : ℝ) / 3) := Real.one_le_rpow hR (by norm_num)
  have hmul_le : ((chopList B l).length : ℝ) * B ≤ (3 * R ^ ((1 : ℝ) / 3)) * B := by
    calc ((chopList B l).length : ℝ) * B
        ≤ 2 * contCost l + B := hle
      _ ≤ 2 * R + B := by linarith
      _ = 2 * (R ^ ((1 : ℝ) / 3) * B) + 1 * B := by (conv_lhs => rw [hR_split]); ring
      _ ≤ 2 * (R ^ ((1 : ℝ) / 3) * B) + R ^ ((1 : ℝ) / 3) * B := by
          linarith [mul_le_mul_of_nonneg_right h1_le hB_pos.le]
      _ = (3 * R ^ ((1 : ℝ) / 3)) * B := by ring
  exact le_of_mul_le_mul_right hmul_le hB_pos

end GreedyChopper

section BlockCompressionAndRounding

/-- Exact agreement on all coordinates of weight `≤ 2` when replacing every block by a block
with identical weight-`≤ 2` Carnot evaluation. -/
private lemma evalCarnot_block_eq_of_wt_le_two {G : Type*} [Group G] {r : ℕ}
    (M : HallGroup G r) {k : ℕ} (s : Fin k → G) :
    ∀ (blocks : List (List (Fin k × ℝ) × List (Fin k × ℝ))),
      (∀ bp ∈ blocks, ∀ j : Fin M.sys.dim, M.sys.wt j ≤ 2 →
        M.evalCarnot s bp.1 j = M.evalCarnot s bp.2 j) →
      ∀ j : Fin M.sys.dim, M.sys.wt j ≤ 2 →
        M.evalCarnot s (blocks.map Prod.fst).flatten j =
          M.evalCarnot s (blocks.map Prod.snd).flatten j := by
  intro blocks hblocks
  induction blocks with
  | nil => intro j _; rfl
  | cons bp rest ih =>
    have hrest := ih fun b hb ↦ hblocks b (List.mem_cons_of_mem _ hb)
    have hbp := hblocks bp (by simp)
    intro j hj
    simp only [List.map_cons, List.flatten_cons, M.evalCarnot_append]
    have hw_pos := M.sys.wt_pos j
    by_cases hw1 : M.sys.wt j = 1
    · rw [M.carnotMul_wt_one j hw1, M.carnotMul_wt_one j hw1, hbp j hj, hrest j hj]
    · have hw2 : M.sys.wt j = 2 := by omega
      obtain ⟨c, hc_wt, hpoly⟩ := M.polyMul_wt_two_bilinear j hw2
      dsimp only [HallGroup.carnotMul_def]
      rw [M.carnotPoly_eq_polyMul_of_wt_le_two j hj, hpoly]
      simp only [map_add, map_sum, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        Sum.elim_inl, Sum.elim_inr]
      rw [hbp j hj, hrest j hj]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hc0 : c a b = 0
      · simp [hc0]
      · obtain ⟨ha, hb⟩ := hc_wt a b hc0
        rw [hbp a (by omega), hrest b (by omega)]

/-- Properties of the non-linear part `Q_C = carnotPoly l - X (inl l) - X (inr l)`. -/
private lemma carnotPoly_sub_X_props {G : Type*} [Group G] {r : ℕ} (M : HallGroup G r)
    (l : Fin M.sys.dim) (mon : Fin M.sys.dim ⊕ Fin M.sys.dim →₀ ℕ)
    (hmon : mon ∈ (M.carnotPoly l - MvPolynomial.X (Sum.inl l) -
      MvPolynomial.X (Sum.inr l)).support) :
    monoWeight (Sum.elim M.sys.wt M.sys.wt) mon = M.sys.wt l ∧
    (∀ i, 0 < mon (Sum.inl i) → i < l) ∧
    (∀ j, 0 < mon (Sum.inr j) → j < l) ∧
    (∃ i, 0 < mon (Sum.inl i)) ∧
    (∃ j, 0 < mon (Sum.inr j)) := by
  have hlt := M.carnotPoly_lower_tri l mon hmon
  have hne : (M.carnotPoly l - MvPolynomial.X (Sum.inl l) -
      MvPolynomial.X (Sum.inr l)).coeff mon ≠ 0 := MvPolynomial.mem_support_iff.mp hmon
  have hne_c : (M.carnotPoly l).coeff mon ≠ 0 := by
    intro h0
    have h1 : (MvPolynomial.X (Sum.inl l) : MvPolynomial _ ℚ).coeff mon = 0 := by
      rw [MvPolynomial.coeff_X]
      split_ifs with heq
      · subst heq
        obtain ⟨_, _, _, ⟨j, hj⟩⟩ := hlt
        simp at hj
      · rfl
    have h2 : (MvPolynomial.X (Sum.inr l) : MvPolynomial _ ℚ).coeff mon = 0 := by
      rw [MvPolynomial.coeff_X]
      split_ifs with heq
      · subst heq
        obtain ⟨_, _, ⟨i, hi⟩, _⟩ := hlt
        simp at hi
      · rfl
    simp [h0, h1, h2] at hne
  have hwt := (support_topWeightedPart_subset (Sum.elim M.sys.wt M.sys.wt) (M.sys.wt l)
    (M.polyMul l) mon (MvPolynomial.mem_support_iff.mpr hne_c)).2
  exact ⟨hwt, hlt.1, hlt.2.1, hlt.2.2.1, hlt.2.2.2⟩

/-- Shared telescoping difference bound for the nonlinear Carnot term
`Q_C = carnotPoly l₀ - X (inl l₀) - X (inr l₀)` when left inputs have cost `c ≤ R` with
`|u i - u' i| ≤ D₁ * R ^ (wt i - 1)` and right inputs have lower-coordinate differences
`|v j - v' j| ≤ C₀ * R ^ (wt j - 2/3)`. -/
private lemma aeval_carnotPoly_sub_X_diff {G : Type*} [Group G] {r : ℕ} (M : HallGroup G r)
    (l₀ : Fin M.sys.dim) {B₀ D₁ C₀ R c : ℝ} (hB₀1 : 1 ≤ B₀) (hD₁ : 0 ≤ D₁) (hC₀ : 0 ≤ C₀)
    (hR : 1 ≤ R) (hc : 0 ≤ c) (hcR : c ≤ R) (u u' v v' : Fin M.sys.dim → ℝ)
    (hu : ∀ i, |u i| ≤ B₀ * c ^ M.sys.wt i) (hu' : ∀ i, |u' i| ≤ B₀ * c ^ M.sys.wt i)
    (hv : ∀ j, |v j| ≤ B₀ * R ^ M.sys.wt j) (hv' : ∀ j, |v' j| ≤ B₀ * R ^ M.sys.wt j)
    (hdu : ∀ i, |u i - u' i| ≤ D₁ * R ^ (M.sys.wt i - 1))
    (hdv : ∀ j : Fin M.sys.dim, j < l₀ →
      |v j - v' j| ≤ C₀ * R ^ ((M.sys.wt j : ℝ) - (2 : ℝ) / 3)) :
    let Q_C : MvPolynomial (Fin M.sys.dim ⊕ Fin M.sys.dim) ℚ :=
      M.carnotPoly l₀ - MvPolynomial.X (Sum.inl l₀) - MvPolynomial.X (Sum.inr l₀)
    let M_Q : ℝ := ∑ mon ∈ Q_C.support, |(Q_C.coeff mon : ℝ)| * (∑ t ∈ mon.support, (mon t : ℝ))
    |MvPolynomial.aeval (Sum.elim u v) Q_C - MvPolynomial.aeval (Sum.elim u' v') Q_C| ≤
      M_Q * (D₁ * B₀ ^ M.sys.wt l₀) * R ^ (M.sys.wt l₀ - 1) +
        M_Q * (B₀ ^ M.sys.wt l₀ * C₀) * c * R ^ ((M.sys.wt l₀ : ℝ) - 5 / 3) := by
  classical
  intro Q_C M_Q
  have hR_pos : 0 < R := by linarith
  have hmax_bd : ∀ t : Fin M.sys.dim ⊕ Fin M.sys.dim,
      max |Sum.elim u v t| |Sum.elim u' v' t| ≤ (B₀ * R) ^ Sum.elim M.sys.wt M.sys.wt t := by
    rintro (i | j)
    · simp only [Sum.elim_inl]
      have hwi_ne : M.sys.wt i ≠ 0 := by have := M.sys.wt_pos i; omega
      have h1 : B₀ * c ^ M.sys.wt i ≤ (B₀ * R) ^ M.sys.wt i := by
        rw [mul_pow]
        exact mul_le_mul (le_self_pow₀ hB₀1 hwi_ne)
          (pow_le_pow_left₀ hc hcR _) (by positivity) (by positivity)
      exact max_le ((hu i).trans h1) ((hu' i).trans h1)
    · simp only [Sum.elim_inr]
      have hwj_ne : M.sys.wt j ≠ 0 := by have := M.sys.wt_pos j; omega
      have h1 : B₀ * R ^ M.sys.wt j ≤ (B₀ * R) ^ M.sys.wt j := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (le_self_pow₀ hB₀1 hwj_ne) (by positivity)
      exact max_le ((hv j).trans h1) ((hv' j).trans h1)
  rw [MvPolynomial.as_sum Q_C, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ mon ∈ Q_C.support,
      |(MvPolynomial.aeval (Sum.elim u v)) (MvPolynomial.monomial mon (Q_C.coeff mon)) -
        (MvPolynomial.aeval (Sum.elim u' v')) (MvPolynomial.monomial mon (Q_C.coeff mon))| ≤
      |(Q_C.coeff mon : ℝ)| * (∑ t ∈ mon.support, (mon t : ℝ)) *
        (D₁ * B₀ ^ M.sys.wt l₀ * R ^ (M.sys.wt l₀ - 1) +
          B₀ ^ M.sys.wt l₀ * C₀ * c * R ^ ((M.sys.wt l₀ : ℝ) - 5 / 3)) := by
    intro mon hmon
    rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial]
    have hrc : (algebraMap ℚ ℝ) (Q_C.coeff mon) = (Q_C.coeff mon : ℝ) := rfl
    rw [hrc, ← mul_sub, abs_mul]
    obtain ⟨hmon_wt, _, hlt_r, ⟨i₀, hi₀⟩, _⟩ := carnotPoly_sub_X_props M l₀ mon hmon
    have hmon_diff : |mon.prod (fun t m ↦ Sum.elim u v t ^ m) -
        mon.prod (fun t m ↦ Sum.elim u' v' t ^ m)| ≤
        (∑ t ∈ mon.support, (mon t : ℝ)) *
          (D₁ * B₀ ^ M.sys.wt l₀ * R ^ (M.sys.wt l₀ - 1) +
            B₀ ^ M.sys.wt l₀ * C₀ * c * R ^ ((M.sys.wt l₀ : ℝ) - 5 / 3)) := by
      refine (abs_monomial_sub_le mon (Sum.elim u v) (Sum.elim u' v')).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun t ht ↦ ?_
      have ht_pos : 1 ≤ mon t := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ht)
      have hrem_exp : (mon t - 1) * Sum.elim M.sys.wt M.sys.wt t +
          ∑ t' ∈ mon.support.erase t, mon t' * Sum.elim M.sys.wt M.sys.wt t' =
          M.sys.wt l₀ - Sum.elim M.sys.wt M.sys.wt t := by
        have hsum_t := Finset.add_sum_erase mon.support
          (fun t' ↦ mon t' * Sum.elim M.sys.wt M.sys.wt t') ht
        have hsub : mon t * Sum.elim M.sys.wt M.sys.wt t =
            Sum.elim M.sys.wt M.sys.wt t + (mon t - 1) * Sum.elim M.sys.wt M.sys.wt t := by
          conv_lhs => rw [show mon t = (mon t - 1) + 1 by omega]
          rw [add_mul, one_mul, add_comm]
        dsimp only [monoWeight_def, Finsupp.sum] at hmon_wt
        omega
      cases t with
      | inl i =>
        simp only [Sum.elim_inl] at hrem_exp ⊢
        have hwi_pos : 1 ≤ M.sys.wt i := M.sys.wt_pos i
        have hwi_le : M.sys.wt i ≤ M.sys.wt l₀ := by
          have hsum_t := Finset.add_sum_erase mon.support
            (fun t' ↦ mon t' * Sum.elim M.sys.wt M.sys.wt t') ht
          dsimp only [monoWeight_def, Finsupp.sum] at hmon_wt
          simp only [Sum.elim_inl] at hsum_t
          have : M.sys.wt i ≤ mon (Sum.inl i) * M.sys.wt i := Nat.le_mul_of_pos_left _ ht_pos
          omega
        have hprod_rem : (max |u i| |u' i|) ^ (mon (Sum.inl i) - 1) *
            (∏ t' ∈ mon.support.erase (Sum.inl i),
              (max |Sum.elim u v t'| |Sum.elim u' v' t'|) ^ mon t') ≤
            (B₀ * R) ^ (M.sys.wt l₀ - M.sys.wt i) := by
          rw [← hrem_exp, pow_add]
          refine mul_le_mul ?_ ?_
            (Finset.prod_nonneg fun _ _ ↦ pow_nonneg
              (le_trans (abs_nonneg _) (le_max_left _ _)) _) (by positivity)
          · rw [pow_mul']
            exact pow_le_pow_left₀ (le_trans (abs_nonneg _) (le_max_left _ _))
              (hmax_bd (Sum.inl i)) _
          · rw [← Finset.prod_pow_eq_pow_sum]
            refine Finset.prod_le_prod₀
              (fun _ _ ↦ pow_nonneg
                (le_trans (abs_nonneg _) (le_max_left _ _)) _) fun t' _ ↦ ?_
            rw [pow_mul']
            exact pow_le_pow_left₀ (le_trans (abs_nonneg _) (le_max_left _ _)) (hmax_bd t') _
        have hexp_R : M.sys.wt i - 1 + (M.sys.wt l₀ - M.sys.wt i) = M.sys.wt l₀ - 1 := by omega
        have hB_le : B₀ ^ (M.sys.wt l₀ - M.sys.wt i) ≤ B₀ ^ M.sys.wt l₀ :=
          pow_le_pow_right₀ hB₀1 (Nat.sub_le _ _)
        have hpart1 : (mon (Sum.inl i) : ℝ) * |u i - u' i| *
            (max |u i| |u' i|) ^ (mon (Sum.inl i) - 1) *
            ∏ t' ∈ mon.support.erase (Sum.inl i),
              (max |Sum.elim u v t'| |Sum.elim u' v' t'|) ^ mon t' ≤
            (mon (Sum.inl i) : ℝ) * (D₁ * B₀ ^ M.sys.wt l₀ * R ^ (M.sys.wt l₀ - 1)) := by
          calc _ = (mon (Sum.inl i) : ℝ) * |u i - u' i| *
                  ((max |u i| |u' i|) ^ (mon (Sum.inl i) - 1) *
                    ∏ t' ∈ mon.support.erase (Sum.inl i),
                      (max |Sum.elim u v t'| |Sum.elim u' v' t'|) ^ mon t') := by ring
            _ ≤ (mon (Sum.inl i) : ℝ) * (D₁ * R ^ (M.sys.wt i - 1)) *
                  (B₀ * R) ^ (M.sys.wt l₀ - M.sys.wt i) := by
                refine mul_le_mul
                  (mul_le_mul_of_nonneg_left (hdu i) (Nat.cast_nonneg _))
                  hprod_rem
                  (mul_nonneg (pow_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) _)
                    (Finset.prod_nonneg fun _ _ ↦ pow_nonneg
                      (le_trans (abs_nonneg _) (le_max_left _ _)) _))
                  (by positivity)
            _ = (mon (Sum.inl i) : ℝ) *
                  (D₁ * B₀ ^ (M.sys.wt l₀ - M.sys.wt i) * R ^ (M.sys.wt l₀ - 1)) := by
                rw [mul_pow, ← hexp_R, pow_add]; ring
            _ ≤ (mon (Sum.inl i) : ℝ) * (D₁ * B₀ ^ M.sys.wt l₀ * R ^ (M.sys.wt l₀ - 1)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB_le hD₁)
                    (by positivity))
                  (Nat.cast_nonneg _)
        calc _ ≤ (mon (Sum.inl i) : ℝ) * (D₁ * B₀ ^ M.sys.wt l₀ * R ^ (M.sys.wt l₀ - 1)) := hpart1
          _ ≤ (mon (Sum.inl i) : ℝ) *
                (D₁ * B₀ ^ M.sys.wt l₀ * R ^ (M.sys.wt l₀ - 1) +
                  B₀ ^ M.sys.wt l₀ * C₀ * c * R ^ ((M.sys.wt l₀ : ℝ) - 5 / 3)) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (Nat.cast_nonneg _)
      | inr j =>
        simp only [Sum.elim_inr] at hrem_exp ⊢
        have hdj : |v j - v' j| ≤ C₀ * R ^ ((M.sys.wt j : ℝ) - (2 : ℝ) / 3) :=
          hdv j (hlt_r j ht_pos)
        have hi₀_mem : Sum.inl i₀ ∈ mon.support.erase (Sum.inr j) :=
          Finset.mem_erase.mpr ⟨Sum.inl_ne_inr,
            Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp hi₀)⟩
        have hleft_fac : (max |u i₀| |u' i₀|) ^ mon (Sum.inl i₀) ≤
            B₀ ^ (mon (Sum.inl i₀) * M.sys.wt i₀) * c *
              R ^ (mon (Sum.inl i₀) * M.sys.wt i₀ - 1) := by
          have hwi0 := M.sys.wt_pos i₀
          have hc_split : c ^ M.sys.wt i₀ ≤ c * R ^ (M.sys.wt i₀ - 1) := by
            conv_lhs => rw [show M.sys.wt i₀ = (M.sys.wt i₀ - 1) + 1 by omega, pow_succ']
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc hcR _) hc
          have hmax1 : max |u i₀| |u' i₀| ≤ B₀ * c * R ^ (M.sys.wt i₀ - 1) := by
            have h1 : B₀ * c ^ M.sys.wt i₀ ≤ B₀ * c * R ^ (M.sys.wt i₀ - 1) := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left hc_split (by positivity)
            exact max_le ((hu i₀).trans h1) ((hu' i₀).trans h1)
          have hsplit_pow : (max |u i₀| |u' i₀|) ^ mon (Sum.inl i₀) =
              max |u i₀| |u' i₀| * (max |u i₀| |u' i₀|) ^ (mon (Sum.inl i₀) - 1) := by
            conv_lhs => rw [show mon (Sum.inl i₀) = (mon (Sum.inl i₀) - 1) + 1 by omega, pow_succ']
          rw [hsplit_pow]
          have h2 : (max |u i₀| |u' i₀|) ^ (mon (Sum.inl i₀) - 1) ≤
              (B₀ * R) ^ ((mon (Sum.inl i₀) - 1) * M.sys.wt i₀) := by
            rw [pow_mul']
            exact pow_le_pow_left₀ (le_trans (abs_nonneg _) (le_max_left _ _))
              (hmax_bd (Sum.inl i₀)) _
          have hm1 : mon (Sum.inl i₀) * M.sys.wt i₀ =
              M.sys.wt i₀ + (mon (Sum.inl i₀) - 1) * M.sys.wt i₀ := by
            conv_lhs => rw [show mon (Sum.inl i₀) = (mon (Sum.inl i₀) - 1) + 1 by omega]
            rw [add_mul, one_mul, add_comm]
          have hexp1 : M.sys.wt i₀ - 1 + (mon (Sum.inl i₀) - 1) * M.sys.wt i₀ =
              mon (Sum.inl i₀) * M.sys.wt i₀ - 1 := by omega
          have hB_exp : B₀ * B₀ ^ ((mon (Sum.inl i₀) - 1) * M.sys.wt i₀) ≤
              B₀ ^ (mon (Sum.inl i₀) * M.sys.wt i₀) := by
            rw [← pow_succ']; exact pow_le_pow_right₀ hB₀1 (by omega)
          calc max |u i₀| |u' i₀| * (max |u i₀| |u' i₀|) ^ (mon (Sum.inl i₀) - 1)
              ≤ (B₀ * c * R ^ (M.sys.wt i₀ - 1)) *
                  (B₀ * R) ^ ((mon (Sum.inl i₀) - 1) * M.sys.wt i₀) :=
                mul_le_mul hmax1 h2
                  (pow_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) _) (by positivity)
            _ = (B₀ * B₀ ^ ((mon (Sum.inl i₀) - 1) * M.sys.wt i₀)) * c *
                  R ^ (mon (Sum.inl i₀) * M.sys.wt i₀ - 1) := by
                rw [mul_pow, ← hexp1, pow_add]; ring
            _ ≤ B₀ ^ (mon (Sum.inl i₀) * M.sys.wt i₀) * c *
                  R ^ (mon (Sum.inl i₀) * M.sys.wt i₀ - 1) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB_exp hc) (by positivity)
        have hsum_er := Finset.add_sum_erase (mon.support.erase (Sum.inr j))
          (fun t' ↦ mon t' * Sum.elim M.sys.wt M.sys.wt t') hi₀_mem
        simp only [Sum.elim_inl] at hsum_er
        have hother_fac : (max |v j| |v' j|) ^ (mon (Sum.inr j) - 1) *
            (∏ t' ∈ (mon.support.erase (Sum.inr j)).erase (Sum.inl i₀),
              (max |Sum.elim u v t'| |Sum.elim u' v' t'|) ^ mon t') ≤
            (B₀ * R) ^ (M.sys.wt l₀ - M.sys.wt j - mon (Sum.inl i₀) * M.sys.wt i₀) := by
          have hsub_exp : (mon (Sum.inr j) - 1) * M.sys.wt j +
              ∑ t' ∈ (mon.support.erase (Sum.inr j)).erase (Sum.inl i₀),
                mon t' * Sum.elim M.sys.wt M.sys.wt t' =
              M.sys.wt l₀ - M.sys.wt j - mon (Sum.inl i₀) * M.sys.wt i₀ := by omega
          rw [← hsub_exp, pow_add]
          refine mul_le_mul ?_ ?_
            (Finset.prod_nonneg fun _ _ ↦ pow_nonneg
              (le_trans (abs_nonneg _) (le_max_left _ _)) _) (by positivity)
          · rw [pow_mul']
            exact pow_le_pow_left₀ (le_trans (abs_nonneg _) (le_max_left _ _))
              (hmax_bd (Sum.inr j)) _
          · rw [← Finset.prod_pow_eq_pow_sum]
            refine Finset.prod_le_prod₀
              (fun _ _ ↦ pow_nonneg
                (le_trans (abs_nonneg _) (le_max_left _ _)) _) fun t' _ ↦ ?_
            rw [pow_mul']
            exact pow_le_pow_left₀ (le_trans (abs_nonneg _) (le_max_left _ _)) (hmax_bd t') _
        have hwi0_pos : 1 ≤ mon (Sum.inl i₀) * M.sys.wt i₀ := Nat.mul_pos hi₀ (M.sys.wt_pos i₀)
        have hle_tot : M.sys.wt j + mon (Sum.inl i₀) * M.sys.wt i₀ ≤ M.sys.wt l₀ := by
          have hsum_t := Finset.add_sum_erase mon.support
            (fun t' ↦ mon t' * Sum.elim M.sys.wt M.sys.wt t') ht
          dsimp only [monoWeight_def, Finsupp.sum] at hmon_wt
          simp only [Sum.elim_inr] at hsum_t
          have : M.sys.wt j ≤ mon (Sum.inr j) * M.sys.wt j := Nat.le_mul_of_pos_left _ ht_pos
          omega
        have hR_comb : R ^ ((M.sys.wt j : ℝ) - (2 : ℝ) / 3) *
            R ^ (mon (Sum.inl i₀) * M.sys.wt i₀ - 1) *
            R ^ (M.sys.wt l₀ - M.sys.wt j - mon (Sum.inl i₀) * M.sys.wt i₀) =
            R ^ ((M.sys.wt l₀ : ℝ) - 5 / 3) := by
          rw [← Real.rpow_natCast R (mon (Sum.inl i₀) * M.sys.wt i₀ - 1),
            ← Real.rpow_natCast R (M.sys.wt l₀ - M.sys.wt j - mon (Sum.inl i₀) * M.sys.wt i₀),
            ← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos]
          congr 1
          have hcast1 : ((mon (Sum.inl i₀) * M.sys.wt i₀ - 1 : ℕ) : ℝ) =
              ((mon (Sum.inl i₀) * M.sys.wt i₀ : ℕ) : ℝ) - 1 := by
            rw [Nat.cast_sub hwi0_pos, Nat.cast_one]
          have hcast2 : ((M.sys.wt l₀ - M.sys.wt j - mon (Sum.inl i₀) * M.sys.wt i₀ : ℕ) : ℝ) =
              (M.sys.wt l₀ : ℝ) - (M.sys.wt j : ℝ) -
                ((mon (Sum.inl i₀) * M.sys.wt i₀ : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          rw [hcast1, hcast2]; ring
        have hexp_B : mon (Sum.inl i₀) * M.sys.wt i₀ +
            (M.sys.wt l₀ - M.sys.wt j - mon (Sum.inl i₀) * M.sys.wt i₀) ≤ M.sys.wt l₀ := by omega
        rw [← Finset.mul_prod_erase (mon.support.erase (Sum.inr j)) _ hi₀_mem]
        simp only [Sum.elim_inl]
        have hpart2 : (mon (Sum.inr j) : ℝ) * |v j - v' j| *
            (max |v j| |v' j|) ^ (mon (Sum.inr j) - 1) *
            ((max |u i₀| |u' i₀|) ^ mon (Sum.inl i₀) *
              ∏ t' ∈ (mon.support.erase (Sum.inr j)).erase (Sum.inl i₀),
                (max |Sum.elim u v t'| |Sum.elim u' v' t'|) ^ mon t') ≤
            (mon (Sum.inr j) : ℝ) *
              (B₀ ^ M.sys.wt l₀ * C₀ * c * R ^ ((M.sys.wt l₀ : ℝ) - 5 / 3)) := by
          calc _ = (mon (Sum.inr j) : ℝ) * |v j - v' j| *
                  (max |u i₀| |u' i₀|) ^ mon (Sum.inl i₀) *
                  ((max |v j| |v' j|) ^ (mon (Sum.inr j) - 1) *
                    ∏ t' ∈ (mon.support.erase (Sum.inr j)).erase (Sum.inl i₀),
                      (max |Sum.elim u v t'| |Sum.elim u' v' t'|) ^ mon t') := by ring
            _ ≤ (mon (Sum.inr j) : ℝ) * (C₀ * R ^ ((M.sys.wt j : ℝ) - (2 : ℝ) / 3)) *
                  (B₀ ^ (mon (Sum.inl i₀) * M.sys.wt i₀) * c *
                    R ^ (mon (Sum.inl i₀) * M.sys.wt i₀ - 1)) *
                  (B₀ * R) ^ (M.sys.wt l₀ - M.sys.wt j - mon (Sum.inl i₀) * M.sys.wt i₀) := by
                refine mul_le_mul
                  (mul_le_mul (mul_le_mul_of_nonneg_left hdj (Nat.cast_nonneg _)) hleft_fac
                    (pow_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) _) (by positivity))
                  hother_fac
                  (mul_nonneg (pow_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) _)
                    (Finset.prod_nonneg fun _ _ ↦ pow_nonneg
                      (le_trans (abs_nonneg _) (le_max_left _ _)) _))
                  (by positivity)
            _ = (mon (Sum.inr j) : ℝ) *
                  (B₀ ^ (mon (Sum.inl i₀) * M.sys.wt i₀ +
                    (M.sys.wt l₀ - M.sys.wt j - mon (Sum.inl i₀) * M.sys.wt i₀)) * C₀ * c *
                    (R ^ ((M.sys.wt j : ℝ) - (2 : ℝ) / 3) *
                      R ^ (mon (Sum.inl i₀) * M.sys.wt i₀ - 1) *
                      R ^ (M.sys.wt l₀ - M.sys.wt j - mon (Sum.inl i₀) * M.sys.wt i₀))) := by
                rw [mul_pow, pow_add]; ring
            _ = (mon (Sum.inr j) : ℝ) *
                  (B₀ ^ (mon (Sum.inl i₀) * M.sys.wt i₀ +
                    (M.sys.wt l₀ - M.sys.wt j - mon (Sum.inl i₀) * M.sys.wt i₀)) * C₀ * c *
                    R ^ ((M.sys.wt l₀ : ℝ) - 5 / 3)) := by rw [hR_comb]
            _ ≤ (mon (Sum.inr j) : ℝ) *
                  (B₀ ^ M.sys.wt l₀ * C₀ * c * R ^ ((M.sys.wt l₀ : ℝ) - 5 / 3)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB₀1 hexp_B) hC₀) hc)
                    (by positivity))
                  (Nat.cast_nonneg _)
        calc _ ≤ (mon (Sum.inr j) : ℝ) *
              (B₀ ^ M.sys.wt l₀ * C₀ * c * R ^ ((M.sys.wt l₀ : ℝ) - 5 / 3)) := hpart2
          _ ≤ (mon (Sum.inr j) : ℝ) *
              (D₁ * B₀ ^ M.sys.wt l₀ * R ^ (M.sys.wt l₀ - 1) +
                B₀ ^ M.sys.wt l₀ * C₀ * c * R ^ ((M.sys.wt l₀ : ℝ) - 5 / 3)) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (Nat.cast_nonneg _)
    calc |(Q_C.coeff mon : ℝ)| * |mon.prod (fun t m ↦ Sum.elim u v t ^ m) -
            mon.prod (fun t m ↦ Sum.elim u' v' t ^ m)|
        ≤ |(Q_C.coeff mon : ℝ)| *
            ((∑ t ∈ mon.support, (mon t : ℝ)) *
              (D₁ * B₀ ^ M.sys.wt l₀ * R ^ (M.sys.wt l₀ - 1) +
                B₀ ^ M.sys.wt l₀ * C₀ * c * R ^ ((M.sys.wt l₀ : ℝ) - 5 / 3))) :=
          mul_le_mul_of_nonneg_left hmon_diff (abs_nonneg _)
      _ = |(Q_C.coeff mon : ℝ)| * (∑ t ∈ mon.support, (mon t : ℝ)) *
            (D₁ * B₀ ^ M.sys.wt l₀ * R ^ (M.sys.wt l₀ - 1) +
              B₀ ^ M.sys.wt l₀ * C₀ * c * R ^ ((M.sys.wt l₀ : ℝ) - 5 / 3)) := by ring
  calc ∑ mon ∈ Q_C.support,
        |(MvPolynomial.aeval (Sum.elim u v)) (MvPolynomial.monomial mon (Q_C.coeff mon)) -
          (MvPolynomial.aeval (Sum.elim u' v')) (MvPolynomial.monomial mon (Q_C.coeff mon))|
      ≤ ∑ mon ∈ Q_C.support,
          |(Q_C.coeff mon : ℝ)| * (∑ t ∈ mon.support, (mon t : ℝ)) *
            (D₁ * B₀ ^ M.sys.wt l₀ * R ^ (M.sys.wt l₀ - 1) +
              B₀ ^ M.sys.wt l₀ * C₀ * c * R ^ ((M.sys.wt l₀ : ℝ) - 5 / 3)) :=
        Finset.sum_le_sum hterm
    _ = M_Q * (D₁ * B₀ ^ M.sys.wt l₀ * R ^ (M.sys.wt l₀ - 1) +
          B₀ ^ M.sys.wt l₀ * C₀ * c * R ^ ((M.sys.wt l₀ : ℝ) - 5 / 3)) := by
        dsimp only [M_Q]; rw [Finset.sum_mul]
    _ = M_Q * (D₁ * B₀ ^ M.sys.wt l₀) * R ^ (M.sys.wt l₀ - 1) +
          M_Q * (B₀ ^ M.sys.wt l₀ * C₀) * c * R ^ ((M.sys.wt l₀ : ℝ) - 5 / 3) := by ring

/-- **Carnot block-compression error bound**: replacing each block of cost `≤ R^(2/3)` by a
compressed block with the same `contCost` and identical weight-`≤ 2` Carnot evaluation changes
coordinate `l` by at most `C * R ^ (wt l - 2/3)`. -/
private lemma evalCarnot_block_compress_diff {G : Type*} [Group G] {r : ℕ}
    (M : HallGroup G r) {k : ℕ} (s : Fin k → G) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (R : ℝ), 1 ≤ R →
      ∀ (blocks : List (List (Fin k × ℝ) × List (Fin k × ℝ))),
        (∀ bp ∈ blocks, (∀ p ∈ bp.1, 0 ≤ p.2) ∧ (∀ p ∈ bp.2, 0 ≤ p.2) ∧
          contCost bp.2 = contCost bp.1 ∧
          (bp.1 = bp.2 ∨ contCost bp.1 ≤ R ^ ((2 : ℝ) / 3)) ∧
          (∀ j : Fin M.sys.dim, M.sys.wt j ≤ 2 →
            M.evalCarnot s bp.1 j = M.evalCarnot s bp.2 j)) →
        (blocks.length : ℝ) ≤ 3 * R ^ ((1 : ℝ) / 3) →
        (blocks.map fun bp ↦ contCost bp.1).sum ≤ R →
        ∀ l : Fin M.sys.dim,
          |M.evalCarnot s (blocks.map Prod.fst).flatten l -
            M.evalCarnot s (blocks.map Prod.snd).flatten l| ≤
          C * R ^ ((M.sys.wt l : ℝ) - (2 : ℝ) / 3) := by
  classical
  obtain ⟨B₀, hB₀1, hB₀⟩ := M.evalCarnot_coord_bound s
  have hind : ∀ n : ℕ, n ≤ M.sys.dim →
      ∃ C : ℝ, 1 ≤ C ∧ ∀ (R : ℝ), 1 ≤ R →
        ∀ (blocks : List (List (Fin k × ℝ) × List (Fin k × ℝ))),
          (∀ bp ∈ blocks, (∀ p ∈ bp.1, 0 ≤ p.2) ∧ (∀ p ∈ bp.2, 0 ≤ p.2) ∧
            contCost bp.2 = contCost bp.1 ∧
            (bp.1 = bp.2 ∨ contCost bp.1 ≤ R ^ ((2 : ℝ) / 3)) ∧
            (∀ j : Fin M.sys.dim, M.sys.wt j ≤ 2 →
              M.evalCarnot s bp.1 j = M.evalCarnot s bp.2 j)) →
          (blocks.length : ℝ) ≤ 3 * R ^ ((1 : ℝ) / 3) →
          (blocks.map fun bp ↦ contCost bp.1).sum ≤ R →
          ∀ l : Fin M.sys.dim, l.val < n →
            |M.evalCarnot s (blocks.map Prod.fst).flatten l -
              M.evalCarnot s (blocks.map Prod.snd).flatten l| ≤
            C * R ^ ((M.sys.wt l : ℝ) - (2 : ℝ) / 3) := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨1, le_rfl, fun _ _ _ _ _ _ l hl ↦ (Nat.not_lt_zero _ hl).elim⟩
    | succ n ih =>
      intro hn
      obtain ⟨C₀, hC₀1, hih⟩ := ih (Nat.le_of_succ_le hn)
      let l₀ : Fin M.sys.dim := ⟨n, hn⟩
      by_cases hw2 : M.sys.wt l₀ ≤ 2
      · refine ⟨C₀, hC₀1, fun R hR blocks hblks hlen hsum l hl ↦ ?_⟩
        by_cases hlt : l.val < n
        · exact hih R hR blocks hblks hlen hsum l hlt
        · have heq : l = l₀ := Fin.ext (by dsimp only [l₀]; omega)
          subst heq
          rw [evalCarnot_block_eq_of_wt_le_two M s blocks (fun bp hbp ↦ (hblks bp hbp).2.2.2.2)
            l₀ hw2, sub_self, abs_zero]
          have hR_nn : 0 ≤ R := by linarith
          positivity
      · let Q_C := M.carnotPoly l₀ - MvPolynomial.X (Sum.inl l₀) - MvPolynomial.X (Sum.inr l₀)
        let M_Q : ℝ := ∑ mon ∈ Q_C.support,
          |(Q_C.coeff mon : ℝ)| * (∑ t ∈ mon.support, (mon t : ℝ))
        have hMQ_nn : 0 ≤ M_Q := Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
        let K₁ : ℝ := 2 * B₀ + M_Q * (2 * B₀ * B₀ ^ M.sys.wt l₀)
        let K₂ : ℝ := M_Q * (B₀ ^ M.sys.wt l₀ * C₀)
        have hK₁_nn : 0 ≤ K₁ := by positivity
        have hK₂_nn : 0 ≤ K₂ := by positivity
        let C₁ : ℝ := max C₀ (3 * K₁ + K₂)
        have hC₁1 : 1 ≤ C₁ := le_trans hC₀1 (le_max_left _ _)
        have hlist : ∀ (R : ℝ), 1 ≤ R →
            ∀ (bs : List (List (Fin k × ℝ) × List (Fin k × ℝ))),
              (∀ bp ∈ bs, (∀ p ∈ bp.1, 0 ≤ p.2) ∧ (∀ p ∈ bp.2, 0 ≤ p.2) ∧
                contCost bp.2 = contCost bp.1 ∧
                (bp.1 = bp.2 ∨ contCost bp.1 ≤ R ^ ((2 : ℝ) / 3)) ∧
                (∀ j : Fin M.sys.dim, M.sys.wt j ≤ 2 →
                  M.evalCarnot s bp.1 j = M.evalCarnot s bp.2 j)) →
              (bs.length : ℝ) ≤ 3 * R ^ ((1 : ℝ) / 3) →
              (bs.map fun bp ↦ contCost bp.1).sum ≤ R →
              |M.evalCarnot s (bs.map Prod.fst).flatten l₀ -
                M.evalCarnot s (bs.map Prod.snd).flatten l₀| ≤
              K₁ * (bs.length : ℝ) * R ^ (M.sys.wt l₀ - 1) +
                K₂ * (bs.map fun bp ↦ contCost bp.1).sum * R ^ ((M.sys.wt l₀ : ℝ) - 5 / 3) := by
          intro R hR bs
          have hR_pos : 0 < R := by linarith
          induction bs with
          | nil =>
            intro _ _ _
            simp only [List.map_nil, List.flatten_nil, sub_self, abs_zero, List.length_nil,
              Nat.cast_zero, mul_zero, zero_mul, List.sum_nil, add_zero, le_refl]
          | cons bp rest ihrest =>
            intro hbs hlen hsum
            have hbp := hbs bp (by simp)
            have hrest_bs := fun b hb ↦ hbs b (List.mem_cons_of_mem _ hb)
            have hc_nn : 0 ≤ contCost bp.1 := contCost_nonneg bp.1 hbp.1
            have hTrest_nn : 0 ≤ (rest.map fun b ↦ contCost b.1).sum :=
              List.sum_nonneg fun x hx ↦ by
                obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
                exact contCost_nonneg b.1 (hrest_bs b hb).1
            have hsum_split : (bp :: rest |>.map fun b ↦ contCost b.1).sum =
                contCost bp.1 + (rest.map fun b ↦ contCost b.1).sum := rfl
            have hc_le_R : contCost bp.1 ≤ R := by linarith
            have hTrest_le_R : (rest.map fun b ↦ contCost b.1).sum ≤ R := by linarith
            have hlen_rest : (rest.length : ℝ) ≤ 3 * R ^ ((1 : ℝ) / 3) := by
              have : (rest.length : ℝ) + 1 = ((bp :: rest).length : ℝ) := by simp
              linarith
            have hih_r := ihrest hrest_bs hlen_rest hTrest_le_R
            let u := M.evalCarnot s bp.1
            let u' := M.evalCarnot s bp.2
            let v := M.evalCarnot s (rest.map Prod.fst).flatten
            let v' := M.evalCarnot s (rest.map Prod.snd).flatten
            let c := contCost bp.1
            have hu_bd : ∀ i, |u i| ≤ B₀ * c ^ M.sys.wt i := fun i ↦ hB₀ bp.1 hbp.1 i
            have hu'_bd : ∀ i, |u' i| ≤ B₀ * c ^ M.sys.wt i := fun i ↦ by
              have h := hB₀ bp.2 hbp.2.1 i; rwa [hbp.2.2.1] at h
            have hrest1_nn : ∀ p ∈ (rest.map Prod.fst).flatten, 0 ≤ p.2 := fun p hp ↦ by
              obtain ⟨blk, hblk, hpb⟩ := List.mem_flatten.mp hp
              obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hblk
              exact (hrest_bs b hb).1 p hpb
            have hrest2_nn : ∀ p ∈ (rest.map Prod.snd).flatten, 0 ≤ p.2 := fun p hp ↦ by
              obtain ⟨blk, hblk, hpb⟩ := List.mem_flatten.mp hp
              obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hblk
              exact (hrest_bs b hb).2.1 p hpb
            have hrest1_cost : contCost (rest.map Prod.fst).flatten =
                (rest.map fun b ↦ contCost b.1).sum := by rw [contCost_flatten, List.map_map]; rfl
            have hrest2_cost : contCost (rest.map Prod.snd).flatten =
                (rest.map fun b ↦ contCost b.1).sum := by
              rw [contCost_flatten, List.map_map]
              congr 1; exact List.map_congr_left fun b hb ↦ (hrest_bs b hb).2.2.1
            have hv_bd : ∀ j, |v j| ≤ B₀ * R ^ M.sys.wt j := fun j ↦ by
              have h := hB₀ _ hrest1_nn j; rw [hrest1_cost] at h
              exact h.trans (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ hTrest_nn hTrest_le_R _) (by positivity))
            have hv'_bd : ∀ j, |v' j| ≤ B₀ * R ^ M.sys.wt j := fun j ↦ by
              have h := hB₀ _ hrest2_nn j; rw [hrest2_cost] at h
              exact h.trans (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ hTrest_nn hTrest_le_R _) (by positivity))
            have hu_diff : ∀ i : Fin M.sys.dim, |u i - u' i| ≤ 2 * B₀ * R ^ (M.sys.wt i - 1) := by
              intro i
              by_cases hwi2 : M.sys.wt i ≤ 2
              · dsimp only [u, u']; rw [hbp.2.2.2.2 i hwi2, sub_self, abs_zero]; positivity
              · rcases hbp.2.2.2.1 with heq | hc_small
                · have : u i = u' i := by dsimp only [u, u']; rw [heq]
                  rw [this, sub_self, abs_zero]; positivity
                · have hwi3 : 3 ≤ M.sys.wt i := by omega
                  have hpow_le : c ^ M.sys.wt i ≤ R ^ (M.sys.wt i - 1) := by
                    calc c ^ M.sys.wt i
                        ≤ (R ^ ((2 : ℝ) / 3)) ^ M.sys.wt i :=
                          pow_le_pow_left₀ hc_nn hc_small _
                      _ = R ^ (((2 : ℝ) / 3) * (M.sys.wt i : ℝ)) := by
                          rw [← Real.rpow_natCast (R ^ ((2 : ℝ) / 3)), ← Real.rpow_mul hR_pos.le]
                      _ ≤ R ^ ((M.sys.wt i - 1 : ℕ) : ℝ) := by
                          refine Real.rpow_le_rpow_of_exponent_le hR ?_
                          rw [Nat.cast_sub (by omega : 1 ≤ M.sys.wt i), Nat.cast_one]
                          have h3 : (3 : ℝ) ≤ (M.sys.wt i : ℝ) := by exact_mod_cast hwi3
                          linarith
                      _ = R ^ (M.sys.wt i - 1) := Real.rpow_natCast R _
                  calc |u i - u' i| ≤ |u i| + |u' i| := abs_sub _ _
                    _ ≤ B₀ * c ^ M.sys.wt i + B₀ * c ^ M.sys.wt i := add_le_add (hu_bd i) (hu'_bd i)
                    _ = 2 * B₀ * c ^ M.sys.wt i := by ring
                    _ ≤ 2 * B₀ * R ^ (M.sys.wt i - 1) :=
                        mul_le_mul_of_nonneg_left hpow_le (by positivity)
            have hQ_bd := aeval_carnotPoly_sub_X_diff M l₀ hB₀1 (by positivity : (0 : ℝ) ≤ 2 * B₀)
              (by linarith : (0 : ℝ) ≤ C₀) hR hc_nn hc_le_R u u' v v' hu_bd hu'_bd hv_bd hv'_bd
              hu_diff (fun j hj ↦ hih R hR rest hrest_bs hlen_rest hTrest_le_R j hj)
            have hdecomp : M.evalCarnot s ((bp :: rest).map Prod.fst).flatten l₀ -
                M.evalCarnot s ((bp :: rest).map Prod.snd).flatten l₀ =
                (u l₀ - u' l₀) + (v l₀ - v' l₀) +
                  (MvPolynomial.aeval (Sum.elim u v) Q_C -
                    MvPolynomial.aeval (Sum.elim u' v') Q_C) := by
              simp only [List.map_cons, List.flatten_cons, M.evalCarnot_append]
              dsimp only [HallGroup.carnotMul_def, Q_C, u, u', v, v']
              simp only [map_sub, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr]
              ring
            rw [hdecomp]
            have hlen_c : ((bp :: rest).length : ℝ) = (rest.length : ℝ) + 1 := by simp
            calc |(u l₀ - u' l₀) + (v l₀ - v' l₀) +
                    (MvPolynomial.aeval (Sum.elim u v) Q_C -
                      MvPolynomial.aeval (Sum.elim u' v') Q_C)|
                ≤ 2 * B₀ * R ^ (M.sys.wt l₀ - 1) +
                    (K₁ * (rest.length : ℝ) * R ^ (M.sys.wt l₀ - 1) +
                      K₂ * (rest.map fun b ↦ contCost b.1).sum *
                        R ^ ((M.sys.wt l₀ : ℝ) - 5 / 3)) +
                    (M_Q * (2 * B₀ * B₀ ^ M.sys.wt l₀) * R ^ (M.sys.wt l₀ - 1) +
                      M_Q * (B₀ ^ M.sys.wt l₀ * C₀) * c * R ^ ((M.sys.wt l₀ : ℝ) - 5 / 3)) :=
                  ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
                    (add_le_add (add_le_add (hu_diff l₀) hih_r) hQ_bd)
              _ = K₁ * ((bp :: rest).length : ℝ) * R ^ (M.sys.wt l₀ - 1) +
                    K₂ * ((bp :: rest).map fun b ↦ contCost b.1).sum *
                      R ^ ((M.sys.wt l₀ : ℝ) - 5 / 3) := by
                  rw [hlen_c, hsum_split]; dsimp only [K₁, K₂, c]; ring
        refine ⟨C₁, hC₁1, fun R hR blocks hblks hlen hsum l hl ↦ ?_⟩
        by_cases hlt : l.val < n
        · exact (hih R hR blocks hblks hlen hsum l hlt).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        · have heq : l = l₀ := Fin.ext (by dsimp only [l₀]; omega)
          subst heq
          have hR_pos : 0 < R := by linarith
          have h1 : R ^ ((1 : ℝ) / 3) * R ^ (M.sys.wt l₀ - 1) =
              R ^ ((M.sys.wt l₀ : ℝ) - (2 : ℝ) / 3) := by
            rw [← Real.rpow_natCast R (M.sys.wt l₀ - 1), ← Real.rpow_add hR_pos,
              Nat.cast_sub (M.sys.wt_pos l₀), Nat.cast_one]
            congr 1; ring
          have h2 : R * R ^ ((M.sys.wt l₀ : ℝ) - 5 / 3) =
              R ^ ((M.sys.wt l₀ : ℝ) - (2 : ℝ) / 3) := by
            conv_lhs => arg 1; rw [← Real.rpow_one R]
            rw [← Real.rpow_add hR_pos]
            congr 1; ring
          calc |M.evalCarnot s (blocks.map Prod.fst).flatten l₀ -
                  M.evalCarnot s (blocks.map Prod.snd).flatten l₀|
              ≤ K₁ * (blocks.length : ℝ) * R ^ (M.sys.wt l₀ - 1) +
                  K₂ * (blocks.map fun bp ↦ contCost bp.1).sum *
                    R ^ ((M.sys.wt l₀ : ℝ) - 5 / 3) := hlist R hR blocks hblks hlen hsum
            _ ≤ K₁ * (3 * R ^ ((1 : ℝ) / 3)) * R ^ (M.sys.wt l₀ - 1) +
                  K₂ * R * R ^ ((M.sys.wt l₀ : ℝ) - 5 / 3) :=
                add_le_add
                  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlen hK₁_nn)
                    (by positivity))
                  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hK₂_nn)
                    (by positivity))
            _ = (3 * K₁ + K₂) * R ^ ((M.sys.wt l₀ : ℝ) - (2 : ℝ) / 3) := by
                have h3 : K₁ * (3 * R ^ ((1 : ℝ) / 3)) * R ^ (M.sys.wt l₀ - 1) =
                    3 * K₁ * (R ^ ((1 : ℝ) / 3) * R ^ (M.sys.wt l₀ - 1)) := by ring
                rw [h3, h1, mul_assoc K₂, h2]; ring
            _ ≤ C₁ * R ^ ((M.sys.wt l₀ : ℝ) - (2 : ℝ) / 3) :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  obtain ⟨C, hC1, hC⟩ := hind M.sys.dim le_rfl
  exact ⟨C, hC1, fun R hR blocks hblks hlen hsum l ↦ hC R hR blocks hblks hlen hsum l l.isLt⟩

/-- **Carnot floor-rounding error bound**: rounding every piece duration `t` down to `⌊t⌋₊` in a
piecewise-ray list of length `≤ M_len * R^(1/3)` and total cost `≤ R` changes coordinate `l` by
at most `C * R ^ (wt l - 2/3)`. -/
private lemma evalCarnot_floor_diff {G : Type*} [Group G] {r : ℕ}
    (M : HallGroup G r) {k : ℕ} (s : Fin k → G) (M_len : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (R : ℝ), 1 ≤ R →
      ∀ (xs : List (Fin k × ℝ)),
        (∀ p ∈ xs, 0 ≤ p.2) →
        (xs.length : ℝ) ≤ M_len * R ^ ((1 : ℝ) / 3) →
        contCost xs ≤ R →
        ∀ l : Fin M.sys.dim,
          |M.evalCarnot s xs l - M.evalCarnot s (xs.map fun p ↦ (p.1, (⌊p.2⌋₊ : ℝ))) l| ≤
          C * R ^ ((M.sys.wt l : ℝ) - (2 : ℝ) / 3) := by
  classical
  obtain ⟨B₀, hB₀1, hB₀⟩ := M.evalCarnot_coord_bound s
  let B_ray : ℝ := 1 + ∑ i : Fin k, ∑ l : Fin M.sys.dim,
    |((M.powPoly (s i) l).coeff (M.sys.wt l) : ℝ)| * (M.sys.wt l : ℝ)
  have hBray1 : 1 ≤ B_ray := by
    dsimp only [B_ray]
    have hnn : 0 ≤ ∑ i : Fin k, ∑ l : Fin M.sys.dim,
        |((M.powPoly (s i) l).coeff (M.sys.wt l) : ℝ)| * (M.sys.wt l : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  have hray_diff : ∀ (i : Fin k) (t R : ℝ), 0 ≤ t → t ≤ R → ∀ l : Fin M.sys.dim,
      |M.carnotRay (s i) t l - M.carnotRay (s i) (⌊t⌋₊ : ℝ) l| ≤
        B_ray * R ^ (M.sys.wt l - 1) := by
    intro i t R ht htR l
    dsimp only [HallGroup.carnotRay_def]
    rw [← mul_sub, abs_mul]
    have hfl_nn : (0 : ℝ) ≤ (⌊t⌋₊ : ℝ) := Nat.cast_nonneg _
    have hfl_le : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht
    have hsub_le : |t - (⌊t⌋₊ : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (by linarith)]
      linarith [Nat.lt_floor_add_one t]
    have hmax_le : max |t| |(⌊t⌋₊ : ℝ)| ≤ R := by
      rw [abs_of_nonneg ht, abs_of_nonneg hfl_nn]
      exact max_le htR (hfl_le.trans htR)
    have hpow_diff : |t ^ M.sys.wt l - (⌊t⌋₊ : ℝ) ^ M.sys.wt l| ≤
        (M.sys.wt l : ℝ) * R ^ (M.sys.wt l - 1) := by
      calc |t ^ M.sys.wt l - (⌊t⌋₊ : ℝ) ^ M.sys.wt l|
          ≤ (M.sys.wt l : ℝ) * |t - (⌊t⌋₊ : ℝ)| * (max |t| |(⌊t⌋₊ : ℝ)|) ^ (M.sys.wt l - 1) :=
            abs_pow_sub_pow_le t (⌊t⌋₊ : ℝ) (M.sys.wt l)
        _ ≤ (M.sys.wt l : ℝ) * 1 * R ^ (M.sys.wt l - 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsub_le (Nat.cast_nonneg _))
              (pow_le_pow_left₀ (le_trans (abs_nonneg _) (le_max_left _ _)) hmax_le _)
              (pow_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) _) (by positivity)
        _ = (M.sys.wt l : ℝ) * R ^ (M.sys.wt l - 1) := by ring
    have hcoeff_le : |((M.powPoly (s i) l).coeff (M.sys.wt l) : ℝ)| * (M.sys.wt l : ℝ) ≤ B_ray := by
      dsimp only [B_ray]
      have h1 : |((M.powPoly (s i) l).coeff (M.sys.wt l) : ℝ)| * (M.sys.wt l : ℝ) ≤
          ∑ l' : Fin M.sys.dim,
            |((M.powPoly (s i) l').coeff (M.sys.wt l') : ℝ)| * (M.sys.wt l' : ℝ) :=
        Finset.single_le_sum
          (f := fun l' ↦ |((M.powPoly (s i) l').coeff (M.sys.wt l') : ℝ)| * (M.sys.wt l' : ℝ))
          (fun _ _ ↦ by positivity) (Finset.mem_univ l)
      have h2 : (∑ l' : Fin M.sys.dim,
            |((M.powPoly (s i) l').coeff (M.sys.wt l') : ℝ)| * (M.sys.wt l' : ℝ)) ≤
          ∑ i' : Fin k, ∑ l' : Fin M.sys.dim,
            |((M.powPoly (s i') l').coeff (M.sys.wt l') : ℝ)| * (M.sys.wt l' : ℝ) :=
        Finset.single_le_sum
          (f := fun i' ↦ ∑ l' : Fin M.sys.dim,
            |((M.powPoly (s i') l').coeff (M.sys.wt l') : ℝ)| * (M.sys.wt l' : ℝ))
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ i)
      linarith
    calc |((M.powPoly (s i) l).coeff (M.sys.wt l) : ℝ)| *
            |t ^ M.sys.wt l - (⌊t⌋₊ : ℝ) ^ M.sys.wt l|
        ≤ |((M.powPoly (s i) l).coeff (M.sys.wt l) : ℝ)| *
            ((M.sys.wt l : ℝ) * R ^ (M.sys.wt l - 1)) :=
          mul_le_mul_of_nonneg_left hpow_diff (abs_nonneg _)
      _ = (|((M.powPoly (s i) l).coeff (M.sys.wt l) : ℝ)| * (M.sys.wt l : ℝ)) *
            R ^ (M.sys.wt l - 1) := by ring
      _ ≤ B_ray * R ^ (M.sys.wt l - 1) :=
          mul_le_mul_of_nonneg_right hcoeff_le (pow_nonneg (ht.trans htR) _)
  have hind : ∀ n : ℕ, n ≤ M.sys.dim →
      ∃ C : ℝ, 1 ≤ C ∧ ∀ (R : ℝ), 1 ≤ R →
        ∀ (xs : List (Fin k × ℝ)),
          (∀ p ∈ xs, 0 ≤ p.2) →
          (xs.length : ℝ) ≤ M_len * R ^ ((1 : ℝ) / 3) →
          contCost xs ≤ R →
          ∀ l : Fin M.sys.dim, l.val < n →
            |M.evalCarnot s xs l - M.evalCarnot s (xs.map fun p ↦ (p.1, (⌊p.2⌋₊ : ℝ))) l| ≤
            C * R ^ ((M.sys.wt l : ℝ) - (2 : ℝ) / 3) := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨1, le_rfl, fun _ _ _ _ _ _ l hl ↦ (Nat.not_lt_zero _ hl).elim⟩
    | succ n ih =>
      intro hn
      obtain ⟨C₀, hC₀1, hih⟩ := ih (Nat.le_of_succ_le hn)
      let l₀ : Fin M.sys.dim := ⟨n, hn⟩
      let Q_C := M.carnotPoly l₀ - MvPolynomial.X (Sum.inl l₀) - MvPolynomial.X (Sum.inr l₀)
      let M_Q : ℝ := ∑ mon ∈ Q_C.support,
        |(Q_C.coeff mon : ℝ)| * (∑ t ∈ mon.support, (mon t : ℝ))
      have hMQ_nn : 0 ≤ M_Q := Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      let K₁ : ℝ := B_ray + M_Q * (B_ray * B₀ ^ M.sys.wt l₀)
      let K₂ : ℝ := M_Q * (B₀ ^ M.sys.wt l₀ * C₀)
      have hK₁_nn : 0 ≤ K₁ := by positivity
      have hK₂_nn : 0 ≤ K₂ := by positivity
      let C₁ : ℝ := max C₀ (K₁ * M_len + K₂)
      have hC₁1 : 1 ≤ C₁ := le_trans hC₀1 (le_max_left _ _)
      have hlist : ∀ (R : ℝ), 1 ≤ R →
          ∀ (xs : List (Fin k × ℝ)),
            (∀ p ∈ xs, 0 ≤ p.2) →
            (xs.length : ℝ) ≤ M_len * R ^ ((1 : ℝ) / 3) →
            contCost xs ≤ R →
            |M.evalCarnot s xs l₀ - M.evalCarnot s (xs.map fun p ↦ (p.1, (⌊p.2⌋₊ : ℝ))) l₀| ≤
            K₁ * (xs.length : ℝ) * R ^ (M.sys.wt l₀ - 1) +
              K₂ * contCost xs * R ^ ((M.sys.wt l₀ : ℝ) - 5 / 3) := by
        intro R hR xs
        have hR_pos : 0 < R := by linarith
        induction xs with
        | nil =>
          intro _ _ _
          simp only [List.map_nil, sub_self, abs_zero, List.length_nil, Nat.cast_zero, mul_zero,
            zero_mul, contCost_nil, add_zero, le_refl]
        | cons p rest ihrest =>
          intro hnn hlen hcost
          have hp_nn : 0 ≤ p.2 := hnn p (by simp)
          have hrest_nn : ∀ q ∈ rest, 0 ≤ q.2 := fun q hq ↦ hnn q (List.mem_cons_of_mem _ hq)
          have hrest_cost_nn : 0 ≤ contCost rest := contCost_nonneg rest hrest_nn
          have hcost_split : contCost (p :: rest) = p.2 + contCost rest := rfl
          have hp_le_R : p.2 ≤ R := by linarith
          have hrest_cost_le : contCost rest ≤ R := by linarith
          have hlen_rest : (rest.length : ℝ) ≤ M_len * R ^ ((1 : ℝ) / 3) := by
            have : (rest.length : ℝ) + 1 = ((p :: rest).length : ℝ) := by simp
            linarith
          have hih_r := ihrest hrest_nn hlen_rest hrest_cost_le
          let u := M.carnotRay (s p.1) p.2
          let u' := M.carnotRay (s p.1) (⌊p.2⌋₊ : ℝ)
          let v := M.evalCarnot s rest
          let v' := M.evalCarnot s (rest.map fun q ↦ (q.1, (⌊q.2⌋₊ : ℝ)))
          have hfl_p_le : (⌊p.2⌋₊ : ℝ) ≤ p.2 := Nat.floor_le hp_nn
          have hfl_p_nn : (0 : ℝ) ≤ (⌊p.2⌋₊ : ℝ) := Nat.cast_nonneg _
          have hu_bd : ∀ i, |u i| ≤ B₀ * p.2 ^ M.sys.wt i := fun i ↦ by
            have h := hB₀ [p] (fun q hq ↦ by simpa using (List.mem_singleton.mp hq) ▸ hp_nn) i
            simpa [u, M.carnotMul_zero, contCost_def] using h
          have hu'_bd : ∀ i, |u' i| ≤ B₀ * p.2 ^ M.sys.wt i := fun i ↦ by
            have h := hB₀ [(p.1, (⌊p.2⌋₊ : ℝ))]
              (fun q hq ↦ by simpa using (List.mem_singleton.mp hq) ▸ hfl_p_nn) i
            have h' : |u' i| ≤ B₀ * (⌊p.2⌋₊ : ℝ) ^ M.sys.wt i := by
              simpa [u', M.carnotMul_zero, contCost_def] using h
            exact h'.trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hfl_p_nn hfl_p_le _) (by positivity))
          have hrest_fl_nn : ∀ q ∈ rest.map (fun q ↦ (q.1, (⌊q.2⌋₊ : ℝ))), 0 ≤ q.2 := by
            rintro _ hq; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hq; exact Nat.cast_nonneg _
          have hv_bd : ∀ j, |v j| ≤ B₀ * R ^ M.sys.wt j := fun j ↦
            (hB₀ rest hrest_nn j).trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hrest_cost_nn hrest_cost_le _) (by positivity))
          have hv'_bd : ∀ j, |v' j| ≤ B₀ * R ^ M.sys.wt j := fun j ↦
            (hB₀ _ hrest_fl_nn j).trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (contCost_nonneg _ hrest_fl_nn)
                ((contCost_map_floor_le rest hrest_nn).trans hrest_cost_le) _) (by positivity))
          have hQ_bd := aeval_carnotPoly_sub_X_diff M l₀ hB₀1 (by linarith : (0 : ℝ) ≤ B_ray)
            (by linarith : (0 : ℝ) ≤ C₀) hR hp_nn hp_le_R u u' v v' hu_bd hu'_bd hv_bd hv'_bd
            (hray_diff p.1 p.2 R hp_nn hp_le_R)
            (fun j hj ↦ hih R hR rest hrest_nn hlen_rest hrest_cost_le j hj)
          have hdecomp : M.evalCarnot s (p :: rest) l₀ -
              M.evalCarnot s ((p :: rest).map fun q ↦ (q.1, (⌊q.2⌋₊ : ℝ))) l₀ =
              (u l₀ - u' l₀) + (v l₀ - v' l₀) +
                (MvPolynomial.aeval (Sum.elim u v) Q_C -
                  MvPolynomial.aeval (Sum.elim u' v') Q_C) := by
            simp only [List.map_cons, M.evalCarnot_cons]
            dsimp only [HallGroup.carnotMul_def, Q_C, u, u', v, v']
            simp only [map_sub, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr]
            ring
          rw [hdecomp]
          have hlen_c : ((p :: rest).length : ℝ) = (rest.length : ℝ) + 1 := by simp
          calc |(u l₀ - u' l₀) + (v l₀ - v' l₀) +
                  (MvPolynomial.aeval (Sum.elim u v) Q_C -
                    MvPolynomial.aeval (Sum.elim u' v') Q_C)|
              ≤ B_ray * R ^ (M.sys.wt l₀ - 1) +
                  (K₁ * (rest.length : ℝ) * R ^ (M.sys.wt l₀ - 1) +
                    K₂ * contCost rest * R ^ ((M.sys.wt l₀ : ℝ) - 5 / 3)) +
                  (M_Q * (B_ray * B₀ ^ M.sys.wt l₀) * R ^ (M.sys.wt l₀ - 1) +
                    M_Q * (B₀ ^ M.sys.wt l₀ * C₀) * p.2 * R ^ ((M.sys.wt l₀ : ℝ) - 5 / 3)) :=
                ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
                  (add_le_add (add_le_add (hray_diff p.1 p.2 R hp_nn hp_le_R l₀) hih_r) hQ_bd)
            _ = K₁ * ((p :: rest).length : ℝ) * R ^ (M.sys.wt l₀ - 1) +
                  K₂ * contCost (p :: rest) * R ^ ((M.sys.wt l₀ : ℝ) - 5 / 3) := by
                rw [hlen_c, hcost_split]; dsimp only [K₁, K₂]; ring
      refine ⟨C₁, hC₁1, fun R hR xs hnn hlen hcost l hl ↦ ?_⟩
      by_cases hlt : l.val < n
      · exact (hih R hR xs hnn hlen hcost l hlt).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      · have heq : l = l₀ := Fin.ext (by dsimp only [l₀]; omega)
        subst heq
        have hR_pos : 0 < R := by linarith
        have h1 : R ^ ((1 : ℝ) / 3) * R ^ (M.sys.wt l₀ - 1) =
            R ^ ((M.sys.wt l₀ : ℝ) - (2 : ℝ) / 3) := by
          rw [← Real.rpow_natCast R (M.sys.wt l₀ - 1), ← Real.rpow_add hR_pos,
            Nat.cast_sub (M.sys.wt_pos l₀), Nat.cast_one]
          congr 1; ring
        have h2 : R * R ^ ((M.sys.wt l₀ : ℝ) - 5 / 3) =
            R ^ ((M.sys.wt l₀ : ℝ) - (2 : ℝ) / 3) := by
          conv_lhs => arg 1; rw [← Real.rpow_one R]
          rw [← Real.rpow_add hR_pos]
          congr 1; ring
        calc |M.evalCarnot s xs l₀ - M.evalCarnot s (xs.map fun p ↦ (p.1, (⌊p.2⌋₊ : ℝ))) l₀|
            ≤ K₁ * (xs.length : ℝ) * R ^ (M.sys.wt l₀ - 1) +
                K₂ * contCost xs * R ^ ((M.sys.wt l₀ : ℝ) - 5 / 3) :=
              hlist R hR xs hnn hlen hcost
          _ ≤ K₁ * (M_len * R ^ ((1 : ℝ) / 3)) * R ^ (M.sys.wt l₀ - 1) +
                K₂ * R * R ^ ((M.sys.wt l₀ : ℝ) - 5 / 3) :=
              add_le_add
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlen hK₁_nn)
                  (by positivity))
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcost hK₂_nn)
                  (by positivity))
          _ = (K₁ * M_len + K₂) * R ^ ((M.sys.wt l₀ : ℝ) - (2 : ℝ) / 3) := by
              have h3 : K₁ * (M_len * R ^ ((1 : ℝ) / 3)) * R ^ (M.sys.wt l₀ - 1) =
                  K₁ * M_len * (R ^ ((1 : ℝ) / 3) * R ^ (M.sys.wt l₀ - 1)) := by ring
              rw [h3, h1, mul_assoc K₂, h2]; ring
          _ ≤ C₁ * R ^ ((M.sys.wt l₀ : ℝ) - (2 : ℝ) / 3) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  obtain ⟨C, hC1, hC⟩ := hind M.sys.dim le_rfl
  exact ⟨C, hC1, fun R hR xs hnn hlen hcost l ↦ hC R hR xs hnn hlen hcost l l.isLt⟩

end BlockCompressionAndRounding

section ReverseSandwich

private lemma pow_mem_wordBall {G : Type*} [Group G] [DecidableEq G] {S : Finset G}
    {a : G} (ha : a ∈ Group.symmUnitFinset S) :
    ∀ m : ℕ, a ^ m ∈ Group.wordBall S m
  | 0 => by simp [Group.wordBall_zero]
  | m + 1 => by
    rw [pow_succ, Group.wordBall_add, Group.wordBall_one]
    exact Finset.mul_mem_mul (pow_mem_wordBall ha m) ha

private lemma prod_pow_mem_wordBall {G : Type*} [Group G] [DecidableEq G] {S : Finset G}
    {k : ℕ} (s : Fin k → G) (hs : ∀ i : Fin k, s i ∈ Group.symmUnitFinset S) :
    ∀ L : List (Fin k × ℕ),
      (L.map fun p ↦ (s p.1) ^ p.2).prod ∈ Group.wordBall S (L.map Prod.snd).sum
  | [] => by simp [Group.wordBall_zero]
  | p :: rest => by
    simp only [List.map_cons, List.prod_cons, List.sum_cons, Group.wordBall_add]
    exact Finset.mul_mem_mul (pow_mem_wordBall (hs p.1) p.2) (prod_pow_mem_wordBall s hs rest)

private lemma exists_compressed_blocks {G : Type*} [Group G] {r : ℕ} (M : HallGroup G r)
    {k : ℕ} (s : Fin k → G) (B : ℝ) :
    ∀ (raw : List (List (Fin k × ℝ))),
      (∀ blk ∈ raw, (∀ p ∈ blk, 0 ≤ p.2) ∧ (contCost blk ≤ B ∨ ∃ q, blk = [q])) →
      ∃ blocks : List (List (Fin k × ℝ) × List (Fin k × ℝ)),
        blocks.map Prod.fst = raw ∧
        (∀ bp ∈ blocks, (∀ p ∈ bp.1, 0 ≤ p.2) ∧ (∀ p ∈ bp.2, 0 ≤ p.2) ∧
          contCost bp.2 = contCost bp.1 ∧
          (bp.1 = bp.2 ∨ contCost bp.1 ≤ B) ∧
          bp.2.length ≤ max (k * (M.sys.dim + 1)) 1 ∧
          (∀ j : Fin M.sys.dim, M.sys.wt j ≤ 2 →
            M.evalCarnot s bp.1 j = M.evalCarnot s bp.2 j))
  | [], _ => ⟨[], rfl, by simp⟩
  | blk :: rest, hraw => by
    have hblk := hraw blk (by simp)
    obtain ⟨blocks_r, hfst_r, hprop_r⟩ :=
      exists_compressed_blocks M s B rest fun b hb ↦ hraw b (List.mem_cons_of_mem _ hb)
    rcases hblk.2 with hsmall | ⟨q, rfl⟩
    · obtain ⟨blk', hlen', hnn', hcost', heq'⟩ :=
        M.exists_bounded_pieces_wt_le_two s blk hblk.1
      refine ⟨(blk, blk') :: blocks_r, by simp [hfst_r], fun bp hbp ↦ ?_⟩
      rcases List.mem_cons.mp hbp with rfl | hmem
      · exact ⟨hblk.1, hnn', hcost', Or.inr hsmall, hlen'.trans (le_max_left _ _),
          fun j hj ↦ (heq' j hj).symm⟩
      · exact hprop_r bp hmem
    · refine ⟨([q], [q]) :: blocks_r, by simp [hfst_r], fun bp hbp ↦ ?_⟩
      rcases List.mem_cons.mp hbp with rfl | hmem
      · exact ⟨hblk.1, hblk.1, rfl, Or.inl rfl, by simp, fun _ _ ↦ rfl⟩
      · exact hprop_r bp hmem

private lemma flatten_length_le_mul {α : Type*} (L : List (List α)) (m : ℕ)
    (hm : ∀ x ∈ L, x.length ≤ m) : L.flatten.length ≤ L.length * m := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.add_mul, one_mul]
    have ha := hm a (by simp)
    have hrest := ih fun x hx ↦ hm x (List.mem_cons_of_mem _ hx)
    omega

/-- **Reverse Ball Sandwich**: for any finite generating set `S` of a torsion-free nilpotent group
`G` of class `r ≥ 1` and any generator family `s : Fin k → G` taking values in `symmUnitFinset S`,
there exists `C_rev ≥ 1` such that for all `R ≥ 1` and all `g : G` with
`M.coordReal g ∈ M.carnotBall s R`, we have
`g ∈ Group.wordBall S (⌊R⌋₊ + ⌈C_rev * R ^ (1 - 2 / (3 * r))⌉₊)`. -/
theorem HallGroup.mem_wordBall_of_mem_carnotBall {G : Type*} [Group G] [Group.IsNilpotent G]
    [DecidableEq G] {r : ℕ} (M : HallGroup G r) (hr : 1 ≤ r)
    {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤)
    {k : ℕ} (s : Fin k → G) (hs_mem : ∀ i : Fin k, s i ∈ Group.symmUnitFinset S) :
    ∃ C_rev : ℝ, 1 ≤ C_rev ∧ ∀ (R : ℝ), 1 ≤ R → ∀ g : G,
      M.coordReal g ∈ M.carnotBall s R →
      g ∈ Group.wordBall S (⌊R⌋₊ + ⌈C_rev * R ^ (1 - 2 / (3 * (r : ℝ)))⌉₊) := by
  obtain ⟨A_wb, hA_wb1, hA_wb⟩ := M.wordBall_coord_bound S
  obtain ⟨C_ev, hC_ev1, hC_ev⟩ := M.evalCarnot_coord_bound s
  obtain ⟨C_blk, hC_blk1, hC_blk⟩ := evalCarnot_block_compress_diff M s
  let m_blk : ℕ := max (k * (M.sys.dim + 1)) 1
  let M_len : ℝ := 3 * (m_blk : ℝ)
  obtain ⟨C_fl, hC_fl1, hC_fl⟩ := evalCarnot_floor_diff M s M_len
  obtain ⟨C_cmp, hC_cmp1, hC_cmp⟩ := M.coordReal_sub_evalCarnot_le s
  obtain ⟨K_disc, hK_disc1, hK_disc⟩ := M.exists_wordBall_of_malcevBox hS
  let A : ℝ := max (A_wb ^ r) C_ev
  have hA1 : 1 ≤ A := le_trans hC_ev1 (le_max_right _ _)
  obtain ⟨C_diff, hC_diff1, hC_diff⟩ := M.mulReal_inv_diff_bound hA1
  let E : ℝ := C_blk + C_fl + C_cmp * (2 : ℝ) ^ r
  have hE_nn : 0 ≤ E := by positivity
  let C_box : ℝ := max (C_diff * E) 1
  have hCbox1 : 1 ≤ C_box := le_max_right _ _
  let C_rev : ℝ := 2 * (K_disc : ℝ) * C_box
  have hCrev1 : 1 ≤ C_rev := by
    have hK1 : (1 : ℝ) ≤ (K_disc : ℝ) := by exact_mod_cast hK_disc1
    dsimp only [C_rev]
    nlinarith
  refine ⟨C_rev, hCrev1, fun R hR g hg_ball ↦ ?_⟩
  have hR_pos : 0 < R := by linarith
  obtain ⟨l, hl_nn, hl_cost, hl_eval⟩ := hg_ball
  let B : ℝ := R ^ ((2 : ℝ) / 3)
  let raw := chopList B l
  have hraw_flat : raw.flatten = l := chopList_flatten B l
  have hraw_mem := chopList_mem B l hl_nn
  have hraw_len : (raw.length : ℝ) ≤ 3 * R ^ ((1 : ℝ) / 3) :=
    chopList_length_le hR rfl l hl_nn hl_cost
  obtain ⟨blocks, hblks_fst, hblks_prop⟩ := exists_compressed_blocks M s B raw hraw_mem
  have hblks_len : (blocks.length : ℝ) ≤ 3 * R ^ ((1 : ℝ) / 3) := by
    have : blocks.length = raw.length := by rw [← hblks_fst, List.length_map]
    rw [this]; exact hraw_len
  have hblks_sum : (blocks.map fun bp ↦ contCost bp.1).sum ≤ R := by
    have h1 : (blocks.map fun bp ↦ contCost bp.1).sum = contCost l := by
      have : (blocks.map fun bp ↦ contCost bp.1) = raw.map contCost := by
        rw [← hblks_fst, List.map_map]; rfl
      rw [this, ← contCost_flatten, hraw_flat]
    linarith
  have hblks_flat1 : (blocks.map Prod.fst).flatten = l := by rw [hblks_fst, hraw_flat]
  let l₁ := (blocks.map Prod.snd).flatten
  have hl₁_nn : ∀ p ∈ l₁, 0 ≤ p.2 := fun p hp ↦ by
    obtain ⟨blk, hblk, hpb⟩ := List.mem_flatten.mp hp
    obtain ⟨bp, hbp, rfl⟩ := List.mem_map.mp hblk
    exact (hblks_prop bp hbp).2.1 p hpb
  have hl₁_cost : contCost l₁ ≤ R := by
    have h1 : contCost l₁ = (blocks.map fun bp ↦ contCost bp.1).sum := by
      dsimp only [l₁]
      rw [contCost_flatten, List.map_map]
      congr 1
      refine List.map_congr_left fun bp hbp ↦ (hblks_prop bp hbp).2.2.1
    rw [h1]; exact hblks_sum
  have hl₁_len : (l₁.length : ℝ) ≤ M_len * R ^ ((1 : ℝ) / 3) := by
    have hlen_nat : l₁.length ≤ blocks.length * m_blk := by
      have h1 := flatten_length_le_mul (blocks.map Prod.snd) m_blk fun blk hblk ↦ by
        obtain ⟨bp, hbp, rfl⟩ := List.mem_map.mp hblk
        exact (hblks_prop bp hbp).2.2.2.2.1
      simpa [l₁] using h1
    calc (l₁.length : ℝ) ≤ (blocks.length : ℝ) * (m_blk : ℝ) := by exact_mod_cast hlen_nat
      _ ≤ (3 * R ^ ((1 : ℝ) / 3)) * (m_blk : ℝ) :=
          mul_le_mul_of_nonneg_right hblks_len (Nat.cast_nonneg _)
      _ = M_len * R ^ ((1 : ℝ) / 3) := by dsimp only [M_len]; ring
  let L_nat : List (Fin k × ℕ) := l₁.map fun p ↦ (p.1, ⌊p.2⌋₊)
  let l₂ : List (Fin k × ℝ) := l₁.map fun p ↦ (p.1, (⌊p.2⌋₊ : ℝ))
  have hl₂_eq : l₂ = L_nat.map fun p ↦ (p.1, (p.2 : ℝ)) := by
    dsimp only [l₂, L_nat]; rw [List.map_map]; rfl
  let g' : G := (L_nat.map fun p ↦ (s p.1) ^ p.2).prod
  have hsum_Lnat_le : ((L_nat.map Prod.snd).sum : ℝ) ≤ R := by
    rw [← contCost_map_natCast L_nat, ← hl₂_eq]
    exact (contCost_map_floor_le l₁ hl₁_nn).trans hl₁_cost
  have hsum_Lnat_floor : (L_nat.map Prod.snd).sum ≤ ⌊R⌋₊ :=
    Nat.le_floor hsum_Lnat_le
  have hg'_ball : g' ∈ Group.wordBall S ⌊R⌋₊ := by
    have hmem := prod_pow_mem_wordBall s hs_mem L_nat
    rw [Group.mem_wordBall_iff] at hmem ⊢
    exact ⟨hmem.1, hmem.2.trans hsum_Lnat_floor⟩
  have hg_bd : ∀ j : Fin M.sys.dim, |M.coordReal g j| ≤ A * R ^ M.sys.wt j := fun j ↦ by
    rw [← hl_eval]
    have h1 := hC_ev l hl_nn j
    exact h1.trans (mul_le_mul (le_max_right _ _)
      (pow_le_pow_left₀ (contCost_nonneg l hl_nn) hl_cost _)
      (pow_nonneg (contCost_nonneg l hl_nn) _) (by linarith))
  have hg'_bd : ∀ j : Fin M.sys.dim, |M.coordReal g' j| ≤ A * R ^ M.sys.wt j := fun j ↦ by
    have h1 := hA_wb ⌊R⌋₊ g' hg'_ball j
    rw [mul_pow] at h1
    exact h1.trans (mul_le_mul
      ((pow_le_pow_right₀ hA_wb1 (M.sys.wt_le j)).trans (le_max_left _ _))
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hR_pos.le) _)
      (pow_nonneg (Nat.cast_nonneg _) _) (by linarith))
  have hdiff : ∀ j : Fin M.sys.dim,
      |M.coordReal g j - M.coordReal g' j| ≤ E * R ^ ((M.sys.wt j : ℝ) - (2 : ℝ) / 3) := by
    intro j
    have h1 : |M.coordReal g j - M.evalCarnot s l₁ j| ≤
        C_blk * R ^ ((M.sys.wt j : ℝ) - (2 : ℝ) / 3) := by
      rw [← hl_eval, ← hblks_flat1]
      exact hC_blk R hR blocks (fun bp hbp ↦
        let h := hblks_prop bp hbp
        ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩) hblks_len hblks_sum j
    have h2 : |M.evalCarnot s l₁ j - M.evalCarnot s l₂ j| ≤
        C_fl * R ^ ((M.sys.wt j : ℝ) - (2 : ℝ) / 3) :=
      hC_fl R hR l₁ hl₁_nn hl₁_len hl₁_cost j
    have h3 : |M.evalCarnot s l₂ j - M.coordReal g' j| ≤
        C_cmp * (2 : ℝ) ^ r * R ^ ((M.sys.wt j : ℝ) - (2 : ℝ) / 3) := by
      rw [abs_sub_comm, hl₂_eq]
      have hc := hC_cmp L_nat j
      have hle_2R : ((L_nat.map Prod.snd).sum : ℝ) + 1 ≤ 2 * R := by linarith
      have hw1 : 1 ≤ M.sys.wt j := M.sys.wt_pos j
      have hrpow_le : R ^ (M.sys.wt j - 1) ≤ R ^ ((M.sys.wt j : ℝ) - (2 : ℝ) / 3) := by
        rw [← Real.rpow_natCast R (M.sys.wt j - 1), Nat.cast_sub hw1, Nat.cast_one]
        exact Real.rpow_le_rpow_of_exponent_le hR (by linarith)
      calc |M.coordReal g' j - M.evalCarnot s (L_nat.map fun p ↦ (p.1, (p.2 : ℝ))) j|
          ≤ C_cmp * (((L_nat.map Prod.snd).sum : ℝ) + 1) ^ (M.sys.wt j - 1) := hc
        _ ≤ C_cmp * (2 * R) ^ (M.sys.wt j - 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle_2R _) (by positivity)
        _ = C_cmp * (2 : ℝ) ^ (M.sys.wt j - 1) * R ^ (M.sys.wt j - 1) := by rw [mul_pow]; ring
        _ ≤ C_cmp * (2 : ℝ) ^ r * R ^ ((M.sys.wt j : ℝ) - (2 : ℝ) / 3) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ (by norm_num) (le_trans (Nat.sub_le _ _) (M.sys.wt_le j)))
                (by positivity))
              hrpow_le (by positivity) (by positivity)
    have htri : |M.coordReal g j - M.coordReal g' j| ≤
        |M.coordReal g j - M.evalCarnot s l₁ j| +
          |M.evalCarnot s l₁ j - M.evalCarnot s l₂ j| +
          |M.evalCarnot s l₂ j - M.coordReal g' j| := by
      have hsp : M.coordReal g j - M.coordReal g' j =
          (M.coordReal g j - M.evalCarnot s l₁ j) +
            (M.evalCarnot s l₁ j - M.evalCarnot s l₂ j) +
            (M.evalCarnot s l₂ j - M.coordReal g' j) := by ring
      rw [hsp]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    calc |M.coordReal g j - M.coordReal g' j|
        ≤ C_blk * R ^ ((M.sys.wt j : ℝ) - (2 : ℝ) / 3) +
            C_fl * R ^ ((M.sys.wt j : ℝ) - (2 : ℝ) / 3) +
            C_cmp * (2 : ℝ) ^ r * R ^ ((M.sys.wt j : ℝ) - (2 : ℝ) / 3) :=
          htri.trans (add_le_add (add_le_add h1 h2) h3)
      _ = E * R ^ ((M.sys.wt j : ℝ) - (2 : ℝ) / 3) := by dsimp only [E]; ring
  have hinv_diff : ∀ j : Fin M.sys.dim,
      |M.coordReal (g'⁻¹ * g) j| ≤
        (C_box * R ^ (1 - 2 / (3 * (r : ℝ)))) ^ M.sys.wt j := by
    intro j
    rw [M.coordReal_mul, M.coordReal_inv]
    have h1 := hC_diff ((2 : ℝ) / 3) (by norm_num) (by norm_num) R hR E hE_nn
      (M.coordReal g) (M.coordReal g') hg_bd hg'_bd hdiff j
    have h2 :=
      M.rpow_sub_le_pow_rpow hr (by norm_num : (0 : ℝ) ≤ (2 : ℝ) / 3) hR j (C := C_diff * E)
    have hdiv : ((2 : ℝ) / 3) / (r : ℝ) = 2 / (3 * (r : ℝ)) := by rw [div_div]
    rw [hdiv] at h2
    exact h1.trans h2
  let X : ℝ := C_box * R ^ (1 - 2 / (3 * (r : ℝ)))
  have hX1 : 1 ≤ X := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hexp_nn : 0 ≤ 1 - 2 / (3 * (r : ℝ)) := by
      have hpos : (0 : ℝ) < 3 * (r : ℝ) := by linarith
      rw [sub_nonneg, div_le_one hpos]
      linarith
    exact one_le_mul_of_one_le_of_one_le hCbox1 (Real.one_le_rpow hR hexp_nn)
  let B_nat : ℕ := ⌈X⌉₊
  have hBnat1 : 1 ≤ B_nat := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have : X ≤ 0 := Nat.ceil_eq_zero.mp h0
    linarith)
  have hbox_nat : ∀ j : Fin M.sys.dim, |M.coordReal (g'⁻¹ * g) j| ≤ (B_nat : ℝ) ^ M.sys.wt j :=
    fun j ↦ (hinv_diff j).trans
      (pow_le_pow_left₀ (by linarith) (Nat.le_ceil X) _)
  have hrem_ball : g'⁻¹ * g ∈ Group.wordBall S (K_disc * B_nat) :=
    hK_disc B_nat (g'⁻¹ * g) hBnat1 hbox_nat
  have hK_ceil : K_disc * B_nat ≤ ⌈C_rev * R ^ (1 - 2 / (3 * (r : ℝ)))⌉₊ := by
    have hB_lt : (B_nat : ℝ) < X + 1 := Nat.ceil_lt_add_one (by linarith)
    have hKB_le : ((K_disc * B_nat : ℕ) : ℝ) ≤ C_rev * R ^ (1 - 2 / (3 * (r : ℝ))) := by
      push_cast
      have h2X : C_rev * R ^ (1 - 2 / (3 * (r : ℝ))) = (K_disc : ℝ) * (2 * X) := by
        dsimp only [C_rev, X]; ring
      rw [h2X]
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    exact_mod_cast hKB_le.trans (Nat.le_ceil _)
  have hg_prod : g = g' * (g'⁻¹ * g) := by group
  rw [hg_prod]
  have hmem := Finset.mul_mem_mul hg'_ball hrem_ball
  rw [← Group.wordBall_add, Group.mem_wordBall_iff] at hmem
  rw [Group.mem_wordBall_iff]
  exact ⟨hmem.1, hmem.2.trans (Nat.add_le_add_left hK_ceil _)⟩

end ReverseSandwich

end PaperLib.GroupTheory.Growth
