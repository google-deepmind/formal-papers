module

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Combinatorics.SimpleGraph.SubconstituentAlgebra.Terwilliger
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Tactic.FinCases

/-!
# Thinness of Hypercubes and Path Graph Benchmarks for the Subconstituent Algebra

This module proves Junie Go's $\mathfrak{sl}_2$ commutator relation and thinness of every
$n$-dimensional hypercube graph $Q_n$ in the subconstituent (Terwilliger) algebra, alongside
sharp positive and negative thinness benchmarks on complete and path graphs under standard Lean
axioms:

- `SimpleGraph.loweringMatrix_mul_raisingMatrix_sub_hypercubeGraph`: Go's $\mathfrak{sl}_2$
  commutator relation $L R - R L = \sum_{i=0}^n (n - 2i) E_i^*$ on `hypercubeGraph n`.
- `SimpleGraph.isThinAt_hypercubeGraph` and `SimpleGraph.isThinAt_hypercubeGraph_three`: every
  hypercube graph $Q_n$ (and in particular $Q_3$) is thin at every vertex.
- `SimpleGraph.isThinAt_top_fin_two`: the complete graph $K_2$ is thin at every vertex.
- `SimpleGraph.isThinAt_pathGraph_four_zero` and `SimpleGraph.not_isThinAt_pathGraph_four_one`:
  the $4$-vertex path $P_4$ is thin at endpoint `0`, and not thin at the internal vertex `1`.

## Main declarations

- `SimpleGraph.loweringMatrix_mul_raisingMatrix_sub_hypercubeGraph`.
- `SimpleGraph.isThinAt_hypercubeGraph`, `SimpleGraph.isThinAt_hypercubeGraph_three`.
- `SimpleGraph.isThinAt_top_fin_two`, `SimpleGraph.isThinAt_pathGraph_four_zero`,
  `SimpleGraph.not_isThinAt_pathGraph_four_one`.

## References

* Erika Pirnes, *Minimal relations for the balanced algebra*, arXiv:2305.00102 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace SimpleGraph

section HypercubeThinness

/-- Every complete graph `⊤ : SimpleGraph (Fin 2)` is thin at every vertex `α : Fin 2`. -/
theorem isThinAt_top_fin_two (α : Fin 2) : (⊤ : SimpleGraph (Fin 2)).IsThinAt α := by
  intro W _ i _
  refine (Submodule.finrank_mono inf_le_right).trans ?_
  let v₀ : Fin 2 := if i = 0 then α else 1 - α
  have hspan : LinearMap.range (subconstituentProj (⊤ : SimpleGraph (Fin 2)) α i).mulVecLin ≤
      Submodule.span ℂ ({Pi.single v₀ (1 : ℂ)} : Set (Fin 2 → ℂ)) := by
    rintro _ ⟨x, rfl⟩
    have hvec : subconstituentProj (⊤ : SimpleGraph (Fin 2)) α i *ᵥ x =
        (if i = 0 then x α else if i = 1 then x (1 - α) else 0) • Pi.single v₀ (1 : ℂ) := by
      ext v; classical
      rw [mulVec_subconstituentProj, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      rcases i with _ | _ | i <;> fin_cases α <;> fin_cases v <;> simp [v₀, dist_top]
    rw [Matrix.mulVecLin_apply, hvec]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  exact (Submodule.finrank_mono hspan).trans ((finrank_span_le_card _).trans (by simp))

private noncomputable def hypercubeCommAlg (n : ℕ) (α : Fin n → Bool) :
    Subalgebra ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  let G := hypercubeGraph n
  Algebra.adjoin ℂ
    ({raisingMatrix G α * loweringMatrix G α} ∪
      ((Finset.range (n + 1)).image (subconstituentProj G α) :
        Set (Matrix (Fin n → Bool) (Fin n → Bool) ℂ)))

private lemma hypercubeCommAlg_comm (n : ℕ) (α : Fin n → Bool)
    {A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hA : A ∈ hypercubeCommAlg n α) (hB : B ∈ hypercubeCommAlg n α) : Commute A B := by
  let G := hypercubeGraph n
  have hgen : ∀ x ∈ ({raisingMatrix G α * loweringMatrix G α} ∪
      ((Finset.range (n + 1)).image (subconstituentProj G α) :
        Set (Matrix (Fin n → Bool) (Fin n → Bool) ℂ))),
      ∀ y ∈ ({raisingMatrix G α * loweringMatrix G α} ∪
      ((Finset.range (n + 1)).image (subconstituentProj G α) :
        Set (Matrix (Fin n → Bool) (Fin n → Bool) ℂ))), Commute x y := by
    intro x hx y hy
    have hRL : raisingMatrix G α * loweringMatrix G α =
        evalRL G α (FreeMonoid.of true * FreeMonoid.of false) := by
      rw [map_mul, evalRL_of_true, evalRL_of_false]
    have hbalRL : IsBalancedRL (FreeMonoid.of true * FreeMonoid.of false) := by
      simp [isBalancedRL_def]
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact Commute.refl _
    · rw [Finset.mem_coe, Finset.mem_image] at hy; obtain ⟨j, _, rfl⟩ := hy
      exact hRL ▸ evalRL_comm_subconstituentProj_of_balanced G α hbalRL j
    · rw [Finset.mem_coe, Finset.mem_image] at hx; obtain ⟨i, _, rfl⟩ := hx
      exact (hRL ▸ evalRL_comm_subconstituentProj_of_balanced G α hbalRL i).symm
    · rw [Finset.mem_coe, Finset.mem_image] at hx hy
      obtain ⟨i, _, rfl⟩ := hx; obtain ⟨j, _, rfl⟩ := hy
      rw [Commute, SemiconjBy, subconstituentProj_mul_subconstituentProj,
        subconstituentProj_mul_subconstituentProj]
      by_cases hij : i = j
      · subst hij; rfl
      · simp [hij, Ne.symm hij]
  rw [hypercubeCommAlg] at hA hB
  induction hA using Algebra.adjoin_induction with
  | mem x hx =>
    induction hB using Algebra.adjoin_induction with
    | mem y hy => exact hgen x hx y hy
    | algebraMap r => exact Algebra.commute_algebraMap_right r x
    | add y z _ _ hy hz => exact hy.add_right hz
    | mul y z _ _ hy hz => exact hy.mul_right hz
  | algebraMap r => exact Algebra.commute_algebraMap_left r B
  | add x z _ _ hx hz => exact hx.add_left hz
  | mul x z _ _ hx hz => exact hx.mul_left hz

private lemma update_not_inj {n : ℕ} (y : Fin n → Bool) {j k : Fin n}
    (h : Function.update y j (!y j) = Function.update y k (!y k)) : j = k := by
  by_contra hne
  have h1 := congrFun h j; rw [Function.update_self, Function.update_of_ne hne] at h1
  exact Bool.not_ne_self (y j) h1

private lemma hammingDist_update_not {n : ℕ} (α z : Fin n → Bool) (j : Fin n) :
    hammingDist α (Function.update z j (!z j)) =
      if z j = α j then hammingDist α z + 1 else hammingDist α z - 1 := by
  classical
  rw [hammingDist_comm α, hammingDist_comm α z, hammingDist, hammingDist]
  by_cases h : z j = α j
  · have hj_ne : (!z j) ≠ α j := by rw [h]; exact Bool.not_ne_self _
    have hfilt : (Finset.univ.filter fun k : Fin n ↦ Function.update z j (!z j) k ≠ α k) =
        insert j (Finset.univ.filter fun k : Fin n ↦ z k ≠ α k) := by
      ext k; by_cases hkj : k = j <;> simp [hkj, hj_ne]
    rw [hfilt, Finset.card_insert_of_notMem (by simp [h])]; simp [h]
  · have hj_eq : (!z j) = α j := by cases hzj : z j <;> cases haj : α j <;> simp_all
    have hfilt : (Finset.univ.filter fun k : Fin n ↦ Function.update z j (!z j) k ≠ α k) =
        (Finset.univ.filter fun k : Fin n ↦ z k ≠ α k).erase j := by
      ext k; by_cases hkj : k = j <;> simp [hkj, hj_eq]
    have hmem : j ∈ Finset.univ.filter (fun k : Fin n ↦ z k ≠ α k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩
    have hcard := Finset.card_erase_add_one hmem
    rw [hfilt]; simp only [h, ↓reduceIte]; omega

private lemma hypercube_raising_entry (n : ℕ) (α x z : Fin n → Bool) :
    raisingMatrix (hypercubeGraph n) α x z =
      @ite ℂ (∃ j : Fin n, z j = α j ∧ x = Function.update z j (!z j))
        (Classical.propDecidable _) 1 0 := by
  classical
  rw [raisingMatrix_apply]
  have hiff : ((hypercubeGraph n).Adj z x ∧
      (hypercubeGraph n).dist α x = (hypercubeGraph n).dist α z + 1) ↔
      ∃ j : Fin n, z j = α j ∧ x = Function.update z j (!z j) := by
    rw [hypercubeGraph_adj_iff_exists_update_not, dist_hypercubeGraph, dist_hypercubeGraph]
    constructor
    · rintro ⟨⟨j, rfl⟩, hdist⟩; rw [hammingDist_update_not] at hdist
      by_cases h : z j = α j
      · exact ⟨j, h, rfl⟩
      · simp only [h, ↓reduceIte] at hdist; omega
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, rfl⟩, by rw [hammingDist_update_not, ite_eq_left_iff.mpr (fun hn ↦ (hn hj).elim)]⟩
  by_cases h : ∃ j : Fin n, z j = α j ∧ x = Function.update z j (!z j)
  · have h' := hiff.mpr h; simp only [h, h', and_self, ↓reduceIte]
  · have h' : ¬ ((hypercubeGraph n).Adj z x ∧
        (hypercubeGraph n).dist α x = (hypercubeGraph n).dist α z + 1) := fun hp ↦ h (hiff.mp hp)
    simp only [h, h', ↓reduceIte]

private lemma hypercube_lowering_entry (n : ℕ) (α z y : Fin n → Bool) :
    loweringMatrix (hypercubeGraph n) α z y =
      @ite ℂ (∃ k : Fin n, y k ≠ α k ∧ z = Function.update y k (!y k))
        (Classical.propDecidable _) 1 0 := by
  classical
  have hconj := congrArg (fun M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ ↦ M z y)
    (conjTranspose_raisingMatrix (hypercubeGraph n) α)
  rw [Matrix.conjTranspose_apply, hypercube_raising_entry] at hconj; rw [← hconj]
  have hiff : (∃ j : Fin n, z j = α j ∧ y = Function.update z j (!z j)) ↔
      (∃ k : Fin n, y k ≠ α k ∧ z = Function.update y k (!y k)) := by
    constructor
    · rintro ⟨j, hj, rfl⟩
      refine ⟨j, by simp [hj], funext fun m ↦ ?_⟩; by_cases hmj : m = j <;> simp [hmj]
    · rintro ⟨k, hk, rfl⟩
      refine ⟨k, by cases hyk : y k <;> cases hak : α k <;> simp_all, funext fun m ↦ ?_⟩
      by_cases hmk : m = k <;> simp [hmk]
  by_cases h : ∃ k : Fin n, y k ≠ α k ∧ z = Function.update y k (!y k)
  · have h' := hiff.mpr h; simp only [h, h', ↓reduceIte, star_one]
  · have h' : ¬ ∃ j : Fin n, z j = α j ∧ y = Function.update z j (!z j) := fun hp ↦ h (hiff.mp hp)
    simp only [h, h', ↓reduceIte, star_zero]

private lemma hypercube_quad_entry (n : ℕ) (p q : Fin n → Bool → Prop)
    [∀ i b, Decidable (p i b)] [∀ i b, Decidable (q i b)]
    (hpq : ∀ i b, ¬ (p i b ∧ q i b)) (x y : Fin n → Bool) :
    (Matrix.of (fun w v ↦ if ∃ i : Fin n, p i (v i) ∧ w = Function.update v i (!v i)
        then (1 : ℂ) else 0) *
     Matrix.of (fun w v ↦ if ∃ i : Fin n, q i (v i) ∧ w = Function.update v i (!v i)
        then (1 : ℂ) else 0)) x y =
    (if x = y then ((Finset.univ.filter fun k : Fin n ↦ q k (y k) ∧ p k (!y k)).card : ℂ)
      else 0) +
    ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ q k (y k)),
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ p j (y j)),
        if x = Function.update (Function.update y k (!y k)) j (!y j) then (1 : ℂ) else 0 := by
  classical
  simp only [Matrix.mul_apply, Matrix.of_apply]
  have hzero : ∀ z : Fin n → Bool,
      z ∉ Finset.univ.filter (fun z ↦ ∃ k : Fin n, q k (y k) ∧ z = Function.update y k (!y k)) →
      (if ∃ i : Fin n, p i (z i) ∧ x = Function.update z i (!z i) then (1 : ℂ) else 0) *
      (if ∃ i : Fin n, q i (y i) ∧ z = Function.update y i (!y i) then (1 : ℂ) else 0) = 0 := by
    intro z hz; rw [Finset.mem_filter] at hz
    have hq0 : ¬ ∃ i : Fin n, q i (y i) ∧ z = Function.update y i (!y i) :=
      fun h ↦ hz ⟨Finset.mem_univ z, h⟩
    simp [hq0]
  have hsum_filt : (∑ z : Fin n → Bool,
      (if ∃ i : Fin n, p i (z i) ∧ x = Function.update z i (!z i) then (1 : ℂ) else 0) *
      (if ∃ i : Fin n, q i (y i) ∧ z = Function.update y i (!y i) then (1 : ℂ) else 0)) =
      ∑ z ∈ Finset.univ.filter (fun z ↦ ∃ k : Fin n, q k (y k) ∧ z = Function.update y k (!y k)),
      (if ∃ i : Fin n, p i (z i) ∧ x = Function.update z i (!z i) then (1 : ℂ) else 0) *
      (if ∃ i : Fin n, q i (y i) ∧ z = Function.update y i (!y i) then (1 : ℂ) else 0) :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun z _ hz ↦ hzero z hz).symm
  rw [hsum_filt]
  have himg : (Finset.univ.filter
        (fun z ↦ ∃ k : Fin n, q k (y k) ∧ z = Function.update y k (!y k))) =
      (Finset.univ.filter (fun k : Fin n ↦ q k (y k))).image
        (fun k ↦ Function.update y k (!y k)) := by ext z; simp [eq_comm]
  rw [himg, Finset.sum_image (fun k₁ _ k₂ _ heq ↦ update_not_inj y heq)]
  have hflip_self : ∀ (v : Fin n → Bool) (k : Fin n),
      Function.update (Function.update v k (!v k)) k (!Function.update v k (!v k) k) = v := by
    intro v k; ext m; by_cases hmk : m = k <;> simp [hmk]
  have hinner : ∀ k ∈ Finset.univ.filter (fun k : Fin n ↦ q k (y k)),
      (if ∃ i : Fin n, p i (Function.update y k (!y k) i) ∧
        x = Function.update (Function.update y k (!y k)) i (!Function.update y k (!y k) i)
        then (1 : ℂ) else 0) *
      (if ∃ i : Fin n, q i (y i) ∧ Function.update y k (!y k) = Function.update y i (!y i)
        then (1 : ℂ) else 0) =
      (if x = y ∧ p k (!y k) then (1 : ℂ) else 0) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ p j (y j)),
          if x = Function.update (Function.update y k (!y k)) j (!y j) then (1 : ℂ) else 0 := by
    intro k hk; rw [Finset.mem_filter] at hk
    have hq_eq :
        (if ∃ i : Fin n, q i (y i) ∧ Function.update y k (!y k) = Function.update y i (!y i)
          then (1 : ℂ) else 0) = 1 :=
      ite_eq_left_iff.mpr (fun hn ↦ (hn ⟨k, hk.2, rfl⟩).elim)
    rw [hq_eq, mul_one]
    have hsplit : (∃ j : Fin n, p j (Function.update y k (!y k) j) ∧
        x = Function.update (Function.update y k (!y k)) j (!Function.update y k (!y k) j)) ↔
        (x = y ∧ p k (!y k)) ∨ ∃ j : Fin n, p j (y j) ∧
          x = Function.update (Function.update y k (!y k)) j (!y j) := by
      constructor
      · rintro ⟨j, hj, rfl⟩
        by_cases hjk : j = k
        · subst hjk; exact Or.inl ⟨hflip_self y j, by simpa using hj⟩
        · have hne1 : Function.update y k (!y k) j = y j := Function.update_of_ne hjk (!y k) y
          rw [hne1] at hj ⊢; exact Or.inr ⟨j, hj, rfl⟩
      · rintro (⟨hxy, hpk⟩ | ⟨j, hj, hxy⟩)
        · subst hxy; exact ⟨k, by simpa using hpk, (hflip_self _ k).symm⟩
        · have hjk : j ≠ k := fun h ↦ hpq k (y k) ⟨h ▸ hj, hk.2⟩
          have hne1 : Function.update y k (!y k) j = y j := Function.update_of_ne hjk (!y k) y
          exact ⟨j, hne1 ▸ hj, hxy.trans (by rw [hne1])⟩
    have hsum_j : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ p j (y j)),
        if x = Function.update (Function.update y k (!y k)) j (!y j) then (1 : ℂ) else 0) =
        if ∃ j : Fin n, p j (y j) ∧
          x = Function.update (Function.update y k (!y k)) j (!y j) then 1 else 0 := by
      by_cases hex : ∃ j : Fin n, p j (y j) ∧
          x = Function.update (Function.update y k (!y k)) j (!y j)
      · obtain ⟨j₀, hj₀, rfl⟩ := hex
        rw [ite_eq_left_iff.mpr (fun hn ↦ (hn ⟨j₀, hj₀, rfl⟩).elim), Finset.sum_eq_single j₀]
        · simp
        · intro j hj hjj₀
          split_ifs with heq
          · have hjk : j ≠ k := fun h ↦ hpq k (y k) ⟨h ▸ (Finset.mem_filter.mp hj).2, hk.2⟩
            have hj₀k : j₀ ≠ k := fun h ↦ hpq k (y k) ⟨h ▸ hj₀, hk.2⟩
            rw [← Function.update_of_ne hjk (!y k) y, ← Function.update_of_ne hj₀k (!y k) y] at heq
            exact (hjj₀ (update_not_inj (Function.update y k (!y k)) heq.symm)).elim
          · rfl
        · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩)).elim
      · rw [ite_eq_right_iff.mpr (fun hp ↦ (hex hp).elim)]
        exact Finset.sum_eq_zero fun j hj ↦
          ite_eq_right_iff.mpr fun h ↦ (hex ⟨j, (Finset.mem_filter.mp hj).2, h⟩).elim
    rw [hsum_j]
    by_cases hxy : x = y
    · subst hxy
      have hnot2 : ¬ ∃ j : Fin n, p j (x j) ∧
          x = Function.update (Function.update x k (!x k)) j (!x j) := by
        rintro ⟨j, hj, heq⟩
        have hjk : j ≠ k := fun h ↦ hpq k (x k) ⟨h ▸ hj, hk.2⟩
        have hkval := congrFun heq k
        simp only [Function.update_of_ne (Ne.symm hjk), Function.update_self] at hkval
        exact Bool.not_ne_self (x k) hkval.symm
      by_cases hpk : p k (!x k) <;> simp [hnot2, hpk, hsplit]
    · simp [hxy, hsplit]
  rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
  congr 1
  by_cases hxy : x = y
  · subst hxy; simp only [↓reduceIte, true_and]
    rw [Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_boole]; congr 1
    refine Finset.card_bij (fun k _ ↦ k) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ h)
      (fun k hk ↦ ⟨k, ?_, rfl⟩) <;> simp_all
  · simp [hxy]

/-- **Go's $\mathfrak{sl}_2$ commutator identity for the hypercube**: on `hypercubeGraph n` with
base vertex `α`, the lowering and raising matrices satisfy
$L R - R L = \sum_{i = 0}^n (n - 2i) E_i^*(\alpha)$. -/
theorem loweringMatrix_mul_raisingMatrix_sub_hypercubeGraph (n : ℕ) (α : Fin n → Bool) :
    loweringMatrix (hypercubeGraph n) α * raisingMatrix (hypercubeGraph n) α -
      raisingMatrix (hypercubeGraph n) α * loweringMatrix (hypercubeGraph n) α =
      ∑ i ∈ Finset.range (n + 1),
        ((n : ℂ) - 2 * (i : ℂ)) • subconstituentProj (hypercubeGraph n) α i := by
  classical
  have hR_of : raisingMatrix (hypercubeGraph n) α =
      Matrix.of (fun w v ↦ if ∃ i : Fin n, v i = α i ∧ w = Function.update v i (!v i)
        then (1 : ℂ) else 0) := by
    ext w v; rw [hypercube_raising_entry]; simp only [Matrix.of_apply]; congr 1
  have hL_of : loweringMatrix (hypercubeGraph n) α =
      Matrix.of (fun w v ↦ if ∃ i : Fin n, v i ≠ α i ∧ w = Function.update v i (!v i)
        then (1 : ℂ) else 0) := by
    ext w v; rw [hypercube_lowering_entry]; simp only [Matrix.of_apply]; congr 1
  rw [hR_of, hL_of]; ext x y
  rw [Matrix.sub_apply,
    hypercube_quad_entry n (fun i b ↦ b ≠ α i) (fun i b ↦ b = α i)
      (fun _ _ ⟨h1, h2⟩ ↦ h1 h2) x y,
    hypercube_quad_entry n (fun i b ↦ b = α i) (fun i b ↦ b ≠ α i)
      (fun _ _ ⟨h1, h2⟩ ↦ h2 h1) x y]
  have hdouble : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ y j = α j),
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ y k ≠ α k),
        if x = Function.update (Function.update y j (!y j)) k (!y k) then (1 : ℂ) else 0) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ y k ≠ α k),
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ y j = α j),
          if x = Function.update (Function.update y k (!y k)) j (!y j) then (1 : ℂ) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≠ k := fun h ↦ (Finset.mem_filter.mp hk).2 (h ▸ (Finset.mem_filter.mp hj).2)
    rw [Function.update_comm hjk]
  rw [hdouble, add_sub_add_right_eq_sub, Matrix.sum_apply]
  by_cases hxy : x = y
  · subst hxy; simp only [↓reduceIte]
    have hcard1 : ∀ [DecidablePred (fun k : Fin n ↦ x k = α k ∧ (!x k) ≠ α k)]
        [DecidablePred (fun k : Fin n ↦ x k = α k)],
        (Finset.univ.filter fun k : Fin n ↦ x k = α k ∧ (!x k) ≠ α k).card =
          (Finset.univ.filter fun k : Fin n ↦ x k = α k).card := by
      intro _ _
      refine Finset.card_bij (fun k _ ↦ k) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ h)
        (fun k hk ↦ ⟨k, ?_, rfl⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk.1
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact ⟨hk, by rw [hk]; exact Bool.not_ne_self (α k)⟩
    have hcard2 : ∀ [DecidablePred (fun k : Fin n ↦ x k ≠ α k ∧ (!x k) = α k)]
        [DecidablePred (fun k : Fin n ↦ x k ≠ α k)],
        (Finset.univ.filter fun k : Fin n ↦ x k ≠ α k ∧ (!x k) = α k).card =
          (Finset.univ.filter fun k : Fin n ↦ x k ≠ α k).card := by
      intro _ _
      refine Finset.card_bij (fun k _ ↦ k) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ h)
        (fun k hk ↦ ⟨k, ?_, rfl⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk.1
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact ⟨hk, by cases hxk : x k <;> cases hak : α k <;> simp_all⟩
    rw [hcard1, hcard2]
    have hcard_eq : (Finset.univ.filter (fun j : Fin n ↦ x j = α j)).card +
        (Finset.univ.filter (fun k : Fin n ↦ x k ≠ α k)).card = n := by
      simpa using Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun j : Fin n ↦ x j = α j)
    have hdist_eq : (Finset.univ.filter (fun k : Fin n ↦ x k ≠ α k)).card =
        (hypercubeGraph n).dist α x := by
      rw [dist_hypercubeGraph, hammingDist]
      refine Finset.card_bij (fun k _ ↦ k) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ h)
        (fun k hk ↦ ⟨k, ?_, rfl⟩) <;> simp_all [eq_comm]
    have hdist_le : (hypercubeGraph n).dist α x ≤ n := by omega
    rw [Finset.sum_eq_single ((hypercubeGraph n).dist α x)]
    · simp only [Matrix.smul_apply, smul_eq_mul]
      rw [subconstituentProj_apply_self_of_eq (hypercubeGraph n) α rfl, mul_one]
      have h1 : ((Finset.univ.filter (fun j : Fin n ↦ x j = α j)).card : ℂ) =
          (n : ℂ) - ((hypercubeGraph n).dist α x : ℂ) := by
        have hsub : (Finset.univ.filter (fun j : Fin n ↦ x j = α j)).card =
            n - (hypercubeGraph n).dist α x := by omega
        rw [hsub, Nat.cast_sub hdist_le]
      rw [h1, hdist_eq]; ring
    · intro i _ hi
      simp only [Matrix.smul_apply, smul_eq_mul]
      rw [subconstituentProj_apply_self_of_ne (hypercubeGraph n) α hi.symm, mul_zero]
    · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hdist_le))).elim
  · simp only [hxy, ↓reduceIte, sub_self]; symm
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [subconstituentProj_apply_of_ne (hypercubeGraph n) α i hxy, mul_zero]

private lemma hypercube_diag_H (n : ℕ) (α : Fin n → Bool) :
    (∑ i ∈ Finset.range (n + 1),
        ((n : ℂ) - 2 * (i : ℂ)) • subconstituentProj (hypercubeGraph n) α i) =
      Matrix.diagonal fun v : Fin n → Bool ↦
        (n : ℂ) - 2 * ((hypercubeGraph n).dist α v : ℂ) := by
  classical
  ext x y; rw [Matrix.sum_apply, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy; simp only [↓reduceIte]
    have hle : (hypercubeGraph n).dist α x ≤ n := by
      rw [dist_hypercubeGraph]; exact (hammingDist_le_card_fintype).trans_eq (Fintype.card_fin n)
    rw [Finset.sum_eq_single ((hypercubeGraph n).dist α x)]
    · simp only [Matrix.smul_apply, smul_eq_mul]
      rw [subconstituentProj_apply_self_of_eq (hypercubeGraph n) α rfl, mul_one]
    · intro i _ hi
      simp only [Matrix.smul_apply, smul_eq_mul]
      rw [subconstituentProj_apply_self_of_ne (hypercubeGraph n) α hi.symm, mul_zero]
    · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))).elim
  · simp only [hxy, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [subconstituentProj_apply_of_ne (hypercubeGraph n) α i hxy, mul_zero]

private lemma hypercube_step_mul_commAlg (n : ℕ) (α : Fin n → Bool)
    {X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hX : X ∈ hypercubeCommAlg n α) :
    (∃ X' ∈ hypercubeCommAlg n α,
      raisingMatrix (hypercubeGraph n) α * X = X' * raisingMatrix (hypercubeGraph n) α) ∧
    (∃ X'' ∈ hypercubeCommAlg n α,
      loweringMatrix (hypercubeGraph n) α * X = X'' * loweringMatrix (hypercubeGraph n) α) := by
  classical
  let G := hypercubeGraph n
  let R := raisingMatrix G α
  let L := loweringMatrix G α
  let H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
    ∑ i ∈ Finset.range (n + 1), ((n : ℂ) - 2 * (i : ℂ)) • subconstituentProj G α i
  have hRL_mem : R * L ∈ hypercubeCommAlg n α :=
    Algebra.subset_adjoin (Or.inl (Set.mem_singleton (R * L)))
  have hH_mem : H ∈ hypercubeCommAlg n α :=
    Subalgebra.sum_mem _ fun i hi ↦
      Subalgebra.smul_mem _ (Algebra.subset_adjoin (Or.inr (Finset.mem_coe.mpr
        (Finset.mem_image_of_mem _ hi)))) _
  have hRH : R * H = (H + (2 : ℂ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) * R := by
    rw [show H = Matrix.diagonal fun v ↦ (n : ℂ) - 2 * (G.dist α v : ℂ) from
      hypercube_diag_H n α]
    have hdiag_mul :
        ((Matrix.diagonal fun v ↦ (n : ℂ) - 2 * (G.dist α v : ℂ)) +
          (2 : ℂ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) * R =
        Matrix.diagonal (fun v ↦ (n : ℂ) - 2 * (G.dist α v : ℂ) + 2) * R := by
      congr 1; ext a b
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
        Matrix.diagonal_apply, smul_eq_mul]
      by_cases hab : a = b <;> simp [hab]
    rw [hdiag_mul]; ext x y; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [R, raisingMatrix_apply]
    split_ifs with h1
    · rw [h1.2]; push_cast; ring
    · ring
  rw [hypercubeCommAlg] at hX
  induction hX using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · have hLR : L * R = R * L + H :=
        sub_eq_iff_eq_add'.mp (loweringMatrix_mul_raisingMatrix_sub_hypercubeGraph n α)
      have hsub_mem : R * L - H - (2 : ℂ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ∈
          hypercubeCommAlg n α :=
        Subalgebra.sub_mem _ (Subalgebra.sub_mem _ hRL_mem hH_mem)
          (Subalgebra.smul_mem _ (Subalgebra.one_mem _) (2 : ℂ))
      refine ⟨⟨R * L - H - (2 : ℂ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ), hsub_mem, ?_⟩,
        ⟨R * L + H, Subalgebra.add_mem _ hRL_mem hH_mem, by rw [← Matrix.mul_assoc, hLR]⟩⟩
      calc R * (R * L) = R * (L * R - H) := by rw [hLR, add_sub_cancel_right]
        _ = (R * L) * R - R * H := by rw [Matrix.mul_sub, Matrix.mul_assoc]
        _ = (R * L - H - (2 : ℂ) • 1) * R := by
          rw [hRH]; simp [Matrix.sub_mul, Matrix.add_mul, sub_sub]
    · rw [Finset.mem_coe, Finset.mem_image] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      constructor
      · by_cases hj_lt : j < n
        · exact ⟨subconstituentProj G α (j + 1),
            Algebra.subset_adjoin (Or.inr (Finset.mem_coe.mpr
              (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.succ_lt_succ hj_lt))))),
            raisingMatrix_mul_subconstituentProj G α j⟩
        · have hj_eq : j = n := by have := Finset.mem_range.mp hj; omega
          subst hj_eq
          refine ⟨0, Subalgebra.zero_mem _, ?_⟩
          rw [raisingMatrix_mul_subconstituentProj]
          have h0 : subconstituentProj (hypercubeGraph j) α (j + 1) = 0 := by
            ext x y; simp only [subconstituentProj_apply, Matrix.zero_apply]
            split_ifs with hxy hd
            · have hle : (hypercubeGraph j).dist α y ≤ j := by
                rw [dist_hypercubeGraph]
                exact (hammingDist_le_card_fintype).trans_eq (Fintype.card_fin j)
              omega
            · rfl
            · rfl
          rw [h0, Matrix.zero_mul]
      · cases j with
        | zero =>
          exact ⟨0, Subalgebra.zero_mem _, by simp [loweringMatrix_mul_subconstituentProj_zero]⟩
        | succ k =>
          exact ⟨subconstituentProj G α k,
            Algebra.subset_adjoin (Or.inr (Finset.mem_coe.mpr (Finset.mem_image_of_mem _
              (Finset.mem_range.mpr (Nat.lt_of_succ_lt (Finset.mem_range.mp hj)))))),
            loweringMatrix_mul_subconstituentProj_succ G α k⟩
  | algebraMap r =>
    exact ⟨⟨algebraMap ℂ _ r, Subalgebra.algebraMap_mem _ r,
      (Algebra.commute_algebraMap_right r R).eq⟩,
      ⟨algebraMap ℂ _ r, Subalgebra.algebraMap_mem _ r,
      (Algebra.commute_algebraMap_right r L).eq⟩⟩
  | add x y _ _ hx hy =>
    rcases hx with ⟨⟨X₁, hX₁, hr₁⟩, ⟨X₂, hX₂, hl₁⟩⟩
    rcases hy with ⟨⟨Y₁, hY₁, hr₂⟩, ⟨Y₂, hY₂, hl₂⟩⟩
    refine ⟨⟨X₁ + Y₁, Subalgebra.add_mem _ hX₁ hY₁, ?_⟩,
      ⟨X₂ + Y₂, Subalgebra.add_mem _ hX₂ hY₂, ?_⟩⟩
    · rw [Matrix.mul_add, hr₁, hr₂, Matrix.add_mul]
    · rw [Matrix.mul_add, hl₁, hl₂, Matrix.add_mul]
  | mul x y _ _ hx hy =>
    rcases hx with ⟨⟨X₁, hX₁, hr₁⟩, ⟨X₂, hX₂, hl₁⟩⟩
    rcases hy with ⟨⟨Y₁, hY₁, hr₂⟩, ⟨Y₂, hY₂, hl₂⟩⟩
    refine ⟨⟨X₁ * Y₁, Subalgebra.mul_mem _ hX₁ hY₁, ?_⟩,
      ⟨X₂ * Y₂, Subalgebra.mul_mem _ hX₂ hY₂, ?_⟩⟩
    · rw [← Matrix.mul_assoc, hr₁, Matrix.mul_assoc, hr₂, ← Matrix.mul_assoc]
    · rw [← Matrix.mul_assoc, hl₁, Matrix.mul_assoc, hl₂, ← Matrix.mul_assoc]

private lemma hypercube_pow_mul_commAlg (n : ℕ) (α : Fin n → Bool) (b : Bool) :
    ∀ (k : ℕ) {X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}, X ∈ hypercubeCommAlg n α →
      ∃ X' ∈ hypercubeCommAlg n α,
        evalRL (hypercubeGraph n) α (FreeMonoid.ofList (List.replicate k b)) * X =
          X' * evalRL (hypercubeGraph n) α (FreeMonoid.ofList (List.replicate k b))
  | 0, X, hX => ⟨X, hX, by simp [List.replicate_zero, FreeMonoid.ofList_nil]⟩
  | k + 1, X, hX => by
    rw [List.replicate_succ, FreeMonoid.ofList_cons, map_mul, Matrix.mul_assoc]
    obtain ⟨X₁, hX₁, h1⟩ := hypercube_pow_mul_commAlg n α b k hX
    cases b
    · simp only [evalRL_of_false]
      obtain ⟨X₂, hX₂, h2⟩ := (hypercube_step_mul_commAlg n α hX₁).2
      exact ⟨X₂, hX₂, by
        rw [h1, ← Matrix.mul_assoc (loweringMatrix (hypercubeGraph n) α) X₁, h2, Matrix.mul_assoc]⟩
    · simp only [evalRL_of_true]
      obtain ⟨X₂, hX₂, h2⟩ := (hypercube_step_mul_commAlg n α hX₁).1
      exact ⟨X₂, hX₂, by
        rw [h1, ← Matrix.mul_assoc (raisingMatrix (hypercubeGraph n) α) X₁, h2, Matrix.mul_assoc]⟩

private lemma list_split_first_ne {a : Bool} :
    ∀ {l : List Bool}, (!a) ∈ l →
      ∃ (k : ℕ) (tail : List Bool), l = List.replicate k a ++ (!a) :: tail
  | [], h => by simp at h
  | hd :: tl, h => by
    by_cases hhd : hd = !a
    · subst hhd; exact ⟨0, tl, rfl⟩
    · have htl : (!a) ∈ tl := (List.mem_cons.mp h).resolve_left (Ne.symm hhd)
      have ha : hd = a := by cases hd <;> cases a <;> simp_all
      subst ha; obtain ⟨k, tail, rfl⟩ := list_split_first_ne htl; exact ⟨k + 1, tail, rfl⟩

private lemma evalRL_mem_hypercubeCommAlg (n : ℕ) (α : Fin n → Bool) :
    ∀ (m : ℕ) (w : FreeMonoid Bool),
      w.toList.length = m → IsBalancedRL w →
      evalRL (hypercubeGraph n) α w ∈ hypercubeCommAlg n α := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro w hm hw
    rcases hlist : w.toList with _ | ⟨b, rest⟩
    · have hw1 : w = 1 := FreeMonoid.ext (by simpa using hlist)
      rw [hw1, evalRL_one]; exact Subalgebra.one_mem _
    · have hmem_not : (!b) ∈ rest := by
        have hcnt : (b :: rest).count false = (b :: rest).count true := by
          simpa [isBalancedRL_def, hlist] using hw
        cases b
        · rw [List.count_cons_self, List.count_cons_of_ne (by decide)] at hcnt
          simp only [Bool.not_false]; exact List.count_pos_iff.mp (by omega)
        · rw [List.count_cons_self, List.count_cons_of_ne (by decide)] at hcnt
          simp only [Bool.not_true]; exact List.count_pos_iff.mp (by omega)
      obtain ⟨k, tail, hrest⟩ := list_split_first_ne hmem_not
      have hw_eq : w = FreeMonoid.ofList (List.replicate k b) *
          (FreeMonoid.of b * FreeMonoid.of (!b)) * FreeMonoid.ofList tail := by
        apply FreeMonoid.ext
        rw [hlist, hrest, FreeMonoid.toList_mul, FreeMonoid.toList_mul, FreeMonoid.toList_mul,
          FreeMonoid.toList_ofList, FreeMonoid.toList_of, FreeMonoid.toList_of,
          FreeMonoid.toList_ofList]
        clear hm hw hlist hrest hmem_not ih
        induction k with | zero => simp | succ k ihk => simp [List.replicate_succ, ihk]
      have hpair_mem : evalRL (hypercubeGraph n) α (FreeMonoid.of b * FreeMonoid.of (!b)) ∈
          hypercubeCommAlg n α := by
        have hRL_mem : raisingMatrix (hypercubeGraph n) α * loweringMatrix (hypercubeGraph n) α ∈
            hypercubeCommAlg n α :=
          Algebra.subset_adjoin (Or.inl (Set.mem_singleton _))
        cases b
        · simp only [Bool.not_false, map_mul, evalRL_of_false, evalRL_of_true]
          have hLR : loweringMatrix (hypercubeGraph n) α * raisingMatrix (hypercubeGraph n) α =
              raisingMatrix (hypercubeGraph n) α * loweringMatrix (hypercubeGraph n) α +
                ∑ i ∈ Finset.range (n + 1),
                  ((n : ℂ) - 2 * (i : ℂ)) • subconstituentProj (hypercubeGraph n) α i :=
            sub_eq_iff_eq_add'.mp (loweringMatrix_mul_raisingMatrix_sub_hypercubeGraph n α)
          rw [hLR]
          exact Subalgebra.add_mem _ hRL_mem
            (Subalgebra.sum_mem _ fun i hi ↦
              Subalgebra.smul_mem _ (Algebra.subset_adjoin (Or.inr (Finset.mem_coe.mpr
                (Finset.mem_image_of_mem _ hi)))) _)
        · simp only [Bool.not_true, map_mul, evalRL_of_true, evalRL_of_false]; exact hRL_mem
      obtain ⟨X', hX', hcomm_pow⟩ := hypercube_pow_mul_commAlg n α b k hpair_mem
      let w' : FreeMonoid Bool := FreeMonoid.ofList (List.replicate k b ++ tail)
      have hw'_eval : evalRL (hypercubeGraph n) α w = X' * evalRL (hypercubeGraph n) α w' := by
        rw [hw_eq, map_mul, map_mul, hcomm_pow]
        simp only [w', FreeMonoid.ofList_append, map_mul]; exact Matrix.mul_assoc _ _ _
      have hw'_len : w'.toList.length < m := by
        rw [← hm, hlist, hrest]
        simp only [w', List.length_cons, List.length_append, List.length_replicate]; omega
      have hw'_bal : IsBalancedRL w' := by
        have hcnt : (b :: (List.replicate k b ++ ((!b) :: tail))).count false =
            (b :: (List.replicate k b ++ ((!b) :: tail))).count true := by
          simpa [isBalancedRL_def, hlist, hrest] using hw
        simp only [isBalancedRL_def, w']
        cases b <;> simp_all [List.count_append] <;> omega
      rw [hw'_eval]
      exact Subalgebra.mul_mem _ hX' (ih w'.toList.length hw'_len w' rfl hw'_bal)

/-- Every $n$-dimensional hypercube graph `hypercubeGraph n` is thin at every vertex `α`. -/
theorem isThinAt_hypercubeGraph (n : ℕ) (α : Fin n → Bool) :
    (hypercubeGraph n).IsThinAt α := by
  rw [isThinAt_iff_balanced_commute (@connected_hypercubeGraph n) (isBipartite_hypercubeGraph n)]
  intro w₁ w₂ hw₁ hw₂
  exact hypercubeCommAlg_comm n α
    (evalRL_mem_hypercubeCommAlg n α w₁.toList.length w₁ rfl hw₁)
    (evalRL_mem_hypercubeCommAlg n α w₂.toList.length w₂ rfl hw₂)

/-- The $3$-dimensional hypercube graph `hypercubeGraph 3` is thin at every vertex `α`. -/
theorem isThinAt_hypercubeGraph_three (α : Fin 3 → Bool) :
    (hypercubeGraph 3).IsThinAt α :=
  isThinAt_hypercubeGraph 3 α

private lemma dist_pathGraph_four_one (v : Fin 4) :
    (pathGraph 4).dist 1 v = if v = 1 then 0 else if v = 3 then 2 else 1 := by
  have hadj01 : (pathGraph 4).Adj 0 1 := by simp [pathGraph_adj]
  have hadj12 : (pathGraph 4).Adj 1 2 := by simp [pathGraph_adj]
  have hadj23 : (pathGraph 4).Adj 2 3 := by simp [pathGraph_adj]
  fin_cases v
  · exact dist_eq_one_iff_adj.mpr hadj01.symm
  · simp
  · exact dist_eq_one_iff_adj.mpr hadj12
  · have hle : (pathGraph 4).dist 1 3 ≤ 2 :=
      dist_le (Walk.cons hadj12 (Walk.cons hadj23 .nil))
    have hgt : 1 < (pathGraph 4).dist 1 3 :=
      (connected_pathGraph_add_one 3).one_lt_dist_of_ne_of_not_adj
        (u := (1 : Fin 4)) (v := 3) (by decide) (by simp [pathGraph_adj])
    change (pathGraph 4).dist 1 3 = if (3 : Fin 4) = 1 then 0 else if (3 : Fin 4) = 3 then 2 else 1
    simp only [Fin.reduceEq, ↓reduceIte]; omega

private lemma dist_pathGraph_four_zero (v : Fin 4) :
    (pathGraph 4).dist 0 v = v.val := by
  have hadj01 : (pathGraph 4).Adj 0 1 := by simp [pathGraph_adj]
  have hadj12 : (pathGraph 4).Adj 1 2 := by simp [pathGraph_adj]
  have hadj23 : (pathGraph 4).Adj 2 3 := by simp [pathGraph_adj]
  fin_cases v
  · simp
  · exact dist_eq_one_iff_adj.mpr hadj01
  · have hle : (pathGraph 4).dist 0 2 ≤ 2 := dist_le (Walk.cons hadj01 (Walk.cons hadj12 .nil))
    have hgt : 1 < (pathGraph 4).dist 0 2 :=
      (connected_pathGraph_add_one 3).one_lt_dist_of_ne_of_not_adj
        (u := (0 : Fin 4)) (v := 2) (by decide) (by simp [pathGraph_adj])
    change (pathGraph 4).dist 0 2 = 2; omega
  · have hle : (pathGraph 4).dist 0 3 ≤ 3 :=
      dist_le (Walk.cons hadj01 (Walk.cons hadj12 (Walk.cons hadj23 .nil)))
    have hge : 3 ≤ (pathGraph 4).dist 0 3 := by
      obtain ⟨p, hp⟩ := (connected_pathGraph_add_one 3).exists_walk_length_eq_dist 0 3
      rw [← hp]; rcases p with _ | ⟨hadj, q⟩; rename_i u
      have hu : u = 1 := by fin_cases u <;> simp [pathGraph_adj] at hadj ⊢
      subst hu
      have hq : 2 ≤ q.length := by
        have := dist_le q; rw [dist_pathGraph_four_one 3] at this; simpa using this
      rw [Walk.length_cons]; omega
    change (pathGraph 4).dist 0 3 = 3; omega

/-- The $4$-vertex path graph `pathGraph 4` is thin at endpoint `0`. -/
theorem isThinAt_pathGraph_four_zero : (pathGraph 4).IsThinAt 0 := by
  intro W _ i _
  refine (Submodule.finrank_mono inf_le_right).trans ?_
  by_cases hi : i < 4
  · let v₀ : Fin 4 := ⟨i, hi⟩
    have hspan : LinearMap.range (subconstituentProj (pathGraph 4) 0 i).mulVecLin ≤
        Submodule.span ℂ ({Pi.single v₀ (1 : ℂ)} : Set (Fin 4 → ℂ)) := by
      rintro _ ⟨x, rfl⟩
      have hvec : subconstituentProj (pathGraph 4) 0 i *ᵥ x =
          x v₀ • Pi.single v₀ (1 : ℂ) := by
        ext v; classical
        rw [mulVec_subconstituentProj, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
          dist_pathGraph_four_zero]
        by_cases hv0 : v = v₀
        · subst hv0; have hvi : (v₀ : Fin 4).val = i := rfl; simp [hvi]
        · have hne : v.val ≠ i := fun h ↦ hv0 (Fin.ext h)
          rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim),
            ite_eq_right_iff.mpr (fun h ↦ (hv0 h).elim), mul_zero]
      rw [Matrix.mulVecLin_apply, hvec]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    exact (Submodule.finrank_mono hspan).trans ((finrank_span_le_card _).trans (by simp))
  · have hzero : subconstituentProj (pathGraph 4) 0 i = 0 := by
      classical
      ext w v; rw [subconstituentProj_apply, Matrix.zero_apply]
      split_ifs with hwv h1
      · have hvlt : v.val < 4 := v.isLt; rw [dist_pathGraph_four_zero] at h1; omega
      · rfl
      · rfl
    rw [hzero]
    have hr : LinearMap.range (0 : Matrix (Fin 4) (Fin 4) ℂ).mulVecLin = ⊥ := by ext y; simp
    rw [hr]; simp

/-- The $4$-vertex path graph `pathGraph 4` is not thin at the internal vertex `1`. -/
theorem not_isThinAt_pathGraph_four_one : ¬ (pathGraph 4).IsThinAt 1 := by
  classical
  intro hthin
  let w₁ : FreeMonoid Bool := FreeMonoid.of true * FreeMonoid.of false
  let w₂ : FreeMonoid Bool := FreeMonoid.of false * FreeMonoid.of true
  have hcomm := commute_evalRL_of_isThinAt (connected_pathGraph_add_one 3) hthin
    (w₁ := w₁) (w₂ := w₂) (by simp [w₁, isBalancedRL_def]) (by simp [w₂, isBalancedRL_def])
  have heq := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ ↦ M 0 2) hcomm.eq
  have hR_eq : ∀ w v : Fin 4, raisingMatrix (pathGraph 4) 1 w v =
      if (w = 0 ∧ v = 1) ∨ (w = 2 ∧ v = 1) ∨ (w = 3 ∧ v = 2) then 1 else 0 := by
    intro w v; rw [raisingMatrix_apply]
    fin_cases w <;> fin_cases v <;> simp [pathGraph_adj, dist_pathGraph_four_one]
  have hL_eq : ∀ w v : Fin 4, loweringMatrix (pathGraph 4) 1 w v =
      if (w = 1 ∧ v = 0) ∨ (w = 1 ∧ v = 2) ∨ (w = 2 ∧ v = 3) then 1 else 0 := by
    intro w v; rw [loweringMatrix_apply]
    fin_cases w <;> fin_cases v <;> simp [pathGraph_adj, dist_pathGraph_four_one]
  have hrhs : (evalRL (pathGraph 4) 1 w₂ * evalRL (pathGraph 4) 1 w₁) 0 2 = 0 := by
    simp only [w₂, w₁, map_mul, evalRL_of_false, evalRL_of_true, Matrix.mul_apply,
      Fin.sum_univ_four, hR_eq, hL_eq]; norm_num
  have hlhs : (evalRL (pathGraph 4) 1 w₁ * evalRL (pathGraph 4) 1 w₂) 0 2 = 1 := by
    simp only [w₁, w₂, map_mul, evalRL_of_true, evalRL_of_false, Matrix.mul_apply,
      Fin.sum_univ_four, hR_eq, hL_eq]; norm_num
  rw [hlhs, hrhs] at heq; exact one_ne_zero heq

end HypercubeThinness

end SimpleGraph
