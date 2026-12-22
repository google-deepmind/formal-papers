module

public import PaperLib.Algebra.VectorLattice.Subspace

/-!
# Birkhoff–Jameson Normal Forms and Cofinality for Generated Riesz Subspaces

This module proves the Birkhoff/Jameson normal form theorems and cofinality domination theorem
for generated Riesz subspaces `VectorLattice.RieszSubspace.span (A : Set E)` of a linear subspace
`A : Submodule ℝ E`:

1. **Disjunctive–conjunctive (`⋁⋀`) normal form** (`mem_span_submodule_iff_exists_sup_inf`):
   every element of `RieszSubspace.span (A : Set E)` is a finite supremum of finite infima of
   elements of `A` (Jameson, *Ordered Linear Spaces*, Theorem 2.2.11).
2. **Conjunctive–disjunctive (`⋀⋁`) normal form** (`mem_span_submodule_iff_exists_inf_sup`):
   dually, every element of `RieszSubspace.span (A : Set E)` is a finite infimum of finite suprema
   of elements of `A`.
3. **Cofinality domination** (`exists_mem_abs_le_of_mem_span_submodule` and
   `exists_mem_le_of_mem_span_submodule`):
   if `A` is positively generated (`∀ a ∈ A, ∃ u ∈ A, 0 ≤ u ∧ a ≤ u`), then every element `x` in
   `RieszSubspace.span (A : Set E)` satisfies `|x| ≤ u` (and hence `x ≤ u`) for some `u ∈ A` with
   `0 ≤ u`.

## Main declarations

- `VectorLattice.RieszSubspace.mem_span_submodule_iff_exists_sup_inf`
- `VectorLattice.RieszSubspace.mem_span_submodule_iff_exists_inf_sup`
- `VectorLattice.RieszSubspace.exists_mem_abs_le_of_mem_span_submodule`
- `VectorLattice.RieszSubspace.exists_mem_le_of_mem_span_submodule`

## References

* Anthony W. Wickstead, *Tensor Products of Archimedean Riesz Spaces: a Representational
  Approach*, arXiv:2402.04934 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace VectorLattice

namespace RieszSubspace

section NormalForm

private lemma sup'_add_right {E ι : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → E) (z : E) :
    s.sup' hs f + z = s.sup' hs fun i ↦ f i + z :=
  Finset.apply_sup'_eq_sup'_comp hs (· + z) fun a b ↦ sup_add a b z

private lemma inf'_add_right {E ι : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → E) (z : E) :
    s.inf' hs f + z = s.inf' hs fun i ↦ f i + z :=
  Finset.apply_inf'_eq_inf'_comp hs (· + z) fun a b ↦ inf_add a b z

private lemma smul_sup'_of_nonneg {E ι : Type*} [AddCommGroup E] [Lattice E]
    [Module ℝ E] [PosSMulMono ℝ E] {r : ℝ} (hr : 0 ≤ r) (s : Finset ι)
    (hs : s.Nonempty) (f : ι → E) :
    r • s.sup' hs f = s.sup' hs fun i ↦ r • f i :=
  Finset.apply_sup'_eq_sup'_comp hs (r • ·) (smul_sup_of_nonneg hr)

private lemma smul_inf'_of_nonneg {E ι : Type*} [AddCommGroup E] [Lattice E]
    [Module ℝ E] [PosSMulMono ℝ E] {r : ℝ} (hr : 0 ≤ r) (s : Finset ι)
    (hs : s.Nonempty) (f : ι → E) :
    r • s.inf' hs f = s.inf' hs fun i ↦ r • f i :=
  Finset.apply_inf'_eq_inf'_comp hs (r • ·) (smul_inf_of_nonneg hr)

private lemma neg_sup' {E ι : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → E) :
    -(s.sup' hs f) = s.inf' hs fun i ↦ -(f i) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i t hi ht ih => rw [Finset.sup'_cons ht, Finset.inf'_cons ht, neg_sup, ih]

private lemma neg_inf' {E ι : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → E) :
    -(s.inf' hs f) = s.sup' hs fun i ↦ -(f i) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i t hi ht ih => rw [Finset.inf'_cons ht, Finset.sup'_cons ht, neg_inf, ih]

private lemma sup'_equiv {E α β : Type*} [SemilatticeSup E] [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] (e : α ≃ β) (f : β → E) :
    Finset.univ.sup' Finset.univ_nonempty f =
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ f (e a)) := by
  refine le_antisymm
    (Finset.sup'_le _ _ fun b _ ↦ ?_)
    (Finset.sup'_le _ _ fun a _ ↦ Finset.le_sup' f (Finset.mem_univ (e a)))
  calc f b = f (e (e.symm b)) := congrArg f (e.apply_symm_apply b).symm
    _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun a ↦ f (e a)) :=
      Finset.le_sup' (fun a ↦ f (e a)) (Finset.mem_univ (e.symm b))

private lemma inf'_equiv {E α β : Type*} [SemilatticeInf E] [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] (e : α ≃ β) (f : β → E) :
    Finset.univ.inf' Finset.univ_nonempty f =
      Finset.univ.inf' Finset.univ_nonempty (fun a ↦ f (e a)) := by
  refine le_antisymm
    (Finset.le_inf' _ _ fun a _ ↦ Finset.inf'_le f (Finset.mem_univ (e a)))
    (Finset.le_inf' _ _ fun b _ ↦ ?_)
  calc Finset.univ.inf' Finset.univ_nonempty (fun a ↦ f (e a))
      ≤ f (e (e.symm b)) := Finset.inf'_le (fun a ↦ f (e a)) (Finset.mem_univ (e.symm b))
    _ = f b := congrArg f (e.apply_symm_apply b)

private lemma sup'_prod {E α β : Type*} [SemilatticeSup E] [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] (f : α → β → E) :
    Finset.univ.sup' Finset.univ_nonempty (fun a ↦ Finset.univ.sup' Finset.univ_nonempty (f a)) =
      Finset.univ.sup' Finset.univ_nonempty (fun p : α × β ↦ f p.1 p.2) := by
  refine le_antisymm
    (Finset.sup'_le _ _ fun a _ ↦ Finset.sup'_le _ _ fun b _ ↦
      Finset.le_sup' (fun p : α × β ↦ f p.1 p.2) (Finset.mem_univ (a, b)))
    (Finset.sup'_le _ _ fun p _ ↦
      (Finset.le_sup' (f p.1) (Finset.mem_univ p.2)).trans
        (Finset.le_sup' (fun a ↦ Finset.univ.sup' Finset.univ_nonempty (f a))
          (Finset.mem_univ p.1)))

private lemma inf'_prod {E α β : Type*} [SemilatticeInf E] [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] (f : α → β → E) :
    Finset.univ.inf' Finset.univ_nonempty (fun a ↦ Finset.univ.inf' Finset.univ_nonempty (f a)) =
      Finset.univ.inf' Finset.univ_nonempty (fun p : α × β ↦ f p.1 p.2) := by
  refine le_antisymm
    (Finset.le_inf' _ _ fun p _ ↦
      (Finset.inf'_le (fun a ↦ Finset.univ.inf' Finset.univ_nonempty (f a))
        (Finset.mem_univ p.1)).trans (Finset.inf'_le (f p.1) (Finset.mem_univ p.2)))
    (Finset.le_inf' _ _ fun a _ ↦ Finset.le_inf' _ _ fun b _ ↦
      Finset.inf'_le (fun p : α × β ↦ f p.1 p.2) (Finset.mem_univ (a, b)))

private lemma sup'_sup'_distrib_inf {E : Type*} [DistribLattice E] {m₁ m₂ : ℕ}
    (u : Fin (m₁ + 1) → E) (v : Fin (m₂ + 1) → E) :
    (Finset.univ.sup' Finset.univ_nonempty u) ⊓ (Finset.univ.sup' Finset.univ_nonempty v) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun p : Fin (m₁ + 1) × Fin (m₂ + 1) ↦ u p.1 ⊓ v p.2) := by
  rw [Finset.sup'_inf_distrib_right Finset.univ_nonempty u]
  have h1 : ∀ i : Fin (m₁ + 1),
      u i ⊓ Finset.univ.sup' Finset.univ_nonempty v =
        Finset.univ.sup' Finset.univ_nonempty (fun j ↦ u i ⊓ v j) :=
    fun i ↦ Finset.sup'_inf_distrib_left Finset.univ_nonempty v (u i)
  simp_rw [h1]
  exact sup'_prod (fun i j ↦ u i ⊓ v j)

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E]

omit [PosSMulMono ℝ E] in
private lemma exists_sup_inf_of_inf_sup (A : Submodule ℝ E) :
    ∀ (m : ℕ) (n : Fin (m + 1) → ℕ) (f : ∀ i, Fin (n i + 1) → E),
      (∀ i j, f i j ∈ A) →
      ∃ (p : ℕ) (q : Fin (p + 1) → ℕ) (b : ∀ k, Fin (q k + 1) → E),
        (∀ k l, b k l ∈ A) ∧
        Finset.univ.inf' Finset.univ_nonempty
          (fun i ↦ Finset.univ.sup' Finset.univ_nonempty (f i)) =
        Finset.univ.sup' Finset.univ_nonempty
          (fun k ↦ Finset.univ.inf' Finset.univ_nonempty (b k)) := by
  let _ : DistribLattice E := AddGroup.toDistribLattice E
  intro m
  induction m with
  | zero =>
    intro n f hf
    refine ⟨n 0, fun _ ↦ 0, fun k _ ↦ f 0 k, fun k _ ↦ hf 0 k, ?_⟩
    refine le_antisymm ?_ ?_
    · refine (Finset.inf'_le (fun i : Fin 1 ↦ Finset.univ.sup' Finset.univ_nonempty (f i))
          (Finset.mem_univ 0)).trans (Finset.sup'_le _ _ fun j _ ↦ ?_)
      have hmin : f 0 j = Finset.univ.inf' Finset.univ_nonempty (fun _ : Fin 1 ↦ f 0 j) := by
        refine le_antisymm (Finset.le_inf' _ _ fun _ _ ↦ le_rfl)
          (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 1)))
      rw [hmin]
      exact Finset.le_sup' (fun k ↦ Finset.univ.inf' Finset.univ_nonempty (fun _ : Fin 1 ↦ f 0 k))
        (Finset.mem_univ j)
    · refine Finset.sup'_le _ _ fun j _ ↦ Finset.le_inf' _ _ fun i _ ↦ ?_
      rw [Fin.eq_zero i]
      exact (Finset.inf'_le (fun _ : Fin 1 ↦ f 0 j) (Finset.mem_univ (0 : Fin 1))).trans
        (Finset.le_sup' (f 0) (Finset.mem_univ j))
  | succ m ih =>
    intro n f hf
    obtain ⟨p₁, q₁, b₁, hb₁, hih⟩ :=
      ih (fun i ↦ n i.castSucc) (fun i j ↦ f i.castSucc j) (fun i j ↦ hf i.castSucc j)
    have hsplit :
        Finset.univ.inf' Finset.univ_nonempty
            (fun i : Fin (m + 2) ↦ Finset.univ.sup' Finset.univ_nonempty (f i)) =
          (Finset.univ.inf' Finset.univ_nonempty
              (fun i : Fin (m + 1) ↦ Finset.univ.sup' Finset.univ_nonempty (f i.castSucc))) ⊓
            (Finset.univ.sup' Finset.univ_nonempty (f (Fin.last (m + 1)))) := by
      refine le_antisymm (le_inf (Finset.le_inf' _ _ fun i _ ↦ Finset.inf'_le _ (Finset.mem_univ _))
        (Finset.inf'_le _ (Finset.mem_univ _))) (Finset.le_inf' _ _ fun i _ ↦ ?_)
      refine Fin.lastCases (motive := fun i ↦ _ ≤ Finset.univ.sup' Finset.univ_nonempty (f i))
        inf_le_right (fun j ↦ inf_le_of_left_le (Finset.inf'_le _ (Finset.mem_univ j))) i
    rw [hsplit, hih]
    let nLast := n (Fin.last (m + 1))
    let e : Fin ((p₁ + 1) * (nLast + 1)) ≃ Fin (p₁ + 1) × Fin (nLast + 1) :=
      finProdFinEquiv.symm
    have hpos : 0 < (p₁ + 1) * (nLast + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    let p : ℕ := (p₁ + 1) * (nLast + 1) - 1
    have hp : p + 1 = (p₁ + 1) * (nLast + 1) := Nat.succ_pred_eq_of_pos hpos
    let e' : Fin (p + 1) ≃ Fin (p₁ + 1) × Fin (nLast + 1) := (Fin.castOrderIso hp).toEquiv.trans e
    let q : Fin (p + 1) → ℕ := fun k ↦ q₁ (e' k).1 + 1
    let b : ∀ k, Fin (q k + 1) → E := fun k l ↦
      Fin.lastCases (f (Fin.last (m + 1)) (e' k).2) (fun j ↦ b₁ (e' k).1 j) l
    refine ⟨p, q, b, fun k l ↦ ?_, ?_⟩
    · refine Fin.lastCases (motive := fun x ↦ b k x ∈ A) ?_ ?_ l
      · change Fin.lastCases (f (Fin.last (m + 1)) (e' k).2) (fun j ↦ b₁ (e' k).1 j)
          (Fin.last (q k)) ∈ A
        rw [Fin.lastCases_last]
        exact hf (Fin.last (m + 1)) (e' k).2
      · intro j
        change Fin.lastCases (f (Fin.last (m + 1)) (e' k).2) (fun j ↦ b₁ (e' k).1 j)
          j.castSucc ∈ A
        rw [Fin.lastCases_castSucc]
        exact hb₁ (e' k).1 j
    · rw [sup'_sup'_distrib_inf]
      have hcell : ∀ k : Fin (p + 1),
          Finset.univ.inf' Finset.univ_nonempty (b k) =
            (Finset.univ.inf' Finset.univ_nonempty (b₁ (e' k).1)) ⊓
              f (Fin.last (m + 1)) (e' k).2 := by
        intro k
        refine le_antisymm (le_inf (Finset.le_inf' _ _ fun j _ ↦ ?_) ?_)
          (Finset.le_inf' _ _ fun l _ ↦ ?_)
        · refine (Finset.inf'_le (b k) (Finset.mem_univ j.castSucc)).trans_eq ?_
          change Fin.lastCases (f (Fin.last (m + 1)) (e' k).2) (fun j ↦ b₁ (e' k).1 j)
            j.castSucc = b₁ (e' k).1 j
          rw [Fin.lastCases_castSucc]
        · refine (Finset.inf'_le (b k) (Finset.mem_univ (Fin.last (q k)))).trans_eq ?_
          change Fin.lastCases (f (Fin.last (m + 1)) (e' k).2) (fun j ↦ b₁ (e' k).1 j)
            (Fin.last (q k)) = f (Fin.last (m + 1)) (e' k).2
          rw [Fin.lastCases_last]
        · refine Fin.lastCases (motive := fun x ↦ _ ⊓ _ ≤ b k x) ?_ (fun j ↦ ?_) l
          · simpa only [b, Fin.lastCases_last] using inf_le_right
          · simpa only [b, Fin.lastCases_castSucc] using
              inf_le_of_left_le (Finset.inf'_le _ (Finset.mem_univ j))
      simp_rw [hcell]
      exact sup'_equiv e' fun t ↦
        Finset.univ.inf' Finset.univ_nonempty (b₁ t.1) ⊓ f (Fin.last (m + 1)) t.2

omit [PosSMulMono ℝ E] in
private lemma exists_sup_inf_of_add (A : Submodule ℝ E)
    {m₁ m₂ : ℕ} {n₁ : Fin (m₁ + 1) → ℕ} {n₂ : Fin (m₂ + 1) → ℕ}
    {a₁ : ∀ i, Fin (n₁ i + 1) → E} {a₂ : ∀ j, Fin (n₂ j + 1) → E}
    (ha₁ : ∀ i j, a₁ i j ∈ A) (ha₂ : ∀ i j, a₂ i j ∈ A) :
    ∃ (p : ℕ) (q : Fin (p + 1) → ℕ) (b : ∀ k, Fin (q k + 1) → E),
      (∀ k l, b k l ∈ A) ∧
      (Finset.univ.sup' Finset.univ_nonempty
          (fun i ↦ Finset.univ.inf' Finset.univ_nonempty (a₁ i))) +
        (Finset.univ.sup' Finset.univ_nonempty
          (fun j ↦ Finset.univ.inf' Finset.univ_nonempty (a₂ j))) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun k ↦ Finset.univ.inf' Finset.univ_nonempty (b k)) := by
  have h1 : ∀ i : Fin (m₁ + 1),
      (Finset.univ.inf' Finset.univ_nonempty (a₁ i)) +
        (Finset.univ.sup' Finset.univ_nonempty
          (fun j ↦ Finset.univ.inf' Finset.univ_nonempty (a₂ j))) =
      Finset.univ.sup' Finset.univ_nonempty fun j ↦
        (Finset.univ.inf' Finset.univ_nonempty (a₁ i)) +
          Finset.univ.inf' Finset.univ_nonempty (a₂ j) := fun i ↦ by
    rw [add_comm, sup'_add_right]
    refine Finset.sup'_congr Finset.univ_nonempty rfl fun j _ ↦ add_comm _ _
  have h2 : ∀ (i : Fin (m₁ + 1)) (j : Fin (m₂ + 1)),
      (Finset.univ.inf' Finset.univ_nonempty (a₁ i)) +
        (Finset.univ.inf' Finset.univ_nonempty (a₂ j)) =
      Finset.univ.inf' Finset.univ_nonempty fun p : Fin (n₁ i + 1) × Fin (n₂ j + 1) ↦
        a₁ i p.1 + a₂ j p.2 := fun i j ↦ by
    rw [inf'_add_right]
    have hinner : ∀ u : Fin (n₁ i + 1),
        a₁ i u + Finset.univ.inf' Finset.univ_nonempty (a₂ j) =
          Finset.univ.inf' Finset.univ_nonempty (fun v ↦ a₁ i u + a₂ j v) := fun u ↦ by
      rw [add_comm, inf'_add_right]
      refine Finset.inf'_congr Finset.univ_nonempty rfl fun v _ ↦ add_comm _ _
    simp_rw [hinner]
    exact inf'_prod (fun u v ↦ a₁ i u + a₂ j v)
  rw [sup'_add_right]
  simp_rw [h1, h2]
  let e : Fin ((m₁ + 1) * (m₂ + 1)) ≃ Fin (m₁ + 1) × Fin (m₂ + 1) := finProdFinEquiv.symm
  let p : ℕ := (m₁ + 1) * (m₂ + 1) - 1
  have hp : p + 1 = (m₁ + 1) * (m₂ + 1) :=
    Nat.succ_pred_eq_of_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  let e' : Fin (p + 1) ≃ Fin (m₁ + 1) × Fin (m₂ + 1) := (Fin.castOrderIso hp).toEquiv.trans e
  let eInner (k : Fin (p + 1)) :
      Fin ((n₁ (e' k).1 + 1) * (n₂ (e' k).2 + 1)) ≃ Fin (n₁ (e' k).1 + 1) × Fin (n₂ (e' k).2 + 1) :=
    finProdFinEquiv.symm
  let q : Fin (p + 1) → ℕ := fun k ↦ (n₁ (e' k).1 + 1) * (n₂ (e' k).2 + 1) - 1
  have hq (k : Fin (p + 1)) : q k + 1 = (n₁ (e' k).1 + 1) * (n₂ (e' k).2 + 1) :=
    Nat.succ_pred_eq_of_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  let eInner' (k : Fin (p + 1)) :
      Fin (q k + 1) ≃ Fin (n₁ (e' k).1 + 1) × Fin (n₂ (e' k).2 + 1) :=
    (Fin.castOrderIso (hq k)).toEquiv.trans (eInner k)
  let b : ∀ k, Fin (q k + 1) → E :=
    fun k l ↦ a₁ (e' k).1 (eInner' k l).1 + a₂ (e' k).2 (eInner' k l).2
  refine ⟨p, q, b, fun k l ↦ A.add_mem (ha₁ _ _) (ha₂ _ _), ?_⟩
  rw [sup'_prod, sup'_equiv e']
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun k _ ↦ ?_
  exact inf'_equiv (eInner' k) fun uv ↦ a₁ (e' k).1 uv.1 + a₂ (e' k).2 uv.2

omit [IsOrderedAddMonoid E] [PosSMulMono ℝ E] in
private lemma exists_sup_inf_of_sup (A : Submodule ℝ E)
    {m₁ m₂ : ℕ} {n₁ : Fin (m₁ + 1) → ℕ} {n₂ : Fin (m₂ + 1) → ℕ}
    {a₁ : ∀ i, Fin (n₁ i + 1) → E} {a₂ : ∀ j, Fin (n₂ j + 1) → E}
    (ha₁ : ∀ i j, a₁ i j ∈ A) (ha₂ : ∀ i j, a₂ i j ∈ A) :
    ∃ (p : ℕ) (q : Fin (p + 1) → ℕ) (b : ∀ k, Fin (q k + 1) → E),
      (∀ k l, b k l ∈ A) ∧
      (Finset.univ.sup' Finset.univ_nonempty
          (fun i ↦ Finset.univ.inf' Finset.univ_nonempty (a₁ i))) ⊔
        (Finset.univ.sup' Finset.univ_nonempty
          (fun j ↦ Finset.univ.inf' Finset.univ_nonempty (a₂ j))) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun k ↦ Finset.univ.inf' Finset.univ_nonempty (b k)) := by
  let p : ℕ := m₁ + m₂ + 1
  have hp : p + 1 = (m₁ + 1) + (m₂ + 1) := by omega
  let e : Fin (p + 1) ≃ Fin (m₁ + 1) ⊕ Fin (m₂ + 1) :=
    (Fin.castOrderIso hp).toEquiv.trans (finSumFinEquiv (m := m₁ + 1) (n := m₂ + 1)).symm
  let q : Fin (p + 1) → ℕ := Sum.elim n₁ n₂ ∘ e
  let bFun : ∀ s : Fin (m₁ + 1) ⊕ Fin (m₂ + 1), Fin (Sum.elim n₁ n₂ s + 1) → E :=
    Sum.rec (fun i l' ↦ a₁ i l') (fun j l' ↦ a₂ j l')
  let b : ∀ k, Fin (q k + 1) → E := fun k ↦ bFun (e k)
  refine ⟨p, q, b, fun k l ↦ ?_, ?_⟩
  · change bFun (e k) l ∈ A
    exact Sum.rec (motive := fun s ↦ ∀ l' : Fin (Sum.elim n₁ n₂ s + 1), bFun s l' ∈ A)
      (fun i l' ↦ ha₁ i l') (fun j l' ↦ ha₂ j l') (e k) l
  · have hcell : ∀ k : Fin (p + 1),
        Finset.univ.inf' Finset.univ_nonempty (b k) =
          Sum.elim (fun i ↦ Finset.univ.inf' Finset.univ_nonempty (a₁ i))
            (fun j ↦ Finset.univ.inf' Finset.univ_nonempty (a₂ j)) (e k) := by
      intro k
      change Finset.univ.inf' Finset.univ_nonempty (bFun (e k)) = _
      generalize e k = s
      cases s with
      | inl i => rfl
      | inr j => rfl
    simp_rw [hcell]
    let f₀ : Fin (m₁ + 1) ⊕ Fin (m₂ + 1) → E :=
      Sum.elim (fun i ↦ Finset.univ.inf' Finset.univ_nonempty (a₁ i))
        (fun j ↦ Finset.univ.inf' Finset.univ_nonempty (a₂ j))
    rw [← sup'_equiv e f₀]
    refine le_antisymm ?_ ?_
    · refine sup_le (Finset.sup'_le _ _ fun i _ ↦ ?_) (Finset.sup'_le _ _ fun j _ ↦ ?_)
      · exact (Finset.le_sup' f₀ (Finset.mem_univ (Sum.inl i)))
      · exact (Finset.le_sup' f₀ (Finset.mem_univ (Sum.inr j)))
    · refine Finset.sup'_le _ _ fun s _ ↦ ?_
      cases s with
      | inl i => exact le_sup_of_le_left (Finset.le_sup'
          (fun i' ↦ Finset.univ.inf' Finset.univ_nonempty (a₁ i')) (Finset.mem_univ i))
      | inr j => exact le_sup_of_le_right (Finset.le_sup'
          (fun j' ↦ Finset.univ.inf' Finset.univ_nonempty (a₂ j')) (Finset.mem_univ j))

/-- **Jameson Theorem 2.2.11 / Birkhoff normal form (`⋁⋀`)**: for any linear subspace
`A : Submodule ℝ E`, the Riesz subspace generated by `A` consists precisely of finite suprema of
finite infima of elements of `A`. -/
theorem mem_span_submodule_iff_exists_sup_inf (A : Submodule ℝ E) {x : E} :
    x ∈ span (A : Set E) ↔
      ∃ (m : ℕ) (n : Fin (m + 1) → ℕ) (a : ∀ i, Fin (n i + 1) → E),
        (∀ i j, a i j ∈ A) ∧
        x = Finset.univ.sup' Finset.univ_nonempty
          (fun i ↦ Finset.univ.inf' Finset.univ_nonempty (fun j ↦ a i j)) := by
  let S_sup_inf : Set E := {y : E |
    ∃ (m : ℕ) (n : Fin (m + 1) → ℕ) (a : ∀ i, Fin (n i + 1) → E),
      (∀ i j, a i j ∈ A) ∧
      y = Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ Finset.univ.inf' Finset.univ_nonempty (fun j ↦ a i j))}
  have hmem_A : ∀ y ∈ A, y ∈ S_sup_inf := fun y hy ↦ by
    refine ⟨0, fun _ ↦ 0, fun _ _ ↦ y, fun _ _ ↦ hy, ?_⟩
    simp
  have hsub_span : S_sup_inf ⊆ (span (A : Set E) : Set E) := by
    rintro _ ⟨m, n, a, ha, rfl⟩
    refine Finset.sup'_mem (span (A : Set E) : Set E)
      (fun u hu v hv ↦ (span (A : Set E)).sup_mem hu hv) _ _ _ fun i _ ↦ ?_
    exact Finset.inf'_mem (span (A : Set E) : Set E)
      (fun u hu v hv ↦ (span (A : Set E)).inf_mem hu hv) _ _ _ fun j _ ↦
        subset_span (ha i j)
  let L : RieszSubspace E :=
    { carrier := S_sup_inf
      zero_mem' := hmem_A 0 A.zero_mem
      add_mem' := fun {u v} hu hv ↦ by
        change u ∈ S_sup_inf at hu
        change v ∈ S_sup_inf at hv
        rcases hu with ⟨m₁, n₁, a₁, ha₁, rfl⟩
        rcases hv with ⟨m₂, n₂, a₂, ha₂, rfl⟩
        exact exists_sup_inf_of_add A ha₁ ha₂
      smul_mem' := fun r u hu ↦ by
        change u ∈ S_sup_inf at hu
        rcases hu with ⟨m, n, a, ha, rfl⟩
        rcases le_total 0 r with hr | hr
        · refine ⟨m, n, fun i j ↦ r • a i j, fun i j ↦ A.smul_mem r (ha i j), ?_⟩
          rw [smul_sup'_of_nonneg hr]
          exact Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ smul_inf'_of_nonneg hr _ _ _
        · have hnr : 0 ≤ -r := neg_nonneg.mpr hr
          rw [show r • Finset.univ.sup' Finset.univ_nonempty
              (fun i ↦ Finset.univ.inf' Finset.univ_nonempty (a i)) =
            -((-r) • Finset.univ.sup' Finset.univ_nonempty
              (fun i ↦ Finset.univ.inf' Finset.univ_nonempty (a i))) by
            rw [neg_smul, neg_neg]]
          rw [smul_sup'_of_nonneg hnr, neg_sup']
          have hneg : ∀ i, -((-r) • Finset.univ.inf' Finset.univ_nonempty (a i)) =
              Finset.univ.sup' Finset.univ_nonempty (fun j ↦ r • a i j) := fun i ↦ by
            rw [smul_inf'_of_nonneg hnr, neg_inf']
            refine Finset.sup'_congr Finset.univ_nonempty rfl fun j _ ↦ ?_
            rw [← neg_smul, neg_neg]
          simp_rw [hneg]
          exact exists_sup_inf_of_inf_sup A m n (fun i j ↦ r • a i j)
            (fun i j ↦ A.smul_mem r (ha i j))
      sup_mem' := fun {u v} hu hv ↦ by
        change u ∈ S_sup_inf at hu
        change v ∈ S_sup_inf at hv
        rcases hu with ⟨m₁, n₁, a₁, ha₁, rfl⟩
        rcases hv with ⟨m₂, n₂, a₂, ha₂, rfl⟩
        exact exists_sup_inf_of_sup A ha₁ ha₂ }
  have hspan_le : span (A : Set E) ≤ L := span_le.mpr hmem_A
  exact ⟨fun hx ↦ hspan_le hx, fun hx ↦ hsub_span hx⟩

/-- Dual Birkhoff/Jameson normal form (`⋀⋁`): for any linear subspace `A : Submodule ℝ E`,
`x ∈ RieszSubspace.span (A : Set E)` if and only if `x` is a finite infimum of finite suprema
of elements of `A`. -/
theorem mem_span_submodule_iff_exists_inf_sup (A : Submodule ℝ E) {x : E} :
    x ∈ span (A : Set E) ↔
      ∃ (m : ℕ) (n : Fin (m + 1) → ℕ) (a : ∀ i, Fin (n i + 1) → E),
        (∀ i j, a i j ∈ A) ∧
        x = Finset.univ.inf' Finset.univ_nonempty
          (fun i ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ a i j)) := by
  constructor
  · intro hx
    obtain ⟨m, n, a, ha, hneg⟩ :=
      (mem_span_submodule_iff_exists_sup_inf A).mp ((span (A : Set E)).neg_mem hx)
    refine ⟨m, n, fun i j ↦ -(a i j), fun i j ↦ A.neg_mem (ha i j), ?_⟩
    calc x = -(-x) := (neg_neg x).symm
      _ = -(Finset.univ.sup' Finset.univ_nonempty
          (fun i ↦ Finset.univ.inf' Finset.univ_nonempty (a i))) := congrArg Neg.neg hneg
      _ = Finset.univ.inf' Finset.univ_nonempty
          (fun i ↦ -(Finset.univ.inf' Finset.univ_nonempty (a i))) := neg_sup' _ _ _
      _ = Finset.univ.inf' Finset.univ_nonempty
          (fun i ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ -(a i j))) :=
        Finset.inf'_congr Finset.univ_nonempty rfl fun i _ ↦ neg_inf' _ _ _
  · rintro ⟨m, n, a, ha, rfl⟩
    refine Finset.inf'_mem (span (A : Set E) : Set E)
      (fun u hu v hv ↦ (span (A : Set E)).inf_mem hu hv) _ _ _ fun i _ ↦ ?_
    exact Finset.sup'_mem (span (A : Set E) : Set E)
      (fun u hu v hv ↦ (span (A : Set E)).sup_mem hu hv) _ _ _ fun j _ ↦
        subset_span (ha i j)

/-- **Cofinality**: if a linear subspace `A : Submodule ℝ E` is positively generated
(`∀ a ∈ A, ∃ u ∈ A, 0 ≤ u ∧ a ≤ u`), then every element `x ∈ RieszSubspace.span (A : Set E)`
is dominated in modulus `|x| ≤ u` by some `u ∈ A` with `0 ≤ u`. -/
theorem exists_mem_abs_le_of_mem_span_submodule {A : Submodule ℝ E}
    (hpos : ∀ a ∈ A, ∃ u ∈ A, 0 ≤ u ∧ a ≤ u) {x : E} (hx : x ∈ span (A : Set E)) :
    ∃ u ∈ A, 0 ≤ u ∧ |x| ≤ u := by
  have hle : ∀ y ∈ span (A : Set E), ∃ u ∈ A, 0 ≤ u ∧ y ≤ u := by
    intro y hy
    obtain ⟨m, n, a, ha, rfl⟩ := (mem_span_submodule_iff_exists_sup_inf A).mp hy
    have hcell : ∀ i : Fin (m + 1), ∃ u ∈ A, 0 ≤ u ∧
        Finset.univ.inf' Finset.univ_nonempty (fun j ↦ a i j) ≤ u := by
      intro i
      obtain ⟨u, huA, hu0, hau⟩ := hpos (a i 0) (ha i 0)
      exact ⟨u, huA, hu0, (Finset.inf'_le _ (Finset.mem_univ 0)).trans hau⟩
    choose u huA hu0 hle_u using hcell
    refine ⟨∑ i : Fin (m + 1), u i, A.sum_mem fun i _ ↦ huA i,
      Finset.sum_nonneg fun i _ ↦ hu0 i, Finset.sup'_le _ _ fun i _ ↦ ?_⟩
    exact (hle_u i).trans (Finset.single_le_sum (fun j _ ↦ hu0 j) (Finset.mem_univ i))
  exact hle |x| ((span (A : Set E)).abs_mem hx)

/-- Upper-bound cofinality corollary for positively generated subspaces. -/
theorem exists_mem_le_of_mem_span_submodule {A : Submodule ℝ E}
    (hpos : ∀ a ∈ A, ∃ u ∈ A, 0 ≤ u ∧ a ≤ u) {x : E} (hx : x ∈ span (A : Set E)) :
    ∃ u ∈ A, 0 ≤ u ∧ x ≤ u :=
  let ⟨u, huA, hu0, hxu⟩ := exists_mem_abs_le_of_mem_span_submodule hpos hx
  ⟨u, huA, hu0, (le_abs_self x).trans hxu⟩

end NormalForm

end RieszSubspace

end VectorLattice
