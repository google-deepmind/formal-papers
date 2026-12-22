module

public import PaperLib.Combinatorics.Matroid.Connectivity
public import PaperLib.Combinatorics.Matroid.Representable

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Circuit Ear Decompositions, Connected Components, and Vector Matroid Separations

This module develops Coullard–Hellerstein circuit ear decompositions on matroids, the partition of
finitary and finite matroids into connected separator components, and the linear-algebraic theory of
separations, direct-sum zero-sum splittings, and circuit dependencies in `Matroid.vectorMatroid`.

## Main declarations
- `Matroid.earPrefix`, `Matroid.IsEarSeq`, `Matroid.IsEarSeq.rk_earPrefix_succ_sub`: prefix unions
  and circuit ear decompositions with subtraction-free and finite-rank difference rank-step laws.
- `Matroid.IsEarSeq.restrict_earPrefix_connected`, `Matroid.IsEarSeq.restrict_earPrefix_loopless`,
  `Matroid.IsEarSeq.restrict_earPrefix_coloopless`, `Matroid.IsEarSeq.two_le_ncard_earPrefix`:
  prefix connectedness, looplessness, colooplessness, and cardinality bounds.
- `Matroid.exists_isEarSeq_of_connected`, `Matroid.connected_iff_exists_isEarSeq`:
  Coullard–Hellerstein's ear decomposition characterization of connected finite matroids.
- `Matroid.connectedComponents`, `Matroid.exists_partition_connected_separators`:
  connected components and finite partition into connected separators summing to `M.E.ncard` and
  `M.rank`.
- `Matroid.vectorMatroid_isSeparator_iff_disjoint_span`,
  `Matroid.vectorMatroid_isSeparator_iff_finrank_eq_add`,
  `Matroid.vectorMatroid_sum_eq_zero_of_isSeparator`: subspace disjointness, `finrank` additivity,
  and direct-sum zero-sum splitting across separators of `Matroid.vectorMatroid`.
- `Matroid.vectorMatroid_finite_of_isCircuit`,
  `Matroid.vectorMatroid_finrank_span_add_one_of_isCircuit`,
  `Matroid.vectorMatroid_exists_finsum_eq_zero_of_isCircuit`,
  `Matroid.vectorMatroid_exists_sum_eq_zero_of_isCircuit`: finiteness, span dimension, and
  full-support linear dependency of circuits in `Matroid.vectorMatroid`.
- `Matroid.exists_nontrivial_isEarSeq`, `Matroid.exists_nontrivial_not_isEarSeq`,
  `Matroid.exists_nontrivial_vectorMatroid_connected`,
  `Matroid.exists_nontrivial_vectorMatroid_not_connected`: `[Nontrivial α]` witnesses.

## References

* Benjamin Lovitz, Fedor Petrov, *A generalization of Kruskal's theorem on tensor
  decomposition*, arXiv:2103.15633 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Function Submodule

namespace Matroid

/-! ### 1. Circuit Ear Decompositions and Coullard–Hellerstein Characterization -/

section EarPrefix

variable {α : Type*} {t : ℕ} {C : Fin (t + 1) → Set α}

/-- The `p`-th prefix union `⋃ q ≤ p, C q` of a finite sequence `C : Fin (t + 1) → Set α`. -/
def earPrefix {t : ℕ} (C : Fin (t + 1) → Set α) (p : Fin (t + 1)) : Set α :=
  ⋃ q ≤ p, C q

/-- Unfolded definition of `Matroid.earPrefix`. -/
lemma earPrefix_def (C : Fin (t + 1) → Set α) (p : Fin (t + 1)) :
    earPrefix C p = ⋃ q ≤ p, C q := rfl

/-- Membership in `earPrefix C p` holds iff the element belongs to `C q` for some `q ≤ p`. -/
@[simp, grind =]
lemma mem_earPrefix_iff {p : Fin (t + 1)} {x : α} :
    x ∈ earPrefix C p ↔ ∃ q ≤ p, x ∈ C q := by simp [earPrefix_def]

/-- The `0`-th ear prefix `earPrefix C 0` is `C 0`. -/
@[simp, grind =]
lemma earPrefix_zero (C : Fin (t + 1) → Set α) : earPrefix C 0 = C 0 := by
  ext x; simp only [mem_earPrefix_iff, Fin.le_zero_iff, exists_eq_left]

/-- Successor identity for `earPrefix`: `earPrefix C p.succ = earPrefix C p.castSucc ∪ C p.succ`. -/
@[simp, grind =]
lemma earPrefix_succ (C : Fin (t + 1) → Set α) (p : Fin t) :
    earPrefix C p.succ = earPrefix C p.castSucc ∪ C p.succ := by
  ext x; simp only [mem_earPrefix_iff, mem_union]
  refine ⟨fun ⟨q, hq, hx⟩ ↦ (eq_or_lt_of_le hq).elim (fun h ↦ Or.inr (h ▸ hx))
    (fun hlt ↦ Or.inl ⟨q, Fin.le_castSucc_iff.mpr hlt, hx⟩), ?_⟩
  rintro (⟨q, hq, hx⟩ | hx)
  · exact ⟨q, hq.trans p.castSucc_le_succ, hx⟩
  · exact ⟨p.succ, le_rfl, hx⟩

/-- Monotonicity of `earPrefix C` with respect to the prefix index. -/
lemma earPrefix_mono {p q : Fin (t + 1)} (hpq : p ≤ q) : earPrefix C p ⊆ earPrefix C q :=
  fun _ hx ↦ let ⟨r, hrp, hxr⟩ := mem_earPrefix_iff.mp hx
    mem_earPrefix_iff.mpr ⟨r, hrp.trans hpq, hxr⟩

/-- Every term `C p` is contained in its prefix `earPrefix C p`. -/
lemma subset_earPrefix (C : Fin (t + 1) → Set α) (p : Fin (t + 1)) : C p ⊆ earPrefix C p :=
  fun _ hx ↦ mem_earPrefix_iff.mpr ⟨p, le_rfl, hx⟩

/-- The final prefix `earPrefix C (Fin.last t)` equals the union `⋃ q, C q`. -/
lemma earPrefix_last (C : Fin (t + 1) → Set α) : earPrefix C (Fin.last t) = ⋃ q, C q := by
  ext x; simp [Fin.le_last]

/-- Set difference of consecutive ear prefixes equals the new elements of `C p.succ`. -/
lemma earPrefix_succ_sdiff_eq (C : Fin (t + 1) → Set α) (p : Fin t) :
    earPrefix C p.succ \ earPrefix C p.castSucc = C p.succ \ earPrefix C p.castSucc := by
  rw [earPrefix_succ, union_sdiff_left]

end EarPrefix

section IsEarSeq

variable {α : Type*} {M : Matroid α} {t : ℕ} {C : Fin (t + 1) → Set α}

/-- A finite sequence of subsets `C : Fin (t + 1) → Set α` is a *circuit ear decomposition* of a
matroid `M` if every `C p` is a circuit of `M`, the final prefix covers `M.E`, every subsequent ear
`C p.succ` meets and strictly extends the previous prefix `earPrefix C p.castSucc`, and each step
satisfies the subtraction-free rank-step identity for `M.rk`. -/
def IsEarSeq (M : Matroid α) {t : ℕ} (C : Fin (t + 1) → Set α) : Prop :=
  (∀ p, M.IsCircuit (C p)) ∧
    earPrefix C (Fin.last t) = M.E ∧
    (∀ p : Fin t, (C p.succ ∩ earPrefix C p.castSucc).Nonempty) ∧
    (∀ p : Fin t, (C p.succ \ earPrefix C p.castSucc).Nonempty) ∧
    (∀ p : Fin t,
      M.rk (earPrefix C p.succ) + 1 =
        M.rk (earPrefix C p.castSucc) + (earPrefix C p.succ \ earPrefix C p.castSucc).ncard)

/-- Unfolded definition of `Matroid.IsEarSeq`. -/
lemma isEarSeq_def (M : Matroid α) (C : Fin (t + 1) → Set α) :
    M.IsEarSeq C ↔
      (∀ p, M.IsCircuit (C p)) ∧
        earPrefix C (Fin.last t) = M.E ∧
        (∀ p : Fin t, (C p.succ ∩ earPrefix C p.castSucc).Nonempty) ∧
        (∀ p : Fin t, (C p.succ \ earPrefix C p.castSucc).Nonempty) ∧
        (∀ p : Fin t,
          M.rk (earPrefix C p.succ) + 1 =
            M.rk (earPrefix C p.castSucc) +
              (earPrefix C p.succ \ earPrefix C p.castSucc).ncard) :=
  Iff.rfl

/-- Logical equivalence characterization of `Matroid.IsEarSeq`. -/
@[simp, grind =]
lemma isEarSeq_iff {M : Matroid α} {t : ℕ} {C : Fin (t + 1) → Set α} :
    M.IsEarSeq C ↔
      (∀ p, M.IsCircuit (C p)) ∧
        earPrefix C (Fin.last t) = M.E ∧
        (∀ p : Fin t, (C p.succ ∩ earPrefix C p.castSucc).Nonempty) ∧
        (∀ p : Fin t, (C p.succ \ earPrefix C p.castSucc).Nonempty) ∧
        (∀ p : Fin t,
          M.rk (earPrefix C p.succ) + 1 =
            M.rk (earPrefix C p.castSucc) +
              (earPrefix C p.succ \ earPrefix C p.castSucc).ncard) :=
  Iff.rfl

/-- Every term `C p` of an ear decomposition is a circuit of `M`. -/
lemma IsEarSeq.isCircuit (h : M.IsEarSeq C) (p : Fin (t + 1)) : M.IsCircuit (C p) := h.1 p

/-- The final ear prefix of an ear decomposition equals `M.E`. -/
lemma IsEarSeq.earPrefix_last_eq (h : M.IsEarSeq C) : earPrefix C (Fin.last t) = M.E := h.2.1

/-- Every subsequent ear `C p.succ` intersects `earPrefix C p.castSucc`. -/
lemma IsEarSeq.inter_earPrefix_nonempty (h : M.IsEarSeq C) (p : Fin t) :
    (C p.succ ∩ earPrefix C p.castSucc).Nonempty := h.2.2.1 p

/-- Every subsequent ear `C p.succ` contains at least one element outside
`earPrefix C p.castSucc`. -/
lemma IsEarSeq.sdiff_earPrefix_nonempty (h : M.IsEarSeq C) (p : Fin t) :
    (C p.succ \ earPrefix C p.castSucc).Nonempty := h.2.2.2.1 p

/-- Subtraction-free rank-step identity for an ear decomposition. -/
lemma IsEarSeq.rk_earPrefix_succ_add_one (h : M.IsEarSeq C) (p : Fin t) :
    M.rk (earPrefix C p.succ) + 1 =
      M.rk (earPrefix C p.castSucc) + (earPrefix C p.succ \ earPrefix C p.castSucc).ncard :=
  h.2.2.2.2 p

/-- Every ear prefix of an ear decomposition is contained in `M.E`. -/
lemma IsEarSeq.earPrefix_subset_ground (h : M.IsEarSeq C) (p : Fin (t + 1)) :
    earPrefix C p ⊆ M.E :=
  (earPrefix_mono (Fin.le_last p)).trans_eq h.earPrefix_last_eq

/-- Difference form of the rank-step law in a finite-rank matroid: each ear increases prefix rank
by `(earPrefix C p.succ \ earPrefix C p.castSucc).ncard - 1`. -/
theorem IsEarSeq.rk_earPrefix_succ_sub [RankFinite M] (h : M.IsEarSeq C) (p : Fin t) :
    M.rk (earPrefix C p.succ) - M.rk (earPrefix C p.castSucc) =
      (earPrefix C p.succ \ earPrefix C p.castSucc).ncard - 1 := by
  have hstep := h.rk_earPrefix_succ_add_one p
  have hmono : M.rk (earPrefix C p.castSucc) ≤ M.rk (earPrefix C p.succ) :=
    M.rk_mono (earPrefix_mono p.castSucc_le_succ)
  omega

/-- Every prefix `earPrefix C p` of an ear decomposition is cyclic: no element of `earPrefix C p`
is a coloop of `M ↾ earPrefix C p`. -/
theorem IsEarSeq.restrict_earPrefix_not_isColoop (h : M.IsEarSeq C) (p : Fin (t + 1))
    {e : α} (he : e ∈ earPrefix C p) : ¬ (M ↾ earPrefix C p).IsColoop e := by
  obtain ⟨q, hqp, heq⟩ := mem_earPrefix_iff.mp he
  have hCq_res : (M ↾ earPrefix C p).IsCircuit (C q) :=
    (h.isCircuit q).isCircuit_restrict_of_subset ((subset_earPrefix C q).trans (earPrefix_mono hqp))
  exact fun hcol ↦ hcol.notMem_isCircuit hCq_res heq

/-- Every prefix restriction `M ↾ earPrefix C p` of an ear decomposition is coloopless
(`(M ↾ earPrefix C p)✶.Loopless`). -/
theorem IsEarSeq.restrict_earPrefix_coloopless (h : M.IsEarSeq C) (p : Fin (t + 1)) :
    (M ↾ earPrefix C p)✶.Loopless := by
  rw [loopless_iff_forall_not_isLoop, dual_ground, restrict_ground_eq]
  intro e he hloop
  exact h.restrict_earPrefix_not_isColoop p he hloop

/-- In a finitary matroid, every prefix restriction `M ↾ earPrefix C p` of an ear decomposition is
connected. -/
theorem IsEarSeq.restrict_earPrefix_connected [Finitary M] (h : M.IsEarSeq C)
    (p : Fin (t + 1)) : (M ↾ earPrefix C p).Connected := by
  induction p using Fin.induction with
  | zero =>
    rw [earPrefix_zero]
    refine connected_of_forall_circuitRel ?_
    rw [restrict_ground_eq]
    exact fun _ he _ hf ↦ ((h.isCircuit 0).isCircuit_restrict_of_subset Subset.rfl).circuitRel he hf
  | succ q ih =>
    refine connected_of_forall_circuitRel ?_
    rw [restrict_ground_eq]
    intro e he f hf
    obtain ⟨w, hwC, hwE⟩ := h.inter_earPrefix_nonempty q
    have hprev_rel : ∀ x ∈ earPrefix C q.castSucc, ∀ y ∈ earPrefix C q.castSucc,
        (M ↾ earPrefix C q.castSucc).CircuitRel x y := by
      have := (connected_iff_forall_circuitRel (M := M ↾ earPrefix C q.castSucc)).mp ih
      rwa [restrict_ground_eq] at this
    have lift_prev : ∀ {x y : α}, (M ↾ earPrefix C q.castSucc).CircuitRel x y →
        (M ↾ earPrefix C q.succ).CircuitRel x y := by
      rintro x y (⟨rfl, hx⟩ | ⟨D, hD, hx, hy⟩)
      · exact circuitRel_refl (earPrefix_mono q.castSucc_le_succ hx)
      · obtain ⟨hDM, hDsub⟩ := (restrict_isCircuit_iff (h.earPrefix_subset_ground q.castSucc)).mp hD
        exact (hDM.isCircuit_restrict_of_subset
          (hDsub.trans (earPrefix_mono q.castSucc_le_succ))).circuitRel hx hy
    have hCq_res : (M ↾ earPrefix C q.succ).IsCircuit (C q.succ) :=
      (h.isCircuit q.succ).isCircuit_restrict_of_subset (subset_earPrefix C q.succ)
    have to_w : ∀ {x : α}, x ∈ earPrefix C q.succ → (M ↾ earPrefix C q.succ).CircuitRel x w := by
      intro x hx; rw [earPrefix_succ] at hx
      exact hx.elim (fun hx_prev ↦ lift_prev (hprev_rel x hx_prev w hwE))
        (fun hx_new ↦ hCq_res.circuitRel hx_new hwC)
    exact (to_w he).trans (to_w hf).symm

/-- In a finitary matroid, the existence of an ear decomposition implies `M.Connected`. -/
theorem IsEarSeq.connected [Finitary M] (h : M.IsEarSeq C) : M.Connected := by
  have hconn := h.restrict_earPrefix_connected (Fin.last t)
  rwa [h.earPrefix_last_eq, restrict_ground_eq_self] at hconn

/-- In a finitary matroid, if `2 ≤ (C 0).ncard`, every prefix `earPrefix C p` of an ear
decomposition has cardinality at least `2`. -/
theorem IsEarSeq.two_le_ncard_earPrefix_of_two_le_ncard_zero [Finitary M] (h : M.IsEarSeq C)
    (hC0 : 2 ≤ (C 0).ncard) (p : Fin (t + 1)) : 2 ≤ (earPrefix C p).ncard := by
  have hsub : C 0 ⊆ earPrefix C p := (subset_earPrefix C 0).trans (earPrefix_mono (Fin.zero_le p))
  have hp_fin : (earPrefix C p).Finite := by
    have : Finite (Fin (t + 1)) := inferInstance
    exact (finite_iUnion fun q ↦ (h.isCircuit q).finite).subset
      (fun x hx ↦ let ⟨q, _, hxq⟩ := mem_earPrefix_iff.mp hx; mem_iUnion.mpr ⟨q, hxq⟩)
  exact hC0.trans (ncard_le_ncard hsub hp_fin)

/-- In a finitary matroid with `2 ≤ M.E.ncard`, every prefix `earPrefix C p` of an ear
decomposition has cardinality at least `2`. -/
theorem IsEarSeq.two_le_ncard_earPrefix [Finitary M] (h : M.IsEarSeq C) (hcard : 2 ≤ M.E.ncard)
    (p : Fin (t + 1)) : 2 ≤ (earPrefix C p).ncard := by
  refine h.two_le_ncard_earPrefix_of_two_le_ncard_zero ?_ p
  have hC0 := h.isCircuit 0
  have hpos : 1 ≤ (C 0).ncard := (ncard_pos hC0.finite).mpr hC0.nonempty
  by_contra hlt
  obtain ⟨e, he0⟩ := ncard_eq_one.mp (by omega : (C 0).ncard = 1)
  have hloop : M.IsLoop e := singleton_isCircuit.mp (he0 ▸ hC0)
  have hconn : M.Connected := h.connected
  have hE := hloop.eq_singleton_of_connected
  rw [hE, ncard_singleton] at hcard; omega

/-- For any ear decomposition of a finitary matroid with `2 ≤ (C 0).ncard`, every prefix
restriction `M ↾ earPrefix C p` is loopless. -/
theorem IsEarSeq.restrict_earPrefix_loopless_of_two_le_ncard_zero [Finitary M] (h : M.IsEarSeq C)
    (hC0 : 2 ≤ (C 0).ncard) (p : Fin (t + 1)) : (M ↾ earPrefix C p).Loopless := by
  rw [loopless_iff_forall_not_isLoop, restrict_ground_eq]
  intro e _ hloop
  have hconn := h.restrict_earPrefix_connected p
  have hsingle := hloop.eq_singleton_of_connected
  rw [restrict_ground_eq] at hsingle
  have h2 := h.two_le_ncard_earPrefix_of_two_le_ncard_zero hC0 p
  rw [hsingle, ncard_singleton] at h2; omega

/-- For any ear decomposition of a finitary matroid with `2 ≤ M.E.ncard`, every prefix restriction
`M ↾ earPrefix C p` is loopless. -/
theorem IsEarSeq.restrict_earPrefix_loopless [Finitary M] (h : M.IsEarSeq C)
    (hcard : 2 ≤ M.E.ncard) (p : Fin (t + 1)) : (M ↾ earPrefix C p).Loopless := by
  have h20 : 2 ≤ (C 0).ncard := by
    simpa [earPrefix_zero] using h.two_le_ncard_earPrefix hcard 0
  exact h.restrict_earPrefix_loopless_of_two_le_ncard_zero h20 p

private lemma exists_ear_step_of_connected [M.Finite] [M.Connected] {X : Set α}
    (hXE : X ⊆ M.E) (hXne : X.Nonempty) (hcompl : (M.E \ X).Nonempty) :
    ∃ D : Set α, M.IsCircuit D ∧ (D ∩ X).Nonempty ∧ (D \ X).Nonempty ∧
      M.rk (X ∪ D) + 1 = M.rk X + ((X ∪ D) \ X).ncard := by
  obtain ⟨B, hB⟩ := M.exists_isBasis X hXE
  obtain ⟨I, hI⟩ := M.exists_isBasis (M.E \ X) sdiff_subset
  have hBE : B ⊆ M.E := hB.indep.subset_ground
  have hIE : I ⊆ M.E := hI.indep.subset_ground
  have hnot_indep_BI : ¬ M.Indep (B ∪ I) := by
    intro hBI
    have hdisjBI : Disjoint B I := disjoint_sdiff_right.mono hB.subset hI.subset
    have hspan : M.Spanning (B ∪ I) := by
      rw [spanning_iff_ground_subset_closure (union_subset hBE hIE)]
      intro x hxE
      by_cases hxX : x ∈ X
      · exact M.closure_mono subset_union_left (hB.subset_closure hxX)
      · exact M.closure_mono subset_union_right (hI.subset_closure ⟨hxE, hxX⟩)
    have hBase : M.IsBase (B ∪ I) := hspan.isBase_of_indep hBI
    have hrk : M.rk X + M.rk (M.E \ X) = M.rank := by
      rw [hB.rk_eq_ncard, hI.rk_eq_ncard, ← hBase.ncard_eq_rank,
        ncard_union_eq hdisjBI hB.indep.finite hI.indep.finite]
    rcases (isSeparator_iff_rk_add_rk_compl_eq_rank.mpr ⟨hXE, hrk⟩).eq_empty_or_eq_ground
      with rfl | rfl
    · exact not_nonempty_empty hXne
    · rw [sdiff_self] at hcompl; exact not_nonempty_empty hcompl
  let S : Set ℕ := {k : ℕ | ∃ J ⊆ I, J.ncard = k ∧ ¬ M.Indep (B ∪ J)}
  have hSne : S.Nonempty := ⟨I.ncard, I, Subset.rfl, rfl, hnot_indep_BI⟩
  obtain ⟨J, hJI, hJcard, hnot_indep_BJ⟩ : ∃ J ⊆ I, J.ncard = sInf S ∧ ¬ M.Indep (B ∪ J) :=
    Nat.sInf_mem hSne
  have hJfin : J.Finite := hI.indep.finite.subset hJI
  have hJne : J.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty.mp hemp, union_empty] at hnot_indep_BJ
    exact hnot_indep_BJ hB.indep
  obtain ⟨u, huJ⟩ := hJne
  have huX : u ∉ X := (hI.subset (hJI huJ)).2
  have huB : u ∉ B := fun huB ↦ huX (hB.subset huB)
  have hJu_card : (J \ {u}).ncard + 1 = sInf S := by
    rw [← hJcard]; exact ncard_sdiff_singleton_add_one huJ hJfin
  have hind_BJu : M.Indep (B ∪ (J \ {u})) := by
    by_contra hdep
    have hle : sInf S ≤ (J \ {u}).ncard := Nat.sInf_le ⟨J \ {u}, sdiff_subset.trans hJI, rfl, hdep⟩
    omega
  have hins_eq : insert u (B ∪ (J \ {u})) = B ∪ J := by
    ext x; simp only [mem_insert_iff, mem_union, mem_sdiff, mem_singleton_iff]
    exact ⟨fun h ↦ h.elim (fun hxu ↦ Or.inr (hxu ▸ huJ)) (fun h' ↦ h'.imp id And.left),
      fun h ↦ h.elim (fun hxB ↦ Or.inr (Or.inl hxB))
        (fun hxJ ↦ (eq_or_ne x u).imp_right fun hne ↦ Or.inr ⟨hxJ, hne⟩)⟩
  have hu_notMem : u ∉ B ∪ (J \ {u}) := by simp [huB]
  have hu_cl : u ∈ M.closure (B ∪ (J \ {u})) := by
    rw [hind_BJu.mem_closure_iff_of_notMem hu_notMem, hins_eq, dep_iff]
    exact ⟨hnot_indep_BJ, union_subset hBE (hJI.trans hIE)⟩
  let D := M.fundCircuit u (B ∪ (J \ {u}))
  have hD : M.IsCircuit D := hind_BJu.fundCircuit_isCircuit hu_cl hu_notMem
  have huD : u ∈ D := M.mem_fundCircuit u (B ∪ (J \ {u}))
  have hD_sub : D ⊆ B ∪ J := hins_eq ▸ M.fundCircuit_subset_insert u (B ∪ (J \ {u}))
  have hDX_inter : (D ∩ X).Nonempty := by
    by_contra hdisj
    rw [not_nonempty_iff_eq_empty] at hdisj
    have hDJ : D ⊆ J := fun x hxD ↦ (hD_sub hxD).elim
      (fun hxB ↦ False.elim (notMem_empty x (hdisj ▸ ⟨hxD, hB.subset hxB⟩))) id
    exact hD.not_indep (hI.indep.subset (hDJ.trans hJI))
  have hD_sdiff_eq : (D \ X) \ {u} ⊆ J \ {u} := fun x ⟨⟨hxD, hxX⟩, hxu⟩ ↦
    (hD_sub hxD).elim (fun hxB ↦ False.elim (hxX (hB.subset hxB))) (fun hxJ ↦ ⟨hxJ, hxu⟩)
  let B' := B ∪ ((D \ X) \ {u})
  have hB'_indep : M.Indep B' := hind_BJu.subset (union_subset_union_right B hD_sdiff_eq)
  have hB'_sub : B' ⊆ X ∪ D :=
    union_subset (hB.subset.trans subset_union_left) (fun _ hx ↦ Or.inr hx.1.1)
  have hXD_cl : X ∪ D ⊆ M.closure B' := by
    have hDu_sub : D \ {u} ⊆ B' := fun x ⟨hxD, hxu⟩ ↦ by
      by_cases hxX : x ∈ X
      · exact (hD_sub hxD).elim Or.inl fun hxJ ↦ False.elim ((hI.subset (hJI hxJ)).2 hxX)
      · exact Or.inr ⟨⟨hxD, hxX⟩, hxu⟩
    have hu_cl_B' : u ∈ M.closure B' :=
      M.closure_mono hDu_sub (hD.mem_closure_sdiff_singleton_of_mem huD)
    refine union_subset (hB.subset_closure.trans (M.closure_mono subset_union_left)) fun x hxD ↦ ?_
    exact (eq_or_ne x u).elim (fun hxu ↦ hxu ▸ hu_cl_B')
      (fun hxu ↦ M.mem_closure_of_mem' (hDu_sub ⟨hxD, hxu⟩) (hD.subset_ground hxD))
  have hB'_basis : M.IsBasis B' (X ∪ D) :=
    hB'_indep.isBasis_of_subset_of_subset_closure hB'_sub hXD_cl
  have hdisj_B' : Disjoint B ((D \ X) \ {u}) :=
    disjoint_left.mpr fun _ hxB hxD ↦ hxD.1.2 (hB.subset hxB)
  have hDX_fin : (D \ X).Finite := hD.finite.sdiff
  have hrk_eq : M.rk (X ∪ D) + 1 = M.rk X + ((X ∪ D) \ X).ncard := by
    rw [hB'_basis.rk_eq_ncard, hB.rk_eq_ncard, union_sdiff_left,
      ncard_union_eq hdisj_B' hB.indep.finite hDX_fin.sdiff, add_assoc,
      ncard_sdiff_singleton_add_one (⟨huD, huX⟩ : u ∈ D \ X) hDX_fin]
  exact ⟨D, hD, hDX_inter, ⟨u, huD, huX⟩, hrk_eq⟩

private lemma earPrefix_snoc_castSucc {t : ℕ} (C : Fin (t + 1) → Set α) (D : Set α)
    (p : Fin (t + 1)) : earPrefix (Fin.snoc C D) p.castSucc = earPrefix C p := by
  ext x; simp only [mem_earPrefix_iff]
  refine ⟨fun ⟨q, hqp, hxq⟩ ↦ ?_, fun ⟨r, hrp, hxr⟩ ↦ ?_⟩
  · obtain ⟨r, rfl⟩ := Fin.eq_castSucc_of_ne_last (lt_of_le_of_lt hqp (Fin.castSucc_lt_last p)).ne
    rw [Fin.snoc_castSucc] at hxq
    exact ⟨r, Fin.castSucc_le_castSucc_iff.mp hqp, hxq⟩
  · exact ⟨r.castSucc, Fin.castSucc_le_castSucc_iff.mpr hrp, by rwa [Fin.snoc_castSucc]⟩

private lemma earPrefix_snoc_last {t : ℕ} (C : Fin (t + 1) → Set α) (D : Set α) :
    earPrefix (Fin.snoc C D) (Fin.last (t + 1)) = earPrefix C (Fin.last t) ∪ D := by
  have hlast : Fin.last (t + 1) = (Fin.last t).succ := rfl
  rw [hlast, earPrefix_succ, earPrefix_snoc_castSucc]; simp [Fin.succ_last]

/-- Every finite connected matroid `M` on at least two elements admits a circuit ear decomposition
`IsEarSeq M C`. -/
theorem exists_isEarSeq_of_connected [M.Finite] [M.Connected] (hcard : 2 ≤ M.E.ncard) :
    ∃ (t : ℕ) (C : Fin (t + 1) → Set α), M.IsEarSeq C := by
  have hnot_indep : ¬ M.Indep M.E := by
    intro hind
    obtain ⟨e, heE⟩ := (ncard_pos M.ground_finite).mp (by omega : 0 < M.E.ncard)
    have hcol : M.IsColoop e := (isColoop_iff_forall_notMem_isCircuit heE).mpr fun C hC _ ↦
      hC.not_indep (hind.subset hC.subset_ground)
    have hE := hcol.eq_singleton_of_connected
    rw [hE, ncard_singleton] at hcard; omega
  obtain ⟨C₀, -, hC₀⟩ := ((not_indep_iff Subset.rfl).mp hnot_indep).exists_isCircuit_subset
  suffices hext : ∀ (n t₀ : ℕ) (C : Fin (t₀ + 1) → Set α),
      (M.E \ earPrefix C (Fin.last t₀)).ncard ≤ n →
      (∀ p, M.IsCircuit (C p)) →
      (∀ p : Fin t₀, (C p.succ ∩ earPrefix C p.castSucc).Nonempty) →
      (∀ p : Fin t₀, (C p.succ \ earPrefix C p.castSucc).Nonempty) →
      (∀ p : Fin t₀, M.rk (earPrefix C p.succ) + 1 =
        M.rk (earPrefix C p.castSucc) + (earPrefix C p.succ \ earPrefix C p.castSucc).ncard) →
      ∃ (t : ℕ) (C' : Fin (t + 1) → Set α), M.IsEarSeq C' from
    hext (M.E \ earPrefix (fun _ : Fin 1 ↦ C₀) (Fin.last 0)).ncard 0 (fun _ ↦ C₀)
      le_rfl (fun _ ↦ hC₀) (fun p ↦ p.elim0) (fun p ↦ p.elim0) (fun p ↦ p.elim0)
  intro n; induction n with
  | zero =>
    intro t₀ C hle hcirc hinter hsdiff hrk
    have hsub_E : earPrefix C (Fin.last t₀) ⊆ M.E :=
      earPrefix_last C ▸ iUnion_subset fun q ↦ (hcirc q).subset_ground
    have hemp : M.E \ earPrefix C (Fin.last t₀) = ∅ :=
      (ncard_eq_zero M.ground_finite.sdiff).mp (Nat.eq_zero_of_le_zero hle)
    exact ⟨t₀, C, hcirc, Subset.antisymm hsub_E (sdiff_eq_empty.mp hemp), hinter, hsdiff, hrk⟩
  | succ n ih =>
    intro t₀ C hle hcirc hinter hsdiff hrk
    have hXE : earPrefix C (Fin.last t₀) ⊆ M.E := by
      rw [earPrefix_last]; exact iUnion_subset fun q ↦ (hcirc q).subset_ground
    set X := earPrefix C (Fin.last t₀)
    by_cases hcompl : (M.E \ X).Nonempty
    · have hXne : X.Nonempty :=
        (hcirc 0).nonempty.mono ((subset_earPrefix C 0).trans (earPrefix_mono (Fin.zero_le _)))
      obtain ⟨D, hD, hDX_inter, hDX_sdiff, hDX_rk⟩ :=
        exists_ear_step_of_connected hXE hXne hcompl
      have hC₁_circ : ∀ p : Fin (t₀ + 2), M.IsCircuit (Fin.snoc (α := fun _ ↦ Set α) C D p) :=
        Fin.lastCases (by simpa using hD) (fun p ↦ by simpa using hcirc p)
      have hC₁_inter : ∀ p : Fin (t₀ + 1),
          (Fin.snoc (α := fun _ ↦ Set α) C D p.succ ∩
            earPrefix (Fin.snoc C D) p.castSucc).Nonempty :=
        Fin.lastCases
          (by rw [Fin.succ_last, Fin.snoc_last (α := fun _ ↦ Set α), earPrefix_snoc_castSucc]
              exact hDX_inter)
          (fun p ↦ by
            have hsucc : (p.castSucc).succ = (p.succ).castSucc := rfl
            rw [hsucc, Fin.snoc_castSucc (α := fun _ ↦ Set α), earPrefix_snoc_castSucc]
            exact hinter p)
      have hC₁_sdiff : ∀ p : Fin (t₀ + 1),
          (Fin.snoc (α := fun _ ↦ Set α) C D p.succ \
            earPrefix (Fin.snoc C D) p.castSucc).Nonempty :=
        Fin.lastCases
          (by rw [Fin.succ_last, Fin.snoc_last (α := fun _ ↦ Set α), earPrefix_snoc_castSucc]
              exact hDX_sdiff)
          (fun p ↦ by
            have hsucc : (p.castSucc).succ = (p.succ).castSucc := rfl
            rw [hsucc, Fin.snoc_castSucc (α := fun _ ↦ Set α), earPrefix_snoc_castSucc]
            exact hsdiff p)
      have hC₁_rk : ∀ p : Fin (t₀ + 1),
          M.rk (earPrefix (Fin.snoc C D) p.succ) + 1 =
            M.rk (earPrefix (Fin.snoc C D) p.castSucc) +
              (earPrefix (Fin.snoc C D) p.succ \ earPrefix (Fin.snoc C D) p.castSucc).ncard :=
        Fin.lastCases
          (by rw [Fin.succ_last, earPrefix_snoc_last, earPrefix_snoc_castSucc]; exact hDX_rk)
          (fun p ↦ by
            have hsucc : (p.castSucc).succ = (p.succ).castSucc := rfl
            rw [hsucc, earPrefix_snoc_castSucc, earPrefix_snoc_castSucc]; exact hrk p)
      obtain ⟨u, huD, huX⟩ := hDX_sdiff
      have hss : M.E \ earPrefix (Fin.snoc C D) (Fin.last (t₀ + 1)) ⊂ M.E \ X := by
        rw [earPrefix_snoc_last]
        exact ssubset_of_subset_not_subset (sdiff_subset_sdiff_right subset_union_left)
          fun hsub ↦ (hsub ⟨hD.subset_ground huD, huX⟩).2 (Or.inr huD)
      have hlt : (M.E \ earPrefix (Fin.snoc C D) (Fin.last (t₀ + 1))).ncard < (M.E \ X).ncard :=
        ncard_lt_ncard hss M.ground_finite.sdiff
      exact ih (t₀ + 1) (Fin.snoc C D) (by omega) hC₁_circ hC₁_inter hC₁_sdiff hC₁_rk
    · rw [not_nonempty_iff_eq_empty] at hcompl
      exact ⟨t₀, C, hcirc, Subset.antisymm hXE (sdiff_eq_empty.mp hcompl), hinter, hsdiff, hrk⟩

/-- **Coullard–Hellerstein Circuit Ear Decomposition Theorem**: a finite matroid `M` on at least two
elements is connected if and only if `M` admits a circuit ear decomposition `IsEarSeq M C`. -/
theorem connected_iff_exists_isEarSeq [M.Finite] (hcard : 2 ≤ M.E.ncard) :
    M.Connected ↔ ∃ (t : ℕ) (C : Fin (t + 1) → Set α), M.IsEarSeq C :=
  ⟨fun _ ↦ exists_isEarSeq_of_connected hcard, fun ⟨_, _, hC⟩ ↦ hC.connected⟩

end IsEarSeq

/-! ### 2. Connected Components and Separator Partitions -/

section ConnectedComponents

variable {α : Type*} {M : Matroid α}

/-- The collection of connected components of a matroid `M`, defined as the circuit-equivalence
classes `{f ∈ M.E | M.CircuitRel e f}` generated by elements `e ∈ M.E` (equivalent on finitary
matroids to the quotient classes of `Matroid.circuitRelSetoid`). -/
def connectedComponents (M : Matroid α) : Set (Set α) :=
  (fun e : M.E ↦ {f ∈ M.E | M.CircuitRel e.val f}) '' univ

/-- Unfolded definition of `Matroid.connectedComponents`. -/
lemma connectedComponents_def (M : Matroid α) :
    M.connectedComponents = (fun e : M.E ↦ {f ∈ M.E | M.CircuitRel e.val f}) '' univ := rfl

/-- Membership characterization of `Matroid.connectedComponents`. -/
@[simp, grind =]
lemma mem_connectedComponents_iff {T : Set α} :
    T ∈ M.connectedComponents ↔ ∃ e ∈ M.E, T = {f ∈ M.E | M.CircuitRel e f} := by
  simp only [connectedComponents_def, mem_image, mem_univ, true_and, Subtype.exists]
  exact ⟨fun ⟨e, he, hT⟩ ↦ ⟨e, he, hT.symm⟩, fun ⟨e, he, hT⟩ ↦ ⟨e, he, hT.symm⟩⟩

/-- Every connected component of `M` is nonempty. -/
lemma nonempty_of_mem_connectedComponents {T : Set α} (hT : T ∈ M.connectedComponents) :
    T.Nonempty := by
  obtain ⟨e, he, rfl⟩ := mem_connectedComponents_iff.mp hT
  exact ⟨e, he, circuitRel_refl he⟩

/-- Every connected component of `M` is contained in `M.E`. -/
lemma subset_ground_of_mem_connectedComponents {T : Set α} (hT : T ∈ M.connectedComponents) :
    T ⊆ M.E := by
  obtain ⟨_, _, rfl⟩ := mem_connectedComponents_iff.mp hT
  exact fun _ hf ↦ hf.1

/-- On any finitary matroid, every connected component is a separator of `M`. -/
theorem isSeparator_of_mem_connectedComponents [Finitary M] {T : Set α}
    (hT : T ∈ M.connectedComponents) : M.IsSeparator T := by
  obtain ⟨e, _, rfl⟩ := mem_connectedComponents_iff.mp hT
  exact M.isSeparator_setOf_circuitRel e

/-- On any finitary matroid, distinct connected components are disjoint. -/
theorem pairwiseDisjoint_connectedComponents [Finitary M] :
    M.connectedComponents.PairwiseDisjoint id := by
  intro T₁ hT₁ T₂ hT₂ hne
  rw [Function.onFun, id_eq, id_eq]
  obtain ⟨e₁, _, rfl⟩ := mem_connectedComponents_iff.mp hT₁
  obtain ⟨e₂, _, rfl⟩ := mem_connectedComponents_iff.mp hT₂
  by_contra hnot
  obtain ⟨x, hx₁, hx₂⟩ := not_disjoint_iff.mp hnot
  apply hne
  ext y; simp only [mem_ofPred_eq]
  have he₁₂ : M.CircuitRel e₁ e₂ := hx₁.2.trans hx₂.2.symm
  exact ⟨fun ⟨hy, h₁⟩ ↦ ⟨hy, he₁₂.symm.trans h₁⟩, fun ⟨hy, h₂⟩ ↦ ⟨hy, he₁₂.trans h₂⟩⟩

/-- The union of all connected components of `M` equals the ground set `M.E`. -/
@[simp]
theorem sUnion_connectedComponents (M : Matroid α) : ⋃₀ M.connectedComponents = M.E := by
  ext x; simp only [mem_sUnion, mem_connectedComponents_iff]
  exact ⟨fun ⟨T, ⟨_, _, hT⟩, hxT⟩ ↦ (hT ▸ hxT).1,
    fun hxE ↦ ⟨{f ∈ M.E | M.CircuitRel x f}, ⟨x, hxE, rfl⟩, hxE, circuitRel_refl hxE⟩⟩

/-- On any finitary matroid, restricting `M` to any connected component `T` yields a connected
matroid `M ↾ T`. -/
theorem restrict_connected_of_mem_connectedComponents [Finitary M] {T : Set α}
    (hT : T ∈ M.connectedComponents) : (M ↾ T).Connected := by
  obtain ⟨e, _, rfl⟩ := mem_connectedComponents_iff.mp hT
  set S := {f ∈ M.E | M.CircuitRel e f}
  have hsep : M.IsSeparator S := M.isSeparator_setOf_circuitRel e
  refine connected_of_forall_circuitRel ?_
  rw [restrict_ground_eq]
  intro x hxS y hyS
  rcases hxS.2.symm.trans hyS.2 with ⟨rfl, _⟩ | ⟨C, hC, hxC, hyC⟩
  · exact circuitRel_refl hxS
  · exact (hsep.subset_or_disjoint_of_isCircuit hC).elim
      (fun hCS ↦ (hC.isCircuit_restrict_of_subset hCS).circuitRel hxC hyC)
      (fun hdisj ↦ False.elim (hdisj.notMem_of_mem_left hxC hxS))

private lemma iUnion_fin_succ_eq {n : ℕ} (T : Fin (n + 1) → Set α) :
    (⋃ p, T p) = (⋃ q : Fin n, T q.castSucc) ∪ T (Fin.last n) := by
  ext x; simp only [mem_iUnion, mem_union]
  exact ⟨fun ⟨p, hx⟩ ↦ (Fin.eq_castSucc_or_eq_last p).elim
    (fun ⟨q, hq⟩ ↦ Or.inl ⟨q, hq ▸ hx⟩) (fun hlast ↦ Or.inr (hlast ▸ hx)),
    fun h ↦ h.elim (fun ⟨q, hx⟩ ↦ ⟨q.castSucc, hx⟩) (fun hx ↦ ⟨Fin.last n, hx⟩)⟩

private lemma rk_iUnion_eq_sum_of_pairwiseDisjoint_isSeparator [M.Finite]
    {n : ℕ} {T : Fin n → Set α} (hdj : Pairwise (Disjoint on T))
    (hsep : ∀ p, M.IsSeparator (T p)) :
    M.rk (⋃ p, T p) = ∑ p, M.rk (T p) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, iUnion_fin_succ_eq]
    set U := ⋃ q : Fin m, T q.castSucc
    set L := T (Fin.last m)
    have hdj_cast : Pairwise (Disjoint on fun q : Fin m ↦ T q.castSucc) :=
      fun _ _ hne ↦ hdj (Fin.castSucc_injective m |>.ne hne)
    have hUL_disj : Disjoint U L := disjoint_iUnion_left.mpr fun q ↦ hdj (Fin.castSucc_lt_last q).ne
    have hL_sep : M.IsSeparator L := hsep (Fin.last m)
    obtain ⟨BU, hBU⟩ := M.exists_isBasis U (iUnion_subset fun q ↦ (hsep q.castSucc).subset_ground)
    obtain ⟨BL, hBL⟩ := M.exists_isBasis L hL_sep.subset_ground
    have hB_disj : Disjoint BU BL := hUL_disj.mono hBU.subset hBL.subset
    have hBU_L : (BU ∪ BL) ∩ L = BL := by
      ext x; simp only [mem_inter_iff, mem_union]
      exact ⟨fun ⟨hx, hxL⟩ ↦ hx.elim
        (fun hxU ↦ False.elim (hUL_disj.notMem_of_mem_left (hBU.subset hxU) hxL)) id,
        fun hxBL ↦ ⟨Or.inr hxBL, hBL.subset hxBL⟩⟩
    have hBU_sdiff : (BU ∪ BL) \ L = BU := by
      ext x; simp only [mem_sdiff, mem_union]
      exact ⟨fun ⟨hx, hxL⟩ ↦ hx.elim id (fun hxBL ↦ False.elim (hxL (hBL.subset hxBL))),
        fun hxBU ↦ ⟨Or.inl hxBU, fun hxL ↦ hUL_disj.notMem_of_mem_left (hBU.subset hxBU) hxL⟩⟩
    have hB_indep : M.Indep (BU ∪ BL) := by
      rw [hL_sep.indep_iff, hBU_L, hBU_sdiff]; exact ⟨hBL.indep, hBU.indep⟩
    have hB_basis : M.IsBasis (BU ∪ BL) (U ∪ L) :=
      hB_indep.isBasis_of_subset_of_subset_closure (union_subset_union hBU.subset hBL.subset)
        (union_subset (hBU.subset_closure.trans (M.closure_mono subset_union_left))
          (hBL.subset_closure.trans (M.closure_mono subset_union_right)))
    rw [hB_basis.rk_eq_ncard, ncard_union_eq hB_disj hBU.indep.finite hBL.indep.finite,
      ← hBU.rk_eq_ncard, ← hBL.rk_eq_ncard, ih hdj_cast (fun q ↦ hsep q.castSucc)]

private lemma ncard_iUnion_eq_sum_of_pairwiseDisjoint
    {n : ℕ} {T : Fin n → Set α} (hdj : Pairwise (Disjoint on T)) (hfin : ∀ p, (T p).Finite) :
    (⋃ p, T p).ncard = ∑ p, (T p).ncard := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, iUnion_fin_succ_eq]
    have hdj_cast : Pairwise (Disjoint on fun q : Fin m ↦ T q.castSucc) :=
      fun _ _ hne ↦ hdj (Fin.castSucc_injective m |>.ne hne)
    have hUL_disj : Disjoint (⋃ q : Fin m, T q.castSucc) (T (Fin.last m)) :=
      disjoint_iUnion_left.mpr fun q ↦ hdj (Fin.castSucc_lt_last q).ne
    rw [ncard_union_eq hUL_disj (finite_iUnion fun q ↦ hfin q.castSucc) (hfin (Fin.last m)),
      ih hdj_cast (fun q ↦ hfin q.castSucc)]

/-- **Connected-Separator Partition of a Finite Matroid**: every finite matroid `M` decomposes into
pairwise disjoint nonempty separators `T : Fin t → Set α` whose restrictions `M ↾ T p` are
connected, partitioning both ground-set cardinality and ambient rank. -/
theorem exists_partition_connected_separators [M.Finite] :
    ∃ (t : ℕ) (T : Fin t → Set α),
      Pairwise (Disjoint on T) ∧
      (⋃ p, T p) = M.E ∧
      (∀ p, (T p).Nonempty ∧ M.IsSeparator (T p) ∧ (M ↾ T p).Connected) ∧
      ∑ p, (T p).ncard = M.E.ncard ∧
      ∑ p, M.rk (T p) = M.rank := by
  classical
  have hC_fin : M.connectedComponents.Finite :=
    M.ground_finite.finite_subsets.subset fun _ hT ↦ subset_ground_of_mem_connectedComponents hT
  let _ : Fintype M.connectedComponents := hC_fin.fintype
  let t := Fintype.card M.connectedComponents
  let ev : Fin t ≃ M.connectedComponents := (Fintype.equivFin M.connectedComponents).symm
  let T : Fin t → Set α := fun p ↦ (ev p).val
  have hdj : Pairwise (Disjoint on T) := fun p₁ p₂ hne ↦
    pairwiseDisjoint_connectedComponents (ev p₁).property (ev p₂).property
      (fun heq ↦ hne (ev.injective (Subtype.ext heq)))
  have hunion : (⋃ p, T p) = M.E := by
    rw [← M.sUnion_connectedComponents]; ext x; simp only [mem_iUnion, mem_sUnion, T]
    exact ⟨fun ⟨p, hx⟩ ↦ ⟨(ev p).val, (ev p).property, hx⟩,
      fun ⟨S, hS, hxS⟩ ↦ ⟨ev.symm ⟨S, hS⟩, by simpa using hxS⟩⟩
  have hprops : ∀ p, (T p).Nonempty ∧ M.IsSeparator (T p) ∧ (M ↾ T p).Connected :=
    fun p ↦ ⟨nonempty_of_mem_connectedComponents (ev p).property,
      isSeparator_of_mem_connectedComponents (ev p).property,
      restrict_connected_of_mem_connectedComponents (ev p).property⟩
  have hT_fin : ∀ p, (T p).Finite := fun p ↦ M.set_finite (T p) (hprops p).2.1.subset_ground
  have hcard : ∑ p, (T p).ncard = M.E.ncard := by
    rw [← ncard_iUnion_eq_sum_of_pairwiseDisjoint hdj hT_fin, hunion]
  have hrk : ∑ p, M.rk (T p) = M.rank := by
    rw [← rk_iUnion_eq_sum_of_pairwiseDisjoint_isSeparator hdj (fun p ↦ (hprops p).2.1),
      hunion, rk_ground]
  exact ⟨t, T, hdj, hunion, hprops, hcard, hrk⟩

end ConnectedComponents

/-! ### 3. Vector Matroid Separations, Direct-Sum Splittings, and Circuit Dependencies -/

section VectorMatroidSeparations

variable {α : Type*} {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

private lemma span_image_isBasis_vectorMatroid {v : α → V} {E I X : Set α}
    (hI : (vectorMatroid K v E).IsBasis I X) : span K (v '' I) = span K (v '' X) := by
  have hXE : X ⊆ E := hI.subset_ground
  refine le_antisymm (span_mono (image_mono hI.subset)) (span_le.mpr ?_)
  rintro _ ⟨x, hxX, rfl⟩
  have hxcl : x ∈ (vectorMatroid K v E).closure I := hI.subset_closure hxX
  rw [mem_vectorMatroid_closure_iff, inter_eq_self_of_subset_left (hI.subset.trans hXE)] at hxcl
  exact hxcl.2

/-- **Subspace Disjointness Characterization of Separators in Vector Matroids**: over any division
ring `K` and arbitrary `K`-module `V`, a set `S` is a separator of `vectorMatroid K v E` if and
only if `S ⊆ E` and the linear spans `span K (v '' S)` and `span K (v '' (E \ S))` are disjoint. -/
theorem vectorMatroid_isSeparator_iff_disjoint_span {v : α → V} {E S : Set α} :
    (vectorMatroid K v E).IsSeparator S ↔
      S ⊆ E ∧ Disjoint (span K (v '' S)) (span K (v '' (E \ S))) := by
  refine ⟨fun hsep ↦ ⟨hsep.subset_ground, ?_⟩, fun ⟨hSE, hdisj⟩ ↦ ?_⟩
  · obtain ⟨BS, hBS⟩ := (vectorMatroid K v E).exists_isBasis S hsep.subset_ground
    obtain ⟨BC, hBC⟩ := (vectorMatroid K v E).exists_isBasis (E \ S) sdiff_subset
    have hdisjB : Disjoint BS BC := disjoint_sdiff_right.mono hBS.subset hBC.subset
    have hBS_inter : (BS ∪ BC) ∩ S = BS := by
      ext x; simp only [mem_inter_iff, mem_union]
      exact ⟨fun ⟨hx, hxS⟩ ↦ hx.elim id (fun hxBC ↦ False.elim ((hBC.subset hxBC).2 hxS)),
        fun hxBS ↦ ⟨Or.inl hxBS, hBS.subset hxBS⟩⟩
    have hBS_sdiff : (BS ∪ BC) \ S = BC := by
      ext x; simp only [mem_sdiff, mem_union]
      exact ⟨fun ⟨hx, hxS⟩ ↦ hx.elim (fun hxBS ↦ False.elim (hxS (hBS.subset hxBS))) id,
        fun hxBC ↦ ⟨Or.inr hxBC, (hBC.subset hxBC).2⟩⟩
    have hB_indep : (vectorMatroid K v E).Indep (BS ∪ BC) := by
      rw [hsep.indep_iff, hBS_inter, hBS_sdiff]; exact ⟨hBS.indep, hBC.indep⟩
    have hli : LinearIndepOn K v (BS ∪ BC) := (vectorMatroid_indep_iff_linearIndepOn.mp hB_indep).2
    have hspan_disj := ((linearIndepOn_union_iff hdisjB).mp hli).2.2
    rwa [span_image_isBasis_vectorMatroid hBS, span_image_isBasis_vectorMatroid hBC] at hspan_disj
  · refine ⟨hSE, fun I hIE ↦ ?_⟩
    rw [vectorMatroid_ground] at hIE
    have hsplit : I = (I ∩ S) ∪ (I \ S) := (inter_union_sdiff I S).symm
    have hdisjI : Disjoint (I ∩ S) (I \ S) := disjoint_sdiff_self_right.mono_left inter_subset_right
    rw [vectorMatroid_indep_iff_linearIndepOn, vectorMatroid_indep_iff_linearIndepOn,
      vectorMatroid_indep_iff_linearIndepOn, and_iff_right hIE,
      and_iff_right (inter_subset_left.trans hIE), and_iff_right (sdiff_subset.trans hIE)]
    conv_lhs => rw [hsplit]
    rw [linearIndepOn_union_iff hdisjI]
    exact and_congr_right fun _ ↦ and_iff_left (hdisj.mono
      (span_mono (image_mono inter_subset_right))
      (span_mono (image_mono (sdiff_subset_sdiff_left hIE))))

/-- Direct-sum decomposition of ambient span across a separator of `vectorMatroid K v E`:
`S ⊆ E` is a separator if and only if `span K (v '' S)` and `span K (v '' (E \ S))` are disjoint
and their join equals `span K (v '' E)`. -/
theorem vectorMatroid_isSeparator_iff_disjoint_and_sup_eq {v : α → V} {E S : Set α} :
    (vectorMatroid K v E).IsSeparator S ↔
      S ⊆ E ∧ Disjoint (span K (v '' S)) (span K (v '' (E \ S))) ∧
        span K (v '' S) ⊔ span K (v '' (E \ S)) = span K (v '' E) := by
  rw [vectorMatroid_isSeparator_iff_disjoint_span]
  refine and_congr_right fun hSE ↦ ⟨fun hdisj ↦ ⟨hdisj, ?_⟩, And.left⟩
  rw [← span_union, ← image_union, union_sdiff_cancel hSE]

/-- **Finite-Dimensional Rank Additivity Characterization of Vector Matroid Separators**: when
`span K (v '' E)` is finite-dimensional over `K`, a subset `S ⊆ E` is a separator of
`vectorMatroid K v E` if and only if `finrank` splits additively across `S` and `E \ S`. -/
theorem vectorMatroid_isSeparator_iff_finrank_eq_add {v : α → V} {E S : Set α}
    [Module.Finite K ↥(span K (v '' E))] (hSE : S ⊆ E) :
    (vectorMatroid K v E).IsSeparator S ↔
      Module.finrank K ↥(span K (v '' E)) =
        Module.finrank K ↥(span K (v '' S)) + Module.finrank K ↥(span K (v '' (E \ S))) := by
  have hS_le : span K (v '' S) ≤ span K (v '' E) := span_mono (image_mono hSE)
  have hC_le : span K (v '' (E \ S)) ≤ span K (v '' E) := span_mono (image_mono sdiff_subset)
  have : Module.Finite K ↥(span K (v '' (S ∩ E))) := by
    rw [inter_eq_self_of_subset_left hSE]
    exact Module.Finite.of_injective (Submodule.inclusion hS_le)
      (Submodule.inclusion_injective hS_le)
  have : Module.Finite K ↥(span K (v '' ((E \ S) ∩ E))) := by
    rw [inter_eq_self_of_subset_left sdiff_subset]
    exact Module.Finite.of_injective (Submodule.inclusion hC_le)
      (Submodule.inclusion_injective hC_le)
  rw [isSeparator_iff_rk_add_rk_compl_eq_rank, vectorMatroid_ground, and_iff_right hSE,
    vectorMatroid_rank_eq_finrank K v E, vectorMatroid_rk_eq_finrank K v E S,
    vectorMatroid_rk_eq_finrank K v E (E \ S), inter_eq_self_of_subset_left hSE,
    inter_eq_self_of_subset_left sdiff_subset, eq_comm]

/-- Specialization of `vectorMatroid_isSeparator_iff_finrank_eq_add` to any finite ground set
`E.Finite`. -/
theorem vectorMatroid_isSeparator_iff_finrank_eq_add_of_finite {v : α → V} {E S : Set α}
    (hE : E.Finite) (hSE : S ⊆ E) :
    (vectorMatroid K v E).IsSeparator S ↔
      Module.finrank K ↥(span K (v '' E)) =
        Module.finrank K ↥(span K (v '' S)) + Module.finrank K ↥(span K (v '' (E \ S))) := by
  have : Module.Finite K ↥(span K (v '' E)) := Module.Finite.span_of_finite K (hE.image v)
  exact vectorMatroid_isSeparator_iff_finrank_eq_add hSE

/-- **Direct-Sum Zero-Sum Splitting Across a Separator**: if `S ⊆ E` is a separator of
`vectorMatroid K v (E : Set α)` for finite sets `S, E : Finset α` and `∑ a ∈ E, c a • v a = 0`,
then both partial linear combinations `∑ a ∈ S, c a • v a` and `∑ a ∈ E \ S, c a • v a` vanish. -/
theorem vectorMatroid_sum_eq_zero_of_isSeparator [DecidableEq α] {v : α → V}
    {E S : Finset α} (hSE : S ⊆ E)
    (hsep : (vectorMatroid K v (E : Set α)).IsSeparator (S : Set α))
    {c : α → K} (hsum : ∑ a ∈ E, c a • v a = 0) :
    (∑ a ∈ S, c a • v a = 0) ∧ (∑ a ∈ E \ S, c a • v a = 0) := by
  have hdisj : Disjoint (span K (v '' (S : Set α))) (span K (v '' ((E : Set α) \ (S : Set α)))) :=
    (vectorMatroid_isSeparator_iff_disjoint_span.mp hsep).2
  have hsplit : ∑ a ∈ S, c a • v a + ∑ a ∈ E \ S, c a • v a = 0 := by
    rwa [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hSE]
  have hmemS : ∑ a ∈ S, c a • v a ∈ span K (v '' (S : Set α)) :=
    sum_mem fun a ha ↦ smul_mem _ _ (subset_span (mem_image_of_mem v ha))
  have hmemC : ∑ a ∈ E \ S, c a • v a ∈ span K (v '' ((E : Set α) \ (S : Set α))) := by
    rw [← Finset.coe_sdiff]
    exact sum_mem fun a ha ↦ smul_mem _ _ (subset_span (mem_image_of_mem v ha))
  have hS0 : ∑ a ∈ S, c a • v a = 0 := Submodule.disjoint_def.mp hdisj _ hmemS
    (eq_neg_of_add_eq_zero_left hsplit ▸ neg_mem hmemC)
  exact ⟨hS0, by rwa [hS0, zero_add] at hsplit⟩

/-- Every circuit of `vectorMatroid K v E` is finite. -/
theorem vectorMatroid_finite_of_isCircuit {v : α → V} {E C : Set α}
    (hC : (vectorMatroid K v E).IsCircuit C) : C.Finite :=
  hC.finite

/-- **Span Dimension of a Circuit in a Vector Matroid**: for every circuit `C` of
`vectorMatroid K v E`, the subspace `span K (v '' C)` has dimension `C.ncard - 1`, stated
subtraction-freely as `Module.finrank K (span K (v '' C)) + 1 = C.ncard`. -/
theorem vectorMatroid_finrank_span_add_one_of_isCircuit {v : α → V} {E C : Set α}
    (hC : (vectorMatroid K v E).IsCircuit C) :
    Module.finrank K ↥(span K (v '' C)) + 1 = C.ncard := by
  have hCE : C ⊆ E := hC.subset_ground
  have hCfin : C.Finite := hC.finite
  have : Module.Finite K ↥(span K (v '' (C ∩ E))) := by
    rw [inter_eq_self_of_subset_left hCE]; exact Module.Finite.span_of_finite K (hCfin.image v)
  have hrk := vectorMatroid_rk_eq_finrank K v E C
  rw [inter_eq_self_of_subset_left hCE] at hrk
  obtain ⟨e, heC⟩ := hC.nonempty
  rw [← hrk, (hC.sdiff_singleton_isBasis heC).rk_eq_ncard, ncard_sdiff_singleton_add_one heC hCfin]

/-- **Full-Support Linear Dependency of a Circuit in `vectorMatroid`**: if `C` is a circuit of
`vectorMatroid K v E`, there exist scalars `c : α → K` with support exactly `C` (`c a ≠ 0` for
`a ∈ C` and `c a = 0` for `a ∉ C`) satisfying `∑ᶠ a, c a • v a = 0`. -/
theorem vectorMatroid_exists_finsum_eq_zero_of_isCircuit {v : α → V} {E C : Set α}
    (hC : (vectorMatroid K v E).IsCircuit C) :
    ∃ c : α → K, (∀ a ∈ C, c a ≠ 0) ∧ (∀ a ∉ C, c a = 0) ∧ ∑ᶠ a, c a • v a = 0 := by
  classical
  have hCfin : C.Finite := hC.finite
  have hdep : ¬ LinearIndependent K (fun x : C ↦ v x) :=
    fun hli ↦ hC.not_indep ⟨hC.subset_ground, hli⟩
  rw [linearIndependent_iff'] at hdep; push Not at hdep
  obtain ⟨s, g, hsum, x₀, hx₀s, hx₀_ne⟩ := hdep
  let _ : Fintype C := hCfin.fintype
  let supp : Finset C := s.filter fun x ↦ g x ≠ 0
  have hsum_supp : ∑ x ∈ supp, g x • v x = 0 := by
    rw [← hsum, ← Finset.sum_filter_add_sum_filter_not s (fun x ↦ g x ≠ 0)]
    have h0 : ∑ x ∈ s.filter (fun x ↦ ¬ g x ≠ 0), g x • v x = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by rw [not_not.mp (Finset.mem_filter.mp hx).2, zero_smul]
    rw [h0, add_zero]
  have hsupp_univ : supp = Finset.univ := Finset.eq_univ_iff_forall.mpr fun y ↦ by
    by_contra hy
    let f : supp → ↑(C \ {y.val}) := fun z ↦
      ⟨z.val.val, z.val.property, fun h ↦ hy ((Subtype.ext h : z.val = y) ▸ z.property)⟩
    have hf_inj : Injective f := fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h))
    have hli : LinearIndependent K (fun z : supp ↦ v z.val.val) :=
      (hC.sdiff_singleton_indep y.property).2.comp f hf_inj
    have h0 : ∑ z : supp, g z.val • v z.val.val = 0 := by
      simpa [Finset.sum_attach supp (fun x : C ↦ g x • v x.val)] using hsum_supp
    exact hx₀_ne (linearIndependent_iff'.mp hli Finset.univ (fun z ↦ g z.val) h0
      ⟨x₀, Finset.mem_filter.mpr ⟨hx₀s, hx₀_ne⟩⟩ (Finset.mem_univ _))
  let c : α → K := fun a ↦ if ha : a ∈ C then g ⟨a, ha⟩ else 0
  have hc_mem : ∀ a ∈ C, c a ≠ 0 := fun a ha ↦ by
    simp only [c, ha, ↓reduceDIte]
    have hmem : (⟨a, ha⟩ : C) ∈ supp := hsupp_univ ▸ Finset.mem_univ _
    exact (Finset.mem_filter.mp hmem).2
  have hc_notMem : ∀ a ∉ C, c a = 0 := fun a ha ↦ by simp [c, ha]
  refine ⟨c, hc_mem, hc_notMem, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ (s := hCfin.toFinset) (fun a ha ↦ by
    rw [Set.Finite.coe_toFinset]; by_contra haC; exact ha (by simp [hc_notMem a haC]))]
  rw [hsupp_univ] at hsum_supp; rw [← hsum_supp]
  exact Finset.sum_bij (fun a ha ↦ (⟨a, hCfin.mem_toFinset.mp ha⟩ : C))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.mk.inj h)
    (fun x _ ↦ ⟨x.val, hCfin.mem_toFinset.mpr x.property, rfl⟩)
    (fun a ha ↦ by simp [c, hCfin.mem_toFinset.mp ha])

/-- `Finset` specialization of `vectorMatroid_exists_finsum_eq_zero_of_isCircuit`: if `C : Finset α`
is a circuit of `vectorMatroid K v E`, there exist scalars `c : α → K` with support `(C : Set α)`
such that `∑ a ∈ C, c a • v a = 0`. -/
theorem vectorMatroid_exists_sum_eq_zero_of_isCircuit {v : α → V} {E : Set α} {C : Finset α}
    (hC : (vectorMatroid K v E).IsCircuit (C : Set α)) :
    ∃ c : α → K, (∀ a ∈ C, c a ≠ 0) ∧ (∀ a ∉ C, c a = 0) ∧ ∑ a ∈ C, c a • v a = 0 := by
  classical
  obtain ⟨c, hc_mem, hc_notMem, hfinsum⟩ := vectorMatroid_exists_finsum_eq_zero_of_isCircuit hC
  refine ⟨c, fun a ha ↦ hc_mem a ha, fun a ha ↦ hc_notMem a ha, ?_⟩
  rwa [finsum_eq_sum_of_support_subset _ (s := C) (fun a ha ↦ by
    by_contra haC; exact ha (by simp [hc_notMem a haC]))] at hfinsum

end VectorMatroidSeparations

/-! ### 4. Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- Positive `[Nontrivial α]` witness for `Matroid.IsEarSeq`: on any nontrivial carrier `α`, there
exists a finite connected matroid on a nontrivial ground set admitting a circuit ear
decomposition. -/
theorem exists_nontrivial_isEarSeq (α : Type*) [Nontrivial α] :
    ∃ (M : Matroid α) (t : ℕ) (C : Fin (t + 1) → Set α),
      M.E.Nontrivial ∧ M.IsEarSeq C := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let M : Matroid α := unifOn {a, b} 1
  have hM_fin : M.Finite := ⟨(finite_singleton b).insert a⟩
  have hconn : M.Connected := unifOn_connected_of_pos (le_refl 1) (by rw [encard_pair hab]; rfl)
  have hcard : 2 ≤ M.E.ncard := by change 2 ≤ ({a, b} : Set α).ncard; rw [ncard_pair hab]
  obtain ⟨t, C, hC⟩ := exists_isEarSeq_of_connected (M := M) hcard
  exact ⟨M, t, C, ⟨a, mem_insert a {b}, b, mem_insert_of_mem a (mem_singleton b), hab⟩, hC⟩

/-- Negative `[Nontrivial α]` witness for `Matroid.IsEarSeq`: on any nontrivial carrier `α`, there
exists a finite matroid on a nontrivial ground set admitting no circuit ear decomposition. -/
theorem exists_nontrivial_not_isEarSeq (α : Type*) [Nontrivial α] :
    ∃ M : Matroid α, M.E.Nontrivial ∧ ∀ (t : ℕ) (C : Fin (t + 1) → Set α), ¬ M.IsEarSeq C := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let M : Matroid α := freeOn {a, b}
  refine ⟨M, ⟨a, mem_insert a {b}, b, mem_insert_of_mem a (mem_singleton b), hab⟩,
    fun _ _ hC ↦ ?_⟩
  have hconn : M.Connected := hC.connected
  have hcol : M.IsColoop a :=
    (isColoop_iff_forall_notMem_isCircuit (mem_insert a {b})).mpr fun D hD _ ↦
      hD.not_indep (freeOn_indep_iff.mpr hD.subset_ground)
  have hE := hcol.eq_singleton_of_connected
  rw [freeOn_ground] at hE
  exact hab (mem_singleton_iff.mp (hE ▸ mem_insert_of_mem a (mem_singleton b))).symm

/-- Positive `[Nontrivial α]` witness for `vectorMatroid` connectedness: over any division ring `K`
on any nontrivial carrier `α`, there exists a vector family `v : α → K` and a `2`-element ground
set `E` such that `vectorMatroid K v E` is connected and loopless. -/
theorem exists_nontrivial_vectorMatroid_connected (α K : Type*) [Nontrivial α] [DivisionRing K] :
    ∃ (E : Set α) (v : α → K),
      E.Nontrivial ∧ (vectorMatroid K v E).Loopless ∧ (vectorMatroid K v E).Connected := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let E : Set α := {a, b}
  let v : α → K := fun _ ↦ 1
  have hEq : vectorMatroid K v E = unifOn E 1 := by
    refine ext_indep rfl fun I hIE ↦ ?_
    rw [vectorMatroid_ground] at hIE
    rw [vectorMatroid_indep_iff_linearIndepOn, unifOn_indep_iff, and_iff_right hIE,
      and_iff_right hIE]
    rcases I.eq_empty_or_nonempty with rfl | ⟨x, hxI⟩
    · simp [linearIndepOn_empty]
    · by_cases hsub : I ⊆ {x}
      · have hIx : I = {x} := Subset.antisymm hsub (singleton_subset_iff.mpr hxI)
        subst hIx
        exact iff_of_true (LinearIndepOn.singleton (one_ne_zero : (1 : K) ≠ 0)) (by simp)
      · obtain ⟨y, hyI, hyx_mem⟩ := not_subset.mp hsub
        have hyx : y ≠ x := mem_singleton_iff.not.mp hyx_mem
        have hpair : {x, y} ⊆ I := pair_subset hxI hyI
        have hnot_li : ¬ LinearIndepOn K v {x, y} := by
          rw [linearIndepOn_pair_iff v hyx.symm one_ne_zero]; push Not; exact ⟨1, by simp [v]⟩
        have hgt : ¬ I.encard ≤ 1 := fun hle ↦ by
          have h2 : (2 : ℕ∞) ≤ 1 := (encard_pair hyx.symm ▸ encard_mono hpair).trans hle
          norm_num at h2
        exact iff_of_false (fun hli ↦ hnot_li (hli.mono hpair)) hgt
  refine ⟨E, v, ⟨a, mem_insert a {b}, b, mem_insert_of_mem a (mem_singleton b), hab⟩, ?_, ?_⟩
  · rw [hEq, loopless_iff_forall_not_isLoop]
    intro e _ hloop
    have hC := hloop.isCircuit
    rw [unifOn_isCircuit_iff, encard_singleton] at hC; norm_num at hC
  · rw [hEq]; exact unifOn_connected_of_pos (le_refl 1) (by rw [encard_pair hab]; rfl)

/-- Negative `[Nontrivial α]` witness for `vectorMatroid` connectedness: over any division ring `K`
on any nontrivial carrier `α`, there exists a vector family `v : α → K × K` and a `2`-element
ground set `E` such that `vectorMatroid K v E` is loopless yet disconnected. -/
theorem exists_nontrivial_vectorMatroid_not_connected (α K : Type*) [Nontrivial α]
    [DivisionRing K] :
    ∃ (E : Set α) (v : α → K × K),
      E.Nontrivial ∧ (vectorMatroid K v E).Loopless ∧ ¬ (vectorMatroid K v E).Connected := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let E : Set α := {a, b}
  let v : α → K × K := fun x ↦ if x = a then (1, 0) else (0, 1)
  have hfree : vectorMatroid K v E = freeOn E := by
    refine ext_indep rfl fun I hIE ↦ ?_
    rw [vectorMatroid_ground] at hIE
    rw [vectorMatroid_indep_iff_linearIndepOn, freeOn_indep_iff, and_iff_right hIE]
    refine iff_of_true (LinearIndepOn.mono ?_ hIE) hIE
    change LinearIndepOn K v {a, b}
    rw [linearIndepOn_insert (mem_singleton_iff.not.mpr hab)]
    have hvb : v b = (0, 1) := by simp [v, hab.symm]
    have hva : v a = (1, 0) := by simp [v]
    refine ⟨LinearIndepOn.singleton
      (by rw [hvb]; intro h; exact (one_ne_zero : (1 : K) ≠ 0) (congr_arg Prod.snd h)), ?_⟩
    rw [image_singleton, hvb, hva, mem_span_singleton]
    rintro ⟨c, hc⟩
    exact (one_ne_zero : (1 : K) ≠ 0) (by simpa using congr_arg Prod.fst hc : (0 : K) = 1).symm
  refine ⟨E, v, ⟨a, mem_insert a {b}, b, mem_insert_of_mem a (mem_singleton b), hab⟩, ?_, ?_⟩
  · rw [hfree, loopless_iff_forall_not_isLoop]
    exact fun _ _ hloop ↦ hloop.dep.not_indep (freeOn_indep_iff.mpr hloop.dep.subset_ground)
  · rw [hfree]; intro hconn
    have hcol : (freeOn E).IsColoop a :=
      (isColoop_iff_forall_notMem_isCircuit (mem_insert a {b})).mpr fun D hD _ ↦
        hD.not_indep (freeOn_indep_iff.mpr hD.subset_ground)
    have hE := hcol.eq_singleton_of_connected
    rw [freeOn_ground] at hE
    exact hab (mem_singleton_iff.mp (hE ▸ mem_insert_of_mem a (mem_singleton b))).symm

end Witnesses

end Matroid
