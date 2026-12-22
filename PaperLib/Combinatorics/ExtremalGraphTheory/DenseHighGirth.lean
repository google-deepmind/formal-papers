module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Girth

import PaperLib.Combinatorics.GirthRamseyTheory.BernoulliGraph
import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Cast
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Dense Graphs of Arbitrarily Large Girth

This module proves Erdős's probabilistic-alteration lower bound (Matoušek) showing
that for every target cycle exclusion threshold `ℓ ≥ 3` and every order `N ≥ 2`, there exists a
simple graph on `N` vertices with extended girth strictly greater than `ℓ` and at least
`(1 / 9) * N ^ (1 + 1 / (ℓ - 1))` edges:

1. **Unoriented cycle edge-set counting** (`SimpleGraph.card_image_cycleGraph_edgeFinset_le`):
   using the `2 * k` dihedral automorphisms of `SimpleGraph.cycleGraph k` (`3 ≤ k`), the number of
   unoriented `k`-cycle edge sets in the complete graph on `Fin N` satisfies
   `2 * k * #C ≤ N.descFactorial k ≤ N ^ k`.
2. **Dense high-girth existence** (`SimpleGraph.exists_egirth_gt_and_card_edgeFinset_ge`):
   - for small `N` (`N ^ (1 / (ℓ - 1)) ≤ 9 / 2`), a star tree on `Fin N` is acyclic (`egirth = ⊤`)
     and has `N - 1 ≥ (1 / 2) * N ≥ (1 / 9) * N ^ (1 + 1 / (ℓ - 1))` edges;
   - for large `N` (`N ^ (1 / (ℓ - 1)) > 9 / 2`, forcing `N ≥ 21`), sampling edges independently
     with probability `p = (1 / 2) * N ^ (1 / (ℓ - 1) - 1)` via `Finset.bernoulliWeight` yields
     expected edge count at least `(5 / 21) * N ^ (1 + 1 / (ℓ - 1))` and expected short-cycle
     edge-set count at most `(1 / 24) * N ^ (1 + 1 / (ℓ - 1))`; deleting one edge from each short
     cycle leaves a graph of extended girth `> ℓ` with more than `(1 / 9) * N ^ (1 + 1 / (ℓ - 1))`
     edges.
3. **General finite vertex-type transport and nontrivial witnesses**:
   `SimpleGraph.exists_egirth_gt_and_card_edgeFinset_ge_of_fintype` transports the result to any
   `[Fintype V]` with `2 ≤ Fintype.card V`, and
   `SimpleGraph.exists_nontrivial_dense_high_girth_fin_two` /
   `SimpleGraph.exists_nontrivial_dense_high_girth_fin_five` give explicit concrete witnesses on
   `Fin 2` (acyclic, `ℓ = 3`) and `Fin 5` (non-acyclic `C₅`, `ℓ = 4`).

## Main declarations

- `SimpleGraph.card_image_cycleGraph_edgeFinset_le`: upper bound `2 * k * #C ≤ N.descFactorial k`
  on the number of unoriented `k`-cycle edge sets in `K_N` (`3 ≤ k`).
- `SimpleGraph.exists_egirth_gt_and_card_edgeFinset_ge`: for all `3 ≤ ℓ` and `2 ≤ N`, existence of
  `G : SimpleGraph (Fin N)` with `(ℓ : ℕ∞) < G.egirth` and
  `(1 / 9 : ℝ) * (N : ℝ) ^ (1 + 1 / ((ℓ : ℝ) - 1)) ≤ (G.edgeFinset.card : ℝ)`.
- `SimpleGraph.exists_egirth_gt_and_card_edgeFinset_ge_of_fintype`: general `[Fintype V]` version
  for `3 ≤ ℓ` and `2 ≤ Fintype.card V`.
- `SimpleGraph.exists_nontrivial_dense_high_girth_fin_two`,
  `SimpleGraph.exists_nontrivial_dense_high_girth_fin_five`: concrete `[Nontrivial]` witnesses at
  `(ℓ, N) = (3, 2)` and `(4, 5)`.
-/

@[expose] public section

open Finset

namespace SimpleGraph

section StarTree

/-- The star graph on `Fin N` (`[NeZero N]`) centered at `0`. -/
private def starGraph (N : ℕ) [NeZero N] : SimpleGraph (Fin N) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm := ⟨fun _ _ h ↦ Or.symm h⟩
  loopless := ⟨fun _ h ↦ h.elim (fun h1 ↦ h1.2 h1.1) (fun h1 ↦ h1.2 h1.1)⟩

private instance instDecidableRelStarGraphAdj (N : ℕ) [NeZero N] :
    DecidableRel (starGraph N).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

private lemma isAcyclic_starGraph (N : ℕ) [NeZero N] : (starGraph N).IsAcyclic := by
  refine isAcyclic_of_forall_adj_le_eq (fun v : Fin N ↦ if v = 0 then (0 : ℕ) else 1) ?_
  intro v u w hvu hvw hle_u _
  by_cases hv : v = 0
  · subst hv
    rcases hvu with ⟨-, hu⟩ | ⟨_, h0⟩
    · simp only [hu, ↓reduceIte] at hle_u
      omega
    · exact absurd rfl h0
  · rcases hvu with ⟨h0, -⟩ | ⟨hu, -⟩
    · exact absurd h0 hv
    · rcases hvw with ⟨h0, -⟩ | ⟨hw, -⟩
      · exact absurd h0 hv
      · exact hu.trans hw.symm

private lemma card_edgeFinset_starGraph (N : ℕ) [NeZero N] :
    (starGraph N).edgeFinset.card = N - 1 := by
  have hEq : (starGraph N).edgeFinset =
      (Finset.univ.erase (0 : Fin N)).image (fun i ↦ s((0 : Fin N), i)) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [mem_edgeFinset, mem_edgeSet, mem_image, mem_erase, mem_univ, and_true,
        Sym2.eq_iff]
      constructor
      · rintro (⟨rfl, hb⟩ | ⟨rfl, ha⟩)
        · exact ⟨b, hb, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨a, ha, Or.inr ⟨rfl, rfl⟩⟩
      · rintro ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact Or.inl ⟨rfl, hi⟩
        · exact Or.inr ⟨rfl, hi⟩
  have hinj : Function.Injective (fun i : Fin N ↦ s((0 : Fin N), i)) := by
    intro i j hij
    rw [Sym2.eq_iff] at hij
    rcases hij with ⟨-, hij⟩ | ⟨h0j, hi0⟩
    · exact hij
    · exact hi0.trans h0j
  rw [hEq, card_image_of_injective _ hinj, card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_fin]

end StarTree

section CycleCounting

private lemma cycleGraph_adj_iff_add_one {k : ℕ} [NeZero k] (hk : 3 ≤ k) {u v : Fin k} :
    (cycleGraph k).Adj u v ↔ v = u + 1 ∨ u = v + 1 := by
  refine ⟨TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj, fun h ↦ ?_⟩
  rcases h with rfl | rfl
  · exact TauCeti.cycleGraph_adj_add_one hk u
  · exact (TauCeti.cycleGraph_adj_add_one hk v).symm

/-- Dihedral permutation of `Fin k`: rotation `i ↦ i + r` when `b = false`, and reflection
`i ↦ r - i` when `b = true`. -/
private def dihedralEquiv (k : ℕ) [NeZero k] (b : Bool) (r : Fin k) : Fin k ≃ Fin k :=
  if b then
    { toFun := fun i ↦ r - i
      invFun := fun i ↦ r - i
      left_inv := fun i ↦ sub_sub_cancel r i
      right_inv := fun i ↦ sub_sub_cancel r i }
  else
    Equiv.addRight r

private lemma dihedralEquiv_adj_iff {k : ℕ} [NeZero k] (hk : 3 ≤ k) (b : Bool) (r : Fin k)
    {u v : Fin k} :
    (cycleGraph k).Adj (dihedralEquiv k b r u) (dihedralEquiv k b r v) ↔
      (cycleGraph k).Adj u v := by
  rw [cycleGraph_adj_iff_add_one hk, cycleGraph_adj_iff_add_one hk]
  cases b with
  | false =>
    change v + r = u + r + 1 ∨ u + r = v + r + 1 ↔ v = u + 1 ∨ u = v + 1
    rw [add_right_comm u r 1, add_right_comm v r 1, add_left_inj, add_left_inj]
  | true =>
    change r - v = r - u + 1 ∨ r - u = r - v + 1 ↔ v = u + 1 ∨ u = v + 1
    have hsub_add : ∀ x y : Fin k, r - y = r - x + 1 ↔ x = y + 1 := by
      intro x y
      refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; abel⟩
      have h' := congrArg (fun z ↦ r - z + 1) h
      abel_nf at h' ⊢
      exact h'.symm
    rw [hsub_add u v, hsub_add v u, or_comm]

private lemma image_map_dihedralEquiv_edgeFinset {k : ℕ} [NeZero k] (hk : 3 ≤ k)
    (b : Bool) (r : Fin k) :
    (cycleGraph k).edgeFinset.image (Sym2.map (dihedralEquiv k b r)) =
      (cycleGraph k).edgeFinset := by
  ext e
  induction e using Sym2.ind with
  | _ a b' =>
    simp only [mem_image, mem_edgeFinset, mem_edgeSet]
    refine ⟨?_, fun hab ↦ ?_⟩
    · rintro ⟨e', he', heq⟩
      induction e' using Sym2.ind with
      | _ u v =>
        change s(dihedralEquiv k b r u, dihedralEquiv k b r v) = s(a, b') at heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (dihedralEquiv_adj_iff hk b r).mpr he'
        · exact ((dihedralEquiv_adj_iff hk b r).mpr he').symm
    · refine ⟨s((dihedralEquiv k b r).symm a, (dihedralEquiv k b r).symm b'), ?_, by simp⟩
      exact (dihedralEquiv_adj_iff hk b r).mp (by simpa using hab)

private lemma dihedralEquiv_injective {k : ℕ} [NeZero k] (hk : 3 ≤ k) :
    Function.Injective (fun p : Bool × Fin k ↦ (dihedralEquiv k p.1 p.2 : Fin k → Fin k)) := by
  rintro ⟨b₁, r₁⟩ ⟨b₂, r₂⟩ h
  have h0 : dihedralEquiv k b₁ r₁ 0 = dihedralEquiv k b₂ r₂ 0 := congrFun h 0
  have hr : r₁ = r₂ := by
    cases b₁ <;> cases b₂ <;> simpa [dihedralEquiv] using h0
  subst hr
  have h1 : dihedralEquiv k b₁ r₁ 1 = dihedralEquiv k b₂ r₁ 1 := congrFun h 1
  have htwo_ne : (1 : Fin k) + 1 ≠ 0 := by
    intro h2
    have hval := congrArg Fin.val h2
    have h1val : (1 : Fin k).val = 1 := Fin.val_one_of_two_le (by omega)
    rw [Fin.val_add, h1val, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
    omega
  cases b₁ <;> cases b₂
  · rfl
  · exfalso
    have heq : (1 : Fin k) + r₁ = r₁ - 1 := by simpa [dihedralEquiv] using h1
    apply htwo_ne
    have hsub := congrArg (fun x ↦ x - r₁ + 1) heq
    abel_nf at hsub ⊢
    exact hsub
  · exfalso
    have heq : r₁ - 1 = (1 : Fin k) + r₁ := by simpa [dihedralEquiv] using h1
    apply htwo_ne
    have hsub := congrArg (fun x ↦ x - r₁ + 1) heq.symm
    abel_nf at hsub ⊢
    exact hsub
  · rfl

/-- **Unoriented `k`-cycle edge-set count in `K_N`**: for `3 ≤ k` and `N : ℕ`, each unoriented
`k`-cycle edge set arises from at least `2 * k` injective embeddings `Fin k ↪ Fin N` via the
dihedral symmetries of `SimpleGraph.cycleGraph k`, so `2 * k` times the number of distinct
`k`-cycle edge sets is at most `N.descFactorial k`. -/
theorem card_image_cycleGraph_edgeFinset_le {k N : ℕ} (hk : 3 ≤ k) :
    2 * k * #((Finset.univ : Finset (Fin k ↪ Fin N)).image
      (fun f : Fin k ↪ Fin N ↦ (cycleGraph k).edgeFinset.image (Sym2.map f))) ≤
      N.descFactorial k := by
  have : NeZero k := ⟨by omega⟩
  let Φ : (Fin k ↪ Fin N) → Finset (Sym2 (Fin N)) :=
    fun f ↦ (cycleGraph k).edgeFinset.image (Sym2.map f)
  set C := (Finset.univ : Finset (Fin k ↪ Fin N)).image Φ
  have hfiber : ∀ S ∈ C, 2 * k ≤ #{f ∈ (Finset.univ : Finset (Fin k ↪ Fin N)) | Φ f = S} := by
    intro S hS
    rcases mem_image.mp hS with ⟨f₀, -, rfl⟩
    let ψ : Bool × Fin k → (Fin k ↪ Fin N) :=
      fun p ↦ (dihedralEquiv k p.1 p.2).toEmbedding.trans f₀
    have hψ_inj : Function.Injective ψ := by
      intro p₁ p₂ hp
      refine dihedralEquiv_injective hk (funext fun i ↦ f₀.injective ?_)
      exact DFunLike.congr_fun hp i
    have hψ_sub : (Finset.univ : Finset (Bool × Fin k)).image ψ ⊆
        {f ∈ (Finset.univ : Finset (Fin k ↪ Fin N)) | Φ f = Φ f₀} := by
      intro f hf
      rcases mem_image.mp hf with ⟨⟨b, r⟩, -, rfl⟩
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      change (cycleGraph k).edgeFinset.image (Sym2.map (f₀ ∘ dihedralEquiv k b r)) = Φ f₀
      rw [Sym2.map_comp, ← Finset.image_image, image_map_dihedralEquiv_edgeFinset hk b r]
    calc
      2 * k = #(Finset.univ : Finset (Bool × Fin k)) := by
        simp [Fintype.card_prod]
      _ = #((Finset.univ : Finset (Bool × Fin k)).image ψ) :=
        (card_image_of_injective _ hψ_inj).symm
      _ ≤ #{f ∈ (Finset.univ : Finset (Fin k ↪ Fin N)) | Φ f = Φ f₀} :=
        card_le_card hψ_sub
  have hsum := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin k ↪ Fin N))) (t := C) (f := Φ)
    (fun f hf ↦ mem_image_of_mem Φ hf)
  calc
    2 * k * #C = ∑ _S ∈ C, (2 * k) := by
      rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ S ∈ C, #{f ∈ (Finset.univ : Finset (Fin k ↪ Fin N)) | Φ f = S} :=
      sum_le_sum hfiber
    _ = #(Finset.univ : Finset (Fin k ↪ Fin N)) := hsum.symm
    _ = N.descFactorial k := by
      rw [card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

end CycleCounting

section ProbabilisticAlteration

private lemma sum_bernoulliWeight_card {α : Type*} [DecidableEq α] (p : ℝ) (F : Finset α) :
    ∑ A ∈ F.powerset, Finset.bernoulliWeight p F A * (#A : ℝ) = p * (#F : ℝ) := by
  have hcard : ∀ A ∈ F.powerset, (#A : ℝ) = ∑ e ∈ F, if e ∈ A then (1 : ℝ) else 0 := by
    intro A hA
    rw [← sum_filter]
    have hfilt : F.filter (fun e ↦ e ∈ A) = A := by
      ext e
      simp only [mem_filter, and_iff_right_iff_imp]
      exact fun he ↦ mem_powerset.mp hA he
    rw [hfilt, sum_const, nsmul_eq_mul, mul_one]
  have hrewrite :
      ∑ A ∈ F.powerset, Finset.bernoulliWeight p F A * (#A : ℝ) =
        ∑ A ∈ F.powerset, ∑ e ∈ F,
          Finset.bernoulliWeight p F A * (if e ∈ A then (1 : ℝ) else 0) := by
    refine sum_congr rfl fun A hA ↦ ?_
    rw [hcard A hA, mul_sum]
  rw [hrewrite, sum_comm]
  have he_eq : ∀ e ∈ F,
      ∑ A ∈ F.powerset, Finset.bernoulliWeight p F A * (if e ∈ A then (1 : ℝ) else 0) = p := by
    intro e he
    have hterm : ∀ A ∈ F.powerset,
        Finset.bernoulliWeight p F A * (if e ∈ A then (1 : ℝ) else 0) =
          if ({e} : Finset α) ⊆ A then Finset.bernoulliWeight p F A else 0 := by
      intro A _
      simp only [singleton_subset_iff]
      split_ifs <;> simp
    rw [sum_congr rfl hterm, ← sum_filter,
      Finset.sum_bernoulliWeight_filter_subset p (singleton_subset_iff.mpr he),
      card_singleton, pow_one]
  rw [sum_congr rfl he_eq, sum_const, nsmul_eq_mul, mul_comm]

private lemma image_map_cycleGraph_subset_top {k N : ℕ} (f : Fin k ↪ Fin N) :
    (cycleGraph k).edgeFinset.image (Sym2.map f) ⊆ (⊤ : SimpleGraph (Fin N)).edgeFinset := by
  intro e he
  rcases mem_image.mp he with ⟨e₀, he₀, rfl⟩
  rw [edgeFinset_top, Set.mem_toFinset, Set.mem_compl_iff, Sym2.mem_diagSet,
    Sym2.isDiag_map f.injective]
  exact (cycleGraph k).not_isDiag_of_mem_edgeFinset he₀

private lemma edgeFinset_edgeSampleGraph_of_subset_top {V : Type*} [Fintype V] [DecidableEq V]
    {A : Finset (Sym2 V)} (hA : A ⊆ (⊤ : SimpleGraph V).edgeFinset) :
    (edgeSampleGraph A).edgeFinset = A := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [mem_edgeFinset, mem_edgeSet, edgeSampleGraph_adj]
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
    have htop := hA h
    rw [mem_edgeFinset, mem_edgeSet, top_adj] at htop
    exact htop

private noncomputable def unorientedCycleEdgeSets (k N : ℕ) :
    Finset (Finset (Sym2 (Fin N))) :=
  (Finset.univ : Finset (Fin k ↪ Fin N)).image
    (fun f : Fin k ↪ Fin N ↦ (cycleGraph k).edgeFinset.image (Sym2.map f))

private noncomputable def shortUnorientedCycleCount (ℓ N : ℕ) (A : Finset (Sym2 (Fin N))) : ℕ :=
  ∑ k ∈ Finset.Icc 3 ℓ, #{S ∈ unorientedCycleEdgeSets k N | S ⊆ A}

private lemma sum_bernoulliWeight_shortUnorientedCycleCount_le {ℓ N : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) :
    ∑ A ∈ (⊤ : SimpleGraph (Fin N)).edgeFinset.powerset,
      Finset.bernoulliWeight p (⊤ : SimpleGraph (Fin N)).edgeFinset A *
        (shortUnorientedCycleCount ℓ N A : ℝ) ≤
    ∑ k ∈ Finset.Icc 3 ℓ, ((N : ℝ) * p) ^ k / (2 * (k : ℝ)) := by
  set E := (⊤ : SimpleGraph (Fin N)).edgeFinset
  have hcast : ∀ A : Finset (Sym2 (Fin N)),
      (shortUnorientedCycleCount ℓ N A : ℝ) =
        ∑ k ∈ Finset.Icc 3 ℓ, ∑ S ∈ unorientedCycleEdgeSets k N,
          if S ⊆ A then (1 : ℝ) else 0 := by
    intro A
    rw [shortUnorientedCycleCount, Nat.cast_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [card_filter, Nat.cast_sum]
    exact sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  simp_rw [hcast, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun k hk ↦ ?_
  have hk3 : 3 ≤ k := (mem_Icc.mp hk).1
  rw [sum_comm]
  have hS_eq : ∀ S ∈ unorientedCycleEdgeSets k N,
      ∑ A ∈ E.powerset,
        Finset.bernoulliWeight p E A * (if S ⊆ A then (1 : ℝ) else 0) = p ^ k := by
    intro S hS
    rcases mem_image.mp hS with ⟨f, -, rfl⟩
    have hterm : ∀ A ∈ E.powerset,
        Finset.bernoulliWeight p E A *
          (if (cycleGraph k).edgeFinset.image (Sym2.map f) ⊆ A then (1 : ℝ) else 0) =
        if (cycleGraph k).edgeFinset.image (Sym2.map f) ⊆ A
        then Finset.bernoulliWeight p E A else 0 :=
      fun _ _ ↦ by split_ifs <;> simp
    rw [sum_congr rfl hterm, ← sum_filter,
      Finset.sum_bernoulliWeight_filter_subset p (image_map_cycleGraph_subset_top f),
      card_image_map_edgeFinset_cycleGraph hk3 f]
  rw [sum_congr rfl hS_eq, sum_const, nsmul_eq_mul]
  have hcard_nat : 2 * k * #(unorientedCycleEdgeSets k N) ≤ N ^ k :=
    (card_image_cycleGraph_edgeFinset_le hk3).trans (Nat.descFactorial_le_pow N k)
  have hcard_real : (2 * (k : ℝ)) * (#(unorientedCycleEdgeSets k N) : ℝ) ≤ (N : ℝ) ^ k := by
    exact_mod_cast hcard_nat
  have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
  rw [mul_pow, mul_div_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp₀ k)
  rw [le_div_iff₀ h2k_pos, mul_comm]
  exact hcard_real

private lemma geom_cycle_sum_bound {ℓ : ℕ} {r : ℝ} (hr : 2 < r) :
    ∑ k ∈ Finset.Icc 3 ℓ, r ^ k / (2 * (k : ℝ)) ≤ (1 / 3 : ℝ) * r ^ ℓ := by
  have hr0 : 0 ≤ r := by linarith
  have hr1 : 0 < r - 1 := by linarith
  have hstep1 : ∑ k ∈ Finset.Icc 3 ℓ, r ^ k / (2 * (k : ℝ)) ≤
      (1 / 6 : ℝ) * ∑ k ∈ Finset.Icc 3 ℓ, r ^ k := by
    rw [mul_sum]
    refine sum_le_sum fun k hk ↦ ?_
    have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (mem_Icc.mp hk).1
    rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [pow_nonneg hr0 k]
  have hsub : Finset.Icc 3 ℓ ⊆ Finset.range (ℓ + 1) := by
    intro k hk
    rw [mem_range]
    have := (mem_Icc.mp hk).2
    omega
  have hstep2 : ∑ k ∈ Finset.Icc 3 ℓ, r ^ k ≤ ∑ k ∈ Finset.range (ℓ + 1), r ^ k :=
    sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hr0 _
  have hstep3 : ∑ k ∈ Finset.range (ℓ + 1), r ^ k ≤ 2 * r ^ ℓ := by
    have hmul : (∑ k ∈ Finset.range (ℓ + 1), r ^ k) * (r - 1) = r ^ (ℓ + 1) - 1 :=
      geom_sum_mul r (ℓ + 1)
    have hle : r ^ (ℓ + 1) - 1 ≤ (2 * r ^ ℓ) * (r - 1) := by
      rw [pow_succ]
      nlinarith [pow_nonneg hr0 ℓ]
    exact le_of_mul_le_mul_right (hmul.trans_le hle) hr1
  linarith

private lemma exists_dense_high_girth_large {ℓ N : ℕ} (hℓ : 3 ≤ ℓ) (hN : 2 ≤ N)
    (hx : (9 / 2 : ℝ) < (N : ℝ) ^ (1 / ((ℓ : ℝ) - 1))) :
    ∃ (G : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj),
      (ℓ : ℕ∞) < G.egirth ∧
      (1 / 9 : ℝ) * (N : ℝ) ^ (1 + 1 / ((ℓ : ℝ) - 1)) ≤ (G.edgeFinset.card : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge_one : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hℓ1_ge_two : (2 : ℝ) ≤ (ℓ : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    linarith
  have hℓ1_pos : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith
  set x : ℝ := (N : ℝ) ^ (1 / ((ℓ : ℝ) - 1))
  have hx_pos : 0 < x := Real.rpow_pos_of_pos hN_pos _
  -- Step 1: `9 / 2 < N ^ (1 / (ℓ - 1)) ≤ N ^ (1 / 2)` forces `21 ≤ N`.
  have hN_ge_21 : 21 ≤ N := by
    have hexp_le : 1 / ((ℓ : ℝ) - 1) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hℓ1_ge_two
    have hx_le_sqrt : x ≤ (N : ℝ) ^ ((1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge_one hexp_le
    have hlt_sqrt : (9 / 2 : ℝ) < (N : ℝ) ^ ((1 / 2 : ℝ)) := hx.trans_le hx_le_sqrt
    have hsq : ((9 / 2 : ℝ)) ^ 2 < ((N : ℝ) ^ ((1 / 2 : ℝ))) ^ 2 :=
      pow_lt_pow_left₀ hlt_sqrt (by norm_num) (by decide)
    have hN_sq : ((N : ℝ) ^ ((1 / 2 : ℝ))) ^ 2 = (N : ℝ) := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ ((1 / 2 : ℝ))) 2, ← Real.rpow_mul hN_pos.le]
      norm_num
    rw [hN_sq] at hsq
    have h81 : (81 : ℝ) < 4 * (N : ℝ) := by linarith
    have h81_nat : 81 < 4 * N := by exact_mod_cast h81
    omega
  -- Step 2: Set `p = x / (2 * N)` and verify `0 < p ≤ 1 / 2 < 1` and `N * p = x / 2 > 2`.
  set p : ℝ := x / (2 * (N : ℝ))
  have hp_pos : 0 < p := by positivity
  have hp_le_half : p ≤ 1 / 2 := by
    have hexp_le1 : 1 / ((ℓ : ℝ) - 1) ≤ 1 := by
      rw [div_le_one hℓ1_pos]; linarith
    have hx_le_N : x ≤ (N : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hN_ge_one hexp_le1).trans_eq (Real.rpow_one (N : ℝ))
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hp₀ : 0 ≤ p := hp_pos.le
  have hp₁ : p ≤ 1 := hp_le_half.trans (by norm_num)
  have hNp : (N : ℝ) * p = x / 2 := by
    dsimp only [p]
    field_simp [hN_pos.ne']
  have hNp_gt2 : 2 < (N : ℝ) * p := by linarith
  set M : ℝ := (N : ℝ) ^ (1 + 1 / ((ℓ : ℝ) - 1))
  have hM_eq : M = (N : ℝ) * x := by
    dsimp only [M, x]
    rw [Real.rpow_add hN_pos, Real.rpow_one]
  have hM_pos : 0 < M := Real.rpow_pos_of_pos hN_pos _
  have hx_pow_ℓ : x ^ ℓ = M := by
    dsimp only [x, M]
    rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / ((ℓ : ℝ) - 1))) ℓ, ← Real.rpow_mul hN_pos.le]
    congr 1
    field_simp [hℓ1_pos.ne']
    ring
  -- Step 3: Expectation of edge count and short-cycle count under `Finset.bernoulliWeight`.
  set E₀ := (⊤ : SimpleGraph (Fin N)).edgeFinset
  have hE₀_card : (#E₀ : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, Nat.cast_choose_two]
  have hE_edges_ge :
      (5 / 21 : ℝ) * M ≤
        ∑ A ∈ E₀.powerset, Finset.bernoulliWeight p E₀ A * (#A : ℝ) := by
    rw [sum_bernoulliWeight_card, hE₀_card, hM_eq]
    have hN21 : (21 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge_21
    have hprod : p * ((N : ℝ) * ((N : ℝ) - 1) / 2) = x * ((N : ℝ) - 1) / 4 := by
      dsimp only [p]
      field_simp [hN_pos.ne']
      ring
    rw [hprod]
    nlinarith
  have hE_cycles_le :
      ∑ A ∈ E₀.powerset, Finset.bernoulliWeight p E₀ A *
          (shortUnorientedCycleCount ℓ N A : ℝ) ≤
        (1 / 24 : ℝ) * M := by
    have h1 := sum_bernoulliWeight_shortUnorientedCycleCount_le (ℓ := ℓ) (N := N) hp₀
    have h2 := geom_cycle_sum_bound (ℓ := ℓ) hNp_gt2
    have h3 : (1 / 3 : ℝ) * ((N : ℝ) * p) ^ ℓ ≤ (1 / 24 : ℝ) * M := by
      rw [hNp, div_pow, hx_pow_ℓ]
      have h2pow : (8 : ℝ) ≤ (2 : ℝ) ^ ℓ := by
        calc
          (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
          _ ≤ (2 : ℝ) ^ ℓ := pow_le_pow_right₀ (by norm_num) hℓ
      have hdiv : M / (2 : ℝ) ^ ℓ ≤ M / 8 :=
        div_le_div_of_nonneg_left hM_pos.le (by norm_num) h2pow
      linarith
    exact (h1.trans h2).trans h3
  -- Step 4: Realize `(#A : ℝ) - shortUnorientedCycleCount ℓ N A > (1 / 9) * M`.
  let φ : Finset (Sym2 (Fin N)) → ℝ :=
    fun A ↦ (shortUnorientedCycleCount ℓ N A : ℝ) - (#A : ℝ)
  have hsum_φ : ∑ A ∈ E₀.powerset, Finset.bernoulliWeight p E₀ A * φ A < -((1 / 9 : ℝ) * M) := by
    have hsplit : ∑ A ∈ E₀.powerset, Finset.bernoulliWeight p E₀ A * φ A =
        (∑ A ∈ E₀.powerset,
            Finset.bernoulliWeight p E₀ A * (shortUnorientedCycleCount ℓ N A : ℝ)) -
          ∑ A ∈ E₀.powerset, Finset.bernoulliWeight p E₀ A * (#A : ℝ) := by
      simp_rw [φ, mul_sub, sum_sub_distrib]
    rw [hsplit]
    linarith
  obtain ⟨A, hA_mem, hφA⟩ :=
    Finset.exists_mem_powerset_lt_of_sum_bernoulliWeight_lt hp₀ hp₁ E₀ hsum_φ
  have hA_sub : A ⊆ E₀ := mem_powerset.mp hA_mem
  have hdiff_gt : (1 / 9 : ℝ) * M < (#A : ℝ) - (shortUnorientedCycleCount ℓ N A : ℝ) := by
    dsimp only [φ] at hφA
    linarith
  -- Step 5: Delete one chosen edge from every short unoriented cycle contained in `A`.
  let S_short : Finset (Finset (Sym2 (Fin N))) :=
    (Finset.Icc 3 ℓ).biUnion fun k ↦ {S ∈ unorientedCycleEdgeSets k N | S ⊆ A}
  have hS_short_card : #S_short ≤ shortUnorientedCycleCount ℓ N A :=
    card_biUnion_le
  have hS_short_props : ∀ S ∈ S_short, S ⊆ A ∧ S.Nonempty := by
    intro S hS
    rcases mem_biUnion.mp hS with ⟨k, hk, hSk⟩
    have hk3 : 3 ≤ k := (mem_Icc.mp hk).1
    rcases mem_filter.mp hSk with ⟨hS_cyc, hSA⟩
    rcases mem_image.mp hS_cyc with ⟨f, -, rfl⟩
    refine ⟨hSA, card_pos.mp ?_⟩
    rw [card_image_map_edgeFinset_cycleGraph hk3 f]
    omega
  let D : Finset (Sym2 (Fin N)) :=
    S_short.attach.image fun s ↦ (hS_short_props s.val s.property).2.choose
  have hD_sub : D ⊆ A := by
    intro e he
    rcases mem_image.mp he with ⟨⟨S, hS⟩, -, rfl⟩
    exact (hS_short_props S hS).1 (hS_short_props S hS).2.choose_spec
  have hD_card : #D ≤ shortUnorientedCycleCount ℓ N A :=
    (card_image_le.trans (by rw [card_attach])).trans hS_short_card
  let G : SimpleGraph (Fin N) := edgeSampleGraph (A \ D)
  refine ⟨G, inferInstance, ?_, ?_⟩
  · -- Girth bound: `G = edgeSampleGraph (A \ D)` has no `k`-cycle for `3 ≤ k ≤ ℓ`.
    have heg_le : ((ℓ + 1 : ℕ) : ℕ∞) ≤ G.egirth := by
      refine le_egirth_iff_forall_free_cycleGraph.mpr fun k hk3 hklt ⟨f⟩ ↦ ?_
      have hk_le : k ≤ ℓ := Nat.lt_succ_iff.mp hklt
      let S : Finset (Sym2 (Fin N)) := (cycleGraph k).edgeFinset.image (Sym2.map f.toEmbedding)
      have hS_sub_AD : S ⊆ A \ D := by
        intro e he
        rcases mem_image.mp he with ⟨e₀, he₀, rfl⟩
        induction e₀ using Sym2.ind with
        | _ u v =>
          rw [mem_edgeFinset, mem_edgeSet] at he₀
          exact (edgeSampleGraph_adj.mp (f.toHom.map_adj he₀)).1
      have hS_mem : S ∈ S_short := by
        refine mem_biUnion.mpr ⟨k, mem_Icc.mpr ⟨hk3, hk_le⟩, mem_filter.mpr ⟨?_, ?_⟩⟩
        · exact mem_image.mpr ⟨f.toEmbedding, mem_univ _, rfl⟩
        · exact hS_sub_AD.trans sdiff_subset
      let e_del : Sym2 (Fin N) := (hS_short_props S hS_mem).2.choose
      have he_in_S : e_del ∈ S := (hS_short_props S hS_mem).2.choose_spec
      have he_in_D : e_del ∈ D := mem_image.mpr ⟨⟨S, hS_mem⟩, mem_attach _ _, rfl⟩
      exact (mem_sdiff.mp (hS_sub_AD he_in_S)).2 he_in_D
    exact lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self ℓ)) heg_le
  · -- Edge count bound: `#G.edgeFinset = #(A \ D) = #A - #D > (1 / 9) * M`.
    have hG_edges : G.edgeFinset = A \ D :=
      edgeFinset_edgeSampleGraph_of_subset_top (sdiff_subset.trans hA_sub)
    rw [hG_edges, card_sdiff_of_subset hD_sub, Nat.cast_sub (card_le_card hD_sub)]
    have hD_cast : (#D : ℝ) ≤ (shortUnorientedCycleCount ℓ N A : ℝ) := by exact_mod_cast hD_card
    linarith

/-- **Dense graphs of arbitrarily large girth (Erdős / Matoušek)**: for every `ℓ ≥ 3` and every
`N ≥ 2`, there exists a simple graph `G : SimpleGraph (Fin N)` with extended girth strictly greater
than `ℓ` and at least `(1 / 9) * N ^ (1 + 1 / (ℓ - 1))` edges. -/
theorem exists_egirth_gt_and_card_edgeFinset_ge {ℓ N : ℕ} (hℓ : 3 ≤ ℓ) (hN : 2 ≤ N) :
    ∃ (G : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj),
      (ℓ : ℕ∞) < G.egirth ∧
      (1 / 9 : ℝ) * (N : ℝ) ^ (1 + 1 / ((ℓ : ℝ) - 1)) ≤ (G.edgeFinset.card : ℝ) := by
  by_cases hx : (N : ℝ) ^ (1 / ((ℓ : ℝ) - 1)) ≤ 9 / 2
  · have : NeZero N := ⟨by omega⟩
    refine ⟨starGraph N, inferInstance, ?_, ?_⟩
    · rw [(isAcyclic_starGraph N).egirth_eq_top]
      exact WithTop.coe_lt_top ℓ
    · have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      rw [card_edgeFinset_starGraph, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one,
        Real.rpow_add hN_pos, Real.rpow_one]
      nlinarith
  · push Not at hx
    exact exists_dense_high_girth_large hℓ hN hx

/-- **Dense graphs of arbitrarily large girth on a general finite vertex type**: for every finite
type `V` with `2 ≤ Fintype.card V` and every `ℓ ≥ 3`, there exists a simple graph
`G : SimpleGraph V` with `(ℓ : ℕ∞) < G.egirth` and
`(1 / 9) * (Fintype.card V) ^ (1 + 1 / (ℓ - 1)) ≤ G.edgeFinset.card`. -/
theorem exists_egirth_gt_and_card_edgeFinset_ge_of_fintype {V : Type*} [Fintype V] {ℓ : ℕ}
    (hℓ : 3 ≤ ℓ) (hV : 2 ≤ Fintype.card V) :
    ∃ (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      (ℓ : ℕ∞) < G.egirth ∧
      (1 / 9 : ℝ) * (Fintype.card V : ℝ) ^ (1 + 1 / ((ℓ : ℝ) - 1)) ≤ (G.edgeFinset.card : ℝ) := by
  obtain ⟨G₀, hdec₀, hg₀, hedge₀⟩ := exists_egirth_gt_and_card_edgeFinset_ge hℓ hV
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G : SimpleGraph V := G₀.comap e
  let hdec : DecidableRel G.Adj := fun u v ↦ hdec₀ (e u) (e v)
  let φ : G ≃g G₀ := Iso.comap e G₀
  refine ⟨G, hdec, ?_, ?_⟩
  · rwa [φ.egirth_eq]
  · rwa [φ.card_edgeFinset_eq]

end ProbabilisticAlteration

section NontrivialWitnesses

/-- Concrete `[Nontrivial]` witness at `(ℓ, N) = (3, 2)`: the complete graph on `Fin 2` is acyclic
(so its extended girth is `⊤ > 3`) and has `1 ≥ (1 / 9) * 2 ^ (1 + 1 / (3 - 1))` edge. -/
theorem exists_nontrivial_dense_high_girth_fin_two :
    Nontrivial (Fin 2) ∧
      ∃ (G : SimpleGraph (Fin 2)) (_ : DecidableRel G.Adj),
        ((3 : ℕ) : ℕ∞) < G.egirth ∧
        (1 / 9 : ℝ) * (2 : ℝ) ^ (1 + 1 / ((3 : ℝ) - 1)) ≤ (G.edgeFinset.card : ℝ) := by
  refine ⟨inferInstance, ⊤, inferInstance, ?_, ?_⟩
  · have hacyc : (⊤ : SimpleGraph (Fin 2)).IsAcyclic :=
      IsAcyclic.of_card_le_two (by simp)
    rw [hacyc.egirth_eq_top]
    exact WithTop.coe_lt_top 3
  · rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    have hpow : (2 : ℝ) ^ (1 + 1 / ((3 : ℝ) - 1)) ≤ (2 : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    norm_num [Nat.choose] at hpow ⊢
    linarith

/-- Concrete non-acyclic `[Nontrivial]` witness at `(ℓ, N) = (4, 5)`: the `5`-cycle
`SimpleGraph.cycleGraph 5` has finite extended girth `5 > 4` and
`5 ≥ (1 / 9) * 5 ^ (1 + 1 / (4 - 1))` edges. -/
theorem exists_nontrivial_dense_high_girth_fin_five :
    Nontrivial (Fin 5) ∧
      ∃ (G : SimpleGraph (Fin 5)) (_ : DecidableRel G.Adj),
        ¬ G.IsAcyclic ∧
        ((4 : ℕ) : ℕ∞) < G.egirth ∧
        (1 / 9 : ℝ) * (5 : ℝ) ^ (1 + 1 / ((4 : ℝ) - 1)) ≤ (G.edgeFinset.card : ℝ) := by
  refine ⟨inferInstance, cycleGraph 5, inferInstance, not_isAcyclic_cycleGraph (by decide), ?_, ?_⟩
  · rw [egirth_cycleGraph_of_three_le (by decide)]
    exact Nat.cast_lt.mpr (by decide)
  · rw [card_edgeFinset_cycleGraph (by decide)]
    have hpow : (5 : ℝ) ^ (1 + 1 / ((4 : ℝ) - 1)) ≤ (5 : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h25 : (5 : ℝ) ^ (2 : ℝ) = 25 := by norm_num
    norm_num at hpow ⊢
    linarith

end NontrivialWitnesses

end SimpleGraph

end
