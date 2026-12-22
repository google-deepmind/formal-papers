module

public import PaperLib.Combinatorics.Hypergraph.Uniform
public import PaperLib.Combinatorics.HypergraphRegularity.BoxEnergy
public import PaperLib.Combinatorics.HypergraphRegularity.EquitableWeakRegularity

import PaperLib.Combinatorics.HypergraphRegularity.TightWalkConnect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Complete `r`-Partite Packing Engines

Erdős `K_r(M)` supersaturation, almost-perfect matchings, and greedy regular-box packing.
-/

public section

open Finset

namespace TauCeti.UniformHypergraph

/-- Erdős `K_r(M)` supersaturation: a dense `r`-partite relation with large parts contains
`K_r(M)`. -/
theorem exists_complete_rpartite_of_dense.{u} {r M : ℕ} (hr : 1 ≤ r) (hM : 1 ≤ M)
    {d : ℝ} (hd : 0 < d) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ {V : Type u} [DecidableEq V] (A : Fin r → Finset V)
        (E : Finset (Fin r → V)),
        E ⊆ Fintype.piFinset A →
        (∀ i, N₀ ≤ #(A i)) →
        d * (∏ i : Fin r, (#(A i) : ℝ)) ≤ (#E : ℝ) →
        ∃ f : Fin r → Fin M → V,
          (∀ i, Function.Injective (f i)) ∧
          (∀ i j, f i j ∈ A i) ∧
          (∀ σ : Fin r → Fin M, (fun i ↦ f i (σ i)) ∈ E) := by
  have h : _ ∧ _ := ⟨hr, hM⟩; clear h hr hM; revert d
  induction r with
  | zero =>
    intro d hd
    refine ⟨1, le_rfl, fun _ E _ _ h ↦ ?_⟩
    obtain ⟨x, hx⟩ := card_pos.mp
      (Nat.cast_pos.mp (hd.trans_le (by simpa using h) : (0 : ℝ) < #E))
    exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun _ ↦ by convert hx⟩
  | succ m ih =>
    intro d hd
    let d' := (d / 2) * (d / 4) ^ M
    obtain ⟨N₁, hN, hIH⟩ := ih (by positivity : 0 < d')
    refine ⟨max N₁ (Nat.ceil (4 * (M : ℝ) / d) + 1), hN.trans (le_max_left _ _),
      fun {V} _ A E hE hA hdE ↦ ?_⟩
    let B := A (Fin.last m); let P := Fintype.piFinset (Fin.init A)
    have hP : (#P : ℝ) = ∏ i : Fin m, (#(A i.castSucc) : ℝ) := by
      rw [Fintype.card_piFinset, Nat.cast_prod]; rfl
    have hB : max N₁ (Nat.ceil (4 * (M : ℝ) / d) + 1) ≤ #B := hA _
    have hB0 : (0 : ℝ) < #B := Nat.cast_pos.mpr (by omega)
    have hBM : 4 * (M : ℝ) / d ≤ #B := (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
    have hMB : M ≤ #B := Nat.cast_le (α := ℝ).mp <| by
      have : (#E : ℝ) ≤ ∏ i, (#(A i) : ℝ) := by
        exact_mod_cast (card_le_card hE).trans_eq (Fintype.card_piFinset A)
      have : 0 < ∏ i : Fin (m + 1), (#(A i) : ℝ) :=
        prod_pos fun i _ ↦ Nat.cast_pos.mpr (by have := hA i; omega)
      have : d ≤ 1 := by nlinarith
      nlinarith [(div_le_iff₀ hd).mp hBM, Nat.cast_nonneg (α := ℝ) M]
    let ext (x : Fin m → V) := B.filter fun v ↦ Fin.snoc x v ∈ E
    have hse : ∑ x ∈ P, #(ext x) = #E := by
      rw [← card_sigma]
      refine card_bij (fun p _ ↦ Fin.snoc p.1 p.2)
        (fun _ h ↦ (mem_filter.mp (mem_sigma.mp h).2).2)
        (fun _ _ _ _ h ↦ Sigma.ext (funext fun i ↦ by simpa using congrFun h i.castSucc)
          (by simpa using congrFun h (Fin.last m)))
        (fun y hy ↦ let h := Fintype.mem_piFinset.1 (hE hy)
          ⟨⟨Fin.init y, y _⟩, mem_sigma.mpr ⟨Fintype.mem_piFinset.2 fun i ↦ h i.castSucc,
            mem_filter.mpr ⟨h _, by rwa [Fin.snoc_init_self]⟩⟩, Fin.snoc_init_self y⟩)
    let F := P.filter fun x ↦ (d / 2) * (#B : ℝ) ≤ #(ext x)
    have hF : (d / 2) * (#P : ℝ) ≤ #F := by
      have h1 : (#E : ℝ) ≤ (#F : ℝ) * #B + (#P : ℝ) * ((d / 2) * #B) := by
        rw [← hse, Nat.cast_sum]
        refine (sum_le_sum (g := fun x ↦ (if x ∈ F then (#B : ℝ) else 0) + (d / 2) * #B)
          fun x hx ↦ ?_).trans_eq ?_
        · split_ifs with h
          · have : (#(ext x) : ℝ) ≤ #B := Nat.cast_le.mpr (card_filter_le _ _); nlinarith
          · linarith [not_le.mp fun h' ↦ h (mem_filter.mpr ⟨hx, h'⟩)]
        · rw [sum_add_distrib, sum_ite_mem, inter_eq_right.mpr (filter_subset _ _)]; simp [F]
      rw [Fin.prod_univ_castSucc, ← hP] at hdE
      dsimp only [B] at hB0 h1; nlinarith
    let PM := B.powersetCard M
    have hlb : ∑ _ ∈ PM, (d' * (#P : ℝ)) ≤ ∑ S ∈ PM, (#(F.filter (S ⊆ ext ·)) : ℝ) := by
      have h1 : ∑ S ∈ PM, #(F.filter (S ⊆ ext ·)) = ∑ x ∈ F, (#(ext x)).choose M := by
        simp_rw [card_filter]; rw [sum_comm]
        refine sum_congr rfl fun x _ ↦ ?_
        rw [← sum_filter, ← card_eq_sum_ones, ← card_powersetCard]; congr 1; ext S
        simp only [mem_filter, PM, mem_powersetCard]
        exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨h.1.trans (filter_subset _ _), h.2⟩, h.1⟩⟩
      rw [sum_const, nsmul_eq_mul, ← Nat.cast_sum, h1, Nat.cast_sum, card_powersetCard]
      have : (0 : ℝ) ≤ (d / 4) ^ M * (#B).choose M := by positivity
      refine (by dsimp [d']; nlinarith : _ ≤ (#F : ℝ) * ((d / 4) ^ M * (#B).choose M)).trans ?_
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun x hx ↦
        le_of_mul_le_mul_left ?_ (Nat.cast_pos.mpr (Nat.factorial_pos M))
      rw [mul_left_comm]
      simp_rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose,
        Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      rw [show (d / 4) ^ M = ∏ _ ∈ range M, (d / 4) by rw [prod_const, card_range],
        ← prod_mul_distrib]
      refine prod_le_prod₀ (fun _ _ ↦ by positivity) fun j hj ↦ ?_
      have := (div_le_iff₀ hd).mp hBM
      have : (j : ℝ) ≤ M := Nat.cast_le.mpr (mem_range.mp hj).le
      have := (mem_filter.mp hx).2
      have h2 : j ≤ #(ext x) := Nat.cast_le (α := ℝ).mp (by nlinarith)
      rw [Nat.cast_sub h2]; nlinarith [Nat.cast_le (α := ℝ).mpr (Nat.sub_le #B j)]
    obtain ⟨S, hSm, hSc⟩ := exists_le_of_sum_le
      (card_pos.mp (by rw [card_powersetCard]; exact Nat.choose_pos hMB)) hlb
    obtain ⟨h1, h2⟩ := mem_powersetCard.mp hSm
    obtain ⟨f, hfi, hfm, hfe⟩ := hIH (Fin.init A) _ ((filter_subset _ _).trans (filter_subset _ _))
      (fun i ↦ (le_max_left _ _).trans (hA i.castSucc)) (hP ▸ hSc)
    let e : Fin M ≃ S := (Fintype.equivFinOfCardEq (by simpa using h2)).symm
    refine ⟨Fin.snoc f fun j ↦ (e j).val,
      Fin.lastCases (by rw [Fin.snoc_last]; exact Subtype.val_injective.comp e.injective)
        (by simpa using hfi),
      fun i j ↦ Fin.lastCases (by simpa using h1 (e j).property)
        (fun i' ↦ by simpa [Fin.init] using hfm i' j) i, fun σ ↦ ?_⟩
    convert (mem_filter.mp ((mem_filter.mp (hfe fun i ↦ σ i.castSucc)).2
      (e (σ (Fin.last m))).property)).2 using 1
    ext i; cases i using Fin.lastCases <;> simp

/-- Almost-perfect matching in a `k`-uniform hypergraph (`k ≥ 3`) with few low-codegree
`(k - 1)`-sets. -/
theorem exists_almost_perfect_matching {k : ℕ} (hk : 3 ≤ k) {c ε_U : ℝ}
    (hc : 0 < c) {U : Type*} [Fintype U] [DecidableEq U]
    (R : UniformHypergraph k U)
    (hbad : (#(((univ : Finset U).powersetCard (k - 1)).filter fun σ ↦
      (R.codegree σ : ℝ) < (1 / 2 + c) * (Fintype.card U : ℝ)) : ℝ) <
      (((Nat.ceil (ε_U * (Fintype.card U : ℝ)) - (k - 1)).choose (k - 1) : ℕ) : ℝ)) :
    ∃ M : Finset (Finset U),
      M ⊆ R.edges ∧
      (M : Set (Finset U)).PairwiseDisjoint id ∧
      (#(univ \ M.biUnion id) : ℝ) < ε_U * (Fintype.card U : ℝ) := by
  classical
  let Bad := ((univ : Finset U).powersetCard (k - 1)).filter fun σ ↦
    (R.codegree σ : ℝ) < (1 / 2 + c) * Fintype.card U
  obtain ⟨M, hm, hMx⟩ := exists_max_image
    (R.edges.powerset.filter fun M : Finset (Finset U) ↦ (M : Set (Finset U)).PairwiseDisjoint id)
    card ⟨∅, by simp⟩
  obtain ⟨hp, hMd⟩ := mem_filter.mp hm
  have hMs := mem_powerset.mp hp
  have hmx : ∀ M' ⊆ R.edges, (M' : Set (Finset U)).PairwiseDisjoint id → #M' ≤ #M :=
    fun M' h1 h2 ↦ hMx M' (mem_filter.mpr ⟨mem_powerset.mpr h1, h2⟩)
  refine ⟨M, hMs, hMd, ?_⟩
  by_contra hge; push Not at hge
  let W := univ \ M.biUnion id
  have hW := Nat.ceil_le.mpr hge
  have hp : ∀ A : Finset U, Nat.ceil (ε_U * Fintype.card U) - (k - 1) ≤ #A →
      ∃ S ⊆ A, #S = k - 1 ∧ (1 / 2 + c) * Fintype.card U ≤ R.codegree S := fun A hA ↦ by
    have hlt : #Bad < #(A.powersetCard (k - 1)) := by
      rw [card_powersetCard]; exact (Nat.cast_lt.mp hbad).trans_le (Nat.choose_le_choose _ hA)
    obtain ⟨S, hS⟩ := sdiff_nonempty.mpr fun h ↦ absurd (card_le_card h) (not_le.mpr hlt)
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hS; obtain ⟨h3, h4⟩ := mem_powersetCard.mp h1
    exact ⟨S, h3, h4, not_lt.mp fun h ↦
      h2 (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, h4⟩, h⟩)⟩
  obtain ⟨S₁, h1, h1c, h1d⟩ := hp W ((Nat.sub_le _ _).trans hW)
  obtain ⟨S₂, h2', h2c, h2d⟩ := hp (W \ S₁)
    (by rw [card_sdiff_of_subset h1, h1c]; exact Nat.sub_le_sub_right hW _)
  have h2 : S₂ ⊆ W := h2'.trans sdiff_subset
  have hd : ∀ {S e}, S ⊆ W → e ∈ M → Disjoint S e := fun hS he ↦
    disjoint_sdiff_self_left.mono hS (subset_biUnion_of_mem id he)
  have hnm : ∀ {S}, S ⊆ W → #S = k - 1 → ∀ v, insert v S ∉ M := fun {S} hS hc' v hm ↦
    let ⟨u, hu⟩ := card_pos.mp (by omega : 0 < #S)
    disjoint_left.mp (hd hS hm) hu (mem_insert_of_mem hu)
  let N := R.codegNeighbors
  have hsl : ∀ e ∈ M, #(e ∩ N S₁) + #(e ∩ N S₂) ≤ #e := fun e he ↦ by
    have := R.edge_card e (hMs he)
    rcases (e ∩ N S₁).eq_empty_or_nonempty with h | ⟨a, ha⟩
    · rw [h, card_empty, zero_add]; exact card_le_card inter_subset_left
    rcases (e ∩ N S₂).eq_empty_or_nonempty with h | ⟨b, hb⟩
    · rw [h, card_empty, add_zero]; exact card_le_card inter_subset_left
    have hnp : ∀ v₁ ∈ e ∩ N S₁, ∀ v₂ ∈ e ∩ N S₂, v₁ = v₂ := fun v₁ hv₁ v₂ hv₂ ↦ by
      by_contra hne
      obtain ⟨h1e, h1N⟩ := mem_inter.mp hv₁; obtain ⟨h2e, h2N⟩ := mem_inter.mp hv₂
      let e₁ := insert v₁ S₁; let e₂ := insert v₂ S₂
      have hd12 : Disjoint e₁ e₂ := by
        rw [disjoint_insert_left, mem_insert, not_or, disjoint_insert_right]
        exact ⟨⟨hne, fun h ↦ disjoint_left.mp (hd h2 he) h h1e⟩,
          fun h ↦ disjoint_left.mp (hd h1 he) h h2e, disjoint_sdiff_self_right.mono_right h2'⟩
      have hde : ∀ {S v}, S ⊆ W → v ∈ e → ∀ e' ∈ M.erase e, Disjoint (insert v S) e' :=
        fun hS hv e' he' ↦ let ⟨hn, hm⟩ := mem_erase.mp he'
        disjoint_insert_left.mpr ⟨fun h ↦ disjoint_left.mp (hMd he hm hn.symm) hv h, hd hS hm⟩
      have hle := hmx (insert e₁ (insert e₂ (M.erase e)))
        (insert_subset (mem_codegNeighbors_iff.mp h1N).2
          (insert_subset (mem_codegNeighbors_iff.mp h2N).2 ((erase_subset _ _).trans hMs))) <| by
        rw [coe_insert, coe_insert]
        exact ((hMd.subset (by exact_mod_cast erase_subset e M)).insert
          fun e' he' _ ↦ hde h2 h2e e' he').insert
          fun e' he' _ ↦ (Set.mem_insert_iff.mp he').elim (· ▸ hd12) (hde h1 h1e e')
      have h12 : e₁ ≠ e₂ := fun h ↦
        disjoint_left.mp hd12 (mem_insert_self _ _) (h ▸ mem_insert_self _ _)
      rw [card_insert_of_notMem (by simp [e₁, h12, hnm h1 h1c v₁]),
        card_insert_of_notMem (by simp [e₂, hnm h2 h2c v₂]), card_erase_of_mem he] at hle
      have := card_pos.mpr ⟨e, he⟩; omega
    have := card_le_one.mpr fun _ hx _ hy ↦ (hnp _ hx b hb).trans (hnp _ hy b hb).symm
    have := card_le_one.mpr fun _ hx _ hy ↦ (hnp a ha _ hx).symm.trans (hnp a ha _ hy)
    omega
  have ht : #(N S₁) + #(N S₂) ≤ Fintype.card U := by
    have hsp : ∀ S ⊆ W, #S = k - 1 → #(N S) = ∑ e ∈ M, #(e ∩ N S) := fun S hS hc' ↦ by
      have hsub : N S ⊆ M.biUnion id := fun v hv ↦ by_contra fun hvn ↦ by
        have hle := hmx (insert (insert v S) M)
          (insert_subset (mem_codegNeighbors_iff.mp hv).2 hMs) <| by
            rw [coe_insert]
            exact hMd.insert fun e he _ ↦ disjoint_insert_left.mpr
              ⟨fun h ↦ hvn (subset_biUnion_of_mem id he h), hd hS he⟩
        rw [card_insert_of_notMem (hnm hS hc' v)] at hle; omega
      conv_lhs => rw [← inter_eq_right.mpr hsub, biUnion_inter]
      exact card_biUnion fun _ a _ b hn ↦ (hMd a b hn).mono inter_subset_left inter_subset_left
    rw [hsp _ h1 h1c, hsp _ h2 h2c, ← sum_add_distrib]
    exact (sum_le_sum hsl).trans ((card_biUnion hMd).symm.trans_le (card_le_univ _))
  have : (R.codegree S₁ : ℝ) + R.codegree S₂ ≤ Fintype.card U := by
    rw [← R.card_codegNeighbors_eq_codegree (by omega) h1c,
      ← R.card_codegNeighbors_eq_codegree (by omega) h2c]
    exact_mod_cast ht
  have : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr (by have := card_le_univ S₁; omega)
  nlinarith

/-- Two `k`-tuples with the same `k`-element image differ by a permutation of `Fin k`. -/
theorem exists_perm_of_image_eq {k : ℕ} {α : Type*} [DecidableEq α]
    {C₁ C₂ : Fin k → α} (hcard : #(univ.image C₁) = k) (heq : univ.image C₁ = univ.image C₂) :
    ∃ σ : Equiv.Perm (Fin k), C₂ = C₁ ∘ σ := by
  classical
  have hi : Function.Injective C₂ := fun i j h ↦
    (card_image_iff.mp (by rw [← heq, hcard]; simp)) (mem_univ i) (mem_univ j) h
  have hs (i) : ∃ j, C₁ j = C₂ i :=
    let ⟨j, _, hj⟩ := mem_image.mp (heq ▸ mem_image_of_mem C₂ (mem_univ i)); ⟨j, hj⟩
  exact ⟨Equiv.ofBijective (fun i ↦ (hs i).choose) (Finite.injective_iff_bijective.mp fun i j h ↦
    hi (by rw [← (hs i).choose_spec, ← (hs j).choose_spec, h])),
    funext fun i ↦ (hs i).choose_spec.symm⟩

/-- Greedy packing of vertex-disjoint `K_k(M)` copies inside a dense `ε`-regular `k`-tuple. -/
theorem exists_greedy_kpartite_packing.{u} {k M : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M)
    {ε d₀ : ℝ} (_hε : 0 < ε) (hd : 0 < d₀) (hε_le : ε ≤ d₀ / 2)
    {N_e : ℕ}
    (hErdos : ∀ {V : Type u} [DecidableEq V] (B : Fin k → Finset V) (E : Finset (Fin k → V)),
      E ⊆ Fintype.piFinset B →
      (∀ i, N_e ≤ #(B i)) →
      (d₀ / 2) * (∏ i : Fin k, (#(B i) : ℝ)) ≤ (#E : ℝ) →
      ∃ f : Fin k → Fin M → V,
        (∀ i, Function.Injective (f i)) ∧
        (∀ i j, f i j ∈ B i) ∧
        (∀ σ : Fin k → Fin M, (fun i ↦ f i (σ i)) ∈ E))
    {V : Type u} [DecidableEq V] (H : UniformHypergraph k V)
    (A : Fin k → Finset V) (hA_disj : Pairwise fun i j ↦ Disjoint (A i) (A j))
    (hA_reg : H.IsBoxRegular ε A) (hA_dens : d₀ ≤ (H.boxDensity A : ℝ))
    (hA_large : ∀ i, (N_e : ℝ) ≤ ε * (#(A i) : ℝ)) :
    ∃ (s : ℕ) (g : Fin s → Fin k → Fin M → V),
      (Function.Injective (fun p : Fin s × Fin k × Fin M ↦ g p.1 p.2.1 p.2.2)) ∧
      (∀ r i j, g r i j ∈ A i) ∧
      (∀ (r : Fin s) (σ : Fin k → Fin M), univ.image (fun i : Fin k ↦ g r i (σ i)) ∈ H.edges) ∧
      (∃ i₀ : Fin k, (#(A i₀) - s * M : ℝ) < ε * (#(A i₀) : ℝ)) := by
  classical
  let Inj {s} (g : Fin s → Fin k → Fin M → V) :=
    Function.Injective fun p : Fin s × Fin k × Fin M ↦ g p.1 p.2.1 p.2.2
  let P (s : ℕ) := ∃ g : Fin s → Fin k → Fin M → V, Inj g ∧ (∀ r i j, g r i j ∈ A i) ∧
    ∀ (r : Fin s) (σ : Fin k → Fin M), univ.image (fun i ↦ g r i (σ i)) ∈ H.edges
  have h0 : P 0 := ⟨Fin.elim0, fun p ↦ Fin.elim0 p.1, fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r⟩
  let i0 : Fin k := ⟨0, by omega⟩
  let U {s} (g : Fin s → Fin k → Fin M → V) (i : Fin k) :=
    univ.image fun p : Fin s × Fin M ↦ g p.1 i p.2
  have huc : ∀ {s} (g : Fin s → Fin k → Fin M → V), Inj g → (∀ r i j, g r i j ∈ A i) →
      ∀ i, #(U g i) = s * M ∧ U g i ⊆ A i := fun g hg hm i ↦
    ⟨by rw [card_image_of_injective _ fun ⟨a, b⟩ ⟨c, d⟩ h ↦ by
      simpa using hg (a₁ := (a, i, b)) (a₂ := (c, i, d)) h]; simp,
     fun _ h ↦ let ⟨p, _, hp⟩ := mem_image.mp h; hp ▸ hm p.1 i p.2⟩
  let s := Nat.findGreatest P #(A i0)
  have hPs : P s := Nat.findGreatest_spec (Nat.zero_le _) h0
  obtain ⟨g, hgi, hgm, hge⟩ := hPs
  refine ⟨s, g, hgi, hgm, hge, ?_⟩
  by_contra hno; push Not at hno
  let B (i : Fin k) := A i \ U g i
  have hBg : ∀ i, ε * (#(A i) : ℝ) ≤ #(B i) := fun i ↦ by
    have ⟨h1, h2⟩ := huc g hgi hgm i
    rw [card_sdiff_of_subset h2, h1, Nat.cast_sub (h1 ▸ card_le_card h2), Nat.cast_mul]; exact hno i
  have hBd : d₀ / 2 ≤ H.boxDensity B := by
    linarith [(abs_le.mp ((isBoxRegular_iff.mp hA_reg) B fun i ↦ ⟨sdiff_subset, hBg i⟩)).1]
  have hBe : (d₀ / 2) * ∏ i, (#(B i) : ℝ) ≤ #(H.boxEdges B) := by
    have h1 : (H.boxDensity B : ℝ) = #(H.boxEdges B) / ∏ i, (#(B i) : ℝ) := by
      rw [boxDensity_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, Nat.cast_prod]
    have hp : 0 < ∏ i, (#(B i) : ℝ) := lt_of_le_of_ne (prod_nonneg fun _ _ ↦ by positivity)
      fun h ↦ by rw [h1, ← h, div_zero] at hBd; linarith only [hd, hBd]
    exact (le_div_iff₀ hp).mp (h1 ▸ hBd)
  obtain ⟨fn, hfi, hfm, hfe⟩ := hErdos B (H.boxEdges B)
    (fun _ h ↦ Fintype.mem_piFinset.2 (H.mem_boxEdges.mp h).1)
    (fun i ↦ Nat.cast_le.mp ((hA_large i).trans (hBg i))) hBe
  let g' : Fin (s + 1) → Fin k → Fin M → V := Fin.snoc g fn
  have hg'm : ∀ r i j, g' r i j ∈ A i := fun r i j ↦ Fin.lastCases
    (by simpa [g'] using sdiff_subset (hfm i j)) (fun r' ↦ by simpa [g'] using hgm r' i j) r
  have hg'i : Inj g' := by
    rintro ⟨r₁, i₁, j₁⟩ ⟨r₂, i₂, j₂⟩ h; dsimp only at h
    have hi : i₁ = i₂ := by_contra fun hn ↦
      disjoint_left.mp (hA_disj hn) (hg'm r₁ i₁ j₁) (h ▸ hg'm r₂ i₂ j₂)
    subst hi; revert h
    have hnu : ∀ r j₁ j₂, fn i₁ j₁ ≠ g r i₁ j₂ := fun r j₁ j₂ h ↦
      (mem_sdiff.mp (hfm i₁ j₁)).2 (h ▸ mem_image.mpr ⟨(r, j₂), mem_univ _, rfl⟩)
    refine Fin.lastCases ?_ (fun r₁ ↦ ?_) r₁ <;> refine Fin.lastCases ?_ (fun r₂ ↦ ?_) r₂ <;>
      intro h <;> simp only [g', Fin.snoc_last, Fin.snoc_castSucc] at h
    · rw [hfi i₁ h]
    · exact (hnu _ _ _ h).elim
    · exact (hnu _ _ _ h.symm).elim
    · simpa using hgi (a₁ := (r₁, i₁, j₁)) (a₂ := (r₂, i₁, j₂)) h
  have ⟨h1, h2⟩ := huc g' hg'i hg'm i0
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self s)
    ((Nat.le_mul_of_pos_right _ hM).trans (h1 ▸ card_le_card h2))
    ⟨g', hg'i, hg'm, fun r σ ↦ Fin.lastCases
      (by simpa [g'] using (H.mem_boxEdges.mp (hfe σ)).2)
      (fun r' ↦ by simpa [g'] using hge r' σ) r⟩

end TauCeti.UniformHypergraph
