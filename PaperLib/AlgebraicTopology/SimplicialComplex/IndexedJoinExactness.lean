/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialComplex.IndexedJoinChain
public import Mathlib.Algebra.Exact.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Exactness and Kernel Dimensions of the Indexed Join Boundary Complex

Exactness of the augmented $\mathrm{GF}(2)$ simplicial boundary complex $(\partial_k)$ on
`TauCeti.indexedJoin X` when all vertex types `X i` are nonempty, together with rank-nullity,
alternating-sum, and product dimension formulas for $\ker(\partial_k)$.

All results are proved under standard Lean axioms.

## Main results

- `AlgebraicTopology.range_indexedJoinBoundary_eq_ker`,
  `AlgebraicTopology.exact_indexedJoinBoundary`: exactness
  $\mathrm{im}(\partial_{m+1}) = \ker(\partial_m)$ for all $m < n$ when every `X i` is nonempty.
- `AlgebraicTopology.finrank_indexedJoinChain_eq_finrank_ker_add_range`,
  `AlgebraicTopology.finrank_ker_indexedJoinBoundary`: rank-nullity decomposition and alternating
  dimension formula $\dim_{\mathrm{GF}(2)} \ker(\partial_k) =
  \sum_{i=0}^k (-1)^{k-i} \dim_{\mathrm{GF}(2)} C_i(X)$ for $k \le n$.
- `AlgebraicTopology.finrank_ker_indexedJoinBoundary_top`,
  `AlgebraicTopology.finrank_indexedJoinChain_sub_finrank_ker`: top kernel dimension
  $\dim_{\mathrm{GF}(2)} \ker(\partial_n) = \prod_{i \in \mathrm{Fin}\,n} (|X_i| - 1)$ and
  codimension $\dim_{\mathrm{GF}(2)} C_n(X) - \dim_{\mathrm{GF}(2)} \ker(\partial_n) =
  \prod_{i \in \mathrm{Fin}\,n} |X_i| - \prod_{i \in \mathrm{Fin}\,n} (|X_i| - 1)$.
- `AlgebraicTopology.range_indexedJoinBoundary_top_succ_ne_ker`,
  `AlgebraicTopology.finrank_ker_indexedJoinBoundary_top_finTwo_finThree`: sharpness of $m < n$
  when $|X_i| > 1$ and concrete evaluation on $\mathrm{Fin}\,2 \to \mathrm{Fin}\,3$.

## References

- Jiří Matoušek, *Using the Borsuk–Ulam Theorem*, Springer, 2008,
  `doi:10.1007/978-3-540-76649-0`.
- Dmitry N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2007,
  `doi:10.1007/978-3-540-71962-5`.
- Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002,
  ISBN `0-521-79540-0`.
* Peter Frankl, Janos Pach, *On well-connected sets of strings*, arXiv:2102.10704 (2021) (source
  licensed under CC BY 4.0).
-/

public section

namespace AlgebraicTopology

section ExactnessHelpers

private abbrev initTypes {n : ℕ} (X : Fin (n + 1) → Type*) : Fin n → Type _ :=
  fun i ↦ X i.castSucc

private def liftVertex {n : ℕ} {X : Fin (n + 1) → Type*} :
    (Σ i : Fin n, initTypes X i) ↪ (Σ j : Fin (n + 1), X j) where
  toFun v := ⟨v.1.castSucc, v.2⟩
  inj' := by
    rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ h
    obtain ⟨hi, hx⟩ := Sigma.mk.inj h
    obtain rfl : i₁ = i₂ := Fin.castSucc_injective n hi
    exact congrArg (Sigma.mk i₁) (eq_of_heq hx)

private def unliftOption {n : ℕ} {X : Fin (n + 1) → Type*} :
    (Σ j : Fin (n + 1), X j) → Option (Σ i : Fin n, initTypes X i)
  | ⟨j, x⟩ =>
    Fin.lastCases (motive := fun j ↦ X j → Option (Σ i : Fin n, initTypes X i))
      (fun _ ↦ none) (fun i x ↦ some ⟨i, x⟩) j x

private lemma unliftOption_eq_some_iff {n : ℕ} {X : Fin (n + 1) → Type*}
    {v : Σ j : Fin (n + 1), X j} {w : Σ i : Fin n, initTypes X i} :
    unliftOption v = some w ↔ v = liftVertex w := by
  rcases v with ⟨j, x⟩; rcases w with ⟨i, y⟩
  cases j using Fin.lastCases with
  | last =>
    rw [unliftOption, Fin.lastCases_last]
    exact ⟨by rintro ⟨⟩, fun h ↦ absurd (Sigma.mk.inj h).1.symm (Fin.castSucc_ne_last i)⟩
  | cast k =>
    rw [unliftOption, Fin.lastCases_castSucc]
    change some (⟨k, x⟩ : Σ j : Fin n, initTypes X j) = some ⟨i, y⟩ ↔
      (⟨k.castSucc, x⟩ : Σ j : Fin (n + 1), X j) = ⟨i.castSucc, y⟩
    simp only [Option.some.injEq, Sigma.mk.injEq, Fin.castSucc_inj]

private lemma unliftOption_inj {n : ℕ} {X : Fin (n + 1) → Type*}
    (v₁ v₂ : Σ j : Fin (n + 1), X j) (w : Σ i : Fin n, initTypes X i)
    (h₁ : w ∈ unliftOption v₁) (h₂ : w ∈ unliftOption v₂) : v₁ = v₂ := by
  rw [Option.mem_def, unliftOption_eq_some_iff] at h₁ h₂
  exact h₁.trans h₂.symm

private def baseFinset {n : ℕ} {X : Fin (n + 1) → Type*}
    (s : Finset (Σ j : Fin (n + 1), X j)) : Finset (Σ i : Fin n, initTypes X i) :=
  s.filterMap unliftOption unliftOption_inj

private lemma mem_baseFinset_iff {n : ℕ} {X : Fin (n + 1) → Type*}
    {s : Finset (Σ j : Fin (n + 1), X j)} {w : Σ i : Fin n, initTypes X i} :
    w ∈ baseFinset s ↔ liftVertex w ∈ s := by
  simp [baseFinset, unliftOption_eq_some_iff]

private lemma injOn_baseFinset {n : ℕ} {X : Fin (n + 1) → Type*} {k : ℕ}
    (A : IndexedJoinSimplex X k) :
    baseFinset A.val = ∅ ∨ baseFinset A.val ∈ TauCeti.indexedJoin (initTypes X) := by
  refine mem_indexedJoin_or_eq_empty_iff.mpr fun v hv w hw hfst ↦ ?_
  rw [Finset.mem_coe, mem_baseFinset_iff] at hv hw
  exact liftVertex.injective (A.injOn_fst hv hw (congrArg Fin.castSucc hfst))

private def inclSimplex {n : ℕ} {X : Fin (n + 1) → Type*} {k : ℕ}
    (A' : IndexedJoinSimplex (initTypes X) k) : IndexedJoinSimplex X k :=
  ⟨A'.val.map liftVertex,
    by rw [Finset.card_map, A'.card_val],
    mem_indexedJoin_or_eq_empty_iff.mpr fun v hv w hw hfst ↦ by
      simp only [Finset.mem_coe, Finset.mem_map] at hv hw
      obtain ⟨v', hv', rfl⟩ := hv; obtain ⟨w', hw', rfl⟩ := hw
      exact congrArg liftVertex (A'.injOn_fst hv' hw' (Fin.castSucc_injective n hfst))⟩

private lemma fst_ne_last_of_mem_inclSimplex {n : ℕ} {X : Fin (n + 1) → Type*} {k : ℕ}
    {A' : IndexedJoinSimplex (initTypes X) k} {v : Σ j : Fin (n + 1), X j}
    (hv : v ∈ (inclSimplex A').val) : v.1 ≠ Fin.last n := by
  obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hv
  exact Fin.castSucc_ne_last w.1

private lemma inclSimplex_injective {n : ℕ} {X : Fin (n + 1) → Type*} {k : ℕ} :
    Function.Injective (inclSimplex (X := X) (k := k)) :=
  fun _ _ h ↦ IndexedJoinSimplex.ext (Finset.map_injective liftVertex (congrArg Subtype.val h))

private lemma inclSimplex_subset_inclSimplex_iff {n : ℕ} {X : Fin (n + 1) → Type*} {k m : ℕ}
    {B' : IndexedJoinSimplex (initTypes X) k} {A' : IndexedJoinSimplex (initTypes X) m} :
    (inclSimplex B').val ⊆ (inclSimplex A').val ↔ B'.val ⊆ A'.val :=
  Finset.map_subset_map

private def coneSimplex {n : ℕ} {X : Fin (n + 1) → Type*} {k : ℕ}
    (a : X (Fin.last n)) (B' : IndexedJoinSimplex (initTypes X) k) :
    IndexedJoinSimplex X (k + 1) :=
  (inclSimplex B').cons (Fin.last n) a (fun _ hv ↦ fst_ne_last_of_mem_inclSimplex hv)

private lemma mem_coneSimplex_iff {n : ℕ} {X : Fin (n + 1) → Type*} {k : ℕ}
    {a : X (Fin.last n)} {B' : IndexedJoinSimplex (initTypes X) k}
    {v : Σ j : Fin (n + 1), X j} :
    v ∈ (coneSimplex a B').val ↔ v = ⟨Fin.last n, a⟩ ∨ v ∈ (inclSimplex B').val :=
  IndexedJoinSimplex.mem_cons_iff

private lemma eq_of_mem_coneSimplex_last {n : ℕ} {X : Fin (n + 1) → Type*} {k : ℕ}
    {a b : X (Fin.last n)} {B' : IndexedJoinSimplex (initTypes X) k}
    (h : (⟨Fin.last n, a⟩ : Σ j : Fin (n + 1), X j) ∈ (coneSimplex b B').val) : a = b := by
  rcases mem_coneSimplex_iff.mp h with hmk | hincl
  · exact eq_of_heq (Sigma.mk.inj hmk).2
  · exact absurd rfl (fst_ne_last_of_mem_inclSimplex hincl)

private lemma mem_incl_of_mem_cone {n : ℕ} {X : Fin (n + 1) → Type*} {k : ℕ}
    {a : X (Fin.last n)} {B' : IndexedJoinSimplex (initTypes X) k}
    {v : Σ j : Fin (n + 1), X j} (hv : v ∈ (coneSimplex a B').val) (hlast : v.1 ≠ Fin.last n) :
    v ∈ (inclSimplex B').val := by
  rcases mem_coneSimplex_iff.mp hv with rfl | hv'
  · exact absurd rfl hlast
  · exact hv'

private lemma inclSimplex_ne_coneSimplex {n : ℕ} {X : Fin (n + 1) → Type*} {k : ℕ}
    (A' : IndexedJoinSimplex (initTypes X) (k + 1)) (a : X (Fin.last n))
    (B' : IndexedJoinSimplex (initTypes X) k) : inclSimplex A' ≠ coneSimplex a B' := fun heq ↦
  fst_ne_last_of_mem_inclSimplex
    (heq ▸ mem_coneSimplex_iff.mpr (Or.inl rfl) :
      (⟨Fin.last n, a⟩ : Σ j : Fin (n + 1), X j) ∈ (inclSimplex A').val) rfl

private lemma coneSimplex_inj {n : ℕ} {X : Fin (n + 1) → Type*} {k : ℕ}
    {a₁ a₂ : X (Fin.last n)} {B₁ B₂ : IndexedJoinSimplex (initTypes X) k}
    (h : coneSimplex a₁ B₁ = coneSimplex a₂ B₂) : a₁ = a₂ ∧ B₁ = B₂ := by
  obtain rfl : a₁ = a₂ :=
    eq_of_mem_coneSimplex_last (h ▸ mem_coneSimplex_iff.mpr (Or.inl rfl))
  refine ⟨rfl, inclSimplex_injective (IndexedJoinSimplex.ext (Finset.eq_of_subset_of_card_le
    (fun v hv ↦ mem_incl_of_mem_cone (h ▸ mem_coneSimplex_iff.mpr (Or.inr hv))
      (fst_ne_last_of_mem_inclSimplex hv))
    (by simp [(inclSimplex B₁).card_val, (inclSimplex B₂).card_val])))⟩

private lemma inclSimplex_subset_coneSimplex_iff {n : ℕ} {X : Fin (n + 1) → Type*} {k : ℕ}
    {a : X (Fin.last n)} {B' W' : IndexedJoinSimplex (initTypes X) k} :
    (inclSimplex B').val ⊆ (coneSimplex a W').val ↔ B' = W' := by
  refine ⟨fun hsub ↦ IndexedJoinSimplex.ext (Finset.eq_of_subset_of_card_le
    (inclSimplex_subset_inclSimplex_iff.mp fun v hv ↦
      mem_incl_of_mem_cone (hsub hv) (fst_ne_last_of_mem_inclSimplex hv))
    (by rw [B'.card_val, W'.card_val])), ?_⟩
  rintro rfl v hv
  exact mem_coneSimplex_iff.mpr (Or.inr hv)

private lemma coneSimplex_subset_coneSimplex_iff {n : ℕ} {X : Fin (n + 1) → Type*} {r : ℕ}
    {a b : X (Fin.last n)} {C' : IndexedJoinSimplex (initTypes X) r}
    {W' : IndexedJoinSimplex (initTypes X) (r + 1)} :
    (coneSimplex b C').val ⊆ (coneSimplex a W').val ↔ b = a ∧ C'.val ⊆ W'.val := by
  refine ⟨fun hsub ↦ ⟨eq_of_mem_coneSimplex_last (hsub (mem_coneSimplex_iff.mpr (Or.inl rfl))),
    inclSimplex_subset_inclSimplex_iff.mp fun v hv ↦
      mem_incl_of_mem_cone (hsub (mem_coneSimplex_iff.mpr (Or.inr hv)))
        (fst_ne_last_of_mem_inclSimplex hv)⟩, ?_⟩
  rintro ⟨rfl, hCW⟩ v hv
  rcases mem_coneSimplex_iff.mp hv with rfl | hv'
  · exact mem_coneSimplex_iff.mpr (Or.inl rfl)
  · exact mem_coneSimplex_iff.mpr (Or.inr (inclSimplex_subset_inclSimplex_iff.mpr hCW hv'))

private lemma exists_inclSimplex_of_forall_fst_ne_last {n : ℕ} {X : Fin (n + 1) → Type*} {k : ℕ}
    (A : IndexedJoinSimplex X k) (h : ∀ v ∈ A.val, v.1 ≠ Fin.last n) :
    ∃ A' : IndexedJoinSimplex (initTypes X) k, A = inclSimplex A' := by
  have hmap : (baseFinset A.val).map liftVertex = A.val := by
    ext ⟨j, x⟩
    simp only [Finset.mem_map, mem_baseFinset_iff]
    cases j using Fin.lastCases with
    | last =>
      exact ⟨fun ⟨w, _, hw⟩ ↦ absurd (Sigma.mk.inj hw).1 (Fin.castSucc_ne_last w.1),
        fun hmem ↦ absurd rfl (h ⟨Fin.last n, x⟩ hmem)⟩
    | cast i =>
      exact ⟨fun ⟨_, hw, heq⟩ ↦ heq ▸ hw, fun hmem ↦ ⟨⟨i, x⟩, hmem, rfl⟩⟩
  refine ⟨⟨baseFinset A.val, ?_, injOn_baseFinset A⟩, IndexedJoinSimplex.ext hmap.symm⟩
  rw [← Finset.card_map liftVertex, hmap, A.card_val]

private noncomputable def simplexDecompEquiv {n : ℕ} (X : Fin (n + 1) → Type*) (k : ℕ) :
    (IndexedJoinSimplex (initTypes X) (k + 1) ⊕
        (X (Fin.last n) × IndexedJoinSimplex (initTypes X) k)) ≃
      IndexedJoinSimplex X (k + 1) := by
  classical
  refine Equiv.ofBijective (Sum.elim inclSimplex fun p ↦ coneSimplex p.1 p.2) ⟨?_, ?_⟩
  · rintro (A₁ | ⟨a₁, B₁⟩) (A₂ | ⟨a₂, B₂⟩) heq
    · exact congrArg Sum.inl (inclSimplex_injective heq)
    · exact absurd heq (inclSimplex_ne_coneSimplex A₁ a₂ B₂)
    · exact absurd heq.symm (inclSimplex_ne_coneSimplex A₂ a₁ B₁)
    · obtain ⟨rfl, rfl⟩ := coneSimplex_inj heq
      rfl
  · intro A
    by_cases hex : ∃ v ∈ A.val, v.1 = Fin.last n
    · obtain ⟨⟨j, a⟩, hmem, hj⟩ := hex
      cases j using Fin.lastCases with
      | cast i => exact absurd hj (Fin.castSucc_ne_last i)
      | last =>
        have herase : (baseFinset A.val).map liftVertex = A.val.erase ⟨Fin.last n, a⟩ := by
          ext ⟨j', x⟩
          simp only [Finset.mem_map, mem_baseFinset_iff, Finset.mem_erase, ne_eq]
          cases j' using Fin.lastCases with
          | last =>
            exact ⟨fun ⟨w, _, hw⟩ ↦ absurd (Sigma.mk.inj hw).1 (Fin.castSucc_ne_last w.1),
              fun ⟨hne, hx_mem⟩ ↦ absurd (A.eq_of_fst_eq hx_mem hmem rfl) hne⟩
          | cast i =>
            exact ⟨fun ⟨_, hw, heq⟩ ↦ ⟨fun hmk ↦ Fin.castSucc_ne_last i (Sigma.mk.inj hmk).1,
                heq ▸ hw⟩,
              fun ⟨_, hx_mem⟩ ↦ ⟨⟨i, x⟩, hx_mem, rfl⟩⟩
        have hcard : (baseFinset A.val).card = k := by
          have hc := congrArg Finset.card herase
          rw [Finset.card_map, Finset.card_erase_of_mem hmem, A.card_val] at hc
          omega
        let B' : IndexedJoinSimplex (initTypes X) k :=
          ⟨baseFinset A.val, hcard, injOn_baseFinset A⟩
        refine ⟨Sum.inr (a, B'), IndexedJoinSimplex.ext ?_⟩
        ext v
        change v ∈ (coneSimplex a B').val ↔ v ∈ A.val
        rw [mem_coneSimplex_iff]
        change v = ⟨Fin.last n, a⟩ ∨ v ∈ (baseFinset A.val).map liftVertex ↔ v ∈ A.val
        rw [herase, Finset.mem_erase]
        by_cases hva : v = ⟨Fin.last n, a⟩
        · subst hva; exact ⟨fun _ ↦ hmem, fun _ ↦ Or.inl rfl⟩
        · exact ⟨fun h ↦ (h.resolve_left hva).2, fun hv ↦ Or.inr ⟨hva, hv⟩⟩
    · push Not at hex
      obtain ⟨A', rfl⟩ := exists_inclSimplex_of_forall_fst_ne_last A hex
      exact ⟨Sum.inl A', rfl⟩

private lemma simplexDecompEquiv_inl {n : ℕ} (X : Fin (n + 1) → Type*) (k : ℕ)
    (A' : IndexedJoinSimplex (initTypes X) (k + 1)) :
    simplexDecompEquiv X k (Sum.inl A') = inclSimplex A' :=
  Equiv.ofBijective_apply _ _ (Sum.inl A')

private lemma simplexDecompEquiv_inr {n : ℕ} (X : Fin (n + 1) → Type*) (k : ℕ)
    (a : X (Fin.last n)) (B' : IndexedJoinSimplex (initTypes X) k) :
    simplexDecompEquiv X k (Sum.inr (a, B')) = coneSimplex a B' :=
  Equiv.ofBijective_apply _ _ (Sum.inr (a, B'))

private lemma simplexDecompEquiv_symm_inl {n : ℕ} (X : Fin (n + 1) → Type*) (k : ℕ)
    (A' : IndexedJoinSimplex (initTypes X) (k + 1)) :
    (simplexDecompEquiv X k).symm (inclSimplex A') = Sum.inl A' :=
  (simplexDecompEquiv X k).symm_apply_eq.mpr (simplexDecompEquiv_inl X k A').symm

private lemma simplexDecompEquiv_symm_inr {n : ℕ} (X : Fin (n + 1) → Type*) (k : ℕ)
    (a : X (Fin.last n)) (B' : IndexedJoinSimplex (initTypes X) k) :
    (simplexDecompEquiv X k).symm (coneSimplex a B') = Sum.inr (a, B') :=
  (simplexDecompEquiv X k).symm_apply_eq.mpr (simplexDecompEquiv_inr X k a B').symm

private noncomputable def inclChain {n : ℕ} {X : Fin (n + 1) → Type*} {k : ℕ} :
    IndexedJoinChain (initTypes X) k →ₗ[ZMod 2] IndexedJoinChain X k :=
  liftIndexedJoinChain fun A' ↦ indexedJoinBasisVec (inclSimplex A')

private lemma inclChain_basisVec {n : ℕ} {X : Fin (n + 1) → Type*} {k : ℕ}
    (A' : IndexedJoinSimplex (initTypes X) k) :
    inclChain (indexedJoinBasisVec A') = indexedJoinBasisVec (inclSimplex A') :=
  liftIndexedJoinChain_basisVec _ A'

private lemma inclChain_apply_inclSimplex {n : ℕ} {X : Fin (n + 1) → Type*} {k : ℕ}
    (u : IndexedJoinChain (initTypes X) k) (B' : IndexedJoinSimplex (initTypes X) k) :
    inclChain u (inclSimplex B') = u B' := by
  suffices (FunLike.evalLinearMap (ZMod 2) _ (inclSimplex B')).comp inclChain =
      FunLike.evalLinearMap (ZMod 2) (IndexedJoinChain (initTypes X) k) B' from
    LinearMap.congr_fun this u
  refine indexedJoinChain_hom_ext fun A' ↦ ?_
  simp only [LinearMap.comp_apply, inclChain_basisVec, FunLike.evalLinearMap_apply]
  by_cases h : A' = B'
  · subst h; rw [indexedJoinBasisVec_apply_self, indexedJoinBasisVec_apply_self]
  · rw [indexedJoinBasisVec_apply_of_ne (inclSimplex_injective.ne h),
      indexedJoinBasisVec_apply_of_ne h]

private lemma inclChain_apply_of_notMem_range {n : ℕ} {X : Fin (n + 1) → Type*} {k : ℕ}
    (u : IndexedJoinChain (initTypes X) k) {B : IndexedJoinSimplex X k}
    (hB : ∀ B' : IndexedJoinSimplex (initTypes X) k, inclSimplex B' ≠ B) :
    inclChain u B = 0 := by
  suffices (FunLike.evalLinearMap (ZMod 2) _ B).comp inclChain = 0 from LinearMap.congr_fun this u
  refine indexedJoinChain_hom_ext fun A' ↦ ?_
  simp only [LinearMap.comp_apply, inclChain_basisVec, FunLike.evalLinearMap_apply,
    LinearMap.zero_apply]
  exact indexedJoinBasisVec_apply_of_ne (hB A')

private lemma inclChain_injective {n : ℕ} {X : Fin (n + 1) → Type*} {k : ℕ} :
    Function.Injective (inclChain (X := X) (k := k)) := fun u₁ u₂ h ↦ Finsupp.ext fun B' ↦ by
  rw [← inclChain_apply_inclSimplex u₁ B', h, inclChain_apply_inclSimplex u₂ B']

private noncomputable def coneLast {n : ℕ} {X : Fin (n + 1) → Type*} {k : ℕ}
    (a : X (Fin.last n)) :
    IndexedJoinChain (initTypes X) k →ₗ[ZMod 2] IndexedJoinChain X (k + 1) :=
  liftIndexedJoinChain fun B' ↦ indexedJoinBasisVec (coneSimplex a B')

private lemma coneLast_basisVec {n : ℕ} {X : Fin (n + 1) → Type*} {k : ℕ}
    (a : X (Fin.last n)) (B' : IndexedJoinSimplex (initTypes X) k) :
    coneLast a (indexedJoinBasisVec B') = indexedJoinBasisVec (coneSimplex a B') :=
  liftIndexedJoinChain_basisVec _ B'

private lemma coneLast_apply_inclSimplex {n : ℕ} {X : Fin (n + 1) → Type*} {k : ℕ}
    (a : X (Fin.last n)) (u : IndexedJoinChain (initTypes X) k)
    (B' : IndexedJoinSimplex (initTypes X) (k + 1)) :
    coneLast a u (inclSimplex B') = 0 := by
  suffices (FunLike.evalLinearMap (ZMod 2) _ (inclSimplex B')).comp (coneLast a) = 0 from
    LinearMap.congr_fun this u
  refine indexedJoinChain_hom_ext fun C' ↦ ?_
  simp only [LinearMap.comp_apply, coneLast_basisVec, FunLike.evalLinearMap_apply,
    LinearMap.zero_apply]
  exact indexedJoinBasisVec_apply_of_ne (inclSimplex_ne_coneSimplex B' a C').symm

private lemma coneLast_apply_coneSimplex_same {n : ℕ} {X : Fin (n + 1) → Type*} {k : ℕ}
    (a : X (Fin.last n)) (u : IndexedJoinChain (initTypes X) k)
    (C' : IndexedJoinSimplex (initTypes X) k) :
    coneLast a u (coneSimplex a C') = u C' := by
  suffices (FunLike.evalLinearMap (ZMod 2) _ (coneSimplex a C')).comp (coneLast a) =
      FunLike.evalLinearMap (ZMod 2) (IndexedJoinChain (initTypes X) k) C' from
    LinearMap.congr_fun this u
  refine indexedJoinChain_hom_ext fun D' ↦ ?_
  simp only [LinearMap.comp_apply, coneLast_basisVec, FunLike.evalLinearMap_apply]
  by_cases h : D' = C'
  · subst h; rw [indexedJoinBasisVec_apply_self, indexedJoinBasisVec_apply_self]
  · rw [indexedJoinBasisVec_apply_of_ne (fun hc ↦ h (coneSimplex_inj hc).2),
      indexedJoinBasisVec_apply_of_ne h]

private lemma coneLast_apply_coneSimplex_of_ne {n : ℕ} {X : Fin (n + 1) → Type*} {k : ℕ}
    {a b : X (Fin.last n)} (hab : a ≠ b) (u : IndexedJoinChain (initTypes X) k)
    (C' : IndexedJoinSimplex (initTypes X) k) :
    coneLast a u (coneSimplex b C') = 0 := by
  suffices (FunLike.evalLinearMap (ZMod 2) _ (coneSimplex b C')).comp (coneLast a) = 0 from
    LinearMap.congr_fun this u
  refine indexedJoinChain_hom_ext fun D' ↦ ?_
  simp only [LinearMap.comp_apply, coneLast_basisVec, FunLike.evalLinearMap_apply,
    LinearMap.zero_apply]
  exact indexedJoinBasisVec_apply_of_ne fun hc ↦ hab (coneSimplex_inj hc).1

private noncomputable def coeffNoLast {n : ℕ} {X : Fin (n + 1) → Type*} {k : ℕ} :
    IndexedJoinChain X (k + 1) →ₗ[ZMod 2] IndexedJoinChain (initTypes X) (k + 1) :=
  liftIndexedJoinChain fun A ↦
    match (simplexDecompEquiv X k).symm A with
    | Sum.inl A' => indexedJoinBasisVec A'
    | Sum.inr _ => 0

private noncomputable def coeffAtLast {n : ℕ} {X : Fin (n + 1) → Type*} {k : ℕ} :
    IndexedJoinChain X (k + 1) →ₗ[ZMod 2] (X (Fin.last n) →₀ IndexedJoinChain (initTypes X) k) :=
  liftIndexedJoinChain fun A ↦
    match (simplexDecompEquiv X k).symm A with
    | Sum.inl _ => 0
    | Sum.inr p => Finsupp.single p.1 (indexedJoinBasisVec p.2)

private lemma inclChain_coeffNoLast_add_lsum_coeffAtLast {n : ℕ} {X : Fin (n + 1) → Type*}
    {k : ℕ} (z : IndexedJoinChain X (k + 1)) :
    inclChain (coeffNoLast z) +
        Finsupp.lsum (ZMod 2) (fun a ↦ coneLast (X := X) a) (coeffAtLast z) = z := by
  suffices
      inclChain.comp coeffNoLast +
          (Finsupp.lsum (ZMod 2) (fun a ↦ coneLast (X := X) a)).comp coeffAtLast =
        LinearMap.id from LinearMap.congr_fun this z
  refine indexedJoinChain_hom_ext fun A ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, coeffNoLast,
    coeffAtLast, liftIndexedJoinChain_basisVec]
  rcases h : (simplexDecompEquiv X k).symm A with A' | ⟨a, B'⟩
  · have hA : inclSimplex A' = A :=
      (((simplexDecompEquiv X k).symm_apply_eq.mp h).trans (simplexDecompEquiv_inl X k A')).symm
    rw [inclChain_basisVec, hA, map_zero, add_zero]
  · have hA : coneSimplex a B' = A :=
      (((simplexDecompEquiv X k).symm_apply_eq.mp h).trans
        (simplexDecompEquiv_inr X k a B')).symm
    rw [map_zero, zero_add, Finsupp.lsum_single, coneLast_basisVec, hA]

private lemma coeffAtLast_inclChain {n : ℕ} {X : Fin (n + 1) → Type*} {k : ℕ}
    (u : IndexedJoinChain (initTypes X) (k + 1)) : coeffAtLast (inclChain u) = 0 := by
  suffices (coeffAtLast (X := X)).comp inclChain = 0 from LinearMap.congr_fun this u
  refine indexedJoinChain_hom_ext fun A' ↦ ?_
  simp only [LinearMap.comp_apply, inclChain_basisVec, coeffAtLast, liftIndexedJoinChain_basisVec,
    LinearMap.zero_apply]
  rw [simplexDecompEquiv_symm_inl]

private lemma coeffAtLast_coneLast {n : ℕ} {X : Fin (n + 1) → Type*} {k : ℕ}
    (a : X (Fin.last n)) (w : IndexedJoinChain (initTypes X) k) :
    coeffAtLast (coneLast a w) = Finsupp.single a w := by
  change coeffAtLast (coneLast a w) = Finsupp.lsingle (R := ZMod 2) a w
  suffices (coeffAtLast (X := X)).comp (coneLast a) = Finsupp.lsingle (R := ZMod 2) a from
    LinearMap.congr_fun this w
  refine indexedJoinChain_hom_ext fun B' ↦ ?_
  simp only [LinearMap.comp_apply, coneLast_basisVec, coeffAtLast, liftIndexedJoinChain_basisVec,
    Finsupp.lsingle_apply]
  rw [simplexDecompEquiv_symm_inr]

private lemma indexedJoinBoundary_succ_inclChain {n : ℕ} {X : Fin (n + 1) → Type*} {k : ℕ}
    (u : IndexedJoinChain (initTypes X) (k + 1)) :
    indexedJoinBoundary X (k + 1) (inclChain u) =
      inclChain (indexedJoinBoundary (initTypes X) (k + 1) u) := by
  suffices (indexedJoinBoundary X (k + 1)).comp inclChain =
      inclChain.comp (indexedJoinBoundary (initTypes X) (k + 1)) from LinearMap.congr_fun this u
  refine indexedJoinChain_hom_ext fun A' ↦ Finsupp.ext fun B ↦ ?_
  simp only [LinearMap.comp_apply, inclChain_basisVec]
  by_cases hex : ∃ B' : IndexedJoinSimplex (initTypes X) k, B = inclSimplex B'
  · obtain ⟨B', rfl⟩ := hex
    rw [inclChain_apply_inclSimplex]
    by_cases hsub : B'.val ⊆ A'.val
    · rw [indexedJoinBoundary_succ_basisVec_apply_of_subset
        (inclSimplex_subset_inclSimplex_iff.mpr hsub),
        indexedJoinBoundary_succ_basisVec_apply_of_subset hsub]
    · rw [indexedJoinBoundary_succ_basisVec_apply_of_not_subset
        (mt inclSimplex_subset_inclSimplex_iff.mp hsub),
        indexedJoinBoundary_succ_basisVec_apply_of_not_subset hsub]
  · have hnot_sub : ¬ B.val ⊆ (inclSimplex A').val := fun hsub ↦
      hex (exists_inclSimplex_of_forall_fst_ne_last B
        fun v hv ↦ fst_ne_last_of_mem_inclSimplex (hsub hv))
    rw [indexedJoinBoundary_succ_basisVec_apply_of_not_subset hnot_sub,
      inclChain_apply_of_notMem_range _ fun B' hB' ↦ hex ⟨B', hB'.symm⟩]

private lemma indexedJoinBoundary_one_coneLast {n : ℕ} {X : Fin (n + 1) → Type*}
    (a : X (Fin.last n)) (u : IndexedJoinChain (initTypes X) 0) :
    indexedJoinBoundary X 1 (coneLast a u) = inclChain u := by
  suffices (indexedJoinBoundary X 1).comp (coneLast a) = inclChain from
    LinearMap.congr_fun this u
  refine indexedJoinChain_hom_ext fun A' ↦ Finsupp.ext fun B ↦ ?_
  simp only [LinearMap.comp_apply, coneLast_basisVec, inclChain_basisVec]
  rw [Unique.eq_default B, Unique.eq_default (inclSimplex A'), indexedJoinBasisVec_apply_self]
  exact indexedJoinBoundary_succ_basisVec_apply_of_subset (by simp)

private lemma indexedJoinBoundary_succ_succ_coneLast {n : ℕ} {X : Fin (n + 1) → Type*} {r : ℕ}
    (a : X (Fin.last n)) (w : IndexedJoinChain (initTypes X) (r + 1)) :
    indexedJoinBoundary X (r + 2) (coneLast a w) =
      inclChain w + coneLast a (indexedJoinBoundary (initTypes X) (r + 1) w) := by
  suffices (indexedJoinBoundary X (r + 2)).comp (coneLast a) =
      inclChain + (coneLast a).comp (indexedJoinBoundary (initTypes X) (r + 1)) from
    LinearMap.congr_fun this w
  refine indexedJoinChain_hom_ext fun W' ↦ Finsupp.ext fun B ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.add_apply, FunLike.coe_add, Pi.add_apply,
    coneLast_basisVec]
  obtain ⟨B₀ | ⟨b, C'⟩, rfl⟩ := (simplexDecompEquiv X r).surjective B
  · change indexedJoinBoundary X (r + 2) (indexedJoinBasisVec (coneSimplex a W'))
        (inclSimplex B₀) =
      inclChain (indexedJoinBasisVec W') (inclSimplex B₀) +
        coneLast a (indexedJoinBoundary (initTypes X) (r + 1) (indexedJoinBasisVec W'))
          (inclSimplex B₀)
    rw [inclChain_apply_inclSimplex, coneLast_apply_inclSimplex, add_zero]
    by_cases hBW : B₀ = W'
    · subst hBW
      rw [indexedJoinBoundary_succ_basisVec_apply_of_subset
        (inclSimplex_subset_coneSimplex_iff.mpr rfl), indexedJoinBasisVec_apply_self]
    · rw [indexedJoinBoundary_succ_basisVec_apply_of_not_subset
        (mt inclSimplex_subset_coneSimplex_iff.mp hBW),
        indexedJoinBasisVec_apply_of_ne (Ne.symm hBW)]
  · change indexedJoinBoundary X (r + 2) (indexedJoinBasisVec (coneSimplex a W'))
        (coneSimplex b C') =
      inclChain (indexedJoinBasisVec W') (coneSimplex b C') +
        coneLast a (indexedJoinBoundary (initTypes X) (r + 1) (indexedJoinBasisVec W'))
          (coneSimplex b C')
    rw [inclChain_apply_of_notMem_range _ (fun A' ↦ inclSimplex_ne_coneSimplex A' b C'), zero_add]
    by_cases hba : b = a
    · subst hba
      rw [coneLast_apply_coneSimplex_same]
      by_cases hCW : C'.val ⊆ W'.val
      · rw [indexedJoinBoundary_succ_basisVec_apply_of_subset
          (coneSimplex_subset_coneSimplex_iff.mpr ⟨rfl, hCW⟩),
          indexedJoinBoundary_succ_basisVec_apply_of_subset hCW]
      · rw [indexedJoinBoundary_succ_basisVec_apply_of_not_subset
          (fun h ↦ hCW (coneSimplex_subset_coneSimplex_iff.mp h).2),
          indexedJoinBoundary_succ_basisVec_apply_of_not_subset hCW]
    · rw [coneLast_apply_coneSimplex_of_ne (Ne.symm hba)]
      exact indexedJoinBoundary_succ_basisVec_apply_of_not_subset
        (fun h ↦ hba (coneSimplex_subset_coneSimplex_iff.mp h).1)

private lemma zmod2_smul_add_self {M : Type*} [AddCommMonoid M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  rw [← one_smul (ZMod 2) x, ← add_smul, show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]

private lemma surjective_indexedJoinBoundary_one {n : ℕ} (X : Fin (n + 1) → Type*)
    [Nonempty (X 0)] : Function.Surjective (indexedJoinBoundary X 1) := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty (X 0))
  let A₁ : IndexedJoinSimplex X 1 := IndexedJoinSimplex.cons default 0 x₀ (by simp)
  have hbd₁ : indexedJoinBoundary X 1 (indexedJoinBasisVec A₁) = indexedJoinBasisVec default := by
    refine Finsupp.ext fun B ↦ ?_
    rw [Unique.eq_default B, indexedJoinBasisVec_apply_self]
    exact indexedJoinBoundary_succ_basisVec_apply_of_subset (by simp)
  intro z
  refine ⟨z default • indexedJoinBasisVec A₁, Finsupp.ext fun B ↦ ?_⟩
  rw [map_smul, hbd₁, Unique.eq_default B, smul_apply, smul_eq_mul,
    indexedJoinBasisVec_apply_self, mul_one]

private lemma ker_decomp_of_mem_ker {n ℓ : ℕ} {X : Fin (n + 1) → Type*}
    {z : IndexedJoinChain X (ℓ + 1)} (hz : indexedJoinBoundary X (ℓ + 1) z = 0) :
    (∀ a : X (Fin.last n),
        coeffAtLast z a ∈ LinearMap.ker (indexedJoinBoundary (initTypes X) ℓ)) ∧
      indexedJoinBoundary (initTypes X) (ℓ + 1) (coeffNoLast z) +
        ∑ a ∈ (coeffAtLast z).support, coeffAtLast z a = 0 := by
  classical
  let z₀ : IndexedJoinChain (initTypes X) (ℓ + 1) := coeffNoLast z
  let u : X (Fin.last n) →₀ IndexedJoinChain (initTypes X) ℓ := coeffAtLast z
  have hz_decomp : inclChain z₀ + ∑ a ∈ u.support, coneLast a (u a) = z := by
    simpa [z₀, u, Finsupp.lsum_apply, Finsupp.sum] using
      inclChain_coeffNoLast_add_lsum_coeffAtLast z
  rcases ℓ with _ | r
  · refine ⟨fun a ↦ by simp, inclChain_injective (X := X) ?_⟩
    rw [map_zero, map_add, map_sum, ← indexedJoinBoundary_succ_inclChain]
    have hcone : ∑ a ∈ u.support, inclChain (X := X) (u a) =
        ∑ a ∈ u.support, indexedJoinBoundary X 1 (coneLast a (u a)) :=
      Finset.sum_congr rfl fun a _ ↦ (indexedJoinBoundary_one_coneLast a (u a)).symm
    rw [hcone, ← map_sum, ← map_add, hz_decomp, hz]
  · have hbd :
        inclChain (indexedJoinBoundary (initTypes X) (r + 2) z₀ + ∑ a ∈ u.support, u a) +
          ∑ a ∈ u.support, coneLast a (indexedJoinBoundary (initTypes X) (r + 1) (u a)) = 0 := by
      calc
        inclChain (indexedJoinBoundary (initTypes X) (r + 2) z₀ + ∑ a ∈ u.support, u a) +
            ∑ a ∈ u.support, coneLast a (indexedJoinBoundary (initTypes X) (r + 1) (u a))
          = indexedJoinBoundary X (r + 2) (inclChain z₀) +
              ∑ a ∈ u.support,
                (inclChain (u a) +
                  coneLast a (indexedJoinBoundary (initTypes X) (r + 1) (u a))) := by
            rw [map_add, map_sum, indexedJoinBoundary_succ_inclChain, Finset.sum_add_distrib,
              add_assoc]
        _ = indexedJoinBoundary X (r + 2) (inclChain z₀ + ∑ a ∈ u.support, coneLast a (u a)) := by
            rw [map_add, map_sum]
            congr 1
            exact Finset.sum_congr rfl fun a _ ↦
              (indexedJoinBoundary_succ_succ_coneLast a (u a)).symm
        _ = 0 := by rw [hz_decomp, hz]
    have hcoeff_at :
        ∑ a ∈ u.support,
          Finsupp.single a (indexedJoinBoundary (initTypes X) (r + 1) (u a)) = 0 := by
      have h0 := congrArg (coeffAtLast (X := X)) hbd
      rw [map_zero, map_add, coeffAtLast_inclChain, zero_add, map_sum] at h0
      refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans h0
      exact (coeffAtLast_coneLast a (indexedJoinBoundary (initTypes X) (r + 1) (u a))).symm
    have hu_ker :
        ∀ a : X (Fin.last n), indexedJoinBoundary (initTypes X) (r + 1) (u a) = 0 := by
      intro a
      by_cases ha : a ∈ u.support
      · have heval := congrArg (FunLike.evalLinearMap (ZMod 2) _ a) hcoeff_at
        rw [map_sum, map_zero] at heval
        simp only [FunLike.evalLinearMap_apply] at heval
        rwa [Finset.sum_eq_single a
          (fun b _ hba ↦ Finsupp.single_eq_of_ne (Ne.symm hba))
          (fun hnot ↦ absurd ha hnot), Finsupp.single_eq_same] at heval
      · rw [Finsupp.notMem_support_iff.mp ha, map_zero]
    have hcone_zero :
        ∑ a ∈ u.support, coneLast a (indexedJoinBoundary (initTypes X) (r + 1) (u a)) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ by rw [hu_ker a, map_zero]
    rw [hcone_zero, add_zero] at hbd
    exact ⟨fun a ↦ LinearMap.mem_ker.mpr (hu_ker a),
      inclChain_injective (hbd.trans (map_zero _).symm)⟩

end ExactnessHelpers

section ExactSequence

/-- On the indexed join complex of nonempty factors `X i`, the image of
`indexedJoinBoundary X (m + 1)` equals the kernel of `indexedJoinBoundary X m` in every degree
`m < n`. -/
theorem range_indexedJoinBoundary_eq_ker {n : ℕ} (X : Fin n → Type*) [∀ i, Nonempty (X i)]
    {m : ℕ} (hm : m < n) :
    LinearMap.range (indexedJoinBoundary X (m + 1)) = LinearMap.ker (indexedJoinBoundary X m) := by
  apply le_antisymm (range_indexedJoinBoundary_le_ker X m)
  induction n generalizing m with
  | zero => omega
  | succ n ih =>
    rcases m with _ | ℓ
    · -- Base case m = 0: ker(∂₀) = ⊤ and ∂₁ is surjective via any vertex in X 0.
      rw [indexedJoinBoundary_zero, LinearMap.ker_zero,
        LinearMap.range_eq_top.mpr (surjective_indexedJoinBoundary_one X)]
    · classical
      -- Step 1: Decompose z ∈ ker(∂_{ℓ+1}) into chains avoiding and meeting the last coordinate.
      have hℓ : ℓ < n := Nat.lt_of_succ_lt_succ hm
      let _ : ∀ i : Fin n, Nonempty (initTypes X i) := fun i ↦ inferInstanceAs (Nonempty (X _))
      intro z hz
      rw [LinearMap.mem_ker] at hz
      let z₀ : IndexedJoinChain (initTypes X) (ℓ + 1) := coeffNoLast z
      let u : X (Fin.last n) →₀ IndexedJoinChain (initTypes X) ℓ := coeffAtLast z
      have hz_decomp : inclChain z₀ + ∑ a ∈ u.support, coneLast a (u a) = z := by
        simpa [z₀, u, Finsupp.lsum_apply, Finsupp.sum] using
          inclChain_coeffNoLast_add_lsum_coeffAtLast z
      obtain ⟨hu_ker, hsum_eq⟩ := ker_decomp_of_mem_ker hz
      -- Step 2: Lift each fiber cycle u a via the induction hypothesis on the first n factors.
      have hex_w : ∀ a : X (Fin.last n),
          ∃ w : IndexedJoinChain (initTypes X) (ℓ + 1),
            indexedJoinBoundary (initTypes X) (ℓ + 1) w = u a :=
        fun a ↦ LinearMap.mem_range.mp (ih (initTypes X) hℓ (hu_ker a))
      let w : X (Fin.last n) → IndexedJoinChain (initTypes X) (ℓ + 1) :=
        fun a ↦ (hex_w a).choose
      have hw : ∀ a : X (Fin.last n),
          indexedJoinBoundary (initTypes X) (ℓ + 1) (w a) = u a :=
        fun a ↦ (hex_w a).choose_spec
      -- Step 3: Cone the residual cycle z'' over an arbitrary vertex a₀ ∈ X (Fin.last n).
      let z'' : IndexedJoinChain (initTypes X) (ℓ + 1) := z₀ + ∑ a ∈ u.support, w a
      have hz''_bd : indexedJoinBoundary (initTypes X) (ℓ + 1) z'' = 0 := by
        rw [map_add, map_sum]; simpa [hw] using hsum_eq
      obtain ⟨a₀⟩ := (inferInstance : Nonempty (X (Fin.last n)))
      refine ⟨coneLast a₀ z'' + ∑ a ∈ u.support, coneLast a (w a), ?_⟩
      rw [map_add, indexedJoinBoundary_succ_succ_coneLast, hz''_bd, map_zero, add_zero, map_sum]
      have hsum_bd :
          ∑ a ∈ u.support, indexedJoinBoundary X (ℓ + 2) (coneLast a (w a)) =
            inclChain (∑ a ∈ u.support, w a) + ∑ a ∈ u.support, coneLast a (u a) := by
        calc
          ∑ a ∈ u.support, indexedJoinBoundary X (ℓ + 2) (coneLast a (w a))
            = ∑ a ∈ u.support, (inclChain (w a) + coneLast a (u a)) :=
              Finset.sum_congr rfl fun a _ ↦ by rw [indexedJoinBoundary_succ_succ_coneLast, hw]
          _ = inclChain (∑ a ∈ u.support, w a) + ∑ a ∈ u.support, coneLast a (u a) := by
              rw [Finset.sum_add_distrib, map_sum]
      rw [hsum_bd, ← add_assoc, ← map_add]
      have hz''_cancel : z'' + ∑ a ∈ u.support, w a = z₀ := by
        rw [add_assoc, zmod2_smul_add_self, add_zero]
      rw [hz''_cancel, hz_decomp]

/-- For nonempty factor sets `X i`, the consecutive boundary maps
`indexedJoinBoundary X (m + 1)` and `indexedJoinBoundary X m` form an exact pair in every degree
`m < n`. -/
theorem exact_indexedJoinBoundary {n : ℕ} (X : Fin n → Type*) [∀ i, Nonempty (X i)] {m : ℕ}
    (hm : m < n) : Function.Exact (indexedJoinBoundary X (m + 1)) (indexedJoinBoundary X m) :=
  LinearMap.exact_iff.mpr (range_indexedJoinBoundary_eq_ker X hm).symm

end ExactSequence

section DimensionFormulas

/-- Rank-nullity decomposition for the `k`-th simplicial boundary map over `ZMod 2`. -/
theorem finrank_indexedJoinChain_eq_finrank_ker_add_range {n : ℕ} (X : Fin n → Type*)
    [∀ i, Finite (X i)] (k : ℕ) :
    Module.finrank (ZMod 2) (IndexedJoinChain X k) =
      Module.finrank (ZMod 2) (LinearMap.ker (indexedJoinBoundary X k)) +
        Module.finrank (ZMod 2) (LinearMap.range (indexedJoinBoundary X k)) := by
  rw [← LinearMap.finrank_range_add_finrank_ker (indexedJoinBoundary X k), add_comm]

/-- Alternating-sum formula for the $\mathrm{GF}(2)$-dimension of $\ker(\partial_k)$ in degrees
$k \le n$ when all factor sets `X i` are finite and nonempty. -/
theorem finrank_ker_indexedJoinBoundary {n : ℕ} (X : Fin n → Type*) [∀ i, Finite (X i)]
    [∀ i, Nonempty (X i)] {k : ℕ} (hk : k ≤ n) :
    (Module.finrank (ZMod 2) (LinearMap.ker (indexedJoinBoundary X k)) : ℤ) =
      ∑ i ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ (k - i) * (Module.finrank (ZMod 2) (IndexedJoinChain X i) : ℤ) := by
  induction k with
  | zero =>
    have h0 := finrank_indexedJoinChain_eq_finrank_ker_add_range X 0
    have hrange : Module.finrank (ZMod 2) (LinearMap.range (indexedJoinBoundary X 0)) = 0 := by
      rw [indexedJoinBoundary_zero, LinearMap.range_zero, finrank_bot]
    rw [hrange, add_zero] at h0
    simp [h0]
  | succ k ih =>
    have hk_lt : k < n := Nat.lt_of_succ_le hk
    have hrn := finrank_indexedJoinChain_eq_finrank_ker_add_range X (k + 1)
    rw [range_indexedJoinBoundary_eq_ker X hk_lt] at hrn
    have hsub :
        (Module.finrank (ZMod 2) (LinearMap.ker (indexedJoinBoundary X (k + 1))) : ℤ) =
          (Module.finrank (ZMod 2) (IndexedJoinChain X (k + 1)) : ℤ) -
            (Module.finrank (ZMod 2) (LinearMap.ker (indexedJoinBoundary X k)) : ℤ) :=
      eq_sub_of_add_eq (by exact_mod_cast hrn.symm)
    rw [hsub, ih hk_lt.le, Finset.sum_range_succ _ (k + 1), Nat.sub_self, pow_zero, one_mul]
    have hneg_sum :
        ∑ i ∈ Finset.range (k + 1),
            (-1 : ℤ) ^ (k + 1 - i) * (Module.finrank (ZMod 2) (IndexedJoinChain X i) : ℤ) =
          -(∑ i ∈ Finset.range (k + 1),
              (-1 : ℤ) ^ (k - i) * (Module.finrank (ZMod 2) (IndexedJoinChain X i) : ℤ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hpow : k + 1 - i = (k - i) + 1 := by omega
      rw [hpow, pow_succ]
      ring
    rw [hneg_sum]
    ring

/-- The $\mathrm{GF}(2)$-dimension of the top boundary kernel $\ker(\partial_n)$ equals
$\prod_i (|X_i| - 1)$ when all factor sets `X i` are finite and nonempty. -/
theorem finrank_ker_indexedJoinBoundary_top {n : ℕ} (X : Fin n → Type*) [∀ i, Fintype (X i)]
    [∀ i, Nonempty (X i)] :
    Module.finrank (ZMod 2) (LinearMap.ker (indexedJoinBoundary X n)) =
      ∏ i : Fin n, (Fintype.card (X i) - 1) := by
  classical
  apply Nat.cast_inj (R := ℤ) |>.mp
  rw [finrank_ker_indexedJoinBoundary X le_rfl, Nat.cast_prod]
  have hprod_sub :
      ∏ i : Fin n, ((Fintype.card (X i) - 1 : ℕ) : ℤ) =
        ∏ i : Fin n, ((Fintype.card (X i) : ℤ) + (-1)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Nat.cast_sub (Fintype.card_pos (α := X i)), Nat.cast_one, sub_eq_add_neg]
  rw [hprod_sub, Finset.prod_add]
  have hcard_univ : (Finset.univ : Finset (Fin n)).card = n := Fintype.card_fin n
  have hdisj :
      (Finset.range ((Finset.univ : Finset (Fin n)).card + 1) : Set ℕ).PairwiseDisjoint
        fun i ↦ (Finset.univ : Finset (Fin n)).powersetCard i :=
    fun _ _ _ _ hij ↦ Finset.disjoint_powersetCard_of_ne hij _ _
  rw [Finset.powerset_card_biUnion (Finset.univ : Finset (Fin n)), Finset.sum_biUnion hdisj,
    hcard_univ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [finrank_indexedJoinChain_eq_sum, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J hJ ↦ ?_
  have hJ_card : J.card = i := (Finset.mem_powersetCard.mp hJ).2
  have hsdiff_card : (Finset.univ \ J).card = n - i := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ J), hcard_univ, hJ_card]
  rw [Finset.prod_const, hsdiff_card, Nat.cast_prod, mul_comm]

/-- The codimension of $\ker(\partial_n)$ inside `IndexedJoinChain X n` equals
$\prod_i |X_i| - \prod_i (|X_i| - 1)$ when all factor sets `X i` are finite and nonempty. -/
theorem finrank_indexedJoinChain_sub_finrank_ker {n : ℕ} (X : Fin n → Type*) [∀ i, Fintype (X i)]
    [∀ i, Nonempty (X i)] :
    Module.finrank (ZMod 2) (IndexedJoinChain X n) -
        Module.finrank (ZMod 2) (LinearMap.ker (indexedJoinBoundary X n)) =
      (∏ i : Fin n, Fintype.card (X i)) - (∏ i : Fin n, (Fintype.card (X i) - 1)) := by
  rw [finrank_indexedJoinChain_top, finrank_ker_indexedJoinBoundary_top]

/-- Sharpness of `m < n` in `range_indexedJoinBoundary_eq_ker`: when every factor `X i` has at
least two elements, `range (indexedJoinBoundary X (n + 1))` does not equal
`ker (indexedJoinBoundary X n)`. -/
theorem range_indexedJoinBoundary_top_succ_ne_ker {n : ℕ} (X : Fin n → Type*)
    [∀ i, Fintype (X i)] (hX : ∀ i, 1 < Fintype.card (X i)) :
    LinearMap.range (indexedJoinBoundary X (n + 1)) ≠
      LinearMap.ker (indexedJoinBoundary X n) := by
  let _ : ∀ i, Nonempty (X i) := fun i ↦ Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt (hX i))
  have hbot : LinearMap.range (indexedJoinBoundary X (n + 1)) = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨v, rfl⟩
    have hv : v = 0 :=
      Finsupp.ext fun A ↦ (isEmpty_indexedJoinSimplex_of_lt X (Nat.lt_succ_self n)).elim A
    simp [hv]
  intro heq
  have hfr : Module.finrank (ZMod 2) (LinearMap.ker (indexedJoinBoundary X n)) = 0 := by
    rw [← heq, hbot, finrank_bot]
  rw [finrank_ker_indexedJoinBoundary_top] at hfr
  have hpos : 0 < ∏ i : Fin n, (Fintype.card (X i) - 1) :=
    Finset.prod_pos fun i _ ↦ Nat.sub_pos_of_lt (hX i)
  omega

/-- Non-degenerate concrete evaluation on `Fin 2 → Fin 3`: the top boundary kernel has
$\mathrm{GF}(2)$-dimension $(3 - 1)(3 - 1) = 4$. -/
theorem finrank_ker_indexedJoinBoundary_top_finTwo_finThree :
    Module.finrank (ZMod 2)
      (LinearMap.ker (indexedJoinBoundary (fun _ : Fin 2 ↦ Fin 3) 2)) = 4 := by
  rw [finrank_ker_indexedJoinBoundary_top]
  decide

end DimensionFormulas

end AlgebraicTopology
