module

public import PaperLib.Combinatorics.Hypergraph.SpectralTensor

import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases

/-!
# Complex Adjacency Tensor Spectra of Uniform Hypergraphs

This module extends `PaperLib.Combinatorics.Hypergraph.SpectralTensor` with complexified
Cooper–Dutle adjacency tensor contractions, homogeneous polynomial evaluation, the universal
zero-eigenvalue theorem for uniformity `r ≥ 3`, and spanning hypergraph isomorphism invariance of
complex adjacency eigenvectors and eigenvalues.

## Main declarations

- **Complex adjacency contraction, homogeneous evaluation, and zero eigenvalue**:
  `Hypergraph.contract_toComplex_adjTensor_apply`, `Hypergraph.eval_toComplex_adjTensor`,
  `Hypergraph.zero_isEigenvalue_toComplex_adjTensor`.
- **Spanning hypergraph isomorphism invariance**:
  `Hypergraph.Iso.contract_toComplex_adjTensor_comp`,
  `Hypergraph.Iso.isEigenvector_toComplex_adjTensor_comp_iff`,
  `Hypergraph.Iso.isEigenvalue_toComplex_adjTensor_iff`.
- **Concrete finite witnesses**:
  `Hypergraph.completeUniform3Fin3`, `Hypergraph.completeUniform3Fin3_def`,
  `Hypergraph.isUniform_completeUniform3Fin3`,
  `Hypergraph.zero_isEigenvalue_completeUniform3Fin3`,
  `Hypergraph.one_isEigenvalue_completeUniform3Fin3`.

## References

* Lixiang Chen, Edwin R. van Dam, Changjiang Bu, *All eigenvalues of the power hypergraph and
  signed subgraphs of a graph*, arXiv:2209.03709 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace Hypergraph

/-! ### Section 1: Complex adjacency contraction, homogeneous form, and zero eigenvalue -/

section ComplexAdjacencyTensor

private lemma injective_of_range_eq_finset {V : Type*} {r : ℕ} {s : Finset V} (hs : #s = r)
    {m : Fin r → V} (hm : Set.range m = (s : Set V)) : Function.Injective m := by
  let f : Fin r → s := fun j ↦ ⟨m j, Finset.mem_coe.mp (hm ▸ Set.mem_range_self j)⟩
  have hsurj : Function.Surjective f := fun ⟨v, hv⟩ ↦ by
    obtain ⟨j, hj⟩ := hm.symm ▸ Finset.mem_coe.mpr hv
    exact ⟨j, Subtype.ext hj⟩
  have hinj : Function.Injective f :=
    ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, by simp [hs]⟩).1
  exact fun _ _ h ↦ hinj (Subtype.ext h)

private lemma range_cons_eq_iff {V : Type*} [DecidableEq V] {k : ℕ} {i : V} {s : Finset V}
    (hs : #s = k + 1) (hi : i ∈ s) (m : Fin k → V) :
    Set.range (Fin.cons i m : Fin (k + 1) → V) = (s : Set V) ↔
      Set.range m = ((s.erase i : Finset V) : Set V) := by
  constructor
  · intro hrange
    have hinj := injective_of_range_eq_finset hs hrange
    ext v
    simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff,
      Set.mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨j, rfl⟩
      exact ⟨Finset.mem_coe.mp (hrange ▸ ⟨j.succ, by simp⟩),
        fun h ↦ Fin.succ_ne_zero j (hinj (by simpa using h))⟩
    · rintro ⟨hvs, hvne⟩
      obtain ⟨t, ht⟩ := hrange.symm ▸ Finset.mem_coe.mpr hvs
      exact Fin.cases (fun h0 ↦ (hvne h0.symm).elim) (fun j hj ↦ ⟨j, hj⟩) t ht
  · intro hrange
    ext v
    simp only [Set.mem_range, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ]
    change (i = v ∨ v ∈ Set.range m) ↔ v ∈ (s : Set V)
    rw [hrange, Finset.coe_erase, Set.mem_sdiff, Set.mem_singleton_iff]
    by_cases hvi : v = i
    · subst hvi; simp [hi]
    · simp [hvi, Ne.symm hvi]

private lemma card_tuples_range_eq {V : Type*} [Fintype V] {k : ℕ} (t : Finset V) (ht : #t = k) :
    #(by classical exact Finset.univ.filter (fun m : Fin k → V ↦ Set.range m = (t : Set V))) =
      k.factorial := by
  classical
  have heq : (Finset.univ.filter (fun m : Fin k → V ↦ Set.range m = (t : Set V))).card =
      Fintype.card (Fin k ≃ t) := by
    refine Finset.card_bij
      (fun (m : Fin k → V) hm ↦ Equiv.ofBijective
        (fun j : Fin k ↦ (⟨m j, Finset.mem_coe.mp
          ((Finset.mem_filter.mp hm).2 ▸ Set.mem_range_self j)⟩ : t))
        ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨fun _ _ h ↦ injective_of_range_eq_finset ht (Finset.mem_filter.mp hm).2
            (congrArg Subtype.val h), by simp [ht]⟩))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ funext fun j ↦ congrArg Subtype.val (Equiv.congr_fun h j))
      (fun e _ ↦ ⟨fun j ↦ (e j : V), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        ext v
        simp only [Set.mem_range, Finset.mem_coe]
        exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (e j).property, fun hv ↦ ⟨e.symm ⟨v, hv⟩, by simp⟩⟩⟩,
        by ext j; rfl⟩)
  rw [heq, Fintype.card_equiv (Fintype.equivOfCardEq (by simp [ht])), Fintype.card_fin]

private lemma prod_comp_of_range_eq_finset {V R : Type*} [CommMonoid R] {k : ℕ} {t : Finset V}
    (ht : #t = k) {m : Fin k → V} (hm : Set.range m = (t : Set V)) (x : V → R) :
    ∏ j : Fin k, x (m j) = ∏ v ∈ t, x v :=
  Finset.prod_bij (fun j _ ↦ m j) (fun j _ ↦ Finset.mem_coe.mp (hm ▸ Set.mem_range_self j))
    (fun _ _ _ _ h ↦ injective_of_range_eq_finset ht hm h)
    (fun v hv ↦ by
      obtain ⟨j, hj⟩ := hm.symm ▸ Finset.mem_coe.mpr hv
      exact ⟨j, Finset.mem_univ _, hj⟩)
    (fun _ _ ↦ rfl)

variable {V : Type*}

/-- Combinatorial contraction formula for the complexified adjacency tensor of an `r`-uniform
hypergraph (`1 ≤ r`): `(𝒜(H) x)_i = ∑_{e ∈ incEdgeFinset i} ∏_{v ∈ e \ {i}} x_v`. -/
theorem contract_toComplex_adjTensor_apply [Fintype V] [DecidableEq V] {r : ℕ} (hr : 1 ≤ r)
    {H : Hypergraph V} (hU : H.IsUniform r) (x : V → ℂ) (i : V) :
    Hypermatrix.contract (R := ℂ) (H.adjTensor r).toComplex x i =
      ∑ e ∈ H.incEdgeFinset i, ∏ v ∈ e.erase i, x v := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [Hypermatrix.contract_apply_succ]
  have hfact_ne : ((k.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  let c : ℂ := 1 / (k.factorial : ℂ)
  have hterm : ∀ m : Fin k → V,
      (H.adjTensor (k + 1)).toComplex (Fin.cons i m) * ∏ j : Fin k, x (m j) =
        ∑ e ∈ H.incEdgeFinset i, if Set.range (Fin.cons i m : Fin (k + 1) → V) = (e : Set V) then
          c * ∏ j : Fin k, x (m j) else 0 := fun m ↦ by
    rw [Hypermatrix.toComplex_apply, adjTensor_apply, Nat.add_sub_cancel]
    by_cases hE : Set.range (Fin.cons i m : Fin (k + 1) → V) ∈ E(H)
    · let e₀ : Finset V := (Set.toFinite (Set.range (Fin.cons i m : Fin (k + 1) → V))).toFinset
      have he₀_coe : (e₀ : Set V) = Set.range (Fin.cons i m : Fin (k + 1) → V) :=
        Set.Finite.coe_toFinset _
      have he₀_mem : e₀ ∈ H.incEdgeFinset i :=
        mem_incEdgeFinset.mpr ⟨he₀_coe.symm ▸ hE, Finset.mem_coe.mp (he₀_coe ▸ ⟨0, by simp⟩)⟩
      rw [ite_eq_left hE, Finset.sum_eq_single e₀]
      · simp [he₀_coe, c]
      · exact fun e _ hne ↦ ite_eq_right fun heq ↦
          hne (Finset.coe_injective (heq.symm.trans he₀_coe.symm))
      · exact fun hnot ↦ (hnot he₀_mem).elim
    · rw [ite_eq_right hE, Complex.ofReal_zero, zero_mul]
      exact (Finset.sum_eq_zero fun e he ↦ by
        split_ifs with heq
        · exact (hE (heq.symm ▸ (mem_incEdgeFinset.mp he).1)).elim
        · rfl).symm
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hie : i ∈ e := (mem_incEdgeFinset.mp he).2
  have hcard_e : #e = k + 1 :=
    hU.card_eq_of_mem_edgeFinset (mem_edgeFinset.mpr (mem_incEdgeFinset.mp he).1)
  have hcard_erase : #(e.erase i) = k := by
    rw [Finset.card_erase_of_mem hie, hcard_e, Nat.add_sub_cancel]
  simp_rw [range_cons_eq_iff hcard_e hie]
  rw [← Finset.sum_filter,
    Finset.sum_congr rfl fun m hm ↦ by
      rw [prod_comp_of_range_eq_finset hcard_erase (Finset.mem_filter.mp hm).2 x],
    Finset.sum_const, card_tuples_range_eq (e.erase i) hcard_erase, nsmul_eq_mul, ← mul_assoc]
  simp only [c, mul_one_div_cancel hfact_ne, one_mul]

/-- Homogeneous complex form of `H.adjTensor r` (`1 ≤ r`, `H.IsUniform r`):
`eval (H.adjTensor r).toComplex x = r * ∑ e ∈ H.edgeFinset, ∏ v ∈ e, x v`. -/
theorem eval_toComplex_adjTensor [Fintype V] {r : ℕ} (hr : 1 ≤ r) {H : Hypergraph V}
    (hU : H.IsUniform r) (x : V → ℂ) :
    Hypermatrix.eval (R := ℂ) (H.adjTensor r).toComplex x =
      (r : ℂ) * ∑ e ∈ H.edgeFinset, ∏ v ∈ e, x v := by
  classical
  rw [Hypermatrix.eval_eq_sum_mul_contract hr]
  simp_rw [H.contract_toComplex_adjTensor_apply hr hU, Finset.mul_sum]
  have hstep : ∀ i : V, (∑ e ∈ H.incEdgeFinset i, x i * ∏ v ∈ e.erase i, x v) =
      ∑ e ∈ H.edgeFinset, if i ∈ e then ∏ v ∈ e, x v else 0 := fun i ↦ by
    rw [incEdgeFinset_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs with hie
    · exact Finset.mul_prod_erase e x hie
    · rfl
  simp_rw [hstep]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul, hU.card_eq_of_mem_edgeFinset he]

/-- Every `r`-uniform hypergraph with `3 ≤ r` on a nonempty finite vertex type admits `0` as a
complex eigenvalue of its adjacency tensor (witnessed by any standard basis vector `e_{v₀}`). -/
theorem zero_isEigenvalue_toComplex_adjTensor [Fintype V] [Nonempty V] {r : ℕ} (hr : 3 ≤ r)
    {H : Hypergraph V} (hU : H.IsUniform r) :
    Hypermatrix.IsEigenvalue (R := ℂ) (H.adjTensor r).toComplex 0 := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine ⟨Pi.single v₀ (1 : ℂ),
    fun h0 ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h0 v₀),
    funext fun i ↦ ?_⟩
  rw [H.contract_toComplex_adjTensor_apply (by omega) hU, Pi.smul_apply, smul_eq_mul, zero_mul]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  have hie : i ∈ e := (mem_incEdgeFinset.mp he).2
  have hcard : #e = r :=
    hU.card_eq_of_mem_edgeFinset (mem_edgeFinset.mpr (mem_incEdgeFinset.mp he).1)
  have hcard_erase : 2 ≤ #(e.erase i) := by
    rw [Finset.card_erase_of_mem hie, hcard]
    omega
  have hex : ∃ w ∈ e.erase i, w ≠ v₀ := by
    by_contra hall
    push Not at hall
    have hsub : e.erase i ⊆ ({v₀} : Finset V) := fun w hw ↦ Finset.mem_singleton.mpr (hall w hw)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_singleton v₀).le
    omega
  obtain ⟨w, hw, hne⟩ := hex
  exact Finset.prod_eq_zero hw (Pi.single_eq_of_ne hne 1)

end ComplexAdjacencyTensor

/-! ### Section 2: Spanning hypergraph isomorphism invariance -/

section IsoInvariance

variable {V₁ V₂ : Type*}

private def Iso.spanningVertexEquiv {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂} (φ : H₁.Iso H₂)
    (hV₁ : V(H₁) = Set.univ) (hV₂ : V(H₂) = Set.univ) : V₁ ≃ V₂ where
  toFun v := (φ.toEquiv ⟨v, hV₁ ▸ Set.mem_univ v⟩).val
  invFun w := (φ.toEquiv.symm ⟨w, hV₂ ▸ Set.mem_univ w⟩).val
  left_inv v := by
    have hv : (φ.toEquiv ⟨v, hV₁ ▸ Set.mem_univ v⟩).val ∈ V(H₂) :=
      (φ.toEquiv ⟨v, hV₁ ▸ Set.mem_univ v⟩).property
    have h : (⟨(φ.toEquiv ⟨v, hV₁ ▸ Set.mem_univ v⟩).val, hv⟩ : V(H₂)) =
        φ.toEquiv ⟨v, hV₁ ▸ Set.mem_univ v⟩ := Subtype.ext rfl
    exact congrArg Subtype.val ((congrArg φ.toEquiv.symm h).trans (φ.toEquiv.symm_apply_apply _))
  right_inv w := by
    have hw : (φ.toEquiv.symm ⟨w, hV₂ ▸ Set.mem_univ w⟩).val ∈ V(H₁) :=
      (φ.toEquiv.symm ⟨w, hV₂ ▸ Set.mem_univ w⟩).property
    have h : (⟨(φ.toEquiv.symm ⟨w, hV₂ ▸ Set.mem_univ w⟩).val, hw⟩ : V(H₁)) =
        φ.toEquiv.symm ⟨w, hV₂ ▸ Set.mem_univ w⟩ := Subtype.ext rfl
    exact congrArg Subtype.val ((congrArg φ.toEquiv h).trans (φ.toEquiv.apply_symm_apply _))

private lemma Iso.image_spanningVertexEquiv_eq_mapSet {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂}
    (φ : H₁.Iso H₂) (hV₁ : V(H₁) = Set.univ) (hV₂ : V(H₂) = Set.univ) (s : Set V₁) :
    (φ.spanningVertexEquiv hV₁ hV₂) '' s = mapSet φ.toEquiv s := by
  ext y
  rw [mem_mapSet_iff]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨⟨v, hV₁ ▸ Set.mem_univ v⟩, hv, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.val, hx, congrArg Subtype.val (congrArg φ.toEquiv (Subtype.ext rfl))⟩

private lemma Iso.image_spanningVertexEquiv_mem_edgeSet_iff {H₁ : Hypergraph V₁}
    {H₂ : Hypergraph V₂} (φ : H₁.Iso H₂) (hV₁ : V(H₁) = Set.univ) (hV₂ : V(H₂) = Set.univ)
    (s : Set V₁) :
    (φ.spanningVertexEquiv hV₁ hV₂) '' s ∈ E(H₂) ↔ s ∈ E(H₁) := by
  rw [φ.image_spanningVertexEquiv_eq_mapSet hV₁ hV₂]
  exact φ.mapSet_mem_edgeSet_iff (hV₁ ▸ Set.subset_univ s)

/-- Complex adjacency contraction commutes with pullback along a spanning hypergraph isomorphism
`φ : H₁.Iso H₂`. -/
theorem Iso.contract_toComplex_adjTensor_comp [Fintype V₁] [Fintype V₂]
    {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂} (φ : H₁.Iso H₂)
    (hV₁ : V(H₁) = Set.univ) (hV₂ : V(H₂) = Set.univ)
    (r : ℕ) (x : V₂ → ℂ) (i : V₁) :
    Hypermatrix.contract (R := ℂ) (H₁.adjTensor r).toComplex
        (fun v ↦ x (φ.toEquiv ⟨v, hV₁ ▸ Set.mem_univ v⟩).val) i =
      Hypermatrix.contract (R := ℂ) (H₂.adjTensor r).toComplex x
        (φ.toEquiv ⟨i, hV₁ ▸ Set.mem_univ i⟩).val := by
  classical
  let e := φ.spanningVertexEquiv hV₁ hV₂
  change Hypermatrix.contract (R := ℂ) (H₁.adjTensor r).toComplex (x ∘ e) i =
    Hypermatrix.contract (R := ℂ) (H₂.adjTensor r).toComplex x (e i)
  cases r with
  | zero => simp
  | succ k =>
    let eFin : (Fin k → V₁) ≃ (Fin k → V₂) := Equiv.piCongrRight fun _ ↦ e
    rw [Hypermatrix.contract_apply_succ, Hypermatrix.contract_apply_succ, ← Equiv.sum_comp eFin]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hrange : Set.range (Fin.cons (e i) (eFin m) : Fin (k + 1) → V₂) =
        e '' Set.range (Fin.cons i m : Fin (k + 1) → V₁) := by
      rw [← Set.range_comp]
      congr 1
      funext t
      exact Fin.cases rfl (fun _ ↦ rfl) t
    have hA : (H₂.adjTensor (k + 1)).toComplex (Fin.cons (e i) (eFin m)) =
        (H₁.adjTensor (k + 1)).toComplex (Fin.cons i m) := by
      rw [Hypermatrix.toComplex_apply, Hypermatrix.toComplex_apply, adjTensor_apply,
        adjTensor_apply, hrange, φ.image_spanningVertexEquiv_mem_edgeSet_iff hV₁ hV₂]
    rw [hA]
    rfl

/-- Pullback along a spanning hypergraph isomorphism `φ : H₁.Iso H₂` gives a bijection between
complex adjacency eigenvectors of `H₁` and `H₂`. -/
theorem Iso.isEigenvector_toComplex_adjTensor_comp_iff [Fintype V₁] [Fintype V₂]
    {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂} (φ : H₁.Iso H₂)
    (hV₁ : V(H₁) = Set.univ) (hV₂ : V(H₂) = Set.univ)
    {r : ℕ} {μ : ℂ} {x : V₂ → ℂ} :
    Hypermatrix.IsEigenvector (R := ℂ) (H₁.adjTensor r).toComplex μ
        (fun v ↦ x (φ.toEquiv ⟨v, hV₁ ▸ Set.mem_univ v⟩).val) ↔
      Hypermatrix.IsEigenvector (R := ℂ) (H₂.adjTensor r).toComplex μ x := by
  let e := φ.spanningVertexEquiv hV₁ hV₂
  change Hypermatrix.IsEigenvector (R := ℂ) (H₁.adjTensor r).toComplex μ (x ∘ e) ↔
    Hypermatrix.IsEigenvector (R := ℂ) (H₂.adjTensor r).toComplex μ x
  have hne : x ∘ e ≠ 0 ↔ x ≠ 0 := by
    refine not_congr ⟨fun h ↦ funext fun w ↦ ?_, fun h ↦ h ▸ rfl⟩
    have hw := congrFun h (e.symm w)
    dsimp only [Function.comp_apply] at hw
    rwa [e.apply_symm_apply] at hw
  have heq : Hypermatrix.contract (R := ℂ) (H₁.adjTensor r).toComplex (x ∘ e) =
        μ • Hypermatrix.powVec (r - 1) (x ∘ e) ↔
      Hypermatrix.contract (R := ℂ) (H₂.adjTensor r).toComplex x =
        μ • Hypermatrix.powVec (r - 1) x := by
    rw [funext_iff, funext_iff, ← e.forall_congr_right]
    refine forall_congr' fun i ↦ ?_
    have hcomp := φ.contract_toComplex_adjTensor_comp hV₁ hV₂ r x i
    change Hypermatrix.contract (R := ℂ) (H₁.adjTensor r).toComplex (x ∘ e) i =
        Hypermatrix.contract (R := ℂ) (H₂.adjTensor r).toComplex x (e i) at hcomp
    rw [hcomp]
    simp [Hypermatrix.powVec_apply, e]
  simp only [Hypermatrix.isEigenvector_iff]
  exact and_congr hne heq

/-- Isomorphic spanning hypergraphs on finite vertex types have identical complex adjacency
eigenvalues. -/
theorem Iso.isEigenvalue_toComplex_adjTensor_iff [Fintype V₁] [Fintype V₂]
    {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂} (φ : H₁.Iso H₂)
    (hV₁ : V(H₁) = Set.univ) (hV₂ : V(H₂) = Set.univ) {r : ℕ} (μ : ℂ) :
    Hypermatrix.IsEigenvalue (R := ℂ) (H₁.adjTensor r).toComplex μ ↔
      Hypermatrix.IsEigenvalue (R := ℂ) (H₂.adjTensor r).toComplex μ := by
  let e := φ.spanningVertexEquiv hV₁ hV₂
  constructor
  · rintro ⟨y, hy⟩
    let x : V₂ → ℂ := y ∘ e.symm
    have hcomp : (fun v ↦ x (φ.toEquiv ⟨v, hV₁ ▸ Set.mem_univ v⟩).val) = y :=
      funext fun v ↦ congrArg y (e.symm_apply_apply v)
    exact ⟨x, (φ.isEigenvector_toComplex_adjTensor_comp_iff hV₁ hV₂).mp (hcomp ▸ hy)⟩
  · rintro ⟨x, hx⟩
    exact ⟨fun v ↦ x (φ.toEquiv ⟨v, hV₁ ▸ Set.mem_univ v⟩).val,
      (φ.isEigenvector_toComplex_adjTensor_comp_iff hV₁ hV₂).mpr hx⟩

end IsoInvariance

/-! ### Section 3: Concrete finite witnesses on `Fin 3` -/

section Witnesses

/-- The single-edge `3`-uniform hypergraph on `Fin 3` with hyperedge `Set.univ`. -/
def completeUniform3Fin3 : Hypergraph (Fin 3) where
  vertexSet := Set.univ
  edgeSet := {Set.univ}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Definitional expansion of `Hypergraph.completeUniform3Fin3`. -/
theorem completeUniform3Fin3_def :
    completeUniform3Fin3 =
      { vertexSet := Set.univ
        edgeSet := {Set.univ}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := rfl

/-- `completeUniform3Fin3` is `3`-uniform. -/
theorem isUniform_completeUniform3Fin3 : completeUniform3Fin3.IsUniform 3 := by
  intro e he
  rw [completeUniform3Fin3_def] at he
  rcases Set.mem_singleton_iff.mp he with rfl
  exact ⟨Set.finite_univ, by simp⟩

/-- `0` is a complex adjacency eigenvalue of `completeUniform3Fin3`. -/
theorem zero_isEigenvalue_completeUniform3Fin3 :
    Hypermatrix.IsEigenvalue (R := ℂ) (completeUniform3Fin3.adjTensor 3).toComplex 0 :=
  zero_isEigenvalue_toComplex_adjTensor (by decide) isUniform_completeUniform3Fin3

/-- `1` is a complex adjacency eigenvalue of `completeUniform3Fin3`, witnessed by the all-ones
vector. -/
theorem one_isEigenvalue_completeUniform3Fin3 :
    Hypermatrix.IsEigenvalue (R := ℂ) (completeUniform3Fin3.adjTensor 3).toComplex 1 := by
  refine ⟨fun _ ↦ 1, fun h0 ↦ one_ne_zero (congrFun h0 0), funext fun i ↦ ?_⟩
  rw [completeUniform3Fin3.contract_toComplex_adjTensor_apply (by decide)
    isUniform_completeUniform3Fin3]
  have hinc : completeUniform3Fin3.incEdgeFinset i = {Finset.univ} := by
    ext s
    rw [mem_incEdgeFinset, completeUniform3Fin3_def]
    simp only [Set.mem_singleton_iff, Finset.mem_singleton]
    refine ⟨fun ⟨hs, _⟩ ↦ Finset.coe_injective (by simpa using hs), ?_⟩
    rintro rfl
    exact ⟨by simp, Finset.mem_univ i⟩
  rw [hinc, Finset.sum_singleton, Finset.prod_const_one]
  simp [Hypermatrix.powVec_apply]

end Witnesses

end Hypergraph
