/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
public import PaperLib.Combinatorics.SpectralGraph.NormalizedLaplacian
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Spectral Preorders, Vertex Contractions, and Normalized Laplacian Interlacing

This module develops spectral shift preorders and multiplicity stability for real Hermitian
matrices together with vertex-contraction interlacing for the normalized graph Laplacian
`SimpleGraph.normLapMatrix`.

## Main declarations

- **Matrix (`Matrix`)**: `Matrix.SpectralLe`, `Matrix.spectralLe_def`, `Matrix.spectralLe_iff`,
  `Matrix.SpectralLe.refl`, `Matrix.SpectralLe.trans`, `Matrix.SpectralLe.mono_shift`,
  `Matrix.SpectralLe.reindex`, `Matrix.interlaces_iff_spectralLe`,
  `Matrix.SpectralLe.count_le_count_of_interlacing`, `Matrix.eq_sum_nsmul_of_spectral_bracketing`,
  `Matrix.eq_trace_sub_sum_of_one_missing`.
- **SimpleGraph contraction (`SimpleGraph`)**: `SimpleGraph.contractVertices`,
  `SimpleGraph.contractVertices_def`, `SimpleGraph.contractVertices_adj`,
  `SimpleGraph.instDecidableRelContractVerticesAdj`, `SimpleGraph.Quotient.mk_contractVertices_adj`,
  `SimpleGraph.IsSimpleContraction`, `SimpleGraph.isSimpleContraction_def`,
  `SimpleGraph.isSimpleContraction_iff`, `SimpleGraph.IsSimpleContraction.edgeSetEquiv`,
  `SimpleGraph.IsSimpleContraction.card_edgeFinset_contractVertices`,
  `SimpleGraph.IsSimpleContraction.degree_contractVertices`,
  `SimpleGraph.IsSimpleContraction.degree_pos_contractVertices`,
  `SimpleGraph.contractionPullbackLM`,
  `SimpleGraph.IsSimpleContraction.dotProduct_contractionPullbackLM`,
  `SimpleGraph.contractionPullbackLM_div_sqrt_degree`,
  `SimpleGraph.contractionPullbackLM_sub_of_adj`,
  `SimpleGraph.IsSimpleContraction.dotProduct_normLapMatrix_mulVec_contractionPullbackLM`,
  `SimpleGraph.IsSimpleContraction.contractionPullbackLM_injective`,
  `SimpleGraph.IsSimpleContraction.interlaces_of_dotProduct_eq`,
  `SimpleGraph.IsSimpleContraction.interlaces_normLapMatrix`.
- **Witnesses**: `SimpleGraph.pathFourContractSetoid`,
  `SimpleGraph.isSimpleContraction_pathGraph_four`,
  `SimpleGraph.interlaces_normLapMatrix_pathGraph_four_contractVertices`,
  `SimpleGraph.diamondSetoid`,
  `SimpleGraph.forall_degree_pos_diamondGraph`, `SimpleGraph.diamondSetoid_not_adj`,
  `SimpleGraph.not_isSimpleContraction_diamondGraph`,
  `SimpleGraph.not_interlaces_normLapMatrix_diamondGraph`.

## References

* John Stewart Fabila-Carrasco, Fernando Lledó, Olaf Post, *Isospectral graphs via spectral
  bracketing*, arXiv:2207.03924 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Matrix

namespace Matrix

/-! ### 1. Matrix Spectral Preorder, Multiplicity Stability, and Spectral Determination -/

section SpectralLe

variable {l m n m' n' : Type*} [Fintype l] [DecidableEq l]
  [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [Fintype m'] [DecidableEq m'] [Fintype n'] [DecidableEq n']

/-- Spectral shift preorder `A ⪯_t B` for real Hermitian matrices: `|n| ≤ |m| + t` and
`λ_k(A) ≤ λ_{k + t}(B)` in ascending order whenever `k < |m|` and `k + t < |n|`. -/
def SpectralLe {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (t : ℕ) : Prop :=
  Fintype.card n ≤ Fintype.card m + t ∧
    ∀ (k : ℕ) (hkm : k < Fintype.card m) (hkn : k + t < Fintype.card n),
      hA.eigenvaluesInc ⟨k, hkm⟩ ≤ hB.eigenvaluesInc ⟨k + t, hkn⟩

/-- Definitional expansion of `Matrix.SpectralLe`. -/
theorem spectralLe_def {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (t : ℕ) :
    SpectralLe hA hB t = (Fintype.card n ≤ Fintype.card m + t ∧
      ∀ (k : ℕ) (hkm : k < Fintype.card m) (hkn : k + t < Fintype.card n),
        hA.eigenvaluesInc ⟨k, hkm⟩ ≤ hB.eigenvaluesInc ⟨k + t, hkn⟩) := rfl

/-- Characterization of `Matrix.SpectralLe`. -/
@[simp, grind =]
theorem spectralLe_iff {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (t : ℕ) :
    SpectralLe hA hB t ↔ Fintype.card n ≤ Fintype.card m + t ∧
      ∀ (k : ℕ) (hkm : k < Fintype.card m) (hkn : k + t < Fintype.card n),
        hA.eigenvaluesInc ⟨k, hkm⟩ ≤ hB.eigenvaluesInc ⟨k + t, hkn⟩ := Iff.rfl

/-- Cardinality bound component of `Matrix.SpectralLe`. -/
theorem SpectralLe.card_le {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    {hA : A.IsHermitian} {hB : B.IsHermitian} {t : ℕ} (h : SpectralLe hA hB t) :
    Fintype.card n ≤ Fintype.card m + t := h.1

/-- Eigenvalue shift inequality component of `Matrix.SpectralLe`. -/
theorem SpectralLe.eigenvaluesInc_le {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    {hA : A.IsHermitian} {hB : B.IsHermitian} {t : ℕ} (h : SpectralLe hA hB t)
    (k : ℕ) (hkm : k < Fintype.card m) (hkn : k + t < Fintype.card n) :
    hA.eigenvaluesInc ⟨k, hkm⟩ ≤ hB.eigenvaluesInc ⟨k + t, hkn⟩ := h.2 k hkm hkn

/-- Reflexivity of `Matrix.SpectralLe` at shift `0`. -/
theorem SpectralLe.refl {A : Matrix m m ℝ} (hA : A.IsHermitian) : SpectralLe hA hA 0 :=
  ⟨le_rfl, fun _ _ _ ↦ le_rfl⟩

/-- Transitivity of `Matrix.SpectralLe` with additive shift. -/
theorem SpectralLe.trans {A : Matrix l l ℝ} {B : Matrix m m ℝ} {C : Matrix n n ℝ}
    {hA : A.IsHermitian} {hB : B.IsHermitian} {hC : C.IsHermitian} {t₁ t₂ : ℕ}
    (hAB : SpectralLe hA hB t₁) (hBC : SpectralLe hB hC t₂) : SpectralLe hA hC (t₁ + t₂) := by
  refine ⟨by have := hAB.card_le; have := hBC.card_le; omega, fun k hkl hkn ↦ ?_⟩
  have hkm : k + t₁ < Fintype.card m := by have := hBC.card_le; omega
  exact (hAB.eigenvaluesInc_le k hkl hkm).trans
    ((hBC.eigenvaluesInc_le (k + t₁) hkm (by omega)).trans
      (le_of_eq (congrArg hC.eigenvaluesInc (Fin.ext (by dsimp; omega)))))

/-- Monotonicity of `Matrix.SpectralLe` in the shift parameter. -/
theorem SpectralLe.mono_shift {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    {hA : A.IsHermitian} {hB : B.IsHermitian} {t₁ t₂ : ℕ}
    (h : SpectralLe hA hB t₁) (ht : t₁ ≤ t₂) : SpectralLe hA hB t₂ :=
  ⟨by have := h.card_le; omega, fun k hkm hkn ↦ (h.eigenvaluesInc_le k hkm (by omega)).trans
    (hB.eigenvaluesInc_mono (Fin.mk_le_mk.mpr (by omega)))⟩

/-- Reindexing invariance of `Matrix.SpectralLe`. -/
theorem SpectralLe.reindex {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    {hA : A.IsHermitian} {hB : B.IsHermitian} {t : ℕ}
    (h : SpectralLe hA hB t) (eA : m ≃ m') (eB : n ≃ n') :
    SpectralLe (hA.reindex eA) (hB.reindex eB) t := by
  have hcm : Fintype.card m' = Fintype.card m := (Fintype.card_congr eA).symm
  have hcn : Fintype.card n' = Fintype.card n := (Fintype.card_congr eB).symm
  refine ⟨by have := h.card_le; omega, fun k hkm' hkn' ↦ ?_⟩
  rw [hA.eigenvaluesInc_reindex eA, hB.eigenvaluesInc_reindex eB]
  exact h.eigenvaluesInc_le k (by omega) (by omega)

/-- Equivalence between `Matrix.Interlaces hB hA` and two-sided `Matrix.SpectralLe` bounds. -/
theorem interlaces_iff_spectralLe {B : Matrix m m ℝ} {A : Matrix n n ℝ}
    (hB : B.IsHermitian) (hA : A.IsHermitian) :
    Interlaces hB hA ↔
      SpectralLe hA hB 0 ∧ SpectralLe hB hA (Fintype.card n - Fintype.card m) := by
  constructor
  · intro h; have hcard := h.card_le
    refine ⟨⟨by omega, fun k _ hkm ↦ h.le_eigenvaluesInc ⟨k, hkm⟩⟩,
      ⟨by omega, fun k hkm _ ↦ (h.eigenvaluesInc_le ⟨k, hkm⟩).trans
        (le_of_eq (congrArg hA.eigenvaluesInc (Fin.ext rfl)))⟩⟩
  · rintro ⟨hAB, hBA⟩
    have hcard : Fintype.card m ≤ Fintype.card n := by have := hAB.card_le; omega
    exact ⟨hcard, fun i ↦ ⟨hAB.eigenvaluesInc_le i.val (by omega) (by simp),
      hBA.eigenvaluesInc_le i.val i.isLt (by omega)⟩⟩

end SpectralLe

section SpectralDetermination

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private lemma coe_list_ofFn_eq_map_univ {N : ℕ} (f : Fin N → ℝ) :
    (List.ofFn f : Multiset ℝ) = (Finset.univ : Finset (Fin N)).val.map f := by
  rw [Finset.val_univ_fin, Multiset.map_coe, List.ofFn_eq_map]

private lemma count_ofFn_eq_card_filter {N : ℕ} (f : Fin N → ℝ) (μ : ℝ) :
    Multiset.count μ (List.ofFn f : Multiset ℝ) =
      #(Finset.univ.filter fun i : Fin N ↦ f i = μ) := by
  classical
  rw [coe_list_ofFn_eq_map_univ, Multiset.count_map]
  simp_rw [eq_comm (a := μ)]
  rw [← Finset.filter_val, Finset.card_def]

private lemma multiset_count_sum {ι : Type*} (s : Finset ι) (F : ι → Multiset ℝ) (x : ℝ) :
    Multiset.count x (∑ j ∈ s, F j) = ∑ j ∈ s, Multiset.count x (F j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, Multiset.count_add, ih]

private lemma multiset_card_sum {ι : Type*} (s : Finset ι) (F : ι → Multiset ℝ) :
    Multiset.card (∑ j ∈ s, F j) = ∑ j ∈ s, Multiset.card (F j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, Multiset.card_add, ih]

private lemma multiset_sum_sum {ι : Type*} (s : Finset ι) (F : ι → Multiset ℝ) :
    (∑ j ∈ s, F j).sum = ∑ j ∈ s, (F j).sum := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, Multiset.sum_add, ih]

/-- **Multiplicity stability under spectral shift bracketing**: if `SpectralLe hA hB t'` and
`SpectralLe hB hA t''`, then the multiplicity of every eigenvalue `μ` drops by at most `t' + t''`.
-/
theorem SpectralLe.count_le_count_of_interlacing {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    {hA : A.IsHermitian} {hB : B.IsHermitian} {t' t'' : ℕ}
    (hAB : SpectralLe hA hB t') (hBA : SpectralLe hB hA t'') (μ : ℝ) :
    Multiset.count μ (List.ofFn hA.eigenvaluesInc : Multiset ℝ) - (t' + t'') ≤
      Multiset.count μ (List.ofFn hB.eigenvaluesInc : Multiset ℝ) := by
  classical
  set M := Fintype.card m; set N := Fintype.card n
  set S_A : Finset (Fin M) := Finset.univ.filter fun i ↦ hA.eigenvaluesInc i = μ
  set S_B : Finset (Fin N) := Finset.univ.filter fun j ↦ hB.eigenvaluesInc j = μ
  rw [count_ofFn_eq_card_filter, count_ofFn_eq_card_filter]
  by_cases hle : #S_A ≤ t' + t''
  · rw [Nat.sub_eq_zero_of_le hle]; exact Nat.zero_le _
  have hlt : t' + t'' < #S_A := Nat.lt_of_not_ge hle
  have hSA_ne : S_A.Nonempty := Finset.card_pos.mp (by omega)
  let I : Finset ℕ := S_A.image Fin.val
  have hI_ne : I.Nonempty := hSA_ne.image Fin.val
  let a : ℕ := I.min' hI_ne; let b : ℕ := I.max' hI_ne
  obtain ⟨ia, hia, hia_val⟩ := Finset.mem_image.mp (I.min'_mem hI_ne)
  obtain ⟨ib, hib, hib_val⟩ := Finset.mem_image.mp (I.max'_mem hI_ne)
  have hfa : hA.eigenvaluesInc ia = μ := (Finset.mem_filter.mp hia).2
  have hfb : hA.eigenvaluesInc ib = μ := (Finset.mem_filter.mp hib).2
  have hab : a ≤ b := I.min'_le b (I.max'_mem hI_ne)
  have hbM : b < M := by dsimp [b]; rw [← hib_val]; exact ib.isLt
  have hI_eq : I = Finset.Icc a b := by
    ext x; simp only [Finset.mem_Icc]
    refine ⟨fun hx ↦ ⟨I.min'_le x hx, I.le_max' x hx⟩, fun ⟨hax, hxb⟩ ↦ ?_⟩
    let ix : Fin M := ⟨x, lt_of_le_of_lt hxb hbM⟩
    have hlow : μ ≤ hA.eigenvaluesInc ix :=
      hfa ▸ hA.eigenvaluesInc_mono (Fin.mk_le_mk.mpr (hia_val.symm ▸ hax))
    have hhi : hA.eigenvaluesInc ix ≤ μ :=
      hfb ▸ hA.eigenvaluesInc_mono (Fin.mk_le_mk.mpr (hib_val.symm ▸ hxb))
    exact Finset.mem_image.mpr ⟨ix, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_antisymm hhi hlow⟩,
      rfl⟩
  have hSA_card : #S_A = b + 1 - a := by
    rw [← Finset.card_image_of_injective S_A Fin.val_injective]
    change #I = b + 1 - a; rw [hI_eq, Nat.card_Icc]
  have hmem_SA : ∀ (k : ℕ) (hk : k < M), a ≤ k → k ≤ b → hA.eigenvaluesInc ⟨k, hk⟩ = μ := by
    intro k hk hak hkb
    obtain ⟨ik, hik, hik_val⟩ := Finset.mem_image.mp (hI_eq.symm ▸ Finset.mem_Icc.mpr ⟨hak, hkb⟩)
    exact (Fin.ext hik_val : ik = ⟨k, hk⟩) ▸ (Finset.mem_filter.mp hik).2
  have hsub : Finset.Icc (a + t') (b - t'') ⊆ S_B.image Fin.val := by
    intro l hl; simp only [Finset.mem_Icc] at hl
    have hl_add : l + t'' ≤ b := by omega
    have hlN : l < N := by have := hBA.card_le; omega
    have hl_sub : l - t' < M := by omega
    have hlow : μ ≤ hB.eigenvaluesInc ⟨l, hlN⟩ := by
      have h1 := hAB.eigenvaluesInc_le (l - t') hl_sub (by omega)
      have heq : (⟨(l - t') + t', by omega⟩ : Fin N) = ⟨l, hlN⟩ := Fin.ext (by dsimp; omega)
      rw [hmem_SA (l - t') hl_sub (by omega) (by omega), heq] at h1; exact h1
    have hhi : hB.eigenvaluesInc ⟨l, hlN⟩ ≤ μ := by
      have h2 := hBA.eigenvaluesInc_le l hlN (lt_of_le_of_lt hl_add hbM)
      rwa [hmem_SA (l + t'') (lt_of_le_of_lt hl_add hbM) (by omega) hl_add] at h2
    exact Finset.mem_image.mpr ⟨⟨l, hlN⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_antisymm hhi hlow⟩, rfl⟩
  calc #S_A - (t' + t'') = (b + 1 - a) - (t' + t'') := by rw [hSA_card]
    _ = b - t'' + 1 - (a + t') := by omega
    _ = #(Finset.Icc (a + t') (b - t'')) := (Nat.card_Icc (a + t') (b - t'')).symm
    _ ≤ #(S_B.image Fin.val) := Finset.card_le_card hsub
    _ = #S_B := Finset.card_image_of_injective S_B Fin.val_injective

private lemma sum_nsmul_le_ofFn_eigenvaluesInc {V : Type*} [Fintype V] [DecidableEq V]
    {B : Matrix V V ℝ} (hB : B.IsHermitian) {J : Type*} [Fintype J]
    {W : J → Type*} [∀ j, Fintype (W j)] [∀ j, DecidableEq (W j)]
    {A : ∀ j, Matrix (W j) (W j) ℝ} (hA : ∀ j, (A j).IsHermitian)
    {t' t'' : J → ℕ} {Λ : J → Finset ℝ} {μ : J → ℕ}
    (hdisj : Pairwise fun j₁ j₂ ↦ Disjoint (Λ j₁) (Λ j₂))
    (hAB : ∀ j, SpectralLe (hA j) hB (t' j)) (hBA : ∀ j, SpectralLe hB (hA j) (t'' j))
    (hcount : ∀ j, ∀ lam ∈ Λ j,
      μ j ≤ Multiset.count lam (List.ofFn (hA j).eigenvaluesInc : Multiset ℝ)) :
    ∑ j : J, (μ j - (t' j + t'' j)) • (Λ j).val ≤
      (List.ofFn hB.eigenvaluesInc : Multiset ℝ) := by
  classical
  rw [Multiset.le_iff_count]; intro x
  have hsum_count :
      Multiset.count x (∑ j : J, (μ j - (t' j + t'' j)) • (Λ j).val) =
        ∑ j : J, (μ j - (t' j + t'' j)) * (if x ∈ Λ j then 1 else 0) := by
    rw [multiset_count_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Multiset.count_nsmul, Multiset.count_eq_of_nodup (Λ j).nodup]
  rw [hsum_count]
  by_cases hx : ∃ j₀ : J, x ∈ Λ j₀
  · obtain ⟨j₀, hx₀⟩ := hx
    have hsingle :
        ∑ j : J, (μ j - (t' j + t'' j)) * (if x ∈ Λ j then 1 else 0) =
          μ j₀ - (t' j₀ + t'' j₀) := by
      rw [Finset.sum_eq_single j₀]
      · simp [hx₀]
      · intro j _ hjne
        have hnot : x ∉ Λ j := fun hxj ↦ Finset.disjoint_left.mp (hdisj hjne) hxj hx₀
        simp [hnot]
      · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
    rw [hsingle]
    exact (Nat.sub_le_sub_right (hcount j₀ x hx₀) (t' j₀ + t'' j₀)).trans
      ((hAB j₀).count_le_count_of_interlacing (hBA j₀) x)
  · push Not at hx
    rw [Finset.sum_eq_zero fun j _ ↦ by simp [hx j]]
    exact Nat.zero_le _

private lemma sum_eigenvaluesInc_eq_trace {V : Type*} [Fintype V] [DecidableEq V]
    {B : Matrix V V ℝ} (hB : B.IsHermitian) :
    ∑ i : Fin (Fintype.card V), hB.eigenvaluesInc i = B.trace := by
  let c : Fin (Fintype.card V) ≃ Fin (Fintype.card V) := Fin.revPerm
  let e : V ≃ Fin (Fintype.card V) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm
  have htr := hB.trace_eq_sum_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id_eq] at htr
  calc ∑ i : Fin (Fintype.card V), hB.eigenvaluesInc i
      = ∑ i : Fin (Fintype.card V), hB.eigenvalues₀ i :=
        Fintype.sum_equiv c _ _ fun i ↦ by simp [c, IsHermitian.eigenvaluesInc_def]
    _ = ∑ v : V, hB.eigenvalues v :=
        (Fintype.sum_equiv e _ _ fun v ↦ by simp [e, Matrix.IsHermitian.eigenvalues]).symm
    _ = B.trace := htr.symm

/-- **Exhaustive spectral determination**: if pairwise disjoint eigenvalue blocks `Λ j` of
Hermitian matrices `A j` bracket `B` via `SpectralLe (hA j) hB (t' j)` and `SpectralLe hB (hA j)
(t'' j)` with saturated total cardinality `Fintype.card V = ∑ j, (μ j - (t' j + t'' j)) * #(Λ j)`,
then the spectrum multiset of `B` is determined completely by those blocks. -/
theorem eq_sum_nsmul_of_spectral_bracketing {V : Type*} [Fintype V] [DecidableEq V]
    {B : Matrix V V ℝ} (hB : B.IsHermitian) {J : Type*} [Fintype J]
    {W : J → Type*} [∀ j, Fintype (W j)] [∀ j, DecidableEq (W j)]
    {A : ∀ j, Matrix (W j) (W j) ℝ} (hA : ∀ j, (A j).IsHermitian)
    {t' t'' : J → ℕ} {Λ : J → Finset ℝ} {μ : J → ℕ}
    (hdisj : Pairwise fun j₁ j₂ ↦ Disjoint (Λ j₁) (Λ j₂))
    (hAB : ∀ j, SpectralLe (hA j) hB (t' j)) (hBA : ∀ j, SpectralLe hB (hA j) (t'' j))
    (hcount : ∀ j, ∀ lam ∈ Λ j,
      μ j ≤ Multiset.count lam (List.ofFn (hA j).eigenvaluesInc : Multiset ℝ))
    (hcard : Fintype.card V = ∑ j : J, (μ j - (t' j + t'' j)) * #(Λ j)) :
    (List.ofFn hB.eigenvaluesInc : Multiset ℝ) =
      ∑ j : J, (μ j - (t' j + t'' j)) • (Λ j).val := by
  classical
  have hle := sum_nsmul_le_ofFn_eigenvaluesInc hB hA hdisj hAB hBA hcount
  refine (Multiset.eq_of_le_of_card_le hle ?_).symm
  have hcardS : Multiset.card (∑ j : J, (μ j - (t' j + t'' j)) • (Λ j).val) =
      ∑ j : J, (μ j - (t' j + t'' j)) * #(Λ j) := by
    rw [multiset_card_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Multiset.card_nsmul, Finset.card_val]
  rw [hcardS, ← hcard]; simp

/-- **Single-missing-eigenvalue trace recovery**: when the saturated spectral blocks from
`Matrix.eq_sum_nsmul_of_spectral_bracketing` account for `Fintype.card V - 1` eigenvalues, the
remaining eigenvalue of `B` is recovered by subtracting the block sum from `B.trace`. -/
theorem eq_trace_sub_sum_of_one_missing {V : Type*} [Fintype V] [DecidableEq V]
    {B : Matrix V V ℝ} (hB : B.IsHermitian) {J : Type*} [Fintype J]
    {W : J → Type*} [∀ j, Fintype (W j)] [∀ j, DecidableEq (W j)]
    {A : ∀ j, Matrix (W j) (W j) ℝ} (hA : ∀ j, (A j).IsHermitian)
    {t' t'' : J → ℕ} {Λ : J → Finset ℝ} {μ : J → ℕ}
    (hdisj : Pairwise fun j₁ j₂ ↦ Disjoint (Λ j₁) (Λ j₂))
    (hμ : ∀ j, t' j + t'' j < μ j)
    (hAB : ∀ j, SpectralLe (hA j) hB (t' j)) (hBA : ∀ j, SpectralLe hB (hA j) (t'' j))
    (hcount : ∀ j, ∀ lam ∈ Λ j,
      μ j ≤ Multiset.count lam (List.ofFn (hA j).eigenvaluesInc : Multiset ℝ))
    (hcard : (∑ j : J, (μ j - (t' j + t'' j)) * #(Λ j)) + 1 = Fintype.card V) :
    (List.ofFn hB.eigenvaluesInc : Multiset ℝ) =
      (B.trace - ∑ j : J, ((μ j - (t' j + t'' j)) : ℝ) * ∑ lam ∈ Λ j, lam) ::ₘ
        ∑ j : J, (μ j - (t' j + t'' j)) • (Λ j).val := by
  classical
  let S : Multiset ℝ := ∑ j : J, (μ j - (t' j + t'' j)) • (Λ j).val
  let M : Multiset ℝ := (List.ofFn hB.eigenvaluesInc : Multiset ℝ)
  have hle : S ≤ M := sum_nsmul_le_ofFn_eigenvaluesInc hB hA hdisj hAB hBA hcount
  have hcardS : Multiset.card S = ∑ j : J, (μ j - (t' j + t'' j)) * #(Λ j) := by
    simp only [S, multiset_card_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Multiset.card_nsmul, Finset.card_val]
  have hsub_card : Multiset.card (M - S) = 1 := by
    rw [Multiset.card_sub hle, show Multiset.card M = Fintype.card V by simp [M], hcardS, ← hcard]
    omega
  obtain ⟨r, hr⟩ := Multiset.card_eq_one.mp hsub_card
  have hM_eq : M = r ::ₘ S := by rw [← Multiset.sub_add_cancel hle, hr, Multiset.singleton_add]
  have hsumM : M.sum = B.trace := by
    rw [show M = (Finset.univ : Finset (Fin (Fintype.card V))).val.map hB.eigenvaluesInc from
      coe_list_ofFn_eq_map_univ _]
    exact sum_eigenvaluesInc_eq_trace hB
  have hsumS : S.sum = ∑ j : J, ((μ j - (t' j + t'' j)) : ℝ) * ∑ lam ∈ Λ j, lam := by
    simp only [S, multiset_sum_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Multiset.sum_nsmul, nsmul_eq_mul, Nat.cast_sub (hμ j).le, Nat.cast_add,
      Finset.sum_eq_multiset_sum, Multiset.map_id']
  have hsum_eq := congrArg Multiset.sum hM_eq
  rw [hsumM, Multiset.sum_cons, hsumS] at hsum_eq
  have hr_eq : r = B.trace - ∑ j : J, ((μ j - (t' j + t'' j)) : ℝ) * ∑ lam ∈ Λ j, lam := by
    linarith
  rwa [← hr_eq]

end SpectralDetermination

end Matrix

namespace SimpleGraph

/-! ### 2. Simple Vertex Contractions and Normalized Laplacian Interlacing -/

section Contraction

variable {V : Type*}

/-- The vertex-contraction graph `G.contractVertices r` on `Quotient r` induced by an equivalence
relation `r : Setoid V`: two distinct equivalence classes are adjacent iff an edge of `G` connects
a representative of the first class to a representative of the second. -/
def contractVertices (G : SimpleGraph V) (r : Setoid V) : SimpleGraph (Quotient r) where
  Adj q₁ q₂ := q₁ ≠ q₂ ∧ ∃ u v, Quotient.mk r u = q₁ ∧ Quotient.mk r v = q₂ ∧ G.Adj u v
  symm := ⟨fun _ _ ⟨hne, u, v, hu, hv, hadj⟩ ↦ ⟨hne.symm, v, u, hv, hu, hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `SimpleGraph.contractVertices` adjacency. -/
theorem contractVertices_def (G : SimpleGraph V) (r : Setoid V) :
    (G.contractVertices r).Adj = fun q₁ q₂ ↦
      q₁ ≠ q₂ ∧ ∃ u v, Quotient.mk r u = q₁ ∧ Quotient.mk r v = q₂ ∧ G.Adj u v := rfl

/-- Characterization of adjacency in `G.contractVertices r`. -/
@[simp, grind =]
theorem contractVertices_adj (G : SimpleGraph V) (r : Setoid V) (q₁ q₂ : Quotient r) :
    (G.contractVertices r).Adj q₁ q₂ ↔
      q₁ ≠ q₂ ∧ ∃ u v, Quotient.mk r u = q₁ ∧ Quotient.mk r v = q₂ ∧ G.Adj u v := Iff.rfl

/-- Decidable adjacency on `G.contractVertices r` when `V` is finite and `Quotient r` has decidable
equality. -/
instance instDecidableRelContractVerticesAdj [Fintype V] (G : SimpleGraph V) (r : Setoid V)
    [DecidableEq (Quotient r)] [DecidableRel G.Adj] :
    DecidableRel (G.contractVertices r).Adj :=
  fun q₁ q₂ ↦ inferInstanceAs <| Decidable
    (q₁ ≠ q₂ ∧ ∃ u v, Quotient.mk r u = q₁ ∧ Quotient.mk r v = q₂ ∧ G.Adj u v)

/-- Adjacency characterization for quotient representatives in `G.contractVertices r`. -/
theorem Quotient.mk_contractVertices_adj (G : SimpleGraph V) (r : Setoid V) (u v : V) :
    (G.contractVertices r).Adj (Quotient.mk r u) (Quotient.mk r v) ↔
      ¬ r.r u v ∧ ∃ u' v', r.r u' u ∧ r.r v' v ∧ G.Adj u' v' := by
  simp only [contractVertices_adj, ne_eq, Quotient.eq]

/-- A simple contraction `(G, r)` is a vertex equivalence relation `r` on `G` that collapses no
edges into self-loops and creates no parallel edges between distinct equivalence classes. -/
def IsSimpleContraction (G : SimpleGraph V) (r : Setoid V) : Prop :=
  (∀ u v, r.r u v → ¬ G.Adj u v) ∧
    (∀ u₁ v₁ u₂ v₂, G.Adj u₁ v₁ → G.Adj u₂ v₂ → r.r u₁ u₂ → r.r v₁ v₂ → u₁ = u₂ ∧ v₁ = v₂)

/-- Definitional expansion of `SimpleGraph.IsSimpleContraction`. -/
theorem isSimpleContraction_def (G : SimpleGraph V) (r : Setoid V) :
    G.IsSimpleContraction r = ((∀ u v, r.r u v → ¬ G.Adj u v) ∧
      (∀ u₁ v₁ u₂ v₂, G.Adj u₁ v₁ → G.Adj u₂ v₂ → r.r u₁ u₂ → r.r v₁ v₂ → u₁ = u₂ ∧ v₁ = v₂)) :=
  rfl

/-- Characterization of `SimpleGraph.IsSimpleContraction`. -/
@[simp, grind =]
theorem isSimpleContraction_iff (G : SimpleGraph V) (r : Setoid V) :
    G.IsSimpleContraction r ↔ (∀ u v, r.r u v → ¬ G.Adj u v) ∧
      (∀ u₁ v₁ u₂ v₂, G.Adj u₁ v₁ → G.Adj u₂ v₂ → r.r u₁ u₂ → r.r v₁ v₂ → u₁ = u₂ ∧ v₁ = v₂) :=
  Iff.rfl

/-- Quotient edge image membership for a simple contraction. -/
theorem IsSimpleContraction.map_quotientMk_mem_edgeSet {G : SimpleGraph V} {r : Setoid V}
    (hr : G.IsSimpleContraction r) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    e.map (Quotient.mk r) ∈ (G.contractVertices r).edgeSet := by
  induction e using Sym2.ind with | _ u v =>
    have hadj : G.Adj u v := G.mem_edgeSet.mp he
    exact (G.contractVertices r).mem_edgeSet.mpr
      ⟨fun hq ↦ hr.1 u v (Quotient.eq.mp hq) hadj, u, v, rfl, rfl, hadj⟩

/-- Injectivity of the quotient edge map on `G.edgeSet` under a simple contraction. -/
theorem IsSimpleContraction.map_quotientMk_injOn_edgeSet {G : SimpleGraph V} {r : Setoid V}
    (hr : G.IsSimpleContraction r) : Set.InjOn (Sym2.map (Quotient.mk r)) G.edgeSet := by
  intro e₁ he₁ e₂ he₂ heq
  induction e₁ using Sym2.ind with | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with | _ u₂ v₂ =>
      have hadj₁ : G.Adj u₁ v₁ := G.mem_edgeSet.mp he₁
      have hadj₂ : G.Adj u₂ v₂ := G.mem_edgeSet.mp he₂
      simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk,
        Quotient.eq] at heq ⊢
      rcases heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact Or.inl (hr.2 u₁ v₁ u₂ v₂ hadj₁ hadj₂ hu hv)
      · exact Or.inr (hr.2 u₁ v₁ v₂ u₂ hadj₁ hadj₂.symm hu hv)

/-- Exact edge bijection `(G.contractVertices r).edgeSet ≃ G.edgeSet` for a simple contraction. -/
noncomputable def IsSimpleContraction.edgeSetEquiv {G : SimpleGraph V} {r : Setoid V}
    (hr : G.IsSimpleContraction r) :
    (G.contractVertices r).edgeSet ≃ G.edgeSet :=
  let f : G.edgeSet → (G.contractVertices r).edgeSet :=
    fun e ↦ ⟨e.val.map (Quotient.mk r), hr.map_quotientMk_mem_edgeSet e.property⟩
  (Equiv.ofBijective f
    ⟨fun ⟨_, he₁⟩ ⟨_, he₂⟩ h ↦
      Subtype.ext (hr.map_quotientMk_injOn_edgeSet he₁ he₂ (congrArg Subtype.val h)),
     fun ⟨e', he'⟩ ↦ by
       induction e' using Sym2.ind with
       | _ q₁ q₂ =>
         obtain ⟨_, u, v, rfl, rfl, hadj⟩ := (G.contractVertices r).mem_edgeSet.mp he'
         exact ⟨⟨s(u, v), G.mem_edgeSet.mpr hadj⟩, Subtype.ext rfl⟩⟩).symm

/-- A simple contraction preserves the total number of edges. -/
theorem IsSimpleContraction.card_edgeFinset_contractVertices [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : Setoid V} [Fintype (Quotient r)]
    [DecidableRel (G.contractVertices r).Adj] (hr : G.IsSimpleContraction r) :
    #(G.contractVertices r).edgeFinset = #G.edgeFinset := by
  classical
  rw [edgeFinset_card, edgeFinset_card]
  exact Fintype.card_congr hr.edgeSetEquiv

/-- Degree summation formula for simple contractions: the degree of each contracted class `q`
equals the sum of `G.degree v` over vertices `v` in the fiber of `q`. -/
theorem IsSimpleContraction.degree_contractVertices [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : Setoid V} [Fintype (Quotient r)] [DecidableEq (Quotient r)]
    [DecidableRel (G.contractVertices r).Adj]
    (hr : G.IsSimpleContraction r) (q : Quotient r) :
    (G.contractVertices r).degree q =
      ∑ v ∈ Finset.univ.filter (fun v ↦ Quotient.mk r v = q), G.degree v := by
  classical
  rw [← card_neighborFinset_eq_degree]
  let S := (Finset.univ.filter (fun v : V ↦ Quotient.mk r v = q)).sigma fun v ↦ G.neighborFinset v
  have hS_card : #S = ∑ v ∈ Finset.univ.filter (fun v ↦ Quotient.mk r v = q), G.degree v := by
    rw [Finset.card_sigma]; exact Finset.sum_congr rfl fun v _ ↦ G.card_neighborFinset_eq_degree v
  rw [← hS_card]; symm
  refine Finset.card_bij (fun p _ ↦ Quotient.mk r p.2) ?_ ?_ ?_
  · rintro ⟨v, w⟩ hp
    simp only [S, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_neighborFinset] at hp ⊢
    exact ⟨fun hq ↦ hr.1 v w (Quotient.eq.mp (hp.1.trans hq)) hp.2, v, w, hp.1, rfl, hp.2⟩
  · rintro ⟨v₁, w₁⟩ hp₁ ⟨v₂, w₂⟩ hp₂ hq
    simp only [S, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_neighborFinset] at hp₁ hp₂
    obtain ⟨rfl, rfl⟩ := hr.2 v₁ w₁ v₂ w₂ hp₁.2 hp₂.2
      (Quotient.eq.mp (hp₁.1.trans hp₂.1.symm)) (Quotient.eq.mp hq)
    rfl
  · intro q' hq'; rw [mem_neighborFinset] at hq'
    obtain ⟨_, v, w, hvq, rfl, hvw⟩ := hq'
    exact ⟨⟨v, w⟩, by simp only [S, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_neighborFinset]; exact ⟨hvq, hvw⟩, rfl⟩

/-- A simple contraction of a graph with positive vertex degrees preserves positive degrees. -/
theorem IsSimpleContraction.degree_pos_contractVertices [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : Setoid V} [Fintype (Quotient r)]
    [DecidableRel (G.contractVertices r).Adj]
    (hr : G.IsSimpleContraction r) (hdeg : ∀ v, 0 < G.degree v) (q : Quotient r) :
    0 < (G.contractVertices r).degree q := by
  classical
  obtain ⟨v, rfl⟩ := Quotient.exists_rep q
  rw [hr.degree_contractVertices (Quotient.mk r v)]
  have hmem : v ∈ Finset.univ.filter (fun u : V ↦ Quotient.mk r u = Quotient.mk r v) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩
  exact lt_of_lt_of_le (hdeg v) (Finset.single_le_sum (fun x _ ↦ Nat.zero_le (G.degree x)) hmem)

/-- Degree-weighted pullback linear map `(Quotient r → ℝ) →ₗ[ℝ] (V → ℝ)` associated with a vertex
contraction, scaling `y ([v])` by `√(deg_G(v) / deg_{G/r}([v]))`. -/
noncomputable def contractionPullbackLM [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Setoid V) [Fintype (Quotient r)] [DecidableRel (G.contractVertices r).Adj] :
    (Quotient r → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun y v :=
    Real.sqrt ((G.degree v : ℝ) / ((G.contractVertices r).degree (Quotient.mk r v) : ℝ)) *
      y (Quotient.mk r v)
  map_add' y₁ y₂ := by ext v; simp [mul_add]
  map_smul' c y := by ext v; simp [mul_left_comm]

/-- Definitional expansion of `SimpleGraph.contractionPullbackLM`. -/
theorem contractionPullbackLM_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Setoid V) [Fintype (Quotient r)] [DecidableRel (G.contractVertices r).Adj]
    (y : Quotient r → ℝ) (v : V) :
    G.contractionPullbackLM r y v =
      Real.sqrt ((G.degree v : ℝ) / ((G.contractVertices r).degree (Quotient.mk r v) : ℝ)) *
        y (Quotient.mk r v) := rfl

/-- Evaluation formula for `SimpleGraph.contractionPullbackLM`. -/
@[simp, grind =]
theorem contractionPullbackLM_apply [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Setoid V) [Fintype (Quotient r)] [DecidableRel (G.contractVertices r).Adj]
    (y : Quotient r → ℝ) (v : V) :
    G.contractionPullbackLM r y v =
      Real.sqrt ((G.degree v : ℝ) / ((G.contractVertices r).degree (Quotient.mk r v) : ℝ)) *
        y (Quotient.mk r v) := rfl

/-- Under a simple contraction with positive quotient degrees, `SimpleGraph.contractionPullbackLM`
preserves the Euclidean dot product `dotProduct y y`. -/
theorem IsSimpleContraction.dotProduct_contractionPullbackLM [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : Setoid V} [Fintype (Quotient r)]
    [DecidableRel (G.contractVertices r).Adj]
    (hr : G.IsSimpleContraction r) (hdeg : ∀ q, 0 < (G.contractVertices r).degree q)
    (y : Quotient r → ℝ) :
    dotProduct (G.contractionPullbackLM r y) (G.contractionPullbackLM r y) = dotProduct y y := by
  classical
  simp only [dotProduct, contractionPullbackLM_apply]
  have hsq : ∀ v : V,
      (Real.sqrt ((G.degree v : ℝ) / ((G.contractVertices r).degree (Quotient.mk r v) : ℝ)) *
        y (Quotient.mk r v)) ^ 2 =
      ((G.degree v : ℝ) / ((G.contractVertices r).degree (Quotient.mk r v) : ℝ)) *
        (y (Quotient.mk r v)) ^ 2 := fun v ↦ by
    have hn : 0 ≤ (G.degree v : ℝ) / ((G.contractVertices r).degree (Quotient.mk r v) : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    rw [mul_pow, Real.sq_sqrt hn]
  simp_rw [← sq, hsq, ← Finset.sum_fiberwise Finset.univ (Quotient.mk r)]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hdeg_q : ((G.contractVertices r).degree q : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hdeg q)).ne'
  calc ∑ v ∈ Finset.univ.filter (fun v ↦ Quotient.mk r v = q),
        ((G.degree v : ℝ) / ((G.contractVertices r).degree (Quotient.mk r v) : ℝ)) *
          (y (Quotient.mk r v)) ^ 2
      = ∑ v ∈ Finset.univ.filter (fun v ↦ Quotient.mk r v = q),
          ((G.degree v : ℝ) / ((G.contractVertices r).degree q : ℝ)) * (y q) ^ 2 :=
        Finset.sum_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2]
    _ = ((∑ v ∈ Finset.univ.filter (fun v ↦ Quotient.mk r v = q), (G.degree v : ℝ)) /
          ((G.contractVertices r).degree q : ℝ)) * (y q) ^ 2 := by
        rw [← Finset.sum_mul, ← Finset.sum_div]
    _ = (((G.contractVertices r).degree q : ℝ) / ((G.contractVertices r).degree q : ℝ)) *
          (y q) ^ 2 := by rw [← Nat.cast_sum, ← hr.degree_contractVertices q]
    _ = (y q) ^ 2 := by rw [div_self hdeg_q, one_mul]

/-- At any non-isolated vertex `v`, `SimpleGraph.contractionPullbackLM` preserves the
normalized coordinate ratio `y v / √(deg v)`. -/
theorem contractionPullbackLM_div_sqrt_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Setoid V) [Fintype (Quotient r)] [DecidableRel (G.contractVertices r).Adj]
    (y : Quotient r → ℝ) {v : V} (hv : 0 < G.degree v) :
    G.contractionPullbackLM r y v / Real.sqrt (G.degree v) =
      y (Quotient.mk r v) / Real.sqrt ((G.contractVertices r).degree (Quotient.mk r v)) := by
  have hv_ne : Real.sqrt (G.degree v) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hv)).ne'
  rw [contractionPullbackLM_apply, Real.sqrt_div (Nat.cast_nonneg _), div_mul_eq_mul_div,
    mul_div_assoc, mul_div_right_comm, div_self hv_ne, one_mul]

/-- Along any edge `G.Adj u v`, `SimpleGraph.contractionPullbackLM` preserves the normalized
endpoint difference. -/
theorem contractionPullbackLM_sub_of_adj [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Setoid V) [Fintype (Quotient r)] [DecidableRel (G.contractVertices r).Adj]
    (y : Quotient r → ℝ) {u v : V} (huv : G.Adj u v) :
    G.contractionPullbackLM r y u / Real.sqrt (G.degree u) -
      G.contractionPullbackLM r y v / Real.sqrt (G.degree v) =
      y (Quotient.mk r u) / Real.sqrt ((G.contractVertices r).degree (Quotient.mk r u)) -
        y (Quotient.mk r v) / Real.sqrt ((G.contractVertices r).degree (Quotient.mk r v)) := by
  rw [contractionPullbackLM_div_sqrt_degree G r y huv.degree_pos_left,
    contractionPullbackLM_div_sqrt_degree G r y huv.degree_pos_right]

/-- Unconditional quadratic-form identity: for a simple contraction,
`SimpleGraph.contractionPullbackLM` pulls back the normalized Laplacian quadratic form of `G` to
that of `G.contractVertices r`. -/
theorem IsSimpleContraction.dotProduct_normLapMatrix_mulVec_contractionPullbackLM [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {r : Setoid V}
    [Fintype (Quotient r)] [DecidableEq (Quotient r)] [DecidableRel (G.contractVertices r).Adj]
    (hr : G.IsSimpleContraction r) (y : Quotient r → ℝ) :
    dotProduct (G.contractionPullbackLM r y) (G.normLapMatrix *ᵥ G.contractionPullbackLM r y) =
      dotProduct y ((G.contractVertices r).normLapMatrix *ᵥ y) := by
  rw [G.dotProduct_normLapMatrix_mulVec_eq_sum_edgeFinset,
    (G.contractVertices r).dotProduct_normLapMatrix_mulVec_eq_sum_edgeFinset]
  refine Finset.sum_bij (fun e _ ↦ e.map (Quotient.mk r)) ?_ ?_ ?_ ?_
  · intro e he; rw [mem_edgeFinset] at he ⊢; exact hr.map_quotientMk_mem_edgeSet he
  · intro e₁ he₁ e₂ he₂ heq
    rw [mem_edgeFinset] at he₁ he₂; exact hr.map_quotientMk_injOn_edgeSet he₁ he₂ heq
  · intro e' he'; rw [mem_edgeFinset] at he'
    induction e' using Sym2.ind with | _ q₁ q₂ =>
      obtain ⟨_, u, v, rfl, rfl, hadj⟩ := (G.contractVertices r).mem_edgeSet.mp he'
      exact ⟨s(u, v), G.mem_edgeFinset.mpr hadj, rfl⟩
  · intro e he; rw [mem_edgeFinset] at he
    induction e using Sym2.ind with | _ u v =>
      simp only [Sym2.map_mk, Sym2.lift_mk]
      rw [contractionPullbackLM_sub_of_adj G r y (G.mem_edgeSet.mp he)]

/-- Injectivity of `SimpleGraph.contractionPullbackLM` under a simple contraction with positive
quotient degrees. -/
theorem IsSimpleContraction.contractionPullbackLM_injective [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : Setoid V} [Fintype (Quotient r)]
    [DecidableRel (G.contractVertices r).Adj]
    (hr : G.IsSimpleContraction r) (hdeg : ∀ q, 0 < (G.contractVertices r).degree q) :
    Function.Injective (G.contractionPullbackLM r) := by
  rw [injective_iff_map_eq_zero]; intro y hy
  have hdot := hr.dotProduct_contractionPullbackLM hdeg y; rw [hy, dotProduct_zero] at hdot
  ext q; exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦
    mul_self_nonneg (y p)).mp hdot.symm q (Finset.mem_univ q))

/-- Generic quadratic-form interlacing under a simple contraction: any Hermitian matrices `B` on
`Quotient r` and `A` on `V` whose quadratic forms agree under `SimpleGraph.contractionPullbackLM`
satisfy `Matrix.Interlaces hB hA`. -/
theorem IsSimpleContraction.interlaces_of_dotProduct_eq [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : Setoid V}
    [Fintype (Quotient r)] [DecidableEq (Quotient r)] [DecidableRel (G.contractVertices r).Adj]
    (hr : G.IsSimpleContraction r) (hdeg : ∀ q, 0 < (G.contractVertices r).degree q)
    {B : Matrix (Quotient r) (Quotient r) ℝ} {A : Matrix V V ℝ}
    (hB : B.IsHermitian) (hA : A.IsHermitian)
    (hquad : ∀ y : Quotient r → ℝ,
      dotProduct (G.contractionPullbackLM r y) (A *ᵥ G.contractionPullbackLM r y) =
        dotProduct y (B *ᵥ y)) :
    Matrix.Interlaces hB hA := by
  have hray : ∀ y : Quotient r → ℝ,
      Matrix.rayleighQuotient A (G.contractionPullbackLM r y) = Matrix.rayleighQuotient B y :=
    fun y ↦ by rw [Matrix.rayleighQuotient_def, Matrix.rayleighQuotient_def, hquad y,
      hr.dotProduct_contractionPullbackLM hdeg y]
  exact Matrix.Interlaces.of_rayleighQuotient_bounds hB hA
    (hr.contractionPullbackLM_injective hdeg) (hr.contractionPullbackLM_injective hdeg)
    (fun y _ ↦ le_of_eq (hray y)) (fun y _ ↦ le_of_eq (hray y).symm)

/-- **Normalized Laplacian contraction interlacing**: for any simple contraction `(G, r)` of a
finite simple graph without isolated vertices, the normalized Laplacian eigenvalues of
`G.contractVertices r` interlace those of `G`. -/
theorem IsSimpleContraction.interlaces_normLapMatrix [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : Setoid V}
    [Fintype (Quotient r)] [DecidableEq (Quotient r)] [DecidableRel (G.contractVertices r).Adj]
    (hr : G.IsSimpleContraction r) (hdeg : ∀ v, 0 < G.degree v) :
    Matrix.Interlaces (G.contractVertices r).isHermitian_normLapMatrix
      G.isHermitian_normLapMatrix :=
  hr.interlaces_of_dotProduct_eq (hr.degree_pos_contractVertices hdeg)
    (G.contractVertices r).isHermitian_normLapMatrix G.isHermitian_normLapMatrix
    hr.dotProduct_normLapMatrix_mulVec_contractionPullbackLM

end Contraction

/-! ### 3. Concrete `[Nontrivial]` and Sharpness Witnesses on `Fin 4` -/

section Witnesses

/-- Equivalence relation on `Fin 4` merging the two outer vertices `0` and `3` while keeping `1`
and `2` as singletons. -/
@[instance_reducible]
def pathFourContractSetoid : Setoid (Fin 4) where
  r u v := u = v ∨ (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0)
  iseqv := ⟨fun _ ↦ Or.inl rfl,
    fun h ↦ h.elim (fun h ↦ Or.inl h.symm)
      (fun h ↦ Or.inr (h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
        (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩))),
    fun hxy hyz ↦ by
      rcases hxy with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hyz
      · rcases hyz with rfl | ⟨h, _⟩ | ⟨_, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · cases h
        · exact Or.inl rfl
      · rcases hyz with rfl | ⟨_, rfl⟩ | ⟨h, _⟩
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inl rfl
        · cases h⟩

instance instDecidableRelPathFourContractSetoid : DecidableRel pathFourContractSetoid.r :=
  fun u v ↦ inferInstanceAs <| Decidable (u = v ∨ (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0))

private lemma pathGraph_four_adj_cases {u v : Fin 4} (h : (pathGraph 4).Adj u v) :
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) := by
  fin_cases u <;> fin_cases v <;> simp_all [pathGraph_adj]

/-- Positive witness: merging the two pendant endpoints `0` and `3` of `pathGraph 4` defines a
simple contraction. -/
theorem isSimpleContraction_pathGraph_four :
    (pathGraph 4).IsSimpleContraction pathFourContractSetoid := by
  refine ⟨fun u v hr hadj ↦ ?_, fun u₁ v₁ u₂ v₂ h₁ h₂ hu hv ↦ ?_⟩
  · rcases hr with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (pathGraph 4).loopless.irrefl u hadj
    · exact absurd hadj (by decide)
    · exact absurd hadj (by decide)
  · rcases pathGraph_four_adj_cases h₁ with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases pathGraph_four_adj_cases h₂ with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · change _ = _ ∨ (_ = 0 ∧ _ = 3) ∨ (_ = 3 ∧ _ = 0) at hu hv
      simp at hu hv ⊢

/-- Positive contraction interlacing witness: contracting the two pendant vertices of `pathGraph 4`
yields a simple contraction whose normalized Laplacian eigenvalues interlace those of `pathGraph 4`.
-/
theorem interlaces_normLapMatrix_pathGraph_four_contractVertices :
    ∀ [DecidableEq (Quotient pathFourContractSetoid)],
    Matrix.Interlaces
      ((pathGraph 4).contractVertices pathFourContractSetoid).isHermitian_normLapMatrix
      (pathGraph 4).isHermitian_normLapMatrix := by
  intro _; exact isSimpleContraction_pathGraph_four.interlaces_normLapMatrix fun v ↦ by
    fin_cases v <;> decide

/-- Equivalence relation on `Fin 4` merging the two non-adjacent vertices `0` and `3` of
`SimpleGraph.diamondGraph`. -/
abbrev diamondSetoid : Setoid (Fin 4) := pathFourContractSetoid

/-- Every vertex of `SimpleGraph.diamondGraph` has positive degree (`2` or `3`). -/
theorem forall_degree_pos_diamondGraph : ∀ v : Fin 4, 0 < diamondGraph.degree v := fun v ↦ by
  fin_cases v <;> decide

/-- Merging `0` and `3` in `SimpleGraph.diamondGraph` collapses no edge into a self-loop. -/
theorem diamondSetoid_not_adj :
    ∀ u v : Fin 4, diamondSetoid.r u v → ¬ diamondGraph.Adj u v := fun u v hr hadj ↦ by
  rcases hr with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact diamondGraph.loopless.irrefl u hadj
  · exact absurd hadj (by decide)
  · exact absurd hadj (by decide)

/-- Merging `0` and `3` in `SimpleGraph.diamondGraph` fails `SimpleGraph.IsSimpleContraction`
because `0 ~ 1` and `3 ~ 1` create parallel edges. -/
theorem not_isSimpleContraction_diamondGraph :
    ¬ diamondGraph.IsSimpleContraction diamondSetoid := fun h ↦
  (by decide : (0 : Fin 4) ≠ 3) (h.2 0 1 3 1 (by decide) (by decide)
    (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Or.inl rfl)).1

private lemma exists_mem_ne_zero_of_one_le_finrank {n : Type*} (F : Submodule ℝ (n → ℝ))
    (hpos : 1 ≤ Module.finrank ℝ F) : ∃ x ∈ F, x ≠ 0 :=
  Submodule.exists_mem_ne_zero_of_ne_bot fun h0 ↦ by subst h0; simp at hpos

private lemma eigenvaluesInc_le_of_finrank_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) {j : Fin (Fintype.card n)}
    (F : Submodule ℝ (n → ℝ)) (hF : Module.finrank ℝ F = j.val + 1)
    {c : ℝ} (hc : ∀ x ∈ F, x ≠ 0 → Matrix.rayleighQuotient A x ≤ c) :
    hA.eigenvaluesInc j ≤ c := by
  rw [hA.eigenvaluesInc_eq_minMaxFunctional j, Matrix.minMaxFunctional_def]
  obtain ⟨m, hm⟩ := hA.bddBelow_rayleighQuotient ⊤
  have hbdd : BddBelow {r : ℝ | ∃ G : Submodule ℝ (n → ℝ), Module.finrank ℝ G = j.val + 1 ∧
      Matrix.subspaceSupNonZero (Matrix.rayleighQuotient A) G = r} := by
    refine ⟨m, fun _ ⟨G, hG, hr⟩ ↦ hr ▸ ?_⟩
    obtain ⟨x, hxG, hx0⟩ := exists_mem_ne_zero_of_one_le_finrank G (by omega)
    exact (hm ⟨x, trivial, hx0, rfl⟩).trans
      (le_csSup (hA.bddAbove_rayleighQuotient G) ⟨x, hxG, hx0, rfl⟩)
  obtain ⟨x₀, hx₀F, hx₀0⟩ := exists_mem_ne_zero_of_one_le_finrank F (by omega)
  exact (csInf_le hbdd ⟨F, hF, rfl⟩).trans
    (csSup_le ⟨_, x₀, hx₀F, hx₀0, rfl⟩ fun _ ⟨x, hxF, hx0, hr⟩ ↦ hr ▸ hc x hxF hx0)

private lemma le_eigenvaluesInc_of_finrank_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) {j : Fin (Fintype.card n)}
    (W : Submodule ℝ (n → ℝ)) (hW : Module.finrank ℝ W = Fintype.card n - j.val)
    {c : ℝ} (hc : ∀ x ∈ W, x ≠ 0 → c ≤ Matrix.rayleighQuotient A x) :
    c ≤ hA.eigenvaluesInc j := by
  rw [hA.eigenvaluesInc_eq_maxMinFunctional j, Matrix.maxMinFunctional_def]
  obtain ⟨M, hM⟩ := hA.bddAbove_rayleighQuotient ⊤
  have hbdd : BddAbove {r : ℝ | ∃ G : Submodule ℝ (n → ℝ),
      Module.finrank ℝ G = Fintype.card n - j.val ∧
        Matrix.subspaceInfNonZero (Matrix.rayleighQuotient A) G = r} := by
    refine ⟨M, fun _ ⟨G, hG, hr⟩ ↦ hr ▸ ?_⟩
    obtain ⟨x, hxG, hx0⟩ := exists_mem_ne_zero_of_one_le_finrank G (by have := j.isLt; omega)
    exact (csInf_le (hA.bddBelow_rayleighQuotient G) ⟨x, hxG, hx0, rfl⟩).trans
      (hM ⟨x, trivial, hx0, rfl⟩)
  obtain ⟨x₀, hx₀W, hx₀0⟩ := exists_mem_ne_zero_of_one_le_finrank W (by have := j.isLt; omega)
  have hinf : c ≤ Matrix.subspaceInfNonZero (Matrix.rayleighQuotient A) W :=
    le_csInf ⟨_, x₀, hx₀W, hx₀0, rfl⟩ fun _ ⟨x, hxW, hx0, hr⟩ ↦ hr ▸ hc x hxW hx0
  exact hinf.trans (le_csSup hbdd ⟨W, hW, rfl⟩)

private lemma card_quotient_diamondSetoid : Fintype.card (Quotient diamondSetoid) = 3 := by
  let e : Fin 3 ≃ Quotient diamondSetoid :=
    Equiv.ofBijective (fun i : Fin 3 ↦ Quotient.mk diamondSetoid i.castSucc)
      ⟨fun i j hij ↦ by
        have hr : diamondSetoid.r i.castSucc j.castSucc := Quotient.eq.mp hij
        fin_cases i <;> fin_cases j <;> rcases hr with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all,
       fun q ↦ by
         obtain ⟨v, rfl⟩ := Quotient.exists_rep q
         fin_cases v <;> dsimp
         exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨0, Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩]⟩
  exact (Fintype.card_congr e).symm.trans (Fintype.card_fin 3)

private lemma diamond_contract_adj_iff (q₁ q₂ : Quotient diamondSetoid) :
    (diamondGraph.contractVertices diamondSetoid).Adj q₁ q₂ ↔ q₁ ≠ q₂ := by
  obtain ⟨v₁, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨v₂, rfl⟩ := Quotient.exists_rep q₂
  refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, ?_⟩⟩
  fin_cases v₁ <;> fin_cases v₂ <;> first
    | exact absurd rfl hne
    | exact absurd (Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl⟩))) hne
    | exact absurd (Quotient.sound (Or.inr (Or.inr ⟨rfl, rfl⟩))) hne
    | exact ⟨_, _, rfl, rfl, by decide⟩

/-- **Sharpness witness on `Fin 4`**: contracting `{0, 3}` in `diamondGraph` collapses no edge into
a self-loop and has all degrees positive, yet parallel-edge creation breaks normalized Laplacian
interlacing (`λ₁(ℒ(diamondGraph / r)) ≥ 3/2 > 4/3 ≥ λ₂(ℒ(diamondGraph))`). -/
theorem not_interlaces_normLapMatrix_diamondGraph :
    ∀ [DecidableEq (Quotient diamondSetoid)]
      [DecidableRel (diamondGraph.contractVertices diamondSetoid).Adj],
    ¬ Matrix.Interlaces
      (diamondGraph.contractVertices diamondSetoid).isHermitian_normLapMatrix
      diamondGraph.isHermitian_normLapMatrix := by
  intro _ _ hinter
  let H := diamondGraph.contractVertices diamondSetoid
  have hcardQ : Fintype.card (Quotient diamondSetoid) = 3 := card_quotient_diamondSetoid
  have hdegH : ∀ q : Quotient diamondSetoid, H.degree q = 2 := fun q ↦ by
    rw [← card_neighborFinset_eq_degree]
    have hnf : H.neighborFinset q = Finset.univ.erase q := by
      ext q'; simp only [Finset.mem_erase, Finset.mem_univ, and_true, mem_neighborFinset]
      change (diamondGraph.contractVertices diamondSetoid).Adj q q' ↔ q' ≠ q
      rw [diamond_contract_adj_iff, ne_comm]
    rw [hnf, Finset.card_erase_of_mem (Finset.mem_univ q), Finset.card_univ, hcardQ]
  let sumLin : (Quotient diamondSetoid → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦ ∑ q, y q, map_add' := fun _ _ ↦ Finset.sum_add_distrib,
      map_smul' := fun _ _ ↦ by simp [Finset.mul_sum] }
  let W : Submodule ℝ (Quotient diamondSetoid → ℝ) := LinearMap.ker sumLin
  have hW_dim : Module.finrank ℝ W = Fintype.card (Quotient diamondSetoid) - 1 := by
    have hsurj : LinearMap.range sumLin = ⊤ := Submodule.eq_top_iff'.mpr fun r ↦
      ⟨fun q ↦ if q = Quotient.mk diamondSetoid 0 then r else 0, by simp [sumLin]⟩
    have hrk : Module.finrank ℝ (LinearMap.range sumLin) + Module.finrank ℝ W =
        Module.finrank ℝ (Quotient diamondSetoid → ℝ) :=
      LinearMap.finrank_range_add_finrank_ker sumLin
    rw [hsurj, finrank_top, Module.finrank_pi, Module.finrank_self, hcardQ] at hrk
    rw [hcardQ]; omega
  have hW_low : ∀ y ∈ W, y ≠ 0 → (3 / 2 : ℝ) ≤ Matrix.rayleighQuotient H.normLapMatrix y := by
    intro y hyW hy0; have hsum_y : ∑ q, y q = 0 := LinearMap.mem_ker.mp hyW
    rw [Matrix.le_rayleighQuotient_iff hy0, H.dotProduct_normLapMatrix_mulVec_eq_half_sum]
    have hterm : ∀ q₁ q₂ : Quotient diamondSetoid,
        (if H.Adj q₁ q₂ then
          (y q₁ / Real.sqrt (H.degree q₁) - y q₂ / Real.sqrt (H.degree q₂)) ^ 2
        else 0) = (2 : ℝ)⁻¹ * (y q₁ - y q₂) ^ 2 := fun q₁ q₂ ↦ by
      by_cases hne : q₁ = q₂
      · subst hne; simp
      · have hadj : H.Adj q₁ q₂ := (diamond_contract_adj_iff q₁ q₂).mpr hne
        simp only [hadj, ↓reduceIte, hdegH q₁, hdegH q₂, Nat.cast_ofNat]
        rw [← sub_div, div_pow, Real.sq_sqrt (by norm_num)]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hsq_exp : ∀ q₁ q₂ : Quotient diamondSetoid,
        (y q₁ - y q₂) ^ 2 = y q₁ * y q₁ + y q₂ * y q₂ - 2 * (y q₁ * y q₂) := fun _ _ ↦ by ring
    have hswap : (∑ q₁ : Quotient diamondSetoid, ∑ q₂ : Quotient diamondSetoid, y q₂ * y q₂) =
        ∑ q₁ : Quotient diamondSetoid, ∑ q₂ : Quotient diamondSetoid, y q₁ * y q₁ := Finset.sum_comm
    simp_rw [hsq_exp, Finset.sum_sub_distrib, Finset.sum_add_distrib, hswap, Finset.sum_const,
      Finset.card_univ, hcardQ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, hsum_y]
    simp only [dotProduct, mul_zero, sub_zero]; ring_nf; exact le_rfl
  have hH_ge : (3 / 2 : ℝ) ≤ H.isHermitian_normLapMatrix.eigenvaluesInc ⟨1, by omega⟩ :=
    le_eigenvaluesInc_of_finrank_eq H.isHermitian_normLapMatrix W hW_dim hW_low
  let v₀ : Fin 4 → ℝ := fun v ↦ Real.sqrt (diamondGraph.degree v)
  let v₁ : Fin 4 → ℝ := ![1, 0, 0, -1]; let v₂ : Fin 4 → ℝ := ![0, 1, -1, 0]
  have hdeg0 : diamondGraph.degree 0 = 2 := by decide
  have hdeg1 : diamondGraph.degree 1 = 3 := by decide
  have hdeg2 : diamondGraph.degree 2 = 3 := by decide
  have hdeg3 : diamondGraph.degree 3 = 2 := by decide
  have hdot01 : dotProduct v₀ v₁ = 0 := by
    simp [dotProduct, Fin.sum_univ_four, v₀, v₁, hdeg0, hdeg3]
  have hdot02 : dotProduct v₀ v₂ = 0 := by
    simp [dotProduct, Fin.sum_univ_four, v₀, v₂, hdeg1, hdeg2]
  have hdot12 : dotProduct v₁ v₂ = 0 := by simp [dotProduct, Fin.sum_univ_four, v₁, v₂]
  have hdot00 : dotProduct v₀ v₀ = 10 := by
    simp only [dotProduct, Fin.sum_univ_four, v₀, hdeg0, hdeg1, hdeg2, hdeg3]
    norm_num [Real.mul_self_sqrt]
  have hdot11 : dotProduct v₁ v₁ = 2 := by simp [dotProduct, Fin.sum_univ_four, v₁]; norm_num
  have hdot22 : dotProduct v₂ v₂ = 2 := by simp [dotProduct, Fin.sum_univ_four, v₂]; norm_num
  have hL0 : diamondGraph.normLapMatrix *ᵥ v₀ = 0 :=
    diamondGraph.normLapMatrix_mulVec_sqrtDeg_eq_zero
  have h9 : Real.sqrt 9 = 3 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hv₁0 : v₁ 0 = 1 := rfl; have hv₁1 : v₁ 1 = 0 := rfl
  have hv₁2 : v₁ 2 = 0 := rfl; have hv₁3 : v₁ 3 = -1 := rfl
  have hL1 : diamondGraph.normLapMatrix *ᵥ v₁ = v₁ := by
    ext i
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hv₁0, hv₁1, hv₁2, hv₁3,
        mul_zero, add_zero, mul_one, mul_neg]
    · rw [diamondGraph.normLapMatrix_apply_self_of_degree_pos (forall_degree_pos_diamondGraph _),
        diamondGraph.normLapMatrix_apply_of_ne_not_adj (by decide) (by decide)]; norm_num
    · rw [diamondGraph.normLapMatrix_apply_of_adj (by decide),
        diamondGraph.normLapMatrix_apply_of_adj (by decide), hdeg0, hdeg3]; ring
    · rw [diamondGraph.normLapMatrix_apply_of_adj (by decide),
        diamondGraph.normLapMatrix_apply_of_adj (by decide), hdeg0, hdeg3]; ring
    · rw [diamondGraph.normLapMatrix_apply_self_of_degree_pos (forall_degree_pos_diamondGraph _),
        diamondGraph.normLapMatrix_apply_of_ne_not_adj (by decide) (by decide)]; norm_num
  have h12 : diamondGraph.normLapMatrix 1 2 = -(3 : ℝ)⁻¹ := by
    rw [diamondGraph.normLapMatrix_apply_of_adj (by decide), hdeg1, hdeg2]; norm_num [h9]
  have h21 : diamondGraph.normLapMatrix 2 1 = -(3 : ℝ)⁻¹ := by
    rw [diamondGraph.normLapMatrix_apply_of_adj (by decide), hdeg2, hdeg1]; norm_num [h9]
  have hv₂0 : v₂ 0 = 0 := rfl; have hv₂1 : v₂ 1 = 1 := rfl
  have hv₂2 : v₂ 2 = -1 := rfl; have hv₂3 : v₂ 3 = 0 := rfl
  have hL2 : diamondGraph.normLapMatrix *ᵥ v₂ = (4 / 3 : ℝ) • v₂ := by
    ext i
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul,
        hv₂0, hv₂1, hv₂2, hv₂3, mul_zero, zero_add, add_zero, mul_one, mul_neg]
    · rw [diamondGraph.normLapMatrix_apply_of_adj (by decide),
        diamondGraph.normLapMatrix_apply_of_adj (by decide), hdeg1, hdeg2]; ring
    · rw [diamondGraph.normLapMatrix_apply_self_of_degree_pos (forall_degree_pos_diamondGraph _),
        h12]; norm_num
    · rw [diamondGraph.normLapMatrix_apply_self_of_degree_pos (forall_degree_pos_diamondGraph _),
        h21]; norm_num
    · rw [diamondGraph.normLapMatrix_apply_of_adj (by decide),
        diamondGraph.normLapMatrix_apply_of_adj (by decide), hdeg1, hdeg2]; ring
  let vs : Fin 3 → (Fin 4 → ℝ) := ![v₀, v₁, v₂]
  have hlin : LinearIndependent ℝ vs := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have h0 := congrArg (dotProduct (vs i)) hc
    rw [dotProduct_zero, Fin.sum_univ_three, dotProduct_add, dotProduct_add,
      dotProduct_smul, dotProduct_smul, dotProduct_smul] at h0
    fin_cases i <;> dsimp at h0 ⊢
    · change c 0 * dotProduct v₀ v₀ + c 1 * dotProduct v₀ v₁ + c 2 * dotProduct v₀ v₂ = 0 at h0
      rw [hdot00, hdot01, hdot02] at h0; linarith
    · change c 0 * dotProduct v₁ v₀ + c 1 * dotProduct v₁ v₁ + c 2 * dotProduct v₁ v₂ = 0 at h0
      rw [dotProduct_comm v₁ v₀, hdot01, hdot11, hdot12] at h0; linarith
    · change c 0 * dotProduct v₂ v₀ + c 1 * dotProduct v₂ v₁ + c 2 * dotProduct v₂ v₂ = 0 at h0
      rw [dotProduct_comm v₂ v₀, dotProduct_comm v₂ v₁, hdot02, hdot12, hdot22] at h0; linarith
  let F : Submodule ℝ (Fin 4 → ℝ) := Submodule.span ℝ (Set.range vs)
  have hF_dim : Module.finrank ℝ F = (⟨2, by decide⟩ : Fin (Fintype.card (Fin 4))).val + 1 := by
    rw [finrank_span_eq_card hlin, Fintype.card_fin]
  have hF_up : ∀ x ∈ F, x ≠ 0 →
      Matrix.rayleighQuotient diamondGraph.normLapMatrix x ≤ (4 / 3 : ℝ) := by
    intro x hxF hx0; rw [Matrix.rayleighQuotient_le_iff hx0]
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hxF
    rw [Fin.sum_univ_three]; dsimp [vs]; set a0 := c 0; set a1 := c 1; set a2 := c 2
    have hLsum : dotProduct (a0 • v₀ + a1 • v₁ + a2 • v₂)
        (diamondGraph.normLapMatrix *ᵥ (a0 • v₀ + a1 • v₁ + a2 • v₂)) =
        2 * a1 ^ 2 + (8 / 3 : ℝ) * a2 ^ 2 := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, hL0, hL1, hL2, dotProduct_zero,
        hdot01, hdot02, hdot11, hdot12, hdot22, dotProduct_comm v₂ v₁]; ring
    have hNsum : dotProduct (a0 • v₀ + a1 • v₁ + a2 • v₂) (a0 • v₀ + a1 • v₁ + a2 • v₂) =
        10 * a0 ^ 2 + 2 * a1 ^ 2 + 2 * a2 ^ 2 := by
      simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        hdot00, hdot11, hdot22, hdot01, hdot02, hdot12, dotProduct_comm v₁ v₀,
        dotProduct_comm v₂ v₀, dotProduct_comm v₂ v₁]; ring
    rw [hLsum, hNsum]; nlinarith [sq_nonneg a0, sq_nonneg a1]
  have hG_le : diamondGraph.isHermitian_normLapMatrix.eigenvaluesInc ⟨2, by decide⟩ ≤ (4 / 3 : ℝ) :=
    eigenvaluesInc_le_of_finrank_eq diamondGraph.isHermitian_normLapMatrix F hF_dim hF_up
  have hstep := hinter.eigenvaluesInc_le ⟨1, by rw [hcardQ]; decide⟩
  have hidx : (⟨1 + (Fintype.card (Fin 4) - Fintype.card (Quotient diamondSetoid)), by
      rw [hcardQ, Fintype.card_fin]; decide⟩ : Fin (Fintype.card (Fin 4))) = ⟨2, by decide⟩ :=
    Fin.ext (by simp [hcardQ])
  rw [hidx] at hstep; linarith
end Witnesses
end SimpleGraph
