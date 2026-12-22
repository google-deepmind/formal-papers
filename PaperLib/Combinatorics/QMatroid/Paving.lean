module

public import PaperLib.Combinatorics.QMatroid.CyclicFlat

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-!
# Paving Q-Matroids and the Subspace-Collection Construction

This module develops paving $q$-matroids (`QMatroid.IsPaving`) over an arbitrary division ring `F`
and formalizes the subspace-collection construction `QMatroid.ofPavingCollection` of
Gluesing-Luerssen and Jany (*J. Algebr. Comb.* 56 (2022), Proposition 4.6; see also Jany,
*SIAM J. Appl. Algebra Geom.* 7 (2023)), together with complete characterizations of independent
spaces, circuits, flats, cyclic spaces, open spaces, cyclic flats, circuit-hyperplane paving
$q$-matroids, and concrete non-uniform witnesses over `ZMod 2`.

## Main declarations

- `QMatroid.IsPaving`, `QMatroid.isPaving_iff_forall_isIndep_of_lt_rank`,
  `QMatroid.uniform_isPaving`, `QMatroid.IsPaving.no_loops_of_two_le_rank`,
  `QMatroid.IsPaving.closure_bot_eq_bot_of_two_le_rank`, `QMatroid.Equiv.isPaving_iff`.
- `QMatroid.IsPavingCollection`, `QMatroid.isPavingCollection_iff_int`,
  `QMatroid.IsPavingCollection.subsingleton_one`, `QMatroid.ofPavingCollection`.
- `QMatroid.ofPavingCollection_isIndep_iff`, `QMatroid.ofPavingCollection_isCircuit_iff`,
  `QMatroid.ofPavingCollection_isFlat_iff`, `QMatroid.ofPavingCollection_isCyclic_iff`,
  `QMatroid.ofPavingCollection_isOpen_iff`, `QMatroid.ofPavingCollection_isCyclicFlat_iff`,
  `QMatroid.eq_ofPavingCollection_of_isFlat_isCircuit`.
- `QMatroid.ofPavingCollection_zmod_two_plane_isPaving`,
  `QMatroid.ofPavingCollection_zmod_two_plane_not_isEquiv_uniform`.

## References

* Gianira N. Alfarano, Sebastian Degen, *The polytope of all $q$-rank functions*,
  arXiv:2505.08018 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace QMatroid

open Submodule

/-! ### 1. Paving $q$-Matroids -/

section IsPaving

variable {F E : Type*} [DivisionRing F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- A $q$-matroid `M` is *paving* if every circuit `C` of `M` has dimension at least `M.rank`. -/
def IsPaving (M : QMatroid F E) : Prop :=
  ∀ C : Submodule F E, M.IsCircuit C → M.rank ≤ Module.finrank F C

/-- Unfolded characterization of `QMatroid.IsPaving`. -/
theorem isPaving_def (M : QMatroid F E) :
    M.IsPaving ↔ ∀ C : Submodule F E, M.IsCircuit C → M.rank ≤ Module.finrank F C := Iff.rfl

/-- A $q$-matroid `M` is paving iff every subspace of dimension strictly less than `M.rank` is
independent in `M`. -/
theorem isPaving_iff_forall_isIndep_of_lt_rank {M : QMatroid F E} :
    M.IsPaving ↔ ∀ I : Submodule F E, Module.finrank F I < M.rank → M.IsIndep I := by
  rw [isPaving_def]
  refine ⟨fun hM I hI ↦ ?_, fun h C hC ↦ ?_⟩
  · by_contra hdep
    obtain ⟨C, hCI, hC⟩ := ((M.isDep_def I).mpr hdep).exists_isCircuit_le
    have hle := Submodule.finrank_mono hCI; have hge := hM C hC; omega
  · by_contra hlt; push Not at hlt
    exact ((M.isCircuit_def C).mp hC).1 ((h C hlt).mono le_rfl)

/-- In a paving $q$-matroid `M`, every subspace of dimension `< M.rank` is independent. -/
theorem IsPaving.isIndep_of_finrank_lt {M : QMatroid F E} (hM : M.IsPaving)
    {I : Submodule F E} (hI : Module.finrank F I < M.rank) : M.IsIndep I :=
  isPaving_iff_forall_isIndep_of_lt_rank.mp hM I hI

/-- Every uniform $q$-matroid `uniform F E k` is paving. -/
@[simp] theorem uniform_isPaving (k : ℕ) : (uniform F E k).IsPaving := by
  intro C hC; rw [uniform_isCircuit_iff] at hC; rw [uniform_rank]; omega

/-- The trivial $q$-matroid `trivial F E` is paving. -/
@[simp] theorem trivial_isPaving : (trivial F E).IsPaving := by
  rw [trivial_def]; exact uniform_isPaving 0

/-- The free $q$-matroid `free F E` is paving. -/
@[simp] theorem free_isPaving : (free F E).IsPaving := by
  rw [free_def]; exact uniform_isPaving (Module.finrank F E)

/-- A paving $q$-matroid of ambient rank at least `2` has no loops: every `1`-dimensional subspace
has rank `1`. -/
theorem IsPaving.no_loops_of_two_le_rank {M : QMatroid F E} (hM : M.IsPaving) (hr : 2 ≤ M.rank) :
    ∀ x : Submodule F E, Module.finrank F x = 1 → M.rk x = 1 := fun x hx ↦
  (hM.isIndep_of_finrank_lt (by omega)).rk_eq_finrank.trans hx

/-- A paving $q$-matroid of ambient rank at least `2` satisfies `M.closure ⊥ = ⊥`. -/
theorem IsPaving.closure_bot_eq_bot_of_two_le_rank {M : QMatroid F E} (hM : M.IsPaving)
    (hr : 2 ≤ M.rank) : M.closure ⊥ = ⊥ := by
  refine eq_bot_iff.mpr fun v hv ↦ ?_
  rw [mem_closure_bot_iff] at hv; by_contra hv0
  have hrk1 := hM.no_loops_of_two_le_rank hr (F ∙ v) (finrank_span_singleton hv0)
  omega

end IsPaving

namespace Equiv

variable {F E₁ E₂ : Type*} [DivisionRing F]
  [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
  [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]

private lemma isPaving_imp {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂}
    (e : M₁.Equiv M₂) (h₁ : M₁.IsPaving) : M₂.IsPaving := by
  rw [isPaving_iff_forall_isIndep_of_lt_rank]; intro I₂ hI₂
  let I₁ : Submodule F E₁ := I₂.map e.toLinearEquiv.symm.toLinearMap
  have hmap : I₁.map e.toLinearEquiv.toLinearMap = I₂ := by rw [← Submodule.map_comp]; ext x; simp
  have hdim : Module.finrank F I₁ = Module.finrank F I₂ :=
    (Submodule.equivMapOfInjective e.toLinearEquiv.symm.toLinearMap
      e.toLinearEquiv.symm.injective I₂).finrank_eq.symm
  rw [← hmap, e.map_isIndep_iff]
  exact h₁.isIndep_of_finrank_lt (by rw [hdim, e.rank_eq]; exact hI₂)

/-- Bundled linear equivalence of $q$-matroids preserves the paving property. -/
theorem isPaving_iff {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂} (e : M₁.Equiv M₂) :
    M₁.IsPaving ↔ M₂.IsPaving := ⟨e.isPaving_imp, e.symm.isPaving_imp⟩

end Equiv

section IsEquivPaving

variable {F E₁ E₂ : Type*} [DivisionRing F]
  [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
  [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]

/-- Linear equivalence `QMatroid.IsEquiv` preserves the paving property. -/
theorem IsEquiv.isPaving_iff {M₁ : QMatroid F E₁} {M₂ : QMatroid F E₂} (h : M₁.IsEquiv M₂) :
    M₁.IsPaving ↔ M₂.IsPaving := let ⟨e⟩ := h; e.isPaving_iff

end IsEquivPaving

/-! ### 2. Paving Subspace Collections -/

section PavingCollection

variable {F E : Type*} [DivisionRing F] [AddCommGroup E] [Module F E]

/-- A *paving collection* of parameter `k` in `E`: a family `𝒮` of `k`-dimensional subspaces whose
distinct members `V ≠ W` satisfy the truncation-free bound `finrank F (V ⊓ W) + 2 ≤ k`. -/
def IsPavingCollection (k : ℕ) (𝒮 : Set (Submodule F E)) : Prop :=
  (∀ V ∈ 𝒮, Module.finrank F V = k) ∧
    𝒮.Pairwise (fun V W ↦ Module.finrank F ↥(V ⊓ W) + 2 ≤ k)

/-- Unfolded characterization of `QMatroid.IsPavingCollection`. -/
theorem isPavingCollection_def (k : ℕ) (𝒮 : Set (Submodule F E)) :
    IsPavingCollection k 𝒮 ↔ (∀ V ∈ 𝒮, Module.finrank F V = k) ∧
      𝒮.Pairwise (fun V W ↦ Module.finrank F ↥(V ⊓ W) + 2 ≤ k) := Iff.rfl

/-- Explicit elementwise characterization of `QMatroid.IsPavingCollection`. -/
theorem isPavingCollection_iff (k : ℕ) (𝒮 : Set (Submodule F E)) :
    IsPavingCollection k 𝒮 ↔ (∀ V ∈ 𝒮, Module.finrank F V = k) ∧
      ∀ V ∈ 𝒮, ∀ W ∈ 𝒮, V ≠ W → Module.finrank F ↥(V ⊓ W) + 2 ≤ k :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ hV _ hW hne ↦ h2 hV hW hne⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ hV _ hW hne ↦ h2 _ hV _ hW hne⟩⟩

/-- Integer-cast characterization of `QMatroid.IsPavingCollection` matching `dim (V ⊓ W) ≤ k - 2`
in `ℤ` without natural-number subtraction truncation at `k ≤ 1`. -/
theorem isPavingCollection_iff_int (k : ℕ) (𝒮 : Set (Submodule F E)) :
    IsPavingCollection k 𝒮 ↔ (∀ V ∈ 𝒮, Module.finrank F V = k) ∧
      𝒮.Pairwise (fun V W ↦ (Module.finrank F ↥(V ⊓ W) : ℤ) ≤ (k : ℤ) - 2) := by
  rw [isPavingCollection_def]
  refine and_congr_right fun _ ↦ ⟨fun h V hV W hW hne ↦ ?_, fun h V hV W hW hne ↦ ?_⟩
  · have := h hV hW hne; omega
  · have := h hV hW hne; omega

/-- Every member of a paving collection of parameter `k` has dimension `k`. -/
theorem IsPavingCollection.finrank_eq {k : ℕ} {𝒮 : Set (Submodule F E)}
    (h𝒮 : IsPavingCollection k 𝒮) {V : Submodule F E} (hV : V ∈ 𝒮) :
    Module.finrank F V = k := h𝒮.1 V hV

/-- Distinct members of a paving collection of parameter `k` satisfy `finrank F (V ⊓ W) + 2 ≤ k`. -/
theorem IsPavingCollection.finrank_inf_add_two_le {k : ℕ} {𝒮 : Set (Submodule F E)}
    (h𝒮 : IsPavingCollection k 𝒮) {V W : Submodule F E} (hV : V ∈ 𝒮) (hW : W ∈ 𝒮) (hne : V ≠ W) :
    Module.finrank F ↥(V ⊓ W) + 2 ≤ k := h𝒮.2 hV hW hne

/-- The empty family is a paving collection for every `k`. -/
@[simp] theorem isPavingCollection_empty (k : ℕ) :
    IsPavingCollection k (∅ : Set (Submodule F E)) := ⟨fun _ h ↦ h.elim, Set.pairwise_empty _⟩

/-- A singleton `{V}` is a paving collection of parameter `k` iff `finrank F V = k`. -/
@[simp] theorem isPavingCollection_singleton (k : ℕ) (V : Submodule F E) :
    IsPavingCollection k ({V} : Set (Submodule F E)) ↔ Module.finrank F V = k := by
  simp [isPavingCollection_def]

/-- Subset monotonicity: every subfamily of a paving collection is a paving collection. -/
theorem IsPavingCollection.mono {k : ℕ} {𝒮 𝒯 : Set (Submodule F E)}
    (h𝒯 : IsPavingCollection k 𝒯) (h : 𝒮 ⊆ 𝒯) : IsPavingCollection k 𝒮 :=
  ⟨fun V hV ↦ h𝒯.1 V (h hV), h𝒯.2.mono h⟩

/-- When `k ≤ 1`, any paving collection of parameter `k` has at most one element. -/
theorem IsPavingCollection.subsingleton_of_le_one {k : ℕ} {𝒮 : Set (Submodule F E)}
    (hk : k ≤ 1) (h𝒮 : IsPavingCollection k 𝒮) : 𝒮.Subsingleton := fun _ hV _ hW ↦ by
  by_contra hne; have := h𝒮.2 hV hW hne; omega

/-- When `k = 1`, any paving collection `𝒮` is a subsingleton (`|𝒮| ≤ 1`). -/
theorem IsPavingCollection.subsingleton_one {𝒮 : Set (Submodule F E)}
    (h𝒮 : IsPavingCollection 1 𝒮) : 𝒮.Subsingleton := h𝒮.subsingleton_of_le_one le_rfl

end PavingCollection

/-! ### 3. Subspace-Collection Construction of Paving $q$-Matroids -/

section OfPavingCollection

variable {F E : Type*} [DivisionRing F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

private noncomputable def pavingRk (k : ℕ) (𝒮 : Set (Submodule F E)) (V : Submodule F E) : ℕ :=
  @ite ℕ (V ∈ 𝒮) (Classical.propDecidable _) (k - 1) (min (Module.finrank F V) k)

omit [FiniteDimensional F E] in
private lemma pavingRk_of_mem {k : ℕ} {𝒮 : Set (Submodule F E)} {V : Submodule F E} (hV : V ∈ 𝒮) :
    pavingRk k 𝒮 V = k - 1 := ite_eq_left hV

omit [FiniteDimensional F E] in
private lemma pavingRk_of_notMem {k : ℕ} {𝒮 : Set (Submodule F E)} {V : Submodule F E}
    (hV : V ∉ 𝒮) : pavingRk k 𝒮 V = min (Module.finrank F V) k := ite_eq_right hV

omit [FiniteDimensional F E] in
private lemma pavingRk_le_min {k : ℕ} {𝒮 : Set (Submodule F E)} (h𝒮 : IsPavingCollection k 𝒮)
    (V : Submodule F E) : pavingRk k 𝒮 V ≤ min (Module.finrank F V) k := by
  by_cases hV : V ∈ 𝒮
  · rw [pavingRk_of_mem hV, h𝒮.finrank_eq hV, min_self]; omega
  · rw [pavingRk_of_notMem hV]

private lemma pavingRk_submodular_mem_notMem {k : ℕ} {𝒮 : Set (Submodule F E)}
    (hk1 : 1 ≤ k) (h𝒮 : IsPavingCollection k 𝒮) {A B : Submodule F E}
    (hnotAB : ¬ A ≤ B) (hnotBA : ¬ B ≤ A) (hA : A ∈ 𝒮) (hB : B ∉ 𝒮) :
    pavingRk k 𝒮 (A ⊔ B) + pavingRk k 𝒮 (A ⊓ B) ≤ pavingRk k 𝒮 A + pavingRk k 𝒮 B := by
  have hdimA : Module.finrank F A = k := h𝒮.finrank_eq hA
  have hsup_lt : Module.finrank F A < Module.finrank F ↥(A ⊔ B) :=
    Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne le_sup_left fun h ↦ hnotBA (h ▸ le_sup_right))
  have hinf_ltA : Module.finrank F ↥(A ⊓ B) < Module.finrank F A :=
    Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne inf_le_left fun h ↦ hnotAB (h ▸ inf_le_right))
  have hinf_ltB : Module.finrank F ↥(A ⊓ B) < Module.finrank F B :=
    Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne inf_le_right fun h ↦ hnotBA (h ▸ inf_le_left))
  rw [pavingRk_of_mem hA, pavingRk_of_notMem hB,
    pavingRk_of_notMem (fun hm ↦ by have := h𝒮.finrank_eq hm; omega),
    pavingRk_of_notMem (fun hm ↦ by have := h𝒮.finrank_eq hm; omega)]
  omega

/-- The paving $q$-matroid of ambient rank `k` (`1 ≤ k` and `k + 1 ≤ finrank F E`) associated to a
paving collection `𝒮` (Gluesing-Luerssen and Jany 2022, Proposition 4.6), assigning rank `k - 1` to
members of `𝒮` and `min (finrank F V) k` to all other subspaces. -/
noncomputable def ofPavingCollection {k : ℕ} {𝒮 : Set (Submodule F E)}
    (hk1 : 1 ≤ k) (_hkn : k + 1 ≤ Module.finrank F E) (h𝒮 : IsPavingCollection k 𝒮) :
    QMatroid F E where
  rk V := @ite ℕ (V ∈ 𝒮) (Classical.propDecidable _) (k - 1) (min (Module.finrank F V) k)
  rk_le_finrank V := (pavingRk_le_min h𝒮 V).trans (min_le_left _ _)
  rk_mono A B hAB := by
    change pavingRk k 𝒮 A ≤ pavingRk k 𝒮 B
    have hle : Module.finrank F A ≤ Module.finrank F B := Submodule.finrank_mono hAB
    by_cases hA : A ∈ 𝒮 <;> by_cases hB : B ∈ 𝒮
    · rw [pavingRk_of_mem hA, pavingRk_of_mem hB]
    · rw [pavingRk_of_mem hA, pavingRk_of_notMem hB]; have := h𝒮.finrank_eq hA; omega
    · rw [pavingRk_of_notMem hA, pavingRk_of_mem hB]
      have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hAB fun h ↦ hA (h ▸ hB))
      have := h𝒮.finrank_eq hB; omega
    · rw [pavingRk_of_notMem hA, pavingRk_of_notMem hB]; exact min_le_min hle le_rfl
  rk_submodular A B := by
    change pavingRk k 𝒮 (A ⊔ B) + pavingRk k 𝒮 (A ⊓ B) ≤ pavingRk k 𝒮 A + pavingRk k 𝒮 B
    by_cases hAB : A ≤ B
    · rw [sup_eq_right.mpr hAB, inf_eq_left.mpr hAB, add_comm]
    · by_cases hBA : B ≤ A
      · rw [sup_eq_left.mpr hBA, inf_eq_right.mpr hBA]
      · by_cases hA : A ∈ 𝒮 <;> by_cases hB : B ∈ 𝒮
        · have hmeet := h𝒮.finrank_inf_add_two_le hA hB (fun h ↦ hAB h.le)
          have hsup := (pavingRk_le_min h𝒮 (A ⊔ B)).trans (min_le_right _ _)
          have hinf := (pavingRk_le_min h𝒮 (A ⊓ B)).trans (min_le_left _ _)
          rw [pavingRk_of_mem hA, pavingRk_of_mem hB]; omega
        · exact pavingRk_submodular_mem_notMem hk1 h𝒮 hAB hBA hA hB
        · rw [sup_comm, inf_comm, add_comm (pavingRk k 𝒮 A)]
          exact pavingRk_submodular_mem_notMem hk1 h𝒮 hBA hAB hB hA
        · have hmod := Submodule.finrank_sup_add_finrank_inf_eq A B
          have hsup := pavingRk_le_min h𝒮 (A ⊔ B)
          have hinf := pavingRk_le_min h𝒮 (A ⊓ B)
          have h1 := Submodule.finrank_mono (inf_le_left : A ⊓ B ≤ A)
          have h2 := Submodule.finrank_mono (inf_le_right : A ⊓ B ≤ B)
          have h3 := Submodule.finrank_mono (le_sup_left : A ≤ A ⊔ B)
          have h4 := Submodule.finrank_mono (le_sup_right : B ≤ A ⊔ B)
          rw [pavingRk_of_notMem hA, pavingRk_of_notMem hB]; omega

variable {k : ℕ} {𝒮 : Set (Submodule F E)}

/-- Unfolded rank formula for `QMatroid.ofPavingCollection`. -/
theorem ofPavingCollection_def (hk1 : 1 ≤ k) (hkn : k + 1 ≤ Module.finrank F E)
    (h𝒮 : IsPavingCollection k 𝒮) (V : Submodule F E) :
    (ofPavingCollection hk1 hkn h𝒮).rk V =
      @ite ℕ (V ∈ 𝒮) (Classical.propDecidable _) (k - 1) (min (Module.finrank F V) k) := by rfl

/-- Rank of a subspace `V ∈ 𝒮` in `ofPavingCollection hk1 hkn h𝒮` equals `k - 1`. -/
theorem ofPavingCollection_rk_of_mem (hk1 : 1 ≤ k) (hkn : k + 1 ≤ Module.finrank F E)
    (h𝒮 : IsPavingCollection k 𝒮) {V : Submodule F E} (hV : V ∈ 𝒮) :
    (ofPavingCollection hk1 hkn h𝒮).rk V = k - 1 := by
  rw [ofPavingCollection_def, ite_eq_left hV]

/-- Rank of a subspace `V ∉ 𝒮` in `ofPavingCollection hk1 hkn h𝒮` equals `min (finrank F V) k`. -/
theorem ofPavingCollection_rk_of_notMem (hk1 : 1 ≤ k) (hkn : k + 1 ≤ Module.finrank F E)
    (h𝒮 : IsPavingCollection k 𝒮) {V : Submodule F E} (hV : V ∉ 𝒮) :
    (ofPavingCollection hk1 hkn h𝒮).rk V = min (Module.finrank F V) k := by
  rw [ofPavingCollection_def, ite_eq_right hV]

/-- Every subspace of dimension `< k` has rank equal to its dimension in `ofPavingCollection`. -/
theorem ofPavingCollection_rk_of_finrank_lt (hk1 : 1 ≤ k) (hkn : k + 1 ≤ Module.finrank F E)
    (h𝒮 : IsPavingCollection k 𝒮) {V : Submodule F E} (hV : Module.finrank F V < k) :
    (ofPavingCollection hk1 hkn h𝒮).rk V = Module.finrank F V := by
  rw [ofPavingCollection_rk_of_notMem hk1 hkn h𝒮 fun hm ↦ by have := h𝒮.finrank_eq hm; omega]; omega

/-- Every subspace of dimension `> k` has rank `k` in `ofPavingCollection`. -/
theorem ofPavingCollection_rk_of_finrank_gt (hk1 : 1 ≤ k) (hkn : k + 1 ≤ Module.finrank F E)
    (h𝒮 : IsPavingCollection k 𝒮) {V : Submodule F E} (hV : k < Module.finrank F V) :
    (ofPavingCollection hk1 hkn h𝒮).rk V = k := by
  rw [ofPavingCollection_rk_of_notMem hk1 hkn h𝒮 fun hm ↦ by have := h𝒮.finrank_eq hm; omega]; omega

/-- The ambient rank of `ofPavingCollection hk1 hkn h𝒮` is `k`. -/
@[simp] theorem ofPavingCollection_rank (hk1 : 1 ≤ k) (hkn : k + 1 ≤ Module.finrank F E)
    (h𝒮 : IsPavingCollection k 𝒮) :
    (ofPavingCollection hk1 hkn h𝒮).rank = k := by
  rw [rank_def, ofPavingCollection_rk_of_finrank_gt hk1 hkn h𝒮 (by rw [finrank_top]; omega)]

/-- The empty paving collection produces the uniform $q$-matroid `uniform F E k`. -/
@[simp] theorem ofPavingCollection_empty (hk1 : 1 ≤ k) (hkn : k + 1 ≤ Module.finrank F E)
    (h𝒮 : IsPavingCollection k (∅ : Set (Submodule F E))) :
    ofPavingCollection hk1 hkn h𝒮 = uniform F E k :=
  ext_rk fun V ↦ by
    rw [ofPavingCollection_rk_of_notMem hk1 hkn h𝒮 (Set.notMem_empty V), uniform_rk_apply,
      Nat.min_comm]

/-- Independent subspaces of `ofPavingCollection hk1 hkn h𝒮` are those of dimension at most `k`
not belonging to `𝒮`. -/
@[simp] theorem ofPavingCollection_isIndep_iff (hk1 : 1 ≤ k) (hkn : k + 1 ≤ Module.finrank F E)
    (h𝒮 : IsPavingCollection k 𝒮) (V : Submodule F E) :
    (ofPavingCollection hk1 hkn h𝒮).IsIndep V ↔ Module.finrank F V ≤ k ∧ V ∉ 𝒮 := by
  rw [isIndep_def]
  by_cases hV : V ∈ 𝒮
  · rw [ofPavingCollection_rk_of_mem hk1 hkn h𝒮 hV, h𝒮.finrank_eq hV]
    exact ⟨fun h ↦ by omega, fun h ↦ absurd hV h.2⟩
  · rw [ofPavingCollection_rk_of_notMem hk1 hkn h𝒮 hV]
    exact ⟨fun h ↦ ⟨by omega, hV⟩, fun ⟨hle, _⟩ ↦ by omega⟩

/-- Circuits of `ofPavingCollection hk1 hkn h𝒮` are the subspaces in `𝒮` together with the
`(k + 1)`-dimensional subspaces containing no member of `𝒮`. -/
theorem ofPavingCollection_isCircuit_iff (hk1 : 1 ≤ k) (hkn : k + 1 ≤ Module.finrank F E)
    (h𝒮 : IsPavingCollection k 𝒮) (C : Submodule F E) :
    (ofPavingCollection hk1 hkn h𝒮).IsCircuit C ↔
      C ∈ 𝒮 ∨ (Module.finrank F C = k + 1 ∧ ∀ S ∈ 𝒮, ¬ S ≤ C) := by
  rw [isCircuit_def, isDep_def, ofPavingCollection_isIndep_iff]
  refine ⟨fun ⟨hdep, hmin⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_cases hCS : C ∈ 𝒮
    · exact Or.inl hCS
    · right
      have hge : k + 1 ≤ Module.finrank F C :=
        Nat.lt_iff_add_one_le.mp (Nat.lt_of_not_le fun hle ↦ hdep ⟨hle, hCS⟩)
      have hdimC : Module.finrank F C = k + 1 := by
        by_contra hne
        obtain ⟨D, hDC, hdimD⟩ := Submodule.exists_le_and_finrank_eq C hge
        have hlt : D < C := lt_of_le_of_ne hDC fun heq ↦ hne (heq ▸ hdimD)
        have hD := (ofPavingCollection_isIndep_iff hk1 hkn h𝒮 D).mp (hmin D hlt); omega
      refine ⟨hdimC, fun S hS hSC ↦ ?_⟩
      have hlt : S < C := lt_of_le_of_ne hSC fun heq ↦ by subst heq; have := h𝒮.finrank_eq hS; omega
      exact ((ofPavingCollection_isIndep_iff hk1 hkn h𝒮 S).mp (hmin S hlt)).2 hS
  · rcases h with hCS | ⟨hdimC, hno⟩
    · refine ⟨fun ⟨_, hn⟩ ↦ hn hCS, fun D hDC ↦ ?_⟩
      rw [ofPavingCollection_isIndep_iff]
      have hlt : Module.finrank F D < k :=
        h𝒮.finrank_eq hCS ▸ Submodule.finrank_lt_finrank_of_lt hDC
      exact ⟨by omega, fun hDS ↦ by have := h𝒮.finrank_eq hDS; omega⟩
    · refine ⟨fun ⟨hle, _⟩ ↦ by omega, fun D hDC ↦ ?_⟩
      rw [ofPavingCollection_isIndep_iff]
      have hlt := Submodule.finrank_lt_finrank_of_lt hDC
      exact ⟨by omega, fun hDS ↦ hno D hDS hDC.le⟩

/-- Every $q$-matroid constructed via `ofPavingCollection` is paving. -/
@[simp] theorem ofPavingCollection_isPaving (hk1 : 1 ≤ k) (hkn : k + 1 ≤ Module.finrank F E)
    (h𝒮 : IsPavingCollection k 𝒮) :
    (ofPavingCollection hk1 hkn h𝒮).IsPaving := by
  intro C hC; rw [ofPavingCollection_rank]
  rcases (ofPavingCollection_isCircuit_iff hk1 hkn h𝒮 C).mp hC with hCS | ⟨hdim, _⟩
  · exact (h𝒮.finrank_eq hCS).ge
  · omega

/-- The circuits of rank `k - 1` in `ofPavingCollection hk1 hkn h𝒮` are precisely the members of
`𝒮`. -/
theorem ofPavingCollection_isCircuit_and_rk_eq_sub_one_iff (hk1 : 1 ≤ k)
    (hkn : k + 1 ≤ Module.finrank F E) (h𝒮 : IsPavingCollection k 𝒮) (C : Submodule F E) :
    ((ofPavingCollection hk1 hkn h𝒮).IsCircuit C ∧
      (ofPavingCollection hk1 hkn h𝒮).rk C = k - 1) ↔ C ∈ 𝒮 := by
  refine ⟨fun ⟨hC, hrk⟩ ↦ ?_, fun hCS ↦
    ⟨(ofPavingCollection_isCircuit_iff hk1 hkn h𝒮 C).mpr (Or.inl hCS),
      ofPavingCollection_rk_of_mem hk1 hkn h𝒮 hCS⟩⟩
  rcases (ofPavingCollection_isCircuit_iff hk1 hkn h𝒮 C).mp hC with hCS | ⟨hdim, _⟩
  · exact hCS
  · rw [ofPavingCollection_rk_of_finrank_gt hk1 hkn h𝒮 (by omega)] at hrk; omega

end OfPavingCollection

/-! ### 4. Flats, Cyclic Spaces, Open Spaces, and Cyclic Flats of `ofPavingCollection` -/

section FlatsAndCyclicFlats

variable {F E : Type*} [DivisionRing F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

private lemma isCircuit_isCyclic {M : QMatroid F E} {C : Submodule F E} (hC : M.IsCircuit C) :
    M.IsCyclic C := by
  rw [isCyclic_iff_forall_codim_one]; intro W hWC hcodim
  have hlt : W < C := lt_of_le_of_ne hWC fun heq ↦ by subst heq; omega
  have hW : M.rk W = Module.finrank F W := ((M.isCircuit_def C).mp hC).2 W hlt
  have hdep := ((M.isCircuit_def C).mp hC).1; rw [isDep_def, isIndep_def] at hdep
  have := M.rk_le_finrank C; have := M.rk_mono hWC; omega

variable {k : ℕ} {𝒮 : Set (Submodule F E)}

/-- Flats of `ofPavingCollection hk1 hkn h𝒮` are `⊤`, the members of `𝒮`, all subspaces of
dimension `< k - 1`, and the `(k - 1)`-dimensional subspaces contained in no member of `𝒮`. -/
theorem ofPavingCollection_isFlat_iff (hk1 : 1 ≤ k) (hkn : k + 1 ≤ Module.finrank F E)
    (h𝒮 : IsPavingCollection k 𝒮) (X : Submodule F E) :
    (ofPavingCollection hk1 hkn h𝒮).IsFlat X ↔
      X = ⊤ ∨ X ∈ 𝒮 ∨
        (Module.finrank F X ≤ k - 1 ∧ ¬ (Module.finrank F X = k - 1 ∧ ∃ S ∈ 𝒮, X ≤ S)) := by
  rw [isFlat_def]; constructor
  · intro hflat
    by_cases htop : X = ⊤
    · exact Or.inl htop
    · by_cases hXS : X ∈ 𝒮
      · exact Or.inr (Or.inl hXS)
      · right; right
        obtain ⟨x, -, hxX⟩ :=
          not_le_iff_exists_mem_notMem.mp fun hle : ⊤ ≤ X ↦ htop (top_unique hle)
        have hlt_top := hflat x hxX
        have hhi := (ofPavingCollection hk1 hkn h𝒮).rk_le_rank (X ⊔ F ∙ x)
        rw [ofPavingCollection_rank] at hhi
        rw [ofPavingCollection_rk_of_notMem hk1 hkn h𝒮 hXS] at hlt_top
        refine ⟨by omega, fun ⟨hdim_eq, S, hS, hXS_le⟩ ↦ ?_⟩
        have hnotSX : ¬ S ≤ X := fun hSX ↦ by
          have := Submodule.finrank_mono hSX; have := h𝒮.finrank_eq hS; omega
        obtain ⟨s, hsS, hsX⟩ := not_le_iff_exists_mem_notMem.mp hnotSX
        have hsup : X ⊔ F ∙ s = S := Submodule.sup_span_singleton_eq_of_le_of_finrank_eq
          hXS_le hsS hsX (by rw [hdim_eq, h𝒮.finrank_eq hS]; omega)
        have hlt_s := hflat s hsX
        rw [hsup, ofPavingCollection_rk_of_mem hk1 hkn h𝒮 hS,
          ofPavingCollection_rk_of_finrank_lt hk1 hkn h𝒮 (by omega), hdim_eq] at hlt_s; omega
  · rintro (rfl | hXS | ⟨hle, hno⟩) x hxX
    · exact absurd Submodule.mem_top hxX
    · have hsup : k < Module.finrank F ↥(X ⊔ F ∙ x) := by
        rw [Submodule.finrank_sup_span_singleton hxX, h𝒮.finrank_eq hXS]; omega
      rw [ofPavingCollection_rk_of_mem hk1 hkn h𝒮 hXS,
        ofPavingCollection_rk_of_finrank_gt hk1 hkn h𝒮 hsup]; omega
    · have hdim_sup := Submodule.finrank_sup_span_singleton hxX
      have hnotMem : X ⊔ F ∙ x ∉ 𝒮 := fun hm ↦ by
        have := h𝒮.finrank_eq hm; exact hno ⟨by omega, X ⊔ F ∙ x, hm, le_sup_left⟩
      rw [ofPavingCollection_rk_of_finrank_lt hk1 hkn h𝒮 (by omega),
        ofPavingCollection_rk_of_notMem hk1 hkn h𝒮 hnotMem, hdim_sup]; omega

/-- Cyclic subspaces of `ofPavingCollection hk1 hkn h𝒮` are `⊥`, the members of `𝒮`, all subspaces
of dimension `≥ k + 2`, and the `(k + 1)`-dimensional subspaces containing no member of `𝒮`. -/
theorem ofPavingCollection_isCyclic_iff (hk1 : 1 ≤ k) (hkn : k + 1 ≤ Module.finrank F E)
    (h𝒮 : IsPavingCollection k 𝒮) (X : Submodule F E) :
    (ofPavingCollection hk1 hkn h𝒮).IsCyclic X ↔
      X = ⊥ ∨ X ∈ 𝒮 ∨
        (k + 1 ≤ Module.finrank F X ∧ ¬ (Module.finrank F X = k + 1 ∧ ∃ S ∈ 𝒮, S ≤ X)) := by
  rw [isCyclic_iff_forall_codim_one]; constructor
  · intro hcyc
    by_cases hbot : X = ⊥
    · exact Or.inl hbot
    · by_cases hXS : X ∈ 𝒮
      · exact Or.inr (Or.inl hXS)
      · right; right
        have hpos : 1 ≤ Module.finrank F X :=
          Nat.pos_of_ne_zero fun h0 ↦ hbot (finrank_eq_zero.mp h0)
        obtain ⟨W, hWX, hdimW⟩ :=
          Submodule.exists_le_and_finrank_eq X (by omega : Module.finrank F X - 1 ≤ _)
        have hrkW := hcyc W hWX (by omega)
        have hdim_ge : k + 1 ≤ Module.finrank F X := by
          by_contra hlt
          rw [ofPavingCollection_rk_of_notMem hk1 hkn h𝒮 hXS,
            ofPavingCollection_rk_of_finrank_lt hk1 hkn h𝒮 (by omega)] at hrkW; omega
        refine ⟨hdim_ge, fun ⟨hdim_eq, S, hS, hSX⟩ ↦ ?_⟩
        have hrkS := hcyc S hSX (by rw [h𝒮.finrank_eq hS, hdim_eq])
        rw [ofPavingCollection_rk_of_mem hk1 hkn h𝒮 hS,
          ofPavingCollection_rk_of_finrank_gt hk1 hkn h𝒮 (by omega)] at hrkS; omega
  · rintro (rfl | hXS | ⟨hge, hno⟩) W hWX hcodim
    · rw [finrank_bot] at hcodim; omega
    · rw [h𝒮.finrank_eq hXS] at hcodim
      rw [ofPavingCollection_rk_of_mem hk1 hkn h𝒮 hXS,
        ofPavingCollection_rk_of_finrank_lt hk1 hkn h𝒮 (by omega)]; omega
    · have hW_notMem : W ∉ 𝒮 := fun hWS ↦ by
        have := h𝒮.finrank_eq hWS; exact hno ⟨by omega, W, hWS, hWX⟩
      rw [ofPavingCollection_rk_of_notMem hk1 hkn h𝒮 hW_notMem,
        ofPavingCollection_rk_of_finrank_gt hk1 hkn h𝒮 (by omega)]; omega

private lemma exists_le_finrank_eq_add_one_mem {X : Submodule F E} {x : E}
    (hX : k + 2 ≤ Module.finrank F X) (hxX : x ∈ X) :
    ∃ V ≤ X, Module.finrank F V = k + 1 ∧ x ∈ V := by
  obtain ⟨W, hWX, hdimW⟩ := Submodule.exists_le_and_finrank_eq X (by omega : k ≤ _)
  by_cases hxW : x ∈ W
  · obtain ⟨z, hzX, hzW⟩ := not_le_iff_exists_mem_notMem.mp
      (fun hle : X ≤ W ↦ by have := Submodule.finrank_mono hle; omega)
    exact ⟨W ⊔ F ∙ z, sup_le hWX (span_le.mpr (Set.singleton_subset_iff.mpr hzX)),
      by rw [Submodule.finrank_sup_span_singleton hzW, hdimW], mem_sup_left hxW⟩
  · exact ⟨W ⊔ F ∙ x, sup_le hWX (span_le.mpr (Set.singleton_subset_iff.mpr hxX)),
      by rw [Submodule.finrank_sup_span_singleton hxW, hdimW],
      mem_sup_right (mem_span_singleton_self x)⟩

private lemma isOpen_of_finrank_ge_add_two (hk1 : 1 ≤ k) (hkn : k + 1 ≤ Module.finrank F E)
    (h𝒮 : IsPavingCollection k 𝒮) {X : Submodule F E} (hX : k + 2 ≤ Module.finrank F X) :
    (ofPavingCollection hk1 hkn h𝒮).IsOpen X := by
  let M := ofPavingCollection hk1 hkn h𝒮
  rw [M.isOpen_iff_sSup_circuits]
  set O : Submodule F E := sSup {C | M.IsCircuit C ∧ C ≤ X}
  refine le_antisymm (fun x hxX ↦ ?_) (sSup_le fun _ hC ↦ hC.2)
  obtain ⟨V, hVX, hdimV, hxV⟩ := exists_le_finrank_eq_add_one_mem hX hxX
  by_cases hexS : ∃ S ∈ 𝒮, S ≤ V
  · obtain ⟨S, hS, hSV⟩ := hexS
    have hSO : S ≤ O := le_sSup
      ⟨(ofPavingCollection_isCircuit_iff hk1 hkn h𝒮 S).mpr (Or.inl hS), hSV.trans hVX⟩
    by_cases hxS : x ∈ S
    · exact hSO hxS
    · have hSxV : S ⊔ F ∙ x = V := Submodule.sup_span_singleton_eq_of_le_of_finrank_eq
        hSV hxV hxS (by rw [h𝒮.finrank_eq hS, hdimV])
      obtain ⟨y, hyX, hyV⟩ := not_le_iff_exists_mem_notMem.mp
        (fun hle : X ≤ V ↦ by have := Submodule.finrank_mono hle; omega)
      set U : Submodule F E := V ⊔ F ∙ y
      have hUX : U ≤ X := sup_le hVX (span_le.mpr (Set.singleton_subset_iff.mpr hyX))
      have hdimU : Module.finrank F U = k + 2 := by
        rw [Submodule.finrank_sup_span_singleton hyV, hdimV]
      obtain ⟨H, hHS, hdimH⟩ :=
        Submodule.exists_le_and_finrank_eq S (by rw [h𝒮.finrank_eq hS]; omega : k - 1 ≤ _)
      have hxH : x ∉ H := fun hm ↦ hxS (hHS hm)
      have hyHx : y ∉ H ⊔ F ∙ x := fun hm ↦ hyV (hSxV ▸ sup_le_sup_right hHS _ hm)
      set P : Submodule F E := (H ⊔ F ∙ x) ⊔ F ∙ y
      have hPU : P ≤ U := sup_le (hSxV ▸ sup_le_sup_right hHS _ |>.trans le_sup_left) le_sup_right
      have hdimP : Module.finrank F P = k + 1 := by
        rw [Submodule.finrank_sup_span_singleton hyHx, Submodule.finrank_sup_span_singleton hxH,
          hdimH]; omega
      by_cases hexS₁ : ∃ S₁ ∈ 𝒮, S₁ ≤ P
      · obtain ⟨S₁, hS₁, hS₁P⟩ := hexS₁
        have hS₁O : S₁ ≤ O := le_sSup
          ⟨(ofPavingCollection_isCircuit_iff hk1 hkn h𝒮 S₁).mpr (Or.inl hS₁),
            hS₁P.trans (hPU.trans hUX)⟩
        have hne : S ≠ S₁ := fun heq ↦ hyV <| by
          have hVP : V = P := Submodule.eq_of_le_of_finrank_eq
            (hSxV ▸ sup_le (heq ▸ hS₁P) (le_sup_right.trans le_sup_left)) (hdimV.trans hdimP.symm)
          exact hVP ▸ mem_sup_right (mem_span_singleton_self y)
        have hmeet := h𝒮.finrank_inf_add_two_le hS hS₁ hne
        have hjoin := Submodule.finrank_sup_add_finrank_inf_eq S S₁
        rw [h𝒮.finrank_eq hS, h𝒮.finrank_eq hS₁] at hjoin
        have hSS₁_le : S ⊔ S₁ ≤ U := sup_le (hSV.trans le_sup_left) (hS₁P.trans hPU)
        have hleU := Submodule.finrank_mono hSS₁_le
        have hSS₁_eq : S ⊔ S₁ = U := Submodule.eq_of_le_of_finrank_eq hSS₁_le (by omega)
        exact sup_le hSO hS₁O (hSS₁_eq.symm ▸ mem_sup_left hxV)
      · push Not at hexS₁
        have hPO : P ≤ O := le_sSup
          ⟨(ofPavingCollection_isCircuit_iff hk1 hkn h𝒮 P).mpr (Or.inr ⟨hdimP, hexS₁⟩),
            hPU.trans hUX⟩
        exact hPO (mem_sup_left (mem_sup_right (mem_span_singleton_self x)))
  · push Not at hexS
    have hVO : V ≤ O := le_sSup
      ⟨(ofPavingCollection_isCircuit_iff hk1 hkn h𝒮 V).mpr (Or.inr ⟨hdimV, hexS⟩), hVX⟩
    exact hVO hxV

/-- Over any division ring `F`, a subspace is open in `ofPavingCollection hk1 hkn h𝒮` iff it is
cyclic, i.e., `⊥`, in `𝒮`, or of dimension `≥ k + 1` (excluding `(k + 1)`-spaces containing a
member of `𝒮`). -/
theorem ofPavingCollection_isOpen_iff (hk1 : 1 ≤ k) (hkn : k + 1 ≤ Module.finrank F E)
    (h𝒮 : IsPavingCollection k 𝒮) (X : Submodule F E) :
    (ofPavingCollection hk1 hkn h𝒮).IsOpen X ↔
      X = ⊥ ∨ X ∈ 𝒮 ∨
        (k + 1 ≤ Module.finrank F X ∧ ¬ (Module.finrank F X = k + 1 ∧ ∃ S ∈ 𝒮, S ≤ X)) := by
  rw [← ofPavingCollection_isCyclic_iff hk1 hkn h𝒮 X]
  refine ⟨fun ⟨T, hT, hEq⟩ ↦ ?_, fun hcyc ↦ ?_⟩
  · rw [isCyclic_def, hEq]
    refine le_antisymm ((ofPavingCollection hk1 hkn h𝒮).cyc_le _) (sSup_le fun C hCT ↦ ?_)
    have hCcyc : (ofPavingCollection hk1 hkn h𝒮).cyc C = C := isCircuit_isCyclic (hT C hCT)
    exact hCcyc ▸ (ofPavingCollection hk1 hkn h𝒮).cyc_mono (le_sSup hCT)
  · rcases (ofPavingCollection_isCyclic_iff hk1 hkn h𝒮 X).mp hcyc with rfl | hXS | ⟨hge, hno⟩
    · exact (ofPavingCollection hk1 hkn h𝒮).isOpen_bot
    · exact ⟨{X}, fun C hC ↦ (Set.mem_singleton_iff.mp hC) ▸
        (ofPavingCollection_isCircuit_iff hk1 hkn h𝒮 X).mpr (Or.inl hXS), sSup_singleton.symm⟩
    · by_cases hdim : Module.finrank F X = k + 1
      · exact ⟨{X}, fun C hC ↦ (Set.mem_singleton_iff.mp hC) ▸
          (ofPavingCollection_isCircuit_iff hk1 hkn h𝒮 X).mpr
            (Or.inr ⟨hdim, fun S hS hSX ↦ hno ⟨hdim, S, hS, hSX⟩⟩), sSup_singleton.symm⟩
      · exact isOpen_of_finrank_ge_add_two hk1 hkn h𝒮 (by omega)

/-- Exact characterization of cyclic flats of `ofPavingCollection hk1 hkn h𝒮` for all `1 ≤ k` and
`k + 1 ≤ finrank F E`: `X` is a cyclic flat iff `X ∈ 𝒮`, `X = ⊤` (when `k + 2 ≤ finrank F E` or
`𝒮 = ∅`), or `X = ⊥` (when `2 ≤ k` or `𝒮 = ∅`). -/
theorem ofPavingCollection_isCyclicFlat_iff (hk1 : 1 ≤ k) (hkn : k + 1 ≤ Module.finrank F E)
    (h𝒮 : IsPavingCollection k 𝒮) (X : Submodule F E) :
    (ofPavingCollection hk1 hkn h𝒮).IsCyclicFlat X ↔
      X ∈ 𝒮 ∨ (X = ⊤ ∧ (k + 2 ≤ Module.finrank F E ∨ 𝒮 = ∅)) ∨
        (X = ⊥ ∧ (2 ≤ k ∨ 𝒮 = ∅)) := by
  rw [isCyclicFlat_def, ofPavingCollection_isFlat_iff, ofPavingCollection_isOpen_iff]
  constructor
  · rintro ⟨rfl | hXS | ⟨hle, hnoF⟩, hO⟩
    · right; left; refine ⟨rfl, ?_⟩
      rcases hO with htop_bot | htopS | ⟨_, hnoO⟩
      · have h := congrArg (fun V : Submodule F E ↦ Module.finrank F V) htop_bot
        rw [finrank_top, finrank_bot] at h; omega
      · have h := h𝒮.finrank_eq htopS; rw [finrank_top] at h; omega
      · by_cases hk2 : k + 2 ≤ Module.finrank F E
        · exact Or.inl hk2
        · right; rw [Set.eq_empty_iff_forall_notMem]; intro S hS
          exact hnoO ⟨by rw [finrank_top]; omega, S, hS, le_top⟩
    · exact Or.inl hXS
    · rcases hO with rfl | hXS | ⟨hge, _⟩
      · right; right; refine ⟨rfl, ?_⟩
        by_cases hk2 : 2 ≤ k
        · exact Or.inl hk2
        · right; rw [Set.eq_empty_iff_forall_notMem]; intro S hS
          exact hnoF ⟨by rw [finrank_bot]; omega, S, hS, bot_le⟩
      · exact Or.inl hXS
      · omega
  · rintro (hXS | ⟨rfl, htop_cond⟩ | ⟨rfl, hbot_cond⟩)
    · exact ⟨Or.inr (Or.inl hXS), Or.inr (Or.inl hXS)⟩
    · refine ⟨Or.inl rfl, Or.inr (Or.inr ⟨by rw [finrank_top]; omega, ?_⟩)⟩
      rintro ⟨hdim, S, hS, -⟩; rw [finrank_top] at hdim
      rcases htop_cond with hk2 | rfl
      · omega
      · exact hS
    · refine ⟨Or.inr (Or.inr ⟨by rw [finrank_bot]; omega, ?_⟩), Or.inl rfl⟩
      rintro ⟨hdim, S, hS, -⟩; rw [finrank_bot] at hdim
      rcases hbot_cond with hk2 | rfl
      · omega
      · exact hS

/-- When `(2 ≤ k ∧ k + 2 ≤ finrank F E) ∨ 𝒮 = ∅`, the cyclic flats of
`ofPavingCollection hk1 hkn h𝒮` are simply the members of `𝒮` together with `⊤` and `⊥`. -/
theorem ofPavingCollection_isCyclicFlat_iff_of_two_le (hk1 : 1 ≤ k)
    (hkn : k + 1 ≤ Module.finrank F E) (h𝒮 : IsPavingCollection k 𝒮)
    (hcond : (2 ≤ k ∧ k + 2 ≤ Module.finrank F E) ∨ 𝒮 = ∅) (X : Submodule F E) :
    (ofPavingCollection hk1 hkn h𝒮).IsCyclicFlat X ↔ X ∈ 𝒮 ∨ X = ⊤ ∨ X = ⊥ := by
  rw [ofPavingCollection_isCyclicFlat_iff]
  rcases hcond with ⟨hk2, hn2⟩ | rfl
  · exact ⟨fun h ↦ h.imp id (Or.imp And.left And.left),
      fun h ↦ h.imp id (Or.imp (fun htop ↦ ⟨htop, Or.inl hn2⟩) (fun hbot ↦ ⟨hbot, Or.inl hk2⟩))⟩
  · exact ⟨fun h ↦ h.imp id (Or.imp And.left And.left),
      fun h ↦ h.imp id (Or.imp (fun htop ↦ ⟨htop, Or.inr rfl⟩) (fun hbot ↦ ⟨hbot, Or.inr rfl⟩))⟩

end FlatsAndCyclicFlats

section Converse

variable {F E : Type*} [DivisionRing F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- Converse circuit-hyperplane characterization (Gluesing-Luerssen and Jany 2022, Prop. 4.6): if
`M` is a paving $q$-matroid with `1 ≤ M.rank` and `M.rank + 1 ≤ finrank F E` in which every circuit
of rank `M.rank - 1` is a flat, then `𝒮 := {C | M.IsCircuit C ∧ M.rk C = M.rank - 1}` is a paving
collection and `M = ofPavingCollection _ _ _`. -/
theorem eq_ofPavingCollection_of_isFlat_isCircuit {M : QMatroid F E} (hM : M.IsPaving)
    (hk1 : 1 ≤ M.rank) (hkn : M.rank + 1 ≤ Module.finrank F E)
    (hflat : ∀ C : Submodule F E, M.IsCircuit C → M.rk C = M.rank - 1 → M.IsFlat C) :
    ∃ h𝒮 : IsPavingCollection M.rank {C : Submodule F E | M.IsCircuit C ∧ M.rk C = M.rank - 1},
      M = ofPavingCollection hk1 hkn h𝒮 := by
  let 𝒮 : Set (Submodule F E) := {C | M.IsCircuit C ∧ M.rk C = M.rank - 1}
  have hdimS : ∀ C ∈ 𝒮, Module.finrank F C = M.rank := fun C ⟨hC, hrk⟩ ↦ by
    have hge := hM C hC
    obtain ⟨D, hDC, hdimD⟩ :=
      Submodule.exists_le_and_finrank_eq C (by omega : Module.finrank F C - 1 ≤ _)
    have hlt : D < C := lt_of_le_of_ne hDC fun heq ↦ by subst heq; omega
    have hD : M.rk D = Module.finrank F D := ((M.isCircuit_def C).mp hC).2 D hlt
    have := M.rk_mono hDC; omega
  have h𝒮 : IsPavingCollection M.rank 𝒮 := ⟨hdimS, fun C₁ hC₁ C₂ hC₂ hne ↦ ?_⟩
  · refine ⟨h𝒮, ext_of_isIndep_iff fun V ↦ ?_⟩
    rw [ofPavingCollection_isIndep_iff]; constructor
    · exact fun hV ↦ ⟨hV.rk_eq_finrank ▸ M.rk_le_rank V,
        fun ⟨hC, _⟩ ↦ ((M.isCircuit_def V).mp hC).1 hV⟩
    · rintro ⟨hle, hnotS⟩
      by_cases hlt : Module.finrank F V < M.rank
      · exact hM.isIndep_of_finrank_lt hlt
      · have hdimV : Module.finrank F V = M.rank := by omega
        by_contra hdep
        obtain ⟨C, hCV, hC⟩ := ((M.isDep_def V).mpr hdep).exists_isCircuit_le
        have hCEq : C = V := Submodule.eq_of_le_of_finrank_eq hCV
          (le_antisymm (Submodule.finrank_mono hCV) (hdimV ▸ hM C hC))
        subst hCEq
        obtain ⟨D, hDC, hdimD⟩ := Submodule.exists_le_and_finrank_eq C (by omega : M.rank - 1 ≤ _)
        have hDlt : D < C := lt_of_le_of_ne hDC fun heq ↦ by subst heq; omega
        have hDrk : M.rk D = Module.finrank F D := ((M.isCircuit_def C).mp hC).2 D hDlt
        have hcdep := ((M.isCircuit_def C).mp hC).1; rw [isDep_def, isIndep_def] at hcdep
        have := M.rk_mono hDC; have := M.rk_le_finrank C; exact hnotS ⟨hC, by omega⟩
  · have hFinf : M.IsFlat (C₁ ⊓ C₂) := (hflat C₁ hC₁.1 hC₁.2).inf (hflat C₂ hC₂.1 hC₂.2)
    have hnotle : ¬ C₁ ≤ C₁ ⊓ C₂ := fun hle ↦ hne (Submodule.eq_of_le_of_finrank_eq
      (hle.trans inf_le_right) (by rw [hdimS C₁ hC₁, hdimS C₂ hC₂]))
    obtain ⟨x, hx₁, hxinf⟩ := not_le_iff_exists_mem_notMem.mp hnotle
    have hlt := hFinf x hxinf
    have hsup_le : M.rk ((C₁ ⊓ C₂) ⊔ F ∙ x) ≤ M.rk C₁ :=
      M.rk_mono (sup_le inf_le_left (span_le.mpr (Set.singleton_subset_iff.mpr hx₁)))
    have hinf_dim_lt : Module.finrank F ↥(C₁ ⊓ C₂) < M.rank :=
      hdimS C₁ hC₁ ▸ Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_of_ne inf_le_left fun heq ↦ hnotle heq.ge)
    have hind := (hM.isIndep_of_finrank_lt hinf_dim_lt).rk_eq_finrank
    have hrk₁ := hC₁.2; omega

end Converse

/-! ### 5. Concrete Non-Uniform Paving Witness over `ZMod 2` -/

section Witnesses

private abbrev zmodTwoPlane : Submodule (ZMod 2) (Fin 3 → ZMod 2) :=
  ((ZMod 2) ∙ (![1, 0, 0] : Fin 3 → ZMod 2)) ⊔ ((ZMod 2) ∙ (![0, 1, 0] : Fin 3 → ZMod 2))

private lemma zmodTwo_e0_ne_zero : (![1, 0, 0] : Fin 3 → ZMod 2) ≠ 0 :=
  fun h ↦ by have h0 := congrFun h 0; simp at h0

private lemma zmodTwo_e1_notMem_e0 :
    (![0, 1, 0] : Fin 3 → ZMod 2) ∉ (ZMod 2) ∙ (![1, 0, 0] : Fin 3 → ZMod 2) := fun h ↦ by
  rcases Submodule.mem_span_singleton.mp h with ⟨c, hc⟩; have h1 := congrFun hc 1; simp at h1

private lemma zmodTwoPlane_finrank : Module.finrank (ZMod 2) zmodTwoPlane = 2 := by
  rw [Submodule.finrank_sup_span_singleton zmodTwo_e1_notMem_e0,
    finrank_span_singleton zmodTwo_e0_ne_zero]

/-- Concrete paving collection over `ZMod 2`: the singleton coordinate plane `span {e₀, e₁}` in
`Fin 3 → ZMod 2` forms a paving collection of parameter `2`. -/
theorem zmod_two_singleton_plane_isPavingCollection :
    IsPavingCollection 2 ({((ZMod 2) ∙ (![1, 0, 0] : Fin 3 → ZMod 2)) ⊔
      ((ZMod 2) ∙ (![0, 1, 0] : Fin 3 → ZMod 2))} : Set (Submodule (ZMod 2) (Fin 3 → ZMod 2))) :=
  (isPavingCollection_singleton 2 zmodTwoPlane).mpr zmodTwoPlane_finrank

/-- Concrete non-vacuity witness on `Fin 3 → ZMod 2`: the rank-`2` $q$-matroid constructed from the
singleton coordinate plane `P = span {e₀, e₁}` is paving and has `P` as a rank-`1` cyclic flat. -/
theorem ofPavingCollection_zmod_two_plane_isPaving :
    let P : Submodule (ZMod 2) (Fin 3 → ZMod 2) :=
      ((ZMod 2) ∙ (![1, 0, 0] : Fin 3 → ZMod 2)) ⊔ ((ZMod 2) ∙ (![0, 1, 0] : Fin 3 → ZMod 2))
    let M := ofPavingCollection (by decide : 1 ≤ 2)
      (by rw [Module.finrank_fin_fun] : 2 + 1 ≤ Module.finrank (ZMod 2) (Fin 3 → ZMod 2))
      zmod_two_singleton_plane_isPavingCollection
    M.IsPaving ∧ M.rank = 2 ∧ M.rk P = 1 ∧ M.IsCyclicFlat P :=
  ⟨ofPavingCollection_isPaving _ _ _, ofPavingCollection_rank _ _ _,
    ofPavingCollection_rk_of_mem _ _ _ (Set.mem_singleton _),
    (ofPavingCollection_isCyclicFlat_iff _ _ _ _).mpr (Or.inl (Set.mem_singleton _))⟩

/-- Concrete non-equivalence witness on `Fin 3 → ZMod 2`: the rank-`2` paving $q$-matroid
constructed from a singleton plane `{P}` is not linearly equivalent to the uniform $q$-matroid
`uniform (ZMod 2) (Fin 3 → ZMod 2) 2`. -/
theorem ofPavingCollection_zmod_two_plane_not_isEquiv_uniform :
    ¬ (ofPavingCollection (by decide : 1 ≤ 2)
        (by rw [Module.finrank_fin_fun] : 2 + 1 ≤ Module.finrank (ZMod 2) (Fin 3 → ZMod 2))
        zmod_two_singleton_plane_isPavingCollection).IsEquiv
      (uniform (ZMod 2) (Fin 3 → ZMod 2) 2) := by
  rintro ⟨e⟩
  have hcirc := (ofPavingCollection_isCircuit_iff (by decide : 1 ≤ 2)
      (by rw [Module.finrank_fin_fun] : 2 + 1 ≤ Module.finrank (ZMod 2) (Fin 3 → ZMod 2))
      zmod_two_singleton_plane_isPavingCollection zmodTwoPlane).mpr (Or.inl (Set.mem_singleton _))
  have humap := (uniform_isCircuit_iff 2 _).mp ((e.map_isCircuit_iff zmodTwoPlane).mpr hcirc)
  have hdim := (Submodule.equivMapOfInjective e.toLinearEquiv.toLinearMap e.toLinearEquiv.injective
      zmodTwoPlane).finrank_eq.symm.trans zmodTwoPlane_finrank
  omega

end Witnesses

end QMatroid
