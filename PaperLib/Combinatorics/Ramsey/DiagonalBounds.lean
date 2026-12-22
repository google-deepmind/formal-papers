module

public import PaperLib.Combinatorics.GirthRamseyTheory.RamseyArrows
public import Mathlib.Data.Nat.Choose.Multinomial

import Mathlib.Combinatorics.SimpleGraph.Circulant

/-!
# Clique Ramsey Numbers, Multinomial Upper Bounds, and Erdős's Diagonal Lower Bound

This module develops multicolor and two-color clique Ramsey numbers on top of
`SimpleGraph.edgeRamseyNumber` and `SimpleGraph.edgeRamseyNumber₂`:

1. **Clique Ramsey numbers and boundary values**: `SimpleGraph.multicolorCliqueRamsey` and
   `SimpleGraph.cliqueRamsey`, threshold equivalences, `Fin 2` consistency, symmetry, and exact
   values at `0`, `1`, `[IsEmpty κ]`, and `[Unique κ]`.
2. **Recurrences, parity refinement, and multinomial bounds**: palette reindexing invariance,
   monotonicity, neighbor-degree recurrences, Greenwood–Gleason even-parity refinement, and the
   multicolor multinomial upper bound with singleton sharpness.
3. **Erdős's probabilistic diagonal lower bound**: union-bound counting criterion
   `N.choose k * 2 < 2 ^ (k.choose 2) → N < cliqueRamsey k k` and exponential bounds
   `2 ^ (k / 2) < cliqueRamsey k k` (`3 ≤ k`) and `2 ^ (k / 2) ≤ cliqueRamsey k k` (`2 ≤ k`).
4. **Exact small values and separation witnesses**: `R(2, t) = R(t, 2) = t` (`1 ≤ t`),
   `R(3, 3) = 6`, `R(3, 4) = R(4, 3) = 9`, and `[Nontrivial]` separation witnesses.

## Main declarations

- `SimpleGraph.multicolorCliqueRamsey`, `SimpleGraph.cliqueRamsey`: multicolor and two-color clique
  Ramsey numbers defined via `SimpleGraph.edgeRamseyNumber` and `SimpleGraph.edgeRamseyNumber₂`.
- `SimpleGraph.multicolorCliqueRamsey_le_iff`, `SimpleGraph.lt_multicolorCliqueRamsey_iff`,
  `SimpleGraph.cliqueRamsey_le_iff`, `SimpleGraph.lt_cliqueRamsey_iff`: threshold equivalences.
- `SimpleGraph.cliqueRamsey_le_add`, `SimpleGraph.cliqueRamsey_add_one_le_add_of_even`,
  `SimpleGraph.multicolorCliqueRamsey_add_card_le`: neighbor-degree recurrences and
  Greenwood–Gleason even-parity refinement.
- `SimpleGraph.multicolorCliqueRamsey_le_multinomial`, `SimpleGraph.cliqueRamsey_le_choose`:
  multicolor multinomial and two-color binomial upper bounds.
- `SimpleGraph.lt_cliqueRamsey_of_choose_mul_two_lt`,
  `SimpleGraph.two_pow_div_two_lt_cliqueRamsey`,
  `SimpleGraph.two_pow_div_two_le_cliqueRamsey`: Erdős's union-bound counting criterion and
  exponential diagonal lower bounds.
- `SimpleGraph.cliqueRamsey_two_left`, `SimpleGraph.cliqueRamsey_two_right`,
  `SimpleGraph.cliqueRamsey_three_three`, `SimpleGraph.cliqueRamsey_three_four`,
  `SimpleGraph.cliqueRamsey_four_three`: exact small clique Ramsey numbers.
-/

public section

open scoped Nat

namespace SimpleGraph

/-! ### 1. Multicolor and Two-Color Clique Ramsey Numbers -/

section DefsAndBoundary

/-- The multicolor clique Ramsey number of a `κ`-indexed tuple of clique orders `k : κ → ℕ`,
defined as the graph Ramsey number of `fun i ↦ (⊤ : SimpleGraph (Fin (k i)))`. -/
noncomputable def multicolorCliqueRamsey {κ : Type*} (k : κ → ℕ) : ℕ :=
  edgeRamseyNumber (fun i ↦ (⊤ : SimpleGraph (Fin (k i))))

/-- Definitional equality unfolding `SimpleGraph.multicolorCliqueRamsey` into
`SimpleGraph.edgeRamseyNumber`. -/
lemma multicolorCliqueRamsey_def {κ : Type*} (k : κ → ℕ) :
    multicolorCliqueRamsey k = edgeRamseyNumber (fun i ↦ (⊤ : SimpleGraph (Fin (k i)))) := by rfl

/-- Attainment of `multicolorCliqueRamsey` on `⊤ : SimpleGraph (Fin (multicolorCliqueRamsey k))`
for finite color palettes `κ`. -/
theorem isEdgeRamsey_top_multicolorCliqueRamsey {κ : Type*} [Finite κ] (k : κ → ℕ) :
    (⊤ : SimpleGraph (Fin (multicolorCliqueRamsey k))).IsEdgeRamsey
      (fun i ↦ (⊤ : SimpleGraph (Fin (k i)))) := by
  rw [multicolorCliqueRamsey_def]
  exact isEdgeRamsey_top_edgeRamseyNumber _

/-- Threshold characterization of `SimpleGraph.multicolorCliqueRamsey` for finite palettes `κ`. -/
@[simp, grind =]
theorem multicolorCliqueRamsey_le_iff {κ : Type*} [Finite κ] {k : κ → ℕ} {N : ℕ} :
    multicolorCliqueRamsey k ≤ N ↔
      (⊤ : SimpleGraph (Fin N)).IsEdgeRamsey (fun i ↦ (⊤ : SimpleGraph (Fin (k i)))) := by
  rw [multicolorCliqueRamsey_def, edgeRamseyNumber_le_iff]

/-- Strict lower-bound characterization of `SimpleGraph.multicolorCliqueRamsey` for finite `κ`. -/
theorem lt_multicolorCliqueRamsey_iff {κ : Type*} [Finite κ] {k : κ → ℕ} {N : ℕ} :
    N < multicolorCliqueRamsey k ↔
      ¬ (⊤ : SimpleGraph (Fin N)).IsEdgeRamsey (fun i ↦ (⊤ : SimpleGraph (Fin (k i)))) := by
  rw [← not_le, multicolorCliqueRamsey_le_iff]

/-- The two-color clique Ramsey number `R(s, t)` of complete graphs `K_s` and `K_t`, defined as
`edgeRamseyNumber₂ (⊤ : SimpleGraph (Fin s)) (⊤ : SimpleGraph (Fin t))`. -/
noncomputable def cliqueRamsey (s t : ℕ) : ℕ :=
  edgeRamseyNumber₂ (⊤ : SimpleGraph (Fin s)) (⊤ : SimpleGraph (Fin t))

/-- Definitional equality unfolding `SimpleGraph.cliqueRamsey` into
`SimpleGraph.edgeRamseyNumber₂`. -/
lemma cliqueRamsey_def (s t : ℕ) :
    cliqueRamsey s t =
      edgeRamseyNumber₂ (⊤ : SimpleGraph (Fin s)) (⊤ : SimpleGraph (Fin t)) := by rfl

/-- Attainment of `cliqueRamsey` on `⊤ : SimpleGraph (Fin (cliqueRamsey s t))`. -/
theorem isEdgeRamsey₂_top_cliqueRamsey (s t : ℕ) :
    (⊤ : SimpleGraph (Fin (cliqueRamsey s t))).IsEdgeRamsey₂
      (⊤ : SimpleGraph (Fin s)) (⊤ : SimpleGraph (Fin t)) := by
  rw [cliqueRamsey_def]
  exact isEdgeRamsey₂_top_edgeRamseyNumber₂ _ _

/-- Threshold characterization of `SimpleGraph.cliqueRamsey`. -/
@[simp, grind =]
theorem cliqueRamsey_le_iff {s t N : ℕ} :
    cliqueRamsey s t ≤ N ↔
      (⊤ : SimpleGraph (Fin N)).IsEdgeRamsey₂
        (⊤ : SimpleGraph (Fin s)) (⊤ : SimpleGraph (Fin t)) := by
  rw [cliqueRamsey_def, edgeRamseyNumber₂_le_iff]

/-- Strict lower-bound characterization of `SimpleGraph.cliqueRamsey`. -/
theorem lt_cliqueRamsey_iff {s t N : ℕ} :
    N < cliqueRamsey s t ↔
      ¬ (⊤ : SimpleGraph (Fin N)).IsEdgeRamsey₂
        (⊤ : SimpleGraph (Fin s)) (⊤ : SimpleGraph (Fin t)) := by
  rw [← not_le, cliqueRamsey_le_iff]

/-- Consistency between `SimpleGraph.multicolorCliqueRamsey` on `Fin 2` and `cliqueRamsey`. -/
theorem multicolorCliqueRamsey_fin_two (k : Fin 2 → ℕ) :
    multicolorCliqueRamsey k = cliqueRamsey (k 0) (k 1) := by
  apply le_antisymm
  · rw [multicolorCliqueRamsey_le_iff, isEdgeRamsey_iff]
    exact fun C ↦ (isEdgeRamsey₂_iff.mp (isEdgeRamsey₂_top_cliqueRamsey (k 0) (k 1)) C).elim
      (⟨0, ·⟩) (⟨1, ·⟩)
  · rw [cliqueRamsey_le_iff, isEdgeRamsey₂_iff]
    intro C
    obtain ⟨i, hi⟩ := isEdgeRamsey_iff.mp (isEdgeRamsey_top_multicolorCliqueRamsey k) C
    fin_cases i; exacts [Or.inl hi, Or.inr hi]

/-- Symmetry of two-color clique Ramsey numbers: `cliqueRamsey s t = cliqueRamsey t s`. -/
theorem cliqueRamsey_comm (s t : ℕ) : cliqueRamsey s t = cliqueRamsey t s := by
  rw [cliqueRamsey_def, cliqueRamsey_def, edgeRamseyNumber₂_comm]

/-- Left zero boundary value: `cliqueRamsey 0 t = 0` since `K_0` embeds into every graph. -/
@[simp, grind =]
theorem cliqueRamsey_zero_left (t : ℕ) : cliqueRamsey 0 t = 0 := by
  rw [← Nat.le_zero, cliqueRamsey_le_iff, isEdgeRamsey₂_iff]
  exact fun _ ↦ Or.inl ⟨⟨⟨Fin.elim0, fun {x} ↦ Fin.elim0 x⟩, fun {x} ↦ Fin.elim0 x⟩⟩

/-- Right zero boundary value: `cliqueRamsey s 0 = 0`. -/
@[simp, grind =]
theorem cliqueRamsey_zero_right (s : ℕ) : cliqueRamsey s 0 = 0 := by
  rw [cliqueRamsey_comm, cliqueRamsey_zero_left]

/-- Left unit boundary value: for `1 ≤ t`, `cliqueRamsey 1 t = 1`. -/
theorem cliqueRamsey_one_left {t : ℕ} (ht : 1 ≤ t) : cliqueRamsey 1 t = 1 := by
  apply le_antisymm
  · rw [cliqueRamsey_le_iff, isEdgeRamsey₂_iff]
    exact fun _ ↦ Or.inl ⟨⟨⟨id, fun {x y} hxy ↦ (hxy (Subsingleton.elim x y)).elim⟩,
      Function.injective_id⟩⟩
  · rw [Nat.add_one_le_iff, lt_cliqueRamsey_iff, isEdgeRamsey₂_iff]
    intro h
    cases h default with
    | inl hf => obtain ⟨f⟩ := hf; exact Fin.elim0 (f 0)
    | inr hg => obtain ⟨g⟩ := hg; exact Fin.elim0 (g ⟨0, ht⟩)

/-- Right unit boundary value: for `1 ≤ s`, `cliqueRamsey s 1 = 1`. -/
theorem cliqueRamsey_one_right {s : ℕ} (hs : 1 ≤ s) : cliqueRamsey s 1 = 1 := by
  rw [cliqueRamsey_comm, cliqueRamsey_one_left hs]

/-- If some color `i : κ` has target clique order `k i = 0`, then `multicolorCliqueRamsey k = 0`. -/
theorem multicolorCliqueRamsey_eq_zero_of_exists_eq_zero {κ : Type*} {k : κ → ℕ}
    (h : ∃ i, k i = 0) : multicolorCliqueRamsey k = 0 := by
  obtain ⟨i, hi⟩ := h
  rw [multicolorCliqueRamsey_def, edgeRamseyNumber_def, ← Nat.le_zero]
  refine Nat.sInf_le (isEdgeRamsey_iff.mpr fun _ ↦ ⟨i, ?_⟩)
  rw [hi]
  exact ⟨⟨⟨Fin.elim0, fun {x} ↦ Fin.elim0 x⟩, fun {x} ↦ Fin.elim0 x⟩⟩

/-- Over a finite color palette `κ`, if `1 ≤ k i` for every `i` and `k i = 1` for at least one
color `i`, then `multicolorCliqueRamsey k = 1`. -/
theorem multicolorCliqueRamsey_eq_one_of_exists_eq_one {κ : Type*} [Finite κ] {k : κ → ℕ}
    (hk : ∀ i, 1 ≤ k i) (h1 : ∃ i, k i = 1) : multicolorCliqueRamsey k = 1 := by
  obtain ⟨i₀, hi₀⟩ := h1
  apply le_antisymm
  · rw [multicolorCliqueRamsey_le_iff, isEdgeRamsey_iff]
    refine fun _ ↦ ⟨i₀, ?_⟩
    rw [hi₀]
    exact ⟨⟨⟨id, fun {x y} hxy ↦ (hxy (Subsingleton.elim x y)).elim⟩, Function.injective_id⟩⟩
  · rw [Nat.add_one_le_iff, lt_multicolorCliqueRamsey_iff, isEdgeRamsey_iff]
    intro h; obtain ⟨i, ⟨f⟩⟩ := h default; exact Fin.elim0 (f ⟨0, hk i⟩)

/-- Over an empty color palette `[IsEmpty κ]`, `multicolorCliqueRamsey k = 2`, the smallest `N` for
which `⊤ : SimpleGraph (Fin N)` has at least one edge and hence admits no `κ`-edge-labeling. -/
theorem multicolorCliqueRamsey_isEmpty {κ : Type*} [IsEmpty κ] (k : κ → ℕ) :
    multicolorCliqueRamsey k = 2 := by
  apply le_antisymm
  · rw [multicolorCliqueRamsey_le_iff, isEdgeRamsey_iff]
    exact fun C ↦ isEmptyElim (C ⟨s(0, 1), by decide⟩)
  · by_contra! hlt
    have h1 : multicolorCliqueRamsey k ≤ 1 := by omega
    rw [multicolorCliqueRamsey_le_iff, isEdgeRamsey_iff] at h1
    have hne : ∀ e : (⊤ : SimpleGraph (Fin 1)).edgeSet, False := by
      rintro ⟨e, he⟩
      induction e using Sym2.inductionOn with | mk x y => exact he (Subsingleton.elim x y)
    obtain ⟨i, -⟩ := h1 (fun e ↦ (hne e).elim)
    exact isEmptyElim i

/-- Over a singleton color palette `[Unique κ]`, `multicolorCliqueRamsey k = k default`. -/
theorem multicolorCliqueRamsey_unique {κ : Type*} [Unique κ] (k : κ → ℕ) :
    multicolorCliqueRamsey k = k default := by
  apply le_antisymm
  · rw [multicolorCliqueRamsey_le_iff, isEdgeRamsey_iff]
    intro C; refine ⟨default, ?_⟩
    have hlg : C.labelGraph default = ⊤ := by
      ext x y; simp only [TopEdgeLabeling.labelGraph_adj, top_adj]
      exact ⟨fun ⟨hxy, _⟩ ↦ hxy, fun hxy ↦ ⟨hxy, Subsingleton.elim _ _⟩⟩
    rw [hlg]; exact IsContained.refl _
  · by_contra! hlt
    obtain ⟨i, ⟨f⟩⟩ := isEdgeRamsey_iff.mp (isEdgeRamsey_top_multicolorCliqueRamsey k) default
    rw [Subsingleton.elim i default] at f
    have hcard := Fintype.card_le_of_injective f f.injective
    simp only [Fintype.card_fin] at hcard; omega

end DefsAndBoundary

/-! ### 2. Recurrences, Greenwood–Gleason Parity, and Multinomial Upper Bounds -/

section RecurrencesAndMultinomial

/-- Invariance of `multicolorCliqueRamsey` under reindexing a finite color palette along an
equivalence `e : κ' ≃ κ`. -/
theorem multicolorCliqueRamsey_comp_equiv {κ κ' : Type*} [Finite κ] (e : κ' ≃ κ) (k : κ → ℕ) :
    multicolorCliqueRamsey (k ∘ e) = multicolorCliqueRamsey k := by
  have : Finite κ' := Finite.of_equiv κ e.symm
  apply le_antisymm
  · rw [multicolorCliqueRamsey_le_iff, isEdgeRamsey_iff]; intro C
    obtain ⟨i, hi⟩ := isEdgeRamsey_iff.mp (isEdgeRamsey_top_multicolorCliqueRamsey k)
      (C.compRight e)
    have hlg : (C.compRight e).labelGraph i = C.labelGraph (e.symm i) := by
      simpa using C.labelGraph_compRight_of_injective e.injective (e.symm i)
    have heq : k (e (e.symm i)) = k i := congrArg k (e.apply_symm_apply i)
    exact ⟨e.symm i, (Iso.completeGraph (finCongr heq)).isContained.trans (hlg ▸ hi)⟩
  · rw [multicolorCliqueRamsey_le_iff, isEdgeRamsey_iff]; intro C
    obtain ⟨j, hj⟩ := isEdgeRamsey_iff.mp (isEdgeRamsey_top_multicolorCliqueRamsey (k ∘ e))
      (C.compRight e.symm)
    have hlg : (C.compRight e.symm).labelGraph j = C.labelGraph (e j) := by
      simpa using C.labelGraph_compRight_of_injective e.symm.injective (e j)
    exact ⟨e j, hlg ▸ hj⟩

/-- Componentwise monotonicity of `SimpleGraph.multicolorCliqueRamsey` on a finite palette. -/
theorem multicolorCliqueRamsey_mono {κ : Type*} [Finite κ] {k k' : κ → ℕ}
    (h : ∀ i, k i ≤ k' i) : multicolorCliqueRamsey k ≤ multicolorCliqueRamsey k' := by
  rw [multicolorCliqueRamsey_le_iff]
  exact (isEdgeRamsey_top_multicolorCliqueRamsey k').mono_target fun i ↦
    isContained_top_iff.mpr ⟨Fin.castLEEmb (h i)⟩

/-- Monotonicity of `SimpleGraph.cliqueRamsey` in both target clique sizes. -/
theorem cliqueRamsey_mono {s s' t t' : ℕ} (hs : s ≤ s') (ht : t ≤ t') :
    cliqueRamsey s t ≤ cliqueRamsey s' t' := by
  rw [cliqueRamsey_le_iff]
  exact (isEdgeRamsey₂_top_cliqueRamsey s' t').mono_target
    (isContained_top_iff.mpr ⟨Fin.castLEEmb hs⟩) (isContained_top_iff.mpr ⟨Fin.castLEEmb ht⟩)

private lemma top_isContained_of_neighborSet {V : Type*} (G : SimpleGraph V) (v₀ : V) {m : ℕ}
    (h : (⊤ : SimpleGraph (Fin m)) ⊑ G.induce {u : V | G.Adj v₀ u}) :
    (⊤ : SimpleGraph (Fin (m + 1))) ⊑ G := by
  obtain ⟨g⟩ := h
  let f : Fin (m + 1) → V := Fin.cases v₀ (fun x ↦ (g x).val)
  have hf_adj : ∀ x y : Fin (m + 1), x ≠ y → G.Adj (f x) (f y) := by
    refine Fin.cases ?_ (fun x' ↦ ?_)
    · exact Fin.cases (fun h00 ↦ (h00 rfl).elim) (fun y' _ ↦ (g y').property)
    · refine Fin.cases (fun _ ↦ ((g x').property).symm) (fun y' hne ↦ ?_)
      exact g.toHom.map_adj fun hxy ↦ hne (congrArg Fin.succ hxy)
  exact ⟨⟨⟨f, fun {x y} hxy ↦ hf_adj x y hxy⟩,
    fun x y hxy ↦ by_contra fun hne ↦ (hf_adj x y hne).ne hxy⟩⟩

private lemma isEdgeRamsey₂_of_le_degree_labelGraph {V : Type*} [Fintype V] [DecidableEq V]
    (C : TopEdgeLabeling V (Fin 2)) (v₀ : V) {s t : ℕ} (hs : 2 ≤ s)
    (hdeg : cliqueRamsey (s - 1) t ≤ (C.labelGraph 0).degree v₀) :
    (⊤ : SimpleGraph (Fin s)) ⊑ C.labelGraph 0 ∨
      (⊤ : SimpleGraph (Fin t)) ⊑ C.labelGraph 1 := by
  let S : Set V := {u : V | (C.labelGraph 0).Adj v₀ u}
  have hcard : Fintype.card (Fin (cliqueRamsey (s - 1) t)) ≤ Fintype.card S := by
    rw [Fintype.card_fin]; exact hdeg.trans_eq ((C.labelGraph 0).card_neighborSet_eq_degree v₀).symm
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard
  let embV : Fin (cliqueRamsey (s - 1) t) ↪ V := emb.trans (Function.Embedding.subtype _)
  cases isEdgeRamsey₂_iff.mp (isEdgeRamsey₂_top_cliqueRamsey (s - 1) t)
      (TopEdgeLabeling.pullback C embV) with
  | inl hg0 =>
    obtain ⟨g0⟩ := hg0
    have hind : (⊤ : SimpleGraph (Fin (s - 1))) ⊑ (C.labelGraph 0).induce S := by
      refine ⟨⟨⟨fun x ↦ emb (g0 x), fun {x y} hxy ↦ ?_⟩, emb.injective.comp g0.injective⟩⟩
      obtain ⟨hne, hget⟩ := (TopEdgeLabeling.labelGraph_adj (g0 x) (g0 y)).mp
        (g0.toHom.map_adj hxy)
      exact (TopEdgeLabeling.labelGraph_adj (embV (g0 x)) (embV (g0 y))).mpr
        ⟨embV.injective.ne hne, hget⟩
    have hsub : s - 1 + 1 = s := by omega
    exact Or.inl (hsub ▸ top_isContained_of_neighborSet (C.labelGraph 0) v₀ hind)
  | inr hg1 =>
    exact Or.inr
      (hg1.trans (Copy.isContained_labelGraph_pullback ⟨⟨embV, by simp⟩, embV.injective⟩ C 1))

private lemma degree_labelGraph_zero_add_one {V : Type*} [Fintype V] [DecidableEq V]
    (C : TopEdgeLabeling V (Fin 2)) (v : V) :
    (C.labelGraph 0).degree v + (C.labelGraph 1).degree v + 1 = Fintype.card V := by
  have hpart :
      ((Finset.univ.erase v).filter ((C.labelGraph 0).Adj v)).card +
        ((Finset.univ.erase v).filter (fun u ↦ ¬ (C.labelGraph 0).Adj v u)).card + 1 =
      Fintype.card V := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_erase_add_one (Finset.mem_univ v),
      Finset.card_univ]
  have hd0 : ((Finset.univ.erase v).filter ((C.labelGraph 0).Adj v)).card =
      (C.labelGraph 0).degree v := by
    rw [← card_neighborFinset_eq_degree]; congr 1; ext u
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, mem_neighborFinset]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.ne.symm, h⟩⟩
  have hd1 : ((Finset.univ.erase v).filter (fun u ↦ ¬ (C.labelGraph 0).Adj v u)).card =
      (C.labelGraph 1).degree v := by
    rw [← card_neighborFinset_eq_degree]; congr 1; ext u
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, mem_neighborFinset,
      C.labelGraph_one_eq_compl, compl_adj]
    exact and_congr_left' ne_comm
  omega

private lemma isEdgeRamsey₂_of_le_degree_labelGraph_one {V : Type*} [Fintype V] [DecidableEq V]
    (C : TopEdgeLabeling V (Fin 2)) (v₀ : V) {s t : ℕ} (ht : 2 ≤ t)
    (hdeg : cliqueRamsey s (t - 1) ≤ (C.labelGraph 1).degree v₀) :
    (⊤ : SimpleGraph (Fin s)) ⊑ C.labelGraph 0 ∨
      (⊤ : SimpleGraph (Fin t)) ⊑ C.labelGraph 1 := by
  let e : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  have he0 : (C.compRight e).labelGraph 0 = C.labelGraph 1 := by
    simpa [e] using C.labelGraph_compRight_of_injective e.injective 1
  have he1 : (C.compRight e).labelGraph 1 = C.labelGraph 0 := by
    simpa [e] using C.labelGraph_compRight_of_injective e.injective 0
  have hdeg' : cliqueRamsey (t - 1) s ≤ ((C.compRight e).labelGraph 0).degree v₀ := by
    rwa [cliqueRamsey_comm, ← ncard_neighborSet, he0, ncard_neighborSet]
  rcases isEdgeRamsey₂_of_le_degree_labelGraph (C.compRight e) v₀ ht hdeg' with h0 | h1
  exacts [Or.inr (he0 ▸ h0), Or.inl (he1 ▸ h1)]

private lemma one_le_cliqueRamsey {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    1 ≤ cliqueRamsey s t := by
  calc 1 = cliqueRamsey 1 1 := (cliqueRamsey_one_left le_rfl).symm
    _ ≤ cliqueRamsey s t := cliqueRamsey_mono hs ht

/-- **Two-color neighbor-degree Ramsey recurrence.** For `2 ≤ s` and `2 ≤ t`,
`cliqueRamsey s t ≤ cliqueRamsey (s - 1) t + cliqueRamsey s (t - 1)`. -/
theorem cliqueRamsey_le_add {s t : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t) :
    cliqueRamsey s t ≤ cliqueRamsey (s - 1) t + cliqueRamsey s (t - 1) := by
  set N := cliqueRamsey (s - 1) t + cliqueRamsey s (t - 1)
  rw [cliqueRamsey_le_iff, isEdgeRamsey₂_iff]; intro C
  have h1 : 1 ≤ cliqueRamsey (s - 1) t := one_le_cliqueRamsey (by omega) (by omega)
  let v₀ : Fin N := ⟨0, by omega⟩
  have hsum := degree_labelGraph_zero_add_one C v₀; rw [Fintype.card_fin] at hsum
  by_cases hdeg0 : cliqueRamsey (s - 1) t ≤ (C.labelGraph 0).degree v₀
  · exact isEdgeRamsey₂_of_le_degree_labelGraph C v₀ hs hdeg0
  · exact isEdgeRamsey₂_of_le_degree_labelGraph_one C v₀ ht (by omega)

/-- **Greenwood–Gleason even-parity Ramsey refinement.** For `2 ≤ s` and `2 ≤ t`, if both
`cliqueRamsey (s - 1) t` and `cliqueRamsey s (t - 1)` are even, then
`cliqueRamsey s t + 1 ≤ cliqueRamsey (s - 1) t + cliqueRamsey s (t - 1)`. -/
theorem cliqueRamsey_add_one_le_add_of_even {s t : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t)
    (he0 : Even (cliqueRamsey (s - 1) t)) (he1 : Even (cliqueRamsey s (t - 1))) :
    cliqueRamsey s t + 1 ≤ cliqueRamsey (s - 1) t + cliqueRamsey s (t - 1) := by
  obtain ⟨a, ha⟩ := he0; obtain ⟨b, hb⟩ := he1
  have h1a : 1 ≤ cliqueRamsey (s - 1) t := one_le_cliqueRamsey (by omega) (by omega)
  have h1b : 1 ≤ cliqueRamsey s (t - 1) := one_le_cliqueRamsey (by omega) (by omega)
  set N := cliqueRamsey (s - 1) t + cliqueRamsey s (t - 1) - 1
  suffices hN : cliqueRamsey s t ≤ N by omega
  rw [cliqueRamsey_le_iff, isEdgeRamsey₂_iff]; intro C
  by_contra hno; rw [not_or] at hno
  have hdeg_eq : ∀ v : Fin N, (C.labelGraph 0).degree v = cliqueRamsey (s - 1) t - 1 := fun v ↦ by
    have hsum := degree_labelGraph_zero_add_one C v; rw [Fintype.card_fin] at hsum
    have hlt0 : (C.labelGraph 0).degree v < cliqueRamsey (s - 1) t := by
      by_contra! hge0
      rcases isEdgeRamsey₂_of_le_degree_labelGraph C v hs hge0 with h0 | h1
      exacts [hno.1 h0, hno.2 h1]
    have hlt1 : (C.labelGraph 1).degree v < cliqueRamsey s (t - 1) := by
      by_contra! hge1
      rcases isEdgeRamsey₂_of_le_degree_labelGraph_one C v ht hge1 with h0 | h1
      exacts [hno.1 h0, hno.2 h1]
    omega
  have hhand := (C.labelGraph 0).sum_degrees_eq_twice_card_edges
  simp_rw [hdeg_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hhand
  have hoddN : Odd N := ⟨a + b - 1, by omega⟩
  have hoddD : Odd (cliqueRamsey (s - 1) t - 1) := ⟨a - 1, by omega⟩
  have hodd : Odd (N * (cliqueRamsey (s - 1) t - 1)) := hoddN.mul hoddD
  rw [hhand] at hodd
  exact Nat.not_odd_iff_even.mpr (even_two_mul _) hodd

/-- **Multicolor neighbor-pigeonhole Ramsey recurrence.** Over a nonempty finite color palette `κ`,
if `2 ≤ k i` for every `i : κ`, then
`multicolorCliqueRamsey k + Fintype.card κ ≤
  2 + ∑ i : κ, multicolorCliqueRamsey (Function.update k i (k i - 1))`. -/
theorem multicolorCliqueRamsey_add_card_le {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {k : κ → ℕ} (hk : ∀ i, 2 ≤ k i) :
    multicolorCliqueRamsey k + Fintype.card κ ≤
      2 + ∑ i : κ, multicolorCliqueRamsey (Function.update k i (k i - 1)) := by
  let r : κ → ℕ := fun i ↦ multicolorCliqueRamsey (Function.update k i (k i - 1))
  have hr_pos : ∀ i, 1 ≤ r i := fun i ↦ by
    obtain ⟨i₀⟩ := ‹Nonempty κ›
    calc 1 = multicolorCliqueRamsey (fun _ : κ ↦ 1) :=
          (multicolorCliqueRamsey_eq_one_of_exists_eq_one (fun _ ↦ le_rfl) ⟨i₀, rfl⟩).symm
      _ ≤ r i := multicolorCliqueRamsey_mono fun j ↦ by
          by_cases hji : j = i
          · subst hji; simp only [Function.update_self]; have := hk j; omega
          · simp only [Function.update_of_ne hji]; have := hk j; omega
  have hsum_ge : Fintype.card κ ≤ ∑ i : κ, r i := by
    calc Fintype.card κ = ∑ _i : κ, 1 := by simp
      _ ≤ ∑ i : κ, r i := Finset.sum_le_sum fun i _ ↦ hr_pos i
  set N := 2 + ∑ i : κ, r i - Fintype.card κ
  suffices hle : multicolorCliqueRamsey k ≤ N by
    change multicolorCliqueRamsey k + Fintype.card κ ≤ 2 + ∑ i : κ, r i; omega
  rw [multicolorCliqueRamsey_le_iff, isEdgeRamsey_iff]; intro C
  have hcard_pos : 1 ≤ Fintype.card κ := Fintype.card_pos
  let v₀ : Fin N := ⟨0, by omega⟩
  let f : {u : Fin N // u ≠ v₀} → κ := fun u ↦ C.get v₀ u.val u.property.symm
  have hfib : ∑ i : κ, Fintype.card {u : {u : Fin N // u ≠ v₀} // f u = i} = N - 1 := by
    rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv f),
      Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  have hlt_sum : ∑ i : κ, (r i - 1) < ∑ i : κ,
      Fintype.card {u : {u : Fin N // u ≠ v₀} // f u = i} := by
    have hsum_sub : ∑ i : κ, (r i - 1) + Fintype.card κ = ∑ i : κ, r i := by
      calc ∑ i : κ, (r i - 1) + Fintype.card κ
          = ∑ i : κ, (r i - 1) + ∑ _i : κ, 1 := by simp
        _ = ∑ i : κ, ((r i - 1) + 1) := Finset.sum_add_distrib.symm
        _ = ∑ i : κ, r i := Finset.sum_congr rfl fun i _ ↦ by have := hr_pos i; omega
    omega
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_lt_of_sum_lt hlt_sum
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin (r i₀)) (β := {u : {u : Fin N // u ≠ v₀} // f u = i₀})
    (by rw [Fintype.card_fin]; omega)
  let embV : Fin (r i₀) ↪ Fin N :=
    ⟨fun x ↦ (emb x).val.val, fun x y hxy ↦ emb.injective (Subtype.ext (Subtype.ext hxy))⟩
  obtain ⟨j, hj⟩ := isEdgeRamsey_iff.mp
    (isEdgeRamsey_top_multicolorCliqueRamsey (Function.update k i₀ (k i₀ - 1)))
    (TopEdgeLabeling.pullback C embV)
  by_cases hji : j = i₀
  · subst hji; rw [Function.update_self] at hj; obtain ⟨g⟩ := hj
    have hind : (⊤ : SimpleGraph (Fin (k j - 1))) ⊑
        (C.labelGraph j).induce {u : Fin N | (C.labelGraph j).Adj v₀ u} := by
      refine ⟨⟨⟨fun x ↦ ⟨embV (g x), ?_⟩, fun {x y} hxy ↦ ?_⟩,
        fun x y hxy ↦ g.injective (embV.injective
          (congrArg (Subtype.val : {u : Fin N | (C.labelGraph j).Adj v₀ u} → Fin N) hxy))⟩⟩
      · exact (TopEdgeLabeling.labelGraph_adj v₀ (embV (g x))).mpr
          ⟨(emb (g x)).val.property.symm, (emb (g x)).property⟩
      · obtain ⟨hne, hget⟩ := (TopEdgeLabeling.labelGraph_adj (g x) (g y)).mp
          (g.toHom.map_adj hxy)
        exact (TopEdgeLabeling.labelGraph_adj (embV (g x)) (embV (g y))).mpr
          ⟨embV.injective.ne hne, hget⟩
    have hsub : k j - 1 + 1 = k j := by have := hk j; omega
    exact ⟨j, hsub ▸ top_isContained_of_neighborSet (C.labelGraph j) v₀ hind⟩
  · rw [Function.update_of_ne hji] at hj
    exact ⟨j, hj.trans
      (Copy.isContained_labelGraph_pullback ⟨⟨embV, by simp⟩, embV.injective⟩ C j)⟩

private lemma multinomial_eq_sum_update_sub_one {κ : Type*} [Fintype κ] [DecidableEq κ]
    [Nonempty κ] (f : κ → ℕ) (hf : ∀ i, 1 ≤ f i) :
    Nat.multinomial Finset.univ f =
      ∑ i : κ, Nat.multinomial Finset.univ (Function.update f i (f i - 1)) := by
  have hprod_ne : (∏ j : κ, (f j)!) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.factorial_ne_zero (f j)
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hprod_ne)
  rw [Nat.multinomial_spec, Finset.mul_sum]
  have hsum_pos : 1 ≤ ∑ i : κ, f i :=
    Nat.succ_le_of_lt (Finset.sum_pos (fun i _ ↦ hf i) Finset.univ_nonempty)
  have hterm : ∀ i : κ,
      (∏ j : κ, (f j)!) * Nat.multinomial Finset.univ (Function.update f i (f i - 1)) =
        f i * (∑ j : κ, f j - 1)! := fun i ↦ by
    have hprod_i : ∏ j : κ, (f j)! =
        f i * ∏ j : κ, (Function.update f i (f i - 1) j)! := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ (f j)!) (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun j ↦ (Function.update f i (f i - 1) j)!)
          (Finset.mem_univ i), Function.update_self]
      have hfac : (f i)! = f i * (f i - 1)! := by
        conv_lhs => rw [← Nat.sub_add_cancel (hf i)]
        rw [Nat.factorial_succ, Nat.sub_add_cancel (hf i)]
      rw [hfac, mul_assoc]; congr 2
      exact Finset.prod_congr rfl fun j hj ↦
        congrArg Nat.factorial (Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _).symm
    have hsum_i : ∑ j : κ, Function.update f i (f i - 1) j = ∑ j : κ, f j - 1 := by
      rw [← Finset.add_sum_erase Finset.univ (Function.update f i (f i - 1)) (Finset.mem_univ i),
        Function.update_self]
      have herase : ∑ j ∈ Finset.univ.erase i, Function.update f i (f i - 1) j =
          ∑ j ∈ Finset.univ.erase i, f j :=
        Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
      rw [herase]
      have htot := (Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)).symm
      have hfi := hf i; omega
    rw [hprod_i, mul_assoc, Nat.multinomial_spec, hsum_i]
  simp_rw [hterm, ← Finset.sum_mul]
  conv_lhs => rw [← Nat.sub_add_cancel hsum_pos]
  rw [Nat.factorial_succ, Nat.sub_add_cancel hsum_pos]

/-- **Multicolor multinomial upper bound.** Over any finite color palette `κ` with at least two
colors (`[Nontrivial κ]`), if `1 ≤ k i` for every `i : κ`, then
`multicolorCliqueRamsey k ≤ Nat.multinomial Finset.univ (fun i ↦ k i - 1)`. -/
theorem multicolorCliqueRamsey_le_multinomial {κ : Type*} [Fintype κ] [Nontrivial κ]
    {k : κ → ℕ} (hk : ∀ i, 1 ≤ k i) :
    multicolorCliqueRamsey k ≤ Nat.multinomial Finset.univ (fun i ↦ k i - 1) := by
  classical
  suffices haux : ∀ S : ℕ, ∀ k : κ → ℕ, (∀ i, 1 ≤ k i) → ∑ i : κ, (k i - 1) = S →
      multicolorCliqueRamsey k ≤ Nat.multinomial Finset.univ (fun i ↦ k i - 1) from
    haux _ k hk rfl
  intro S
  induction S using Nat.strong_induction_on with
  | ind S ih =>
    intro k hk hS
    by_cases h1 : ∃ i, k i = 1
    · rw [multicolorCliqueRamsey_eq_one_of_exists_eq_one hk h1]
      exact Nat.succ_le_of_lt (Nat.multinomial_pos _ _)
    · push Not at h1
      have hk2 : ∀ i, 2 ≤ k i := fun i ↦ by have := hk i; have := h1 i; omega
      have hcard2 : 2 ≤ Fintype.card κ := Fintype.one_lt_card
      have hrec := multicolorCliqueRamsey_add_card_le hk2
      have hpas := multinomial_eq_sum_update_sub_one (fun i ↦ k i - 1)
        (fun i ↦ by have := hk2 i; omega)
      have hsum_le : ∑ i : κ, multicolorCliqueRamsey (Function.update k i (k i - 1)) ≤
          ∑ i : κ, Nat.multinomial Finset.univ
            (Function.update (fun j ↦ k j - 1) i (k i - 1 - 1)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hupd : (fun j ↦ Function.update k i (k i - 1) j - 1) =
            Function.update (fun j ↦ k j - 1) i (k i - 1 - 1) := by
          ext j; by_cases hji : j = i
          · subst hji; simp
          · simp [Function.update_of_ne hji]
        rw [← hupd]
        refine ih (∑ j : κ, (Function.update k i (k i - 1) j - 1)) ?_
          (Function.update k i (k i - 1)) ?_ rfl
        · rw [hupd, ← hS, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase Finset.univ (fun j ↦ k j - 1) (Finset.mem_univ i),
            Function.update_self]
          have her : ∑ j ∈ Finset.univ.erase i,
              Function.update (fun x ↦ k x - 1) i (k i - 1 - 1) j =
              ∑ j ∈ Finset.univ.erase i, (k j - 1) :=
            Finset.sum_congr rfl fun j hj ↦
              Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
          rw [her]; have hki := hk2 i; omega
        · intro j; by_cases hji : j = i
          · subst hji; simp only [Function.update_self]; have := hk2 j; omega
          · simp only [Function.update_of_ne hji]; exact hk j
      omega

/-- **Erdős–Szekeres binomial upper bound for `SimpleGraph.cliqueRamsey`.** For `1 ≤ s` and
`1 ≤ t`, `cliqueRamsey s t ≤ (s + t - 2).choose (s - 1)`. -/
theorem cliqueRamsey_le_choose {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    cliqueRamsey s t ≤ (s + t - 2).choose (s - 1) := by
  rw [cliqueRamsey_def]; exact edgeRamseyNumber₂_completeGraph_le_choose hs ht

/-- Sharpness witness for `[Nontrivial κ]` in `multicolorCliqueRamsey_le_multinomial`: on `Unit`
with `k _ = 3`, `multicolorCliqueRamsey k = 3` whereas the multinomial bound evaluates to `1`. -/
theorem multicolorCliqueRamsey_unit_three_gt_multinomial :
    multicolorCliqueRamsey (fun _ : Unit ↦ 3) = 3 ∧
      Nat.multinomial Finset.univ (fun _ : Unit ↦ 3 - 1) = 1 ∧
      Nat.multinomial Finset.univ (fun _ : Unit ↦ 3 - 1) <
        multicolorCliqueRamsey (fun _ : Unit ↦ 3) := by
  have hR := multicolorCliqueRamsey_unique (fun _ : Unit ↦ 3)
  have hM : Nat.multinomial Finset.univ (fun _ : Unit ↦ 3 - 1) = 1 :=
    Nat.multinomial_singleton () (fun _ : Unit ↦ 3 - 1)
  exact ⟨hR, hM, by omega⟩

end RecurrencesAndMultinomial

/-! ### 3. Erdős's Probabilistic Diagonal Lower Bound -/

section ErdosLowerBound

private lemma card_mono_subset_colorings {N : ℕ} (S : Finset (Fin N)) (c : Fin 2) :
    (Finset.univ.filter (fun C : TopEdgeLabeling (Fin N) (Fin 2) ↦
      (C.labelGraph c).IsClique (S : Set (Fin N)))).card * 2 ^ (S.card.choose 2) =
      2 ^ (N.choose 2) := by
  classical
  let P : (⊤ : SimpleGraph (Fin N)).edgeSet → Prop := fun e ↦ ∀ x ∈ e.val, x ∈ S
  have hP_iff : ∀ C : TopEdgeLabeling (Fin N) (Fin 2),
      (C.labelGraph c).IsClique (S : Set (Fin N)) ↔ ∀ e, P e → C e = c := fun C ↦
    ⟨fun hcl ⟨e, he⟩ hPe ↦ by
      induction e using Sym2.inductionOn with | mk x y =>
      exact ((TopEdgeLabeling.labelGraph_adj x y).mp
        (hcl (hPe x (Sym2.mem_mk_left x y)) (hPe y (Sym2.mem_mk_right x y)) he)).2,
     fun hC x hx y hy hxy ↦
      (TopEdgeLabeling.labelGraph_adj x y).mpr ⟨hxy, hC ⟨s(x, y), hxy⟩ fun z hz ↦ by
        rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption⟩⟩
  have hcard_P : Fintype.card {e : (⊤ : SimpleGraph (Fin N)).edgeSet // P e} =
      S.card.choose 2 := by
    rw [← Fintype.card_coe S, ← card_edgeFinset_top_eq_card_choose_two, edgeFinset_card]
    refine Fintype.card_congr
      { toFun := fun ⟨⟨e, he⟩, hPe⟩ ↦
          ⟨Sym2.pmap (fun x hx ↦ (⟨x, hx⟩ : S)) e hPe, by
            induction e using Sym2.inductionOn with | mk x y => exact Subtype.coe_ne_coe.mp he⟩
        invFun := fun ⟨e, he⟩ ↦
          ⟨⟨e.map Subtype.val, by
            induction e using Sym2.inductionOn with | mk x y =>
            exact Subtype.coe_injective.ne he⟩, by
            induction e using Sym2.inductionOn with | mk x y =>
            intro z hz; rcases Sym2.mem_iff.mp hz with rfl | rfl
            exacts [x.property, y.property]⟩
        left_inv := fun ⟨⟨e, _⟩, _⟩ ↦ by
          induction e using Sym2.inductionOn with | mk x y => rfl
        right_inv := fun ⟨e, _⟩ ↦ by
          induction e using Sym2.inductionOn with | mk x y => rfl }
  have hcard_compl :
      Fintype.card {e : (⊤ : SimpleGraph (Fin N)).edgeSet // P e} +
        Fintype.card {e : (⊤ : SimpleGraph (Fin N)).edgeSet // ¬ P e} = N.choose 2 := by
    rw [Fintype.card_subtype_compl]
    have hle := Fintype.card_subtype_le P
    have htot : Fintype.card (⊤ : SimpleGraph (Fin N)).edgeSet = N.choose 2 := by
      rw [← edgeFinset_card, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    omega
  have hcard_filter :
      (Finset.univ.filter (fun C : TopEdgeLabeling (Fin N) (Fin 2) ↦
        (C.labelGraph c).IsClique (S : Set (Fin N)))).card =
        2 ^ Fintype.card {e : (⊤ : SimpleGraph (Fin N)).edgeSet // ¬ P e} := by
    rw [← Fintype.card_coe]
    let build (g : {e : (⊤ : SimpleGraph (Fin N)).edgeSet // ¬ P e} → Fin 2) :
        TopEdgeLabeling (Fin N) (Fin 2) :=
      fun e ↦ if h : P e then c else g ⟨e, h⟩
    have hequiv :
        {C : TopEdgeLabeling (Fin N) (Fin 2) //
          C ∈ Finset.univ.filter (fun C : TopEdgeLabeling (Fin N) (Fin 2) ↦
            (C.labelGraph c).IsClique (S : Set (Fin N)))} ≃
          ({e : (⊤ : SimpleGraph (Fin N)).edgeSet // ¬ P e} → Fin 2) :=
      { toFun := fun C e ↦ C.val e.val
        invFun := fun g ↦
          ⟨build g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hP_iff (build g)).mpr fun e hPe ↦
            dite_eq_left_iff.mpr fun h ↦ (h hPe).elim⟩⟩
        left_inv := fun ⟨C, hC⟩ ↦ by
          have hC' := (hP_iff C).mp (Finset.mem_filter.mp hC).2
          apply Subtype.ext; funext e
          change (if h : P e then c else C e) = C e
          by_cases hPe : P e
          · exact (dite_eq_left_iff.mpr fun h ↦ (h hPe).elim).trans (hC' e hPe).symm
          · exact dite_eq_right_iff.mpr fun h ↦ (hPe h).elim
        right_inv := fun g ↦ by
          funext ⟨e, hneP⟩
          change (if h : P e then c else g ⟨e, h⟩) = g ⟨e, hneP⟩
          split_ifs
          rfl }
    rw [Fintype.card_congr hequiv, Fintype.card_fun, Fintype.card_fin]
  rw [hcard_filter, ← pow_add, ← hcard_P, add_comm, hcard_compl]

/-- **Erdős's union-bound counting criterion for diagonal clique Ramsey numbers.** For all natural
numbers `N` and `k`, if `N.choose k * 2 < 2 ^ (k.choose 2)`, then `N < cliqueRamsey k k`. -/
theorem lt_cliqueRamsey_of_choose_mul_two_lt {N k : ℕ}
    (h : N.choose k * 2 < 2 ^ (k.choose 2)) : N < cliqueRamsey k k := by
  classical
  rcases k with _ | _ | k
  · exact absurd h (by simp)
  · have hN0 : N = 0 := by simpa using h
    rw [hN0, lt_cliqueRamsey_iff, isEdgeRamsey₂_iff]; intro hR
    cases hR default with
    | inl hf => obtain ⟨f⟩ := hf; exact Fin.elim0 (f 0)
    | inr hg => obtain ⟨g⟩ := hg; exact Fin.elim0 (g 0)
  · rw [lt_cliqueRamsey_iff]; by_contra hR
    by_cases hNk : N < k + 2
    · cases isEdgeRamsey₂_iff.mp hR default with
      | inl hf =>
        obtain ⟨f⟩ := hf; have hcard := Fintype.card_le_of_injective f f.injective
        simp only [Fintype.card_fin] at hcard; omega
      | inr hg =>
        obtain ⟨g⟩ := hg; have hcard := Fintype.card_le_of_injective g g.injective
        simp only [Fintype.card_fin] at hcard; omega
    · push Not at hNk
      let 𝒜 : Finset (Finset (Fin N)) := Finset.univ.powersetCard (k + 2)
      let bad (c : Fin 2) (S : Finset (Fin N)) : Finset (TopEdgeLabeling (Fin N) (Fin 2)) :=
        Finset.univ.filter (fun C ↦ (C.labelGraph c).IsClique (S : Set (Fin N)))
      have hcov : (Finset.univ : Finset (TopEdgeLabeling (Fin N) (Fin 2))) ⊆
          𝒜.biUnion (bad 0) ∪ 𝒜.biUnion (bad 1) := by
        intro C _; rw [Finset.mem_union, Finset.mem_biUnion, Finset.mem_biUnion]
        rcases isEdgeRamsey₂_iff.mp hR C with h0 | h1
        · have hncf := (not_cliqueFree_iff_top_isContained (k + 2)).mpr h0
          rw [CliqueFree] at hncf; push Not at hncf; obtain ⟨S, hS⟩ := hncf
          exact Or.inl ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS.card_eq⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS.isClique⟩⟩
        · have hncf := (not_cliqueFree_iff_top_isContained (k + 2)).mpr h1
          rw [CliqueFree] at hncf; push Not at hncf; obtain ⟨S, hS⟩ := hncf
          exact Or.inr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS.card_eq⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS.isClique⟩⟩
      have hcard_univ :
          (Finset.univ : Finset (TopEdgeLabeling (Fin N) (Fin 2))).card = 2 ^ (N.choose 2) := by
        rw [Finset.card_univ, card_topEdgeLabeling, Fintype.card_fin, Fintype.card_fin]
      have hcard_biUnion : ∀ c : Fin 2,
          (𝒜.biUnion (bad c)).card * 2 ^ ((k + 2).choose 2) ≤
            N.choose (k + 2) * 2 ^ (N.choose 2) := fun c ↦ by
        calc (𝒜.biUnion (bad c)).card * 2 ^ ((k + 2).choose 2)
            ≤ (∑ S ∈ 𝒜, (bad c S).card) * 2 ^ ((k + 2).choose 2) :=
              Nat.mul_le_mul_right _ Finset.card_biUnion_le
          _ = ∑ S ∈ 𝒜, (bad c S).card * 2 ^ ((k + 2).choose 2) := Finset.sum_mul _ _ _
          _ = ∑ _S ∈ 𝒜, 2 ^ (N.choose 2) := Finset.sum_congr rfl fun S hS ↦ by
              have hScard : S.card = k + 2 := (Finset.mem_powersetCard.mp hS).2
              simpa [bad, hScard] using card_mono_subset_colorings S c
          _ = N.choose (k + 2) * 2 ^ (N.choose 2) := by
              rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
                Fintype.card_fin]
      have hub :
          2 ^ (N.choose 2) * 2 ^ ((k + 2).choose 2) ≤
            (N.choose (k + 2) * 2) * 2 ^ (N.choose 2) := by
        calc 2 ^ (N.choose 2) * 2 ^ ((k + 2).choose 2)
            = (Finset.univ : Finset (TopEdgeLabeling (Fin N) (Fin 2))).card *
                2 ^ ((k + 2).choose 2) := by rw [hcard_univ]
          _ ≤ (𝒜.biUnion (bad 0) ∪ 𝒜.biUnion (bad 1)).card * 2 ^ ((k + 2).choose 2) :=
              Nat.mul_le_mul_right _ (Finset.card_le_card hcov)
          _ ≤ ((𝒜.biUnion (bad 0)).card + (𝒜.biUnion (bad 1)).card) * 2 ^ ((k + 2).choose 2) :=
              Nat.mul_le_mul_right _ (Finset.card_union_le _ _)
          _ = (𝒜.biUnion (bad 0)).card * 2 ^ ((k + 2).choose 2) +
                (𝒜.biUnion (bad 1)).card * 2 ^ ((k + 2).choose 2) := add_mul _ _ _
          _ ≤ N.choose (k + 2) * 2 ^ (N.choose 2) + N.choose (k + 2) * 2 ^ (N.choose 2) :=
              add_le_add (hcard_biUnion 0) (hcard_biUnion 1)
          _ = (N.choose (k + 2) * 2) * 2 ^ (N.choose 2) := by ring
      have hlt_mul := Nat.mul_lt_mul_of_pos_right h (by positivity : 0 < 2 ^ (N.choose 2))
      rw [mul_comm (2 ^ (N.choose 2))] at hub
      exact (lt_of_le_of_lt hub hlt_mul).false

private lemma two_mul_two_pow_lt_two_mul_factorial {m : ℕ} (hm : 2 ≤ m) :
    2 * 2 ^ m < (2 * m)! := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => decide
  | succ d ih =>
    have h1 : 2 * (2 + (d + 1)) = 2 * (2 + d) + 2 := by ring
    have hstep : 2 * (2 * (2 + d))! ≤ (2 * (2 + (d + 1)))! := by
      rw [h1, Nat.factorial_succ, Nat.factorial_succ, ← mul_assoc]
      have hge : 2 ≤ (2 * (2 + d) + 2) * (2 * (2 + d) + 1) :=
        le_trans (by decide : 2 ≤ 2 * 1) (Nat.mul_le_mul (by omega) (by omega))
      exact Nat.mul_le_mul_right _ hge
    calc 2 * 2 ^ (2 + (d + 1)) = 2 * (2 * 2 ^ (2 + d)) := by ring
      _ < 2 * (2 * (2 + d))! := Nat.mul_lt_mul_of_pos_left (ih (by omega)) (by decide)
      _ ≤ (2 * (2 + (d + 1)))! := hstep

/-- **Erdős's strict exponential diagonal Ramsey lower bound.** For every `k ≥ 3`,
`2 ^ (k / 2) < cliqueRamsey k k`. -/
theorem two_pow_div_two_lt_cliqueRamsey {k : ℕ} (hk : 3 ≤ k) :
    2 ^ (k / 2) < cliqueRamsey k k := by
  apply lt_cliqueRamsey_of_choose_mul_two_lt
  suffices hmul : ((2 ^ (k / 2)).choose k * 2) * k ! < 2 ^ (k.choose 2) * k ! from
    lt_of_mul_lt_mul_right hmul (Nat.zero_le _)
  have hle : ((2 ^ (k / 2)).choose k * 2) * k ! ≤ 2 * 2 ^ ((k / 2) * k) := by
    calc ((2 ^ (k / 2)).choose k * 2) * k !
        = 2 * (k ! * (2 ^ (k / 2)).choose k) := by ring
      _ = 2 * (2 ^ (k / 2)).descFactorial k := by
          rw [Nat.descFactorial_eq_factorial_mul_choose]
      _ ≤ 2 * (2 ^ (k / 2)) ^ k := Nat.mul_le_mul_left 2 (Nat.descFactorial_le_pow _ _)
      _ = 2 * 2 ^ ((k / 2) * k) := by rw [← pow_mul]
  refine lt_of_le_of_lt hle ?_
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have hm : 2 ≤ m := by omega
    have hdiv : 2 * m / 2 = m := by omega
    have hch : (2 * m).choose 2 = m * (2 * m - 1) := by
      rw [Nat.choose_two_right, mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    have hexp : m * (2 * m) = m + m * (2 * m - 1) := by
      cases m with
      | zero => omega
      | succ m' =>
        change (m' + 1) * (2 * (m' + 1)) = (m' + 1) + (m' + 1) * (2 * m' + 1); ring
    rw [hdiv, hch, hexp, pow_add, ← mul_assoc, mul_comm (2 ^ (m * (2 * m - 1)))]
    exact Nat.mul_lt_mul_of_pos_right (two_mul_two_pow_lt_two_mul_factorial hm) (by positivity)
  · have hm : 1 ≤ m := by omega
    have hdiv : (2 * m + 1) / 2 = m := by omega
    have hch : (2 * m + 1).choose 2 = m * (2 * m + 1) := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (2 * m + 1), mul_assoc,
        Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    have hfac : 2 < (2 * m + 1)! :=
      lt_of_lt_of_le (by decide : 2 < 3 !) (Nat.factorial_le (by omega))
    rw [hdiv, hch, mul_comm (2 ^ (m * (2 * m + 1)))]
    exact Nat.mul_lt_mul_of_pos_right hfac (by positivity)

/-- **Erdős's exponential diagonal Ramsey lower bound.** For every `k ≥ 2`,
`2 ^ (k / 2) ≤ cliqueRamsey k k`. -/
theorem two_pow_div_two_le_cliqueRamsey {k : ℕ} (hk : 2 ≤ k) :
    2 ^ (k / 2) ≤ cliqueRamsey k k := by
  by_cases hk2 : k = 2
  · subst hk2; change 2 ≤ cliqueRamsey 2 2; by_contra! hlt
    have h1 : cliqueRamsey 2 2 ≤ 1 := by omega
    rw [cliqueRamsey_le_iff, isEdgeRamsey₂_iff] at h1
    cases h1 default with
    | inl hf =>
      obtain ⟨f⟩ := hf; exact absurd (f.injective (Subsingleton.elim (f 0) (f 1))) (by decide)
    | inr hg =>
      obtain ⟨g⟩ := hg; exact absurd (g.injective (Subsingleton.elim (g 0) (g 1))) (by decide)
  · exact (two_pow_div_two_lt_cliqueRamsey (by omega)).le

end ErdosLowerBound

/-! ### 4. Exact Small Clique Ramsey Numbers and Separation Witnesses -/

section ExactSmallAndWitnesses

private lemma lt_cliqueRamsey_of_cliqueFree {V : Type*} [Fintype V]
    (G : SimpleGraph V) {s t : ℕ}
    (hs : Gᶜ.CliqueFree s) (ht : G.CliqueFree t) :
    Fintype.card V < cliqueRamsey s t := by
  classical
  rw [lt_cliqueRamsey_iff]; intro hR
  have hR' : (⊤ : SimpleGraph V).IsEdgeRamsey₂
      (⊤ : SimpleGraph (Fin s)) (⊤ : SimpleGraph (Fin t)) :=
    (Iso.completeGraph (Fintype.equivFin V).symm).isContained.isEdgeRamsey₂ hR
  rcases isEdgeRamsey₂_iff.mp hR' G.toTopEdgeLabeling with h0 | h1
  · rw [G.toTopEdgeLabeling_labelGraph_compl, ← not_cliqueFree_iff_top_isContained] at h0
    exact h0 hs
  · rw [G.toTopEdgeLabeling_labelGraph, ← not_cliqueFree_iff_top_isContained] at h1
    exact h1 ht

/-- Exact Ramsey number `cliqueRamsey 2 t = t` for every `t ≥ 1`. -/
theorem cliqueRamsey_two_left {t : ℕ} (ht : 1 ≤ t) : cliqueRamsey 2 t = t := by
  apply le_antisymm
  · calc cliqueRamsey 2 t ≤ (2 + t - 2).choose (2 - 1) := cliqueRamsey_le_choose (by decide) ht
      _ = t := by rw [show 2 + t - 2 = t by omega, show 2 - 1 = 1 by rfl, Nat.choose_one_right]
  · have hlt := lt_cliqueRamsey_of_cliqueFree (⊤ : SimpleGraph (Fin (t - 1))) (s := 2) (t := t)
      (by rw [compl_top]; exact cliqueFree_bot le_rfl)
      (by
        rw [cliqueFree_iff_free_top_fin]; rintro ⟨f⟩
        have hcard := Fintype.card_le_of_injective f f.injective
        simp only [Fintype.card_fin] at hcard; omega)
    rw [Fintype.card_fin] at hlt; omega

/-- Exact Ramsey number `cliqueRamsey s 2 = s` for every `s ≥ 1`. -/
theorem cliqueRamsey_two_right {s : ℕ} (hs : 1 ≤ s) : cliqueRamsey s 2 = s := by
  rw [cliqueRamsey_comm, cliqueRamsey_two_left hs]

private lemma circulantGraph_cliqueFree_three {G : Type*} [AddGroup G] {s : Set G}
    (h : ∀ x y : G, (circulantGraph s).Adj x 0 → (circulantGraph s).Adj y 0 →
      ¬ (circulantGraph s).Adj x y) :
    (circulantGraph s).CliqueFree 3 := by
  rw [cliqueFree_iff_free_top_fin]; rintro ⟨f⟩
  have hadj_sub : ∀ i j : Fin 3, i ≠ j →
      (circulantGraph s).Adj (f i - f 0) (f j - f 0) := fun i j hij ↦ by
    rw [← circulantGraph_adj_translate (d := f 0), sub_add_cancel, sub_add_cancel]
    exact f.toHom.map_adj hij
  exact h (f 1 - f 0) (f 2 - f 0) (by simpa using hadj_sub 1 0 (by decide))
    (by simpa using hadj_sub 2 0 (by decide)) (hadj_sub 1 2 (by decide))

private lemma circulant_five_compl_cliqueFree_three :
    (circulantGraph ({1, 4} : Set (ZMod 5)))ᶜ.CliqueFree 3 := by
  have heq : (circulantGraph ({1, 4} : Set (ZMod 5)))ᶜ =
      circulantGraph ({2, 3} : Set (ZMod 5)) := by ext x y; revert x y; decide
  rw [heq]; exact circulantGraph_cliqueFree_three (by decide)

/-- Exact diagonal clique Ramsey number `R(3, 3) = 6`. -/
theorem cliqueRamsey_three_three : cliqueRamsey 3 3 = 6 := by
  apply le_antisymm
  · exact (cliqueRamsey_le_choose (by decide) (by decide)).trans (by decide)
  · have hlt := lt_cliqueRamsey_of_cliqueFree (circulantGraph ({1, 4} : Set (ZMod 5)))
      circulant_five_compl_cliqueFree_three (circulantGraph_cliqueFree_three (by decide))
    rw [ZMod.card 5] at hlt; omega

private lemma circulant_eight_compl_cliqueFree_four :
    (circulantGraph ({1, 4, 7} : Set (ZMod 8)))ᶜ.CliqueFree 4 := by
  let s : Set (ZMod 8) := {1, 4, 7}
  rw [cliqueFree_iff_free_top_fin]; rintro ⟨f⟩
  let g : Fin 3 → ZMod 8 := fun i ↦ f i.succ - f 0
  have hnot_adj : ∀ {u v : Fin 4}, u ≠ v →
      ¬ (circulantGraph s).Adj (f u - f 0) (f v - f 0) := fun {u v} huv hG ↦ by
    apply ((compl_adj (circulantGraph s) (f u) (f v)).mp (f.toHom.map_adj huv)).2
    rwa [← circulantGraph_adj_translate (s := s) (d := f 0), sub_add_cancel, sub_add_cancel] at hG
  have hg_mem : ∀ i : Fin 3, g i ∈ ({2, 3, 5, 6} : Finset (ZMod 8)) := fun i ↦ by
    have hmem : ∀ x : ZMod 8, x ≠ 0 →
        ¬ (circulantGraph ({1, 4, 7} : Set (ZMod 8))).Adj x 0 →
        x ∈ ({2, 3, 5, 6} : Finset (ZMod 8)) := by decide
    have hnot0 : ¬ (circulantGraph s).Adj (g i) 0 := by
      have h0 := hnot_adj (Fin.succ_ne_zero i); rwa [sub_self] at h0
    exact hmem (g i) (sub_ne_zero.mpr (f.injective.ne (Fin.succ_ne_zero i))) hnot0
  let bucket : ZMod 8 → Bool := fun x ↦ decide (x = 2 ∨ x = 3)
  have hpair : ∀ x ∈ ({2, 3, 5, 6} : Finset (ZMod 8)),
      ∀ y ∈ ({2, 3, 5, 6} : Finset (ZMod 8)),
        x ≠ y → bucket x = bucket y →
        (circulantGraph ({1, 4, 7} : Set (ZMod 8))).Adj x y := by decide
  have hne : ∀ {i j : Fin 3}, i ≠ j → g i ≠ g j := fun {i j} hij h ↦
    hij (Fin.succ_injective _ (f.injective (sub_left_inj.mp h)))
  have hnot_pair : ∀ {i j : Fin 3}, i ≠ j → ¬ (circulantGraph s).Adj (g i) (g j) :=
    fun {i j} hij ↦ hnot_adj (Fin.succ_injective _ |>.ne hij)
  by_cases hb01 : bucket (g 0) = bucket (g 1)
  · exact hnot_pair (by decide : (0 : Fin 3) ≠ 1)
      (hpair (g 0) (hg_mem 0) (g 1) (hg_mem 1) (hne (by decide)) hb01)
  · by_cases hb02 : bucket (g 0) = bucket (g 2)
    · exact hnot_pair (by decide : (0 : Fin 3) ≠ 2)
        (hpair (g 0) (hg_mem 0) (g 2) (hg_mem 2) (hne (by decide)) hb02)
    · have hb12 : bucket (g 1) = bucket (g 2) := by
        cases h0 : bucket (g 0) <;> cases h1 : bucket (g 1) <;> cases h2 : bucket (g 2) <;>
          simp_all
      exact hnot_pair (by decide : (1 : Fin 3) ≠ 2)
        (hpair (g 1) (hg_mem 1) (g 2) (hg_mem 2) (hne (by decide)) hb12)

/-- Exact off-diagonal clique Ramsey number `R(3, 4) = 9` (Greenwood–Gleason). -/
theorem cliqueRamsey_three_four : cliqueRamsey 3 4 = 9 := by
  apply le_antisymm
  · have h24 : cliqueRamsey 2 4 = 4 := cliqueRamsey_two_left (by decide)
    have h33 : cliqueRamsey 3 3 = 6 := cliqueRamsey_three_three
    have hev : cliqueRamsey 3 4 + 1 ≤ cliqueRamsey 2 4 + cliqueRamsey 3 3 :=
      cliqueRamsey_add_one_le_add_of_even (by decide) (by decide) ⟨2, by omega⟩ ⟨3, by omega⟩
    omega
  · have hlt := lt_cliqueRamsey_of_cliqueFree (circulantGraph ({1, 4, 7} : Set (ZMod 8)))ᶜ
      (by rw [compl_compl]; exact circulantGraph_cliqueFree_three (by decide))
      circulant_eight_compl_cliqueFree_four
    rw [ZMod.card 8] at hlt; omega

/-- Exact off-diagonal clique Ramsey number `R(4, 3) = 9`. -/
theorem cliqueRamsey_four_three : cliqueRamsey 4 3 = 9 := by
  rw [cliqueRamsey_comm, cliqueRamsey_three_four]

/-- Positive and negative threshold separation witness for `SimpleGraph.cliqueRamsey` on nontrivial
finite vertex carriers (`Fin 5`, `Fin 6`, `Fin 8`, `Fin 9`). -/
theorem exists_nontrivial_cliqueRamsey_separation :
    Nontrivial (Fin 5) ∧ Nontrivial (Fin 6) ∧ Nontrivial (Fin 8) ∧ Nontrivial (Fin 9) ∧
      (⊤ : SimpleGraph (Fin 6)).IsEdgeRamsey₂ (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 3)) ∧
      ¬ (⊤ : SimpleGraph (Fin 5)).IsEdgeRamsey₂
        (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 3)) ∧
      (⊤ : SimpleGraph (Fin 9)).IsEdgeRamsey₂ (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 4)) ∧
      ¬ (⊤ : SimpleGraph (Fin 8)).IsEdgeRamsey₂
        (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 4)) := by
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_, ?_, ?_⟩
  · rw [← cliqueRamsey_le_iff, cliqueRamsey_three_three]
  · rw [← lt_cliqueRamsey_iff, cliqueRamsey_three_three]; decide
  · rw [← cliqueRamsey_le_iff, cliqueRamsey_three_four]
  · rw [← lt_cliqueRamsey_iff, cliqueRamsey_three_four]; decide

/-- Positive and negative threshold separation witness for `SimpleGraph.multicolorCliqueRamsey`
over the nontrivial palette `Fin 2`: `K_6` is edge-Ramsey for `fun _ : Fin 2 ↦ K_3`, whereas the
nontrivial complete graph `K_5` is not. -/
theorem exists_nontrivial_multicolorCliqueRamsey_separation :
    Nontrivial (Fin 2) ∧ Nontrivial (Fin 5) ∧ Nontrivial (Fin 6) ∧
      (⊤ : SimpleGraph (Fin 6)).IsEdgeRamsey (fun _ : Fin 2 ↦ (⊤ : SimpleGraph (Fin 3))) ∧
      ¬ (⊤ : SimpleGraph (Fin 5)).IsEdgeRamsey (fun _ : Fin 2 ↦ (⊤ : SimpleGraph (Fin 3))) := by
  have h23 : multicolorCliqueRamsey (fun _ : Fin 2 ↦ 3) = 6 := by
    rw [multicolorCliqueRamsey_fin_two, cliqueRamsey_three_three]
  refine ⟨inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · rw [← multicolorCliqueRamsey_le_iff, h23]
  · rw [← lt_multicolorCliqueRamsey_iff, h23]; decide

end ExactSmallAndWitnesses

end SimpleGraph
