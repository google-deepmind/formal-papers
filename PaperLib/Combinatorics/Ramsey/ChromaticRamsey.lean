module

public import PaperLib.Combinatorics.GirthRamseyTheory.RamseyArrows

/-!
# Chromatic Ramsey Arrows, Avoid-Color Ramsey Arrows, and Chromatic Ramsey Numbers

This module develops chromatic (bounded-color-count) Ramsey arrows `SimpleGraph.IsChromaticRamsey`
and numbers `SimpleGraph.chromaticRamseyNumber`, their avoid-color duals
`SimpleGraph.IsAvoidColorRamsey` and `SimpleGraph.chromaticRamseySubOne`, functoriality and
threshold characterizations, duality identities with `SimpleGraph.edgeRamseyNumber` and
`SimpleGraph.edgeRamseyNumber₂`, and the exact evaluation
`chromaticRamseyNumber 2 3 (⊤ : SimpleGraph (Fin 3)) = 5`.

## References

* Matija Bucić, Amir Khamseh, *The (t-1)-chromatic Ramsey number for paths*, arXiv:2101.00779
  (2021) (source licensed under CC BY 4.0).
-/

public section
namespace SimpleGraph
universe u
/-! ### 1. Copies Using at Most `k` Colors -/
section BoundedColorCopies

/-- `C.HasAtMostColorsCopy k H` holds when some copy `f : Copy H G` has all pulled-back edge
colors contained in a finite subset `S : Finset κ` with `S.card ≤ k`. -/
def EdgeLabeling.HasAtMostColorsCopy {V κ W : Type*} {G : SimpleGraph V}
    (C : G.EdgeLabeling κ) (k : ℕ) (H : SimpleGraph W) : Prop :=
  ∃ f : Copy H G, ∃ S : Finset κ, S.card ≤ k ∧ ∀ e : H.edgeSet, C.pullback f.toHom e ∈ S

/-- Definitional unfolding of `SimpleGraph.EdgeLabeling.HasAtMostColorsCopy`. -/
lemma EdgeLabeling.hasAtMostColorsCopy_def {V κ W : Type*} {G : SimpleGraph V}
    (C : G.EdgeLabeling κ) (k : ℕ) (H : SimpleGraph W) :
    C.HasAtMostColorsCopy k H =
      (∃ f : Copy H G, ∃ S : Finset κ, S.card ≤ k ∧ ∀ e : H.edgeSet, C.pullback f.toHom e ∈ S) := by
  rfl

/-- Characterization of `SimpleGraph.EdgeLabeling.HasAtMostColorsCopy` via a finite color set. -/
lemma EdgeLabeling.hasAtMostColorsCopy_iff {V κ W : Type*} {G : SimpleGraph V}
    {C : G.EdgeLabeling κ} {k : ℕ} {H : SimpleGraph W} :
    C.HasAtMostColorsCopy k H ↔
      ∃ f : Copy H G, ∃ S : Finset κ, S.card ≤ k ∧ ∀ e : H.edgeSet, C.pullback f.toHom e ∈ S := by
  rfl

/-- `C.HasAtMostColorsCopy k H` holds iff some copy `f : Copy H G` has finite color image of
`Set.ncard` at most `k`. -/
theorem EdgeLabeling.hasAtMostColorsCopy_iff_ncard_le {V κ W : Type*} {G : SimpleGraph V}
    {k : ℕ} {C : G.EdgeLabeling κ} {H : SimpleGraph W} :
    C.HasAtMostColorsCopy k H ↔
      ∃ f : Copy H G, ((C.pullback f.toHom) '' Set.univ).Finite ∧
        ((C.pullback f.toHom) '' Set.univ).ncard ≤ k := by
  constructor
  · rintro ⟨f, S, hSk, hfS⟩
    have hsub : (C.pullback f.toHom) '' Set.univ ⊆ (S : Set κ) := by
      rintro _ ⟨e, -, rfl⟩; exact hfS e
    exact ⟨f, S.finite_toSet.subset hsub,
      (Set.ncard_le_ncard hsub S.finite_toSet).trans ((Set.ncard_coe_finset S).le.trans hSk)⟩
  · rintro ⟨f, hfin, hcard⟩
    refine ⟨f, hfin.toFinset, ?_, fun e ↦ hfin.mem_toFinset.mpr ⟨e, trivial, rfl⟩⟩
    rwa [← Set.ncard_eq_toFinset_card _ hfin]

/-- `C.HasAtMostColorsCopy k H` holds iff some finite color subset `S` with `S.card ≤ k` has
union graph `⨆ c ∈ S, C.labelGraph c` containing a copy of `H`. -/
theorem EdgeLabeling.hasAtMostColorsCopy_iff_exists_finset_card_le {V κ W : Type*}
    {G : SimpleGraph V} {k : ℕ} {C : G.EdgeLabeling κ} {H : SimpleGraph W} :
    C.HasAtMostColorsCopy k H ↔ ∃ S : Finset κ, S.card ≤ k ∧ H ⊑ ⨆ c ∈ S, C.labelGraph c := by
  constructor
  · rintro ⟨f, S, hSk, hfS⟩
    refine ⟨S, hSk, ⟨⟨⟨f, fun {x y} hxy ↦ ?_⟩, f.injective⟩⟩⟩
    rw [iSup_adj]; refine ⟨C.pullback f.toHom ⟨s(x, y), hxy⟩, ?_⟩; rw [iSup_adj]
    exact ⟨hfS ⟨s(x, y), hxy⟩, (EdgeLabeling.labelGraph_adj (f x) (f y)).mpr
      ⟨f.toHom.map_adj hxy, rfl⟩⟩
  · rintro ⟨S, hSk, ⟨g⟩⟩
    have hle : (⨆ c ∈ S, C.labelGraph c) ≤ G := iSup₂_le fun _ _ ↦ C.labelGraph_le
    refine ⟨(Copy.ofLE _ G hle).comp g, S, hSk, fun ⟨e₀, he₀⟩ ↦ ?_⟩
    induction e₀ using Sym2.inductionOn with
    | mk x y =>
      have hadj : (⨆ c ∈ S, C.labelGraph c).Adj (g x) (g y) := g.toHom.map_adj he₀
      rw [iSup_adj] at hadj; obtain ⟨c, hc⟩ := hadj
      rw [iSup_adj] at hc; obtain ⟨hcS, hlg⟩ := hc
      obtain ⟨_, hC⟩ := (EdgeLabeling.labelGraph_adj (g x) (g y)).mp hlg
      change C ⟨s(g x, g y), _⟩ ∈ S; rwa [hC]

private lemma top_iSup_erase_eq_compl {V : Type*} {t : ℕ} (C : TopEdgeLabeling V (Fin t))
    (i : Fin t) : (⨆ c ∈ Finset.univ.erase i, C.labelGraph c) = (C.labelGraph i)ᶜ := by
  ext x y
  rw [iSup_adj, compl_adj, TopEdgeLabeling.labelGraph_adj]
  simp only [iSup_adj, Finset.mem_erase, Finset.mem_univ, and_true,
    TopEdgeLabeling.labelGraph_adj, not_exists]
  exact ⟨fun ⟨c, hci, hne, hC⟩ ↦ ⟨hne, fun _ hCi ↦ hci (hC.symm.trans hCi)⟩,
    fun ⟨hne, hnot⟩ ↦ ⟨C.get x y hne, hnot hne, hne, rfl⟩⟩

/-- In a `Fin t`-edge-labeling of `⊤` with `1 ≤ t`, a copy of `H` using at most `t - 1` colors
exists iff some color class `C.labelGraph i` has complement containing `H`. -/
theorem TopEdgeLabeling.hasAtMostColorsCopy_sub_one_iff {V W : Type*} {t : ℕ} (ht : 1 ≤ t)
    {C : TopEdgeLabeling V (Fin t)} {H : SimpleGraph W} :
    C.HasAtMostColorsCopy (t - 1) H ↔ ∃ i : Fin t, H ⊑ (C.labelGraph i)ᶜ := by
  rw [EdgeLabeling.hasAtMostColorsCopy_iff_exists_finset_card_le]
  constructor
  · rintro ⟨S, hS, hH⟩
    have hlt : S.card < (Finset.univ : Finset (Fin t)).card := by
      rw [Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨i, -, hiS⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hsub : S ⊆ Finset.univ.erase i := fun c hc ↦
      Finset.mem_erase.mpr ⟨fun hci ↦ hiS (hci ▸ hc), Finset.mem_univ c⟩
    have hle : (⨆ c ∈ S, C.labelGraph c) ≤ (C.labelGraph i)ᶜ := by
      rw [← top_iSup_erase_eq_compl C i]
      exact iSup₂_le fun c hc ↦ le_iSup₂_of_le c (hsub hc) le_rfl
    exact ⟨i, hH.mono_right hle⟩
  · rintro ⟨i, hi⟩
    refine ⟨Finset.univ.erase i, ?_, ?_⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    · rwa [top_iSup_erase_eq_compl C i]

end BoundedColorCopies

/-! ### 2. Chromatic Ramsey Arrows and Numbers -/

section ChromaticRamsey

/-- `G.IsChromaticRamsey k t H` holds if every `Fin t`-edge-labeling of `G` admits a copy of `H`
whose edges use at most `k` colors. -/
def IsChromaticRamsey {V W : Type*} (G : SimpleGraph V) (k t : ℕ) (H : SimpleGraph W) : Prop :=
  ∀ C : G.EdgeLabeling (Fin t), C.HasAtMostColorsCopy k H

/-- Definitional unfolding of `SimpleGraph.IsChromaticRamsey`. -/
lemma isChromaticRamsey_def {V W : Type*} (G : SimpleGraph V) (k t : ℕ) (H : SimpleGraph W) :
    G.IsChromaticRamsey k t H = (∀ C : G.EdgeLabeling (Fin t), C.HasAtMostColorsCopy k H) := by rfl

/-- Characterization of `SimpleGraph.IsChromaticRamsey` via bounded-color copies. -/
lemma isChromaticRamsey_iff {V W : Type*} {G : SimpleGraph V} {k t : ℕ}
    {H : SimpleGraph W} :
    G.IsChromaticRamsey k t H ↔ ∀ C : G.EdgeLabeling (Fin t), C.HasAtMostColorsCopy k H := by rfl

/-- Upward monotonicity of `SimpleGraph.IsChromaticRamsey` in the host graph under `G ⊑ G'`. -/
theorem IsContained.isChromaticRamsey {V V' W : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    {k t : ℕ} {H : SimpleGraph W} (h : G ⊑ G') (hR : G.IsChromaticRamsey k t H) :
    G'.IsChromaticRamsey k t H := by
  obtain ⟨g⟩ := h; rw [isChromaticRamsey_iff] at hR ⊢; intro C
  obtain ⟨f, S, hSk, hfS⟩ := hR (C.pullback g.toHom)
  refine ⟨g.comp f, S, hSk, fun e ↦ ?_⟩
  have hcomp : C.pullback (g.comp f).toHom e = (C.pullback g.toHom).pullback f.toHom e := by
    obtain ⟨e₀, _⟩ := e; induction e₀ using Sym2.inductionOn with | mk x y => rfl
  rw [hcomp]; exact hfS e

/-- Downward monotonicity of `SimpleGraph.IsChromaticRamsey` in the target graph under `H' ⊑ H`. -/
theorem IsChromaticRamsey.mono_target {V W W' : Type*} {G : SimpleGraph V} {k t : ℕ}
    {H : SimpleGraph W} {H' : SimpleGraph W'} (hR : G.IsChromaticRamsey k t H) (hH : H' ⊑ H) :
    G.IsChromaticRamsey k t H' := by
  obtain ⟨g⟩ := hH; rw [isChromaticRamsey_iff] at hR ⊢; intro C
  obtain ⟨f, S, hSk, hfS⟩ := hR C
  refine ⟨f.comp g, S, hSk, fun e ↦ ?_⟩
  have hcomp : C.pullback (f.comp g).toHom e = (C.pullback f.toHom) (g.mapEdgeSet e) := by
    obtain ⟨e₀, _⟩ := e; induction e₀ using Sym2.inductionOn with | mk x y => rfl
  rw [hcomp]; exact hfS (g.mapEdgeSet e)

/-- Upward monotonicity of `SimpleGraph.IsChromaticRamsey` in the color-count bound `k`. -/
theorem IsChromaticRamsey.mono_colors {V W : Type*} {G : SimpleGraph V} {k₁ k₂ t : ℕ}
    {H : SimpleGraph W} (hR : G.IsChromaticRamsey k₁ t H) (hk : k₁ ≤ k₂) :
    G.IsChromaticRamsey k₂ t H := by
  rw [isChromaticRamsey_iff] at hR ⊢; intro C
  obtain ⟨f, S, hSk, hfS⟩ := hR C; exact ⟨f, S, hSk.trans hk, hfS⟩

/-- The `(k, t)`-chromatic Ramsey number of `H`: the least `N : ℕ` such that every
`t`-edge-coloring of `⊤ : SimpleGraph (Fin N)` contains a copy of `H` using at most `k` colors. -/
noncomputable def chromaticRamseyNumber {W : Type*} (k t : ℕ) (H : SimpleGraph W) : ℕ :=
  sInf {N : ℕ | (⊤ : SimpleGraph (Fin N)).IsChromaticRamsey k t H}

/-- Definitional unfolding of `SimpleGraph.chromaticRamseyNumber`. -/
lemma chromaticRamseyNumber_def {W : Type*} (k t : ℕ) (H : SimpleGraph W) :
    chromaticRamseyNumber k t H =
      sInf {N : ℕ | (⊤ : SimpleGraph (Fin N)).IsChromaticRamsey k t H} := by rfl

private lemma isChromaticRamsey_one_of_isEdgeRamsey {V W : Type*} {G : SimpleGraph V} {t : ℕ}
    {H : SimpleGraph W} (hR : G.IsEdgeRamsey (fun _ : Fin t ↦ H)) :
    G.IsChromaticRamsey 1 t H := by
  rw [isChromaticRamsey_iff]; intro C
  obtain ⟨i, hi⟩ := isEdgeRamsey_iff.mp hR C
  rw [EdgeLabeling.hasAtMostColorsCopy_iff_exists_finset_card_le]
  exact ⟨{i}, by simp, by simpa using hi⟩

/-- Finiteness of chromatic Ramsey numbers: for any finite graph `H` and `1 ≤ k`, there exists
`N : ℕ` such that `⊤ : SimpleGraph (Fin N)` satisfies `IsChromaticRamsey k t H`. -/
theorem exists_top_isChromaticRamsey {W : Type*} [Finite W] {k t : ℕ} (hk : 1 ≤ k)
    (H : SimpleGraph W) : ∃ N : ℕ, (⊤ : SimpleGraph (Fin N)).IsChromaticRamsey k t H := by
  obtain ⟨N, hN⟩ := exists_top_isEdgeRamsey (fun _ : Fin t ↦ H)
  exact ⟨N, (isChromaticRamsey_one_of_isEdgeRamsey hN).mono_colors hk⟩

/-- Attainment of `SimpleGraph.chromaticRamseyNumber`: for finite `H` and `1 ≤ k`,
`⊤ : SimpleGraph (Fin (chromaticRamseyNumber k t H))` satisfies `IsChromaticRamsey k t H`. -/
theorem isChromaticRamsey_top_chromaticRamseyNumber {W : Type*} [Finite W] {k t : ℕ}
    (hk : 1 ≤ k) (H : SimpleGraph W) :
    (⊤ : SimpleGraph (Fin (chromaticRamseyNumber k t H))).IsChromaticRamsey k t H :=
  Nat.sInf_mem (s := {N : ℕ | (⊤ : SimpleGraph (Fin N)).IsChromaticRamsey k t H})
    (exists_top_isChromaticRamsey hk H)

/-- Threshold characterization of `SimpleGraph.chromaticRamseyNumber`: for finite `H` and `1 ≤ k`,
`chromaticRamseyNumber k t H ≤ N` iff `⊤ : SimpleGraph (Fin N)` satisfies
`IsChromaticRamsey k t H`. -/
@[simp, grind =] theorem chromaticRamseyNumber_le_iff {W : Type*} [Finite W] {k t N : ℕ}
    (hk : 1 ≤ k) {H : SimpleGraph W} :
    chromaticRamseyNumber k t H ≤ N ↔ (⊤ : SimpleGraph (Fin N)).IsChromaticRamsey k t H :=
  ⟨fun hle ↦ (isContained_top_iff.mpr ⟨Fin.castLEEmb hle⟩).isChromaticRamsey
    (isChromaticRamsey_top_chromaticRamseyNumber hk H), fun h ↦ Nat.sInf_le h⟩

/-- Strict lower-bound characterization of `SimpleGraph.chromaticRamseyNumber`. -/
theorem lt_chromaticRamseyNumber_iff {W : Type*} [Finite W] {k t N : ℕ} (hk : 1 ≤ k)
    {H : SimpleGraph W} :
    N < chromaticRamseyNumber k t H ↔ ¬ (⊤ : SimpleGraph (Fin N)).IsChromaticRamsey k t H := by
  rw [← not_le, chromaticRamseyNumber_le_iff hk]

/-- For `1 ≤ t`, the `(1, t)`-chromatic Ramsey number agrees with the `t`-color diagonal graph
Ramsey number `edgeRamseyNumber (fun _ : Fin t ↦ H)`. -/
theorem chromaticRamseyNumber_one_eq_edgeRamseyNumber {W : Type*} {t : ℕ}
    (ht : 1 ≤ t) (H : SimpleGraph W) :
    chromaticRamseyNumber 1 t H = edgeRamseyNumber (fun _ : Fin t ↦ H) := by
  have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  have hiff : ∀ N : ℕ,
      (⊤ : SimpleGraph (Fin N)).IsChromaticRamsey 1 t H ↔
        (⊤ : SimpleGraph (Fin N)).IsEdgeRamsey (fun _ : Fin t ↦ H) := by
    intro N
    refine ⟨fun hR ↦ isEdgeRamsey_iff.mpr fun C ↦ ?_, isChromaticRamsey_one_of_isEdgeRamsey⟩
    obtain ⟨S, hS1, hHS⟩ :=
      EdgeLabeling.hasAtMostColorsCopy_iff_exists_finset_card_le.mp (isChromaticRamsey_iff.mp hR C)
    obtain ⟨i, hiS⟩ := Finset.card_le_one_iff_subset_singleton.mp hS1
    refine ⟨i, hHS.mono_right (iSup₂_le fun c hc ↦ ?_)⟩
    rw [Finset.mem_singleton.mp (hiS hc)]
  simp only [chromaticRamseyNumber_def, edgeRamseyNumber_def, hiff]

end ChromaticRamsey

/-! ### 3. Avoid-Color Ramsey Arrows and Numbers -/

section AvoidColorRamsey

/-- `G.IsAvoidColorRamsey H` holds if every `κ`-edge-labeling `C` of `G` admits some color `i : κ`
whose color class is avoided by a copy of `H i`, i.e., `H i ⊑ G \ C.labelGraph i`. -/
def IsAvoidColorRamsey {V κ : Type*} {W : κ → Type*} (G : SimpleGraph V)
    (H : ∀ i : κ, SimpleGraph (W i)) : Prop :=
  ∀ C : G.EdgeLabeling κ, ∃ i : κ, H i ⊑ G \ C.labelGraph i

/-- Definitional unfolding of `SimpleGraph.IsAvoidColorRamsey`. -/
lemma isAvoidColorRamsey_def {V κ : Type*} {W : κ → Type*} (G : SimpleGraph V)
    (H : ∀ i : κ, SimpleGraph (W i)) :
    G.IsAvoidColorRamsey H = (∀ C : G.EdgeLabeling κ, ∃ i : κ, H i ⊑ G \ C.labelGraph i) := by rfl

/-- Characterization of `SimpleGraph.IsAvoidColorRamsey` via color-avoiding subgraphs. -/
lemma isAvoidColorRamsey_iff {V κ : Type*} {W : κ → Type*} {G : SimpleGraph V}
    {H : ∀ i : κ, SimpleGraph (W i)} :
    G.IsAvoidColorRamsey H ↔ ∀ C : G.EdgeLabeling κ, ∃ i : κ, H i ⊑ G \ C.labelGraph i := by rfl

/-- On `⊤ : SimpleGraph V`, `IsAvoidColorRamsey H` reduces to containment in `(C.labelGraph i)ᶜ`. -/
theorem isAvoidColorRamsey_top_iff {V κ : Type*} {W : κ → Type*}
    {H : ∀ i : κ, SimpleGraph (W i)} :
    (⊤ : SimpleGraph V).IsAvoidColorRamsey H ↔
      ∀ C : TopEdgeLabeling V κ, ∃ i : κ, H i ⊑ (C.labelGraph i)ᶜ := by
  simp only [isAvoidColorRamsey_iff, top_sdiff]

/-- Upward monotonicity of `SimpleGraph.IsAvoidColorRamsey` in the host graph under `G ⊑ G'`. -/
theorem IsContained.isAvoidColorRamsey {V V' κ : Type*} {W : κ → Type*} {G : SimpleGraph V}
    {G' : SimpleGraph V'} {H : ∀ i : κ, SimpleGraph (W i)} (h : G ⊑ G')
    (hR : G.IsAvoidColorRamsey H) : G'.IsAvoidColorRamsey H := by
  obtain ⟨g⟩ := h; rw [isAvoidColorRamsey_iff] at hR ⊢; intro C
  obtain ⟨i, hi⟩ := hR (C.pullback g.toHom)
  refine ⟨i, hi.trans ⟨⟨⟨g, fun {x y} hxy ↦ ?_⟩, g.injective⟩⟩⟩
  rw [sdiff_adj] at hxy ⊢
  refine ⟨g.toHom.map_adj hxy.1, fun hlg ↦ hxy.2 ?_⟩
  obtain ⟨_, hC⟩ := (EdgeLabeling.labelGraph_adj (g x) (g y)).mp hlg
  exact (EdgeLabeling.labelGraph_adj x y).mpr ⟨hxy.1, hC⟩

/-- Downward monotonicity of `SimpleGraph.IsAvoidColorRamsey` in the target family under
`H' i ⊑ H i`. -/
theorem IsAvoidColorRamsey.mono_target {V κ : Type*} {W W' : κ → Type*} {G : SimpleGraph V}
    {H : ∀ i : κ, SimpleGraph (W i)} {H' : ∀ i : κ, SimpleGraph (W' i)}
    (hR : G.IsAvoidColorRamsey H) (hH : ∀ i, H' i ⊑ H i) : G.IsAvoidColorRamsey H' := by
  rw [isAvoidColorRamsey_iff] at hR ⊢; intro C
  obtain ⟨i, hi⟩ := hR C; exact ⟨i, (hH i).trans hi⟩

/-- Palette reindexing along a right-inverse section `ψ : κ → κ'` (`∀ i, φ (ψ i) = i`) transfers
`IsAvoidColorRamsey` from `(fun i ↦ H (ψ i))` to `H`. -/
theorem IsAvoidColorRamsey.of_rightInverse {V κ κ' : Type*} {W : κ' → Type*}
    {G : SimpleGraph V} {H : ∀ j : κ', SimpleGraph (W j)} {φ : κ' → κ} {ψ : κ → κ'}
    (hψ : Function.RightInverse ψ φ)
    (hR : G.IsAvoidColorRamsey (fun i : κ ↦ H (ψ i))) :
    G.IsAvoidColorRamsey H := by
  rw [isAvoidColorRamsey_iff] at hR ⊢; intro C
  obtain ⟨i, hi⟩ := hR (C.compRight φ)
  have hle : C.labelGraph (ψ i) ≤ (C.compRight φ).labelGraph i := by
    intro x y hxy
    obtain ⟨hadj, hC⟩ := (EdgeLabeling.labelGraph_adj x y).mp hxy
    exact (EdgeLabeling.labelGraph_adj x y).mpr ⟨hadj, by simp [hC, hψ i]⟩
  exact ⟨ψ i, hi.mono_right (sdiff_le_sdiff_left hle)⟩

/-- Invariance of `SimpleGraph.IsAvoidColorRamsey` under palette equivalence `e : κ ≃ κ'`. -/
theorem IsAvoidColorRamsey.comp_equiv {V κ κ' : Type*} {W : κ' → Type*}
    {G : SimpleGraph V} {H : ∀ j : κ', SimpleGraph (W j)} (e : κ ≃ κ')
    (hR : G.IsAvoidColorRamsey (fun i : κ ↦ H (e i))) :
    G.IsAvoidColorRamsey H :=
  hR.of_rightInverse e.symm_apply_apply

/-- The avoid-color Ramsey number of a `κ`-indexed family of target graphs `H`: the least `N : ℕ`
such that `⊤ : SimpleGraph (Fin N)` satisfies `IsAvoidColorRamsey H`. -/
noncomputable def chromaticRamseySubOne {κ : Type*} {W : κ → Type*}
    (H : ∀ i : κ, SimpleGraph (W i)) : ℕ :=
  sInf {N : ℕ | (⊤ : SimpleGraph (Fin N)).IsAvoidColorRamsey H}

/-- Definitional unfolding of `SimpleGraph.chromaticRamseySubOne`. -/
lemma chromaticRamseySubOne_def {κ : Type*} {W : κ → Type*} (H : ∀ i : κ, SimpleGraph (W i)) :
    chromaticRamseySubOne H = sInf {N : ℕ | (⊤ : SimpleGraph (Fin N)).IsAvoidColorRamsey H} := by
      rfl

/-- Finiteness of avoid-color Ramsey numbers: whenever `κ` is nontrivial and each target graph
`H i` is finite, there exists `N : ℕ` with `(⊤ : SimpleGraph (Fin N)).IsAvoidColorRamsey H`. -/
theorem exists_top_isAvoidColorRamsey {κ : Type*} [Nontrivial κ] {W : κ → Type*}
    [∀ i, Finite (W i)] (H : ∀ i : κ, SimpleGraph (W i)) :
    ∃ N : ℕ, (⊤ : SimpleGraph (Fin N)).IsAvoidColorRamsey H := by
  classical
  obtain ⟨i₀, i₁, hne⟩ := exists_pair_ne κ
  obtain ⟨N, hN⟩ := exists_top_isEdgeRamsey₂ (H i₀) (H i₁)
  refine ⟨N, isAvoidColorRamsey_top_iff.mpr fun C ↦ ?_⟩
  let C₂ : TopEdgeLabeling (Fin N) (Fin 2) := C.compRight (fun i ↦ if i = i₀ then 1 else 0)
  rcases isEdgeRamsey₂_iff.mp hN C₂ with h₀ | h₁
  · refine ⟨i₀, h₀.mono_right fun x y hxy ↦ ?_⟩
    obtain ⟨hxy', hC₂⟩ := (TopEdgeLabeling.labelGraph_adj x y).mp hxy
    rw [compl_adj, TopEdgeLabeling.labelGraph_adj]
    refine ⟨hxy', fun ⟨_, hCi⟩ ↦ ?_⟩
    simp only [C₂, EdgeLabeling.compRight_apply, EdgeLabeling.get_eq] at hC₂
    split_ifs at hC₂ with h
    · cases hC₂
    · exact absurd hCi h
  · refine ⟨i₁, h₁.mono_right fun x y hxy ↦ ?_⟩
    obtain ⟨hxy', hC₂⟩ := (TopEdgeLabeling.labelGraph_adj x y).mp hxy
    rw [compl_adj, TopEdgeLabeling.labelGraph_adj]
    refine ⟨hxy', fun ⟨_, hCi⟩ ↦ ?_⟩
    simp only [C₂, EdgeLabeling.compRight_apply, EdgeLabeling.get_eq] at hC₂
    split_ifs at hC₂ with h
    · exact hne (h.symm.trans hCi)
    · cases hC₂

/-- Attainment of `SimpleGraph.chromaticRamseySubOne`: for nontrivial `κ` and finite targets `H`,
`⊤ : SimpleGraph (Fin (chromaticRamseySubOne H))` satisfies `IsAvoidColorRamsey H`. -/
theorem isAvoidColorRamsey_top_chromaticRamseySubOne {κ : Type*} [Nontrivial κ] {W : κ → Type*}
    [∀ i, Finite (W i)] (H : ∀ i : κ, SimpleGraph (W i)) :
    (⊤ : SimpleGraph (Fin (chromaticRamseySubOne H))).IsAvoidColorRamsey H :=
  Nat.sInf_mem (s := {N : ℕ | (⊤ : SimpleGraph (Fin N)).IsAvoidColorRamsey H})
    (exists_top_isAvoidColorRamsey H)

/-- Threshold characterization of `SimpleGraph.chromaticRamseySubOne`: for nontrivial `κ` and
finite targets `H`, `chromaticRamseySubOne H ≤ N` iff `⊤ : SimpleGraph (Fin N)` satisfies
`IsAvoidColorRamsey H`. -/
@[simp, grind =] theorem chromaticRamseySubOne_le_iff {κ : Type*} [Nontrivial κ] {W : κ → Type*}
    [∀ i, Finite (W i)] {H : ∀ i : κ, SimpleGraph (W i)} {N : ℕ} :
    chromaticRamseySubOne H ≤ N ↔ (⊤ : SimpleGraph (Fin N)).IsAvoidColorRamsey H :=
  ⟨fun hle ↦ (isContained_top_iff.mpr ⟨Fin.castLEEmb hle⟩).isAvoidColorRamsey
    (isAvoidColorRamsey_top_chromaticRamseySubOne H), fun h ↦ Nat.sInf_le h⟩

/-- Strict lower-bound characterization of `SimpleGraph.chromaticRamseySubOne`. -/
theorem lt_chromaticRamseySubOne_iff {κ : Type*} [Nontrivial κ] {W : κ → Type*}
    [∀ i, Finite (W i)] {H : ∀ i : κ, SimpleGraph (W i)} {N : ℕ} :
    N < chromaticRamseySubOne H ↔ ¬ (⊤ : SimpleGraph (Fin N)).IsAvoidColorRamsey H := by
  rw [← not_le, chromaticRamseySubOne_le_iff]

/-- Palette reindexing bound for `SimpleGraph.chromaticRamseySubOne` along a right-inverse section
`ψ : κ → κ'` (`∀ i, φ (ψ i) = i`). -/
theorem chromaticRamseySubOne_le_of_rightInverse {κ κ' : Type*} [Nontrivial κ] {W : κ' → Type*}
    [∀ j, Finite (W j)] {H : ∀ j : κ', SimpleGraph (W j)} {φ : κ' → κ} {ψ : κ → κ'}
    (hψ : Function.RightInverse ψ φ) :
    chromaticRamseySubOne H ≤ chromaticRamseySubOne (fun i : κ ↦ H (ψ i)) :=
  Nat.sInf_le ((isAvoidColorRamsey_top_chromaticRamseySubOne (fun i : κ ↦ H (ψ i))).of_rightInverse
    hψ)

/-- Invariance of `SimpleGraph.chromaticRamseySubOne` under palette equivalence `e : κ ≃ κ'`. -/
theorem chromaticRamseySubOne_comp_equiv {κ κ' : Type*} {W : κ' → Type*}
    {H : ∀ j : κ', SimpleGraph (W j)} (e : κ ≃ κ') :
    chromaticRamseySubOne (fun i : κ ↦ H (e i)) = chromaticRamseySubOne H := by
  have hiff : ∀ N : ℕ,
      (⊤ : SimpleGraph (Fin N)).IsAvoidColorRamsey (fun i : κ ↦ H (e i)) ↔
        (⊤ : SimpleGraph (Fin N)).IsAvoidColorRamsey H := by
    refine fun N ↦ ⟨fun hR ↦ hR.comp_equiv e, fun hR ↦ isAvoidColorRamsey_iff.mpr fun C ↦ ?_⟩
    obtain ⟨j, hj⟩ := isAvoidColorRamsey_iff.mp hR (C.compRight e)
    rw [← e.apply_symm_apply j] at hj
    exact ⟨e.symm j, (C.labelGraph_compRight_of_injective e.injective (e.symm j)) ▸ hj⟩
  simp only [chromaticRamseySubOne_def, hiff]

/-- For `1 ≤ t`, the `(t - 1, t)`-chromatic Ramsey number equals the diagonal `t`-color
avoid-color Ramsey number `chromaticRamseySubOne (fun _ : Fin t ↦ H)`. -/
theorem chromaticRamseyNumber_sub_one_eq_chromaticRamseySubOne {W : Type*} {t : ℕ} (ht : 1 ≤ t)
    (H : SimpleGraph W) :
    chromaticRamseyNumber (t - 1) t H = chromaticRamseySubOne (fun _ : Fin t ↦ H) := by
  have hiff : ∀ N : ℕ,
      (⊤ : SimpleGraph (Fin N)).IsChromaticRamsey (t - 1) t H ↔
        (⊤ : SimpleGraph (Fin N)).IsAvoidColorRamsey (fun _ : Fin t ↦ H) := by
    intro N; rw [isChromaticRamsey_iff, isAvoidColorRamsey_top_iff]
    exact forall_congr' fun C ↦ TopEdgeLabeling.hasAtMostColorsCopy_sub_one_iff ht
  simp only [chromaticRamseyNumber_def, chromaticRamseySubOne_def, hiff]

/-- For two target graphs `H₀` and `H₁` in a common universe, the `Fin 2` avoid-color Ramsey
number equals the two-color graph Ramsey number `edgeRamseyNumber₂ H₀ H₁`. -/
theorem chromaticRamseySubOne_fin_two_eq_edgeRamseyNumber₂ {W₀ W₁ : Type u}
    [Finite W₀] [Finite W₁] (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    chromaticRamseySubOne
        (W := Fin.cases (motive := fun _ ↦ Type u) W₀ (fun _ : Fin 1 ↦ W₁))
        (Fin.cases H₀ (fun _ ↦ H₁)) =
      edgeRamseyNumber₂ H₀ H₁ := by
  let W := Fin.cases (motive := fun _ ↦ Type u) W₀ (fun _ : Fin 1 ↦ W₁)
  let H : ∀ i : Fin 2, SimpleGraph (W i) := Fin.cases H₀ (fun _ ↦ H₁)
  have hiff : ∀ N : ℕ,
      (⊤ : SimpleGraph (Fin N)).IsAvoidColorRamsey H ↔
        (⊤ : SimpleGraph (Fin N)).IsEdgeRamsey₂ H₁ H₀ := by
    intro N; rw [isAvoidColorRamsey_top_iff, isEdgeRamsey₂_iff]
    refine forall_congr' fun C ↦ ⟨?_, ?_⟩
    · rintro ⟨i, hi⟩; fin_cases i
      · exact Or.inr (TopEdgeLabeling.labelGraph_one_eq_compl C ▸ hi)
      · have h0 : (C.labelGraph 1)ᶜ = C.labelGraph 0 := by
          rw [TopEdgeLabeling.labelGraph_one_eq_compl, compl_compl]
        exact Or.inl (h0 ▸ hi)
    · rintro (h₁ | h₀)
      · have h0 : (C.labelGraph 1)ᶜ = C.labelGraph 0 := by
          rw [TopEdgeLabeling.labelGraph_one_eq_compl, compl_compl]
        exact ⟨1, h0 ▸ h₁⟩
      · exact ⟨0, C.labelGraph_one_eq_compl ▸ h₀⟩
  exact (show chromaticRamseySubOne H = edgeRamseyNumber₂ H₁ H₀ by
    simp only [chromaticRamseySubOne_def, edgeRamseyNumber₂_def, hiff]).trans
    (edgeRamseyNumber₂_comm H₁ H₀)

end AvoidColorRamsey

/-! ### 4. Exact Chromatic Ramsey Evaluation `R^chr_2(K_3; 3) = 5` -/

section Witnesses

private def copyCompleteGraphThree {V : Type*} {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Copy (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph V) :=
  ⟨⟨fun i ↦ if i = 0 then a else if i = 1 then b else c, by
      intro x y hxy; fin_cases x <;> fin_cases y <;>
        first | exact (hxy rfl).elim | exact hab | exact hac | exact hbc | exact hab.symm |
          exact hac.symm | exact hbc.symm⟩, by
    intro x y hxy; fin_cases x <;> fin_cases y <;>
      first | rfl | exact (hab hxy).elim | exact (hac hxy).elim | exact (hbc hxy).elim |
        exact (hab.symm hxy).elim | exact (hac.symm hxy).elim | exact (hbc.symm hxy).elim⟩

private lemma hasAtMostColorsCopy_two_of_eq_star {C : TopEdgeLabeling (Fin 5) (Fin 3)}
    {u v : Fin 5} (hu0 : (0 : Fin 5) ≠ u) (hv0 : (0 : Fin 5) ≠ v) (huv : u ≠ v)
    (heq : C ⟨s(0, u), hu0⟩ = C ⟨s(0, v), hv0⟩) :
    C.HasAtMostColorsCopy 2 (⊤ : SimpleGraph (Fin 3)) := by
  let f := copyCompleteGraphThree hu0 hv0 huv
  let c₁ := C ⟨s(0, u), hu0⟩; let c₂ := C ⟨s(u, v), huv⟩
  refine ⟨f, {c₁, c₂}, (Finset.card_insert_le c₁ {c₂}).trans (by simp), fun ⟨e₀, he₀⟩ ↦ ?_⟩
  induction e₀ using Sym2.inductionOn with
  | mk x y =>
    have hswap : ∀ {p q : Fin 5} (hpq : p ≠ q),
        (⟨s(q, p), hpq.symm⟩ : (⊤ : SimpleGraph (Fin 5)).edgeSet) = ⟨s(p, q), hpq⟩ :=
      fun _ ↦ Subtype.ext Sym2.eq_swap
    dsimp only [f, copyCompleteGraphThree]; fin_cases x <;> fin_cases y
    · exact absurd rfl he₀
    · change C ⟨s(0, u), hu0⟩ ∈ ({c₁, c₂} : Finset (Fin 3)); simp [c₁]
    · change C ⟨s(0, v), hv0⟩ ∈ ({c₁, c₂} : Finset (Fin 3)); simp [c₁, heq]
    · change C ⟨s(u, 0), hu0.symm⟩ ∈ ({c₁, c₂} : Finset (Fin 3)); rw [hswap hu0]; simp [c₁]
    · exact absurd rfl he₀
    · change C ⟨s(u, v), huv⟩ ∈ ({c₁, c₂} : Finset (Fin 3)); simp [c₂]
    · change C ⟨s(v, 0), hv0.symm⟩ ∈ ({c₁, c₂} : Finset (Fin 3)); rw [hswap hv0]; simp [c₁, heq]
    · change C ⟨s(v, u), huv.symm⟩ ∈ ({c₁, c₂} : Finset (Fin 3)); rw [hswap huv]; simp [c₂]
    · exact absurd rfl he₀

/-- Positive witness: every `3`-edge-coloring of `K₅` contains a `K₃` using at most `2` colors. -/
theorem isChromaticRamsey_top_fin_five_two_three_completeGraph_three :
    (⊤ : SimpleGraph (Fin 5)).IsChromaticRamsey 2 3 (⊤ : SimpleGraph (Fin 3)) := by
  rw [isChromaticRamsey_iff]; intro C
  let c1 := C ⟨s(0, 1), by decide⟩; let c2 := C ⟨s(0, 2), by decide⟩
  let c3 := C ⟨s(0, 3), by decide⟩; let c4 := C ⟨s(0, 4), by decide⟩
  have h1 := c1.isLt; have h2 := c2.isLt; have h3 := c3.isLt; have h4 := c4.isLt
  have hpig : c1 = c2 ∨ c1 = c3 ∨ c1 = c4 ∨ c2 = c3 ∨ c2 = c4 ∨ c3 = c4 := by
    simp only [Fin.ext_iff]; omega
  rcases hpig with h | h | h | h | h | h <;>
    exact hasAtMostColorsCopy_two_of_eq_star (by decide) (by decide) (by decide) h

private def k4ProperThreeColoring : TopEdgeLabeling (Fin 4) (Fin 3) :=
  EdgeLabeling.mk (fun u v _ ↦
    if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) then 0
    else if (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) then 1
    else 2) (fun u v _ ↦ by fin_cases u <;> fin_cases v <;> decide)

private lemma k4ProperThreeColoring_triangle_colors {a b d : Fin 4} {S : Finset (Fin 3)}
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (h1 : k4ProperThreeColoring ⟨s(a, b), hab⟩ ∈ S)
    (h2 : k4ProperThreeColoring ⟨s(a, d), had⟩ ∈ S)
    (h3 : k4ProperThreeColoring ⟨s(b, d), hbd⟩ ∈ S) :
    (Finset.univ : Finset (Fin 3)) ⊆ S := by
  have htri : ∀ (x y z : Fin 4) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z),
      ({k4ProperThreeColoring ⟨s(x, y), hxy⟩, k4ProperThreeColoring ⟨s(x, z), hxz⟩,
        k4ProperThreeColoring ⟨s(y, z), hyz⟩} : Finset (Fin 3)) = Finset.univ := by decide
  rw [← htri a b d hab had hbd]
  simp [Finset.insert_subset_iff, h1, h2, h3]

/-- Negative witness: `K₄` is not `(2, 3)`-chromatic-Ramsey for `K₃`, witnessed by the proper
`3`-edge-coloring of `K₄` into three disjoint perfect matchings. -/
theorem not_isChromaticRamsey_top_fin_four_two_three_completeGraph_three :
    ¬ (⊤ : SimpleGraph (Fin 4)).IsChromaticRamsey 2 3 (⊤ : SimpleGraph (Fin 3)) := by
  rw [isChromaticRamsey_iff]; intro hR
  obtain ⟨f, S, hS2, hfS⟩ := hR k4ProperThreeColoring
  have huniv := k4ProperThreeColoring_triangle_colors
    (f.injective.ne (by decide : (0 : Fin 3) ≠ 1))
    (f.injective.ne (by decide : (0 : Fin 3) ≠ 2))
    (f.injective.ne (by decide : (1 : Fin 3) ≠ 2))
    (hfS ⟨s(0, 1), by decide⟩) (hfS ⟨s(0, 2), by decide⟩) (hfS ⟨s(1, 2), by decide⟩)
  have hcard : 3 ≤ S.card := by simpa using Finset.card_le_card huniv
  omega

/-- Exact evaluation: the `(2, 3)`-chromatic Ramsey number of `K₃` equals `5`. -/
theorem chromaticRamseyNumber_two_three_completeGraph_three :
    chromaticRamseyNumber 2 3 (⊤ : SimpleGraph (Fin 3)) = 5 := by
  refine le_antisymm ?_ ?_
  · exact (chromaticRamseyNumber_le_iff (by decide : 1 ≤ 2)).mpr
      isChromaticRamsey_top_fin_five_two_three_completeGraph_three
  · by_contra! hlt
    exact not_isChromaticRamsey_top_fin_four_two_three_completeGraph_three
      ((chromaticRamseyNumber_le_iff (by decide : 1 ≤ 2)).mp (by omega))
end Witnesses
end SimpleGraph
