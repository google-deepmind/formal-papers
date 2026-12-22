module

public import PaperLib.Combinatorics.SimpleGraph.TotalListWeighting
import PaperLib.Combinatorics.SimpleGraph.KeuschOneTwoThree.Main
import PaperLib.Combinatorics.SimpleGraph.ZhuOneFive.Main
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Combinatorics.Nullstellensatz

/-!
# Edge-Weighting Pillars: Base Cases, Sharpness, and Finite Choosability Pillars

This module collects Keusch's 1–2–3 theorem (2024), Wong and Zhu's `(2, 3)`-choosability theorem
(2016) and Zhu's `(1, 5)`-choosability theorem (2022), all proved in Lean under standard Lean
axioms, with base cases and sharpness counterexamples on $K_2$ and $K_3$, plus natural-number
specializations.

## Main declarations

- **Base cases & sharpness counterexamples (proved under standard Lean axioms)**:
  `PaperLib.SimpleGraph.isTotalListChoosable_top_fin_two_of_isCancelAdd`,
  `PaperLib.SimpleGraph.isTotalListChoosable_top_fin_two_real`,
  `PaperLib.SimpleGraph.isTotalListChoosable_top_fin_two_nat`,
  `PaperLib.SimpleGraph.isTotalListChoosable_top_fin_three_of_isCancelAdd`,
  `PaperLib.SimpleGraph.isTotalListChoosable_top_fin_three_real`,
  `PaperLib.SimpleGraph.isTotalListChoosable_top_fin_three_nat`,
  `PaperLib.SimpleGraph.not_forall_hasVertexColoringWeighting_three`,
  `PaperLib.SimpleGraph.not_forall_hasVertexColoringWeighting_two_of_hasNoIsolatedEdge`,
  `PaperLib.SimpleGraph.not_isTotalListChoosable_top_fin_two_one_five_nat`,
  `PaperLib.SimpleGraph.not_isTotalListChoosable_top_fin_two_one_five_real`,
  `PaperLib.SimpleGraph.not_forall_isTotalListChoosable_one_five_real`,
  `PaperLib.SimpleGraph.not_isTotalListChoosable_top_fin_three_two_one_nat`,
  `PaperLib.SimpleGraph.not_isTotalListChoosable_top_fin_three_two_one_real`.
- **Keusch's 1–2–3 theorem (proved under standard Lean axioms)**:
  `PaperLib.SimpleGraph.keusch_one_two_three`,
  `PaperLib.SimpleGraph.HasNoIsolatedEdge.hasVertexColoringWeighting_three`.
- **Wong–Zhu `(2, 3)`-choosability (proved under standard Lean axioms)**:
  `PaperLib.SimpleGraph.wong_zhu_two_three_choosable`,
  `PaperLib.SimpleGraph.isTotalListChoosable_two_three_nat`.
- **Zhu's `(1, 5)`-choosability (proved under standard Lean axioms)**:
  `PaperLib.SimpleGraph.zhu_one_five_choosable`,
  `PaperLib.SimpleGraph.HasNoIsolatedEdge.isTotalListChoosable_one_five_real`,
  `PaperLib.SimpleGraph.HasNoIsolatedEdge.isTotalListChoosable_one_five_nat`.

## References

* Marcin Stawiski, *A note on the 1-2-3 Theorem for infinite graphs*, arXiv:2304.10208 (2023)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Base Cases and Sharpness Counterexamples (Under Standard Lean Axioms) -/

section BaseAndSharpness

/-- Over any cancellative additive commutative monoid `M`, the isolated edge `K₂` is
total-weight `(2, 1)`-choosable. -/
theorem isTotalListChoosable_top_fin_two_of_isCancelAdd (M : Type*)
    [AddCommMonoid M] [IsCancelAdd M] :
    (⊤ : SimpleGraph (Fin 2)).IsTotalListChoosable M 2 1 := by
  rw [isTotalListChoosable_iff]
  intro L_V L_E hV hE
  let e₀ : (⊤ : SimpleGraph (Fin 2)).edgeSet := ⟨s(0, 1), by decide⟩
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by have := hE e₀; omega : 0 < (L_E e₀).card)
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by have := hV 0; omega : 0 < (L_V 0).card)
  have ha₁_ex : ∃ a₁ ∈ L_V 1, a₁ ≠ a₀ := by
    by_contra hnone
    push Not at hnone
    have hsub : L_V 1 ⊆ {a₀} := fun x hx ↦ Finset.mem_singleton.mpr (hnone x hx)
    have hle := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton a₀)
    have hcard := hV 1
    omega
  obtain ⟨a₁, ha₁, ha₁_ne⟩ := ha₁_ex
  let ω : (⊤ : SimpleGraph (Fin 2)).TotalWeighting M :=
    { vertex := fun i ↦ if i = 0 then a₀ else a₁
      edge := fun _ ↦ w }
  refine ⟨ω, ⟨fun v ↦ ?_, fun e ↦ ?_⟩, ?_⟩
  · fin_cases v <;> simp [ω, ha₀, ha₁]
  · rcases e with ⟨ed, hed⟩
    induction ed using Sym2.inductionOn with
    | _ u v =>
      fin_cases u <;> fin_cases v
      · exact absurd hed (by decide)
      · exact hw
      · have heq : (⟨s(1, 0), hed⟩ : (⊤ : SimpleGraph (Fin 2)).edgeSet) = e₀ :=
          Subtype.ext Sym2.eq_swap
        change w ∈ L_E ⟨s(1, 0), hed⟩
        rw [heq]; exact hw
      · exact absurd hed (by decide)
  · have hd0 : ω.weightedDegree 0 = a₀ + w := by
      rw [TotalWeighting.weightedDegree_def, EdgeLabeling.weightedDegree_eq_sum_univ,
        Fin.sum_univ_two]
      have hg : ω.edge.get 0 1 (by decide) = w := rfl
      simp [ω, hg]
    have hd1 : ω.weightedDegree 1 = a₁ + w := by
      rw [TotalWeighting.weightedDegree_def, EdgeLabeling.weightedDegree_eq_sum_univ,
        Fin.sum_univ_two]
      have hg : ω.edge.get 1 0 (by decide) = w := rfl
      simp [ω, hg]
    have h01 : ω.weightedDegree 0 ≠ ω.weightedDegree 1 := by
      rw [hd0, hd1]
      exact fun heq ↦ ha₁_ne (add_right_cancel heq).symm
    intro u v huv
    fin_cases u <;> fin_cases v
    · exact absurd huv (by decide)
    · exact h01
    · exact h01.symm
    · exact absurd huv (by decide)

/-- The isolated edge `K₂` is total-weight `(2, 3)`-choosable over `ℝ`. -/
theorem isTotalListChoosable_top_fin_two_real :
    (⊤ : SimpleGraph (Fin 2)).IsTotalListChoosable ℝ 2 3 :=
  (isTotalListChoosable_top_fin_two_of_isCancelAdd ℝ).mono (le_refl 2) (by decide)

/-- The isolated edge `K₂` is total-weight `(2, 3)`-choosable over `ℕ`. -/
theorem isTotalListChoosable_top_fin_two_nat :
    (⊤ : SimpleGraph (Fin 2)).IsTotalListChoosable ℕ 2 3 :=
  (isTotalListChoosable_top_fin_two_of_isCancelAdd ℕ).mono (le_refl 2) (by decide)

/-- Over any cancellative additive commutative monoid `M`, the triangle `K₃` is
total-weight `(1, 3)`-choosable. -/
theorem isTotalListChoosable_top_fin_three_of_isCancelAdd (M : Type*)
    [AddCommMonoid M] [IsCancelAdd M] :
    (⊤ : SimpleGraph (Fin 3)).IsTotalListChoosable M 1 3 := by
  classical
  rw [isTotalListChoosable_iff]
  intro L_V L_E hV hE
  obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp (by have := hV 0; omega : 0 < (L_V 0).card)
  obtain ⟨c₁, hc₁⟩ := Finset.card_pos.mp (by have := hV 1; omega : 0 < (L_V 1).card)
  obtain ⟨c₂, hc₂⟩ := Finset.card_pos.mp (by have := hV 2; omega : 0 < (L_V 2).card)
  let e₀₁ : (⊤ : SimpleGraph (Fin 3)).edgeSet := ⟨s(0, 1), by decide⟩
  let e₀₂ : (⊤ : SimpleGraph (Fin 3)).edgeSet := ⟨s(0, 2), by decide⟩
  let e₁₂ : (⊤ : SimpleGraph (Fin 3)).edgeSet := ⟨s(1, 2), by decide⟩
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (by have := hE e₁₂; omega : 0 < (L_E e₁₂).card)
  have hy_ex : ∃ y ∈ L_E e₀₂, c₀ + y ≠ c₁ + z := by
    by_contra hnone
    push Not at hnone
    have hcard_le : (L_E e₀₂).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦
      add_left_cancel ((hnone a ha).trans (hnone b hb).symm)
    have h3 := hE e₀₂
    omega
  obtain ⟨y, hy, hy_ne⟩ := hy_ex
  let S₁ : Finset M := (L_E e₀₁).filter fun x ↦ c₀ + x = c₂ + z
  let S₂ : Finset M := (L_E e₀₁).filter fun x ↦ c₁ + x = c₂ + y
  have hS₁ : S₁.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
    simp only [S₁, Finset.mem_filter] at ha hb
    exact add_left_cancel (ha.2.trans hb.2.symm)
  have hS₂ : S₂.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
    simp only [S₂, Finset.mem_filter] at ha hb
    exact add_left_cancel (ha.2.trans hb.2.symm)
  have hS_lt : (S₁ ∪ S₂).card < (L_E e₀₁).card := by
    have hle : (S₁ ∪ S₂).card ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
    have h3 := hE e₀₁
    omega
  have hx_ex : (L_E e₀₁ \ (S₁ ∪ S₂)).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro heq
    have hsub : L_E e₀₁ ⊆ S₁ ∪ S₂ := Finset.sdiff_eq_empty_iff_subset.mp heq
    exact absurd (Finset.card_le_card hsub) (not_le_of_gt hS_lt)
  obtain ⟨x, hx_mem⟩ := hx_ex
  rw [Finset.mem_sdiff, Finset.mem_union] at hx_mem
  have hx : x ∈ L_E e₀₁ := hx_mem.1
  have hx_ne₁ : c₀ + x ≠ c₂ + z := fun h ↦
    hx_mem.2 (Or.inl (Finset.mem_filter.mpr ⟨hx, h⟩))
  have hx_ne₂ : c₁ + x ≠ c₂ + y := fun h ↦
    hx_mem.2 (Or.inr (Finset.mem_filter.mpr ⟨hx, h⟩))
  let edgeFn (u v : Fin 3) : M :=
    if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then x
    else if (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) then y
    else z
  let ω : (⊤ : SimpleGraph (Fin 3)).TotalWeighting M :=
    { vertex := fun i ↦ if i = 0 then c₀ else if i = 1 then c₁ else c₂
      edge := EdgeLabeling.mk (fun u v _ ↦ edgeFn u v) fun u v _ ↦ by
        fin_cases u <;> fin_cases v <;> simp [edgeFn] }
  have hg01 : ω.edge.get 0 1 (by decide) = x := by
    dsimp [ω]; rw [EdgeLabeling.get_mk]; simp [edgeFn]
  have hg10 : ω.edge.get 1 0 (by decide) = x := (ω.edge.get_comm 0 1 _).trans hg01
  have hg02 : ω.edge.get 0 2 (by decide) = y := by
    dsimp [ω]; rw [EdgeLabeling.get_mk]; simp [edgeFn]
  have hg20 : ω.edge.get 2 0 (by decide) = y := (ω.edge.get_comm 0 2 _).trans hg02
  have hg12 : ω.edge.get 1 2 (by decide) = z := by
    dsimp [ω]; rw [EdgeLabeling.get_mk]; simp [edgeFn]
  have hg21 : ω.edge.get 2 1 (by decide) = z := (ω.edge.get_comm 1 2 _).trans hg12
  refine ⟨ω, ⟨fun v ↦ ?_, fun e ↦ ?_⟩, ?_⟩
  · fin_cases v <;> simp [ω, hc₀, hc₁, hc₂]
  · rcases e with ⟨ed, hed⟩
    induction ed using Sym2.inductionOn with
    | _ u v =>
      fin_cases u <;> fin_cases v
      · exact absurd hed (by decide)
      · change ω.edge.get 0 1 hed ∈ L_E ⟨s(0, 1), hed⟩; rw [hg01]; exact hx
      · change ω.edge.get 0 2 hed ∈ L_E ⟨s(0, 2), hed⟩; rw [hg02]; exact hy
      · have heq : (⟨s(1, 0), hed⟩ : (⊤ : SimpleGraph (Fin 3)).edgeSet) = e₀₁ :=
          Subtype.ext Sym2.eq_swap
        change ω.edge.get 1 0 hed ∈ L_E ⟨s(1, 0), hed⟩; rw [hg10, heq]; exact hx
      · exact absurd hed (by decide)
      · change ω.edge.get 1 2 hed ∈ L_E ⟨s(1, 2), hed⟩; rw [hg12]; exact hz
      · have heq : (⟨s(2, 0), hed⟩ : (⊤ : SimpleGraph (Fin 3)).edgeSet) = e₀₂ :=
          Subtype.ext Sym2.eq_swap
        change ω.edge.get 2 0 hed ∈ L_E ⟨s(2, 0), hed⟩; rw [hg20, heq]; exact hy
      · have heq : (⟨s(2, 1), hed⟩ : (⊤ : SimpleGraph (Fin 3)).edgeSet) = e₁₂ :=
          Subtype.ext Sym2.eq_swap
        change ω.edge.get 2 1 hed ∈ L_E ⟨s(2, 1), hed⟩; rw [hg21, heq]; exact hz
      · exact absurd hed (by decide)
  · have hd0 : ω.weightedDegree 0 = c₀ + (x + y) := by
      rw [TotalWeighting.weightedDegree_def, EdgeLabeling.weightedDegree_eq_sum_univ,
        Fin.sum_univ_three]
      simp [ω, hg01, hg02]
    have hd1 : ω.weightedDegree 1 = c₁ + (x + z) := by
      rw [TotalWeighting.weightedDegree_def, EdgeLabeling.weightedDegree_eq_sum_univ,
        Fin.sum_univ_three]
      simp [ω, hg10, hg12]
    have hd2 : ω.weightedDegree 2 = c₂ + (y + z) := by
      rw [TotalWeighting.weightedDegree_def, EdgeLabeling.weightedDegree_eq_sum_univ,
        Fin.sum_univ_three]
      simp [ω, hg20, hg21]
    have h01 : ω.weightedDegree 0 ≠ ω.weightedDegree 1 := by
      rw [hd0, hd1]
      intro heq
      apply hy_ne
      exact add_right_cancel (by
        calc c₀ + y + x = c₀ + (x + y) := by ac_rfl
          _ = c₁ + (x + z) := heq
          _ = c₁ + z + x := by ac_rfl)
    have h02 : ω.weightedDegree 0 ≠ ω.weightedDegree 2 := by
      rw [hd0, hd2]
      intro heq
      apply hx_ne₁
      exact add_right_cancel (by
        calc c₀ + x + y = c₀ + (x + y) := by ac_rfl
          _ = c₂ + (y + z) := heq
          _ = c₂ + z + y := by ac_rfl)
    have h12 : ω.weightedDegree 1 ≠ ω.weightedDegree 2 := by
      rw [hd1, hd2]
      intro heq
      apply hx_ne₂
      exact add_right_cancel (by
        calc c₁ + x + z = c₁ + (x + z) := by ac_rfl
          _ = c₂ + (y + z) := heq
          _ = c₂ + y + z := by ac_rfl)
    intro u v huv
    fin_cases u <;> fin_cases v
    · exact absurd huv (by decide)
    · exact h01
    · exact h02
    · exact h01.symm
    · exact absurd huv (by decide)
    · exact h12
    · exact h02.symm
    · exact h12.symm
    · exact absurd huv (by decide)

/-- The triangle `K₃` is total-weight `(1, 5)`-choosable over `ℝ`. -/
theorem isTotalListChoosable_top_fin_three_real :
    (⊤ : SimpleGraph (Fin 3)).IsTotalListChoosable ℝ 1 5 :=
  (isTotalListChoosable_top_fin_three_of_isCancelAdd ℝ).mono (le_refl 1) (by decide)

/-- The triangle `K₃` is total-weight `(1, 5)`-choosable over `ℕ`. -/
theorem isTotalListChoosable_top_fin_three_nat :
    (⊤ : SimpleGraph (Fin 3)).IsTotalListChoosable ℕ 1 5 :=
  (isTotalListChoosable_top_fin_three_of_isCancelAdd ℕ).mono (le_refl 1) (by decide)

/-- Sharpness of `HasNoIsolatedEdge` in the 1–2–3 theorem: without ruling out isolated edges,
not every finite graph admits a vertex-coloring `3`-edge-weighting (witnessed by `K₂`). -/
theorem not_forall_hasVertexColoringWeighting_three :
    ¬ (∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.HasVertexColoringWeighting 3) :=
  fun hall ↦ not_hasVertexColoringWeighting_top_fin_two 3 (hall 2 ⊤)

/-- Sharpness of the `3`-weight bound in the 1–2–3 theorem: `2` edge weights do not suffice for
all finite graphs without isolated edges (witnessed by `K₃`). -/
theorem not_forall_hasVertexColoringWeighting_two_of_hasNoIsolatedEdge :
    ¬ (∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.HasNoIsolatedEdge → G.HasVertexColoringWeighting 2) :=
  fun hall ↦ not_hasVertexColoringWeighting_top_fin_three_two
    (hall 3 ⊤ hasNoIsolatedEdge_top_fin_three)

/-- Sharpness on `K₂`: `K₂` is not total-weight `(1, 5)`-choosable over `ℕ`. -/
theorem not_isTotalListChoosable_top_fin_two_one_five_nat :
    ¬ (⊤ : SimpleGraph (Fin 2)).IsTotalListChoosable ℕ 1 5 := by
  rw [isTotalListChoosable_iff]
  intro h
  obtain ⟨ω, hlists, hcol⟩ := h (fun _ ↦ {1}) (fun _ ↦ {1, 2, 3, 4, 5})
    (fun _ ↦ by decide) (fun _ ↦ by decide)
  have hv0 : ω.vertex 0 = 1 := Finset.mem_singleton.mp (hlists.1 0)
  have hv1 : ω.vertex 1 = 1 := Finset.mem_singleton.mp (hlists.1 1)
  have hdeg0 : ω.weightedDegree 0 = 1 + ω.edge.get 0 1 (by decide) := by
    rw [TotalWeighting.weightedDegree_def, hv0, EdgeLabeling.weightedDegree_eq_sum_univ,
      Fin.sum_univ_two]
    simp
  have hdeg1 : ω.weightedDegree 1 = 1 + ω.edge.get 0 1 (by decide) := by
    rw [TotalWeighting.weightedDegree_def, hv1, EdgeLabeling.weightedDegree_eq_sum_univ,
      Fin.sum_univ_two]
    have hcomm : ω.edge.get 1 0 (by decide) = ω.edge.get 0 1 (by decide) :=
      ω.edge.get_comm 0 1 _
    simp [hcomm]
  exact hcol (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1) (hdeg0.trans hdeg1.symm)

/-- Sharpness on `K₂`: `K₂` is not total-weight `(1, 5)`-choosable over `ℝ`. -/
theorem not_isTotalListChoosable_top_fin_two_one_five_real :
    ¬ (⊤ : SimpleGraph (Fin 2)).IsTotalListChoosable ℝ 1 5 :=
  mt IsTotalListChoosable.nat_of_real not_isTotalListChoosable_top_fin_two_one_five_nat

/-- Sharpness of `HasNoIsolatedEdge` for `(1, 5)`-choosability over `ℝ`: not every finite graph
is total-weight `(1, 5)`-choosable (witnessed by `K₂`). -/
theorem not_forall_isTotalListChoosable_one_five_real :
    ¬ (∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsTotalListChoosable ℝ 1 5) :=
  fun hall ↦ not_isTotalListChoosable_top_fin_two_one_five_real (hall 2 ⊤)

/-- Sharpness on `K₃`: `K₃` is not total-weight `(2, 1)`-choosable over `ℕ`. -/
theorem not_isTotalListChoosable_top_fin_three_two_one_nat :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsTotalListChoosable ℕ 2 1 := by
  rw [isTotalListChoosable_iff]
  intro h
  obtain ⟨ω, hlists, hcol⟩ := h (fun _ ↦ {1, 2}) (fun _ ↦ {1})
    (fun _ ↦ by decide) (fun _ ↦ by decide)
  have he : ∀ u v : Fin 3, ∀ hadj : (⊤ : SimpleGraph (Fin 3)).Adj u v, ω.edge.get u v hadj = 1 :=
    fun u v hadj ↦ Finset.mem_singleton.mp (hlists.2 ⟨s(u, v), hadj⟩)
  have hdeg : ∀ v : Fin 3, ω.weightedDegree v = ω.vertex v + 2 := fun v ↦ by
    rw [TotalWeighting.weightedDegree_def, EdgeLabeling.weightedDegree_eq_sum_univ,
      Fin.sum_univ_three]
    fin_cases v <;> simp [he]
  have hv : ∀ v : Fin 3, ω.vertex v = 1 ∨ ω.vertex v = 2 := fun v ↦ by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hlists.1 v
  have h01 : ω.vertex 0 ≠ ω.vertex 1 := fun eq ↦
    hcol (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1) (by rw [hdeg 0, hdeg 1, eq])
  have h02 : ω.vertex 0 ≠ ω.vertex 2 := fun eq ↦
    hcol (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 2) (by rw [hdeg 0, hdeg 2, eq])
  have h12 : ω.vertex 1 ≠ ω.vertex 2 := fun eq ↦
    hcol (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 2) (by rw [hdeg 1, hdeg 2, eq])
  rcases hv 0 with h0 | h0 <;> rcases hv 1 with h1 | h1 <;> rcases hv 2 with h2 | h2 <;> omega

/-- Sharpness on `K₃`: `K₃` is not total-weight `(2, 1)`-choosable over `ℝ`. -/
theorem not_isTotalListChoosable_top_fin_three_two_one_real :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsTotalListChoosable ℝ 2 1 :=
  mt IsTotalListChoosable.nat_of_real not_isTotalListChoosable_top_fin_three_two_one_nat

end BaseAndSharpness

/-! ### 2. Universe-Polymorphic Finite Pillars -/

section Pillars

universe u

/-- **Keusch's 1–2–3 Theorem** (R. Keusch, *A solution to the 1–2–3 conjecture*,
*J. Combin. Theory Ser. B* **166** (2024), 183–202): every finite simple graph without isolated
edges admits a vertex-coloring `3`-edge-weighting. -/
theorem keusch_one_two_three {V : Type u} [Finite V] (G : SimpleGraph V)
    (hno : G.HasNoIsolatedEdge) :
    G.HasVertexColoringWeighting 3 :=
  KeuschOneTwoThree.one_two_three_conjecture hno

/-- **Zhu's `(1, 5)`-Choosability Theorem** (X. Zhu, *Every nice graph is `(1, 5)`-choosable*,
*J. Combin. Theory Ser. B* **157** (2022), 524–551): every finite simple graph without isolated
edges is total-weight `(1, 5)`-choosable over `ℝ`. -/
theorem zhu_one_five_choosable {V : Type u} [Finite V] (G : SimpleGraph V)
    (hno : G.HasNoIsolatedEdge) :
    G.IsTotalListChoosable ℝ 1 5 :=
  ZhuOneFive.isTotalListChoosable_one_five G hno

section WongZhuProof

private def listProdDerivTerms {A : Type*} : List A → List (List A)
  | [] => []
  | b :: bs => bs :: (listProdDerivTerms bs).map (b :: ·)

private lemma length_listProdDerivTerms {A : Type*} (B : List A) :
    (listProdDerivTerms B).length = B.length := by
  induction B with
  | nil => rfl
  | cons b bs ih => simp [listProdDerivTerms, ih]

private lemma mem_listProdDerivTerms {A : Type*} {B C : List A}
    (hC : C ∈ listProdDerivTerms B) :
    C.length + 1 = B.length ∧ ∀ x ∈ C, x ∈ B := by
  induction B generalizing C with
  | nil => simp [listProdDerivTerms] at hC
  | cons b bs ih =>
    simp only [listProdDerivTerms, List.mem_cons, List.mem_map] at hC
    rcases hC with rfl | ⟨C', hC', rfl⟩
    · exact ⟨rfl, fun x hx ↦ List.mem_cons.mpr (.inr hx)⟩
    · obtain ⟨hlen, hsub⟩ := ih hC'
      refine ⟨by simp [hlen], fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact List.mem_cons.mpr (.inl rfl)
      · exact List.mem_cons.mpr (.inr (hsub x hx'))

private lemma derivation_listProd_eq_sum {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) (B : List A) (hB : ∀ b ∈ B, D b = 1) :
    D B.prod = ((listProdDerivTerms B).map List.prod).sum := by
  induction B with
  | nil => simp [listProdDerivTerms]
  | cons b bs ih =>
    have hb : D b = 1 := hB b (List.mem_cons.mpr (.inl rfl))
    have hbs : ∀ x ∈ bs, D x = 1 := fun x hx ↦ hB x (List.mem_cons.mpr (.inr hx))
    rw [List.prod_cons, D.leibniz, smul_eq_mul, smul_eq_mul, hb, mul_one, ih hbs,
      listProdDerivTerms, List.map_cons, List.sum_cons, add_comm]
    congr 1
    clear ih hb hbs hB
    induction listProdDerivTerms bs with
    | nil => simp
    | cons c cs ihc => simp [mul_add, ihc]

private def applyDerivs {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (L : List (Derivation R A A)) (x : A) : A :=
  L.foldl (fun acc D ↦ D acc) x

private lemma applyDerivs_zero {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (L : List (Derivation R A A)) :
    applyDerivs L (0 : A) = 0 := by
  induction L with
  | nil => rfl
  | cons D L' ih => simp only [applyDerivs, List.foldl_cons, map_zero]; exact ih

private lemma applyDerivs_add {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (L : List (Derivation R A A))
    (x y : A) : applyDerivs L (x + y) = applyDerivs L x + applyDerivs L y := by
  induction L generalizing x y with
  | nil => rfl
  | cons D L' ih => simp only [applyDerivs, List.foldl_cons, map_add]; exact ih _ _

private lemma applyDerivs_listSum {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (L : List (Derivation R A A))
    (xs : List A) : applyDerivs L xs.sum = (xs.map (applyDerivs L)).sum := by
  induction xs with
  | nil => simp [applyDerivs_zero]
  | cons x xs ih => simp [applyDerivs_add, ih]

private lemma applyDerivs_mul_listProd_eq_factorial {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (L : List (Derivation R A A)) (a : A) (B : List A)
    (hlen : B.length = L.length) (ha : ∀ D ∈ L, D a = 0)
    (hB : ∀ D ∈ L, ∀ b ∈ B, D b = 1) :
    applyDerivs L (a * B.prod) = L.length.factorial • a := by
  induction L generalizing B with
  | nil =>
    cases List.length_eq_zero_iff.mp hlen
    simp [applyDerivs]
  | cons D L' ih =>
    have haD : D a = 0 := ha D (List.mem_cons.mpr (.inl rfl))
    have hBD : ∀ b ∈ B, D b = 1 := hB D (List.mem_cons.mpr (.inl rfl))
    have hstep : D (a * B.prod) =
        ((listProdDerivTerms B).map (fun C ↦ a * C.prod)).sum := by
      rw [D.leibniz, smul_eq_mul, smul_eq_mul, haD, mul_zero, add_zero,
        derivation_listProd_eq_sum D B hBD]
      induction listProdDerivTerms B with
      | nil => simp
      | cons C Cs ihC => simp [mul_add, ihC]
    change applyDerivs L' (D (a * B.prod)) = (D :: L').length.factorial • a
    rw [hstep, applyDerivs_listSum]
    have hmap : ((listProdDerivTerms B).map (fun C ↦ a * C.prod)).map (applyDerivs L') =
        List.replicate B.length (L'.length.factorial • a) := by
      rw [List.map_map]
      refine List.eq_replicate_iff.mpr ⟨by simp [length_listProdDerivTerms], fun y hy ↦ ?_⟩
      simp only [List.mem_map, Function.comp_apply] at hy
      obtain ⟨C, hC, rfl⟩ := hy
      obtain ⟨hClen, hCsub⟩ := mem_listProdDerivTerms hC
      exact ih C (by simp at hlen; omega)
        (fun D' hD' ↦ ha D' (List.mem_cons.mpr (.inr hD')))
        (fun D' hD' x hx ↦ hB D' (List.mem_cons.mpr (.inr hD')) x (hCsub x hx))
    rw [hmap, List.sum_replicate, smul_smul, hlen, List.length_cons, Nat.factorial_succ]

private lemma derivation_aeval_eq_zero_of_supported {σ : Type*}
    (D : Derivation ℤ (MvPolynomial σ ℤ) (MvPolynomial σ ℤ))
    (f : σ → MvPolynomial σ ℤ) {s : Set σ} {p : MvPolynomial σ ℤ}
    (hp : p ∈ MvPolynomial.supported ℤ s) (hf : ∀ z ∈ s, D (f z) = 0) :
    D (MvPolynomial.aeval f p) = 0 := by
  let K : Subalgebra ℤ (MvPolynomial σ ℤ) :=
    { carrier := {q | D (MvPolynomial.aeval f q) = 0}
      mul_mem' := fun {a b} ha hb ↦ by
        change D (MvPolynomial.aeval f (a * b)) = 0
        rw [map_mul, D.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
      one_mem' := by change D (MvPolynomial.aeval f 1) = 0; simp
      add_mem' := fun {a b} ha hb ↦ by
        change D (MvPolynomial.aeval f (a + b)) = 0
        rw [map_add, map_add, ha, hb, add_zero]
      zero_mem' := by change D (MvPolynomial.aeval f 0) = 0; simp
      algebraMap_mem' := fun r ↦ by
        change D (MvPolynomial.aeval f (algebraMap ℤ _ r)) = 0
        simp }
  have hle : MvPolynomial.supported ℤ s ≤ K := by
    rw [MvPolynomial.supported_eq_adjoin_X]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨z, hz, rfl⟩
    change D (MvPolynomial.aeval f (MvPolynomial.X z)) = 0
    simpa using hf z hz
  exact hle hp

private lemma algHom_eq_of_supported {σ : Type*}
    (φ ψ : MvPolynomial σ ℤ →ₐ[ℤ] MvPolynomial σ ℤ) {s : Set σ} {p : MvPolynomial σ ℤ}
    (hp : p ∈ MvPolynomial.supported ℤ s)
    (heq : ∀ z ∈ s, φ (MvPolynomial.X z) = ψ (MvPolynomial.X z)) :
    φ p = ψ p := by
  have hle : MvPolynomial.supported ℤ s ≤ φ.equalizer ψ := by
    rw [MvPolynomial.supported_eq_adjoin_X]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨z, hz, rfl⟩
    exact heq z hz
  exact hle hp

private lemma coeff_aeval_zero_off {σ : Type*} (Z₀ : Set σ) [DecidablePred (· ∈ Z₀)]
    (p : MvPolynomial σ ℤ) (m₀ : σ →₀ ℕ) (hm₀ : ∀ z ∈ Z₀, m₀ z = 0) :
    (MvPolynomial.aeval (fun z ↦ if z ∈ Z₀ then (0 : MvPolynomial σ ℤ) else MvPolynomial.X z)
      p).coeff m₀ = p.coeff m₀ := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial d a =>
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
    by_cases hex : ∃ z ∈ d.support, z ∈ Z₀
    · obtain ⟨z, hzd, hzZ⟩ := hex
      have hdz : d z ≠ 0 := Finsupp.mem_support_iff.mp hzd
      have hprod0 : (d.prod fun i k ↦
          (if i ∈ Z₀ then (0 : MvPolynomial σ ℤ) else MvPolynomial.X i) ^ k) = 0 := by
        rw [Finsupp.prod]
        refine Finset.prod_eq_zero hzd ?_
        rw [ite_eq_left hzZ, zero_pow hdz]
      have hne : m₀ ≠ d := fun heq ↦ hdz (heq ▸ hm₀ z hzZ)
      rw [hprod0, mul_zero]
      simp [MvPolynomial.coeff_monomial, hne]
    · push Not at hex
      have hprod : (d.prod fun i k ↦
          (if i ∈ Z₀ then (0 : MvPolynomial σ ℤ) else MvPolynomial.X i) ^ k) =
          d.prod fun i k ↦ (MvPolynomial.X i : MvPolynomial σ ℤ) ^ k := by
        refine Finsupp.prod_congr fun z hzd ↦ ?_
        rw [ite_eq_right (hex z hzd)]
      rw [hprod, ← MvPolynomial.monomial_eq]

private def stageEdges {n : ℕ} (G : SimpleGraph (Fin n))
    [Fintype G.edgeSet] (r : ℕ) : Finset G.edgeSet :=
  Finset.univ.filter fun e ↦ ∀ z ∈ e.val, z.val < r

private def stagePairs {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : ℕ) :
    Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ p.1 < p.2 ∧ p.2.val < r ∧ G.Adj p.1 p.2

private noncomputable def stageSum {n : ℕ} (G : SimpleGraph (Fin n))
    [Fintype G.edgeSet] (r : ℕ) (w : Fin n) : MvPolynomial (Fin n ⊕ G.edgeSet) ℤ :=
  MvPolynomial.X (Sum.inl w) +
    ∑ e ∈ (stageEdges G r).filter (fun e ↦ w ∈ e.val), MvPolynomial.X (Sum.inr e)

private noncomputable def stagePoly {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [Fintype G.edgeSet] (r : ℕ) : MvPolynomial (Fin n ⊕ G.edgeSet) ℤ :=
  ∏ p ∈ stagePairs G r, (stageSum G r p.2 - stageSum G r p.1)

private def isStageVar {n : ℕ} (G : SimpleGraph (Fin n))
    [Fintype G.edgeSet] (r : ℕ) : Fin n ⊕ G.edgeSet → Prop
  | Sum.inl w => w.val < r
  | Sum.inr e => e ∈ stageEdges G r

private lemma stageSum_mem_supported {n : ℕ} (G : SimpleGraph (Fin n))
    [Fintype G.edgeSet] (r : ℕ) {w : Fin n} (hw : w.val < r) :
    stageSum G r w ∈ MvPolynomial.supported ℤ {z | isStageVar G r z} := by
  refine Subalgebra.add_mem _ (MvPolynomial.X_mem_supported.mpr hw) (Subalgebra.sum_mem _ ?_)
  intro e he
  exact MvPolynomial.X_mem_supported.mpr (Finset.mem_filter.mp he).1

private lemma stagePoly_mem_supported {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [Fintype G.edgeSet] (r : ℕ) :
    stagePoly G r ∈ MvPolynomial.supported ℤ {z | isStageVar G r z} := by
  refine Subalgebra.prod_mem _ fun p hp ↦ ?_
  obtain ⟨hp12, hp2r, -⟩ := (Finset.mem_filter.mp hp).2
  exact Subalgebra.sub_mem _ (stageSum_mem_supported G r hp2r)
    (stageSum_mem_supported G r (lt_trans hp12 hp2r))

private def backNbrs {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (r : ℕ) (hr : r < n) : Finset (Fin n) :=
  Finset.univ.filter fun u ↦ u.val < r ∧ G.Adj u ⟨r, hr⟩

private lemma mem_backNbrs {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {r : ℕ} {hr : r < n} {u : Fin n} (hu : u ∈ backNbrs G r hr) :
    u.val < r ∧ G.Adj u ⟨r, hr⟩ :=
  (Finset.mem_filter.mp hu).2

private def mkBackEdge {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℕ) (hr : r < n)
    (u : Fin n) (hadj : G.Adj u ⟨r, hr⟩) : G.edgeSet :=
  ⟨s(u, ⟨r, hr⟩), hadj⟩

private lemma mkBackEdge_inj {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℕ) (hr : r < n)
    {u₁ u₂ : Fin n} (hu₁ : u₁.val < r) (hadj₁ : G.Adj u₁ ⟨r, hr⟩)
    (hadj₂ : G.Adj u₂ ⟨r, hr⟩)
    (heq : mkBackEdge G r hr u₁ hadj₁ = mkBackEdge G r hr u₂ hadj₂) : u₁ = u₂ := by
  have hs : s(u₁, (⟨r, hr⟩ : Fin n)) = s(u₂, ⟨r, hr⟩) := congrArg Subtype.val heq
  rcases Sym2.eq_iff.mp hs with ⟨rfl, -⟩ | ⟨h1, -⟩
  · rfl
  · exfalso; have : u₁.val = r := congrArg Fin.val h1; omega

private lemma mkBackEdge_notMem_stageEdges {n : ℕ} (G : SimpleGraph (Fin n))
    [Fintype G.edgeSet] (r : ℕ) (hr : r < n) (u : Fin n) (hadj : G.Adj u ⟨r, hr⟩) :
    mkBackEdge G r hr u hadj ∉ stageEdges G r := by
  intro hm
  have hlt := (Finset.mem_filter.mp hm).2 ⟨r, hr⟩ (Sym2.mem_mk_right u ⟨r, hr⟩)
  exact Nat.lt_irrefl r hlt

private lemma stageEdges_succ_partition {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [Fintype G.edgeSet] (r : ℕ) (hr : r < n) (e : G.edgeSet) :
    e ∈ stageEdges G (r + 1) ↔
      e ∈ stageEdges G r ∨ ∃ u ∈ backNbrs G r hr, ∃ hadj, e = mkBackEdge G r hr u hadj := by
  constructor
  · intro he
    have hall := (Finset.mem_filter.mp he).2
    rcases e with ⟨ed, hed⟩
    induction ed using Sym2.inductionOn with
    | _ a b =>
      have ha : a.val < r + 1 := hall a (Sym2.mem_mk_left a b)
      have hb : b.val < r + 1 := hall b (Sym2.mem_mk_right a b)
      have hab : G.Adj a b := hed
      have hne : a ≠ b := G.ne_of_adj hab
      by_cases har : a = ⟨r, hr⟩
      · subst har
        have hblt : b.val < r := by
          have : b.val ≠ r := fun h ↦ hne (Fin.ext h.symm)
          omega
        refine .inr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hblt, hab.symm⟩, hab.symm, ?_⟩
        exact Subtype.ext Sym2.eq_swap
      · by_cases hbr : b = ⟨r, hr⟩
        · subst hbr
          have halt : a.val < r := by
            have : a.val ≠ r := fun h ↦ har (Fin.ext h)
            omega
          exact .inr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, halt, hab⟩, hab, rfl⟩
        · refine .inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hz ↦ ?_⟩)
          rcases Sym2.mem_iff.mp hz with rfl | rfl
          · have : z.val ≠ r := fun h ↦ har (Fin.ext h); omega
          · have : z.val ≠ r := fun h ↦ hbr (Fin.ext h); omega
  · rintro (he | ⟨u, hu, hadj, rfl⟩)
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ e, fun z hz ↦ ?_⟩
      have hlt := (Finset.mem_filter.mp he).2 z hz; omega
    · obtain ⟨hut, -⟩ := mem_backNbrs hu
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hz ↦ ?_⟩
      rcases Sym2.mem_iff.mp hz with hzu | hzr
      · subst hzu; omega
      · have : z.val = r := congrArg Fin.val hzr; omega

private noncomputable def stageShift {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (r : ℕ) (hr : r < n) :
    MvPolynomial (Fin n ⊕ G.edgeSet) ℤ →ₐ[ℤ] MvPolynomial (Fin n ⊕ G.edgeSet) ℤ :=
  MvPolynomial.aeval fun z ↦ match z with
    | Sum.inl u =>
      if h : u.val < r ∧ G.Adj u ⟨r, hr⟩ then
        MvPolynomial.X (Sum.inl u) + MvPolynomial.X (Sum.inr (mkBackEdge G r hr u h.2))
      else MvPolynomial.X (Sum.inl u)
    | Sum.inr e => MvPolynomial.X (Sum.inr e)

private lemma stageShift_stageSum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [Fintype G.edgeSet] (r : ℕ) (hr : r < n) {w : Fin n} (hw : w.val < r) :
    stageShift G r hr (stageSum G r w) = stageSum G (r + 1) w := by
  have hmap : stageShift G r hr (stageSum G r w) =
      (if h : w.val < r ∧ G.Adj w ⟨r, hr⟩ then
        MvPolynomial.X (Sum.inl w) + MvPolynomial.X (Sum.inr (mkBackEdge G r hr w h.2))
      else MvPolynomial.X (Sum.inl w)) +
      ∑ e ∈ (stageEdges G r).filter (fun e ↦ w ∈ e.val), MvPolynomial.X (Sum.inr e) := by
    simp [stageSum, stageShift, map_add, map_sum]
  rw [hmap, stageSum]
  by_cases hadj : G.Adj w ⟨r, hr⟩
  · rw [dite_eq_left ⟨hw, hadj⟩, add_assoc]
    congr 1
    let ew := mkBackEdge G r hr w hadj
    have hnotin : ew ∉ (stageEdges G r).filter (fun e ↦ w ∈ e.val) := fun hm ↦
      mkBackEdge_notMem_stageEdges G r hr w hadj (Finset.mem_filter.mp hm).1
    have hfilt : (stageEdges G (r + 1)).filter (fun e ↦ w ∈ e.val) =
        insert ew ((stageEdges G r).filter (fun e ↦ w ∈ e.val)) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_insert, stageEdges_succ_partition G r hr]
      constructor
      · rintro ⟨he | ⟨u, hu, huadj, rfl⟩, hwe⟩
        · exact .inr ⟨he, hwe⟩
        · rcases Sym2.mem_iff.mp hwe with rfl | hwr
          · exact .inl rfl
          · exfalso; have : w.val = r := congrArg Fin.val hwr; omega
      · rintro (rfl | ⟨he, hwe⟩)
        · exact ⟨.inr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw, hadj⟩, hadj, rfl⟩,
            Sym2.mem_mk_left w ⟨r, hr⟩⟩
        · exact ⟨.inl he, hwe⟩
    rw [hfilt, Finset.sum_insert hnotin]
  · rw [dite_eq_right (fun h ↦ hadj h.2)]
    congr 1
    have hfilt : (stageEdges G (r + 1)).filter (fun e ↦ w ∈ e.val) =
        (stageEdges G r).filter (fun e ↦ w ∈ e.val) := by
      ext e
      simp only [Finset.mem_filter, stageEdges_succ_partition G r hr]
      refine ⟨?_, fun ⟨he, hwe⟩ ↦ ⟨.inl he, hwe⟩⟩
      rintro ⟨he | ⟨u, -, huadj, rfl⟩, hwe⟩
      · exact ⟨he, hwe⟩
      · exfalso
        rcases Sym2.mem_iff.mp hwe with rfl | hwr
        · exact hadj huadj
        · have : w.val = r := congrArg Fin.val hwr; omega
    rw [hfilt]

private lemma stageSum_succ_self {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [Fintype G.edgeSet] (r : ℕ) (hr : r < n) :
    stageSum G (r + 1) ⟨r, hr⟩ =
      MvPolynomial.X (Sum.inl ⟨r, hr⟩) +
        ∑ u ∈ (backNbrs G r hr).attach,
          MvPolynomial.X (Sum.inr (mkBackEdge G r hr u.val (mem_backNbrs u.property).2)) := by
  rw [stageSum]
  congr 1
  symm
  refine Finset.sum_bij
    (fun u _ ↦ mkBackEdge G r hr u.val (mem_backNbrs u.property).2)
    (fun u _ ↦ Finset.mem_filter.mpr
      ⟨(stageEdges_succ_partition G r hr _).mpr
        (.inr ⟨u.val, u.property, (mem_backNbrs u.property).2, rfl⟩),
       Sym2.mem_mk_right u.val ⟨r, hr⟩⟩)
    (fun u₁ _ u₂ _ heq ↦ Subtype.ext <|
      mkBackEdge_inj G r hr (mem_backNbrs u₁.property).1 _ _ heq)
    (fun e he ↦ ?_)
    (fun _ _ ↦ rfl)
  obtain ⟨he_st, hre⟩ := Finset.mem_filter.mp he
  rcases (stageEdges_succ_partition G r hr e).mp he_st with he_old | ⟨u, hu, hadj, rfl⟩
  · exfalso
    have hlt := (Finset.mem_filter.mp he_old).2 ⟨r, hr⟩ hre
    exact Nat.lt_irrefl r hlt
  · exact ⟨⟨u, hu⟩, Finset.mem_attach _ _, rfl⟩

private def backPairEmb {n : ℕ} (r : ℕ) (hr : r < n) : Fin n ↪ Fin n × Fin n :=
  ⟨fun u ↦ (u, ⟨r, hr⟩), fun _ _ h ↦ (Prod.mk.inj h).1⟩

private lemma stagePairs_succ_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (r : ℕ) (hr : r < n) :
    stagePairs G (r + 1) =
      stagePairs G r ∪ (backNbrs G r hr).map (backPairEmb r hr) := by
  ext ⟨a, b⟩
  simp only [stagePairs, backNbrs, backPairEmb, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union, Finset.mem_map]
  constructor
  · rintro ⟨hab, hbr, hadj⟩
    by_cases hblt : b.val < r
    · exact .inl ⟨hab, hblt, hadj⟩
    · have hbeq : b = ⟨r, hr⟩ := Fin.ext (Nat.eq_of_lt_succ_of_not_lt hbr hblt)
      subst hbeq
      have halt : a.val < r := hab
      exact .inr ⟨a, ⟨halt, hadj⟩, rfl⟩
  · rintro (⟨hab, hblt, hadj⟩ | ⟨u, ⟨hu, hadj⟩, heq⟩)
    · exact ⟨hab, Nat.lt_succ_of_lt hblt, hadj⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨hu, Nat.lt_succ_self r, hadj⟩

private lemma stagePairs_disjoint_map {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (r : ℕ) (hr : r < n) :
    Disjoint (stagePairs G r) ((backNbrs G r hr).map (backPairEmb r hr)) := by
  refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
  obtain ⟨-, hlt, -⟩ := (Finset.mem_filter.mp hp₁).2
  obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp hp₂
  exact Nat.lt_irrefl r hlt

private lemma stagePoly_succ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [Fintype G.edgeSet] (r : ℕ) (hr : r < n) :
    stagePoly G (r + 1) =
      stageShift G r hr (stagePoly G r) *
        ∏ u ∈ backNbrs G r hr,
          (stageSum G (r + 1) ⟨r, hr⟩ - stageShift G r hr (stageSum G r u)) := by
  rw [stagePoly, stagePairs_succ_eq G r hr,
    Finset.prod_union (stagePairs_disjoint_map G r hr), Finset.prod_map]
  congr 1
  · rw [stagePoly, map_prod]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    obtain ⟨hp12, hp2r, -⟩ := (Finset.mem_filter.mp hp).2
    rw [map_sub, stageShift_stageSum G r hr hp2r, stageShift_stageSum G r hr (lt_trans hp12 hp2r)]
  · refine Finset.prod_congr rfl fun u hu ↦ ?_
    obtain ⟨hult, -⟩ := mem_backNbrs hu
    rw [stageShift_stageSum G r hr hult]
    rfl

private noncomputable def backDeriv {n : ℕ} (G : SimpleGraph (Fin n))
    (r : ℕ) (hr : r < n) (u : Fin n) (hadj : G.Adj u ⟨r, hr⟩) :
    Derivation ℤ (MvPolynomial (Fin n ⊕ G.edgeSet) ℤ) (MvPolynomial (Fin n ⊕ G.edgeSet) ℤ) :=
  MvPolynomial.pderiv (Sum.inr (mkBackEdge G r hr u hadj)) - MvPolynomial.pderiv (Sum.inl u)

private lemma backDeriv_stageShift_eq_zero {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [Fintype G.edgeSet] (r : ℕ) (hr : r < n) (u : Fin n) (hadj : G.Adj u ⟨r, hr⟩)
    {p : MvPolynomial (Fin n ⊕ G.edgeSet) ℤ}
    (hp : p ∈ MvPolynomial.supported ℤ {z | isStageVar G r z}) :
    backDeriv G r hr u hadj (stageShift G r hr p) = 0 := by
  refine derivation_aeval_eq_zero_of_supported _ _ hp ?_
  rintro (w | e) hz
  · have hwr : w.val < r := hz
    dsimp only [backDeriv, sub_apply]
    by_cases hwadj : w.val < r ∧ G.Adj w ⟨r, hr⟩
    · rw [dite_eq_left hwadj]
      by_cases hwu : w = u
      · subst hwu
        simp
      · have he_ne : mkBackEdge G r hr w hwadj.2 ≠ mkBackEdge G r hr u hadj := fun h ↦
          hwu (mkBackEdge_inj G r hr hwr hwadj.2 hadj h)
        have h1 : (Sum.inl w : Fin n ⊕ G.edgeSet) ≠ Sum.inl u := fun h ↦ hwu (Sum.inl.inj h)
        have h2 : (Sum.inr (mkBackEdge G r hr w hwadj.2) : Fin n ⊕ G.edgeSet) ≠
            Sum.inr (mkBackEdge G r hr u hadj) := fun h ↦ he_ne (Sum.inr.inj h)
        simp [MvPolynomial.pderiv_X_of_ne h1, MvPolynomial.pderiv_X_of_ne h2]
    · rw [dite_eq_right hwadj]
      have hwu : w ≠ u := by rintro rfl; exact hwadj ⟨hwr, hadj⟩
      have h1 : (Sum.inl w : Fin n ⊕ G.edgeSet) ≠ Sum.inl u := fun h ↦ hwu (Sum.inl.inj h)
      simp [MvPolynomial.pderiv_X_of_ne h1]
  · have he : e ∈ stageEdges G r := hz
    have he_ne : e ≠ mkBackEdge G r hr u hadj := fun h ↦
      mkBackEdge_notMem_stageEdges G r hr u hadj (h ▸ he)
    have h2 : (Sum.inr e : Fin n ⊕ G.edgeSet) ≠ Sum.inr (mkBackEdge G r hr u hadj) :=
      fun h ↦ he_ne (Sum.inr.inj h)
    dsimp only [backDeriv, sub_apply]
    simp [MvPolynomial.pderiv_X_of_ne h2]

private lemma backDeriv_stageSum_succ_self {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [Fintype G.edgeSet] (r : ℕ) (hr : r < n) {u : Fin n} (hu : u ∈ backNbrs G r hr) :
    backDeriv G r hr u (mem_backNbrs hu).2 (stageSum G (r + 1) ⟨r, hr⟩) = 1 := by
  obtain ⟨hult, hadj⟩ := mem_backNbrs hu
  have huv : (⟨r, hr⟩ : Fin n) ≠ u := fun h ↦ by
    have : r = u.val := congrArg Fin.val h; omega
  rw [stageSum_succ_self G r hr, backDeriv, map_add, sub_apply, sub_apply, map_sum, map_sum]
  have hX1 : MvPolynomial.pderiv (R := ℤ) (Sum.inr (mkBackEdge G r hr u hadj))
      (MvPolynomial.X (Sum.inl (⟨r, hr⟩ : Fin n) : Fin n ⊕ G.edgeSet)) = 0 := by simp
  have hX2 : MvPolynomial.pderiv (R := ℤ) (Sum.inl u : Fin n ⊕ G.edgeSet)
      (MvPolynomial.X (Sum.inl (⟨r, hr⟩ : Fin n) : Fin n ⊕ G.edgeSet)) = 0 :=
    MvPolynomial.pderiv_X_of_ne (fun h ↦ huv (Sum.inl.inj h))
  have hS2 : ∑ x ∈ (backNbrs G r hr).attach,
      MvPolynomial.pderiv (R := ℤ) (Sum.inl u)
        (MvPolynomial.X (Sum.inr (mkBackEdge G r hr x.val (mem_backNbrs x.property).2))) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ by simp
  have hS1 : ∑ x ∈ (backNbrs G r hr).attach,
      MvPolynomial.pderiv (R := ℤ) (Sum.inr (mkBackEdge G r hr u hadj) : Fin n ⊕ G.edgeSet)
        (MvPolynomial.X (Sum.inr (mkBackEdge G r hr x.val (mem_backNbrs x.property).2))) = 1 := by
    rw [Finset.sum_eq_single (⟨u, hu⟩ : {x // x ∈ backNbrs G r hr})]
    · simp
    · intro x _ hxu
      have hxne : x.val ≠ u := fun h ↦ hxu (Subtype.ext h)
      have he_ne : mkBackEdge G r hr x.val (mem_backNbrs x.property).2 ≠
          mkBackEdge G r hr u hadj := fun h ↦
        hxne (mkBackEdge_inj G r hr (mem_backNbrs x.property).1 _ _ h)
      exact MvPolynomial.pderiv_X_of_ne (fun h ↦ he_ne (Sum.inr.inj h))
    · intro hnot; exact absurd (Finset.mem_attach _ ⟨u, hu⟩) hnot
  rw [hX1, hX2, hS1, hS2]
  ring

private noncomputable def swapStageVar {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (r : ℕ) (hr : r < n) : Fin n ⊕ G.edgeSet → Fin n ⊕ G.edgeSet
  | Sum.inl u =>
    if h : u.val < r ∧ G.Adj u ⟨r, hr⟩ then Sum.inr (mkBackEdge G r hr u h.2) else Sum.inl u
  | Sum.inr e =>
    if h : ∃ u : Fin n, u.val < r ∧ s(u, ⟨r, hr⟩) = e.val then
      Sum.inl (Classical.choose h)
    else Sum.inr e

private lemma swapStageVar_involutive {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (r : ℕ) (hr : r < n) : Function.Involutive (swapStageVar G r hr) := by
  rintro (u | e)
  · dsimp only [swapStageVar]
    by_cases h : u.val < r ∧ G.Adj u ⟨r, hr⟩
    · rw [dite_eq_left h]
      dsimp only [swapStageVar]
      have hex : ∃ u' : Fin n, u'.val < r ∧ s(u', ⟨r, hr⟩) = (mkBackEdge G r hr u h.2).val :=
        ⟨u, h.1, rfl⟩
      rw [dite_eq_left hex]
      congr 1
      obtain ⟨hu', heq⟩ := Classical.choose_spec hex
      rcases Sym2.eq_iff.mp heq with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact h1
      · exfalso; have : (Classical.choose hex).val = r := congrArg Fin.val h1; omega
    · rw [dite_eq_right h]
      dsimp only [swapStageVar]
      rw [dite_eq_right h]
  · dsimp only [swapStageVar]
    by_cases hex : ∃ u : Fin n, u.val < r ∧ s(u, ⟨r, hr⟩) = e.val
    · rw [dite_eq_left hex]
      obtain ⟨hu_lt, hu_eq⟩ := Classical.choose_spec hex
      have hadj : G.Adj (Classical.choose hex) ⟨r, hr⟩ := by
        have hm := e.property
        rw [← hu_eq] at hm
        exact hm
      dsimp only [swapStageVar]
      rw [dite_eq_left ⟨hu_lt, hadj⟩]
      exact congrArg Sum.inr (Subtype.ext hu_eq)
    · rw [dite_eq_right hex]
      dsimp only [swapStageVar]
      rw [dite_eq_right hex]

private lemma swapStageVar_inr_mkBackEdge {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (r : ℕ) (hr : r < n) {u : Fin n} (hult : u.val < r) (hadj : G.Adj u ⟨r, hr⟩) :
    swapStageVar G r hr (Sum.inr (mkBackEdge G r hr u hadj)) = Sum.inl u := by
  have h1 : swapStageVar G r hr (Sum.inl u) = Sum.inr (mkBackEdge G r hr u hadj) := by
    simp [swapStageVar, hult, hadj]
  simpa [h1] using swapStageVar_involutive G r hr (Sum.inl u)

private def IsValidStageIndex {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [Fintype G.edgeSet] (r : ℕ) (m : (Fin n ⊕ G.edgeSet) →₀ ℕ) : Prop :=
  (∀ w : Fin n, if w.val < r then m (Sum.inl w) ≤ 1 else m (Sum.inl w) = 0) ∧
    (∀ e : G.edgeSet, if e ∈ stageEdges G r then m (Sum.inr e) ≤ 2 else m (Sum.inr e) = 0) ∧
    m.degree = (stagePairs G r).card

private lemma stageShift_coeff_swap {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [Fintype G.edgeSet] (r : ℕ) (hr : r < n) {m : (Fin n ⊕ G.edgeSet) →₀ ℕ}
    (hm : IsValidStageIndex G r m) :
    (stageShift G r hr (stagePoly G r)).coeff
      (Finsupp.mapDomain (swapStageVar G r hr) m) = (stagePoly G r).coeff m := by
  classical
  let Z₀ : Set (Fin n ⊕ G.edgeSet) := {z | ∃ u ∈ backNbrs G r hr, z = Sum.inl u}
  let ψ : MvPolynomial (Fin n ⊕ G.edgeSet) ℤ →ₐ[ℤ] MvPolynomial (Fin n ⊕ G.edgeSet) ℤ :=
    MvPolynomial.aeval fun z ↦
      if z ∈ Z₀ then (0 : MvPolynomial (Fin n ⊕ G.edgeSet) ℤ) else MvPolynomial.X z
  let m₀ := Finsupp.mapDomain (swapStageVar G r hr) m
  have hinj : Function.Injective (swapStageVar G r hr) :=
    (swapStageVar_involutive G r hr).injective
  have hm₀_Z : ∀ z ∈ Z₀, m₀ z = 0 := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨hult, hadj⟩ := mem_backNbrs hu
    have hinv := swapStageVar_inr_mkBackEdge G r hr hult hadj
    have hne := mkBackEdge_notMem_stageEdges G r hr u hadj
    have hm_edge : m (Sum.inr (mkBackEdge G r hr u hadj)) = 0 := by
      have h2 := hm.2.1 (mkBackEdge G r hr u hadj)
      rwa [ite_eq_right hne] at h2
    dsimp only [m₀]
    rw [← hinv, Finsupp.mapDomain_apply_of_injective hinj, hm_edge]
  rw [← coeff_aeval_zero_off Z₀ (stageShift G r hr (stagePoly G r)) m₀ hm₀_Z]
  have hcomp : ψ (stageShift G r hr (stagePoly G r)) =
      MvPolynomial.rename (swapStageVar G r hr) (stagePoly G r) := by
    change (ψ.comp (stageShift G r hr)) (stagePoly G r) =
      (MvPolynomial.rename (swapStageVar G r hr)) (stagePoly G r)
    refine algHom_eq_of_supported _ _ (stagePoly_mem_supported G r) ?_
    rintro (w | e) hz
    · have hwr : w.val < r := hz
      simp only [AlgHom.comp_apply, stageShift, MvPolynomial.aeval_X, MvPolynomial.rename_X]
      by_cases hadj : G.Adj w ⟨r, hr⟩
      · have hw_mem : w ∈ backNbrs G r hr :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwr, hadj⟩
        have hz_in : (Sum.inl w : Fin n ⊕ G.edgeSet) ∈ Z₀ := ⟨w, hw_mem, rfl⟩
        have hz_out : (Sum.inr (mkBackEdge G r hr w hadj) : Fin n ⊕ G.edgeSet) ∉ Z₀ := by
          rintro ⟨u, -, h⟩; cases h
        rw [dite_eq_left ⟨hwr, hadj⟩, map_add]
        dsimp only [ψ, swapStageVar]
        rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X, ite_eq_left hz_in, ite_eq_right hz_out,
          dite_eq_left ⟨hwr, hadj⟩, zero_add]
      · have hz_out : (Sum.inl w : Fin n ⊕ G.edgeSet) ∉ Z₀ := by
          rintro ⟨u, hu, h⟩
          cases Sum.inl.inj h
          exact hadj (mem_backNbrs hu).2
        rw [dite_eq_right (fun h ↦ hadj h.2)]
        dsimp only [ψ, swapStageVar]
        rw [MvPolynomial.aeval_X, ite_eq_right hz_out, dite_eq_right (fun h ↦ hadj h.2)]
    · have he : e ∈ stageEdges G r := hz
      have hno_u : ¬ ∃ u : Fin n, u.val < r ∧ s(u, ⟨r, hr⟩) = e.val := by
        rintro ⟨u, -, hueq⟩
        have hlt := (Finset.mem_filter.mp he).2 ⟨r, hr⟩ (hueq ▸ Sym2.mem_mk_right u ⟨r, hr⟩)
        exact Nat.lt_irrefl r hlt
      have hz_out : (Sum.inr e : Fin n ⊕ G.edgeSet) ∉ Z₀ := by
        rintro ⟨u, -, h⟩; cases h
      simp only [AlgHom.comp_apply, stageShift, MvPolynomial.aeval_X, MvPolynomial.rename_X]
      dsimp only [ψ, swapStageVar]
      rw [MvPolynomial.aeval_X, ite_eq_right hz_out, dite_eq_right hno_u]
  rw [hcomp, MvPolynomial.coeff_rename_mapDomain _ hinj]

private lemma peel_pair_derivs {σ : Type*}
    (L : List (σ × σ))
    (hdisj : L.Pairwise fun p q ↦ p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2)
    (hne : ∀ p ∈ L, p.1 ≠ p.2)
    (P : MvPolynomial σ ℤ) (μ : σ →₀ ℕ)
    (hcoeff : (applyDerivs (L.map fun p ↦ MvPolynomial.pderiv p.2 - MvPolynomial.pderiv p.1)
      P).coeff μ ≠ 0) :
    ∃ μ' : σ →₀ ℕ,
      P.coeff μ' ≠ 0 ∧
      μ'.degree = μ.degree + L.length ∧
      (∀ p ∈ L, μ' p.1 ≤ μ p.1 + 1 ∧ μ' p.2 ≤ μ p.2 + 1) ∧
      (∀ z : σ, (∀ p ∈ L, z ≠ p.1 ∧ z ≠ p.2) → μ' z = μ z) := by
  classical
  induction L generalizing P with
  | nil =>
    exact ⟨μ, hcoeff, by simp, fun _ hp ↦ False.elim (List.not_mem_nil hp), fun _ _ ↦ rfl⟩
  | cons p L' ih =>
    obtain ⟨hpL', hdisj'⟩ := List.pairwise_cons.mp hdisj
    have hp12 : p.1 ≠ p.2 := hne p (List.mem_cons.mpr (.inl rfl))
    let Dp : Derivation ℤ (MvPolynomial σ ℤ) (MvPolynomial σ ℤ) :=
      MvPolynomial.pderiv p.2 - MvPolynomial.pderiv p.1
    obtain ⟨μ₁, hμ₁_ne, hμ₁_deg, hμ₁_in, hμ₁_out⟩ := ih hdisj'
      (fun q hq ↦ hne q (List.mem_cons.mpr (.inr hq))) (Dp P) hcoeff
    have hp1_eq : μ₁ p.1 = μ p.1 := hμ₁_out p.1 fun q hq ↦ ⟨(hpL' q hq).1, (hpL' q hq).2.1⟩
    have hp2_eq : μ₁ p.2 = μ p.2 := hμ₁_out p.2 fun q hq ↦ ⟨(hpL' q hq).2.2.1, (hpL' q hq).2.2.2⟩
    have hsub_ne : (MvPolynomial.pderiv p.2 P).coeff μ₁ -
        (MvPolynomial.pderiv p.1 P).coeff μ₁ ≠ 0 := by
      simpa [Dp, sub_apply] using hμ₁_ne
    have hor : P.coeff (μ₁ + Finsupp.single p.2 1) ≠ 0 ∨
        P.coeff (μ₁ + Finsupp.single p.1 1) ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hsub_ne
      rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv, hboth.1, hboth.2,
        zero_mul, zero_mul, sub_self]
    rcases hor with hc2 | hc1
    · refine ⟨μ₁ + Finsupp.single p.2 1, hc2, ?_, ?_, ?_⟩
      · rw [map_add, Finsupp.degree_single, hμ₁_deg, List.length_cons]; omega
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · simp [hp1_eq, hp2_eq, hp12.symm]
        · obtain ⟨-, -, h3, h4⟩ := hpL' q hq'
          rw [add_apply, add_apply, Finsupp.single_eq_of_ne h3.symm,
            Finsupp.single_eq_of_ne h4.symm, add_zero, add_zero]
          exact hμ₁_in q hq'
      · intro z hz
        have hz2 : z ≠ p.2 := (hz p (List.mem_cons.mpr (.inl rfl))).2
        rw [add_apply, Finsupp.single_eq_of_ne hz2, add_zero]
        exact hμ₁_out z fun q hq ↦ hz q (List.mem_cons.mpr (.inr hq))
    · refine ⟨μ₁ + Finsupp.single p.1 1, hc1, ?_, ?_, ?_⟩
      · rw [map_add, Finsupp.degree_single, hμ₁_deg, List.length_cons]; omega
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · simp [hp1_eq, hp2_eq, hp12]
        · obtain ⟨h1, h2, -, -⟩ := hpL' q hq'
          rw [add_apply, add_apply, Finsupp.single_eq_of_ne h1.symm,
            Finsupp.single_eq_of_ne h2.symm, add_zero, add_zero]
          exact hμ₁_in q hq'
      · intro z hz
        have hz1 : z ≠ p.1 := (hz p (List.mem_cons.mpr (.inl rfl))).1
        rw [add_apply, Finsupp.single_eq_of_ne hz1, add_zero]
        exact hμ₁_out z fun q hq ↦ hz q (List.mem_cons.mpr (.inr hq))

private lemma exists_validStageIndex_succ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [Fintype G.edgeSet] (r : ℕ) (hr : r < n) {m : (Fin n ⊕ G.edgeSet) →₀ ℕ}
    (hm : IsValidStageIndex G r m) (hm_ne : (stagePoly G r).coeff m ≠ 0) :
    ∃ m' : (Fin n ⊕ G.edgeSet) →₀ ℕ,
      IsValidStageIndex G (r + 1) m' ∧ (stagePoly G (r + 1)).coeff m' ≠ 0 := by
  classical
  let σ := Fin n ⊕ G.edgeSet
  let Lu : List {u : Fin n // u ∈ backNbrs G r hr} := (backNbrs G r hr).attach.toList
  have hnd : Lu.Nodup := Finset.nodup_toList _
  let factor (u : {u : Fin n // u ∈ backNbrs G r hr}) : MvPolynomial σ ℤ :=
    stageSum G (r + 1) ⟨r, hr⟩ - stageShift G r hr (stageSum G r u.val)
  have hprod_eq : ∏ u ∈ backNbrs G r hr,
      (stageSum G (r + 1) ⟨r, hr⟩ - stageShift G r hr (stageSum G r u)) =
      (Lu.map factor).prod := by
    rw [← Finset.prod_attach (backNbrs G r hr)]
    change ((backNbrs G r hr).attach.val.map factor).prod = (Lu.map factor).prod
    rw [← Finset.coe_toList, Multiset.map_coe, Multiset.prod_coe]
  let Lp : List (σ × σ) := Lu.map fun u ↦
    (Sum.inl u.val, Sum.inr (mkBackEdge G r hr u.val (mem_backNbrs u.property).2))
  let LD : List (Derivation ℤ (MvPolynomial σ ℤ) (MvPolynomial σ ℤ)) :=
    Lp.map fun p ↦ MvPolynomial.pderiv p.2 - MvPolynomial.pderiv p.1
  have hLD_eq : LD = Lu.map (fun u ↦ backDeriv G r hr u.val (mem_backNbrs u.property).2) := by
    simp [LD, Lp, backDeriv, List.map_map]
  have happly_eq : applyDerivs LD (stagePoly G (r + 1)) =
      Lu.length.factorial • stageShift G r hr (stagePoly G r) := by
    rw [stagePoly_succ G r hr, hprod_eq, hLD_eq]
    have hlen : (Lu.map factor).length =
        (Lu.map (fun u ↦ backDeriv G r hr u.val (mem_backNbrs u.property).2)).length := by
      simp
    rw [applyDerivs_mul_listProd_eq_factorial _ _ _ hlen]
    · rw [List.length_map]
    · intro D hD
      obtain ⟨u, -, rfl⟩ := List.mem_map.mp hD
      exact backDeriv_stageShift_eq_zero G r hr u.val _ (stagePoly_mem_supported G r)
    · intro D hD b hb
      obtain ⟨u, -, rfl⟩ := List.mem_map.mp hD
      obtain ⟨w, -, rfl⟩ := List.mem_map.mp hb
      dsimp only [factor]
      rw [map_sub, backDeriv_stageSum_succ_self G r hr u.property,
        backDeriv_stageShift_eq_zero G r hr u.val _
          (stageSum_mem_supported G r (mem_backNbrs w.property).1),
        sub_zero]
  let m₀ := Finsupp.mapDomain (swapStageVar G r hr) m
  have hinj : Function.Injective (swapStageVar G r hr) :=
    (swapStageVar_involutive G r hr).injective
  have hm₀_coeff : (applyDerivs LD (stagePoly G (r + 1))).coeff m₀ ≠ 0 := by
    rw [happly_eq, AddMonoidAlgebra.coeff_smul, smul_apply, nsmul_eq_mul,
      stageShift_coeff_swap G r hr hm]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) hm_ne
  have hLp_disj : Lp.Pairwise fun p q ↦ p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by
    rw [List.pairwise_map]
    refine hnd.imp_of_mem fun {u₁ u₂} _ _ hne ↦ ?_
    have hu_ne : u₁.val ≠ u₂.val := fun h ↦ hne (Subtype.ext h)
    have he_ne : mkBackEdge G r hr u₁.val (mem_backNbrs u₁.property).2 ≠
        mkBackEdge G r hr u₂.val (mem_backNbrs u₂.property).2 := fun h ↦
      hu_ne (mkBackEdge_inj G r hr (mem_backNbrs u₁.property).1 _ _ h)
    exact ⟨fun h ↦ hu_ne (Sum.inl.inj h), by simp, by simp, fun h ↦ he_ne (Sum.inr.inj h)⟩
  have hLp_ne : ∀ p ∈ Lp, p.1 ≠ p.2 := by
    intro p hp
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hp
    simp
  obtain ⟨m', hm'_ne, hm'_deg, hm'_in, hm'_out⟩ :=
    peel_pair_derivs Lp hLp_disj hLp_ne (stagePoly G (r + 1)) m₀ hm₀_coeff
  have hm₀_deg : m₀.degree = m.degree := Finsupp.degree_mapDomain _ m
  have hLu_len : Lp.length = (backNbrs G r hr).card := by
    simp [Lp, Lu, Finset.length_toList]
  have hcard_succ : (stagePairs G (r + 1)).card =
      (stagePairs G r).card + (backNbrs G r hr).card := by
    rw [stagePairs_succ_eq G r hr, Finset.card_union_of_disjoint (stagePairs_disjoint_map G r hr),
      Finset.card_map]
  refine ⟨m', ⟨?_, ?_, ?_⟩, hm'_ne⟩
  · intro w
    by_cases hw_in : w ∈ backNbrs G r hr
    · obtain ⟨hwlt, hadj⟩ := mem_backNbrs hw_in
      have hw_Lu : ⟨w, hw_in⟩ ∈ Lu := Finset.mem_toList.mpr (Finset.mem_attach _ _)
      have hp_Lp : ((Sum.inl w : σ), Sum.inr (mkBackEdge G r hr w hadj)) ∈ Lp :=
        List.mem_map.mpr ⟨⟨w, hw_in⟩, hw_Lu, rfl⟩
      have hm₀_w : m₀ (Sum.inl w) = 0 := by
        have hinv := swapStageVar_inr_mkBackEdge G r hr hwlt hadj
        have hne_st := mkBackEdge_notMem_stageEdges G r hr w hadj
        have hm_e : m (Sum.inr (mkBackEdge G r hr w hadj)) = 0 := by
          have := hm.2.1 (mkBackEdge G r hr w hadj); rwa [ite_eq_right hne_st] at this
        dsimp only [m₀]; rw [← hinv, Finsupp.mapDomain_apply_of_injective hinj, hm_e]
      have hle := (hm'_in _ hp_Lp).1
      dsimp only at hle
      rw [ite_eq_left (by omega)]; omega
    · have hout : m' (Sum.inl w) = m₀ (Sum.inl w) := hm'_out (Sum.inl w) fun p hp ↦ by
        obtain ⟨u, -, rfl⟩ := List.mem_map.mp hp
        exact ⟨fun h ↦ hw_in (Sum.inl.inj h ▸ u.property), by simp⟩
      have hswap_w : swapStageVar G r hr (Sum.inl w) = Sum.inl w := by
        dsimp only [swapStageVar]
        rw [dite_eq_right (fun h ↦ hw_in (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h⟩))]
      have hm₀_w : m₀ (Sum.inl w) = m (Sum.inl w) := by
        dsimp only [m₀]; rw [← hswap_w, Finsupp.mapDomain_apply_of_injective hinj, hswap_w]
      rw [hout, hm₀_w]
      have hmw := hm.1 w
      by_cases hwlt : w.val < r
      · rw [ite_eq_left hwlt] at hmw
        rw [ite_eq_left (by omega)]; exact hmw
      · rw [ite_eq_right hwlt] at hmw
        by_cases hwlt1 : w.val < r + 1
        · rw [ite_eq_left hwlt1, hmw]; exact Nat.zero_le 1
        · rw [ite_eq_right hwlt1, hmw]
  · intro e
    by_cases he_back : ∃ u ∈ backNbrs G r hr, ∃ hadj, e = mkBackEdge G r hr u hadj
    · obtain ⟨u, hu_in, hadj, rfl⟩ := he_back
      obtain ⟨hult, -⟩ := mem_backNbrs hu_in
      have hu_Lu : ⟨u, hu_in⟩ ∈ Lu := Finset.mem_toList.mpr (Finset.mem_attach _ _)
      have hp_Lp : ((Sum.inl u : σ), Sum.inr (mkBackEdge G r hr u hadj)) ∈ Lp :=
        List.mem_map.mpr ⟨⟨u, hu_in⟩, hu_Lu, rfl⟩
      have hm₀_e : m₀ (Sum.inr (mkBackEdge G r hr u hadj)) = m (Sum.inl u) := by
        have h1 : swapStageVar G r hr (Sum.inl u) = Sum.inr (mkBackEdge G r hr u hadj) := by
          simp [swapStageVar, hult, hadj]
        dsimp only [m₀]; rw [← h1, Finsupp.mapDomain_apply_of_injective hinj]
      have hmu : m (Sum.inl u) ≤ 1 := by
        have := hm.1 u; rwa [ite_eq_left hult] at this
      have hmem : mkBackEdge G r hr u hadj ∈ stageEdges G (r + 1) :=
        (stageEdges_succ_partition G r hr _).mpr (.inr ⟨u, hu_in, hadj, rfl⟩)
      have hle := (hm'_in _ hp_Lp).2
      dsimp only at hle
      rw [ite_eq_left hmem]; omega
    · have hout : m' (Sum.inr e) = m₀ (Sum.inr e) := hm'_out (Sum.inr e) fun p hp ↦ by
        obtain ⟨u, -, rfl⟩ := List.mem_map.mp hp
        exact ⟨by simp, fun h ↦ he_back
          ⟨u.val, u.property, (mem_backNbrs u.property).2, Sum.inr.inj h⟩⟩
      have hno_u : ¬ ∃ u : Fin n, u.val < r ∧ s(u, ⟨r, hr⟩) = e.val := by
        rintro ⟨u, hult, hueq⟩
        have hadj : G.Adj u ⟨r, hr⟩ := by
          have hmem := e.property
          rw [← hueq] at hmem
          exact hmem
        exact he_back ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hult, hadj⟩, hadj,
          Subtype.ext hueq.symm⟩
      have hswap_e : swapStageVar G r hr (Sum.inr e) = Sum.inr e := by
        dsimp only [swapStageVar]; rw [dite_eq_right hno_u]
      have hm₀_e : m₀ (Sum.inr e) = m (Sum.inr e) := by
        dsimp only [m₀]; rw [← hswap_e, Finsupp.mapDomain_apply_of_injective hinj, hswap_e]
      rw [hout, hm₀_e]
      have hme := hm.2.1 e
      by_cases he_old : e ∈ stageEdges G r
      · rw [ite_eq_left he_old] at hme
        have he_new : e ∈ stageEdges G (r + 1) :=
          (stageEdges_succ_partition G r hr e).mpr (.inl he_old)
        rw [ite_eq_left he_new]; exact hme
      · rw [ite_eq_right he_old] at hme
        have he_not_new : e ∉ stageEdges G (r + 1) := fun h ↦ by
          rcases (stageEdges_succ_partition G r hr e).mp h with h1 | h2
          · exact he_old h1
          · exact he_back h2
        rw [ite_eq_right he_not_new, hme]
  · rw [hm'_deg, hm₀_deg, hm.2.2, hLu_len, hcard_succ]

private lemma exists_validStageIndex_full {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [Fintype G.edgeSet] :
    ∃ m : (Fin n ⊕ G.edgeSet) →₀ ℕ,
      IsValidStageIndex G n m ∧ (stagePoly G n).coeff m ≠ 0 := by
  suffices ∀ r : ℕ, r ≤ n → ∃ m : (Fin n ⊕ G.edgeSet) →₀ ℕ,
      IsValidStageIndex G r m ∧ (stagePoly G r).coeff m ≠ 0 from this n (le_refl n)
  intro r hr
  induction r with
  | zero =>
    have hp0 : stagePairs G 0 = ∅ := by
      ext ⟨a, b⟩; simp [stagePairs]
    refine ⟨0, ⟨fun w ↦ by simp, fun e ↦ ?_, by simp [hp0]⟩, ?_⟩
    · by_cases he : e ∈ stageEdges G 0 <;> simp [he]
    · simp [stagePoly, hp0]
  | succ r ih =>
    obtain ⟨m, hm, hm_ne⟩ := ih (Nat.le_of_succ_le hr)
    exact exists_validStageIndex_succ G r (Nat.lt_of_succ_le hr) hm hm_ne

private lemma totalDegree_stageSum_le_one {n : ℕ} (G : SimpleGraph (Fin n))
    [Fintype G.edgeSet] (r : ℕ) (w : Fin n) :
    (stageSum G r w).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  exact Finset.sup_le fun _ _ ↦ by simp

private lemma totalDegree_stagePoly_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [Fintype G.edgeSet] (r : ℕ) :
    (stagePoly G r).totalDegree ≤ (stagePairs G r).card := by
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc
    ∑ p ∈ stagePairs G r, (stageSum G r p.2 - stageSum G r p.1).totalDegree
      ≤ ∑ _p ∈ stagePairs G r, 1 := by
        refine Finset.sum_le_sum fun p _ ↦ (MvPolynomial.totalDegree_sub _ _).trans ?_
        exact max_le (totalDegree_stageSum_le_one G r p.2) (totalDegree_stageSum_le_one G r p.1)
    _ = (stagePairs G r).card := by simp

private lemma totalDegree_map_eq_of_le_of_coeff_ne_zero {σ R S : Type*}
    [CommSemiring R] [CommSemiring S] (f : R →+* S) (p : MvPolynomial σ R)
    {m : σ →₀ ℕ} (hle : p.totalDegree ≤ m.degree) (hm : (MvPolynomial.map f p).coeff m ≠ 0) :
    (MvPolynomial.map f p).totalDegree = m.degree := by
  have hmap_le : (MvPolynomial.map f p).totalDegree ≤ m.degree :=
    (Finset.sup_mono (MvPolynomial.support_map_subset f p)).trans hle
  refine le_antisymm hmap_le ?_
  have hm_le := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hm)
  rwa [Finsupp.sum, ← Finsupp.degree_apply] at hm_le

private theorem isTotalListChoosable_two_three_fin {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.IsTotalListChoosable ℝ 2 3 := by
  classical
  rw [isTotalListChoosable_iff]
  intro L_V L_E hV hE
  obtain ⟨m, hm, hm_ne⟩ := exists_validStageIndex_full G
  have hPR_coeff : (MvPolynomial.map (Int.castRingHom ℝ) (stagePoly G n)).coeff m ≠ 0 := by
    rw [MvPolynomial.coeff_map]
    exact Int.cast_ne_zero.mpr hm_ne
  have hPR_deg : (MvPolynomial.map (Int.castRingHom ℝ) (stagePoly G n)).totalDegree = m.degree :=
    totalDegree_map_eq_of_le_of_coeff_ne_zero (Int.castRingHom ℝ) (stagePoly G n)
      ((totalDegree_stagePoly_le G n).trans_eq hm.2.2.symm) hPR_coeff
  let U : Fin n ⊕ G.edgeSet → Finset ℝ := Sum.elim L_V L_E
  have hU_card : ∀ z : Fin n ⊕ G.edgeSet, m z < (U z).card := by
    rintro (w | e)
    · have hmw := hm.1 w
      rw [ite_eq_left w.isLt] at hmw
      have h2 := hV w
      dsimp only [U, Sum.elim_inl]
      omega
    · have he_mem : e ∈ stageEdges G n :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ e, fun z _ ↦ z.isLt⟩
      have hme := hm.2.1 e
      rw [ite_eq_left he_mem] at hme
      have h3 := hE e
      dsimp only [U, Sum.elim_inr]
      omega
  obtain ⟨s, hsU, hs_eval⟩ := MvPolynomial.combinatorial_nullstellensatz_exists_eval_ne_zero
    (MvPolynomial.map (Int.castRingHom ℝ) (stagePoly G n)) m hPR_coeff hPR_deg U hU_card
  let ω : G.TotalWeighting ℝ :=
    { vertex := fun w ↦ s (Sum.inl w)
      edge := fun e ↦ s (Sum.inr e) }
  have heval_sum : ∀ w : Fin n,
      MvPolynomial.eval s (MvPolynomial.map (Int.castRingHom ℝ) (stageSum G n w)) =
        ω.weightedDegree w := by
    intro w
    have hst_n : (stageEdges G n).filter (fun e ↦ w ∈ e.val) =
        Finset.univ.filter (fun e : G.edgeSet ↦ w ∈ e.val) := by
      ext e
      simp only [stageEdges, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun hw ↦ ⟨fun z _ ↦ z.isLt, hw⟩⟩
    rw [stageSum, map_add, map_sum, MvPolynomial.eval_add, MvPolynomial.map_X,
      MvPolynomial.eval_X, MvPolynomial.eval_sum, hst_n, TotalWeighting.weightedDegree_def,
      EdgeLabeling.weightedDegree_def]
    congr 1
    symm
    refine Finset.sum_bij
      (fun u _ ↦ ⟨s(w, u.val), (G.mem_neighborFinset w u.val).mp u.property⟩)
      (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_left w u.val⟩)
      (fun u₁ _ u₂ _ heq ↦ by
        have hs' : s(w, u₁.val) = s(w, u₂.val) := congrArg Subtype.val heq
        rcases Sym2.eq_iff.mp hs' with ⟨-, h2⟩ | ⟨h1, -⟩
        · exact Subtype.ext h2
        · exfalso; exact G.ne_of_adj ((G.mem_neighborFinset w u₂.val).mp u₂.property) h1)
      (fun e he ↦ ?_)
      (fun u _ ↦ by rw [MvPolynomial.map_X, MvPolynomial.eval_X]; rfl)
    have hwe : w ∈ e.val := (Finset.mem_filter.mp he).2
    rcases e with ⟨ed, hed⟩
    induction ed using Sym2.inductionOn with
    | _ a b =>
      rcases Sym2.mem_iff.mp hwe with hwa | hwb
      · subst hwa
        exact ⟨⟨b, (G.mem_neighborFinset w b).mpr hed⟩, Finset.mem_attach _ _, rfl⟩
      · subst hwb
        exact ⟨⟨a, (G.mem_neighborFinset w a).mpr hed.symm⟩, Finset.mem_attach _ _,
          Subtype.ext Sym2.eq_swap⟩
  have hpair_ne : ∀ p ∈ stagePairs G n, ω.weightedDegree p.2 ≠ ω.weightedDegree p.1 := by
    have hprod_ne : ∏ p ∈ stagePairs G n, (ω.weightedDegree p.2 - ω.weightedDegree p.1) ≠ 0 := by
      convert hs_eval using 1
      dsimp only [stagePoly]
      rw [map_prod, map_prod]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [map_sub, map_sub, heval_sum p.2, heval_sum p.1]
    intro p hp heq
    exact (Finset.prod_ne_zero_iff.mp hprod_ne p hp) (sub_eq_zero.mpr heq)
  refine ⟨ω, ⟨fun w ↦ hsU (Sum.inl w), fun e ↦ hsU (Sum.inr e)⟩, ?_⟩
  intro u w hadj
  rcases lt_trichotomy u w with hlt | rfl | hgt
  · have hp : (u, w) ∈ stagePairs G n :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, w.isLt, hadj⟩
    exact (hpair_ne (u, w) hp).symm
  · exact False.elim (G.ne_of_adj hadj rfl)
  · have hp : (w, u) ∈ stagePairs G n :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, u.isLt, hadj.symm⟩
    exact hpair_ne (w, u) hp

end WongZhuProof

/-- **Wong–Zhu `(2, 3)`-Choosability Theorem** (T.-L. Wong and X. Zhu, *Every graph is
`(2, 3)`-choosable*, *Combinatorica* **36** (2016), 121–127): every finite simple graph is
total-weight `(2, 3)`-choosable over `ℝ`. -/
theorem wong_zhu_two_three_choosable {V : Type u} [Finite V] (G : SimpleGraph V) :
    G.IsTotalListChoosable ℝ 2 3 := by
  cases nonempty_fintype V
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let H : SimpleGraph (Fin (Fintype.card V)) := G.comap eV.symm
  let φ : G ≃g H :=
    { toEquiv := eV
      map_rel_iff' := fun {a b} ↦ by simp [H, eV.symm_apply_apply] }
  exact (φ.isTotalListChoosable_iff ℝ 2 3).mpr (isTotalListChoosable_two_three_fin H)

/-! ### 3. Dot-Notation Wrappers and Natural-Number Specializations -/

/-- Dot-notation wrapper for Keusch's 1–2–3 theorem: every finite simple graph without isolated
edges admits a vertex-coloring `3`-edge-weighting. -/
theorem HasNoIsolatedEdge.hasVertexColoringWeighting_three {V : Type u} [Finite V]
    {G : SimpleGraph V} (hno : G.HasNoIsolatedEdge) :
    G.HasVertexColoringWeighting 3 :=
  keusch_one_two_three G hno

/-- Dot-notation wrapper for Zhu's `(1, 5)`-choosability theorem over `ℝ`: every finite simple
graph without isolated edges is total-weight `(1, 5)`-choosable over `ℝ`. -/
theorem HasNoIsolatedEdge.isTotalListChoosable_one_five_real {V : Type u} [Finite V]
    {G : SimpleGraph V} (hno : G.HasNoIsolatedEdge) :
    G.IsTotalListChoosable ℝ 1 5 :=
  zhu_one_five_choosable G hno

/-- Finite Zhu `(1, 5)`-choosability theorem over `ℕ`: every finite simple graph without isolated
edges is total-weight `(1, 5)`-choosable over `ℕ`. -/
theorem HasNoIsolatedEdge.isTotalListChoosable_one_five_nat {V : Type u} [Finite V]
    {G : SimpleGraph V} (hno : G.HasNoIsolatedEdge) :
    G.IsTotalListChoosable ℕ 1 5 :=
  (zhu_one_five_choosable G hno).nat_of_real

/-- Finite Wong–Zhu `(2, 3)`-choosability theorem over `ℕ`: every finite simple graph is
total-weight `(2, 3)`-choosable over `ℕ`. -/
theorem isTotalListChoosable_two_three_nat {V : Type u} [Finite V] (G : SimpleGraph V) :
    G.IsTotalListChoosable ℕ 2 3 :=
  (wong_zhu_two_three_choosable G).nat_of_real

end Pillars

end PaperLib.SimpleGraph
