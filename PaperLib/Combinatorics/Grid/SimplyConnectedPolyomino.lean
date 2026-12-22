module

public import PaperLib.Combinatorics.Grid.PolyominoEuler

/-!
# Horizontal Stack Trees and Three-Side-Exposed Leaf-Rectangle Cropping

This module builds on `PaperLib.Combinatorics.Grid.PolyominoEuler` to prove that the maximal
constant-width horizontal stack graph `Combinatorics.Grid.horizStackGraph` $P$ of a simply
connected polyomino $P \subseteq \mathbb{Z} \times \mathbb{Z}$ is a finite tree, defines
$3$-side-exposed attached subrectangles (`Combinatorics.Grid.IsExposedRectBottom`,
`Combinatorics.Grid.IsExposedRectTop`, `Combinatorics.Grid.IsExposedRectLeft`,
`Combinatorics.Grid.IsExposedRectRight`, and `Combinatorics.Grid.IsExposedRect`) together with
outer-diagonal corner exclusions, proves the leaf-rectangle cropping theorem preserving simple
connectivity, and gives nontrivial positive (`Combinatorics.Grid.xPentomino`) and negative
(`Combinatorics.Grid.hollowRing3x3`) witnesses.

## Main declarations

- `Combinatorics.Grid.IsHorizStack`, `Combinatorics.Grid.HorizStack`,
  `Combinatorics.Grid.horizStackGraph`, `Combinatorics.Grid.IsPolyomino.connected_horizStackGraph`,
  `Combinatorics.Grid.IsSimplyConnectedPolyomino.isTree_horizStackGraph`: maximal constant-width
  horizontal stacks and tree structure of the horizontal stack graph.
- `Combinatorics.Grid.IsExposedRectBottom`, `Combinatorics.Grid.IsExposedRectTop`,
  `Combinatorics.Grid.IsExposedRectLeft`, `Combinatorics.Grid.IsExposedRectRight`,
  `Combinatorics.Grid.IsExposedRect`: $3$-side-exposed attached subrectangles and outer-diagonal
  corner exclusions.
- `Combinatorics.Grid.IsExposedRectBottom.isSimplyConnectedPolyomino_sdiff`,
  `Combinatorics.Grid.IsExposedRectTop.isSimplyConnectedPolyomino_sdiff`,
  `Combinatorics.Grid.IsExposedRectLeft.isSimplyConnectedPolyomino_sdiff`,
  `Combinatorics.Grid.IsExposedRectRight.isSimplyConnectedPolyomino_sdiff`,
  `Combinatorics.Grid.IsSimplyConnectedPolyomino.exists_leaf_rect_crop`: leaf-rectangle cropping
  preserving simple connectivity.
- `Combinatorics.Grid.xPentomino`, `Combinatorics.Grid.isSimplyConnectedPolyomino_xPentomino`,
  `Combinatorics.Grid.hollowRing3x3`, `Combinatorics.Grid.isPolyomino_hollowRing3x3`,
  `Combinatorics.Grid.not_isSimplyConnectedPolyomino_hollowRing3x3`: nontrivial positive and
  negative witnesses.

## References

* David Ellison, Bertrand Jouve, Lewi Stone, *Switching checkerboards in (0,1)-matrices*,
  arXiv:2212.07706 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Combinatorics.Grid

section HorizontalStacks

/-- A maximal constant-width vertical stack $[x_1, x_2) \times [y_1, y_2)$ of horizontal runs in
$P$: $x_1 < x_2$, $y_1 < y_2$, `Combinatorics.Grid.IsHorizRun` $P\;y\;x_1\;x_2$ holds for all
$y_1 \le y < y_2$, and fails at $y_1 - 1$ and $y_2$. -/
def IsHorizStack (P : Finset (ℤ × ℤ)) (x₁ x₂ y₁ y₂ : ℤ) : Prop :=
  x₁ < x₂ ∧ y₁ < y₂ ∧ (∀ y, y₁ ≤ y ∧ y < y₂ → IsHorizRun P y x₁ x₂) ∧
    ¬ IsHorizRun P (y₁ - 1) x₁ x₂ ∧ ¬ IsHorizRun P y₂ x₁ x₂

/-- Definitional unfolding of `Combinatorics.Grid.IsHorizStack`. -/
lemma isHorizStack_def (P : Finset (ℤ × ℤ)) (x₁ x₂ y₁ y₂ : ℤ) :
    IsHorizStack P x₁ x₂ y₁ y₂ =
      (x₁ < x₂ ∧ y₁ < y₂ ∧ (∀ y, y₁ ≤ y ∧ y < y₂ → IsHorizRun P y x₁ x₂) ∧
        ¬ IsHorizRun P (y₁ - 1) x₁ x₂ ∧ ¬ IsHorizRun P y₂ x₁ x₂) := rfl

/-- Logical characterization of `Combinatorics.Grid.IsHorizStack`. -/
@[simp, grind =] lemma isHorizStack_iff {P : Finset (ℤ × ℤ)} {x₁ x₂ y₁ y₂ : ℤ} :
    IsHorizStack P x₁ x₂ y₁ y₂ ↔
      x₁ < x₂ ∧ y₁ < y₂ ∧ (∀ y, y₁ ≤ y ∧ y < y₂ → IsHorizRun P y x₁ x₂) ∧
        ¬ IsHorizRun P (y₁ - 1) x₁ x₂ ∧ ¬ IsHorizRun P y₂ x₁ x₂ := Iff.rfl

/-- Decidability of `Combinatorics.Grid.IsHorizStack`. -/
instance instDecidableIsHorizStack (P : Finset (ℤ × ℤ)) (x₁ x₂ y₁ y₂ : ℤ) :
    Decidable (IsHorizStack P x₁ x₂ y₁ y₂) :=
  decidable_of_iff
    (x₁ < x₂ ∧ y₁ < y₂ ∧ (∀ y ∈ Finset.Ico y₁ y₂, IsHorizRun P y x₁ x₂) ∧
      ¬ IsHorizRun P (y₁ - 1) x₁ x₂ ∧ ¬ IsHorizRun P y₂ x₁ x₂)
    (by simp [isHorizStack_iff, Finset.mem_Ico])

/-- The finite subtype of maximal horizontal stacks `(x₁, x₂, y₁, y₂)` in $P$. -/
def HorizStack (P : Finset (ℤ × ℤ)) : Type :=
  { S : ℤ × ℤ × ℤ × ℤ // IsHorizStack P S.1 S.2.1 S.2.2.1 S.2.2.2 }

instance instDecidableEqHorizStack (P : Finset (ℤ × ℤ)) : DecidableEq (HorizStack P) :=
  Subtype.instDecidableEq

instance instFintypeHorizStack (P : Finset (ℤ × ℤ)) : Fintype (HorizStack P) :=
  show Fintype { S : ℤ × ℤ × ℤ × ℤ // IsHorizStack P S.1 S.2.1 S.2.2.1 S.2.2.2 } from
  Fintype.subtype
    ((projX P ×ˢ ((projX P).image (· + 1) ×ˢ (projY P ×ˢ (projY P).image (· + 1)))).filter
      fun S ↦ IsHorizStack P S.1 S.2.1 S.2.2.1 S.2.2.2)
    fun S ↦ by
      rcases S with ⟨x₁, x₂, y₁, y₂⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, mem_projX, mem_projY,
        and_iff_right_iff_imp]
      rintro ⟨hx, hy, hrun, _, _⟩
      have hbot := (hrun y₁ ⟨le_rfl, hy⟩).2.1 x₁ ⟨le_rfl, hx⟩
      have htop := (hrun (y₂ - 1) ⟨by omega, by omega⟩).2.1 (x₂ - 1) ⟨by omega, by omega⟩
      exact ⟨⟨y₁, hbot⟩, ⟨x₂ - 1, ⟨y₂ - 1, htop⟩, by omega⟩, ⟨x₁, hbot⟩,
        ⟨y₂ - 1, ⟨x₂ - 1, htop⟩, by omega⟩⟩

/-- The horizontal stack adjacency graph on `Combinatorics.Grid.HorizStack` $P$, where stacks
$(x_1, x_2, y_1, y_2)$ and $(x_1', x_2', y_1', y_2')$ are adjacent iff
$\max(x_1, x_1') < \min(x_2, x_2')$ and either $y_2 = y_1'$ or $y_2' = y_1$. -/
def horizStackGraph (P : Finset (ℤ × ℤ)) : SimpleGraph (HorizStack P) where
  Adj S T :=
    max S.val.1 T.val.1 < min S.val.2.1 T.val.2.1 ∧
      (S.val.2.2.2 = T.val.2.2.1 ∨ T.val.2.2.2 = S.val.2.2.1)
  symm := ⟨fun _ _ ⟨hx, hy⟩ ↦ ⟨by simpa only [max_comm, min_comm] using hx, hy.symm⟩⟩
  loopless := ⟨fun S ⟨_, hy⟩ ↦ by have := S.property.2.1; omega⟩

/-- Definitional unfolding of `Combinatorics.Grid.horizStackGraph`. -/
lemma horizStackGraph_def (P : Finset (ℤ × ℤ)) :
    horizStackGraph P =
      { Adj := fun S T ↦
          max S.val.1 T.val.1 < min S.val.2.1 T.val.2.1 ∧
            (S.val.2.2.2 = T.val.2.2.1 ∨ T.val.2.2.2 = S.val.2.2.1)
        symm := ⟨fun _ _ ⟨hx, hy⟩ ↦ ⟨by simpa only [max_comm, min_comm] using hx, hy.symm⟩⟩
        loopless := ⟨fun S ⟨_, hy⟩ ↦ by have := S.property.2.1; omega⟩ } := rfl

/-- Adjacency characterization for `Combinatorics.Grid.horizStackGraph`. -/
@[simp, grind =] lemma horizStackGraph_adj {P : Finset (ℤ × ℤ)} {S T : HorizStack P} :
    (horizStackGraph P).Adj S T ↔
      max S.val.1 T.val.1 < min S.val.2.1 T.val.2.1 ∧
        (S.val.2.2.2 = T.val.2.2.1 ∨ T.val.2.2.2 = S.val.2.2.1) :=
  Iff.rfl

instance instDecidableRelHorizStackGraphAdj (P : Finset (ℤ × ℤ)) :
    DecidableRel (horizStackGraph P).Adj :=
  fun S T ↦ inferInstanceAs (Decidable (max S.val.1 T.val.1 < min S.val.2.1 T.val.2.1 ∧
    (S.val.2.2.2 = T.val.2.2.1 ∨ T.val.2.2.2 = S.val.2.2.1)))

/-- Two maximal horizontal stacks in `Combinatorics.Grid.HorizStack` $P$ with identical
horizontal bounds $(x_1, x_2)$ and overlapping vertical intervals must coincide. -/
lemma horizStack_eq_of_overlap {P : Finset (ℤ × ℤ)} {S T : HorizStack P}
    (hx₁ : S.val.1 = T.val.1) (hx₂ : S.val.2.1 = T.val.2.1)
    (hy : max S.val.2.2.1 T.val.2.2.1 < min S.val.2.2.2 T.val.2.2.2) : S = T := by
  rcases S with ⟨⟨x₁, x₂, y₁, y₂⟩, hS⟩; rcases T with ⟨⟨x₁', x₂', y₁', y₂'⟩, hT⟩
  dsimp only at hx₁ hx₂ hy hS hT
  rw [isHorizStack_iff] at hS hT
  rcases hS with ⟨_, _, hrunS, hlS, hrS⟩; rcases hT with ⟨_, _, hrunT, hlT, hrT⟩
  subst hx₁; subst hx₂
  have hy1 : y₁ = y₁' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with _ | _
    · exact hlT (hrunS (y₁' - 1) ⟨by omega, by omega⟩)
    · exact hlS (hrunT (y₁ - 1) ⟨by omega, by omega⟩)
  have hy2 : y₂ = y₂' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with _ | _
    · exact hrS (hrunT y₂ ⟨by omega, by omega⟩)
    · exact hrT (hrunS y₂' ⟨by omega, by omega⟩)
  subst hy1; subst hy2; rfl

private lemma exists_horizStack_of_run (P : Finset (ℤ × ℤ)) (I : HorizRun P) :
    ∃ y₁ y₂ : ℤ, y₁ ≤ I.val.1 ∧ I.val.1 < y₂ ∧ IsHorizStack P I.val.2.1 I.val.2.2 y₁ y₂ := by
  have hmem : (I.val.2.1, I.val.1) ∈ P := I.property.2.1 I.val.2.1 ⟨le_rfl, I.property.1⟩
  let ymin := (projY P).min' ⟨I.val.1, mem_projY.mpr ⟨I.val.2.1, hmem⟩⟩
  let ymax := (projY P).max' ⟨I.val.1, mem_projY.mpr ⟨I.val.2.1, hmem⟩⟩
  obtain ⟨y₁, y₂, hy1, hy2, hm, hbl, hbr⟩ := exists_max_int_interval
    (fun y ↦ IsHorizRun P y I.val.2.1 I.val.2.2) ymin ymax I.val.1
    (Finset.min'_le _ _ (mem_projY.mpr ⟨I.val.2.1, hmem⟩))
    (Finset.le_max' _ _ (mem_projY.mpr ⟨I.val.2.1, hmem⟩)) I.property
    (fun hr ↦ by have h := Finset.min'_le _ _ (mem_projY.mpr ⟨I.val.2.1, hr.2.1 I.val.2.1
      ⟨le_rfl, hr.1⟩⟩); omega)
    (fun hr ↦ by have h := Finset.le_max' _ _ (mem_projY.mpr ⟨I.val.2.1, hr.2.1 I.val.2.1
      ⟨le_rfl, hr.1⟩⟩); omega)
  exact ⟨y₁, y₂, hy1, hy2, I.property.1, by omega, hm, hbl, hbr⟩

private noncomputable def horizStackOfRun (P : Finset (ℤ × ℤ)) (I : HorizRun P) : HorizStack P :=
  let hex := exists_horizStack_of_run P I
  ⟨(I.val.2.1, I.val.2.2, hex.choose, hex.choose_spec.choose), hex.choose_spec.choose_spec.2.2⟩

private lemma horizStackOfRun_spec {P : Finset (ℤ × ℤ)} (I : HorizRun P) :
    (horizStackOfRun P I).val.1 = I.val.2.1 ∧ (horizStackOfRun P I).val.2.1 = I.val.2.2 ∧
      (horizStackOfRun P I).val.2.2.1 ≤ I.val.1 ∧ I.val.1 < (horizStackOfRun P I).val.2.2.2 := by
  classical
  have h := (exists_horizStack_of_run P I).choose_spec.choose_spec
  exact ⟨rfl, rfl, h.1, h.2.1⟩

private lemma horizStackOfRun_unique {P : Finset (ℤ × ℤ)} {S : HorizStack P} {y : ℤ}
    (hy : S.val.2.2.1 ≤ y ∧ y < S.val.2.2.2) :
    horizStackOfRun P ⟨(y, S.val.1, S.val.2.1), S.property.2.2.1 y hy⟩ = S := by
  have hs := horizStackOfRun_spec ⟨(y, S.val.1, S.val.2.1), S.property.2.2.1 y hy⟩
  exact horizStack_eq_of_overlap hs.1 hs.2.1 (by dsimp only at hs ⊢; omega)

private def nextHorizRun {P : Finset (ℤ × ℤ)} (I : HorizRun P)
    (h : IsHorizRun P (I.val.1 + 1) I.val.2.1 I.val.2.2) : HorizRun P :=
  ⟨(I.val.1 + 1, I.val.2.1, I.val.2.2), h⟩

private def stackTopRun (P : Finset (ℤ × ℤ)) (S : HorizStack P) : HorizRun P :=
  ⟨(S.val.2.2.2 - 1, S.val.1, S.val.2.1),
    S.property.2.2.1 (S.val.2.2.2 - 1) ⟨by have := S.property.2.1; omega, by omega⟩⟩

private def stackBotRun (P : Finset (ℤ × ℤ)) (S : HorizStack P) : HorizRun P :=
  ⟨(S.val.2.2.1, S.val.1, S.val.2.1), S.property.2.2.1 S.val.2.2.1 ⟨le_rfl, S.property.2.1⟩⟩

private lemma horizStackOfRun_bounds_of_adj {P : Finset (ℤ × ℤ)} {I J : HorizRun P}
    (hIJ : (horizRunGraph P).Adj I J) (hlt : I.val.1 + 1 = J.val.1) (hne : I.val.2 ≠ J.val.2) :
    (horizStackOfRun P I).val.2.2.2 = J.val.1 ∧ (horizStackOfRun P J).val.2.2.1 = J.val.1 := by
  rw [horizRunGraph_adj] at hIJ
  have hsI := horizStackOfRun_spec I; have hsJ := horizStackOfRun_spec J
  refine ⟨?_, ?_⟩
  · by_contra hne'
    have hr := (horizStackOfRun P I).property.2.2.1 J.val.1 ⟨by omega, by omega⟩
    rw [hsI.1, hsI.2.1] at hr
    let I' : HorizRun P := ⟨(J.val.1, I.val.2.1, I.val.2.2), hr⟩
    have heq : I' = J := horizRun_eq_of_overlap rfl hIJ.2
    have h12 : I'.val.2 = J.val.2 := congrArg (fun z : HorizRun P ↦ z.val.2) heq
    exact hne h12
  · by_contra hne'
    have hr := (horizStackOfRun P J).property.2.2.1 I.val.1 ⟨by omega, by omega⟩
    rw [hsJ.1, hsJ.2.1] at hr
    let J' : HorizRun P := ⟨(I.val.1, J.val.2.1, J.val.2.2), hr⟩
    have heq : I = J' := horizRun_eq_of_overlap rfl hIJ.2
    have h12 : I.val.2 = J'.val.2 := congrArg (fun z : HorizRun P ↦ z.val.2) heq
    exact hne h12

/-- For any connected polyomino $P$, the horizontal stack graph `Combinatorics.Grid.horizStackGraph`
$P$ is connected. -/
theorem IsPolyomino.connected_horizStackGraph {P : Finset (ℤ × ℤ)} (hP : IsPolyomino P) :
    (horizStackGraph P).Connected := by
  have hrun := hP.connected_horizRunGraph
  obtain ⟨I₀⟩ := hrun.nonempty
  refine @SimpleGraph.Connected.mk _ _ (fun S T ↦ ?_) ⟨horizStackOfRun P I₀⟩
  obtain ⟨w⟩ := hrun (stackBotRun P S) (stackBotRun P T)
  have hreach : ∀ {A B : HorizRun P} (wk : (horizRunGraph P).Walk A B),
      (horizStackGraph P).Reachable (horizStackOfRun P A) (horizStackOfRun P B) := by
    intro A B wk
    induction wk with
    | nil => rfl
    | @cons X Y _ hXY _ ih =>
      refine SimpleGraph.Reachable.trans ?_ ih
      have hsx := horizStackOfRun_spec X; have hsy := horizStackOfRun_spec Y
      have hXY' := horizRunGraph_adj.mp hXY
      by_cases hwidth : X.val.2 = Y.val.2
      · have hw1 : X.val.2.1 = Y.val.2.1 := congrArg Prod.fst hwidth
        have hw2 : X.val.2.2 = Y.val.2.2 := congrArg Prod.snd hwidth
        have hY_run : IsHorizRun P Y.val.1 X.val.2.1 X.val.2.2 := by
          rcases Y with ⟨⟨_, _, _⟩, hY⟩; dsimp only at hw1 hw2 ⊢; rwa [hw1, hw2]
        have hSxy : horizStackOfRun P X = horizStackOfRun P Y := by
          refine horizStack_eq_of_overlap (hsx.1.trans (hw1.trans hsy.1.symm))
            (hsx.2.1.trans (hw2.trans hsy.2.1.symm)) ?_
          rcases hXY'.1 with h1 | h1
          · by_contra hle
            have htop : (horizStackOfRun P X).val.2.2.2 = Y.val.1 := by omega
            rw [← htop, ← hsx.1, ← hsx.2.1] at hY_run
            exact (horizStackOfRun P X).property.2.2.2.2 hY_run
          · by_contra hle
            have hbot : (horizStackOfRun P X).val.2.2.1 - 1 = Y.val.1 := by omega
            rw [← hbot, ← hsx.1, ← hsx.2.1] at hY_run
            exact (horizStackOfRun P X).property.2.2.2.1 hY_run
        rw [hSxy]
      · refine SimpleGraph.Adj.reachable (horizStackGraph_adj.mpr ?_)
        rw [hsx.1, hsx.2.1, hsy.1, hsy.2.1]
        refine ⟨hXY'.2, ?_⟩
        rcases hXY'.1 with h1 | h1
        · obtain ⟨htop, hbot⟩ := horizStackOfRun_bounds_of_adj hXY h1 hwidth
          exact Or.inl (by omega)
        · obtain ⟨htop, hbot⟩ := horizStackOfRun_bounds_of_adj hXY.symm h1 (Ne.symm hwidth)
          exact Or.inr (by omega)
  have hr := hreach w
  rwa [show horizStackOfRun P (stackBotRun P S) = S from
      horizStackOfRun_unique ⟨le_rfl, S.property.2.1⟩,
    show horizStackOfRun P (stackBotRun P T) = T from
      horizStackOfRun_unique ⟨le_rfl, T.property.2.1⟩] at hr

private lemma horizRun_interEdge_inj {P : Finset (ℤ × ℤ)} {I₁ J₁ I₂ J₂ : HorizRun P}
    (h1 : (horizRunGraph P).Adj I₁ J₁) (hne₁ : I₁.val.2 ≠ J₁.val.2)
    (h2 : (horizRunGraph P).Adj I₂ J₂) (hne₂ : I₂.val.2 ≠ J₂.val.2)
    (heq : s(horizStackOfRun P I₁, horizStackOfRun P J₁) =
      s(horizStackOfRun P I₂, horizStackOfRun P J₂)) :
    s(I₁, J₁) = s(I₂, J₂) := by
  wlog hlt₁ : I₁.val.1 + 1 = J₁.val.1 generalizing I₁ J₁
  · rw [Sym2.eq_swap]
    exact this h1.symm hne₁.symm (by rwa [Sym2.eq_swap] at heq)
      ((horizRunGraph_adj.mp h1).1.resolve_left hlt₁)
  wlog hlt₂ : I₂.val.1 + 1 = J₂.val.1 generalizing I₂ J₂
  · rw [Sym2.eq_swap (a := I₂)]
    exact this h2.symm hne₂.symm (by rwa [Sym2.eq_swap (a := horizStackOfRun P I₂)] at heq)
      ((horizRunGraph_adj.mp h2).1.resolve_left hlt₂)
  obtain ⟨htop₁, hbot₁⟩ := horizStackOfRun_bounds_of_adj h1 hlt₁ hne₁
  obtain ⟨htop₂, hbot₂⟩ := horizStackOfRun_bounds_of_adj h2 hlt₂ hne₂
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨hS, hT⟩ | ⟨hS, hT⟩
  · have hyJ : J₁.val.1 = J₂.val.1 := by rw [← htop₁, hS, htop₂]
    have hs1 := horizStackOfRun_spec I₁; have hs2 := horizStackOfRun_spec I₂
    have ht1 := horizStackOfRun_spec J₁; have ht2 := horizStackOfRun_spec J₂
    have hI : I₁ = I₂ := Subtype.ext (Prod.ext (by omega) (Prod.ext
      (hs1.1.symm.trans ((congrArg (fun z : HorizStack P ↦ z.val.1) hS).trans hs2.1))
      (hs1.2.1.symm.trans ((congrArg (fun z : HorizStack P ↦ z.val.2.1) hS).trans hs2.2.1))))
    have hJ : J₁ = J₂ := Subtype.ext (Prod.ext hyJ (Prod.ext
      (ht1.1.symm.trans ((congrArg (fun z : HorizStack P ↦ z.val.1) hT).trans ht2.1))
      (ht1.2.1.symm.trans ((congrArg (fun z : HorizStack P ↦ z.val.2.1) hT).trans ht2.2.1))))
    rw [hI, hJ]
  · have hle1 := (horizStackOfRun P I₁).property.2.1
    have hle2 := (horizStackOfRun P J₁).property.2.1
    have hle3 := (horizStackOfRun P I₂).property.2.1
    have hle4 := (horizStackOfRun P J₂).property.2.1
    rw [hS] at htop₁; rw [hT] at hbot₁; omega

/-- **Horizontal Stack Tree Theorem**: for any simply connected polyomino $P$, its maximal
horizontal stack graph `Combinatorics.Grid.horizStackGraph` $P$ is a finite tree. -/
theorem IsSimplyConnectedPolyomino.isTree_horizStackGraph {P : Finset (ℤ × ℤ)}
    (hP : IsSimplyConnectedPolyomino P) : (horizStackGraph P).IsTree := by
  classical
  have htreeRun := hP.isTree_horizRunGraph
  have hcardRun := htreeRun.card_edgeFinset
  let intraEdges : Finset (Sym2 (HorizRun P)) :=
    (horizRunGraph P).edgeFinset.filter (Sym2.lift ⟨fun I J ↦ I.val.2 = J.val.2,
      fun _ _ ↦ propext eq_comm⟩)
  have hV_split : Fintype.card (HorizRun P) =
      (Finset.univ.filter fun I : HorizRun P ↦
        ¬ IsHorizRun P (I.val.1 + 1) I.val.2.1 I.val.2.2).card +
      (Finset.univ.filter fun I : HorizRun P ↦
        IsHorizRun P (I.val.1 + 1) I.val.2.1 I.val.2.2).card := by
    rw [add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hTop_card :
      (Finset.univ.filter fun I : HorizRun P ↦
        ¬ IsHorizRun P (I.val.1 + 1) I.val.2.1 I.val.2.2).card =
      Fintype.card (HorizStack P) := by
    refine Finset.card_bij (fun I _ ↦ horizStackOfRun P I)
      (fun _ _ ↦ Finset.mem_univ _) (fun I₁ hI₁ I₂ hI₂ h ↦ ?_) (fun S _ ↦ ?_)
    · have hy_of : ∀ I ∈ Finset.univ.filter
          (fun I : HorizRun P ↦ ¬ IsHorizRun P (I.val.1 + 1) I.val.2.1 I.val.2.2),
          (horizStackOfRun P I).val.2.2.2 = I.val.1 + 1 := by
        intro I hI
        have hnot := (Finset.mem_filter.mp hI).2
        have hs := horizStackOfRun_spec I
        by_contra hne
        have hr := (horizStackOfRun P I).property.2.2.1 (I.val.1 + 1) ⟨by omega, by omega⟩
        rw [hs.1, hs.2.1] at hr
        exact hnot hr
      have hy1 := hy_of I₁ hI₁; have hy2 := hy_of I₂ hI₂
      have hs1 := horizStackOfRun_spec I₁; have hs2 := horizStackOfRun_spec I₂
      rw [h] at hy1
      exact Subtype.ext (Prod.ext (by omega) (Prod.ext
        (hs1.1.symm.trans ((congrArg (fun z : HorizStack P ↦ z.val.1) h).trans hs2.1))
        (hs1.2.1.symm.trans ((congrArg (fun z : HorizStack P ↦ z.val.2.1) h).trans hs2.2.1))))
    · refine ⟨stackTopRun P S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        horizStackOfRun_unique ⟨by have := S.property.2.1; omega, by omega⟩⟩
      simpa [stackTopRun] using S.property.2.2.2.2
  have hIntra_card :
      (Finset.univ.filter fun I : HorizRun P ↦
        IsHorizRun P (I.val.1 + 1) I.val.2.1 I.val.2.2).card =
      intraEdges.card := by
    refine Finset.card_bij
      (fun I hI ↦ s(I, nextHorizRun I (Finset.mem_filter.mp hI).2))
      (fun I hI ↦ ?_) (fun I₁ _ I₂ _ h ↦ ?_) (fun s hs ↦ ?_)
    · refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr ?_, rfl⟩
      exact horizRunGraph_adj.mpr ⟨Or.inl rfl, by simpa [nextHorizRun] using I.property.1⟩
    · rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact h1
      · have hy1 : I₁.val.1 = (nextHorizRun I₂ _).val.1 :=
          congrArg (fun x : HorizRun P ↦ x.val.1) h1
        have hy2 : (nextHorizRun I₁ _).val.1 = I₂.val.1 :=
          congrArg (fun x : HorizRun P ↦ x.val.1) h2
        dsimp [nextHorizRun] at hy1 hy2; omega
    · induction s using Sym2.ind with
      | _ I J =>
        obtain ⟨he, hwid⟩ := Finset.mem_filter.mp hs
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, horizRunGraph_adj] at he
        dsimp only [Sym2.lift_mk] at hwid
        rcases he.1 with hlt | hlt
        · rcases I with ⟨⟨yI, lI, rI⟩, hI⟩; rcases J with ⟨⟨yJ, lJ, rJ⟩, hJ⟩
          dsimp only at hlt hwid; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hwid; subst hlt
          exact ⟨⟨(yI, lI, rI), hI⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ⟩, rfl⟩
        · rcases I with ⟨⟨yI, lI, rI⟩, hI⟩; rcases J with ⟨⟨yJ, lJ, rJ⟩, hJ⟩
          dsimp only at hlt hwid; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hwid; subst hlt
          exact ⟨⟨(yJ, lI, rI), hJ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI⟩, Sym2.eq_swap⟩
  have hE_split : (horizRunGraph P).edgeFinset.card =
      intraEdges.card + ((horizRunGraph P).edgeFinset \ intraEdges).card := by
    have h := Finset.card_sdiff_add_card_inter (horizRunGraph P).edgeFinset intraEdges
    rw [Finset.inter_eq_right.mpr (Finset.filter_subset _ _), add_comm] at h
    exact h.symm
  have hInter_card : ((horizRunGraph P).edgeFinset \ intraEdges).card =
      (horizStackGraph P).edgeFinset.card := by
    refine Finset.card_bij
      (fun s _ ↦ s.map (horizStackOfRun P)) (fun s hs ↦ ?_) (fun s₁ hs₁ s₂ hs₂ h ↦ ?_)
      (fun e he ↦ ?_)
    · induction s using Sym2.ind with
      | _ I J =>
        rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          horizRunGraph_adj] at hs
        have hne : I.val.2 ≠ J.val.2 := fun hwid ↦ hs.2 (Finset.mem_filter.mpr
          ⟨SimpleGraph.mem_edgeFinset.mpr (horizRunGraph_adj.mpr hs.1), hwid⟩)
        rw [Sym2.map_mk, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, horizStackGraph_adj]
        have hsI := horizStackOfRun_spec I; have hsJ := horizStackOfRun_spec J
        rw [hsI.1, hsI.2.1, hsJ.1, hsJ.2.1]
        refine ⟨hs.1.2, ?_⟩
        rcases hs.1.1 with hlt | hlt
        · obtain ⟨htop, hbot⟩ := horizStackOfRun_bounds_of_adj (horizRunGraph_adj.mpr hs.1) hlt hne
          exact Or.inl (by omega)
        · obtain ⟨htop, hbot⟩ :=
            horizStackOfRun_bounds_of_adj (horizRunGraph_adj.mpr hs.1).symm hlt hne.symm
          exact Or.inr (by omega)
    · induction s₁ using Sym2.ind with
      | _ I₁ J₁ =>
        induction s₂ using Sym2.ind with
        | _ I₂ J₂ =>
          rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
            horizRunGraph_adj] at hs₁ hs₂
          have hne₁ : I₁.val.2 ≠ J₁.val.2 := fun hwid ↦ hs₁.2 (Finset.mem_filter.mpr
            ⟨SimpleGraph.mem_edgeFinset.mpr (horizRunGraph_adj.mpr hs₁.1), hwid⟩)
          have hne₂ : I₂.val.2 ≠ J₂.val.2 := fun hwid ↦ hs₂.2 (Finset.mem_filter.mpr
            ⟨SimpleGraph.mem_edgeFinset.mpr (horizRunGraph_adj.mpr hs₂.1), hwid⟩)
          rw [Sym2.map_mk, Sym2.map_mk] at h
          exact horizRun_interEdge_inj (horizRunGraph_adj.mpr hs₁.1) hne₁
            (horizRunGraph_adj.mpr hs₂.1) hne₂ h
    · induction e using Sym2.ind with
      | _ S T =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, horizStackGraph_adj] at he
        wlog hy : S.val.2.2.2 = T.val.2.2.1 generalizing S T
        · rw [Sym2.eq_swap]
          exact this T S ⟨by simpa only [max_comm, min_comm] using he.1, he.2.symm⟩
            (he.2.resolve_left hy)
        let I := stackTopRun P S; let J := stackBotRun P T
        have hIJ_adj : (horizRunGraph P).Adj I J :=
          horizRunGraph_adj.mpr ⟨Or.inl (by dsimp [I, J, stackTopRun, stackBotRun]; omega), he.1⟩
        have hne : I.val.2 ≠ J.val.2 := fun hwid ↦ by
          have hr : IsHorizRun P S.val.2.2.2 S.val.1 S.val.2.1 := by
            dsimp only [I, J, stackTopRun, stackBotRun] at hwid
            obtain ⟨hl, hr⟩ := Prod.mk.inj hwid
            have hJr := J.property
            dsimp only [J, stackBotRun] at hJr
            rwa [← hy, ← hl, ← hr] at hJr
          exact S.property.2.2.2.2 hr
        refine ⟨s(I, J), Finset.mem_sdiff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hIJ_adj, ?_⟩, ?_⟩
        · intro hm
          obtain ⟨_, hwid⟩ := Finset.mem_filter.mp hm
          exact hne hwid
        · rw [Sym2.map_mk,
            show horizStackOfRun P I = S from
              horizStackOfRun_unique (S := S) ⟨by have := S.property.2.1; omega, by omega⟩,
            show horizStackOfRun P J = T from
              horizStackOfRun_unique (S := T) ⟨le_rfl, T.property.2.1⟩]
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hP.isPolyomino.connected_horizStackGraph, ?_⟩
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]
  omega

end HorizontalStacks

section ExposedRectanglesAndLeafCropping

/-- An exposed-$3$-side rectangle $[x_1, x_2) \times [y_1, y_2) \subsetneq P$ attached along its
bottom side $y = y_1 - 1$, with top, left, and right sides exposed outside $P$ and at least one
inner corner $(x_1 - 1, y_1 - 1)$ or $(x_2, y_1 - 1)$ belonging to $P$. -/
def IsExposedRectBottom (P : Finset (ℤ × ℤ)) (x₁ x₂ y₁ y₂ : ℤ) : Prop :=
  x₁ < x₂ ∧ y₁ < y₂ ∧ rectFinset x₁ x₂ y₁ y₂ ⊂ P ∧
    (∀ x, x₁ ≤ x → x < x₂ → (x, y₁ - 1) ∈ P) ∧
    (∀ x, x₁ ≤ x → x < x₂ → (x, y₂) ∉ P) ∧
    (∀ y, y₁ ≤ y → y < y₂ → (x₁ - 1, y) ∉ P) ∧
    (∀ y, y₁ ≤ y → y < y₂ → (x₂, y) ∉ P) ∧
    ((x₁ - 1, y₁ - 1) ∈ P ∨ (x₂, y₁ - 1) ∈ P)

/-- Definitional unfolding of `Combinatorics.Grid.IsExposedRectBottom`. -/
lemma isExposedRectBottom_def (P : Finset (ℤ × ℤ)) (x₁ x₂ y₁ y₂ : ℤ) :
    IsExposedRectBottom P x₁ x₂ y₁ y₂ =
      (x₁ < x₂ ∧ y₁ < y₂ ∧ rectFinset x₁ x₂ y₁ y₂ ⊂ P ∧
        (∀ x, x₁ ≤ x → x < x₂ → (x, y₁ - 1) ∈ P) ∧
        (∀ x, x₁ ≤ x → x < x₂ → (x, y₂) ∉ P) ∧
        (∀ y, y₁ ≤ y → y < y₂ → (x₁ - 1, y) ∉ P) ∧
        (∀ y, y₁ ≤ y → y < y₂ → (x₂, y) ∉ P) ∧
        ((x₁ - 1, y₁ - 1) ∈ P ∨ (x₂, y₁ - 1) ∈ P)) := rfl

/-- Logical characterization of `Combinatorics.Grid.IsExposedRectBottom`. -/
@[simp, grind =] lemma isExposedRectBottom_iff
    {P : Finset (ℤ × ℤ)} {x₁ x₂ y₁ y₂ : ℤ} :
    IsExposedRectBottom P x₁ x₂ y₁ y₂ ↔
      x₁ < x₂ ∧ y₁ < y₂ ∧ rectFinset x₁ x₂ y₁ y₂ ⊂ P ∧
        (∀ x, x₁ ≤ x → x < x₂ → (x, y₁ - 1) ∈ P) ∧
        (∀ x, x₁ ≤ x → x < x₂ → (x, y₂) ∉ P) ∧
        (∀ y, y₁ ≤ y → y < y₂ → (x₁ - 1, y) ∉ P) ∧
        (∀ y, y₁ ≤ y → y < y₂ → (x₂, y) ∉ P) ∧
        ((x₁ - 1, y₁ - 1) ∈ P ∨ (x₂, y₁ - 1) ∈ P) := Iff.rfl

/-- An exposed-$3$-side rectangle $[x_1, x_2) \times [y_1, y_2) \subsetneq P$ attached along its
top side $y = y_2$, with bottom, left, and right sides exposed outside $P$ and at least one inner
corner $(x_1 - 1, y_2)$ or $(x_2, y_2)$ belonging to $P$. -/
def IsExposedRectTop (P : Finset (ℤ × ℤ)) (x₁ x₂ y₁ y₂ : ℤ) : Prop :=
  x₁ < x₂ ∧ y₁ < y₂ ∧ rectFinset x₁ x₂ y₁ y₂ ⊂ P ∧
    (∀ x, x₁ ≤ x → x < x₂ → (x, y₂) ∈ P) ∧
    (∀ x, x₁ ≤ x → x < x₂ → (x, y₁ - 1) ∉ P) ∧
    (∀ y, y₁ ≤ y → y < y₂ → (x₁ - 1, y) ∉ P) ∧
    (∀ y, y₁ ≤ y → y < y₂ → (x₂, y) ∉ P) ∧
    ((x₁ - 1, y₂) ∈ P ∨ (x₂, y₂) ∈ P)

/-- Definitional unfolding of `Combinatorics.Grid.IsExposedRectTop`. -/
lemma isExposedRectTop_def (P : Finset (ℤ × ℤ)) (x₁ x₂ y₁ y₂ : ℤ) :
    IsExposedRectTop P x₁ x₂ y₁ y₂ =
      (x₁ < x₂ ∧ y₁ < y₂ ∧ rectFinset x₁ x₂ y₁ y₂ ⊂ P ∧
        (∀ x, x₁ ≤ x → x < x₂ → (x, y₂) ∈ P) ∧
        (∀ x, x₁ ≤ x → x < x₂ → (x, y₁ - 1) ∉ P) ∧
        (∀ y, y₁ ≤ y → y < y₂ → (x₁ - 1, y) ∉ P) ∧
        (∀ y, y₁ ≤ y → y < y₂ → (x₂, y) ∉ P) ∧
        ((x₁ - 1, y₂) ∈ P ∨ (x₂, y₂) ∈ P)) := rfl

/-- Logical characterization of `Combinatorics.Grid.IsExposedRectTop`. -/
@[simp, grind =] lemma isExposedRectTop_iff
    {P : Finset (ℤ × ℤ)} {x₁ x₂ y₁ y₂ : ℤ} :
    IsExposedRectTop P x₁ x₂ y₁ y₂ ↔
      x₁ < x₂ ∧ y₁ < y₂ ∧ rectFinset x₁ x₂ y₁ y₂ ⊂ P ∧
        (∀ x, x₁ ≤ x → x < x₂ → (x, y₂) ∈ P) ∧
        (∀ x, x₁ ≤ x → x < x₂ → (x, y₁ - 1) ∉ P) ∧
        (∀ y, y₁ ≤ y → y < y₂ → (x₁ - 1, y) ∉ P) ∧
        (∀ y, y₁ ≤ y → y < y₂ → (x₂, y) ∉ P) ∧
        ((x₁ - 1, y₂) ∈ P ∨ (x₂, y₂) ∈ P) := Iff.rfl

/-- An exposed-$3$-side rectangle $[x_1, x_2) \times [y_1, y_2) \subsetneq P$ attached along its
left side $x = x_1 - 1$, with right, bottom, and top sides exposed outside $P$ and at least one
inner corner $(x_1 - 1, y_1 - 1)$ or $(x_1 - 1, y_2)$ belonging to $P$. -/
def IsExposedRectLeft (P : Finset (ℤ × ℤ)) (x₁ x₂ y₁ y₂ : ℤ) : Prop :=
  x₁ < x₂ ∧ y₁ < y₂ ∧ rectFinset x₁ x₂ y₁ y₂ ⊂ P ∧
    (∀ y, y₁ ≤ y → y < y₂ → (x₁ - 1, y) ∈ P) ∧
    (∀ y, y₁ ≤ y → y < y₂ → (x₂, y) ∉ P) ∧
    (∀ x, x₁ ≤ x → x < x₂ → (x, y₁ - 1) ∉ P) ∧
    (∀ x, x₁ ≤ x → x < x₂ → (x, y₂) ∉ P) ∧
    ((x₁ - 1, y₁ - 1) ∈ P ∨ (x₁ - 1, y₂) ∈ P)

/-- Definitional unfolding of `Combinatorics.Grid.IsExposedRectLeft`. -/
lemma isExposedRectLeft_def (P : Finset (ℤ × ℤ)) (x₁ x₂ y₁ y₂ : ℤ) :
    IsExposedRectLeft P x₁ x₂ y₁ y₂ =
      (x₁ < x₂ ∧ y₁ < y₂ ∧ rectFinset x₁ x₂ y₁ y₂ ⊂ P ∧
        (∀ y, y₁ ≤ y → y < y₂ → (x₁ - 1, y) ∈ P) ∧
        (∀ y, y₁ ≤ y → y < y₂ → (x₂, y) ∉ P) ∧
        (∀ x, x₁ ≤ x → x < x₂ → (x, y₁ - 1) ∉ P) ∧
        (∀ x, x₁ ≤ x → x < x₂ → (x, y₂) ∉ P) ∧
        ((x₁ - 1, y₁ - 1) ∈ P ∨ (x₁ - 1, y₂) ∈ P)) := rfl

/-- Logical characterization of `Combinatorics.Grid.IsExposedRectLeft`. -/
@[simp, grind =] lemma isExposedRectLeft_iff
    {P : Finset (ℤ × ℤ)} {x₁ x₂ y₁ y₂ : ℤ} :
    IsExposedRectLeft P x₁ x₂ y₁ y₂ ↔
      x₁ < x₂ ∧ y₁ < y₂ ∧ rectFinset x₁ x₂ y₁ y₂ ⊂ P ∧
        (∀ y, y₁ ≤ y → y < y₂ → (x₁ - 1, y) ∈ P) ∧
        (∀ y, y₁ ≤ y → y < y₂ → (x₂, y) ∉ P) ∧
        (∀ x, x₁ ≤ x → x < x₂ → (x, y₁ - 1) ∉ P) ∧
        (∀ x, x₁ ≤ x → x < x₂ → (x, y₂) ∉ P) ∧
        ((x₁ - 1, y₁ - 1) ∈ P ∨ (x₁ - 1, y₂) ∈ P) := Iff.rfl

/-- An exposed-$3$-side rectangle $[x_1, x_2) \times [y_1, y_2) \subsetneq P$ attached along its
right side $x = x_2$, with left, bottom, and top sides exposed outside $P$ and at least one inner
corner $(x_2, y_1 - 1)$ or $(x_2, y_2)$ belonging to $P$. -/
def IsExposedRectRight (P : Finset (ℤ × ℤ)) (x₁ x₂ y₁ y₂ : ℤ) : Prop :=
  x₁ < x₂ ∧ y₁ < y₂ ∧ rectFinset x₁ x₂ y₁ y₂ ⊂ P ∧
    (∀ y, y₁ ≤ y → y < y₂ → (x₂, y) ∈ P) ∧
    (∀ y, y₁ ≤ y → y < y₂ → (x₁ - 1, y) ∉ P) ∧
    (∀ x, x₁ ≤ x → x < x₂ → (x, y₁ - 1) ∉ P) ∧
    (∀ x, x₁ ≤ x → x < x₂ → (x, y₂) ∉ P) ∧
    ((x₂, y₁ - 1) ∈ P ∨ (x₂, y₂) ∈ P)

/-- Definitional unfolding of `Combinatorics.Grid.IsExposedRectRight`. -/
lemma isExposedRectRight_def (P : Finset (ℤ × ℤ)) (x₁ x₂ y₁ y₂ : ℤ) :
    IsExposedRectRight P x₁ x₂ y₁ y₂ =
      (x₁ < x₂ ∧ y₁ < y₂ ∧ rectFinset x₁ x₂ y₁ y₂ ⊂ P ∧
        (∀ y, y₁ ≤ y → y < y₂ → (x₂, y) ∈ P) ∧
        (∀ y, y₁ ≤ y → y < y₂ → (x₁ - 1, y) ∉ P) ∧
        (∀ x, x₁ ≤ x → x < x₂ → (x, y₁ - 1) ∉ P) ∧
        (∀ x, x₁ ≤ x → x < x₂ → (x, y₂) ∉ P) ∧
        ((x₂, y₁ - 1) ∈ P ∨ (x₂, y₂) ∈ P)) := rfl

/-- Logical characterization of `Combinatorics.Grid.IsExposedRectRight`. -/
@[simp, grind =] lemma isExposedRectRight_iff
    {P : Finset (ℤ × ℤ)} {x₁ x₂ y₁ y₂ : ℤ} :
    IsExposedRectRight P x₁ x₂ y₁ y₂ ↔
      x₁ < x₂ ∧ y₁ < y₂ ∧ rectFinset x₁ x₂ y₁ y₂ ⊂ P ∧
        (∀ y, y₁ ≤ y → y < y₂ → (x₂, y) ∈ P) ∧
        (∀ y, y₁ ≤ y → y < y₂ → (x₁ - 1, y) ∉ P) ∧
        (∀ x, x₁ ≤ x → x < x₂ → (x, y₁ - 1) ∉ P) ∧
        (∀ x, x₁ ≤ x → x < x₂ → (x, y₂) ∉ P) ∧
        ((x₂, y₁ - 1) ∈ P ∨ (x₂, y₂) ∈ P) := Iff.rfl

/-- A $3$-side-exposed attached subrectangle $[x_1, x_2) \times [y_1, y_2) \subsetneq P$ along
its bottom, top, left, or right side. -/
def IsExposedRect (P : Finset (ℤ × ℤ)) (x₁ x₂ y₁ y₂ : ℤ) : Prop :=
  IsExposedRectBottom P x₁ x₂ y₁ y₂ ∨
    IsExposedRectTop P x₁ x₂ y₁ y₂ ∨
    IsExposedRectLeft P x₁ x₂ y₁ y₂ ∨
    IsExposedRectRight P x₁ x₂ y₁ y₂

/-- Definitional unfolding of `Combinatorics.Grid.IsExposedRect`. -/
lemma isExposedRect_def (P : Finset (ℤ × ℤ)) (x₁ x₂ y₁ y₂ : ℤ) :
    IsExposedRect P x₁ x₂ y₁ y₂ =
      (IsExposedRectBottom P x₁ x₂ y₁ y₂ ∨
        IsExposedRectTop P x₁ x₂ y₁ y₂ ∨
        IsExposedRectLeft P x₁ x₂ y₁ y₂ ∨
        IsExposedRectRight P x₁ x₂ y₁ y₂) := rfl

/-- Logical characterization of `Combinatorics.Grid.IsExposedRect`. -/
@[simp, grind =] lemma isExposedRect_iff {P : Finset (ℤ × ℤ)} {x₁ x₂ y₁ y₂ : ℤ} :
    IsExposedRect P x₁ x₂ y₁ y₂ ↔
      IsExposedRectBottom P x₁ x₂ y₁ y₂ ∨
        IsExposedRectTop P x₁ x₂ y₁ y₂ ∨
        IsExposedRectLeft P x₁ x₂ y₁ y₂ ∨
        IsExposedRectRight P x₁ x₂ y₁ y₂ := Iff.rfl

private lemma mem_map_iso_iff (e : gridGraphZ2 ≃g gridGraphZ2) {P : Finset (ℤ × ℤ)}
    {p : ℤ × ℤ} : p ∈ P.map e.toEquiv.toEmbedding ↔ e.symm p ∈ P := by
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
  exact ⟨fun ⟨q, hq, h⟩ ↦ h ▸ (e.symm_apply_apply q).symm ▸ hq,
    fun h ↦ ⟨e.symm p, h, e.apply_symm_apply p⟩⟩

private lemma map_sdiff_iso (e : gridGraphZ2 ≃g gridGraphZ2) (P R : Finset (ℤ × ℤ)) :
    (P \ R).map e.toEquiv.toEmbedding =
      P.map e.toEquiv.toEmbedding \ R.map e.toEquiv.toEmbedding := by
  ext p; simp only [Finset.mem_sdiff, mem_map_iso_iff]

private lemma ssubset_map_iso_iff (e : gridGraphZ2 ≃g gridGraphZ2) (R P : Finset (ℤ × ℤ)) :
    R.map e.toEquiv.toEmbedding ⊂ P.map e.toEquiv.toEmbedding ↔ R ⊂ P := by
  simp only [Finset.ssubset_iff_subset_ne, Finset.subset_iff, mem_map_iso_iff]
  constructor <;> rintro ⟨hs, hne⟩
  · refine ⟨fun x hx ↦ ?_, fun h ↦ hne (by subst h; rfl)⟩
    have h1 := hs (x := e x)
    simpa using h1 (by simpa using hx)
  · refine ⟨fun x hx ↦ hs hx, fun h ↦ hne ?_⟩
    ext x
    have h1 := Finset.ext_iff.mp h (e x)
    simp only [mem_map_iso_iff, e.symm_apply_apply] at h1
    exact h1

private lemma map_rectFinset_reflectY (x₁ x₂ y₁ y₂ : ℤ) :
    (rectFinset x₁ x₂ y₁ y₂).map gridReflectYIso.toEquiv.toEmbedding =
      rectFinset x₁ x₂ (-y₂ + 1) (-y₁ + 1) := by
  ext ⟨x, y⟩
  simp only [mem_map_iso_iff, gridReflectYIso_symm_apply, mem_rectFinset]
  omega

private lemma map_rectFinset_swap (x₁ x₂ y₁ y₂ : ℤ) :
    (rectFinset x₁ x₂ y₁ y₂).map gridSwapIso.toEquiv.toEmbedding =
      rectFinset y₁ y₂ x₁ x₂ := by
  ext ⟨x, y⟩
  simp only [mem_map_iso_iff, gridSwapIso_symm_apply, Prod.swap_prod_mk, mem_rectFinset]
  tauto

private lemma map_rectFinset_reflectX (x₁ x₂ y₁ y₂ : ℤ) :
    (rectFinset x₁ x₂ y₁ y₂).map gridReflectXIso.toEquiv.toEmbedding =
      rectFinset (-x₂ + 1) (-x₁ + 1) y₁ y₂ := by
  ext ⟨x, y⟩
  simp only [mem_map_iso_iff, gridReflectXIso_symm_apply, mem_rectFinset]
  omega

/-- Vertical reflection equivalence relating `Combinatorics.Grid.IsExposedRectTop` and
`Combinatorics.Grid.IsExposedRectBottom`. -/
lemma isExposedRectTop_iff_reflectY (P : Finset (ℤ × ℤ)) (x₁ x₂ y₁ y₂ : ℤ) :
    IsExposedRectTop P x₁ x₂ y₁ y₂ ↔
      IsExposedRectBottom (P.map gridReflectYIso.toEquiv.toEmbedding)
        x₁ x₂ (-y₂ + 1) (-y₁ + 1) := by
  rw [isExposedRectTop_iff, isExposedRectBottom_iff,
    ← map_rectFinset_reflectY x₁ x₂ y₁ y₂, ssubset_map_iso_iff]
  simp only [mem_map_iso_iff, gridReflectYIso_symm_apply]
  constructor
  · rintro ⟨hx, hy, hss, hb, ht, hl, hr, hc⟩
    refine ⟨hx, by omega, hss, fun x hx1 hx2 ↦ ?_, fun x hx1 hx2 ↦ ?_,
      fun y hy1 hy2 ↦ ?_, fun y hy1 hy2 ↦ ?_, ?_⟩
    · simpa [show -(-y₂ + 1 - 1) = y₂ by omega] using hb x hx1 hx2
    · simpa [show -(-y₁ + 1) = y₁ - 1 by omega] using ht x hx1 hx2
    · exact hl (-y) (by omega) (by omega)
    · exact hr (-y) (by omega) (by omega)
    · simpa [show -(-y₂ + 1 - 1) = y₂ by omega] using hc
  · rintro ⟨hx, hy, hss, hb, ht, hl, hr, hc⟩
    refine ⟨hx, by omega, hss, fun x hx1 hx2 ↦ ?_, fun x hx1 hx2 ↦ ?_,
      fun y hy1 hy2 ↦ ?_, fun y hy1 hy2 ↦ ?_, ?_⟩
    · have h := hb x hx1 hx2; rwa [show -(-y₂ + 1 - 1) = y₂ by omega] at h
    · have h := ht x hx1 hx2; rwa [show -(-y₁ + 1) = y₁ - 1 by omega] at h
    · simpa using hl (-y) (by omega) (by omega)
    · simpa using hr (-y) (by omega) (by omega)
    · simpa [show -(-y₂ + 1 - 1) = y₂ by omega] using hc

/-- Coordinate-swap equivalence relating `Combinatorics.Grid.IsExposedRectLeft` and
`Combinatorics.Grid.IsExposedRectBottom`. -/
lemma isExposedRectLeft_iff_swap (P : Finset (ℤ × ℤ)) (x₁ x₂ y₁ y₂ : ℤ) :
    IsExposedRectLeft P x₁ x₂ y₁ y₂ ↔
      IsExposedRectBottom (P.map gridSwapIso.toEquiv.toEmbedding) y₁ y₂ x₁ x₂ := by
  rw [isExposedRectLeft_iff, isExposedRectBottom_iff,
    ← map_rectFinset_swap x₁ x₂ y₁ y₂, ssubset_map_iso_iff]
  simp only [mem_map_iso_iff, gridSwapIso_symm_apply, Prod.swap_prod_mk]
  tauto

/-- Horizontal reflection equivalence relating `Combinatorics.Grid.IsExposedRectRight`
and `Combinatorics.Grid.IsExposedRectLeft`. -/
lemma isExposedRectRight_iff_reflectX (P : Finset (ℤ × ℤ)) (x₁ x₂ y₁ y₂ : ℤ) :
    IsExposedRectRight P x₁ x₂ y₁ y₂ ↔
      IsExposedRectLeft (P.map gridReflectXIso.toEquiv.toEmbedding)
        (-x₂ + 1) (-x₁ + 1) y₁ y₂ := by
  rw [isExposedRectRight_iff, isExposedRectLeft_iff,
    ← map_rectFinset_reflectX x₁ x₂ y₁ y₂, ssubset_map_iso_iff]
  simp only [mem_map_iso_iff, gridReflectXIso_symm_apply]
  constructor
  · rintro ⟨hx, hy, hss, hb, ht, hl, hr, hc⟩
    refine ⟨by omega, hy, hss, fun y hy1 hy2 ↦ ?_, fun y hy1 hy2 ↦ ?_,
      fun x hx1 hx2 ↦ ?_, fun x hx1 hx2 ↦ ?_, ?_⟩
    · simpa [show -(-x₂ + 1 - 1) = x₂ by omega] using hb y hy1 hy2
    · simpa [show -(-x₁ + 1) = x₁ - 1 by omega] using ht y hy1 hy2
    · exact hl (-x) (by omega) (by omega)
    · exact hr (-x) (by omega) (by omega)
    · simpa [show -(-x₂ + 1 - 1) = x₂ by omega] using hc
  · rintro ⟨hx, hy, hss, hb, ht, hl, hr, hc⟩
    refine ⟨by omega, hy, hss, fun y hy1 hy2 ↦ ?_, fun y hy1 hy2 ↦ ?_,
      fun x hx1 hx2 ↦ ?_, fun x hx1 hx2 ↦ ?_, ?_⟩
    · have h := hb y hy1 hy2; rwa [show -(-x₂ + 1 - 1) = x₂ by omega] at h
    · have h := ht y hy1 hy2; rwa [show -(-x₁ + 1) = x₁ - 1 by omega] at h
    · simpa using hl (-x) (by omega) (by omega)
    · simpa using hr (-x) (by omega) (by omega)
    · simpa [show -(-x₂ + 1 - 1) = x₂ by omega] using hc

/-- For a bottom-attached $3$-exposed rectangle $[x_1, x_2) \times [y_1, y_2)$ in a simply
connected polyomino $P$, both outer-diagonal corners $(x_1 - 1, y_2)$ and $(x_2, y_2)$ lie
outside $P$. -/
lemma IsExposedRectBottom.not_mem_outer_corners {P : Finset (ℤ × ℤ)}
    (hP : IsSimplyConnectedPolyomino P) {x₁ x₂ y₁ y₂ : ℤ}
    (hM : IsExposedRectBottom P x₁ x₂ y₁ y₂) :
    (x₁ - 1, y₂) ∉ P ∧ (x₂, y₂) ∉ P := by
  rcases hM with ⟨hx, hy, hss, _, htop, hleft, hright, _⟩
  have hsub : rectFinset x₁ x₂ y₁ y₂ ⊆ P := hss.subset
  have h10 : ((x₁ - 1) + 1, y₂ - 1) ∈ P := by
    rw [show (x₁ - 1) + 1 = x₁ by omega]
    exact hsub (mem_rectFinset.mpr ⟨le_rfl, hx, by omega, by omega⟩)
  have h00 : (x₂ - 1, y₂ - 1) ∈ P :=
    hsub (mem_rectFinset.mpr ⟨by omega, by omega, by omega, by omega⟩)
  refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
  · have hm' : (x₁ - 1, (y₂ - 1) + 1) ∈ P := by rwa [show (y₂ - 1) + 1 = y₂ by omega]
    rcases hP.mem_or_mem_of_mem_diag_sub_one h10 hm' with hA | hB
    · exact hleft (y₂ - 1) (by omega) (by omega) hA
    · rw [show (x₁ - 1) + 1 = x₁ by omega, show (y₂ - 1) + 1 = y₂ by omega] at hB
      exact htop x₁ le_rfl hx hB
  · have hm' : ((x₂ - 1) + 1, (y₂ - 1) + 1) ∈ P := by
      rwa [show (x₂ - 1) + 1 = x₂ by omega, show (y₂ - 1) + 1 = y₂ by omega]
    rcases hP.mem_or_mem_of_mem_diag_add_one h00 hm' with hA | hB
    · rw [show (x₂ - 1) + 1 = x₂ by omega] at hA
      exact hright (y₂ - 1) (by omega) (by omega) hA
    · rw [show (y₂ - 1) + 1 = y₂ by omega] at hB
      exact htop (x₂ - 1) (by omega) (by omega) hB

/-- For a top-attached $3$-exposed rectangle $[x_1, x_2) \times [y_1, y_2)$ in a simply
connected polyomino $P$, both outer-diagonal corners $(x_1 - 1, y_1 - 1)$ and $(x_2, y_1 - 1)$ lie
outside $P$. -/
lemma IsExposedRectTop.not_mem_outer_corners {P : Finset (ℤ × ℤ)}
    (hP : IsSimplyConnectedPolyomino P) {x₁ x₂ y₁ y₂ : ℤ}
    (hM : IsExposedRectTop P x₁ x₂ y₁ y₂) :
    (x₁ - 1, y₁ - 1) ∉ P ∧ (x₂, y₁ - 1) ∉ P := by
  have hQ := (isSimplyConnectedPolyomino_map_iff gridReflectYIso P).mpr hP
  have hc := ((isExposedRectTop_iff_reflectY P x₁ x₂ y₁ y₂).mp hM).not_mem_outer_corners hQ
  simpa only [mem_map_iso_iff, gridReflectYIso_symm_apply, show -(-y₁ + 1) = y₁ - 1 by omega]
    using hc

/-- For a left-attached $3$-exposed rectangle $[x_1, x_2) \times [y_1, y_2)$ in a simply
connected polyomino $P$, both outer-diagonal corners $(x_2, y_1 - 1)$ and $(x_2, y_2)$ lie
outside $P$. -/
lemma IsExposedRectLeft.not_mem_outer_corners {P : Finset (ℤ × ℤ)}
    (hP : IsSimplyConnectedPolyomino P) {x₁ x₂ y₁ y₂ : ℤ}
    (hM : IsExposedRectLeft P x₁ x₂ y₁ y₂) :
    (x₂, y₁ - 1) ∉ P ∧ (x₂, y₂) ∉ P := by
  have hQ := (isSimplyConnectedPolyomino_map_iff gridSwapIso P).mpr hP
  have hc := ((isExposedRectLeft_iff_swap P x₁ x₂ y₁ y₂).mp hM).not_mem_outer_corners hQ
  simpa only [mem_map_iso_iff, gridSwapIso_symm_apply, Prod.swap_prod_mk] using hc

/-- For a right-attached $3$-exposed rectangle $[x_1, x_2) \times [y_1, y_2)$ in a simply
connected polyomino $P$, both outer-diagonal corners $(x_1 - 1, y_1 - 1)$ and $(x_1 - 1, y_2)$ lie
outside $P$. -/
lemma IsExposedRectRight.not_mem_outer_corners {P : Finset (ℤ × ℤ)}
    (hP : IsSimplyConnectedPolyomino P) {x₁ x₂ y₁ y₂ : ℤ}
    (hM : IsExposedRectRight P x₁ x₂ y₁ y₂) :
    (x₁ - 1, y₁ - 1) ∉ P ∧ (x₁ - 1, y₂) ∉ P := by
  have hQ := (isSimplyConnectedPolyomino_map_iff gridReflectXIso P).mpr hP
  have hc :=
    ((isExposedRectRight_iff_reflectX P x₁ x₂ y₁ y₂).mp hM).not_mem_outer_corners hQ
  simpa only [mem_map_iso_iff, gridReflectXIso_symm_apply, show -(-x₁ + 1) = x₁ - 1 by omega]
    using hc

private lemma sdiff_proj_step {P : Finset (ℤ × ℤ)} {x₁ x₂ y₁ y₂ : ℤ}
    (htop : ∀ x, x₁ ≤ x → x < x₂ → (x, y₂) ∉ P)
    (hleft : ∀ y, y₁ ≤ y → y < y₂ → (x₁ - 1, y) ∉ P)
    (hright : ∀ y, y₁ ≤ y → y < y₂ → (x₂, y) ∉ P)
    {a b : ℤ × ℤ} (haP : a ∈ P) (hbP : b ∈ P) (hab : gridGraphZ2.Adj a b) :
    let R := rectFinset x₁ x₂ y₁ y₂
    let proj : ℤ × ℤ → ℤ × ℤ := fun p ↦ if p ∈ R then (p.1, y₁ - 1) else p
    proj a = proj b ∨ gridGraphZ2.Adj (proj a) (proj b) := by
  intro R proj
  rw [gridGraphZ2_adj_iff] at hab
  by_cases haR : a ∈ R <;> by_cases hbR : b ∈ R
  · simp only [proj, haR, hbR, ↓reduceIte]
    rcases hab with ⟨hxab, _⟩ | ⟨hyab, hxab⟩
    · left; rw [hxab]
    · right; rw [gridGraphZ2_adj_iff]; exact Or.inr ⟨rfl, hxab⟩
  · obtain ⟨hx1, hx2, hy1, hy2⟩ := mem_rectFinset.mp haR
    rcases hab with ⟨hxab, hya | hya⟩ | ⟨hyab, hxa | hxa⟩
    · by_cases hay : a.2 = y₁
      · left; simp only [proj, haR, hbR, ↓reduceIte]; exact Prod.ext hxab (by omega)
      · exact False.elim (hbR (mem_rectFinset.mpr ⟨by omega, by omega, by omega, by omega⟩))
    · exfalso
      by_cases hby : b.2 = y₂
      · exact htop b.1 (by omega) (by omega) ((Prod.ext rfl hby : b = (b.1, y₂)) ▸ hbP)
      · exact hbR (mem_rectFinset.mpr ⟨by omega, by omega, by omega, by omega⟩)
    · exfalso
      have hax : a.1 = x₁ := by
        by_contra hne; exact hbR (mem_rectFinset.mpr ⟨by omega, by omega, by omega, by omega⟩)
      exact hleft a.2 hy1 hy2 ((Prod.ext (by omega) hyab.symm : b = (x₁ - 1, a.2)) ▸ hbP)
    · exfalso
      have hax : a.1 + 1 = x₂ := by
        by_contra hne; exact hbR (mem_rectFinset.mpr ⟨by omega, by omega, by omega, by omega⟩)
      exact hright a.2 hy1 hy2 ((Prod.ext (by omega) hyab.symm : b = (x₂, a.2)) ▸ hbP)
  · obtain ⟨hx1, hx2, hy1, hy2⟩ := mem_rectFinset.mp hbR
    rcases hab with ⟨hxab, hya | hya⟩ | ⟨hyab, hxa | hxa⟩
    · exfalso
      by_cases hay : a.2 = y₂
      · exact htop a.1 (by omega) (by omega) ((Prod.ext rfl hay : a = (a.1, y₂)) ▸ haP)
      · exact haR (mem_rectFinset.mpr ⟨by omega, by omega, by omega, by omega⟩)
    · by_cases hby : b.2 = y₁
      · left; simp only [proj, haR, hbR, ↓reduceIte]; exact Prod.ext hxab (by omega)
      · exact False.elim (haR (mem_rectFinset.mpr ⟨by omega, by omega, by omega, by omega⟩))
    · exfalso
      have hbx : b.1 + 1 = x₂ := by
        by_contra hne; exact haR (mem_rectFinset.mpr ⟨by omega, by omega, by omega, by omega⟩)
      exact hright b.2 hy1 hy2 ((Prod.ext (by omega) hyab : a = (x₂, b.2)) ▸ haP)
    · exfalso
      have hbx : b.1 = x₁ := by
        by_contra hne; exact haR (mem_rectFinset.mpr ⟨by omega, by omega, by omega, by omega⟩)
      exact hleft b.2 hy1 hy2 ((Prod.ext (by omega) hyab : a = (x₁ - 1, b.2)) ▸ haP)
  · right; simp only [proj, haR, hbR, ↓reduceIte]
    rw [gridGraphZ2_adj_iff]; exact hab

private lemma reachable_sdiff_of_walk {P : Finset (ℤ × ℤ)} {x₁ x₂ y₁ y₂ : ℤ}
    (hbot : ∀ x, x₁ ≤ x → x < x₂ → (x, y₁ - 1) ∈ P)
    (htop : ∀ x, x₁ ≤ x → x < x₂ → (x, y₂) ∉ P)
    (hleft : ∀ y, y₁ ≤ y → y < y₂ → (x₁ - 1, y) ∉ P)
    (hright : ∀ y, y₁ ≤ y → y < y₂ → (x₂, y) ∉ P)
    {a b : P} (wk : (polyominoGraph P).Walk a b) :
    let R := rectFinset x₁ x₂ y₁ y₂
    let proj : ℤ × ℤ → ℤ × ℤ := fun p ↦ if p ∈ R then (p.1, y₁ - 1) else p
    have hp : ∀ p ∈ P, proj p ∈ P \ R := fun p hp ↦ by
      dsimp only [proj]
      split_ifs with hpR
      · obtain ⟨hx1, hx2, _, _⟩ := mem_rectFinset.mp hpR
        exact Finset.mem_sdiff.mpr ⟨hbot p.1 hx1 hx2,
          fun hm ↦ by obtain ⟨_, _, hy1, _⟩ := mem_rectFinset.mp hm; omega⟩
      · exact Finset.mem_sdiff.mpr ⟨hp, hpR⟩
    (polyominoGraph (P \ R)).Reachable
      (⟨proj a.val, hp a.val a.property⟩ : ↥(P \ R))
      (⟨proj b.val, hp b.val b.property⟩ : ↥(P \ R)) := by
  intro R proj hp
  induction wk with
  | nil => exact SimpleGraph.Reachable.rfl
  | @cons x y z hxy w ih =>
    refine SimpleGraph.Reachable.trans ?_ ih
    rcases sdiff_proj_step htop hleft hright x.property y.property
      (polyominoGraph_adj.mp hxy) with heq | hadj
    · have hsub : (⟨proj x.val, hp x.val x.property⟩ : ↥(P \ R)) =
          ⟨proj y.val, hp y.val y.property⟩ := Subtype.ext heq
      rw [hsub]
    · exact SimpleGraph.Adj.reachable (polyominoGraph_adj.mpr hadj)

/-- Removing a bottom-attached $3$-exposed rectangle $[x_1, x_2) \times [y_1, y_2)$ from a simply
connected polyomino $P$ yields a simply connected polyomino $P \setminus [x_1, x_2) \times
[y_1, y_2)$. -/
theorem IsExposedRectBottom.isSimplyConnectedPolyomino_sdiff {P : Finset (ℤ × ℤ)}
    (hP : IsSimplyConnectedPolyomino P) {x₁ x₂ y₁ y₂ : ℤ}
    (hM : IsExposedRectBottom P x₁ x₂ y₁ y₂) :
    IsSimplyConnectedPolyomino (P \ rectFinset x₁ x₂ y₁ y₂) := by
  classical
  let R := rectFinset x₁ x₂ y₁ y₂
  rcases hM with ⟨hx, hy, hss, hbot, htop, hleft, hright, _⟩
  have hnePR : (P \ R).Nonempty := Finset.sdiff_nonempty.mpr hss.2
  refine ⟨⟨hnePR, @SimpleGraph.Connected.mk _ _ (fun u v ↦ ?_) ⟨⟨_, hnePR.choose_spec⟩⟩⟩, ?_⟩
  · obtain ⟨w⟩ := hP.isPolyomino.connected ⟨u.val, (Finset.mem_sdiff.mp u.property).1⟩
      ⟨v.val, (Finset.mem_sdiff.mp v.property).1⟩
    have hr := reachable_sdiff_of_walk hbot htop hleft hright w
    have hpid : ∀ q (hq : q ∈ P \ R),
        (if q ∈ R then (q.1, y₁ - 1) else q) = q := fun q hq ↦ by
      have hqR : q ∉ R := (Finset.mem_sdiff.mp hq).2
      simp only [hqR, ↓reduceIte]
    have hu_eq : ∀ hpu,
        (⟨if u.val ∈ R then (u.val.1, y₁ - 1) else u.val, hpu⟩ : ↥(P \ R)) = u :=
      fun _ ↦ Subtype.ext (hpid u.val u.property)
    have hv_eq : ∀ hpv,
        (⟨if v.val ∈ R then (v.val.1, y₁ - 1) else v.val, hpv⟩ : ↥(P \ R)) = v :=
      fun _ ↦ Subtype.ext (hpid v.val v.property)
    exact (SimpleGraph.Reachable.symm (by rw [hu_eq _])).trans
      (hr.trans (by rw [hv_eq _]))
  · let C : Set (ℤ × ℤ) := ((P \ R : Finset (ℤ × ℤ))ᶜ : Set (ℤ × ℤ))
    have hPC : ∀ p ∉ P, p ∈ C := fun p hp hm ↦ hp (Finset.mem_sdiff.mp hm).1
    have hRC : ∀ p ∈ R, p ∈ C := fun p hp hm ↦ (Finset.mem_sdiff.mp hm).2 hp
    let incl : gridGraphZ2.induce (Pᶜ : Set (ℤ × ℤ)) →g gridGraphZ2.induce C :=
      { toFun := fun v ↦ ⟨v.val, hPC v.val v.property⟩
        map_rel' := fun h ↦ h }
    have hto_compl : ∀ v : C, ∃ w : (Pᶜ : Set (ℤ × ℤ)),
        (gridGraphZ2.induce C).Reachable v ⟨w.val, hPC w.val w.property⟩ := by
      rintro ⟨⟨x, y⟩, hxy⟩
      by_cases hp : (x, y) ∈ P
      · have hxyR : (x, y) ∈ R := by
          by_contra hnr
          exact hxy (Finset.mem_sdiff.mpr ⟨hp, hnr⟩)
        obtain ⟨hx1, hx2, hy1, hy2⟩ := mem_rectFinset.mp hxyR
        have htop_out : (x, y₂) ∉ P := htop x hx1 hx2
        refine ⟨⟨(x, y₂), htop_out⟩, reachable_induce_gridGraphZ2_vert C x y y₂ fun t ht1 ht2 ↦ ?_⟩
        have hyle : y ≤ t := by omega
        by_cases hty2 : t = y₂
        · exact hty2 ▸ hPC (x, y₂) htop_out
        · exact hRC (x, t) (mem_rectFinset.mpr ⟨hx1, hx2, by omega, by omega⟩)
      · exact ⟨⟨(x, y), hp⟩, SimpleGraph.Reachable.rfl⟩
    intro u v
    obtain ⟨wu, hru⟩ := hto_compl u
    obtain ⟨wv, hrv⟩ := hto_compl v
    exact hru.trans (((hP.preconnected_compl wu wv).map incl).trans hrv.symm)

/-- Removing a top-attached $3$-exposed rectangle from a simply connected polyomino $P$ preserves
simple connectivity. -/
theorem IsExposedRectTop.isSimplyConnectedPolyomino_sdiff {P : Finset (ℤ × ℤ)}
    (hP : IsSimplyConnectedPolyomino P) {x₁ x₂ y₁ y₂ : ℤ}
    (hM : IsExposedRectTop P x₁ x₂ y₁ y₂) :
    IsSimplyConnectedPolyomino (P \ rectFinset x₁ x₂ y₁ y₂) := by
  have hQ := (isSimplyConnectedPolyomino_map_iff gridReflectYIso P).mpr hP
  have hQM := (isExposedRectTop_iff_reflectY P x₁ x₂ y₁ y₂).mp hM
  have hs := hQM.isSimplyConnectedPolyomino_sdiff hQ
  rw [← map_rectFinset_reflectY, ← map_sdiff_iso, isSimplyConnectedPolyomino_map_iff] at hs
  exact hs

/-- Removing a left-attached $3$-exposed rectangle from a simply connected polyomino $P$ preserves
simple connectivity. -/
theorem IsExposedRectLeft.isSimplyConnectedPolyomino_sdiff {P : Finset (ℤ × ℤ)}
    (hP : IsSimplyConnectedPolyomino P) {x₁ x₂ y₁ y₂ : ℤ}
    (hM : IsExposedRectLeft P x₁ x₂ y₁ y₂) :
    IsSimplyConnectedPolyomino (P \ rectFinset x₁ x₂ y₁ y₂) := by
  have hQ := (isSimplyConnectedPolyomino_map_iff gridSwapIso P).mpr hP
  have hQM := (isExposedRectLeft_iff_swap P x₁ x₂ y₁ y₂).mp hM
  have hs := hQM.isSimplyConnectedPolyomino_sdiff hQ
  rw [← map_rectFinset_swap, ← map_sdiff_iso, isSimplyConnectedPolyomino_map_iff] at hs
  exact hs

/-- Removing a right-attached $3$-exposed rectangle from a simply connected polyomino $P$ preserves
simple connectivity. -/
theorem IsExposedRectRight.isSimplyConnectedPolyomino_sdiff {P : Finset (ℤ × ℤ)}
    (hP : IsSimplyConnectedPolyomino P) {x₁ x₂ y₁ y₂ : ℤ}
    (hM : IsExposedRectRight P x₁ x₂ y₁ y₂) :
    IsSimplyConnectedPolyomino (P \ rectFinset x₁ x₂ y₁ y₂) := by
  have hQ := (isSimplyConnectedPolyomino_map_iff gridReflectXIso P).mpr hP
  have hQM := (isExposedRectRight_iff_reflectX P x₁ x₂ y₁ y₂).mp hM
  have hs := hQM.isSimplyConnectedPolyomino_sdiff hQ
  rw [← map_rectFinset_reflectX, ← map_sdiff_iso, isSimplyConnectedPolyomino_map_iff] at hs
  exact hs

/-- **Leaf-Rectangle Cropping Theorem**: every simply connected polyomino $P$ contains a nonempty
lattice rectangle $R = [x_1, x_2) \times [y_1, y_2) \subseteq P$ such that either $P = R$ or
$R$ is a $3$-side-exposed attached subrectangle (`Combinatorics.Grid.IsExposedRect`) with
$P \setminus R$ again a simply connected polyomino. -/
theorem IsSimplyConnectedPolyomino.exists_leaf_rect_crop {P : Finset (ℤ × ℤ)}
    (hP : IsSimplyConnectedPolyomino P) :
    ∃ x₁ x₂ y₁ y₂ : ℤ, x₁ < x₂ ∧ y₁ < y₂ ∧
      rectFinset x₁ x₂ y₁ y₂ ⊆ P ∧
      (rectFinset x₁ x₂ y₁ y₂).Nonempty ∧
      (P = rectFinset x₁ x₂ y₁ y₂ ∨ IsExposedRect P x₁ x₂ y₁ y₂) ∧
      (P = rectFinset x₁ x₂ y₁ y₂ ∨
        IsSimplyConnectedPolyomino (P \ rectFinset x₁ x₂ y₁ y₂)) := by
  classical
  by_cases hsub : Subsingleton (HorizStack P)
  · obtain ⟨p₀, hp₀⟩ := hP.isPolyomino.nonempty
    obtain ⟨l₀, r₀, _, _, hrun₀⟩ := exists_horizRun_of_cell P p₀ hp₀
    let S := horizStackOfRun P ⟨(p₀.2, l₀, r₀), hrun₀⟩
    have hPR : P = rectFinset S.val.1 S.val.2.1 S.val.2.2.1 S.val.2.2.2 := by
      ext p
      rw [mem_rectFinset]
      refine ⟨fun hpP ↦ ?_, fun ⟨hx1, hx2, hy1, hy2⟩ ↦
        (S.property.2.2.1 p.2 ⟨hy1, hy2⟩).2.1 p.1 ⟨hx1, hx2⟩⟩
      obtain ⟨l, r, hl, hr, hrun⟩ := exists_horizRun_of_cell P p hpP
      have hTs := horizStackOfRun_spec ⟨(p.2, l, r), hrun⟩
      rw [Subsingleton.elim (horizStackOfRun P ⟨(p.2, l, r), hrun⟩) S] at hTs
      have hs1 : S.val.1 = l := hTs.1
      have hs2 : S.val.2.1 = r := hTs.2.1
      exact ⟨by omega, by omega, hTs.2.2.1, hTs.2.2.2⟩
    refine ⟨S.val.1, S.val.2.1, S.val.2.2.1, S.val.2.2.2, S.property.1, S.property.2.1,
      hPR.symm.subset, rectFinset_nonempty_iff.mpr ⟨S.property.1, S.property.2.1⟩,
      Or.inl hPR, Or.inl hPR⟩
  · rw [not_subsingleton_iff_nontrivial] at hsub
    obtain ⟨S, hdeg⟩ := (hP.isTree_horizStackGraph).exists_vert_degree_one_of_nontrivial
    obtain ⟨S', hSS', huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg
    let x₁ := S.val.1; let x₂ := S.val.2.1; let y₁ := S.val.2.2.1; let y₂ := S.val.2.2.2
    let x₁' := S'.val.1; let x₂' := S'.val.2.1; let y₁' := S'.val.2.2.1; let y₂' := S'.val.2.2.2
    have hS_sub : ∀ x y, x₁ ≤ x → x < x₂ → y₁ ≤ y → y < y₂ → (x, y) ∈ P :=
      fun x y hx1 hx2 hy1 hy2 ↦ (S.property.2.2.1 y ⟨hy1, hy2⟩).2.1 x ⟨hx1, hx2⟩
    have hS'_sub : ∀ x y, x₁' ≤ x → x < x₂' → y₁' ≤ y → y < y₂' → (x, y) ∈ P :=
      fun x y hx1 hx2 hy1 hy2 ↦ (S'.property.2.2.1 y ⟨hy1, hy2⟩).2.1 x ⟨hx1, hx2⟩
    have hAbove : ∀ x, x₁ ≤ x → x < x₂ → (x, y₂) ∈ P → y₁' = y₂ ∧ x₁' ≤ x ∧ x < x₂' := by
      intro x hx1 hx2 hmem
      obtain ⟨l, r, hl, hr, hrun⟩ := exists_horizRun_of_cell P (x, y₂) hmem
      let J : HorizRun P := ⟨(y₂, l, r), hrun⟩
      let I : HorizRun P := stackTopRun P S
      have hIJ : (horizRunGraph P).Adj I J := horizRunGraph_adj.mpr
        ⟨Or.inl (by change (y₂ - 1) + 1 = y₂; omega), by change max x₁ l < min x₂ r; omega⟩
      have hne : I.val.2 ≠ J.val.2 := fun heq ↦ by
        have h1 : x₁ = l := congrArg Prod.fst heq
        have h2 : x₂ = r := congrArg Prod.snd heq
        exact S.property.2.2.2.2 (by rwa [← h1, ← h2] at hrun)
      obtain ⟨_, hbotJ⟩ := horizStackOfRun_bounds_of_adj hIJ
        (by change (y₂ - 1) + 1 = y₂; omega) hne
      have hJs := horizStackOfRun_spec J
      have hJT : (horizStackGraph P).Adj S (horizStackOfRun P J) := by
        rw [horizStackGraph_adj]
        have hx1_eq : (horizStackOfRun P J).val.1 = l := hJs.1
        have hx2_eq : (horizStackOfRun P J).val.2.1 = r := hJs.2.1
        refine ⟨(by
            change max x₁ (horizStackOfRun P J).val.1 < min x₂ (horizStackOfRun P J).val.2.1
            omega), Or.inl hbotJ.symm⟩
      have hTS' : horizStackOfRun P J = S' := huniq (horizStackOfRun P J) hJT
      rw [hTS'] at hbotJ hJs
      have hx1'_eq : x₁' = l := hJs.1
      have hx2'_eq : x₂' = r := hJs.2.1
      exact ⟨hbotJ, by omega, by omega⟩
    have hBelow : ∀ x, x₁ ≤ x → x < x₂ → (x, y₁ - 1) ∈ P → y₂' = y₁ ∧ x₁' ≤ x ∧ x < x₂' := by
      intro x hx1 hx2 hmem
      obtain ⟨l, r, hl, hr, hrun⟩ := exists_horizRun_of_cell P (x, y₁ - 1) hmem
      let J : HorizRun P := ⟨(y₁ - 1, l, r), hrun⟩
      let I : HorizRun P := stackBotRun P S
      have hJI : (horizRunGraph P).Adj J I := horizRunGraph_adj.mpr
        ⟨Or.inl (by change y₁ - 1 + 1 = y₁; omega), by change max l x₁ < min r x₂; omega⟩
      have hne : J.val.2 ≠ I.val.2 := fun heq ↦ by
        have h1 : l = x₁ := congrArg Prod.fst heq
        have h2 : r = x₂ := congrArg Prod.snd heq
        exact S.property.2.2.2.1 (by rwa [h1, h2] at hrun)
      obtain ⟨htopJ, _⟩ := horizStackOfRun_bounds_of_adj hJI
        (by change y₁ - 1 + 1 = y₁; omega) hne
      have hJs := horizStackOfRun_spec J
      have hJT : (horizStackGraph P).Adj S (horizStackOfRun P J) := by
        rw [horizStackGraph_adj]
        have hx1_eq : (horizStackOfRun P J).val.1 = l := hJs.1
        have hx2_eq : (horizStackOfRun P J).val.2.1 = r := hJs.2.1
        refine ⟨(by
            change max x₁ (horizStackOfRun P J).val.1 < min x₂ (horizStackOfRun P J).val.2.1
            omega), Or.inr htopJ⟩
      have hTS' : horizStackOfRun P J = S' := huniq (horizStackOfRun P J) hJT
      rw [hTS'] at htopJ hJs
      have hx1'_eq : x₁' = l := hJs.1
      have hx2'_eq : x₂' = r := hJs.2.1
      exact ⟨htopJ, by omega, by omega⟩
    have hAdj := horizStackGraph_adj.mp hSS'
    have hne_width : x₁ ≠ x₁' ∨ x₂ ≠ x₂' := by
      by_contra hsame; rw [not_or, not_ne_iff, not_ne_iff] at hsame
      rcases hAdj.2 with hy_top | hy_bot
      · have hr : IsHorizRun P y₁' x₁' x₂' := S'.property.2.2.1 y₁' ⟨le_rfl, S'.property.2.1⟩
        have hy_top' : y₂ = y₁' := hy_top
        rw [← hy_top', ← hsame.1, ← hsame.2] at hr
        exact S.property.2.2.2.2 hr
      · have hr : IsHorizRun P (y₂' - 1) x₁' x₂' :=
          S'.property.2.2.1 (y₂' - 1) ⟨by have := S'.property.2.1; omega, by omega⟩
        rw [show y₂' - 1 = y₁ - 1 by omega, ← hsame.1, ← hsame.2] at hr
        exact S.property.2.2.2.1 hr
    have hxS := S.property.1; have hyS := S.property.2.1
    have hxS' := S'.property.1; have hyS' := S'.property.2.1
    by_cases hx1_lt : x₁ < x₁'
    · have hM : IsExposedRectRight P x₁ x₁' y₁ y₂ := by
        refine ⟨hx1_lt, hyS, Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun heq ↦ ?_⟩,
          fun y hy1 hy2 ↦ hS_sub x₁' y (by omega) (by omega) hy1 hy2,
          fun y hy1 hy2 ↦ (S.property.2.2.1 y ⟨hy1, hy2⟩).2.2.1,
          fun x hx1 hx2 hm ↦ by obtain ⟨_, hx', _⟩ := hBelow x hx1 (by omega) hm; omega,
          fun x hx1 hx2 hm ↦ by obtain ⟨_, hx', _⟩ := hAbove x hx1 (by omega) hm; omega, ?_⟩
        · intro p hp; obtain ⟨ha1, ha2, hb1, hb2⟩ := mem_rectFinset.mp hp
          exact hS_sub p.1 p.2 ha1 (by omega) hb1 hb2
        · have hin : (x₁', y₁) ∈ P := hS_sub x₁' y₁ (by omega) (by omega) le_rfl hyS
          rw [← heq, mem_rectFinset] at hin; omega
        · rcases hAdj.2 with hy_top | hy_bot
          · right; exact hS'_sub x₁' y₂ le_rfl hxS' (by omega) (by omega)
          · left; exact hS'_sub x₁' (y₁ - 1) le_rfl hxS' (by omega) (by omega)
      exact ⟨x₁, x₁', y₁, y₂, hx1_lt, hyS, hM.2.2.1.subset,
        rectFinset_nonempty_iff.mpr ⟨hx1_lt, hyS⟩, Or.inr (Or.inr (Or.inr (Or.inr hM))),
        Or.inr (hM.isSimplyConnectedPolyomino_sdiff hP)⟩
    · by_cases hx2_lt : x₂' < x₂
      · have hM : IsExposedRectLeft P x₂' x₂ y₁ y₂ := by
          refine ⟨hx2_lt, hyS, Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun heq ↦ ?_⟩,
            fun y hy1 hy2 ↦ hS_sub (x₂' - 1) y (by omega) (by omega) hy1 hy2,
            fun y hy1 hy2 ↦ (S.property.2.2.1 y ⟨hy1, hy2⟩).2.2.2,
            fun x hx1 hx2 hm ↦ by obtain ⟨_, _, hx'⟩ := hBelow x (by omega) hx2 hm; omega,
            fun x hx1 hx2 hm ↦ by obtain ⟨_, _, hx'⟩ := hAbove x (by omega) hx2 hm; omega, ?_⟩
          · intro p hp; obtain ⟨ha1, ha2, hb1, hb2⟩ := mem_rectFinset.mp hp
            exact hS_sub p.1 p.2 (by omega) ha2 hb1 hb2
          · have hin : (x₂' - 1, y₁) ∈ P := hS_sub (x₂' - 1) y₁ (by omega) (by omega) le_rfl hyS
            rw [← heq, mem_rectFinset] at hin; omega
          · rcases hAdj.2 with hy_top | hy_bot
            · right; exact hS'_sub (x₂' - 1) y₂ (by omega) (by omega) (by omega) (by omega)
            · left; exact hS'_sub (x₂' - 1) (y₁ - 1) (by omega) (by omega) (by omega) (by omega)
        exact ⟨x₂', x₂, y₁, y₂, hx2_lt, hyS, hM.2.2.1.subset,
          rectFinset_nonempty_iff.mpr ⟨hx2_lt, hyS⟩, Or.inr (Or.inr (Or.inr (Or.inl hM))),
          Or.inr (hM.isSimplyConnectedPolyomino_sdiff hP)⟩
      · have hstrict : x₁' < x₁ ∨ x₂ < x₂' := by omega
        rcases hAdj.2 with hy_top | hy_bot
        · have hM : IsExposedRectTop P x₁ x₂ y₁ y₂ := by
            refine ⟨hxS, hyS, Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun heq ↦ ?_⟩,
              fun x hx1 hx2 ↦ hS'_sub x y₂ (by omega) (by omega) (by omega) (by omega),
              fun x hx1 hx2 hm ↦ by obtain ⟨hy', _, _⟩ := hBelow x hx1 hx2 hm; omega,
              fun y hy1 hy2 ↦ (S.property.2.2.1 y ⟨hy1, hy2⟩).2.2.1,
              fun y hy1 hy2 ↦ (S.property.2.2.1 y ⟨hy1, hy2⟩).2.2.2, ?_⟩
            · intro p hp; obtain ⟨ha1, ha2, hb1, hb2⟩ := mem_rectFinset.mp hp
              exact hS_sub p.1 p.2 ha1 ha2 hb1 hb2
            · have hin : (x₁, y₂) ∈ P := hS'_sub x₁ y₂ (by omega) (by omega) (by omega) (by omega)
              rw [← heq, mem_rectFinset] at hin; omega
            · rcases hstrict with hlt1 | hlt2
              · left; exact hS'_sub (x₁ - 1) y₂ (by omega) (by omega) (by omega) (by omega)
              · right; exact hS'_sub x₂ y₂ (by omega) (by omega) (by omega) (by omega)
          exact ⟨x₁, x₂, y₁, y₂, hxS, hyS, hM.2.2.1.subset,
            rectFinset_nonempty_iff.mpr ⟨hxS, hyS⟩, Or.inr (Or.inr (Or.inl hM)),
            Or.inr (hM.isSimplyConnectedPolyomino_sdiff hP)⟩
        · have hM : IsExposedRectBottom P x₁ x₂ y₁ y₂ := by
            refine ⟨hxS, hyS, Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun heq ↦ ?_⟩,
              fun x hx1 hx2 ↦ hS'_sub x (y₁ - 1) (by omega) (by omega) (by omega) (by omega),
              fun x hx1 hx2 hm ↦ by obtain ⟨hy', _, _⟩ := hAbove x hx1 hx2 hm; omega,
              fun y hy1 hy2 ↦ (S.property.2.2.1 y ⟨hy1, hy2⟩).2.2.1,
              fun y hy1 hy2 ↦ (S.property.2.2.1 y ⟨hy1, hy2⟩).2.2.2, ?_⟩
            · intro p hp; obtain ⟨ha1, ha2, hb1, hb2⟩ := mem_rectFinset.mp hp
              exact hS_sub p.1 p.2 ha1 ha2 hb1 hb2
            · have hin : (x₁, y₁ - 1) ∈ P :=
                hS'_sub x₁ (y₁ - 1) (by omega) (by omega) (by omega) (by omega)
              rw [← heq, mem_rectFinset] at hin; omega
            · rcases hstrict with hlt1 | hlt2
              · left; exact hS'_sub (x₁ - 1) (y₁ - 1) (by omega) (by omega) (by omega) (by omega)
              · right; exact hS'_sub x₂ (y₁ - 1) (by omega) (by omega) (by omega) (by omega)
          exact ⟨x₁, x₂, y₁, y₂, hxS, hyS, hM.2.2.1.subset,
            rectFinset_nonempty_iff.mpr ⟨hxS, hyS⟩, Or.inr (Or.inl hM),
            Or.inr (hM.isSimplyConnectedPolyomino_sdiff hP)⟩

end ExposedRectanglesAndLeafCropping

section Witnesses

/-- The $5$-cell $X$-pentomino $\{(1, 0), (0, 1), (1, 1), (2, 1), (1, 2)\}$, serving as a
nontrivial witness of `Combinatorics.Grid.IsSimplyConnectedPolyomino`. -/
def xPentomino : Finset (ℤ × ℤ) :=
  {(1, 0), (0, 1), (1, 1), (2, 1), (1, 2)}

/-- Definitional unfolding of `Combinatorics.Grid.xPentomino`. -/
lemma xPentomino_def : xPentomino = {(1, 0), (0, 1), (1, 1), (2, 1), (1, 2)} := rfl

instance instNontrivialXPentomino : Nontrivial xPentomino :=
  ⟨⟨(1, 0), by simp [xPentomino_def]⟩, ⟨(0, 1), by simp [xPentomino_def]⟩,
    by intro h; simp only [Subtype.ext_iff, Prod.mk.injEq] at h; omega⟩

/-- The $X$-pentomino `Combinatorics.Grid.xPentomino` is a simply connected polyomino. -/
theorem isSimplyConnectedPolyomino_xPentomino : IsSimplyConnectedPolyomino xPentomino := by
  refine ⟨⟨⟨(1, 1), by simp [xPentomino_def]⟩, ?_⟩, ?_⟩
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨(1, 1), by simp [xPentomino_def]⟩, fun ⟨u, hu⟩ ↦ ?_⟩
    have hu' := hu
    rw [xPentomino_def] at hu'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
    rcases hu' with h | h | h | h | h
    · exact (polyominoGraph_adj.mpr (by rw [gridGraphZ2_adj]; dsimp only; rw [h]; decide)).reachable
    · exact (polyominoGraph_adj.mpr (by rw [gridGraphZ2_adj]; dsimp only; rw [h]; decide)).reachable
    · have hsub : (⟨(1, 1), by simp [xPentomino_def]⟩ : xPentomino) = ⟨u, hu⟩ :=
        Subtype.ext h.symm
      rw [hsub]
    · exact (polyominoGraph_adj.mpr (by rw [gridGraphZ2_adj]; dsimp only; rw [h]; decide)).reachable
    · exact (polyominoGraph_adj.mpr (by rw [gridGraphZ2_adj]; dsimp only; rw [h]; decide)).reachable
  · let C : Set (ℤ × ℤ) := (xPentominoᶜ : Set (ℤ × ℤ))
    let incl : gridGraphZ2.induce ((rectFinset 0 3 0 3 : Finset (ℤ × ℤ))ᶜ : Set (ℤ × ℤ)) →g
        gridGraphZ2.induce C :=
      { toFun := fun v ↦ ⟨v.val, fun hm ↦ by
          have hv := v.property
          simp only [Set.mem_compl_iff, Finset.mem_coe, mem_rectFinset] at hv
          rw [xPentomino_def] at hm
          rcases Finset.mem_insert.mp hm with h | hm
          · rw [h] at hv; omega
          · rcases Finset.mem_insert.mp hm with h | hm
            · rw [h] at hv; omega
            · rcases Finset.mem_insert.mp hm with h | hm
              · rw [h] at hv; omega
              · rcases Finset.mem_insert.mp hm with h | hm
                · rw [h] at hv; omega
                · rw [Finset.mem_singleton.mp hm] at hv; omega⟩
        map_rel' := fun h ↦ h }
    have hbase : ∀ v : C, (gridGraphZ2.induce C).Reachable
        ⟨(-1, -1), by simp [C, xPentomino_def]⟩ v := by
      rintro ⟨⟨x, y⟩, hxy⟩
      by_cases hR : (x, y) ∈ rectFinset 0 3 0 3
      · have hxy' := hxy
        simp only [C, Set.mem_compl_iff, Finset.mem_coe, xPentomino_def, Finset.mem_insert,
          Finset.mem_singleton, not_or] at hxy'
        obtain ⟨hx1, hx2, hy1, hy2⟩ := mem_rectFinset.mp hR
        have hcases : (x, y) = (0, 0) ∨ (x, y) = (2, 0) ∨ (x, y) = (0, 2) ∨ (x, y) = (2, 2) := by
          rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl <;>
            rcases (by omega : y = 0 ∨ y = 1 ∨ y = 2) with rfl | rfl | rfl <;>
            simp_all
        rcases hcases with h | h | h | h
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          have h0 : (gridGraphZ2.induce C).Adj ⟨(-1, 0), by simp [C, xPentomino_def]⟩
              ⟨(0, 0), by simp [C, xPentomino_def]⟩ := by
            rw [SimpleGraph.comap_adj, Function.Embedding.coe_subtype, gridGraphZ2_adj]; decide
          exact ((reachable_compl_rectFinset 0 3 0 3 (p := (-1, 0)) (by simp)).map incl).trans
            h0.reachable
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          have h0 : (gridGraphZ2.induce C).Adj ⟨(2, -1), by simp [C, xPentomino_def]⟩
              ⟨(2, 0), by simp [C, xPentomino_def]⟩ := by
            rw [SimpleGraph.comap_adj, Function.Embedding.coe_subtype, gridGraphZ2_adj]; decide
          exact ((reachable_compl_rectFinset 0 3 0 3 (p := (2, -1)) (by simp)).map incl).trans
            h0.reachable
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          have h0 : (gridGraphZ2.induce C).Adj ⟨(-1, 2), by simp [C, xPentomino_def]⟩
              ⟨(0, 2), by simp [C, xPentomino_def]⟩ := by
            rw [SimpleGraph.comap_adj, Function.Embedding.coe_subtype, gridGraphZ2_adj]; decide
          exact ((reachable_compl_rectFinset 0 3 0 3 (p := (-1, 2)) (by simp)).map incl).trans
            h0.reachable
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          have h0 : (gridGraphZ2.induce C).Adj ⟨(3, 2), by simp [C, xPentomino_def]⟩
              ⟨(2, 2), by simp [C, xPentomino_def]⟩ := by
            rw [SimpleGraph.comap_adj, Function.Embedding.coe_subtype, gridGraphZ2_adj]; decide
          exact ((reachable_compl_rectFinset 0 3 0 3 (p := (3, 2)) (by simp)).map incl).trans
            h0.reachable
      · exact (reachable_compl_rectFinset 0 3 0 3 (p := (x, y)) hR).map incl
    exact fun u v ↦ (hbase u).symm.trans (hbase v)

/-- The $8$-cell hollow $3 \times 3$ ring $([-1, 2) \times [-1, 2)) \setminus \{(0, 0)\}$,
serving as a nontrivial witness of a connected polyomino that is not simply connected. -/
def hollowRing3x3 : Finset (ℤ × ℤ) :=
  (rectFinset (-1) 2 (-1) 2).erase (0, 0)

/-- Definitional unfolding of `Combinatorics.Grid.hollowRing3x3`. -/
lemma hollowRing3x3_def : hollowRing3x3 = (rectFinset (-1) 2 (-1) 2).erase (0, 0) := rfl

instance instNontrivialHollowRing3x3 : Nontrivial hollowRing3x3 :=
  ⟨⟨(1, 0), by simp [hollowRing3x3_def]⟩, ⟨(0, 1), by simp [hollowRing3x3_def]⟩,
    by intro h; simp only [Subtype.ext_iff, Prod.mk.injEq] at h; omega⟩

/-- The hollow $3 \times 3$ ring `Combinatorics.Grid.hollowRing3x3` is a connected polyomino. -/
theorem isPolyomino_hollowRing3x3 : IsPolyomino hollowRing3x3 := by
  refine ⟨⟨(1, 0), by simp [hollowRing3x3_def]⟩, ?_⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  have step : ∀ p q : ℤ × ℤ, p ∈ hollowRing3x3 → q ∈ hollowRing3x3 → gridGraphZ2.Adj p q →
      ∀ hp hq, (polyominoGraph hollowRing3x3).Adj ⟨p, hp⟩ ⟨q, hq⟩ :=
    fun _ _ _ _ hadj _ _ ↦ polyominoGraph_adj.mpr hadj
  have h10 : (1, 0) ∈ hollowRing3x3 := by simp [hollowRing3x3_def]
  have h11 : (1, 1) ∈ hollowRing3x3 := by simp [hollowRing3x3_def]
  have h01 : (0, 1) ∈ hollowRing3x3 := by simp [hollowRing3x3_def]
  have hm11 : (-1, 1) ∈ hollowRing3x3 := by simp [hollowRing3x3_def]
  have hm10 : (-1, 0) ∈ hollowRing3x3 := by simp [hollowRing3x3_def]
  have hm1m1 : (-1, -1) ∈ hollowRing3x3 := by simp [hollowRing3x3_def]
  have h0m1 : (0, -1) ∈ hollowRing3x3 := by simp [hollowRing3x3_def]
  have h1m1 : (1, -1) ∈ hollowRing3x3 := by simp [hollowRing3x3_def]
  have e11 : (polyominoGraph hollowRing3x3).Adj ⟨(1, 0), h10⟩ ⟨(1, 1), h11⟩ :=
    step _ _ h10 h11 (by rw [gridGraphZ2_adj]; decide) h10 h11
  have e01 : (polyominoGraph hollowRing3x3).Adj ⟨(1, 1), h11⟩ ⟨(0, 1), h01⟩ :=
    step _ _ h11 h01 (by rw [gridGraphZ2_adj]; decide) h11 h01
  have em11 : (polyominoGraph hollowRing3x3).Adj ⟨(0, 1), h01⟩ ⟨(-1, 1), hm11⟩ :=
    step _ _ h01 hm11 (by rw [gridGraphZ2_adj]; decide) h01 hm11
  have em10 : (polyominoGraph hollowRing3x3).Adj ⟨(-1, 1), hm11⟩ ⟨(-1, 0), hm10⟩ :=
    step _ _ hm11 hm10 (by rw [gridGraphZ2_adj]; decide) hm11 hm10
  have e1m1 : (polyominoGraph hollowRing3x3).Adj ⟨(1, 0), h10⟩ ⟨(1, -1), h1m1⟩ :=
    step _ _ h10 h1m1 (by rw [gridGraphZ2_adj]; decide) h10 h1m1
  have e0m1 : (polyominoGraph hollowRing3x3).Adj ⟨(1, -1), h1m1⟩ ⟨(0, -1), h0m1⟩ :=
    step _ _ h1m1 h0m1 (by rw [gridGraphZ2_adj]; decide) h1m1 h0m1
  have em1m1 : (polyominoGraph hollowRing3x3).Adj ⟨(0, -1), h0m1⟩ ⟨(-1, -1), hm1m1⟩ :=
    step _ _ h0m1 hm1m1 (by rw [gridGraphZ2_adj]; decide) h0m1 hm1m1
  refine ⟨⟨(1, 0), h10⟩, fun ⟨⟨x, y⟩, hxy⟩ ↦ ?_⟩
  have hxy' := hxy
  simp only [hollowRing3x3_def, Finset.mem_erase, ne_eq, mem_rectFinset] at hxy'
  rcases (by omega : x = -1 ∨ x = 0 ∨ x = 1) with rfl | rfl | rfl <;>
    rcases (by omega : y = -1 ∨ y = 0 ∨ y = 1) with rfl | rfl | rfl
  · exact e1m1.reachable.trans (e0m1.reachable.trans em1m1.reachable)
  · exact e11.reachable.trans (e01.reachable.trans (em11.reachable.trans em10.reachable))
  · exact e11.reachable.trans (e01.reachable.trans em11.reachable)
  · exact e1m1.reachable.trans e0m1.reachable
  · exact absurd rfl hxy'.1
  · exact e11.reachable.trans e01.reachable
  · exact e1m1.reachable
  · exact SimpleGraph.Reachable.rfl
  · exact e11.reachable

/-- The hollow $3 \times 3$ ring `Combinatorics.Grid.hollowRing3x3` is not simply connected,
since its central hole $(0, 0)$ is separated from $(2, 0)$ in $\mathbb{Z}^2 \setminus P$. -/
theorem not_isSimplyConnectedPolyomino_hollowRing3x3 :
    ¬ IsSimplyConnectedPolyomino hollowRing3x3 := by
  intro h
  obtain ⟨w⟩ := h.preconnected_compl ⟨(0, 0), by simp [hollowRing3x3_def]⟩
    ⟨(2, 0), by simp [hollowRing3x3_def]⟩
  generalize hu : (⟨(0, 0), by simp [hollowRing3x3_def]⟩ :
    ((hollowRing3x3 : Finset (ℤ × ℤ))ᶜ : Set (ℤ × ℤ))) = u at w
  cases w with
  | nil =>
    have h02 : (0 : ℤ) = 2 := congrArg (fun z ↦ z.val.1) hu
    omega
  | @cons _ z _ hadj _ =>
    rw [← hu, SimpleGraph.comap_adj, Function.Embedding.coe_subtype, ← mem_gridNeighbors,
      mem_gridNeighbors_iff] at hadj
    have hz := z.property
    simp only [Set.mem_compl_iff, Finset.mem_coe, hollowRing3x3_def, Finset.mem_erase, ne_eq,
      mem_rectFinset] at hz
    rcases hadj with h1 | h1 | h1 | h1 <;> rw [h1] at hz <;>
      simp only [Prod.mk.injEq, not_and] at hz <;> omega

end Witnesses

end Combinatorics.Grid
