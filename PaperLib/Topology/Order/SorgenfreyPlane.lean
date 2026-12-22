module

public import PaperLib.Topology.Order.SorgenfreyLine
public import Mathlib.Topology.Compactness.Lindelof

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Separation.Regular

/-!
# Hereditary Normality of the Sorgenfrey Line and Non-Normality of the Sorgenfrey Plane

This module establishes the classical separation and covering properties of the Sorgenfrey line
$\mathbb{R}_{\ell}$ (`TopologicalSpace.SorgenfreyLine`) and its square $\mathbb{R}_{\ell} \times
\mathbb{R}_{\ell}$:
- `TopologicalSpace.SorgenfreyLine` is hereditarily Lindelöf (`HereditarilyLindelofSpace`),
- `TopologicalSpace.SorgenfreyLine` is completely (hereditarily) normal (`CompletelyNormalSpace`)
  and hence a $T_5$-space (`T5Space`),
- the Sorgenfrey plane `TopologicalSpace.SorgenfreyLine × TopologicalSpace.SorgenfreyLine` is not
  normal (`¬ NormalSpace`), established via Jones's cardinality argument along the closed discrete
  anti-diagonal $\{(x, -x) \mid x \in \mathbb{R}\}$.

## Main declarations

- `TopologicalSpace.SorgenfreyLine.instHereditarilyLindelofSpace`: `HereditarilyLindelofSpace`
  instance on `TopologicalSpace.SorgenfreyLine`.
- `TopologicalSpace.SorgenfreyLine.instCompletelyNormalSpace`,
  `TopologicalSpace.SorgenfreyLine.instT5Space`: `CompletelyNormalSpace` and `T5Space` instances on
  `TopologicalSpace.SorgenfreyLine`.
- `TopologicalSpace.SorgenfreyLine.antiDiagonal`,
  `TopologicalSpace.SorgenfreyLine.isClosed_antiDiagonal`,
  `TopologicalSpace.SorgenfreyLine.isClosed_of_subset_antiDiagonal`,
  `TopologicalSpace.SorgenfreyLine.not_normalSpace_prod`: the closed discrete anti-diagonal and
  non-normality of `TopologicalSpace.SorgenfreyLine × TopologicalSpace.SorgenfreyLine`.

## References

* Sagarmoy Bag, Ram Chandra Manna, Sourav Kanti Patra, *$Ps$-normal and $Ps$-Tychonoff spaces*,
  arXiv:1907.08762 (2019) (source licensed under CC0 1.0).
-/

public section

namespace TopologicalSpace.SorgenfreyLine

open Filter Set Topology
open scoped Cardinal

/-! ### Hereditary Lindelöfness and hereditary normality of `SorgenfreyLine` -/

/-- The Sorgenfrey line $\mathbb{R}_{\ell}$ is hereditarily Lindelöf: every subset of
`SorgenfreyLine` is a Lindelöf subspace. -/
instance instHereditarilyLindelofSpace : HereditarilyLindelofSpace SorgenfreyLine := by
  refine HereditarilyLindelofSpace.of_forall_isOpen fun U _ ↦ ?_
  rw [isLindelof_iff_countable_subcover]
  intro ι V hVo hUV
  classical
  have hex : ∀ x : U, ∃ (i : ι) (b : SorgenfreyLine),
      x.val < b ∧ Set.Ico x.val b ⊆ V i := by
    intro x
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hUV x.property)
    obtain ⟨b, hxb, hsub⟩ := isOpen_iff_forall_exists_Ico.mp (hVo i) x.val hxi
    exact ⟨i, b, hxb, hsub⟩
  choose idx upper hlt hsub using hex
  let W : Set ℝ := ⋃ x : U, Set.Ioo x.val.toReal (upper x).toReal
  have hW_lind : IsLindelof W := HereditarilyLindelofSpace.isLindelof W
  obtain ⟨t₁, ht₁_count, ht₁_cov⟩ := hW_lind.elim_countable_subcover
    (fun x : U ↦ Set.Ioo x.val.toReal (upper x).toReal)
    (fun _ ↦ isOpen_Ioo) subset_rfl
  let R : Set U := {x : U | x.val.toReal ∉ W}
  have hR_disj : R.PairwiseDisjoint fun x : U ↦ Set.Ico x.val.toReal (upper x).toReal := by
    intro x hx y hy hxy
    dsimp [Function.onFun]
    rw [Set.disjoint_left]
    intro z hzx hzy
    rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.mpr hxy) with hlt_xy | hgt_xy
    · exact hy (mem_iUnion.mpr
        ⟨x, toReal_lt_toReal.mpr hlt_xy, hzy.1.trans_lt hzx.2⟩)
    · exact hx (mem_iUnion.mpr
        ⟨y, toReal_lt_toReal.mpr hgt_xy, hzx.1.trans_lt hzy.2⟩)
  have hR_rat : ∀ x : R, ∃ q : ℚ, x.val.val.toReal < (q : ℝ) ∧ (q : ℝ) < (upper x.val).toReal :=
    fun x ↦ exists_rat_btwn (hlt x.val)
  choose q hq_lo hq_hi using hR_rat
  have hq_inj : Function.Injective q := by
    intro x y hq_eq
    by_contra hxy
    have hdisj := hR_disj x.property y.property (Subtype.coe_ne_coe.mpr hxy)
    refine Set.disjoint_left.mp hdisj ⟨(hq_lo x).le, hq_hi x⟩ ?_
    rw [hq_eq]
    exact ⟨(hq_lo y).le, hq_hi y⟩
  have hR_count : R.Countable := Set.countable_coe_iff.mp hq_inj.countable
  refine ⟨idx '' (t₁ ∪ R), (ht₁_count.union hR_count).image idx, fun z hzU ↦ ?_⟩
  let x : U := ⟨z, hzU⟩
  by_cases hxW : z.toReal ∈ W
  · obtain ⟨y, hy_t₁, hzy⟩ := mem_iUnion₂.mp (ht₁_cov hxW)
    refine mem_iUnion₂.mpr ⟨idx y, mem_image_of_mem idx (Or.inl hy_t₁), hsub y ?_⟩
    exact ⟨hzy.1.le, hzy.2⟩
  · have hxR : x ∈ R := hxW
    refine mem_iUnion₂.mpr ⟨idx x, mem_image_of_mem idx (Or.inr hxR), hsub x ?_⟩
    exact Set.left_mem_Ico.mpr (hlt x)

/-- The Sorgenfrey line $\mathbb{R}_{\ell}$ is completely (hereditarily) normal: every subspace of
`SorgenfreyLine` is a normal space. -/
instance instCompletelyNormalSpace : CompletelyNormalSpace SorgenfreyLine := by
  refine CompletelyNormalSpace.of_forall_normalSpace fun s ↦ ?_
  have : LindelofSpace s := isLindelof_iff_lindelofSpace.mp (HereditarilyLindelofSpace.isLindelof s)
  exact NormalSpace.of_regularSpace_lindelofSpace

/-- The Sorgenfrey line $\mathbb{R}_{\ell}$ is a $T_5$-space (completely normal and $T_1$). -/
instance instT5Space : T5Space SorgenfreyLine where

/-! ### Non-normality of the Sorgenfrey plane -/

/-- The anti-diagonal $\{(x, -x) \mid x \in \mathbb{R}\}$ in the Sorgenfrey plane
$\mathbb{R}_{\ell} \times \mathbb{R}_{\ell}$. -/
@[expose]
def antiDiagonal : Set (SorgenfreyLine × SorgenfreyLine) :=
  {p | p.1.toReal + p.2.toReal = 0}

/-- Definitional unfolding of `TopologicalSpace.SorgenfreyLine.antiDiagonal`. -/
lemma antiDiagonal_def :
    antiDiagonal = {p : SorgenfreyLine × SorgenfreyLine | p.1.toReal + p.2.toReal = 0} :=
  rfl

/-- Membership characterization for `TopologicalSpace.SorgenfreyLine.antiDiagonal`. -/
@[simp, grind =]
lemma mem_antiDiagonal_iff {p : SorgenfreyLine × SorgenfreyLine} :
    p ∈ antiDiagonal ↔ p.1.toReal + p.2.toReal = 0 :=
  Iff.rfl

/-- The anti-diagonal $\{(x, -x) \mid x \in \mathbb{R}\}$ is closed in the Sorgenfrey plane
$\mathbb{R}_{\ell} \times \mathbb{R}_{\ell}$. -/
theorem isClosed_antiDiagonal : IsClosed antiDiagonal := by
  have hcont : Continuous fun p : SorgenfreyLine × SorgenfreyLine ↦ p.1.toReal + p.2.toReal :=
    (continuous_toReal.comp continuous_fst).add (continuous_toReal.comp continuous_snd)
  exact isClosed_singleton.preimage hcont

/-- Every subset of the anti-diagonal is closed in the Sorgenfrey plane
$\mathbb{R}_{\ell} \times \mathbb{R}_{\ell}$ (so the anti-diagonal is a closed discrete subspace).
-/
theorem isClosed_of_subset_antiDiagonal {A : Set (SorgenfreyLine × SorgenfreyLine)}
    (hA : A ⊆ antiDiagonal) : IsClosed A := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro p hp
  by_cases hpL : p ∈ antiDiagonal
  · have hlt₁ : p.1 < p.1 + ofReal 1 := by
      rw [← toReal_lt_toReal, toReal_add, toReal_ofReal]
      linarith
    have hlt₂ : p.2 < p.2 + ofReal 1 := by
      rw [← toReal_lt_toReal, toReal_add, toReal_ofReal]
      linarith
    refine ⟨Set.Ico p.1 (p.1 + ofReal 1) ×ˢ Set.Ico p.2 (p.2 + ofReal 1), ?_,
      (isOpen_Ico _ _).prod (isOpen_Ico _ _),
      ⟨Set.left_mem_Ico.mpr hlt₁, Set.left_mem_Ico.mpr hlt₂⟩⟩
    intro q ⟨hq₁, hq₂⟩ hqA
    have hqL : q ∈ antiDiagonal := hA hqA
    have h1 : p.1.toReal ≤ q.1.toReal := hq₁.1
    have h2 : p.2.toReal ≤ q.2.toReal := hq₂.1
    have hp_sum : p.1.toReal + p.2.toReal = 0 := hpL
    have hq_sum : q.1.toReal + q.2.toReal = 0 := hqL
    have heq₁ : p.1 = q.1 := SorgenfreyLine.ext (by linarith)
    have heq₂ : p.2 = q.2 := SorgenfreyLine.ext (by linarith)
    exact hp (Prod.ext heq₁ heq₂ ▸ hqA)
  · exact ⟨antiDiagonalᶜ, fun _ hx hxa ↦ hx (hA hxa), isClosed_antiDiagonal.isOpen_compl, hpL⟩

/-- The Sorgenfrey plane $\mathbb{R}_{\ell} \times \mathbb{R}_{\ell}$ is not a normal space
(Jones's cardinality obstruction along the closed discrete anti-diagonal). -/
theorem not_normalSpace_prod : ¬ NormalSpace (SorgenfreyLine × SorgenfreyLine) := by
  intro hnorm
  let diagPt : ℝ → SorgenfreyLine × SorgenfreyLine := fun x ↦ (ofReal x, ofReal (-x))
  have hdiag_mem : ∀ x : ℝ, diagPt x ∈ antiDiagonal := fun x ↦ by
    simp [diagPt]
  let A : Set ℝ → Set (SorgenfreyLine × SorgenfreyLine) := fun S ↦ diagPt '' S
  let B : Set ℝ → Set (SorgenfreyLine × SorgenfreyLine) := fun S ↦ diagPt '' Sᶜ
  have hA_closed : ∀ S : Set ℝ, IsClosed (A S) := fun S ↦
    isClosed_of_subset_antiDiagonal (by rintro _ ⟨x, _, rfl⟩; exact hdiag_mem x)
  have hB_closed : ∀ S : Set ℝ, IsClosed (B S) := fun S ↦
    isClosed_of_subset_antiDiagonal (by rintro _ ⟨x, _, rfl⟩; exact hdiag_mem x)
  have hAB_disj : ∀ S : Set ℝ, Disjoint (A S) (B S) := fun S ↦ by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hxS, rfl⟩ ⟨y, hyS, hxy⟩
    have hxeq : x = y := by
      have h1 : (diagPt y).1.toReal = (diagPt x).1.toReal := congrArg (fun p ↦ p.1.toReal) hxy
      simpa [diagPt] using h1.symm
    exact hyS (hxeq ▸ hxS)
  have hsep : ∀ S : Set ℝ, ∃ U V : Set (SorgenfreyLine × SorgenfreyLine),
      IsOpen U ∧ IsOpen V ∧ A S ⊆ U ∧ B S ⊆ V ∧ Disjoint U V :=
    fun S ↦ normal_separation (hA_closed S) (hB_closed S) (hAB_disj S)
  choose U V hUo hVo hAU hBV hUV using hsep
  let ratPt : ℚ × ℚ → SorgenfreyLine × SorgenfreyLine :=
    fun q ↦ (ofReal (q.1 : ℝ), ofReal (q.2 : ℝ))
  let Φ : Set ℝ → Set (ℚ × ℚ) := fun S ↦ {q | ratPt q ∈ U S}
  have hΦ_inj : Function.Injective Φ := by
    intro S T hST
    ext x
    constructor
    · intro hxS
      by_contra hxT
      have hpU : diagPt x ∈ U S := hAU S ⟨x, hxS, rfl⟩
      have hpV : diagPt x ∈ V T := hBV T ⟨x, hxT, rfl⟩
      obtain ⟨W₁, W₂, hW₁o, hW₂o, hxW₁, hxW₂, hWsub⟩ :=
        isOpen_prod_iff.mp ((hUo S).inter (hVo T)) (diagPt x).1 (diagPt x).2 ⟨hpU, hpV⟩
      obtain ⟨c₁, hc₁, hcsub₁⟩ := isOpen_iff_forall_exists_Ico.mp hW₁o (diagPt x).1 hxW₁
      obtain ⟨c₂, hc₂, hcsub₂⟩ := isOpen_iff_forall_exists_Ico.mp hW₂o (diagPt x).2 hxW₂
      obtain ⟨q₁, hxq₁, hq₁c⟩ := exists_rat_btwn (toReal_lt_toReal.mpr hc₁)
      obtain ⟨q₂, hxq₂, hq₂c⟩ := exists_rat_btwn (toReal_lt_toReal.mpr hc₂)
      have hrat_mem : ratPt (q₁, q₂) ∈ U S ∩ V T := by
        refine hWsub (Set.mk_mem_prod (hcsub₁ ⟨?_, hq₁c⟩) (hcsub₂ ⟨?_, hq₂c⟩))
        · exact ofReal_le_ofReal.mpr (by simpa [diagPt] using hxq₁.le)
        · exact ofReal_le_ofReal.mpr (by simpa [diagPt] using hxq₂.le)
      have hqS : (q₁, q₂) ∈ Φ S := hrat_mem.1
      rw [hST] at hqS
      exact Set.disjoint_left.mp (hUV T) hqS hrat_mem.2
    · intro hxT
      by_contra hxS
      have hpU : diagPt x ∈ U T := hAU T ⟨x, hxT, rfl⟩
      have hpV : diagPt x ∈ V S := hBV S ⟨x, hxS, rfl⟩
      obtain ⟨W₁, W₂, hW₁o, hW₂o, hxW₁, hxW₂, hWsub⟩ :=
        isOpen_prod_iff.mp ((hUo T).inter (hVo S)) (diagPt x).1 (diagPt x).2 ⟨hpU, hpV⟩
      obtain ⟨c₁, hc₁, hcsub₁⟩ := isOpen_iff_forall_exists_Ico.mp hW₁o (diagPt x).1 hxW₁
      obtain ⟨c₂, hc₂, hcsub₂⟩ := isOpen_iff_forall_exists_Ico.mp hW₂o (diagPt x).2 hxW₂
      obtain ⟨q₁, hxq₁, hq₁c⟩ := exists_rat_btwn (toReal_lt_toReal.mpr hc₁)
      obtain ⟨q₂, hxq₂, hq₂c⟩ := exists_rat_btwn (toReal_lt_toReal.mpr hc₂)
      have hrat_mem : ratPt (q₁, q₂) ∈ U T ∩ V S := by
        refine hWsub (Set.mk_mem_prod (hcsub₁ ⟨?_, hq₁c⟩) (hcsub₂ ⟨?_, hq₂c⟩))
        · exact ofReal_le_ofReal.mpr (by simpa [diagPt] using hxq₁.le)
        · exact ofReal_le_ofReal.mpr (by simpa [diagPt] using hxq₂.le)
      have hqT : (q₁, q₂) ∈ Φ T := hrat_mem.1
      rw [← hST] at hqT
      exact Set.disjoint_left.mp (hUV S) hqT hrat_mem.2
  have hcard_le : #(Set ℝ) ≤ #(Set (ℚ × ℚ)) := Cardinal.mk_le_of_injective hΦ_inj
  have hcard_pow : #(Set (ℚ × ℚ)) ≤ (2 : Cardinal.{0}) ^ (ℵ₀ : Cardinal.{0}) := by
    simp [Cardinal.mk_set]
  have hcard_real : (2 : Cardinal.{0}) ^ (ℵ₀ : Cardinal.{0}) = #ℝ := by
    rw [Cardinal.mk_real]
    rfl
  have hlt : #ℝ < #(Set ℝ) := by
    simp only [Cardinal.mk_set]
    exact Cardinal.cantor #ℝ
  exact not_lt_of_ge (hcard_le.trans (hcard_pow.trans_eq hcard_real)) hlt

end TopologicalSpace.SorgenfreyLine
