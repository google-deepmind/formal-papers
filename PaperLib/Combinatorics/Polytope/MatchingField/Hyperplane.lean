module

public import PaperLib.Combinatorics.Polytope.MatchingField.Basic
public import Mathlib.Data.Fin.Tuple.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.WithTop
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith

/-!
# Tropical Projective Space, Tropical Hyperplanes, Cramer Rule, and Fink–Rincón Bijection

Finite tropical projective space, max- and min-tropical hyperplanes, sectors, facets, incidence and
negation dualities, general position, labeled combinatorial types, the tropical Cramer rule and
spanned tropical hyperplanes, and the Fink–Rincón bijection.

## Main definitions

- `PaperLib.MatchingField.tropProjSetoid`, `PaperLib.MatchingField.TropProjFin`,
  `PaperLib.MatchingField.tropChart`, `PaperLib.MatchingField.tropChartEquiv`: finite tropical
  projective space and its affine chart.
- `PaperLib.MatchingField.maxTropSector`, `PaperLib.MatchingField.minTropSector`,
  `PaperLib.MatchingField.maxTropHyperplane`, `PaperLib.MatchingField.minTropHyperplane`,
  `PaperLib.MatchingField.maxTropFacet`, `PaperLib.MatchingField.minTropFacet`: sectors,
  hyperplanes, and facets.
- `PaperLib.MatchingField.IsMaxGeneralPosition`, `PaperLib.MatchingField.IsMinGeneralPosition`,
  `PaperLib.MatchingField.PointType`, `PaperLib.MatchingField.maxTropArrangementType`,
  `PaperLib.MatchingField.combinatorialTypes`: general position and labeled combinatorial types.
- `PaperLib.MatchingField.tropCramerVec`, `PaperLib.MatchingField.tropCramerPt`,
  `PaperLib.MatchingField.spannedMinTropHyperplane`,
  `PaperLib.MatchingField.spannedMaxTropHyperplane`,
  `PaperLib.MatchingField.pointedCoherentMatchingFieldsEquivCombinatorialTypes`.

## Main results

- `PaperLib.MatchingField.mem_maxTropHyperplane_iff_mem_minTropHyperplane`,
  `PaperLib.MatchingField.mem_minTropHyperplane_iff_neg_mem_maxTropHyperplane`: incidence and
  negation dualities.
- `PaperLib.MatchingField.tropCramerPt_mem_maxTropHyperplane`,
  `PaperLib.MatchingField.iInter_maxTropHyperplane_eq_singleton`,
  `PaperLib.MatchingField.iInter_minTropHyperplane_eq_singleton`: tropical Cramer rule.
- `PaperLib.MatchingField.card_combinatorialTypes_eq_card_pointed`: Fink–Rincón enumeration theorem.

## References

- M. Develin and B. Sturmfels, *Tropical convexity*, Documenta Mathematica (2004),
  doi:10.4171/dm/154.
- A. Fink and F. Rincón, *Stiefel tropical linear spaces*, Journal of Combinatorial Theory,
  Series A (2015), doi:10.1016/j.jcta.2015.06.001.
- B. Sturmfels and A. Zelevinsky, *Maximal Minors and Their Leading Terms*, Advances in
  Mathematics (1993), doi:10.1006/aima.1993.1013.
- D. Maclagan and B. Sturmfels, *Introduction to Tropical Geometry*, American Mathematical Society
  (2015), doi:10.1090/gsm/161.
-/

public section

open scoped BigOperators

namespace PaperLib.MatchingField

/-! ### Finite Tropical Projective Space and Affine Chart -/

/-- Equivalence relation on `Fin (d + 1) → ℝ` identifying vectors that differ by a constant shift
across all coordinates. -/
def tropProjSetoid (d : ℕ) : Setoid (Fin (d + 1) → ℝ) where
  r x y := ∃ c : ℝ, ∀ i : Fin (d + 1), x i - y i = c
  iseqv :=
    { refl := fun _ ↦ ⟨0, fun _ ↦ sub_self _⟩
      symm := fun ⟨c, hc⟩ ↦ ⟨-c, fun i ↦ by linarith [hc i]⟩
      trans := fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ ⟨c₁ + c₂, fun i ↦ by linarith [h₁ i, h₂ i]⟩ }

theorem tropProjSetoid_iff {d : ℕ} {x y : Fin (d + 1) → ℝ} :
    (tropProjSetoid d).r x y ↔ ∃ c : ℝ, ∀ i : Fin (d + 1), x i - y i = c := by rfl

/-- The `d`-dimensional finite tropical projective space, defined as the quotient of
`Fin (d + 1) → ℝ` by constant coordinate shifts. -/
abbrev TropProjFin (d : ℕ) := Quotient (tropProjSetoid d)

/-- Canonical projection from homogeneous coordinates `Fin (d + 1) → ℝ` to `TropProjFin d`. -/
@[expose] def TropProjFin.mk {d : ℕ} (x : Fin (d + 1) → ℝ) : TropProjFin d :=
  Quotient.mk (tropProjSetoid d) x

theorem TropProjFin.mk_def {d : ℕ} (x : Fin (d + 1) → ℝ) :
    TropProjFin.mk x = Quotient.mk (tropProjSetoid d) x := by rfl

theorem TropProjFin.mk_eq_mk_iff {d : ℕ} {x y : Fin (d + 1) → ℝ} :
    TropProjFin.mk x = TropProjFin.mk y ↔ ∃ c : ℝ, ∀ i : Fin (d + 1), x i - y i = c := Quotient.eq

theorem TropProjFin.exists_mk {d : ℕ} (q : TropProjFin d) :
    ∃ x : Fin (d + 1) → ℝ, TropProjFin.mk x = q := Quotient.exists_rep q

/-- Coordinatewise negation on `TropProjFin d`. -/
def TropProjFin.neg {d : ℕ} : TropProjFin d → TropProjFin d :=
  Quotient.lift (fun x ↦ TropProjFin.mk (-x)) fun _ _ ⟨c, hc⟩ ↦
    TropProjFin.mk_eq_mk_iff.mpr ⟨-c, fun i ↦ by simp only [Pi.neg_apply]; linarith [hc i]⟩

@[simp] theorem TropProjFin.neg_mk {d : ℕ} (x : Fin (d + 1) → ℝ) :
    TropProjFin.neg (TropProjFin.mk x) = TropProjFin.mk (-x) := by rfl

@[simp] theorem TropProjFin.neg_neg {d : ℕ} (x : TropProjFin d) :
    TropProjFin.neg (TropProjFin.neg x) = x := by
  obtain ⟨v, rfl⟩ := TropProjFin.exists_mk x; simp [TropProjFin.neg_mk]

/-- Coordinatewise negation on `TropProjFin d` is injective. -/
theorem TropProjFin.neg_injective {d : ℕ} : Function.Injective (TropProjFin.neg (d := d)) :=
  fun _ _ h ↦ by simpa using congrArg TropProjFin.neg h

/-- Affine chart embedding `Fin d → ℝ` into `Fin (d + 1) → ℝ` by appending `0` in the last
coordinate. -/
def tropChart (d : ℕ) : (Fin d → ℝ) → Fin (d + 1) → ℝ := fun x ↦ Fin.snoc x 0

theorem tropChart_def (d : ℕ) (x : Fin d → ℝ) : tropChart d x = Fin.snoc x 0 := by rfl

@[simp] theorem tropChart_castSucc {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    tropChart d x i.castSucc = x i := by simp [tropChart]

@[simp] theorem tropChart_last {d : ℕ} (x : Fin d → ℝ) : tropChart d x (Fin.last d) = 0 := by
  simp [tropChart]

/-- Canonical equivalence between `Fin d → ℝ` and `TropProjFin d` via the affine chart with last
coordinate normalized to `0`. -/
def tropChartEquiv (d : ℕ) : (Fin d → ℝ) ≃ TropProjFin d where
  toFun x := TropProjFin.mk (tropChart d x)
  invFun := Quotient.lift (fun x i ↦ x i.castSucc - x (Fin.last d)) fun _ _ ⟨_, hc⟩ ↦ by
    funext i; linarith [hc i.castSucc, hc (Fin.last d)]
  left_inv x := funext fun i ↦ by
    change tropChart d x i.castSucc - tropChart d x (Fin.last d) = x i; simp
  right_inv q := by
    obtain ⟨x, rfl⟩ := TropProjFin.exists_mk q
    refine TropProjFin.mk_eq_mk_iff.mpr ⟨-x (Fin.last d), Fin.lastCases (by simp) fun i ↦ ?_⟩
    change tropChart d (fun k ↦ x k.castSucc - x (Fin.last d)) i.castSucc - x i.castSucc = _; simp

@[simp] theorem tropChartEquiv_apply {d : ℕ} (x : Fin d → ℝ) :
    tropChartEquiv d x = TropProjFin.mk (tropChart d x) := by rfl

@[simp] theorem tropChartEquiv_symm_mk {d : ℕ} (x : Fin (d + 1) → ℝ) (i : Fin d) :
    (tropChartEquiv d).symm (TropProjFin.mk x) i = x i.castSucc - x (Fin.last d) := by rfl

/-- Canonical normalized representative of a point in `TropProjFin d`, with last coordinate `0`. -/
def TropProjFin.rep {d : ℕ} (p : TropProjFin d) : Fin (d + 1) → ℝ :=
  tropChart d ((tropChartEquiv d).symm p)

theorem TropProjFin.rep_def {d : ℕ} (p : TropProjFin d) :
    p.rep = tropChart d ((tropChartEquiv d).symm p) := by rfl

@[simp] theorem TropProjFin.mk_rep {d : ℕ} (p : TropProjFin d) : TropProjFin.mk p.rep = p := by
  exact (tropChartEquiv d).apply_symm_apply p

@[simp] theorem TropProjFin.rep_last {d : ℕ} (p : TropProjFin d) : p.rep (Fin.last d) = 0 := by
  exact tropChart_last _

/-! ### Max- and Min-Tropical Sectors, Hyperplanes, Facets, and Duality -/

/-- The `i`-th closed sector of the max-tropical hyperplane with apex `u`. -/
def maxTropSector {d : ℕ} (i : Fin (d + 1)) (u : TropProjFin d) : Set (TropProjFin d) :=
  {x : TropProjFin d | Quotient.liftOn u
    (fun uv ↦ Quotient.liftOn x (fun xv ↦ ∀ j : Fin (d + 1), xv j - uv j ≤ xv i - uv i)
      fun _ _ ⟨_, h⟩ ↦ propext
        ⟨fun hx j ↦ by linarith [hx j, h j, h i], fun hx j ↦ by linarith [hx j, h j, h i]⟩)
    fun _ _ ⟨_, h⟩ ↦ by
      obtain ⟨xv, rfl⟩ := TropProjFin.exists_mk x
      exact propext
        ⟨fun hx j ↦ by linarith [hx j, h j, h i], fun hx j ↦ by linarith [hx j, h j, h i]⟩}

theorem mem_maxTropSector_mk_iff {d : ℕ} (i : Fin (d + 1)) (x u : Fin (d + 1) → ℝ) :
    TropProjFin.mk x ∈ maxTropSector i (TropProjFin.mk u) ↔
      ∀ j : Fin (d + 1), x j - u j ≤ x i - u i := by rfl

/-- The `i`-th closed sector of the min-tropical hyperplane with apex `u`. -/
def minTropSector {d : ℕ} (i : Fin (d + 1)) (u : TropProjFin d) : Set (TropProjFin d) :=
  {x : TropProjFin d | u ∈ maxTropSector i x}

theorem mem_minTropSector_mk_iff {d : ℕ} (i : Fin (d + 1)) (x u : Fin (d + 1) → ℝ) :
    TropProjFin.mk x ∈ minTropSector i (TropProjFin.mk u) ↔
      ∀ j : Fin (d + 1), x i - u i ≤ x j - u j := by
  exact ⟨fun h j ↦ by linarith [h j], fun h j ↦ by linarith [h j]⟩

/-- Every point lies in at least one closed sector of any max-tropical hyperplane. -/
theorem exists_mem_maxTropSector {d : ℕ} (x u : TropProjFin d) :
    ∃ i : Fin (d + 1), x ∈ maxTropSector i u := by
  obtain ⟨xv, rfl⟩ := TropProjFin.exists_mk x; obtain ⟨uv, rfl⟩ := TropProjFin.exists_mk u
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (d + 1)))
    (fun j ↦ xv j - uv j) ⟨0, Finset.mem_univ 0⟩
  exact ⟨i, fun j ↦ hi j (Finset.mem_univ j)⟩

/-- Every point lies in at least one closed sector of any min-tropical hyperplane. -/
theorem exists_mem_minTropSector {d : ℕ} (x u : TropProjFin d) :
    ∃ i : Fin (d + 1), x ∈ minTropSector i u := exists_mem_maxTropSector u x

/-- The max-tropical hyperplane with apex `u` in `TropProjFin d`. -/
def maxTropHyperplane {d : ℕ} (u : TropProjFin d) : Set (TropProjFin d) :=
  {x | ∃ i j : Fin (d + 1), i ≠ j ∧ x ∈ maxTropSector i u ∧ x ∈ maxTropSector j u}

theorem mem_maxTropHyperplane_iff {d : ℕ} {x u : TropProjFin d} :
    x ∈ maxTropHyperplane u ↔
      ∃ i j : Fin (d + 1), i ≠ j ∧ x ∈ maxTropSector i u ∧ x ∈ maxTropSector j u := by rfl

/-- The min-tropical hyperplane with apex `u` in `TropProjFin d`. -/
def minTropHyperplane {d : ℕ} (u : TropProjFin d) : Set (TropProjFin d) :=
  {x | ∃ i j : Fin (d + 1), i ≠ j ∧ x ∈ minTropSector i u ∧ x ∈ minTropSector j u}

theorem mem_minTropHyperplane_iff {d : ℕ} {x u : TropProjFin d} :
    x ∈ minTropHyperplane u ↔
      ∃ i j : Fin (d + 1), i ≠ j ∧ x ∈ minTropSector i u ∧ x ∈ minTropSector j u := by rfl

/-- The `(i, j)`-facet of the max-tropical hyperplane with apex `u`. -/
def maxTropFacet {d : ℕ} (i j : Fin (d + 1)) (u : TropProjFin d) : Set (TropProjFin d) :=
  maxTropSector i u ∩ maxTropSector j u

theorem mem_maxTropFacet_iff {d : ℕ} {i j : Fin (d + 1)} {x u : TropProjFin d} :
    x ∈ maxTropFacet i j u ↔ x ∈ maxTropSector i u ∧ x ∈ maxTropSector j u := by rfl

/-- The `(i, j)`-facet of the min-tropical hyperplane with apex `u`. -/
def minTropFacet {d : ℕ} (i j : Fin (d + 1)) (u : TropProjFin d) : Set (TropProjFin d) :=
  minTropSector i u ∩ minTropSector j u

theorem mem_minTropFacet_iff {d : ℕ} {i j : Fin (d + 1)} {x u : TropProjFin d} :
    x ∈ minTropFacet i j u ↔ x ∈ minTropSector i u ∧ x ∈ minTropSector j u := by rfl

/-- Point–hyperplane sector duality between max- and min-tropical sectors. -/
theorem mem_maxTropSector_iff_mem_minTropSector {d : ℕ} (x u : TropProjFin d)
    (i : Fin (d + 1)) : x ∈ maxTropSector i u ↔ u ∈ minTropSector i x := by rfl

/-- Point–hyperplane incidence duality between max- and min-tropical hyperplanes. -/
theorem mem_maxTropHyperplane_iff_mem_minTropHyperplane {d : ℕ} (x u : TropProjFin d) :
    x ∈ maxTropHyperplane u ↔ u ∈ minTropHyperplane x := by rfl

/-- Negation duality between min- and max-tropical sectors. -/
theorem mem_minTropSector_iff_neg_mem_maxTropSector {d : ℕ} (x u : TropProjFin d)
    (i : Fin (d + 1)) :
    x ∈ minTropSector i u ↔ TropProjFin.neg x ∈ maxTropSector i (TropProjFin.neg u) := by
  obtain ⟨xv, rfl⟩ := TropProjFin.exists_mk x; obtain ⟨uv, rfl⟩ := TropProjFin.exists_mk u
  simp only [TropProjFin.neg_mk, mem_minTropSector_mk_iff, mem_maxTropSector_mk_iff, Pi.neg_apply]
  exact ⟨fun h j ↦ by linarith [h j], fun h j ↦ by linarith [h j]⟩

/-- Negation duality between min- and max-tropical hyperplanes. -/
theorem mem_minTropHyperplane_iff_neg_mem_maxTropHyperplane {d : ℕ} (x u : TropProjFin d) :
    x ∈ minTropHyperplane u ↔ TropProjFin.neg x ∈ maxTropHyperplane (TropProjFin.neg u) := by
  simp only [mem_minTropHyperplane_iff, mem_maxTropHyperplane_iff,
    mem_minTropSector_iff_neg_mem_maxTropSector]

/-! ### General Position and Labeled Combinatorial Types -/

private lemma fin_add_cases_or {r n : ℕ} (x : Fin (r + n)) :
    (∃ a : Fin r, x = Fin.castAdd n a) ∨ (∃ b : Fin n, x = Fin.natAdd r b) :=
  Fin.addCases (m := r) (n := n) (fun a ↦ Or.inl ⟨a, rfl⟩) (fun b ↦ Or.inr ⟨b, rfl⟩) x

private theorem isRealizedBy_pointedAugment_row_shift {n r : ℕ} {Λ : MatchingField (r + n) r}
    {B B' : Matrix (Fin n) (Fin r) ℝ} {c : Fin n → ℝ} (hc : ∀ i j, B' i j = B i j + c i) :
    Λ.IsRealizedBy (Matrix.pointedAugment (B'.map WithBot.some)) ↔
      Λ.IsRealizedBy (Matrix.pointedAugment (B.map WithBot.some)) := by
  have haux : ∀ (M₁ M₂ : Matrix (Fin n) (Fin r) ℝ) (s : Fin n → ℝ),
      (∀ i j, M₂ i j = M₁ i j + s i) →
      Λ.IsRealizedBy (Matrix.pointedAugment (M₁.map WithBot.some)) →
      Λ.IsRealizedBy (Matrix.pointedAugment (M₂.map WithBot.some)) := fun M₁ M₂ s hs hM₁ I ↦ by
    let sh (a : Fin r) : ℝ := Fin.addCases (fun _ ↦ 0) s (I.val.orderEmbOfFin I.property a)
    have hwt : ∀ σ : Equiv.Perm (Fin r),
        matchingWeight (Matrix.pointedAugment (M₂.map WithBot.some)) I σ =
          matchingWeight (Matrix.pointedAugment (M₁.map WithBot.some)) I σ +
            ((∑ a : Fin r, sh a : ℝ) : WithBot ℝ) := fun σ ↦ by
      rw [matchingWeight_def, matchingWeight_def, WithBot.coe_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rcases fin_add_cases_or (I.val.orderEmbOfFin I.property a) with ⟨j, hj⟩ | ⟨b, hb⟩
      · simp [sh, hj, Matrix.pointedAugment_castAdd]
      · simp [sh, hb, Matrix.pointedAugment_natAdd, hs b (σ a), WithBot.coe_add]
    obtain ⟨hfin, hmax⟩ := hM₁ I
    refine ⟨by rw [hwt]; exact WithBot.add_ne_bot.mpr ⟨hfin, WithBot.coe_ne_bot⟩, fun σ hne ↦ ?_⟩
    rw [hwt σ, hwt (Λ I)]; obtain ⟨y, hy⟩ := WithBot.ne_bot_iff_exists.mp hfin
    have hlt := hmax σ hne; rw [← hy] at hlt ⊢
    cases h1 : matchingWeight (Matrix.pointedAugment (M₁.map WithBot.some)) I σ with
    | bot => rw [WithBot.bot_add, ← WithBot.coe_add]; exact WithBot.bot_lt_coe _
    | coe x =>
      rw [h1, WithBot.coe_lt_coe] at hlt
      rw [← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_lt_coe]; linarith
  exact ⟨haux B' B (fun i ↦ -c i) (fun i j ↦ by linarith [hc i j]), haux B B' c hc⟩

private theorem isTropGeneric_pointedAugment_row_shift {n r : ℕ}
    {B B' : Matrix (Fin n) (Fin r) ℝ} {c : Fin n → ℝ} (hc : ∀ i j, B' i j = B i j + c i) :
    Matrix.IsTropGeneric (Matrix.pointedAugment (B'.map WithBot.some)) ↔
      Matrix.IsTropGeneric (Matrix.pointedAugment (B.map WithBot.some)) := by
  simp only [isTropGeneric_iff_exists_isRealizedBy, isRealizedBy_pointedAugment_row_shift hc]

/-- A sequence of `n` points in `TropProjFin d` is in max-general position if the pointed
augmentation of `-U` is tropically generic for some (equivalently every) representative matrix `U`.
-/
@[expose] def IsMaxGeneralPosition {n d : ℕ} (u : Fin n → TropProjFin d) : Prop :=
  ∃ U : Matrix (Fin n) (Fin (d + 1)) ℝ,
    (∀ i : Fin n, TropProjFin.mk (U i) = u i) ∧
    Matrix.IsTropGeneric (Matrix.pointedAugment ((-U).map WithBot.some))

/-- Max-general position is independent of the choice of representative matrix. -/
theorem isMaxGeneralPosition_iff_of_mk {n d : ℕ} {u : Fin n → TropProjFin d}
    {U : Matrix (Fin n) (Fin (d + 1)) ℝ} (hU : ∀ i : Fin n, TropProjFin.mk (U i) = u i) :
    IsMaxGeneralPosition u ↔
      Matrix.IsTropGeneric (Matrix.pointedAugment ((-U).map WithBot.some)) := by
  refine ⟨fun ⟨U', hU', hgen⟩ ↦ ?_, fun hgen ↦ ⟨U, hU, hgen⟩⟩
  have hshift : ∀ i : Fin n, ∃ c : ℝ, ∀ j : Fin (d + 1), (-U) i j = (-U') i j + c := fun i ↦
    let ⟨c, hc⟩ := TropProjFin.mk_eq_mk_iff.mp ((hU' i).trans (hU i).symm)
    ⟨c, fun j ↦ by simp only [Matrix.neg_apply]; linarith [hc j]⟩
  exact (isTropGeneric_pointedAugment_row_shift (c := fun i ↦ Classical.choose (hshift i))
    (fun i j ↦ Classical.choose_spec (hshift i) j)).mpr hgen

/-- Characterization of max-general position via all representative matrices. -/
theorem isMaxGeneralPosition_iff_forall {n d : ℕ} (u : Fin n → TropProjFin d) :
    IsMaxGeneralPosition u ↔
      ∀ U : Matrix (Fin n) (Fin (d + 1)) ℝ,
        (∀ i : Fin n, TropProjFin.mk (U i) = u i) →
        Matrix.IsTropGeneric (Matrix.pointedAugment ((-U).map WithBot.some)) :=
  ⟨fun h _ hU ↦ (isMaxGeneralPosition_iff_of_mk hU).mp h,
   fun h ↦ (isMaxGeneralPosition_iff_of_mk (U := Matrix.of fun i j ↦ (u i).rep j)
     (fun i ↦ TropProjFin.mk_rep (u i))).mpr (h _ fun i ↦ TropProjFin.mk_rep (u i))⟩

/-- A sequence of `n` points in `TropProjFin d` is in min-general position if its negation is in
max-general position. -/
@[expose] def IsMinGeneralPosition {n d : ℕ} (u : Fin n → TropProjFin d) : Prop :=
  IsMaxGeneralPosition (fun i ↦ TropProjFin.neg (u i))

theorem isMinGeneralPosition_def {n d : ℕ} (u : Fin n → TropProjFin d) :
    IsMinGeneralPosition u ↔ IsMaxGeneralPosition (fun i ↦ TropProjFin.neg (u i)) := by rfl

/-- Min-general position is equivalent to tropical genericity of the pointed augmentation of any
representative matrix `U`. -/
theorem isMinGeneralPosition_iff_of_mk {n d : ℕ} {u : Fin n → TropProjFin d}
    {U : Matrix (Fin n) (Fin (d + 1)) ℝ} (hU : ∀ i : Fin n, TropProjFin.mk (U i) = u i) :
    IsMinGeneralPosition u ↔
      Matrix.IsTropGeneric (Matrix.pointedAugment (U.map WithBot.some)) := by
  have hneg : ∀ i : Fin n, TropProjFin.mk ((-U) i) = TropProjFin.neg (u i) := fun i ↦ by
    rw [← hU i, TropProjFin.neg_mk]; rfl
  rw [isMinGeneralPosition_def, isMaxGeneralPosition_iff_of_mk hneg, neg_neg]

/-- The combinatorial type of a point relative to an arrangement of `n` tropical hyperplanes in
`TropProjFin d`, recording for each sector index the subset of hyperplanes whose sector contains
the point. -/
abbrev PointType (n d : ℕ) := Fin (d + 1) → Finset (Fin n)

/-- The point type of `x` with respect to the arrangement of max-tropical hyperplanes with apices
`u`. -/
noncomputable def maxTropPointType {n d : ℕ} (u : Fin n → TropProjFin d) (x : TropProjFin d) :
    PointType n d := by
  classical exact fun j ↦ Finset.univ.filter fun k : Fin n ↦ x ∈ maxTropSector j (u k)

@[simp] theorem mem_maxTropPointType_iff {n d : ℕ} (u : Fin n → TropProjFin d) (x : TropProjFin d)
    (j : Fin (d + 1)) (k : Fin n) : k ∈ maxTropPointType u x j ↔ x ∈ maxTropSector j (u k) := by
  classical simp [maxTropPointType]

/-- The point type of `x` with respect to the arrangement of min-tropical hyperplanes with apices
`u`. -/
noncomputable def minTropPointType {n d : ℕ} (u : Fin n → TropProjFin d) (x : TropProjFin d) :
    PointType n d := by
  classical exact fun j ↦ Finset.univ.filter fun k : Fin n ↦ x ∈ minTropSector j (u k)

@[simp] theorem mem_minTropPointType_iff {n d : ℕ} (u : Fin n → TropProjFin d) (x : TropProjFin d)
    (j : Fin (d + 1)) (k : Fin n) : k ∈ minTropPointType u x j ↔ x ∈ minTropSector j (u k) := by
  classical simp [minTropPointType]

/-- The labeled combinatorial type of the max-tropical hyperplane arrangement with apices `u`. -/
noncomputable def maxTropArrangementType {n d : ℕ} (u : Fin n → TropProjFin d) :
    Finset (PointType n d) := by
  classical exact Finset.univ.filter fun T ↦ ∃ x : TropProjFin d, maxTropPointType u x = T

theorem mem_maxTropArrangementType_iff {n d : ℕ} (u : Fin n → TropProjFin d)
    (T : PointType n d) :
    T ∈ maxTropArrangementType u ↔ ∃ x : TropProjFin d, maxTropPointType u x = T := by
  classical simp [maxTropArrangementType]

/-- The finite set of all labeled combinatorial types of arrangements of `n` max-tropical
hyperplanes in general position in `TropProjFin d`. -/
noncomputable def combinatorialTypes (n d : ℕ) : Finset (Finset (PointType n d)) := by
  classical exact Finset.univ.filter fun C ↦
    ∃ u : Fin n → TropProjFin d, IsMaxGeneralPosition u ∧ maxTropArrangementType u = C

theorem mem_combinatorialTypes_iff {n d : ℕ} (C : Finset (PointType n d)) :
    C ∈ combinatorialTypes n d ↔
      ∃ u : Fin n → TropProjFin d, IsMaxGeneralPosition u ∧ maxTropArrangementType u = C := by
  classical simp [combinatorialTypes]

/-! ### Tropical Cramer Rule and Spanned Tropical Hyperplanes -/

/-- The tropical Cramer vector of a `d × (d + 1)` real matrix `A`: its `j`-th entry is the real
tropical permanent of the `d × d` submatrix obtained by deleting column `j`. -/
noncomputable def tropCramerVec {d : ℕ} (A : Matrix (Fin d) (Fin (d + 1)) ℝ) : Fin (d + 1) → ℝ :=
  fun j ↦ Finset.univ.sup' ⟨1, Finset.mem_univ 1⟩
    fun σ : Equiv.Perm (Fin d) ↦ ∑ i : Fin d, A i (j.succAbove (σ i))

theorem tropCramerVec_def {d : ℕ} (A : Matrix (Fin d) (Fin (d + 1)) ℝ) (j : Fin (d + 1)) :
    tropCramerVec A j = Finset.univ.sup' ⟨1, Finset.mem_univ 1⟩
      fun σ : Equiv.Perm (Fin d) ↦ ∑ i : Fin d, A i (j.succAbove (σ i)) := by rfl

/-- Coercing `tropCramerVec A j` into `WithBot ℝ` yields the tropical permanent of the submatrix
obtained by deleting column `j`. -/
theorem tropCramerVec_coe_eq_tropPerm {d : ℕ} (A : Matrix (Fin d) (Fin (d + 1)) ℝ)
    (j : Fin (d + 1)) :
    ((tropCramerVec A j : ℝ) : WithBot ℝ) =
      Matrix.tropPerm ((A.submatrix id j.succAbove).map WithBot.some) := by
  refine le_antisymm ?_ (Matrix.tropPerm_le _ fun σ ↦ ?_)
  · obtain ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_sup' ⟨1, Finset.mem_univ 1⟩
      (fun σ : Equiv.Perm (Fin d) ↦ ∑ i : Fin d, A i (j.succAbove (σ i)))
    rw [tropCramerVec_def, hσ, WithBot.coe_sum]
    exact Matrix.le_tropPerm ((A.submatrix id j.succAbove).map WithBot.some) σ
  · change (∑ i : Fin d, ((A i (j.succAbove (σ i)) : ℝ) : WithBot ℝ)) ≤ _
    rw [← WithBot.coe_sum, WithBot.coe_le_coe, tropCramerVec_def]
    exact Finset.le_sup' (f := fun τ : Equiv.Perm (Fin d) ↦ ∑ i, A i (j.succAbove (τ i)))
      (Finset.mem_univ σ)

/-- Adding a constant `c i` to row `i` of `A` shifts every entry of `tropCramerVec A` by
`∑ i, c i`. -/
theorem tropCramerVec_row_shift {d : ℕ} {A A' : Matrix (Fin d) (Fin (d + 1)) ℝ} {c : Fin d → ℝ}
    (hc : ∀ i j, A' i j = A i j + c i) (j : Fin (d + 1)) :
    tropCramerVec A' j = tropCramerVec A j + ∑ i : Fin d, c i := by
  have hsum : ∀ σ : Equiv.Perm (Fin d), ∑ i, A' i (j.succAbove (σ i)) =
      (∑ i, A i (j.succAbove (σ i))) + ∑ i, c i := fun _ ↦ by simp_rw [hc, Finset.sum_add_distrib]
  refine le_antisymm (Finset.sup'_le _ _ fun σ _ ↦ by
    rw [hsum σ]; exact add_le_add_left (Finset.le_sup' (f := fun τ : Equiv.Perm (Fin d) ↦
      ∑ i, A i (j.succAbove (τ i))) (Finset.mem_univ σ)) _) ?_
  obtain ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_sup' ⟨1, Finset.mem_univ 1⟩
    (fun τ : Equiv.Perm (Fin d) ↦ ∑ i : Fin d, A i (j.succAbove (τ i)))
  rw [tropCramerVec_def, hσ, ← hsum σ]
  exact Finset.le_sup' (f := fun τ : Equiv.Perm (Fin d) ↦ ∑ i, A' i (j.succAbove (τ i)))
    (Finset.mem_univ σ)

/-- The tropical Cramer point of `d` points in `TropProjFin d`. -/
noncomputable def tropCramerPt {d : ℕ} (u : Fin d → TropProjFin d) : TropProjFin d :=
  TropProjFin.mk (tropCramerVec (Matrix.of fun i j ↦ (u i).rep j))

/-- `tropCramerPt u` is represented by `tropCramerVec A` for any matrix `A` whose rows represent
`u`. -/
theorem tropCramerPt_eq_mk {d : ℕ} {u : Fin d → TropProjFin d}
    {A : Matrix (Fin d) (Fin (d + 1)) ℝ} (hA : ∀ i : Fin d, TropProjFin.mk (A i) = u i) :
    tropCramerPt u = TropProjFin.mk (tropCramerVec A) := by
  have hshift : ∀ i : Fin d, ∃ c : ℝ, ∀ j : Fin (d + 1), (u i).rep j = A i j + c := fun i ↦
    let ⟨c, hc⟩ := TropProjFin.mk_eq_mk_iff.mp ((TropProjFin.mk_rep (u i)).trans (hA i).symm)
    ⟨c, fun j ↦ by linarith [hc j]⟩
  refine TropProjFin.mk_eq_mk_iff.mpr ⟨∑ i : Fin d, Classical.choose (hshift i), fun j ↦ ?_⟩
  have hrow := tropCramerVec_row_shift (A := A) (A' := Matrix.of fun i k ↦ (u i).rep k)
    (c := fun i ↦ Classical.choose (hshift i)) (fun i k ↦ Classical.choose_spec (hshift i) k) j
  change tropCramerVec (Matrix.of fun i k ↦ (u i).rep k) j - tropCramerVec A j = _; linarith

private theorem tropCramerVec_attained_twice {d : ℕ} (A : Matrix (Fin d) (Fin (d + 1)) ℝ)
    (i₀ : Fin d) :
    ∃ j₁ j₂ : Fin (d + 1), j₁ ≠ j₂ ∧
      (∀ j : Fin (d + 1), A i₀ j + tropCramerVec A j ≤ A i₀ j₁ + tropCramerVec A j₁) ∧
      (∀ j : Fin (d + 1), A i₀ j + tropCramerVec A j ≤ A i₀ j₂ + tropCramerVec A j₂) := by
  classical
  obtain ⟨j₁, _, hj₁⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (d + 1)))
    (fun j ↦ A i₀ j + tropCramerVec A j) ⟨0, Finset.mem_univ 0⟩
  obtain ⟨σ₁, _, hσ₁⟩ := Finset.exists_mem_eq_sup' ⟨1, Finset.mem_univ 1⟩
    (fun σ : Equiv.Perm (Fin d) ↦ ∑ i : Fin d, A i (j₁.succAbove (σ i)))
  let j₂ := j₁.succAbove (σ₁ i₀); have hne : j₁ ≠ j₂ := (Fin.succAbove_ne j₁ (σ₁ i₀)).symm
  let f : Fin d → Fin (d + 1) := fun i ↦ if i = i₀ then j₁ else j₁.succAbove (σ₁ i)
  have hf_ne : ∀ i : Fin d, f i ≠ j₂ := fun i ↦ by
    dsimp only [f]; split_ifs with hi
    · exact hne
    · exact fun h ↦ hi (σ₁.injective (Fin.succAbove_right_injective h))
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    dsimp only [f] at hab; split_ifs at hab with ha hb hb
    · exact ha.trans hb.symm
    · exact absurd hab (Fin.succAbove_ne j₁ (σ₁ b)).symm
    · exact absurd hab.symm (Fin.succAbove_ne j₁ (σ₁ a)).symm
    · exact σ₁.injective (Fin.succAbove_right_injective hab)
  let g (i : Fin d) := Classical.choose (Fin.exists_succAbove_eq (hf_ne i))
  have hg : ∀ i, j₂.succAbove (g i) = f i := fun i ↦
    Classical.choose_spec (Fin.exists_succAbove_eq (hf_ne i))
  let τ : Equiv.Perm (Fin d) := Equiv.ofBijective g
    (Finite.injective_iff_bijective.mp fun a b h ↦ hf_inj (by rw [← hg a, ← hg b, h]))
  have hsum_eq : A i₀ j₂ + ∑ i, A i (j₂.succAbove (τ i)) =
      A i₀ j₁ + ∑ i, A i (j₁.succAbove (σ₁ i)) := by
    let F₂ i := A i (j₂.succAbove (τ i)); let F₁ i := A i (j₁.succAbove (σ₁ i))
    have h1 := Finset.add_sum_erase Finset.univ F₂ (Finset.mem_univ i₀)
    have h2 := Finset.add_sum_erase Finset.univ F₁ (Finset.mem_univ i₀)
    have hrest : ∑ i ∈ Finset.univ.erase i₀, F₂ i = ∑ i ∈ Finset.univ.erase i₀, F₁ i :=
      Finset.sum_congr rfl fun i hi ↦ by
        change A i (j₂.succAbove (g i)) = F₁ i; rw [hg i]; simp [f, Finset.ne_of_mem_erase hi]; rfl
    have h0 : F₂ i₀ = A i₀ j₁ := by change A i₀ (j₂.succAbove (g i₀)) = _; rw [hg i₀]; simp [f]
    change A i₀ j₂ + ∑ i, F₂ i = A i₀ j₁ + ∑ i, F₁ i; linarith [h1, h2, hrest, h0]
  have hle : A i₀ j₁ + tropCramerVec A j₁ ≤ A i₀ j₂ + tropCramerVec A j₂ := by
    have hτ : ∑ i : Fin d, A i (j₂.succAbove (τ i)) ≤ tropCramerVec A j₂ :=
      Finset.le_sup' (f := fun σ : Equiv.Perm (Fin d) ↦ ∑ i, A i (j₂.succAbove (σ i)))
        (Finset.mem_univ τ)
    rw [tropCramerVec_def, hσ₁]; linarith
  exact ⟨j₁, j₂, hne, fun j ↦ hj₁ j (Finset.mem_univ j),
    fun j ↦ le_trans (hj₁ j (Finset.mem_univ j)) hle⟩

/-- Existence half of the tropical Cramer rule: `tropCramerPt (-u)` lies on every max-tropical
hyperplane `maxTropHyperplane (u i)`. -/
theorem tropCramerPt_mem_maxTropHyperplane {d : ℕ} (u : Fin d → TropProjFin d) (i : Fin d) :
    tropCramerPt (fun k ↦ TropProjFin.neg (u k)) ∈ maxTropHyperplane (u i) := by
  let U : Matrix (Fin d) (Fin (d + 1)) ℝ := Matrix.of fun k j ↦ (u k).rep j
  have hneg : ∀ k : Fin d, TropProjFin.mk ((-U) k) = TropProjFin.neg (u k) := fun k ↦ by
    rw [← TropProjFin.mk_rep (u k), TropProjFin.neg_mk]; rfl
  rw [tropCramerPt_eq_mk hneg, ← TropProjFin.mk_rep (u i), mem_maxTropHyperplane_iff]
  obtain ⟨j₁, j₂, hne, h1, h2⟩ := tropCramerVec_attained_twice (-U) i
  refine ⟨j₁, j₂, hne, (mem_maxTropSector_mk_iff _ _ _).mpr fun j ↦ ?_,
    (mem_maxTropSector_mk_iff _ _ _).mpr fun j ↦ ?_⟩
  · have := h1 j; simp only [Matrix.neg_apply, U, Matrix.of_apply] at this; linarith
  · have := h2 j; simp only [Matrix.neg_apply, U, Matrix.of_apply] at this; linarith

private def cyclicShift (m : ℕ) (hm : 2 ≤ m) : Equiv.Perm (Fin m) where
  toFun t := ⟨(t.val + 1) % m, Nat.mod_lt _ (by omega)⟩
  invFun t := ⟨(t.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
  left_inv t := Fin.ext (by
    dsimp only; have := t.isLt; by_cases h : t.val + 1 = m
    · rw [h, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)]; omega
    · rw [Nat.mod_eq_of_lt (by omega : t.val + 1 < m), show t.val + 1 + m - 1 = t.val + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt this])
  right_inv t := Fin.ext (by
    dsimp only; have := t.isLt; by_cases h : t.val = 0
    · rw [h, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m),
        show m - 1 + 1 = m by omega, Nat.mod_self]
    · rw [show t.val + m - 1 = (t.val - 1) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : t.val - 1 < m), show t.val - 1 + 1 = t.val by omega,
        Nat.mod_eq_of_lt this])

private lemma cyclicShift_ne_one {m : ℕ} (hm : 2 ≤ m) : cyclicShift m hm ≠ 1 := fun h ↦ by
  have hv := congrArg Fin.val (Equiv.congr_fun h ⟨0, by omega⟩)
  simp only [cyclicShift, Equiv.coe_fn_mk, Equiv.Perm.coe_one, id_eq, zero_add] at hv
  rw [Nat.mod_eq_of_lt hm] at hv; omega

private theorem exists_alt_cycle_of_deg_ge_two {α β : Type*} [Finite α]
    (E : α → β → Prop) [DecidableRel E] (S : Finset α) (T : Finset β) (hSne : S.Nonempty)
    (hS : ∀ a ∈ S, 2 ≤ (T.filter fun b ↦ E a b).card)
    (hT : ∀ b ∈ T, 2 ≤ (S.filter fun a ↦ E a b).card) :
    ∃ (m : ℕ) (hm : 2 ≤ m) (r : Fin m → α) (c : Fin m → β),
      Function.Injective r ∧ Function.Injective c ∧
      ∀ t : Fin m, E (r t) (c t) ∧ E (r t) (c (cyclicShift m hm t)) := by
  classical
  have hpickB : ∀ (a : α) (_ : a ∈ S) (bp : β), ∃ b ∈ T, E a b ∧ b ≠ bp := fun a ha bp ↦
    let ⟨b, hb, hne⟩ := Finset.exists_mem_ne (Nat.lt_of_lt_of_le Nat.one_lt_two (hS a ha)) bp
    ⟨b, (Finset.mem_filter.mp hb).1, (Finset.mem_filter.mp hb).2, hne⟩
  have hpickA : ∀ (b : β) (_ : b ∈ T) (ap : α), ∃ a ∈ S, E a b ∧ a ≠ ap := fun b hb ap ↦
    let ⟨a, ha, hne⟩ := Finset.exists_mem_ne (Nat.lt_of_lt_of_le Nat.one_lt_two (hT b hb)) ap
    ⟨a, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2, hne⟩
  have hb0_ex : ∃ b ∈ T, E (Classical.choose hSne) b :=
    let ⟨b, hb⟩ := Finset.card_pos.mp
      (Nat.lt_of_lt_of_le Nat.zero_lt_two (hS _ (Classical.choose_spec hSne)))
    ⟨b, Finset.mem_filter.mp hb⟩
  let seq : ℕ → {p : α × β // p.1 ∈ S ∧ p.2 ∈ T ∧ E p.1 p.2} :=
    Nat.rec ⟨(Classical.choose hSne, Classical.choose hb0_ex), Classical.choose_spec hSne,
      (Classical.choose_spec hb0_ex).1, (Classical.choose_spec hb0_ex).2⟩
      fun _ ⟨⟨a, b⟩, _, hb, _⟩ ↦
        let ha' := Classical.choose_spec (hpickA b hb a)
        let hb' := Classical.choose_spec (hpickB _ ha'.1 b)
        ⟨(_, _), ha'.1, hb'.1, hb'.2.1⟩
  let A (k : ℕ) := (seq k).val.1; let B (k : ℕ) := (seq k).val.2
  have hstepA := fun k ↦ Classical.choose_spec (hpickA (seq k).val.2 (seq k).property.2.1
      (seq k).val.1)
  have hE_same : ∀ k, E (A k) (B k) := fun k ↦ (seq k).property.2.2
  have hE_next : ∀ k, E (A (k + 1)) (B k) := fun k ↦ (hstepA k).2.1
  have hP : ∃ q : ℕ, (∃ p < q, A p = A q) ∨ (∃ p < q, B p = B q) :=
    let ⟨p, q, hne, hpq⟩ := Finite.exists_ne_map_eq_of_infinite A
    (lt_or_gt_of_ne hne).elim (fun h ↦ ⟨q, Or.inl ⟨p, h, hpq⟩⟩)
      fun h ↦ ⟨p, Or.inl ⟨q, h, hpq.symm⟩⟩
  set q := Nat.find hP with hq_def; have hq := hq_def ▸ Nat.find_spec hP
  have hA_inj : ∀ i j, i < q → j < q → A i = A j → i = j := fun i j hi hj heq ↦ by_contra fun hne ↦
    (lt_or_gt_of_ne hne).elim (fun h ↦ Nat.find_min hP (hq_def ▸ hj) (Or.inl ⟨i, h, heq⟩))
      (fun h ↦ Nat.find_min hP (hq_def ▸ hi) (Or.inl ⟨j, h, heq.symm⟩))
  have hB_inj : ∀ i j, i < q → j < q → B i = B j → i = j := fun i j hi hj heq ↦ by_contra fun hne ↦
    (lt_or_gt_of_ne hne).elim (fun h ↦ Nat.find_min hP (hq_def ▸ hj) (Or.inr ⟨i, h, heq⟩))
      (fun h ↦ Nat.find_min hP (hq_def ▸ hi) (Or.inr ⟨j, h, heq.symm⟩))
  by_cases hA : ∃ p < q, A p = A q
  · obtain ⟨p, hpq, hApq⟩ := hA; let m := q - p
    have hm : 2 ≤ m := by_contra fun hlt ↦
      (hstepA p).2.2 (show A (p + 1) = A p by rw [← show q = p + 1 by omega, hApq])
    let sh := cyclicShift m hm
    refine ⟨m, hm, fun t ↦ A (p + t.val), fun t ↦ B (p + (sh.symm t).val),
      fun _ _ h ↦ Fin.ext (by have := hA_inj _ _ (by omega) (by omega) h; omega),
      fun _ _ h ↦ sh.symm.injective (Fin.ext (by
        have := hB_inj _ _ (by omega) (by omega) h; omega)),
      fun t ↦ ⟨?_, by dsimp only; rw [sh.symm_apply_apply]; exact hE_same (p + t.val)⟩⟩
    dsimp only [sh, cyclicShift, Equiv.coe_fn_symm_mk]
    by_cases hz : t.val = 0
    · rw [hz, add_zero, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m), hApq,
        show q = (p + (m - 1)) + 1 by omega]; exact hE_next (p + (m - 1))
    · rw [show t.val + m - 1 = (t.val - 1) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : t.val - 1 < m), show p + t.val =
            (p + (t.val - 1)) + 1 by omega]
      exact hE_next (p + (t.val - 1))
  · obtain ⟨p, hpq, hBpq⟩ := hq.resolve_left hA; let m := q - p
    have hm : 2 ≤ m := by_contra fun hlt ↦
      (Classical.choose_spec (hpickB (seq (p + 1)).val.1 (hstepA p).1 (seq p).val.2)).2.2
        (show B (p + 1) = B p by rw [← show q = p + 1 by omega, hBpq])
    have hA_inj' : ∀ i j, i ≤ q → j ≤ q → A i = A j → i = j := fun i j hi hj heq ↦ by
      by_cases hi' : i = q <;> by_cases hj' : j = q
      · exact hi'.trans hj'.symm
      · exact absurd ⟨j, by omega, heq.symm.trans (by rw [hi'])⟩ hA
      · exact absurd ⟨i, by omega, heq.trans (by rw [hj'])⟩ hA
      · exact hA_inj i j (by omega) (by omega) heq
    refine ⟨m, hm, fun t ↦ A (p + 1 + t.val), fun t ↦ B (p + t.val),
      fun _ _ h ↦ Fin.ext (by have := hA_inj' _ _ (by omega) (by omega) h; omega),
      fun _ _ h ↦ Fin.ext (by have := hB_inj _ _ (by omega) (by omega) h; omega), fun t ↦
      ⟨by dsimp only; rw [show p + 1 + t.val =
          (p + t.val) + 1 by omega]; exact hE_next (p + t.val), ?_⟩⟩
    dsimp only [cyclicShift, Equiv.coe_fn_mk]
    by_cases hlast : t.val + 1 = m
    · rw [hlast, Nat.mod_self, add_zero, hBpq, show p + 1 + t.val = q by omega]; exact hE_same q
    · rw [Nat.mod_eq_of_lt (by omega : t.val + 1 < m), show p + 1 + t.val =
        p + (t.val + 1) by omega]
      exact hE_same (p + (t.val + 1))

private theorem card_succ_le_biUnion_of_acyclic {α β : Type*} [Finite α]
    [DecidableEq β] (E : α → β → Prop)
    (hacyc : ∀ (m : ℕ) (hm : 2 ≤ m) (r : Fin m → α) (c : Fin m → β),
      Function.Injective r → Function.Injective c →
      ¬ ∀ t : Fin m, E (r t) (c t) ∧ E (r t) (c (cyclicShift m hm t)))
    (N : α → Finset β) (hN : ∀ a b, b ∈ N a ↔ E a b) (hdeg : ∀ a : α, 2 ≤ (N a).card) :
    ∀ S : Finset α, S.Nonempty → S.card + 1 ≤ (S.biUnion N).card := by
  classical
  intro S; induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    intro hSne; let T := S.biUnion N
    have hSdeg : ∀ a ∈ S, 2 ≤ (T.filter fun b ↦ E a b).card := fun a ha ↦ by
      rw [show T.filter (fun b ↦ E a b) = N a from Finset.ext fun b ↦ by
        simp only [Finset.mem_filter, T, Finset.mem_biUnion, hN]
        exact ⟨(·.2), fun h ↦ ⟨⟨a, ha, h⟩, h⟩⟩]
      exact hdeg a
    have hex_deg1 : ∃ b₀ ∈ T, (S.filter fun a ↦ E a b₀).card ≤ 1 := by
      by_contra hall; push Not at hall
      obtain ⟨m, hm, r, c, hr, hc, hcyc⟩ := exists_alt_cycle_of_deg_ge_two E S T hSne hSdeg hall
      exact hacyc m hm r c hr hc hcyc
    obtain ⟨b₀, hb₀T, hb₀le⟩ := hex_deg1; obtain ⟨a₀, ha₀S, ha₀b₀⟩ := Finset.mem_biUnion.mp hb₀T
    have huniq : ∀ a ∈ S, E a b₀ → a = a₀ := fun a ha hab ↦ by_contra fun hne ↦ by
      have := Finset.card_le_card (show ({a, a₀} : Finset α) ⊆ S.filter fun x ↦ E x b₀ from
        fun x hx ↦ (Finset.mem_insert.mp hx).elim (fun h ↦ Finset.mem_filter.mpr ⟨h ▸ ha, h ▸ hab⟩)
          fun h ↦ Finset.mem_filter.mpr
            ⟨(Finset.mem_singleton.mp h) ▸ ha₀S, (Finset.mem_singleton.mp h) ▸ (hN _ b₀).mp ha₀b₀⟩)
      rw [Finset.card_pair hne] at this; omega
    let S' := S.erase a₀
    by_cases hS'ne : S'.Nonempty
    · have hih := ih S'.card (hcard ▸ Finset.card_erase_lt_of_mem ha₀S) S' rfl hS'ne
      have hle := Finset.card_le_card (show S'.biUnion N ⊆ T.erase b₀ from fun b hb ↦ by
        obtain ⟨a, haS', hab⟩ := Finset.mem_biUnion.mp hb
        exact Finset.mem_erase.mpr ⟨fun h ↦ Finset.ne_of_mem_erase haS'
          (huniq a (Finset.mem_of_mem_erase haS') ((hN a b₀).mp (h ▸ hab))),
          Finset.mem_biUnion.mpr ⟨a, Finset.mem_of_mem_erase haS', hab⟩⟩)
      rw [Finset.card_erase_of_mem hb₀T] at hle
      have hS'eq := Finset.card_erase_of_mem ha₀S
      have hTpos := Finset.card_pos.mpr ⟨b₀, hb₀T⟩; have hSpos := Finset.card_pos.mpr hSne
      dsimp only [T, S'] at hle hTpos hih hS'eq; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hS'ne
      have hSeq : S = {a₀} := by
        rw [← Finset.insert_erase ha₀S, show S.erase a₀ = ∅ from hS'ne]; simp
      rw [← hcard, hSeq, Finset.card_singleton, Finset.singleton_biUnion]; exact hdeg a₀

private theorem exists_perm_avoiding_of_acyclic {d : ℕ} (E : Fin d → Fin (d + 1) → Prop)
    (hacyc : ∀ (m : ℕ) (hm : 2 ≤ m) (r : Fin m → Fin d) (c : Fin m → Fin (d + 1)),
      Function.Injective r → Function.Injective c →
      ¬ ∀ t : Fin m, E (r t) (c t) ∧ E (r t) (c (cyclicShift m hm t)))
    (hdeg : ∀ i : Fin d, ∃ j₁ j₂ : Fin (d + 1), j₁ ≠ j₂ ∧ E i j₁ ∧ E i j₂)
    (j₀ : Fin (d + 1)) :
    ∃ π : Equiv.Perm (Fin d), ∀ i : Fin d, E i (j₀.succAbove (π i)) := by
  classical
  let N (i : Fin d) := Finset.univ.filter fun j : Fin (d + 1) ↦ E i j
  have hNdeg : ∀ i : Fin d, 2 ≤ (N i).card := fun i ↦ by
    obtain ⟨j₁, j₂, hne, h1, h2⟩ := hdeg i
    have := Finset.card_le_card (show ({j₁, j₂} : Finset (Fin (d + 1))) ⊆ N i from fun j hj ↦
      (Finset.mem_insert.mp hj).elim (fun h ↦ by simp [N, h, h1]) fun h ↦ by
        rw [Finset.mem_singleton.mp h]; simp [N, h2])
    rwa [Finset.card_pair hne] at this
  let t (i : Fin d) := Finset.univ.filter fun k : Fin d ↦ E i (j₀.succAbove k)
  have hHall : ∀ s : Finset (Fin d), s.card ≤ (s.biUnion t).card := fun s ↦ by
    by_cases hs : s.Nonempty
    · have hbig := card_succ_le_biUnion_of_acyclic E hacyc N (fun _ _ ↦ by simp [N]) hNdeg s hs
      have hcard_eq : (s.biUnion t).card = ((s.biUnion N).erase j₀).card :=
        Finset.card_bij (fun k _ ↦ j₀.succAbove k)
          (fun k hk ↦ let ⟨i, hi, hik⟩ := Finset.mem_biUnion.mp hk
            Finset.mem_erase.mpr ⟨Fin.succAbove_ne j₀ k, Finset.mem_biUnion.mpr
              ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hik).2⟩⟩⟩)
          (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h)
          (fun j hj ↦ by
            rw [Finset.mem_erase] at hj; obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj.1
            obtain ⟨i, hi, hij⟩ := Finset.mem_biUnion.mp hj.2
            exact ⟨k, Finset.mem_biUnion.mpr
              ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ k, (Finset.mem_filter.mp hij).2⟩⟩,
              rfl⟩)
      rw [hcard_eq]; have := Finset.pred_card_le_card_erase (s := s.biUnion N) (a := j₀); omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]; simp
  obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj),
    fun i ↦ (Finset.mem_filter.mp (hfmem i)).2⟩

private theorem isTropNonsingular_submatrix_of_inj {n r m : ℕ} {A : Matrix (Fin n) (Fin r) ℝ}
    (hgen : Matrix.IsTropGeneric (Matrix.pointedAugment (A.map WithBot.some)))
    {row : Fin m → Fin n} {col : Fin m → Fin r}
    (hrow : Function.Injective row) (hcol : Function.Injective col) :
    Matrix.IsTropNonsingular ((A.map WithBot.some).submatrix row col) := by
  classical
  let K := Finset.univ.image row; let J := Finset.univ.image col
  have hK : K.card = m := by rw [Finset.card_image_of_injective _ hrow]; simp
  have hJ : J.card = m := by rw [Finset.card_image_of_injective _ hcol]; simp
  let eK : Fin m ≃ Fin m := Equiv.ofBijective
    (fun t ↦ (K.orderIsoOfFin hK).symm ⟨row t, Finset.mem_image_of_mem row (Finset.mem_univ t)⟩)
    (Finite.injective_iff_bijective.mp fun _ _ h ↦ hrow (by
      simpa using congrArg (fun z ↦ ((K.orderIsoOfFin hK z) : Fin n)) h))
  let eJ : Fin m ≃ Fin m := Equiv.ofBijective
    (fun t ↦ (J.orderIsoOfFin hJ).symm ⟨col t, Finset.mem_image_of_mem col (Finset.mem_univ t)⟩)
    (Finite.injective_iff_bijective.mp fun _ _ h ↦ hcol (by
      simpa using congrArg (fun z ↦ ((J.orderIsoOfFin hJ z) : Fin r)) h))
  have hsub_eq :
      ((A.map WithBot.some).submatrix (K.orderEmbOfFin hK) (J.orderEmbOfFin hJ)).submatrix
        eK eJ = (A.map WithBot.some).submatrix row col := by
    ext t₁ t₂; simp only [Matrix.submatrix_apply, ← Finset.coe_orderIsoOfFin_apply]; simp [eK, eJ]
  rw [← hsub_eq]
  exact (Matrix.isTropNonsingular_submatrix_equiv _ eK eJ).mpr
    ((Matrix.isTropGeneric_pointedAugment_iff _).mp hgen m K hK J hJ)

private theorem cyclicShift_sum_lt_of_generic {n r m : ℕ} (hm : 2 ≤ m)
    {A : Matrix (Fin n) (Fin r) ℝ}
    (hgen : Matrix.IsTropGeneric (Matrix.pointedAugment (A.map WithBot.some)))
    {row : Fin m → Fin n} {col : Fin m → Fin r}
    (hrow : Function.Injective row) (hcol : Function.Injective col)
    (hmax : ∀ τ : Equiv.Perm (Fin m), ∑ t : Fin m, A (row t) (col (τ t)) ≤
      ∑ t : Fin m, A (row t) (col t)) :
    ∑ t : Fin m, A (row t) (col (cyclicShift m hm t)) < ∑ t : Fin m, A (row t) (col t) := by
  have hns := isTropNonsingular_submatrix_of_inj hgen hrow hcol
  have hperm : Matrix.tropPerm ((A.map WithBot.some).submatrix row col) =
      ((∑ t : Fin m, A (row t) (col t) : ℝ) : WithBot ℝ) := le_antisymm
    (Matrix.tropPerm_le _ fun τ ↦ by
      change (∑ t : Fin m, ((A (row t) (col (τ t)) : ℝ) : WithBot ℝ)) ≤ _
      rw [← WithBot.coe_sum, WithBot.coe_le_coe]; exact hmax τ)
    (by rw [WithBot.coe_sum]; exact Matrix.le_tropPerm ((A.map WithBot.some).submatrix row col) 1)
  refine lt_of_le_of_ne (hmax (cyclicShift m hm)) fun heq ↦ cyclicShift_ne_one hm
    (hns.eq_of_tropPerm_eq (σ₁ := cyclicShift m hm) (σ₂ := 1)
      (by change (∑ t, ((A (row t) (col (cyclicShift m hm t)) : ℝ) : WithBot ℝ)) = _
          rw [← WithBot.coe_sum, heq, hperm])
      (by change (∑ t, ((A (row t) (col t) : ℝ) : WithBot ℝ)) = _
          rw [← WithBot.coe_sum, hperm]))

private theorem tropCramerVec_unique_of_pointedAugment_generic {d : ℕ}
    {A : Matrix (Fin d) (Fin (d + 1)) ℝ}
    (hgen : Matrix.IsTropGeneric (Matrix.pointedAugment (A.map WithBot.some)))
    {y : Fin (d + 1) → ℝ}
    (hy : ∀ i : Fin d, ∃ j₁ j₂ : Fin (d + 1), j₁ ≠ j₂ ∧
      (∀ j : Fin (d + 1), A i j + y j ≤ A i j₁ + y j₁) ∧
      (∀ j : Fin (d + 1), A i j + y j ≤ A i j₂ + y j₂)) :
    TropProjFin.mk y = TropProjFin.mk (tropCramerVec A) := by
  classical
  let E (i : Fin d) (j : Fin (d + 1)) := ∀ j', A i j' + y j' ≤ A i j + y j
  let M (i : Fin d) := Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ fun j ↦ A i j + y j
  have hacyc : ∀ (m : ℕ) (hm : 2 ≤ m) (r : Fin m → Fin d) (c : Fin m → Fin (d + 1)),
      Function.Injective r → Function.Injective c →
      ¬ ∀ t : Fin m, E (r t) (c t) ∧ E (r t) (c (cyclicShift m hm t)) :=
    fun m hm r c hr hc hcyc ↦ by
      have hlt := cyclicShift_sum_lt_of_generic hm hgen hr hc fun τ ↦ by
        have hs : ∑ t, (A (r t) (c (τ t)) + y (c (τ t))) ≤ ∑ t, (A (r t) (c t) + y (c t)) :=
          Finset.sum_le_sum fun t _ ↦ (hcyc t).1 (c (τ t))
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Equiv.sum_comp τ (fun t ↦ y (c t))]
          at hs; linarith
      have hs : ∑ t, (A (r t) (c (cyclicShift m hm t)) + y (c (cyclicShift m hm t))) =
          ∑ t, (A (r t) (c t) + y (c t)) := Finset.sum_congr rfl fun t _ ↦
        le_antisymm ((hcyc t).1 (c (cyclicShift m hm t))) ((hcyc t).2 (c t))
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        Equiv.sum_comp (cyclicShift m hm) (fun t ↦ y (c t))] at hs; linarith
  refine TropProjFin.mk_eq_mk_iff.mpr ⟨(∑ j : Fin (d + 1), y j) - ∑ i : Fin d, M i, fun j₀ ↦ ?_⟩
  obtain ⟨π, hπ⟩ := exists_perm_avoiding_of_acyclic E hacyc hy j₀
  have hysum : ∀ τ : Equiv.Perm (Fin d),
      ∑ i, y (j₀.succAbove (τ i)) = (∑ j, y j) - y j₀ := fun τ ↦ by
    rw [Equiv.sum_comp τ (fun k ↦ y (j₀.succAbove k))]; linarith [Fin.sum_univ_succAbove y j₀]
  have hcram : tropCramerVec A j₀ = (∑ i, M i) - (∑ j, y j) + y j₀ := le_antisymm
    (Finset.sup'_le _ _ fun τ _ ↦ by
      have h1 : ∑ i, (A i (j₀.succAbove (τ i)) + y (j₀.succAbove (τ i))) ≤ ∑ i, M i :=
        Finset.sum_le_sum fun i _ ↦ Finset.le_sup' (f := fun j' ↦ A i j' + y j') (Finset.mem_univ _)
      rw [Finset.sum_add_distrib, hysum τ] at h1; linarith)
    (by
      have h2 : ∑ i, (A i (j₀.succAbove (π i)) + y (j₀.succAbove (π i))) = ∑ i, M i :=
        Finset.sum_congr rfl fun i _ ↦ le_antisymm
          (Finset.le_sup' (f := fun j' ↦ A i j' + y j') (Finset.mem_univ _))
          (Finset.sup'_le _ _ fun j' _ ↦ hπ i j')
      rw [Finset.sum_add_distrib, hysum π] at h2
      have hπle : ∑ i : Fin d, A i (j₀.succAbove (π i)) ≤ tropCramerVec A j₀ :=
        Finset.le_sup' (f := fun τ : Equiv.Perm (Fin d) ↦ ∑ i, A i (j₀.succAbove (τ i)))
          (Finset.mem_univ π)
      linarith)
  linarith

/-- Uniqueness half of the tropical Cramer rule for max-tropical hyperplanes: if `u` is in
max-general position, then the intersection of `maxTropHyperplane (u i)` over `i : Fin d` is the
singleton `{tropCramerPt (-u)}`. -/
theorem iInter_maxTropHyperplane_eq_singleton {d : ℕ} {u : Fin d → TropProjFin d}
    (hu : IsMaxGeneralPosition u) :
    (⋂ i : Fin d, maxTropHyperplane (u i)) = {tropCramerPt (fun k ↦ TropProjFin.neg (u k))} := by
  let U : Matrix (Fin d) (Fin (d + 1)) ℝ := Matrix.of fun k j ↦ (u k).rep j
  have hU : ∀ k : Fin d, TropProjFin.mk (U k) = u k := fun k ↦ TropProjFin.mk_rep (u k)
  have hneg : ∀ k : Fin d, TropProjFin.mk ((-U) k) = TropProjFin.neg (u k) := fun k ↦ by
    rw [← hU k, TropProjFin.neg_mk]; rfl
  have hgen := (isMaxGeneralPosition_iff_of_mk hU).mp hu
  ext x; simp only [Set.mem_iInter, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun h i ↦ h ▸ tropCramerPt_mem_maxTropHyperplane u i⟩
  obtain ⟨yv, rfl⟩ := TropProjFin.exists_mk x; rw [tropCramerPt_eq_mk hneg]
  refine tropCramerVec_unique_of_pointedAugment_generic hgen fun i ↦ ?_
  obtain ⟨j₁, j₂, hne, h1, h2⟩ := (hU i ▸ hx i : _ ∈ maxTropHyperplane (TropProjFin.mk (U i)))
  exact ⟨j₁, j₂, hne, fun j ↦ by
      have := (mem_maxTropSector_mk_iff j₁ yv (U i)).mp h1 j; simp [Matrix.neg_apply]; linarith,
    fun j ↦ by
      have := (mem_maxTropSector_mk_iff j₂ yv (U i)).mp h2 j; simp [Matrix.neg_apply]; linarith⟩

/-- Dual uniqueness half of the tropical Cramer rule for min-tropical hyperplanes: if `u` is in
min-general position, then the intersection of `minTropHyperplane (u i)` over `i : Fin d` is the
singleton `{TropProjFin.neg (tropCramerPt u)}`. -/
theorem iInter_minTropHyperplane_eq_singleton {d : ℕ} {u : Fin d → TropProjFin d}
    (hu : IsMinGeneralPosition u) :
    (⋂ i : Fin d, minTropHyperplane (u i)) = {TropProjFin.neg (tropCramerPt u)} := by
  have hmax := iInter_maxTropHyperplane_eq_singleton hu
  rw [show (fun k : Fin d ↦ TropProjFin.neg (TropProjFin.neg (u k))) = u from
    funext fun k ↦ TropProjFin.neg_neg (u k)] at hmax
  ext x; simp only [Set.mem_iInter, Set.mem_singleton_iff,
    mem_minTropHyperplane_iff_neg_mem_maxTropHyperplane]
  rw [show (∀ i, TropProjFin.neg x ∈ maxTropHyperplane (TropProjFin.neg (u i))) ↔
    TropProjFin.neg x = tropCramerPt u by rw [← Set.mem_iInter, hmax, Set.mem_singleton_iff]]
  exact ⟨fun h ↦ by simpa using congrArg TropProjFin.neg h, fun h ↦ by rw [h, TropProjFin.neg_neg]⟩

/-- The min-tropical hyperplane spanned by `d` points `u : Fin d → TropProjFin d`. -/
noncomputable def spannedMinTropHyperplane {d : ℕ} (u : Fin d → TropProjFin d) :
    Set (TropProjFin d) := minTropHyperplane (tropCramerPt (fun k ↦ TropProjFin.neg (u k)))

theorem spannedMinTropHyperplane_def {d : ℕ} (u : Fin d → TropProjFin d) :
    spannedMinTropHyperplane u =
      minTropHyperplane (tropCramerPt (fun k ↦ TropProjFin.neg (u k))) := by rfl

/-- Every point `u i` lies on the min-tropical hyperplane spanned by `u`. -/
theorem mem_spannedMinTropHyperplane {d : ℕ} (u : Fin d → TropProjFin d) (i : Fin d) :
    u i ∈ spannedMinTropHyperplane u :=
  (mem_maxTropHyperplane_iff_mem_minTropHyperplane _ _).mp (tropCramerPt_mem_maxTropHyperplane u i)

/-- If `u` is in max-general position, then `tropCramerPt (-u)` is the unique apex of a min-tropical
hyperplane containing all `u i`. -/
theorem eq_tropCramerPt_of_forall_mem_minTropHyperplane {d : ℕ} {u : Fin d → TropProjFin d}
    (hu : IsMaxGeneralPosition u) {v : TropProjFin d}
    (hv : ∀ i : Fin d, u i ∈ minTropHyperplane v) :
    v = tropCramerPt (fun k ↦ TropProjFin.neg (u k)) := by
  have hmem : v ∈ (⋂ i : Fin d, maxTropHyperplane (u i)) :=
    Set.mem_iInter.mpr fun i ↦ (mem_maxTropHyperplane_iff_mem_minTropHyperplane v (u i)).mpr (hv i)
  rwa [iInter_maxTropHyperplane_eq_singleton hu, Set.mem_singleton_iff] at hmem

/-- The max-tropical hyperplane spanned by `d` points `u : Fin d → TropProjFin d`. -/
noncomputable def spannedMaxTropHyperplane {d : ℕ} (u : Fin d → TropProjFin d) :
    Set (TropProjFin d) := maxTropHyperplane (TropProjFin.neg (tropCramerPt u))

theorem spannedMaxTropHyperplane_def {d : ℕ} (u : Fin d → TropProjFin d) :
    spannedMaxTropHyperplane u = maxTropHyperplane (TropProjFin.neg (tropCramerPt u)) := by rfl

/-- Every point `u i` lies on the max-tropical hyperplane spanned by `u`. -/
theorem mem_spannedMaxTropHyperplane {d : ℕ} (u : Fin d → TropProjFin d) (i : Fin d) :
    u i ∈ spannedMaxTropHyperplane u := by
  rw [spannedMaxTropHyperplane_def, mem_maxTropHyperplane_iff_mem_minTropHyperplane,
    mem_minTropHyperplane_iff_neg_mem_maxTropHyperplane, TropProjFin.neg_neg]
  simpa [TropProjFin.neg_neg] using
    tropCramerPt_mem_maxTropHyperplane (fun k ↦ TropProjFin.neg (u k)) i

/-- If `u` is in min-general position, then `TropProjFin.neg (tropCramerPt u)` is the unique apex
of a max-tropical hyperplane containing all `u i`. -/
theorem eq_neg_tropCramerPt_of_forall_mem_maxTropHyperplane {d : ℕ} {u : Fin d → TropProjFin d}
    (hu : IsMinGeneralPosition u) {v : TropProjFin d}
    (hv : ∀ i : Fin d, u i ∈ maxTropHyperplane v) :
    v = TropProjFin.neg (tropCramerPt u) := by
  have hmem : v ∈ (⋂ i : Fin d, minTropHyperplane (u i)) :=
    Set.mem_iInter.mpr fun i ↦ (mem_maxTropHyperplane_iff_mem_minTropHyperplane (u i) v).mp (hv i)
  rwa [iInter_minTropHyperplane_eq_singleton hu, Set.mem_singleton_iff] at hmem

/-! ### Fink–Rincón Bijection: Pointed Coherent Matching Fields and Combinatorial Types -/

private def IsWalk {V E : Type*} (src dst : E → V) : V → V → List E → Prop
  | u, v, [] => u = v
  | u, v, a :: l => src a = u ∧ IsWalk src dst (dst a) v l

private lemma IsWalk.append {V E : Type*} {src dst : E → V} :
    ∀ {u v w : V} {l₁ l₂ : List E},
      IsWalk src dst u v l₁ → IsWalk src dst v w l₂ → IsWalk src dst u w (l₁ ++ l₂)
  | _, _, _, [], _, h₁, h₂ => h₁ ▸ h₂
  | _, _, _, _ :: _, _, h₁, h₂ => ⟨h₁.1, IsWalk.append h₁.2 h₂⟩

private lemma IsWalk.split_append {V E : Type*} {src dst : E → V} :
    ∀ {u v : V} {l₁ l₂ : List E}, IsWalk src dst u v (l₁ ++ l₂) →
      ∃ w : V, IsWalk src dst u w l₁ ∧ IsWalk src dst w v l₂
  | u, _, [], _, h => ⟨u, rfl, h⟩
  | _, _, _ :: _, _, h => let ⟨w, hw₁, hw₂⟩ := IsWalk.split_append h.2; ⟨w, ⟨h.1, hw₁⟩, hw₂⟩

private lemma exists_dup_walk_split {V E β : Type*} {src dst : E → V} {f : E → β} :
    ∀ {u v : V} {l : List E}, IsWalk src dst u v l → ¬ (l.map f).Nodup →
      ∃ (p q r : List E) (a b : E), l = p ++ (a :: q) ++ (b :: r) ∧ f a = f b ∧
        IsWalk src dst u (src a) p ∧ IsWalk src dst (src a) (src b) (a :: q) ∧
        IsWalk src dst (src b) v (b :: r)
  | _, _, [], _, hnd => absurd List.nodup_nil hnd
  | u, v, x :: t, hw, hnd => by
    simp only [List.map_cons, List.nodup_cons, not_and] at hnd
    by_cases hmem : f x ∈ t.map f
    · obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hmem; obtain ⟨q, r, rfl⟩ := List.append_of_mem hy
      obtain ⟨w, hq, hr⟩ := IsWalk.split_append hw.2
      exact ⟨[], q, r, x, y, rfl, hfy.symm, hw.1.symm, ⟨rfl, hr.1 ▸ hq⟩, hr.1 ▸ hr⟩
    · obtain ⟨p, q, r, a, b, rfl, hab, hp, hq, hr⟩ := exists_dup_walk_split hw.2 (hnd hmem)
      exact ⟨x :: p, q, r, a, b, rfl, hab, ⟨hw.1, hp⟩, hq, hr⟩

private lemma split_closed_walk_of_not_nodup_src {V E : Type*} {src dst : E → V} {u : V}
    {l : List E} (hw : IsWalk src dst u u l) (hnd : ¬ (l.map src).Nodup) :
    ∃ (v : V) (l₁ l₂ : List E), l₁ ≠ [] ∧ l₂ ≠ [] ∧ l₁.length < l.length ∧ l₂.length < l.length ∧
      IsWalk src dst v v l₁ ∧ IsWalk src dst v v l₂ ∧
      (∀ f : E → ℝ, (l.map f).sum = (l₁.map f).sum + (l₂.map f).sum) ∧
      (∀ a : E, a ∈ l ↔ a ∈ l₁ ∨ a ∈ l₂) := by
  obtain ⟨p, q, r, a, b, rfl, hab, hp, haq, hbr⟩ := exists_dup_walk_split hw hnd
  exact ⟨src a, a :: q, (b :: r) ++ p, List.cons_ne_nil _ _, by simp, by simp; omega,
    by simp; omega, hab ▸ haq, IsWalk.append (hab ▸ hbr) hp,
    fun f ↦ by simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]; ring,
    fun x ↦ by simp only [List.mem_append, List.mem_cons]; tauto⟩

private lemma nodup_map_get_injective {α β : Type*} {f : α → β} {l : List α}
    (hnd : (l.map f).Nodup) : Function.Injective (fun i : Fin l.length ↦ f (l.get i)) :=
  fun i j hij ↦ Fin.ext (by
    simpa using congrArg Fin.val ((List.nodup_iff_injective_get.mp hnd)
      (show (l.map f).get (i.cast (List.length_map _).symm) =
        (l.map f).get (j.cast (List.length_map _).symm) by simpa using hij)))

private lemma list_sum_map_eq_fin_sum {E : Type*} (l : List E) (f : E → ℝ) :
    (l.map f).sum = ∑ i : Fin l.length, f (l.get i) := by
  conv_lhs => rw [← List.ofFn_get l, List.map_ofFn, List.sum_ofFn]
  rfl

private lemma closed_walk_nonneg_of_simple {V E : Type*} {src dst : E → V} {wt : E → ℝ}
    (hsimple : ∀ (u : V) (l : List E), l ≠ [] → IsWalk src dst u u l → (l.map src).Nodup →
      0 ≤ (l.map wt).sum) :
    ∀ (u : V) (l : List E), l ≠ [] → IsWalk src dst u u l → 0 ≤ (l.map wt).sum := by
  intro u l
  induction hlen : l.length using Nat.strong_induction_on generalizing u l with
  | ind n ih =>
    intro hne hw
    by_cases hnd : (l.map src).Nodup
    · exact hsimple u l hne hw hnd
    · obtain ⟨v, l₁, l₂, h1ne, h2ne, h1lt, h2lt, hw1, hw2, hsum, _⟩ :=
        split_closed_walk_of_not_nodup_src hw hnd
      rw [hsum wt]; linarith [ih _ (hlen ▸ h1lt) v l₁ rfl h1ne hw1,
        ih _ (hlen ▸ h2lt) v l₂ rfl h2ne hw2]

private theorem exists_potential_of_nonneg_cycles {V E : Type*} [Finite V] [Finite E]
    (src dst : E → V) (wt : E → ℝ)
    (hcyc : ∀ (u : V) (l : List E), l ≠ [] → IsWalk src dst u u l → 0 ≤ (l.map wt).sum) :
    ∃ x : V → ℝ, ∀ a : E, x (dst a) - x (src a) ≤ wt a := by
  classical
  let _ : Fintype V := Fintype.ofFinite V; let _ : Fintype E := Fintype.ofFinite E
  let N := Fintype.card V; let BWalk := (L : Fin (N + 1)) × (Fin L.val → E)
  have hshorten : ∀ (n : ℕ) (u v : V) (l : List E), l.length = n → IsWalk src dst u v l →
      ∃ l' : List E, l'.length ≤ N ∧ IsWalk src dst u v l' ∧ (l'.map wt).sum ≤ (l.map wt).sum := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u v l hlen hw
      by_cases hle : l.length ≤ N
      · exact ⟨l, hle, hw, le_rfl⟩
      · have hnd : ¬ (l.map src).Nodup := fun h ↦ by
          have := h.length_le_card; rw [List.length_map] at this; omega
        obtain ⟨p, q, r, a, b, rfl, hab, hp, haq, hbr⟩ := exists_dup_walk_split hw hnd
        have hsum2 := hcyc (src a) (a :: q) (List.cons_ne_nil _ _) (hab ▸ haq)
        obtain ⟨l', hl'len, hl'w, hl'sum⟩ := ih (p ++ (b :: r)).length (by simp [← hlen]; omega)
          u v (p ++ (b :: r)) rfl (IsWalk.append hp (hab ▸ hbr))
        refine ⟨l', hl'len, hl'w, ?_⟩
        simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hsum2 hl'sum ⊢
        linarith
  let Wset (v : V) := Finset.univ.filter fun q : BWalk ↦ ∃ u, IsWalk src dst u v (List.ofFn q.2)
  have hWne : ∀ v : V, (Wset v).Nonempty := fun v ↦
    ⟨⟨⟨0, Nat.succ_pos N⟩, Fin.elim0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, rfl⟩⟩
  let x (v : V) : ℝ := (Wset v).inf' (hWne v) fun q ↦ ((List.ofFn q.2).map wt).sum
  refine ⟨x, fun a ↦ ?_⟩
  obtain ⟨q, hq, hqeq⟩ := Finset.exists_mem_eq_inf' (hWne (src a))
    (fun q : BWalk ↦ ((List.ofFn q.2).map wt).sum)
  obtain ⟨u, hw⟩ := (Finset.mem_filter.mp hq).2
  obtain ⟨l', hl'len, hl'w, hl'sum⟩ := hshorten ((List.ofFn q.2) ++ [a]).length u (dst a)
    ((List.ofFn q.2) ++ [a]) rfl (IsWalk.append hw ⟨rfl, rfl⟩)
  have hle : x (dst a) ≤ (l'.map wt).sum := by
    have hm : (⟨⟨l'.length, Nat.lt_succ_of_le hl'len⟩, l'.get⟩ : BWalk) ∈ Wset (dst a) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, by rwa [List.ofFn_get]⟩
    have := Finset.inf'_le (f := fun q : BWalk ↦ ((List.ofFn q.2).map wt).sum) hm
    rwa [List.ofFn_get] at this
  simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton] at hl'sum
  have : x (src a) = ((List.ofFn q.2).map wt).sum := hqeq; linarith

private theorem exists_potential_of_cycle_pos {V E : Type*} [Finite V] [Finite E]
    (src dst : E → V) (wt : E → ℝ) (strict : E → Prop)
    (hnonneg : ∀ (u : V) (l : List E), l ≠ [] → IsWalk src dst u u l → 0 ≤ (l.map wt).sum)
    (hpos : ∀ (u : V) (l : List E), l ≠ [] → IsWalk src dst u u l →
      (∃ a ∈ l, strict a) → 0 < (l.map wt).sum) :
    ∃ x : V → ℝ, (∀ a : E, x (dst a) - x (src a) ≤ wt a) ∧
      (∀ a : E, strict a → x (dst a) - x (src a) < wt a) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V; let _ : Fintype E := Fintype.ofFinite E
  let N := Fintype.card V
  let Wset : Finset ℝ :=
    (Finset.univ.filter fun q : (L : Fin (N + 1)) × (Fin L.val → E) ↦
      ∃ u : V, List.ofFn q.2 ≠ [] ∧ IsWalk src dst u u (List.ofFn q.2) ∧
        ∃ a ∈ List.ofFn q.2, strict a).image fun q ↦ ((List.ofFn q.2).map wt).sum
  let δ : ℝ := if h : Wset.Nonempty then Wset.min' h else 1
  have hδpos : 0 < δ := by
    dsimp only [δ]; split_ifs with hne
    · obtain ⟨q, hq, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem Wset hne)
      obtain ⟨u, hne', hw, hst⟩ := (Finset.mem_filter.mp hq).2
      exact hmin ▸ hpos u (List.ofFn q.2) hne' hw hst
    · norm_num
  let ε : ℝ := δ / ((N : ℝ) + 1); have hεpos : 0 < ε := div_pos hδpos (by positivity)
  let wt' (a : E) : ℝ := if strict a then wt a - ε else wt a
  obtain ⟨x, hx⟩ := exists_potential_of_nonneg_cycles src dst wt'
    (closed_walk_nonneg_of_simple fun u l hne hw hnd ↦ by
      have hLle : l.length ≤ N := by simpa [N, List.length_map] using hnd.length_le_card
      by_cases hst : ∃ a ∈ l, strict a
      · have hqmem : (l.map wt).sum ∈ Wset := Finset.mem_image.mpr
          ⟨⟨⟨l.length, Nat.lt_succ_of_le hLle⟩, l.get⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, by simp [List.ofFn_get, hne, hw, hst]⟩,
            by simp [List.ofFn_get]⟩
        have hδle : δ ≤ (l.map wt).sum := by
          dsimp only [δ]; rw [dite_eq_left ⟨_, hqmem⟩]; exact Finset.min'_le Wset _ hqmem
        have hsum_ge : (l.map wt).sum - (l.length : ℝ) * ε ≤ (l.map wt').sum := by
          rw [list_sum_map_eq_fin_sum, list_sum_map_eq_fin_sum]
          simpa [Finset.sum_sub_distrib, nsmul_eq_mul] using
            Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) ↦
              show wt (l.get i) - ε ≤ wt' (l.get i) by dsimp only [wt']; split_ifs <;> linarith
        have : (l.length : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hLle
        have : ((N : ℝ) + 1) * ε = δ := by dsimp only [ε]; field_simp
        nlinarith
      · push Not at hst
        rw [List.map_congr_left (g := wt) fun a ha ↦ by simp [wt', hst a ha]]
        exact hnonneg u l hne hw)
  exact ⟨x, fun a ↦ by have := hx a; dsimp only [wt'] at this; split_ifs at this <;> linarith,
    fun a ha ↦ by have := hx a; simp only [wt', ite_eq_left ha] at this; linarith⟩

private lemma isWalk_get_succ {V E : Type*} {src dst : E → V} :
    ∀ {a b : V} {m : List E}, IsWalk src dst a b m →
      ∀ (i : ℕ) (hi : i < m.length),
        dst (m.get ⟨i, hi⟩) = if h : i + 1 < m.length then src (m.get ⟨i + 1, h⟩) else b
  | _, _, [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _, _, [e], hm, 0, _ => by simpa [IsWalk] using hm.2
  | _, _, [e], _, i + 1, hi => by simp at hi
  | _, _, e :: e' :: t, hm, 0, _ => by simpa using hm.2.1.symm
  | _, _, e :: e' :: t, hm, i + 1, hi => by
    simpa [Nat.succ_lt_succ_iff] using isWalk_get_succ hm.2 i (Nat.lt_of_succ_lt_succ hi)

private lemma isWalk_get_dst_eq_src {V E : Type*} {src dst : E → V} {u : V} {l : List E}
    (hw : IsWalk src dst u u l) (hl : l ≠ []) (i : Fin l.length) :
    dst (l.get i) =
      src (l.get ⟨(i.val + 1) % l.length, Nat.mod_lt _ (List.length_pos_of_ne_nil hl)⟩) := by
  have h := isWalk_get_succ hw i.val i.isLt
  split_ifs at h with hlt
  · exact h.trans (congrArg (fun k ↦ src (l.get k)) (Fin.ext (Nat.mod_eq_of_lt hlt).symm))
  · have heq : i.val + 1 = l.length := by have := i.isLt; omega
    have h0 : src (l.get ⟨0, List.length_pos_of_ne_nil hl⟩) = u := by
      cases l with | nil => exact absurd rfl hl | cons e t => exact hw.1
    rw [h, ← h0]; exact congrArg (fun k ↦ src (l.get k)) (Fin.ext (by simp [heq]))

private def IsSubMax {n d m : ℕ} (U : Matrix (Fin n) (Fin (d + 1)) ℝ)
    (r : Fin m → Fin n) (c : Fin m → Fin (d + 1)) : Prop :=
  ∀ τ : Equiv.Perm (Fin m), ∑ t : Fin m, U (r t) (c t) ≤ ∑ t : Fin m, U (r t) (c (τ t))

private theorem isSubMax_of_mem_maxTropSector {n d m : ℕ} {U : Matrix (Fin n) (Fin (d + 1)) ℝ}
    {r : Fin m → Fin n} {c : Fin m → Fin (d + 1)} {x : Fin (d + 1) → ℝ}
    (hx : ∀ t : Fin m, TropProjFin.mk x ∈ maxTropSector (c t) (TropProjFin.mk (U (r t)))) :
    IsSubMax U r c := fun τ ↦ by
  have hsum : ∑ t, (x (c (τ t)) - U (r t) (c (τ t))) ≤ ∑ t, (x (c t) - U (r t) (c t)) :=
    Finset.sum_le_sum fun t _ ↦ (mem_maxTropSector_mk_iff _ _ _).mp (hx t) (c (τ t))
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Equiv.sum_comp τ (fun t ↦ x (c t))] at hsum
  linarith

private theorem exists_mem_maxTropSector_of_isSubMax {n d m : ℕ}
    {U : Matrix (Fin n) (Fin (d + 1)) ℝ} {r : Fin m → Fin n} {c : Fin m → Fin (d + 1)}
    (hc : Function.Injective c) (hmax : IsSubMax U r c) :
    ∃ x : Fin (d + 1) → ℝ,
      ∀ t : Fin m, TropProjFin.mk x ∈ maxTropSector (c t) (TropProjFin.mk (U (r t))) := by
  classical
  let wt (e : Fin m × Fin m) : ℝ := U (r e.1) (c e.2) - U (r e.1) (c e.1)
  obtain ⟨y, hy⟩ := exists_potential_of_nonneg_cycles Prod.fst Prod.snd wt
    (closed_walk_nonneg_of_simple fun u l hne hw hnd ↦ by
      by_cases hlen1 : l.length = 1
      · rcases l with _ | ⟨a, _ | ⟨_, _⟩⟩
        · exact absurd rfl hne
        · simp [wt, hw.1.trans hw.2.symm]
        · simp at hlen1
      · have hk : 2 ≤ l.length := by have := List.length_pos_of_ne_nil hne; omega
        let v (i : Fin l.length) := (l.get i).1; have hv_inj := nodup_map_get_injective hnd
        let f (a : Fin m) : Fin m :=
          if h : ∃ i, v i = a then v (cyclicShift l.length hk (Classical.choose h)) else a
        let τ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp fun a b hab ↦ by
          dsimp only [f] at hab; split_ifs at hab with ha hb hb
          · rw [← Classical.choose_spec ha, ← Classical.choose_spec hb,
              (cyclicShift l.length hk).injective (hv_inj hab)]
          · exact absurd ⟨_, hab⟩ hb
          · exact absurd ⟨_, hab.symm⟩ ha
          · exact hab)
        have hτv : ∀ i : Fin l.length, τ (v i) = (l.get i).2 := fun i ↦ by
          change f (v i) = _; dsimp only [f]
          rw [dite_eq_left ⟨i, rfl⟩, hv_inj (Classical.choose_spec (⟨i, rfl⟩ : ∃ j, v j = v i))]
          exact (isWalk_get_dst_eq_src hw hne i).symm
        have hsum_eq : (l.map wt).sum = ∑ a : Fin m, (U (r a) (c (τ a)) - U (r a) (c a)) := by
          rw [list_sum_map_eq_fin_sum]; symm
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image v)) fun a _ ha ↦ by
            have hnot : ¬ ∃ i, v i = a := fun ⟨i, hi⟩ ↦ ha (by simp [← hi])
            rw [show τ a = a from dite_eq_right hnot, sub_self],
            Finset.sum_image fun _ _ _ _ h ↦ hv_inj h]
          exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [wt]; rw [hτv i]
        have := hmax τ; rw [hsum_eq, Finset.sum_sub_distrib]; linarith)
  let B : ℝ := ∑ t : Fin m, (|y t| + 2 * ∑ k : Fin (d + 1), |U (r t) k|)
  let x (j : Fin (d + 1)) : ℝ := if h : ∃ a : Fin m, c a = j then y (Classical.choose h) else -B - 1
  have hxc : ∀ a : Fin m, x (c a) = y a := fun a ↦ by
    dsimp only [x]
    rw [dite_eq_left ⟨a, rfl⟩, hc (Classical.choose_spec (⟨a, rfl⟩ : ∃ b, c b = c a))]
  refine ⟨x, fun a ↦ (mem_maxTropSector_mk_iff _ _ _).mpr fun j ↦ ?_⟩; rw [hxc a]
  by_cases hj : ∃ b : Fin m, c b = j
  · obtain ⟨b, rfl⟩ := hj; rw [hxc b]; have := hy (a, b); dsimp only [wt] at this; linarith
  · rw [show x j = -B - 1 from by dsimp only [x]; exact dite_eq_right hj]
    have h1 : |y a| + 2 * ∑ k : Fin (d + 1), |U (r a) k| ≤ B :=
      Finset.single_le_sum (f := fun t ↦ |y t| + 2 * ∑ k : Fin (d + 1), |U (r t) k|)
        (fun _ _ ↦ add_nonneg (abs_nonneg _) (mul_nonneg (by norm_num)
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))) (Finset.mem_univ a)
    have h2 : ∀ k, |U (r a) k| ≤ ∑ k' : Fin (d + 1), |U (r a) k'| := fun k ↦
      Finset.single_le_sum (f := fun k' ↦ |U (r a) k'|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)
    linarith [h2 j, h2 (c a), neg_abs_le (y a), neg_abs_le (U (r a) j), le_abs_self (U (r a) (c a))]

private lemma pointedAugment_castAdd_fixed {n d : ℕ} {U : Matrix (Fin n) (Fin (d + 1)) ℝ}
    {I : RowSubset ((d + 1) + n) (d + 1)} {σ : Equiv.Perm (Fin (d + 1))}
    (hfin : matchingWeight (Matrix.pointedAugment ((-U).map WithBot.some)) I σ ≠ ⊥)
    {a j : Fin (d + 1)} (haj : I.val.orderEmbOfFin I.property a = Fin.castAdd n j) : σ a = j := by
  by_contra hne; rw [matchingWeight_def] at hfin
  refine hfin (WithBot.sum_eq_bot_iff.mpr ⟨a, Finset.mem_univ a, ?_⟩)
  rw [haj, Matrix.pointedAugment_castAdd, Matrix.tropOne_apply]; exact ite_eq_right (Ne.symm hne)

private theorem isSubMax_iff_edges_pointedAugment {n d m : ℕ}
    {U : Matrix (Fin n) (Fin (d + 1)) ℝ} {Λ : MatchingField ((d + 1) + n) (d + 1)}
    (hΛ : Λ.IsRealizedBy (Matrix.pointedAugment ((-U).map WithBot.some)))
    {r : Fin m → Fin n} {c : Fin m → Fin (d + 1)}
    (hr : Function.Injective r) (hc : Function.Injective c)
    (I : RowSubset ((d + 1) + n) (d + 1))
    (hI : I.val = (Finset.univ.image c)ᶜ.map (Fin.castAddEmb n) ∪
      (Finset.univ.image r).map (Fin.natAddEmb (d + 1))) :
    IsSubMax U r c ↔ ∀ t : Fin m, (Fin.natAdd (d + 1) (r t), c t) ∈ Λ.edges I := by
  classical
  let e := I.val.orderEmbOfFin I.property
  have hpos_ex : ∀ t : Fin m, ∃ a : Fin (d + 1), e a = Fin.natAdd (d + 1) (r t) := fun t ↦ by
    have hm : Fin.natAdd (d + 1) (r t) ∈ (I.val : Set _) := by
      rw [hI]; exact Finset.mem_union_right _
        (Finset.mem_map.mpr ⟨r t, Finset.mem_image_of_mem r (Finset.mem_univ t), rfl⟩)
    rwa [← Finset.range_orderEmbOfFin I.val I.property] at hm
  let pos (t : Fin m) := Classical.choose (hpos_ex t)
  have hpos : ∀ t, e (pos t) = Fin.natAdd (d + 1) (r t) := fun t ↦ Classical.choose_spec (hpos_ex t)
  have hpos_inj : Function.Injective pos := fun t₁ t₂ h ↦ hr (Fin.ext (by
    have := congrArg Fin.val ((hpos t₁).symm.trans (h ▸ hpos t₂)); simp at this; omega))
  have hpos_compl : ∀ a : Fin (d + 1), (¬ ∃ t : Fin m, pos t = a) →
      ∃ j ∈ (Finset.univ.image c)ᶜ, e a = Fin.castAdd n j := fun a ha ↦ by
    have hm : e a ∈ I.val := I.val.orderEmbOfFin_mem I.property a; rw [hI, Finset.mem_union] at hm
    rcases hm with h1 | h2
    · obtain ⟨j, hj, hjeq⟩ := Finset.mem_map.mp h1; exact ⟨j, hj, hjeq.symm⟩
    · obtain ⟨k, hk, hkeq⟩ := Finset.mem_map.mp h2; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hk
      exact absurd ⟨t, e.injective ((hpos t).trans hkeq)⟩ ha
  have hwt_of_fix : ∀ (σ : Equiv.Perm (Fin (d + 1))) (τ : Equiv.Perm (Fin m)),
      (∀ t, σ (pos t) = c (τ t)) → (∀ a j, e a = Fin.castAdd n j → σ a = j) →
      matchingWeight (Matrix.pointedAugment ((-U).map WithBot.some)) I σ =
        ((∑ t : Fin m, (-U) (r t) (c (τ t)) : ℝ) : WithBot ℝ) := fun σ τ hσp hσc ↦ by
    rw [matchingWeight_def, WithBot.coe_sum,
      ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image pos)) fun a _ ha ↦ by
        obtain ⟨j, _, hj⟩ := hpos_compl a fun ⟨t, ht⟩ ↦ ha (by simp [← ht])
        rw [show I.val.orderEmbOfFin I.property a = Fin.castAdd n j from hj,
          Matrix.pointedAugment_castAdd, hσc a j hj, Matrix.tropOne_apply]; simp,
      Finset.sum_image fun _ _ _ _ h ↦ hpos_inj h]
    exact Finset.sum_congr rfl fun t _ ↦ by
      rw [show I.val.orderEmbOfFin I.property (pos t) = Fin.natAdd (d + 1) (r t) from hpos t,
        Matrix.pointedAugment_natAdd, Matrix.map_apply, hσp t]
  have hΛ_fix : ∀ a j, e a = Fin.castAdd n j → Λ I a = j := fun _ _ hj ↦
    pointedAugment_castAdd_fixed (hΛ I).1 hj
  have hΛ_inJ : ∀ t : Fin m, ∃ s : Fin m, c s = Λ I (pos t) := fun t ↦ by
    by_contra hnot
    have hm : Fin.castAdd n (Λ I (pos t)) ∈ (I.val : Set _) := by
      rw [hI]; exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨Λ I (pos t),
        Finset.mem_compl.mpr fun hm ↦ let ⟨s, _, hs⟩ := Finset.mem_image.mp hm; hnot ⟨s, hs⟩, rfl⟩)
    rw [← Finset.range_orderEmbOfFin I.val I.property] at hm; obtain ⟨a, ha⟩ := hm
    rw [← (Λ I).injective (hΛ_fix a (Λ I (pos t)) ha).symm] at ha
    have := congrArg Fin.val ((hpos t).symm.trans ha); simp at this; omega
  let τΛ : Equiv.Perm (Fin m) := Equiv.ofBijective (fun t ↦ Classical.choose (hΛ_inJ t))
    (Finite.injective_iff_bijective.mp fun t₁ t₂ h ↦ hpos_inj ((Λ I).injective
      ((Classical.choose_spec (hΛ_inJ t₁)).symm.trans (h ▸ Classical.choose_spec (hΛ_inJ t₂)))))
  have hΛ_pos : ∀ t, Λ I (pos t) = c (τΛ t) := fun t ↦ (Classical.choose_spec (hΛ_inJ t)).symm
  have hlt_of_ne : ∀ τ : Equiv.Perm (Fin m), τ ≠ τΛ →
      ∑ t, U (r t) (c (τΛ t)) < ∑ t, U (r t) (c (τ t)) := fun τ hne ↦ by
    let g (a : Fin (d + 1)) := if h : ∃ t, pos t = a then c (τ (Classical.choose h))
      else Classical.choose (hpos_compl a h)
    let σ := Equiv.ofBijective g (Finite.injective_iff_bijective.mp fun a b hab ↦ by
      dsimp only [g] at hab; split_ifs at hab with ha hb hb
      · rw [← Classical.choose_spec ha, ← Classical.choose_spec hb, τ.injective (hc hab)]
      · exact absurd (Finset.mem_image_of_mem c (Finset.mem_univ _))
          (Finset.mem_compl.mp (hab ▸ (Classical.choose_spec (hpos_compl b hb)).1))
      · exact absurd (Finset.mem_image_of_mem c (Finset.mem_univ _))
          (Finset.mem_compl.mp (hab.symm ▸ (Classical.choose_spec (hpos_compl a ha)).1))
      · exact e.injective ((Classical.choose_spec (hpos_compl a ha)).2.trans
          (by rw [hab]; exact (Classical.choose_spec (hpos_compl b hb)).2.symm)))
    have hσp : ∀ t, σ (pos t) = c (τ t) := fun t ↦ by
      change g (pos t) = _; dsimp only [g]
      rw [dite_eq_left ⟨t, rfl⟩, hpos_inj (Classical.choose_spec (⟨t, rfl⟩ : ∃ s, pos s = pos t))]
    have hσc : ∀ a j, e a = Fin.castAdd n j → σ a = j := fun a j hj ↦ by
      have hnot : ¬ ∃ t, pos t = a := fun ⟨t, ht⟩ ↦ by
        have := congrArg Fin.val ((hpos t).symm.trans (ht ▸ hj)); simp at this; omega
      change g a = j; dsimp only [g]; rw [dite_eq_right hnot]
      have h := congrArg Fin.val ((Classical.choose_spec (hpos_compl a hnot)).2.symm.trans hj)
      exact Fin.ext (by simpa using h)
    have hlt := (hΛ I).2 σ fun h ↦ hne (Equiv.ext fun t ↦ hc (by rw [← hσp t, h, hΛ_pos t]))
    rw [hwt_of_fix σ τ hσp hσc, hwt_of_fix (Λ I) τΛ hΛ_pos hΛ_fix, WithBot.coe_lt_coe] at hlt
    simp only [Matrix.neg_apply, Finset.sum_neg_distrib] at hlt; linarith
  refine ⟨fun hmax t ↦ ?_, fun hedges τ ↦ ?_⟩
  · have h1 : τΛ = 1 := by_contra fun h ↦ absurd (hmax τΛ) (not_le.mpr (hlt_of_ne 1 (Ne.symm h)))
    exact (mem_edges_iff Λ I _ _).mpr ⟨pos t, hpos t, by rw [hΛ_pos t, h1]; rfl⟩
  · have h1 : τΛ = 1 := Equiv.ext fun t ↦ hc (by
      obtain ⟨a, ha, hca⟩ := (mem_edges_iff Λ I _ _).mp (hedges t)
      rw [← hΛ_pos t, e.injective ((hpos t).trans ha.symm), hca]; rfl)
    exact if hτ : τ = 1 then by rw [hτ]; exact le_rfl
      else le_of_lt (by simpa [h1] using hlt_of_ne τ (h1 ▸ hτ))

/-- Direction 1 of the Fink–Rincón bijection: the labeled combinatorial type of a max-tropical
hyperplane arrangement determines its pointed coherent matching field. -/
theorem eq_of_maxTropArrangementType_eq {n d : ℕ}
    {U₁ U₂ : Matrix (Fin n) (Fin (d + 1)) ℝ} {Λ₁ Λ₂ : MatchingField ((d + 1) + n) (d + 1)}
    (hΛ₁ : Λ₁.IsRealizedBy (Matrix.pointedAugment ((-U₁).map WithBot.some)))
    (hΛ₂ : Λ₂.IsRealizedBy (Matrix.pointedAugment ((-U₂).map WithBot.some)))
    (hC : maxTropArrangementType (fun i ↦ TropProjFin.mk (U₁ i)) =
          maxTropArrangementType (fun i ↦ TropProjFin.mk (U₂ i))) :
    Λ₁ = Λ₂ := by
  classical
  funext I; let e := I.val.orderEmbOfFin I.property
  let Snat := Finset.univ.filter fun a : Fin (d + 1) ↦ ∃ k : Fin n, e a = Fin.natAdd (d + 1) k
  let eS : Fin Snat.card ≃ Snat := (Fintype.equivFinOfCardEq (Fintype.card_coe Snat)).symm
  let r (t : Fin Snat.card) := Classical.choose (Finset.mem_filter.mp (eS t).property).2
  have hr_eq : ∀ t, e (eS t).val = Fin.natAdd (d + 1) (r t) := fun t ↦
    Classical.choose_spec (Finset.mem_filter.mp (eS t).property).2
  let c (t : Fin Snat.card) := Λ₁ I (eS t).val
  have hr : Function.Injective r := fun t₁ t₂ h ↦
    eS.injective (Subtype.ext (e.injective ((hr_eq t₁).trans (by rw [h, hr_eq t₂]))))
  have hc : Function.Injective c := fun t₁ t₂ h ↦ eS.injective (Subtype.ext ((Λ₁ I).injective h))
  have hI : I.val = (Finset.univ.image c)ᶜ.map (Fin.castAddEmb n) ∪
      (Finset.univ.image r).map (Fin.natAddEmb (d + 1)) := by
    ext x; simp only [Finset.mem_union, Finset.mem_map, Finset.mem_compl, Finset.mem_image,
      Finset.mem_univ, true_and, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · obtain ⟨a, ha⟩ : x ∈ Set.range e := Finset.range_orderEmbOfFin I.val I.property ▸ hx
      rcases fin_add_cases_or (e a) with ⟨j, hj⟩ | ⟨k, hk⟩
      · left; refine ⟨j, fun ⟨t, ht⟩ ↦ ?_, hj.symm.trans ha⟩
        have h2 := (Λ₁ I).injective ((pointedAugment_castAdd_fixed (hΛ₁ I).1 hj).trans ht.symm)
        have := congrArg Fin.val ((hr_eq t).symm.trans (h2 ▸ hj)); simp at this; omega
      · right; have haS : a ∈ Snat := Finset.mem_filter.mpr ⟨Finset.mem_univ a, k, hk⟩
        refine ⟨k, ⟨eS.symm ⟨a, haS⟩, Fin.ext ?_⟩, hk.symm.trans ha⟩
        have hv := congrArg Fin.val ((hr_eq (eS.symm ⟨a, haS⟩)).symm.trans (by simpa using hk))
        simp at hv; omega
    · rintro (⟨j, hj, rfl⟩ | ⟨k, ⟨t, rfl⟩, rfl⟩)
      · let a := (Λ₁ I).symm j; have haI : e a ∈ I.val := I.val.orderEmbOfFin_mem I.property a
        rcases fin_add_cases_or (e a) with ⟨j', hj'⟩ | ⟨k, hk⟩
        · exact ((pointedAugment_castAdd_fixed (hΛ₁ I).1 hj').symm.trans
            ((Λ₁ I).apply_symm_apply j)) ▸ hj' ▸ haI
        · exact absurd ⟨eS.symm ⟨a, by simp [Snat, hk]⟩, by simp [c, a]⟩ hj
      · rw [← hr_eq t]; exact I.val.orderEmbOfFin_mem I.property (eS t).val
  obtain ⟨x₁, hx₁⟩ := exists_mem_maxTropSector_of_isSubMax hc
    ((isSubMax_iff_edges_pointedAugment hΛ₁ hr hc I hI).mpr fun t ↦
      (mem_edges_iff Λ₁ I _ _).mpr ⟨(eS t).val, hr_eq t, rfl⟩)
  obtain ⟨x₂q, hx₂q⟩ := (mem_maxTropArrangementType_iff _ _).mp
    (show maxTropPointType (fun i ↦ TropProjFin.mk (U₁ i)) (TropProjFin.mk x₁) ∈
      maxTropArrangementType (fun i ↦ TropProjFin.mk (U₂ i)) by
      rw [← hC, mem_maxTropArrangementType_iff]; exact ⟨TropProjFin.mk x₁, rfl⟩)
  obtain ⟨x₂, rfl⟩ := TropProjFin.exists_mk x₂q
  have hΛ₂_edges := (isSubMax_iff_edges_pointedAugment hΛ₂ hr hc I hI).mp
    (isSubMax_of_mem_maxTropSector fun t ↦ (mem_maxTropPointType_iff _ _ _ _).mp
      (by rw [hx₂q, mem_maxTropPointType_iff]; exact hx₁ t))
  refine Equiv.ext fun a ↦ ?_
  rcases fin_add_cases_or (e a) with ⟨j, hj⟩ | ⟨k, hk⟩
  · exact (pointedAugment_castAdd_fixed (hΛ₁ I).1 hj).trans
      (pointedAugment_castAdd_fixed (hΛ₂ I).1 hj).symm
  · let t := eS.symm ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, k, hk⟩⟩
    obtain ⟨b, hb, hcb⟩ := (mem_edges_iff Λ₂ I _ _).mp (hΛ₂_edges t)
    have hba : b = a := e.injective (hb.trans ((hr_eq t).symm.trans (by simp [t])))
    rw [hba] at hcb; rw [hcb]; simp [c, t]

private theorem mem_maxTropArrangementType_iff_isSubMax {n d : ℕ}
    {U : Matrix (Fin n) (Fin (d + 1)) ℝ}
    (hgen : Matrix.IsTropGeneric (Matrix.pointedAugment ((-U).map WithBot.some)))
    (T : PointType n d) :
    T ∈ maxTropArrangementType (fun i ↦ TropProjFin.mk (U i)) ↔
      (∀ k : Fin n, ∃ j : Fin (d + 1), k ∈ T j) ∧
      (∀ (m : ℕ) (r : Fin m → Fin n) (c : Fin m → Fin (d + 1)),
        Function.Injective r → Function.Injective c → (∀ t : Fin m, r t ∈ T (c t)) →
        IsSubMax U r c) := by
  classical
  refine ⟨fun hT ↦ ?_, fun ⟨hcov, hsub⟩ ↦ ?_⟩
  · obtain ⟨xq, rfl⟩ := (mem_maxTropArrangementType_iff _ _).mp hT
    obtain ⟨x, rfl⟩ := TropProjFin.exists_mk xq
    exact ⟨fun k ↦ let ⟨j, hj⟩ := exists_mem_maxTropSector (TropProjFin.mk x) (TropProjFin.mk (U k))
        ⟨j, (mem_maxTropPointType_iff _ _ _ _).mpr hj⟩,
      fun _ _ _ _ _ hmem ↦ isSubMax_of_mem_maxTropSector fun t ↦
        (mem_maxTropPointType_iff _ _ _ _).mp (hmem t)⟩
  · let E := {p : Fin n × Fin (d + 1) × Fin (d + 1) // p.1 ∈ T p.2.1}
    let src (p : E) := p.val.2.1; let dst (p : E) := p.val.2.2
    let wt (p : E) := U p.val.1 p.val.2.2 - U p.val.1 p.val.2.1; let strict (p : E) :=
        p.val.1 ∉ T p.val.2.2
    have hcyc : ∀ (L : ℕ) (u : Fin (d + 1)) (l : List E), l.length = L → l ≠ [] →
        IsWalk src dst u u l →
        0 ≤ (l.map wt).sum ∧ ((∃ a ∈ l, strict a) → 0 < (l.map wt).sum) := by
      intro L; induction L using Nat.strong_induction_on with
      | ind L ih =>
        intro u l hlen hne hw
        by_cases hlen1 : l.length = 1
        · rcases l with _ | ⟨a, _ | ⟨_, _⟩⟩
          · exact absurd rfl hne
          · have hsd : a.val.2.1 = a.val.2.2 := hw.1.trans hw.2.symm
            exact ⟨by simp [wt, hsd], fun ⟨b, hb, hst⟩ ↦
              absurd (hsd ▸ a.property) (List.mem_singleton.mp hb ▸ hst)⟩
          · simp at hlen1
        · by_cases hndV : (l.map src).Nodup
          · by_cases hndK : (l.map fun a : E ↦ a.val.1).Nodup
            · have hm : 2 ≤ l.length := by have := List.length_pos_of_ne_nil hne; omega
              let r (i : Fin l.length) := (l.get i).val.1; let c (i : Fin l.length) := src (l.get i)
              have hr := nodup_map_get_injective hndK; have hc := nodup_map_get_injective hndV
              have hlt := cyclicShift_sum_lt_of_generic hm hgen hr hc fun τ ↦ by
                have := hsub l.length r c hr hc (fun i ↦ (l.get i).property) τ
                simp only [Matrix.neg_apply, Finset.sum_neg_distrib]; linarith
              have hsum : (l.map wt).sum =
                  (∑ i, U (r i) (c (cyclicShift l.length hm i))) - ∑ i, U (r i) (c i) := by
                rw [list_sum_map_eq_fin_sum, ← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun i _ ↦ by
                  change U (r i) (dst (l.get i)) - U (r i) (c i) = _
                  rw [isWalk_get_dst_eq_src hw hne i]; rfl
              simp only [Matrix.neg_apply, Finset.sum_neg_distrib] at hlt
              exact ⟨by linarith, fun _ ↦ by linarith⟩
            · obtain ⟨p, q, r, a, b, rfl, hab, hp, haq, hbr⟩ := exists_dup_walk_split hw hndK
              let a' : E := ⟨(a.val.1, src a, dst b), a.property⟩
              let b' : E := ⟨(a.val.1, src b, dst a), hab ▸ b.property⟩
              have h1 := ih (b' :: q).length (by simp [← hlen]; omega) (src b) (b' :: q) rfl
                (List.cons_ne_nil _ _) ⟨rfl, haq.2⟩
              have h2 := ih ((a' :: r) ++ p).length (by simp [← hlen]; omega) (src a)
                ((a' :: r) ++ p) rfl (by simp) (IsWalk.append ⟨rfl, hbr.2⟩ hp)
              have hwt_eq : ((p ++ (a :: q) ++ (b :: r)).map wt).sum =
                  ((b' :: q).map wt).sum + (((a' :: r) ++ p).map wt).sum := by
                simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, wt,
                  a', b', src, dst, ← hab]; ring
              refine ⟨by linarith [h1.1, h2.1], fun ⟨x, hx, hst⟩ ↦ ?_⟩
              simp only [List.mem_append, List.mem_cons] at hx
              rcases hx with (hx | rfl | hx) | (rfl | hx)
              · linarith [h1.1, h2.2 ⟨x, by simp [hx], hst⟩]
              · linarith [h1.2 ⟨b', by simp, hst⟩, h2.1]
              · linarith [h1.2 ⟨x, by simp [hx], hst⟩, h2.1]
              · linarith [h1.1, h2.2 ⟨a', by simp, by simpa [strict, a', dst, ← hab] using hst⟩]
              · linarith [h1.1, h2.2 ⟨x, by simp [hx], hst⟩]
          · obtain ⟨v, l₁, l₂, h1ne, h2ne, h1lt, h2lt, hw1, hw2, hsum, hmem⟩ :=
              split_closed_walk_of_not_nodup_src hw hndV
            have h1 := ih l₁.length (hlen ▸ h1lt) v l₁ rfl h1ne hw1
            have h2 := ih l₂.length (hlen ▸ h2lt) v l₂ rfl h2ne hw2
            rw [hsum wt]; refine ⟨by linarith [h1.1, h2.1], fun ⟨a, ha, hst⟩ ↦ ?_⟩
            exact ((hmem a).mp ha).elim (fun h ↦ by linarith [h1.2 ⟨a, h, hst⟩, h2.1])
              fun h ↦ by linarith [h1.1, h2.2 ⟨a, h, hst⟩]
    obtain ⟨x, hle, hlt⟩ := exists_potential_of_cycle_pos src dst wt strict
      (fun u l hne hw ↦ (hcyc l.length u l rfl hne hw).1)
      (fun u l hne hw ↦ (hcyc l.length u l rfl hne hw).2)
    refine (mem_maxTropArrangementType_iff _ _).mpr
      ⟨TropProjFin.mk x, funext fun j ↦ Finset.ext fun k ↦ ?_⟩
    rw [mem_maxTropPointType_iff, mem_maxTropSector_mk_iff]
    refine ⟨fun hsec ↦ by_contra fun hnot ↦ ?_, fun hk j' ↦ by
      have := hle ⟨(k, j, j'), hk⟩; dsimp only [src, dst, wt] at this; linarith⟩
    obtain ⟨j₁, hj₁⟩ := hcov k; have h1 := hlt ⟨(k, j₁, j), hj₁⟩ hnot; have h2 := hsec j₁
    dsimp only [src, dst, wt] at h1; linarith

/-- Direction 2 of the Fink–Rincón bijection: a pointed coherent matching field determines the
labeled combinatorial type of any max-tropical hyperplane arrangement realizing it. -/
theorem maxTropArrangementType_eq_of_eq {n d : ℕ}
    {U₁ U₂ : Matrix (Fin n) (Fin (d + 1)) ℝ} {Λ : MatchingField ((d + 1) + n) (d + 1)}
    (hΛ₁ : Λ.IsRealizedBy (Matrix.pointedAugment ((-U₁).map WithBot.some)))
    (hΛ₂ : Λ.IsRealizedBy (Matrix.pointedAugment ((-U₂).map WithBot.some))) :
    maxTropArrangementType (fun i ↦ TropProjFin.mk (U₁ i)) =
      maxTropArrangementType (fun i ↦ TropProjFin.mk (U₂ i)) := by
  classical
  have hgen₁ := (isTropGeneric_iff_exists_isRealizedBy _).mpr ⟨Λ, hΛ₁⟩
  have hgen₂ := (isTropGeneric_iff_exists_isRealizedBy _).mpr ⟨Λ, hΛ₂⟩
  have hsub_iff : ∀ {m : ℕ} {r : Fin m → Fin n} {c : Fin m → Fin (d + 1)},
      Function.Injective r → Function.Injective c → (IsSubMax U₁ r c ↔ IsSubMax U₂ r c) := by
    intro m r c hr hc; let J := Finset.univ.image c; let K := Finset.univ.image r
    have hdisj : Disjoint (Jᶜ.map (Fin.castAddEmb n)) (K.map (Fin.natAddEmb (d + 1))) :=
      Finset.disjoint_left.mpr fun x h1 h2 ↦ by
        obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp h1; obtain ⟨b, _, hEq⟩ := Finset.mem_map.mp h2
        have := congrArg Fin.val hEq; simp at this; omega
    have hcard : (Jᶜ.map (Fin.castAddEmb n) ∪ K.map (Fin.natAddEmb (d + 1))).card = d + 1 := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map, Finset.card_compl,
        Fintype.card_fin, Finset.card_image_of_injective _ hc, Finset.card_image_of_injective _ hr]
      have : J.card ≤ d + 1 := by simpa using Finset.card_le_univ J
      have hJc : J.card = m := by rw [Finset.card_image_of_injective _ hc]; simp
      simp; omega
    let I : RowSubset ((d + 1) + n) (d + 1) := ⟨_, hcard⟩
    rw [isSubMax_iff_edges_pointedAugment hΛ₁ hr hc I rfl,
      isSubMax_iff_edges_pointedAugment hΛ₂ hr hc I rfl]
  ext T
  rw [mem_maxTropArrangementType_iff_isSubMax hgen₁, mem_maxTropArrangementType_iff_isSubMax hgen₂]
  exact and_congr_right fun _ ↦ forall₅_congr fun _ _ _ hr hc ↦
    imp_congr_right fun _ ↦ hsub_iff hr hc

/-- The Fink–Rincón bijection between pointed coherent matching fields of type
`(n + (d + 1), d + 1)` and labeled combinatorial types of arrangements of `n` max-tropical
hyperplanes in general position in `TropProjFin d`. -/
noncomputable def pointedCoherentMatchingFieldsEquivCombinatorialTypes (n d : ℕ) :
    {Λ // Λ ∈ pointedCoherentMatchingFields (n + (d + 1)) (d + 1)} ≃
      {C // C ∈ combinatorialTypes n d} := by
  classical
  let eComm : {Λ // Λ ∈ pointedCoherentMatchingFields (n + (d + 1)) (d + 1)} ≃
      {Λ // Λ ∈ pointedCoherentMatchingFields ((d + 1) + n) (d + 1)} :=
    Equiv.cast (by rw [Nat.add_comm])
  have hreal : ∀ Λ : {Λ // Λ ∈ pointedCoherentMatchingFields ((d + 1) + n) (d + 1)},
      ∃ U : Matrix (Fin n) (Fin (d + 1)) ℝ,
        Λ.val.IsRealizedBy (Matrix.pointedAugment ((-U).map WithBot.some)) := fun Λ ↦
    let ⟨B, hB⟩ := isPointed_add_iff_exists_pointedAugment.mp
      (mem_pointedCoherentMatchingFields.mp Λ.property)
    ⟨-B, by simpa using hB⟩
  let toC : {Λ // Λ ∈ pointedCoherentMatchingFields ((d + 1) + n) (d + 1)} →
      {C // C ∈ combinatorialTypes n d} := fun Λ ↦
    ⟨maxTropArrangementType (fun i ↦ TropProjFin.mk (Classical.choose (hreal Λ) i)),
      (mem_combinatorialTypes_iff _).mpr ⟨_,
        (isMaxGeneralPosition_iff_of_mk fun _ ↦ rfl).mpr
          ((isTropGeneric_iff_exists_isRealizedBy _).mpr ⟨Λ.val, Classical.choose_spec (hreal Λ)⟩),
        rfl⟩⟩
  refine eComm.trans (Equiv.ofBijective toC ⟨fun Λ₁ Λ₂ heq ↦ Subtype.ext ?_, fun C ↦ ?_⟩)
  · exact eq_of_maxTropArrangementType_eq (Classical.choose_spec (hreal Λ₁))
      (Classical.choose_spec (hreal Λ₂)) (congrArg Subtype.val heq)
  · obtain ⟨u, ⟨U, hU, hgen⟩, hC⟩ := (mem_combinatorialTypes_iff _).mp C.property
    let Λ := matchingFieldOfGeneric hgen; have hΛreal := matchingFieldOfGeneric_isRealizedBy hgen
    have hΛmem : Λ ∈ pointedCoherentMatchingFields ((d + 1) + n) (d + 1) :=
      mem_pointedCoherentMatchingFields.mpr
        (isPointed_add_iff_exists_pointedAugment.mpr ⟨-U, hΛreal⟩)
    refine ⟨⟨Λ, hΛmem⟩, Subtype.ext ?_⟩; dsimp only [toC]
    rw [maxTropArrangementType_eq_of_eq (Classical.choose_spec (hreal ⟨Λ, hΛmem⟩)) hΛreal]
    simpa [funext hU] using hC

/-- Fink–Rincón enumeration theorem: the number of labeled combinatorial types of arrangements of
`n` max-tropical hyperplanes in general position in `TropProjFin d` equals the number of pointed
coherent matching fields of type `(n + (d + 1), d + 1)`. -/
theorem card_combinatorialTypes_eq_card_pointed (n d : ℕ) :
    (combinatorialTypes n d).card =
      (pointedCoherentMatchingFields (n + (d + 1)) (d + 1)).card := by
  simpa using (Fintype.card_congr (pointedCoherentMatchingFieldsEquivCombinatorialTypes n d)).symm

/-! ### Non-Vacuity Witnesses -/

/-- Concrete configuration of two points in `TropProjFin 1` that is in max-general position. -/
def witnessMaxGeneralPosition : Fin 2 → TropProjFin 1
  | ⟨0, _⟩ => TropProjFin.mk ![0, 0]
  | ⟨1, _⟩ => TropProjFin.mk ![1, 0]

/-- Concrete configuration of two coinciding points in `TropProjFin 1` that is not in max-general
position. -/
def witnessNotMaxGeneralPosition : Fin 2 → TropProjFin 1 := fun _ ↦ TropProjFin.mk ![0, 0]

/-- `witnessMaxGeneralPosition` is in max-general position. -/
theorem isMaxGeneralPosition_witnessMaxGeneralPosition :
    IsMaxGeneralPosition witnessMaxGeneralPosition := by
  let U : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 0], ![1, 0]]
  refine (isMaxGeneralPosition_iff_of_mk (U := U) fun i ↦ by fin_cases i <;> rfl).mpr ?_
  rw [Matrix.isTropGeneric_pointedAugment_iff]; intro k K hK J hJ
  have hk : k ≤ 2 := by rw [← hK]; exact le_trans (Finset.card_le_univ K) (by simp)
  rw [Matrix.isTropNonsingular_iff]
  match k with
  | 0 | 1 => exact ⟨1, by simp, fun σ hne ↦ absurd (Subsingleton.elim σ 1) hne⟩
  | 2 =>
    have hord : ∀ {S : Finset (Fin 2)} (hS : S.card = 2) (a : Fin 2), S.orderEmbOfFin hS a = a :=
      fun {S} hS a ↦ (congrFun (Finset.orderEmbOfFin_unique hS
        (fun b ↦ by simp [Finset.eq_univ_of_card S (by simp [hS])]) fun _ _ h ↦ h) a).symm
    refine ⟨1, by simp [Fin.sum_univ_two, hord hK, hord hJ, U], fun σ hne ↦ ?_⟩
    have hσs : σ = Equiv.swap 0 1 := by revert σ hne; decide
    subst hσs
    simp only [Fin.sum_univ_two, Matrix.submatrix_apply, Matrix.map_apply, Matrix.neg_apply,
      hord hK, hord hJ, Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_lt_coe]
    change -(0 : ℝ) + -1 < -(0 : ℝ) + -0; norm_num
  | _ + 3 => omega

/-- `witnessNotMaxGeneralPosition` is not in max-general position. -/
theorem not_isMaxGeneralPosition_witnessNotMaxGeneralPosition :
    ¬ IsMaxGeneralPosition witnessNotMaxGeneralPosition := by
  let U : Matrix (Fin 2) (Fin 2) ℝ := 0
  have hiff := isMaxGeneralPosition_iff_of_mk (u := witnessNotMaxGeneralPosition) (U := U) fun _ ↦
    TropProjFin.mk_eq_mk_iff.mpr ⟨0, fun j ↦ by fin_cases j <;> simp [U]⟩
  rw [hiff]; intro hgen
  have h2 := (Matrix.isTropGeneric_pointedAugment_iff _).mp hgen 2 Finset.univ (by simp)
    Finset.univ (by simp)
  obtain ⟨σ, _, hlt⟩ := (Matrix.isTropNonsingular_iff _).mp h2
  have heq : ∀ τ : Equiv.Perm (Fin 2),
      ∑ a : Fin 2, (((-U).map WithBot.some).submatrix (Finset.univ.orderEmbOfFin (by simp))
        (Finset.univ.orderEmbOfFin (by simp))) a (τ a) = ((0 : ℝ) : WithBot ℝ) :=
    fun _ ↦ by simp [U]
  by_cases h1 : σ = 1
  · have := hlt (Equiv.swap 0 1) (by rw [h1]; decide); rw [heq, heq] at this; exact lt_irrefl _ this
  · have := hlt 1 (Ne.symm h1); rw [heq, heq] at this; exact lt_irrefl _ this

private theorem witness_mem_maxTropHyperplane :
    witnessMaxGeneralPosition 0 ∈ maxTropHyperplane (witnessMaxGeneralPosition 0) :=
  ⟨0, 1, by decide, fun j ↦ by simp, fun j ↦ by simp⟩

/-- Non-vacuity of `combinatorialTypes`: there is at least one combinatorial type for `n = 2`,
`d = 1`. -/
theorem one_le_card_combinatorialTypes : 1 ≤ (combinatorialTypes 2 1).card :=
  Finset.card_pos.mpr ⟨maxTropArrangementType witnessMaxGeneralPosition,
    (mem_combinatorialTypes_iff _).mpr
      ⟨witnessMaxGeneralPosition, isMaxGeneralPosition_witnessMaxGeneralPosition, rfl⟩⟩

end PaperLib.MatchingField
