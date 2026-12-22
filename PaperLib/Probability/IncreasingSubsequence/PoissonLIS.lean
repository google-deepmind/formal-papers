module

public import PaperLib.Probability.IncreasingSubsequence.Basic
public import PaperLib.Probability.IncreasingSubsequence.BernoulliBurke
public import TauCeti.MeasureTheory.Measure.IntegerValued.Basic
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Finite

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import TauCeti.Probability.PointProcess.Poisson.Law

/-!
# Planar Longest Increasing Subsequences on Point Measures

Measurable grid-refinement formulation `ProbabilityTheory.measurePointLIS` for the longest
increasing subsequence of a point measure `μ : Measure (ℝ × ℝ)` on a half-open rectangle
$[a, b) \times [c, d)$:

1. **Finite-set planar chains (`IsPlanarChain`, `finsetPointLIS`)**: longest strict chain length on
   `S : Finset (ℝ × ℝ)`, coincidence `finPointLIS X = finsetPointLIS (Finset.univ.image X)` even
   without distinct coordinates, superadditivity across northeast boxes, and positive affine
   coordinate invariance.
2. **Dyadic grid approximation (`planarGridCell`, `rectGridLIS`, `measurePointLIS`)**: partition of
   $[a, b) \times [c, d)$ into `nx × ny` disjoint half-open cells, binary occupancy `boxGridLIS`,
   and supremum over `nx = ny = 2 ^ m`; exact equality with `finsetPointLIS` on finite Dirac
   measures, monotone convergence for `IsIntegerValued` measures, measurability, positive affine
   invariance, and uniform count domination by `⌊(μ B).toNNReal⌋₊`.
3. **Poisson random measure $L^2$ properties and Efron–Stein variance bound**:
   `Λ.finitePoissonLawOf` realizes the canonical Poisson random measure for finite intensity `Λ`,
   every `IsPoissonRandomMeasure` restricted to `B = [a, b) × [c, d)` with `Λ B < ∞` has law
   `(Λ.restrict B).finitePoissonLawOf`, `measurePointLIS (N ω) a b c d` belongs to $L^2(P)$,
   dyadic `rectGridLIS` approximations converge in $L^2(P)$, and
   `Var[measurePointLIS (N ω) a b c d; P] ≤ E[measurePointLIS (N ω) a b c d; P]`.

## Main declarations

- `ProbabilityTheory.IsPlanarChain`, `ProbabilityTheory.finsetPointLIS`,
  `ProbabilityTheory.finPointLIS_eq_finsetPointLIS`,
  `ProbabilityTheory.finsetPointLIS_add_le_of_box`,
  `ProbabilityTheory.finsetPointLIS_image_affine`.
- `ProbabilityTheory.planarGridCell`, `ProbabilityTheory.rectGridLIS`,
  `ProbabilityTheory.measurePointLIS`, `ProbabilityTheory.measurePointLIS_mono`,
  `ProbabilityTheory.measurePointLIS_le_natFloor`,
  `ProbabilityTheory.measurePointLIS_sum_dirac_eq`,
  `ProbabilityTheory.measurePointLIS_sum_dirac_fin_eq_finPointLIS`,
  `ProbabilityTheory.measurePointLIS_add_le_of_sum_dirac`,
  `ProbabilityTheory.measurePointLIS_map_affine`,
  `ProbabilityTheory.measurable_measurePointLIS`.
- `ProbabilityTheory.isPoissonRandomMeasure_finitePoissonLawOf`,
  `ProbabilityTheory.hasLaw_restrict_finitePoissonLawOf`,
  `ProbabilityTheory.ae_of_forall_sum_dirac_finitePoissonLawOf`,
  `ProbabilityTheory.ae_of_forall_sum_dirac_restrict`,
  `ProbabilityTheory.memLp_natFloor_of_isPoisson`,
  `ProbabilityTheory.memLp_rectGridLIS_of_isPoisson`,
  `ProbabilityTheory.memLp_measurePointLIS_of_isPoisson`,
  `ProbabilityTheory.integral_rectGridLIS_tendsto_of_isPoisson`,
  `ProbabilityTheory.variance_rectGridLIS_tendsto_of_isPoisson`,
  `ProbabilityTheory.variance_measurePointLIS_le_of_isPoisson`.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Finite Planar Chains and Affine / Box Properties -/

section FinsetPlanarLIS

/-- A finite subset `S : Finset (ℝ × ℝ)` is a planar strictly increasing chain if every two
distinct points of `S` are strictly ordered in both coordinates simultaneously. -/
def IsPlanarChain (S : Finset (ℝ × ℝ)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, p ≠ q → (p.1 < q.1 ∧ p.2 < q.2) ∨ (q.1 < p.1 ∧ q.2 < p.2)

/-- Definitional equality for `IsPlanarChain`. -/
theorem isPlanarChain_def :
    IsPlanarChain = fun S : Finset (ℝ × ℝ) ↦
      ∀ p ∈ S, ∀ q ∈ S, p ≠ q → (p.1 < q.1 ∧ p.2 < q.2) ∨ (q.1 < p.1 ∧ q.2 < p.2) := by
  funext S; exact IsPlanarChain.eq_def S

/-- Characterization of `IsPlanarChain S`. -/
theorem isPlanarChain_iff (S : Finset (ℝ × ℝ)) :
    IsPlanarChain S ↔
      ∀ p ∈ S, ∀ q ∈ S, p ≠ q → (p.1 < q.1 ∧ p.2 < q.2) ∨ (q.1 < p.1 ∧ q.2 < p.2) := by
  rw [IsPlanarChain.eq_def]

/-- The empty finset is a planar chain. -/
@[simp]
theorem isPlanarChain_empty : IsPlanarChain ∅ := by
  rw [isPlanarChain_iff]; intro _ hp; simp at hp

/-- Any singleton finset is a planar chain. -/
@[simp]
theorem isPlanarChain_singleton (p : ℝ × ℝ) : IsPlanarChain {p} := by
  rw [isPlanarChain_iff]
  intro x hx y hy hne
  simp only [Finset.mem_singleton] at hx hy
  exact (hne (hx.trans hy.symm)).elim

/-- A subset of a planar chain is a planar chain. -/
theorem IsPlanarChain.subset {S T : Finset (ℝ × ℝ)} (hT : IsPlanarChain T) (hST : S ⊆ T) :
    IsPlanarChain S := by
  rw [isPlanarChain_iff] at hT ⊢
  exact fun _ hp _ hq ↦ hT _ (hST hp) _ (hST hq)

/-- Adjoining a point strictly above all existing points in both coordinates preserves
`IsPlanarChain`. -/
theorem isPlanarChain_insert_of_lt {S : Finset (ℝ × ℝ)} (hS : IsPlanarChain S) {q : ℝ × ℝ}
    (hq : ∀ p ∈ S, p.1 < q.1 ∧ p.2 < q.2) : IsPlanarChain (insert q S) := by
  rw [isPlanarChain_iff] at hS ⊢
  intro u hu v hv huv
  rcases Finset.mem_insert.mp hu with rfl | huS <;>
    rcases Finset.mem_insert.mp hv with rfl | hvS
  · exact (huv rfl).elim
  · exact Or.inr (hq v hvS)
  · exact Or.inl (hq u huS)
  · exact hS u huS v hvS huv

/-- Longest planar strictly increasing chain length `finsetPointLIS S` of `S : Finset (ℝ × ℝ)`. -/
noncomputable def finsetPointLIS (S : Finset (ℝ × ℝ)) : ℕ := by
  classical
  exact (S.powerset.filter IsPlanarChain).sup Finset.card

/-- Definitional equality for `finsetPointLIS`. -/
theorem finsetPointLIS_def (S : Finset (ℝ × ℝ)) :
    finsetPointLIS S = by
      classical
      exact (S.powerset.filter IsPlanarChain).sup Finset.card := by
  rw [finsetPointLIS.eq_def]

/-- On the empty set, `finsetPointLIS ∅ = 0`. -/
@[simp]
theorem finsetPointLIS_empty : finsetPointLIS ∅ = 0 := by
  classical
  rw [finsetPointLIS_def]
  apply le_antisymm
  · refine Finset.sup_le fun T hT ↦ ?_
    have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    rw [Finset.subset_empty.mp hsub, Finset.card_empty]
  · exact Nat.zero_le _

/-- Any planar chain `C ⊆ S` satisfies `C.card ≤ finsetPointLIS S`. -/
theorem card_le_finsetPointLIS {S C : Finset (ℝ × ℝ)} (hCS : C ⊆ S) (hC : IsPlanarChain C) :
    C.card ≤ finsetPointLIS S := by
  classical
  rw [finsetPointLIS_def]
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hCS, hC⟩)

/-- Every finite point set `S` contains a planar chain attaining `finsetPointLIS S`. -/
theorem exists_isPlanarChain_card_eq (S : Finset (ℝ × ℝ)) :
    ∃ C ⊆ S, IsPlanarChain C ∧ C.card = finsetPointLIS S := by
  classical
  rw [finsetPointLIS_def]
  obtain ⟨C, hC, hcard⟩ := Finset.exists_mem_eq_sup
    (S.powerset.filter IsPlanarChain)
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset S),
      isPlanarChain_empty⟩⟩ Finset.card
  exact ⟨C, Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1,
    (Finset.mem_filter.mp hC).2, hcard.symm⟩

/-- Monotonicity of `finsetPointLIS` under finset inclusion. -/
theorem finsetPointLIS_mono {S T : Finset (ℝ × ℝ)} (hST : S ⊆ T) :
    finsetPointLIS S ≤ finsetPointLIS T := by
  obtain ⟨C, hCS, hCc, hcard⟩ := exists_isPlanarChain_card_eq S
  exact hcard ▸ card_le_finsetPointLIS (hCS.trans hST) hCc

/-- Card upper bound `finsetPointLIS S ≤ S.card`. -/
theorem finsetPointLIS_le_card (S : Finset (ℝ × ℝ)) : finsetPointLIS S ≤ S.card := by
  obtain ⟨C, hCS, _, hcard⟩ := exists_isPlanarChain_card_eq S
  exact hcard ▸ Finset.card_le_card hCS

/-- Unconditional coincidence of indexed `finPointLIS X` and finite-set `finsetPointLIS` on the
image `Finset.univ.image X`, requiring no distinct-coordinate hypothesis. -/
theorem finPointLIS_eq_finsetPointLIS {N : ℕ} (X : Fin N → ℝ × ℝ) :
    finPointLIS X = finsetPointLIS (Finset.univ.image X) := by
  classical
  apply le_antisymm
  · obtain ⟨s, hs, hcard⟩ := exists_planarIncreasingFinset_card_eq X
    have hinj : Set.InjOn X (s : Set (Fin N)) := by
      intro i hi j hj heq
      by_contra hij
      rcases hs i hi j hj hij with ⟨hx, _⟩ | ⟨hx, _⟩
      · exact (congrArg Prod.fst heq).not_lt hx
      · exact (congrArg Prod.fst heq).symm.not_lt hx
    rw [← hcard, ← Finset.card_image_of_injOn hinj]
    refine card_le_finsetPointLIS (Finset.image_subset_image (Finset.subset_univ s)) ?_
    rw [isPlanarChain_iff]
    intro p hp q hq hpq
    rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hq with ⟨j, hj, rfl⟩
    exact hs i hi j hj (fun hij ↦ hpq (congrArg X hij))
  · obtain ⟨C, hCsub, hCc, hcard⟩ := exists_isPlanarChain_card_eq (Finset.univ.image X)
    rw [isPlanarChain_iff] at hCc
    let pick : C → Fin N := fun p ↦ Classical.choose (Finset.mem_image.mp (hCsub p.property))
    have hpick : ∀ p : C, X (pick p) = p.val :=
      fun p ↦ (Classical.choose_spec (Finset.mem_image.mp (hCsub p.property))).2
    have hpick_inj : Function.Injective pick := fun p q heq ↦ by
      apply Subtype.ext
      rw [← hpick p, ← hpick q, heq]
    let s : Finset (Fin N) := Finset.univ.image pick
    have hs_card : s.card = C.card := by
      rw [Finset.card_image_of_injective Finset.univ hpick_inj, Finset.card_univ, Fintype.card_coe]
    rw [← hcard, ← hs_card]
    refine card_le_finPointLIS ?_
    intro i hi j hj hij
    rcases Finset.mem_image.mp hi with ⟨p, _, rfl⟩
    rcases Finset.mem_image.mp hj with ⟨q, _, rfl⟩
    rw [hpick p, hpick q]
    exact hCc p.val p.property q.val q.property (fun heq ↦ hij (congrArg pick (Subtype.ext heq)))

/-- Superadditivity of `finsetPointLIS` across two northeast-separated boxes inside `S`. -/
theorem finsetPointLIS_add_le_of_box {S S₁ S₂ : Finset (ℝ × ℝ)}
    {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ} (hS₁ : S₁ ⊆ S) (hS₂ : S₂ ⊆ S)
    (hB₁ : ∀ p ∈ S₁, p ∈ Ico a₁ b₁ ×ˢ Ico c₁ d₁)
    (hB₂ : ∀ p ∈ S₂, p ∈ Ico a₂ b₂ ×ˢ Ico c₂ d₂)
    (hx : b₁ ≤ a₂) (hy : d₁ ≤ c₂) :
    finsetPointLIS S₁ + finsetPointLIS S₂ ≤ finsetPointLIS S := by
  classical
  obtain ⟨C₁, hC₁S, hC₁c, hcard₁⟩ := exists_isPlanarChain_card_eq S₁
  obtain ⟨C₂, hC₂S, hC₂c, hcard₂⟩ := exists_isPlanarChain_card_eq S₂
  rw [isPlanarChain_iff] at hC₁c hC₂c
  have hlt : ∀ p ∈ C₁, ∀ q ∈ C₂, p.1 < q.1 ∧ p.2 < q.2 := fun p hp q hq ↦ by
    have hpB := hB₁ p (hC₁S hp)
    have hqB := hB₂ q (hC₂S hq)
    simp only [mem_prod, mem_Ico] at hpB hqB
    exact ⟨lt_of_lt_of_le hpB.1.2 (hx.trans hqB.1.1),
      lt_of_lt_of_le hpB.2.2 (hy.trans hqB.2.1)⟩
  have hdisj : Disjoint C₁ C₂ := Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
    (hlt p hp₁ p hp₂).1.false
  have hCc : IsPlanarChain (C₁ ∪ C₂) := by
    rw [isPlanarChain_iff]
    intro p hp q hq hpq
    rcases Finset.mem_union.mp hp with hp₁ | hp₂ <;>
      rcases Finset.mem_union.mp hq with hq₁ | hq₂
    · exact hC₁c p hp₁ q hq₁ hpq
    · exact Or.inl (hlt p hp₁ q hq₂)
    · exact Or.inr (hlt q hq₁ p hp₂)
    · exact hC₂c p hp₂ q hq₂ hpq
  have hsub : C₁ ∪ C₂ ⊆ S := Finset.union_subset (hC₁S.trans hS₁) (hC₂S.trans hS₂)
  rw [← hcard₁, ← hcard₂, ← Finset.card_union_of_disjoint hdisj]
  exact card_le_finsetPointLIS hsub hCc

/-- Positive coordinatewise affine transformations preserve `finsetPointLIS`. -/
theorem finsetPointLIS_image_affine (S : Finset (ℝ × ℝ)) {x₀ y₀ sx sy : ℝ}
    (hsx : 0 < sx) (hsy : 0 < sy) :
    finsetPointLIS (S.image fun p : ℝ × ℝ ↦ (x₀ + sx * p.1, y₀ + sy * p.2)) =
      finsetPointLIS S := by
  classical
  let φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (x₀ + sx * p.1, y₀ + sy * p.2)
  have hφ_inj : Function.Injective φ := fun p q h ↦ by
    rcases Prod.mk.injEq .. |>.mp h with ⟨h1, h2⟩
    exact Prod.ext (mul_left_cancel₀ hsx.ne' (add_left_cancel h1))
      (mul_left_cancel₀ hsy.ne' (add_left_cancel h2))
  have hφ_lt : ∀ p q : ℝ × ℝ, ((φ p).1 < (φ q).1 ∧ (φ p).2 < (φ q).2) ↔
      (p.1 < q.1 ∧ p.2 < q.2) := fun p q ↦ by
    simp only [φ, add_lt_add_iff_left, mul_lt_mul_iff_right₀ hsx, mul_lt_mul_iff_right₀ hsy]
  apply le_antisymm
  · obtain ⟨C, hCsub, hCc, hcard⟩ := exists_isPlanarChain_card_eq (S.image φ)
    rw [isPlanarChain_iff] at hCc
    let ψ : ℝ × ℝ → ℝ × ℝ := fun r ↦ ((r.1 - x₀) / sx, (r.2 - y₀) / sy)
    have hψφ : ∀ p : ℝ × ℝ, ψ (φ p) = p := fun p ↦ by
      simp [ψ, φ, hsx.ne', hsy.ne']
    have hψ_inj : Set.InjOn ψ (C : Set (ℝ × ℝ)) := fun r₁ hr₁ r₂ hr₂ heq ↦ by
      rcases Finset.mem_image.mp (hCsub hr₁) with ⟨p₁, _, rfl⟩
      rcases Finset.mem_image.mp (hCsub hr₂) with ⟨p₂, _, rfl⟩
      rw [hψφ p₁, hψφ p₂] at heq; rw [heq]
    have himg_sub : C.image ψ ⊆ S := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨r, hrC, rfl⟩
      rcases Finset.mem_image.mp (hCsub hrC) with ⟨q, hqS, rfl⟩
      rwa [hψφ]
    have himg_chain : IsPlanarChain (C.image ψ) := by
      rw [isPlanarChain_iff]
      intro p₁ hp₁ p₂ hp₂ hpne
      rcases Finset.mem_image.mp hp₁ with ⟨r₁, hr₁, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨r₂, hr₂, rfl⟩
      rcases Finset.mem_image.mp (hCsub hr₁) with ⟨q₁, _, rfl⟩
      rcases Finset.mem_image.mp (hCsub hr₂) with ⟨q₂, _, rfl⟩
      have hne' : φ q₁ ≠ φ q₂ := fun h ↦ hpne (by rw [h])
      rcases hCc (φ q₁) hr₁ (φ q₂) hr₂ hne' with h | h
      · exact Or.inl (by simpa [hψφ] using (hφ_lt q₁ q₂).mp h)
      · exact Or.inr (by simpa [hψφ] using (hφ_lt q₂ q₁).mp h)
    rw [← hcard, ← Finset.card_image_of_injOn hψ_inj]
    exact card_le_finsetPointLIS himg_sub himg_chain
  · obtain ⟨C, hCsub, hCc, hcard⟩ := exists_isPlanarChain_card_eq S
    rw [isPlanarChain_iff] at hCc
    rw [← hcard, ← Finset.card_image_of_injective C hφ_inj]
    refine card_le_finsetPointLIS (Finset.image_subset_image hCsub) ?_
    rw [isPlanarChain_iff]
    intro _ hp _ hq hpq
    rcases Finset.mem_image.mp hp with ⟨p, hpC, rfl⟩
    rcases Finset.mem_image.mp hq with ⟨q, hqC, rfl⟩
    rcases hCc p hpC q hqC (fun h ↦ hpq (congrArg φ h)) with h | h
    · exact Or.inl ((hφ_lt p q).mpr h)
    · exact Or.inr ((hφ_lt q p).mpr h)

end FinsetPlanarLIS

/-! ### Dyadic Grid Discretization and `measurePointLIS` -/

section MeasureGridLIS

/-- Half-open `(i, j)`-th cell of the `nx × ny` uniform grid partition of
`Ico a b ×ˢ Ico c d`. When `b ≤ a`, `d ≤ c`, `nx = 0`, or `ny = 0`, the cell is empty. -/
noncomputable def planarGridCell (a b c d : ℝ) (nx ny i j : ℕ) : Set (ℝ × ℝ) :=
  Ico (a + (i : ℝ) * (b - a) / nx) (a + ((i : ℝ) + 1) * (b - a) / nx) ×ˢ
    Ico (c + (j : ℝ) * (d - c) / ny) (c + ((j : ℝ) + 1) * (d - c) / ny)

/-- Definitional equality for `planarGridCell`. -/
theorem planarGridCell_def (a b c d : ℝ) (nx ny i j : ℕ) :
    planarGridCell a b c d nx ny i j =
      Ico (a + (i : ℝ) * (b - a) / nx) (a + ((i : ℝ) + 1) * (b - a) / nx) ×ˢ
        Ico (c + (j : ℝ) * (d - c) / ny) (c + ((j : ℝ) + 1) * (d - c) / ny) := by
  rw [planarGridCell.eq_def]

/-- Every `planarGridCell` is Borel measurable. -/
theorem measurableSet_planarGridCell (a b c d : ℝ) (nx ny i j : ℕ) :
    MeasurableSet (planarGridCell a b c d nx ny i j) := by
  rw [planarGridCell_def]
  exact measurableSet_Ico.prod measurableSet_Ico

/-- When `b ≤ a`, `d ≤ c`, `nx = 0`, or `ny = 0`, `planarGridCell a b c d nx ny i j` is empty. -/
theorem planarGridCell_eq_empty_of_bad {a b c d : ℝ} {nx ny i j : ℕ}
    (h : b ≤ a ∨ d ≤ c ∨ nx = 0 ∨ ny = 0) :
    planarGridCell a b c d nx ny i j = ∅ := by
  rw [planarGridCell_def]
  rcases h with hab | hcd | rfl | rfl
  · have hle : a + ((i : ℝ) + 1) * (b - a) / nx ≤ a + (i : ℝ) * (b - a) / nx := by
      have h1 : ((i : ℝ) + 1) * (b - a) ≤ (i : ℝ) * (b - a) := by nlinarith
      have h2 := div_le_div_of_nonneg_right h1 (Nat.cast_nonneg nx)
      linarith
    rw [Ico_eq_empty_of_le hle, empty_prod]
  · have hle : c + ((j : ℝ) + 1) * (d - c) / ny ≤ c + (j : ℝ) * (d - c) / ny := by
      have h1 : ((j : ℝ) + 1) * (d - c) ≤ (j : ℝ) * (d - c) := by nlinarith
      have h2 := div_le_div_of_nonneg_right h1 (Nat.cast_nonneg ny)
      linarith
    rw [Ico_eq_empty_of_le hle, prod_empty]
  · simp
  · simp

/-- Each `planarGridCell a b c d nx ny i j` with `i < nx` and `j < ny` is contained in
`Ico a b ×ˢ Ico c d`. -/
theorem planarGridCell_subset {a b c d : ℝ} {nx ny i j : ℕ} (hi : i < nx) (hj : j < ny) :
    planarGridCell a b c d nx ny i j ⊆ Ico a b ×ˢ Ico c d := by
  rcases le_or_gt b a with hab | hab
  · rw [planarGridCell_eq_empty_of_bad (Or.inl hab)]; exact empty_subset _
  rcases le_or_gt d c with hcd | hcd
  · rw [planarGridCell_eq_empty_of_bad (Or.inr (Or.inl hcd))]; exact empty_subset _
  rw [planarGridCell_def]
  have hnx : (0 : ℝ) < nx := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hi)
  have hny : (0 : ℝ) < ny := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hj)
  have hi1 : (i : ℝ) + 1 ≤ nx := by exact_mod_cast hi
  have hj1 : (j : ℝ) + 1 ≤ ny := by exact_mod_cast hj
  refine prod_mono ?_ ?_
  · refine Ico_subset_Ico ?_ ?_
    · have : 0 ≤ (i : ℝ) * (b - a) / nx := by positivity
      linarith
    · have : ((i : ℝ) + 1) * (b - a) / nx ≤ b - a := by
        rw [div_le_iff₀ hnx]
        exact (mul_le_mul_of_nonneg_right hi1 (sub_nonneg.mpr hab.le)).trans_eq (mul_comm _ _)
      linarith
  · refine Ico_subset_Ico ?_ ?_
    · have : 0 ≤ (j : ℝ) * (d - c) / ny := by positivity
      linarith
    · have : ((j : ℝ) + 1) * (d - c) / ny ≤ d - c := by
        rw [div_le_iff₀ hny]
        exact (mul_le_mul_of_nonneg_right hj1 (sub_nonneg.mpr hcd.le)).trans_eq (mul_comm _ _)
      linarith

/-- Grid cells indexed by `Fin nx × Fin ny` are pairwise disjoint. -/
theorem pairwise_disjoint_planarGridCell (a b c d : ℝ) (nx ny : ℕ) :
    Pairwise (Function.onFun Disjoint fun p : Fin nx × Fin ny ↦
      planarGridCell a b c d nx ny p.1.val p.2.val) := by
  intro p q hpq
  rcases le_or_gt b a with hab | hab
  · simp [Function.onFun, planarGridCell_eq_empty_of_bad (Or.inl hab)]
  rcases le_or_gt d c with hcd | hcd
  · simp [Function.onFun, planarGridCell_eq_empty_of_bad (Or.inr (Or.inl hcd))]
  have hnx : (0 : ℝ) ≤ nx := Nat.cast_nonneg _
  have hny : (0 : ℝ) ≤ ny := Nat.cast_nonneg _
  change Disjoint (planarGridCell a b c d nx ny p.1.val p.2.val)
    (planarGridCell a b c d nx ny q.1.val q.2.val)
  rw [planarGridCell_def, planarGridCell_def]
  have hne : p.1.val ≠ q.1.val ∨ p.2.val ≠ q.2.val := by
    by_contra h
    push Not at h
    exact hpq (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  rcases hne with hx | hy
  · refine disjoint_prod.mpr (Or.inl (Set.disjoint_left.mpr fun t ht1 ht2 ↦ ?_))
    rcases Nat.lt_or_gt_of_ne hx with hlt | hlt
    · have hle : ((p.1.val : ℝ) + 1) ≤ (q.1.val : ℝ) := by exact_mod_cast hlt
      have := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hab.le)) hnx
      linarith [ht1.2, ht2.1]
    · have hle : ((q.1.val : ℝ) + 1) ≤ (p.1.val : ℝ) := by exact_mod_cast hlt
      have := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hab.le)) hnx
      linarith [ht2.2, ht1.1]
  · refine disjoint_prod.mpr (Or.inr (Set.disjoint_left.mpr fun t ht1 ht2 ↦ ?_))
    rcases Nat.lt_or_gt_of_ne hy with hlt | hlt
    · have hle : ((p.2.val : ℝ) + 1) ≤ (q.2.val : ℝ) := by exact_mod_cast hlt
      have := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hcd.le)) hny
      linarith [ht1.2, ht2.1]
    · have hle : ((q.2.val : ℝ) + 1) ≤ (p.2.val : ℝ) := by exact_mod_cast hlt
      have := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hcd.le)) hny
      linarith [ht2.2, ht1.1]

private lemma Ico_dyadic_split (a b : ℝ) (n i : ℕ) :
    Ico (a + (i : ℝ) * (b - a) / n) (a + ((i : ℝ) + 1) * (b - a) / n) =
      Ico (a + ((2 * i : ℕ) : ℝ) * (b - a) / (2 * n : ℕ))
          (a + (((2 * i : ℕ) : ℝ) + 1) * (b - a) / (2 * n : ℕ)) ∪
        Ico (a + ((2 * i + 1 : ℕ) : ℝ) * (b - a) / (2 * n : ℕ))
          (a + (((2 * i + 1 : ℕ) : ℝ) + 1) * (b - a) / (2 * n : ℕ)) := by
  by_cases hn : n = 0
  · subst hn; simp
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hm : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
  rw [hm]
  have heq0 : a + ((2 * i : ℕ) : ℝ) * (b - a) / (2 * (n : ℝ)) = a + (i : ℝ) * (b - a) / n := by
    push_cast; field_simp [hn']
  have heq1 : a + (((2 * i : ℕ) : ℝ) + 1) * (b - a) / (2 * (n : ℝ)) =
      a + ((2 * i + 1 : ℕ) : ℝ) * (b - a) / (2 * (n : ℝ)) := by
    push_cast; ring
  have heq2 : a + (((2 * i + 1 : ℕ) : ℝ) + 1) * (b - a) / (2 * (n : ℝ)) =
      a + ((i : ℝ) + 1) * (b - a) / n := by
    push_cast; field_simp [hn']; ring
  rw [heq0, ← heq1, heq2]
  rcases le_or_gt a b with hab | hab
  · have h1 : a + (i : ℝ) * (b - a) / n ≤ a + (((2 * i : ℕ) : ℝ) + 1) * (b - a) / (2 * n) := by
      have hh : (2 * (i : ℝ)) * (b - a) ≤ (2 * (i : ℝ) + 1) * (b - a) := by nlinarith
      have hdiv := div_le_div_of_nonneg_right hh (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))
      push_cast; linarith [show (i : ℝ) * (b - a) / n = 2 * (i : ℝ) * (b - a) / (2 * n) by
        field_simp [hn']]
    have h2 : a + (((2 * i : ℕ) : ℝ) + 1) * (b - a) / (2 * n) ≤
        a + ((i : ℝ) + 1) * (b - a) / n := by
      have hh : (2 * (i : ℝ) + 1) * (b - a) ≤ (2 * ((i : ℝ) + 1)) * (b - a) := by nlinarith
      have hdiv := div_le_div_of_nonneg_right hh (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))
      push_cast; linarith [show ((i : ℝ) + 1) * (b - a) / n =
        2 * ((i : ℝ) + 1) * (b - a) / (2 * n) by field_simp [hn']]
    exact (Ico_union_Ico_eq_Ico h1 h2).symm
  · have h1 : a + (((2 * i : ℕ) : ℝ) + 1) * (b - a) / (2 * n) ≤ a + (i : ℝ) * (b - a) / n := by
      have hh : (2 * (i : ℝ) + 1) * (b - a) ≤ (2 * (i : ℝ)) * (b - a) := by nlinarith
      have hdiv := div_le_div_of_nonneg_right hh (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))
      push_cast; linarith [show (i : ℝ) * (b - a) / n = 2 * (i : ℝ) * (b - a) / (2 * n) by
        field_simp [hn']]
    have h2 : a + ((i : ℝ) + 1) * (b - a) / n ≤
        a + (((2 * i : ℕ) : ℝ) + 1) * (b - a) / (2 * n) := by
      have hh : (2 * ((i : ℝ) + 1)) * (b - a) ≤ (2 * (i : ℝ) + 1) * (b - a) := by nlinarith
      have hdiv := div_le_div_of_nonneg_right hh (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))
      push_cast; linarith [show ((i : ℝ) + 1) * (b - a) / n =
        2 * ((i : ℝ) + 1) * (b - a) / (2 * n) by field_simp [hn']]
    rw [Ico_eq_empty_of_le (h2.trans h1), Ico_eq_empty_of_le h1, Ico_eq_empty_of_le h2, union_self]

private lemma planarGridCell_dyadic_union (a b c d : ℝ) (nx ny i j : ℕ) :
    planarGridCell a b c d nx ny i j =
      ⋃ p : Fin 2 × Fin 2,
        planarGridCell a b c d (2 * nx) (2 * ny) (2 * i + p.1) (2 * j + p.2) := by
  rw [planarGridCell_def, Ico_dyadic_split a b nx i, Ico_dyadic_split c d ny j]
  ext ⟨x, y⟩
  simp only [mem_prod, mem_union, mem_iUnion, planarGridCell_def, Prod.exists, Fin.exists_fin_two,
    Fin.val_zero, Fin.val_one, add_zero]
  tauto

/-- Binary grid-discretized LIS of a measure `μ` on `[a, b) × [c, d)` at resolution `nx × ny`. -/
noncomputable def rectGridLIS (μ : Measure (ℝ × ℝ)) (a b c d : ℝ) (nx ny : ℕ) : ℕ :=
  boxGridLIS (fun i j ↦ if 1 ≤ μ (planarGridCell a b c d nx ny i j) then 1 else 0) 0 nx 0 ny

/-- Definitional equality for `rectGridLIS`. -/
theorem rectGridLIS_def (μ : Measure (ℝ × ℝ)) (a b c d : ℝ) (nx ny : ℕ) :
    rectGridLIS μ a b c d nx ny =
      boxGridLIS (fun i j ↦ if 1 ≤ μ (planarGridCell a b c d nx ny i j) then 1 else 0)
        0 nx 0 ny := by
  rw [rectGridLIS.eq_def]

private lemma boxGridLIS_congr_weights {W₁ W₂ : ℕ → ℕ → ℕ} (m n : ℕ)
    (h : ∀ i < m, ∀ j < n, W₁ i j = W₂ i j) :
    boxGridLIS W₁ 0 m 0 n = boxGridLIS W₂ 0 m 0 n := by
  rw [boxGridLIS_eq_sup_chain, boxGridLIS_eq_sup_chain]
  refine Finset.sup_congr rfl fun S hS ↦ Finset.sum_congr rfl fun q hq ↦ ?_
  have hq' := Finset.mem_product.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1 hq)
  simp only [Finset.mem_Ico] at hq'
  exact h q.1 hq'.1.2 q.2 hq'.2.2

private lemma boxGridLIS_ge_of_isGridChain {W : ℕ → ℕ → ℕ} {m n : ℕ} {C : Finset (ℕ × ℕ)}
    (hCsub : C ⊆ Finset.Ico 0 m ×ˢ Finset.Ico 0 n) (hCc : IsGridChain C)
    (hC1 : ∀ p ∈ C, 1 ≤ W p.1 p.2) :
    C.card ≤ boxGridLIS W 0 m 0 n := by
  rw [boxGridLIS_eq_sup_chain]
  calc C.card = ∑ _p ∈ C, 1 := by simp
    _ ≤ ∑ p ∈ C, W p.1 p.2 := Finset.sum_le_sum hC1
    _ ≤ _ := Finset.le_sup (f := fun S ↦ ∑ p ∈ S, W p.1 p.2)
        (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hCsub, hCc⟩)

/-- Measurability of `μ ↦ (rectGridLIS μ a b c d nx ny : ℝ)`. -/
theorem measurable_rectGridLIS (a b c d : ℝ) (nx ny : ℕ) :
    Measurable (fun μ : Measure (ℝ × ℝ) ↦ (rectGridLIS μ a b c d nx ny : ℝ)) := by
  let Φ : Measure (ℝ × ℝ) → (Fin nx × Fin ny → Bool) :=
    fun μ p ↦ if 1 ≤ μ (planarGridCell a b c d nx ny p.1.val p.2.val) then true else false
  have hΦ : Measurable Φ := by
    rw [measurable_pi_iff]
    intro p
    exact Measurable.ite
      (measurableSet_Ici.preimage (Measure.measurable_coe
        (measurableSet_planarGridCell a b c d nx ny p.1.val p.2.val)))
      measurable_const measurable_const
  have heq : (fun μ : Measure (ℝ × ℝ) ↦ (rectGridLIS μ a b c d nx ny : ℝ)) =
      (fun Z : Fin nx × Fin ny → Bool ↦
        (boxGridLIS (fun i j ↦
          if h : i < nx ∧ j < ny then (Z (⟨i, h.1⟩, ⟨j, h.2⟩)).toNat else 0) 0 nx 0 ny : ℝ)) ∘
        Φ := by
    funext μ
    simp only [Function.comp_apply, Nat.cast_inj, rectGridLIS_def]
    refine boxGridLIS_congr_weights nx ny fun i hi j hj ↦ ?_
    simp only [hi, hj, and_self, ↓reduceDIte, Φ]
    split_ifs <;> rfl
  rw [heq]
  exact (measurable_boxGridLIS_bool nx ny).comp hΦ

/-- Monotonicity of `rectGridLIS` in the underlying measure. -/
theorem rectGridLIS_mono_measure {μ ν : Measure (ℝ × ℝ)} (hμν : μ ≤ ν) (a b c d : ℝ)
    (nx ny : ℕ) : rectGridLIS μ a b c d nx ny ≤ rectGridLIS ν a b c d nx ny := by
  rw [rectGridLIS_def, rectGridLIS_def]
  refine boxGridLIS_mono_weights (fun i j ↦ ?_) 0 nx 0 ny
  split_ifs with h1 h2
  · exact le_rfl
  · exact (h2 (h1.trans (hμν _))).elim
  · exact Nat.zero_le _
  · exact le_rfl

/-- `rectGridLIS μ a b c d nx ny` depends only on `μ.restrict (Ico a b ×ˢ Ico c d)`. -/
theorem rectGridLIS_restrict_box (μ : Measure (ℝ × ℝ)) (a b c d : ℝ) (nx ny : ℕ) :
    rectGridLIS (μ.restrict (Ico a b ×ˢ Ico c d)) a b c d nx ny =
      rectGridLIS μ a b c d nx ny := by
  rw [rectGridLIS_def, rectGridLIS_def]
  refine boxGridLIS_congr_weights nx ny fun i hi j hj ↦ ?_
  rw [Measure.restrict_apply' (measurableSet_Ico.prod measurableSet_Ico),
    inter_eq_left.mpr (planarGridCell_subset hi hj)]

/-- Uniform count bound `rectGridLIS μ a b c d nx ny ≤ ⌊(μ (Ico a b ×ˢ Ico c d)).toNNReal⌋₊` when
`μ (Ico a b ×ˢ Ico c d) < ∞`. -/
theorem rectGridLIS_le_natFloor {μ : Measure (ℝ × ℝ)} {a b c d : ℝ}
    (hμ : μ (Ico a b ×ˢ Ico c d) < ∞) (nx ny : ℕ) :
    rectGridLIS μ a b c d nx ny ≤ ⌊(μ (Ico a b ×ˢ Ico c d)).toNNReal⌋₊ := by
  rcases le_or_gt b a with hab | hab
  · have hzero : rectGridLIS μ a b c d nx ny = 0 := by
      rw [rectGridLIS_def]
      refine Nat.eq_zero_of_le_zero ((boxGridLIS_le_sum _ 0 nx 0 ny).trans ?_)
      simp [planarGridCell_eq_empty_of_bad (Or.inl hab)]
    rw [hzero]; exact Nat.zero_le _
  rcases le_or_gt d c with hcd | hcd
  · have hzero : rectGridLIS μ a b c d nx ny = 0 := by
      rw [rectGridLIS_def]
      refine Nat.eq_zero_of_le_zero ((boxGridLIS_le_sum _ 0 nx 0 ny).trans ?_)
      simp [planarGridCell_eq_empty_of_bad (Or.inr (Or.inl hcd))]
    rw [hzero]; exact Nat.zero_le _
  by_cases hnx : nx = 0
  · subst hnx; rw [rectGridLIS_def, boxGridLIS_eq_zero_of_le_fst le_rfl]; exact Nat.zero_le _
  by_cases hny : ny = 0
  · subst hny; rw [rectGridLIS_def, boxGridLIS_eq_zero_of_le_snd le_rfl]; exact Nat.zero_le _
  let W : ℕ → ℕ → ℕ := fun i j ↦ if 1 ≤ μ (planarGridCell a b c d nx ny i j) then 1 else 0
  have hW : ∀ i j, W i j ≤ 1 := fun i j ↦ by dsimp [W]; split_ifs <;> norm_num
  obtain ⟨C, hCsub, _, hC1, hCcard⟩ := exists_isGridChain_boxGridLIS_of_le_one hW 0 nx 0 ny
  have hCmem : ∀ p ∈ C, p.1 < nx ∧ p.2 < ny := fun p hp ↦ by
    have := Finset.mem_product.mp (hCsub hp)
    simp only [Finset.mem_Ico] at this
    exact ⟨this.1.2, this.2.2⟩
  have hdisj : (C : Set (ℕ × ℕ)).PairwiseDisjoint
      (fun p ↦ planarGridCell a b c d nx ny p.1 p.2) := by
    intro p hp q hq hpq
    have hp' := hCmem p hp
    have hq' := hCmem q hq
    have hpq' : ((⟨p.1, hp'.1⟩, ⟨p.2, hp'.2⟩) : Fin nx × Fin ny) ≠
        (⟨q.1, hq'.1⟩, ⟨q.2, hq'.2⟩) := fun h ↦ hpq (Prod.ext
      (congrArg (fun z : Fin nx × Fin ny ↦ z.1.val) h)
      (congrArg (fun z : Fin nx × Fin ny ↦ z.2.val) h))
    change Disjoint (planarGridCell a b c d nx ny p.1 p.2)
      (planarGridCell a b c d nx ny q.1 q.2)
    simpa using pairwise_disjoint_planarGridCell a b c d nx ny hpq'
  have hsum_le : (C.card : ℝ≥0∞) ≤ μ (Ico a b ×ˢ Ico c d) := by
    calc (C.card : ℝ≥0∞)
        = ∑ _p ∈ C, (1 : ℝ≥0∞) := by simp
      _ ≤ ∑ p ∈ C, μ (planarGridCell a b c d nx ny p.1 p.2) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hp1 := hC1 p hp
          dsimp [W] at hp1
          split_ifs at hp1 with h
          exact h
      _ = μ (⋃ p ∈ C, planarGridCell a b c d nx ny p.1 p.2) :=
          (measure_biUnion_finset hdisj fun p _ ↦
            measurableSet_planarGridCell a b c d nx ny p.1 p.2).symm
      _ ≤ μ (Ico a b ×ˢ Ico c d) := measure_mono (iUnion₂_subset fun p hp ↦
          planarGridCell_subset (hCmem p hp).1 (hCmem p hp).2)
  rw [← ENNReal.coe_toNNReal hμ.ne, ← ENNReal.coe_natCast, ENNReal.coe_le_coe] at hsum_le
  rw [rectGridLIS_def, ← hCcard]
  exact Nat.le_floor (NNReal.coe_le_coe.mpr hsum_le)

private lemma rectGridLIS_dyadic_succ_of_isIntegerValued {μ : Measure (ℝ × ℝ)}
    (hμ : μ.IsIntegerValued) (a b c d : ℝ) (m : ℕ) :
    rectGridLIS μ a b c d (2 ^ m) (2 ^ m) ≤ rectGridLIS μ a b c d (2 ^ (m + 1)) (2 ^ (m + 1)) := by
  let nx := 2 ^ m
  let W : ℕ → ℕ → ℕ := fun i j ↦ if 1 ≤ μ (planarGridCell a b c d nx nx i j) then 1 else 0
  have hW : ∀ i j, W i j ≤ 1 := fun i j ↦ by dsimp [W]; split_ifs <;> norm_num
  obtain ⟨C, hCsub, hCc, hC1, hCcard⟩ := exists_isGridChain_boxGridLIS_of_le_one hW 0 nx 0 nx
  rw [isGridChain_iff] at hCc
  have hsub_ne : ∀ p : ℕ × ℕ, p ∈ C → ∃ αβ : Fin 2 × Fin 2,
      1 ≤ μ (planarGridCell a b c d (2 * nx) (2 * nx) (2 * p.1 + αβ.1) (2 * p.2 + αβ.2)) := by
    intro p hp
    have h1 : 1 ≤ μ (planarGridCell a b c d nx nx p.1 p.2) := by
      have hp1 := hC1 p hp
      dsimp [W] at hp1
      split_ifs at hp1 with h
      exact h
    have hne : μ (planarGridCell a b c d nx nx p.1 p.2) ≠ 0 := by positivity
    rw [planarGridCell_dyadic_union] at hne
    by_contra hnone
    push Not at hnone
    have hzero : ∀ αβ : Fin 2 × Fin 2,
        μ (planarGridCell a b c d (2 * nx) (2 * nx) (2 * p.1 + αβ.1) (2 * p.2 + αβ.2)) = 0 := by
      intro αβ
      by_contra hnz
      exact (hnone αβ).not_ge (hμ.one_le_apply hnz)
    exact hne (measure_iUnion_null hzero)
  let pick : ℕ × ℕ → ℕ × ℕ := fun p ↦
    if hp : p ∈ C then
      let αβ := Classical.choose (hsub_ne p hp)
      (2 * p.1 + αβ.1.val, 2 * p.2 + αβ.2.val)
    else (0, 0)
  have hpick_mem : ∀ p ∈ C, pick p ∈ Finset.Ico 0 (2 * nx) ×ˢ Finset.Ico 0 (2 * nx) := by
    intro p hp
    have hp' := Finset.mem_product.mp (hCsub hp)
    simp only [Finset.mem_Ico] at hp'
    let αβ := Classical.choose (hsub_ne p hp)
    have hlt1 : (αβ.1 : ℕ) < 2 := αβ.1.isLt
    have hlt2 : (αβ.2 : ℕ) < 2 := αβ.2.isLt
    simp only [pick, hp, ↓reduceDIte, Finset.mem_product, Finset.mem_Ico]
    exact ⟨⟨Nat.zero_le _, by omega⟩, ⟨Nat.zero_le _, by omega⟩⟩
  have hpick_lt : ∀ p ∈ C, ∀ q ∈ C, p.1 < q.1 → (pick p).1 < (pick q).1 := by
    intro p hp q hq hpq
    simp only [pick, hp, hq, ↓reduceDIte]
    have hlt : (Classical.choose (hsub_ne p hp)).1.val < 2 :=
      (Classical.choose (hsub_ne p hp)).1.isLt
    omega
  have hpick_lt2 : ∀ p ∈ C, ∀ q ∈ C, p.2 < q.2 → (pick p).2 < (pick q).2 := by
    intro p hp q hq hpq
    simp only [pick, hp, hq, ↓reduceDIte]
    have hlt : (Classical.choose (hsub_ne p hp)).2.val < 2 :=
      (Classical.choose (hsub_ne p hp)).2.isLt
    omega
  have hpick_inj : Set.InjOn pick (C : Set (ℕ × ℕ)) := by
    intro p hp q hq heq
    by_contra hpq
    rcases hCc p hp q hq hpq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact (hpick_lt p hp q hq h1).ne (congrArg Prod.fst heq)
    · exact (hpick_lt q hq p hp h1).ne (congrArg Prod.fst heq).symm
  have hpick_chain : IsGridChain (C.image pick) := by
    rw [isGridChain_iff]
    intro u hu v hv huv
    rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨q, hq, rfl⟩
    have hpq : p ≠ q := fun h ↦ huv (congrArg pick h)
    rcases hCc p hp q hq hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hpick_lt p hp q hq h1, hpick_lt2 p hp q hq h2⟩
    · exact Or.inr ⟨hpick_lt q hq p hp h1, hpick_lt2 q hq p hp h2⟩
  have h2pow : 2 ^ (m + 1) = 2 * nx := by simp [nx, pow_succ']
  rw [rectGridLIS_def, rectGridLIS_def, ← hCcard, ← Finset.card_image_of_injOn hpick_inj, h2pow]
  refine boxGridLIS_ge_of_isGridChain (Finset.image_subset_iff.mpr hpick_mem) hpick_chain ?_
  intro r hr
  rcases Finset.mem_image.mp hr with ⟨p, hp, rfl⟩
  simp only [pick, hp, ↓reduceDIte]
  have hge := Classical.choose_spec (hsub_ne p hp)
  simp [hge]

/-- Dyadic grid LIS is monotone in the refinement level `m` when `μ` is integer-valued. -/
theorem rectGridLIS_dyadic_mono_of_isIntegerValued {μ : Measure (ℝ × ℝ)}
    (hμ : μ.IsIntegerValued) (a b c d : ℝ) :
    Monotone (fun m : ℕ ↦ rectGridLIS μ a b c d (2 ^ m) (2 ^ m)) :=
  monotone_nat_of_le_succ fun m ↦ rectGridLIS_dyadic_succ_of_isIntegerValued hμ a b c d m

/-- Grid-refinement planar LIS `measurePointLIS μ a b c d` of a measure `μ` on `[a, b) × [c, d)`,
defined as `⨆ m : ℕ, rectGridLIS μ a b c d (2 ^ m) (2 ^ m)`. -/
noncomputable def measurePointLIS (μ : Measure (ℝ × ℝ)) (a b c d : ℝ) : ℕ :=
  ⨆ m : ℕ, rectGridLIS μ a b c d (2 ^ m) (2 ^ m)

/-- Definitional equality for `measurePointLIS`. -/
theorem measurePointLIS_def (μ : Measure (ℝ × ℝ)) (a b c d : ℝ) :
    measurePointLIS μ a b c d = ⨆ m : ℕ, rectGridLIS μ a b c d (2 ^ m) (2 ^ m) := by
  rw [measurePointLIS.eq_def]

/-- `measurePointLIS μ a b c d` depends only on `μ.restrict (Ico a b ×ˢ Ico c d)`. -/
theorem measurePointLIS_restrict_box (μ : Measure (ℝ × ℝ)) (a b c d : ℝ) :
    measurePointLIS (μ.restrict (Ico a b ×ˢ Ico c d)) a b c d = measurePointLIS μ a b c d := by
  simp_rw [measurePointLIS_def, rectGridLIS_restrict_box]

/-- Monotonicity of `measurePointLIS` in `μ` when `ν` assigns finite mass to `[a, b) × [c, d)`. -/
theorem measurePointLIS_mono {μ ν : Measure (ℝ × ℝ)} (hμν : μ ≤ ν) {a b c d : ℝ}
    (hν : ν (Ico a b ×ˢ Ico c d) < ∞) :
    measurePointLIS μ a b c d ≤ measurePointLIS ν a b c d := by
  rw [measurePointLIS_def, measurePointLIS_def]
  refine ciSup_mono ⟨⌊(ν (Ico a b ×ˢ Ico c d)).toNNReal⌋₊, ?_⟩ fun m ↦
    rectGridLIS_mono_measure hμν a b c d (2 ^ m) (2 ^ m)
  rintro _ ⟨m, rfl⟩
  exact rectGridLIS_le_natFloor hν (2 ^ m) (2 ^ m)

/-- Count upper bound `measurePointLIS μ a b c d ≤ ⌊(μ (Ico a b ×ˢ Ico c d)).toNNReal⌋₊`. -/
theorem measurePointLIS_le_natFloor {μ : Measure (ℝ × ℝ)} {a b c d : ℝ}
    (hμ : μ (Ico a b ×ˢ Ico c d) < ∞) :
    measurePointLIS μ a b c d ≤ ⌊(μ (Ico a b ×ˢ Ico c d)).toNNReal⌋₊ := by
  rw [measurePointLIS_def]
  exact ciSup_le fun m ↦ rectGridLIS_le_natFloor hμ (2 ^ m) (2 ^ m)

/-- Measurability of `μ ↦ (measurePointLIS μ a b c d : ℝ)`. -/
theorem measurable_measurePointLIS (a b c d : ℝ) :
    Measurable (fun μ : Measure (ℝ × ℝ) ↦ (measurePointLIS μ a b c d : ℝ)) := by
  let g : ℕ → Measure (ℝ × ℝ) → ℕ := fun m μ ↦ rectGridLIS μ a b c d (2 ^ m) (2 ^ m)
  have hg_meas : ∀ m k : ℕ, MeasurableSet {μ : Measure (ℝ × ℝ) | g m μ ≤ k} := fun m k ↦ by
    have heq : {μ : Measure (ℝ × ℝ) | g m μ ≤ k} =
        (fun μ : Measure (ℝ × ℝ) ↦ (rectGridLIS μ a b c d (2 ^ m) (2 ^ m) : ℝ)) ⁻¹'
          Iic (k : ℝ) := by
      ext μ; simp [g]
    rw [heq]
    exact measurableSet_Iic.preimage (measurable_rectGridLIS a b c d (2 ^ m) (2 ^ m))
  have hg_eq : ∀ m k : ℕ, MeasurableSet {μ : Measure (ℝ × ℝ) | g m μ = k} := fun m k ↦ by
    have heq : {μ : Measure (ℝ × ℝ) | g m μ = k} =
        (fun μ : Measure (ℝ × ℝ) ↦ (rectGridLIS μ a b c d (2 ^ m) (2 ^ m) : ℝ)) ⁻¹'
          {(k : ℝ)} := by
      ext μ; simp [g]
    rw [heq]
    exact (measurableSet_singleton (k : ℝ)).preimage
      (measurable_rectGridLIS a b c d (2 ^ m) (2 ^ m))
  have hbdd_meas : MeasurableSet {μ : Measure (ℝ × ℝ) | BddAbove (range fun m ↦ g m μ)} := by
    have heq : {μ : Measure (ℝ × ℝ) | BddAbove (range fun m ↦ g m μ)} =
        ⋃ K : ℕ, ⋂ m : ℕ, {μ : Measure (ℝ × ℝ) | g m μ ≤ K} := by
      ext μ
      simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, BddAbove, upperBounds, mem_range,
        forall_exists_index, forall_apply_eq_imp_iff]
      rfl
    rw [heq]
    exact MeasurableSet.iUnion fun K ↦ MeasurableSet.iInter fun m ↦ hg_meas m K
  have hnat : Measurable (fun μ : Measure (ℝ × ℝ) ↦ measurePointLIS μ a b c d) := by
    refine measurable_to_countable' fun k ↦ ?_
    by_cases hk : k = 0
    · subst hk
      have heq : (fun μ : Measure (ℝ × ℝ) ↦ measurePointLIS μ a b c d) ⁻¹' {0} =
          {μ | BddAbove (range fun m ↦ g m μ)}ᶜ ∪ ⋂ m : ℕ, {μ | g m μ ≤ 0} := by
        ext μ
        simp only [mem_preimage, mem_singleton_iff, measurePointLIS_def, mem_union, mem_compl_iff,
          mem_ofPred_eq, mem_iInter]
        change (⨆ m : ℕ, g m μ) = 0 ↔ _
        by_cases hb : BddAbove (range fun m ↦ g m μ)
        · simp only [hb, not_true_eq_false, false_or]
          exact ⟨fun h m ↦ h ▸ le_ciSup hb m,
            fun h ↦ le_antisymm (ciSup_le h) (Nat.zero_le _)⟩
        · simp [hb]
      rw [heq]
      exact hbdd_meas.compl.union (MeasurableSet.iInter fun m ↦ hg_meas m 0)
    · have heq : (fun μ : Measure (ℝ × ℝ) ↦ measurePointLIS μ a b c d) ⁻¹' {k} =
          {μ | BddAbove (range fun m ↦ g m μ)} ∩
            (⋃ m : ℕ, {μ | g m μ = k}) ∩ (⋂ m : ℕ, {μ | g m μ ≤ k}) := by
        ext μ
        simp only [mem_preimage, mem_singleton_iff, measurePointLIS_def, mem_inter_iff,
          mem_ofPred_eq, mem_iUnion, mem_iInter]
        change (⨆ m : ℕ, g m μ) = k ↔ _
        constructor
        · intro h
          have hb : BddAbove (range fun m ↦ g m μ) := by
            by_contra hnb
            exact hk (by rw [← h, Nat.iSup_of_not_bddAbove hnb])
          refine ⟨⟨hb, ?_⟩, fun m ↦ h ▸ le_ciSup hb m⟩
          have hex : k ∈ range (fun m ↦ g m μ) := h ▸ Nat.sSup_mem ⟨g 0 μ, mem_range_self 0⟩ hb
          simpa using hex
        · rintro ⟨⟨hb, ⟨m₀, hm₀⟩⟩, hle⟩
          exact le_antisymm (ciSup_le hle) (hm₀ ▸ le_ciSup hb m₀)
      rw [heq]
      exact (hbdd_meas.inter (MeasurableSet.iUnion fun m ↦ hg_eq m k)).inter
        (MeasurableSet.iInter fun m ↦ hg_meas m k)
  exact measurable_from_top.comp hnat

/-- Exact coincidence of `measurePointLIS` with `finsetPointLIS` on finite Dirac sums. -/
theorem measurePointLIS_sum_dirac_eq {ι : Type*} (s : Finset ι) (x : ι → ℝ × ℝ)
    (a b c d : ℝ) :
    measurePointLIS (∑ r ∈ s, Measure.dirac (x r)) a b c d = by
      classical
      exact finsetPointLIS ((s.image x).filter (· ∈ Ico a b ×ˢ Ico c d)) := by
  classical
  let μ : Measure (ℝ × ℝ) := ∑ r ∈ s, Measure.dirac (x r)
  let B : Set (ℝ × ℝ) := Ico a b ×ˢ Ico c d
  have hμ_le_card : ∀ A : Set (ℝ × ℝ), μ A ≤ s.card := fun A ↦ by
    calc μ A ≤ μ univ := measure_mono (subset_univ A)
      _ = ∑ _r ∈ s, (Measure.dirac (x _r)) univ := by simp [μ, sum_apply]
      _ = s.card := by simp
  have hμB_lt : μ B < ∞ := lt_of_le_of_lt (hμ_le_card B) (ENNReal.natCast_lt_top s.card)
  have hmem_of_one_le : ∀ {A : Set (ℝ × ℝ)}, MeasurableSet A → 1 ≤ μ A → ∃ r ∈ s, x r ∈ A :=
    fun {A} hA h1 ↦ by
      by_contra hnone
      push Not at hnone
      have hzero : μ A = 0 := by
        simp only [μ, sum_apply]
        exact Finset.sum_eq_zero fun r hr ↦ by
          rw [Measure.dirac_apply' _ hA, Set.indicator_of_notMem (hnone r hr)]
      rw [hzero] at h1
      exact one_pos.not_ge h1
  apply le_antisymm
  · rw [measurePointLIS_def]
    refine ciSup_le fun m ↦ ?_
    let N := 2 ^ m
    let W : ℕ → ℕ → ℕ := fun i j ↦ if 1 ≤ μ (planarGridCell a b c d N N i j) then 1 else 0
    have hW : ∀ i j, W i j ≤ 1 := fun i j ↦ by dsimp [W]; split_ifs <;> norm_num
    obtain ⟨C, hCsub, hCc, hC1, hCcard⟩ := exists_isGridChain_boxGridLIS_of_le_one hW 0 N 0 N
    rw [isGridChain_iff] at hCc
    have hex_pt : ∀ p ∈ C, ∃ r ∈ s, x r ∈ planarGridCell a b c d N N p.1 p.2 := fun p hp ↦ by
      have hp1 : 1 ≤ μ (planarGridCell a b c d N N p.1 p.2) := by
        have hp' := hC1 p hp
        dsimp [W] at hp'
        split_ifs at hp' with h
        exact h
      exact hmem_of_one_le (measurableSet_planarGridCell a b c d N N p.1 p.2) hp1
    let pick : ℕ × ℕ → ℝ × ℝ := fun p ↦
      if hp : p ∈ C then x (Classical.choose (hex_pt p hp)) else (0, 0)
    have hpick_mem : ∀ p ∈ C, pick p ∈ planarGridCell a b c d N N p.1 p.2 := fun p hp ↦ by
      simpa [pick, hp] using (Classical.choose_spec (hex_pt p hp)).2
    have hpick_inS : ∀ p ∈ C,
        pick p ∈ (s.image x).filter (· ∈ Ico a b ×ˢ Ico c d) := fun p hp ↦ by
      have hp' := Finset.mem_product.mp (hCsub hp)
      simp only [Finset.mem_Ico] at hp'
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨Classical.choose (hex_pt p hp),
        (Classical.choose_spec (hex_pt p hp)).1, by simp [pick, hp]⟩,
        planarGridCell_subset hp'.1.2 hp'.2.2 (hpick_mem p hp)⟩
    have hpick_lt1 : ∀ p ∈ C, ∀ q ∈ C, p.1 < q.1 → (pick p).1 < (pick q).1 := by
      intro p hp q hq hpq
      have hne_cell : (planarGridCell a b c d N N p.1 p.2).Nonempty := ⟨pick p, hpick_mem p hp⟩
      have hab : a < b := by
        by_contra hle
        rw [planarGridCell_eq_empty_of_bad (Or.inl (not_lt.mp hle))] at hne_cell
        exact hne_cell.ne_empty rfl
      have h1 := hpick_mem p hp
      have h2 := hpick_mem q hq
      rw [planarGridCell_def, mem_prod, mem_Ico] at h1 h2
      have hle_bd : ((p.1 : ℝ) + 1) * (b - a) / N ≤ (q.1 : ℝ) * (b - a) / N := by
        have hle' : ((p.1 : ℝ) + 1) ≤ (q.1 : ℝ) := by exact_mod_cast hpq
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hle' (sub_nonneg.mpr hab.le)) (Nat.cast_nonneg N)
      linarith [h1.1.2, h2.1.1]
    have hpick_lt2 : ∀ p ∈ C, ∀ q ∈ C, p.2 < q.2 → (pick p).2 < (pick q).2 := by
      intro p hp q hq hpq
      have hne_cell : (planarGridCell a b c d N N p.1 p.2).Nonempty := ⟨pick p, hpick_mem p hp⟩
      have hcd : c < d := by
        by_contra hle
        rw [planarGridCell_eq_empty_of_bad (Or.inr (Or.inl (not_lt.mp hle)))] at hne_cell
        exact hne_cell.ne_empty rfl
      have h1 := hpick_mem p hp
      have h2 := hpick_mem q hq
      rw [planarGridCell_def, mem_prod, mem_Ico] at h1 h2
      have hle_bd : ((p.2 : ℝ) + 1) * (d - c) / N ≤ (q.2 : ℝ) * (d - c) / N := by
        have hle' : ((p.2 : ℝ) + 1) ≤ (q.2 : ℝ) := by exact_mod_cast hpq
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hle' (sub_nonneg.mpr hcd.le)) (Nat.cast_nonneg N)
      linarith [h1.2.2, h2.2.1]
    have hpick_inj : Set.InjOn pick (C : Set (ℕ × ℕ)) := fun p hp q hq heq ↦ by
      by_contra hpq
      rcases hCc p hp q hq hpq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact (hpick_lt1 p hp q hq h1).ne (congrArg Prod.fst heq)
      · exact (hpick_lt1 q hq p hp h1).ne (congrArg Prod.fst heq).symm
    have hpick_chain : IsPlanarChain (C.image pick) := by
      rw [isPlanarChain_iff]
      intro u hu v hv huv
      rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨q, hq, rfl⟩
      have hpq : p ≠ q := fun h ↦ huv (congrArg pick h)
      rcases hCc p hp q hq hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨hpick_lt1 p hp q hq h1, hpick_lt2 p hp q hq h2⟩
      · exact Or.inr ⟨hpick_lt1 q hq p hp h1, hpick_lt2 q hq p hp h2⟩
    rw [rectGridLIS_def, ← hCcard, ← Finset.card_image_of_injOn hpick_inj]
    exact card_le_finsetPointLIS (Finset.image_subset_iff.mpr hpick_inS) hpick_chain
  · obtain ⟨C, hCsub, hCc, hcard⟩ :=
      exists_isPlanarChain_card_eq ((s.image x).filter (· ∈ Ico a b ×ˢ Ico c d))
    by_cases hCempty : C = ∅
    · rw [← hcard, hCempty, Finset.card_empty]; exact Nat.zero_le _
    obtain ⟨p₀, hp₀⟩ := Finset.ne_empty_iff_nonempty.mp hCempty
    have hp₀B := (Finset.mem_filter.mp (hCsub hp₀)).2
    simp only [mem_prod, mem_Ico] at hp₀B
    have hab : a < b := hp₀B.1.1.trans_lt hp₀B.1.2
    have hcd : c < d := hp₀B.2.1.trans_lt hp₀B.2.2
    rw [isPlanarChain_iff] at hCc
    have hm_ex : ∃ m : ℕ, ∀ p ∈ C, ∀ q ∈ C, p ≠ q →
        (b - a) / ((2 ^ m : ℕ) : ℝ) < |p.1 - q.1| ∧
          (d - c) / ((2 ^ m : ℕ) : ℝ) < |p.2 - q.2| := by
      by_cases hoff : C.offDiag.Nonempty
      · let δ := C.offDiag.inf' hoff fun pq ↦ min |pq.1.1 - pq.2.1| |pq.1.2 - pq.2.2|
        have hδ_pos : 0 < δ := by
          rw [Finset.lt_inf'_iff]
          intro pq hpq
          rw [Finset.mem_offDiag] at hpq
          rcases hCc pq.1 hpq.1 pq.2 hpq.2.1 hpq.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact lt_min (abs_pos.mpr (sub_ne_zero.mpr h1.ne))
              (abs_pos.mpr (sub_ne_zero.mpr h2.ne))
          · exact lt_min (abs_pos.mpr (sub_ne_zero.mpr h1.ne'))
              (abs_pos.mpr (sub_ne_zero.mpr h2.ne'))
        let m : ℕ := ⌈max (b - a) (d - c) / δ⌉₊ + 1
        refine ⟨m, fun p hp q hq hpq ↦ ?_⟩
        have hmem : (p, q) ∈ C.offDiag := Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩
        have hδ_le := Finset.inf'_le (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦
          min |pq.1.1 - pq.2.1| |pq.1.2 - pq.2.2|) hmem
        have hm_gt : max (b - a) (d - c) / δ < ((2 ^ m : ℕ) : ℝ) := by
          calc max (b - a) (d - c) / δ
              ≤ (⌈max (b - a) (d - c) / δ⌉₊ : ℝ) := Nat.le_ceil _
            _ < (m : ℝ) := by exact_mod_cast Nat.lt_succ_self _
            _ < ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self
        have hm_pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
        have hprod : max (b - a) (d - c) < δ * ((2 ^ m : ℕ) : ℝ) :=
          ((div_lt_iff₀ hδ_pos).mp hm_gt).trans_eq (mul_comm _ _)
        exact ⟨(div_lt_iff₀ hm_pos).mpr ((le_max_left _ _).trans_lt
            (hprod.trans_le (mul_le_mul_of_nonneg_right
              (hδ_le.trans (min_le_left _ _)) hm_pos.le))),
          (div_lt_iff₀ hm_pos).mpr ((le_max_right _ _).trans_lt
            (hprod.trans_le (mul_le_mul_of_nonneg_right
              (hδ_le.trans (min_le_right _ _)) hm_pos.le)))⟩
      · refine ⟨0, fun p hp q hq hpq ↦ ?_⟩
        exact (hoff ⟨(p, q), Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩⟩).elim
    obtain ⟨m, hm⟩ := hm_ex
    let N := 2 ^ m
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    let idx : ℝ × ℝ → ℕ × ℕ := fun p ↦
      (⌊(p.1 - a) * N / (b - a)⌋₊, ⌊(p.2 - c) * N / (d - c)⌋₊)
    have hidx_mem : ∀ p ∈ C, idx p ∈ Finset.Ico 0 N ×ˢ Finset.Ico 0 N ∧
        p ∈ planarGridCell a b c d N N (idx p).1 (idx p).2 := by
      intro p hp
      have hpB := (Finset.mem_filter.mp (hCsub hp)).2
      simp only [mem_prod, mem_Ico] at hpB
      have hba : 0 < b - a := sub_pos.mpr hab
      have hdc : 0 < d - c := sub_pos.mpr hcd
      have hu1_nn : 0 ≤ (p.1 - a) * N / (b - a) :=
        div_nonneg (mul_nonneg (sub_nonneg.mpr hpB.1.1) hN_pos.le) hba.le
      have hu1_lt : (p.1 - a) * N / (b - a) < N := by
        rw [div_lt_iff₀ hba]
        calc (p.1 - a) * (N : ℝ) < (b - a) * (N : ℝ) :=
              mul_lt_mul_of_pos_right (sub_lt_sub_right hpB.1.2 a) hN_pos
          _ = (N : ℝ) * (b - a) := mul_comm _ _
      have hu2_nn : 0 ≤ (p.2 - c) * N / (d - c) :=
        div_nonneg (mul_nonneg (sub_nonneg.mpr hpB.2.1) hN_pos.le) hdc.le
      have hu2_lt : (p.2 - c) * N / (d - c) < N := by
        rw [div_lt_iff₀ hdc]
        calc (p.2 - c) * (N : ℝ) < (d - c) * (N : ℝ) :=
              mul_lt_mul_of_pos_right (sub_lt_sub_right hpB.2.2 c) hN_pos
          _ = (N : ℝ) * (d - c) := mul_comm _ _
      have hi_lt : (idx p).1 < N := (Nat.floor_lt hu1_nn).mpr hu1_lt
      have hj_lt : (idx p).2 < N := (Nat.floor_lt hu2_nn).mpr hu2_lt
      have hi_le : ((idx p).1 : ℝ) ≤ (p.1 - a) * N / (b - a) := Nat.floor_le hu1_nn
      have hi_gt : (p.1 - a) * N / (b - a) < ((idx p).1 : ℝ) + 1 := Nat.lt_floor_add_one _
      have hj_le : ((idx p).2 : ℝ) ≤ (p.2 - c) * N / (d - c) := Nat.floor_le hu2_nn
      have hj_gt : (p.2 - c) * N / (d - c) < ((idx p).2 : ℝ) + 1 := Nat.lt_floor_add_one _
      refine ⟨Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, hi_lt⟩,
        Finset.mem_Ico.mpr ⟨Nat.zero_le _, hj_lt⟩⟩, ?_⟩
      rw [planarGridCell_def, mem_prod, mem_Ico, mem_Ico]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · have h1 := mul_le_mul_of_nonneg_right hi_le (div_nonneg hba.le hN_pos.le)
        have h2 : (p.1 - a) * N / (b - a) * ((b - a) / N) = p.1 - a := by
          field_simp [hba.ne', hN_pos.ne']
        rw [h2] at h1
        linarith [show ((idx p).1 : ℝ) * ((b - a) / N) = ((idx p).1 : ℝ) * (b - a) / N by ring]
      · have h1 := mul_lt_mul_of_pos_right hi_gt (div_pos hba hN_pos)
        have h2 : (p.1 - a) * N / (b - a) * ((b - a) / N) = p.1 - a := by
          field_simp [hba.ne', hN_pos.ne']
        rw [h2] at h1
        linarith [show (((idx p).1 : ℝ) + 1) * ((b - a) / N) =
          (((idx p).1 : ℝ) + 1) * (b - a) / N by ring]
      · have h1 := mul_le_mul_of_nonneg_right hj_le (div_nonneg hdc.le hN_pos.le)
        have h2 : (p.2 - c) * N / (d - c) * ((d - c) / N) = p.2 - c := by
          field_simp [hdc.ne', hN_pos.ne']
        rw [h2] at h1
        linarith [show ((idx p).2 : ℝ) * ((d - c) / N) = ((idx p).2 : ℝ) * (d - c) / N by ring]
      · have h1 := mul_lt_mul_of_pos_right hj_gt (div_pos hdc hN_pos)
        have h2 : (p.2 - c) * N / (d - c) * ((d - c) / N) = p.2 - c := by
          field_simp [hdc.ne', hN_pos.ne']
        rw [h2] at h1
        linarith [show (((idx p).2 : ℝ) + 1) * ((d - c) / N) =
          (((idx p).2 : ℝ) + 1) * (d - c) / N by ring]
    have hidx_lt : ∀ p ∈ C, ∀ q ∈ C, p.1 < q.1 → (idx p).1 < (idx q).1 := by
      intro p hp q hq hpq
      have hpne : p ≠ q := fun h ↦ hpq.ne (congrArg Prod.fst h)
      have hgap := (hm p hp q hq hpne).1
      rw [abs_of_neg (sub_neg.mpr hpq), neg_sub] at hgap
      by_contra hle
      have hle' : (idx q).1 ≤ (idx p).1 := not_lt.mp hle
      have hp_cell := (hidx_mem p hp).2
      have hq_cell := (hidx_mem q hq).2
      rw [planarGridCell_def, mem_prod, mem_Ico] at hp_cell hq_cell
      have hle_bd : ((idx q).1 : ℝ) * (b - a) / N ≤ ((idx p).1 : ℝ) * (b - a) / N :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle')
          (sub_nonneg.mpr hab.le)) hN_pos.le
      linarith [hp_cell.1.1, hq_cell.1.2,
        show (((idx q).1 : ℝ) + 1) * (b - a) / N =
          ((idx q).1 : ℝ) * (b - a) / N + (b - a) / N by ring]
    have hidx_lt2 : ∀ p ∈ C, ∀ q ∈ C, p.2 < q.2 → (idx p).2 < (idx q).2 := by
      intro p hp q hq hpq
      have hpne : p ≠ q := fun h ↦ hpq.ne (congrArg Prod.snd h)
      have hgap := (hm p hp q hq hpne).2
      rw [abs_of_neg (sub_neg.mpr hpq), neg_sub] at hgap
      by_contra hle
      have hle' : (idx q).2 ≤ (idx p).2 := not_lt.mp hle
      have hp_cell := (hidx_mem p hp).2
      have hq_cell := (hidx_mem q hq).2
      rw [planarGridCell_def, mem_prod, mem_Ico] at hp_cell hq_cell
      have hle_bd : ((idx q).2 : ℝ) * (d - c) / N ≤ ((idx p).2 : ℝ) * (d - c) / N :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle')
          (sub_nonneg.mpr hcd.le)) hN_pos.le
      linarith [hp_cell.2.1, hq_cell.2.2,
        show (((idx q).2 : ℝ) + 1) * (d - c) / N =
          ((idx q).2 : ℝ) * (d - c) / N + (d - c) / N by ring]
    have hidx_inj : Set.InjOn idx (C : Set (ℝ × ℝ)) := fun p hp q hq heq ↦ by
      by_contra hpq
      rcases hCc p hp q hq hpq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact (hidx_lt p hp q hq h1).ne (congrArg Prod.fst heq)
      · exact (hidx_lt q hq p hp h1).ne (congrArg Prod.fst heq).symm
    have hidx_chain : IsGridChain (C.image idx) := by
      rw [isGridChain_iff]
      intro u hu v hv huv
      rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨q, hq, rfl⟩
      have hpq : p ≠ q := fun h ↦ huv (congrArg idx h)
      rcases hCc p hp q hq hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨hidx_lt p hp q hq h1, hidx_lt2 p hp q hq h2⟩
      · exact Or.inr ⟨hidx_lt q hq p hp h1, hidx_lt2 q hq p hp h2⟩
    have hrect_ge : C.card ≤ rectGridLIS μ a b c d N N := by
      rw [rectGridLIS_def, ← Finset.card_image_of_injOn hidx_inj]
      refine boxGridLIS_ge_of_isGridChain
        (Finset.image_subset_iff.mpr fun p hp ↦ (hidx_mem p hp).1) hidx_chain ?_
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      have hp_img := Finset.mem_image.mp (Finset.mem_filter.mp (hCsub hp)).1
      rcases hp_img with ⟨r, hrs, hrp⟩
      have h1 : 1 ≤ μ (planarGridCell a b c d N N (idx p).1 (idx p).2) := by
        have hmeas := measurableSet_planarGridCell a b c d N N (idx p).1 (idx p).2
        have hr_mem : x r ∈ planarGridCell a b c d N N (idx p).1 (idx p).2 :=
          hrp ▸ (hidx_mem p hp).2
        have hdir : (1 : ℝ≥0∞) ≤ Measure.dirac (x r)
            (planarGridCell a b c d N N (idx p).1 (idx p).2) := by
          rw [Measure.dirac_apply' _ hmeas, Set.indicator_of_mem hr_mem]
          simp
        calc (1 : ℝ≥0∞) ≤ Measure.dirac (x r)
              (planarGridCell a b c d N N (idx p).1 (idx p).2) := hdir
          _ ≤ μ (planarGridCell a b c d N N (idx p).1 (idx p).2) := by
              simp only [μ, sum_apply]
              exact Finset.single_le_sum (f := fun i ↦
                Measure.dirac (x i) (planarGridCell a b c d N N (idx p).1 (idx p).2))
                (fun _ _ ↦ zero_le) hrs
      simp [h1]
    have hbdd : BddAbove (range fun k : ℕ ↦ rectGridLIS μ a b c d (2 ^ k) (2 ^ k)) := by
      refine ⟨⌊(μ B).toNNReal⌋₊, ?_⟩
      rintro _ ⟨k, rfl⟩
      exact rectGridLIS_le_natFloor hμB_lt (2 ^ k) (2 ^ k)
    rw [← hcard, measurePointLIS_def]
    exact hrect_ge.trans (le_ciSup hbdd m)

/-- For an `N`-tuple `X : Fin N → ℝ × ℝ` whose points all lie in `[a, b) × [c, d)`,
`measurePointLIS (∑ i, Measure.dirac (X i)) a b c d = finPointLIS X`. -/
theorem measurePointLIS_sum_dirac_fin_eq_finPointLIS {N : ℕ} (X : Fin N → ℝ × ℝ)
    {a b c d : ℝ} (hX : ∀ i : Fin N, X i ∈ Ico a b ×ˢ Ico c d) :
    measurePointLIS (∑ i : Fin N, Measure.dirac (X i)) a b c d = finPointLIS X := by
  classical
  rw [measurePointLIS_sum_dirac_eq, finPointLIS_eq_finsetPointLIS]
  refine congrArg finsetPointLIS ?_
  ext p
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, and_iff_left_iff_imp]
  rintro ⟨i, rfl⟩
  exact hX i

/-- Superadditivity of `measurePointLIS` on finite Dirac sums across northeast-separated boxes
inside `[a, b) × [c, d)`. -/
theorem measurePointLIS_add_le_of_sum_dirac {ι : Type*} (s : Finset ι) (x : ι → ℝ × ℝ)
    {a b c d a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ}
    (hB₁ : Ico a₁ b₁ ×ˢ Ico c₁ d₁ ⊆ Ico a b ×ˢ Ico c d)
    (hB₂ : Ico a₂ b₂ ×ˢ Ico c₂ d₂ ⊆ Ico a b ×ˢ Ico c d)
    (hx : b₁ ≤ a₂) (hy : d₁ ≤ c₂) :
    measurePointLIS (∑ r ∈ s, Measure.dirac (x r)) a₁ b₁ c₁ d₁ +
        measurePointLIS (∑ r ∈ s, Measure.dirac (x r)) a₂ b₂ c₂ d₂ ≤
      measurePointLIS (∑ r ∈ s, Measure.dirac (x r)) a b c d := by
  classical
  rw [measurePointLIS_sum_dirac_eq, measurePointLIS_sum_dirac_eq, measurePointLIS_sum_dirac_eq]
  refine finsetPointLIS_add_le_of_box
    (fun p hp ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,
      hB₁ (Finset.mem_filter.mp hp).2⟩)
    (fun p hp ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,
      hB₂ (Finset.mem_filter.mp hp).2⟩)
    (fun p hp ↦ (Finset.mem_filter.mp hp).2)
    (fun p hp ↦ (Finset.mem_filter.mp hp).2) hx hy

/-- Positive coordinatewise affine transformations preserve `measurePointLIS`. -/
theorem measurePointLIS_map_affine (μ : Measure (ℝ × ℝ)) (a b c d : ℝ)
    {x₀ y₀ sx sy : ℝ} (hsx : 0 < sx) (hsy : 0 < sy) :
    measurePointLIS (μ.map fun p : ℝ × ℝ ↦ (x₀ + sx * p.1, y₀ + sy * p.2))
        (x₀ + sx * a) (x₀ + sx * b) (y₀ + sy * c) (y₀ + sy * d) =
      measurePointLIS μ a b c d := by
  let φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (x₀ + sx * p.1, y₀ + sy * p.2)
  have hφ_meas : Measurable φ :=
    (measurable_const.add (measurable_const.mul measurable_fst)).prodMk
      (measurable_const.add (measurable_const.mul measurable_snd))
  have hpre : ∀ nx ny i j : ℕ,
      φ ⁻¹' planarGridCell (x₀ + sx * a) (x₀ + sx * b) (y₀ + sy * c) (y₀ + sy * d) nx ny i j =
        planarGridCell a b c d nx ny i j := fun nx ny i j ↦ by
    ext ⟨x, y⟩
    simp only [mem_preimage, planarGridCell_def, mem_prod, mem_Ico, φ]
    have hx1 : x₀ + sx * a + (i : ℝ) * (x₀ + sx * b - (x₀ + sx * a)) / nx =
        x₀ + sx * (a + (i : ℝ) * (b - a) / nx) := by ring
    have hx2 : x₀ + sx * a + ((i : ℝ) + 1) * (x₀ + sx * b - (x₀ + sx * a)) / nx =
        x₀ + sx * (a + ((i : ℝ) + 1) * (b - a) / nx) := by ring
    have hy1 : y₀ + sy * c + (j : ℝ) * (y₀ + sy * d - (y₀ + sy * c)) / ny =
        y₀ + sy * (c + (j : ℝ) * (d - c) / ny) := by ring
    have hy2 : y₀ + sy * c + ((j : ℝ) + 1) * (y₀ + sy * d - (y₀ + sy * c)) / ny =
        y₀ + sy * (c + ((j : ℝ) + 1) * (d - c) / ny) := by ring
    rw [hx1, hx2, hy1, hy2]
    simp only [add_le_add_iff_left, add_lt_add_iff_left,
      mul_le_mul_iff_right₀ hsx, mul_lt_mul_iff_right₀ hsx,
      mul_le_mul_iff_right₀ hsy, mul_lt_mul_iff_right₀ hsy]
  have hrect : ∀ nx ny : ℕ,
      rectGridLIS (μ.map φ) (x₀ + sx * a) (x₀ + sx * b) (y₀ + sy * c) (y₀ + sy * d) nx ny =
        rectGridLIS μ a b c d nx ny := fun nx ny ↦ by
    rw [rectGridLIS_def, rectGridLIS_def]
    refine boxGridLIS_congr_weights nx ny fun i _ j _ ↦ ?_
    rw [Measure.map_apply hφ_meas (measurableSet_planarGridCell _ _ _ _ nx ny i j), hpre]
  change measurePointLIS (μ.map φ) (x₀ + sx * a) (x₀ + sx * b) (y₀ + sy * c) (y₀ + sy * d) =
    measurePointLIS μ a b c d
  simp_rw [measurePointLIS_def]
  exact congrArg iSup (funext fun m ↦ hrect (2 ^ m) (2 ^ m))

end MeasureGridLIS

/-! ### Poisson Point Process $L^2$ Convergence and Efron–Stein Variance Bound -/

section PoissonPointLIS

/-- The canonical probability distribution `Λ.finitePoissonLawOf` of a Poisson random measure
with finite intensity `Λ` satisfies `IsPoissonRandomMeasure Λ.finitePoissonLawOf id Λ`. -/
theorem isPoissonRandomMeasure_finitePoissonLawOf {X : Type*} [MeasurableSpace X]
    (Λ : Measure X) [IsFiniteMeasure Λ] :
    IsPoissonRandomMeasure Λ.finitePoissonLawOf id Λ :=
  isPoissonRandomMeasure_of_laplaceFunctional measurable_id fun _ hf ↦
    Λ.laplaceFunctional_finitePoissonLawOf hf

/-- Restricting a Poisson random measure `N` of intensity `Λ` to a measurable set `B` with
`Λ B < ∞` gives a random measure with law `(Λ.restrict B).finitePoissonLawOf`. -/
theorem hasLaw_restrict_finitePoissonLawOf {X Ω : Type*}
    [MeasurableSpace X] [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure X} {Λ : Measure X}
    (hN : IsPoissonRandomMeasure P N Λ) {B : Set X} (hB : MeasurableSet B)
    (hΛB : Λ B < ∞) :
    HasLaw (fun ω ↦ (N ω).restrict B) (Λ.restrict B).finitePoissonLawOf P := by
  have hres : IsPoissonRandomMeasure P (fun ω ↦ (N ω).restrict B) (Λ.restrict B) :=
    hN.restrict hB
  have : IsFiniteMeasure (Λ.restrict B) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hcan : IsPoissonRandomMeasure (Λ.restrict B).finitePoissonLawOf id (Λ.restrict B) :=
    isPoissonRandomMeasure_finitePoissonLawOf (Λ.restrict B)
  have hid : IdentDistrib (fun ω ↦ (N ω).restrict B) id P (Λ.restrict B).finitePoissonLawOf :=
    hres.identDistrib hcan
  exact ⟨hres.measurable.aemeasurable, by simpa [Measure.map_id] using hid.map_eq⟩

/-- Any measurable predicate `P` that holds on all finite sums of Dirac masses `∑ i : Fin n,
Measure.dirac (x i)` holds `Λ.finitePoissonLawOf`-almost surely when `Λ` is a finite measure. -/
theorem ae_of_forall_sum_dirac_finitePoissonLawOf {X : Type*} [MeasurableSpace X]
    (Λ : Measure X) [IsFiniteMeasure Λ] {P : Measure X → Prop}
    (hP_meas : MeasurableSet {μ | P μ})
    (hP : ∀ (n : ℕ) (x : Fin n → X), P (∑ i : Fin n, Measure.dirac (x i))) :
    ∀ᵐ μ ∂Λ.finitePoissonLawOf, P μ := by
  by_cases hΛ : Λ = 0
  · subst hΛ
    rw [Measure.finitePoissonLawOf_zero, eventually_iff, mem_ae_iff, Measure.dirac_apply' _
      hP_meas.compl]
    have h0 : (0 : Measure X) ∈ {μ : Measure X | P μ} := by
      simpa [Fin.sum_univ_zero] using hP 0 Fin.elim0
    simp [h0]
  · have : NeZero Λ := ⟨hΛ⟩
    let r : ℝ≥0 := (Λ univ).toNNReal
    let Q : Measure X := (Λ univ)⁻¹ • Λ
    have : IsProbabilityMeasure Q := by
      refine ⟨?_⟩
      simp only [Q, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact ENNReal.inv_mul_cancel (mt Measure.measure_univ_eq_zero.mp hΛ) (measure_ne_top Λ univ)
    let φ : ℕ × (ℕ → X) → Measure X := fun p ↦ ∑ i ∈ Finset.range p.1, Measure.dirac (p.2 i)
    have hφ_meas : Measurable φ := by
      refine measurable_from_prod_countable_right fun n ↦ ?_
      refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
      simp only [φ, sum_apply]
      exact Finset.measurable_sum (Finset.range n) fun i _ ↦
        (Measure.measurable_coe hA).comp (Measure.measurable_dirac.comp (measurable_pi_apply i))
    have hlaw : Λ.finitePoissonLawOf =
        ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ Q)).map φ := by
      rw [Measure.finitePoissonLawOf_def]
      exact finitePoissonLaw_eq_map_prod_infinitePi r Q
    rw [eventually_iff, mem_ae_iff, hlaw, Measure.map_apply hφ_meas hP_meas.compl]
    have hemp : φ ⁻¹' {μ | P μ}ᶜ = ∅ := by
      ext ⟨n, x⟩
      simp only [mem_preimage, mem_compl_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false,
        not_not, φ]
      rw [← Fin.sum_univ_eq_sum_range (fun i ↦ Measure.dirac (x i))]
      exact hP n fun i ↦ x i.val
    rw [hemp, measure_empty]

/-- Any measurable predicate `P` that holds on all finite sums of Dirac masses holds almost surely
for `(N ω).restrict B` whenever `N` is a Poisson random measure of intensity `Λ` with `Λ B < ∞`. -/
theorem ae_of_forall_sum_dirac_restrict {X Ω : Type*}
    [MeasurableSpace X] [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure X} {Λ : Measure X}
    (hN : IsPoissonRandomMeasure P N Λ) {B : Set X} (hB : MeasurableSet B) (hΛB : Λ B < ∞)
    {Q : Measure X → Prop} (hQ_meas : MeasurableSet {μ | Q μ})
    (hQ : ∀ (n : ℕ) (x : Fin n → X), Q (∑ i : Fin n, Measure.dirac (x i))) :
    ∀ᵐ ω ∂P, Q ((N ω).restrict B) := by
  have : IsFiniteMeasure (Λ.restrict B) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hLaw := hasLaw_restrict_finitePoissonLawOf hN hB hΛB
  have hae := ae_of_forall_sum_dirac_finitePoissonLawOf (Λ.restrict B) hQ_meas hQ
  rw [eventually_iff, mem_ae_iff, ← hLaw.map_eq,
    Measure.map_apply_of_aemeasurable hLaw.aemeasurable hQ_meas.compl] at hae
  rwa [eventually_iff, mem_ae_iff]

/-- The point count `⌊(N ω B).toNNReal⌋₊` on a finite-intensity set `B` belongs to $L^2(P)$. -/
theorem memLp_natFloor_of_isPoisson {X Ω : Type*}
    [MeasurableSpace X] [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure X} {Λ : Measure X}
    (hN : IsPoissonRandomMeasure P N Λ) {B : Set X} (hB : MeasurableSet B)
    (hΛB : Λ B < ∞) :
    MemLp (fun ω ↦ (⌊(N ω B).toNNReal⌋₊ : ℝ)) 2 P := by
  have hLaw := hN.hasLaw_natFloor hB hΛB
  have hint_po : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) (poissonMeasure (Λ B).toNNReal) := by
    simpa [Real.rpow_two] using
      integrable_natCast_rpow_poissonMeasure (Λ B).toNNReal 2
  have hint_sq : Integrable (fun ω ↦ (⌊(N ω B).toNNReal⌋₊ : ℝ) ^ 2) P :=
    (hLaw.map_eq ▸ hint_po).comp_aemeasurable hLaw.aemeasurable
  have hmeas : AEStronglyMeasurable (fun ω ↦ (⌊(N ω B).toNNReal⌋₊ : ℝ)) P :=
    (measurable_from_top.comp (Nat.measurable_floor.comp
      ((Measure.measurable_coe hB).comp hN.measurable).ennreal_toNNReal)).aestronglyMeasurable
  exact (memLp_two_iff_integrable_sq hmeas).mpr hint_sq

/-- `rectGridLIS (N ω) a b c d nx ny` belongs to $L^2(P)$ when `Λ ([a, b) × [c, d)) < ∞`. -/
theorem memLp_rectGridLIS_of_isPoisson {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (ℝ × ℝ)} {Λ : Measure (ℝ × ℝ)}
    (hN : IsPoissonRandomMeasure P N Λ) {a b c d : ℝ}
    (hΛB : Λ (Ico a b ×ˢ Ico c d) < ∞) (nx ny : ℕ) :
    MemLp (fun ω ↦ (rectGridLIS (N ω) a b c d nx ny : ℝ)) 2 P := by
  let B := Ico a b ×ˢ Ico c d
  have hB : MeasurableSet B := measurableSet_Ico.prod measurableSet_Ico
  refine (memLp_natFloor_of_isPoisson hN hB hΛB).mono'
    ((measurable_rectGridLIS a b c d nx ny).comp hN.measurable).aestronglyMeasurable ?_
  filter_upwards [hN.ae_lt_top hB hΛB] with ω hω
  simp only [Real.norm_natCast]
  exact Nat.cast_le.mpr (rectGridLIS_le_natFloor hω nx ny)

/-- `measurePointLIS (N ω) a b c d` belongs to $L^2(P)$ when `Λ ([a, b) × [c, d)) < ∞`. -/
theorem memLp_measurePointLIS_of_isPoisson {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (ℝ × ℝ)} {Λ : Measure (ℝ × ℝ)}
    (hN : IsPoissonRandomMeasure P N Λ) {a b c d : ℝ}
    (hΛB : Λ (Ico a b ×ˢ Ico c d) < ∞) :
    MemLp (fun ω ↦ (measurePointLIS (N ω) a b c d : ℝ)) 2 P := by
  let B := Ico a b ×ˢ Ico c d
  have hB : MeasurableSet B := measurableSet_Ico.prod measurableSet_Ico
  refine (memLp_natFloor_of_isPoisson hN hB hΛB).mono'
    ((measurable_measurePointLIS a b c d).comp hN.measurable).aestronglyMeasurable ?_
  filter_upwards [hN.ae_lt_top hB hΛB] with ω hω
  simp only [Real.norm_natCast]
  exact Nat.cast_le.mpr (measurePointLIS_le_natFloor hω)

private lemma ae_tendsto_rectGridLIS_measurePointLIS {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure (ℝ × ℝ)} {Λ : Measure (ℝ × ℝ)}
    (hN : IsPoissonRandomMeasure P N Λ) {a b c d : ℝ}
    (hΛB : Λ (Ico a b ×ˢ Ico c d) < ∞) :
    ∀ᵐ ω ∂P, Tendsto (fun m : ℕ ↦ (rectGridLIS (N ω) a b c d (2 ^ m) (2 ^ m) : ℝ))
      atTop (𝓝 (measurePointLIS (N ω) a b c d : ℝ)) := by
  let B := Ico a b ×ˢ Ico c d
  have hB : MeasurableSet B := measurableSet_Ico.prod measurableSet_Ico
  have hres : IsPoissonRandomMeasure P (fun ω ↦ (N ω).restrict B) (Λ.restrict B) :=
    hN.restrict hB
  have : IsFiniteMeasure (Λ.restrict B) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  filter_upwards [hres.ae_isIntegerValued, hN.ae_lt_top hB hΛB] with ω hint hlt
  have hmono : Monotone (fun m : ℕ ↦ rectGridLIS (N ω) a b c d (2 ^ m) (2 ^ m)) := by
    have heq : (fun m : ℕ ↦ rectGridLIS (N ω) a b c d (2 ^ m) (2 ^ m)) =
        fun m : ℕ ↦ rectGridLIS ((N ω).restrict B) a b c d (2 ^ m) (2 ^ m) := by
      funext m; exact (rectGridLIS_restrict_box (N ω) a b c d (2 ^ m) (2 ^ m)).symm
    rw [heq]
    exact rectGridLIS_dyadic_mono_of_isIntegerValued hint a b c d
  have hbdd : BddAbove (range fun m : ℕ ↦ rectGridLIS (N ω) a b c d (2 ^ m) (2 ^ m)) := by
    refine ⟨⌊(N ω B).toNNReal⌋₊, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact rectGridLIS_le_natFloor hlt (2 ^ m) (2 ^ m)
  rw [measurePointLIS_def]
  exact ((continuous_of_discreteTopology (f := (Nat.cast : ℕ → ℝ))).continuousAt.tendsto).comp
    (tendsto_atTop_ciSup hmono hbdd)

/-- Monotone dyadic expectation convergence:
`E[rectGridLIS (N ω) a b c d (2 ^ m) (2 ^ m)] → E[measurePointLIS (N ω) a b c d]`. -/
theorem integral_rectGridLIS_tendsto_of_isPoisson {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (ℝ × ℝ)} {Λ : Measure (ℝ × ℝ)}
    (hN : IsPoissonRandomMeasure P N Λ) {a b c d : ℝ}
    (hΛB : Λ (Ico a b ×ˢ Ico c d) < ∞) :
    Tendsto (fun m : ℕ ↦ ∫ ω, (rectGridLIS (N ω) a b c d (2 ^ m) (2 ^ m) : ℝ) ∂P)
      atTop (𝓝 (∫ ω, (measurePointLIS (N ω) a b c d : ℝ) ∂P)) := by
  let B := Ico a b ×ˢ Ico c d
  have hB : MeasurableSet B := measurableSet_Ico.prod measurableSet_Ico
  have := hN.isProbabilityMeasure
  have hbound : Integrable (fun ω ↦ (⌊(N ω B).toNNReal⌋₊ : ℝ)) P :=
    (memLp_natFloor_of_isPoisson hN hB hΛB).integrable one_le_two
  refine tendsto_integral_of_dominated_convergence (fun ω ↦ (⌊(N ω B).toNNReal⌋₊ : ℝ))
    (fun m ↦ ((measurable_rectGridLIS a b c d (2 ^ m) (2 ^ m)).comp
      hN.measurable).aestronglyMeasurable)
    hbound ?_ (ae_tendsto_rectGridLIS_measurePointLIS hN hΛB)
  intro m
  filter_upwards [hN.ae_lt_top hB hΛB] with ω hlt
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (rectGridLIS_le_natFloor hlt (2 ^ m) (2 ^ m))

/-- Monotone dyadic variance convergence:
`Var[rectGridLIS (N ω) a b c d (2 ^ m) (2 ^ m); P] → Var[measurePointLIS (N ω) a b c d; P]`. -/
theorem variance_rectGridLIS_tendsto_of_isPoisson {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (ℝ × ℝ)} {Λ : Measure (ℝ × ℝ)}
    (hN : IsPoissonRandomMeasure P N Λ) {a b c d : ℝ}
    (hΛB : Λ (Ico a b ×ˢ Ico c d) < ∞) :
    Tendsto (fun m : ℕ ↦ variance (fun ω ↦ (rectGridLIS (N ω) a b c d (2 ^ m) (2 ^ m) : ℝ)) P)
      atTop (𝓝 (variance (fun ω ↦ (measurePointLIS (N ω) a b c d : ℝ)) P)) := by
  let B := Ico a b ×ˢ Ico c d
  have hB : MeasurableSet B := measurableSet_Ico.prod measurableSet_Ico
  have := hN.isProbabilityMeasure
  have hbound_sq : Integrable (fun ω ↦ (⌊(N ω B).toNNReal⌋₊ : ℝ) ^ 2) P :=
    (memLp_natFloor_of_isPoisson hN hB hΛB).integrable_sq
  have hlim_sq : Tendsto
      (fun m : ℕ ↦ ∫ ω, (rectGridLIS (N ω) a b c d (2 ^ m) (2 ^ m) : ℝ) ^ 2 ∂P)
      atTop (𝓝 (∫ ω, (measurePointLIS (N ω) a b c d : ℝ) ^ 2 ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ (⌊(N ω B).toNNReal⌋₊ : ℝ) ^ 2)
      (fun m ↦ (((measurable_rectGridLIS a b c d (2 ^ m) (2 ^ m)).comp
        hN.measurable).pow_const 2).aestronglyMeasurable)
      hbound_sq ?_ ?_
    · intro m
      filter_upwards [hN.ae_lt_top hB hΛB] with ω hlt
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact sq_le_sq'
        (by linarith [Nat.cast_nonneg (α := ℝ) (rectGridLIS (N ω) a b c d (2 ^ m) (2 ^ m))])
        (Nat.cast_le.mpr (rectGridLIS_le_natFloor hlt (2 ^ m) (2 ^ m)))
    · filter_upwards [ae_tendsto_rectGridLIS_measurePointLIS hN hΛB] with ω hω
      exact hω.pow 2
  have hvar_eq : (fun m : ℕ ↦ variance
      (fun ω ↦ (rectGridLIS (N ω) a b c d (2 ^ m) (2 ^ m) : ℝ)) P) =
      fun m : ℕ ↦ (∫ ω, (rectGridLIS (N ω) a b c d (2 ^ m) (2 ^ m) : ℝ) ^ 2 ∂P) -
        (∫ ω, (rectGridLIS (N ω) a b c d (2 ^ m) (2 ^ m) : ℝ) ∂P) ^ 2 := by
    funext m
    exact variance_eq_sub (memLp_rectGridLIS_of_isPoisson hN hΛB (2 ^ m) (2 ^ m))
  rw [hvar_eq, variance_eq_sub (memLp_measurePointLIS_of_isPoisson hN hΛB)]
  exact hlim_sq.sub ((integral_rectGridLIS_tendsto_of_isPoisson hN hΛB).pow 2)

/-- Efron–Stein variance bound for the finite-grid discretization of a Poisson random measure:
`Var[rectGridLIS (N ω) a b c d nx ny; P] ≤ E[rectGridLIS (N ω) a b c d nx ny]`. -/
theorem variance_rectGridLIS_le_of_isPoisson {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (ℝ × ℝ)} {Λ : Measure (ℝ × ℝ)}
    (hN : IsPoissonRandomMeasure P N Λ) (a b c d : ℝ) (nx ny : ℕ) :
    variance (fun ω ↦ (rectGridLIS (N ω) a b c d nx ny : ℝ)) P ≤
      ∫ ω, (rectGridLIS (N ω) a b c d nx ny : ℝ) ∂P := by
  have := hN.isProbabilityMeasure
  let Z : Fin nx → Fin ny → Ω → Bool := fun i j ω ↦
    if 1 ≤ N ω (planarGridCell a b c d nx ny i.val j.val) then true else false
  have hZ_meas : ∀ i j, Measurable (Z i j) := fun i j ↦
    Measurable.ite
      (measurableSet_Ici.preimage ((Measure.measurable_coe
        (measurableSet_planarGridCell a b c d nx ny i.val j.val)).comp hN.measurable))
      measurable_const measurable_const
  have hEval_ind : iIndepFun
      (fun p : Fin nx × Fin ny ↦ fun ω ↦ N ω (planarGridCell a b c d nx ny p.1.val p.2.val)) P :=
    hN.iIndepFun_eval (fun p ↦ measurableSet_planarGridCell a b c d nx ny p.1.val p.2.val)
      (pairwise_disjoint_planarGridCell a b c d nx ny)
  have hZ_ind : iIndepFun (fun p : Fin nx × Fin ny ↦ Z p.1 p.2) P :=
    hEval_ind.comp (fun _ ↦ fun t : ℝ≥0∞ ↦ if 1 ≤ t then true else false)
      (fun _ ↦ measurable_const.ite measurableSet_Ici measurable_const)
  have hcongr : (fun ω ↦ (rectGridLIS (N ω) a b c d nx ny : ℝ)) =
      fun ω ↦ (boxGridLIS (fun i j ↦
        if h : i < nx ∧ j < ny then (Z ⟨i, h.1⟩ ⟨j, h.2⟩ ω).toNat else 0) 0 nx 0 ny : ℝ) := by
    funext ω
    congr 1
    rw [rectGridLIS_def]
    refine boxGridLIS_congr_weights nx ny fun i hi j hj ↦ ?_
    simp only [hi, hj, and_self, ↓reduceDIte, Z]
    split_ifs <;> rfl
  rw [hcongr]
  exact variance_boxGridLIS_iIndepFun_le Z hZ_meas hZ_ind

/-- Efron–Stein variance bound for the continuum Poisson LIS on any finite-intensity rectangle
`[a, b) × [c, d)`: `Var[measurePointLIS (N ω) a b c d; P] ≤ E[measurePointLIS (N ω) a b c d]`. -/
theorem variance_measurePointLIS_le_of_isPoisson {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (ℝ × ℝ)} {Λ : Measure (ℝ × ℝ)}
    (hN : IsPoissonRandomMeasure P N Λ) {a b c d : ℝ}
    (hΛB : Λ (Ico a b ×ˢ Ico c d) < ∞) :
    variance (fun ω ↦ (measurePointLIS (N ω) a b c d : ℝ)) P ≤
      ∫ ω, (measurePointLIS (N ω) a b c d : ℝ) ∂P :=
  le_of_tendsto_of_tendsto' (variance_rectGridLIS_tendsto_of_isPoisson hN hΛB)
    (integral_rectGridLIS_tendsto_of_isPoisson hN hΛB)
    fun m ↦ variance_rectGridLIS_le_of_isPoisson hN a b c d (2 ^ m) (2 ^ m)

end PoissonPointLIS

end ProbabilityTheory
