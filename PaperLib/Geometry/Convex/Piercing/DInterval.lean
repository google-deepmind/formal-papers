module

public import PaperLib.Geometry.Convex.Piercing.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
import PaperLib.Combinatorics.Hypergraph.FractionalRyser
import PaperLib.Topology.FixedPoint.KyFanEquilibrium
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Separated $d$-Intervals and the Tardos–Kaiser Transversal Theorem

Combinatorial and topological theory of separated $d$-intervals on `Fin d × ℝ` and the
Tardos–Kaiser transversal bound $\tau(\mathcal{F}) \le (d^2 - d) p$ under standard Lean axioms:
- **Separated $d$-intervals and rescaling**: `SetFamily.IsSeparatedDInterval`, compactness, fiber
  interval dichotomy (`∅` or `Set.Icc`), and uniform rescaling (`SetFamily.dIntervalScaleEquiv`).
- **Gallai (`d = 1`) and Tardos–Kaiser (`2 ≤ d`)**:
  `SetFamily.piercingNumber_eq_matchingNumber_of_isSeparatedDInterval_one`,
  `SetFamily.piercingNumber_le_of_isSeparatedDInterval`, and sharpness witnesses.

## Main declarations

- `SetFamily.IsSeparatedDInterval`, `SetFamily.IsSeparatedDInterval.fiber_eq_empty_or_Icc`,
  `SetFamily.dIntervalScaleEquiv`, `SetFamily.exists_isSeparatedDInterval_subset_Ioo`.
- `SetFamily.piercingNumber_eq_matchingNumber_of_isSeparatedDInterval_one`,
  `SetFamily.piercingNumber_le_of_isSeparatedDInterval`,
  `SetFamily.natPiercingNumber_le_of_isSeparatedDInterval`,
  `SetFamily.piercingNumber_twoIntervalWitnessFamily`.

## References

* Shira Zerbib, *Bounds on piercing and line-piercing numbers in families of convex sets in the
  plane*, arXiv:2303.16240 (2023) (source licensed under CC0 1.0).
-/

public section

namespace SetFamily

/-! ### 1. Separated $d$-intervals, fiber intervals, and uniform rescaling -/

section SeparatedDIntervals

/-- A subset `S ⊆ Fin d × ℝ` is a *separated `d`-interval* if for every line index `j : Fin d`,
its `j`-th fiber `Prod.mk j ⁻¹' S = { t : ℝ | (j, t) ∈ S }` is compact and convex in `ℝ`. -/
def IsSeparatedDInterval (d : ℕ) (S : Set (Fin d × ℝ)) : Prop :=
  ∀ j : Fin d, IsCompact (Prod.mk j ⁻¹' S) ∧ Convex ℝ (Prod.mk j ⁻¹' S)

theorem isSeparatedDInterval_def (d : ℕ) (S : Set (Fin d × ℝ)) : IsSeparatedDInterval d S =
    (∀ j : Fin d, IsCompact (Prod.mk j ⁻¹' S) ∧ Convex ℝ (Prod.mk j ⁻¹' S)) := by rfl

@[grind =] theorem isSeparatedDInterval_iff {d : ℕ} {S : Set (Fin d × ℝ)} :
    IsSeparatedDInterval d S ↔
      ∀ j : Fin d, IsCompact (Prod.mk j ⁻¹' S) ∧ Convex ℝ (Prod.mk j ⁻¹' S) := by rfl

@[simp] theorem isSeparatedDInterval_empty (d : ℕ) :
    IsSeparatedDInterval d (∅ : Set (Fin d × ℝ)) := fun _ ↦ ⟨isCompact_empty, convex_empty⟩

/-- Every fiber `Prod.mk j ⁻¹' S` of a separated `d`-interval `S` is compact in `ℝ`. -/
theorem IsSeparatedDInterval.isCompact_fiber {d : ℕ} {S : Set (Fin d × ℝ)}
    (hS : IsSeparatedDInterval d S) (j : Fin d) : IsCompact (Prod.mk j ⁻¹' S) := (hS j).1

/-- Every fiber `Prod.mk j ⁻¹' S` of a separated `d`-interval `S` is convex in `ℝ`. -/
theorem IsSeparatedDInterval.convex_fiber {d : ℕ} {S : Set (Fin d × ℝ)}
    (hS : IsSeparatedDInterval d S) (j : Fin d) : Convex ℝ (Prod.mk j ⁻¹' S) := (hS j).2

/-- Every separated `d`-interval `S ⊆ Fin d × ℝ` is compact. -/
theorem IsSeparatedDInterval.isCompact {d : ℕ} {S : Set (Fin d × ℝ)}
    (hS : IsSeparatedDInterval d S) : IsCompact S := by
  have hEq : S = ⋃ j : Fin d, Prod.mk j '' (Prod.mk j ⁻¹' S) := by ext ⟨j, t⟩; simp
  exact hEq ▸ isCompact_iUnion fun j ↦ (hS.isCompact_fiber j).image (Continuous.prodMk_right j)

/-- Every nonempty fiber `Prod.mk j ⁻¹' S` of a separated `d`-interval `S` equals
`Set.Icc (sInf (Prod.mk j ⁻¹' S)) (sSup (Prod.mk j ⁻¹' S))` with `sInf ≤ sSup`. -/
theorem IsSeparatedDInterval.fiber_eq_Icc_of_nonempty {d : ℕ} {S : Set (Fin d × ℝ)}
    (hS : IsSeparatedDInterval d S) {j : Fin d} (hne : (Prod.mk j ⁻¹' S).Nonempty) :
    sInf (Prod.mk j ⁻¹' S) ≤ sSup (Prod.mk j ⁻¹' S) ∧
      Prod.mk j ⁻¹' S = Set.Icc (sInf (Prod.mk j ⁻¹' S)) (sSup (Prod.mk j ⁻¹' S)) := by
  have hcomp := hS.isCompact_fiber j
  exact ⟨csInf_le hcomp.bddBelow (hcomp.sSup_mem hne), Set.Subset.antisymm
    (fun t ht ↦ ⟨csInf_le hcomp.bddBelow ht, le_csSup hcomp.bddAbove ht⟩)
    ((hS.convex_fiber j).ordConnected.out (hcomp.sInf_mem hne) (hcomp.sSup_mem hne))⟩

/-- Fiber interval dichotomy: each fiber of a separated `d`-interval is empty or `Set.Icc a b`. -/
theorem IsSeparatedDInterval.fiber_eq_empty_or_Icc {d : ℕ} {S : Set (Fin d × ℝ)}
    (hS : IsSeparatedDInterval d S) (j : Fin d) :
    Prod.mk j ⁻¹' S = ∅ ∨ ∃ a b : ℝ, a ≤ b ∧ Prod.mk j ⁻¹' S = Set.Icc a b :=
  (Prod.mk j ⁻¹' S).eq_empty_or_nonempty.imp id fun hne ↦
    let ⟨hle, heq⟩ := hS.fiber_eq_Icc_of_nonempty hne; ⟨_, _, hle, heq⟩

/-- Fiberwise affine bijection `(j, t) ↦ (j, α * t + β)` on `Fin d × ℝ` for `α ≠ 0`. -/
noncomputable def dIntervalScaleEquiv (d : ℕ) {α : ℝ} (hα : α ≠ 0) (β : ℝ) :
    (Fin d × ℝ) ≃ (Fin d × ℝ) where
  toFun q := (q.1, α * q.2 + β)
  invFun q := (q.1, α⁻¹ * (q.2 - β))
  left_inv q := by ext <;> [rfl; simp [hα]]
  right_inv q := by
    ext <;> [rfl; (dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hα, one_mul, sub_add_cancel])]

theorem dIntervalScaleEquiv_def (d : ℕ) {α : ℝ} (hα : α ≠ 0) (β : ℝ) :
    ⇑(dIntervalScaleEquiv d hα β) = fun q : Fin d × ℝ ↦ (q.1, α * q.2 + β) := by rfl

@[simp, grind =] theorem dIntervalScaleEquiv_apply (d : ℕ) {α : ℝ} (hα : α ≠ 0) (β : ℝ)
    (q : Fin d × ℝ) : dIntervalScaleEquiv d hα β q = (q.1, α * q.2 + β) := by rfl

@[simp, grind =] theorem dIntervalScaleEquiv_symm_apply (d : ℕ) {α : ℝ} (hα : α ≠ 0) (β : ℝ)
    (q : Fin d × ℝ) : (dIntervalScaleEquiv d hα β).symm q = (q.1, α⁻¹ * (q.2 - β)) := by rfl

private lemma isSeparatedDInterval_image_dIntervalScaleEquiv {d : ℕ} {α : ℝ} (hα : α ≠ 0)
    (β : ℝ) {S : Set (Fin d × ℝ)} (hS : IsSeparatedDInterval d S) :
    IsSeparatedDInterval d (dIntervalScaleEquiv d hα β '' S) := fun j ↦ by
  have hfib : Prod.mk j ⁻¹' (dIntervalScaleEquiv d hα β '' S) =
      (fun t : ℝ ↦ α * t + β) '' (Prod.mk j ⁻¹' S) := by
    ext u; simp only [Set.mem_preimage, Set.mem_image, Prod.exists, dIntervalScaleEquiv_apply,
      Prod.mk.injEq]
    exact ⟨by rintro ⟨_, t, ht, rfl, rfl⟩; exact ⟨t, ht, rfl⟩,
      by rintro ⟨t, ht, rfl⟩; exact ⟨j, t, ht, rfl, rfl⟩⟩
  rw [hfib]; refine ⟨(hS.isCompact_fiber j).image (by fun_prop), ?_⟩
  rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ a b ha hb hab
  refine ⟨a * t₁ + b * t₂, hS.convex_fiber j ht₁ ht₂ ha hb hab, ?_⟩
  simp only [smul_eq_mul]; linear_combination β * hab.symm

/-- Fiberwise affine bijections `dIntervalScaleEquiv` preserve `IsSeparatedDInterval`. -/
theorem isSeparatedDInterval_image_dIntervalScaleEquiv_iff (d : ℕ) {α : ℝ} (hα : α ≠ 0)
    (β : ℝ) {S : Set (Fin d × ℝ)} :
    IsSeparatedDInterval d (dIntervalScaleEquiv d hα β '' S) ↔ IsSeparatedDInterval d S := by
  refine ⟨fun h ↦ ?_, isSeparatedDInterval_image_dIntervalScaleEquiv hα β⟩
  have hsymm : (dIntervalScaleEquiv d hα β).symm =
      dIntervalScaleEquiv d (inv_ne_zero hα) (-α⁻¹ * β) := by
    ext q <;> [rfl; (simp only [dIntervalScaleEquiv_apply, dIntervalScaleEquiv_symm_apply]; ring)]
  have h' := isSeparatedDInterval_image_dIntervalScaleEquiv (inv_ne_zero hα) (-α⁻¹ * β) h
  rwa [← hsymm, (dIntervalScaleEquiv d hα β).symm_image_image S] at h'

/-- Pushing a family of separated `d`-intervals along `dIntervalScaleEquiv` preserves
`IsSeparatedDInterval`. -/
theorem isSeparatedDInterval_of_mem_mapFamily_dIntervalScaleEquiv {d : ℕ} {α : ℝ} (hα : α ≠ 0)
    (β : ℝ) {ℱ : Finset (Set (Fin d × ℝ))} (hdint : ∀ S ∈ ℱ, IsSeparatedDInterval d S)
    {T : Set (Fin d × ℝ)} (hT : T ∈ mapFamily (dIntervalScaleEquiv d hα β) ℱ) :
    IsSeparatedDInterval d T :=
  let ⟨S, hS, hEq⟩ := mem_mapFamily_iff.mp hT
  hEq ▸ (isSeparatedDInterval_image_dIntervalScaleEquiv_iff d hα β).mpr (hdint S hS)

/-- Uniform rescaling of any finite family `ℱ` of separated `d`-intervals into
`Set.univ ×ˢ Set.Ioo (0 : ℝ) 1` via a positive fiberwise affine bijection (`0 < α`). -/
theorem exists_dIntervalScaleEquiv_mapFamily_subset_Ioo {d : ℕ}
    (ℱ : Finset (Set (Fin d × ℝ))) (hdint : ∀ S ∈ ℱ, IsSeparatedDInterval d S) :
    ∃ (α β : ℝ) (hα : α ≠ 0), 0 < α ∧
      ∀ T ∈ mapFamily (dIntervalScaleEquiv d hα β) ℱ, T ⊆ Set.univ ×ˢ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨R, hR⟩ := (ℱ.finite_toSet.isCompact_biUnion fun S hS ↦
    (hdint S hS).isCompact.image continuous_snd).isBounded.subset_ball (0 : ℝ)
  let M : ℝ := max R 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hα : 0 < (2 * M)⁻¹ := inv_pos.mpr (by linarith)
  refine ⟨(2 * M)⁻¹, (2 : ℝ)⁻¹, hα.ne', hα, fun T hT ↦ ?_⟩
  obtain ⟨S, hS, rfl⟩ := mem_mapFamily_iff.mp hT
  rintro _ ⟨⟨j, t⟩, htS, rfl⟩; rw [dIntervalScaleEquiv_apply]
  have hb := hR (Set.mem_biUnion hS (Set.mem_image_of_mem Prod.snd htS))
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hb
  have hlo : -M < t := lt_of_le_of_lt (neg_le_neg (le_max_left R 1)) hb.1
  have hhi : t < M := lt_of_lt_of_le hb.2 (le_max_left R 1)
  have hEq : (2 * M)⁻¹ * t + (2 : ℝ)⁻¹ = (t + M) / (2 * M) := by field_simp
  exact ⟨trivial, hEq ▸ div_pos (by linarith) (by linarith),
    hEq ▸ (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- Every finite family `ℱ` of separated `d`-intervals admits a rescaled family `ℱ'` inside
`Set.univ ×ˢ Set.Ioo (0 : ℝ) 1` preserving `IsSeparatedDInterval`, member nonemptiness,
`HasPQProperty`, and `piercingNumber`. -/
theorem exists_isSeparatedDInterval_subset_Ioo {d : ℕ}
    {ℱ : Finset (Set (Fin d × ℝ))} (hdint : ∀ S ∈ ℱ, IsSeparatedDInterval d S) :
    ∃ ℱ' : Finset (Set (Fin d × ℝ)), (∀ T ∈ ℱ', IsSeparatedDInterval d T) ∧
      (∀ T ∈ ℱ', T ⊆ Set.univ ×ˢ Set.Ioo (0 : ℝ) 1) ∧
      ((∀ T ∈ ℱ', T.Nonempty) ↔ ∀ S ∈ ℱ, S.Nonempty) ∧
      (∀ p q : ℕ, HasPQProperty p q ℱ' ↔ HasPQProperty p q ℱ) ∧
      piercingNumber ℱ' = piercingNumber ℱ := by
  obtain ⟨α, β, hα, -, hsub⟩ := exists_dIntervalScaleEquiv_mapFamily_subset_Ioo ℱ hdint
  let e := dIntervalScaleEquiv d hα β
  refine ⟨mapFamily e ℱ,
    fun T hT ↦ isSeparatedDInterval_of_mem_mapFamily_dIntervalScaleEquiv hα β hdint hT,
    hsub, ⟨fun hne S hS ↦ ?_, fun hne T hT ↦ ?_⟩,
    fun p q ↦ hasPQProperty_mapFamily_equiv_iff e, piercingNumber_mapFamily_equiv e ℱ⟩
  · obtain ⟨_, x, hx, rfl⟩ := hne (e '' S) (mem_mapFamily_iff.mpr ⟨S, hS, rfl⟩); exact ⟨x, hx⟩
  · obtain ⟨S, hS, rfl⟩ := mem_mapFamily_iff.mp hT; exact (hne S hS).image e

end SeparatedDIntervals

/-! ### 2. One-dimensional separated $1$-interval companion (Gallai min-max equality) -/

section OneIntervalPiercing

/-- Gallai's upper bound for separated `1`-intervals: every finite family `ℱ` of nonempty
separated `1`-intervals on `Fin 1 × ℝ` satisfies `piercingNumber ℱ ≤ matchingNumber ℱ`. -/
theorem piercingNumber_le_matchingNumber_of_isSeparatedDInterval_one
    {ℱ : Finset (Set (Fin 1 × ℝ))} (hdint : ∀ S ∈ ℱ, IsSeparatedDInterval 1 S)
    (hne : ∀ S ∈ ℱ, S.Nonempty) : piercingNumber ℱ ≤ (matchingNumber ℱ : ℕ∞) := by
  classical
  have hfib_ne : ∀ S ∈ ℱ, (Prod.mk (0 : Fin 1) ⁻¹' S).Nonempty := fun S hS ↦
    let ⟨⟨i, t⟩, hit⟩ := hne S hS; ⟨t, (Subsingleton.elim i 0) ▸ hit⟩
  suffices ∀ n : ℕ, ∀ 𝒢 : Finset (Set (Fin 1 × ℝ)), 𝒢.card = n →
      (∀ S ∈ 𝒢, IsSeparatedDInterval 1 S) → (∀ S ∈ 𝒢, (Prod.mk (0 : Fin 1) ⁻¹' S).Nonempty) →
      piercingNumber 𝒢 ≤ (matchingNumber 𝒢 : ℕ∞) from this ℱ.card ℱ rfl hdint hfib_ne
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro 𝒢 hcard hg_dint hg_ne
    rcases 𝒢.eq_empty_or_nonempty with rfl | h𝒢_ne
    · simp
    · obtain ⟨S₀, hS₀, hmin⟩ :=
        𝒢.exists_min_image (fun S ↦ sSup (Prod.mk (0 : Fin 1) ⁻¹' S)) h𝒢_ne
      let b₀ : ℝ := sSup (Prod.mk (0 : Fin 1) ⁻¹' S₀)
      obtain ⟨hle₀, hIcc₀⟩ := (hg_dint S₀ hS₀).fiber_eq_Icc_of_nonempty (hg_ne S₀ hS₀)
      have hb₀_mem : ((0 : Fin 1), b₀) ∈ S₀ :=
        show b₀ ∈ Prod.mk 0 ⁻¹' S₀ from hIcc₀ ▸ ⟨hle₀, le_rfl⟩
      let 𝒢₁ := 𝒢.filter fun S ↦ ((0 : Fin 1), b₀) ∉ S
      have h𝒢₁_sub : 𝒢₁ ⊆ 𝒢 := Finset.filter_subset _ _
      have hS₀_not : S₀ ∉ 𝒢₁ := fun hm ↦ (Finset.mem_filter.mp hm).2 hb₀_mem
      have hcard_lt : 𝒢₁.card < n := hcard ▸ Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨h𝒢₁_sub, fun hEq ↦ hS₀_not (hEq ▸ hS₀)⟩)
      have hdisj_S₀ : ∀ S ∈ 𝒢₁, Disjoint S₀ S := fun S hS₁ ↦ by
        obtain ⟨hS_𝒢, hb₀_not⟩ := Finset.mem_filter.mp hS₁
        obtain ⟨-, hIccS⟩ := (hg_dint S hS_𝒢).fiber_eq_Icc_of_nonempty (hg_ne S hS_𝒢)
        have hlt_a : b₀ < sInf (Prod.mk (0 : Fin 1) ⁻¹' S) := by
          by_contra! ha; exact hb₀_not (show b₀ ∈ Prod.mk 0 ⁻¹' S from hIccS ▸ ⟨ha, hmin S hS_𝒢⟩)
        refine Set.disjoint_left.mpr fun ⟨i, t⟩ hit₀ hitS ↦ ?_
        rcases Subsingleton.elim i 0 with rfl
        linarith [(Set.ext_iff.mp hIcc₀ t |>.mp hit₀).2, (Set.ext_iff.mp hIccS t |>.mp hitS).1]
      obtain ⟨ℳ₁, hℳ₁_sub, hℳ₁_disj, hℳ₁_card⟩ :=
        exists_pairwiseDisjoint_card_eq_matchingNumber 𝒢₁
      have hins_disj : ((insert S₀ ℳ₁ : Finset (Set (Fin 1 × ℝ))) :
          Set (Set (Fin 1 × ℝ))).Pairwise Disjoint := by
        rw [Finset.coe_insert, Set.pairwise_insert_of_symm]
        exact ⟨hℳ₁_disj, fun S hS _ ↦ hdisj_S₀ S (hℳ₁_sub hS)⟩
      have hν_step : matchingNumber 𝒢₁ + 1 ≤ matchingNumber 𝒢 := by
        have h1 := card_le_matchingNumber_of_pairwiseDisjoint
          (Finset.insert_subset hS₀ (hℳ₁_sub.trans h𝒢₁_sub)) hins_disj
        rwa [Finset.card_insert_of_notMem (fun hm ↦ hS₀_not (hℳ₁_sub hm)), hℳ₁_card] at h1
      obtain ⟨C₁, hC₁_card, hC₁_hit⟩ := piercingNumber_le_natCast_iff.mp
        (ih 𝒢₁.card hcard_lt 𝒢₁ rfl (fun S hS ↦ hg_dint S (h𝒢₁_sub hS))
          (fun S hS ↦ hg_ne S (h𝒢₁_sub hS)))
      refine piercingNumber_le_natCast_iff.mpr ⟨insert ((0 : Fin 1), b₀) C₁,
        (Finset.card_insert_le _ _).trans ((Nat.add_le_add_right hC₁_card 1).trans hν_step),
        fun S hS ↦ ?_⟩
      by_cases hbS : ((0 : Fin 1), b₀) ∈ S
      · exact ⟨(0, b₀), hbS, Finset.mem_coe.mpr (Finset.mem_insert_self _ _)⟩
      · obtain ⟨q, hqS, hqC₁⟩ := hC₁_hit S (Finset.mem_filter.mpr ⟨hS, hbS⟩)
        exact ⟨q, hqS, Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hqC₁))⟩

/-- Exact Gallai min-max equality for nonempty separated `1`-intervals:
`piercingNumber ℱ = matchingNumber ℱ`. -/
theorem piercingNumber_eq_matchingNumber_of_isSeparatedDInterval_one
    {ℱ : Finset (Set (Fin 1 × ℝ))} (hdint : ∀ S ∈ ℱ, IsSeparatedDInterval 1 S)
    (hne : ∀ S ∈ ℱ, S.Nonempty) : piercingNumber ℱ = (matchingNumber ℱ : ℕ∞) :=
  le_antisymm (piercingNumber_le_matchingNumber_of_isSeparatedDInterval_one hdint hne)
    (coe_matchingNumber_le_piercingNumber ℱ)

/-- Every finite family `ℱ` of nonempty separated `1`-intervals satisfying the `(p + 1, 2)`
property has `piercingNumber ℱ ≤ p`. -/
theorem piercingNumber_le_of_isSeparatedDInterval_one {p : ℕ}
    {ℱ : Finset (Set (Fin 1 × ℝ))} (hdint : ∀ S ∈ ℱ, IsSeparatedDInterval 1 S)
    (hne : ∀ S ∈ ℱ, S.Nonempty) (hpq : HasPQProperty (p + 1) 2 ℱ) : piercingNumber ℱ ≤ (p : ℕ∞) :=
  (piercingNumber_le_matchingNumber_of_isSeparatedDInterval_one hdint hne).trans
    (Nat.cast_le.mpr (hasPQProperty_succ_two_iff_matchingNumber_le.mp hpq))

/-- Natural-valued `(p + 1, 2)` piercing bound for nonempty separated `1`-intervals. -/
theorem natPiercingNumber_le_of_isSeparatedDInterval_one {p : ℕ}
    {ℱ : Finset (Set (Fin 1 × ℝ))} (hdint : ∀ S ∈ ℱ, IsSeparatedDInterval 1 S)
    (hne : ∀ S ∈ ℱ, S.Nonempty) (hpq : HasPQProperty (p + 1) 2 ℱ) : natPiercingNumber ℱ ≤ p := by
  rw [← Nat.cast_le (α := ℕ∞), coe_natPiercingNumber fun h0 ↦ Set.not_nonempty_empty (hne ∅ h0)]
  exact piercingNumber_le_of_isSeparatedDInterval_one hdint hne hpq
end OneIntervalPiercing

/-! ### 3. The Tardos–Kaiser transversal theorem for separated $d$-intervals -/
section TardosKaiserTransversal
private def dSimplexProd (d m : ℕ) : Set (Fin d → Fin (m + 1) → ℝ) :=
  Set.pi Set.univ fun _ : Fin d ↦ kkmSimplex (Fin (m + 1))

private lemma dSimplexProd_nonempty (d m : ℕ) : (dSimplexProd d m).Nonempty :=
  let ⟨w, hw⟩ := kkmSimplex_nonempty (Fin (m + 1)); ⟨fun _ ↦ w, fun _ _ ↦ hw⟩

private lemma isCompact_dSimplexProd (d m : ℕ) : IsCompact (dSimplexProd d m) :=
  isCompact_univ_pi fun _ ↦ isCompact_kkmSimplex (Fin (m + 1))

private lemma convex_dSimplexProd (d m : ℕ) : Convex ℝ (dSimplexProd d m) :=
  convex_pi fun _ _ ↦ convex_kkmSimplex (Fin (m + 1))

private def lowerSum {d m : ℕ} (x : Fin d → Fin (m + 1) → ℝ) (j : Fin d) (r : Fin (m + 1)) : ℝ :=
  ∑ s : Fin (m + 1), if s.val < r.val then x j s else 0

private def upperSum {d m : ℕ} (x : Fin d → Fin (m + 1) → ℝ) (j : Fin d) (r : Fin (m + 1)) : ℝ :=
  ∑ s : Fin (m + 1), if s.val ≤ r.val then x j s else 0

private def cutPt {d m : ℕ} (x : Fin d → Fin (m + 1) → ℝ) (j : Fin d) (k : Fin m) : ℝ :=
  upperSum x j k.castSucc

private def slotIoo {d m : ℕ} (x : Fin d → Fin (m + 1) → ℝ) (j : Fin d) (r : Fin (m + 1)) :
    Set ℝ := Set.Ioo (lowerSum x j r) (upperSum x j r)

private lemma upperSum_sub_lowerSum {d m : ℕ} (x : Fin d → Fin (m + 1) → ℝ) (j : Fin d)
    (r : Fin (m + 1)) : upperSum x j r - lowerSum x j r = x j r := by
  dsimp only [upperSum, lowerSum]; rw [← Finset.sum_sub_distrib]
  have hterm : ∀ s : Fin (m + 1),
      (if s.val ≤ r.val then x j s else 0) - (if s.val < r.val then x j s else 0) =
        if s = r then x j s else 0 := fun s ↦ by
    rcases lt_trichotomy s.val r.val with hlt | heq | hgt
    · simp [Fin.ne_of_val_ne hlt.ne, hlt, hlt.le]
    · cases Fin.ext heq; simp
    · simp [Fin.ne_of_val_ne hgt.ne', not_lt_of_gt hgt, not_le_of_gt hgt]
  rw [Finset.sum_congr rfl fun s _ ↦ hterm s]; simp

private lemma slotIoo_eq_empty_of_eq_zero {d m : ℕ} {x : Fin d → Fin (m + 1) → ℝ}
    {j : Fin d} {r : Fin (m + 1)} (hx0 : x j r = 0) : slotIoo x j r = ∅ := by
  have hEq : upperSum x j r = lowerSum x j r := by linarith [upperSum_sub_lowerSum x j r]
  simp [slotIoo, hEq]

private lemma upperSum_le_lowerSum_of_lt {d m : ℕ} {x : Fin d → Fin (m + 1) → ℝ}
    (hx : x ∈ dSimplexProd d m) (j : Fin d) {r₁ r₂ : Fin (m + 1)} (hlt : r₁ < r₂) :
    upperSum x j r₁ ≤ lowerSum x j r₂ := by
  have hx_nn := (mem_kkmSimplex_iff.mp (hx j trivial)).1
  refine Finset.sum_le_sum fun s _ ↦ ?_; split_ifs with hle hlt'
  exacts [le_rfl, (hlt' (lt_of_le_of_lt hle hlt)).elim, hx_nn s, le_rfl]

private lemma disjoint_slotIoo {d m : ℕ} {x : Fin d → Fin (m + 1) → ℝ}
    (hx : x ∈ dSimplexProd d m) (j : Fin d) {r₁ r₂ : Fin (m + 1)} (hne : r₁ ≠ r₂) :
    Disjoint (slotIoo x j r₁) (slotIoo x j r₂) :=
  (lt_or_gt_of_ne hne).elim
    (fun h ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦
      not_lt_of_ge (upperSum_le_lowerSum_of_lt hx j h) (h₂.1.trans h₁.2))
    (fun h ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦
      not_lt_of_ge (upperSum_le_lowerSum_of_lt hx j h) (h₁.1.trans h₂.2))

private lemma exists_slotIoo_subset_of_disjoint_cutPt {d m : ℕ}
    {x : Fin d → Fin (m + 1) → ℝ} (hx : x ∈ dSimplexProd d m) (j : Fin d)
    {a b : ℝ} (ha : 0 < a) (hb : b < 1) (havoid : ∀ k : Fin m, cutPt x j k ∉ Set.Icc a b) :
    ∃ r : Fin (m + 1), Set.Icc a b ⊆ slotIoo x j r := by
  classical
  have hsum1 : ∑ s : Fin (m + 1), x j s = 1 := (mem_kkmSimplex_iff.mp (hx j trivial)).2
  let A : Finset (Fin (m + 1)) := Finset.univ.filter fun r ↦ lowerSum x j r < a
  have hA_ne : A.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [lowerSum]⟩⟩
  let r : Fin (m + 1) := A.max' hA_ne
  have hr_low : lowerSum x j r < a := (Finset.mem_filter.mp (A.max'_mem hA_ne)).2
  have hr_up : b < upperSum x j r := by
    rcases Nat.lt_or_ge r.val m with hr_lt | hr_ge
    · let k : Fin m := ⟨r.val, hr_lt⟩
      have hr_lt' : r < k.succ := by
        rw [Fin.lt_def, Fin.val_succ]; change r.val < r.val + 1; omega
      have hle_a : a ≤ lowerSum x j k.succ := by
        simpa [A] using (fun hm ↦ not_le_of_gt hr_lt' (A.le_max' k.succ hm) : k.succ ∉ A)
      have hcut_eq : lowerSum x j k.succ = cutPt x j k := Finset.sum_congr rfl fun s _ ↦
        if_congr (by rw [Fin.val_succ, Fin.val_castSucc]; omega) rfl rfl
      have hnot_Icc := havoid k; rw [Set.mem_Icc, not_and] at hnot_Icc
      exact (show cutPt x j k = upperSum x j r from congrArg (upperSum x j) (Fin.ext rfl)) ▸
        lt_of_not_ge (hnot_Icc (hcut_eq ▸ hle_a))
    · have hr_last : r = Fin.last m := Fin.ext (le_antisymm (Nat.lt_succ_iff.mp r.isLt) hr_ge)
      have hup_last : upperSum x j (Fin.last m) = 1 := by
        rw [upperSum, Finset.sum_congr rfl fun s _ ↦ show (if s.val ≤ (Fin.last m).val then x j s
          else 0) = x j s by
            split_ifs with hs <;> [rfl; exact (hs (Nat.lt_succ_iff.mp s.isLt)).elim], hsum1]
      rwa [hr_last, hup_last]
  exact ⟨r, fun _ ht ↦ ⟨lt_of_lt_of_le hr_low ht.1, lt_of_le_of_lt ht.2 hr_up⟩⟩

private noncomputable def rawSlotWeight {d m : ℕ} {ℱ : Finset (Set (Fin d × ℝ))}
    (idx : ℱ × (Fin d → Fin (m + 1))) : (Fin d → Fin (m + 1) → ℝ) → ℝ := fun x ↦
  ∏ j : Fin d, @ite ℝ (Prod.mk j ⁻¹' idx.1.val).Nonempty (Classical.propDecidable _)
    (max 0 (min (sInf (Prod.mk j ⁻¹' idx.1.val) - lowerSum x j (idx.2 j))
                (upperSum x j (idx.2 j) - sSup (Prod.mk j ⁻¹' idx.1.val)))) 1

private lemma continuous_rawSlotWeight {d m : ℕ} {ℱ : Finset (Set (Fin d × ℝ))}
    (idx : ℱ × (Fin d → Fin (m + 1))) : Continuous (rawSlotWeight idx) :=
  continuous_finsetProd _ fun j _ ↦ by
    split_ifs
    · have hc (p : Fin (m + 1) → Prop) [DecidablePred p] :
          Continuous fun x : Fin d → Fin (m + 1) → ℝ ↦ ∑ s, if p s then x j s else 0 :=
        continuous_finsetSum _ fun s _ ↦ by
          split_ifs; exacts [(continuous_apply s).comp (continuous_apply j), continuous_const]
      exact continuous_const.max
        ((continuous_const.sub (hc _)).min ((hc _).sub continuous_const))
    · exact continuous_const

private lemma rawSlotWeight_nonneg {d m : ℕ} {ℱ : Finset (Set (Fin d × ℝ))}
    (idx : ℱ × (Fin d → Fin (m + 1))) (x : Fin d → Fin (m + 1) → ℝ) :
    0 ≤ rawSlotWeight idx x :=
  Finset.prod_nonneg fun _ _ ↦ by split_ifs; exacts [le_max_left _ _, zero_le_one]

private lemma rawSlotWeight_pos_iff {d m : ℕ} {ℱ : Finset (Set (Fin d × ℝ))}
    (hdint : ∀ S ∈ ℱ, IsSeparatedDInterval d S)
    (idx : ℱ × (Fin d → Fin (m + 1))) (x : Fin d → Fin (m + 1) → ℝ) :
    0 < rawSlotWeight idx x ↔ ∀ j : Fin d, (Prod.mk j ⁻¹' idx.1.val).Nonempty →
      Prod.mk j ⁻¹' idx.1.val ⊆ slotIoo x j (idx.2 j) := by
  let fac : Fin d → ℝ := fun j ↦
    @ite ℝ (Prod.mk j ⁻¹' idx.1.val).Nonempty (Classical.propDecidable _)
      (max 0 (min (sInf (Prod.mk j ⁻¹' idx.1.val) - lowerSum x j (idx.2 j))
                  (upperSum x j (idx.2 j) - sSup (Prod.mk j ⁻¹' idx.1.val)))) 1
  have hfac_nn : ∀ j, 0 ≤ fac j := fun j ↦ by
    dsimp only [fac]; split_ifs; exacts [le_max_left _ _, zero_le_one]
  change (0 < ∏ j : Fin d, fac j) ↔ _
  rw [show (0 < ∏ j : Fin d, fac j) ↔ ∀ j, 0 < fac j from
    ⟨fun h j ↦ lt_of_le_of_ne (hfac_nn j) (Finset.prod_ne_zero_iff.mp h.ne' j (by simp)).symm,
     fun h ↦ Finset.prod_pos fun j _ ↦ h j⟩]
  refine forall_congr' fun j ↦ ?_; dsimp only [fac]; split_ifs with hne
  · obtain ⟨hle, hIcc⟩ := (hdint idx.1.val idx.1.property).fiber_eq_Icc_of_nonempty hne
    set a := sInf (Prod.mk j ⁻¹' idx.1.val); set b := sSup (Prod.mk j ⁻¹' idx.1.val)
    simp only [hne, true_imp_iff, lt_max_iff, lt_self_iff_false, false_or, lt_min_iff, sub_pos]
    rw [show (Prod.mk j ⁻¹' idx.1.val ⊆ slotIoo x j (idx.2 j)) ↔
      Set.Icc a b ⊆ slotIoo x j (idx.2 j) by rw [hIcc]]
    exact ⟨fun ⟨hlow, hup⟩ _ ht ↦ ⟨lt_of_lt_of_le hlow ht.1, lt_of_le_of_lt ht.2 hup⟩,
      fun hsub ↦ ⟨(hsub ⟨le_rfl, hle⟩).1, (hsub ⟨hle, le_rfl⟩).2⟩⟩
  · simp [hne]

private lemma exists_equalized_slot_point {d m : ℕ}
    {W : (Fin d → Fin (m + 1) → ℝ) → Fin d → Fin (m + 1) → ℝ}
    (hcont : ∀ j r, ContinuousOn (fun x ↦ W x j r) (dSimplexProd d m))
    (hnn : ∀ x ∈ dSimplexProd d m, ∀ j r, 0 ≤ W x j r)
    (hsum : ∀ x ∈ dSimplexProd d m, ∀ j, ∑ r : Fin (m + 1), W x j r ≤ 1)
    (hsupp : ∀ x ∈ dSimplexProd d m, ∀ j r, x j r = 0 → W x j r = 0) :
    ∃ xStar ∈ dSimplexProd d m, ∀ j r, W xStar j r ≤ 1 / (m + 1 : ℝ) := by
  let avg := fun (x : Fin d → Fin (m + 1) → ℝ) j ↦ (∑ s, W x j s) / (m + 1 : ℝ)
  let gain := fun (x : Fin d → Fin (m + 1) → ℝ) j r ↦ max 0 (avg x j - W x j r)
  let step := fun (x : Fin d → Fin (m + 1) → ℝ) j r ↦
    (x j r + gain x j r) / (1 + ∑ s, gain x j s)
  have hm1_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  have hgain_nn : ∀ x j r, 0 ≤ gain x j r := fun _ _ _ ↦ le_max_left _ _
  have hden_pos : ∀ x j, 0 < 1 + ∑ s, gain x j s := fun x j ↦
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun s _ ↦ hgain_nn x j s)
  have hgain_cont : ∀ j r, ContinuousOn (fun x ↦ gain x j r) (dSimplexProd d m) := fun j r ↦
    continuousOn_const.sup (((continuousOn_finsetSum _ fun s _ ↦ hcont j s).div_const _).sub
      (hcont j r))
  have hstep_cont : ContinuousOn step (dSimplexProd d m) :=
    continuousOn_pi.mpr fun j ↦ continuousOn_pi.mpr fun r ↦
      (((continuous_apply r).comp (continuous_apply j)).continuousOn.add (hgain_cont j r)).div
        (continuousOn_const.add (continuousOn_finsetSum _ fun s _ ↦ hgain_cont j s))
        fun x _ ↦ (hden_pos x j).ne'
  have hstep_maps : Set.MapsTo step (dSimplexProd d m) (dSimplexProd d m) := fun x hx j _ ↦ by
    obtain ⟨hx_nn, hx_sum⟩ := mem_kkmSimplex_iff.mp (hx j trivial); rw [mem_kkmSimplex_iff]
    refine ⟨fun r ↦ div_nonneg (add_nonneg (hx_nn r) (hgain_nn x j r)) (hden_pos x j).le, ?_⟩
    simp only [step, ← Finset.sum_div, Finset.sum_add_distrib, hx_sum]
    exact div_self (hden_pos x j).ne'
  obtain ⟨xStar, hxStar, hfix⟩ := TauCeti.brouwerFixedPoint_compactConvex_continuousOn
    (isCompact_dSimplexProd d m) (convex_dSimplexProd d m) (dSimplexProd_nonempty d m)
    hstep_cont hstep_maps
  refine ⟨xStar, hxStar, fun j r ↦ ?_⟩; set G : ℝ := ∑ s, gain xStar j s
  have hfix_jr : ∀ s, gain xStar j s = xStar j s * G := fun s ↦ by
    have h2 := (div_eq_iff (hden_pos xStar j).ne').mp (congrFun (congrFun hfix.eq j) s); linarith
  have hsum_diff : ∑ s, (avg xStar j - W xStar j s) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    dsimp only [avg]; rw [mul_div_cancel₀ _ hm1_pos.ne', sub_self]
  have hG_zero : G = 0 := by
    by_contra hG_ne
    have hG_pos : 0 < G := lt_of_le_of_ne (Finset.sum_nonneg fun s _ ↦ hgain_nn xStar j s)
      (Ne.symm hG_ne)
    obtain ⟨s₀, -, hs₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hG_ne
    have havg_pos : 0 < avg xStar j := lt_of_le_of_lt (hnn xStar hxStar j s₀) (by
      by_contra! hle; exact hs₀ (max_eq_left (sub_nonpos.mpr hle)))
    have hx_nn := (mem_kkmSimplex_iff.mp (hxStar j trivial)).1
    have hall_pos : ∀ s, 0 < avg xStar j - W xStar j s := fun s ↦ by
      rcases (hx_nn s).eq_or_lt with hx0 | hx_pos
      · simp [hsupp xStar hxStar j s hx0.symm, havg_pos]
      · by_contra! hle
        linarith [mul_pos hx_pos hG_pos, hfix_jr s, show gain xStar j s = 0 from
          max_eq_left (by linarith)]
    linarith [Finset.sum_pos (fun s _ ↦ hall_pos s) Finset.univ_nonempty]
  have hall_le : ∀ s, avg xStar j ≤ W xStar j s := fun s ↦ by
    linarith [max_eq_left_iff.mp (show gain xStar j s = 0 by rw [hfix_jr s, hG_zero, mul_zero])]
  have hsum_rev : ∑ s, (W xStar j s - avg xStar j) = 0 := by
    rw [Finset.sum_sub_distrib] at hsum_diff ⊢; linarith
  rw [sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    fun s _ ↦ sub_nonneg.mpr (hall_le s)).mp hsum_rev r (Finset.mem_univ r))]
  exact div_le_div_of_nonneg_right (hsum xStar hxStar j) hm1_pos.le

private lemma exists_pos_rawSlotWeight_of_not_pierced {d m : ℕ}
    {ℱ : Finset (Set (Fin d × ℝ))} (hdint : ∀ S ∈ ℱ, IsSeparatedDInterval d S)
    (hsub : ∀ S ∈ ℱ, S ⊆ Set.univ ×ˢ Set.Ioo (0 : ℝ) 1)
    (hno_pierce : ∀ C : Finset (Fin d × ℝ), C.card ≤ d * m → ∃ F ∈ ℱ, F ∩ (C : Set _) = ∅)
    {x : Fin d → Fin (m + 1) → ℝ} (hx : x ∈ dSimplexProd d m) :
    ∃ (S : ℱ) (ρ : Fin d → Fin (m + 1)), 0 < rawSlotWeight (S, ρ) x := by
  classical
  let cutFin : Finset (Fin d × ℝ) :=
    (Finset.univ : Finset (Fin d × Fin m)).image fun q ↦ (q.1, cutPt x q.1 q.2)
  obtain ⟨S, hS_ℱ, hnot_hit⟩ := hno_pierce cutFin (Finset.card_image_le.trans (by simp))
  have hex_slot : ∀ j : Fin d, ∃ r : Fin (m + 1),
      (Prod.mk j ⁻¹' S).Nonempty → Prod.mk j ⁻¹' S ⊆ slotIoo x j r := fun j ↦ by
    by_cases hfib_ne : (Prod.mk j ⁻¹' S).Nonempty
    · obtain ⟨hle, hIcc⟩ := (hdint S hS_ℱ).fiber_eq_Icc_of_nonempty hfib_ne
      set a := sInf (Prod.mk j ⁻¹' S); set b := sSup (Prod.mk j ⁻¹' S)
      have havoid : ∀ k : Fin m, cutPt x j k ∉ Set.Icc a b := fun k hk ↦ by
        have hinter : (j, cutPt x j k) ∈ S ∩ (cutFin : Set (Fin d × ℝ)) :=
          ⟨show cutPt x j k ∈ Prod.mk j ⁻¹' S from hIcc ▸ hk,
            Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(j, k), Finset.mem_univ _, rfl⟩)⟩
        rwa [hnot_hit] at hinter
      obtain ⟨r, hr⟩ := exists_slotIoo_subset_of_disjoint_cutPt hx j
        (hsub S hS_ℱ (show a ∈ Prod.mk j ⁻¹' S from hIcc ▸ ⟨le_rfl, hle⟩)).2.1
        (hsub S hS_ℱ (show b ∈ Prod.mk j ⁻¹' S from hIcc ▸ ⟨hle, le_rfl⟩)).2.2 havoid
      exact ⟨r, fun _ ↦ hIcc.symm ▸ hr⟩
    · exact ⟨0, fun h ↦ (hfib_ne h).elim⟩
  choose ρ hρ using hex_slot
  exact ⟨⟨S, hS_ℱ⟩, ρ, (rawSlotWeight_pos_iff hdint (⟨S, hS_ℱ⟩, ρ) x).mpr hρ⟩

private lemma exists_slot_cover_of_active_weights {d p m : ℕ} (hd : 2 ≤ d)
    {ℱ : Finset (Set (Fin d × ℝ))} (hne : ∀ S ∈ ℱ, S.Nonempty) (hpq : HasPQProperty (p + 1) 2 ℱ)
    {xStar : Fin d → Fin (m + 1) → ℝ} (hxStar : xStar ∈ dSimplexProd d m)
    {Act : Finset (ℱ × (Fin d → Fin (m + 1)))}
    (hAct_slot : ∀ idx ∈ Act, ∀ j : Fin d, (Prod.mk j ⁻¹' idx.1.val).Nonempty →
      Prod.mk j ⁻¹' idx.1.val ⊆ slotIoo xStar j (idx.2 j)) :
    ∃ y : Fin d × Fin (m + 1) → ℝ, (∀ v, 0 ≤ y v) ∧
      (∀ idx ∈ Act, 1 ≤ ∑ j : Fin d,
        @ite ℝ (Prod.mk j ⁻¹' idx.1.val).Nonempty (Classical.propDecidable _)
          (y (j, idx.2 j)) 0) ∧
      ∑ v : Fin d × Fin (m + 1), y v ≤ ((d - 1) * p : ℕ) := by
  classical
  let edgeOf : ℱ × (Fin d → Fin (m + 1)) → Finset (Fin d × Fin (m + 1)) := fun idx ↦
    (Finset.univ.filter fun j : Fin d ↦ (Prod.mk j ⁻¹' idx.1.val).Nonempty).image
      fun j ↦ (j, idx.2 j)
  let E := Act.image edgeOf
  have hne_E : ∀ e ∈ E, e.Nonempty := fun e he ↦ by
    obtain ⟨idx, -, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨⟨j, t⟩, hjt⟩ := hne idx.1.val idx.1.property
    exact ⟨(j, idx.2 j), Finset.mem_image.mpr
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨t, hjt⟩⟩, rfl⟩⟩
  have hpart_E : ∀ e ∈ E, ∀ j : Fin d, (e.filter fun v ↦ v.1 = j).card ≤ 1 := fun e he j ↦ by
    obtain ⟨idx, -, rfl⟩ := Finset.mem_image.mp he
    refine Finset.card_le_one_iff.mpr fun {v₁ v₂} hv₁ hv₂ ↦ ?_
    obtain ⟨hv₁e, hv₁j⟩ := Finset.mem_filter.mp hv₁
    obtain ⟨hv₂e, hv₂j⟩ := Finset.mem_filter.mp hv₂
    obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp hv₁e; obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp hv₂e
    dsimp only at hv₁j hv₂j; rw [hv₁j, hv₂j]
  have hmatch_E :
      ∀ M ⊆ E, (M : Set (Finset (Fin d × Fin (m + 1)))).Pairwise Disjoint → M.card ≤ p := by
    intro M hM_sub hM_disj
    choose lift hlift_act hlift_eq using fun e : M ↦ Finset.mem_image.mp (hM_sub e.property)
    let setOfEdge : M → Set (Fin d × ℝ) := fun e ↦ (lift e).1.val
    have hdisj_sets : ∀ {e₁ e₂ : M}, e₁ ≠ e₂ → Disjoint (setOfEdge e₁) (setOfEdge e₂) :=
      fun {e₁ e₂} he₁₂ ↦ Set.disjoint_left.mpr fun ⟨j, t⟩ ht₁ ht₂ ↦ by
        have hfib₁ : (Prod.mk j ⁻¹' (lift e₁).1.val).Nonempty := ⟨t, ht₁⟩
        have hfib₂ : (Prod.mk j ⁻¹' (lift e₂).1.val).Nonempty := ⟨t, ht₂⟩
        have hr_eq : (lift e₁).2 j = (lift e₂).2 j := by
          by_contra hr_ne
          exact Set.disjoint_left.mp (disjoint_slotIoo hxStar j hr_ne)
            (hAct_slot (lift e₁) (hlift_act e₁) j hfib₁ ht₁)
            (hAct_slot (lift e₂) (hlift_act e₂) j hfib₂ ht₂)
        have hmem₁ : (j, (lift e₁).2 j) ∈ e₁.val := hlift_eq e₁ ▸
          Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hfib₁⟩, rfl⟩
        have hmem₂ : (j, (lift e₁).2 j) ∈ e₂.val := hr_eq ▸ hlift_eq e₂ ▸
          Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hfib₂⟩, rfl⟩
        exact Finset.disjoint_left.mp
          (hM_disj e₁.property e₂.property (Subtype.coe_ne_coe.mpr he₁₂)) hmem₁ hmem₂
    have hinj_set : Function.Injective setOfEdge := fun e₁ e₂ hEq ↦ by
      by_contra he₁₂; have hd := hdisj_sets he₁₂; rw [hEq] at hd
      exact (hne (setOfEdge e₂) (lift e₂).1.property).ne_empty (disjoint_self.mp hd)
    let ℳ : Finset (Set (Fin d × ℝ)) := Finset.univ.image setOfEdge
    have hℳ_sub : ℳ ⊆ ℱ := fun S hS ↦
      let ⟨e, _, he⟩ := Finset.mem_image.mp hS
      he ▸ (lift e).1.property
    have hℳ_disj : (ℳ : Set (Set (Fin d × ℝ))).Pairwise Disjoint := fun S₁ hS₁ S₂ hS₂ hneS ↦ by
      obtain ⟨e₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hS₁)
      obtain ⟨e₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hS₂)
      exact hdisj_sets fun heq ↦ hneS (congrArg setOfEdge heq)
    have hcard_ℳ : ℳ.card = M.card := by
      rw [Finset.card_image_of_injective _ hinj_set, Finset.card_univ, Fintype.card_coe]
    exact hcard_ℳ ▸ (card_le_matchingNumber_of_pairwiseDisjoint hℳ_sub hℳ_disj).trans
      (hasPQProperty_succ_two_iff_matchingNumber_le.mp hpq)
  obtain ⟨y, hy0, hy_cov, hy_tot⟩ :=
    Hypergraph.exists_nonneg_slot_cover_of_partite hd E hne_E hpart_E hmatch_E
  refine ⟨y, hy0, fun idx hidx ↦ ?_, hy_tot⟩
  have hedge_sum : ∑ v ∈ edgeOf idx, y v = ∑ j : Fin d,
      @ite ℝ (Prod.mk j ⁻¹' idx.1.val).Nonempty (Classical.propDecidable _)
        (y (j, idx.2 j)) 0 := by
    dsimp only [edgeOf]
    rw [Finset.sum_image fun _ _ _ _ h ↦ congrArg Prod.fst h, Finset.sum_filter]
  exact hedge_sum ▸ hy_cov (edgeOf idx) (Finset.mem_image_of_mem edgeOf hidx)

private lemma piercingNumber_le_of_subset_Ioo {d p : ℕ} (hd : 2 ≤ d)
    {ℱ : Finset (Set (Fin d × ℝ))} (hdint : ∀ S ∈ ℱ, IsSeparatedDInterval d S)
    (hne : ∀ S ∈ ℱ, S.Nonempty) (hsub : ∀ S ∈ ℱ, S ⊆ Set.univ ×ˢ Set.Ioo (0 : ℝ) 1)
    (hpq : HasPQProperty (p + 1) 2 ℱ) : piercingNumber ℱ ≤ (((d ^ 2 - d) * p : ℕ) : ℕ∞) := by
  classical
  let m : ℕ := (d - 1) * p
  have hdm : d * m = (d ^ 2 - d) * p := by
    dsimp only [m]; rw [← Nat.mul_assoc, Nat.mul_sub_left_distrib, Nat.mul_one, sq]
  rw [piercingNumber_le_natCast_iff]; by_contra! hno_pierce
  let Idx := ℱ × (Fin d → Fin (m + 1))
  let Z : (Fin d → Fin (m + 1) → ℝ) → ℝ := fun x ↦ ∑ idx : Idx, rawSlotWeight idx x
  have hZ_pos : ∀ x ∈ dSimplexProd d m, 0 < Z x := fun x hx ↦
    let ⟨S, ρ, hpos⟩ := exists_pos_rawSlotWeight_of_not_pierced hdint hsub
      (fun C hC ↦ hno_pierce C (hdm ▸ hC)) hx
    lt_of_lt_of_le hpos (Finset.single_le_sum
      (fun idx _ ↦ rawSlotWeight_nonneg idx x) (Finset.mem_univ (S, ρ)))
  let φ : Idx → (Fin d → Fin (m + 1) → ℝ) → ℝ := fun idx x ↦ rawSlotWeight idx x / Z x
  let W : (Fin d → Fin (m + 1) → ℝ) → Fin d → Fin (m + 1) → ℝ := fun x j r ↦
    ∑ idx : Idx, if (Prod.mk j ⁻¹' idx.1.val).Nonempty ∧ idx.2 j = r then φ idx x else 0
  have hφ_nn : ∀ idx, ∀ x ∈ dSimplexProd d m, 0 ≤ φ idx x := fun idx x hx ↦
    div_nonneg (rawSlotWeight_nonneg idx x) (hZ_pos x hx).le
  have hφ_sum : ∀ x ∈ dSimplexProd d m, ∑ idx : Idx, φ idx x = 1 := fun x hx ↦ by
    simp only [φ, ← Finset.sum_div]; exact div_self (hZ_pos x hx).ne'
  have hφ_pos_iff : ∀ idx, ∀ x ∈ dSimplexProd d m, 0 < φ idx x ↔
      ∀ j : Fin d, (Prod.mk j ⁻¹' idx.1.val).Nonempty →
        Prod.mk j ⁻¹' idx.1.val ⊆ slotIoo x j (idx.2 j) := fun idx x hx ↦ by
    rw [div_pos_iff_of_pos_right (hZ_pos x hx), rawSlotWeight_pos_iff hdint idx x]
  have hZ_cont : Continuous Z := continuous_finsetSum _ fun idx _ ↦ continuous_rawSlotWeight idx
  have hφ_cont : ∀ idx, ContinuousOn (φ idx) (dSimplexProd d m) := fun idx ↦
    (continuous_rawSlotWeight idx).continuousOn.div hZ_cont.continuousOn
      fun x hx ↦ (hZ_pos x hx).ne'
  have hW_cont : ∀ j r, ContinuousOn (fun x ↦ W x j r) (dSimplexProd d m) := fun j r ↦
    continuousOn_finsetSum _ fun idx _ ↦ by split_ifs; exacts [hφ_cont idx, continuousOn_const]
  have hW_nn : ∀ x ∈ dSimplexProd d m, ∀ j r, 0 ≤ W x j r := fun x hx _ _ ↦
    Finset.sum_nonneg fun idx _ ↦ by split_ifs; exacts [hφ_nn idx x hx, le_rfl]
  have hW_sum : ∀ x ∈ dSimplexProd d m, ∀ j, ∑ r : Fin (m + 1), W x j r ≤ 1 := fun x hx j ↦ by
    dsimp only [W]; rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun idx _ ↦ ?_).trans_eq (hφ_sum x hx)
    by_cases hfib : (Prod.mk j ⁻¹' idx.1.val).Nonempty <;> simp [hfib, hφ_nn idx x hx]
  have hW_supp : ∀ x ∈ dSimplexProd d m, ∀ j r, x j r = 0 → W x j r = 0 := fun x hx j r hx0 ↦
    Finset.sum_eq_zero fun idx _ ↦ by
      split_ifs with hcond
      · obtain ⟨hfib_ne, hr_eq⟩ := hcond; by_contra hφ_ne
        have hsub_slot := (hφ_pos_iff idx x hx).mp
          (lt_of_le_of_ne (hφ_nn idx x hx) (Ne.symm hφ_ne)) j hfib_ne
        rw [hr_eq, slotIoo_eq_empty_of_eq_zero hx0, Set.subset_empty_iff] at hsub_slot
        exact hfib_ne.ne_empty hsub_slot
      · rfl
  obtain ⟨xStar, hxStar, hW_le⟩ := exists_equalized_slot_point hW_cont hW_nn hW_sum hW_supp
  let Act : Finset Idx := Finset.univ.filter fun idx : Idx ↦ 0 < φ idx xStar
  obtain ⟨y, hy0, hy_cov, hy_tot⟩ := exists_slot_cover_of_active_weights hd hne hpq hxStar
    fun idx hidx ↦ (hφ_pos_iff idx xStar hxStar).mp (Finset.mem_filter.mp hidx).2
  let rowSum : Idx → ℝ := fun idx ↦ ∑ j : Fin d,
    @ite ℝ (Prod.mk j ⁻¹' idx.1.val).Nonempty (Classical.propDecidable _) (y (j, idx.2 j)) 0
  have hAct_sum1 : ∑ idx ∈ Act, φ idx xStar = 1 := by
    rw [← hφ_sum xStar hxStar, ← Finset.sum_subset (Finset.subset_univ Act)]
    exact fun idx _ hnot ↦ le_antisymm (not_lt.mp fun hp_pos ↦
      hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hp_pos⟩)) (hφ_nn idx xStar hxStar)
  have hone_le : (1 : ℝ) ≤ ∑ idx : Idx, φ idx xStar * rowSum idx :=
    hAct_sum1.symm.trans_le ((Finset.sum_le_sum fun idx hidx ↦ le_mul_of_one_le_right
      (hφ_nn idx xStar hxStar) (hy_cov idx hidx)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Act) fun idx _ _ ↦
        mul_nonneg (hφ_nn idx xStar hxStar)
          (Finset.sum_nonneg fun _ _ ↦ by split_ifs; exacts [hy0 _, le_rfl])))
  have hswap_eq : (∑ idx : Idx, φ idx xStar * rowSum idx) =
      ∑ j : Fin d, ∑ r : Fin (m + 1), y (j, r) * W xStar j r := by
    have hmul_in : ∀ idx : Idx, φ idx xStar * rowSum idx = ∑ j : Fin d, ∑ r : Fin (m + 1),
        if (Prod.mk j ⁻¹' idx.1.val).Nonempty ∧ idx.2 j = r then φ idx xStar * y (j, r) else 0 :=
      fun idx ↦ by
        dsimp only [rowSum]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hfib : (Prod.mk j ⁻¹' idx.1.val).Nonempty <;> simp [hfib, mul_comm]
    rw [Finset.sum_congr rfl fun idx _ ↦ hmul_in idx, Finset.sum_comm,
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [W]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  have hupper_lt : ∑ j : Fin d, ∑ r : Fin (m + 1), y (j, r) * W xStar j r < 1 := calc
    ∑ j : Fin d, ∑ r : Fin (m + 1), y (j, r) * W xStar j r
      ≤ ∑ j : Fin d, ∑ r : Fin (m + 1), y (j, r) * (1 / (m + 1 : ℝ)) :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun r _ ↦
          mul_le_mul_of_nonneg_left (hW_le j r) (hy0 (j, r))
    _ = (∑ v : Fin d × Fin (m + 1), y v) * (1 / (m + 1 : ℝ)) := by
        simp_rw [← Finset.sum_mul]; rw [← Fintype.sum_prod_type (f := y)]
    _ ≤ (m : ℝ) * (1 / (m + 1 : ℝ)) := mul_le_mul_of_nonneg_right hy_tot (by positivity)
    _ = (m : ℝ) / (m + 1 : ℝ) := mul_one_div _ _
    _ < 1 := (div_lt_one (by positivity : (0 : ℝ) < (m + 1 : ℝ))).mpr (by linarith)
  linarith

/-- **Tardos–Kaiser Transversal Theorem for Separated `d`-Intervals.** For `2 ≤ d` and `p : ℕ`,
every finite family `ℱ` of nonempty separated `d`-intervals on `Fin d × ℝ` satisfying the
`(p + 1, 2)` property has extended piercing number at most `(d^2 - d) * p`. -/
theorem piercingNumber_le_of_isSeparatedDInterval {d p : ℕ} (hd : 2 ≤ d)
    {ℱ : Finset (Set (Fin d × ℝ))} (hdint : ∀ S ∈ ℱ, IsSeparatedDInterval d S)
    (hne : ∀ S ∈ ℱ, S.Nonempty) (hpq : HasPQProperty (p + 1) 2 ℱ) :
    piercingNumber ℱ ≤ (((d ^ 2 - d) * p : ℕ) : ℕ∞) := by
  obtain ⟨ℱ', hdint', hsub', hne_iff, hpq_iff, hτ_eq⟩ :=
    exists_isSeparatedDInterval_subset_Ioo hdint
  exact hτ_eq ▸ piercingNumber_le_of_subset_Ioo hd hdint' (hne_iff.mpr hne) hsub'
    ((hpq_iff (p + 1) 2).mpr hpq)

/-- Natural-valued Tardos–Kaiser transversal bound for nonempty separated `d`-intervals
(`2 ≤ d`). -/
theorem natPiercingNumber_le_of_isSeparatedDInterval {d p : ℕ} (hd : 2 ≤ d)
    {ℱ : Finset (Set (Fin d × ℝ))} (hdint : ∀ S ∈ ℱ, IsSeparatedDInterval d S)
    (hne : ∀ S ∈ ℱ, S.Nonempty) (hpq : HasPQProperty (p + 1) 2 ℱ) :
    natPiercingNumber ℱ ≤ (d ^ 2 - d) * p := by
  rw [← Nat.cast_le (α := ℕ∞), coe_natPiercingNumber fun h0 ↦ Set.not_nonempty_empty (hne ∅ h0)]
  exact piercingNumber_le_of_isSeparatedDInterval hd hdint hne hpq

end TardosKaiserTransversal

/-! ### 4. Boundary counterexample and sharpness for separated $2$-intervals -/

section SharpnessWitnesses

/-- The singleton empty-set family `{∅}` on `Fin d × ℝ` consists of a separated `d`-interval and
satisfies the `(p + 1, 2)` property whenever `1 ≤ p`, yet `piercingNumber {∅} = ⊤`. -/
theorem piercingNumber_singleton_empty_dInterval (d : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    IsSeparatedDInterval d (∅ : Set (Fin d × ℝ)) ∧
      HasPQProperty (p + 1) 2 ({∅} : Finset (Set (Fin d × ℝ))) ∧
      piercingNumber ({∅} : Finset (Set (Fin d × ℝ))) = ⊤ :=
  ⟨isSeparatedDInterval_empty d, hasPQProperty_of_card_lt (by rw [Finset.card_singleton]; omega),
    piercingNumber_eq_top_iff.mpr (Finset.mem_singleton_self ∅)⟩

/-- First witness separated `2`-interval `({0} ×ˢ [0, 1]) ∪ ({1} ×ˢ [0, 1])`. -/
def twoIntervalWitnessOne : Set (Fin 2 × ℝ) :=
  ({(0 : Fin 2)} ×ˢ Set.Icc (0 : ℝ) 1) ∪ ({(1 : Fin 2)} ×ˢ Set.Icc (0 : ℝ) 1)

theorem twoIntervalWitnessOne_def : twoIntervalWitnessOne =
    ({(0 : Fin 2)} ×ˢ Set.Icc (0 : ℝ) 1) ∪ ({(1 : Fin 2)} ×ˢ Set.Icc (0 : ℝ) 1) := by rfl

/-- Second witness separated `2`-interval `({0} ×ˢ [0, 1]) ∪ ({1} ×ˢ [2, 3])`. -/
def twoIntervalWitnessTwo : Set (Fin 2 × ℝ) :=
  ({(0 : Fin 2)} ×ˢ Set.Icc (0 : ℝ) 1) ∪ ({(1 : Fin 2)} ×ˢ Set.Icc (2 : ℝ) 3)

theorem twoIntervalWitnessTwo_def : twoIntervalWitnessTwo =
    ({(0 : Fin 2)} ×ˢ Set.Icc (0 : ℝ) 1) ∪ ({(1 : Fin 2)} ×ˢ Set.Icc (2 : ℝ) 3) := by rfl

/-- Third witness separated `2`-interval `({0} ×ˢ [2, 3]) ∪ ({1} ×ˢ [0, 3])`. -/
def twoIntervalWitnessThree : Set (Fin 2 × ℝ) :=
  ({(0 : Fin 2)} ×ˢ Set.Icc (2 : ℝ) 3) ∪ ({(1 : Fin 2)} ×ˢ Set.Icc (0 : ℝ) 3)

theorem twoIntervalWitnessThree_def : twoIntervalWitnessThree =
    ({(0 : Fin 2)} ×ˢ Set.Icc (2 : ℝ) 3) ∪ ({(1 : Fin 2)} ×ˢ Set.Icc (0 : ℝ) 3) := by rfl

/-- Three-member separated `2`-interval family `{S₁, S₂, S₃}` witnessing sharpness of the
Tardos–Kaiser bound `(2^2 - 2) * 1 = 2` at `d = 2, p = 1`. -/
noncomputable def twoIntervalWitnessFamily : Finset (Set (Fin 2 × ℝ)) := by
  classical exact {twoIntervalWitnessOne, twoIntervalWitnessTwo, twoIntervalWitnessThree}

theorem twoIntervalWitnessFamily_def [DecidableEq (Set (Fin 2 × ℝ))] : twoIntervalWitnessFamily =
    {twoIntervalWitnessOne, twoIntervalWitnessTwo, twoIntervalWitnessThree} := by
  classical ext S; simp [twoIntervalWitnessFamily]

@[simp, grind =] theorem mem_twoIntervalWitnessFamily_iff {S : Set (Fin 2 × ℝ)} :
    S ∈ twoIntervalWitnessFamily ↔
      S = twoIntervalWitnessOne ∨ S = twoIntervalWitnessTwo ∨ S = twoIntervalWitnessThree := by
  classical simp [twoIntervalWitnessFamily]

private lemma isSeparatedDInterval_union_two (I₀ I₁ : Set ℝ)
    (h₀ : IsCompact I₀ ∧ Convex ℝ I₀) (h₁ : IsCompact I₁ ∧ Convex ℝ I₁) :
    IsSeparatedDInterval 2 (({(0 : Fin 2)} ×ˢ I₀) ∪ ({(1 : Fin 2)} ×ˢ I₁)) := fun j ↦ by
  fin_cases j
  · simpa [show Prod.mk (0 : Fin 2) ⁻¹' (({0} ×ˢ I₀) ∪ ({1} ×ˢ I₁)) = I₀ by ext; simp] using h₀
  · simpa [show Prod.mk (1 : Fin 2) ⁻¹' (({0} ×ˢ I₀) ∪ ({1} ×ˢ I₁)) = I₁ by ext; simp] using h₁

/-- Sharpness of Tardos–Kaiser at `d = 2, p = 1`: `twoIntervalWitnessFamily` consists of nonempty
separated `2`-intervals, satisfies the `(2, 2)` property (`matchingNumber = 1`), and has exact
piercing number `2 = (2^2 - 2) * 1`. -/
theorem piercingNumber_twoIntervalWitnessFamily :
    (∀ S ∈ twoIntervalWitnessFamily, IsSeparatedDInterval 2 S) ∧
      (∀ S ∈ twoIntervalWitnessFamily, S.Nonempty) ∧
      HasPQProperty 2 2 twoIntervalWitnessFamily ∧
      matchingNumber twoIntervalWitnessFamily = 1 ∧
      piercingNumber twoIntervalWitnessFamily = 2 ∧
      natPiercingNumber twoIntervalWitnessFamily = 2 := by
  classical
  have hdint : ∀ S ∈ twoIntervalWitnessFamily, IsSeparatedDInterval 2 S := fun S hS ↦ by
    rcases mem_twoIntervalWitnessFamily_iff.mp hS with rfl | rfl | rfl
    exacts [isSeparatedDInterval_union_two _ _ ⟨isCompact_Icc, convex_Icc 0 1⟩
        ⟨isCompact_Icc, convex_Icc 0 1⟩,
      isSeparatedDInterval_union_two _ _ ⟨isCompact_Icc, convex_Icc 0 1⟩
        ⟨isCompact_Icc, convex_Icc 2 3⟩,
      isSeparatedDInterval_union_two _ _ ⟨isCompact_Icc, convex_Icc 2 3⟩
        ⟨isCompact_Icc, convex_Icc 0 3⟩]
  have h10 : ((0 : Fin 2), (0 : ℝ)) ∈ twoIntervalWitnessOne := Or.inl ⟨rfl, by norm_num⟩
  have h20 : ((0 : Fin 2), (0 : ℝ)) ∈ twoIntervalWitnessTwo := Or.inl ⟨rfl, by norm_num⟩
  have h30 : ((0 : Fin 2), (2 : ℝ)) ∈ twoIntervalWitnessThree := Or.inl ⟨rfl, by norm_num⟩
  have hne : ∀ S ∈ twoIntervalWitnessFamily, S.Nonempty := fun S hS ↦ by
    rcases mem_twoIntervalWitnessFamily_iff.mp hS with rfl | rfl | rfl
    exacts [⟨_, h10⟩, ⟨_, h20⟩, ⟨_, h30⟩]
  have hinter : ∀ A ∈ twoIntervalWitnessFamily, ∀ B ∈ twoIntervalWitnessFamily,
      (A ∩ B).Nonempty := fun A hA B hB ↦ by
    have h13 : (twoIntervalWitnessOne ∩ twoIntervalWitnessThree).Nonempty :=
      ⟨(1, 0), Or.inr ⟨rfl, by norm_num⟩, Or.inr ⟨rfl, by norm_num⟩⟩
    have h23 : (twoIntervalWitnessTwo ∩ twoIntervalWitnessThree).Nonempty :=
      ⟨(1, 2), Or.inr ⟨rfl, by norm_num⟩, Or.inr ⟨rfl, by norm_num⟩⟩
    rcases mem_twoIntervalWitnessFamily_iff.mp hA with rfl | rfl | rfl <;>
      rcases mem_twoIntervalWitnessFamily_iff.mp hB with rfl | rfl | rfl
    exacts [⟨_, h10, h10⟩, ⟨_, h10, h20⟩, h13, ⟨_, h20, h10⟩, ⟨_, h20, h20⟩, h23,
      Set.inter_comm _ _ ▸ h13, Set.inter_comm _ _ ▸ h23, ⟨_, h30, h30⟩]
  have hν_le1 : matchingNumber twoIntervalWitnessFamily ≤ 1 :=
    matchingNumber_le_iff.mpr fun ℳ hℳ hdisj ↦ Finset.card_le_one_iff.mpr fun {A B} hA hB ↦ by
      by_contra hAB; exact Set.not_disjoint_iff_nonempty_inter.mpr
        (hinter A (hℳ hA) B (hℳ hB)) (hdisj hA hB hAB)
  have hν_ge1 : 1 ≤ matchingNumber twoIntervalWitnessFamily := by
    simpa using card_le_matchingNumber_of_pairwiseDisjoint
      (Finset.singleton_subset_iff.mpr (mem_twoIntervalWitnessFamily_iff.mpr (Or.inl rfl)))
      (by simp)
  have hpq : HasPQProperty 2 2 twoIntervalWitnessFamily :=
    hasPQProperty_succ_two_iff_matchingNumber_le.mpr hν_le1
  have hτ_le2 : piercingNumber twoIntervalWitnessFamily ≤ (2 : ℕ) := by
    simpa using piercingNumber_le_of_isSeparatedDInterval (by decide : 2 ≤ 2) hdint hne hpq
  have hτ_not1 : ¬ piercingNumber twoIntervalWitnessFamily ≤ (1 : ℕ) := by
    rw [piercingNumber_le_natCast_iff]; rintro ⟨C, hcard, hhit⟩
    obtain ⟨⟨j, t⟩, hq₁S, hq₁C⟩ := hhit _ (mem_twoIntervalWitnessFamily_iff.mpr (Or.inl rfl))
    obtain ⟨q₂, hq₂S, hq₂C⟩ := hhit _ (mem_twoIntervalWitnessFamily_iff.mpr (Or.inr (Or.inl rfl)))
    obtain ⟨q₃, hq₃S, hq₃C⟩ := hhit _ (mem_twoIntervalWitnessFamily_iff.mpr (Or.inr (Or.inr rfl)))
    have hsub := Finset.card_le_one.mp hcard
    have ht₂ := (hsub _ (Finset.mem_coe.mp hq₁C) _ (Finset.mem_coe.mp hq₂C)) ▸ hq₂S
    have ht₃ := (hsub _ (Finset.mem_coe.mp hq₁C) _ (Finset.mem_coe.mp hq₃C)) ▸ hq₃S
    fin_cases j
    · linarith [(by simpa [twoIntervalWitnessOne] using hq₁S : t ∈ Set.Icc (0 : ℝ) 1).2,
        (by simpa [twoIntervalWitnessThree] using ht₃ : t ∈ Set.Icc (2 : ℝ) 3).1]
    · linarith [(by simpa [twoIntervalWitnessOne] using hq₁S : t ∈ Set.Icc (0 : ℝ) 1).2,
        (by simpa [twoIntervalWitnessTwo] using ht₂ : t ∈ Set.Icc (2 : ℝ) 3).1]
  have hτ_eq2 : piercingNumber twoIntervalWitnessFamily = 2 := by
    apply le_antisymm hτ_le2; by_contra! hlt
    rw [← coe_natPiercingNumber fun h0 ↦ Set.not_nonempty_empty (hne ∅ h0)] at hlt hτ_not1
    exact hτ_not1 (by exact_mod_cast Nat.le_of_lt_succ (by exact_mod_cast hlt))
  exact ⟨hdint, hne, hpq, le_antisymm hν_le1 hν_ge1, hτ_eq2,
    by rw [natPiercingNumber_def, hτ_eq2]; rfl⟩
end SharpnessWitnesses
end SetFamily
