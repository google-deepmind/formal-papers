module

public import PaperLib.MeasureTheory.Measure.MeasureAlgebra
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Countable Exhaustion, Fréchet–Nikodym Metric Algebra, and Separability of Measure Algebras

This module extends `PaperLib.MeasureTheory.Measure.MeasureAlgebra` with four foundational
theories for measure algebras `MeasureTheory.MeasureAlgebra μ`:

1. **Countable chain exhaustion & Dedekind completeness**: under the countable chain condition
   (`MeasureAlgebra.HasCountableChainCondition μ`), every subset `S ⊆ MeasureAlgebra μ` admits a
   countable subset with the same least upper bound (and dually for greatest lower bounds), and
   every nonempty subset admits a monotone sequence of finite suprema exhausting its supremum. For
   finite measures, the measure of any supremum equals the supremum of the measures of its finite
   sub-suprema, and `MeasureAlgebra.completeBooleanAlgebraOfIsFiniteMeasure` packages the induced
   `CompleteBooleanAlgebra` structure.
2. **Fréchet–Nikodym metric continuity and intrinsic completeness**: for finite measures `μ`,
   complementation and symmetric-difference translation are isometries of `MeasureAlgebra μ`, the
   Boolean operations `⊔`, `⊓`, `\`, `∆` are 1-Lipschitz in each argument (hence jointly
   continuous), the valuation `a ↦ a.measure.toReal` is 1-Lipschitz, monotone/antitone sequences
   converge in metric to `cSup`/`cInf`, and every sequence with summable successive distances
   converges to its Boolean `limSup`.
3. **Separability characterization**: for finite measures `μ`, metric separability of
   `MeasureAlgebra μ` is equivalent to `MeasureTheory.IsSeparable μ`, to the existence of a
   countably generated sub-`σ`-algebra agreeing with the ambient `σ`-algebra up to `μ`-null sets,
   and to separability of `Lp ℝ p μ` for any `1 ≤ p < ∞`.
4. **Non-vacuity and separation witnesses**: Lebesgue measure on `[0, 1]` yields a nontrivial
   complete CCC separable finite measure algebra, while the fair Bernoulli product measure on
   `ℝ → Bool` yields a probability measure whose measure algebra is complete and CCC yet
   non-separable.

## Main declarations

- `MeasureTheory.MeasureAlgebra.exists_countable_subset_isLUB`,
  `MeasureTheory.MeasureAlgebra.exists_countable_subset_isGLB`,
  `MeasureTheory.MeasureAlgebra.exists_monotone_finset_sup_isLUB`,
  `MeasureTheory.MeasureAlgebra.completeBooleanAlgebraOfIsFiniteMeasure`,
  `MeasureTheory.MeasureAlgebra.measure_isLUB_eq_iSup_finset`:
  countable chain exhaustion and Dedekind completeness for CCC and finite measure algebras.
- `MeasureTheory.MeasureAlgebra.dist_bot_right`,
  `MeasureTheory.MeasureAlgebra.dist_compl_compl`,
  `MeasureTheory.MeasureAlgebra.isometry_compl`,
  `MeasureTheory.MeasureAlgebra.dist_symmDiff_right`,
  `MeasureTheory.MeasureAlgebra.isometry_symmDiff_right`,
  `MeasureTheory.MeasureAlgebra.dist_sup_le`,
  `MeasureTheory.MeasureAlgebra.dist_inf_le`,
  `MeasureTheory.MeasureAlgebra.dist_sdiff_le`,
  `MeasureTheory.MeasureAlgebra.dist_symmDiff_le`,
  `MeasureTheory.MeasureAlgebra.abs_measure_toReal_sub_le_dist`,
  `MeasureTheory.MeasureAlgebra.continuous_compl`,
  `MeasureTheory.MeasureAlgebra.continuous_sup`,
  `MeasureTheory.MeasureAlgebra.continuous_inf`,
  `MeasureTheory.MeasureAlgebra.continuous_sdiff`,
  `MeasureTheory.MeasureAlgebra.continuous_symmDiff`,
  `MeasureTheory.MeasureAlgebra.continuous_measure_toReal`,
  `MeasureTheory.MeasureAlgebra.tendsto_cSup_of_monotone`,
  `MeasureTheory.MeasureAlgebra.tendsto_measure_cSup_of_monotone`,
  `MeasureTheory.MeasureAlgebra.tendsto_cInf_of_antitone`,
  `MeasureTheory.MeasureAlgebra.tendsto_measure_cInf_of_antitone`,
  `MeasureTheory.MeasureAlgebra.tendsto_limSup_of_summable_dist`:
  Fréchet–Nikodym metric laws, topological Boolean algebra continuity, monotone convergence, and
  intrinsic `limSup` completeness.
- `MeasureTheory.MeasureAlgebra.separableSpace_iff_isSeparable`,
  `MeasureTheory.MeasureAlgebra.separableSpace_of_countablyGenerated`,
  `MeasureTheory.MeasureAlgebra.separableSpace_iff_exists_countablyGenerated`,
  `MeasureTheory.MeasureAlgebra.separableSpace_iff_separableSpace_Lp`:
  separability characterizations for finite measure algebras.
- `MeasureTheory.MeasureAlgebra.exists_separable_nontrivial_complete_finite`,
  `MeasureTheory.MeasureAlgebra.exists_nonSeparable_probabilityMeasure`:
  positive and separation witnesses.

## References

* Pietro Ursino, *Comparing the Automorphism Group of the Measure Algebra with Some Groups
  Related to the Infinite Permutation Group of the Natural Numbers*, arXiv:math/0312472 (2003)
  (source licensed under CC BY 4.0).
-/

public section

open Set Filter Function Topology TopologicalSpace
open scoped ENNReal NNReal symmDiff Topology

namespace MeasureTheory

namespace MeasureAlgebra

/-! ### 1. Countable Chain Exhaustion and Dedekind Completeness -/

section CountableExhaustion

variable {X : Type*} [MeasurableSpace X]

private lemma exists_maximal_pairwise_disjoint_aux {μ : Measure X}
    (Q : MeasureAlgebra μ → Prop) :
    ∃ 𝒟 : Set (MeasureAlgebra μ),
      ((∀ d ∈ 𝒟, Q d) ∧ 𝒟.Pairwise Disjoint) ∧
      ∀ ⦃ℰ⦄, ((∀ d ∈ ℰ, Q d) ∧ ℰ.Pairwise Disjoint) → 𝒟 ⊆ ℰ → ℰ ⊆ 𝒟 := by
  refine zorn_subset {𝒟 | (∀ d ∈ 𝒟, Q d) ∧ 𝒟.Pairwise Disjoint} fun c hc hch ↦
    ⟨⋃₀ c, ⟨fun d ⟨D, hDc, hdD⟩ ↦ (hc hDc).1 d hdD, ?_⟩, fun _ ↦ subset_sUnion_of_mem⟩
  rintro d₁ ⟨D₁, hD₁c, hd₁⟩ d₂ ⟨D₂, hD₂c, hd₂⟩ hne
  exact (hch.total hD₁c hD₂c).elim (fun h12 ↦ (hc hD₂c).2 (h12 hd₁) hd₂ hne)
    fun h21 ↦ (hc hD₁c).2 hd₁ (h21 hd₂) hne

/-- Under the countable chain condition, every subset `S` of `MeasureAlgebra μ` admits a countable
subset `C ⊆ S` sharing the exact same least upper bound as `S`. -/
theorem exists_countable_subset_isLUB {μ : Measure X} [HasCountableChainCondition μ]
    (S : Set (MeasureAlgebra μ)) :
    ∃ C ⊆ S, C.Countable ∧ ∃ u : MeasureAlgebra μ, IsLUB C u ∧ IsLUB S u := by
  classical
  obtain ⟨𝒟, h𝒟_mem, h𝒟_max⟩ :=
    exists_maximal_pairwise_disjoint_aux (μ := μ) fun d ↦ d ≠ ⊥ ∧ ∃ s ∈ S, d ≤ s
  have h𝒟_cnt : 𝒟.Countable :=
    HasCountableChainCondition.countable_of_pairwise_disjoint
      (fun d hd ↦ (h𝒟_mem.1 d hd).1) h𝒟_mem.2
  have : Countable 𝒟 := h𝒟_cnt.to_subtype
  let chooseS : 𝒟 → MeasureAlgebra μ := fun x ↦ Classical.choose (h𝒟_mem.1 x.val x.property).2
  have hchooseS_mem : ∀ x : 𝒟, chooseS x ∈ S := fun x ↦
    (Classical.choose_spec (h𝒟_mem.1 x.val x.property).2).1
  have hchooseS_le : ∀ x : 𝒟, x.val ≤ chooseS x := fun x ↦
    (Classical.choose_spec (h𝒟_mem.1 x.val x.property).2).2
  let C : Set (MeasureAlgebra μ) := Set.range chooseS
  have hCS : C ⊆ S := by rintro _ ⟨x, rfl⟩; exact hchooseS_mem x
  have hC_cnt : C.Countable := Set.countable_range chooseS
  let u : MeasureAlgebra μ := MeasureAlgebra.cSup (fun x : 𝒟 ↦ x.val)
  have hu_S : IsLUB S u := by
    refine ⟨fun s hs ↦ ?_, fun b hb ↦ MeasureAlgebra.cSup_le_iff.mpr fun x ↦
      (hchooseS_le x).trans (hb (hchooseS_mem x))⟩
    by_contra hnotle
    have hdiff_ne : s \ u ≠ ⊥ := sdiff_eq_bot_iff.not.mpr hnotle
    have hdisj : ∀ d ∈ 𝒟, Disjoint (s \ u) d := fun d hd ↦
      disjoint_sdiff_self_left.mono_right (MeasureAlgebra.le_cSup (fun x : 𝒟 ↦ x.val) ⟨d, hd⟩)
    have hins : (∀ x ∈ insert (s \ u) 𝒟, x ≠ ⊥ ∧ ∃ t ∈ S, x ≤ t) ∧
        (insert (s \ u) 𝒟).Pairwise Disjoint :=
      ⟨fun x hx ↦ (mem_insert_iff.mp hx).elim (fun h ↦ h ▸ ⟨hdiff_ne, s, hs, sdiff_le⟩)
        (h𝒟_mem.1 x), h𝒟_mem.2.insert fun d hd _ ↦ ⟨hdisj d hd, (hdisj d hd).symm⟩⟩
    exact hdiff_ne
      ((hdisj _ (h𝒟_max hins (subset_insert _ _) (mem_insert _ _))).eq_bot_of_self)
  have hu_C : IsLUB C u :=
    ⟨fun c hc ↦ hu_S.1 (hCS hc), fun b hb ↦ MeasureAlgebra.cSup_le_iff.mpr fun x ↦
      (hchooseS_le x).trans (hb ⟨x, rfl⟩)⟩
  exact ⟨C, hCS, hC_cnt, u, hu_C, hu_S⟩

private lemma isGLB_compl_iff {B : Type*} [BooleanAlgebra B] {S : Set B} {l : B} :
    IsGLB S l ↔ IsLUB (compl '' S) lᶜ := by
  constructor
  · intro h
    refine ⟨?_, fun b hb ↦ ?_⟩
    · rintro _ ⟨x, hx, rfl⟩; exact compl_le_compl (h.1 hx)
    · exact compl_le_iff_compl_le.mp (h.2 fun x hx ↦
        compl_le_iff_compl_le.mp (hb ⟨x, hx, rfl⟩))
  · intro h
    refine ⟨fun x hx ↦ by simpa using compl_le_iff_compl_le.mpr (h.1 ⟨x, hx, rfl⟩), fun b hb ↦ ?_⟩
    simpa using le_compl_iff_le_compl.mpr (h.2 <| by
      rintro _ ⟨x, hx, rfl⟩; exact compl_le_compl (hb hx))

/-- Under the countable chain condition, every subset `S` of `MeasureAlgebra μ` admits a countable
subset `C ⊆ S` sharing the exact same greatest lower bound as `S`. -/
theorem exists_countable_subset_isGLB {μ : Measure X} [HasCountableChainCondition μ]
    (S : Set (MeasureAlgebra μ)) :
    ∃ C ⊆ S, C.Countable ∧ ∃ l : MeasureAlgebra μ, IsGLB C l ∧ IsGLB S l := by
  obtain ⟨D, hD_sub, hD_cnt, u, hu_D, hu_S⟩ := exists_countable_subset_isLUB (compl '' S)
  refine ⟨compl '' D, ?_, hD_cnt.image compl, uᶜ, ?_, ?_⟩
  · rintro _ ⟨d, hd, rfl⟩
    obtain ⟨s, hs, rfl⟩ := hD_sub hd
    simpa using hs
  · rw [isGLB_compl_iff, compl_compl]
    have himg : compl '' (compl '' D) = D := by
      ext x; simp [compl_involutive.eq_iff]
    rwa [himg]
  · rw [isGLB_compl_iff, compl_compl]; exact hu_S

/-- Under the countable chain condition, every nonempty subset `S` of `MeasureAlgebra μ` admits a
monotone sequence of finite suprema of elements of `S` whose countable supremum is the least upper
bound of `S`. -/
theorem exists_monotone_finset_sup_isLUB {μ : Measure X} [HasCountableChainCondition μ]
    {S : Set (MeasureAlgebra μ)} (hS : S.Nonempty) :
    ∃ b : ℕ → MeasureAlgebra μ, Monotone b ∧
      (∀ n, ∃ F : Finset (MeasureAlgebra μ), (F : Set (MeasureAlgebra μ)) ⊆ S ∧ b n = F.sup id) ∧
      IsLUB S (MeasureAlgebra.cSup b) := by
  classical
  obtain ⟨C, hCS, hC_cnt, u, hu_C, hu_S⟩ := exists_countable_subset_isLUB S
  obtain ⟨s₀, hs₀⟩ := hS
  let C' : Set (MeasureAlgebra μ) := insert s₀ C
  have hC'_ne : C'.Nonempty := ⟨s₀, mem_insert s₀ C⟩
  have hC'_cnt : C'.Countable := hC_cnt.insert s₀
  have hC'_sub : C' ⊆ S := insert_subset hs₀ hCS
  obtain ⟨e, he⟩ := hC'_cnt.exists_eq_range hC'_ne
  let F : ℕ → Finset (MeasureAlgebra μ) := fun n ↦ (Finset.range (n + 1)).image e
  let b : ℕ → MeasureAlgebra μ := fun n ↦ (F n).sup id
  have hb_mono : Monotone b := fun m n hmn ↦
    Finset.sup_mono (Finset.image_subset_image (Finset.range_mono (Nat.add_le_add_right hmn 1)))
  have hb_fin : ∀ n, ∃ G : Finset (MeasureAlgebra μ),
      (G : Set (MeasureAlgebra μ)) ⊆ S ∧ b n = G.sup id := fun n ↦
    ⟨F n, by
      intro x hx
      rw [Finset.mem_coe, Finset.mem_image] at hx
      obtain ⟨k, _, rfl⟩ := hx
      exact hC'_sub (he ▸ mem_range_self k), rfl⟩
  have hb_le_u : ∀ n, b n ≤ u := fun n ↦ Finset.sup_le fun x hx ↦ by
    rw [Finset.mem_image] at hx
    obtain ⟨k, _, rfl⟩ := hx
    exact hu_S.1 (hC'_sub (he ▸ mem_range_self k))
  have hcSup_eq : MeasureAlgebra.cSup b = u := by
    refine le_antisymm (MeasureAlgebra.cSup_le_iff.mpr hb_le_u) (hu_C.2 fun c hc ↦ ?_)
    have hc' : c ∈ Set.range e := he ▸ mem_insert_of_mem s₀ hc
    obtain ⟨k, rfl⟩ := hc'
    have hle_b : e k ≤ b k := Finset.le_sup (f := id)
      (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), rfl⟩)
    exact hle_b.trans (MeasureAlgebra.le_cSup b k)
  exact ⟨b, hb_mono, hb_fin, hcSup_eq ▸ hu_S⟩

/-- For any finite measure `μ`, `MeasureTheory.MeasureAlgebra μ` is a `CompleteBooleanAlgebra`
extending `MeasureAlgebra.instBooleanAlgebra μ` definitionally. -/
@[expose, instance_reducible]
noncomputable def completeBooleanAlgebraOfIsFiniteMeasure {μ : Measure X} [IsFiniteMeasure μ] :
    CompleteBooleanAlgebra (MeasureAlgebra μ) :=
  MeasureAlgebra.completeBooleanAlgebraOfSFinite

/-- For a finite measure `μ`, every element of `MeasureAlgebra μ` has finite valuation. -/
theorem measure_lt_top {μ : Measure X} [IsFiniteMeasure μ] (a : MeasureAlgebra μ) :
    a.measure < ∞ := by
  induction a using MeasureAlgebra.ind with | _ A _ =>
  rw [MeasureAlgebra.measure_mk]; exact MeasureTheory.measure_lt_top μ A

/-- For a finite measure `μ`, every element of `MeasureAlgebra μ` has `a.measure ≠ ∞`. -/
theorem measure_ne_top {μ : Measure X} [IsFiniteMeasure μ] (a : MeasureAlgebra μ) :
    a.measure ≠ ∞ :=
  (measure_lt_top a).ne

end CountableExhaustion

/-! ### 2. Fréchet–Nikodym Metric Laws, Continuity, and Monotone Convergence -/

section FrechetNikodymMetric

variable {X : Type*} [MeasurableSpace X]

/-- Distance to `⊥` in a finite measure algebra equals `a.measure.toReal`. -/
@[simp, grind =]
theorem dist_bot_right {μ : Measure X} [IsFiniteMeasure μ] (a : MeasureAlgebra μ) :
    dist a ⊥ = a.measure.toReal := by
  rw [MeasureAlgebra.dist_eq, symmDiff_bot]

/-- Distance from `⊥` in a finite measure algebra equals `a.measure.toReal`. -/
@[simp, grind =]
theorem dist_bot_left {μ : Measure X} [IsFiniteMeasure μ] (a : MeasureAlgebra μ) :
    dist ⊥ a = a.measure.toReal := by
  rw [dist_comm, dist_bot_right]

/-- Complementation is an isometry of `MeasureAlgebra μ` for finite `μ`. -/
@[simp, grind =]
theorem dist_compl_compl {μ : Measure X} [IsFiniteMeasure μ] (a b : MeasureAlgebra μ) :
    dist aᶜ bᶜ = dist a b := by
  rw [MeasureAlgebra.dist_eq, MeasureAlgebra.dist_eq, compl_symmDiff_compl]

/-- Complementation `a ↦ aᶜ` is an `Isometry` on `MeasureAlgebra μ` for finite `μ`. -/
theorem isometry_compl {μ : Measure X} [IsFiniteMeasure μ] :
    Isometry (Compl.compl : MeasureAlgebra μ → MeasureAlgebra μ) :=
  Isometry.of_dist_eq dist_compl_compl

/-- Right translation by symmetric difference `a ↦ a ∆ c` preserves `dist`. -/
@[simp, grind =]
theorem dist_symmDiff_right {μ : Measure X} [IsFiniteMeasure μ] (a b c : MeasureAlgebra μ) :
    dist (a ∆ c) (b ∆ c) = dist a b := by
  rw [MeasureAlgebra.dist_eq, MeasureAlgebra.dist_eq]
  have h : (a ∆ c) ∆ (b ∆ c) = a ∆ b := by
    calc (a ∆ c) ∆ (b ∆ c) = a ∆ (c ∆ (c ∆ b)) := by rw [symmDiff_assoc, symmDiff_comm b c]
      _ = a ∆ b := by rw [symmDiff_symmDiff_cancel_left]
  rw [h]

/-- Right translation `a ↦ a ∆ c` is an `Isometry` on `MeasureAlgebra μ` for finite `μ`. -/
theorem isometry_symmDiff_right {μ : Measure X} [IsFiniteMeasure μ] (c : MeasureAlgebra μ) :
    Isometry (fun a : MeasureAlgebra μ ↦ a ∆ c) :=
  Isometry.of_dist_eq fun a b ↦ dist_symmDiff_right a b c

private lemma sup_symmDiff_sup_le {B : Type*} [BooleanAlgebra B] (a₁ a₂ b₁ b₂ : B) :
    (a₁ ⊔ b₁) ∆ (a₂ ⊔ b₂) ≤ (a₁ ∆ a₂) ⊔ (b₁ ∆ b₂) := by
  rw [symmDiff_def, sup_le_iff, sdiff_le_iff, sdiff_le_iff]
  refine ⟨sup_le ?_ ?_, sup_le ?_ ?_⟩
  · exact (le_symmDiff_sup_right a₁ a₂).trans
      (sup_le (le_sup_of_le_right le_sup_left) (le_sup_of_le_left le_sup_left))
  · exact (le_symmDiff_sup_right b₁ b₂).trans
      (sup_le (le_sup_of_le_right le_sup_right) (le_sup_of_le_left le_sup_right))
  · exact (le_symmDiff_sup_left a₁ a₂).trans
      (sup_le (le_sup_of_le_right le_sup_left) (le_sup_of_le_left le_sup_left))
  · exact (le_symmDiff_sup_left b₁ b₂).trans
      (sup_le (le_sup_of_le_right le_sup_right) (le_sup_of_le_left le_sup_right))

/-- Binary join is jointly 1-Lipschitz in the Fréchet–Nikodym metric. -/
theorem dist_sup_le {μ : Measure X} [IsFiniteMeasure μ] (a₁ a₂ b₁ b₂ : MeasureAlgebra μ) :
    dist (a₁ ⊔ b₁) (a₂ ⊔ b₂) ≤ dist a₁ a₂ + dist b₁ b₂ := by
  rw [MeasureAlgebra.dist_eq, MeasureAlgebra.dist_eq, MeasureAlgebra.dist_eq]
  have h1 := MeasureAlgebra.measure_mono (sup_symmDiff_sup_le a₁ a₂ b₁ b₂)
  have h2 : ((a₁ ∆ a₂) ⊔ (b₁ ∆ b₂)).measure ≤ (a₁ ∆ a₂).measure + (b₁ ∆ b₂).measure :=
    le_self_add.trans (MeasureAlgebra.measure_sup_add_measure_inf (a₁ ∆ a₂) (b₁ ∆ b₂)).le
  have hf1 := measure_ne_top (a₁ ∆ a₂)
  have hf2 := measure_ne_top (b₁ ∆ b₂)
  rw [← ENNReal.toReal_add hf1 hf2]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf1, hf2⟩) (h1.trans h2)

/-- Binary meet is jointly 1-Lipschitz in the Fréchet–Nikodym metric. -/
theorem dist_inf_le {μ : Measure X} [IsFiniteMeasure μ] (a₁ a₂ b₁ b₂ : MeasureAlgebra μ) :
    dist (a₁ ⊓ b₁) (a₂ ⊓ b₂) ≤ dist a₁ a₂ + dist b₁ b₂ := by
  calc dist (a₁ ⊓ b₁) (a₂ ⊓ b₂)
      = dist (a₁ ⊓ b₁)ᶜ (a₂ ⊓ b₂)ᶜ := (dist_compl_compl _ _).symm
    _ = dist (a₁ᶜ ⊔ b₁ᶜ) (a₂ᶜ ⊔ b₂ᶜ) := by rw [compl_inf, compl_inf]
    _ ≤ dist a₁ᶜ a₂ᶜ + dist b₁ᶜ b₂ᶜ := dist_sup_le _ _ _ _
    _ = dist a₁ a₂ + dist b₁ b₂ := by rw [dist_compl_compl, dist_compl_compl]

/-- Boolean set difference is jointly 1-Lipschitz in the Fréchet–Nikodym metric. -/
theorem dist_sdiff_le {μ : Measure X} [IsFiniteMeasure μ] (a₁ a₂ b₁ b₂ : MeasureAlgebra μ) :
    dist (a₁ \ b₁) (a₂ \ b₂) ≤ dist a₁ a₂ + dist b₁ b₂ := by
  rw [_root_.sdiff_eq, _root_.sdiff_eq]
  calc dist (a₁ ⊓ b₁ᶜ) (a₂ ⊓ b₂ᶜ)
      ≤ dist a₁ a₂ + dist b₁ᶜ b₂ᶜ := dist_inf_le _ _ _ _
    _ = dist a₁ a₂ + dist b₁ b₂ := by rw [dist_compl_compl]

/-- Symmetric difference is jointly 1-Lipschitz in the Fréchet–Nikodym metric. -/
theorem dist_symmDiff_le {μ : Measure X} [IsFiniteMeasure μ] (a₁ a₂ b₁ b₂ : MeasureAlgebra μ) :
    dist (a₁ ∆ b₁) (a₂ ∆ b₂) ≤ dist a₁ a₂ + dist b₁ b₂ := by
  calc dist (a₁ ∆ b₁) (a₂ ∆ b₂)
      ≤ dist (a₁ ∆ b₁) (a₂ ∆ b₁) + dist (a₂ ∆ b₁) (a₂ ∆ b₂) := dist_triangle _ _ _
    _ = dist a₁ a₂ + dist (b₁ ∆ a₂) (b₂ ∆ a₂) := by
        rw [dist_symmDiff_right, symmDiff_comm a₂ b₁, symmDiff_comm a₂ b₂]
    _ = dist a₁ a₂ + dist b₁ b₂ := by rw [dist_symmDiff_right]

/-- The real-valued valuation `a ↦ a.measure.toReal` is 1-Lipschitz for the Fréchet–Nikodym
metric. -/
theorem abs_measure_toReal_sub_le_dist {μ : Measure X} [IsFiniteMeasure μ]
    (a b : MeasureAlgebra μ) :
    |a.measure.toReal - b.measure.toReal| ≤ dist a b := by
  rw [← dist_bot_right a, ← dist_bot_right b]
  exact abs_dist_sub_le a b ⊥

/-- Complementation is continuous on `MeasureAlgebra μ` for finite `μ`. -/
@[fun_prop]
theorem continuous_compl {μ : Measure X} [IsFiniteMeasure μ] :
    Continuous (Compl.compl : MeasureAlgebra μ → MeasureAlgebra μ) :=
  isometry_compl.continuous

/-- Binary join is jointly continuous on `MeasureAlgebra μ` for finite `μ`. -/
@[fun_prop]
theorem continuous_sup {μ : Measure X} [IsFiniteMeasure μ] :
    Continuous (fun p : MeasureAlgebra μ × MeasureAlgebra μ ↦ p.1 ⊔ p.2) := by
  rw [Metric.continuous_iff]
  rintro ⟨a₁, b₁⟩ ε hε
  refine ⟨ε / 2, half_pos hε, fun ⟨a₂, b₂⟩ h ↦ ?_⟩
  calc dist (a₂ ⊔ b₂) (a₁ ⊔ b₁)
      ≤ dist a₂ a₁ + dist b₂ b₁ := dist_sup_le _ _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add ((le_max_left _ _).trans_lt h) ((le_max_right _ _).trans_lt h)
    _ = ε := add_halves ε

/-- Binary meet is jointly continuous on `MeasureAlgebra μ` for finite `μ`. -/
@[fun_prop]
theorem continuous_inf {μ : Measure X} [IsFiniteMeasure μ] :
    Continuous (fun p : MeasureAlgebra μ × MeasureAlgebra μ ↦ p.1 ⊓ p.2) := by
  rw [Metric.continuous_iff]
  rintro ⟨a₁, b₁⟩ ε hε
  refine ⟨ε / 2, half_pos hε, fun ⟨a₂, b₂⟩ h ↦ ?_⟩
  calc dist (a₂ ⊓ b₂) (a₁ ⊓ b₁)
      ≤ dist a₂ a₁ + dist b₂ b₁ := dist_inf_le _ _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add ((le_max_left _ _).trans_lt h) ((le_max_right _ _).trans_lt h)
    _ = ε := add_halves ε

/-- Boolean difference is jointly continuous on `MeasureAlgebra μ` for finite `μ`. -/
@[fun_prop]
theorem continuous_sdiff {μ : Measure X} [IsFiniteMeasure μ] :
    Continuous (fun p : MeasureAlgebra μ × MeasureAlgebra μ ↦ p.1 \ p.2) := by
  rw [Metric.continuous_iff]
  rintro ⟨a₁, b₁⟩ ε hε
  refine ⟨ε / 2, half_pos hε, fun ⟨a₂, b₂⟩ h ↦ ?_⟩
  calc dist (a₂ \ b₂) (a₁ \ b₁)
      ≤ dist a₂ a₁ + dist b₂ b₁ := dist_sdiff_le _ _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add ((le_max_left _ _).trans_lt h) ((le_max_right _ _).trans_lt h)
    _ = ε := add_halves ε

/-- Symmetric difference is jointly continuous on `MeasureAlgebra μ` for finite `μ`. -/
@[fun_prop]
theorem continuous_symmDiff {μ : Measure X} [IsFiniteMeasure μ] :
    Continuous (fun p : MeasureAlgebra μ × MeasureAlgebra μ ↦ p.1 ∆ p.2) := by
  rw [Metric.continuous_iff]
  rintro ⟨a₁, b₁⟩ ε hε
  refine ⟨ε / 2, half_pos hε, fun ⟨a₂, b₂⟩ h ↦ ?_⟩
  calc dist (a₂ ∆ b₂) (a₁ ∆ b₁)
      ≤ dist a₂ a₁ + dist b₂ b₁ := dist_symmDiff_le _ _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add ((le_max_left _ _).trans_lt h) ((le_max_right _ _).trans_lt h)
    _ = ε := add_halves ε

/-- The valuation `a ↦ a.measure.toReal` is continuous on `MeasureAlgebra μ` for finite `μ`. -/
@[fun_prop]
theorem continuous_measure_toReal {μ : Measure X} [IsFiniteMeasure μ] :
    Continuous (fun a : MeasureAlgebra μ ↦ a.measure.toReal) := by
  have heq : (fun a : MeasureAlgebra μ ↦ a.measure.toReal) = fun a ↦ dist a ⊥ :=
    funext fun a ↦ (dist_bot_right a).symm
  exact heq ▸ continuous_id.dist continuous_const

/-- For `a ≤ b` in a finite measure algebra, `dist a b = b.measure.toReal - a.measure.toReal`. -/
theorem dist_of_le {μ : Measure X} [IsFiniteMeasure μ] {a b : MeasureAlgebra μ} (h : a ≤ b) :
    dist a b = b.measure.toReal - a.measure.toReal := by
  have hsymm : a ∆ b = b \ a := by rw [symmDiff_comm, symmDiff_of_ge h]
  have hdisj : Disjoint a (b \ a) := disjoint_sdiff_self_right
  have hsup : a ⊔ (b \ a) = b := sup_sdiff_cancel_right h
  have hadd : b.measure = a.measure + (b \ a).measure := by
    conv_lhs => rw [← hsup]
    exact MeasureAlgebra.measure_sup_of_disjoint hdisj
  have hreal : b.measure.toReal = a.measure.toReal + (b \ a).measure.toReal := by
    rw [hadd, ENNReal.toReal_add (measure_ne_top a) (measure_ne_top (b \ a))]
  rw [MeasureAlgebra.dist_eq, hsymm]; linarith

/-- Continuity from below along monotone sequences: for a finite measure `μ`, every monotone
sequence `f : ℕ → MeasureAlgebra μ` converges in the Fréchet–Nikodym metric to
`MeasureAlgebra.cSup f`. -/
theorem tendsto_cSup_of_monotone {μ : Measure X} [IsFiniteMeasure μ]
    {f : ℕ → MeasureAlgebra μ} (hf : Monotone f) :
    Tendsto f atTop (𝓝 (MeasureAlgebra.cSup f)) := by
  let A : ℕ → Set X := fun n ↦ (Quotient.out (f n)).val
  have hA : ∀ n, MeasurableSet (A n) := fun n ↦ (Quotient.out (f n)).property
  have hf_eq : ∀ n, f n = MeasureAlgebra.mk μ (A n) (hA n) := fun n ↦ (Quotient.out_eq (f n)).symm
  let B : ℕ → Set X := fun n ↦ ⋃ k ≤ n, A k
  have hB : ∀ n, MeasurableSet (B n) := fun n ↦
    MeasurableSet.biUnion (Set.to_countable _) fun k _ ↦ hA k
  have hB_mono : Monotone B := fun m n hmn ↦
    iUnion₂_mono' fun k (hk : k ≤ m) ↦ ⟨k, hk.trans hmn, Subset.rfl⟩
  have hB_eq : ∀ n, MeasureAlgebra.mk μ (B n) (hB n) = f n := fun n ↦ by
    refine le_antisymm ?_ ?_
    · rw [hf_eq n, MeasureAlgebra.mk_le_mk_iff]
      have hsub : B n \ A n ⊆ ⋃ k ≤ n, A k \ A n := by
        intro x ⟨hxB, hxA⟩
        obtain ⟨k, hkn, hxk⟩ := mem_iUnion₂.mp hxB
        exact mem_iUnion₂.mpr ⟨k, hkn, hxk, hxA⟩
      refine measure_mono_null hsub (measure_iUnion_null fun k ↦ measure_iUnion_null fun hkn ↦ ?_)
      have hle : f k ≤ f n := hf hkn
      rwa [hf_eq k, hf_eq n, MeasureAlgebra.mk_le_mk_iff] at hle
    · have hsub : A n ⊆ B n := fun x hx ↦ mem_iUnion₂.mpr ⟨n, le_refl n, hx⟩
      rw [hf_eq n, MeasureAlgebra.mk_le_mk_iff, sdiff_eq_empty.mpr hsub, measure_empty]
  have hU_eq : (⋃ n, B n) = ⋃ n, A n := by
    ext x; simp only [B, mem_iUnion]
    exact ⟨fun ⟨_, k, _, hx⟩ ↦ ⟨k, hx⟩, fun ⟨k, hx⟩ ↦ ⟨k, k, le_refl k, hx⟩⟩
  have hcSup_eq : MeasureAlgebra.cSup f = MeasureAlgebra.mk μ (⋃ n, B n) (.iUnion hB) := by
    have h1 : MeasureAlgebra.cSup f =
        MeasureAlgebra.cSup (fun n ↦ MeasureAlgebra.mk μ (A n) (hA n)) :=
      congrArg MeasureAlgebra.cSup (funext hf_eq)
    rw [h1, MeasureAlgebra.cSup_mk, MeasureAlgebra.mk_eq_mk_iff, hU_eq, symmDiff_self,
      Set.bot_eq_empty, measure_empty]
  have hmeas_tend : Tendsto (fun n ↦ μ (B n)) atTop (𝓝 (μ (⋃ n, B n))) :=
    tendsto_measure_iUnion_atTop hB_mono
  have hreal_tend : Tendsto (fun n ↦ (f n).measure.toReal) atTop
      (𝓝 (MeasureAlgebra.cSup f).measure.toReal) := by
    have hfn : (fun n ↦ (f n).measure.toReal) = fun n ↦ (μ (B n)).toReal := funext fun n ↦ by
      rw [← hB_eq n, MeasureAlgebra.measure_mk]
    have htop : (MeasureAlgebra.cSup f).measure.toReal = (μ (⋃ n, B n)).toReal := by
      rw [hcSup_eq, MeasureAlgebra.measure_mk]
    rw [hfn, htop]
    exact (ENNReal.continuousAt_toReal (MeasureTheory.measure_ne_top μ _)).tendsto.comp hmeas_tend
  rw [tendsto_iff_dist_tendsto_zero]
  have hdist : (fun n ↦ dist (f n) (MeasureAlgebra.cSup f)) =
      fun n ↦ (MeasureAlgebra.cSup f).measure.toReal - (f n).measure.toReal :=
    funext fun n ↦ dist_of_le (MeasureAlgebra.le_cSup f n)
  rw [hdist]
  simpa [sub_self] using
    (tendsto_const_nhds (x := (MeasureAlgebra.cSup f).measure.toReal)).sub hreal_tend

/-- Continuity of the valuation from below along monotone sequences in a finite measure algebra. -/
theorem tendsto_measure_cSup_of_monotone {μ : Measure X} [IsFiniteMeasure μ]
    {f : ℕ → MeasureAlgebra μ} (hf : Monotone f) :
    Tendsto (fun n ↦ (f n).measure) atTop (𝓝 (MeasureAlgebra.cSup f).measure) := by
  have hreal := (continuous_measure_toReal.tendsto _).comp (tendsto_cSup_of_monotone hf)
  exact (ENNReal.tendsto_toReal_iff (fun n ↦ measure_ne_top (f n))
    (measure_ne_top (MeasureAlgebra.cSup f))).mp hreal

/-- Continuity from above along antitone sequences: for a finite measure `μ`, every antitone
sequence `f : ℕ → MeasureAlgebra μ` converges in the Fréchet–Nikodym metric to
`MeasureAlgebra.cInf f`. -/
theorem tendsto_cInf_of_antitone {μ : Measure X} [IsFiniteMeasure μ]
    {f : ℕ → MeasureAlgebra μ} (hf : Antitone f) :
    Tendsto f atTop (𝓝 (MeasureAlgebra.cInf f)) := by
  have hfc : Monotone (fun n ↦ (f n)ᶜ) := fun _ _ h ↦ compl_le_compl (hf h)
  have ht := (continuous_compl.tendsto _).comp (tendsto_cSup_of_monotone hfc)
  have h1 : (fun n ↦ ((f n)ᶜ)ᶜ) = f := funext fun n ↦ compl_compl (f n)
  have h2 : (MeasureAlgebra.cSup fun n ↦ (f n)ᶜ)ᶜ = MeasureAlgebra.cInf f := by
    rw [MeasureAlgebra.compl_cSup]; simp
  simpa [Function.comp_def, h1, h2] using ht

/-- Continuity of the valuation from above along antitone sequences in a finite measure algebra. -/
theorem tendsto_measure_cInf_of_antitone {μ : Measure X} [IsFiniteMeasure μ]
    {f : ℕ → MeasureAlgebra μ} (hf : Antitone f) :
    Tendsto (fun n ↦ (f n).measure) atTop (𝓝 (MeasureAlgebra.cInf f).measure) := by
  have hreal := (continuous_measure_toReal.tendsto _).comp (tendsto_cInf_of_antitone hf)
  exact (ENNReal.tendsto_toReal_iff (fun n ↦ measure_ne_top (f n))
    (measure_ne_top (MeasureAlgebra.cInf f))).mp hreal

/-- For a finite measure `μ`, the valuation of any least upper bound `u` of `S` equals the supremum
of the valuations of finite suprema of elements of `S`. -/
theorem measure_isLUB_eq_iSup_finset {μ : Measure X} [IsFiniteMeasure μ]
    {S : Set (MeasureAlgebra μ)} {u : MeasureAlgebra μ} (hu : IsLUB S u) :
    u.measure = ⨆ (F : Finset (MeasureAlgebra μ)) (_ : (F : Set (MeasureAlgebra μ)) ⊆ S),
      (F.sup id).measure := by
  refine le_antisymm ?_ ?_
  · rcases S.eq_empty_or_nonempty with rfl | hS
    · have hu_bot : u = ⊥ := hu.unique isLUB_empty
      rw [hu_bot, MeasureAlgebra.measure_bot]; exact bot_le
    · obtain ⟨b, hb_mono, hb_fin, hb_lub⟩ := exists_monotone_finset_sup_isLUB hS
      have hu_eq : u = MeasureAlgebra.cSup b := hu.unique hb_lub
      rw [hu_eq]
      have ht := tendsto_measure_cSup_of_monotone hb_mono
      refine le_of_tendsto ht (Eventually.of_forall fun n ↦ ?_)
      obtain ⟨F, hFS, hbn⟩ := hb_fin n
      rw [hbn]
      exact le_iSup₂_of_le F hFS le_rfl
  · refine iSup₂_le fun F hFS ↦ MeasureAlgebra.measure_mono (Finset.sup_le fun a ha ↦ hu.1 (hFS ha))

private lemma cSup_symmDiff_le_sum {μ : Measure X}
    (f : ℕ → MeasureAlgebra μ) (N : ℕ) :
    (MeasureAlgebra.cSup (fun k ↦ f (N + k)) ∆ f N).measure ≤
      ∑' k : ℕ, (f (N + k) ∆ f (N + k + 1)).measure := by
  have hstep : ∀ k : ℕ, f (N + k) \ f N ≤
      MeasureAlgebra.cSup (fun j : ℕ ↦ f (N + j) ∆ f (N + j + 1)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have htri : f (N + (k + 1)) \ f N ≤
          (f (N + k) \ f N) ⊔ (f (N + k) ∆ f (N + k + 1)) := by
        rw [symmDiff_def]
        have h1 : f (N + k + 1) \ f N ≤ (f (N + k + 1) \ f (N + k)) ⊔ (f (N + k) \ f N) :=
          sdiff_triangle _ _ _
        exact h1.trans (sup_le (le_sup_of_le_right le_sup_right) le_sup_left)
      exact htri.trans (sup_le ih (MeasureAlgebra.le_cSup
        (fun j : ℕ ↦ f (N + j) ∆ f (N + j + 1)) k))
  have hle : MeasureAlgebra.cSup (fun k ↦ f (N + k)) ∆ f N ≤
      MeasureAlgebra.cSup (fun j : ℕ ↦ f (N + j) ∆ f (N + j + 1)) := by
    have hge : f N ≤ MeasureAlgebra.cSup (fun k ↦ f (N + k)) :=
      MeasureAlgebra.le_cSup (fun k ↦ f (N + k)) 0
    rw [symmDiff_of_ge hge, sdiff_le_iff, MeasureAlgebra.cSup_le_iff]
    intro k
    exact sdiff_le_iff.mp (hstep k)
  refine (MeasureAlgebra.measure_mono hle).trans ?_
  let g : ℕ → MeasureAlgebra μ := fun j ↦ f (N + j) ∆ f (N + j + 1)
  let A : ℕ → Set X := fun j ↦ (Quotient.out (g j)).val
  have hA : ∀ j, MeasurableSet (A j) := fun j ↦ (Quotient.out (g j)).property
  have hg_eq : ∀ j, g j = MeasureAlgebra.mk μ (A j) (hA j) := fun j ↦ (Quotient.out_eq (g j)).symm
  have h1 : MeasureAlgebra.cSup g =
      MeasureAlgebra.mk μ (⋃ j, A j) (.iUnion hA) := by
    rw [← MeasureAlgebra.cSup_mk A hA]
    exact congrArg MeasureAlgebra.cSup (funext hg_eq)
  rw [h1, MeasureAlgebra.measure_mk]
  refine (measure_iUnion_le A).trans (le_of_eq (tsum_congr fun j ↦ ?_))
  have hgj : (f (N + j) ∆ f (N + j + 1)) = MeasureAlgebra.mk μ (A j) (hA j) := hg_eq j
  rw [hgj, MeasureAlgebra.measure_mk]

/-- Direct intrinsic Boolean completeness criterion: if a sequence `f : ℕ → MeasureAlgebra μ` in a
finite measure algebra has summable successive Fréchet–Nikodym distances, then `f` converges in
metric to its Boolean `limSup` `cInf (fun N ↦ cSup (fun k ↦ f (N + k)))`. -/
theorem tendsto_limSup_of_summable_dist {μ : Measure X} [IsFiniteMeasure μ]
    {f : ℕ → MeasureAlgebra μ} (hf : Summable fun n ↦ dist (f n) (f (n + 1))) :
    Tendsto f atTop (𝓝 (MeasureAlgebra.cInf fun N ↦ MeasureAlgebra.cSup fun k ↦ f (N + k))) := by
  let S : ℕ → MeasureAlgebra μ := fun N ↦ MeasureAlgebra.cSup fun k ↦ f (N + k)
  have hS_anti : Antitone S := fun M N hMN ↦ MeasureAlgebra.cSup_le_iff.mpr fun k ↦ by
    have : N + k = M + ((N - M) + k) := by omega
    rw [this]; exact MeasureAlgebra.le_cSup (fun j ↦ f (M + j)) _
  have hS_tend : Tendsto S atTop (𝓝 (MeasureAlgebra.cInf S)) := tendsto_cInf_of_antitone hS_anti
  have hdist_le : ∀ N : ℕ, dist (S N) (f N) ≤ ∑' k : ℕ, dist (f (N + k)) (f (N + k + 1)) := by
    intro N
    have hshift : Summable (fun k : ℕ ↦ dist (f (N + k)) (f (N + k + 1))) := by
      simpa [add_comm, add_assoc] using (summable_nat_add_iff N).mpr hf
    have hofReal : ∑' k : ℕ, (f (N + k) ∆ f (N + k + 1)).measure =
        ENNReal.ofReal (∑' k : ℕ, dist (f (N + k)) (f (N + k + 1))) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ dist_nonneg) hshift]
      refine tsum_congr fun k ↦ ?_
      rw [MeasureAlgebra.dist_eq, ENNReal.ofReal_toReal (measure_ne_top _)]
    have hle := (cSup_symmDiff_le_sum f N).trans_eq hofReal
    rw [MeasureAlgebra.dist_eq]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ dist_nonneg))
  have htail : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, dist (f (N + k)) (f (N + k + 1))) atTop (𝓝 0) := by
    have h := tendsto_sum_nat_add (fun n ↦ dist (f n) (f (n + 1)))
    simpa [add_comm] using h
  have hSN_zero : Tendsto (fun N ↦ dist (f N) (S N)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ dist_nonneg) (fun N ↦ by rw [dist_comm]; exact hdist_le N) htail
  rw [tendsto_iff_dist_tendsto_zero] at hS_tend ⊢
  refine squeeze_zero (fun _ ↦ dist_nonneg)
    (fun N ↦ dist_triangle (f N) (S N) (MeasureAlgebra.cInf S)) ?_
  simpa using hSN_zero.add hS_tend

end FrechetNikodymMetric

/-! ### 3. Separability Characterization via Countably Generated `σ`-Algebras -/

section SeparabilityAux

variable {X : Type*}

private lemma isSeparable_of_sub_countablyGenerated {m₁ m₂ : MeasurableSpace X}
    {μ : @Measure X m₂} [@IsFiniteMeasure X m₂ μ]
    (hm : m₁ ≤ m₂) (hcg : @MeasurableSpace.CountablyGenerated X m₁)
    (happrox : ∀ A : Set X, MeasurableSet[m₂] A →
      ∃ B : Set X, MeasurableSet[m₁] B ∧ μ (A ∆ B) = 0) :
    @IsSeparable X m₂ μ := by
  let μ₁ : @Measure X m₁ := μ.trim hm
  have hfin₁ : @IsFiniteMeasure X m₁ μ₁ := @isFiniteMeasure_trim X m₁ m₂ μ hm _
  have hsep₁ : @IsSeparable X m₁ μ₁ :=
    @MeasureTheory.isSeparable_of_sigmaFinite X m₁ μ₁ hcg
      (@IsFiniteMeasure.toSigmaFinite X m₁ μ₁ hfin₁)
  obtain ⟨𝒜, h𝒜_cnt, h𝒜_dense⟩ := @exists_countable_measureDense X m₁ μ₁ hsep₁
  refine @IsSeparable.mk X m₂ μ
    ⟨𝒜, h𝒜_cnt, fun s hs ↦ hm s (@Measure.MeasureDense.measurable X m₁ μ₁ 𝒜 h𝒜_dense s hs),
      fun s hs _ ε hε ↦ ?_⟩
  obtain ⟨B, hB_m₁, hAB⟩ := happrox s hs
  have hμ₁B : μ₁ B ≠ ∞ := @MeasureTheory.measure_ne_top X m₁ μ₁ hfin₁ B
  obtain ⟨t, ht, hBt⟩ := @Measure.MeasureDense.approx X m₁ μ₁ 𝒜 h𝒜_dense B hB_m₁ hμ₁B ε hε
  have ht_m₁ : MeasurableSet[m₁] t := @Measure.MeasureDense.measurable X m₁ μ₁ 𝒜 h𝒜_dense t ht
  have hBt_eq : μ (B ∆ t) = μ₁ (B ∆ t) :=
    (trim_measurableSet_eq hm (hB_m₁.symmDiff ht_m₁)).symm
  refine ⟨t, ht, lt_of_le_of_lt ?_ hBt⟩
  calc μ (s ∆ t) ≤ μ ((s ∆ B) ∪ (B ∆ t)) :=
        MeasureTheory.measure_mono (symmDiff_triangle s B t)
    _ ≤ μ (s ∆ B) + μ (B ∆ t) := measure_union_le _ _
    _ = μ₁ (B ∆ t) := by rw [hAB, zero_add, hBt_eq]

end SeparabilityAux

section Separability

variable {X : Type*} [m : MeasurableSpace X]

/-- For a finite measure `μ`, metric separability of `MeasureAlgebra μ` is equivalent to
`MeasureTheory.IsSeparable μ`. -/
theorem separableSpace_iff_isSeparable {μ : Measure X} [IsFiniteMeasure μ] :
    SeparableSpace (MeasureAlgebra μ) ↔ IsSeparable μ := by
  constructor
  · intro _
    obtain ⟨D, hD_cnt, hD_dense⟩ := exists_countable_dense (MeasureAlgebra μ)
    let 𝒜 : Set (Set X) := (fun a : MeasureAlgebra μ ↦ (Quotient.out a).val) '' D
    refine ⟨⟨𝒜, hD_cnt.image _, fun s hs ↦ ?_, fun s hs _ ε hε ↦ ?_⟩⟩
    · obtain ⟨a, _, rfl⟩ := hs; exact (Quotient.out a).property
    · obtain ⟨a, haD, ha_dist⟩ := Metric.mem_closure_iff.mp (hD_dense (MeasureAlgebra.mk μ s hs))
        ε hε
      refine ⟨(Quotient.out a).val, ⟨a, haD, rfl⟩, ?_⟩
      have hmk : MeasureAlgebra.mk μ (Quotient.out a).val (Quotient.out a).property = a :=
          Quotient.out_eq a
      rw [← hmk, MeasureAlgebra.dist_mk_mk, measureReal_def] at ha_dist
      exact (ENNReal.lt_ofReal_iff_toReal_lt (MeasureTheory.measure_ne_top μ _)).mpr ha_dist
  · intro hsep
    obtain ⟨𝒜, h𝒜_cnt, h𝒜⟩ := exists_countable_measureDense μ
    let f : 𝒜 → MeasureAlgebra μ :=
        fun s ↦ MeasureAlgebra.mk μ s.val (h𝒜.measurable s.val s.property)
    have : Countable 𝒜 := h𝒜_cnt.to_subtype
    refine ⟨⟨Set.range f, Set.countable_range f, fun a ↦ ?_⟩⟩
    induction a using MeasureAlgebra.ind with | _ A hA =>
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨t, ht, hμ⟩ := h𝒜.approx A hA (MeasureTheory.measure_ne_top μ A) ε hε
    refine ⟨f ⟨t, ht⟩, ⟨⟨t, ht⟩, rfl⟩, ?_⟩
    rw [MeasureAlgebra.dist_mk_mk, measureReal_def]
    exact (ENNReal.lt_ofReal_iff_toReal_lt (MeasureTheory.measure_ne_top μ _)).mp hμ

/-- Every finite measure on a countably generated measurable space has a separable measure
algebra. -/
theorem separableSpace_of_countablyGenerated {μ : Measure X}
    [MeasurableSpace.CountablyGenerated X] [IsFiniteMeasure μ] :
    SeparableSpace (MeasureAlgebra μ) :=
  separableSpace_iff_isSeparable.mpr inferInstance

/-- Characterization of separability via countably generated sub-`σ`-algebras: for a finite measure
`μ` on `(X, m)`, `MeasureAlgebra μ` is separable if and only if there exists a countably generated
sub-`σ`-algebra `m₀ ≤ m` such that every `m`-measurable set agrees with an `m₀`-measurable set up
to a `μ`-null symmetric difference. -/
theorem separableSpace_iff_exists_countablyGenerated {μ : Measure X} [IsFiniteMeasure μ] :
    SeparableSpace (MeasureAlgebra μ) ↔
      ∃ m₀ : MeasurableSpace X, m₀ ≤ m ∧
        @MeasurableSpace.CountablyGenerated X m₀ ∧
        ∀ A : Set X, MeasurableSet[m] A → ∃ B : Set X, MeasurableSet[m₀] B ∧ μ (A ∆ B) = 0 := by
  constructor
  · intro _
    obtain ⟨D, hD_cnt, hD_dense⟩ := exists_countable_dense (MeasureAlgebra μ)
    let 𝒜 : Set (Set X) := (fun a : MeasureAlgebra μ ↦ (Quotient.out a).val) '' D
    have h𝒜_cnt : 𝒜.Countable := hD_cnt.image _
    have h𝒜_le : MeasurableSpace.generateFrom 𝒜 ≤ m :=
      MeasurableSpace.generateFrom_le fun s hs ↦ by
        obtain ⟨a, _, rfl⟩ := hs; exact (Quotient.out a).property
    have h𝒜_cg : @MeasurableSpace.CountablyGenerated X (MeasurableSpace.generateFrom 𝒜) :=
      @MeasurableSpace.CountablyGenerated.mk X (MeasurableSpace.generateFrom 𝒜)
        ⟨𝒜, h𝒜_cnt, rfl⟩
    have happrox_all : ∀ A : Set X, MeasurableSet[m] A →
        ∃ B : Set X, MeasurableSet[MeasurableSpace.generateFrom 𝒜] B ∧ μ (A ∆ B) = 0 := by
      intro A hA
      have happrox : ∀ n : ℕ, ∃ a ∈ D,
          dist (MeasureAlgebra.mk μ A hA) a < (1 / 2 : ℝ) ^ (n + 1) := fun n ↦
        Metric.mem_closure_iff.mp (hD_dense (MeasureAlgebra.mk μ A hA))
          ((1 / 2 : ℝ) ^ (n + 1)) (by positivity)
      let aseq : ℕ → MeasureAlgebra μ := fun n ↦ Classical.choose (happrox n)
      have haseq_mem : ∀ n, aseq n ∈ D := fun n ↦ (Classical.choose_spec (happrox n)).1
      have haseq_dist : ∀ n, dist (MeasureAlgebra.mk μ A hA) (aseq n) < (1 / 2 : ℝ) ^ (n + 1) :=
        fun n ↦ (Classical.choose_spec (happrox n)).2
      let Bseq : ℕ → Set X := fun n ↦ (Quotient.out (aseq n)).val
      have hBseq_m₀ : ∀ n, MeasurableSet[MeasurableSpace.generateFrom 𝒜] (Bseq n) := fun n ↦
        MeasurableSpace.measurableSet_generateFrom ⟨aseq n, haseq_mem n, rfl⟩
      have hBseq_m : ∀ n, MeasurableSet[m] (Bseq n) := fun n ↦ h𝒜_le _ (hBseq_m₀ n)
      let B : Set X := ⋂ N : ℕ, ⋃ k : ℕ, Bseq (N + k)
      have hB_m₀ : MeasurableSet[MeasurableSpace.generateFrom 𝒜] B :=
        @MeasurableSet.iInter _ _ (MeasurableSpace.generateFrom 𝒜) _ _ fun N ↦
          @MeasurableSet.iUnion _ _ (MeasurableSpace.generateFrom 𝒜) _ _ fun k ↦ hBseq_m₀ (N + k)
      have hB_m : MeasurableSet[m] B := h𝒜_le _ hB_m₀
      have hBseq_mk : ∀ n, MeasureAlgebra.mk μ (Bseq n) (hBseq_m n) = aseq n :=
        fun n ↦ Quotient.out_eq (aseq n)
      have hsum : Summable (fun n : ℕ ↦ dist (aseq n) (aseq (n + 1))) := by
        have hgeom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) + (1 / 2 : ℝ) ^ (n + 2)) :=
          ((summable_geometric_two.comp_injective (add_left_injective 1)).add
            (summable_geometric_two.comp_injective (add_left_injective 2)))
        refine Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hgeom
        calc dist (aseq n) (aseq (n + 1))
            ≤ dist (aseq n) (MeasureAlgebra.mk μ A hA) +
                dist (MeasureAlgebra.mk μ A hA) (aseq (n + 1)) := dist_triangle _ _ _
          _ = dist (MeasureAlgebra.mk μ A hA) (aseq n) +
                dist (MeasureAlgebra.mk μ A hA) (aseq (n + 1)) := by rw [dist_comm]
          _ ≤ (1 / 2 : ℝ) ^ (n + 1) + (1 / 2 : ℝ) ^ (n + 2) :=
              add_le_add (haseq_dist n).le (haseq_dist (n + 1)).le
      have htend1 : Tendsto aseq atTop (𝓝 (MeasureAlgebra.mk μ A hA)) := by
        rw [tendsto_iff_dist_tendsto_zero]
        have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
            (by positivity) (by norm_num)).comp (tendsto_add_atTop_nat 1)
        exact squeeze_zero (fun _ ↦ dist_nonneg)
          (fun n ↦ by rw [dist_comm]; exact (haseq_dist n).le) hpow
      have htend2 : Tendsto aseq atTop (𝓝 (MeasureAlgebra.mk μ B hB_m)) := by
        have hB_eq : MeasureAlgebra.mk μ B hB_m =
            MeasureAlgebra.cInf (fun N ↦ MeasureAlgebra.cSup (fun k ↦ aseq (N + k))) := by
          simp_rw [← hBseq_mk, MeasureAlgebra.cSup_mk, MeasureAlgebra.cInf_mk]; rfl
        rw [hB_eq]
        exact tendsto_limSup_of_summable_dist hsum
      have heq : MeasureAlgebra.mk μ A hA = MeasureAlgebra.mk μ B hB_m :=
        tendsto_nhds_unique htend1 htend2
      exact ⟨B, hB_m₀, MeasureAlgebra.mk_eq_mk_iff.mp heq⟩
    exact ⟨MeasurableSpace.generateFrom 𝒜, h𝒜_le, h𝒜_cg, happrox_all⟩
  · rintro ⟨m₀, hm₀_le, hm₀_cg, happrox⟩
    exact (@separableSpace_iff_isSeparable X m μ _).mpr
      (@isSeparable_of_sub_countablyGenerated X m₀ m μ _ hm₀_le hm₀_cg happrox)

/-- For a finite measure `μ` and `1 ≤ p < ∞`, separability of `MeasureAlgebra μ` is equivalent to
separability of `Lp ℝ p μ`. -/
theorem separableSpace_iff_separableSpace_Lp {μ : Measure X} [IsFiniteMeasure μ]
    (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] [hp_top : Fact (p ≠ ∞)] :
    SeparableSpace (MeasureAlgebra μ) ↔ SeparableSpace (Lp ℝ p μ) := by
  constructor
  · intro hsep
    have : IsSeparable μ := separableSpace_iff_isSeparable.mp hsep
    have : SecondCountableTopology (Lp ℝ p μ) := inferInstance
    infer_instance
  · intro hLp
    have : SeparableSpace (Lp ℝ p μ) := hLp
    have hp_pos : (0 : ℝ≥0∞) < p := lt_of_lt_of_le zero_lt_one hp.elim
    have hp_ne0 : p ≠ 0 := hp_pos.ne'
    let ind : MeasureAlgebra μ → Lp ℝ p μ :=
      Quotient.lift (fun A ↦ indicatorConstLp p A.property (MeasureTheory.measure_ne_top μ A.val)
          (1 : ℝ))
        fun A B h ↦ by
          refine Lp.ext ?_
          have hae : (A.val : Set X) =ᵐ[μ] B.val := measure_symmDiff_eq_zero_iff.mp h
          filter_upwards [indicatorConstLp_coeFn (E := ℝ), indicatorConstLp_coeFn (E := ℝ),
            hae] with x hxA hxB hAB
          rw [hxA, hxB]; by_cases hx : x ∈ B.val <;> simp [hx, hAB]
    have hdist_ind : ∀ a b : MeasureAlgebra μ, dist (ind a) (ind b) = (dist a b) ^ (1 / p.toReal) :=
      fun a b ↦ by
        induction a using MeasureAlgebra.ind with | _ A hA =>
        induction b using MeasureAlgebra.ind with | _ B hB =>
        change dist (indicatorConstLp p hA (MeasureTheory.measure_ne_top μ A) (1 : ℝ))
          (indicatorConstLp p hB (MeasureTheory.measure_ne_top μ B) (1 : ℝ)) = _
        rw [dist_indicatorConstLp_eq_norm, norm_indicatorConstLp hp_ne0 hp_top.elim,
          MeasureAlgebra.dist_mk_mk]
        simp
    have hpos_exp : 0 < 1 / p.toReal := div_pos one_pos (ENNReal.toReal_pos hp_ne0 hp_top.elim)
    have himb : Topology.IsEmbedding ind := by
      refine Topology.IsEmbedding.mk (isInducing_iff_nhds.mpr fun a ↦ le_antisymm ?_ ?_)
        fun a b hab ↦ ?_
      · rw [← Filter.tendsto_iff_comap, Metric.tendsto_nhds_nhds]
        intro ε hε
        refine ⟨ε ^ p.toReal, Real.rpow_pos_of_pos hε _, fun {x} hx ↦ ?_⟩
        rw [hdist_ind]
        calc (dist x a) ^ (1 / p.toReal)
            < (ε ^ p.toReal) ^ (1 / p.toReal) :=
              Real.rpow_lt_rpow dist_nonneg hx hpos_exp
          _ = ε := by
              rw [one_div, Real.rpow_rpow_inv hε.le (ENNReal.toReal_pos hp_ne0 hp_top.elim).ne']
      · change Tendsto id (comap ind (𝓝 (ind a))) (𝓝 a)
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hmem : Metric.ball (ind a) (ε ^ (1 / p.toReal)) ∈ 𝓝 (ind a) :=
          Metric.ball_mem_nhds _ (Real.rpow_pos_of_pos hε _)
        filter_upwards [Filter.preimage_mem_comap hmem] with x hx
        rw [mem_preimage, Metric.mem_ball, hdist_ind] at hx
        have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg dist_nonneg _) hx
          (ENNReal.toReal_pos hp_ne0 hp_top.elim)
        rwa [one_div, Real.rpow_inv_rpow dist_nonneg (ENNReal.toReal_pos hp_ne0 hp_top.elim).ne',
          Real.rpow_inv_rpow hε.le (ENNReal.toReal_pos hp_ne0 hp_top.elim).ne'] at hpow
      · have h0 : dist (ind a) (ind b) = 0 := by rw [hab, dist_self]
        rw [hdist_ind] at h0
        have h1 : dist a b = 0 := by
          by_contra hne
          exact (Real.rpow_pos_of_pos (lt_of_le_of_ne dist_nonneg (Ne.symm hne)) _).ne' h0
        exact dist_eq_zero.mp h1
    exact himb.separableSpace

end Separability

/-! ### 4. Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Positive non-vacuity witness: Lebesgue measure restricted to `[0, 1]` is a nontrivial finite
measure whose measure algebra is complete, satisfies CCC, and is metrically separable. -/
theorem exists_separable_nontrivial_complete_finite :
    ∃ (μ : Measure ℝ), IsFiniteMeasure μ ∧ Nontrivial (MeasureAlgebra μ) ∧
      HasCountableChainCondition μ ∧ SeparableSpace (MeasureAlgebra μ) := by
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Icc 0 1)
  have hfin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    simp [μ, Real.volume_Icc]
  have hne : μ ≠ 0 := by
    intro h0
    have h1 : μ (Icc 0 1) = 0 := by simp [h0]
    simp [μ, Real.volume_Icc] at h1
  exact ⟨μ, hfin, MeasureAlgebra.nontrivial_iff.mpr hne, inferInstance,
    separableSpace_of_countablyGenerated⟩

/-- Separation witness (non-separable probability measure algebra): the fair Bernoulli product
measure on `ℝ → Bool` is a probability measure (hence finite, complete, and CCC) whose measure
algebra is NOT separable, because the uncountable family of coordinate cylinder classes has
pairwise Fréchet–Nikodym distance `1 / 2`. -/
theorem exists_nonSeparable_probabilityMeasure :
    ∃ (μ : Measure (ℝ → Bool)), IsProbabilityMeasure μ ∧
      HasCountableChainCondition μ ∧ ¬ SeparableSpace (MeasureAlgebra μ) := by
  let coin : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true +
    (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hcoin_prob : IsProbabilityMeasure coin := by
    refine ⟨?_⟩
    simp only [coin, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply, mem_univ, indicator_of_mem, Pi.one_apply, mul_one]
    rw [← two_mul, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  let μ : Measure (ℝ → Bool) := Measure.infinitePi (fun _ : ℝ ↦ coin)
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  refine ⟨μ, hμ_prob, inferInstance, fun hsep ↦ ?_⟩
  let cyl : ℝ → Set (ℝ → Bool) := fun r ↦ Function.eval r ⁻¹' {true}
  have hcyl_meas : ∀ r : ℝ, MeasurableSet (cyl r) := fun r ↦
    measurable_pi_apply r (measurableSet_singleton true)
  let c : ℝ → MeasureAlgebra μ := fun r ↦ MeasureAlgebra.mk μ (cyl r) (hcyl_meas r)
  have hdist_cyl : ∀ r s : ℝ, r ≠ s → dist (c r) (c s) = 1 / 2 := fun r s hrs ↦ by
    rw [MeasureAlgebra.dist_mk_mk, measureReal_def]
    let S₁ : Set (ℝ → Bool) :=
      (({r, s} : Finset ℝ) : Set ℝ).pi fun i ↦ if i = r then {true} else {false}
    let S₂ : Set (ℝ → Bool) :=
      (({r, s} : Finset ℝ) : Set ℝ).pi fun i ↦ if i = r then {false} else {true}
    have hdecomp : cyl r ∆ cyl s = S₁ ∪ S₂ := by
      ext f
      simp only [cyl, S₁, S₂, Function.eval, mem_symmDiff, mem_preimage, mem_singleton_iff,
        mem_union, Set.mem_pi, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (⟨hr, hs⟩ | ⟨hs, hr⟩)
        · left; rintro i (hi | hi)
          · simp [hi, hr]
          · simp only [hi, hrs.symm, ↓reduceIte, mem_singleton_iff]
            cases hfs : f s <;> simp_all
        · right; rintro i (hi | hi)
          · simp only [hi, ↓reduceIte, mem_singleton_iff]
            cases hfr : f r <;> simp_all
          · simp [hi, hrs.symm, hs]
      · rintro (h1 | h2)
        · left
          have hfr := h1 r (Or.inl rfl)
          have hfs := h1 s (Or.inr rfl)
          simp only [↓reduceIte, mem_singleton_iff] at hfr
          simp only [hrs.symm, ↓reduceIte, mem_singleton_iff] at hfs
          exact ⟨hfr, by simp [hfs]⟩
        · right
          have hfr := h2 r (Or.inl rfl)
          have hfs := h2 s (Or.inr rfl)
          simp only [↓reduceIte, mem_singleton_iff] at hfr
          simp only [hrs.symm, ↓reduceIte, mem_singleton_iff] at hfs
          exact ⟨hfs, by simp [hfr]⟩
    have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun f hf1 hf2 ↦ by
      have h1 := hf1 r (by simp)
      have h2 := hf2 r (by simp)
      simp only [↓reduceIte, mem_singleton_iff] at h1 h2
      rw [h1] at h2; exact Bool.noConfusion h2
    have hS₂_meas : MeasurableSet S₂ :=
      MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ MeasurableSet.of_discrete
    have hcoin_t : coin {true} = 1 / 2 := by simp [coin]
    have hcoin_f : coin {false} = 1 / 2 := by simp [coin]
    have h14 : (1 / 2 : ℝ≥0∞) * (1 / 2) = 1 / 4 := by
      rw [one_div, one_div, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inr (by norm_num))]
      norm_num
    have hS₁ : μ S₁ = 1 / 4 := by
      rw [Measure.infinitePi_pi _ fun _ _ ↦ MeasurableSet.of_discrete]
      have hval : ∀ i ∈ ({r, s} : Finset ℝ),
          coin (if i = r then {true} else {false}) = (1 / 2 : ℝ≥0∞) := fun i _ ↦ by
        by_cases hi : i = r <;> simp [hi, hcoin_t, hcoin_f]
      rw [Finset.prod_congr rfl hval, Finset.prod_const, Finset.card_pair hrs, sq, h14]
    have hS₂ : μ S₂ = 1 / 4 := by
      rw [Measure.infinitePi_pi _ fun _ _ ↦ MeasurableSet.of_discrete]
      have hval : ∀ i ∈ ({r, s} : Finset ℝ),
          coin (if i = r then {false} else {true}) = (1 / 2 : ℝ≥0∞) := fun i _ ↦ by
        by_cases hi : i = r <;> simp [hi, hcoin_t, hcoin_f]
      rw [Finset.prod_congr rfl hval, Finset.prod_const, Finset.card_pair hrs, sq, h14]
    have hμ_eq : μ (cyl r ∆ cyl s) = 1 / 2 := by
      rw [hdecomp, measure_union hdisj hS₂_meas, hS₁, hS₂, ← two_mul, one_div,
        show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
        ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inr (by norm_num)),
        ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul, one_div]
    rw [hμ_eq]; norm_num
  have : SeparableSpace (MeasureAlgebra μ) := hsep
  obtain ⟨D, hD_cnt, hD_dense⟩ := exists_countable_dense (MeasureAlgebra μ)
  have hpick : ∀ r : ℝ, ∃ d ∈ D, dist (c r) d < 1 / 4 := fun r ↦
    Metric.mem_closure_iff.mp (hD_dense (c r)) (1 / 4) (by norm_num)
  let pick : ℝ → D := fun r ↦ ⟨Classical.choose (hpick r), (Classical.choose_spec (hpick r)).1⟩
  have hpick_inj : Function.Injective pick := fun r s hrs ↦ by
    by_contra hne
    have hr := (Classical.choose_spec (hpick r)).2
    have hs := (Classical.choose_spec (hpick s)).2
    have heq : Classical.choose (hpick r) = Classical.choose (hpick s) := congrArg Subtype.val hrs
    have htri : dist (c r) (c s) < 1 / 2 := calc
      dist (c r) (c s) ≤ dist (c r) (Classical.choose (hpick r)) +
          dist (Classical.choose (hpick r)) (c s) := dist_triangle _ _ _
      _ = dist (c r) (Classical.choose (hpick r)) +
          dist (c s) (Classical.choose (hpick s)) := by
            rw [heq, dist_comm (Classical.choose (hpick s)) (c s)]
      _ < 1 / 4 + 1 / 4 := add_lt_add hr hs
      _ = 1 / 2 := by norm_num
    exact htri.ne (hdist_cyl r s hne)
  have hR_cnt : (univ : Set ℝ).Countable := by
    have : Countable D := hD_cnt.to_subtype
    have : Countable ℝ := hpick_inj.countable
    exact Set.to_countable univ
  exact Real.not_countable_Ici 0 (hR_cnt.mono (subset_univ _))

end Witnesses

end MeasureAlgebra

end MeasureTheory
