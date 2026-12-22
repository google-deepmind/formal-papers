module

public import PaperLib.Combinatorics.BohrRank.BrauerCombinatorics

import PaperLib.Topology.Algebra.Group.DenseGroupRotation
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Compact Partition Brauer Theorem and Bohr Sets in Triple Sumsets

For a compact Hausdorff Borel additive abelian group `K`, commuting continuous endomorphisms
`φ₁ φ₂ : K →ₜ+ K` with finite-index ranges, and a finite measurable `[0, 1]`-valued family
`ρ : Fin r → K → ℝ` (`1 ≤ ∑ i, ρ i` a.e.), this module proves that for some `i : Fin r`,
`{w : K | 0 < ∫ v, ∫ u, ρ i (φ₂ v) * ρ i (w + u) * ρ i (u + φ₁ v) ∂μ_K ∂μ_K}`
contains a Bohr-`(k, η)` set whose rank `k` and radius `η > 0` depend only on `r` and upper bounds
`m₁, m₂` on the range indices of `φ₁, φ₂`. Consequently, for any measurable cover
`K = ⋃ i : Fin r, A i`, some `i` has `φ₁ '' A i + φ₂ '' A i - φ₂ '' A i` containing a
Bohr-`(k, η)` set with `k, η` depending only on `r, m₁, m₂`.

## Main declarations

- `TopologicalAddGroup.exists_containsBohrSetOfRank_brauer_integral`,
  `TopologicalAddGroup.exists_containsBohrSetOfRank_brauer_integral_of_sum_eq_one`:
  compact partition Brauer theorem for `[0, 1]`-valued families.
- `TopologicalAddGroup.exists_containsBohrSetOfRank_add_sub_of_cover`:
  compact Bohr-set partition theorem for `φ₁ '' A i + φ₂ '' A i - φ₂ '' A i`.
- `TopologicalAddGroup.exists_containsBohrSetOfRank_brauer_integral_zmodTwo`,
  `TopologicalAddGroup.exists_containsBohrSetOfRank_add_sub_zmodTwo`,
  `TopologicalAddGroup.not_containsBohrSetOfRank_add_sub_singleton_one_zmodTwo`:
  concrete `[Nontrivial]` positive and sharpness witnesses on `ZMod 2`.

## References

* John T. Griesmer, Anh N. Le, Thái Hoàng Lê, *Bohr sets in sumsets II: countable abelian
  groups*, arXiv:2207.04150 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Pointwise Topology

/-! ### 1. Varnavides Haar-Measure Averaging on Compact `[MeasurableAdd₂]` Groups -/

namespace TopologicalAddGroup

section VarnavidesHaar

open AddCommGroup

private def iterContHom {K : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    (φ : K →ₜ+ K) : ℕ → (K →ₜ+ K)
  | 0 => ContinuousAddMonoidHom.id K | n + 1 => φ.comp (iterContHom φ n)

private lemma iterContHom_toAddMonoidHom {K : Type*} [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] (φ : K →ₜ+ K) (n : ℕ) :
    (iterContHom φ n).toAddMonoidHom = iterAddHom φ.toAddMonoidHom n := by
  induction n with
  | zero => rw [iterAddHom_zero]; rfl
  | succ n ih =>
    rw [iterAddHom_succ]
    ext x; exact congrArg φ (congrArg (fun f : K →+ K ↦ f x) ih)

private lemma finiteIndex_and_index_iterContHom_le {K : Type*} [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] (φ : K →ₜ+ K) [φ.toAddMonoidHom.range.FiniteIndex] {m : ℕ}
    (hm : φ.toAddMonoidHom.range.index ≤ m) (n : ℕ) :
    (iterContHom φ n).toAddMonoidHom.range.FiniteIndex ∧
      (iterContHom φ n).toAddMonoidHom.range.index ≤ m ^ n := by
  induction n with
  | zero =>
    rw [show (iterContHom φ 0).toAddMonoidHom.range = ⊤ by
      ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨x, rfl⟩⟩]
    exact ⟨inferInstance, by simp⟩
  | succ n ih =>
    have := ih.1
    refine ⟨finiteIndex_comp φ (iterContHom φ n), (index_comp_le_mul φ (iterContHom φ n)).trans ?_⟩
    rw [pow_succ']; exact Nat.mul_le_mul hm ih.2

private def compIterContHom {K : Type*} [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] (φ₁ φ₂ : K →ₜ+ K) (a b : ℕ) : K →ₜ+ K :=
  (iterContHom φ₁ a).comp (iterContHom φ₂ b)

private def psiAddHom {K : Type*} [AddCommGroup K] (φ₁ φ₂ : K →+ K) (r m : ℕ) : K →+ K :=
  (iterAddHom φ₁ (r - m)).comp (iterAddHom φ₂ m)

private def thetaAddHom {K : Type*} [AddCommGroup K] (φ₁ φ₂ : K →+ K) (r m : ℕ) : K →+ K :=
  (iterAddHom φ₁ (r - 1 - m)).comp (iterAddHom φ₂ m)

private lemma comp_thetaAddHom_fst {K : Type*} [AddCommGroup K] (φ₁ φ₂ : K →+ K)
    {r m : ℕ} (hm : m < r) : φ₁.comp (thetaAddHom φ₁ φ₂ r m) = psiAddHom φ₁ φ₂ r m := by
  simp only [thetaAddHom, psiAddHom, ← AddMonoidHom.comp_assoc, ← iterAddHom_succ]
  rw [show r - 1 - m + 1 = r - m by omega]

private lemma comp_thetaAddHom_snd {K : Type*} [AddCommGroup K] {φ₁ φ₂ : K →+ K}
    (hcomm : φ₁.comp φ₂ = φ₂.comp φ₁) (r m : ℕ) :
    φ₂.comp (thetaAddHom φ₁ φ₂ r m) = psiAddHom φ₁ φ₂ r (m + 1) := by
  simp only [thetaAddHom, psiAddHom, ← AddMonoidHom.comp_assoc]
  rw [← iterAddHom_comp_comm hcomm (r - 1 - m), AddMonoidHom.comp_assoc, ← iterAddHom_succ,
    show r - 1 - m = r - (m + 1) by omega]

private abbrev BrauerPattern (N r : ℕ) : Type :=
  Bool × (Fin N → Option (Fin r)) × (Fin N → Option (Fin r))

private def IsAdmissiblePattern (N r : ℕ) (p : BrauerPattern N r) : Prop :=
  (∀ j, ¬ ((p.2.1 j).isSome ∧ (p.2.2 j).isSome)) ∧
    (∃ j, (p.2.2 j).isSome) ∧ (p.1 = true ∨ ∃ j, (p.2.1 j).isSome)

private def admissiblePatterns (N r : ℕ) : Finset (BrauerPattern N r) := by
  classical exact Finset.univ.filter (IsAdmissiblePattern N r)

private def evalOptPsi {K : Type*} [AddCommGroup K] (φ₁ φ₂ : K →+ K) (r : ℕ) :
    Option (Fin r) → K →+ K | none => 0 | some m => psiAddHom φ₁ φ₂ r m.val

private def evalOptTheta {K : Type*} [AddCommGroup K] (φ₁ φ₂ : K →+ K) (r : ℕ) :
    Option (Fin r) → K →+ K | none => 0 | some m => thetaAddHom φ₁ φ₂ r m.val

private def evalPatternU {K : Type*} [AddCommGroup K] (φ₁ φ₂ : K →+ K) (r N : ℕ)
    (p : BrauerPattern N r) (u₀ : K) (y : Fin N → K) : K :=
  (if p.1 then u₀ else 0) + ∑ j : Fin N, evalOptPsi φ₁ φ₂ r (p.2.1 j) (y j)

private def evalPatternV {K : Type*} [AddCommGroup K] (φ₁ φ₂ : K →+ K) (r N : ℕ)
    (p : BrauerPattern N r) (y : Fin N → K) : K :=
  ∑ j : Fin N, evalOptTheta φ₁ φ₂ r (p.2.2 j) (y j)

private lemma compIterContHom_psi {K : Type*} [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] (φ₁ φ₂ : K →ₜ+ K) (r m : ℕ) (x : K) :
    compIterContHom φ₁ φ₂ (r - m) m x = psiAddHom φ₁.toAddMonoidHom φ₂.toAddMonoidHom r m x := by
  change (iterContHom φ₁ (r - m)).toAddMonoidHom ((iterContHom φ₂ m).toAddMonoidHom x) = _
  rw [iterContHom_toAddMonoidHom, iterContHom_toAddMonoidHom]; rfl

private lemma compIterContHom_theta {K : Type*} [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] (φ₁ φ₂ : K →ₜ+ K) (r m : ℕ) (x : K) :
    compIterContHom φ₁ φ₂ (r - 1 - m) m x =
      thetaAddHom φ₁.toAddMonoidHom φ₂.toAddMonoidHom r m x := by
  change (iterContHom φ₁ (r - 1 - m)).toAddMonoidHom ((iterContHom φ₂ m).toAddMonoidHom x) = _
  rw [iterContHom_toAddMonoidHom, iterContHom_toAddMonoidHom]; rfl

private lemma finiteIndex_and_index_compIterContHom_le {K : Type*} [AddCommGroup K]
    [TopologicalSpace K] [IsTopologicalAddGroup K] (φ₁ φ₂ : K →ₜ+ K)
    [φ₁.toAddMonoidHom.range.FiniteIndex] [φ₂.toAddMonoidHom.range.FiniteIndex] {m₁ m₂ : ℕ}
    (hm₁ : φ₁.toAddMonoidHom.range.index ≤ m₁) (hm₂ : φ₂.toAddMonoidHom.range.index ≤ m₂)
    {r a b : ℕ} (ha : a ≤ r) (hb : b ≤ r) :
    (compIterContHom φ₁ φ₂ a b).toAddMonoidHom.range.FiniteIndex ∧
      (compIterContHom φ₁ φ₂ a b).toAddMonoidHom.range.index ≤ (m₁ * m₂) ^ r := by
  obtain ⟨h1, hi1⟩ := finiteIndex_and_index_iterContHom_le φ₁ hm₁ a
  obtain ⟨h2, hi2⟩ := finiteIndex_and_index_iterContHom_le φ₂ hm₂ b
  have := h1; have := h2
  have hm₁_pos : 0 < m₁ := lt_of_lt_of_le φ₁.toAddMonoidHom.range.index_pos hm₁
  have hm₂_pos : 0 < m₂ := lt_of_lt_of_le φ₂.toAddMonoidHom.range.index_pos hm₂
  refine ⟨finiteIndex_comp _ _, (index_comp_le_mul _ _).trans ?_⟩
  exact (Nat.mul_le_mul hi1 hi2).trans <| (Nat.mul_le_mul (Nat.pow_le_pow_right hm₁_pos ha)
    (Nat.pow_le_pow_right hm₂_pos hb)).trans_eq (Nat.mul_pow m₁ m₂ r).symm

private def splitPiCoord {ι : Type*} [DecidableEq ι] (K : Type*)
    [MeasurableSpace K] (j : ι) : (ι → K) ≃ᵐ K × ({k : ι // k ≠ j} → K) :=
  let _ : Unique {k : ι // k = j} := ⟨⟨⟨j, rfl⟩⟩, fun x ↦ Subtype.ext x.property⟩
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ K) (· = j)).trans
    (MeasurableEquiv.prodCongr
      (MeasurableEquiv.funUnique {k : ι // k = j} K) (MeasurableEquiv.refl _))

private lemma measurePreserving_splitPiCoord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Type*) [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (j : ι) :
    MeasurePreserving (splitPiCoord K j) (Measure.pi fun _ : ι ↦ addHaarProb K)
      ((addHaarProb K).prod (Measure.pi fun _ : {k : ι // k ≠ j} ↦ addHaarProb K)) := by
  have h1 := measurePreserving_piEquivPiSubtypeProd (fun _ : ι ↦ addHaarProb K) (· = j)
  let _ : Unique {k : ι // k = j} := ⟨⟨⟨j, rfl⟩⟩, fun x ↦ Subtype.ext x.property⟩
  have h2 : MeasurePreserving (MeasurableEquiv.funUnique {k : ι // k = j} K)
      (@Measure.pi {k : ι // k = j} (fun _ ↦ K) (Subtype.fintype _) _ fun _ ↦ addHaarProb K)
      (addHaarProb K) := by convert measurePreserving_funUnique (addHaarProb K) {k : ι // k = j}
  exact (h2.prod (MeasurePreserving.id _)).comp h1

private lemma quasiMeasurePreserving_add_of_finiteIndex
    {K Ω : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K] [MeasurableAdd₂ K]
    [MeasurableSpace Ω] {μΩ : Measure Ω} [SFinite μΩ] (ψ : K →ₜ+ K)
    [ψ.toAddMonoidHom.range.FiniteIndex] {g : Ω → K} (hg : Measurable g) :
    QuasiMeasurePreserving (fun p : K × Ω ↦ ψ p.1 + g p.2)
      ((addHaarProb K).prod μΩ) (addHaarProb K) := by
  have hmeas : Measurable (fun p : K × Ω ↦ ψ p.1 + g p.2) :=
    (ψ.continuous.measurable.comp measurable_fst).add (hg.comp measurable_snd)
  refine ⟨hmeas.aemeasurable, Measure.AbsolutelyContinuous.mk fun t ht_meas ht0 ↦ ?_⟩
  rw [Measure.map_apply hmeas ht_meas, Measure.prod_apply_symm (hmeas ht_meas)]
  have hzero : ∀ ω : Ω, addHaarProb K
      ((fun x : K ↦ (x, ω)) ⁻¹' ((fun p : K × Ω ↦ ψ p.1 + g p.2) ⁻¹' t)) = 0 := fun ω ↦ by
    have htr : addHaarProb K ((· + g ω) ⁻¹' t) = 0 := by rw [measure_preimage_add_right, ht0]
    exact (quasiMeasurePreserving_of_finiteIndex ψ).preimage_null htr
  simp only [Set.preimage, Set.mem_ofPred] at hzero ⊢; simp [hzero]

private lemma quasiMeasurePreserving_pi_hom_add
    {K ι : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K] [MeasurableAdd₂ K]
    [Fintype ι] (j : ι) (ψ : K →ₜ+ K) [ψ.toAddMonoidHom.range.FiniteIndex]
    {rest : ({k : ι // k ≠ j} → K) → K} (hrest : Measurable rest) :
    QuasiMeasurePreserving (fun z : ι → K ↦ ψ (z j) + rest (fun k ↦ z k.val))
      (Measure.pi fun _ : ι ↦ addHaarProb K) (addHaarProb K) := by
  classical
  exact (quasiMeasurePreserving_add_of_finiteIndex ψ hrest).comp
    (measurePreserving_splitPiCoord K j).quasiMeasurePreserving

private lemma quasiMeasurePreserving_prod_pi_hom_add
    {K ι : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K] [MeasurableAdd₂ K]
    [Fintype ι] (j : ι) (ψ : K →ₜ+ K) [ψ.toAddMonoidHom.range.FiniteIndex]
    {rest : K × ({k : ι // k ≠ j} → K) → K} (hrest : Measurable rest) :
    QuasiMeasurePreserving (fun p : K × (ι → K) ↦ ψ (p.2 j) + rest (p.1, fun k ↦ p.2 k.val))
      ((addHaarProb K).prod (Measure.pi fun _ : ι ↦ addHaarProb K)) (addHaarProb K) := by
  have hmeas : Measurable (fun p : K × (ι → K) ↦ ψ (p.2 j) + rest (p.1, fun k ↦ p.2 k.val)) :=
    (ψ.continuous.measurable.comp ((measurable_pi_apply j).comp measurable_snd)).add
      (hrest.comp (measurable_fst.prodMk
        (measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply k.val).comp measurable_snd)))
  refine ⟨hmeas.aemeasurable, Measure.AbsolutelyContinuous.mk fun t ht_meas ht0 ↦ ?_⟩
  rw [Measure.map_apply hmeas ht_meas, Measure.prod_apply (hmeas ht_meas)]
  have hzero : ∀ u₀ : K, (Measure.pi fun _ : ι ↦ addHaarProb K)
      (Prod.mk u₀ ⁻¹' ((fun p : K × (ι → K) ↦
        ψ (p.2 j) + rest (p.1, fun k ↦ p.2 k.val)) ⁻¹' t)) = 0 := fun u₀ ↦
    (quasiMeasurePreserving_pi_hom_add j ψ
      (hrest.comp (measurable_const.prodMk measurable_id))).preimage_null ht0
  simp [hzero]

private lemma integral_pi_hom_add_le
    {K ι : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K] [MeasurableAdd₂ K]
    [Fintype ι] (j : ι) (ψ : K →ₜ+ K) [ψ.toAddMonoidHom.range.FiniteIndex]
    {rest : ({k : ι // k ≠ j} → K) → K} (hrest : Measurable rest)
    {G : K → ℝ} (hG_meas : Measurable G) (hG_nonneg : ∀ v, 0 ≤ G v) (hG_le : ∀ v, G v ≤ 1) :
    (∫ z : ι → K, G (ψ (z j) + rest (fun k ↦ z k.val))
        ∂(Measure.pi fun _ : ι ↦ addHaarProb K)) ≤
      (ψ.toAddMonoidHom.range.index : ℝ) * ∫ v : K, G v ∂(addHaarProb K) := by
  classical
  let f : K × ({k : ι // k ≠ j} → K) → ℝ := fun q ↦ G (ψ q.1 + rest q.2)
  have hf_int : Integrable f
      ((addHaarProb K).prod (Measure.pi fun _ : {k : ι // k ≠ j} ↦ addHaarProb K)) :=
    Integrable.of_bound (hG_meas.comp ((ψ.continuous.measurable.comp measurable_fst).add
      (hrest.comp measurable_snd))).aestronglyMeasurable 1 (Eventually.of_forall fun q ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hG_nonneg _)]; exact hG_le _)
  have hcomp : (∫ z : ι → K, G (ψ (z j) + rest (fun k ↦ z k.val))
      ∂(Measure.pi fun _ : ι ↦ addHaarProb K)) =
      ∫ q : K × ({k : ι // k ≠ j} → K), f q
        ∂((addHaarProb K).prod (Measure.pi fun _ : {k : ι // k ≠ j} ↦ addHaarProb K)) :=
    (measurePreserving_splitPiCoord K j).integral_comp' f
  rw [hcomp, integral_prod_symm f hf_int]
  refine (integral_mono hf_int.integral_prod_right
    (integrable_const ((ψ.toAddMonoidHom.range.index : ℝ) * ∫ v : K, G v ∂(addHaarProb K)))
    fun z' ↦ ?_).trans_eq (by simp)
  have hG_shift_int : Integrable (fun y ↦ G (y + rest z')) (addHaarProb K) :=
    Integrable.of_bound
      (hG_meas.comp (continuous_add_const (rest z')).measurable).aestronglyMeasurable 1
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hG_nonneg _)]; exact hG_le _)
  have hle := integral_comp_le_index_mul ψ (Eventually.of_forall fun y ↦ hG_nonneg _) hG_shift_int
  rwa [integral_addHaarProb_add_right (rest z') G] at hle

private def evalOptContHom {K : Type*} [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] (φ₁ φ₂ : K →ₜ+ K) (r : ℕ) (n : ℕ → ℕ) :
    Option (Fin r) → K →ₜ+ K | none => 0 | some m => compIterContHom φ₁ φ₂ (n m.val) m.val

private lemma evalOptContHom_psi {K : Type*} [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] (φ₁ φ₂ : K →ₜ+ K) (r : ℕ) (o : Option (Fin r)) (x : K) :
    evalOptContHom φ₁ φ₂ r (fun m ↦ r - m) o x =
      evalOptPsi φ₁.toAddMonoidHom φ₂.toAddMonoidHom r o x := by
  cases o with | none => rfl | some m => exact compIterContHom_psi φ₁ φ₂ r m.val x

private lemma evalOptContHom_theta {K : Type*} [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] (φ₁ φ₂ : K →ₜ+ K) (r : ℕ) (o : Option (Fin r)) (x : K) :
    evalOptContHom φ₁ φ₂ r (fun m ↦ r - 1 - m) o x =
      evalOptTheta φ₁.toAddMonoidHom φ₂.toAddMonoidHom r o x := by
  cases o with | none => rfl | some m => exact compIterContHom_theta φ₁ φ₂ r m.val x

private lemma sum_split_coord {ι K : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid K]
    (j : ι) (f : ι → K) :
    (∑ i : ι, f i) = f j + ∑ k : {k : ι // k ≠ j}, f k.val := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ j)]
  congr 1
  exact Finset.sum_subtype (Finset.univ.erase j) (p := fun k : ι ↦ k ≠ j)
    (fun _ ↦ by simp) f

private def brauerRest {K ι : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [Fintype ι] [DecidableEq ι] (φ₁ φ₂ : K →ₜ+ K) (r : ℕ) (n : ℕ → ℕ)
    (f : ι → Option (Fin r)) (j : ι) (z' : {k : ι // k ≠ j} → K) : K :=
  ∑ k : {k : ι // k ≠ j}, evalOptContHom φ₁ φ₂ r n (f k.val) (z' k)

private lemma measurable_brauerRest {K ι : Type*} [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] [MeasurableSpace K] [BorelSpace K] [MeasurableAdd₂ K]
    [Fintype ι] [DecidableEq ι] (φ₁ φ₂ : K →ₜ+ K) (r : ℕ) (n : ℕ → ℕ)
    (f : ι → Option (Fin r)) (j : ι) : Measurable (brauerRest φ₁ φ₂ r n f j) :=
  Finset.measurable_sum _ fun k _ ↦
    (evalOptContHom φ₁ φ₂ r n (f k.val)).continuous.measurable.comp (measurable_pi_apply k)

private abbrev brauerU {K : Type*} [AddCommGroup K] [TopologicalSpace K] (φ₁ φ₂ : K →ₜ+ K)
    (r N : ℕ) (p : BrauerPattern N r) (x : K × (Fin N → K)) : K :=
  evalPatternU φ₁.toAddMonoidHom φ₂.toAddMonoidHom r N p x.1 x.2

private abbrev brauerV {K : Type*} [AddCommGroup K] [TopologicalSpace K] (φ₁ φ₂ : K →ₜ+ K)
    (r N : ℕ) (p : BrauerPattern N r) (z : Fin N → K) : K :=
  evalPatternV φ₁.toAddMonoidHom φ₂.toAddMonoidHom r N p z

private lemma brauerU_measurable {K : Type*} [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] [MeasurableSpace K] [BorelSpace K] [MeasurableAdd₂ K]
    (φ₁ φ₂ : K →ₜ+ K) (r N : ℕ) (p : BrauerPattern N r) :
    Measurable (brauerU φ₁ φ₂ r N p) := by
  have heq : brauerU φ₁ φ₂ r N p = fun x ↦ (if p.1 then x.1 else 0) +
      ∑ j : Fin N, evalOptContHom φ₁ φ₂ r (fun m ↦ r - m) (p.2.1 j) (x.2 j) := by
    ext x; simp only [brauerU, evalPatternU]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ (evalOptContHom_psi φ₁ φ₂ r _ _).symm)
  have hfst : Measurable (fun x : K × (Fin N → K) ↦ if p.1 then x.1 else 0) := by
    cases p.1 <;> [exact measurable_const; exact measurable_fst]
  rw [heq]
  exact hfst.add (Finset.measurable_sum _ fun j _ ↦
    (evalOptContHom φ₁ φ₂ r (fun m ↦ r - m) (p.2.1 j)).continuous.measurable.comp
      ((measurable_pi_apply j).comp measurable_snd))

private lemma brauerV_measurable {K : Type*} [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] [MeasurableSpace K] [BorelSpace K] [MeasurableAdd₂ K]
    (φ₁ φ₂ : K →ₜ+ K) (r N : ℕ) (p : BrauerPattern N r) :
    Measurable (brauerV φ₁ φ₂ r N p) := by
  have heq : brauerV φ₁ φ₂ r N p =
      fun z ↦ ∑ j : Fin N, evalOptContHom φ₁ φ₂ r (fun m ↦ r - 1 - m) (p.2.2 j) (z j) := by
    ext z; exact Finset.sum_congr rfl fun j _ ↦ (evalOptContHom_theta φ₁ φ₂ r _ _).symm
  rw [heq]
  exact Finset.measurable_sum _ fun j _ ↦
    (evalOptContHom φ₁ φ₂ r (fun m ↦ r - 1 - m) (p.2.2 j)).continuous.measurable.comp
      (measurable_pi_apply j)

private lemma icc_prod3_nonneg_le_one {a b c : ℝ}
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (hc : c ∈ Set.Icc 0 1) :
    0 ≤ a * b * c ∧ a * b * c ≤ 1 :=
  ⟨mul_nonneg (mul_nonneg ha.1 hb.1) hc.1,
    (mul_le_of_le_one_right (mul_nonneg ha.1 hb.1) hc.2).trans
      ((mul_le_of_le_one_left hb.1 ha.2).trans hb.2)⟩

private lemma integral_pi_two_hom_add_le
    {K ι : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K] [MeasurableAdd₂ K]
    [Fintype ι] (i_u i_v : ι) (hne : i_u ≠ i_v) (ψu θv : K →ₜ+ K)
    [ψu.toAddMonoidHom.range.FiniteIndex] [θv.toAddMonoidHom.range.FiniteIndex]
    {uRest : ({k : ι // k ≠ i_u} → K) → K} (huRest : Measurable uRest)
    {vRest : ({k : ι // k ≠ i_u} → K) → K} (hvRest : Measurable vRest)
    {vRest2 : ({k : {k : ι // k ≠ i_u} // k ≠ ⟨i_v, hne.symm⟩} → K) → K}
    (hvRest2 : Measurable vRest2)
    (hv_eq : ∀ z' : {k : ι // k ≠ i_u} → K,
      vRest z' = θv (z' ⟨i_v, hne.symm⟩) + vRest2 (fun k ↦ z' k.val))
    {Φ : K → K → ℝ} (hΦ_meas : Measurable (Function.uncurry Φ))
    (hΦ_bnd : ∀ u v, 0 ≤ Φ u v ∧ Φ u v ≤ 1) :
    (∫ z : ι → K, Φ (ψu (z i_u) + uRest (fun k ↦ z k.val)) (vRest (fun k ↦ z k.val))
        ∂(Measure.pi fun _ : ι ↦ addHaarProb K)) ≤
      (ψu.toAddMonoidHom.range.index : ℝ) * (θv.toAddMonoidHom.range.index : ℝ) *
        ∫ v : K, ∫ u : K, Φ u v ∂(addHaarProb K) ∂(addHaarProb K) := by
  classical
  let G : K → ℝ := fun v ↦ ∫ u : K, Φ u v ∂(addHaarProb K)
  have hG_meas : Measurable G := hΦ_meas.stronglyMeasurable.integral_prod_left.measurable
  have hG_nonneg : ∀ v, 0 ≤ G v := fun v ↦ integral_nonneg fun u ↦ (hΦ_bnd u v).1
  have hG_le : ∀ v, G v ≤ 1 := fun v ↦
    (integral_mono_of_nonneg (Eventually.of_forall fun u ↦ (hΦ_bnd u v).1)
      (integrable_const 1) (Eventually.of_forall fun u ↦ (hΦ_bnd u v).2)).trans (by simp)
  let f2 : K × ({k : ι // k ≠ i_u} → K) → ℝ := fun q ↦ Φ (ψu q.1 + uRest q.2) (vRest q.2)
  have hf2_int : Integrable f2
      ((addHaarProb K).prod (Measure.pi fun _ : {k : ι // k ≠ i_u} ↦ addHaarProb K)) :=
    Integrable.of_bound (hΦ_meas.comp (Measurable.prodMk
      ((ψu.continuous.measurable.comp measurable_fst).add (huRest.comp measurable_snd))
      (hvRest.comp measurable_snd))).aestronglyMeasurable 1 (Eventually.of_forall fun q ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hΦ_bnd _ _).1]; exact (hΦ_bnd _ _).2)
  have hcomp2 : (∫ z : ι → K, Φ (ψu (z i_u) + uRest (fun k ↦ z k.val)) (vRest (fun k ↦ z k.val))
        ∂(Measure.pi fun _ : ι ↦ addHaarProb K)) =
      ∫ q, f2 q ∂((addHaarProb K).prod (Measure.pi fun _ ↦ addHaarProb K)) :=
    (measurePreserving_splitPiCoord K i_u).integral_comp' f2
  rw [hcomp2, integral_prod_symm f2 hf2_int]
  have hG_int : Integrable (fun z' ↦ (ψu.toAddMonoidHom.range.index : ℝ) * G (vRest z'))
      (Measure.pi fun _ : {k : ι // k ≠ i_u} ↦ addHaarProb K) :=
    Integrable.of_bound (measurable_const.mul (hG_meas.comp hvRest)).aestronglyMeasurable
      (ψu.toAddMonoidHom.range.index : ℝ)
      (Eventually.of_forall fun z' ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (hG_nonneg _))]
        exact mul_le_of_le_one_right (Nat.cast_nonneg _) (hG_le _))
  have houter2 := (integral_mono hf2_int.integral_prod_right hG_int fun z' ↦ by
    have hshift_int : Integrable (fun y ↦ Φ (y + uRest z') (vRest z')) (addHaarProb K) :=
      Integrable.of_bound (hΦ_meas.comp ((continuous_add_const (uRest z')).measurable.prodMk
        measurable_const)).aestronglyMeasurable 1 (Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hΦ_bnd _ _).1]; exact (hΦ_bnd _ _).2)
    have hle := integral_comp_le_index_mul ψu
      (Eventually.of_forall fun y ↦ (hΦ_bnd _ _).1) hshift_int
    rwa [integral_addHaarProb_add_right (uRest z') (fun y ↦ Φ y (vRest z'))] at hle).trans_eq
    (integral_const_mul _ _)
  have hpi2 := integral_pi_hom_add_le (⟨i_v, hne.symm⟩ : {k : ι // k ≠ i_u})
    θv hvRest2 hG_meas hG_nonneg hG_le
  simp_rw [← hv_eq] at hpi2; rw [mul_assoc]
  exact houter2.trans (mul_le_mul_of_nonneg_left hpi2 (Nat.cast_nonneg _))

private lemma brauerPattern_qmp_and_integral_le
    {K : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K] [MeasurableAdd₂ K]
    {r m₁ m₂ N : ℕ} (φ₁ φ₂ : K →ₜ+ K) [φ₁.toAddMonoidHom.range.FiniteIndex]
    [φ₂.toAddMonoidHom.range.FiniteIndex] (hcomm : φ₁.comp φ₂ = φ₂.comp φ₁)
    (hm₁ : φ₁.toAddMonoidHom.range.index ≤ m₁) (hm₂ : φ₂.toAddMonoidHom.range.index ≤ m₂)
    {ρ : K → ℝ} (hρ_meas : Measurable ρ) (hρ_Icc : ∀ x, ρ x ∈ Set.Icc (0 : ℝ) 1)
    (p : BrauerPattern N r) (hp : IsAdmissiblePattern N r p) :
    let μ := (addHaarProb K).prod (Measure.pi fun _ : Fin N ↦ addHaarProb K)
    QuasiMeasurePreserving (fun x ↦ φ₂ (brauerV φ₁ φ₂ r N p x.2)) μ (addHaarProb K) ∧
    QuasiMeasurePreserving (brauerU φ₁ φ₂ r N p) μ (addHaarProb K) ∧
    QuasiMeasurePreserving (fun x ↦ brauerU φ₁ φ₂ r N p x + φ₁ (brauerV φ₁ φ₂ r N p x.2)) μ
      (addHaarProb K) ∧
    (∫ x : K × (Fin N → K), ρ (φ₂ (brauerV φ₁ φ₂ r N p x.2)) * ρ (brauerU φ₁ φ₂ r N p x) *
        ρ (brauerU φ₁ φ₂ r N p x + φ₁ (brauerV φ₁ φ₂ r N p x.2)) ∂μ) ≤
      ((m₁ * m₂ : ℕ) : ℝ) ^ (2 * r) *
        ∫ v : K, ∫ u : K, ρ (φ₂ v) * ρ u * ρ (u + φ₁ v) ∂(addHaarProb K) ∂(addHaarProb K) := by
  intro μ
  obtain ⟨hdisj, ⟨i_v, hi_v⟩, hu_ne⟩ := hp
  obtain ⟨m_v, hm_v⟩ := Option.isSome_iff_exists.mp hi_v
  have hu_iv_none : p.2.1 i_v = none := by
    by_contra hne; exact hdisj i_v ⟨Option.isSome_iff_ne_none.mpr hne, hi_v⟩
  have hθv_fi := finiteIndex_and_index_compIterContHom_le φ₁ φ₂ hm₁ hm₂
    (by omega : r - 1 - m_v.val ≤ r) m_v.isLt.le
  have := hθv_fi.1
  have := (finiteIndex_and_index_compIterContHom_le φ₁ φ₂ hm₁ hm₂
      (Nat.sub_le r m_v.val) m_v.isLt.le).1
  have :=
    (finiteIndex_and_index_compIterContHom_le φ₁ φ₂ hm₁ hm₂ (Nat.sub_le r (m_v.val + 1)) m_v.isLt).1
  have hcomm_add : φ₁.toAddMonoidHom.comp φ₂.toAddMonoidHom =
      φ₂.toAddMonoidHom.comp φ₁.toAddMonoidHom :=
    AddMonoidHom.ext fun x ↦ DFunLike.congr_fun hcomm x
  let θv := compIterContHom φ₁ φ₂ (r - 1 - m_v.val) m_v.val
  let ψv := compIterContHom φ₁ φ₂ (r - m_v.val) m_v.val
  let ψv1 := compIterContHom φ₁ φ₂ (r - (m_v.val + 1)) (m_v.val + 1)
  let vRest := brauerRest φ₁ φ₂ r (fun m ↦ r - 1 - m) p.2.2 i_v
  have hvRest_meas := measurable_brauerRest φ₁ φ₂ r (fun m ↦ r - 1 - m) p.2.2 i_v
  have hv_split : ∀ z : Fin N → K, brauerV φ₁ φ₂ r N p z = θv (z i_v) + vRest (fun k ↦ z k.val) :=
    fun z ↦ by
      simp only [brauerV, evalPatternV, vRest, brauerRest]
      rw [sum_split_coord i_v]; congr 1
      · rw [hm_v, evalOptTheta, ← compIterContHom_theta]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        exact (evalOptContHom_theta φ₁ φ₂ r _ _).symm
  have hqmp_v :
      QuasiMeasurePreserving (fun x ↦ φ₂ (brauerV φ₁ φ₂ r N p x.2)) μ (addHaarProb K) := by
    have heq : (fun x : K × (Fin N → K) ↦ φ₂ (brauerV φ₁ φ₂ r N p x.2)) =
        fun x ↦ ψv1 (x.2 i_v) + φ₂ (vRest (fun k ↦ x.2 k.val)) := funext fun x ↦ by
      rw [hv_split x.2, map_add]; congr 1
      have hcomp := congrArg (fun f : K →+ K ↦ f (x.2 i_v))
          (comp_thetaAddHom_snd hcomm_add r m_v.val)
      rw [AddMonoidHom.comp_apply, ← compIterContHom_theta, ← compIterContHom_psi] at hcomp
      exact hcomp
    rw [heq]
    exact (quasiMeasurePreserving_pi_hom_add i_v ψv1
      (φ₂.continuous.measurable.comp hvRest_meas)).comp measurePreserving_snd.quasiMeasurePreserving
  let uRest_iv : K × ({k : Fin N // k ≠ i_v} → K) → K :=
    fun q ↦ (if p.1 then q.1 else 0) + brauerRest φ₁ φ₂ r (fun m ↦ r - m) p.2.1 i_v q.2
  have hu0_iv_meas :
      Measurable (fun q : K × ({k : Fin N // k ≠ i_v} → K) ↦ if p.1 then q.1 else 0) := by
    cases p.1 <;> [exact measurable_const; exact measurable_fst]
  have huRest_iv_meas : Measurable uRest_iv :=
    hu0_iv_meas.add ((measurable_brauerRest φ₁ φ₂ r (fun m ↦ r - m) p.2.1 i_v).comp measurable_snd)
  have hqmp_sum : QuasiMeasurePreserving
      (fun x ↦ brauerU φ₁ φ₂ r N p x + φ₁ (brauerV φ₁ φ₂ r N p x.2)) μ (addHaarProb K) := by
    have heq : (fun x : K × (Fin N → K) ↦ brauerU φ₁ φ₂ r N p x + φ₁ (brauerV φ₁ φ₂ r N p x.2)) =
        fun x ↦ ψv (x.2 i_v) + (uRest_iv (x.1, fun k ↦ x.2 k.val) +
          φ₁ (vRest (fun k ↦ x.2 k.val))) := funext fun x ↦ by
      have hu_split : brauerU φ₁ φ₂ r N p x = uRest_iv (x.1, fun k ↦ x.2 k.val) := by
        simp only [brauerU, evalPatternU, uRest_iv, brauerRest]; congr 1
        rw [sum_split_coord i_v, hu_iv_none, evalOptPsi, AddMonoidHom.zero_apply, zero_add]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        exact (evalOptContHom_psi φ₁ φ₂ r _ _).symm
      rw [hu_split, hv_split x.2, map_add, show φ₁ (θv (x.2 i_v)) = ψv (x.2 i_v) by
        have hcomp := congrArg (fun f : K →+ K ↦ f (x.2 i_v))
          (comp_thetaAddHom_fst φ₁.toAddMonoidHom φ₂.toAddMonoidHom m_v.isLt)
        rw [AddMonoidHom.comp_apply, ← compIterContHom_theta, ← compIterContHom_psi] at hcomp
        exact hcomp]
      abel
    rw [heq]
    exact quasiMeasurePreserving_prod_pi_hom_add i_v ψv
      (huRest_iv_meas.add (φ₁.continuous.measurable.comp (hvRest_meas.comp measurable_snd)))
  let Φ : K → K → ℝ := fun u v ↦ ρ (φ₂ v) * ρ u * ρ (u + φ₁ v)
  have hΦ_meas : Measurable (Function.uncurry Φ) :=
    ((hρ_meas.comp (φ₂.continuous.measurable.comp measurable_snd)).mul
      (hρ_meas.comp measurable_fst)).mul
      (hρ_meas.comp (measurable_fst.add (φ₁.continuous.measurable.comp measurable_snd)))
  have hΦ_bnd : ∀ u v, 0 ≤ Φ u v ∧ Φ u v ≤ 1 :=
    fun u v ↦ icc_prod3_nonneg_le_one (hρ_Icc _) (hρ_Icc _) (hρ_Icc _)
  let G : K → ℝ := fun v ↦ ∫ u : K, Φ u v ∂(addHaarProb K)
  have huM := brauerU_measurable φ₁ φ₂ r N p
  have hvM : Measurable (fun x : K × (Fin N → K) ↦ brauerV φ₁ φ₂ r N p x.2) :=
    (brauerV_measurable φ₁ φ₂ r N p).comp measurable_snd
  have hint_prod : Integrable (fun x : K × (Fin N → K) ↦
      ρ (φ₂ (brauerV φ₁ φ₂ r N p x.2)) * ρ (brauerU φ₁ φ₂ r N p x) *
        ρ (brauerU φ₁ φ₂ r N p x + φ₁ (brauerV φ₁ φ₂ r N p x.2))) μ :=
    Integrable.of_bound
      (((hρ_meas.comp (φ₂.continuous.measurable.comp hvM)).mul (hρ_meas.comp huM)).mul
        (hρ_meas.comp (huM.add (φ₁.continuous.measurable.comp hvM)))).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hΦ_bnd _ _).1]; exact (hΦ_bnd _ _).2)
  have hm₁₂_ge_one : 1 ≤ m₁ * m₂ :=
    Nat.mul_pos (lt_of_lt_of_le φ₁.toAddMonoidHom.range.index_pos hm₁)
      (lt_of_lt_of_le φ₂.toAddMonoidHom.range.index_pos hm₂)
  by_cases hp1 : p.1 = true
  · have hu_sum : ∀ x : K × (Fin N → K), brauerU φ₁ φ₂ r N p x =
        x.1 + ∑ j : Fin N, evalOptContHom φ₁ φ₂ r (fun m ↦ r - m) (p.2.1 j) (x.2 j) := fun x ↦ by
      simp only [brauerU, evalPatternU, hp1, ↓reduceIte]; congr 1
      exact Finset.sum_congr rfl fun j _ ↦ (evalOptContHom_psi φ₁ φ₂ r _ _).symm
    have : (ContinuousAddMonoidHom.id K).toAddMonoidHom.range.FiniteIndex :=
      AddSubgroup.finiteIndex_iff.mpr (by
        rw [show (ContinuousAddMonoidHom.id K).toAddMonoidHom.range = ⊤ by
          ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨x, rfl⟩⟩, AddSubgroup.index_top]; norm_num)
    refine ⟨hqmp_v, ?_, hqmp_sum, ?_⟩
    · rw [funext hu_sum]
      exact quasiMeasurePreserving_add_of_finiteIndex (ContinuousAddMonoidHom.id K)
        (Finset.measurable_sum _ fun j _ ↦
          (evalOptContHom φ₁ φ₂ r (fun m ↦ r - m) (p.2.1 j)).continuous.measurable.comp
            (measurable_pi_apply j))
    · rw [integral_prod_symm _ hint_prod]
      have hlhs_eq : (∫ z : Fin N → K, ∫ u₀ : K,
            ρ (φ₂ (brauerV φ₁ φ₂ r N p z)) * ρ (brauerU φ₁ φ₂ r N p (u₀, z)) *
              ρ (brauerU φ₁ φ₂ r N p (u₀, z) + φ₁ (brauerV φ₁ φ₂ r N p z))
              ∂(addHaarProb K) ∂(Measure.pi fun _ ↦ addHaarProb K)) =
          ∫ z : Fin N → K, G (θv (z i_v) + vRest (fun k ↦ z k.val))
            ∂(Measure.pi fun _ ↦ addHaarProb K) :=
        integral_congr_ae (Eventually.of_forall fun z ↦ by
          have hin : (fun u₀ : K ↦ ρ (φ₂ (brauerV φ₁ φ₂ r N p z)) *
              ρ (brauerU φ₁ φ₂ r N p (u₀, z)) *
              ρ (brauerU φ₁ φ₂ r N p (u₀, z) + φ₁ (brauerV φ₁ φ₂ r N p z))) =
              fun u₀ ↦ Φ (u₀ + ∑ j : Fin N, evalOptContHom φ₁ φ₂ r (fun m ↦ r - m) (p.2.1 j) (z j))
                (brauerV φ₁ φ₂ r N p z) := funext fun u₀ ↦ by
            dsimp only [Φ]; rw [hu_sum (u₀, z)]
          dsimp only
          rw [hin, integral_addHaarProb_add_right _ (fun u ↦ Φ u (brauerV φ₁ φ₂ r N p z)),
            hv_split z])
      rw [hlhs_eq]
      refine (integral_pi_hom_add_le i_v θv hvRest_meas
        hΦ_meas.stronglyMeasurable.integral_prod_left.measurable
        (fun v ↦ integral_nonneg fun u ↦ (hΦ_bnd u v).1)
        (fun v ↦ (integral_mono_of_nonneg (Eventually.of_forall fun u ↦ (hΦ_bnd u v).1)
          (integrable_const 1) (Eventually.of_forall fun u ↦ (hΦ_bnd u v).2)).trans
            (by simp))).trans
        (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun v ↦ integral_nonneg fun u ↦
          (hΦ_bnd u v).1))
      exact_mod_cast hθv_fi.2.trans (Nat.pow_le_pow_right hm₁₂_ge_one (by omega))
  · obtain ⟨i_u, hi_u⟩ := hu_ne.resolve_left hp1
    obtain ⟨m_u, hm_u⟩ := Option.isSome_iff_exists.mp hi_u
    have hp1_f : p.1 = false := Bool.eq_false_iff.mpr hp1
    let ψu := compIterContHom φ₁ φ₂ (r - m_u.val) m_u.val
    have hψu_fi :=
      finiteIndex_and_index_compIterContHom_le φ₁ φ₂ hm₁ hm₂ (Nat.sub_le r m_u.val) m_u.isLt.le
    have := hψu_fi.1
    have hne_uv : i_u ≠ i_v := fun h ↦ by rw [h, hu_iv_none] at hm_u; cases hm_u
    have hv_iu_none : p.2.2 i_u = none := by
      by_contra hne; exact hdisj i_u ⟨hi_u, Option.isSome_iff_ne_none.mpr hne⟩
    let uRest_iu := brauerRest φ₁ φ₂ r (fun m ↦ r - m) p.2.1 i_u
    let vRest_iu := brauerRest φ₁ φ₂ r (fun m ↦ r - 1 - m) p.2.2 i_u
    have huRest_iu_meas := measurable_brauerRest φ₁ φ₂ r (fun m ↦ r - m) p.2.1 i_u
    have hvRest_iu_meas := measurable_brauerRest φ₁ φ₂ r (fun m ↦ r - 1 - m) p.2.2 i_u
    have hu_split : ∀ x : K × (Fin N → K),
        brauerU φ₁ φ₂ r N p x = ψu (x.2 i_u) + uRest_iu (fun k ↦ x.2 k.val) := fun x ↦ by
      simp only [brauerU, evalPatternU, hp1_f, Bool.false_eq_true, ↓reduceIte, zero_add,
        uRest_iu, brauerRest]
      rw [sum_split_coord i_u]; congr 1
      · rw [hm_u, evalOptPsi, ← compIterContHom_psi]
      · exact Finset.sum_congr rfl fun k _ ↦ (evalOptContHom_psi φ₁ φ₂ r _ _).symm
    have hv_iu_split : ∀ z : Fin N → K, brauerV φ₁ φ₂ r N p z = vRest_iu (fun k ↦ z k.val) :=
      fun z ↦ by
        simp only [brauerV, evalPatternV, vRest_iu, brauerRest]
        rw [sum_split_coord i_u, hv_iu_none, evalOptTheta, AddMonoidHom.zero_apply, zero_add]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        exact (evalOptContHom_theta φ₁ φ₂ r _ _).symm
    refine ⟨hqmp_v, ?_, hqmp_sum, ?_⟩
    · rw [funext hu_split]
      exact (quasiMeasurePreserving_pi_hom_add i_u ψu huRest_iu_meas).comp
        measurePreserving_snd.quasiMeasurePreserving
    · rw [integral_prod_symm _ hint_prod]
      have hlhs_const : (∫ z : Fin N → K, ∫ u₀ : K,
            ρ (φ₂ (brauerV φ₁ φ₂ r N p z)) * ρ (brauerU φ₁ φ₂ r N p (u₀, z)) *
              ρ (brauerU φ₁ φ₂ r N p (u₀, z) + φ₁ (brauerV φ₁ φ₂ r N p z))
              ∂(addHaarProb K) ∂(Measure.pi fun _ ↦ addHaarProb K)) =
          ∫ z : Fin N → K, Φ (ψu (z i_u) + uRest_iu (fun k ↦ z k.val)) (vRest_iu (fun k ↦ z k.val))
            ∂(Measure.pi fun _ ↦ addHaarProb K) :=
        integral_congr_ae (Eventually.of_forall fun z ↦ by
          have hcon : (fun u₀ : K ↦ ρ (φ₂ (brauerV φ₁ φ₂ r N p z)) *
              ρ (brauerU φ₁ φ₂ r N p (u₀, z)) *
              ρ (brauerU φ₁ φ₂ r N p (u₀, z) + φ₁ (brauerV φ₁ φ₂ r N p z))) =
              fun _ ↦ Φ (ψu (z i_u) + uRest_iu (fun k ↦ z k.val)) (vRest_iu (fun k ↦ z k.val)) := by
            ext u₀; dsimp only [Φ]; rw [← hu_split (u₀, z), hv_iu_split z]
          dsimp only; rw [hcon, integral_const, smul_eq_mul, measureReal_def, measure_univ]; simp)
      rw [hlhs_const]
      let iv' : {k : Fin N // k ≠ i_u} := ⟨i_v, hne_uv.symm⟩
      let vRest2 := brauerRest φ₁ φ₂ r (fun m ↦ r - 1 - m) (fun k ↦ p.2.2 k.val) iv'
      have hvRest2_meas :=
          measurable_brauerRest φ₁ φ₂ r (fun m ↦ r - 1 - m) (fun k ↦ p.2.2 k.val) iv'
      have hv_iu_split2 : ∀ z' : {k : Fin N // k ≠ i_u} → K,
          vRest_iu z' = θv (z' iv') + vRest2 (fun k ↦ z' k.val) := fun z' ↦ by
        simp only [vRest_iu, vRest2, brauerRest]
        rw [sum_split_coord iv']; congr 1
        change evalOptContHom φ₁ φ₂ r (fun m ↦ r - 1 - m) (p.2.2 i_v) (z' iv') = _; rw [hm_v]; rfl
      refine (integral_pi_two_hom_add_le i_u i_v hne_uv ψu θv huRest_iu_meas hvRest_iu_meas
        hvRest2_meas hv_iu_split2 hΦ_meas hΦ_bnd).trans (mul_le_mul_of_nonneg_right ?_
          (integral_nonneg fun v ↦ integral_nonneg fun u ↦ (hΦ_bnd u v).1))
      have h1 : (ψu.toAddMonoidHom.range.index : ℝ) ≤ ((m₁ * m₂ : ℕ) : ℝ) ^ r := by
        exact_mod_cast hψu_fi.2
      have h2 : (θv.toAddMonoidHom.range.index : ℝ) ≤ ((m₁ * m₂ : ℕ) : ℝ) ^ r := by
        exact_mod_cast hθv_fi.2
      calc (ψu.toAddMonoidHom.range.index : ℝ) * (θv.toAddMonoidHom.range.index : ℝ)
          ≤ ((m₁ * m₂ : ℕ) : ℝ) ^ r * ((m₁ * m₂ : ℕ) : ℝ) ^ r :=
            mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
        _ = ((m₁ * m₂ : ℕ) : ℝ) ^ (2 * r) := by rw [← pow_add, show r + r = 2 * r by omega]

private def pickColor {K : Type*} {r : ℕ} (hr : 0 < r) (ρ : Fin r → K → ℝ) :
    List (Fin r) → K → Fin r
  | [], _ => ⟨0, hr⟩ | i :: l, x => if 1 / (r : ℝ) ≤ ρ i x then i else pickColor hr ρ l x

private lemma pickColor_spec {K : Type*} {r : ℕ} (hr : 0 < r) (ρ : Fin r → K → ℝ) (x : K) :
    ∀ l : List (Fin r), (∃ i ∈ l, 1 / (r : ℝ) ≤ ρ i x) → 1 / (r : ℝ) ≤ ρ (pickColor hr ρ l x) x
  | [], ⟨_, hi, _⟩ => by simp at hi
  | i :: l, ⟨j, hj, hle⟩ => by
    dsimp only [pickColor]; split_ifs with h
    · exact h
    · rcases List.mem_cons.mp hj with rfl | hj'
      · exact absurd hle h
      · exact pickColor_spec hr ρ x l ⟨j, hj', hle⟩

private noncomputable def brauerZeroBound (r m₁ m₂ : ℕ) : ℝ :=
  1 / ((r : ℝ) ^ 4 * (Fintype.card (BrauerPattern (brauerDim r) r) : ℝ) *
    ((m₁ * m₂ : ℕ) : ℝ) ^ (2 * r))

private lemma brauerZeroBound_pos {r m₁ m₂ : ℕ} (hr : 0 < r) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    0 < brauerZeroBound r m₁ m₂ := by
  have hrR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have : Inhabited (BrauerPattern (brauerDim r) r) := ⟨(false, fun _ ↦ none, fun _ ↦ none)⟩
  have hpatR : (0 : ℝ) < (Fintype.card (BrauerPattern (brauerDim r) r) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hmR : (0 : ℝ) < ((m₁ * m₂ : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hm₁ hm₂)
  dsimp only [brauerZeroBound]; positivity

private lemma exists_containsBohrSetOfRank_brauer_integral_of_measurableAdd₂
    {K : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K] [MeasurableAdd₂ K]
    {r m₁ m₂ : ℕ} (hr : 0 < r) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (φ₁ φ₂ : K →ₜ+ K) [φ₁.toAddMonoidHom.range.FiniteIndex]
    [φ₂.toAddMonoidHom.range.FiniteIndex] (hcomm : φ₁.comp φ₂ = φ₂.comp φ₁)
    (hm₁_le : φ₁.toAddMonoidHom.range.index ≤ m₁) (hm₂_le : φ₂.toAddMonoidHom.range.index ≤ m₂)
    (ρ : Fin r → K → ℝ) (hρ_meas : ∀ i, Measurable (ρ i))
    (hρ_Icc : ∀ i x, ρ i x ∈ Set.Icc (0 : ℝ) 1)
    (hρ_sum : ∀ᵐ x ∂(addHaarProb K), (1 : ℝ) ≤ ∑ i, ρ i x) :
    ∃ i : Fin r, ContainsBohrSetOfRank
      ⌊36 * (m₁ : ℝ) / (brauerZeroBound r m₁ m₂) ^ 2⌋₊ (brauerZeroBound r m₁ m₂ / 3)
      {w : K | 0 < ∫ v, ∫ u, ρ i (φ₂ v) * ρ i (w + u) * ρ i (u + φ₁ v)
        ∂(addHaarProb K) ∂(addHaarProb K)} := by
  classical
  let N := brauerDim r; let μ := (addHaarProb K).prod (Measure.pi fun _ : Fin N ↦ addHaarProb K)
  let c : K → Fin r := pickColor hr ρ (List.finRange r)
  let B₀ : Set K := {x : K | (1 : ℝ) ≤ ∑ i, ρ i x}
  have hc_good : ∀ x ∈ B₀, 1 / (r : ℝ) ≤ ρ (c x) x := fun x hx ↦ by
    refine pickColor_spec hr ρ x (List.finRange r) ?_
    by_contra hall; push Not at hall
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    have hlt := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hr⟩⟩)
      fun i _ ↦ hall i (List.mem_finRange i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel hr_pos.ne'] at hlt
    exact absurd hx (not_le.mpr hlt)
  let pats := admissiblePatterns N r
  have hpats_mem : ∀ p, p ∈ pats ↔ IsAdmissiblePattern N r p := fun p ↦ by
    simp [pats, admissiblePatterns]
  have hpats_ae : ∀ᵐ x : K × (Fin N → K) ∂μ, ∀ p ∈ pats,
      φ₂ (brauerV φ₁ φ₂ r N p x.2) ∈ B₀ ∧ brauerU φ₁ φ₂ r N p x ∈ B₀ ∧
        brauerU φ₁ φ₂ r N p x + φ₁ (brauerV φ₁ φ₂ r N p x.2) ∈ B₀ := by
    rw [ae_all_iff]; intro p
    by_cases hp : p ∈ pats
    · obtain ⟨hq1, hq2, hq3, _⟩ := brauerPattern_qmp_and_integral_le φ₁ φ₂ hcomm hm₁_le hm₂_le
        (hρ_meas ⟨0, hr⟩) (hρ_Icc ⟨0, hr⟩) p ((hpats_mem p).mp hp)
      filter_upwards [hq1.ae hρ_sum, hq2.ae hρ_sum, hq3.ae hρ_sum] with x h1 h2 h3 _
      exact ⟨h1, h2, h3⟩
    · exact Eventually.of_forall fun _ h ↦ absurd h hp
  let R₀ : Fin r → ℝ := fun i ↦
    ∫ v : K, ∫ u : K, ρ i (φ₂ v) * ρ i u * ρ i (u + φ₁ v) ∂(addHaarProb K) ∂(addHaarProb K)
  have hcomm_add : φ₁.toAddMonoidHom.comp φ₂.toAddMonoidHom =
      φ₂.toAddMonoidHom.comp φ₁.toAddMonoidHom :=
    AddMonoidHom.ext fun x ↦ DFunLike.congr_fun hcomm x
  let termFn : Fin r → BrauerPattern N r → K × (Fin N → K) → ℝ := fun i p x ↦
    ρ i (φ₂ (brauerV φ₁ φ₂ r N p x.2)) * ρ i (brauerU φ₁ φ₂ r N p x) *
      ρ i (brauerU φ₁ φ₂ r N p x + φ₁ (brauerV φ₁ φ₂ r N p x.2))
  have hterm_bnd : ∀ i p x, 0 ≤ termFn i p x ∧ termFn i p x ≤ 1 := fun i p x ↦
    icc_prod3_nonneg_le_one (hρ_Icc _ _) (hρ_Icc _ _) (hρ_Icc _ _)
  have hterm_int : ∀ i p, Integrable (termFn i p) μ := fun i p ↦ by
    have huM := brauerU_measurable φ₁ φ₂ r N p
    have hvM : Measurable (fun x : K × (Fin N → K) ↦ brauerV φ₁ φ₂ r N p x.2) :=
      (brauerV_measurable φ₁ φ₂ r N p).comp measurable_snd
    exact Integrable.of_bound
      (((hρ_meas i).comp (φ₂.continuous.measurable.comp hvM)).mul ((hρ_meas i).comp huM) |>.mul
        ((hρ_meas i).comp (huM.add (φ₁.continuous.measurable.comp hvM)))).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hterm_bnd i p x).1]; exact (hterm_bnd i p x).2)
  have hpt_ae : ∀ᵐ x : K × (Fin N → K) ∂μ,
      (1 / (r : ℝ)) ^ 3 ≤ ∑ i : Fin r, ∑ p ∈ pats, termFn i p x := by
    filter_upwards [hpats_ae] with x hx
    obtain ⟨useU0, uIdx, vIdx, hdisj, hv_some, hu_ne, hp1, hp2⟩ :=
      exists_brauer_triple_at_dim φ₁.toAddMonoidHom φ₂.toAddMonoidHom hcomm_add hr c x.1 x.2
    let p : BrauerPattern N r := (useU0, uIdx, vIdx)
    have hp_valid : IsAdmissiblePattern N r p := ⟨hdisj, hv_some, hu_ne⟩
    have hu_eq : (if useU0 then x.1 else 0) + ∑ j, (uIdx j).elim 0
        (fun m ↦ (iterAddHom φ₁.toAddMonoidHom (r - m.val)).comp
          (iterAddHom φ₂.toAddMonoidHom m.val)) (x.2 j) = brauerU φ₁ φ₂ r N p x :=
      congrArg _ (Finset.sum_congr rfl fun j _ ↦ by dsimp only [p]; cases uIdx j <;> rfl)
    have hv_eq : ∑ j, (vIdx j).elim 0
        (fun m ↦ (iterAddHom φ₁.toAddMonoidHom (r - 1 - m.val)).comp
          (iterAddHom φ₂.toAddMonoidHom m.val)) (x.2 j) = brauerV φ₁ φ₂ r N p x.2 :=
      Finset.sum_congr rfl fun j _ ↦ by dsimp only [p]; cases vIdx j <;> rfl
    rw [hu_eq, hv_eq] at hp1 hp2
    have hp_mem : p ∈ pats := (hpats_mem p).mpr hp_valid
    obtain ⟨hb1, hb2, hb3⟩ := hx p hp_mem
    let i₀ := c (brauerU φ₁ φ₂ r N p x)
    have h1 : 1 / (r : ℝ) ≤ ρ i₀ (φ₂ (brauerV φ₁ φ₂ r N p x.2)) := by
      have hi1 : c (φ₂ (brauerV φ₁ φ₂ r N p x.2)) = i₀ := hp1; rw [← hi1]; exact hc_good _ hb1
    have h2 : 1 / (r : ℝ) ≤ ρ i₀ (brauerU φ₁ φ₂ r N p x) := hc_good _ hb2
    have h3 : 1 / (r : ℝ) ≤ ρ i₀ (brauerU φ₁ φ₂ r N p x + φ₁ (brauerV φ₁ φ₂ r N p x.2)) := by
      have hi2 : c (brauerU φ₁ φ₂ r N p x + φ₁ (brauerV φ₁ φ₂ r N p x.2)) = i₀ := hp2
      rw [← hi2]; exact hc_good _ hb3
    have hterm_le : (1 / (r : ℝ)) ^ 3 ≤ termFn i₀ p x := by
      have hr0 : (0 : ℝ) ≤ 1 / (r : ℝ) := by positivity
      calc (1 / (r : ℝ)) ^ 3 = (1 / (r : ℝ)) * (1 / (r : ℝ)) * (1 / (r : ℝ)) := by ring
        _ ≤ _ := mul_le_mul (mul_le_mul h1 h2 hr0 (hρ_Icc _ _).1) h3 hr0
            (mul_nonneg (hρ_Icc _ _).1 (hρ_Icc _ _).1)
    exact hterm_le.trans <| (Finset.single_le_sum (fun p' _ ↦ (hterm_bnd i₀ p' x).1) hp_mem).trans
      (Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun p' _ ↦ (hterm_bnd i p' x).1)
        (Finset.mem_univ i₀))
  have hint_sum : Integrable (fun x : K × (Fin N → K) ↦ ∑ i : Fin r, ∑ p ∈ pats, termFn i p x) μ :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun p _ ↦ hterm_int i p
  have hsum_pats : (1 / (r : ℝ)) ^ 3 ≤
      ((Fintype.card (BrauerPattern N r) : ℝ) * ((m₁ * m₂ : ℕ) : ℝ) ^ (2 * r)) *
        ∑ i : Fin r, R₀ i := calc
    (1 / (r : ℝ)) ^ 3 = ∫ _ : K × (Fin N → K), (1 / (r : ℝ)) ^ 3 ∂μ := by simp
      _ ≤ ∫ x : K × (Fin N → K), ∑ i : Fin r, ∑ p ∈ pats, termFn i p x ∂μ :=
          integral_mono_ae (integrable_const _) hint_sum hpt_ae
      _ = ∑ i : Fin r, ∑ p ∈ pats, ∫ x : K × (Fin N → K), termFn i p x ∂μ := by
          rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun p _ ↦ hterm_int i p]
          exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun p _ ↦ hterm_int i p
      _ ≤ ∑ i : Fin r, ∑ _ ∈ pats, ((m₁ * m₂ : ℕ) : ℝ) ^ (2 * r) * R₀ i :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun p hp ↦
            (brauerPattern_qmp_and_integral_le φ₁ φ₂ hcomm hm₁_le hm₂_le (hρ_meas i) (hρ_Icc i) p
              ((hpats_mem p).mp hp)).2.2.2
      _ = (pats.card : ℝ) * (((m₁ * m₂ : ℕ) : ℝ) ^ (2 * r) * ∑ i : Fin r, R₀ i) := by
          simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      _ ≤ ((Fintype.card (BrauerPattern N r) : ℝ) * ((m₁ * m₂ : ℕ) : ℝ) ^ (2 * r)) *
            ∑ i : Fin r, R₀ i := by
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ ↦
            integral_nonneg fun v ↦ integral_nonneg fun u ↦
              mul_nonneg (mul_nonneg (hρ_Icc i _).1 (hρ_Icc i _).1) (hρ_Icc i _).1)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ pats)
            (by positivity)
  have hcb_pos := brauerZeroBound_pos hr hm₁ hm₂
  have hex_i : ∃ i : Fin r, brauerZeroBound r m₁ m₂ ≤ R₀ i := by
    by_contra hno; push Not at hno
    have hrR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    have hsum_lt := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hr⟩⟩)
      fun i _ ↦ hno i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lt
    have : Inhabited (BrauerPattern N r) := ⟨(false, fun _ ↦ none, fun _ ↦ none)⟩
    have hden_pos : (0 : ℝ) < (Fintype.card (BrauerPattern N r) : ℝ) *
        ((m₁ * m₂ : ℕ) : ℝ) ^ (2 * r) :=
      mul_pos (Nat.cast_pos.mpr Fintype.card_pos)
        (pow_pos (Nat.cast_pos.mpr (Nat.mul_pos hm₁ hm₂)) _)
    have hlt2 := mul_lt_mul_of_pos_left hsum_lt hden_pos
    have hprod_eq : ((Fintype.card (BrauerPattern N r) : ℝ) * ((m₁ * m₂ : ℕ) : ℝ) ^ (2 * r)) *
        ((r : ℝ) * brauerZeroBound r m₁ m₂) = (1 / (r : ℝ)) ^ 3 := by
      change ((Fintype.card (BrauerPattern (brauerDim r) r) : ℝ) *
        ((m₁ * m₂ : ℕ) : ℝ) ^ (2 * r)) * ((r : ℝ) * brauerZeroBound r m₁ m₂) = _
      dsimp only [brauerZeroBound]; field_simp [hrR.ne', hden_pos.ne']
    linarith
  rcases hex_i with ⟨i, hi⟩
  exact ⟨i, containsBohrSetOfRank_brauer_integral_of_zero_pos φ₁ φ₂ hm₁_le
    (hρ_meas i).aestronglyMeasurable (Eventually.of_forall (hρ_Icc i)) hcb_pos hi⟩

end VarnavidesHaar

/-! ### 2. Second-Countable Reduction and Main Compact Brauer Theorems -/

section MainTheorems

universe u

private lemma brauer_integral_quotient_eq
    {K K₀ : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
    [AddCommGroup K₀] [TopologicalSpace K₀] [IsTopologicalAddGroup K₀]
    [CompactSpace K₀] [MeasurableSpace K₀] [BorelSpace K₀] [MeasurableAdd₂ K₀]
    (π : K →ₜ+ K₀) (hsurj : Function.Surjective π) (φ₁ φ₂ : K →ₜ+ K) (φbar₁ φbar₂ : K₀ →ₜ+ K₀)
    [φ₂.toAddMonoidHom.range.FiniteIndex] (hφ₁ : φbar₁.comp π = π.comp φ₁)
    (hφ₂ : φbar₂.comp π = π.comp φ₂) {ρ : K → ℝ} {ρbar : K₀ → ℝ} (hρbar_meas : Measurable ρbar)
    (hρ_ae : (fun x ↦ ρbar (π x)) =ᵐ[addHaarProb K] ρ) (w : K) :
    (∫ v, ∫ u, ρ (φ₂ v) * ρ (w + u) * ρ (u + φ₁ v) ∂(addHaarProb K) ∂(addHaarProb K)) =
      ∫ v₀, ∫ u₀, ρbar (φbar₂ v₀) * ρbar (π w + u₀) * ρbar (u₀ + φbar₁ v₀)
        ∂(addHaarProb K₀) ∂(addHaarProb K₀) := by
  have hmap : Measure.map (⇑π) (addHaarProb K) = addHaarProb K₀ := map_addHaarProb_eq π hsurj
  have hinner : ∀ v : K, (∫ u, ρ (φ₂ v) * ρ (w + u) * ρ (u + φ₁ v) ∂(addHaarProb K)) =
      ρ (φ₂ v) * ∫ u₀, ρbar (π w + u₀) * ρbar (u₀ + φbar₁ (π v)) ∂(addHaarProb K₀) := fun v ↦ by
    have h1 : (fun u ↦ ρ (w + u)) =ᵐ[addHaarProb K] fun u ↦ ρbar (π w + π u) := by
      have hmp := (measurePreserving_add_left (addHaarProb K) w).quasiMeasurePreserving.ae_eq_comp
        hρ_ae
      filter_upwards [hmp] with u hu; simpa only [Function.comp_apply, map_add] using hu.symm
    have h2 : (fun u ↦ ρ (u + φ₁ v)) =ᵐ[addHaarProb K] fun u ↦ ρbar (π u + φbar₁ (π v)) := by
      filter_upwards [(measurePreserving_add_right (addHaarProb K)
        (φ₁ v)).quasiMeasurePreserving.ae_eq_comp hρ_ae] with u hu
      have hcomp : π (u + φ₁ v) = π u + φbar₁ (π v) := by
        rw [map_add, show π (φ₁ v) = φbar₁ (π v) from (DFunLike.congr_fun hφ₁ v).symm]
      simpa only [Function.comp_apply, hcomp] using hu.symm
    have hae : (fun u ↦ ρ (φ₂ v) * ρ (w + u) * ρ (u + φ₁ v)) =ᵐ[addHaarProb K]
        fun u ↦ ρ (φ₂ v) * (ρbar (π w + π u) * ρbar (π u + φbar₁ (π v))) := by
      filter_upwards [h1, h2] with u hu1 hu2; rw [hu1, hu2, mul_assoc]
    rw [integral_congr_ae hae, integral_const_mul]; congr 1
    have hFu_meas : Measurable (fun u₀ ↦ ρbar (π w + u₀) * ρbar (u₀ + φbar₁ (π v))) :=
      (hρbar_meas.comp (continuous_const_add _).measurable).mul
        (hρbar_meas.comp (continuous_add_const _).measurable)
    have hmap_int := integral_map (μ := addHaarProb K) (φ := (π : K → K₀))
      π.continuous.measurable.aemeasurable (hFu_meas.aestronglyMeasurable.mono_ac (by rw [hmap]))
    rw [hmap] at hmap_int; exact hmap_int.symm
  let Ibar : K₀ → ℝ := fun v₀ ↦ ∫ u₀, ρbar (π w + u₀) * ρbar (u₀ + φbar₁ v₀) ∂(addHaarProb K₀)
  have hIbar_meas : Measurable Ibar := by
    have hΦ : Measurable (fun p : K₀ × K₀ ↦ ρbar (π w + p.2) * ρbar (p.2 + φbar₁ p.1)) :=
      (hρbar_meas.comp ((continuous_const_add _).measurable.comp measurable_snd)).mul
        (hρbar_meas.comp (measurable_snd.add (φbar₁.continuous.measurable.comp measurable_fst)))
    exact hΦ.stronglyMeasurable.integral_prod_right'.measurable
  have houter_ae :
      (fun v ↦ ∫ u, ρ (φ₂ v) * ρ (w + u) * ρ (u + φ₁ v) ∂(addHaarProb K)) =ᵐ[addHaarProb K]
        fun v ↦ ρbar (φbar₂ (π v)) * Ibar (π v) := by
    filter_upwards [(quasiMeasurePreserving_of_finiteIndex φ₂).ae_eq_comp hρ_ae] with v hv
    have hcomp : π (φ₂ v) = φbar₂ (π v) := (DFunLike.congr_fun hφ₂ v).symm
    have hv' : ρbar (π (φ₂ v)) = ρ (φ₂ v) := hv
    rw [hinner v, ← hv', hcomp]
  rw [integral_congr_ae houter_ae]
  let G₀ : K₀ → ℝ := fun v₀ ↦ ρbar (φbar₂ v₀) * Ibar v₀
  have hG₀_meas : Measurable G₀ := (hρbar_meas.comp φbar₂.continuous.measurable).mul hIbar_meas
  have hmap_outer := integral_map (μ := addHaarProb K) (φ := (π : K → K₀))
    π.continuous.measurable.aemeasurable (hG₀_meas.aestronglyMeasurable.mono_ac (by rw [hmap]))
  change (∫ v, G₀ (π v) ∂(addHaarProb K)) = _
  rw [← hmap_outer, hmap]
  exact integral_congr_ae (Eventually.of_forall fun v₀ ↦ by
    dsimp only [G₀, Ibar]; rw [← integral_const_mul]; congr 1; ext u₀; ring)

/-- **Compact partition Brauer theorem**: for every `r, m₁, m₂ > 0`, there exist `k : ℕ` and
`η > 0` depending only on `r, m₁, m₂` such that for every compact Hausdorff Borel additive abelian
group `K`, commuting continuous endomorphisms `φ₁, φ₂ : K →ₜ+ K` with range indices at most
`m₁, m₂`, and a.e. strongly measurable `[0, 1]`-valued family `ρ : Fin r → K → ℝ` satisfying
`1 ≤ ∑ i, ρ i` almost everywhere, there exists `i : Fin r` such that
`{w : K | 0 < ∫ v, ∫ u, ρ i (φ₂ v) * ρ i (w + u) * ρ i (u + φ₁ v) ∂μ_K ∂μ_K}`
contains a Bohr-`(k, η)` set. -/
theorem exists_containsBohrSetOfRank_brauer_integral
    {r m₁ m₂ : ℕ} (hr : 0 < r) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    ∃ (k : ℕ) (η : ℝ), 0 < η ∧
      ∀ {K : Type u} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
        [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
        (φ₁ φ₂ : K →ₜ+ K) [φ₁.toAddMonoidHom.range.FiniteIndex]
        [φ₂.toAddMonoidHom.range.FiniteIndex],
        φ₁.comp φ₂ = φ₂.comp φ₁ →
        φ₁.toAddMonoidHom.range.index ≤ m₁ →
        φ₂.toAddMonoidHom.range.index ≤ m₂ →
        ∀ (ρ : Fin r → K → ℝ),
          (∀ i, AEStronglyMeasurable (ρ i) (addHaarProb K)) →
          (∀ i, ∀ᵐ x ∂(addHaarProb K), ρ i x ∈ Set.Icc (0 : ℝ) 1) →
          (∀ᵐ x ∂(addHaarProb K), (1 : ℝ) ≤ ∑ i, ρ i x) →
          ∃ i : Fin r, ContainsBohrSetOfRank k η
            {w : K | 0 < ∫ v, ∫ u, ρ i (φ₂ v) * ρ i (w + u) * ρ i (u + φ₁ v)
              ∂(addHaarProb K) ∂(addHaarProb K)} := by
  refine ⟨⌊36 * (m₁ : ℝ) / (brauerZeroBound r m₁ m₂) ^ 2⌋₊, brauerZeroBound r m₁ m₂ / 3,
    div_pos (brauerZeroBound_pos hr hm₁ hm₂) (by norm_num), ?_⟩
  intro K _ _ _ _ _ _ _ φ₁ φ₂ _ _ hcomm hm₁_le hm₂_le ρ hρ_meas hρ_Icc hρ_sum
  let φFam : Fin 2 → (K →ₜ+ K) := Fin.cons φ₁ (Fin.cons φ₂ finZeroElim)
  obtain ⟨Λ₀, π, φbar, ρbar, hcount, hsec, hmadd, hsurj, hcomp_π, hfi_bar, hcomm_bar,
      _, hρbar_meas, hρbar_Icc, hρbar_ae⟩ :=
    exists_secondCountable_quotient_of_memLp φFam ρ hρ_meas hρ_Icc
  have : Countable Λ₀ := hcount; have : SecondCountableTopology (DiscreteDual Λ₀) := hsec
  have : MeasurableAdd₂ (DiscreteDual Λ₀) := hmadd
  have hfi0 := hfi_bar 0 (inferInstanceAs (φ₁.toAddMonoidHom.range.FiniteIndex))
  have hfi1 := hfi_bar 1 (inferInstanceAs (φ₂.toAddMonoidHom.range.FiniteIndex))
  have := hfi0.1; have := hfi1.1
  have hρbar_sum : ∀ᵐ y ∂(addHaarProb (DiscreteDual Λ₀)), (1 : ℝ) ≤ ∑ i, ρbar i y := by
    let B₀ : Set (DiscreteDual Λ₀) := {y | (1 : ℝ) ≤ ∑ i, ρbar i y}
    have hB₀_meas : MeasurableSet B₀ :=
      measurableSet_le measurable_const (Finset.measurable_sum _ fun i _ ↦ hρbar_meas i)
    have hpre_ae : ∀ᵐ x ∂(addHaarProb K), x ∈ π ⁻¹' B₀ := by
      have hae_all : (fun x ↦ ∑ i, ρbar i (π x)) =ᵐ[addHaarProb K] fun x ↦ ∑ i, ρ i x :=
        (ae_all_iff.mpr hρbar_ae).mono fun x hx ↦ Finset.sum_congr rfl fun i _ ↦ hx i
      filter_upwards [hae_all, hρ_sum] with x hx_eq hx_le
      simpa only [B₀, Set.mem_preimage, Set.mem_ofPred, hx_eq] using hx_le
    have hmap := map_addHaarProb_eq π hsurj
    have hmap_apply := Measure.map_apply (μ := addHaarProb K)
      (f := (π : K → DiscreteDual Λ₀)) π.continuous.measurable hB₀_meas.compl
    rw [hmap] at hmap_apply
    have hpre_null : addHaarProb K (π ⁻¹' B₀ᶜ) = 0 := ae_iff.mp hpre_ae
    rw [← hmap_apply] at hpre_null
    exact ae_iff.mpr hpre_null
  obtain ⟨i, hi_bohr⟩ := exists_containsBohrSetOfRank_brauer_integral_of_measurableAdd₂
    hr hm₁ hm₂ (φbar 0) (φbar 1) (hcomm_bar 0 1 hcomm) (hfi0.2.trans hm₁_le) (hfi1.2.trans hm₂_le)
    ρbar hρbar_meas hρbar_Icc hρbar_sum
  refine ⟨i, (hi_bohr.preimage π.toAddMonoidHom π.continuous).mono le_rfl
    (div_pos (brauerZeroBound_pos hr hm₁ hm₂) (by norm_num)) le_rfl fun w hw ↦ ?_⟩
  change 0 < ∫ v, ∫ u, ρ i (φ₂ v) * ρ i (w + u) * ρ i (u + φ₁ v) ∂(addHaarProb K) ∂(addHaarProb K)
  rw [brauer_integral_quotient_eq π hsurj φ₁ φ₂ (φbar 0) (φbar 1) (hcomp_π 0) (hcomp_π 1)
    (hρbar_meas i) (hρbar_ae i) w]
  exact hw

/-- Partition-of-unity specialization of `exists_containsBohrSetOfRank_brauer_integral` where
`∑ i, ρ i = 1` almost everywhere. -/
theorem exists_containsBohrSetOfRank_brauer_integral_of_sum_eq_one
    {r m₁ m₂ : ℕ} (hr : 0 < r) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    ∃ (k : ℕ) (η : ℝ), 0 < η ∧
      ∀ {K : Type u} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
        [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
        (φ₁ φ₂ : K →ₜ+ K) [φ₁.toAddMonoidHom.range.FiniteIndex]
        [φ₂.toAddMonoidHom.range.FiniteIndex],
        φ₁.comp φ₂ = φ₂.comp φ₁ →
        φ₁.toAddMonoidHom.range.index ≤ m₁ →
        φ₂.toAddMonoidHom.range.index ≤ m₂ →
        ∀ (ρ : Fin r → K → ℝ),
          (∀ i, AEStronglyMeasurable (ρ i) (addHaarProb K)) →
          (∀ i, ∀ᵐ x ∂(addHaarProb K), ρ i x ∈ Set.Icc (0 : ℝ) 1) →
          (∀ᵐ x ∂(addHaarProb K), (∑ i, ρ i x) = 1) →
          ∃ i : Fin r, ContainsBohrSetOfRank k η
            {w : K | 0 < ∫ v, ∫ u, ρ i (φ₂ v) * ρ i (w + u) * ρ i (u + φ₁ v)
              ∂(addHaarProb K) ∂(addHaarProb K)} := by
  obtain ⟨k, η, hη, hmain⟩ := exists_containsBohrSetOfRank_brauer_integral.{u} hr hm₁ hm₂
  exact ⟨k, η, hη, fun φ₁ φ₂ _ _ hcomm hm₁' hm₂' ρ hm hi hs ↦
    hmain φ₁ φ₂ hcomm hm₁' hm₂' ρ hm hi (hs.mono fun _ hx ↦ hx.ge)⟩

/-- **Compact Bohr-set partition theorem for `φ₁(A_i) + φ₂(A_i) - φ₂(A_i)`**: for every
`r, m₁, m₂ > 0`, there exist `k : ℕ` and `η > 0` depending only on `r, m₁, m₂` such that for every
compact Hausdorff Borel additive abelian group `K`, commuting finite-index endomorphisms
`φ₁, φ₂ : K →ₜ+ K` with range indices at most `m₁, m₂`, and every measurable cover
`K = ⋃ i : Fin r, A i`, there exists `i : Fin r` such that `φ₁ '' A i + φ₂ '' A i - φ₂ '' A i`
contains a Bohr-`(k, η)` set. -/
theorem exists_containsBohrSetOfRank_add_sub_of_cover
    {r m₁ m₂ : ℕ} (hr : 0 < r) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    ∃ (k : ℕ) (η : ℝ), 0 < η ∧
      ∀ {K : Type u} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
        [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
        (φ₁ φ₂ : K →ₜ+ K) [φ₁.toAddMonoidHom.range.FiniteIndex]
        [φ₂.toAddMonoidHom.range.FiniteIndex],
        φ₁.comp φ₂ = φ₂.comp φ₁ →
        φ₁.toAddMonoidHom.range.index ≤ m₁ →
        φ₂.toAddMonoidHom.range.index ≤ m₂ →
        ∀ (A : Fin r → Set K),
          (∀ i, MeasurableSet (A i)) →
          (⋃ i, A i) = Set.univ →
          ∃ i : Fin r, ContainsBohrSetOfRank k η (φ₁ '' A i + φ₂ '' A i - φ₂ '' A i) := by
  obtain ⟨k₀, η₀, hη₀, hmain⟩ := exists_containsBohrSetOfRank_brauer_integral.{u} hr hm₁ hm₂
  refine ⟨bohrImageRankBound k₀ η₀ m₂, Real.sqrt 2, Real.sqrt_pos.mpr two_pos, ?_⟩
  intro K _ _ _ _ _ _ _ φ₁ φ₂ _ _ hcomm hm₁_le hm₂_le A hA_meas hA_cover
  let ρ : Fin r → K → ℝ := fun i ↦ (A i).indicator (1 : K → ℝ)
  have hρ_meas : ∀ i, AEStronglyMeasurable (ρ i) (addHaarProb K) :=
    fun i ↦ aestronglyMeasurable_const.indicator (hA_meas i)
  have hρ_Icc : ∀ i, ∀ᵐ x ∂(addHaarProb K), ρ i x ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
    Eventually.of_forall fun x ↦ by by_cases hx : x ∈ A i <;> simp [ρ, hx]
  have hρ_sum : ∀ᵐ x ∂(addHaarProb K), (1 : ℝ) ≤ ∑ i, ρ i x := Eventually.of_forall fun x ↦ by
    rcases Set.mem_iUnion.mp (hA_cover ▸ Set.mem_univ x) with ⟨i₀, hi₀⟩
    have h1 : (1 : ℝ) ≤ ρ i₀ x := by simp [ρ, hi₀]
    have h0 : ∀ i, 0 ≤ ρ i x := fun i ↦ by by_cases hx : x ∈ A i <;> simp [ρ, hx]
    exact h1.trans (Finset.single_le_sum (fun i _ ↦ h0 i) (Finset.mem_univ i₀))
  obtain ⟨i, hi_bohr⟩ := hmain φ₁ φ₂ hcomm hm₁_le hm₂_le ρ hρ_meas hρ_Icc hρ_sum
  refine ⟨i, (hi_bohr.image_of_finiteIndex φ₂ hm₂_le).mono le_rfl
    (Real.sqrt_pos.mpr two_pos) le_rfl ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  have hex_v :
      ∃ v : K, 0 < ∫ u, ρ i (φ₂ v) * ρ i (w + u) * ρ i (u + φ₁ v) ∂(addHaarProb K) := by
    by_contra hno; push Not at hno
    exact hw.not_ge (integral_nonpos_of_ae (Eventually.of_forall hno))
  rcases hex_v with ⟨v, hv⟩
  have hex_u : ∃ u : K, 0 < ρ i (φ₂ v) * ρ i (w + u) * ρ i (u + φ₁ v) := by
    by_contra hno; push Not at hno
    exact hv.not_ge (integral_nonpos_of_ae (Eventually.of_forall hno))
  rcases hex_u with ⟨u, hu⟩
  have h_mem : ∀ {z : K}, ρ i z ≠ 0 → z ∈ A i := fun {z} hz ↦ by
    by_contra hnot; exact hz (Set.indicator_of_notMem hnot _)
  have h1 : φ₂ v ∈ A i := h_mem fun h0 ↦ by simp [h0] at hu
  have h2 : w + u ∈ A i := h_mem fun h0 ↦ by simp [h0] at hu
  have h3 : u + φ₁ v ∈ A i := h_mem fun h0 ↦ by simp [h0] at hu
  have hcomm_v : φ₂ (φ₁ v) = φ₁ (φ₂ v) := (DFunLike.congr_fun hcomm v).symm
  refine ⟨φ₁ (φ₂ v) + φ₂ (w + u), ⟨φ₁ (φ₂ v), ⟨φ₂ v, h1, rfl⟩, φ₂ (w + u), ⟨w + u, h2, rfl⟩, rfl⟩,
    φ₂ (u + φ₁ v), ⟨u + φ₁ v, h3, rfl⟩, ?_⟩
  dsimp only; rw [← hcomm_v, ← map_add, ← map_sub]; congr 1; abel

end MainTheorems

/-! ### 3. Concrete `[Nontrivial]` Witnesses on `ZMod 2` -/

section ZModTwoWitnesses

private lemma id_range_index_zmodTwo :
    (ContinuousAddMonoidHom.id (ZMod 2)).toAddMonoidHom.range.index = 1 := by
  rw [show (ContinuousAddMonoidHom.id (ZMod 2)).toAddMonoidHom.range = ⊤ by
    ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨x, rfl⟩⟩, AddSubgroup.index_top]

/-- Concrete `[Nontrivial]` positive witness: applying the compact partition Brauer theorem to the
identity endomorphisms on `ZMod 2` with the indicator partition `{0}, {1}` yields a color `i`
whose Brauer correlation set contains a uniform Bohr set. -/
theorem exists_containsBohrSetOfRank_brauer_integral_zmodTwo :
    ∃ (k : ℕ) (η : ℝ), 0 < η ∧
      ∃ i : Fin 2, ContainsBohrSetOfRank k η
        {w : ZMod 2 | 0 < ∫ v, ∫ u,
          Set.indicator ({(i.val : ZMod 2)} : Set (ZMod 2)) (1 : ZMod 2 → ℝ) v *
            Set.indicator ({(i.val : ZMod 2)} : Set (ZMod 2)) (1 : ZMod 2 → ℝ) (w + u) *
            Set.indicator ({(i.val : ZMod 2)} : Set (ZMod 2)) (1 : ZMod 2 → ℝ) (u + v)
          ∂(addHaarProb (ZMod 2)) ∂(addHaarProb (ZMod 2))} := by
  obtain ⟨k, η, hη, hmain⟩ :=
    exists_containsBohrSetOfRank_brauer_integral.{0} (r := 2) (m₁ := 1) (m₂ := 1)
      (by norm_num) (by norm_num) (by norm_num)
  let id2 := ContinuousAddMonoidHom.id (ZMod 2)
  have : id2.toAddMonoidHom.range.FiniteIndex :=
    AddSubgroup.finiteIndex_iff.mpr (by rw [id_range_index_zmodTwo]; norm_num)
  let ρ : Fin 2 → ZMod 2 → ℝ := fun i ↦
    Set.indicator ({(i.val : ZMod 2)} : Set (ZMod 2)) (1 : ZMod 2 → ℝ)
  have hsum : ∀ᵐ x ∂(addHaarProb (ZMod 2)), (∑ i : Fin 2, ρ i x) = 1 :=
    Eventually.of_forall fun x ↦ by
      rw [Fin.sum_univ_two]
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) x with rfl | rfl
      · rw [show ρ 0 0 = 1 by simp [ρ], show ρ 1 0 = 0 by simp [ρ, (by decide : (0 : ZMod 2) ≠ 1)]]
        norm_num
      · rw [show ρ 0 1 = 0 by simp [ρ, (by decide : (1 : ZMod 2) ≠ 0)], show ρ 1 1 = 1 by simp [ρ]]
        norm_num
  obtain ⟨i, hi⟩ := hmain id2 id2 rfl id_range_index_zmodTwo.le id_range_index_zmodTwo.le ρ
    (fun _ ↦ aestronglyMeasurable_const.indicator (MeasurableSet.singleton _))
    (fun i ↦ Eventually.of_forall fun x ↦ by
      by_cases hx : x = (i.val : ZMod 2)
      · simp [ρ, hx]
      · simp [ρ, hx])
    (hsum.mono fun _ hx ↦ hx.ge)
  exact ⟨k, η, hη, i, hi⟩

/-- Concrete `[Nontrivial]` positive witness: for the cover `ZMod 2 = {0} ∪ {1}` and the identity
endomorphisms, `id '' {0} + id '' {0} - id '' {0} = {0}` is a Bohr-`(1, 1)` set. -/
theorem exists_containsBohrSetOfRank_add_sub_zmodTwo :
    let id2 := ContinuousAddMonoidHom.id (ZMod 2)
    let A : Fin 2 → Set (ZMod 2) := fun i ↦ {(i.val : ZMod 2)}
    (⋃ i, A i) = Set.univ ∧
      ∃ i : Fin 2, ContainsBohrSetOfRank 1 1 (id2 '' A i + id2 '' A i - id2 '' A i) := by
  refine ⟨?_, 0, ?_⟩
  · ext x; simp only [Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) x with rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
  · refine containsBohrSetOfRank_iff_exists_subset.mpr
      ⟨{(0 : ZMod 2)}, isBohrSetOfRank_singleton_zero_zmodTwo, fun x hx ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp hx]
    exact ⟨0 + 0, ⟨0, ⟨0, rfl, rfl⟩, 0, ⟨0, rfl, rfl⟩, rfl⟩, 0, ⟨0, rfl, rfl⟩, by simp⟩

/-- Concrete `[Nontrivial]` sharpness witness on `ZMod 2`: for the color `{1}`,
`id '' {1} + id '' {1} - id '' {1} = {1}` contains no Bohr-`(k, η)` set for any `k, η`,
demonstrating that the existential color choice `∃ i` is essential. -/
theorem not_containsBohrSetOfRank_add_sub_singleton_one_zmodTwo (k : ℕ) (η : ℝ) :
    let id2 := ContinuousAddMonoidHom.id (ZMod 2)
    ¬ ContainsBohrSetOfRank k η
        (id2 '' {(1 : ZMod 2)} + id2 '' {(1 : ZMod 2)} - id2 '' {(1 : ZMod 2)}) := by
  intro id2 h
  have hmem : (0 : ZMod 2) ∈
      id2 '' {(1 : ZMod 2)} + id2 '' {(1 : ZMod 2)} - id2 '' {(1 : ZMod 2)} :=
    ContainsBohrSet.zero_mem ⟨k, η, h⟩
  rcases hmem with ⟨_, ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩, _, ⟨c, hc, rfl⟩, habc⟩
  rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb, Set.mem_singleton_iff.mp hc] at habc
  exact absurd habc (by decide)

end ZModTwoWitnesses

end TopologicalAddGroup

end
