module

public import PaperLib.Combinatorics.Additive.SliceRank.Basic
public import PaperLib.Combinatorics.Additive.SliceRank.Covering
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Order.Antichain

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Order
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Dual Formulation and the Sawin--Tao Antichain Identity

This module connects Tao's slice rank (`PaperLib.Combinatorics.sliceRank`) over a field to the
codimension-$1$ slice covering number (`PaperLib.Combinatorics.sliceCoveringNumber`) of a tensor's
support:

1. **Non-pivot coordinates and subspace codimension**: `PaperLib.Combinatorics.nonPivotSet` defines
   the set $B(V)$ of non-pivot indices of an $\mathbb{F}$-linear subspace
   $V \le \mathbb{F}^\beta$ on a finite linearly ordered index type $\beta$, and
   `PaperLib.Combinatorics.card_nonPivotSet_add_finrank` proves
   $|B(V)| + \dim_{\mathbb{F}} V = |\beta|$ via coordinate filtrations.
2. **Sawin--Tao annihilating-subspace bound**:
   `PaperLib.Combinatorics.exists_annihilating_subspaces_of_hasSliceRankLe` establishes Sawin--Tao
   Proposition~1: every tensor $T$ of slice rank at most $k$ admits subspaces
   $V_i \le \mathbb{F}^{\alpha_i}$ with $\sum_i |\alpha_i| \le k + \sum_i \dim_{\mathbb{F}} V_i$
   whose product annihilates $T$.
3. **Slice rank upper bound via slice covering number**:
   `PaperLib.Combinatorics.sliceRank_le_sliceCoveringNumber_tensorSupport` proves
   $\mathrm{sr}(T) \le \mathrm{sc}(\mathrm{supp}(T))$ over every commutative semiring by
   disjointifying an optimal slice cover.
4. **Sawin--Tao antichain identity**:
   `PaperLib.Combinatorics.sliceRank_eq_sliceCoveringNumber_tensorSupport` (and its
   subset-of-antichain corollary
   `PaperLib.Combinatorics.sliceRank_eq_sliceCoveringNumber_tensorSupport_of_subset_antichain`)
   proves $\mathrm{sr}(T) = \mathrm{sc}(\mathrm{supp}(T))$ whenever $\mathrm{supp}(T)$ is an
   antichain in the product partial order over a field.
5. **Realization and sharpness witnesses**:
   `PaperLib.Combinatorics.sliceRank_weightTwoIndicatorFinThree` exhibits an antichain-supported
   tensor on $(\mathrm{Fin}\ 3 \to \mathrm{Fin}\ 2)$ with
   $\mathrm{sr}(T) = \mathrm{sc}(\mathrm{supp}(T)) = 2$, while
   `PaperLib.Combinatorics.sliceRank_lt_sliceCoveringNumber_const_one` shows that the all-ones
   tensor on $(\iota \to \mathrm{Fin}\ n)$ for $|\iota| \ge 2$ and $n \ge 2$ satisfies
   $\mathrm{sr}(\mathbf{1}) = 1 < n = \mathrm{sc}(\mathrm{supp}(\mathbf{1}))$.

## Main definitions

* `PaperLib.Combinatorics.nonPivotSet`: non-pivot coordinate set $B(V)$ of a subspace
  $V \le \mathbb{F}^\beta$.
* `PaperLib.Combinatorics.weightTwoAntichainFinThree`,
  `PaperLib.Combinatorics.weightTwoIndicatorFinThree`: weight-$2$ antichain on
  $(\mathrm{Fin}\ 3 \to \mathrm{Fin}\ 2)$ and its indicator tensor.

## Main results

* `PaperLib.Combinatorics.nonPivotSet_def`, `PaperLib.Combinatorics.mem_nonPivotSet_iff`,
  `PaperLib.Combinatorics.card_nonPivotSet_add_finrank`.
* `PaperLib.Combinatorics.exists_annihilating_subspaces_of_hasSliceRankLe`,
  `PaperLib.Combinatorics.sliceRank_le_sliceCoveringNumber_tensorSupport`,
  `PaperLib.Combinatorics.sliceRank_eq_sliceCoveringNumber_tensorSupport`,
  `PaperLib.Combinatorics.sliceRank_eq_sliceCoveringNumber_tensorSupport_of_subset_antichain`.
* `PaperLib.Combinatorics.isAntichain_weightTwoAntichainFinThree`,
  `PaperLib.Combinatorics.tensorSupport_weightTwoIndicatorFinThree`,
  `PaperLib.Combinatorics.sliceCoveringNumber_weightTwoAntichainFinThree`,
  `PaperLib.Combinatorics.sliceRank_weightTwoIndicatorFinThree`,
  `PaperLib.Combinatorics.not_isAntichain_tensorSupport_const_one`,
  `PaperLib.Combinatorics.sliceCoveringNumber_tensorSupport_const_one`,
  `PaperLib.Combinatorics.sliceRank_lt_sliceCoveringNumber_const_one`.

## References

* Eric Naslund and William F. Sawin, *Upper Bounds for Sunflower-Free Sets*,
  Forum of Mathematics, Sigma 5 (2017), e15 (DOI: `10.1017/fms.2017.12`).
* Luka Milićević, *Polynomial bound for partition rank in terms of analytic rank*,
  Geometric and Functional Analysis 29 (2019), 1503–1530 (DOI: `10.1007/s00039-019-00505-4`).
* Eric Naslund, *The partition rank of a tensor and $k$-right corners in $\mathbb{F}_q^n$*,
  Journal of Combinatorial Theory, Series A 174 (2020), 105190
  (DOI: `10.1016/j.jcta.2019.105190`).
* Terence Tao and Van H. Vu, *Additive Combinatorics*, Cambridge University Press, 2006
  (DOI: `10.1017/cbo9780511755149`).
* Jacobus H. van Lint and Richard M. Wilson, *A Course in Combinatorics*,
  Cambridge University Press, 2001 (DOI: `10.1017/cbo9780511987045`).
* Thomas Karam, *Simple proofs for lattice coverings and sparse tensors*, arXiv:2311.03344
  (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Combinatorics

private lemma linearMap_finrank_range_add_finrank_ker {R M N : Type*}
    [DivisionRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    Module.finrank R (LinearMap.range f) + Module.finrank R (LinearMap.ker f) =
      Module.finrank R M := by
  rw [← f.quotKerEquivRange.finrank_eq]
  exact (LinearMap.ker f).finrank_quotient_add_finrank

/-! ### 1. Non-Pivot Coordinates and Subspace Codimension -/

section NonPivot

variable {β : Type*} {F : Type*} [Fintype β] [LinearOrder β] [Semiring F]

/-- The finite set of non-pivot indices `B(V) ⊆ β` of an `F`-linear subspace `V ≤ (β → F)`:
indices `a : β` for which no `h ∈ V` satisfies `h a = 1` and `h b = 0` for all `b < a`. -/
noncomputable def nonPivotSet (V : Submodule F (β → F)) : Finset β :=
  @Finset.filter _ (fun a ↦ ¬ ∃ h ∈ V, h a = 1 ∧ ∀ b : β, b < a → h b = 0)
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `PaperLib.Combinatorics.nonPivotSet`. -/
lemma nonPivotSet_def (V : Submodule F (β → F)) :
    nonPivotSet V =
      @Finset.filter _ (fun a ↦ ¬ ∃ h ∈ V, h a = 1 ∧ ∀ b : β, b < a → h b = 0)
        (Classical.decPred _) Finset.univ := by rfl

@[grind =]
lemma mem_nonPivotSet_iff {V : Submodule F (β → F)} {a : β} :
    a ∈ nonPivotSet V ↔ ¬ ∃ h ∈ V, h a = 1 ∧ ∀ b : β, b < a → h b = 0 := by
  rw [nonPivotSet_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  simp only [Finset.mem_univ, true_and]

end NonPivot

section NonPivotHelpers

variable {β : Type*} {F : Type*} [LinearOrder β] [Field F]

private def filtLtSubmodule (V : Submodule F (β → F)) (a : β) : Submodule F (β → F) where
  carrier := {h | h ∈ V ∧ ∀ b : β, b < a → h b = 0}
  zero_mem' := ⟨V.zero_mem, fun _ _ ↦ rfl⟩
  add_mem' hx hy := ⟨V.add_mem hx.1 hy.1, fun b hb ↦ by simp [hx.2 b hb, hy.2 b hb]⟩
  smul_mem' c {_} hx := ⟨V.smul_mem c hx.1, fun b hb ↦ by simp [hx.2 b hb]⟩

private def filtLeSubmodule (V : Submodule F (β → F)) (a : β) : Submodule F (β → F) where
  carrier := {h | h ∈ V ∧ ∀ b : β, b ≤ a → h b = 0}
  zero_mem' := ⟨V.zero_mem, fun _ _ ↦ rfl⟩
  add_mem' hx hy := ⟨V.add_mem hx.1 hy.1, fun b hb ↦ by simp [hx.2 b hb, hy.2 b hb]⟩
  smul_mem' c {_} hx := ⟨V.smul_mem c hx.1, fun b hb ↦ by simp [hx.2 b hb]⟩

private def evalAt (V : Submodule F (β → F)) (a : β) : filtLtSubmodule V a →ₗ[F] F where
  toFun h := h.val a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma ker_evalAt_map_subtype (V : Submodule F (β → F)) (a : β) :
    (LinearMap.ker (evalAt V a)).map (filtLtSubmodule V a).subtype = filtLeSubmodule V a := by
  ext h
  simp only [filtLtSubmodule, filtLeSubmodule, Submodule.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨g, hgV, hglt⟩, hga, rfl⟩
    refine ⟨hgV, fun b hb ↦ ?_⟩
    rcases lt_or_eq_of_le hb with hlt | rfl
    · exact hglt b hlt
    · exact hga
  · rintro ⟨hhV, hhle⟩
    exact ⟨⟨h, hhV, fun b hb ↦ hhle b (le_of_lt hb)⟩, hhle a le_rfl, rfl⟩

end NonPivotHelpers

section NonPivotField

variable {β : Type*} {F : Type*} [Fintype β] [LinearOrder β] [Field F]

private lemma finrank_filtLt_eq_finrank_filtLe (V : Submodule F (β → F)) (a : β) :
    Module.finrank F (filtLtSubmodule V a) =
      Module.finrank F (filtLeSubmodule V a) +
        if a ∈ Finset.univ \ nonPivotSet V then 1 else 0 := by
  classical
  have hrk := linearMap_finrank_range_add_finrank_ker (evalAt V a)
  have hker : Module.finrank F (LinearMap.ker (evalAt V a)) =
      Module.finrank F (filtLeSubmodule V a) := by
    rw [← ker_evalAt_map_subtype V a]
    exact (Submodule.equivMapOfInjective (filtLtSubmodule V a).subtype
      (Submodule.subtype_injective _) (LinearMap.ker (evalAt V a))).finrank_eq
  rw [hker] at hrk
  have hrng : Module.finrank F (LinearMap.range (evalAt V a)) =
      if a ∈ Finset.univ \ nonPivotSet V then 1 else 0 := by
    by_cases ha : a ∈ Finset.univ \ nonPivotSet V
    · simp only [ha, ↓reduceIte]
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_nonPivotSet_iff, not_not] at ha
      obtain ⟨h, hhV, hha, hhlt⟩ := ha
      have htop : LinearMap.range (evalAt V a) = ⊤ := by
        rw [eq_top_iff]
        intro c _
        refine ⟨⟨c • h, V.smul_mem c hhV, fun b hb ↦ by simp [hhlt b hb]⟩, ?_⟩
        simp [evalAt, hha]
      rw [htop, finrank_top, Module.finrank_self]
    · simp only [ha, ↓reduceIte]
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_nonPivotSet_iff, not_not] at ha
      have hbot : LinearMap.range (evalAt V a) = ⊥ := by
        rw [eq_bot_iff]
        rintro _ ⟨⟨h, hhV, hhlt⟩, rfl⟩
        rw [Submodule.mem_bot]
        by_contra hne
        exact ha ⟨(h a)⁻¹ • h, V.smul_mem (h a)⁻¹ hhV,
          by simp [inv_mul_cancel₀ (show h a ≠ 0 from hne)], fun b hb ↦ by simp [hhlt b hb]⟩
      rw [hbot, finrank_bot]
  omega

/-- For any finite linearly ordered set `β`, field `F`, and `F`-linear subspace `V ≤ (β → F)`,
the number of non-pivot coordinates plus `Module.finrank F V` equals `Fintype.card β`. -/
theorem card_nonPivotSet_add_finrank (V : Submodule F (β → F)) :
    (nonPivotSet V).card + Module.finrank F V = Fintype.card β := by
  classical
  let m : ℕ := Fintype.card β
  let P : Finset β := Finset.univ \ nonPivotSet V
  have hPcard : P.card + (nonPivotSet V).card = m :=
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
  suffices hdim : Module.finrank F V = P.card by omega
  let e : Fin m ↪o β := Finset.univ.orderEmbOfFin Finset.card_univ
  have herange : Set.range e = (Finset.univ : Finset β) :=
    Finset.range_orderEmbOfFin Finset.univ Finset.card_univ
  have he_surj : Function.Surjective e := fun b ↦
    (Set.ext_iff.mp herange b).mpr (Finset.mem_univ b)
  let f : ℕ → ℕ := fun k ↦
    if hk : k < m then Module.finrank F (filtLtSubmodule V (e ⟨k, hk⟩)) else 0
  have hf0 : f 0 = Module.finrank F V := by
    by_cases hm : m = 0
    · simp only [f, hm, Nat.lt_irrefl, ↓reduceDIte]
      have hemp : IsEmpty β := Fintype.card_eq_zero_iff.mp hm
      have hVbot : V = ⊥ := eq_bot_iff.mpr fun h _ ↦
        (Submodule.mem_bot F).mpr (funext fun b ↦ IsEmpty.elim hemp b)
      rw [hVbot, finrank_bot]
    · have h0 : 0 < m := Nat.pos_of_ne_zero hm
      simp only [f, h0, ↓reduceDIte]
      have heq : filtLtSubmodule V (e ⟨0, h0⟩) = V := by
        ext h
        simp only [filtLtSubmodule, Submodule.mem_mk, AddSubmonoid.mem_mk,
          AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, and_iff_left_iff_imp]
        intro _ b hb
        obtain ⟨i, rfl⟩ := he_surj b
        exact absurd (e.lt_iff_lt.mp hb) (Nat.not_lt_zero _)
      rw [heq]
  have hfm : f m = 0 := by simp [f]
  have hstep : ∀ k < m, f k = f (k + 1) +
      if hk : k < m then (if e ⟨k, hk⟩ ∈ P then 1 else 0) else 0 := by
    intro k hk
    simp only [f, hk, ↓reduceDIte]
    rw [finrank_filtLt_eq_finrank_filtLe V (e ⟨k, hk⟩)]
    congr 1
    by_cases hk1 : k + 1 < m
    · simp only [hk1, ↓reduceDIte]
      have hsub : filtLeSubmodule V (e ⟨k, hk⟩) = filtLtSubmodule V (e ⟨k + 1, hk1⟩) := by
        ext h
        simp only [filtLeSubmodule, filtLtSubmodule, Submodule.mem_mk, AddSubmonoid.mem_mk,
          AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
        refine and_congr_right fun _ ↦ forall_congr' fun b ↦ ?_
        obtain ⟨i, rfl⟩ := he_surj b
        rw [e.le_iff_le, e.lt_iff_lt, Fin.le_def, Fin.lt_def]
        exact imp_congr_left Nat.le_iff_lt_add_one
      rw [hsub]
    · simp only [hk1, ↓reduceDIte]
      have hbot : filtLeSubmodule V (e ⟨k, hk⟩) = ⊥ := by
        rw [eq_bot_iff]
        rintro h ⟨_, hhle⟩
        rw [Submodule.mem_bot]
        funext b
        obtain ⟨i, rfl⟩ := he_surj b
        refine hhle (e i) ?_
        rw [e.le_iff_le, Fin.le_def]
        dsimp only
        have him : i.val < m := i.isLt
        omega
      rw [hbot, finrank_bot]
  have htele : ∀ r ≤ m, f (m - r) =
      ∑ k ∈ Finset.range r,
        if hk : m - r + k < m then (if e ⟨m - r + k, hk⟩ ∈ P then 1 else 0) else 0 := by
    intro r hr
    induction r with
    | zero => simp [hfm]
    | succ r ih =>
      have hsub : m - (r + 1) < m := by omega
      have hsucc : m - (r + 1) + 1 = m - r := by omega
      rw [hstep (m - (r + 1)) hsub, hsucc, ih (by omega), Finset.sum_range_succ']
      simp only [add_zero, hsub, ↓reduceDIte]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hidx : m - (r + 1) + (k + 1) = m - r + k := by omega
      simp only [hidx]
  have h0sum := htele m le_rfl
  simp only [Nat.sub_self, zero_add, hf0] at h0sum
  rw [h0sum]
  have hbij : (∑ k ∈ Finset.range m,
      if hk : k < m then (if e ⟨k, hk⟩ ∈ P then 1 else 0) else 0) =
      ∑ a : β, if a ∈ P then 1 else 0 := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun k : ℕ ↦ if hk : k < m then (if e ⟨k, hk⟩ ∈ P then 1 else 0) else 0) m]
    simp only [Fin.is_lt, ↓reduceDIte]
    exact Fintype.sum_bijective e ⟨e.injective, he_surj⟩
      (fun k : Fin m ↦ if e k ∈ P then 1 else 0)
      (fun a : β ↦ if a ∈ P then 1 else 0) (fun _ ↦ rfl)
  rw [hbij]
  simp

end NonPivotField

/-! ### 2. Sawin--Tao Annihilating-Subspace Bound -/

section AnnihilatingSubspaces

private def piSplitCoord {ι : Type*} {α : ι → Type*} [DecidableEq ι] (j₀ : ι) :
    (∀ i, α i) ≃ α j₀ × (∀ i : {i : ι // i ≠ j₀}, α i.val) where
  toFun x := (x j₀, fun i ↦ x i.val)
  invFun p i := if hi : i = j₀ then hi ▸ p.1 else p.2 ⟨i, hi⟩
  left_inv x := funext fun i ↦ by
    by_cases hi : i = j₀
    · subst hi; simp
    · simp [hi]
  right_inv p := by
    ext i
    · simp
    · simp [i.property]

private lemma prod_piSplitCoord_inv {ι : Type*} {α : ι → Type*} {F : Type*}
    [Fintype ι] [DecidableEq ι] [CommMonoid F]
    (j₀ : ι) (h : ∀ i, α i → F) (a : α j₀) (y : ∀ i : {i : ι // i ≠ j₀}, α i.val) :
    (∏ i : ι, h i ((piSplitCoord j₀).symm (a, y) i)) =
      h j₀ a * ∏ i : {i : ι // i ≠ j₀}, h i.val (y i) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
  congr 1
  · simp [piSplitCoord]
  · refine Finset.prod_bij (fun i (_ : i ∈ Finset.univ.erase j₀) ↦
      (⟨i, (Finset.mem_erase.mp ‹_›).1⟩ : {i : ι // i ≠ j₀}))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun ⟨i, hi⟩ _ ↦ ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩, rfl⟩)
      (fun i hi ↦ ?_)
    have hne : i ≠ j₀ := (Finset.mem_erase.mp hi).1
    simp [piSplitCoord, hne]

/-- Sawin--Tao annihilating-subspace bound (Proposition 1): if `T : (∀ i, α i) → F` over a field `F`
and finite index set `ι` (`2 ≤ Fintype.card ι`) has slice rank at most `k`, then there exist
`F`-linear subspaces `V i ≤ (α i → F)` such that
`∑ i, Fintype.card (α i) ≤ k + ∑ i, Module.finrank F (V i)` and
`∑ x, T x * ∏ i, h i (x i) = 0` whenever `h i ∈ V i` for all `i`. -/
theorem exists_annihilating_subspaces_of_hasSliceRankLe
    {ι : Type*} {α : ι → Type*} {F : Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (α i)] [Field F]
    (hcard : 2 ≤ Fintype.card ι) {T : (∀ i, α i) → F} {k : ℕ}
    (hT : HasPartitionRankLe (slicePartitions ι) T k) :
    ∃ V : ∀ i, Submodule F (α i → F),
      (∑ i : ι, Fintype.card (α i) ≤ k + ∑ i : ι, Module.finrank F (V i)) ∧
      (∀ h : ∀ i, α i → F, (∀ i, h i ∈ V i) →
        ∑ x : ∀ i, α i, T x * ∏ i : ι, h i (x i) = 0) := by
  obtain ⟨j, f, g, hsum⟩ := (hasSliceRankLe_iff hcard T k).mp hT
  let f' : Fin k → ∀ i : ι, α i → F := fun r i a ↦ if hij : j r = i then f r (hij ▸ a) else 0
  let R : ι → Finset (Fin k) := fun i ↦ Finset.univ.filter (fun r ↦ j r = i)
  let Φ : ∀ i : ι, (α i → F) →ₗ[F] (R i → F) := fun i ↦
    { toFun := fun h r ↦ ∑ a : α i, f' r.val i a * h a
      map_add' := fun h₁ h₂ ↦ funext fun r ↦ by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c h ↦ funext fun r ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        ring }
  refine ⟨fun i ↦ LinearMap.ker (Φ i), ?_, ?_⟩
  · have hRsum : ∑ i : ι, (R i).card = k := by
      simpa [R] using (Finset.card_eq_sum_card_fiberwise
        (f := j) (s := (Finset.univ : Finset (Fin k))) (t := (Finset.univ : Finset ι))
        (fun r _ ↦ Finset.mem_univ (j r))).symm
    have hdim_i : ∀ i : ι,
        Fintype.card (α i) ≤ (R i).card + Module.finrank F (LinearMap.ker (Φ i)) := by
      intro i
      have htot : Module.finrank F (LinearMap.range (Φ i)) +
          Module.finrank F (LinearMap.ker (Φ i)) = Fintype.card (α i) := by
        rw [linearMap_finrank_range_add_finrank_ker (Φ i), Module.finrank_pi]
      have hrng : Module.finrank F (LinearMap.range (Φ i)) ≤ (R i).card := by
        calc
          Module.finrank F (LinearMap.range (Φ i)) ≤ Module.finrank F (R i → F) :=
            Submodule.finrank_le _
          _ = Fintype.card (R i) := Module.finrank_pi F
          _ = (R i).card := Fintype.card_coe (R i)
      omega
    calc
      ∑ i : ι, Fintype.card (α i) ≤
          ∑ i : ι, ((R i).card + Module.finrank F (LinearMap.ker (Φ i))) :=
        Finset.sum_le_sum fun i _ ↦ hdim_i i
      _ = (∑ i : ι, (R i).card) + ∑ i : ι, Module.finrank F (LinearMap.ker (Φ i)) :=
        Finset.sum_add_distrib
      _ = k + ∑ i : ι, Module.finrank F (LinearMap.ker (Φ i)) := by rw [hRsum]
  · intro h hhV
    have hrewrite :
        (∑ x : ∀ i, α i, T x * ∏ i : ι, h i (x i)) =
          ∑ r : Fin k, ∑ x : ∀ i, α i,
            (f r (x (j r)) * g r (fun i ↦ x i.val)) * ∏ i : ι, h i (x i) := by
      simp_rw [hsum, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hrewrite]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    let j₀ : ι := j r
    have hrR : r ∈ R j₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ r, rfl⟩
    have hker : ∑ a : α j₀, f r a * h j₀ a = 0 := by
      have hΦ := congrFun (LinearMap.mem_ker.mp (hhV j₀)) ⟨r, hrR⟩
      simpa [Φ, f', j₀] using hΦ
    rw [← Equiv.sum_comp (piSplitCoord j₀).symm, Fintype.sum_prod_type]
    have hfactor :
        (∑ a : α j₀, ∑ y : (∀ i : {i : ι // i ≠ j₀}, α i.val),
          (f r (((piSplitCoord j₀).symm (a, y)) j₀) *
            g r (fun i ↦ ((piSplitCoord j₀).symm (a, y)) i.val)) *
            ∏ i : ι, h i (((piSplitCoord j₀).symm (a, y)) i)) =
        (∑ a : α j₀, f r a * h j₀ a) *
          (∑ y : (∀ i : {i : ι // i ≠ j₀}, α i.val),
            g r y * ∏ i : {i : ι // i ≠ j₀}, h i.val (y i)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hcoord : ((piSplitCoord j₀).symm (a, y)) j₀ = a := by simp [piSplitCoord]
      have hrest : (fun i : {i : ι // i ≠ j₀} ↦ ((piSplitCoord j₀).symm (a, y)) i.val) = y := by
        ext ⟨i, hi⟩; simp [piSplitCoord, hi]
      rw [hcoord, hrest, prod_piSplitCoord_inv]
      ring
    rw [hfactor, hker, zero_mul]

end AnnihilatingSubspaces

/-! ### 3. Slice Rank Upper Bound and the Sawin--Tao Antichain Identity -/

section SawinTaoIdentity

private lemma sigma_snd_val_eq_of_eq {ι : Type*} {α : ι → Type*} {B : ∀ i, Finset (α i)}
    {p : Σ i : ι, B i} {x₀ : ∀ i, α i} {i : ι} {hi : x₀ i ∈ B i}
    (hp : p = ⟨i, ⟨x₀ i, hi⟩⟩) : x₀ p.1 = p.2.val := by
  subst hp; rfl

/-- Over any commutative semiring `F` and finite index set `ι` with `2 ≤ Fintype.card ι`, the
slice rank of a tensor `T : (∀ i, α i) → F` is at most the slice covering number of its support. -/
theorem sliceRank_le_sliceCoveringNumber_tensorSupport
    {ι : Type*} {α : ι → Type*} {F : Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (α i)] [CommSemiring F]
    (hcard : 2 ≤ Fintype.card ι) (T : (∀ i, α i) → F) :
    sliceRank T ≤ sliceCoveringNumber (tensorSupport T) := by
  classical
  by_cases hne : Nonempty (∀ i, α i)
  · have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    have : ∀ i, Nonempty (α i) := fun i ↦ ⟨(Classical.choice hne) i⟩
    set k : ℕ := sliceCoveringNumber (tensorSupport T)
    obtain ⟨j, c, hcov⟩ := (sliceCoveringNumber_le_iff).mp (le_refl k)
    let inD : Fin k → (∀ i, α i) → Prop := fun r x ↦
      x (j r) = c r ∧ ∀ s : Fin k, s < r → x (j s) ≠ c s
    let U : Fin k → (∀ i, α i) → F := fun r x ↦ if inD r x then T x else 0
    let f : ∀ r : Fin k, α (j r) → F := fun r a ↦ if a = c r then 1 else 0
    let g : ∀ r : Fin k, ((i : {i : ι // i ≠ j r}) → α i.val) → F := fun r y ↦
      U r (fun i ↦ if hi : i = j r then hi ▸ c r else y ⟨i, hi⟩)
    rw [sliceRank_le_iff hcard, hasSliceRankLe_iff hcard]
    refine ⟨j, f, g, fun x ↦ ?_⟩
    have hUterm : ∀ r : Fin k, f r (x (j r)) * g r (fun i ↦ x i.val) = U r x := by
      intro r
      by_cases hxr : x (j r) = c r
      · have hinst : (fun i ↦ if hi : i = j r then hi ▸ c r else x i) = x := by
          funext i
          by_cases hi : i = j r
          · subst hi; simp [hxr]
          · simp [hi]
        simp [f, g, hxr, hinst]
      · have hnotD : ¬ inD r x := fun h ↦ hxr h.1
        simp [f, g, hxr, U, hnotD]
    simp_rw [hUterm]
    by_cases hx : x ∈ tensorSupport T
    · obtain ⟨r_any, hr_any⟩ := hcov x hx
      let Sx : Finset (Fin k) := Finset.univ.filter (fun r ↦ x (j r) = c r)
      have hSx : Sx.Nonempty := ⟨r_any, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_any⟩⟩
      let r₀ : Fin k := Sx.min' hSx
      have hr₀ : inD r₀ x := by
        refine ⟨(Finset.mem_filter.mp (Finset.min'_mem Sx hSx)).2, fun s hs hxs ↦ ?_⟩
        have hsmem : s ∈ Sx := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hxs⟩
        exact not_lt_of_ge (Finset.min'_le Sx s hsmem) hs
      rw [Finset.sum_eq_single r₀]
      · simp [U, hr₀]
      · intro r _ hrne
        have hnotD : ¬ inD r x := by
          intro hrD
          rcases lt_trichotomy r r₀ with hlt | rfl | hgt
          · exact hr₀.2 r hlt hrD.1
          · exact hrne rfl
          · exact hrD.2 r₀ hgt hr₀.1
        simp [U, hnotD]
      · intro hr0
        exact absurd (Finset.mem_univ r₀) hr0
    · have hTx : T x = 0 := by
        by_contra hne0
        exact hx (mem_tensorSupport.mpr hne0)
      simp [U, hTx]
  · have hT0 : T = 0 := funext fun x ↦ absurd ⟨x⟩ hne
    rw [hT0, sliceRank_zero]
    exact Nat.zero_le _

/-- **Sawin--Tao Antichain Identity** (Sawin--Tao, 2016, Proposition 4): for a finite index set `ι`
with `2 ≤ Fintype.card ι`, nonempty finite linearly ordered coordinate types `α i`, and a field `F`,
if `tensorSupport T` is an antichain under the product partial order on `∀ i, α i`, then
`sliceRank T = sliceCoveringNumber (tensorSupport T)`. -/
theorem sliceRank_eq_sliceCoveringNumber_tensorSupport
    {ι : Type*} {α : ι → Type*} {F : Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    [∀ i, LinearOrder (α i)] [Field F]
    (hcard : 2 ≤ Fintype.card ι) {T : (∀ i, α i) → F}
    (hantichain : IsAntichain (· ≤ ·) (tensorSupport T : Set (∀ i, α i))) :
    sliceRank T = sliceCoveringNumber (tensorSupport T) := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  apply le_antisymm (sliceRank_le_sliceCoveringNumber_tensorSupport hcard T)
  set k : ℕ := sliceRank T
  obtain ⟨V, hdim, hann⟩ :=
    exists_annihilating_subspaces_of_hasSliceRankLe hcard (hasPartitionRankLe_sliceRank hcard T)
  let B : ∀ i : ι, Finset (α i) := fun i ↦ nonPivotSet (V i)
  have hBsum : ∑ i : ι, (B i).card ≤ k := by
    have hcodim :
        (∑ i : ι, (B i).card) + ∑ i : ι, Module.finrank F (V i) =
          ∑ i : ι, Fintype.card (α i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ card_nonPivotSet_add_finrank (V i)
    omega
  refine le_trans ?_ hBsum
  rw [sliceCoveringNumber_le_iff]
  have hcardSigma : Fintype.card (Σ i : ι, B i) = ∑ i : ι, (B i).card := by
    rw [Fintype.card_sigma]
    exact Finset.sum_congr rfl fun i _ ↦ Fintype.card_coe (B i)
  let e : Fin (∑ i : ι, (B i).card) ≃ Σ i : ι, B i :=
    (Fintype.equivFinOfCardEq hcardSigma).symm
  refine ⟨fun r ↦ (e r).1, fun r ↦ (e r).2.val, fun x₀ hx₀ ↦ ?_⟩
  suffices hex : ∃ i : ι, x₀ i ∈ B i by
    obtain ⟨i, hi⟩ := hex
    let r : Fin (∑ i : ι, (B i).card) := e.symm ⟨i, ⟨x₀ i, hi⟩⟩
    exact ⟨r, sigma_snd_val_eq_of_eq (e.apply_symm_apply _)⟩
  by_contra hnot
  push Not at hnot
  have hex_h : ∀ i : ι, ∃ h ∈ V i, h (x₀ i) = 1 ∧ ∀ b : α i, b < x₀ i → h b = 0 := fun i ↦ by
    have hmem := hnot i
    simpa only [B, mem_nonPivotSet_iff, not_not] using hmem
  choose h hhV hh1 hhlt using hex_h
  have hzero := hann h hhV
  rw [Finset.sum_eq_single x₀] at hzero
  · have hprod1 : (∏ i : ι, h i (x₀ i)) = 1 :=
      Finset.prod_eq_one fun i _ ↦ hh1 i
    rw [hprod1, mul_one] at hzero
    exact mem_tensorSupport.mp hx₀ hzero
  · intro x _ hxne
    by_cases hTx : T x = 0
    · simp [hTx]
    · have hxsupp : x ∈ tensorSupport T := mem_tensorSupport.mpr hTx
      by_cases hprod0 : (∏ i : ι, h i (x i)) = 0
      · simp [hprod0]
      · have hle : x₀ ≤ x := by
          intro i
          have hhi : h i (x i) ≠ 0 := fun h0 ↦
            hprod0 (Finset.prod_eq_zero (Finset.mem_univ i) h0)
          exact le_of_not_gt fun hlt ↦ hhi (hhlt i (x i) hlt)
        exact absurd (hantichain.eq hx₀ hxsupp hle) hxne.symm
  · intro hx0
    exact absurd (Finset.mem_univ x₀) hx0

/-- Corollary of `PaperLib.Combinatorics.sliceRank_eq_sliceCoveringNumber_tensorSupport` when the
support of `T` is contained in a given antichain `A`. -/
theorem sliceRank_eq_sliceCoveringNumber_tensorSupport_of_subset_antichain
    {ι : Type*} {α : ι → Type*} {F : Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    [∀ i, LinearOrder (α i)] [Field F]
    (hcard : 2 ≤ Fintype.card ι) {T : (∀ i, α i) → F} {A : Set (∀ i, α i)}
    (hsub : (tensorSupport T : Set (∀ i, α i)) ⊆ A)
    (hantichain : IsAntichain (· ≤ ·) A) :
    sliceRank T = sliceCoveringNumber (tensorSupport T) :=
  sliceRank_eq_sliceCoveringNumber_tensorSupport hcard (hantichain.subset hsub)

end SawinTaoIdentity

/-! ### 4. Antichain Realization and Sharpness Witnesses -/

section Witnesses

/-- The weight-`2` antichain `{(0, 1, 1), (1, 0, 1), (1, 1, 0)} ⊆ (Fin 3 → Fin 2)`. -/
def weightTwoAntichainFinThree : Finset (Fin 3 → Fin 2) :=
  {![0, 1, 1], ![1, 0, 1], ![1, 1, 0]}

/-- The indicator tensor of `PaperLib.Combinatorics.weightTwoAntichainFinThree` over `F`. -/
def weightTwoIndicatorFinThree (F : Type*) [Zero F] [One F] : (Fin 3 → Fin 2) → F :=
  fun x ↦ if x ∈ weightTwoAntichainFinThree then 1 else 0

/-- `weightTwoAntichainFinThree` is an antichain under the product partial order on
`Fin 3 → Fin 2`. -/
theorem isAntichain_weightTwoAntichainFinThree :
    IsAntichain (· ≤ ·) (weightTwoAntichainFinThree : Set (Fin 3 → Fin 2)) := by
  intro x hx y hy hxy hle
  simp only [Finset.mem_coe, weightTwoAntichainFinThree, Finset.mem_insert,
    Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  all_goals
    first
    | exact absurd rfl hxy
    | exact absurd (hle 0) (by decide)
    | exact absurd (hle 1) (by decide)
    | exact absurd (hle 2) (by decide)

/-- Over any nontrivial semiring `F`, the support of `weightTwoIndicatorFinThree F` is
`weightTwoAntichainFinThree`. -/
@[simp]
theorem tensorSupport_weightTwoIndicatorFinThree (F : Type*) [Semiring F] [Nontrivial F] :
    tensorSupport (weightTwoIndicatorFinThree F) = weightTwoAntichainFinThree := by
  ext x
  simp only [mem_tensorSupport, weightTwoIndicatorFinThree]
  split_ifs with hx <;> simp [hx]

/-- The weight-`2` antichain `{(0, 1, 1), (1, 0, 1), (1, 1, 0)}` has slice covering number `2`. -/
theorem sliceCoveringNumber_weightTwoAntichainFinThree :
    sliceCoveringNumber weightTwoAntichainFinThree = 2 := by
  apply le_antisymm
  · rw [sliceCoveringNumber_le_iff]
    refine ⟨![1, 2], ![1, 1], fun x hx ↦ ?_⟩
    simp only [weightTwoAntichainFinThree, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
  · rw [le_sliceCoveringNumber_iff]
    intro m ⟨f, a, hcov⟩
    by_contra hlt
    have hm : m < 2 := Nat.lt_of_not_ge hlt
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · obtain ⟨r, _⟩ := hcov ![0, 1, 1] (by decide)
      exact Fin.elim0 r
    · have hm1 : m = 1 := by omega
      subst hm1
      have h011 : (![0, 1, 1] : Fin 3 → Fin 2) (f 0) = a 0 := by
        obtain ⟨r, hr⟩ := hcov ![0, 1, 1] (by decide)
        rwa [Subsingleton.elim r 0] at hr
      have h101 : (![1, 0, 1] : Fin 3 → Fin 2) (f 0) = a 0 := by
        obtain ⟨r, hr⟩ := hcov ![1, 0, 1] (by decide)
        rwa [Subsingleton.elim r 0] at hr
      have h110 : (![1, 1, 0] : Fin 3 → Fin 2) (f 0) = a 0 := by
        obtain ⟨r, hr⟩ := hcov ![1, 1, 0] (by decide)
        rwa [Subsingleton.elim r 0] at hr
      match h : f 0 with
      | 0 =>
        rw [h] at h011 h101
        exact Fin.zero_ne_one (h011.trans h101.symm)
      | 1 =>
        rw [h] at h011 h101
        exact Fin.zero_ne_one (h101.trans h011.symm)
      | 2 =>
        rw [h] at h011 h110
        exact Fin.zero_ne_one (h110.trans h011.symm)

/-- Positive antichain witness: over any field `F`, the indicator tensor of
`{(0, 1, 1), (1, 0, 1), (1, 1, 0)}` on `Fin 3 → Fin 2` has slice rank `2` (equal to the slice
covering number of its support). -/
theorem sliceRank_weightTwoIndicatorFinThree (F : Type*) [Field F] :
    sliceRank (weightTwoIndicatorFinThree F) = 2 := by
  let S : Set (Fin 3 → Fin 2) := tensorSupport (weightTwoIndicatorFinThree F)
  have hanti : IsAntichain (· ≤ ·) S := by
    simp only [S, tensorSupport_weightTwoIndicatorFinThree]
    exact isAntichain_weightTwoAntichainFinThree
  rw [sliceRank_eq_sliceCoveringNumber_tensorSupport (by decide : 2 ≤ Fintype.card (Fin 3)) hanti,
    tensorSupport_weightTwoIndicatorFinThree, sliceCoveringNumber_weightTwoAntichainFinThree]

/-- For nonempty `ι` and `2 ≤ n` over a nontrivial semiring `F`, the support of the constant-one
tensor on `ι → Fin n` is the full cube `Finset.univ`, which is not an antichain. -/
theorem not_isAntichain_tensorSupport_const_one {ι : Type*} {F : Type*}
    [Fintype ι] [Nonempty ι] [Semiring F] [Nontrivial F] {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsAntichain (· ≤ ·)
      (tensorSupport (fun _ : ι → Fin n ↦ (1 : F)) : Set (ι → Fin n)) := by
  classical
  have : NeZero n := ⟨by omega⟩
  have hsupp : tensorSupport (fun _ : ι → Fin n ↦ (1 : F)) = Finset.univ := by
    ext x; simp [mem_tensorSupport]
  rw [hsupp, Finset.coe_univ]
  intro hanti
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hne : (fun _ : ι ↦ (0 : Fin n)) ≠ (fun _ : ι ↦ (1 : Fin n)) := by
    intro heq
    have hval : ((0 : Fin n) : ℕ) = ((1 : Fin n) : ℕ) := congrArg Fin.val (congrFun heq i₀)
    simp [Nat.mod_eq_of_lt (by omega : 1 < n)] at hval
  have hle : (fun _ : ι ↦ (0 : Fin n)) ≤ (fun _ : ι ↦ (1 : Fin n)) := fun _ ↦ Fin.zero_le _
  exact hanti (Set.mem_univ _) (Set.mem_univ _) hne hle

/-- For nonempty `ι` and `2 ≤ n` over a nontrivial semiring `F`, the slice covering number of the
support of the constant-one tensor on `ι → Fin n` equals `n`. -/
theorem sliceCoveringNumber_tensorSupport_const_one {ι : Type*} {F : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [Semiring F] [Nontrivial F] {n : ℕ} (hn : 2 ≤ n) :
    sliceCoveringNumber (tensorSupport (fun _ : ι → Fin n ↦ (1 : F))) = n := by
  have : NeZero n := ⟨by omega⟩
  have hsupp : tensorSupport (fun _ : ι → Fin n ↦ (1 : F)) = Finset.univ := by
    ext x; simp [mem_tensorSupport]
  rw [hsupp]
  exact sliceCoveringNumber_univ_const (by omega)

/-- Sharpness witness: for `2 ≤ Fintype.card ι` and `2 ≤ n` over any field `F`, the constant-one
tensor on `ι → Fin n` satisfies `sliceRank = 1 < n = sliceCoveringNumber (tensorSupport _)`,
showing that the antichain hypothesis in
`PaperLib.Combinatorics.sliceRank_eq_sliceCoveringNumber_tensorSupport` cannot be omitted. -/
theorem sliceRank_lt_sliceCoveringNumber_const_one {ι : Type*} {F : Type*}
    [Fintype ι] [DecidableEq ι] [Field F] (hcard : 2 ≤ Fintype.card ι) {n : ℕ} (hn : 2 ≤ n) :
    sliceRank (fun _ : ι → Fin n ↦ (1 : F)) = 1 ∧
      sliceCoveringNumber (tensorSupport (fun _ : ι → Fin n ↦ (1 : F))) = n ∧
      sliceRank (fun _ : ι → Fin n ↦ (1 : F)) <
        sliceCoveringNumber (tensorSupport (fun _ : ι → Fin n ↦ (1 : F))) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hsr : sliceRank (fun _ : ι → Fin n ↦ (1 : F)) = 1 := sliceRank_const_one hcard
  have hsc : sliceCoveringNumber (tensorSupport (fun _ : ι → Fin n ↦ (1 : F))) = n :=
    sliceCoveringNumber_tensorSupport_const_one hn
  exact ⟨hsr, hsc, by omega⟩

end Witnesses

end PaperLib.Combinatorics
