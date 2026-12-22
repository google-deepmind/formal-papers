/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Matroid.Connectivity
public import Mathlib.Combinatorics.Matroid.Minor.Order

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TautoSet

/-!
# Local Connectivity, Skewness, Tutte Linkage, Circumference, and Nested Linking

This module develops Tutte's local connectivity (`PaperLib.Matroid.localConn`), skewness
(`PaperLib.Matroid.IsSkew`) and its circuit-separation theory on arbitrary (possibly
infinite-rank) matroids, quantitative Tutte linkage (`PaperLib.Matroid.linkage`,
`PaperLib.Matroid.IsLinked`), matroid circumference (`PaperLib.Matroid.circumference`) with circuit
lifting and minor monotonicity, and the finite-matroid minor-reduction theorems: Geelen–Nelson–Walsh
nested linking, Tutte's linking theorem, and spanning-minor reduction, all under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `PaperLib.Matroid.localConn`: local connectivity `M.rk X + M.rk Y - M.rk (X ∪ Y)`, with
  `PaperLib.Matroid.localConn_def`, `PaperLib.Matroid.localConn_inter_ground_left`,
  `PaperLib.Matroid.localConn_inter_ground_right`, `PaperLib.Matroid.localConn_comm`,
  `PaperLib.Matroid.localConn_empty_left`, `PaperLib.Matroid.localConn_empty_right`,
  `PaperLib.Matroid.localConn_add_rk_union`, `PaperLib.Matroid.localConn_compl_eq_tutteConn`,
  and `PaperLib.Matroid.Iso.localConn_image`.
- `PaperLib.Matroid.IsSkew`: infinite-rank-valid skewness predicate
  `∀ I J, M.IsBasis' I X → M.IsBasis' J Y → M.Indep (I ∪ J) ∧ Disjoint I J`, with
  `PaperLib.Matroid.isSkew_iff`, `PaperLib.Matroid.IsSkew.symm`, `PaperLib.Matroid.isSkew_comm`,
  `PaperLib.Matroid.IsSkew.mono_left`, `PaperLib.Matroid.IsSkew.mono_right`,
  `PaperLib.Matroid.IsSkew.eRk_union_eq`, `PaperLib.Matroid.isSkew_iff_eRk_of_isRkFinite`,
  `PaperLib.Matroid.isSkew_iff_rk`, `PaperLib.Matroid.isSkew_iff_localConn_eq_zero`,
  `PaperLib.Matroid.IsSkew.isSeparator_restrict_union`,
  `PaperLib.Matroid.IsSkew.subset_or_subset_of_isCircuit`, and
  `PaperLib.Matroid.IsSkew.eq_or_eq_of_isCircuit_subset_union`.
- `PaperLib.Matroid.linkage` and `PaperLib.Matroid.IsLinked`: Tutte linkage
  `sInf {k : ℕ | ∃ A, X ⊆ A ∧ A ⊆ M.E \ Y ∧ M.tutteConn A = k}` and `k`-linked pairs, with
  `PaperLib.Matroid.linkage_def`, `PaperLib.Matroid.linkage_le_tutteConn`,
  `PaperLib.Matroid.exists_tutteConn_eq_linkage`, `PaperLib.Matroid.le_linkage_iff`,
  `PaperLib.Matroid.linkage_comm`, `PaperLib.Matroid.linkage_mono_left`,
  `PaperLib.Matroid.linkage_mono_right`, `PaperLib.Matroid.linkage_le_rk`,
  `PaperLib.Matroid.localConn_le_linkage`, `PaperLib.Matroid.Iso.linkage_image`,
  `PaperLib.Matroid.dual_linkage_eq`, `PaperLib.Matroid.isLinked_iff`,
  `PaperLib.Matroid.IsLinked.anti`, `PaperLib.Matroid.IsLinked.symm`,
  `PaperLib.Matroid.IsLinked.dual`, and `PaperLib.Matroid.dual_isLinked_iff`.
- `PaperLib.Matroid.circumference`: matroid circumference
  `sSup {m : ℕ | ∃ C, M.IsCircuit C ∧ C.encard = (m : ℕ∞)}` with minor monotonicity
  (`PaperLib.Matroid.IsMinor.circumference_le`) and uniform formula
  (`PaperLib.Matroid.unif_circumference_eq`).
- Nested linking, Tutte's linking theorem, and spanning-minor reduction:
  `PaperLib.Matroid.exists_isMinor_linkage_eq_chain`,
  `PaperLib.Matroid.exists_isMinor_linkage_eq`, and
  `PaperLib.Matroid.exists_isMinor_spanning_linkage_eq`.

## References

- W. T. Tutte, *Menger's theorem for matroids*, J. Res. Nat. Bur. Standards Sect. B **69B**
  (1965), 49–53, doi:10.6028/jres.069b.002.
- W. T. Tutte, *Connectivity in matroids*, Canad. J. Math. **18** (1966), 1301–1324,
  doi:10.4153/cjm-1966-129-2.
- J. G. Oxley, *Matroid Theory*, 2nd ed., Oxford University Press, 2011, Ch. 8 (including the
  Geelen–Nelson–Walsh nested linking theorem), ISBN 978-0-19-856694-6,
  doi:10.1093/acprof:oso/9780198566946.001.0001.
- N. Robertson and P. D. Seymour, *Graph minors. X. Obstructions to tree-decomposition*,
  J. Combin. Theory Ser. B **52** (1991), 153–190, doi:10.1016/0095-8956(91)90061-n.
- J. F. Geelen, B. Gerards, and G. Whittle, *Tangles, tree-decompositions and grids in matroids*,
  J. Combin. Theory Ser. B **99** (2009), 657–667, doi:10.1016/j.jctb.2007.10.008.
- K. Truemper, *Matroid Decomposition*, Academic Press, 1992, doi:10.1016/c2013-0-11622-4.
* Sean McGuinness, *Skew circuits and circumference in a binary matroid*, arXiv:2406.13861
  (2024) (source licensed under CC BY 4.0).
-/

public section

open Set

namespace PaperLib.Matroid

open _root_.Matroid

/-! ### 1. Local Connectivity -/

section LocalConn

variable {α β : Type*} {M : Matroid α} {N : Matroid β} {X X₁ X₂ Y Y₁ Y₂ : Set α}

/-- The local connectivity `⊓_M(X, Y) = M.rk X + M.rk Y - M.rk (X ∪ Y)` of two subsets `X` and `Y`
in `M`. When `X` and `Y` have finite rank (in particular whenever `[RankFinite M]`), submodularity
ensures `M.rk (X ∪ Y) ≤ M.rk X + M.rk Y` so natural-number subtraction does not truncate. -/
@[expose] noncomputable def localConn (M : Matroid α) (X Y : Set α) : ℕ :=
  M.rk X + M.rk Y - M.rk (X ∪ Y)

/-- Unfolded definition of `PaperLib.Matroid.localConn`. -/
lemma localConn_def (M : Matroid α) (X Y : Set α) :
    localConn M X Y = M.rk X + M.rk Y - M.rk (X ∪ Y) := rfl

/-- Intersecting the left argument with `M.E` does not change `localConn`. -/
@[simp] lemma localConn_inter_ground_left (M : Matroid α) (X Y : Set α) :
    localConn M (X ∩ M.E) Y = localConn M X Y := by
  have hunion : ((X ∩ M.E) ∪ Y) ∩ M.E = (X ∪ Y) ∩ M.E := by tauto_set
  rw [localConn_def, localConn_def, rk_inter_ground, ← M.rk_inter_ground ((X ∩ M.E) ∪ Y),
    hunion, rk_inter_ground]

/-- Symmetry of `PaperLib.Matroid.localConn`. -/
lemma localConn_comm (M : Matroid α) (X Y : Set α) : localConn M X Y = localConn M Y X := by
  rw [localConn_def, localConn_def, add_comm, union_comm]

/-- Intersecting the right argument with `M.E` does not change `localConn`. -/
@[simp] lemma localConn_inter_ground_right (M : Matroid α) (X Y : Set α) :
    localConn M X (Y ∩ M.E) = localConn M X Y := by
  rw [localConn_comm, localConn_inter_ground_left, localConn_comm]

/-- Local connectivity with `∅` on the left is `0`. -/
@[simp] lemma localConn_empty_left (M : Matroid α) (Y : Set α) : localConn M ∅ Y = 0 := by
  rw [localConn_def, rk_empty, zero_add, empty_union, Nat.sub_self]

/-- Local connectivity with `∅` on the right is `0`. -/
@[simp] lemma localConn_empty_right (M : Matroid α) (X : Set α) : localConn M X ∅ = 0 := by
  rw [localConn_comm, localConn_empty_left]

private lemma rk_union_le_rk_add_rk_of_isRkFinite (hX : M.IsRkFinite X) (hY : M.IsRkFinite Y) :
    M.rk (X ∪ Y) ≤ M.rk X + M.rk Y :=
  Nat.le_of_add_left_le (rk_inter_add_rk_union_le hX hY)

/-- Exact subtraction-free identity for local connectivity in a finite-rank matroid:
`localConn M X Y + M.rk (X ∪ Y) = M.rk X + M.rk Y`. -/
theorem localConn_add_rk_union [RankFinite M] (X Y : Set α) :
    localConn M X Y + M.rk (X ∪ Y) = M.rk X + M.rk Y := by
  have hle := rk_union_le_rk_add_rk_of_isRkFinite (M.isRkFinite_set X) (M.isRkFinite_set Y)
  rw [localConn_def]; omega

/-- In a finite-rank matroid, `localConn M X Y ≤ M.rk X`. -/
lemma localConn_le_rk_left [RankFinite M] (X Y : Set α) : localConn M X Y ≤ M.rk X := by
  have h1 := localConn_add_rk_union (M := M) X Y
  have h2 := M.rk_mono (subset_union_right (s := X) (t := Y))
  omega

/-- In a finite-rank matroid, `localConn M X Y ≤ M.rk Y`. -/
lemma localConn_le_rk_right [RankFinite M] (X Y : Set α) : localConn M X Y ≤ M.rk Y := by
  rw [localConn_comm]; exact localConn_le_rk_left Y X

/-- In a finite-rank matroid, `localConn` is monotone in its left argument. -/
theorem localConn_mono_left [RankFinite M] (hX : X₁ ⊆ X₂) :
    localConn M X₁ Y ≤ localConn M X₂ Y := by
  have hsub := M.rk_submod X₂ (X₁ ∪ Y)
  have h1 : M.rk X₁ ≤ M.rk (X₂ ∩ (X₁ ∪ Y)) :=
    M.rk_mono (subset_inter hX subset_union_left)
  have hunion : X₂ ∪ (X₁ ∪ Y) = X₂ ∪ Y := by tauto_set
  rw [hunion] at hsub
  have ha := localConn_add_rk_union (M := M) X₁ Y
  have hb := localConn_add_rk_union (M := M) X₂ Y
  omega

/-- In a finite-rank matroid, `localConn` is monotone in its right argument. -/
theorem localConn_mono_right [RankFinite M] (hY : Y₁ ⊆ Y₂) :
    localConn M X Y₁ ≤ localConn M X Y₂ := by
  rw [localConn_comm, localConn_comm M X Y₂]; exact localConn_mono_left hY

/-- In a finite-rank matroid, `localConn` is monotone in both arguments. -/
theorem localConn_mono [RankFinite M] (hX : X₁ ⊆ X₂) (hY : Y₁ ⊆ Y₂) :
    localConn M X₁ Y₁ ≤ localConn M X₂ Y₂ :=
  (localConn_mono_left hX).trans (localConn_mono_right hY)

/-- On any subset `X ⊆ M.E` of a finite-rank matroid, `localConn M X (M.E \ X)` equals Tutte
connectivity `M.tutteConn X`. -/
theorem localConn_compl_eq_tutteConn [RankFinite M] (hX : X ⊆ M.E) :
    localConn M X (M.E \ X) = M.tutteConn X := by
  have h1 := localConn_add_rk_union (M := M) X (M.E \ X)
  have h2 := M.tutteConn_add_rank X
  rw [union_sdiff_cancel hX, rk_ground] at h1
  omega

/-- Bundled matroid isomorphisms preserve `localConn` on ground-set subsets. -/
@[simp] lemma Iso.localConn_image (e : M.Iso N) (hX : X ⊆ M.E) (hY : Y ⊆ M.E) :
    localConn N (e.image X) (e.image Y) = localConn M X Y := by
  rw [localConn_def, localConn_def, ← e.image_union, e.rk_image hX, e.rk_image hY,
    e.rk_image (union_subset hX hY)]

end LocalConn

/-! ### 2. Skewness -/

section Skew

variable {α β : Type*} {M : Matroid α} {N : Matroid β} {X X' Y Y' C C₁ C₂ : Set α}

/-- Two subsets `X` and `Y` of a matroid `M` are *skew* if for every `M`-basis `I` of `X ∩ M.E`
and every `M`-basis `J` of `Y ∩ M.E`, `I ∪ J` is independent in `M` and `I` and `J` are disjoint.
When `X` and `Y` have finite rank in `M`, this coincides with
`M.eRk (X ∪ Y) = M.eRk X + M.eRk Y`. -/
@[expose] def IsSkew (M : Matroid α) (X Y : Set α) : Prop :=
  ∀ I J : Set α, M.IsBasis' I X → M.IsBasis' J Y → M.Indep (I ∪ J) ∧ Disjoint I J

/-- Characterization of `PaperLib.Matroid.IsSkew`. -/
@[grind =] lemma isSkew_iff :
    IsSkew M X Y ↔
      ∀ I J : Set α, M.IsBasis' I X → M.IsBasis' J Y → M.Indep (I ∪ J) ∧ Disjoint I J :=
  Iff.rfl

/-- Symmetry of skewness. -/
lemma IsSkew.symm (h : IsSkew M X Y) : IsSkew M Y X := by
  intro J I hJ hI
  obtain ⟨hIJ, hdj⟩ := h I J hI hJ
  exact ⟨union_comm I J ▸ hIJ, hdj.symm⟩

/-- Commutativity equivalence for `PaperLib.Matroid.IsSkew`. -/
lemma isSkew_comm : IsSkew M X Y ↔ IsSkew M Y X := ⟨IsSkew.symm, IsSkew.symm⟩

/-- Intersecting the left argument with `M.E` does not change `IsSkew`. -/
@[simp] lemma isSkew_inter_ground_left (M : Matroid α) (X Y : Set α) :
    IsSkew M (X ∩ M.E) Y ↔ IsSkew M X Y := by
  simp only [isSkew_iff, isBasis'_iff_isBasis_inter_ground, inter_assoc, inter_self]

/-- Intersecting the right argument with `M.E` does not change `IsSkew`. -/
@[simp] lemma isSkew_inter_ground_right (M : Matroid α) (X Y : Set α) :
    IsSkew M X (Y ∩ M.E) ↔ IsSkew M X Y := by
  rw [isSkew_comm, isSkew_inter_ground_left, isSkew_comm]

/-- Every set is skew to `∅` on the left. -/
@[simp] lemma isSkew_empty_left (M : Matroid α) (Y : Set α) : IsSkew M ∅ Y := by
  intro I J hI hJ
  have hIeq : I = ∅ := eq_empty_of_subset_empty hI.subset
  subst hIeq
  exact ⟨by simpa using hJ.indep, empty_disjoint _⟩

/-- Every set is skew to `∅` on the right. -/
@[simp] lemma isSkew_empty_right (M : Matroid α) (X : Set α) : IsSkew M X ∅ := by
  rw [isSkew_comm]; exact isSkew_empty_left M X

/-- Skewness is hereditary on the left in arbitrary (possibly infinite-rank) matroids. -/
lemma IsSkew.mono_left (h : IsSkew M X Y) (hX' : X' ⊆ X) : IsSkew M X' Y := by
  intro I' J hI' hJ
  obtain ⟨I, hI, hI'I⟩ := hI'.indep.subset_isBasis'_of_subset (hI'.subset.trans hX')
  obtain ⟨hIJ, hdj⟩ := h I J hI hJ
  exact ⟨hIJ.subset (union_subset_union_left J hI'I), hdj.mono_left hI'I⟩

/-- Skewness is hereditary on the right in arbitrary (possibly infinite-rank) matroids. -/
lemma IsSkew.mono_right (h : IsSkew M X Y) (hY' : Y' ⊆ Y) : IsSkew M X Y' :=
  (h.symm.mono_left hY').symm

/-- Unconditional extended-rank additivity for skew sets (including infinite rank). -/
theorem IsSkew.eRk_union_eq (h : IsSkew M X Y) :
    M.eRk (X ∪ Y) = M.eRk X + M.eRk Y := by
  obtain ⟨I, hI⟩ := M.exists_isBasis' X
  obtain ⟨J, hJ⟩ := M.exists_isBasis' Y
  obtain ⟨hIJ, hdj⟩ := h I J hI hJ
  refine le_antisymm ?_ ?_
  · have hcl : (X ∪ Y) ∩ M.E ⊆ M.closure (I ∪ J) := by
      rw [union_inter_distrib_right]
      exact union_subset
        (hI.isBasis_inter_ground.subset_closure.trans (M.closure_mono subset_union_left))
        (hJ.isBasis_inter_ground.subset_closure.trans (M.closure_mono subset_union_right))
    calc
      M.eRk (X ∪ Y) = M.eRk ((X ∪ Y) ∩ M.E) := (M.eRk_inter_ground _).symm
      _ ≤ M.eRk (M.closure (I ∪ J)) := M.eRk_mono hcl
      _ = M.eRk (I ∪ J) := M.eRk_closure_eq _
      _ = (I ∪ J).encard := hIJ.eRk_eq_encard
      _ = I.encard + J.encard := encard_union_eq hdj
      _ = M.eRk X + M.eRk Y := by rw [hI.encard_eq_eRk, hJ.encard_eq_eRk]
  · calc
      M.eRk X + M.eRk Y = I.encard + J.encard := by rw [hI.encard_eq_eRk, hJ.encard_eq_eRk]
      _ = (I ∪ J).encard := (encard_union_eq hdj).symm
      _ = M.eRk (I ∪ J) := hIJ.eRk_eq_encard.symm
      _ ≤ M.eRk (X ∪ Y) := M.eRk_mono (union_subset_union hI.subset hJ.subset)

/-- Extended-rank characterization of skewness on finite-rank subsets `X` and `Y`. -/
theorem isSkew_iff_eRk_of_isRkFinite (hX : M.IsRkFinite X) (hY : M.IsRkFinite Y) :
    IsSkew M X Y ↔ M.eRk (X ∪ Y) = M.eRk X + M.eRk Y := by
  refine ⟨IsSkew.eRk_union_eq, fun heq I J hI hJ ↦ ?_⟩
  have hIf : I.Finite := hI.finite_iff_isRkFinite.mpr hX
  have hJf : J.Finite := hJ.finite_iff_isRkFinite.mpr hY
  have hIJf : (I ∪ J).Finite := hIf.union hJf
  have hcl : (X ∪ Y) ∩ M.E ⊆ M.closure (I ∪ J) := by
    rw [union_inter_distrib_right]
    exact union_subset
      (hI.isBasis_inter_ground.subset_closure.trans (M.closure_mono subset_union_left))
      (hJ.isBasis_inter_ground.subset_closure.trans (M.closure_mono subset_union_right))
  have h1 : M.eRk X + M.eRk Y ≤ M.eRk (I ∪ J) := by
    calc
      M.eRk X + M.eRk Y = M.eRk (X ∪ Y) := heq.symm
      _ = M.eRk ((X ∪ Y) ∩ M.E) := (M.eRk_inter_ground _).symm
      _ ≤ M.eRk (M.closure (I ∪ J)) := M.eRk_mono hcl
      _ = M.eRk (I ∪ J) := M.eRk_closure_eq _
  have h2 : M.eRk (I ∪ J) ≤ (I ∪ J).encard := M.eRk_le_encard _
  have h3 : (I ∪ J).encard ≤ I.encard + J.encard := encard_union_le I J
  have h4 : I.encard + J.encard = M.eRk X + M.eRk Y := by
    rw [hI.encard_eq_eRk, hJ.encard_eq_eRk]
  have hle_enc : (I ∪ J).encard ≤ M.eRk (I ∪ J) := by
    calc
      (I ∪ J).encard ≤ I.encard + J.encard := h3
      _ = M.eRk X + M.eRk Y := h4
      _ ≤ M.eRk (I ∪ J) := h1
  have hindep : M.Indep (I ∪ J) :=
    (M.isRkFinite_of_finite hIJf).indep_of_encard_le_eRk hle_enc
  have henc_eq : (I ∪ J).encard = I.encard + J.encard :=
    le_antisymm h3 (h4 ▸ h1.trans h2)
  have hadd : (I ∪ J).encard + (I ∩ J).encard = (I ∪ J).encard + 0 := by
    rw [encard_union_add_encard_inter, ← henc_eq, add_zero]
  have hinter0 : (I ∩ J).encard = 0 := WithTop.add_left_cancel hIJf.encard_lt_top.ne hadd
  exact ⟨hindep, disjoint_iff_inter_eq_empty.mpr (encard_eq_zero.mp hinter0)⟩

/-- Extended-rank characterization of skewness in a finite-rank matroid. -/
theorem isSkew_iff_eRk [RankFinite M] :
    IsSkew M X Y ↔ M.eRk (X ∪ Y) = M.eRk X + M.eRk Y :=
  isSkew_iff_eRk_of_isRkFinite (M.isRkFinite_set X) (M.isRkFinite_set Y)

/-- Natural-number rank characterization of skewness on finite-rank subsets `X` and `Y`. -/
lemma isSkew_iff_rk_of_isRkFinite (hX : M.IsRkFinite X) (hY : M.IsRkFinite Y) :
    IsSkew M X Y ↔ M.rk (X ∪ Y) = M.rk X + M.rk Y := by
  rw [isSkew_iff_eRk_of_isRkFinite hX hY, ← cast_rk_eq (hX.union hY), ← cast_rk_eq hX,
    ← cast_rk_eq hY, ← Nat.cast_add, Nat.cast_inj]

/-- Natural-number rank characterization of skewness in a finite-rank matroid. -/
lemma isSkew_iff_rk [RankFinite M] :
    IsSkew M X Y ↔ M.rk (X ∪ Y) = M.rk X + M.rk Y :=
  isSkew_iff_rk_of_isRkFinite (M.isRkFinite_set X) (M.isRkFinite_set Y)

/-- In a finite-rank matroid, `X` and `Y` are skew if and only if `localConn M X Y = 0`. -/
theorem isSkew_iff_localConn_eq_zero [RankFinite M] :
    IsSkew M X Y ↔ localConn M X Y = 0 := by
  rw [isSkew_iff_rk]
  have h := localConn_add_rk_union (M := M) X Y
  omega

/-- Bundled matroid isomorphisms preserve skewness on ground-set subsets. -/
@[simp] lemma Iso.isSkew_image_iff (e : M.Iso N) (hX : X ⊆ M.E) (hY : Y ⊆ M.E) :
    IsSkew N (e.image X) (e.image Y) ↔ IsSkew M X Y := by
  constructor
  · intro h I J hI hJ
    have hIE : I ⊆ M.E := hI.indep.subset_ground
    have hJE : J ⊆ M.E := hJ.indep.subset_ground
    have hI' : N.IsBasis' (e.image I) (e.image X) := by
      rw [isBasis'_iff_isBasis_inter_ground, inter_eq_self_of_subset_left (e.image_subset_ground X)]
      exact (e.isBasis_image_iff hIE hX).mpr
        (by simpa [inter_eq_self_of_subset_left hX] using hI.isBasis_inter_ground)
    have hJ' : N.IsBasis' (e.image J) (e.image Y) := by
      rw [isBasis'_iff_isBasis_inter_ground, inter_eq_self_of_subset_left (e.image_subset_ground Y)]
      exact (e.isBasis_image_iff hJE hY).mpr
        (by simpa [inter_eq_self_of_subset_left hY] using hJ.isBasis_inter_ground)
    obtain ⟨hIJ', hdj'⟩ := h (e.image I) (e.image J) hI' hJ'
    rw [← e.image_union, e.indep_image_iff (union_subset hIE hJE)] at hIJ'
    refine ⟨hIJ', disjoint_iff_inter_eq_empty.mpr ?_⟩
    have hinter : e.image (I ∩ J) = ∅ := by
      rw [e.image_inter]; exact disjoint_iff_inter_eq_empty.mp hdj'
    have hback := congr_arg e.symm.image hinter
    rwa [e.symm_image_image (inter_subset_left.trans hIE), e.symm.image_empty] at hback
  · intro h I' J' hI' hJ'
    have hI'E : I' ⊆ N.E := hI'.indep.subset_ground
    have hJ'E : J' ⊆ N.E := hJ'.indep.subset_ground
    have hI : M.IsBasis' (e.symm.image I') X := by
      rw [isBasis'_iff_isBasis_inter_ground, inter_eq_self_of_subset_left hX,
        ← e.symm_image_image hX]
      refine (e.symm.isBasis_image_iff hI'E (e.image_subset_ground X)).mpr ?_
      simpa [inter_eq_self_of_subset_left (e.image_subset_ground X)] using hI'.isBasis_inter_ground
    have hJ : M.IsBasis' (e.symm.image J') Y := by
      rw [isBasis'_iff_isBasis_inter_ground, inter_eq_self_of_subset_left hY,
        ← e.symm_image_image hY]
      refine (e.symm.isBasis_image_iff hJ'E (e.image_subset_ground Y)).mpr ?_
      simpa [inter_eq_self_of_subset_left (e.image_subset_ground Y)] using hJ'.isBasis_inter_ground
    obtain ⟨hIJ, hdj⟩ := h (e.symm.image I') (e.symm.image J') hI hJ
    rw [← e.symm.image_union, e.symm.indep_image_iff (union_subset hI'E hJ'E)] at hIJ
    refine ⟨hIJ, disjoint_iff_inter_eq_empty.mpr ?_⟩
    have hinter : e.symm.image (I' ∩ J') = ∅ := by
      rw [e.symm.image_inter]; exact disjoint_iff_inter_eq_empty.mp hdj
    have hfwd := congr_arg e.image hinter
    rwa [e.image_symm_image (inter_subset_left.trans hI'E), e.image_empty] at hfwd

/-- Any circuit contained in the union of two skew subsets `X, Y` (without rank-finiteness)
lies entirely in `X` or entirely in `Y`. -/
theorem IsSkew.subset_or_subset_of_isCircuit (h : IsSkew M X Y)
    (hC : M.IsCircuit C) (hCsub : C ⊆ X ∪ Y) : C ⊆ X ∨ C ⊆ Y := by
  by_contra! hnot
  have hIX : M.Indep (C ∩ X) := hC.ssubset_indep <|
    inter_subset_left.ssubset_of_ne fun hEq ↦ hnot.1 (hEq ▸ inter_subset_right)
  have hCX_ne : (C ∩ X).Nonempty := by
    obtain ⟨x, hxC, hxY⟩ := not_subset.mp hnot.2
    exact ⟨x, hxC, (hCsub hxC).resolve_right hxY⟩
  have hIY : M.Indep (C \ X) := hC.ssubset_indep <|
    sdiff_subset.ssubset_of_ne fun hEq ↦ by
      obtain ⟨x, hxC, hxX⟩ := hCX_ne
      have hx_diff : x ∈ C \ X := hEq.symm ▸ hxC
      exact hx_diff.2 hxX
  have hCYsub : C \ X ⊆ Y := fun x ⟨hxC, hxX⟩ ↦ (hCsub hxC).resolve_left hxX
  obtain ⟨I, hI, hCI⟩ := hIX.subset_isBasis'_of_subset inter_subset_right
  obtain ⟨J, hJ, hCJ⟩ := hIY.subset_isBasis'_of_subset hCYsub
  have hIJ : M.Indep (I ∪ J) := (h I J hI hJ).1
  have hCeq : C = (C ∩ X) ∪ (C \ X) := (inter_union_sdiff C X).symm
  exact hC.not_indep (hIJ.subset (hCeq ▸ union_subset_union hCI hCJ))

/-- If `X, Y ⊆ M.E` are disjoint skew sets (in an arbitrary matroid `M`), then `X` is a separator
of the restriction `M ↾ (X ∪ Y)`. -/
theorem IsSkew.isSeparator_restrict_union (h : IsSkew M X Y)
    (hXE : X ⊆ M.E) (hYE : Y ⊆ M.E) (hdj : Disjoint X Y) :
    (M ↾ (X ∪ Y)).IsSeparator X := by
  refine isSeparator_iff_forall_isCircuit.mpr ⟨subset_union_left, fun C hC ↦ ?_⟩
  obtain ⟨hCM, hCsub⟩ := (restrict_isCircuit_iff (union_subset hXE hYE)).mp hC
  exact (h.subset_or_subset_of_isCircuit hCM hCsub).imp_right
    fun hCY ↦ hdj.symm.mono_left hCY

/-- If `C₁` and `C₂` are skew circuits of `M` (without rank-finiteness), then the only circuits
of `M` contained in `C₁ ∪ C₂` are `C₁` and `C₂` themselves. -/
theorem IsSkew.eq_or_eq_of_isCircuit_subset_union (hC₁ : M.IsCircuit C₁) (hC₂ : M.IsCircuit C₂)
    (hskew : IsSkew M C₁ C₂) (hC : M.IsCircuit C) (hsub : C ⊆ C₁ ∪ C₂) :
    C = C₁ ∨ C = C₂ :=
  (hskew.subset_or_subset_of_isCircuit hC hsub).imp
    (hC.eq_of_subset_isCircuit hC₁) (hC.eq_of_subset_isCircuit hC₂)

end Skew

/-! ### 3. Tutte Linkage and Linked Sets -/

section Linkage

variable {α β : Type*} {M : Matroid α} {N : Matroid β} {X X₁ X₂ Y Y₁ Y₂ A : Set α} {k k' : ℕ}

/-- The Tutte linkage `κ_M(X, Y)` between sets `X` and `Y` in `M`, defined as the minimum of
`M.tutteConn A` over all subsets `A` satisfying `X ⊆ A ⊆ M.E \ Y` (defaulting to `0` if no such
`A` exists, i.e. when `¬ X ⊆ M.E` or `¬ Disjoint X Y`). -/
@[expose] noncomputable def linkage (M : Matroid α) (X Y : Set α) : ℕ :=
  sInf {k : ℕ | ∃ A : Set α, X ⊆ A ∧ A ⊆ M.E \ Y ∧ M.tutteConn A = k}

/-- Unfolded definition of `PaperLib.Matroid.linkage`. -/
lemma linkage_def (M : Matroid α) (X Y : Set α) :
    linkage M X Y = sInf {k : ℕ | ∃ A : Set α, X ⊆ A ∧ A ⊆ M.E \ Y ∧ M.tutteConn A = k} := rfl

/-- Any separating set `A` with `X ⊆ A ⊆ M.E \ Y` gives `linkage M X Y ≤ M.tutteConn A`. -/
lemma linkage_le_tutteConn (hXA : X ⊆ A) (hAY : A ⊆ M.E \ Y) :
    linkage M X Y ≤ M.tutteConn A :=
  Nat.sInf_le ⟨A, hXA, hAY, rfl⟩

/-- Whenever `X ⊆ M.E` and `Disjoint X Y`, there exists a separating set `A` with `X ⊆ A ⊆ M.E \ Y`
attaining `M.tutteConn A = linkage M X Y`. -/
lemma exists_tutteConn_eq_linkage (hX : X ⊆ M.E) (hdj : Disjoint X Y) :
    ∃ A : Set α, X ⊆ A ∧ A ⊆ M.E \ Y ∧ M.tutteConn A = linkage M X Y := by
  obtain ⟨A, hXA, hAY, hEq⟩ := Nat.sInf_mem
    (s := {k : ℕ | ∃ A : Set α, X ⊆ A ∧ A ⊆ M.E \ Y ∧ M.tutteConn A = k})
    ⟨M.tutteConn X, X, Subset.rfl, subset_sdiff.mpr ⟨hX, hdj⟩, rfl⟩
  exact ⟨A, hXA, hAY, hEq⟩

/-- Lower-bound characterization of `linkage M X Y` when `X ⊆ M.E` and `Disjoint X Y`. -/
lemma le_linkage_iff (hX : X ⊆ M.E) (hdj : Disjoint X Y) :
    k ≤ linkage M X Y ↔ ∀ A : Set α, X ⊆ A → A ⊆ M.E \ Y → k ≤ M.tutteConn A := by
  refine ⟨fun hk A hXA hAY ↦ hk.trans (linkage_le_tutteConn hXA hAY), fun h ↦ ?_⟩
  obtain ⟨A, hXA, hAY, hEq⟩ := exists_tutteConn_eq_linkage hX hdj
  exact hEq ▸ h A hXA hAY

/-- Tutte linkage with `∅` on the left is `0`. -/
@[simp] lemma linkage_empty_left (M : Matroid α) (Y : Set α) : linkage M ∅ Y = 0 :=
  Nat.eq_zero_of_le_zero <| (linkage_le_tutteConn Subset.rfl (empty_subset _)).trans_eq
    M.tutteConn_empty

/-- Tutte linkage with `∅` on the right is `0`. -/
@[simp] lemma linkage_empty_right (M : Matroid α) (X : Set α) : linkage M X ∅ = 0 := by
  by_cases hX : X ⊆ M.E
  · exact Nat.eq_zero_of_le_zero <|
      (linkage_le_tutteConn hX (sdiff_empty.symm ▸ Subset.rfl)).trans_eq M.tutteConn_ground
  · have hemp : {k : ℕ | ∃ A : Set α, X ⊆ A ∧ A ⊆ M.E \ ∅ ∧ M.tutteConn A = k} = ∅ := by
      ext m; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro A hXA hAE _
      exact hX (hXA.trans (hAE.trans sdiff_subset))
    rw [linkage_def, hemp, Nat.sInf_empty]

/-- Symmetry of Tutte linkage on subsets `X, Y ⊆ M.E`. -/
theorem linkage_comm (hX : X ⊆ M.E) (hY : Y ⊆ M.E) : linkage M X Y = linkage M Y X := by
  have hset :
      {k : ℕ | ∃ A : Set α, X ⊆ A ∧ A ⊆ M.E \ Y ∧ M.tutteConn A = k} =
        {k : ℕ | ∃ B : Set α, Y ⊆ B ∧ B ⊆ M.E \ X ∧ M.tutteConn B = k} := by
    ext k
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨A, hXA, hAY, rfl⟩
      refine ⟨M.E \ A, fun y hy ↦ ⟨hY hy, fun hyA ↦ (hAY hyA).2 hy⟩,
        fun x ⟨hxE, hxA⟩ ↦ ⟨hxE, fun hxX ↦ hxA (hXA hxX)⟩, M.tutteConn_compl A⟩
    · rintro ⟨B, hYB, hBX, rfl⟩
      refine ⟨M.E \ B, fun x hx ↦ ⟨hX hx, fun hxB ↦ (hBX hxB).2 hx⟩,
        fun y ⟨hyE, hyB⟩ ↦ ⟨hyE, fun hyY ↦ hyB (hYB hyY)⟩, M.tutteConn_compl B⟩
  rw [linkage_def, hset, ← linkage_def]

/-- Left monotonicity of Tutte linkage below a disjoint ground-set subset. -/
lemma linkage_mono_left (hX : X₁ ⊆ X₂) (hX₂ : X₂ ⊆ M.E) (hdj : Disjoint X₂ Y) :
    linkage M X₁ Y ≤ linkage M X₂ Y := by
  obtain ⟨A, hX₂A, hAY, hEq⟩ := exists_tutteConn_eq_linkage hX₂ hdj
  exact hEq ▸ linkage_le_tutteConn (hX.trans hX₂A) hAY

/-- Right monotonicity of Tutte linkage below a disjoint ground-set subset. -/
lemma linkage_mono_right (hY : Y₁ ⊆ Y₂) (hX : X ⊆ M.E) (hdj : Disjoint X Y₂) :
    linkage M X Y₁ ≤ linkage M X Y₂ := by
  obtain ⟨A, hXA, hAY₂, hEq⟩ := exists_tutteConn_eq_linkage hX hdj
  exact hEq ▸ linkage_le_tutteConn hXA (hAY₂.trans (sdiff_subset_sdiff_right hY))

private lemma linkage_eq_zero_of_not_subset_sdiff (h : ¬ (X ⊆ M.E ∧ Disjoint X Y)) :
    linkage M X Y = 0 := by
  have hemp : {k : ℕ | ∃ A : Set α, X ⊆ A ∧ A ⊆ M.E \ Y ∧ M.tutteConn A = k} = ∅ := by
    ext m; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
    intro A hXA hAY _
    exact h (subset_sdiff.mp (hXA.trans hAY))
  rw [linkage_def, hemp, Nat.sInf_empty]

/-- In a finite-rank matroid, `linkage M X Y ≤ M.rk X`. -/
lemma linkage_le_rk [RankFinite M] (X Y : Set α) : linkage M X Y ≤ M.rk X := by
  by_cases h : X ⊆ M.E ∧ Disjoint X Y
  · exact (linkage_le_tutteConn Subset.rfl (subset_sdiff.mpr h)).trans (M.tutteConn_le_rk X)
  · rw [linkage_eq_zero_of_not_subset_sdiff h]; exact Nat.zero_le _

/-- In a finite-rank matroid, `linkage M X Y ≤ M.rk Y`. -/
lemma linkage_le_rk_right [RankFinite M] (X Y : Set α) : linkage M X Y ≤ M.rk Y := by
  by_cases h : X ⊆ M.E ∧ Disjoint X Y
  · exact (linkage_le_tutteConn (subset_sdiff.mpr h) Subset.rfl).trans
      (by rw [tutteConn_compl]; exact M.tutteConn_le_rk Y)
  · rw [linkage_eq_zero_of_not_subset_sdiff h]; exact Nat.zero_le _

/-- In a finite-rank matroid, local connectivity is a lower bound on Tutte linkage whenever
`X ⊆ M.E` and `Disjoint X Y`. -/
theorem localConn_le_linkage [RankFinite M] (hX : X ⊆ M.E) (hdj : Disjoint X Y) :
    localConn M X Y ≤ linkage M X Y := by
  obtain ⟨A, hXA, hAY, hEq⟩ := exists_tutteConn_eq_linkage hX hdj
  have hAE : A ⊆ M.E := hAY.trans sdiff_subset
  have hYEA : Y ∩ M.E ⊆ M.E \ A := fun y ⟨hyY, hyE⟩ ↦ ⟨hyE, fun hyA ↦ (hAY hyA).2 hyY⟩
  rw [← hEq, ← localConn_compl_eq_tutteConn hAE, ← localConn_inter_ground_right M X Y]
  exact localConn_mono hXA hYEA

/-- Bundled matroid isomorphisms preserve `linkage` on ground-set subsets. -/
@[simp] lemma Iso.linkage_image (e : M.Iso N) (hX : X ⊆ M.E) (hY : Y ⊆ M.E) :
    linkage N (e.image X) (e.image Y) = linkage M X Y := by
  have hset :
      {k : ℕ | ∃ B : Set β, e.image X ⊆ B ∧ B ⊆ N.E \ e.image Y ∧ N.tutteConn B = k} =
        {k : ℕ | ∃ A : Set α, X ⊆ A ∧ A ⊆ M.E \ Y ∧ M.tutteConn A = k} := by
    ext k
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨B, hXB, hBY, rfl⟩
      have hBE : B ⊆ N.E := hBY.trans sdiff_subset
      refine ⟨e.symm.image B, ?_, ?_, ?_⟩
      · simpa only [e.symm_image_image hX] using e.symm.image_mono hXB
      · have hsub := e.symm.image_mono hBY
        rwa [e.symm.image_sdiff, e.symm.image_ground, e.symm_image_image hY] at hsub
      · rw [← e.tutteConn_image (e.symm.image_subset_ground B), e.image_symm_image hBE]
    · rintro ⟨A, hXA, hAY, rfl⟩
      have hAE : A ⊆ M.E := hAY.trans sdiff_subset
      refine ⟨e.image A, e.image_mono hXA, ?_, e.tutteConn_image hAE⟩
      rw [← e.image_ground, ← e.image_sdiff]
      exact e.image_mono hAY
  rw [linkage_def, hset, ← linkage_def]

/-- Whitney duality invariance of Tutte linkage on any finite matroid. -/
@[simp] theorem dual_linkage_eq [M.Finite] (X Y : Set α) : linkage M✶ X Y = linkage M X Y := by
  simp only [linkage_def, dual_ground, dual_tutteConn_eq]

/-- Two subsets `X, Y` of `M.E` are *`k`-linked* (`IsLinked M k X Y`) if `X ⊆ M.E`, `Y ⊆ M.E`,
`Disjoint X Y`, and `k ≤ linkage M X Y`. -/
@[expose] def IsLinked (M : Matroid α) (k : ℕ) (X Y : Set α) : Prop :=
  X ⊆ M.E ∧ Y ⊆ M.E ∧ Disjoint X Y ∧ k ≤ linkage M X Y

/-- Characterization of `PaperLib.Matroid.IsLinked`. -/
@[grind =] lemma isLinked_iff :
    IsLinked M k X Y ↔ X ⊆ M.E ∧ Y ⊆ M.E ∧ Disjoint X Y ∧ k ≤ linkage M X Y := Iff.rfl

/-- Downward monotonicity of `IsLinked` in the linkage parameter `k`. -/
lemma IsLinked.anti (h : IsLinked M k X Y) (hk : k' ≤ k) : IsLinked M k' X Y :=
  ⟨h.1, h.2.1, h.2.2.1, hk.trans h.2.2.2⟩

/-- Symmetry of `IsLinked`. -/
lemma IsLinked.symm (h : IsLinked M k X Y) : IsLinked M k Y X :=
  ⟨h.2.1, h.1, h.2.2.1.symm, by rw [linkage_comm h.2.1 h.1]; exact h.2.2.2⟩

/-- Commutativity equivalence for `PaperLib.Matroid.IsLinked`. -/
lemma isLinked_comm : IsLinked M k X Y ↔ IsLinked M k Y X := ⟨IsLinked.symm, IsLinked.symm⟩

/-- Left monotonicity of `IsLinked` under enlarging `X` inside `M.E \ Y`. -/
lemma IsLinked.mono_left (h : IsLinked M k X₁ Y) (hX : X₁ ⊆ X₂) (hX₂ : X₂ ⊆ M.E)
    (hdj : Disjoint X₂ Y) : IsLinked M k X₂ Y :=
  ⟨hX₂, h.2.1, hdj, h.2.2.2.trans (linkage_mono_left hX hX₂ hdj)⟩

/-- Right monotonicity of `IsLinked` under enlarging `Y` inside `M.E \ X`. -/
lemma IsLinked.mono_right (h : IsLinked M k X Y₁) (hY : Y₁ ⊆ Y₂) (hY₂ : Y₂ ⊆ M.E)
    (hdj : Disjoint X Y₂) : IsLinked M k X Y₂ :=
  ⟨h.1, hY₂, hdj, h.2.2.2.trans (linkage_mono_right hY h.1 hdj)⟩

/-- Whitney duality invariance of `IsLinked` on finite matroids. -/
lemma IsLinked.dual [M.Finite] (h : IsLinked M k X Y) : IsLinked M✶ k X Y :=
  ⟨h.1, h.2.1, h.2.2.1, by rw [dual_linkage_eq]; exact h.2.2.2⟩

/-- Whitney duality equivalence for `IsLinked` on finite matroids. -/
@[simp] theorem dual_isLinked_iff [M.Finite] :
    IsLinked M✶ k X Y ↔ IsLinked M k X Y := by
  simp only [isLinked_iff, dual_ground, dual_linkage_eq]

/-- Bundled matroid isomorphisms preserve `PaperLib.Matroid.IsLinked` on ground-set subsets. -/
lemma Iso.isLinked_image_iff (e : M.Iso N) (hX : X ⊆ M.E) (hY : Y ⊆ M.E) :
    IsLinked N k (e.image X) (e.image Y) ↔ IsLinked M k X Y := by
  rw [isLinked_iff, isLinked_iff, Iso.linkage_image e hX hY,
    and_iff_right (e.image_subset_ground X), and_iff_right (e.image_subset_ground Y),
    and_iff_right hX, and_iff_right hY,
    disjoint_iff_inter_eq_empty, disjoint_iff_inter_eq_empty, ← e.image_inter]
  refine and_congr_left fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ by rw [h, e.image_empty]⟩
  have h1 := congr_arg e.symm.image h
  rwa [e.symm_image_image (inter_subset_left.trans hX), e.symm.image_empty] at h1

end Linkage

/-! ### 4. Circumference and Circuit Lifting -/

section Circumference

variable {α β : Type*} {M N : Matroid α} {P : Matroid β} {C : Set α}

/-- The circumference `c(M)` of a matroid `M`, defined as the supremum of finite circuit sizes
`sSup {m : ℕ | ∃ C, M.IsCircuit C ∧ C.encard = (m : ℕ∞)}`. Note that `sSup` on `ℕ` returns `0`
both when `M` has no finite circuits and when the finite circuit sizes of `M` are unbounded
above (which can occur on infinite matroids). -/
@[expose] noncomputable def circumference (M : Matroid α) : ℕ :=
  sSup {m : ℕ | ∃ C : Set α, M.IsCircuit C ∧ C.encard = (m : ℕ∞)}

/-- Unfolded definition of `PaperLib.Matroid.circumference`. -/
lemma circumference_def (M : Matroid α) :
    circumference M = sSup {m : ℕ | ∃ C : Set α, M.IsCircuit C ∧ C.encard = (m : ℕ∞)} := rfl

private lemma bddAbove_circuit_sizes [M.Finite] :
    BddAbove {m : ℕ | ∃ C : Set α, M.IsCircuit C ∧ C.encard = (m : ℕ∞)} := by
  refine ⟨M.E.ncard, fun m ⟨C, hC, hm⟩ ↦ ?_⟩
  have hle : (m : ℕ∞) ≤ (M.E.ncard : ℕ∞) := by
    rw [← hm, M.ground_finite.cast_ncard_eq]
    exact encard_mono hC.subset_ground
  exact Nat.cast_le.mp hle

/-- In a finite matroid, every circuit has cardinality at most `circumference M`. -/
lemma IsCircuit.ncard_le_circumference [M.Finite] (hC : M.IsCircuit C) :
    C.ncard ≤ circumference M :=
  le_csSup bddAbove_circuit_sizes ⟨C, hC, (M.set_finite C hC.subset_ground).cast_ncard_eq.symm⟩

/-- In a finite matroid, `circumference M ≤ M.E.ncard`. -/
lemma circumference_le_ncard_ground (M : Matroid α) [M.Finite] : circumference M ≤ M.E.ncard := by
  refine csSup_le' fun m ⟨C, hC, hm⟩ ↦ ?_
  have hle : (m : ℕ∞) ≤ (M.E.ncard : ℕ∞) := by
    rw [← hm, M.ground_finite.cast_ncard_eq]
    exact encard_mono hC.subset_ground
  exact Nat.cast_le.mp hle

/-- Any matroid whose ground set `M.E` is independent has circumference `0`. -/
lemma circumference_eq_zero_of_indep (h : M.Indep M.E) : circumference M = 0 := by
  have hemp : {m : ℕ | ∃ C : Set α, M.IsCircuit C ∧ C.encard = (m : ℕ∞)} = ∅ := by
    ext m; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
    intro C hC _
    exact hC.not_indep (h.subset hC.subset_ground)
  rw [circumference_def, hemp, sSup_empty, Nat.bot_eq_zero]

/-- A finite matroid has circumference `0` if and only if its ground set `M.E` is independent. -/
lemma circumference_eq_zero_iff [M.Finite] : circumference M = 0 ↔ M.Indep M.E := by
  refine ⟨fun h ↦ by_contra fun hnot ↦ ?_, circumference_eq_zero_of_indep⟩
  obtain ⟨C, hCsub, hC⟩ := ((not_indep_iff Subset.rfl).mp hnot).exists_isCircuit_subset
  have hpos : 0 < C.ncard := (ncard_pos (M.set_finite C hCsub)).mpr hC.nonempty
  have hle := IsCircuit.ncard_le_circumference hC
  omega

/-- Every finite dependent matroid (`¬ M.Indep M.E`) has a circuit attaining `circumference M`. -/
lemma exists_isCircuit_ncard_eq_circumference [M.Finite] (h : ¬ M.Indep M.E) :
    ∃ C : Set α, M.IsCircuit C ∧ C.ncard = circumference M := by
  obtain ⟨C₀, _, hC₀⟩ := ((not_indep_iff Subset.rfl).mp h).exists_isCircuit_subset
  have hC₀fin : C₀.Finite := M.set_finite C₀ hC₀.subset_ground
  have hne : {m : ℕ | ∃ C : Set α, M.IsCircuit C ∧ C.encard = (m : ℕ∞)}.Nonempty :=
    ⟨C₀.ncard, C₀, hC₀, hC₀fin.cast_ncard_eq.symm⟩
  obtain ⟨C, hC, hEq⟩ := Nat.sSup_mem hne bddAbove_circuit_sizes
  exact ⟨C, hC, Nat.cast_injective ((M.set_finite C hC.subset_ground).cast_ncard_eq.trans hEq)⟩

/-- Bundled matroid isomorphisms preserve circumference. -/
theorem Iso.circumference_eq (e : M.Iso P) : circumference M = circumference P := by
  have hset :
      {m : ℕ | ∃ C : Set α, M.IsCircuit C ∧ C.encard = (m : ℕ∞)} =
        {m : ℕ | ∃ D : Set β, P.IsCircuit D ∧ D.encard = (m : ℕ∞)} := by
    ext m
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨C, hC, hcard⟩
      refine ⟨e.image C, (e.isCircuit_image_iff hC.subset_ground).mpr hC, ?_⟩
      rwa [e.encard_image hC.subset_ground]
    · rintro ⟨D, hD, hcard⟩
      refine ⟨e.symm.image D, (e.symm.isCircuit_image_iff hD.subset_ground).mpr hD, ?_⟩
      rwa [e.symm.encard_image hD.subset_ground]
  rw [circumference_def, hset, ← circumference_def]

/-- Lifting circuits from a minor `N ≤m M`: every circuit `C` of `N` is contained in a circuit
`C'` of `M` (obtained by lifting through the contracted basis `B_I` via `M.Dep (C ∪ B_I)`). -/
theorem IsCircuit.exists_superset_isCircuit_of_isMinor (hNM : N ≤m M) (hC : N.IsCircuit C) :
    ∃ C' : Set α, M.IsCircuit C' ∧ C ⊆ C' := by
  obtain ⟨I, D, rfl⟩ := hNM
  have hCI : (M ／ I).IsCircuit C := (delete_isCircuit_iff.mp hC).1
  obtain ⟨B_I, hBI⟩ := M.exists_isBasis' I
  rw [hBI.contract_eq_contract_delete, delete_isCircuit_iff] at hCI
  have hdep : M.Dep (C ∪ B_I) := (hBI.indep.contract_dep_iff.mp hCI.1.dep).2
  obtain ⟨C', hC'sub, hC'⟩ := hdep.exists_isCircuit_subset
  refine ⟨C', hC', fun e heC ↦ by_contra fun heC' ↦ ?_⟩
  have hsub_u : C' ⊆ (C' \ B_I) ∪ B_I := fun x hx ↦
    by_cases (fun hxB : x ∈ B_I ↦ Or.inr hxB) fun hxB ↦ Or.inl ⟨hx, hxB⟩
  have hdep' : (M ／ B_I).Dep (C' \ B_I) := by
    rw [hBI.indep.contract_dep_iff, and_iff_right disjoint_sdiff_left]
    exact hC'.dep.superset hsub_u (union_subset (sdiff_subset.trans hC'.subset_ground)
      hBI.indep.subset_ground)
  have hsub' : C' \ B_I ⊆ C := fun x hx ↦ (hC'sub hx.1).elim id fun hxB ↦ False.elim (hx.2 hxB)
  have hEq := hCI.1.eq_of_dep_subset hdep' hsub'
  exact heC' (hEq ▸ heC).1

/-- Minor monotonicity of circumference on finite matroids: if `N ≤m M`, then
`circumference N ≤ circumference M`. -/
theorem IsMinor.circumference_le [M.Finite] (hNM : N ≤m M) :
    circumference N ≤ circumference M := by
  refine csSup_le' fun m ⟨C, hC, hm⟩ ↦ ?_
  obtain ⟨C', hC', hCC'⟩ := IsCircuit.exists_superset_isCircuit_of_isMinor hNM hC
  have hC'fin : C'.Finite := M.set_finite C' hC'.subset_ground
  have hm_eq : m = C.ncard :=
    (Nat.cast_injective ((hC'fin.subset hCC').cast_ncard_eq.trans hm)).symm
  rw [hm_eq]
  exact (ncard_le_ncard hCC' hC'fin).trans (IsCircuit.ncard_le_circumference hC')

/-- Exact circumference formula for canonical uniform matroids `unif k n`: equal to `k + 1` when
`k < n`, and `0` when `n ≤ k`. -/
@[simp] theorem unif_circumference_eq (k n : ℕ) :
    circumference (unif k n) = if k < n then k + 1 else 0 := by
  split_ifs with hkn
  · refine le_antisymm ?_ ?_
    · refine csSup_le' fun m ⟨C, hC, hm⟩ ↦ ?_
      rw [unif_isCircuit_iff] at hC
      have hcast : (m : ℕ∞) = ((k + 1 : ℕ) : ℕ∞) := by simpa [hC] using hm.symm
      exact (Nat.cast_inj.mp hcast).le
    · have hle : ((k + 1 : ℕ) : ℕ∞) ≤ (univ : Set (Fin n)).encard := by
        rw [show (univ : Set (Fin n)).encard = (n : ℕ∞) by simp]
        exact Nat.cast_le.mpr hkn
      obtain ⟨C, _, hCcard⟩ := exists_subset_encard_eq hle
      have hCcard' : C.encard = (k : ℕ∞) + 1 := by simpa using hCcard
      have hC : (unif k n).IsCircuit C := unif_isCircuit_iff.mpr hCcard'
      have hCfin : C.Finite := (unif k n).set_finite C hC.subset_ground
      have hCnc : C.ncard = k + 1 := Nat.cast_injective (hCfin.cast_ncard_eq.trans hCcard)
      exact hCnc ▸ IsCircuit.ncard_le_circumference hC
  · refine circumference_eq_zero_of_indep ?_
    rw [unif_ground, unif_indep_iff, show (univ : Set (Fin n)).encard = (n : ℕ∞) by simp]
    exact Nat.cast_le.mpr (not_lt.mp hkn)

end Circumference

/-! ### 5. Geelen–Nelson–Walsh Nested Linking, Tutte Linking, and Spanning-Minor Reduction -/

section LinkingTheorems

variable {α : Type*} {M N : Matroid α} {X Y : Set α} {e : α}

private lemma IsMinor.finite [M.Finite] (hNM : N ≤m M) : N.Finite := by
  obtain ⟨C, D, rfl⟩ := hNM; infer_instance

private lemma deleteElem_restrict_eq {M : Matroid α} (hX : X ⊆ M.E) (heX : e ∉ X) :
    (M ＼ {e}) ↾ X = M ↾ X := by
  rw [delete_eq_restrict]
  exact M.restrict_restrict_eq (subset_sdiff.mpr ⟨hX, disjoint_singleton_right.mpr heX⟩)

private lemma contractElem_restrict_eq {M : Matroid α} (hX : X ⊆ M.E) (heE : e ∈ M.E)
    (hecl : e ∉ M.closure X) : (M ／ {e}) ↾ X = M ↾ X := by
  have henl : M.IsNonloop e := isNonloop_of_notMem_closure hecl heE
  rw [Matroid.restrict_eq_restrict_iff]
  intro I hIX
  have heI : e ∉ I := fun h ↦ hecl (M.subset_closure X hX (hIX h))
  rw [henl.contractElem_indep_iff, and_iff_right heI]
  refine ⟨fun h ↦ h.subset (subset_insert e I), fun hI ↦ ?_⟩
  exact (hI.insert_indep_iff_of_notMem heI).mpr ⟨heE, fun hcl ↦ hecl (M.closure_mono hIX hcl)⟩

private lemma compl_insert_eq {E A : Set α} (heE : e ∈ E) (heA : e ∉ A) :
    insert e (E \ insert e A) = E \ A := by
  ext x
  simp only [mem_insert_iff, mem_sdiff]
  by_cases hx : x = e
  · subst hx; simp [heE, heA]
  · simp [hx]

private lemma deleteElem_tutteConn_eq_of_isColoop [RankFinite M] {A : Set α}
    (hc : M.IsColoop e) (hA : A ⊆ M.E \ {e}) :
    (M ＼ {e}).tutteConn A = M.tutteConn A := by
  have h1 := (M ＼ {e}).tutteConn_add_rank A
  have h2 := M.tutteConn_add_rank A
  have hrk_del : (M ＼ {e}).rank + 1 = M.rank := hc.deleteElem_rank_add_one_eq
  have heA : e ∉ A := (subset_sdiff.mp hA).2.symm.notMem_of_mem_left rfl
  have hcomp_eq : (M ＼ {e}).E \ A = M.E \ insert e A := by
    rw [delete_ground]; ext x; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]; tauto
  have hcomp_ins : insert e (M.E \ insert e A) = M.E \ A := compl_insert_eq hc.mem_ground heA
  have he_not_comp : e ∉ M.E \ insert e A := fun h ↦ h.2 (mem_insert e A)
  have hecl : e ∉ M.closure (M.E \ insert e A) := hc.mem_closure_iff_mem.not.mpr he_not_comp
  have hrk_comp : M.rk (M.E \ A) = M.rk (M.E \ insert e A) + 1 := by
    have hcast : M.eRk (insert e (M.E \ insert e A)) = M.eRk (M.E \ insert e A) + 1 :=
      eRk_insert_eq_add_one ⟨hc.mem_ground, hecl⟩
    rw [← cast_rk_eq (M.isRkFinite_set _), ← cast_rk_eq (M.isRkFinite_set _), ← Nat.cast_one,
      ← Nat.cast_add, Nat.cast_inj] at hcast
    rwa [hcomp_ins] at hcast
  have hs1 : A \ {e} = A := (disjoint_singleton_right.mpr heA).sdiff_eq_left
  have hs2 : (M.E \ insert e A) \ {e} = M.E \ insert e A :=
    (disjoint_singleton_right.mpr he_not_comp).sdiff_eq_left
  rw [delete_rk_eq, hs1, hcomp_eq, delete_rk_eq, hs2] at h1
  omega

private lemma deleteElem_tutteConn_add_rank_of_not_isColoop [RankFinite M] {A : Set α}
    (hnc : ¬ M.IsColoop e) (hA : A ⊆ M.E \ {e}) :
    (M ＼ {e}).tutteConn A + M.rank = M.rk A + M.rk (M.E \ insert e A) := by
  have h1 := (M ＼ {e}).tutteConn_add_rank A
  have hrk : (M ＼ {e}).rank = M.rank := deleteElem_rank_eq_of_not_isColoop hnc
  have heA : e ∉ A := (subset_sdiff.mp hA).2.symm.notMem_of_mem_left rfl
  have hs1 : A \ {e} = A := (disjoint_singleton_right.mpr heA).sdiff_eq_left
  have hcomp_eq : ((M ＼ {e}).E \ A) \ {e} = M.E \ insert e A := by
    rw [delete_ground]; ext x; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]; tauto
  rw [hrk, delete_rk_eq, hs1, delete_rk_eq, hcomp_eq] at h1
  exact h1

private lemma deleteElem_tutteConn_le [RankFinite M] {A : Set α} (hA : A ⊆ M.E \ {e}) :
    (M ＼ {e}).tutteConn A ≤ M.tutteConn A ∧ (M ＼ {e}).tutteConn A ≤ M.tutteConn (insert e A) := by
  by_cases hc : M.IsColoop e
  · have hEq := deleteElem_tutteConn_eq_of_isColoop hc hA
    have heA : e ∉ A := (subset_sdiff.mp hA).2.symm.notMem_of_mem_left rfl
    have he_not_comp : e ∉ M.E \ insert e A := fun h ↦ h.2 (mem_insert e A)
    have hcomp_ins : insert e (M.E \ insert e A) = M.E \ A := compl_insert_eq hc.mem_ground heA
    have hrk_A : M.rk (insert e A) = M.rk A + 1 := by
      have hcast := eRk_insert_eq_add_one ⟨hc.mem_ground, hc.mem_closure_iff_mem.not.mpr heA⟩
      rwa [← cast_rk_eq (M.isRkFinite_set _), ← cast_rk_eq (M.isRkFinite_set _),
        ← Nat.cast_one, ← Nat.cast_add, Nat.cast_inj] at hcast
    have hrk_c : M.rk (M.E \ A) = M.rk (M.E \ insert e A) + 1 := by
      have hcast := eRk_insert_eq_add_one
        ⟨hc.mem_ground, hc.mem_closure_iff_mem.not.mpr he_not_comp⟩
      rw [← cast_rk_eq (M.isRkFinite_set _), ← cast_rk_eq (M.isRkFinite_set _),
        ← Nat.cast_one, ← Nat.cast_add, Nat.cast_inj] at hcast
      rwa [hcomp_ins] at hcast
    have htc1 := M.tutteConn_add_rank A
    have htc2 := M.tutteConn_add_rank (insert e A)
    have htc_eq : M.tutteConn (insert e A) = M.tutteConn A := by omega
    rw [hEq, htc_eq]
    exact ⟨le_rfl, le_rfl⟩
  · have hdel := deleteElem_tutteConn_add_rank_of_not_isColoop hc hA
    have htc1 := M.tutteConn_add_rank A
    have htc2 := M.tutteConn_add_rank (insert e A)
    have hm1 := M.rk_mono
      (sdiff_subset_sdiff_right (subset_insert e A) : M.E \ insert e A ⊆ M.E \ A)
    have hm2 := M.rk_mono (subset_insert e A)
    omega

private lemma contractElem_tutteConn_add_rank_of_isNonloop [RankFinite M] {A : Set α}
    (henl : M.IsNonloop e) (hA : A ⊆ M.E \ {e}) :
    (M ／ {e}).tutteConn A + M.rank + 1 = M.rk (insert e A) + M.rk (M.E \ A) := by
  have h1 := (M ／ {e}).tutteConn_add_rank A
  have hrk : (M ／ {e}).rank + 1 = M.rank := henl.contractElem_rank_add_one_eq
  have hrke : M.rk {e} = 1 := by rw [henl.indep.rk_eq_ncard, ncard_singleton]
  have hA1 := M.contract_rk_add_rk_eq {e} A
  have hA2 := M.contract_rk_add_rk_eq {e} ((M ／ {e}).E \ A)
  have heE : e ∈ M.E := henl.mem_ground
  have heA : e ∉ A := (subset_sdiff.mp hA).2.symm.notMem_of_mem_left rfl
  have hu1 : A ∪ {e} = insert e A := union_singleton
  have hu2 : ((M ／ {e}).E \ A) ∪ {e} = M.E \ A := by
    rw [contract_ground]
    ext x; simp only [mem_union, mem_sdiff, mem_singleton_iff]
    by_cases hx : x = e
    · subst hx; simp [heE, heA]
    · simp [hx]
  rw [hu1, hrke] at hA1
  rw [hu2, hrke] at hA2
  omega

private lemma linkage_deleteElem_le [RankFinite M] (heX : e ∉ X)
    (hX : X ⊆ M.E) (hdj : Disjoint X Y) :
    linkage (M ＼ {e}) X Y ≤ linkage M X Y := by
  obtain ⟨A, hXA, hAY, hEq⟩ := exists_tutteConn_eq_linkage hX hdj
  have hAs_sub : A \ {e} ⊆ (M ＼ {e}).E \ Y := by
    rw [delete_ground]; exact fun x ⟨hxA, hxe⟩ ↦ ⟨⟨(hAY hxA).1, hxe⟩, (hAY hxA).2⟩
  have hXA' : X ⊆ A \ {e} := subset_sdiff.mpr ⟨hXA, disjoint_singleton_right.mpr heX⟩
  have hAs_E : A \ {e} ⊆ M.E \ {e} := by
    have := hAs_sub.trans sdiff_subset; rwa [delete_ground] at this
  have hle := deleteElem_tutteConn_le hAs_E
  refine (linkage_le_tutteConn hXA' hAs_sub).trans ?_
  by_cases heA : e ∈ A
  · have hEqA : insert e (A \ {e}) = A := insert_sdiff_self_of_mem heA
    exact hEq ▸ show (M ＼ {e}).tutteConn (A \ {e}) ≤ M.tutteConn A from
      by simpa only [hEqA] using hle.2
  · have hEqA : A \ {e} = A := (disjoint_singleton_right.mpr heA).sdiff_eq_left
    exact hEq ▸ show (M ＼ {e}).tutteConn (A \ {e}) ≤ M.tutteConn A from
      by simpa only [hEqA] using hle.1

private lemma linkage_contractElem_le [M.Finite] (heX : e ∉ X)
    (hX : X ⊆ M.E) (hdj : Disjoint X Y) :
    linkage (M ／ {e}) X Y ≤ linkage M X Y := by
  rw [← dual_linkage_eq (M := M ／ {e}) X Y, dual_contract, ← dual_linkage_eq (M := M) X Y]
  exact linkage_deleteElem_le heX hX hdj

private lemma linkage_deleteElem_eq_of_forall [RankFinite M] (heX : e ∉ X)
    (hX : X ⊆ M.E) (hdj : Disjoint X Y)
    (hstep : ∀ A, X ⊆ A → A ⊆ M.E \ {e} → A ⊆ (M ＼ {e}).E \ Y →
      linkage M X Y ≤ (M ＼ {e}).tutteConn A) :
    linkage (M ＼ {e}) X Y = linkage M X Y := by
  refine le_antisymm (linkage_deleteElem_le heX hX hdj) ?_
  have hX' : X ⊆ (M ＼ {e}).E := subset_sdiff.mpr ⟨hX, disjoint_singleton_right.mpr heX⟩
  rw [le_linkage_iff hX' hdj]
  intro A hXA hAY
  have hAE : A ⊆ M.E \ {e} := by
    have := hAY.trans sdiff_subset; rwa [delete_ground] at this
  exact hstep A hXA hAE hAY

private lemma linkage_deleteElem_eq_of_isColoop [RankFinite M] (hc : M.IsColoop e)
    (heX : e ∉ X) (hX : X ⊆ M.E) (hdj : Disjoint X Y) :
    linkage (M ＼ {e}) X Y = linkage M X Y := by
  refine linkage_deleteElem_eq_of_forall heX hX hdj fun A hXA hAE hAY ↦ ?_
  rw [deleteElem_tutteConn_eq_of_isColoop hc hAE]
  exact linkage_le_tutteConn hXA (hAY.trans (sdiff_subset_sdiff_left (M.delete_subset_ground {e})))

private lemma linkage_deleteElem_eq_of_mem_closure_left [RankFinite M] (hecl : e ∈ M.closure X)
    (heX : e ∉ X) (heY : e ∉ Y) (hX : X ⊆ M.E) (hdj : Disjoint X Y) :
    linkage (M ＼ {e}) X Y = linkage M X Y := by
  have heE : e ∈ M.E := M.closure_subset_ground X hecl
  have hnc : ¬ M.IsColoop e := fun hc ↦ heX (hc.mem_of_mem_closure hecl)
  refine linkage_deleteElem_eq_of_forall heX hX hdj fun A hXA hAE hAY ↦ ?_
  have hdel := deleteElem_tutteConn_add_rank_of_not_isColoop hnc hAE
  have hrkA : M.rk (insert e A) = M.rk A :=
    (mem_closure_iff_rk_insert_eq (M.isRkFinite_set A) heE).mp (M.closure_mono hXA hecl)
  have htc : (M ＼ {e}).tutteConn A = M.tutteConn (insert e A) := by
    have h2 := M.tutteConn_add_rank (insert e A)
    omega
  rw [htc]
  refine linkage_le_tutteConn (hXA.trans (subset_insert e A)) ?_
  exact insert_subset ⟨heE, heY⟩ (hAY.trans (sdiff_subset_sdiff_left (M.delete_subset_ground {e})))

private lemma linkage_deleteElem_eq_of_mem_closure_right [RankFinite M] {Y₀ : Set α}
    (hYsub : Y₀ ⊆ Y) (hY : Y ⊆ M.E) (hecl : e ∈ M.closure Y₀) (heX : e ∉ X) (heY : e ∉ Y)
    (hX : X ⊆ M.E) (hdj : Disjoint X Y) :
    linkage (M ＼ {e}) X Y = linkage M X Y := by
  have heE : e ∈ M.E := M.closure_subset_ground Y₀ hecl
  have hnc : ¬ M.IsColoop e := fun hc ↦ heY (hYsub (hc.mem_of_mem_closure hecl))
  refine linkage_deleteElem_eq_of_forall heX hX hdj fun A hXA hAE hAY ↦ ?_
  have hdel := deleteElem_tutteConn_add_rank_of_not_isColoop hnc hAE
  have heA : e ∉ A := (subset_sdiff.mp hAE).2.symm.notMem_of_mem_left rfl
  have hYcomp : Y₀ ⊆ M.E \ insert e A := by
    intro y hy
    have hyY : y ∈ Y := hYsub hy
    refine ⟨hY hyY, fun hmem ↦ hmem.elim (fun h ↦ heY (h ▸ hyY)) fun hyA ↦ (hAY hyA).2 hyY⟩
  have hrk_comp : M.rk (M.E \ A) = M.rk (M.E \ insert e A) := by
    have hrk := (mem_closure_iff_rk_insert_eq (M.isRkFinite_set _) heE).mp
      (M.closure_mono hYcomp hecl)
    rwa [compl_insert_eq heE heA] at hrk
  have htc : (M ＼ {e}).tutteConn A = M.tutteConn A := by
    have h2 := M.tutteConn_add_rank A
    omega
  rw [htc]
  exact linkage_le_tutteConn hXA (hAY.trans (sdiff_subset_sdiff_left (M.delete_subset_ground {e})))

private lemma tutteConn_uncross_delete_contract [RankFinite M] {A B : Set α}
    (hnc : ¬ M.IsColoop e) (henl : M.IsNonloop e)
    (hAE : A ⊆ M.E \ {e}) (hBE : B ⊆ M.E \ {e}) :
    M.tutteConn (A ∩ B) + M.tutteConn (insert e (A ∪ B)) ≤
      (M ＼ {e}).tutteConn A + (M ／ {e}).tutteConn B + 1 := by
  have heE : e ∈ M.E := henl.mem_ground
  have heA : e ∉ A := (subset_sdiff.mp hAE).2.symm.notMem_of_mem_left rfl
  have heB : e ∉ B := (subset_sdiff.mp hBE).2.symm.notMem_of_mem_left rfl
  have hdel_eq := deleteElem_tutteConn_add_rank_of_not_isColoop hnc hAE
  have hcon_eq := contractElem_tutteConn_add_rank_of_isNonloop henl hBE
  have hsub1 := M.rk_submod A (insert e B)
  have hinter1 : A ∩ insert e B = A ∩ B := by
    ext x; simp only [mem_inter_iff, mem_insert_iff]
    exact ⟨fun ⟨hxA, hx⟩ ↦ ⟨hxA, hx.resolve_left fun h ↦ heA (h ▸ hxA)⟩,
      fun ⟨hxA, hxB⟩ ↦ ⟨hxA, Or.inr hxB⟩⟩
  have hunion1 : A ∪ insert e B = insert e (A ∪ B) := by
    ext x; simp only [mem_union, mem_insert_iff]; tauto
  rw [hinter1, hunion1] at hsub1
  have hsub2 := M.rk_submod (M.E \ insert e A) (M.E \ B)
  have hinter2 : (M.E \ insert e A) ∩ (M.E \ B) = M.E \ insert e (A ∪ B) := by
    ext x; simp only [mem_inter_iff, mem_sdiff, mem_insert_iff, mem_union]; tauto
  have hunion2 : (M.E \ insert e A) ∪ (M.E \ B) = M.E \ (A ∩ B) := by
    ext x; simp only [mem_union, mem_sdiff, mem_insert_iff, mem_inter_iff]
    constructor
    · rintro (⟨hxE, hx⟩ | ⟨hxE, hxB⟩)
      · exact ⟨hxE, fun ⟨hxA, _⟩ ↦ hx (Or.inr hxA)⟩
      · exact ⟨hxE, fun ⟨_, hxB'⟩ ↦ hxB hxB'⟩
    · rintro ⟨hxE, hnot⟩
      by_cases hxe : x = e
      · exact Or.inr ⟨hxE, hxe ▸ heB⟩
      · by_cases hxA : x ∈ A
        · exact Or.inr ⟨hxE, fun hxB ↦ hnot ⟨hxA, hxB⟩⟩
        · exact Or.inl ⟨hxE, fun h ↦ h.elim hxe hxA⟩
  rw [hinter2, hunion2] at hsub2
  have htc_inter := M.tutteConn_add_rank (A ∩ B)
  have htc_union := M.tutteConn_add_rank (insert e (A ∪ B))
  omega

private lemma not_both_linkage_lt_of_subset [M.Finite] {Y₁ Y₂ : Set α}
    (hnc : ¬ M.IsColoop e) (henl : M.IsNonloop e)
    (hX : X ⊆ M.E) (heX : e ∉ X)
    (hY₁ : Y₁ ⊆ M.E \ X) (heY₁ : e ∉ Y₁)
    (hY₂ : Y₂ ⊆ M.E \ X) (heY₂ : e ∉ Y₂)
    (hcomp : Y₁ ⊆ Y₂ ∨ Y₂ ⊆ Y₁)
    (hdel : linkage (M ＼ {e}) X Y₁ < linkage M X Y₁)
    (hcon : linkage (M ／ {e}) X Y₂ < linkage M X Y₂) : False := by
  have heE : e ∈ M.E := henl.mem_ground
  have hXdel : X ⊆ (M ＼ {e}).E := subset_sdiff.mpr ⟨hX, disjoint_singleton_right.mpr heX⟩
  have hXcon : X ⊆ (M ／ {e}).E := subset_sdiff.mpr ⟨hX, disjoint_singleton_right.mpr heX⟩
  have hdj₁ : Disjoint X Y₁ := disjoint_sdiff_right.mono_right hY₁
  have hdj₂ : Disjoint X Y₂ := disjoint_sdiff_right.mono_right hY₂
  obtain ⟨A, hXA, hAY₁, hAdel⟩ := exists_tutteConn_eq_linkage hXdel hdj₁
  obtain ⟨B, hXB, hBY₂, hBcon⟩ := exists_tutteConn_eq_linkage hXcon hdj₂
  have hAE : A ⊆ M.E \ {e} := by
    have := hAY₁.trans sdiff_subset; rwa [delete_ground] at this
  have hBE : B ⊆ M.E \ {e} := by
    have := hBY₂.trans sdiff_subset; rwa [contract_ground] at this
  have huncross := tutteConn_uncross_delete_contract hnc henl hAE hBE
  have hA_M : A ⊆ M.E \ Y₁ := hAY₁.trans (sdiff_subset_sdiff_left (M.delete_subset_ground {e}))
  have hB_M : B ⊆ M.E \ Y₂ :=
    hBY₂.trans (sdiff_subset_sdiff_left (M.contract_ground_subset_ground {e}))
  rcases hcomp with h₁₂ | h₂₁
  · have h_inter_le : linkage M X Y₂ ≤ M.tutteConn (A ∩ B) :=
      linkage_le_tutteConn (subset_inter hXA hXB) (inter_subset_right.trans hB_M)
    have h_union_le : linkage M X Y₁ ≤ M.tutteConn (insert e (A ∪ B)) := by
      refine linkage_le_tutteConn (hXA.trans (subset_union_left.trans (subset_insert e _))) ?_
      exact insert_subset ⟨heE, heY₁⟩
        (union_subset hA_M (hB_M.trans (sdiff_subset_sdiff_right h₁₂)))
    omega
  · have h_inter_le : linkage M X Y₁ ≤ M.tutteConn (A ∩ B) :=
      linkage_le_tutteConn (subset_inter hXA hXB) (inter_subset_left.trans hA_M)
    have h_union_le : linkage M X Y₂ ≤ M.tutteConn (insert e (A ∪ B)) := by
      refine linkage_le_tutteConn (hXB.trans (subset_union_right.trans (subset_insert e _))) ?_
      exact insert_subset ⟨heE, heY₂⟩
        (union_subset (hA_M.trans (sdiff_subset_sdiff_right h₂₁)) hB_M)
    omega

/-- **Geelen–Nelson–Walsh Nested Linking Theorem**: in a finite matroid `M`, given `X ⊆ M.E` and
a monotone chain `Y : Fin m → Set α` (`1 ≤ m`) with `∀ i, Y i ⊆ M.E \ X`, there exists a minor
`N ≤m M` on ground set `X ∪ Y ⟨m - 1, _⟩` preserving `M ↾ X`, `M ↾ Y ⟨0, _⟩`, and every
linkage `linkage M X (Y i)`. -/
theorem exists_isMinor_linkage_eq_chain [M.Finite] {m : ℕ} (hm : 1 ≤ m)
    (hX : X ⊆ M.E) {Y : Fin m → Set α} (hYmono : Monotone Y)
    (hYsub : ∀ i, Y i ⊆ M.E \ X) :
    ∃ N : Matroid α, N ≤m M ∧ N.E = X ∪ Y ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ ∧
      (∀ i, linkage N X (Y i) = linkage M X (Y i)) ∧
      N ↾ X = M ↾ X ∧ N ↾ Y ⟨0, hm⟩ = M ↾ Y ⟨0, hm⟩ := by
  let i₀ : Fin m := ⟨0, hm⟩
  let iLast : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
  have hind : ∀ (n : ℕ) (M : Matroid α) [M.Finite],
      X ⊆ M.E → (∀ i, Y i ⊆ M.E \ X) → (M.E \ (X ∪ Y iLast)).ncard ≤ n →
      ∃ N : Matroid α, N ≤m M ∧ N.E = X ∪ Y iLast ∧
        (∀ i, linkage N X (Y i) = linkage M X (Y i)) ∧
        N ↾ X = M ↾ X ∧ N ↾ Y i₀ = M ↾ Y i₀ := by
    intro n
    induction n with
    | zero =>
      intro M _ hXM hYM hcard
      have hemp : M.E \ (X ∪ Y iLast) = ∅ :=
        (ncard_eq_zero M.ground_finite.sdiff).mp (Nat.eq_zero_of_le_zero hcard)
      have hsub : M.E ⊆ X ∪ Y iLast := sdiff_eq_empty.mp hemp
      have hsup : X ∪ Y iLast ⊆ M.E := union_subset hXM ((hYM iLast).trans sdiff_subset)
      exact ⟨M, IsMinor.refl, Subset.antisymm hsub hsup, fun _ ↦ rfl, rfl, rfl⟩
    | succ n ih =>
      intro M _ hXM hYM hcard
      by_cases hsub : M.E ⊆ X ∪ Y iLast
      · have hsup : X ∪ Y iLast ⊆ M.E := union_subset hXM ((hYM iLast).trans sdiff_subset)
        exact ⟨M, IsMinor.refl, Subset.antisymm hsub hsup, fun _ ↦ rfl, rfl, rfl⟩
      obtain ⟨e, heE, heXY⟩ := not_subset.mp hsub
      have heX : e ∉ X := fun h ↦ heXY (Or.inl h)
      have heY : ∀ i : Fin m, e ∉ Y i := fun i hi ↦
        heXY (Or.inr (hYmono (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.isLt)) hi))
      have hYE : ∀ i : Fin m, Y i ⊆ M.E := fun i ↦ (hYM i).trans sdiff_subset
      have hdj : ∀ i : Fin m, Disjoint X (Y i) := fun i ↦ disjoint_sdiff_right.mono_right (hYM i)
      have hdelM : M ＼ {e} ≤m M := ⟨∅, {e}, by simp⟩
      have hconM : M ／ {e} ≤m M := ⟨{e}, ∅, by simp⟩
      have step_from : ∀ (M' : Matroid α) [M'.Finite],
          M' ≤m M → M'.E = M.E \ {e} →
          (∀ i, linkage M' X (Y i) = linkage M X (Y i)) →
          M' ↾ X = M ↾ X → M' ↾ Y i₀ = M ↾ Y i₀ →
          ∃ N : Matroid α, N ≤m M ∧ N.E = X ∪ Y iLast ∧
            (∀ i, linkage N X (Y i) = linkage M X (Y i)) ∧
            N ↾ X = M ↾ X ∧ N ↾ Y i₀ = M ↾ Y i₀ := by
        intro M' _ hM'M hM'E hM'link hM'X hM'Y
        have hXM' : X ⊆ M'.E := by
          rw [hM'E]; exact subset_sdiff.mpr ⟨hXM, disjoint_singleton_right.mpr heX⟩
        have hYM' : ∀ i, Y i ⊆ M'.E \ X := by
          intro i; rw [hM'E]
          exact fun y hy ↦ ⟨⟨(hYE i) hy, fun h ↦ heY i (h ▸ hy)⟩, (hYM i hy).2⟩
        have hss : M'.E \ (X ∪ Y iLast) ⊂ M.E \ (X ∪ Y iLast) := by
          rw [hM'E]
          refine ssubset_of_subset_not_subset (sdiff_subset_sdiff_left sdiff_subset) fun h ↦ ?_
          exact (h ⟨heE, heXY⟩).1.2 rfl
        have hlt : (M'.E \ (X ∪ Y iLast)).ncard < (M.E \ (X ∪ Y iLast)).ncard :=
          ncard_lt_ncard hss M.ground_finite.sdiff
        obtain ⟨N, hNM', hNE, hNlink, hNX, hNY⟩ := ih M' hXM' hYM' (by omega)
        exact ⟨N, hNM'.trans hM'M, hNE, fun i ↦ (hNlink i).trans (hM'link i),
          hNX.trans hM'X, hNY.trans hM'Y⟩
      by_cases hc : M.IsColoop e
      · exact step_from (M ＼ {e}) hdelM (delete_ground M {e})
          (fun i ↦ linkage_deleteElem_eq_of_isColoop hc heX hXM (hdj i))
          (deleteElem_restrict_eq hXM heX) (deleteElem_restrict_eq (hYE i₀) (heY i₀))
      by_cases heclX : e ∈ M.closure X
      · exact step_from (M ＼ {e}) hdelM (delete_ground M {e})
          (fun i ↦ linkage_deleteElem_eq_of_mem_closure_left heclX heX (heY i) hXM (hdj i))
          (deleteElem_restrict_eq hXM heX) (deleteElem_restrict_eq (hYE i₀) (heY i₀))
      by_cases heclY : e ∈ M.closure (Y i₀)
      · exact step_from (M ＼ {e}) hdelM (delete_ground M {e})
          (fun i ↦ linkage_deleteElem_eq_of_mem_closure_right
            (hYmono (Fin.le_def.mpr (Nat.zero_le _))) (hYE i) heclY heX (heY i) hXM (hdj i))
          (deleteElem_restrict_eq hXM heX) (deleteElem_restrict_eq (hYE i₀) (heY i₀))
      have henl : M.IsNonloop e := isNonloop_of_notMem_closure heclX heE
      by_cases hdel_all : ∀ i, linkage M X (Y i) ≤ linkage (M ＼ {e}) X (Y i)
      · exact step_from (M ＼ {e}) hdelM (delete_ground M {e})
          (fun i ↦ le_antisymm (linkage_deleteElem_le heX hXM (hdj i)) (hdel_all i))
          (deleteElem_restrict_eq hXM heX) (deleteElem_restrict_eq (hYE i₀) (heY i₀))
      push Not at hdel_all
      obtain ⟨i, hdel_lt⟩ := hdel_all
      refine step_from (M ／ {e}) hconM (contract_ground M {e})
        (fun j ↦ le_antisymm (linkage_contractElem_le heX hXM (hdj j))
          (by_contra fun hnot ↦ ?_))
        (contractElem_restrict_eq hXM heE heclX)
        (contractElem_restrict_eq (hYE i₀) heE heclY)
      have hcon_lt : linkage (M ／ {e}) X (Y j) < linkage M X (Y j) := not_le.mp hnot
      have hcomp : Y i ⊆ Y j ∨ Y j ⊆ Y i :=
        (le_total i j).imp (fun hij ↦ hYmono hij) (fun hji ↦ hYmono hji)
      exact not_both_linkage_lt_of_subset hc henl hXM heX (hYM i) (heY i) (hYM j) (heY j)
        hcomp hdel_lt hcon_lt
  exact hind (M.E \ (X ∪ Y iLast)).ncard M hX hYsub le_rfl

/-- **Tutte's Linking Theorem**: in a finite matroid `M`, for any disjoint subsets `X, Y ⊆ M.E`,
there exists a minor `N ≤m M` on ground set `X ∪ Y` preserving `M ↾ X` and `M ↾ Y` and achieving
`localConn N X Y = linkage M X Y` (and `linkage N X Y = linkage M X Y`). -/
theorem exists_isMinor_linkage_eq [M.Finite] (hX : X ⊆ M.E) (hY : Y ⊆ M.E)
    (hdj : Disjoint X Y) :
    ∃ N : Matroid α, N ≤m M ∧ N.E = X ∪ Y ∧ localConn N X Y = linkage M X Y ∧
      linkage N X Y = linkage M X Y ∧ N ↾ X = M ↾ X ∧ N ↾ Y = M ↾ Y := by
  let Yfn : Fin 1 → Set α := fun _ ↦ Y
  have hYmono : Monotone Yfn := fun _ _ _ ↦ Subset.rfl
  have hYsub : ∀ i, Yfn i ⊆ M.E \ X := fun _ ↦ subset_sdiff.mpr ⟨hY, hdj.symm⟩
  obtain ⟨N, hNM, hNE, hNlink, hNX, hNY⟩ :=
    exists_isMinor_linkage_eq_chain (m := 1) le_rfl hX hYmono hYsub
  have _ : N.Finite := IsMinor.finite hNM
  have hNE' : N.E = X ∪ Y := hNE
  have hNXE : X ⊆ N.E := hNE'.symm ▸ subset_union_left
  have hcomp : N.E \ X = Y := by
    rw [hNE', union_sdiff_left, hdj.symm.sdiff_eq_left]
  have hlocal : localConn N X Y = linkage M X Y := by
    have hlink_eq : linkage N X Y = linkage M X Y := hNlink ⟨0, zero_lt_one⟩
    have hN_comp : N.E \ Y = X := by
      rw [hNE', union_sdiff_right, hdj.sdiff_eq_left]
    have hN_tutte : linkage N X Y = N.tutteConn X := by
      refine le_antisymm (linkage_le_tutteConn Subset.rfl (hN_comp.symm ▸ Subset.rfl)) ?_
      rw [le_linkage_iff hNXE hdj]
      intro A hXA hAY
      rw [hN_comp] at hAY
      rw [Subset.antisymm hAY hXA]
    have hloc_N : localConn N X Y = N.tutteConn X := by
      rw [← hcomp, localConn_compl_eq_tutteConn hNXE]
    rw [hloc_N, ← hN_tutte, hlink_eq]
  exact ⟨N, hNM, hNE', hlocal, hNlink ⟨0, zero_lt_one⟩, hNX, hNY⟩

private lemma eq_deleteElem_or_contractElem_of_isMinor {M N : Matroid α} (hNM : N ≤m M)
    (he : e ∈ M.E) (hE : N.E = M.E \ {e}) : N = M ＼ {e} ∨ N = M ／ {e} := by
  obtain ⟨C, D, hC, hD, hdj, rfl⟩ := hNM.exists_eq_contract_delete_disjoint
  have hCD_sub : C ∪ D ⊆ M.E := union_subset hC hD
  have hCD_eq : C ∪ D = {e} := by
    have hground : (M ／ C ＼ D).E = M.E \ (C ∪ D) := by
      rw [delete_ground, contract_ground, sdiff_sdiff]
    rw [hground] at hE
    have h1 := congr_arg (M.E \ ·) hE
    simpa [sdiff_sdiff_cancel_left hCD_sub, sdiff_sdiff_cancel_left (singleton_subset_iff.mpr he)]
      using h1
  by_cases heC : e ∈ C
  · right
    have hCeq : C = {e} :=
      Subset.antisymm (hCD_eq ▸ subset_union_left) (singleton_subset_iff.mpr heC)
    have hDeq : D = ∅ := eq_empty_iff_forall_notMem.mpr fun x hxD ↦
      hdj.notMem_of_mem_left (hCeq ▸ ((hCD_eq ▸ subset_union_right) hxD)) hxD
    rw [hCeq, hDeq, delete_empty]
  · left
    have hCeq : C = ∅ := eq_empty_iff_forall_notMem.mpr fun x hxC ↦
      heC ((mem_singleton_iff.mp ((hCD_eq ▸ subset_union_left) hxC)) ▸ hxC)
    have hDeq : D = {e} := by rwa [hCeq, empty_union] at hCD_eq
    rw [hCeq, hDeq, contract_empty]

/-- **Spanning-Minor Linkage Reduction**: in a finite matroid `M`, for any disjoint subsets
`X, Y ⊆ M.E`, there exists a minor `N ≤m M` with `X ∪ Y ⊆ N.E` such that `X ∪ Y` is spanning in
`N` while `N` preserves `localConn M X Y`, `linkage M X Y`, `M ↾ X`, and `M ↾ Y`. -/
theorem exists_isMinor_spanning_linkage_eq [M.Finite] (hX : X ⊆ M.E) (hY : Y ⊆ M.E)
    (hdj : Disjoint X Y) :
    ∃ N : Matroid α, N ≤m M ∧ X ∪ Y ⊆ N.E ∧ N.Spanning (X ∪ Y) ∧
      localConn N X Y = localConn M X Y ∧ linkage N X Y = linkage M X Y ∧
      N ↾ X = M ↾ X ∧ N ↾ Y = M ↾ Y := by
  have hind : ∀ (n : ℕ) (M : Matroid α) [M.Finite],
      X ⊆ M.E → Y ⊆ M.E → (M.E \ (X ∪ Y)).ncard ≤ n →
      ∃ N : Matroid α, N ≤m M ∧ X ∪ Y ⊆ N.E ∧ N.Spanning (X ∪ Y) ∧
        localConn N X Y = localConn M X Y ∧ linkage N X Y = linkage M X Y ∧
        N ↾ X = M ↾ X ∧ N ↾ Y = M ↾ Y := by
    intro n
    induction n with
    | zero =>
      intro M _ hXM hYM hcard
      have hemp : M.E \ (X ∪ Y) = ∅ :=
        (ncard_eq_zero M.ground_finite.sdiff).mp (Nat.eq_zero_of_le_zero hcard)
      have hsub : M.E ⊆ X ∪ Y := sdiff_eq_empty.mp hemp
      have hEq : X ∪ Y = M.E := Subset.antisymm (union_subset hXM hYM) hsub
      exact ⟨M, IsMinor.refl, hEq.le, hEq ▸ M.ground_spanning, rfl, rfl, rfl, rfl⟩
    | succ n ih =>
      intro M _ hXM hYM hcard
      by_cases hspan : M.Spanning (X ∪ Y)
      · exact ⟨M, IsMinor.refl, union_subset hXM hYM, hspan, rfl, rfl, rfl, rfl⟩
      have hnot_cl : ¬ M.E ⊆ M.closure (X ∪ Y) := fun hcl ↦
        hspan ((spanning_iff_ground_subset_closure (union_subset hXM hYM)).mpr hcl)
      obtain ⟨e, heE, hecl⟩ := not_subset.mp hnot_cl
      have heX : e ∉ X :=
        fun h ↦ hecl (M.subset_closure (X ∪ Y) (union_subset hXM hYM) (Or.inl h))
      have heY : e ∉ Y :=
        fun h ↦ hecl (M.subset_closure (X ∪ Y) (union_subset hXM hYM) (Or.inr h))
      let Yfn : Fin 2 → Set α := fun i ↦ if i = 0 then Y else M.E \ insert e X
      have hYmono : Monotone Yfn := by
        intro i j hij
        fin_cases i <;> fin_cases j
        · exact Subset.rfl
        · exact fun y hy ↦
            ⟨hYM hy, fun hmem ↦ hmem.elim (fun h ↦ heY (h ▸ hy)) (hdj.notMem_of_mem_right hy)⟩
        · simp at hij
        · exact Subset.rfl
      have hYsub : ∀ i, Yfn i ⊆ M.E \ X := by
        intro i; fin_cases i
        · exact subset_sdiff.mpr ⟨hYM, hdj.symm⟩
        · exact sdiff_subset_sdiff_right (subset_insert e X)
      obtain ⟨M₁, hM₁M, hM₁E, hM₁link, hM₁X, hM₁Y⟩ :=
        exists_isMinor_linkage_eq_chain (m := 2) (by omega) hXM hYmono hYsub
      change M₁ ↾ Y = M ↾ Y at hM₁Y
      have hM₁E' : M₁.E = M.E \ {e} := by
        change M₁.E = X ∪ (M.E \ insert e X) at hM₁E
        rw [hM₁E]
        ext x; simp only [mem_union, mem_sdiff, mem_insert_iff]
        exact ⟨fun h ↦ h.elim (fun hxX ↦ ⟨hXM hxX, fun h ↦ heX (h ▸ hxX)⟩)
          (fun ⟨hxE, hnot⟩ ↦ ⟨hxE, fun h ↦ hnot (Or.inl h)⟩),
          fun ⟨hxE, hxe⟩ ↦ by_cases (fun hxX : x ∈ X ↦ Or.inl hxX)
            fun hxX ↦ Or.inr ⟨hxE, fun h ↦ h.elim hxe hxX⟩⟩
      have hXM₁ : X ⊆ M₁.E := by
        rw [hM₁E']; exact subset_sdiff.mpr ⟨hXM, disjoint_singleton_right.mpr heX⟩
      have hYM₁ : Y ⊆ M₁.E := by
        rw [hM₁E']; exact subset_sdiff.mpr ⟨hYM, disjoint_singleton_right.mpr heY⟩
      have hrkX : M₁.rk X = M.rk X := by
        rw [← M₁.restrict_rk_eq Subset.rfl, hM₁X, M.restrict_rk_eq Subset.rfl]
      have hrkY : M₁.rk Y = M.rk Y := by
        rw [← M₁.restrict_rk_eq Subset.rfl, hM₁Y, M.restrict_rk_eq Subset.rfl]
      have hM₁fin : M₁.Finite := IsMinor.finite hM₁M
      have hrkXY : M₁.rk (X ∪ Y) = M.rk (X ∪ Y) := by
        rcases eq_deleteElem_or_contractElem_of_isMinor hM₁M heE hM₁E' with rfl | rfl
        · have hs : (X ∪ Y) \ {e} = X ∪ Y :=
            (disjoint_singleton_right.mpr fun h : e ∈ X ∪ Y ↦ h.elim heX heY).sdiff_eq_left
          rw [delete_rk_eq, hs]
        · have henl : M.IsNonloop e := isNonloop_of_notMem_closure hecl heE
          have hrke : M.rk {e} = 1 := by rw [henl.indep.rk_eq_ncard, ncard_singleton]
          have hcon := M.contract_rk_add_rk_eq {e} (X ∪ Y)
          have hcast := eRk_insert_eq_add_one ⟨heE, hecl⟩
          rw [← cast_rk_eq (M.isRkFinite_set _), ← cast_rk_eq (M.isRkFinite_set _),
            ← Nat.cast_one, ← Nat.cast_add, Nat.cast_inj] at hcast
          rw [union_singleton, hrke, hcast] at hcon
          omega
      have hlocal : localConn M₁ X Y = localConn M X Y := by
        rw [localConn_def, localConn_def, hrkX, hrkY, hrkXY]
      have hss : M₁.E \ (X ∪ Y) ⊂ M.E \ (X ∪ Y) := by
        rw [hM₁E']
        refine ssubset_of_subset_not_subset (sdiff_subset_sdiff_left sdiff_subset) fun h ↦ ?_
        exact (h ⟨heE, fun hx ↦ hx.elim heX heY⟩).1.2 rfl
      have hlt : (M₁.E \ (X ∪ Y)).ncard < (M.E \ (X ∪ Y)).ncard :=
        ncard_lt_ncard hss M.ground_finite.sdiff
      obtain ⟨N, hNM₁, hXYN, hNspan, hNloc, hNlink, hNX, hNY⟩ := ih M₁ hXM₁ hYM₁ (by omega)
      exact ⟨N, hNM₁.trans hM₁M, hXYN, hNspan, hNloc.trans hlocal,
        hNlink.trans (hM₁link ⟨0, by omega⟩), hNX.trans hM₁X, hNY.trans hM₁Y⟩
  exact hind (M.E \ (X ∪ Y)).ncard M hX hY le_rfl

end LinkingTheorems

end PaperLib.Matroid
