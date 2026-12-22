module

public import PaperLib.Topology.CWComplex.RegularCW
public import PaperLib.Topology.CWComplex.SubcomplexLattice

import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Cell Adjacency, Combinatorial Stars, $k$-Neighborhoods, and Discrete Gradient Fields

Combinatorial neighborhood and discrete Morse theory on Hausdorff CW complexes:
1. **Cell Adjacency (`FacePoset.Adjacent`)** and common-face / `0`-cell characterizations under
   `HasCellClosureProperty C` (`FacePoset.exists_dim_zero_le`,
   `FacePoset.adjacent_iff_exists_dim_zero_le`).
2. **Combinatorial Stars, Iterated `k`-Neighborhoods, `k`-Borders, and Intrinsic Locality**:
   `Subcomplex.MemCell`, `FacePoset.star`, `Subcomplex.star`, `Subcomplex.nbhd`, `FacePoset.nbhd`,
   `Subcomplex.kBorder`, `Subcomplex.mapSubcomplex`, `Subcomplex.intrinsicNbhd`, zig-zag chains,
   two-patch separation (`Subcomplex.memCell_nbhd_one_of_notMem_nbhd`), and intrinsic locality
   (`Subcomplex.intrinsicNbhd_eq_of_notMem_nbhd`, `Subcomplex.intrinsicNbhd_inter_eq_of_mem_inter`).
3. **Discrete Vector Fields, Discrete Morse Functions, and Forman's Acyclicity Theorem**:
   `CellPair`, `DiscreteVectorField`, `DiscreteMorseFunction`, `DiscreteMorseFunction.vectorField`,
   `DiscreteMorseFunction.criticalCells`, `IsDiscreteGradientField`, `DiscreteVectorField.VPath`,
   `DiscreteVectorField.IsAcyclic`, and `DiscreteVectorField.isDiscreteGradientField_iff_isAcyclic`.
4. **Domain-Authentic `[Nontrivial]` Witnesses** on `[0, 1]` and `S¹`.

## References

* Douglas Lenseth, Boris Goldfarb, *Merging discrete Morse vector fields: a case of stubborn
  geometric parallelization*, arXiv:2111.09295 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Function Metric Set

namespace Topology

/-! ### 1. Cell Adjacency on `FacePoset` -/

namespace RelCWComplex.FacePoset
section Adjacency
variable {X : Type*} [TopologicalSpace X] {C : Set X} [CWComplex C]

/-- Two cells in `FacePoset C` are *adjacent* if their closed cells intersect. -/
def Adjacent (σ₁ σ₂ : FacePoset C) : Prop := (σ₁.closedCell ∩ σ₂.closedCell).Nonempty

theorem adjacent_def (σ₁ σ₂ : FacePoset C) :
    σ₁.Adjacent σ₂ ↔ (σ₁.closedCell ∩ σ₂.closedCell).Nonempty := Iff.rfl

@[simp] theorem adjacent_self (σ : FacePoset C) : σ.Adjacent σ := by
  rw [adjacent_def, inter_self, closedCell_def];
    exact RelCWComplex.closedCell_nonempty σ.dim σ.index

@[symm] theorem Adjacent.symm {σ₁ σ₂ : FacePoset C} (h : σ₁.Adjacent σ₂) : σ₂.Adjacent σ₁ := by
  rwa [adjacent_def, inter_comm]

theorem adjacent_comm (σ₁ σ₂ : FacePoset C) : σ₁.Adjacent σ₂ ↔ σ₂.Adjacent σ₁ :=
  ⟨Adjacent.symm, Adjacent.symm⟩

theorem Adjacent.mono_left {σ₁ σ₁' σ₂ : FacePoset C} (h : σ₁ ≤ σ₁') (hadj : σ₁.Adjacent σ₂) :
    σ₁'.Adjacent σ₂ := hadj.mono (inter_subset_inter_left _ (le_iff.mp h))

theorem Adjacent.mono_right {σ₁ σ₂ σ₂' : FacePoset C} (h : σ₂ ≤ σ₂') (hadj : σ₁.Adjacent σ₂) :
    σ₁.Adjacent σ₂' := hadj.mono (inter_subset_inter_right _ (le_iff.mp h))

theorem adjacent_of_le {σ₁ σ₂ : FacePoset C} (h : σ₁ ≤ σ₂) : σ₁.Adjacent σ₂ :=
  (adjacent_self σ₁).mono_right h

section CellClosure
variable [T2Space X] [CWComplex.HasCellClosureProperty C]

/-- Under `HasCellClosureProperty`, two cells are adjacent iff they share a common face. -/
theorem adjacent_iff_exists_le (σ₁ σ₂ : FacePoset C) :
    σ₁.Adjacent σ₂ ↔ ∃ ν : FacePoset C, ν ≤ σ₁ ∧ ν ≤ σ₂ := by
  refine ⟨fun ⟨x, hx₁, hx₂⟩ ↦ ?_, fun ⟨ν, h₁, h₂⟩ ↦ (adjacent_self ν).mono_left h₁ |>.mono_right h₂⟩
  rw [CWComplex.closedCell_eq_iUnion_openCell σ₁] at hx₁; obtain ⟨ν, hν₁, hxν⟩ := mem_iUnion₂.mp hx₁
  exact ⟨ν, hν₁, (CWComplex.hasCellClosureProperty_iff_facePoset C).mp ‹_› ν σ₂ ⟨x, hxν, hx₂⟩⟩

/-- Under `HasCellClosureProperty`, every cell contains at least one `0`-cell in its closure. -/
theorem exists_dim_zero_le (σ : FacePoset C) : ∃ v : FacePoset C, v.dim = 0 ∧ v ≤ σ := by
  induction σ using (FacePoset.isWellFounded_lt (C := C)).induction with
  | h σ ih =>
    by_cases hdim : σ.dim = 0
    · exact ⟨σ, hdim, le_rfl⟩
    · obtain ⟨x, hxF⟩ := CWComplex.nonempty_cellFrontier (C := C) hdim σ.index
      rw [← FacePoset.cellFrontier_def, CWComplex.cellFrontier_eq_iUnion_openCell σ] at hxF
      obtain ⟨τ, hτlt, _⟩ := mem_iUnion₂.mp hxF; obtain ⟨v, hv0, hvτ⟩ := ih τ hτlt
      exact ⟨v, hv0, hvτ.trans hτlt.le⟩

/-- Under `HasCellClosureProperty`, two cells are adjacent iff they share a common `0`-cell. -/
theorem adjacent_iff_exists_dim_zero_le (σ₁ σ₂ : FacePoset C) :
    σ₁.Adjacent σ₂ ↔ ∃ v : FacePoset C, v.dim = 0 ∧ v ≤ σ₁ ∧ v ≤ σ₂ := by
  rw [adjacent_iff_exists_le]; refine ⟨fun ⟨ν, h₁, h₂⟩ ↦ ?_, fun ⟨v, _, h₁, h₂⟩ ↦ ⟨v, h₁, h₂⟩⟩
  obtain ⟨v, hv0, hvν⟩ := exists_dim_zero_le ν; exact ⟨v, hv0, hvν.trans h₁, hvν.trans h₂⟩

end CellClosure
end Adjacency
end RelCWComplex.FacePoset

/-! ### 2. Combinatorial Stars, Iterated $k$-Neighborhoods, $k$-Borders, and Intrinsic Locality -/

namespace RelCWComplex.Subcomplex
section MemCell
variable {X : Type*} [TopologicalSpace X] {C : Set X} [CWComplex C]

/-- Cell membership predicate for a subcomplex `L : Subcomplex C`. -/
def MemCell (L : Subcomplex C) (σ : FacePoset C) : Prop := σ.index ∈ L.I σ.dim

theorem memCell_def (L : Subcomplex C) (σ : FacePoset C) :
    L.MemCell σ ↔ σ.index ∈ L.I σ.dim := Iff.rfl

theorem MemCell.mono {L₁ L₂ : Subcomplex C} (hL : L₁ ≤ L₂) {σ : FacePoset C}
    (hσ : L₁.MemCell σ) : L₂.MemCell σ := le_iff_I_subset.mp hL σ.dim hσ

theorem le_iff_memCell {L₁ L₂ : Subcomplex C} :
    L₁ ≤ L₂ ↔ ∀ σ : FacePoset C, L₁.MemCell σ → L₂.MemCell σ :=
  le_iff_I_subset.trans ⟨fun h σ hσ ↦ h σ.dim hσ, fun h n i hi ↦ h ⟨n, i⟩ hi⟩

@[simp, grind =] theorem memCell_sup (L₁ L₂ : Subcomplex C) (σ : FacePoset C) :
    (L₁ ⊔ L₂).MemCell σ ↔ L₁.MemCell σ ∨ L₂.MemCell σ := Iff.rfl

@[simp, grind =] theorem memCell_inf (L₁ L₂ : Subcomplex C) (σ : FacePoset C) :
    (L₁ ⊓ L₂).MemCell σ ↔ L₁.MemCell σ ∧ L₂.MemCell σ := Iff.rfl

@[simp] theorem not_memCell_bot (σ : FacePoset C) : ¬ (⊥ : Subcomplex C).MemCell σ := by
  simp [memCell_def]

section HausdorffMemCell
variable [T2Space X]

@[simp, grind =] theorem memCell_iSup {ι : Sort*} (L : ι → Subcomplex C) (σ : FacePoset C) :
    (⨆ i, L i).MemCell σ ↔ ∃ i, (L i).MemCell σ := by simp only [memCell_def, iSup_I, mem_iUnion]

@[simp] theorem memCell_top (σ : FacePoset C) : (⊤ : Subcomplex C).MemCell σ := by
  simp [memCell_def]

/-- Canonical lift of a cell `σ` belonging to `L` to `FacePoset (L : Set X)`. -/
@[reducible] def toSubcomplexFace (L : Subcomplex C) (σ : FacePoset C) (h : L.MemCell σ) :
    FacePoset (L : Set X) := ⟨σ.dim, ⟨σ.index, h⟩⟩

private lemma toSubcomplexFace_congr (L : Subcomplex C) {σ τ : FacePoset C} (hστ : σ = τ)
    (hσ : L.MemCell σ) (hτ : L.MemCell τ) : L.toSubcomplexFace σ hσ = L.toSubcomplexFace τ hτ := by
  subst hστ; rfl

@[grind =] theorem facePosetEmbedding_toSubcomplexFace (L : Subcomplex C)
    (σ : FacePoset C) (h : L.MemCell σ) :
    L.facePosetEmbedding (L.toSubcomplexFace σ h) = σ := by rw [facePosetEmbedding_apply]

@[grind =] theorem toSubcomplexFace_facePosetEmbedding (L : Subcomplex C)
    (σ : FacePoset (L : Set X)) : L.toSubcomplexFace (L.facePosetEmbedding σ)
      (by rw [memCell_def, facePosetEmbedding_apply]; exact σ.index.property) = σ := by
  refine (toSubcomplexFace_congr L (L.facePosetEmbedding_apply σ) _ σ.index.property).trans ?_
  rcases σ with ⟨n, ⟨i, hi⟩⟩; rfl

lemma memCell_facePosetEmbedding (L : Subcomplex C) (σ : FacePoset (L : Set X)) :
    L.MemCell (L.facePosetEmbedding σ) := by
  rw [memCell_def, facePosetEmbedding_apply]; exact σ.index.property

theorem memCell_iff_openCell_subset (L : Subcomplex C) (σ : FacePoset C) :
    L.MemCell σ ↔ σ.openCell ⊆ L := by
  rw [FacePoset.openCell_def]
  refine ⟨fun h ↦ L.openCell_subset_of_mem h, fun hsub ↦ by_contra fun hnot ↦ ?_⟩
  obtain ⟨x, hx⟩ := RelCWComplex.openCell_nonempty σ.dim σ.index
  exact (L.disjoint_openCell_subcomplex_of_notMem hnot).notMem_of_mem_left hx (hsub hx)

theorem memCell_iff_closedCell_subset (L : Subcomplex C) (σ : FacePoset C) :
    L.MemCell σ ↔ σ.closedCell ⊆ L := by
  rw [FacePoset.closedCell_def]
  exact ⟨fun h ↦ L.closedCell_subset_of_mem h, fun hsub ↦ (memCell_iff_openCell_subset L σ).mpr
    (FacePoset.openCell_def σ ▸ (RelCWComplex.openCell_subset_closedCell σ.dim σ.index).trans hsub)⟩

theorem MemCell.of_le {L : Subcomplex C} {σ τ : FacePoset C} (hle : σ ≤ τ) (hτ : L.MemCell τ) :
    L.MemCell σ := (memCell_iff_closedCell_subset L σ).mpr
  ((FacePoset.le_iff.mp hle).trans ((memCell_iff_closedCell_subset L τ).mp hτ))

/-- Canonical pushforward of a subcomplex of `L` to a subcomplex of `C`. -/
def mapSubcomplex (L : Subcomplex C) : Subcomplex (L : Set X) →o Subcomplex C where
  toFun E := Subcomplex.mk' C (E : Set X)
    (fun n ↦ (Subtype.val : L.I n → RelCWComplex.cell C n) '' E.I n)
    (fun n i ↦ by
      obtain ⟨j, hj, hij⟩ := i.property; rw [← hij]
      exact (RelCWComplex.Subcomplex.closedCell_eq L n j) ▸ E.closedCell_subset_of_mem hj)
    (by
      rw [empty_union, ← CWComplex.Subcomplex.union (C := (L : Set X)) (E := E)]
      refine iUnion_congr fun n ↦ ?_; ext x; simp only [mem_iUnion]
      exact ⟨fun ⟨⟨_, j, hjE, rfl⟩, hx⟩ ↦ ⟨⟨j, hjE⟩, hx⟩,
        fun ⟨⟨j, hjE⟩, hx⟩ ↦ ⟨⟨j.val, ⟨j, hjE, rfl⟩⟩, hx⟩⟩)
  monotone' _ _ h := h

@[simp, norm_cast, grind =] theorem coe_mapSubcomplex (L : Subcomplex C)
    (E : Subcomplex (L : Set X)) : (L.mapSubcomplex E : Set X) = E := rfl

@[simp, grind =] theorem mapSubcomplex_I (L : Subcomplex C) (E : Subcomplex (L : Set X)) (n : ℕ) :
    (L.mapSubcomplex E).I n = (Subtype.val : L.I n → RelCWComplex.cell C n) '' E.I n := rfl

theorem mapSubcomplex_le_self (L : Subcomplex C) (E : Subcomplex (L : Set X)) :
    L.mapSubcomplex E ≤ L := E.subset_complex

theorem memCell_mapSubcomplex_iff (L : Subcomplex C)
    (E : Subcomplex (L : Set X)) (ρ : FacePoset C) :
    (L.mapSubcomplex E).MemCell ρ ↔ ∃ h : L.MemCell ρ, E.MemCell (L.toSubcomplexFace ρ h) := by
  simp only [memCell_def, mapSubcomplex_I, mem_image, Subtype.exists, toSubcomplexFace]
  exact ⟨fun ⟨j, hjL, hjE, hjρ⟩ ↦ ⟨hjρ ▸ hjL, by subst hjρ; exact hjE⟩,
    fun ⟨hρ, hE⟩ ↦ ⟨ρ.index, hρ, hE, rfl⟩⟩

end HausdorffMemCell
end MemCell
end RelCWComplex.Subcomplex

section StarsAndNeighborhoods
variable {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]

@[simp, grind =] theorem CWComplex.closedCellSubcomplex_memCell_iff
    [CWComplex.HasCellClosureProperty C] (σ ρ : RelCWComplex.FacePoset C) :
    (CWComplex.closedCellSubcomplex σ).MemCell ρ ↔ ρ ≤ σ := by
  rw [RelCWComplex.Subcomplex.memCell_def, CWComplex.closedCellSubcomplex_I]; rfl

private def subcomplexOfLowerSet [CWComplex.HasCellClosureProperty C]
    (S : Set (RelCWComplex.FacePoset C)) (hS : IsLowerSet S) : RelCWComplex.Subcomplex C :=
  RelCWComplex.Subcomplex.ofIsCellularClosed (C := C)
    (I := fun n ↦ {j : RelCWComplex.cell C n | (⟨n, j⟩ : RelCWComplex.FacePoset C) ∈ S})
    (CWComplex.isCellularClosed_iff_closedCell_subset.mpr fun n i hi x hx ↦ by
      rw [← RelCWComplex.FacePoset.closedCell_def ⟨n, i⟩,
        CWComplex.closedCell_eq_iUnion_openCell ⟨n, i⟩] at hx
      obtain ⟨e', he'le, hxe'⟩ := mem_iUnion₂.mp hx
      refine mem_iUnion₂.mpr ⟨e'.dim, ⟨e'.index, hS he'le hi⟩, ?_⟩
      simpa [RelCWComplex.FacePoset.openCell_def] using hxe')

namespace RelCWComplex.FacePoset
section StarDef

/-- Combinatorial closed star of a cell `σ` in `C`. -/
def star (σ : FacePoset C) : Subcomplex C :=
  Subcomplex.closure C (⋃ (τ : FacePoset C) (_ : σ.Adjacent τ), τ.closedCell)

theorem star_def (σ : FacePoset C) :
    σ.star = Subcomplex.closure C (⋃ (τ : FacePoset C) (_ : σ.Adjacent τ), τ.closedCell) := rfl

variable [CWComplex.HasCellClosureProperty C]

theorem memCell_star_iff (σ ρ : FacePoset C) :
    σ.star.MemCell ρ ↔ ∃ τ : FacePoset C, σ.Adjacent τ ∧ ρ ≤ τ := by
  refine ⟨fun hρ ↦ ?_, fun ⟨τ, hadj, hρτ⟩ ↦ ?_⟩
  · let S : Set (FacePoset C) := {ρ' | ∃ τ : FacePoset C, σ.Adjacent τ ∧ ρ' ≤ τ}
    have hle : σ.star ≤ subcomplexOfLowerSet S (fun _ _ hle ⟨τ, hadj, hτ⟩ ↦
        ⟨τ, hadj, hle.trans hτ⟩) := by
      rw [star_def, Subcomplex.closure_le_iff]; rintro x ⟨hxU, _⟩
      obtain ⟨τ, hadj, hxτ⟩ := mem_iUnion₂.mp hxU
      rw [closedCell_def, ← closedCell_def τ, CWComplex.closedCell_eq_iUnion_openCell τ] at hxτ
      obtain ⟨e', he'τ, hxe'⟩ := mem_iUnion₂.mp hxτ
      exact ((subcomplexOfLowerSet S _).memCell_iff_openCell_subset e').mp ⟨τ, hadj, he'τ⟩ hxe'
    exact Subcomplex.MemCell.mono hle hρ
  · have hτ_sub : τ.closedCell ⊆ σ.star := by
      rw [star_def]
      exact (subset_iUnion₂_of_subset τ hadj Subset.rfl).trans (Subcomplex.subset_closure
        (iUnion₂_subset fun τ' _ ↦
          closedCell_def τ' ▸ RelCWComplex.closedCell_subset_complex τ'.dim τ'.index))
    exact ((σ.star).memCell_iff_closedCell_subset ρ).mpr ((le_iff.mp hρτ).trans hτ_sub)

theorem memCell_star_iff_exists_le (σ ρ : FacePoset C) :
    σ.star.MemCell ρ ↔ ∃ u τ : FacePoset C, u ≤ σ ∧ u ≤ τ ∧ ρ ≤ τ := by
  rw [memCell_star_iff]
  refine ⟨fun ⟨τ, hadj, hρτ⟩ ↦ ?_, fun ⟨u, τ, huσ, huτ, hρτ⟩ ↦
    ⟨τ, (adjacent_iff_exists_le σ τ).mpr ⟨u, huσ, huτ⟩, hρτ⟩⟩
  obtain ⟨u, huσ, huτ⟩ := (adjacent_iff_exists_le σ τ).mp hadj; exact ⟨u, τ, huσ, huτ, hρτ⟩

@[simp] theorem self_memCell_star (σ : FacePoset C) : σ.star.MemCell σ :=
  (memCell_star_iff σ σ).mpr ⟨σ, adjacent_self σ, le_rfl⟩

end StarDef
end RelCWComplex.FacePoset

namespace RelCWComplex.Subcomplex
section NbhdSection

/-- Combinatorial closed star of a subcomplex `L : Subcomplex C`. -/
def star (L : Subcomplex C) : Subcomplex C :=
  ⨆ σ : FacePoset (L : Set X), (L.facePosetEmbedding σ).star

/-- Iterated closed `k`-neighborhood `L[k]` of a subcomplex `L : Subcomplex C`. -/
def nbhd (L : Subcomplex C) : ℕ → Subcomplex C | 0 => L | n + 1 => (L.nbhd n).star

@[simp, grind =] theorem nbhd_zero (L : Subcomplex C) : L.nbhd 0 = L := rfl

@[simp, grind =] theorem nbhd_succ (L : Subcomplex C) (n : ℕ) :
    L.nbhd (n + 1) = (L.nbhd n).star := rfl

theorem nbhd_add (L : Subcomplex C) (m n : ℕ) : L.nbhd (m + n) = (L.nbhd m).nbhd n := by
  induction n with | zero => rfl | succ n ih => rw [← add_assoc, nbhd_succ, ih, nbhd_succ]

variable [CWComplex.HasCellClosureProperty C]

theorem memCell_subcomplexStar_iff (L : Subcomplex C) (ρ : FacePoset C) :
    L.star.MemCell ρ ↔ ∃ u τ : FacePoset C, L.MemCell u ∧ u ≤ τ ∧ ρ ≤ τ := by
  rw [star, memCell_iSup]; refine ⟨fun ⟨σ, hσ⟩ ↦ ?_, fun ⟨u, τ, huL, huτ, hρτ⟩ ↦ ?_⟩
  · obtain ⟨u, τ, huσ, huτ, hρτ⟩ := (RelCWComplex.FacePoset.memCell_star_iff_exists_le _ ρ).mp hσ
    exact ⟨u, τ, MemCell.of_le huσ (L.memCell_facePosetEmbedding σ), huτ, hρτ⟩
  · refine ⟨L.toSubcomplexFace u huL, ?_⟩; rw [facePosetEmbedding_toSubcomplexFace]
    exact (RelCWComplex.FacePoset.memCell_star_iff_exists_le u ρ).mpr ⟨u, τ, le_rfl, huτ, hρτ⟩

theorem le_star (L : Subcomplex C) : L ≤ L.star :=
  le_iff_memCell.mpr fun ρ hρ ↦ (memCell_subcomplexStar_iff L ρ).mpr ⟨ρ, ρ, hρ, le_rfl, le_rfl⟩

theorem le_nbhd (L : Subcomplex C) (n : ℕ) : L ≤ L.nbhd n := by
  induction n with | zero => exact le_rfl | succ n ih => exact ih.trans (le_star (L.nbhd n))

theorem star_mono : Monotone (star (C := C)) := fun L₁ L₂ hL ↦ le_iff_memCell.mpr fun ρ hρ ↦ by
  obtain ⟨u, τ, hu₁, huτ, hρτ⟩ := (memCell_subcomplexStar_iff L₁ ρ).mp hρ
  exact (memCell_subcomplexStar_iff L₂ ρ).mpr ⟨u, τ, hu₁.mono hL, huτ, hρτ⟩

theorem nbhd_mono {L₁ L₂ : Subcomplex C} (h : L₁ ≤ L₂) (n : ℕ) : L₁.nbhd n ≤ L₂.nbhd n := by
  induction n with | zero => exact h | succ n ih => exact star_mono ih

theorem nbhd_mono_nat (L : Subcomplex C) {m n : ℕ} (h : m ≤ n) : L.nbhd m ≤ L.nbhd n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h; rw [nbhd_add]; exact le_nbhd (L.nbhd m) k

@[simp, grind =] theorem star_sup (L₁ L₂ : Subcomplex C) : (L₁ ⊔ L₂).star = L₁.star ⊔ L₂.star := by
  refine le_antisymm (le_iff_memCell.mpr fun ρ hρ ↦ ?_)
    (sup_le (star_mono le_sup_left) (star_mono le_sup_right))
  obtain ⟨u, τ, hu, huτ, hρτ⟩ := (memCell_subcomplexStar_iff (L₁ ⊔ L₂) ρ).mp hρ
  rcases (memCell_sup L₁ L₂ u).mp hu with hu₁ | hu₂
  · exact (memCell_sup L₁.star L₂.star ρ).mpr
      (Or.inl ((memCell_subcomplexStar_iff L₁ ρ).mpr ⟨u, τ, hu₁, huτ, hρτ⟩))
  · exact (memCell_sup L₁.star L₂.star ρ).mpr
      (Or.inr ((memCell_subcomplexStar_iff L₂ ρ).mpr ⟨u, τ, hu₂, huτ, hρτ⟩))

@[simp, grind =] theorem nbhd_sup (L₁ L₂ : Subcomplex C) (n : ℕ) :
    (L₁ ⊔ L₂).nbhd n = L₁.nbhd n ⊔ L₂.nbhd n := by
  induction n with | zero => rfl | succ n ih => rw [nbhd_succ, ih, star_sup, nbhd_succ, nbhd_succ]

theorem nbhd_inf_le (L₁ L₂ : Subcomplex C) (n : ℕ) : (L₁ ⊓ L₂).nbhd n ≤ L₁.nbhd n ⊓ L₂.nbhd n :=
  le_inf (nbhd_mono inf_le_left n) (nbhd_mono inf_le_right n)

@[simp, grind =] theorem star_top : (⊤ : Subcomplex C).star = ⊤ := le_antisymm le_top (le_star ⊤)

@[simp, grind =] theorem nbhd_top (n : ℕ) : (⊤ : Subcomplex C).nbhd n = ⊤ :=
  le_antisymm le_top (le_nbhd ⊤ n)

@[simp, grind =] theorem star_bot : (⊥ : Subcomplex C).star = ⊥ := by
  refine le_antisymm (le_iff_memCell.mpr fun ρ hρ ↦ ?_) bot_le
  obtain ⟨u, _, hu, _, _⟩ := (memCell_subcomplexStar_iff ⊥ ρ).mp hρ
  exact (not_memCell_bot u hu).elim

@[simp, grind =] theorem nbhd_bot (n : ℕ) : (⊥ : Subcomplex C).nbhd n = ⊥ := by
  induction n with | zero => rfl | succ n ih => rw [nbhd_succ, ih, star_bot]

theorem memCell_nbhd_succ_iff (L : Subcomplex C) (n : ℕ) (ρ : FacePoset C) :
    (L.nbhd (n + 1)).MemCell ρ ↔ ∃ u z : FacePoset C, (L.nbhd n).MemCell u ∧ u ≤ z ∧ ρ ≤ z :=
  memCell_subcomplexStar_iff (L.nbhd n) ρ

/-- The combinatorial `k`-border of a subcomplex `L`. -/
def kBorder (L : Subcomplex C) (k : ℕ) : Set (FacePoset C) :=
  {σ : FacePoset C | L.MemCell σ ∧ ¬ (CWComplex.closedCellSubcomplex σ).nbhd k ≤ L}

end NbhdSection
end RelCWComplex.Subcomplex

namespace RelCWComplex.FacePoset
section FaceNbhd
variable [CWComplex.HasCellClosureProperty C]

/-- Closed `k`-neighborhood `σ[k]` of a single cell `σ : FacePoset C`. -/
def nbhd (σ : FacePoset C) (k : ℕ) : Subcomplex C := (CWComplex.closedCellSubcomplex σ).nbhd k

theorem nbhd_def (σ : FacePoset C) (k : ℕ) :
    σ.nbhd k = (CWComplex.closedCellSubcomplex σ).nbhd k := rfl

@[simp, grind =] theorem memCell_faceNbhd_zero_iff (σ ρ : FacePoset C) :
    (σ.nbhd 0).MemCell ρ ↔ ρ ≤ σ := by
  rw [nbhd_def, Subcomplex.nbhd_zero, CWComplex.closedCellSubcomplex_memCell_iff]

theorem memCell_faceNbhd_succ_iff (σ : FacePoset C) (n : ℕ) (ρ : FacePoset C) :
    (σ.nbhd (n + 1)).MemCell ρ ↔ ∃ u z : FacePoset C, (σ.nbhd n).MemCell u ∧ u ≤ z ∧ ρ ≤ z :=
  Subcomplex.memCell_nbhd_succ_iff (CWComplex.closedCellSubcomplex σ) n ρ

theorem faceNbhd_mono_face {σ₁ σ₂ : FacePoset C} (h : σ₁ ≤ σ₂) (k : ℕ) : σ₁.nbhd k ≤ σ₂.nbhd k :=
  Subcomplex.nbhd_mono (Subcomplex.le_iff_memCell.mpr fun ρ hρ ↦ by
    rw [CWComplex.closedCellSubcomplex_memCell_iff] at hρ ⊢; exact hρ.trans h) k

theorem faceNbhd_mono_nat (σ : FacePoset C) {m n : ℕ} (h : m ≤ n) :
    σ.nbhd m ≤ σ.nbhd n := Subcomplex.nbhd_mono_nat (CWComplex.closedCellSubcomplex σ) h

omit [T2Space X] [CWComplex.HasCellClosureProperty C] in
/-- Recursive zig-zag chain predicate from `σ` to `ρ` of length `chain.length`. -/
def IsZigZagChain : FacePoset C → List (FacePoset C × FacePoset C) → FacePoset C → Prop
  | σ, [], ρ => ρ ≤ σ
  | σ, (u, z) :: rest, ρ => u ≤ σ ∧ u ≤ z ∧ IsZigZagChain z rest ρ

omit [T2Space X] [CWComplex.HasCellClosureProperty C] in
private lemma isZigZagChain_append (σ : FacePoset C) (chain : List (FacePoset C × FacePoset C))
    (u z ρ : FacePoset C) : IsZigZagChain σ (chain ++ [(u, z)]) ρ ↔
      ∃ w : FacePoset C, IsZigZagChain σ chain w ∧ u ≤ w ∧ u ≤ z ∧ ρ ≤ z := by
  induction chain generalizing σ with
  | nil => simp only [List.nil_append, IsZigZagChain]
           exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨σ, le_rfl, h1, h2, h3⟩,
             fun ⟨w, h0, h1, h2, h3⟩ ↦ ⟨h1.trans h0, h2, h3⟩⟩
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩; simp only [List.cons_append, IsZigZagChain, ih]
    exact ⟨fun ⟨haσ, hab, w, htl, huw, huz, hρz⟩ ↦ ⟨w, ⟨haσ, hab, htl⟩, huw, huz, hρz⟩,
      fun ⟨w, ⟨haσ, hab, htl⟩, huw, huz, hρz⟩ ↦ ⟨haσ, hab, w, htl, huw, huz, hρz⟩⟩

/-- Characterization of `(σ.nbhd k).MemCell ρ` via explicit zig-zag chains of length `k`. -/
theorem memCell_faceNbhd_iff_exists_isZigZagChain (σ ρ : FacePoset C) (k : ℕ) :
    (σ.nbhd k).MemCell ρ ↔
      ∃ chain : List (FacePoset C × FacePoset C), chain.length = k ∧ IsZigZagChain σ chain ρ := by
  induction k generalizing ρ with
  | zero => simp only [memCell_faceNbhd_zero_iff, List.length_eq_zero_iff, exists_eq_left,
      IsZigZagChain]
  | succ k ih =>
    rw [memCell_faceNbhd_succ_iff]; constructor
    · rintro ⟨u, z, hu, huz, hρz⟩; obtain ⟨chain, hlen, hch⟩ := (ih u).mp hu
      exact ⟨chain ++ [(u, z)], by simp [hlen],
        (isZigZagChain_append σ chain u z ρ).mpr ⟨u, hch, le_rfl, huz, hρz⟩⟩
    · rintro ⟨chain, hlen, hch⟩; have hne : chain ≠ [] := List.ne_nil_of_length_eq_add_one hlen
      rcases hlast : chain.getLast hne with ⟨u, z⟩
      have heq : chain = chain.dropLast ++ [(u, z)] := by
        rw [← hlast]; exact (List.dropLast_append_getLast hne).symm
      rw [heq] at hch
      obtain ⟨w, hchw, huw, huz, hρz⟩ := (isZigZagChain_append σ chain.dropLast u z ρ).mp hch
      exact ⟨u, z, Subcomplex.MemCell.of_le huw ((ih w).mpr ⟨chain.dropLast, by simp [hlen], hchw⟩),
        huz, hρz⟩

private lemma memCell_of_mem_isZigZagChain {σ ρ : FacePoset C}
    {chain : List (FacePoset C × FacePoset C)} (hch : IsZigZagChain σ chain ρ)
    {p : FacePoset C × FacePoset C} (hp : p ∈ chain) :
    (σ.nbhd chain.length).MemCell p.1 ∧ (σ.nbhd chain.length).MemCell p.2 := by
  induction chain generalizing σ with
  | nil => simp at hp
  | cons hd tl ih =>
    rcases hd with ⟨u, z⟩; obtain ⟨huσ, huz, htl⟩ := hch
    have hz1 : (σ.nbhd 1).MemCell z := (memCell_faceNbhd_succ_iff σ 0 z).mpr
      ⟨u, z, (memCell_faceNbhd_zero_iff σ u).mpr huσ, huz, le_rfl⟩
    have hsub : z.nbhd tl.length ≤ σ.nbhd (tl.length + 1) := by
      rw [add_comm, nbhd_def, nbhd_def, Subcomplex.nbhd_add]
      refine Subcomplex.nbhd_mono (Subcomplex.le_iff_memCell.mpr fun q hq ↦ ?_) tl.length
      rw [CWComplex.closedCellSubcomplex_memCell_iff] at hq; exact Subcomplex.MemCell.of_le hq hz1
    have hzlen : (σ.nbhd (tl.length + 1)).MemCell z := Subcomplex.MemCell.mono hsub
      ((memCell_faceNbhd_zero_iff z z).mpr le_rfl |>.mono (Subcomplex.le_nbhd _ tl.length))
    rcases List.mem_cons.mp hp with rfl | hptl
    · exact ⟨Subcomplex.MemCell.of_le huz hzlen, hzlen⟩
    · obtain ⟨hp1, hp2⟩ := ih htl hptl; exact ⟨hp1.mono hsub, hp2.mono hsub⟩

end FaceNbhd
end RelCWComplex.FacePoset

namespace RelCWComplex.Subcomplex
variable [CWComplex.HasCellClosureProperty C]

@[simp, grind =] theorem mem_kBorder_iff (L : Subcomplex C) (k : ℕ) (σ : FacePoset C) :
    σ ∈ L.kBorder k ↔ L.MemCell σ ∧ ¬ σ.nbhd k ≤ L := Iff.rfl

@[simp] theorem kBorder_zero_eq_empty (L : Subcomplex C) : L.kBorder 0 = ∅ := by
  ext σ; simp only [mem_kBorder_iff, mem_empty_iff_false, iff_false, not_and, not_not]
  exact fun hσ ↦ le_iff_memCell.mpr fun ρ hρ ↦
    hσ.of_le ((FacePoset.memCell_faceNbhd_zero_iff σ ρ).mp hρ)

theorem kBorder_mono_nat (L : Subcomplex C) {m n : ℕ} (h : m ≤ n) : L.kBorder m ⊆ L.kBorder n :=
  fun _ ⟨hmem, hnot⟩ ↦ ⟨hmem, fun hn ↦ hnot ((FacePoset.faceNbhd_mono_nat _ h).trans hn)⟩

end RelCWComplex.Subcomplex
end StarsAndNeighborhoods

/-! ### Intrinsic $k$-Neighborhoods and Two-Patch Locality in Cell-Closure CW Complexes -/

section IntrinsicNeighborhood
variable {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]
  [CWComplex.HasCellClosureProperty C]

namespace RelCWComplex.Subcomplex

/-- Intrinsic closed `k`-neighborhood of a cell `σ` inside a subcomplex `L`. -/
def intrinsicNbhd (L : Subcomplex C) (σ : FacePoset (L : Set X)) (k : ℕ) : Subcomplex C :=
  L.mapSubcomplex (FacePoset.nbhd σ k)

theorem intrinsicNbhd_def (L : Subcomplex C) (σ : FacePoset (L : Set X)) (k : ℕ) :
    L.intrinsicNbhd σ k = L.mapSubcomplex (FacePoset.nbhd σ k) := rfl

private lemma mapSubcomplex_star_le (L : Subcomplex C) (E : Subcomplex (L : Set X)) :
    L.mapSubcomplex E.star ≤ (L.mapSubcomplex E).star := by
  rw [le_iff_memCell]; intro ρ hρ
  obtain ⟨hρL, hρE⟩ := (memCell_mapSubcomplex_iff L E.star ρ).mp hρ
  obtain ⟨u, z, huE, huz, hρz⟩ := (memCell_subcomplexStar_iff E (L.toSubcomplexFace ρ hρL)).mp hρE
  refine (memCell_subcomplexStar_iff (L.mapSubcomplex E) ρ).mpr
    ⟨L.facePosetEmbedding u, L.facePosetEmbedding z, ?_, L.facePosetEmbedding.monotone huz, ?_⟩
  · exact (memCell_mapSubcomplex_iff L E (L.facePosetEmbedding u)).mpr
      ⟨L.memCell_facePosetEmbedding u, by rwa [toSubcomplexFace_facePosetEmbedding]⟩
  · have hmono := L.facePosetEmbedding.monotone hρz
    rwa [facePosetEmbedding_toSubcomplexFace] at hmono

private lemma mapSubcomplex_nbhd_le (L : Subcomplex C) (E : Subcomplex (L : Set X)) (k : ℕ) :
    L.mapSubcomplex (E.nbhd k) ≤ (L.mapSubcomplex E).nbhd k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [nbhd_succ, nbhd_succ]; exact (mapSubcomplex_star_le L _).trans (star_mono ih)

theorem intrinsicNbhd_le_nbhd (L : Subcomplex C) (σ : FacePoset (L : Set X)) (k : ℕ) :
    L.intrinsicNbhd σ k ≤ (L.facePosetEmbedding σ).nbhd k := by
  refine (mapSubcomplex_nbhd_le L (CWComplex.closedCellSubcomplex σ) k).trans (nbhd_mono ?_ k)
  rw [le_iff_memCell]; intro ρ hρ
  obtain ⟨_, hρσ⟩ := (memCell_mapSubcomplex_iff L (CWComplex.closedCellSubcomplex σ) ρ).mp hρ
  rw [CWComplex.closedCellSubcomplex_memCell_iff] at hρσ ⊢
  have hmono := L.facePosetEmbedding.monotone hρσ
  rwa [facePosetEmbedding_toSubcomplexFace] at hmono

theorem intrinsicNbhd_le_self (L : Subcomplex C) (σ : FacePoset (L : Set X)) (k : ℕ) :
    L.intrinsicNbhd σ k ≤ L := L.mapSubcomplex_le_self (FacePoset.nbhd σ k)

theorem memCell_intrinsicNbhd_of_chain (L : Subcomplex C) (σ : FacePoset (L : Set X))
    (chain : List (FacePoset C × FacePoset C)) (ρ : FacePoset C)
    (hchain : FacePoset.IsZigZagChain (L.facePosetEmbedding σ) chain ρ)
    (hL : ∀ p ∈ chain, L.MemCell p.1 ∧ L.MemCell p.2) :
    (L.intrinsicNbhd σ chain.length).MemCell ρ := by
  induction chain generalizing σ with
  | nil =>
    have hρL : L.MemCell ρ := MemCell.of_le hchain (L.memCell_facePosetEmbedding σ)
    refine (memCell_mapSubcomplex_iff L (FacePoset.nbhd σ 0) ρ).mpr ⟨hρL, ?_⟩
    rw [FacePoset.memCell_faceNbhd_zero_iff, ← L.facePosetEmbedding.le_iff_le,
      facePosetEmbedding_toSubcomplexFace]; exact hchain
  | cons hd tl ih =>
    rcases hd with ⟨u, z⟩; obtain ⟨huσ, huz, htl⟩ := hchain
    let zL := L.toSubcomplexFace z (hL (u, z) (List.mem_cons_self ..)).2
    let uL := L.toSubcomplexFace u (hL (u, z) (List.mem_cons_self ..)).1
    have hρtl := ih zL (by simpa [zL] using htl) fun p hp ↦ hL p (List.mem_cons_of_mem _ hp)
    have hz1 : (FacePoset.nbhd σ 1).MemCell zL :=
      (FacePoset.memCell_faceNbhd_succ_iff σ 0 zL).mpr ⟨uL, zL,
        (FacePoset.memCell_faceNbhd_zero_iff σ uL).mpr
          (L.facePosetEmbedding.le_iff_le.mp (by simpa [uL] using huσ)),
        L.facePosetEmbedding.le_iff_le.mp (by simpa [uL, zL] using huz), le_rfl⟩
    have hsub : FacePoset.nbhd zL tl.length ≤ FacePoset.nbhd σ (tl.length + 1) := by
      rw [add_comm, FacePoset.nbhd_def, FacePoset.nbhd_def, nbhd_add]
      refine nbhd_mono (le_iff_memCell.mpr fun q hq ↦ ?_) tl.length
      rw [CWComplex.closedCellSubcomplex_memCell_iff] at hq; exact MemCell.of_le hq hz1
    exact hρtl.mono (L.mapSubcomplex.monotone hsub)

theorem intrinsicNbhd_eq_of_nbhd_le (L : Subcomplex C) (σ : FacePoset (L : Set X)) (k : ℕ)
    (hsub : (L.facePosetEmbedding σ).nbhd k ≤ L) :
    L.intrinsicNbhd σ k = (L.facePosetEmbedding σ).nbhd k := by
  refine le_antisymm (L.intrinsicNbhd_le_nbhd σ k) (le_iff_memCell.mpr fun ρ hρ ↦ ?_)
  obtain ⟨chain, hlen, hch⟩ :=
    (FacePoset.memCell_faceNbhd_iff_exists_isZigZagChain (L.facePosetEmbedding σ) ρ k).mp hρ
  subst hlen; refine L.memCell_intrinsicNbhd_of_chain σ chain ρ hch fun p hp ↦ ?_
  obtain ⟨hp1, hp2⟩ := FacePoset.memCell_of_mem_isZigZagChain hch hp;
    exact ⟨hp1.mono hsub, hp2.mono hsub⟩

/-- **Two-patch separation lemma**: if `U ⊔ W = ⊤`, `ρ ∈ α[k]`, and `ρ ∉ U[k]`, then `α ∈ W[1]`. -/
theorem memCell_nbhd_one_of_notMem_nbhd {U W : Subcomplex C} (hUW : U ⊔ W = ⊤)
    (k : ℕ) {α ρ : FacePoset C} (hα : (α.nbhd k).MemCell ρ) (hnotU : ¬ (U.nbhd k).MemCell ρ) :
    (W.nbhd 1).MemCell α := by
  induction k generalizing ρ with
  | zero =>
    have hWρ : W.MemCell ρ := ((memCell_sup U W ρ).mp (hUW ▸ memCell_top ρ)).resolve_left hnotU
    rw [FacePoset.memCell_faceNbhd_zero_iff] at hα
    exact (memCell_subcomplexStar_iff W α).mpr ⟨ρ, α, hWρ, hα, le_rfl⟩
  | succ k ih =>
    obtain ⟨u, z, hu, huz, hρz⟩ := (FacePoset.memCell_faceNbhd_succ_iff α k ρ).mp hα
    exact ih hu fun huU ↦ hnotU ((memCell_nbhd_succ_iff U k ρ).mpr ⟨u, z, huU, huz, hρz⟩)

theorem memCell_nbhd_of_notMem_nbhd {U W : Subcomplex C} (hUW : U ⊔ W = ⊤) (k : ℕ) {m : ℕ}
    (hm : 1 ≤ m) {α ρ : FacePoset C} (hα : (α.nbhd k).MemCell ρ) (hnotU : ¬ (U.nbhd k).MemCell ρ) :
    (W.nbhd m).MemCell α := (memCell_nbhd_one_of_notMem_nbhd hUW k hα hnotU).mono (nbhd_mono_nat W
      hm)

theorem memCell_of_sup_eq_top_of_notMem_nbhd {U W : Subcomplex C} (hUW : U ⊔ W = ⊤) (k : ℕ)
    {σ : FacePoset C} (hnotW : ¬ (W.nbhd k).MemCell σ) : (U.nbhd k).MemCell σ :=
  (((memCell_sup U W σ).mp (hUW ▸ memCell_top σ)).resolve_right
    (fun hW ↦ hnotW (hW.mono (le_nbhd W k)))).mono (le_nbhd U k)

/-- **Intrinsic locality outside `W[k]`**: if `U ⊔ W = ⊤` and `σ ∉ W[k]`, then the intrinsic
`k`-neighborhood of `σ` inside `U[k]` coincides with the ambient `k`-neighborhood `σ[k]`. -/
theorem intrinsicNbhd_eq_of_notMem_nbhd {U W : Subcomplex C} (hUW : U ⊔ W = ⊤)
    (k : ℕ) {σ : FacePoset C} (hnotW : ¬ (W.nbhd k).MemCell σ) : (U.nbhd k).intrinsicNbhd
      ((U.nbhd k).toSubcomplexFace σ (memCell_of_sup_eq_top_of_notMem_nbhd hUW k hnotW)) k =
      σ.nbhd k := by
  have hσU : (U.nbhd k).MemCell σ := memCell_of_sup_eq_top_of_notMem_nbhd hUW k hnotW
  have hle : ((U.nbhd k).facePosetEmbedding ((U.nbhd k).toSubcomplexFace σ hσU)).nbhd k ≤
      U.nbhd k := by
    rw [facePosetEmbedding_toSubcomplexFace, le_iff_memCell]; intro ρ hρ
    cases k with
    | zero => rw [FacePoset.memCell_faceNbhd_zero_iff] at hρ; exact hσU.of_le hρ
    | succ n =>
      by_contra hnotU
      exact hnotW ((memCell_nbhd_one_of_notMem_nbhd hUW (n + 1) hρ hnotU).mono
        (nbhd_mono_nat W (by omega)))
  have heq := (U.nbhd k).intrinsicNbhd_eq_of_nbhd_le ((U.nbhd k).toSubcomplexFace σ hσU) k hle
  rwa [facePosetEmbedding_toSubcomplexFace] at heq

theorem memCell_two_mul_add_one {E : Subcomplex C} (k : ℕ) {σ : FacePoset C}
    (hE : (E.nbhd k).MemCell σ) : (E.nbhd (2 * k + 1)).MemCell σ :=
  hE.mono (nbhd_mono_nat E (by omega))

theorem memCell_inter_two_mul_add_one {U W : Subcomplex C} (k : ℕ) {σ : FacePoset C}
    (hU : (U.nbhd k).MemCell σ) (hW : (W.nbhd k).MemCell σ) :
    (U.nbhd (2 * k + 1) ⊓ W.nbhd (2 * k + 1)).MemCell σ :=
  ⟨memCell_two_mul_add_one k hU, memCell_two_mul_add_one k hW⟩

private lemma faceNbhd_le_nbhd_two_mul_add_one {E : Subcomplex C} (k : ℕ) {σ : FacePoset C}
    (hE : (E.nbhd k).MemCell σ) : σ.nbhd k ≤ E.nbhd (2 * k + 1) := by
  have h0 : σ.nbhd 0 ≤ E.nbhd k := le_iff_memCell.mpr fun ρ hρ ↦ by
    rw [FacePoset.memCell_faceNbhd_zero_iff] at hρ; exact hE.of_le hρ
  have hk := nbhd_mono h0 k; change (σ.nbhd 0).nbhd k ≤ (E.nbhd k).nbhd k at hk
  rw [FacePoset.nbhd_def, ← nbhd_add, zero_add, ← nbhd_add] at hk
  exact hk.trans (nbhd_mono_nat E (by omega))

/-- **Intrinsic locality on `U[2k+1] ⊓ W[2k+1]`**: if `σ ∈ U[k]` and `σ ∈ W[k]`, then the
intrinsic `k`-neighborhood of `σ` inside `U[2k + 1] ⊓ W[2k + 1]` coincides with `σ[k]`. -/
theorem intrinsicNbhd_inter_eq_of_mem_inter {U W : Subcomplex C} (k : ℕ) {σ : FacePoset C}
    (hU : (U.nbhd k).MemCell σ) (hW : (W.nbhd k).MemCell σ) :
    (U.nbhd (2 * k + 1) ⊓ W.nbhd (2 * k + 1)).intrinsicNbhd
      ((U.nbhd (2 * k + 1) ⊓ W.nbhd (2 * k + 1)).toSubcomplexFace σ
        (memCell_inter_two_mul_add_one k hU hW)) k = σ.nbhd k := by
  let L := U.nbhd (2 * k + 1) ⊓ W.nbhd (2 * k + 1)
  have hσL : L.MemCell σ := memCell_inter_two_mul_add_one k hU hW
  have hle : (L.facePosetEmbedding (L.toSubcomplexFace σ hσL)).nbhd k ≤ L := by
    rw [facePosetEmbedding_toSubcomplexFace]
    exact le_inf (faceNbhd_le_nbhd_two_mul_add_one k hU) (faceNbhd_le_nbhd_two_mul_add_one k hW)
  have heq := L.intrinsicNbhd_eq_of_nbhd_le (L.toSubcomplexFace σ hσL) k hle
  rwa [facePosetEmbedding_toSubcomplexFace] at heq

end RelCWComplex.Subcomplex
end IntrinsicNeighborhood

namespace CWComplex.FacePoset
export RelCWComplex.FacePoset (Adjacent adjacent_def adjacent_self Adjacent.symm adjacent_comm
  Adjacent.mono_left Adjacent.mono_right adjacent_of_le adjacent_iff_exists_le exists_dim_zero_le
  adjacent_iff_exists_dim_zero_le star star_def memCell_star_iff memCell_star_iff_exists_le
  self_memCell_star nbhd nbhd_def memCell_faceNbhd_zero_iff memCell_faceNbhd_succ_iff
  faceNbhd_mono_face faceNbhd_mono_nat IsZigZagChain memCell_faceNbhd_iff_exists_isZigZagChain)
end CWComplex.FacePoset

namespace CWComplex.Subcomplex
export RelCWComplex.Subcomplex (MemCell memCell_def memCell_iff_openCell_subset
  memCell_iff_closedCell_subset MemCell.of_le MemCell.mono le_iff_memCell memCell_sup memCell_inf
  memCell_iSup memCell_top not_memCell_bot toSubcomplexFace facePosetEmbedding_toSubcomplexFace
  toSubcomplexFace_facePosetEmbedding memCell_facePosetEmbedding mapSubcomplex coe_mapSubcomplex
  mapSubcomplex_I mapSubcomplex_le_self memCell_mapSubcomplex_iff star memCell_subcomplexStar_iff
  nbhd nbhd_zero nbhd_succ nbhd_add le_star le_nbhd star_mono nbhd_mono nbhd_mono_nat star_sup
  nbhd_sup nbhd_inf_le star_top nbhd_top star_bot nbhd_bot memCell_nbhd_succ_iff kBorder
  mem_kBorder_iff kBorder_zero_eq_empty kBorder_mono_nat intrinsicNbhd intrinsicNbhd_def
  intrinsicNbhd_le_nbhd intrinsicNbhd_le_self memCell_intrinsicNbhd_of_chain
  intrinsicNbhd_eq_of_nbhd_le memCell_nbhd_one_of_notMem_nbhd memCell_nbhd_of_notMem_nbhd
  memCell_of_sup_eq_top_of_notMem_nbhd intrinsicNbhd_eq_of_notMem_nbhd memCell_two_mul_add_one
  memCell_inter_two_mul_add_one intrinsicNbhd_inter_eq_of_mem_inter)
end CWComplex.Subcomplex

/-! ### 3. Codimension-1 Face Pairs, Discrete Vector Fields, and Forman's Acyclicity Theorem -/

namespace CWComplex
section CellPairs
variable {X : Type*} [TopologicalSpace X] (C : Set X) [CWComplex C]

/-- A codimension-1 face-coface pair `(face, coface)` in `FacePoset C`. -/
@[ext] structure CellPair where
  /-- Lower-dimensional cell of the codimension-1 pair. -/
  face : FacePoset C
  /-- Higher-dimensional cell of the codimension-1 pair. -/
  coface : FacePoset C
  /-- Closed-cell inclusion `face ≤ coface`. -/
  face_le : face ≤ coface
  /-- Codimension-1 relation `coface.dim = face.dim + 1`. -/
  dim_eq : coface.dim = face.dim + 1
variable {C}
theorem CellPair.face_lt (p : CellPair C) : p.face < p.coface := lt_of_le_of_ne p.face_le fun h ↦ by
  have hd := congrArg RelCWComplex.FacePoset.dim h; have hdim := p.dim_eq; omega

/-- Predicate asserting that a codimension-1 cell pair `p` is supported in subcomplex `L`. -/
@[reducible] def CellPair.MemSubcomplex (p : CellPair C) (L : Subcomplex C) : Prop :=
  L.MemCell p.coface

theorem CellPair.memSubcomplex_def (p : CellPair C) (L : Subcomplex C) :
    p.MemSubcomplex L ↔ L.MemCell p.coface := Iff.rfl

theorem CellPair.memSubcomplex_iff [T2Space X] (p : CellPair C) (L : Subcomplex C) :
    p.MemSubcomplex L ↔ L.MemCell p.face ∧ L.MemCell p.coface :=
  ⟨fun h ↦ ⟨h.of_le p.face_le, h⟩, fun h ↦ h.2⟩
end CellPairs
end CWComplex

namespace RelCWComplex.Subcomplex
variable {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]

/-- Canonical embedding of codimension-1 cell pairs of a subcomplex `L` into `CellPair C`. -/
def mapCellPair (L : Subcomplex C) : CWComplex.CellPair (L : Set X) ↪ CWComplex.CellPair C where
  toFun p :=
    { face := L.facePosetEmbedding p.face
      coface := L.facePosetEmbedding p.coface
      face_le := L.facePosetEmbedding.monotone p.face_le
      dim_eq := by rw [facePosetEmbedding_apply, facePosetEmbedding_apply]; exact p.dim_eq }
  inj' p q h := CWComplex.CellPair.ext
    (L.facePosetEmbedding.injective (congrArg CWComplex.CellPair.face h))
    (L.facePosetEmbedding.injective (congrArg CWComplex.CellPair.coface h))

@[simp, grind =] theorem mapCellPair_face (L : Subcomplex C) (p : CWComplex.CellPair (L : Set X)) :
    (L.mapCellPair p).face = L.facePosetEmbedding p.face := rfl

@[simp,
  grind =] theorem mapCellPair_coface (L : Subcomplex C) (p : CWComplex.CellPair (L : Set X)) :
    (L.mapCellPair p).coface = L.facePosetEmbedding p.coface := rfl

/-- Lift a codimension-1 cell pair `p` lying in `L` to `CWComplex.CellPair (L : Set X)`. -/
def liftCellPair (L : Subcomplex C) (p : CWComplex.CellPair C)
    (hp : p.MemSubcomplex L) : CWComplex.CellPair (L : Set X) where
  face := L.toSubcomplexFace p.face ((p.memSubcomplex_iff L).mp hp).1
  coface := L.toSubcomplexFace p.coface hp
  face_le := by
    rw [← L.facePosetEmbedding.le_iff_le, facePosetEmbedding_toSubcomplexFace,
      facePosetEmbedding_toSubcomplexFace]; exact p.face_le
  dim_eq := p.dim_eq

@[simp, grind =] theorem mapCellPair_liftCellPair (L : Subcomplex C)
    (p : CWComplex.CellPair C) (hp : p.MemSubcomplex L) : L.mapCellPair (L.liftCellPair p hp) = p :=
  CWComplex.CellPair.ext (L.facePosetEmbedding_toSubcomplexFace _ _)
    (L.facePosetEmbedding_toSubcomplexFace _ _)

@[simp, grind =] theorem liftCellPair_mapCellPair (L : Subcomplex C)
    (p : CWComplex.CellPair (L : Set X)) :
    L.liftCellPair (L.mapCellPair p) (L.memCell_facePosetEmbedding p.coface) = p :=
  CWComplex.CellPair.ext (L.facePosetEmbedding.injective (L.facePosetEmbedding_toSubcomplexFace _
    _))
    (L.facePosetEmbedding.injective (L.facePosetEmbedding_toSubcomplexFace _ _))

end RelCWComplex.Subcomplex

namespace CWComplex.Subcomplex
export RelCWComplex.Subcomplex (mapCellPair mapCellPair_face mapCellPair_coface liftCellPair
  mapCellPair_liftCellPair liftCellPair_mapCellPair)
end CWComplex.Subcomplex

namespace CWComplex
section DiscreteMorseTheory
variable {X : Type*} [TopologicalSpace X] (C : Set X) [CWComplex C]

/-- A *discrete vector field* on `C`. -/
@[ext] structure DiscreteVectorField where
  /-- Underlying set of codimension-1 cell pairs. -/
  pairs : Set (CellPair C)
  /-- Each cell is the lower cell of at most one pair. -/
  face_inj : ∀ p ∈ pairs, ∀ q ∈ pairs, p.face = q.face → p = q
  /-- Each cell is the higher cell of at most one pair. -/
  coface_inj : ∀ p ∈ pairs, ∀ q ∈ pairs, p.coface = q.coface → p = q
  /-- No cell simultaneously appears as a lower cell and a higher cell. -/
  disjoint_face_coface : ∀ p ∈ pairs, ∀ q ∈ pairs, p.face ≠ q.coface

instance : SetLike (DiscreteVectorField C) (CellPair C) where
  coe V := V.pairs; coe_injective V W h := by cases V; cases W; congr

@[norm_cast, grind =] theorem DiscreteVectorField.coe_pairs (V : DiscreteVectorField C) :
    (V : Set (CellPair C)) = V.pairs := rfl

@[grind =] theorem DiscreteVectorField.mem_pairs (V : DiscreteVectorField C)
    (p : CellPair C) : p ∈ V ↔ p ∈ V.pairs := Iff.rfl

instance : Bot (DiscreteVectorField C) where
  bot := ⟨∅, fun _ h ↦ h.elim, fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩

@[simp, norm_cast, grind =] theorem DiscreteVectorField.coe_bot :
    ((⊥ : DiscreteVectorField C) : Set (CellPair C)) = ∅ := rfl

/-- A *discrete Morse function* on `C`. -/
@[ext] structure DiscreteMorseFunction where
  /-- Real value assigned to each cell of `FacePoset C`. -/
  toFun : FacePoset C → ℝ
  /-- At most one codimension-1 coface of `σ` has value `≤ toFun σ`. -/
  upper_subsingleton : ∀ σ : FacePoset C,
    {τ : FacePoset C | ∃ _ : σ ≤ τ, τ.dim = σ.dim + 1 ∧ toFun τ ≤ toFun σ}.Subsingleton
  /-- At most one codimension-1 face of `σ` has value `≥ toFun σ`. -/
  lower_subsingleton : ∀ σ : FacePoset C,
    {ν : FacePoset C | ∃ _ : ν ≤ σ, σ.dim = ν.dim + 1 ∧ toFun σ ≤ toFun ν}.Subsingleton

instance : FunLike (DiscreteMorseFunction C) (FacePoset C) ℝ where
  coe f := f.toFun; coe_injective f g h := by cases f; cases g; congr

@[simp, norm_cast, grind =] theorem DiscreteMorseFunction.coe_toFun
    (f : DiscreteMorseFunction C) : (f : FacePoset C → ℝ) = f.toFun := rfl
variable {C}

/-- The set of *critical cells* of a discrete Morse function `f`. -/
def DiscreteMorseFunction.criticalCells (f : DiscreteMorseFunction C) : Set (FacePoset C) :=
  {σ : FacePoset C | (∀ τ : FacePoset C, σ ≤ τ → τ.dim = σ.dim + 1 → f σ < f τ) ∧
    (∀ ν : FacePoset C, ν ≤ σ → σ.dim = ν.dim + 1 → f ν < f σ)}

theorem DiscreteMorseFunction.mem_criticalCells_iff (f : DiscreteMorseFunction C)
    (σ : FacePoset C) : σ ∈ f.criticalCells ↔
      (∀ τ : FacePoset C, σ ≤ τ → τ.dim = σ.dim + 1 → f σ < f τ) ∧
      (∀ ν : FacePoset C, ν ≤ σ → σ.dim = ν.dim + 1 → f ν < f σ) := Iff.rfl

section DiamondProperty

private lemma exists_ne_between_of_dim_eq_add_two [T2Space X] [CWComplex.IsRegular C]
    {ν σ τ : FacePoset C} (hνσ : ν ≤ σ) (hστ : σ ≤ τ)
    (hdim1 : σ.dim = ν.dim + 1) (hdim2 : τ.dim = σ.dim + 1) :
    ∃ σ' : FacePoset C, σ' ≠ σ ∧ ν ≤ σ' ∧ σ' ≤ τ ∧ σ'.dim = ν.dim + 1 := by
  classical
  by_contra hno; push Not at hno
  rcases ν with ⟨n, ν_idx⟩; rcases σ with ⟨m, σ_idx⟩; rcases τ with ⟨k, τ_idx⟩
  dsimp only at hdim1 hdim2; subst hdim1 hdim2
  let ν : FacePoset C := ⟨n, ν_idx⟩; let σ : FacePoset C := ⟨n + 1, σ_idx⟩
  let τ : FacePoset C := ⟨n + 2, τ_idx⟩
  obtain ⟨x₀, hx₀⟩ := RelCWComplex.openCell_nonempty (C := C) n ν_idx
  have hx₀_open : x₀ ∈ ν.openCell := by rw [RelCWComplex.FacePoset.openCell_def]; exact hx₀
  have hx₀F : x₀ ∈ τ.cellFrontier := (RelCWComplex.FacePoset.lt_iff_openCell_subset_cellFrontier.mp
    (lt_of_le_of_ne (hνσ.trans hστ) fun h ↦ by
      have hd := congrArg RelCWComplex.FacePoset.dim h; dsimp [ν, τ] at hd; omega)) hx₀_open
  have hx₀σF : x₀ ∈ σ.cellFrontier := (RelCWComplex.FacePoset.lt_iff_openCell_subset_cellFrontier.mp
    (lt_of_le_of_ne hνσ fun h ↦ by
      have hd := congrArg RelCWComplex.FacePoset.dim h; dsimp [ν, σ] at hd; omega)) hx₀_open
  have hx₀σ : x₀ ∈ σ.closedCell := by
    rw [RelCWComplex.FacePoset.closedCell_def]
    exact RelCWComplex.cellFrontier_subset_closedCell (n + 1) σ_idx
      (RelCWComplex.FacePoset.cellFrontier_def σ ▸ hx₀σF)
  let T : Set (FacePoset C) := {ρ : FacePoset C | ρ < τ ∧ ρ.dim = n + 1 ∧ ¬ (ν ≤ ρ)}
  let U : Set X := ((RelCWComplex.skeletonLT C (n : ℕ∞) : Set X) ∪
    (⋃ j ∈ ({ν_idx}ᶜ : Set (RelCWComplex.cell C n)), RelCWComplex.closedCell (C := C) n j) ∪
    ⋃ ρ ∈ T, ρ.closedCell)ᶜ
  have hU_open : IsOpen U := ((TauCeti.isClosed_skeletonLT_union_iUnion_closedCell n {ν_idx}ᶜ).union
    (((RelCWComplex.FacePoset.finite_Iic τ).subset fun ρ (hρ : ρ ∈ T) ↦ hρ.1.le).isClosed_biUnion
      fun ρ _ ↦ by
        rw [RelCWComplex.FacePoset.closedCell_def]
        exact RelCWComplex.isClosed_closedCell)).isOpen_compl
  have hx₀U : x₀ ∈ U := by
    rintro (h1 | h2)
    · exact TauCeti.notMem_skeletonLT_union_of_mem_openCell n hx₀ h1
    · obtain ⟨ρ, hρT, hxρ⟩ := mem_iUnion₂.mp h2
      exact hρT.2.2
        ((hasCellClosureProperty_iff_facePoset C).mp inferInstance ν ρ ⟨x₀, hx₀_open, hxρ⟩)
  have hU_sub : ∀ y ∈ τ.cellFrontier, y ∈ U → y ∈ σ.closedCell := by
    intro y hyF hy; rw [cellFrontier_eq_iUnion_openCell τ] at hyF
    obtain ⟨ρ, hρτ, hyρ⟩ := mem_iUnion₂.mp hyF; rw [RelCWComplex.FacePoset.openCell_def] at hyρ
    have hρdim : ρ.dim < n + 2 := RelCWComplex.FacePoset.dim_lt_of_lt hρτ
    rcases lt_trichotomy ρ.dim n with hlt | heq | _
    · exact absurd (Or.inl (Or.inl (CWComplex.mem_skeletonLT_iff.mpr
        ⟨ρ.dim, Nat.cast_lt.mpr hlt, ρ.index, hyρ⟩))) hy
    · by_cases hρν : ρ = ν
      · subst hρν; exact RelCWComplex.FacePoset.le_iff.mp hνσ
          (RelCWComplex.FacePoset.closedCell_def ν ▸
            RelCWComplex.openCell_subset_closedCell n ν_idx hyρ)
      · rcases ρ with ⟨m, ρ_idx⟩; dsimp only at heq; subst heq
        exact absurd (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨ρ_idx, fun h ↦ hρν (by subst h; rfl),
          RelCWComplex.openCell_subset_closedCell m ρ_idx hyρ⟩))) hy
    · have hρn1 : ρ.dim = n + 1 := by omega
      by_cases hνρ : ν ≤ ρ
      · by_cases hρσ : ρ = σ
        · subst hρσ; rw [RelCWComplex.FacePoset.closedCell_def]
          exact RelCWComplex.openCell_subset_closedCell (n + 1) σ_idx hyρ
        · exact (hno ρ hρσ hνρ hρτ.le hρn1).elim
      · exact absurd (Or.inr (mem_iUnion₂.mpr ⟨ρ, ⟨hρτ, hρn1, hνρ⟩,
          RelCWComplex.FacePoset.closedCell_def ρ ▸
            RelCWComplex.openCell_subset_closedCell ρ.dim ρ.index hyρ⟩)) hy
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 2))) = n + 2) := ⟨by simp⟩
  let φ := cellFrontierHomeomorphEuclidean (C := C) (n + 2) τ_idx
  let w₀ := φ.symm ⟨x₀, RelCWComplex.FacePoset.cellFrontier_def τ ▸ hx₀F⟩
  let E := EuclideanSpace ℝ (Fin (n + 1)); let c := chartAt E w₀
  let V := ((fun w ↦ (φ w : X)) ⁻¹' U) ∩ c.source
  have hw₀V : w₀ ∈ V := ⟨by simpa [w₀] using hx₀U, mem_chart_source E w₀⟩
  have hc_openEmb : IsOpenEmbedding (V.domRestrict c) :=
    ((hU_open.preimage (continuous_subtypeVal.comp φ.continuous)).inter
      c.open_source).isOpenEmbedding_domRestrict_of_continuousOn_of_injOn (E := E) (F := E)
      (c.continuousOn.mono inter_subset_right) (c.injOn.mono inter_subset_right) rfl
  let W := range (V.domRestrict c); let eW : W ≃ₜ V := hc_openEmb.toHomeomorph.symm
  let ψ := closedCellHomeomorphEuclidean (C := C) (n + 1) σ_idx
  let gW : W → E := fun z ↦ (ψ.symm ⟨(φ (eW z).val : X), by
    have hmemF : (φ (eW z).val : X) ∈ τ.cellFrontier := by
      rw [RelCWComplex.FacePoset.cellFrontier_def]; exact (φ (eW z).val).property
    rw [← RelCWComplex.FacePoset.closedCell_def σ]; exact hU_sub _ hmemF (eW z).property.1⟩ : E)
  let g : E → E := fun z ↦ if hz : z ∈ W then gW ⟨z, hz⟩ else 0
  have himg_open : IsOpen (g '' W) :=
    hc_openEmb.isOpen_range.image_of_continuousOn_of_injOn (E := E) (F := E)
      (by
        rw [continuousOn_iff_continuous_domRestrict,
          show W.domRestrict g = gW from funext fun z ↦ dite_eq_left z.property]
        exact continuous_subtypeVal.comp (ψ.symm.continuous.comp ((continuous_subtypeVal.comp
          (φ.continuous.comp (continuous_subtypeVal.comp eW.continuous))).subtype_mk _)))
      (fun z₁ hz₁ z₂ hz₂ heq ↦ by
        dsimp only [g] at heq; rw [dite_eq_left hz₁, dite_eq_left hz₂] at heq
        exact congrArg Subtype.val (eW.injective (Subtype.ext (φ.injective (Subtype.ext
          (congrArg (Subtype.val : RelCWComplex.closedCell (C := C) (n + 1) σ_idx → X)
            (ψ.symm.injective (Subtype.ext heq)))))))) rfl
  let z₀ : E := V.domRestrict c ⟨w₀, hw₀V⟩; have hz₀W : z₀ ∈ W := ⟨⟨w₀, hw₀V⟩, rfl⟩
  have hnorm_z₀ : ‖g z₀‖ = 1 := by
    have hφw₀ : (φ w₀ : X) = x₀ := congrArg Subtype.val
      (φ.apply_symm_apply ⟨x₀, RelCWComplex.FacePoset.cellFrontier_def τ ▸ hx₀F⟩)
    have hgz₀ : g z₀ = (ψ.symm ⟨x₀, RelCWComplex.FacePoset.closedCell_def σ ▸ hx₀σ⟩ : E) := by
      dsimp only [g]; rw [dite_eq_left hz₀W]; simp only [gW, show eW ⟨z₀, hz₀W⟩ = ⟨w₀, hw₀V⟩ from
        hc_openEmb.toHomeomorph.symm_apply_apply ⟨w₀, hw₀V⟩]
      exact congrArg (fun u : RelCWComplex.closedCell (C := C) (n + 1) σ_idx ↦ (ψ.symm u : E))
        (Subtype.ext hφw₀)
    rw [← mem_sphere_zero_iff_norm, hgz₀,
      ← RelCWComplex.closedCellHomeomorphEuclidean_mem_cellFrontier_iff (C := C) (n + 1) σ_idx]
    simp only [ψ, Homeomorph.apply_symm_apply]
    exact RelCWComplex.FacePoset.cellFrontier_def σ ▸ hx₀σF
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp himg_open (g z₀) ⟨z₀, hz₀W, rfl⟩
  let y : E := (1 + r / 2) • g z₀
  obtain ⟨z, hzW, hgz⟩ := hr_sub (show y ∈ ball (g z₀) r by
    rw [mem_ball_iff_norm, show y - g z₀ = (r / 2) • g z₀ by simp [y, add_smul, one_smul],
      norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr_pos), hnorm_z₀, mul_one]; linarith)
  have hy_le : ‖y‖ ≤ 1 := by
    rw [← hgz]; dsimp only [g]; rw [dite_eq_left hzW]; exact mem_closedBall_zero_iff.mp
        (ψ.symm _).property
  have hy_gt : 1 < ‖y‖ := by
    simp only [y, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 1 + r / 2),
      hnorm_z₀, mul_one]; linarith
  linarith

end DiamondProperty

section GradientAndAcyclicity
variable [T2Space X] [CWComplex.IsRegular C]

/-- The discrete gradient vector field induced by a discrete Morse function `f`. -/
def DiscreteMorseFunction.vectorField (f : DiscreteMorseFunction C) : DiscreteVectorField C where
  pairs := {p : CellPair C | f p.coface ≤ f p.face}
  face_inj p hp q hq hpq := CellPair.ext hpq (f.upper_subsingleton p.face
    ⟨p.face_le, p.dim_eq, hp⟩ ⟨hpq ▸ q.face_le, hpq ▸ q.dim_eq, hpq ▸ hq⟩)
  coface_inj p hp q hq hpq := CellPair.ext (f.lower_subsingleton p.coface
    ⟨p.face_le, p.dim_eq, hp⟩ ⟨hpq ▸ q.face_le, hpq ▸ q.dim_eq, hpq ▸ hq⟩) hpq
  disjoint_face_coface p hp q hq hpq := by
    have hp_le : f p.coface ≤ f q.coface := hpq ▸ hp; have hq_le : f q.coface ≤ f q.face := hq
    have hστ : q.coface ≤ p.coface := hpq ▸ p.face_le
    have hdim2 : p.coface.dim = q.coface.dim + 1 := hpq ▸ p.dim_eq; have hqdim := q.dim_eq
    obtain ⟨σ', hne, hνσ', hσ'τ, hdimσ'⟩ :=
      exists_ne_between_of_dim_eq_add_two q.face_le hστ hqdim hdim2
    have hlt1 : f σ' < f p.coface := by
      by_contra hle; push Not at hle
      exact hne (f.lower_subsingleton p.coface ⟨hσ'τ, by omega, hle⟩ ⟨hστ, hdim2, hp_le⟩)
    exact hne (f.upper_subsingleton q.face
      ⟨hνσ', hdimσ', hlt1.le.trans (hp_le.trans hq_le)⟩ ⟨q.face_le, hqdim, hq_le⟩)

@[simp, grind =] theorem DiscreteMorseFunction.mem_vectorField_iff
    (f : DiscreteMorseFunction C) (p : CellPair C) :
    p ∈ f.vectorField ↔ f p.coface ≤ f p.face := Iff.rfl

theorem DiscreteMorseFunction.mem_criticalCells_iff_notMem_vectorField
    (f : DiscreteMorseFunction C) (σ : FacePoset C) :
    σ ∈ f.criticalCells ↔ ∀ p ∈ f.vectorField, p.face ≠ σ ∧ p.coface ≠ σ := by
  rw [DiscreteMorseFunction.mem_criticalCells_iff]
  refine ⟨fun ⟨hup, hlo⟩ p hp ↦ ⟨fun hface ↦ ?_, fun hcoface ↦ ?_⟩,
    fun h ↦ ⟨fun τ hle hdim ↦ ?_, fun ν hle hdim ↦ ?_⟩⟩
  · subst hface; exact (hup p.coface p.face_le p.dim_eq).not_ge hp
  · subst hcoface; exact (hlo p.face p.face_le p.dim_eq).not_ge hp
  · by_contra hle'; push Not at hle'; exact (h ⟨σ, τ, hle, hdim⟩ hle').1 rfl
  · by_contra hle'; push Not at hle'; exact (h ⟨ν, σ, hle, hdim⟩ hle').2 rfl

end GradientAndAcyclicity

/-- Predicate asserting that `V` is the gradient vector field of a discrete Morse function. -/
def IsDiscreteGradientField [T2Space X] [CWComplex.IsRegular C] (V : Set (CellPair C)) : Prop :=
  ∃ f : DiscreteMorseFunction C, (f.vectorField : Set (CellPair C)) = V

theorem isDiscreteGradientField_def [T2Space X] [CWComplex.IsRegular C] (V : Set (CellPair C)) :
    IsDiscreteGradientField V ↔
      ∃ f : DiscreteMorseFunction C, (f.vectorField : Set (CellPair C)) = V := Iff.rfl

namespace DiscreteVectorField

/-- A single step `σ ≻^V σ'` along a discrete vector field `V`. -/
def VStep (V : DiscreteVectorField C) (σ σ' : FacePoset C) : Prop :=
  ∃ p ∈ V, p.face = σ ∧ σ' ≤ p.coface ∧ p.coface.dim = σ'.dim + 1 ∧ σ' ≠ σ

theorem vStep_def (V : DiscreteVectorField C) (σ σ' : FacePoset C) : V.VStep σ σ' ↔
    ∃ p ∈ V, p.face = σ ∧ σ' ≤ p.coface ∧ p.coface.dim = σ'.dim + 1 ∧ σ' ≠ σ := Iff.rfl

/-- Nonempty `V`-paths from `σ` to `σ'` in a discrete vector field `V`. -/
inductive VPath (V : DiscreteVectorField C) : FacePoset C → FacePoset C → Type _ where
  | single {σ σ' : FacePoset C} (h : V.VStep σ σ') : VPath V σ σ'
  | step {σ σ' σ'' : FacePoset C} (h : V.VStep σ σ') (rest : VPath V σ' σ'') : VPath V σ σ''

/-- Concatenate two nonempty `V`-paths. -/
def VPath.append {V : DiscreteVectorField C} {σ₁ σ₂ σ₃ : FacePoset C} :
    VPath V σ₁ σ₂ → VPath V σ₂ σ₃ → VPath V σ₁ σ₃
  | .single h, q => .step h q
  | .step h rest, q => .step h (rest.append q)

theorem nonempty_vPath_iff_transGen (V : DiscreteVectorField C) (σ σ' : FacePoset C) :
    Nonempty (VPath V σ σ') ↔ Relation.TransGen V.VStep σ σ' := by
  constructor
  · rintro ⟨p⟩; induction p with
    | single h => exact Relation.TransGen.single h
    | step h _ ih => exact Relation.TransGen.head h ih
  · intro h; induction h with
    | single h => exact ⟨VPath.single h⟩
    | tail _ h ih => obtain ⟨p⟩ := ih; exact ⟨p.append (VPath.single h)⟩

/-- A discrete vector field `V` is *acyclic* if it has no nontrivial closed `V`-paths. -/
def IsAcyclic (V : DiscreteVectorField C) : Prop := ∀ σ : FacePoset C, IsEmpty (VPath V σ σ)

theorem isAcyclic_def (V : DiscreteVectorField C) :
    V.IsAcyclic ↔ ∀ σ : FacePoset C, IsEmpty (VPath V σ σ) := Iff.rfl

theorem isAcyclic_iff_irrefl_transGen (V : DiscreteVectorField C) :
    V.IsAcyclic ↔ ∀ σ : FacePoset C, ¬ Relation.TransGen V.VStep σ σ :=
  forall_congr' fun σ ↦ isEmpty_iff.trans
    ⟨fun h htr ↦ ((nonempty_vPath_iff_transGen V σ σ).mpr htr).elim h,
      fun h p ↦ h ((nonempty_vPath_iff_transGen V σ σ).mp ⟨p⟩)⟩

private lemma exists_periodic_of_transGen_self {α : Type*} {R : α → α → Prop} {x : α}
    (h : Relation.TransGen R x x) :
    ∃ k : ℕ, 0 < k ∧ ∃ w : ℕ → α, (∀ i, w (i + k) = w i) ∧ (∀ i, R (w i) (w (i + 1))) := by
  have hchain : ∃ (l : List α) (hl : l ≠ []),
      l.head hl = x ∧ R (l.getLast hl) x ∧ l.IsChain R := by
    suffices ∀ a b, Relation.TransGen R a b → ∃ (l : List α) (hl : l ≠ []),
        l.head hl = a ∧ R (l.getLast hl) b ∧ l.IsChain R from this x x h
    intro a b hab; induction hab with
    | @single c h1 => exact ⟨[a], List.cons_ne_nil a [], rfl, h1, List.IsChain.singleton a⟩
    | @tail c d _ hcb ih =>
      obtain ⟨l, hl, hhead, hlast, hch⟩ := ih
      refine ⟨l ++ [c], List.append_ne_nil_of_right_ne_nil l (List.cons_ne_nil c []),
        by rw [List.head_append_of_ne_nil hl]; exact hhead,
        by rw [List.getLast_append_singleton]; exact hcb, List.isChain_append.mpr
        ⟨hch, List.IsChain.singleton c, fun u hu v hv ↦ by
          rw [List.getLast?_eq_some_getLast hl, Option.mem_some_iff] at hu
          rw [List.head?_cons, Option.mem_some_iff] at hv; subst hu hv; exact hlast⟩⟩
  obtain ⟨l, hl, hhead, hlast, hch⟩ := hchain
  have hk : 0 < l.length := List.length_pos_of_ne_nil hl
  refine ⟨l.length, hk, fun i ↦ l[i % l.length]'(Nat.mod_lt i hk),
    fun i ↦ by simp [Nat.add_mod_right], fun i ↦ ?_⟩
  set r := i % l.length; have hr : r < l.length := Nat.mod_lt i hk
  by_cases hr1 : r + 1 < l.length
  · have hmod : (i + 1) % l.length = r + 1 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < l.length), Nat.mod_eq_of_lt hr1]
    simp only [hmod]; exact List.isChain_iff_getElem.mp hch r hr1
  · have hr_eq : r = l.length - 1 := by omega
    have hmod : (i + 1) % l.length = 0 := by
      rw [Nat.add_mod, show i % l.length = l.length - 1 from hr_eq]
      rcases Nat.eq_zero_or_pos (l.length - 1) with h0 | _
      · have hl1 : l.length = 1 := by omega
        simp [hl1]
      · rw [Nat.mod_eq_of_lt (by omega : 1 < l.length),
          show l.length - 1 + 1 = l.length by omega, Nat.mod_self]
    simp only [hmod]
    rw [show l[r] = l.getLast hl by simp [hr_eq, List.getLast_eq_getElem],
      show l[0] = l.head hl by simp [List.head_eq_getElem], hhead]
    exact hlast

private def FormanRel₀ (V : DiscreteVectorField C) (x y : FacePoset C) : Prop :=
  ∃ p ∈ V, p.face = y ∧ p.coface = x

private def FormanRel₁ (V : DiscreteVectorField C) (x y : FacePoset C) : Prop :=
  ∃ p : CellPair C, p ∉ V ∧ p.face = x ∧ p.coface = y

private def FormanRel (V : DiscreteVectorField C) (x y : FacePoset C) : Prop :=
  FormanRel₀ V x y ∨ FormanRel₁ V x y

private lemma formanRel0_dim {V : DiscreteVectorField C} {x y : FacePoset C}
    (h : FormanRel₀ V x y) : x.dim = y.dim + 1 := by obtain ⟨p, _, rfl, rfl⟩ := h; exact p.dim_eq

private lemma formanRel1_dim {V : DiscreteVectorField C} {x y : FacePoset C}
    (h : FormanRel₁ V x y) : y.dim = x.dim + 1 := by obtain ⟨p, _, rfl, rfl⟩ := h; exact p.dim_eq

private lemma not_formanRel0_formanRel0 {V : DiscreteVectorField C} {x y z : FacePoset C}
    (h1 : FormanRel₀ V x y) (h2 : FormanRel₀ V y z) : False := by
  obtain ⟨p, hp, rfl, rfl⟩ := h1; obtain ⟨q, hq, _, hqco⟩ := h2
  exact V.disjoint_face_coface p hp q hq hqco.symm

private lemma vStep_of_formanRel1_formanRel0 {V : DiscreteVectorField C} {x y z : FacePoset C}
    (h1 : FormanRel₁ V x y) (h2 : FormanRel₀ V y z) : V.VStep z x := by
  obtain ⟨q, hqV, rfl, rfl⟩ := h1; obtain ⟨p, hpV, hpface, hpco⟩ := h2
  refine ⟨p, hpV, hpface, hpco ▸ q.face_le, hpco ▸ q.dim_eq, fun hxz ↦ hqV ?_⟩
  exact (CellPair.ext (hxz.trans hpface.symm) hpco.symm) ▸ hpV

private lemma card_formanRel_partition (V : DiscreteVectorField C)
    {k : ℕ} (u : ℕ → FacePoset C) (hu_per : ∀ t, u (t + k) = u t)
    (hu_rel : ∀ t, FormanRel V (u t) (u (t + 1))) (S₀ S₁ : Finset ℕ)
    (hS₀ : ∀ t, t ∈ S₀ ↔ t < k ∧ FormanRel₀ V (u t) (u (t + 1)))
    (hS₁ : ∀ t, t ∈ S₁ ↔ t < k ∧ FormanRel₁ V (u t) (u (t + 1))) :
    S₀.card = S₁.card ∧ S₀.card + S₁.card = k := by
  classical
  have hnot_both : ∀ t, ¬ (FormanRel₀ V (u t) (u (t + 1)) ∧ FormanRel₁ V (u t) (u (t + 1))) :=
    fun t ⟨h0, h1⟩ ↦ by have hd0 := formanRel0_dim h0; have hd1 := formanRel1_dim h1; omega
  have hdisj : Disjoint S₀ S₁ := Finset.disjoint_left.mpr fun t ht0 ht1 ↦
    hnot_both t ⟨((hS₀ t).mp ht0).2, ((hS₁ t).mp ht1).2⟩
  have hunion : S₀ ∪ S₁ = Finset.range k := by
    ext t; simp only [Finset.mem_union, hS₀, hS₁, Finset.mem_range]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun ht ↦ (hu_rel t).imp (fun h ↦ ⟨ht, h⟩) (fun h ↦ ⟨ht, h⟩)⟩
  have hsum_card : S₀.card + S₁.card = k := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
  have hsum_dim : ∑ t ∈ Finset.range k, (((u (t + 1)).dim : ℤ) - ((u t).dim : ℤ)) = 0 := by
    rw [Finset.sum_range_sub (fun t ↦ ((u t).dim : ℤ)),
      show u k = u 0 by simpa using hu_per 0, sub_self]
  have hterm : ∀ t ∈ Finset.range k, (((u (t + 1)).dim : ℤ) - ((u t).dim : ℤ)) =
      (if t ∈ S₁ then (1 : ℤ) else 0) - (if t ∈ S₀ then (1 : ℤ) else 0) := by
    intro t ht; rw [Finset.mem_range] at ht; rcases hu_rel t with h0 | h1
    · have hp0 : t ∈ S₀ := (hS₀ t).mpr ⟨ht, h0⟩
      have hn1 : t ∉ S₁ := fun h1 ↦ hnot_both t ⟨h0, ((hS₁ t).mp h1).2⟩
      have hd0 : ((u t).dim : ℤ) = ((u (t + 1)).dim : ℤ) + 1 :=
        Int.ofNat_inj.mpr (formanRel0_dim h0)
      simp [hp0, hn1]; omega
    · have hp1 : t ∈ S₁ := (hS₁ t).mpr ⟨ht, h1⟩
      have hn0 : t ∉ S₀ := fun h0 ↦ hnot_both t ⟨((hS₀ t).mp h0).2, h1⟩
      have hd1 : ((u (t + 1)).dim : ℤ) = ((u t).dim : ℤ) + 1 :=
        Int.ofNat_inj.mpr (formanRel1_dim h1)
      simp [hn0, hp1]; omega
  have hsum_eq : ∑ t ∈ Finset.range k, (((u (t + 1)).dim : ℤ) - ((u t).dim : ℤ)) =
      (S₁.card : ℤ) - (S₀.card : ℤ) := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    simp only [Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (fun t ht ↦ Finset.mem_range.mpr ((hS₀ t).mp ht).1),
      Finset.inter_eq_right.mpr (fun t ht ↦ Finset.mem_range.mpr ((hS₁ t).mp ht).1)]
  exact ⟨by omega, hsum_card⟩

private lemma formanRel0_succ_of_formanRel1 (V : DiscreteVectorField C)
    {k : ℕ} (hk : 0 < k) (w : ℕ → FacePoset C)
    (hw_per : ∀ i, w (i + k) = w i) (hw_rel : ∀ i, FormanRel V (w i) (w (i + 1)))
    (j : ℕ) (hj1 : FormanRel₁ V (w j) (w (j + 1))) :
    FormanRel₀ V (w (j + 1)) (w (j + 2)) := by
  classical
  by_contra hnot0
  have hj2 : FormanRel₁ V (w (j + 1)) (w (j + 2)) := (hw_rel (j + 1)).resolve_left hnot0
  let u : ℕ → FacePoset C := fun t ↦ w (j + 1 + t)
  have hu_per : ∀ t, u (t + k) = u t := fun t ↦ by
    dsimp only [u]; rw [show j + 1 + (t + k) = (j + 1 + t) + k by omega]; exact hw_per (j + 1 + t)
  have hu_rel : ∀ t, FormanRel V (u t) (u (t + 1)) := fun t ↦ by
    dsimp only [u]; rw [show j + 1 + (t + 1) = (j + 1 + t) + 1 by omega]; exact hw_rel (j + 1 + t)
  let S₀ := (Finset.range k).filter fun t ↦ FormanRel₀ V (u t) (u (t + 1))
  let S₁ := (Finset.range k).filter fun t ↦ FormanRel₁ V (u t) (u (t + 1))
  obtain ⟨hcard_eq, hsum_card⟩ := card_formanRel_partition V u hu_per hu_rel S₀ S₁
    (fun t ↦ by simp [S₀]) (fun t ↦ by simp [S₁])
  have h0_not : 0 ∉ S₀ := fun h0 ↦ by
    have hd0 := formanRel0_dim (Finset.mem_filter.mp h0).2; rw [zero_add] at hd0
    have hj2' : FormanRel₁ V (u 0) (u 1) := by
      dsimp only [u]; rw [add_zero, show j + 1 + 1 = j + 2 by omega]; exact hj2
    have hd1 := formanRel1_dim hj2'; omega
  have hk1_not : k - 1 ∉ S₀ := fun hk1 ↦ by
    have hd0 := formanRel0_dim (Finset.mem_filter.mp hk1).2; have hd1 := formanRel1_dim hj1
    have huk1 : (u (k - 1)).dim = (w j).dim := by
      dsimp only [u]; rw [show j + 1 + (k - 1) = j + k by omega, hw_per]
    have huk : (u (k - 1 + 1)).dim = (w (j + 1)).dim := by
      dsimp only [u]; rw [show j + 1 + (k - 1 + 1) = (j + 1) + k by omega, hw_per]
    rw [huk1, huk, hd1] at hd0; omega
  have hS₀_sub : S₀ ⊆ Finset.Ico 1 k := fun t ht ↦ Finset.mem_Ico.mpr
    ⟨Nat.pos_of_ne_zero fun h ↦ h0_not (h ▸ ht), Finset.mem_range.mp (Finset.mem_filter.mp ht).1⟩
  have hinj : S₀.card ≤ (Finset.Ico 1 k \ S₀).card := by
    refine Finset.card_le_card_of_injOn (fun t ↦ t + 1)
      (fun t ht ↦ ?_) (fun _ _ _ _ h ↦ Nat.succ.inj h)
    rw [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_Ico]; dsimp only
    have htr : t < k := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
    have htk1 : t ≠ k - 1 := fun h ↦ hk1_not (h ▸ ht)
    refine ⟨⟨by omega, by omega⟩, fun ht1 ↦
      not_formanRel0_formanRel0 (Finset.mem_filter.mp ht).2 (Finset.mem_filter.mp ht1).2⟩
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS₀_sub, Nat.card_Ico] at hinj; omega

private lemma irrefl_transGen_formanRel (V : DiscreteVectorField C) (hacyc : V.IsAcyclic) :
    ∀ x : FacePoset C, ¬ Relation.TransGen (FormanRel V) x x := by
  classical
  intro x hx; obtain ⟨k, hk, w, hw_per, hw_rel⟩ := exists_periodic_of_transGen_self hx
  let S₀ := (Finset.range k).filter fun t ↦ FormanRel₀ V (w t) (w (t + 1))
  let S₁ := (Finset.range k).filter fun t ↦ FormanRel₁ V (w t) (w (t + 1))
  obtain ⟨hcard_eq, hsum_card⟩ := card_formanRel_partition V w hw_per hw_rel S₀ S₁
    (fun t ↦ by simp [S₀]) (fun t ↦ by simp [S₁])
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by omega : 0 < S₁.card)
  have hj₀1 : FormanRel₁ V (w j₀) (w (j₀ + 1)) := (Finset.mem_filter.mp hj₀).2
  have hwalk : ∀ m : ℕ, FormanRel₁ V (w (j₀ + 2 * m)) (w (j₀ + 2 * m + 1)) ∧
      (0 < m → Relation.TransGen V.VStep (w (j₀ + 2 * m)) (w j₀)) := by
    intro m; induction m with
    | zero => exact ⟨by simpa using hj₀1, fun h ↦ by omega⟩
    | succ m ih =>
      obtain ⟨hm1, hm_path⟩ := ih
      have hm0 : FormanRel₀ V (w (j₀ + 2 * m + 1)) (w (j₀ + 2 * (m + 1))) := by
        rw [show j₀ + 2 * (m + 1) = j₀ + 2 * m + 2 by omega]
        exact formanRel0_succ_of_formanRel1 V hk w hw_per hw_rel (j₀ + 2 * m) hm1
      have hstep : V.VStep (w (j₀ + 2 * (m + 1))) (w (j₀ + 2 * m)) :=
        vStep_of_formanRel1_formanRel0 hm1 hm0
      refine ⟨(hw_rel (j₀ + 2 * (m + 1))).resolve_left (not_formanRel0_formanRel0 hm0), fun _ ↦ ?_⟩
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · simpa using Relation.TransGen.single hstep
      · exact Relation.TransGen.head hstep (hm_path hmpos)
  have hloop : Relation.TransGen V.VStep (w (j₀ + 2 * k)) (w j₀) := (hwalk k).2 hk
  rw [show j₀ + 2 * k = (j₀ + k) + k by omega, hw_per, hw_per] at hloop
  exact (isAcyclic_iff_irrefl_transGen V).mp hacyc (w j₀) hloop

/-- **Forman's Acyclicity Theorem**: on a finite Hausdorff regular CW complex `C`, a discrete
vector field `V` is the gradient vector field of a discrete Morse function iff `V` is acyclic. -/
theorem isDiscreteGradientField_iff_isAcyclic [T2Space X] [CWComplex.IsRegular C]
    [CWComplex.Finite C] (V : DiscreteVectorField C) :
    IsDiscreteGradientField (V : Set (CellPair C)) ↔ V.IsAcyclic := by
  classical
  constructor
  · rintro ⟨f, hfV⟩; rw [isAcyclic_iff_irrefl_transGen]
    have hstep_lt : ∀ σ σ' : FacePoset C, V.VStep σ σ' → f σ' < f σ := by
      intro σ σ' ⟨p, hpV, hpface, hle', hdim', hne⟩
      have hpf : p ∈ f.vectorField := by rw [← SetLike.mem_coe, hfV]; exact hpV
      rw [DiscreteMorseFunction.mem_vectorField_iff, hpface] at hpf
      have hlt : f σ' < f p.coface := by
        by_contra hle; push Not at hle
        exact hne (f.lower_subsingleton p.coface ⟨hle', hdim', hle⟩
          ⟨hpface ▸ p.face_le, hpface ▸ p.dim_eq, hpf⟩)
      exact hlt.trans_le hpf
    have hpath_lt : ∀ σ σ' : FacePoset C, Relation.TransGen V.VStep σ σ' → f σ' < f σ := by
      intro σ σ' h; induction h with
      | single hs => exact hstep_lt _ _ hs | tail _ hs ih => exact (hstep_lt _ _ hs).trans ih
    exact fun σ hloop ↦ lt_irrefl (f σ) (hpath_lt σ σ hloop)
  · intro hacyc; have hirrefl := irrefl_transGen_formanRel V hacyc
    have _ : _root_.Finite (Σ n, RelCWComplex.cell C n) := RelCWComplex.finite_cells_of_finite
    have _ : _root_.Finite (FacePoset C) := Finite.of_equiv _ RelCWComplex.FacePoset.toSigma.symm
    let _ : Fintype (FacePoset C) := Fintype.ofFinite (FacePoset C)
    let lowerCount : FacePoset C → ℕ := fun x ↦
      (Finset.univ.filter fun y : FacePoset C ↦ Relation.TransGen (FormanRel V) y x).card
    have lowerCount_lt : ∀ {x y : FacePoset C}, FormanRel V x y → lowerCount x < lowerCount y := by
      intro x y hxy; refine Finset.card_lt_card
        ((Finset.ssubset_iff_of_subset fun z hz ↦ ?_).mpr ⟨x, ?_, ?_⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        exact Relation.TransGen.tail hz hxy
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Relation.TransGen.single hxy
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hirrefl x
    have hiff : ∀ p : CellPair C, (lowerCount p.coface : ℝ) ≤ (lowerCount p.face : ℝ) ↔ p ∈ V := by
      intro p; by_cases hp : p ∈ V
      · simp only [hp, iff_true, Nat.cast_le]; exact (lowerCount_lt (Or.inl ⟨p, hp, rfl, rfl⟩)).le
      · simp only [hp, iff_false, not_le, Nat.cast_lt]
        exact lowerCount_lt (Or.inr ⟨p, hp, rfl, rfl⟩)
    refine ⟨{
      toFun := fun x ↦ (lowerCount x : ℝ)
      upper_subsingleton := fun σ τ₁ hτ₁ τ₂ hτ₂ ↦ congrArg CellPair.coface
        (V.face_inj ⟨σ, τ₁, hτ₁.1, hτ₁.2.1⟩ ((hiff _).mp hτ₁.2.2)
          ⟨σ, τ₂, hτ₂.1, hτ₂.2.1⟩ ((hiff _).mp hτ₂.2.2) rfl)
      lower_subsingleton := fun σ ν₁ hν₁ ν₂ hν₂ ↦ congrArg CellPair.face
        (V.coface_inj ⟨ν₁, σ, hν₁.1, hν₁.2.1⟩ ((hiff _).mp hν₁.2.2)
          ⟨ν₂, σ, hν₂.1, hν₂.2.1⟩ ((hiff _).mp hν₂.2.2) rfl) }, ?_⟩
    ext p; simp only [SetLike.mem_coe, DiscreteMorseFunction.mem_vectorField_iff]; exact hiff p

end DiscreteVectorField
end DiscreteMorseTheory

/-! ### 4. Domain-Authentic `[Nontrivial]` Witnesses -/

section Witnesses

private def singletonVectorField {X : Type*} [TopologicalSpace X] {C : Set X} [CWComplex C]
    (p₀ : CellPair C) : DiscreteVectorField C where
  pairs := {p₀}
  face_inj a ha b hb _ := (ha : a = p₀).trans (hb : b = p₀).symm
  coface_inj a ha b hb _ := (ha : a = p₀).trans (hb : b = p₀).symm
  disjoint_face_coface a ha b hb h := by
    have hdim : p₀.face.dim + 1 = p₀.coface.dim := p₀.dim_eq.symm
    have ha' : a = p₀ := ha; have hb' : b = p₀ := hb
    rw [ha', hb'] at h
    exact absurd (congrArg RelCWComplex.FacePoset.dim h) (by omega)

private lemma isAcyclic_singleton {X : Type*} [TopologicalSpace X] {C : Set X} [CWComplex C]
    (p₀ : CellPair C) : (singletonVectorField p₀).IsAcyclic := by
  rw [DiscreteVectorField.isAcyclic_iff_irrefl_transGen]
  have hstep : ∀ σ σ' : FacePoset C,
      (singletonVectorField p₀).VStep σ σ' → σ = p₀.face ∧ σ' ≠ p₀.face := by
    rintro σ σ' ⟨q, hq, rfl, _, _, hne⟩
    have hq' : q = p₀ := hq; subst hq'
    exact ⟨rfl, hne⟩
  intro σ hloop; cases hloop with
  | single h => exact (hstep _ _ h).2 (hstep _ _ h).1
  | tail h1 h2 =>
    have hb := (hstep _ _ h2).1
    cases h1 with
    | single h3 => exact (hstep _ _ h3).2 hb
    | tail _ h3 => exact (hstep _ _ h3).2 hb

private lemma unitInterval_dim_le_one (instCW : CWComplex (Icc (0 : ℝ) 1))
    (τ : FacePoset (Icc (0 : ℝ) 1)) : τ.dim ≤ 1 := by
  by_contra hgt; have hle := isOpen_ball.isOpenEmbedding_subtypeVal.finrank_le_of_isEmbedding
    (IsEmbedding.subtypeVal.comp (CWComplex.openCellHomeomorphEuclidean
      (C := Icc (0 : ℝ) 1) τ.dim τ.index).isEmbedding)
  rw [finrank_euclideanSpace_fin, Module.finrank_self] at hle; omega

private lemma unitInterval_endpoint_dim_zero (instCW : CWComplex (Icc (0 : ℝ) 1)) :
    ∀ x ∈ Icc (0 : ℝ) 1, (x = 0 ∨ x = 1) →
      ∃ v : FacePoset (Icc (0 : ℝ) 1), v.dim = 0 ∧ x ∈ v.openCell := by
  classical
  intro x hx hend
  obtain ⟨n, i, hxi⟩ := mem_iUnion₂.mp (by rw [CWComplex.iUnion_openCell_eq_complex]; exact hx :
    x ∈ ⋃ (n : ℕ) (i : RelCWComplex.cell (Icc (0 : ℝ) 1) n),
      RelCWComplex.openCell (C := Icc (0 : ℝ) 1) n i)
  have hn1 : n ≤ 1 := unitInterval_dim_le_one instCW ⟨n, i⟩
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · obtain rfl : n = 0 := Nat.lt_one_iff.mp hn0
    exact ⟨⟨0, i⟩, rfl, by rw [RelCWComplex.FacePoset.openCell_def]; exact hxi⟩
  · exfalso; let φ := CWComplex.openCellHomeomorphEuclidean (C := Icc (0 : ℝ) 1) 1 i
    let E := EuclideanSpace ℝ (Fin 1); let gW : ball (0 : E) 1 → ℝ := fun z ↦ (φ z : ℝ)
    let g : E → ℝ := fun z ↦ if hz : z ∈ ball (0 : E) 1 then gW ⟨z, hz⟩ else 0
    have himg : IsOpen (g '' ball (0 : E) 1) := isOpen_ball.image_of_continuousOn_of_injOn
      (E := E) (F := ℝ) (by
        rw [continuousOn_iff_continuous_domRestrict,
          show (ball (0 : E) 1).domRestrict g = gW from funext fun z ↦ dite_eq_left z.property]
        exact continuous_subtypeVal.comp φ.continuous)
      (fun z₁ hz₁ z₂ hz₂ heq ↦ by
        dsimp only [g] at heq; rw [dite_eq_left hz₁, dite_eq_left hz₂] at heq
        exact congrArg Subtype.val (φ.injective (Subtype.ext heq))) (by simp [E])
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp himg x ⟨(φ.symm ⟨x, hxi⟩).val,
      (φ.symm ⟨x, hxi⟩).property, by
      have hcoe : (⟨(φ.symm ⟨x, hxi⟩).val, (φ.symm ⟨x, hxi⟩).property⟩ : ball (0 : E) 1) =
          φ.symm ⟨x, hxi⟩ := Subtype.coe_eta _ _
      dsimp only [g, gW]; rw [dite_eq_left (φ.symm ⟨x, hxi⟩).property, hcoe, φ.apply_symm_apply]⟩
    have hsub : g '' ball (0 : E) 1 ⊆ Icc (0 : ℝ) 1 := by
      rintro _ ⟨z, hz, rfl⟩; dsimp only [g]; rw [dite_eq_left hz]
      exact RelCWComplex.openCell_subset_complex 1 i (φ ⟨z, hz⟩).property
    rcases hend with rfl | rfl
    · have hmem0 : -(r / 2) ∈ ball (0 : ℝ) r := by
        rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hr_pos)]; linarith
      have h0 : (0 : ℝ) ≤ -(r / 2) := (hsub (hr_sub hmem0)).1
      linarith
    · have hmem1 : 1 + r / 2 ∈ ball (1 : ℝ) r := by
        rw [mem_ball_iff_norm, show (1 + r / 2 : ℝ) - 1 = r / 2 by ring, Real.norm_eq_abs,
          abs_of_pos (half_pos hr_pos)]; linarith
      have h1 : 1 + r / 2 ≤ (1 : ℝ) := (hsub (hr_sub hmem1)).2
      linarith
  · omega

private lemma unitInterval_exists_edge_of_v0 (instCW : CWComplex (Icc (0 : ℝ) 1))
    (instReg : CWComplex.IsRegular (Icc (0 : ℝ) 1)) (instFin : CWComplex.Finite (Icc (0 : ℝ) 1))
    (v₀ : FacePoset (Icc (0 : ℝ) 1)) (hv₀dim : v₀.dim = 0) (hx₀ : (0 : ℝ) ∈ v₀.openCell) :
    ∃ e : FacePoset (Icc (0 : ℝ) 1), e.dim = 1 ∧ v₀ ≤ e := by
  by_contra hno; push Not at hno
  have hno_gt : ∀ τ : FacePoset (Icc (0 : ℝ) 1), τ ≠ v₀ → (0 : ℝ) ∉ τ.closedCell := by
    intro τ hne h0τ; have hv₀τ : v₀ ≤ τ :=
      (hasCellClosureProperty_iff_facePoset (Icc (0 : ℝ) 1)).mp inferInstance v₀ τ ⟨0, hx₀, h0τ⟩
    have h0lt : 0 < τ.dim :=
      hv₀dim ▸ RelCWComplex.FacePoset.dim_lt_of_lt (lt_of_le_of_ne hv₀τ hne.symm)
    exact hno τ (by have := unitInterval_dim_le_one instCW τ; omega) hv₀τ
  have hfin : (univ : Set (FacePoset (Icc (0 : ℝ) 1))).Finite := by
    have _ : _root_.Finite (Σ n, RelCWComplex.cell (Icc (0 : ℝ) 1) n) :=
      RelCWComplex.finite_cells_of_finite
    have _ : _root_.Finite (FacePoset (Icc (0 : ℝ) 1)) :=
      Finite.of_equiv _ RelCWComplex.FacePoset.toSigma.symm
    exact finite_univ
  let K : Set ℝ := ⋃ τ ∈ ({v₀}ᶜ : Set (FacePoset (Icc (0 : ℝ) 1))), τ.closedCell
  have hK_closed : IsClosed K := (hfin.subset (subset_univ _)).isClosed_biUnion fun τ _ ↦ by
    rw [RelCWComplex.FacePoset.closedCell_def]; exact RelCWComplex.isClosed_closedCell
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hK_closed.isOpen_compl 0 fun h ↦ by
    obtain ⟨τ, hτ, h0τ⟩ := mem_iUnion₂.mp h; exact hno_gt τ hτ h0τ
  let t : ℝ := min (1 / 2) (r / 2); have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hr_pos)
  obtain ⟨m, j, htmj⟩ := mem_iUnion₂.mp (by rw [CWComplex.union]; exact ⟨ht_pos.le,
    (min_le_left _ _).trans (by norm_num)⟩ : t ∈ ⋃ (n : ℕ)
      (i : RelCWComplex.cell (Icc (0 : ℝ) 1) n), RelCWComplex.closedCell (C := Icc (0 : ℝ) 1) n i)
  let τ : FacePoset (Icc (0 : ℝ) 1) := ⟨m, j⟩
  have htmj' : t ∈ τ.closedCell := by rw [RelCWComplex.FacePoset.closedCell_def]; exact htmj
  by_cases hτv₀ : τ = v₀
  · have htv₀ : t ∈ v₀.closedCell := hτv₀ ▸ htmj'
    rcases v₀ with ⟨d0, idx0⟩; dsimp only at hv₀dim; subst hv₀dim
    rw [RelCWComplex.FacePoset.closedCell_def, RelCWComplex.closedCell_zero_eq_singleton] at htv₀
    rw [RelCWComplex.FacePoset.openCell_def, RelCWComplex.openCell_zero_eq_singleton] at hx₀
    have ht0 : t = 0 := htv₀.trans hx₀.symm; linarith
  · have ht_ball : t ∈ ball (0 : ℝ) r := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos ht_pos]
      exact (min_le_right _ _).trans_lt (by linarith)
    exact hr_sub ht_ball (mem_iUnion₂.mpr ⟨τ, hτv₀, htmj'⟩)

/-- **Positive `[Nontrivial]` witness on `[0, 1]` (`unitIntervalCWComplex`)**. -/
theorem unitInterval_neighborhood_and_gradient_witness :
    let _ : CWComplex (Icc (0 : ℝ) 1) := unitIntervalCWComplex
    let _ : CWComplex.IsRegular (Icc (0 : ℝ) 1) := isRegular_unitInterval.2.1
    Nontrivial (Icc (0 : ℝ) 1) ∧
      ∃ (v₀ v₁ e : FacePoset (Icc (0 : ℝ) 1)) (p₀ : CellPair (Icc (0 : ℝ) 1))
        (V₀ : DiscreteVectorField (Icc (0 : ℝ) 1)),
        v₀.dim = 0 ∧ v₁.dim = 0 ∧ e.dim = 1 ∧ ¬ v₀.Adjacent v₁ ∧
          (∃ h0 : (closedCellSubcomplex v₀).MemCell v₀, v₀ ∈ (closedCellSubcomplex v₀).kBorder 1 ∧
            (closedCellSubcomplex v₀).intrinsicNbhd
              ((closedCellSubcomplex v₀).toSubcomplexFace v₀ h0) 1 < v₀.nbhd 1) ∧
          p₀.face = v₀ ∧ p₀.coface = e ∧ (V₀ : Set (CellPair (Icc (0 : ℝ) 1))) = {p₀} ∧
          V₀.IsAcyclic ∧ IsDiscreteGradientField (V₀ : Set (CellPair (Icc (0 : ℝ) 1))) := by
  dsimp only; let instCW : CWComplex (Icc (0 : ℝ) 1) := unitIntervalCWComplex
  let instReg : CWComplex.IsRegular (Icc (0 : ℝ) 1) := isRegular_unitInterval.2.1
  let instFin : CWComplex.Finite (Icc (0 : ℝ) 1) :=
    (CWComplex.isCompact_iff_finite (C := Icc (0 : ℝ) 1)).mp isCompact_Icc
  obtain ⟨v₀, hv₀dim, hv₀open⟩ :=
    unitInterval_endpoint_dim_zero instCW 0 ⟨le_rfl, zero_le_one⟩ (Or.inl rfl)
  obtain ⟨v₁, hv₁dim, hv₁open⟩ :=
    unitInterval_endpoint_dim_zero instCW 1 ⟨zero_le_one, le_rfl⟩ (Or.inr rfl)
  have hnot_adj : ¬ v₀.Adjacent v₁ := by
    rcases v₀ with ⟨d0, i0⟩; rcases v₁ with ⟨d1, i1⟩
    dsimp only at hv₀dim hv₁dim; subst hv₀dim hv₁dim
    rw [FacePoset.adjacent_def, RelCWComplex.FacePoset.closedCell_def,
      RelCWComplex.FacePoset.closedCell_def, RelCWComplex.closedCell_zero_eq_singleton,
      RelCWComplex.closedCell_zero_eq_singleton]
    rw [RelCWComplex.FacePoset.openCell_def,
      RelCWComplex.openCell_zero_eq_singleton] at hv₀open hv₁open
    rintro ⟨x, hx0, hx1⟩
    exact zero_ne_one ((hx0.trans hv₀open.symm).symm.trans (hx1.trans hv₁open.symm))
  obtain ⟨e, hedim, hv₀e⟩ := unitInterval_exists_edge_of_v0 instCW instReg instFin v₀ hv₀dim hv₀open
  let L : Subcomplex (Icc (0 : ℝ) 1) := closedCellSubcomplex v₀
  have h0L : L.MemCell v₀ := (closedCellSubcomplex_memCell_iff v₀ v₀).mpr le_rfl
  have he_nbhd1 : (v₀.nbhd 1).MemCell e := (FacePoset.memCell_faceNbhd_succ_iff v₀ 0 e).mpr
    ⟨v₀, e, (FacePoset.memCell_faceNbhd_zero_iff v₀ v₀).mpr le_rfl, hv₀e, le_rfl⟩
  have he_not_L : ¬ L.MemCell e := by
    rw [closedCellSubcomplex_memCell_iff]; intro hev₀
    have := RelCWComplex.FacePoset.dim_le_of_le hev₀; omega
  let p₀ : CellPair (Icc (0 : ℝ) 1) := ⟨v₀, e, hv₀e, by omega⟩
  have hacyc : (singletonVectorField p₀).IsAcyclic := isAcyclic_singleton p₀
  exact ⟨isRegular_unitInterval.1, v₀, v₁, e, p₀, singletonVectorField p₀, hv₀dim, hv₁dim,
    hedim, hnot_adj, ⟨h0L, ⟨h0L, fun hle ↦ he_not_L (he_nbhd1.mono hle)⟩, by
      have hle := L.intrinsicNbhd_le_nbhd (L.toSubcomplexFace v₀ h0L) 1
      rw [Subcomplex.facePosetEmbedding_toSubcomplexFace] at hle
      exact lt_of_le_of_ne hle fun heq ↦
        he_not_L ((heq ▸ he_nbhd1).mono (L.intrinsicNbhd_le_self _ 1))⟩,
    rfl, rfl, rfl, hacyc, (DiscreteVectorField.isDiscreteGradientField_iff_isAcyclic _).mpr hacyc⟩

/-- **Non-regular `[Nontrivial]` witness on `S¹` (`TauCeti.sphereCWComplex`)**. -/
theorem unitCircle_neighborhood_and_vectorField_witness :
    let h2 : Fintype.card (Fin 2) = 1 + 1 := rfl
    let S1 : Set (EuclideanSpace ℝ (Fin 2)) := Metric.sphere 0 1
    let _ : CWComplex S1 := TauCeti.sphereCWComplex h2
    let _ : HasCellClosureProperty S1 :=
      (hasCellClosureProperty_sphereCWComplex_not_isRegular 0).2.1
    Nontrivial S1 ∧ ¬ CWComplex.IsRegular S1 ∧
      ∃ (v₀ e : FacePoset S1) (p : CellPair S1) (V : DiscreteVectorField S1)
        (f : DiscreteMorseFunction S1),
        v₀.dim = 0 ∧ e.dim = 1 ∧ v₀.Adjacent e ∧ v₀.nbhd 1 = ⊤ ∧
          p.face = v₀ ∧ p.coface = e ∧ (V : Set (CellPair S1)) = {p} ∧
          V.IsAcyclic ∧ f.criticalCells = ∅ := by
  intro h2 S1; dsimp only
  let _ : CWComplex S1 := TauCeti.sphereCWComplex h2
  let _ : HasCellClosureProperty S1 :=
    (hasCellClosureProperty_sphereCWComplex_not_isRegular 0).2.1
  have _ : _root_.Finite (RelCWComplex.cell S1 0) :=
    (TauCeti.finite_sphereCWComplex h2).finite_cell 0
  have _ : _root_.Finite (RelCWComplex.cell S1 1) :=
    (TauCeti.finite_sphereCWComplex h2).finite_cell 1
  have _ : Subsingleton (RelCWComplex.cell S1 0) :=
    (Nat.card_eq_one_iff_unique.mp (by simpa using TauCeti.nat_card_cell_sphereCWComplex h2 0)).1
  have _ : Subsingleton (RelCWComplex.cell S1 1) :=
    (Nat.card_eq_one_iff_unique.mp (by simpa using TauCeti.nat_card_cell_sphereCWComplex h2 1)).1
  have hc₀_card : Nat.card (RelCWComplex.cell S1 0) = 1 :=
    by simpa using TauCeti.nat_card_cell_sphereCWComplex h2 0
  have hc₁_card : Nat.card (RelCWComplex.cell S1 1) = 1 :=
    by simpa using TauCeti.nat_card_cell_sphereCWComplex h2 1
  obtain ⟨c₀⟩ : Nonempty (RelCWComplex.cell S1 0) :=
    (Nat.card_pos_iff.mp (by omega)).1
  obtain ⟨c₁⟩ : Nonempty (RelCWComplex.cell S1 1) :=
    (Nat.card_pos_iff.mp (by omega)).1
  let v₀ : FacePoset S1 := ⟨0, c₀⟩; let e : FacePoset S1 := ⟨1, c₁⟩
  have hdim_cases : ∀ σ : FacePoset S1, σ = v₀ ∨ σ = e := by
    rintro ⟨d, idx⟩
    have hd : d = 0 ∨ d = 1 := by
      by_contra hne; push Not at hne
      have _ : _root_.Finite (RelCWComplex.cell S1 d) :=
        (TauCeti.finite_sphereCWComplex h2).finite_cell d
      exact (Nat.card_pos_iff.mpr ⟨⟨idx⟩, inferInstance⟩).ne'
        (by simpa [hne.1, hne.2] using TauCeti.nat_card_cell_sphereCWComplex h2 d)
    rcases hd with rfl | rfl
    · exact Or.inl (congrArg (RelCWComplex.FacePoset.mk 0) (Subsingleton.elim idx c₀))
    · exact Or.inr (congrArg (RelCWComplex.FacePoset.mk 1) (Subsingleton.elim idx c₁))
  have hv₀_le_e : v₀ ≤ e := by
    rw [RelCWComplex.FacePoset.le_iff, RelCWComplex.FacePoset.closedCell_def,
      RelCWComplex.FacePoset.closedCell_def]
    have hsk : (RelCWComplex.skeletonLT S1 ((1 : ℕ) : ℕ∞) : Set (EuclideanSpace ℝ (Fin 2))) =
        {TauCeti.spherePole h2} :=
      TauCeti.skeletonLT_sphereCWComplex h2 (by exact_mod_cast Nat.zero_lt_one) le_rfl
    have hpt : RelCWComplex.map (C := S1) 0 c₀ ![] = TauCeti.spherePole h2 := by
      rw [← mem_singleton_iff, ← hsk]
      refine CWComplex.mem_skeletonLT_iff.mpr ⟨0, by exact_mod_cast Nat.zero_lt_one, c₀, ?_⟩
      rw [Subsingleton.elim (![] : Fin 0 → ℝ) 0]; exact RelCWComplex.map_zero_mem_openCell 0 c₀
    obtain ⟨y, hyF⟩ := RelCWComplex.nonempty_cellFrontier (C := S1) one_ne_zero c₁
    have hy_sk : y = TauCeti.spherePole h2 := by
      rw [← mem_singleton_iff, ← hsk]; exact RelCWComplex.cellFrontier_subset_skeletonLT 1 c₁ hyF
    rw [RelCWComplex.closedCell_zero_eq_singleton, singleton_subset_iff, hpt, ← hy_sk]
    exact RelCWComplex.cellFrontier_subset_closedCell 1 c₁ hyF
  let p : CellPair S1 := ⟨v₀, e, hv₀_le_e, rfl⟩
  let f : DiscreteMorseFunction S1 :=
    { toFun := fun σ ↦ if σ.dim = 0 then 1 else 0
      upper_subsingleton := fun σ τ₁ h₁ τ₂ h₂ ↦ by
        have hd := h₁.2.1.trans h₂.2.1.symm
        rcases hdim_cases τ₁ with rfl | rfl <;> rcases hdim_cases τ₂ with rfl | rfl <;>
          first | rfl | (dsimp only [v₀, e] at hd; omega)
      lower_subsingleton := fun σ ν₁ h₁ ν₂ h₂ ↦ by
        have hd := h₁.2.1.symm.trans h₂.2.1
        rcases hdim_cases ν₁ with rfl | rfl <;> rcases hdim_cases ν₂ with rfl | rfl <;>
          first | rfl | (dsimp only [v₀, e] at hd; omega) }
  have hnbhd_top : v₀.nbhd 1 = ⊤ := le_antisymm le_top (Subcomplex.le_iff_memCell.mpr fun σ _ ↦ by
    rcases hdim_cases σ with rfl | rfl
    · exact (FacePoset.memCell_faceNbhd_succ_iff v₀ 0 v₀).mpr
        ⟨v₀, e, (FacePoset.memCell_faceNbhd_zero_iff v₀ v₀).mpr le_rfl, hv₀_le_e, hv₀_le_e⟩
    · exact (FacePoset.memCell_faceNbhd_succ_iff v₀ 0 e).mpr
        ⟨v₀, e, (FacePoset.memCell_faceNbhd_zero_iff v₀ v₀).mpr le_rfl, hv₀_le_e, le_rfl⟩)
  exact ⟨(hasCellClosureProperty_sphereCWComplex_not_isRegular 0).1,
    not_isRegular_unitCircle_sphereCWComplex.2, v₀, e, p, singletonVectorField p, f, rfl, rfl,
    FacePoset.adjacent_of_le hv₀_le_e, hnbhd_top, rfl, rfl, rfl, isAcyclic_singleton p, by
      ext σ
      simp only [DiscreteMorseFunction.mem_criticalCells_iff, mem_empty_iff_false,
        iff_false, not_and]
      rcases hdim_cases σ with rfl | rfl
      · intro hup _; have hlt := hup e hv₀_le_e rfl; dsimp only [f, v₀, e] at hlt; norm_num at hlt
      · intro _ hlo; have hlt := hlo v₀ hv₀_le_e rfl; dsimp only [f, v₀, e] at hlt; norm_num at hlt⟩

end Witnesses
end CWComplex
end Topology
