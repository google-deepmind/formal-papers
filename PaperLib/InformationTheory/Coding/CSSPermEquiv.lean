module

public import PaperLib.InformationTheory.Coding.CSSCode

/-!
# Sector Minimum Distances, Duality Swap, and Permutation Equivalence for CSS Codes

This module extends `InformationTheory.CSSCode` under standard Lean axioms with sector-resolved
minimum distances, `X`/`Z` duality transposition, transpose-kernel dimension formulas, and
coordinate/check permutation equivalence:

1. **Row-orthogonality constructor and `X`/`Z` swap (`CSSCode.ofRowsOrthogonal`,
   `CSSCode.swapXZ`)**: construction from pairwise row-orthogonal check matrices, involutive
   exchange of `hX` and `hZ`, preservation of `logicalDim`, and exchange of stabilizer/check
   subspaces and nontrivial logical operator sets.
2. **Rank lower bounds and transpose-kernel dimension (`CSSCode.logicalDim_ge_of_rank_le`,
   `CSSCode.logicalDim_eq_finrank_ker_transpose`)**: logical dimension lower bounds from upper
   bounds on `hX.rank` and `hZ.rank`, and the stabilizer-redundancy identity
   `Q.logicalDim = finrank (ker hXᵀ) + finrank (ker hZᵀ)` when `|mX| + |mZ| = |ι|`.
3. **Sector minimum distances (`CSSCode.xMinDistance`, `CSSCode.zMinDistance`)**: separate `X`-
   and `Z`-logical minimum Hamming weights on `Q.nontrivialXLogicalSet` and
   `Q.nontrivialZLogicalSet`, exact decomposition
   `Q.minDistance = min Q.xMinDistance Q.zMinDistance`, attainment, positivity when
   `0 < Q.logicalDim`, vanishing when `Q.logicalDim = 0`, and lower-bound characterizations.
4. **Permutation equivalence (`CSSCode.PermEquiv`)**: check-row equivalences `eX`, `eZ` and qudit
   coordinate equivalence `eQ` intertwining `hX` and `hZ`, equivalence-relation structure,
   compatibility with `swapXZ`, subspace transport, and invariance of `logicalDim`,
   `xMinDistance`, `zMinDistance`, and `minDistance`, witnessed on `steaneCSSCode` and
   `fourTwoTwoCSSCode`.

## Main declarations

* `InformationTheory.CSSCode.ofRowsOrthogonal`, `InformationTheory.CSSCode.swapXZ`,
  `InformationTheory.CSSCode.logicalDim_swapXZ`,
  `InformationTheory.CSSCode.logicalDim_ge_of_rank_le`,
  `InformationTheory.CSSCode.logicalDim_eq_finrank_ker_transpose`.
* `InformationTheory.CSSCode.xMinDistance`, `InformationTheory.CSSCode.zMinDistance`,
  `InformationTheory.CSSCode.minDistance_eq_min`,
  `InformationTheory.CSSCode.xMinDistance_le`, `InformationTheory.CSSCode.zMinDistance_le`,
  `InformationTheory.CSSCode.exists_hammingNorm_eq_xMinDistance`,
  `InformationTheory.CSSCode.exists_hammingNorm_eq_zMinDistance`,
  `InformationTheory.CSSCode.le_xMinDistance_iff`,
  `InformationTheory.CSSCode.le_zMinDistance_iff`,
  `InformationTheory.CSSCode.xMinDistance_pos`, `InformationTheory.CSSCode.zMinDistance_pos`,
  `InformationTheory.CSSCode.xMinDistance_eq_zero_of_logicalDim_eq_zero`,
  `InformationTheory.CSSCode.zMinDistance_eq_zero_of_logicalDim_eq_zero`,
  `InformationTheory.CSSCode.minDistance_eq_zero_of_logicalDim_eq_zero`.
* `InformationTheory.CSSCode.PermEquiv`, `InformationTheory.CSSCode.PermEquiv.refl`,
  `InformationTheory.CSSCode.PermEquiv.symm`, `InformationTheory.CSSCode.PermEquiv.trans`,
  `InformationTheory.CSSCode.PermEquiv.swapXZ`,
  `InformationTheory.CSSCode.PermEquiv.logicalDim_eq`,
  `InformationTheory.CSSCode.PermEquiv.xMinDistance_eq`,
  `InformationTheory.CSSCode.PermEquiv.zMinDistance_eq`,
  `InformationTheory.CSSCode.PermEquiv.minDistance_eq`.
* `InformationTheory.xMinDistance_steaneCSSCode`,
  `InformationTheory.zMinDistance_steaneCSSCode`,
  `InformationTheory.fourTwoTwoRevCSSCode`,
  `InformationTheory.fourTwoTwoCSSCodePermEquivRev`.

## References

* Mohammad Rowshan, *Structural Analysis of Directional qLDPC Codes*, arXiv:2602.19057 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace InformationTheory

namespace CSSCode

section SwapAndTransposeKer

variable {F mX mZ ι : Type*} [Field F] [Fintype ι] [Fintype mX] [Fintype mZ]

/-- Constructs a `CSSCode` from check matrices `hX` and `hZ` whose rows are pairwise orthogonal
under the standard dot product. -/
def ofRowsOrthogonal (hX : Matrix mX ι F) (hZ : Matrix mZ ι F)
    (h : ∀ i j, hX.row i ⬝ᵥ hZ.row j = 0) : CSSCode F mX mZ ι where
  hX := hX
  hZ := hZ
  comm := by
    ext i j
    simpa [Matrix.mul_apply, dotProduct] using h i j

@[simp]
theorem ofRowsOrthogonal_hX (hX : Matrix mX ι F) (hZ : Matrix mZ ι F)
    (h : ∀ i j, hX.row i ⬝ᵥ hZ.row j = 0) :
    (ofRowsOrthogonal hX hZ h).hX = hX := rfl

@[simp]
theorem ofRowsOrthogonal_hZ (hX : Matrix mX ι F) (hZ : Matrix mZ ι F)
    (h : ∀ i j, hX.row i ⬝ᵥ hZ.row j = 0) :
    (ofRowsOrthogonal hX hZ h).hZ = hZ := rfl

/-- Swaps the `X`- and `Z`-check matrices of a CSS code. -/
def swapXZ (Q : CSSCode F mX mZ ι) : CSSCode F mZ mX ι where
  hX := Q.hZ
  hZ := Q.hX
  comm := Q.comm_transpose

/-- Definitional unfolding of `CSSCode.swapXZ`. -/
theorem swapXZ_def (Q : CSSCode F mX mZ ι) :
    Q.swapXZ = ⟨Q.hZ, Q.hX, Q.comm_transpose⟩ := rfl

@[simp] theorem swapXZ_hX (Q : CSSCode F mX mZ ι) : Q.swapXZ.hX = Q.hZ := rfl

@[simp] theorem swapXZ_hZ (Q : CSSCode F mX mZ ι) : Q.swapXZ.hZ = Q.hX := rfl

@[simp] theorem swapXZ_swapXZ (Q : CSSCode F mX mZ ι) : Q.swapXZ.swapXZ = Q := rfl

@[simp]
theorem swapXZ_xStabilizer (Q : CSSCode F mX mZ ι) :
    Q.swapXZ.xStabilizer = Q.zStabilizer := rfl

@[simp]
theorem swapXZ_zStabilizer (Q : CSSCode F mX mZ ι) :
    Q.swapXZ.zStabilizer = Q.xStabilizer := rfl

@[simp]
theorem swapXZ_xCode (Q : CSSCode F mX mZ ι) : Q.swapXZ.xCode = Q.zCode := rfl

@[simp]
theorem swapXZ_zCode (Q : CSSCode F mX mZ ι) : Q.swapXZ.zCode = Q.xCode := rfl

@[simp]
theorem nontrivialXLogicalSet_swapXZ (Q : CSSCode F mX mZ ι) :
    Q.swapXZ.nontrivialXLogicalSet = Q.nontrivialZLogicalSet := rfl

@[simp]
theorem nontrivialZLogicalSet_swapXZ (Q : CSSCode F mX mZ ι) :
    Q.swapXZ.nontrivialZLogicalSet = Q.nontrivialXLogicalSet := rfl

/-- Swapping `X` and `Z` preserves `logicalDim`. -/
@[simp]
theorem logicalDim_swapXZ (Q : CSSCode F mX mZ ι) :
    Q.swapXZ.logicalDim = Q.logicalDim := by
  rw [Q.swapXZ.logicalDim_eq_card_sub_rank, Q.logicalDim_eq_card_sub_rank, swapXZ_hX, swapXZ_hZ]
  omega

/-- Upper bounds on `Q.hX.rank` and `Q.hZ.rank` imply a lower bound on `Q.logicalDim`. -/
theorem logicalDim_ge_of_rank_le (Q : CSSCode F mX mZ ι) {rx rz : ℕ}
    (hx : Q.hX.rank ≤ rx) (hz : Q.hZ.rank ≤ rz) :
    Fintype.card ι - rx - rz ≤ Q.logicalDim := by
  rw [Q.logicalDim_eq_card_sub_rank]
  omega

/-- When `|mX| + |mZ| = |ι|`, the logical dimension equals the sum of the transpose-kernel
dimensions `finrank (ker Q.hXᵀ) + finrank (ker Q.hZᵀ)`. -/
theorem logicalDim_eq_finrank_ker_transpose (Q : CSSCode F mX mZ ι)
    (hcard : Fintype.card mX + Fintype.card mZ = Fintype.card ι) :
    Q.logicalDim =
      Module.finrank F (LinearMap.ker Q.hXᵀ.mulVecLin) +
        Module.finrank F (LinearMap.ker Q.hZᵀ.mulVecLin) := by
  have hxker := Matrix.finrank_checkedBy (Q.hXᵀ)
  rw [Matrix.checkedBy_def, Matrix.rank_transpose] at hxker
  have hzker := Matrix.finrank_checkedBy (Q.hZᵀ)
  rw [Matrix.checkedBy_def, Matrix.rank_transpose] at hzker
  have hxle : Q.hX.rank ≤ Fintype.card mX := Matrix.rank_le_card_height Q.hX
  have hzle : Q.hZ.rank ≤ Fintype.card mZ := Matrix.rank_le_card_height Q.hZ
  rw [Q.logicalDim_eq_card_sub_rank, hxker, hzker]
  omega

/-- When `0 < Q.logicalDim`, `Q.nontrivialZLogicalSet` is nonempty. -/
theorem nontrivialZLogicalSet_nonempty_of_logicalDim_pos (Q : CSSCode F mX mZ ι)
    (hdim : 0 < Q.logicalDim) : Q.nontrivialZLogicalSet.Nonempty :=
  Q.swapXZ.nontrivialXLogicalSet_nonempty_of_logicalDim_pos (by simpa using hdim)

end SwapAndTransposeKer

section SectorDistance

variable {F mX mZ ι : Type*} [Field F] [DecidableEq F] [Fintype ι] [Fintype mX] [Fintype mZ]

/-- The `X`-sector minimum distance `d_X`: the infimum of Hamming weights over nontrivial
`X`-logical operators `Q.zCode \ Q.xStabilizer` (`0` if empty). -/
noncomputable def xMinDistance (Q : CSSCode F mX mZ ι) : ℕ :=
  sInf (hammingNorm '' Q.nontrivialXLogicalSet)

/-- The `Z`-sector minimum distance `d_Z`: the infimum of Hamming weights over nontrivial
`Z`-logical operators `Q.xCode \ Q.zStabilizer` (`0` if empty). -/
noncomputable def zMinDistance (Q : CSSCode F mX mZ ι) : ℕ :=
  sInf (hammingNorm '' Q.nontrivialZLogicalSet)

/-- Definitional unfolding of `CSSCode.xMinDistance`. -/
theorem xMinDistance_def (Q : CSSCode F mX mZ ι) :
    Q.xMinDistance = sInf (hammingNorm '' Q.nontrivialXLogicalSet) := rfl

/-- Definitional unfolding of `CSSCode.zMinDistance`. -/
theorem zMinDistance_def (Q : CSSCode F mX mZ ι) :
    Q.zMinDistance = sInf (hammingNorm '' Q.nontrivialZLogicalSet) := rfl

@[simp]
theorem xMinDistance_swapXZ (Q : CSSCode F mX mZ ι) :
    Q.swapXZ.xMinDistance = Q.zMinDistance := rfl

@[simp]
theorem zMinDistance_swapXZ (Q : CSSCode F mX mZ ι) :
    Q.swapXZ.zMinDistance = Q.xMinDistance := rfl

/-- Every nontrivial `X`-logical operator has Hamming weight at least `Q.xMinDistance`. -/
theorem xMinDistance_le (Q : CSSCode F mX mZ ι) {x : ι → F}
    (hx : x ∈ Q.nontrivialXLogicalSet) : Q.xMinDistance ≤ hammingNorm x :=
  Nat.sInf_le ⟨x, hx, rfl⟩

/-- Every nontrivial `Z`-logical operator has Hamming weight at least `Q.zMinDistance`. -/
theorem zMinDistance_le (Q : CSSCode F mX mZ ι) {z : ι → F}
    (hz : z ∈ Q.nontrivialZLogicalSet) : Q.zMinDistance ≤ hammingNorm z :=
  Nat.sInf_le ⟨z, hz, rfl⟩

/-- When `0 < Q.logicalDim`, `Q.xMinDistance` is attained by a nontrivial `X`-logical operator. -/
theorem exists_hammingNorm_eq_xMinDistance (Q : CSSCode F mX mZ ι)
    (hdim : 0 < Q.logicalDim) :
    ∃ x ∈ Q.nontrivialXLogicalSet, hammingNorm x = Q.xMinDistance := by
  obtain ⟨x, hx, hwt⟩ :=
    Nat.sInf_mem ((Q.nontrivialXLogicalSet_nonempty_of_logicalDim_pos hdim).image hammingNorm)
  exact ⟨x, hx, hwt⟩

/-- When `0 < Q.logicalDim`, `Q.zMinDistance` is attained by a nontrivial `Z`-logical operator. -/
theorem exists_hammingNorm_eq_zMinDistance (Q : CSSCode F mX mZ ι)
    (hdim : 0 < Q.logicalDim) :
    ∃ z ∈ Q.nontrivialZLogicalSet, hammingNorm z = Q.zMinDistance :=
  Q.swapXZ.exists_hammingNorm_eq_xMinDistance (by simpa using hdim)

/-- Lower-bound characterization of `Q.xMinDistance` when `0 < Q.logicalDim`. -/
theorem le_xMinDistance_iff (Q : CSSCode F mX mZ ι) (hdim : 0 < Q.logicalDim) {d : ℕ} :
    d ≤ Q.xMinDistance ↔ ∀ x ∈ Q.nontrivialXLogicalSet, d ≤ hammingNorm x := by
  refine ⟨fun hd x hx ↦ hd.trans (Q.xMinDistance_le hx), fun hd ↦ ?_⟩
  obtain ⟨x, hx, hwt⟩ := Q.exists_hammingNorm_eq_xMinDistance hdim
  exact hwt ▸ hd x hx

/-- Lower-bound characterization of `Q.zMinDistance` when `0 < Q.logicalDim`. -/
theorem le_zMinDistance_iff (Q : CSSCode F mX mZ ι) (hdim : 0 < Q.logicalDim) {d : ℕ} :
    d ≤ Q.zMinDistance ↔ ∀ z ∈ Q.nontrivialZLogicalSet, d ≤ hammingNorm z :=
  Q.swapXZ.le_xMinDistance_iff (by simpa using hdim)

/-- When `0 < Q.logicalDim`, `Q.xMinDistance` is strictly positive. -/
theorem xMinDistance_pos (Q : CSSCode F mX mZ ι) (hdim : 0 < Q.logicalDim) :
    0 < Q.xMinDistance := by
  obtain ⟨x, ⟨_, hx0⟩, hwt⟩ := Q.exists_hammingNorm_eq_xMinDistance hdim
  rw [← hwt]
  exact hammingNorm_pos_iff.mpr fun h0 ↦ hx0 (h0 ▸ Q.xStabilizer.zero_mem)

/-- When `0 < Q.logicalDim`, `Q.zMinDistance` is strictly positive. -/
theorem zMinDistance_pos (Q : CSSCode F mX mZ ι) (hdim : 0 < Q.logicalDim) :
    0 < Q.zMinDistance :=
  Q.swapXZ.xMinDistance_pos (by simpa using hdim)

/-- When `Q.logicalDim = 0`, `Q.xMinDistance = 0`. -/
theorem xMinDistance_eq_zero_of_logicalDim_eq_zero (Q : CSSCode F mX mZ ι)
    (hdim : Q.logicalDim = 0) : Q.xMinDistance = 0 := by
  have hempty := Q.nontrivialLogicalSet_eq_empty_of_logicalDim_eq_zero hdim
  have hx : Q.nontrivialXLogicalSet = ∅ :=
    Set.eq_empty_of_subset (Set.subset_union_left) hempty
  rw [xMinDistance_def, hx, Set.image_empty, Nat.sInf_empty]

/-- When `Q.logicalDim = 0`, `Q.zMinDistance = 0`. -/
theorem zMinDistance_eq_zero_of_logicalDim_eq_zero (Q : CSSCode F mX mZ ι)
    (hdim : Q.logicalDim = 0) : Q.zMinDistance = 0 :=
  Q.swapXZ.xMinDistance_eq_zero_of_logicalDim_eq_zero (by simpa using hdim)

/-- When `Q.logicalDim = 0`, `Q.minDistance = 0`. -/
theorem minDistance_eq_zero_of_logicalDim_eq_zero (Q : CSSCode F mX mZ ι)
    (hdim : Q.logicalDim = 0) : Q.minDistance = 0 := by
  rw [minDistance_def, Q.nontrivialLogicalSet_eq_empty_of_logicalDim_eq_zero hdim,
    Set.image_empty, Nat.sInf_empty]

/-- The quantum minimum distance equals `min Q.xMinDistance Q.zMinDistance`. -/
theorem minDistance_eq_min (Q : CSSCode F mX mZ ι) :
    Q.minDistance = min Q.xMinDistance Q.zMinDistance := by
  by_cases hdim : 0 < Q.logicalDim
  · apply le_antisymm
    · obtain ⟨x, hx, hwx⟩ := Q.exists_hammingNorm_eq_xMinDistance hdim
      obtain ⟨z, hz, hwz⟩ := Q.exists_hammingNorm_eq_zMinDistance hdim
      exact le_min (hwx ▸ Q.minDistance_le (Or.inl hx)) (hwz ▸ Q.minDistance_le (Or.inr hz))
    · rw [Q.le_minDistance_iff hdim]
      rintro v (hv | hv)
      · exact (min_le_left _ _).trans (Q.xMinDistance_le hv)
      · exact (min_le_right _ _).trans (Q.zMinDistance_le hv)
  · have hzero : Q.logicalDim = 0 := Nat.eq_zero_of_not_pos hdim
    rw [Q.minDistance_eq_zero_of_logicalDim_eq_zero hzero,
      Q.xMinDistance_eq_zero_of_logicalDim_eq_zero hzero,
      Q.zMinDistance_eq_zero_of_logicalDim_eq_zero hzero, min_self]

@[simp]
theorem minDistance_swapXZ (Q : CSSCode F mX mZ ι) :
    Q.swapXZ.minDistance = Q.minDistance := by
  rw [Q.swapXZ.minDistance_eq_min, Q.minDistance_eq_min, xMinDistance_swapXZ,
    zMinDistance_swapXZ, min_comm]

theorem minDistance_le_xMinDistance (Q : CSSCode F mX mZ ι) :
    Q.minDistance ≤ Q.xMinDistance := by
  rw [Q.minDistance_eq_min]; exact min_le_left _ _

theorem minDistance_le_zMinDistance (Q : CSSCode F mX mZ ι) :
    Q.minDistance ≤ Q.zMinDistance := by
  rw [Q.minDistance_eq_min]; exact min_le_right _ _

end SectorDistance

section PermEquiv

variable {F : Type*} [Field F]
  {mX₁ mZ₁ ι₁ mX₂ mZ₂ ι₂ mX₃ mZ₃ ι₃ : Type*}
  [Fintype ι₁] [Fintype mX₁] [Fintype mZ₁]
  [Fintype ι₂] [Fintype mX₂] [Fintype mZ₂]
  [Fintype ι₃] [Fintype mX₃] [Fintype mZ₃]

/-- Permutation equivalence between two CSS codes: check-row equivalences `eX : mX₁ ≃ mX₂` and
`eZ : mZ₁ ≃ mZ₂` together with a coordinate equivalence `eQ : ι₁ ≃ ι₂` intertwining `hX` and
`hZ`. -/
@[ext]
structure PermEquiv (Q₁ : CSSCode F mX₁ mZ₁ ι₁) (Q₂ : CSSCode F mX₂ mZ₂ ι₂) where
  /-- Bijection between `X`-stabilizer row indices. -/
  eX : mX₁ ≃ mX₂
  /-- Bijection between `Z`-stabilizer row indices. -/
  eZ : mZ₁ ≃ mZ₂
  /-- Bijection between physical qudit coordinates. -/
  eQ : ι₁ ≃ ι₂
  /-- Compatibility of `X`-check matrices under `(eX, eQ)`. -/
  hX_eq : Q₂.hX.submatrix eX eQ = Q₁.hX
  /-- Compatibility of `Z`-check matrices under `(eZ, eQ)`. -/
  hZ_eq : Q₂.hZ.submatrix eZ eQ = Q₁.hZ

namespace PermEquiv

/-- Reflexivity of CSS permutation equivalence. -/
def refl (Q : CSSCode F mX₁ mZ₁ ι₁) : PermEquiv Q Q where
  eX := Equiv.refl mX₁
  eZ := Equiv.refl mZ₁
  eQ := Equiv.refl ι₁
  hX_eq := rfl
  hZ_eq := rfl

/-- Symmetry of CSS permutation equivalence. -/
def symm {Q₁ : CSSCode F mX₁ mZ₁ ι₁} {Q₂ : CSSCode F mX₂ mZ₂ ι₂}
    (e : PermEquiv Q₁ Q₂) : PermEquiv Q₂ Q₁ where
  eX := e.eX.symm
  eZ := e.eZ.symm
  eQ := e.eQ.symm
  hX_eq := by ext i j; simp [← e.hX_eq]
  hZ_eq := by ext i j; simp [← e.hZ_eq]

/-- Transitivity of CSS permutation equivalence. -/
def trans {Q₁ : CSSCode F mX₁ mZ₁ ι₁} {Q₂ : CSSCode F mX₂ mZ₂ ι₂}
    {Q₃ : CSSCode F mX₃ mZ₃ ι₃}
    (e₁ : PermEquiv Q₁ Q₂) (e₂ : PermEquiv Q₂ Q₃) : PermEquiv Q₁ Q₃ where
  eX := e₁.eX.trans e₂.eX
  eZ := e₁.eZ.trans e₂.eZ
  eQ := e₁.eQ.trans e₂.eQ
  hX_eq := by ext i j; simp [← e₁.hX_eq, ← e₂.hX_eq]
  hZ_eq := by ext i j; simp [← e₁.hZ_eq, ← e₂.hZ_eq]

/-- Swapping `X` and `Z` preserves CSS permutation equivalence. -/
def swapXZ {Q₁ : CSSCode F mX₁ mZ₁ ι₁} {Q₂ : CSSCode F mX₂ mZ₂ ι₂}
    (e : PermEquiv Q₁ Q₂) : PermEquiv Q₁.swapXZ Q₂.swapXZ where
  eX := e.eZ
  eZ := e.eX
  eQ := e.eQ
  hX_eq := e.hZ_eq
  hZ_eq := e.hX_eq

private lemma generatedBy_submatrix_row_equiv {ρ₁ ρ₂ ι : Type*} [Fintype ρ₁] [Fintype ρ₂]
    (H : Matrix ρ₂ ι F) (e : ρ₁ ≃ ρ₂) :
    (H.submatrix e id).generatedBy = H.generatedBy := by
  rw [Matrix.generatedBy_eq_span_rows, Matrix.generatedBy_eq_span_rows]
  have hrange : Set.range (H.submatrix e id).row = Set.range H.row := by
    ext x
    simp only [Set.mem_range]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨e i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨e.symm j, by ext k; simp [← hj]⟩⟩
  rw [hrange]

private lemma checkedBy_submatrix_row_equiv {ρ₁ ρ₂ ι : Type*} [Fintype ι]
    (H : Matrix ρ₂ ι F) (e : ρ₁ ≃ ρ₂) :
    (H.submatrix e id).checkedBy = H.checkedBy := by
  ext x
  simp only [Matrix.mem_checkedBy_iff]
  constructor
  · intro h; ext j; simpa [Matrix.mulVec, dotProduct] using congrFun h (e.symm j)
  · intro h; ext i; simpa [Matrix.mulVec, dotProduct] using congrFun h (e i)

/-- Coordinate equivalence transports `xStabilizer` along `LinearEquiv.funCongrLeft F F e.eQ`. -/
theorem xStabilizer_eq_map {Q₁ : CSSCode F mX₁ mZ₁ ι₁} {Q₂ : CSSCode F mX₂ mZ₂ ι₂}
    (e : PermEquiv Q₁ Q₂) :
    Q₁.xStabilizer =
      Q₂.xStabilizer.map (LinearEquiv.funCongrLeft F F e.eQ).toLinearMap := by
  rw [Q₁.xStabilizer_def, Q₂.xStabilizer_def, ← e.hX_eq]
  have hsub : Q₂.hX.submatrix e.eX e.eQ = (Q₂.hX.submatrix id e.eQ).submatrix e.eX id := rfl
  rw [hsub, generatedBy_submatrix_row_equiv, Matrix.generatedBy_submatrix_equiv]

/-- Coordinate equivalence transports `zStabilizer` along `LinearEquiv.funCongrLeft F F e.eQ`. -/
theorem zStabilizer_eq_map {Q₁ : CSSCode F mX₁ mZ₁ ι₁} {Q₂ : CSSCode F mX₂ mZ₂ ι₂}
    (e : PermEquiv Q₁ Q₂) :
    Q₁.zStabilizer =
      Q₂.zStabilizer.map (LinearEquiv.funCongrLeft F F e.eQ).toLinearMap :=
  e.swapXZ.xStabilizer_eq_map

/-- Coordinate equivalence transports `xCode` along `LinearEquiv.funCongrLeft F F e.eQ`. -/
theorem xCode_eq_map {Q₁ : CSSCode F mX₁ mZ₁ ι₁} {Q₂ : CSSCode F mX₂ mZ₂ ι₂}
    (e : PermEquiv Q₁ Q₂) :
    Q₁.xCode = Q₂.xCode.map (LinearEquiv.funCongrLeft F F e.eQ).toLinearMap := by
  rw [Q₁.xCode_def, Q₂.xCode_def, ← e.hX_eq]
  have hsub : Q₂.hX.submatrix e.eX e.eQ = (Q₂.hX.submatrix id e.eQ).submatrix e.eX id := rfl
  rw [hsub, checkedBy_submatrix_row_equiv, Matrix.checkedBy_submatrix_equiv]

/-- Coordinate equivalence transports `zCode` along `LinearEquiv.funCongrLeft F F e.eQ`. -/
theorem zCode_eq_map {Q₁ : CSSCode F mX₁ mZ₁ ι₁} {Q₂ : CSSCode F mX₂ mZ₂ ι₂}
    (e : PermEquiv Q₁ Q₂) :
    Q₁.zCode = Q₂.zCode.map (LinearEquiv.funCongrLeft F F e.eQ).toLinearMap :=
  e.swapXZ.xCode_eq_map

/-- Permutation-equivalent CSS codes have equal `logicalDim`. -/
theorem logicalDim_eq {Q₁ : CSSCode F mX₁ mZ₁ ι₁} {Q₂ : CSSCode F mX₂ mZ₂ ι₂}
    (e : PermEquiv Q₁ Q₂) : Q₁.logicalDim = Q₂.logicalDim := by
  rw [Q₁.logicalDim_def, Q₂.logicalDim_def, e.zCode_eq_map, e.xStabilizer_eq_map,
    LinearEquiv.finrank_map_eq, LinearEquiv.finrank_map_eq]

private lemma hammingNorm_comp_equiv [DecidableEq F] {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (y : β → F) : hammingNorm (y ∘ e) = hammingNorm y := by
  simp only [hammingNorm, Function.comp_apply]
  exact Finset.card_equiv e fun i ↦ by simp

/-- Permutation-equivalent CSS codes have equal `xMinDistance`. -/
theorem xMinDistance_eq [DecidableEq F]
    {Q₁ : CSSCode F mX₁ mZ₁ ι₁} {Q₂ : CSSCode F mX₂ mZ₂ ι₂}
    (e : PermEquiv Q₁ Q₂) : Q₁.xMinDistance = Q₂.xMinDistance := by
  rw [xMinDistance_def, xMinDistance_def]
  congr 1
  ext d
  let φ : (ι₂ → F) ≃ₗ[F] (ι₁ → F) := LinearEquiv.funCongrLeft F F e.eQ
  have hcode : Q₁.zCode = Q₂.zCode.map φ.toLinearMap := e.zCode_eq_map
  have hstab : Q₁.xStabilizer = Q₂.xStabilizer.map φ.toLinearMap := e.xStabilizer_eq_map
  simp only [Set.mem_image, mem_nontrivialXLogicalSet_iff]
  constructor
  · rintro ⟨x, ⟨hx, hxS⟩, rfl⟩
    refine ⟨φ.symm x, ⟨?_, ?_⟩, ?_⟩
    · rw [hcode, Submodule.mem_map_equiv] at hx; exact hx
    · rw [hstab, Submodule.mem_map_equiv] at hxS; exact hxS
    · have hnorm : hammingNorm (φ (φ.symm x)) = hammingNorm (φ.symm x) :=
        hammingNorm_comp_equiv e.eQ (φ.symm x)
      rw [φ.apply_symm_apply x] at hnorm
      exact hnorm.symm
  · rintro ⟨y, ⟨hy, hyS⟩, rfl⟩
    refine ⟨φ y, ⟨?_, ?_⟩, hammingNorm_comp_equiv e.eQ y⟩
    · rw [hcode, Submodule.mem_map_equiv, φ.symm_apply_apply]; exact hy
    · rw [hstab, Submodule.mem_map_equiv, φ.symm_apply_apply]; exact hyS

/-- Permutation-equivalent CSS codes have equal `zMinDistance`. -/
theorem zMinDistance_eq [DecidableEq F]
    {Q₁ : CSSCode F mX₁ mZ₁ ι₁} {Q₂ : CSSCode F mX₂ mZ₂ ι₂}
    (e : PermEquiv Q₁ Q₂) : Q₁.zMinDistance = Q₂.zMinDistance :=
  e.swapXZ.xMinDistance_eq

/-- Permutation-equivalent CSS codes have equal `minDistance`. -/
theorem minDistance_eq [DecidableEq F]
    {Q₁ : CSSCode F mX₁ mZ₁ ι₁} {Q₂ : CSSCode F mX₂ mZ₂ ι₂}
    (e : PermEquiv Q₁ Q₂) : Q₁.minDistance = Q₂.minDistance := by
  rw [Q₁.minDistance_eq_min, Q₂.minDistance_eq_min, e.xMinDistance_eq, e.zMinDistance_eq]

end PermEquiv

end PermEquiv

end CSSCode

section Witnesses

/-- The Steane `⟦7, 1, 3⟧` CSS code has `X`-sector minimum distance `3`. -/
theorem xMinDistance_steaneCSSCode : steaneCSSCode.xMinDistance = 3 := by
  have hswap : steaneCSSCode.swapXZ = steaneCSSCode := rfl
  have heq : steaneCSSCode.zMinDistance = steaneCSSCode.xMinDistance := by
    rw [← steaneCSSCode.xMinDistance_swapXZ, hswap]
  have hmin := steaneCSSCode.minDistance_eq_min
  rw [minDistance_steaneCSSCode, heq, min_self] at hmin
  exact hmin.symm

/-- The Steane `⟦7, 1, 3⟧` CSS code has `Z`-sector minimum distance `3`. -/
theorem zMinDistance_steaneCSSCode : steaneCSSCode.zMinDistance = 3 := by
  have hswap : steaneCSSCode.swapXZ = steaneCSSCode := rfl
  rw [← steaneCSSCode.xMinDistance_swapXZ, hswap, xMinDistance_steaneCSSCode]

/-- Coordinate-reversed `⟦4, 2, 2⟧` CSS code obtained via `Fin.revPerm`. -/
def fourTwoTwoRevCSSCode : CSSCode (ZMod 2) (Fin 1) (Fin 1) (Fin 4) where
  hX := fourTwoTwoParityCheck.submatrix id Fin.revPerm
  hZ := fourTwoTwoParityCheck.submatrix id Fin.revPerm
  comm := by decide

/-- Nontrivial coordinate-reversal permutation equivalence on the `⟦4, 2, 2⟧` CSS code. -/
def fourTwoTwoCSSCodePermEquivRev :
    CSSCode.PermEquiv fourTwoTwoRevCSSCode fourTwoTwoCSSCode where
  eX := Equiv.refl (Fin 1)
  eZ := Equiv.refl (Fin 1)
  eQ := Fin.revPerm
  hX_eq := rfl
  hZ_eq := rfl

end Witnesses

end InformationTheory
