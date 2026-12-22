module

public import TauCeti.Analysis.Complex.Rectangle

/-!
# The Planar Sierpiński Carpet

This module constructs the standard planar Sierpiński carpet in the unit square
`Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (0 : ℝ) 1 ⊆ ℂ` and establishes its stage decomposition,
grid-line immunity, topological properties, and local closed-frame theorem.

## Main declarations

* `Complex.sierpinskiHole`: the open union of middle-third squares excised at generation `k`.
* `Complex.sierpinskiCarpetStage`: the `m`-th compact approximation stage of the Sierpiński carpet.
* `Complex.sierpinskiCarpet`: the planar Sierpiński carpet `⋂ m : ℕ, sierpinskiCarpetStage m`.
* `Complex.IsAdmissibleCarpetCell`: predicate characterizing `3 ^ m`-adic grid indices `(a, b)`
  avoiding simultaneous middle-third digits at all scales `< m`.
* `Complex.carpetCell`: the closed `3 ^ (-m)`-grid square `Complex.Rectangle` at `(a, b)`.
* `Complex.sierpinskiTileMap`: the eight `1 / 3`-scaled self-similarity maps generating
  `sierpinskiCarpetStage (m + 1)` from `sierpinskiCarpetStage m`.
* `Complex.sierpinskiCarpetStage_eq_biUnion_carpetCell`: exact stage decomposition as the union
  of admissible `3 ^ (-m)`-grid cells.
* `Complex.frontier_carpetCell_subset_sierpinskiCarpet`,
  `Complex.interior_carpetCell_inter_sierpinskiCarpet_nonempty`: grid-line immunity and interior
  witnesses for admissible cells.
* `Complex.isClosed_sierpinskiCarpet`, `Complex.isCompact_sierpinskiCarpet`,
  `Complex.isNowhereDense_sierpinskiCarpet`, `Complex.isPathConnected_sierpinskiCarpetStage`,
  `Complex.isConnected_sierpinskiCarpetStage`, `Complex.isConnected_sierpinskiCarpet`,
  `Complex.isPathConnected_sierpinskiCarpet`: topological properties of the Sierpiński carpet and
  its finite stages.
* `Complex.sierpinskiCarpet_exists_rectangle_frontier_subset`: local closed-frame theorem around
  every point of the Sierpiński carpet.

## References

* Krzysztof Leśniak, Magdalena Nowak, *Split square and split carpet as examples of
  non-metrizable IFS attractors*, arXiv:2208.14253 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped Interval

namespace Complex

/-! ### Definitions and basic membership API -/

section Defs

/-- The open union of middle-third squares of side length `3 ^ (-(k + 1))` excised at
generation `k` in the construction of the Sierpiński carpet. -/
def sierpinskiHole (k : ℕ) : Set ℂ :=
  {z : ℂ | ∃ a b : ℤ,
    (3 * a + 1 : ℝ) / 3 ^ (k + 1) < z.re ∧ z.re < (3 * a + 2 : ℝ) / 3 ^ (k + 1) ∧
    (3 * b + 1 : ℝ) / 3 ^ (k + 1) < z.im ∧ z.im < (3 * b + 2 : ℝ) / 3 ^ (k + 1)}

/-- Definitional expansion of `Complex.sierpinskiHole`. -/
theorem sierpinskiHole_def (k : ℕ) :
    sierpinskiHole k =
      {z : ℂ | ∃ a b : ℤ,
        (3 * a + 1 : ℝ) / 3 ^ (k + 1) < z.re ∧ z.re < (3 * a + 2 : ℝ) / 3 ^ (k + 1) ∧
        (3 * b + 1 : ℝ) / 3 ^ (k + 1) < z.im ∧ z.im < (3 * b + 2 : ℝ) / 3 ^ (k + 1)} :=
  rfl

theorem mem_sierpinskiHole_iff {k : ℕ} {z : ℂ} :
    z ∈ sierpinskiHole k ↔
      ∃ a b : ℤ,
        (3 * a + 1 : ℝ) / 3 ^ (k + 1) < z.re ∧ z.re < (3 * a + 2 : ℝ) / 3 ^ (k + 1) ∧
        (3 * b + 1 : ℝ) / 3 ^ (k + 1) < z.im ∧ z.im < (3 * b + 2 : ℝ) / 3 ^ (k + 1) :=
  Iff.rfl

/-- The `m`-th compact approximation stage of the planar Sierpiński carpet, obtained from the
closed unit square `[0, 1] ×ℂ [0, 1]` by removing `sierpinskiHole k` for all `k < m`. -/
def sierpinskiCarpetStage (m : ℕ) : Set ℂ :=
  (Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (0 : ℝ) 1) \ ⋃ k < m, sierpinskiHole k

/-- Definitional expansion of `Complex.sierpinskiCarpetStage`. -/
theorem sierpinskiCarpetStage_def (m : ℕ) :
    sierpinskiCarpetStage m =
      (Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (0 : ℝ) 1) \ ⋃ k < m, sierpinskiHole k :=
  rfl

theorem mem_sierpinskiCarpetStage_iff {m : ℕ} {z : ℂ} :
    z ∈ sierpinskiCarpetStage m ↔
      (0 ≤ z.re ∧ z.re ≤ 1) ∧ (0 ≤ z.im ∧ z.im ≤ 1) ∧ ∀ k < m, z ∉ sierpinskiHole k := by
  rw [sierpinskiCarpetStage, Set.mem_sdiff, mem_reProdIm, mem_Icc, mem_Icc, mem_iUnion₂]
  push Not
  exact and_assoc

@[simp]
theorem sierpinskiCarpetStage_zero :
    sierpinskiCarpetStage 0 = Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (0 : ℝ) 1 := by
  simp [sierpinskiCarpetStage]

/-- The standard planar Sierpiński carpet in `[0, 1] ×ℂ [0, 1] ⊆ ℂ`, defined as the intersection
of all finite approximation stages `sierpinskiCarpetStage m`. -/
def sierpinskiCarpet : Set ℂ :=
  ⋂ m : ℕ, sierpinskiCarpetStage m

/-- Definitional expansion of `Complex.sierpinskiCarpet`. -/
theorem sierpinskiCarpet_def :
    sierpinskiCarpet = ⋂ m : ℕ, sierpinskiCarpetStage m :=
  rfl

theorem mem_sierpinskiCarpet_iff {z : ℂ} :
    z ∈ sierpinskiCarpet ↔ ∀ m : ℕ, z ∈ sierpinskiCarpetStage m :=
  Set.mem_iInter

/-- Pointwise characterization of `sierpinskiCarpet` via unit-square bounds and hole avoidance
at every generation `k : ℕ`. -/
theorem mem_sierpinskiCarpet_iff_re_im_and_notMem {z : ℂ} :
    z ∈ sierpinskiCarpet ↔
      (0 ≤ z.re ∧ z.re ≤ 1) ∧ (0 ≤ z.im ∧ z.im ≤ 1) ∧ ∀ k : ℕ, z ∉ sierpinskiHole k := by
  rw [mem_sierpinskiCarpet_iff]
  refine ⟨fun hz ↦ ⟨(mem_sierpinskiCarpetStage_iff.mp (hz 0)).1,
      (mem_sierpinskiCarpetStage_iff.mp (hz 0)).2.1,
      fun k ↦ (mem_sierpinskiCarpetStage_iff.mp (hz (k + 1))).2.2 k (Nat.lt_succ_self k)⟩,
    fun ⟨hre, him, hk⟩ m ↦ mem_sierpinskiCarpetStage_iff.mpr ⟨hre, him, fun k _ ↦ hk k⟩⟩

/-- A pair of `3 ^ m`-adic grid indices `(a, b)` is admissible at stage `m` if `a < 3 ^ m`,
`b < 3 ^ m`, and at every scale `k < m` the base-`3` digits `(a / 3 ^ k) % 3` and
`(b / 3 ^ k) % 3` are not simultaneously equal to `1`. -/
def IsAdmissibleCarpetCell (m a b : ℕ) : Prop :=
  a < 3 ^ m ∧ b < 3 ^ m ∧ ∀ k < m, ¬ ((a / 3 ^ k) % 3 = 1 ∧ (b / 3 ^ k) % 3 = 1)

/-- Definitional expansion of `Complex.IsAdmissibleCarpetCell`. -/
theorem isAdmissibleCarpetCell_def (m a b : ℕ) :
    IsAdmissibleCarpetCell m a b ↔
      a < 3 ^ m ∧ b < 3 ^ m ∧ ∀ k < m, ¬ ((a / 3 ^ k) % 3 = 1 ∧ (b / 3 ^ k) % 3 = 1) :=
  Iff.rfl

theorem isAdmissibleCarpetCell_iff {m a b : ℕ} :
    IsAdmissibleCarpetCell m a b ↔
      a < 3 ^ m ∧ b < 3 ^ m ∧ ∀ k < m, ¬ ((a / 3 ^ k) % 3 = 1 ∧ (b / 3 ^ k) % 3 = 1) :=
  Iff.rfl

theorem isAdmissibleCarpetCell_zero_iff {a b : ℕ} :
    IsAdmissibleCarpetCell 0 a b ↔ a = 0 ∧ b = 0 := by
  simp [IsAdmissibleCarpetCell]

/-- Positive witness: `(0, 0)` is an admissible cell at every stage `m`. -/
theorem isAdmissibleCarpetCell_zero_zero (m : ℕ) : IsAdmissibleCarpetCell m 0 0 :=
  ⟨by positivity, by positivity, fun _ _ ↦ by simp⟩

/-- Negative witness: `(1, 1)` is not an admissible cell at stage `1`. -/
theorem not_isAdmissibleCarpetCell_one_one_one : ¬ IsAdmissibleCarpetCell 1 1 1 := by
  simp [IsAdmissibleCarpetCell]

/-- The closed `3 ^ (-m)`-grid square with lower-left corner `(a / 3 ^ m, b / 3 ^ m)` and
upper-right corner `((a + 1) / 3 ^ m, (b + 1) / 3 ^ m)`, represented as a `Complex.Rectangle`. -/
noncomputable def carpetCell (m a b : ℕ) : Set ℂ :=
  Complex.Rectangle
    ((a : ℝ) / 3 ^ m + ((b : ℝ) / 3 ^ m) * I)
    (((a + 1 : ℕ) : ℝ) / 3 ^ m + (((b + 1 : ℕ) : ℝ) / 3 ^ m) * I)

/-- Definitional expansion of `Complex.carpetCell`. -/
theorem carpetCell_def (m a b : ℕ) :
    carpetCell m a b =
      Complex.Rectangle
        ((a : ℝ) / 3 ^ m + ((b : ℝ) / 3 ^ m) * I)
        (((a + 1 : ℕ) : ℝ) / 3 ^ m + (((b + 1 : ℕ) : ℝ) / 3 ^ m) * I) :=
  rfl

private theorem re_ofReal_add_mul_I (x y : ℝ) : ((x : ℂ) + (y : ℂ) * I).re = x := by simp

private theorem im_ofReal_add_mul_I (x y : ℝ) : ((x : ℂ) + (y : ℂ) * I).im = y := by simp

private theorem re_carpetCorner (m a b : ℕ) :
    (((a : ℝ) / 3 ^ m + ((b : ℝ) / 3 ^ m) * I : ℂ)).re = (a : ℝ) / 3 ^ m := by
  simpa [div_eq_mul_inv] using re_ofReal_add_mul_I ((a : ℝ) / 3 ^ m) ((b : ℝ) / 3 ^ m)

private theorem im_carpetCorner (m a b : ℕ) :
    (((a : ℝ) / 3 ^ m + ((b : ℝ) / 3 ^ m) * I : ℂ)).im = (b : ℝ) / 3 ^ m := by
  simpa [div_eq_mul_inv] using im_ofReal_add_mul_I ((a : ℝ) / 3 ^ m) ((b : ℝ) / 3 ^ m)

/-- Product-of-intervals representation of `carpetCell m a b`. -/
theorem carpetCell_eq_reProdIm (m a b : ℕ) :
    carpetCell m a b =
      Set.Icc ((a : ℝ) / 3 ^ m) (((a + 1 : ℕ) : ℝ) / 3 ^ m) ×ℂ
        Set.Icc ((b : ℝ) / 3 ^ m) (((b + 1 : ℕ) : ℝ) / 3 ^ m) := by
  have ha : (a : ℝ) / 3 ^ m ≤ ((a + 1 : ℕ) : ℝ) / 3 ^ m := by gcongr; exact_mod_cast Nat.le_succ a
  have hb : (b : ℝ) / 3 ^ m ≤ ((b + 1 : ℕ) : ℝ) / 3 ^ m := by gcongr; exact_mod_cast Nat.le_succ b
  rw [carpetCell, Rectangle, re_carpetCorner, re_carpetCorner, im_carpetCorner,
    im_carpetCorner, uIcc_of_le ha, uIcc_of_le hb]

@[simp, grind =]
theorem mem_carpetCell_iff {m a b : ℕ} {z : ℂ} :
    z ∈ carpetCell m a b ↔
      ((a : ℝ) / 3 ^ m ≤ z.re ∧ z.re ≤ ((a + 1 : ℕ) : ℝ) / 3 ^ m) ∧
      ((b : ℝ) / 3 ^ m ≤ z.im ∧ z.im ≤ ((b + 1 : ℕ) : ℝ) / 3 ^ m) := by
  rw [carpetCell_eq_reProdIm, mem_reProdIm, mem_Icc, mem_Icc]

@[simp]
theorem carpetCell_zero_zero_zero :
    carpetCell 0 0 0 = Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (0 : ℝ) 1 := by
  rw [carpetCell_eq_reProdIm]; norm_num

end Defs

/-! ### Exact stage decomposition and grid-line immunity -/

section StageDecomposition

/-- Each generation-`k` middle-third excision set `sierpinskiHole k` is open in `ℂ`. -/
theorem isOpen_sierpinskiHole (k : ℕ) : IsOpen (sierpinskiHole k) := by
  have heq : sierpinskiHole k = ⋃ (a : ℤ) (b : ℤ),
      Set.Ioo ((3 * a + 1 : ℝ) / 3 ^ (k + 1)) ((3 * a + 2 : ℝ) / 3 ^ (k + 1)) ×ℂ
        Set.Ioo ((3 * b + 1 : ℝ) / 3 ^ (k + 1)) ((3 * b + 2 : ℝ) / 3 ^ (k + 1)) := by
    ext z; simp [sierpinskiHole, mem_reProdIm, and_assoc]
  rw [heq]
  exact isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_Ioo.reProdIm isOpen_Ioo

/-- The approximation stages `sierpinskiCarpetStage m` form a decreasing sequence of sets. -/
theorem sierpinskiCarpetStage_antitone : Antitone sierpinskiCarpetStage := fun _ _ hmn _ hz ↦ by
  rw [mem_sierpinskiCarpetStage_iff] at hz ⊢
  exact ⟨hz.1, hz.2.1, fun k hk ↦ hz.2.2 k (lt_of_lt_of_le hk hmn)⟩

/-- Each approximation stage `sierpinskiCarpetStage m` is closed in `ℂ`. -/
theorem isClosed_sierpinskiCarpetStage (m : ℕ) : IsClosed (sierpinskiCarpetStage m) :=
  (isClosed_Icc.reProdIm isClosed_Icc).sdiff
    (isOpen_iUnion fun k ↦ isOpen_iUnion fun _ ↦ isOpen_sierpinskiHole k)

/-- Each approximation stage `sierpinskiCarpetStage m` is compact in `ℂ`. -/
theorem isCompact_sierpinskiCarpetStage (m : ℕ) : IsCompact (sierpinskiCarpetStage m) :=
  (isCompact_Icc.reProdIm isCompact_Icc).of_isClosed_subset
    (isClosed_sierpinskiCarpetStage m) Set.sdiff_subset

private theorem not_exists_middle_third_of_eq_div_pow {m k : ℕ} (a : ℤ) (x : ℝ)
    (hmk : m ≤ k) (hx : x = (a : ℝ) / 3 ^ m) :
    ¬ ∃ a' : ℤ, (3 * a' + 1 : ℝ) / 3 ^ (k + 1) < x ∧ x < (3 * a' + 2 : ℝ) / 3 ^ (k + 1) := by
  rintro ⟨a', h1, h2⟩
  rw [hx] at h1 h2
  have hpow : (0 : ℝ) < 3 ^ (k + 1) := by positivity
  have hm_pow : (0 : ℝ) < 3 ^ m := by positivity
  have hmul : (a : ℝ) / 3 ^ m * 3 ^ (k + 1) = (a * 3 ^ (k + 1 - m) : ℤ) := by
    have hexp : (3 : ℝ) ^ (k + 1) = (3 : ℝ) ^ (k + 1 - m) * (3 : ℝ) ^ m := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_succ_of_le hmk)]
    rw [hexp, div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ hm_pow.ne']; push_cast; rfl
  have h1z : 3 * a' + 1 < a * 3 ^ (k + 1 - m) := by
    exact_mod_cast (hmul ▸ (div_lt_iff₀ hpow).mp h1 : (3 * a' + 1 : ℝ) < (a * 3 ^ (k + 1 - m) : ℤ))
  have h2z : a * 3 ^ (k + 1 - m) < 3 * a' + 2 := by
    exact_mod_cast (hmul ▸ (lt_div_iff₀ hpow).mp h2 : ((a * 3 ^ (k + 1 - m) : ℤ) : ℝ) < 3 * a' + 2)
  omega

/-- Vertical `3 ^ (-m)`-grid lines avoid all middle-third holes of generation `k ≥ m`. -/
theorem notMem_sierpinskiHole_of_re_eq_div_pow {m k : ℕ} {a : ℤ} {z : ℂ}
    (hmk : m ≤ k) (hz : z.re = (a : ℝ) / 3 ^ m) : z ∉ sierpinskiHole k :=
  fun ⟨a', _, h1, h2, _, _⟩ ↦ not_exists_middle_third_of_eq_div_pow a z.re hmk hz ⟨a', h1, h2⟩

/-- Horizontal `3 ^ (-m)`-grid lines avoid all middle-third holes of generation `k ≥ m`. -/
theorem notMem_sierpinskiHole_of_im_eq_div_pow {m k : ℕ} {b : ℤ} {z : ℂ}
    (hmk : m ≤ k) (hz : z.im = (b : ℝ) / 3 ^ m) : z ∉ sierpinskiHole k :=
  fun ⟨_, b', _, _, h1, h2⟩ ↦ not_exists_middle_third_of_eq_div_pow b z.im hmk hz ⟨b', h1, h2⟩

/-- Affine similarity `z ↦ (i + j * I + z) / 3` mapping `[0, 1] ×ℂ [0, 1]` onto the `(i, j)`-th
stage-`1` grid square `[i / 3, (i + 1) / 3] ×ℂ [j / 3, (j + 1) / 3]`. -/
noncomputable def sierpinskiTileMap (i j : ℕ) (z : ℂ) : ℂ :=
  ((i : ℂ) + (j : ℂ) * I + z) / 3

/-- Definitional expansion of `Complex.sierpinskiTileMap`. -/
theorem sierpinskiTileMap_def (i j : ℕ) (z : ℂ) :
    sierpinskiTileMap i j z = ((i : ℂ) + (j : ℂ) * I + z) / 3 :=
  rfl

@[simp, grind =]
theorem sierpinskiTileMap_re (i j : ℕ) (z : ℂ) :
    (sierpinskiTileMap i j z).re = ((i : ℝ) + z.re) / 3 := by
  rw [sierpinskiTileMap, div_eq_mul_inv, show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num,
    ← ofReal_inv, mul_comm, mul_re, ofReal_re, ofReal_im]
  simp [div_eq_inv_mul]

@[simp, grind =]
theorem sierpinskiTileMap_im (i j : ℕ) (z : ℂ) :
    (sierpinskiTileMap i j z).im = ((j : ℝ) + z.im) / 3 := by
  rw [sierpinskiTileMap, div_eq_mul_inv, show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num,
    ← ofReal_inv, mul_comm, mul_im, ofReal_re, ofReal_im]
  simp [div_eq_inv_mul]

/-- Each affine similarity map `sierpinskiTileMap i j` is continuous. -/
theorem continuous_sierpinskiTileMap (i j : ℕ) : Continuous (sierpinskiTileMap i j) :=
  (continuous_const.add continuous_id).div_const 3

private theorem sierpinskiTileMap_mem_sierpinskiHole_succ_iff {i j k : ℕ} {z : ℂ} :
    sierpinskiTileMap i j z ∈ sierpinskiHole (k + 1) ↔ z ∈ sierpinskiHole k := by
  rw [mem_sierpinskiHole_iff, mem_sierpinskiHole_iff]
  simp only [sierpinskiTileMap_re, sierpinskiTileMap_im]
  have h1d (c : ℕ) (x : ℝ) :
      (∃ a : ℤ, (3 * a + 1 : ℝ) / 3 ^ (k + 1 + 1) < (c + x) / 3 ∧
        (c + x) / 3 < (3 * a + 2 : ℝ) / 3 ^ (k + 1 + 1)) ↔
      ∃ a' : ℤ, (3 * a' + 1 : ℝ) / 3 ^ (k + 1) < x ∧ x < (3 * a' + 2 : ℝ) / 3 ^ (k + 1) := by
    have hpow : (0 : ℝ) < 3 ^ (k + 1) := by positivity
    have hpow2 : (0 : ℝ) < 3 ^ (k + 1 + 1) := by positivity
    have hexp : (3 : ℝ) ^ (k + 1 + 1) = 3 * 3 ^ (k + 1) := by ring
    have hexp1 : (3 : ℝ) ^ (k + 1) = (3 : ℝ) ^ k * 3 := by ring
    refine ⟨fun ⟨a, ha1, ha2⟩ ↦ ?_, fun ⟨a', ha1, ha2⟩ ↦ ?_⟩
    · rw [div_lt_div_iff₀ hpow2 (by positivity), hexp] at ha1
      rw [div_lt_div_iff₀ (by positivity) hpow2, hexp] at ha2
      exact ⟨a - (c : ℤ) * 3 ^ k, (div_lt_iff₀ hpow).mpr (by push_cast; nlinarith),
        (lt_div_iff₀ hpow).mpr (by push_cast; nlinarith)⟩
    · rw [div_lt_iff₀ hpow] at ha1; rw [lt_div_iff₀ hpow] at ha2
      exact ⟨a' + (c : ℤ) * 3 ^ k,
        (div_lt_div_iff₀ hpow2 (by positivity)).mpr (by rw [hexp]; push_cast; nlinarith),
        (div_lt_div_iff₀ (by positivity) hpow2).mpr (by rw [hexp]; push_cast; nlinarith)⟩
  constructor
  · rintro ⟨a, b, ha1, ha2, hb1, hb2⟩
    obtain ⟨a', ha'1, ha'2⟩ := (h1d i z.re).mp ⟨a, ha1, ha2⟩
    obtain ⟨b', hb'1, hb'2⟩ := (h1d j z.im).mp ⟨b, hb1, hb2⟩
    exact ⟨a', b', ha'1, ha'2, hb'1, hb'2⟩
  · rintro ⟨a', b', ha'1, ha'2, hb'1, hb'2⟩
    obtain ⟨a, ha1, ha2⟩ := (h1d i z.re).mpr ⟨a', ha'1, ha'2⟩
    obtain ⟨b, hb1, hb2⟩ := (h1d j z.im).mpr ⟨b', hb'1, hb'2⟩
    exact ⟨a, b, ha1, ha2, hb1, hb2⟩

private theorem sierpinskiTileMap_notMem_sierpinskiHole_zero {i j : ℕ} {z : ℂ}
    (hi : i < 3) (hj : j < 3) (hij : ¬ (i = 1 ∧ j = 1))
    (hre : 0 ≤ z.re ∧ z.re ≤ 1) (him : 0 ≤ z.im ∧ z.im ≤ 1) :
    sierpinskiTileMap i j z ∉ sierpinskiHole 0 := by
  rintro ⟨a, b, ha1, ha2, hb1, hb2⟩
  rw [sierpinskiTileMap_re] at ha1 ha2; rw [sierpinskiTileMap_im] at hb1 hb2
  norm_num at ha1 ha2 hb1 hb2
  have ha1' : 3 * a + 1 < (i : ℤ) + 1 := by
    exact_mod_cast (by linarith [hre.2] : (3 * a + 1 : ℝ) < i + 1)
  have ha2' : (i : ℤ) < 3 * a + 2 := by exact_mod_cast (by linarith [hre.1] : (i : ℝ) < 3 * a + 2)
  have hb1' : 3 * b + 1 < (j : ℤ) + 1 := by
    exact_mod_cast (by linarith [him.2] : (3 * b + 1 : ℝ) < j + 1)
  have hb2' : (j : ℤ) < 3 * b + 2 := by exact_mod_cast (by linarith [him.1] : (j : ℝ) < 3 * b + 2)
  omega

private theorem sierpinskiTileMap_image_carpetCell (i j m a b : ℕ) :
    sierpinskiTileMap i j '' carpetCell m a b =
      carpetCell (m + 1) (i * 3 ^ m + a) (j * 3 ^ m + b) := by
  ext w
  have hpow : (0 : ℝ) < 3 ^ m := by positivity
  have hpow1 : (0 : ℝ) < 3 ^ (m + 1) := by positivity
  have hexp : (3 : ℝ) ^ (m + 1) = 3 * 3 ^ m := by ring
  have h1d (c d : ℕ) (x : ℝ) :
      ((d : ℝ) / 3 ^ m ≤ x ∧ x ≤ ((d + 1 : ℕ) : ℝ) / 3 ^ m) ↔
        ((c * 3 ^ m + d : ℕ) : ℝ) / 3 ^ (m + 1) ≤ (c + x) / 3 ∧
          (c + x) / 3 ≤ ((c * 3 ^ m + d + 1 : ℕ) : ℝ) / 3 ^ (m + 1) := by
    rw [div_le_iff₀ hpow, le_div_iff₀ hpow, div_le_div_iff₀ hpow1 (by positivity),
      div_le_div_iff₀ (by positivity) hpow1, hexp]
    push_cast; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  refine ⟨?_, fun hw ↦ ?_⟩
  · rintro ⟨z, hz, rfl⟩
    rw [mem_carpetCell_iff] at hz ⊢; rw [sierpinskiTileMap_re, sierpinskiTileMap_im]
    exact ⟨(h1d i a z.re).mp hz.1, (h1d j b z.im).mp hz.2⟩
  · rw [mem_carpetCell_iff] at hw
    refine ⟨((3 * w.re - i : ℝ) : ℂ) + ((3 * w.im - j : ℝ) : ℂ) * I, ?_,
      Complex.ext (by rw [sierpinskiTileMap_re, re_ofReal_add_mul_I]; ring)
        (by rw [sierpinskiTileMap_im, im_ofReal_add_mul_I]; ring)⟩
    rw [mem_carpetCell_iff, re_ofReal_add_mul_I, im_ofReal_add_mul_I]
    exact ⟨(h1d i a (3 * w.re - i)).mpr (by convert hw.1 using 2 <;> ring),
      (h1d j b (3 * w.im - j)).mpr (by convert hw.2 using 2 <;> ring)⟩

private theorem exists_tile_coords_of_mem_unitSquare {x y : ℝ}
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (hnot : ¬ (1 / 3 < x ∧ x < 2 / 3 ∧ 1 / 3 < y ∧ y < 2 / 3)) :
    ∃ i : ℕ, i < 3 ∧ ∃ j : ℕ, j < 3 ∧ ¬ (i = 1 ∧ j = 1) ∧
      ((i : ℝ) / 3 ≤ x ∧ x ≤ ((i : ℝ) + 1) / 3) ∧
      ((j : ℝ) / 3 ≤ y ∧ y ≤ ((j : ℝ) + 1) / 3) := by
  have h1d (t : ℝ) (ht : 0 ≤ t ∧ t ≤ 1) :
      ∃ c : ℕ, c < 3 ∧ ((c : ℝ) / 3 ≤ t ∧ t ≤ ((c : ℝ) + 1) / 3) ∧
        (c = 1 → 1 / 3 < t ∧ t < 2 / 3) := by
    rcases le_or_gt t (1 / 3) with h1 | h1
    · exact ⟨0, by omega, by norm_num; exact ⟨ht.1, h1⟩, by omega⟩
    · rcases le_or_gt (2 / 3) t with h2 | h2
      · exact ⟨2, by omega, by norm_num; exact ⟨h2, ht.2⟩, by omega⟩
      · exact ⟨1, by omega, by norm_num; exact ⟨h1.le, h2.le⟩, fun _ ↦ ⟨h1, h2⟩⟩
  obtain ⟨i, hi, hxi, hi1⟩ := h1d x hx
  obtain ⟨j, hj, hyj, hj1⟩ := h1d y hy
  exact ⟨i, hi, j, hj, fun ⟨hi1', hj1'⟩ ↦
    hnot ⟨(hi1 hi1').1, (hi1 hi1').2, (hj1 hj1').1, (hj1 hj1').2⟩, hxi, hyj⟩

/-- Inductive self-similar decomposition of `sierpinskiCarpetStage (m + 1)` as the union of the
eight `1 / 3`-scaled translates of `sierpinskiCarpetStage m` omitting the central `(1, 1)` tile. -/
theorem sierpinskiCarpetStage_succ (m : ℕ) :
    sierpinskiCarpetStage (m + 1) =
      ⋃ (i : ℕ) (_ : i < 3) (j : ℕ) (_ : j < 3) (_ : ¬ (i = 1 ∧ j = 1)),
        sierpinskiTileMap i j '' sierpinskiCarpetStage m := by
  ext w; simp only [mem_iUnion, exists_prop]
  refine ⟨fun hw ↦ ?_, ?_⟩
  · obtain ⟨hre, him, hnot⟩ := mem_sierpinskiCarpetStage_iff.mp hw
    obtain ⟨i, hi, j, hj, hij, hre_ij, him_ij⟩ :=
      exists_tile_coords_of_mem_unitSquare hre him fun ⟨h1, h2, h3, h4⟩ ↦
        hnot 0 (Nat.zero_lt_succ m) ⟨0, 0, by norm_num; linarith, by norm_num; linarith,
          by norm_num; linarith, by norm_num; linarith⟩
    let z : ℂ := ((3 * w.re - i : ℝ) : ℂ) + ((3 * w.im - j : ℝ) : ℂ) * I
    have hmap : sierpinskiTileMap i j z = w := Complex.ext
      (by rw [sierpinskiTileMap_re, re_ofReal_add_mul_I]; ring)
      (by rw [sierpinskiTileMap_im, im_ofReal_add_mul_I]; ring)
    refine ⟨i, hi, j, hj, hij, z, ?_, hmap⟩
    rw [mem_sierpinskiCarpetStage_iff, re_ofReal_add_mul_I, im_ofReal_add_mul_I]
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, fun k hk ↦ ?_⟩
    rw [← sierpinskiTileMap_mem_sierpinskiHole_succ_iff (i := i) (j := j), hmap]
    exact hnot (k + 1) (Nat.succ_lt_succ hk)
  · rintro ⟨i, hi, j, hj, hij, z, hz, rfl⟩
    rw [mem_sierpinskiCarpetStage_iff] at hz ⊢
    obtain ⟨hre, him, hnot⟩ := hz
    have hi_le : (i : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ hi
    have hj_le : (j : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ hj
    have hi_nn : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hj_nn : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    refine ⟨⟨by rw [sierpinskiTileMap_re]; linarith, by rw [sierpinskiTileMap_re]; linarith⟩,
      ⟨by rw [sierpinskiTileMap_im]; linarith, by rw [sierpinskiTileMap_im]; linarith⟩,
      fun k hk ↦ ?_⟩
    cases k with
    | zero => exact sierpinskiTileMap_notMem_sierpinskiHole_zero hi hj hij hre him
    | succ k =>
      exact sierpinskiTileMap_mem_sierpinskiHole_succ_iff.not.mpr
        (hnot k (Nat.lt_of_succ_lt_succ hk))

private theorem mod_three_pow_div_three_pow_mod_three {m k : ℕ} (a : ℕ) (hk : k < m) :
    (a % 3 ^ m / 3 ^ k) % 3 = (a / 3 ^ k) % 3 := by
  have hm_eq : 3 ^ m = 3 ^ k * (3 * 3 ^ (m - (k + 1))) := by
    calc 3 ^ m = 3 ^ (k + 1 + (m - (k + 1))) := by
          rw [Nat.add_sub_of_le (Nat.succ_le_of_lt hk)]
    _ = 3 ^ k * (3 * 3 ^ (m - (k + 1))) := by ring
  have ha_eq : a = a % 3 ^ m + 3 ^ k * (3 * (3 ^ (m - (k + 1)) * (a / 3 ^ m))) := by
    calc a = 3 ^ m * (a / 3 ^ m) + a % 3 ^ m := (Nat.div_add_mod a (3 ^ m)).symm
    _ = a % 3 ^ m + 3 ^ k * (3 * (3 ^ (m - (k + 1)) * (a / 3 ^ m))) := by rw [hm_eq]; ring
  conv_rhs => rw [ha_eq]
  rw [Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]

private theorem isAdmissibleCarpetCell_succ_iff {m a b : ℕ} :
    IsAdmissibleCarpetCell (m + 1) a b ↔
      let i := a / 3 ^ m
      let j := b / 3 ^ m
      i < 3 ∧ j < 3 ∧ ¬ (i = 1 ∧ j = 1) ∧ IsAdmissibleCarpetCell m (a % 3 ^ m) (b % 3 ^ m) := by
  dsimp only
  rw [isAdmissibleCarpetCell_iff, isAdmissibleCarpetCell_iff]
  have hpow : 0 < 3 ^ m := by positivity
  refine ⟨?_, ?_⟩
  · rintro ⟨ha, hb, hadm⟩
    have hi : a / 3 ^ m < 3 :=
      (Nat.div_lt_iff_lt_mul hpow).mpr (by simpa [pow_succ, mul_comm] using ha)
    have hj : b / 3 ^ m < 3 :=
      (Nat.div_lt_iff_lt_mul hpow).mpr (by simpa [pow_succ, mul_comm] using hb)
    have hij : ¬ (a / 3 ^ m = 1 ∧ b / 3 ^ m = 1) := by
      simpa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using hadm m (Nat.lt_succ_self m)
    refine ⟨hi, hj, hij, Nat.mod_lt a hpow, Nat.mod_lt b hpow, fun k hk ↦ ?_⟩
    rw [mod_three_pow_div_three_pow_mod_three a hk, mod_three_pow_div_three_pow_mod_three b hk]
    exact hadm k (Nat.lt_succ_of_lt hk)
  · rintro ⟨hi, hj, hij, ha_mod, hb_mod, hadm⟩
    have hlt (x : ℕ) (hx_div : x / 3 ^ m < 3) (hx_mod : x % 3 ^ m < 3 ^ m) : x < 3 ^ (m + 1) := by
      calc x = 3 ^ m * (x / 3 ^ m) + x % 3 ^ m := (Nat.div_add_mod x (3 ^ m)).symm
      _ < 3 ^ m * (x / 3 ^ m) + 3 ^ m := Nat.add_lt_add_left hx_mod _
      _ ≤ 3 ^ m * 3 := by nlinarith
      _ = 3 ^ (m + 1) := by ring
    refine ⟨hlt a hi ha_mod, hlt b hj hb_mod, fun k hk ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk_lt | rfl
    · rw [← mod_three_pow_div_three_pow_mod_three a hk_lt,
        ← mod_three_pow_div_three_pow_mod_three b hk_lt]
      exact hadm k hk_lt
    · rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]

/-- Exact stage decomposition: `sierpinskiCarpetStage m` is the union of `carpetCell m a b`
over all admissible index pairs `(a, b)`. -/
theorem sierpinskiCarpetStage_eq_biUnion_carpetCell (m : ℕ) :
    sierpinskiCarpetStage m =
      ⋃ (a : ℕ) (b : ℕ) (_ : IsAdmissibleCarpetCell m a b), carpetCell m a b := by
  induction m with
  | zero =>
    ext z
    simp [sierpinskiCarpetStage_zero, isAdmissibleCarpetCell_zero_iff,
      carpetCell_zero_zero_zero]
  | succ m ih =>
    rw [sierpinskiCarpetStage_succ, ih]; ext z
    simp only [mem_iUnion, exists_prop, Set.image_iUnion]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hi, j, hj, hij, a, b, hadm, hz⟩
      rw [sierpinskiTileMap_image_carpetCell] at hz
      refine ⟨i * 3 ^ m + a, j * 3 ^ m + b, isAdmissibleCarpetCell_succ_iff.mpr ?_, hz⟩
      have hdiv (c x : ℕ) (hx : x < 3 ^ m) : (c * 3 ^ m + x) / 3 ^ m = c := by
        rw [mul_comm c, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hx, add_zero]
      have hmod (c x : ℕ) (hx : x < 3 ^ m) : (c * 3 ^ m + x) % 3 ^ m = x := by
        rw [mul_comm c, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
      dsimp only
      rw [hdiv i a hadm.1, hdiv j b hadm.2.1, hmod i a hadm.1, hmod j b hadm.2.1]
      exact ⟨hi, hj, hij, hadm⟩
    · rintro ⟨A, B, hAB, hz⟩
      obtain ⟨hi, hj, hij, hadm⟩ := isAdmissibleCarpetCell_succ_iff.mp hAB
      refine ⟨A / 3 ^ m, hi, B / 3 ^ m, hj, hij, A % 3 ^ m, B % 3 ^ m, hadm, ?_⟩
      rw [sierpinskiTileMap_image_carpetCell]
      have hAB_eq (X : ℕ) : X / 3 ^ m * 3 ^ m + X % 3 ^ m = X := by
        rw [mul_comm]; exact Nat.div_add_mod X (3 ^ m)
      rwa [hAB_eq A, hAB_eq B]

/-- Every admissible cell `carpetCell m a b` is contained in `sierpinskiCarpetStage m`. -/
theorem carpetCell_subset_sierpinskiCarpetStage {m a b : ℕ}
    (hadm : IsAdmissibleCarpetCell m a b) :
    carpetCell m a b ⊆ sierpinskiCarpetStage m := fun _ hz ↦ by
  rw [sierpinskiCarpetStage_eq_biUnion_carpetCell]
  exact mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨b, mem_iUnion.mpr ⟨hadm, hz⟩⟩⟩

/-- The topological frontier of any admissible cell `carpetCell m a b` lies entirely inside
`sierpinskiCarpet`. -/
theorem frontier_carpetCell_subset_sierpinskiCarpet {m a b : ℕ}
    (hadm : IsAdmissibleCarpetCell m a b) :
    frontier (carpetCell m a b) ⊆ sierpinskiCarpet := by
  intro z hz
  have hstage := mem_sierpinskiCarpetStage_iff.mp
    (carpetCell_subset_sierpinskiCarpetStage hadm ((isClosed_rectangle _ _).frontier_subset hz))
  rw [mem_sierpinskiCarpet_iff_re_im_and_notMem]
  refine ⟨hstage.1, hstage.2.1, fun k ↦ ?_⟩
  rcases lt_or_ge k m with hk | hmk
  · exact hstage.2.2 k hk
  · rw [carpetCell, frontier_rectangle, re_carpetCorner, re_carpetCorner,
      im_carpetCorner, im_carpetCorner] at hz
    rcases hz with hz_hor | hz_ver
    · rcases (mem_reProdIm.mp hz_hor).2 with him | him
      · exact notMem_sierpinskiHole_of_im_eq_div_pow (b := (b : ℤ)) hmk (by simpa using him)
      · exact notMem_sierpinskiHole_of_im_eq_div_pow (b := (b + 1 : ℤ)) hmk
          (by push_cast; simpa using him)
    · rcases (mem_reProdIm.mp hz_ver).1 with hre | hre
      · exact notMem_sierpinskiHole_of_re_eq_div_pow (a := (a : ℤ)) hmk (by simpa using hre)
      · exact notMem_sierpinskiHole_of_re_eq_div_pow (a := (a + 1 : ℤ)) hmk
          (by push_cast; simpa using hre)

private theorem isAdmissibleCarpetCell_mul_three_add {m a b i j : ℕ}
    (hadm : IsAdmissibleCarpetCell m a b) (hi : i < 3) (hj : j < 3) (hij : ¬ (i = 1 ∧ j = 1)) :
    IsAdmissibleCarpetCell (m + 1) (3 * a + i) (3 * b + j) := by
  rw [isAdmissibleCarpetCell_iff] at hadm ⊢
  obtain ⟨ha, hb, hnot⟩ := hadm
  have hexp : 3 ^ (m + 1) = 3 * 3 ^ m := by ring
  have hshift (c d k : ℕ) (hd : d < 3) : (3 * c + d) / 3 ^ (k + 1) = c / 3 ^ k := by
    rw [add_comm, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt hd, zero_add]
  refine ⟨by omega, by omega, fun k hk ↦ ?_⟩
  cases k with
  | zero =>
    have hai : ((3 * a + i) / 3 ^ 0) % 3 = i := by omega
    have hbj : ((3 * b + j) / 3 ^ 0) % 3 = j := by omega
    rwa [hai, hbj]
  | succ k => rw [hshift a i k hi, hshift b j k hj]; exact hnot k (Nat.lt_of_succ_lt_succ hk)

private theorem upperRight_mem_frontier_carpetCell (m a b : ℕ) :
    (((a + 1 : ℕ) : ℝ) / 3 ^ m + (((b + 1 : ℕ) : ℝ) / 3 ^ m) * I : ℂ) ∈
      frontier (carpetCell m a b) := by
  rw [carpetCell, frontier_rectangle, re_carpetCorner, re_carpetCorner,
    im_carpetCorner, im_carpetCorner]
  exact .inl (mem_reProdIm.mpr ⟨by rw [re_carpetCorner]; exact right_mem_uIcc,
    by rw [im_carpetCorner]; exact .inr rfl⟩)

/-- The interior of every admissible cell `carpetCell m a b` intersects `sierpinskiCarpet`,
witnessed by the inner corner `((3 * a + 1) / 3 ^ (m + 1)) + ((3 * b + 1) / 3 ^ (m + 1)) * I`. -/
theorem interior_carpetCell_inter_sierpinskiCarpet_nonempty {m a b : ℕ}
    (hadm : IsAdmissibleCarpetCell m a b) :
    (interior (carpetCell m a b) ∩ sierpinskiCarpet).Nonempty := by
  have hadm0 : IsAdmissibleCarpetCell (m + 1) (3 * a + 0) (3 * b + 0) :=
    isAdmissibleCarpetCell_mul_three_add hadm (by omega) (by omega) (by omega)
  let w : ℂ := ((3 * a + 0 + 1 : ℕ) : ℝ) / 3 ^ (m + 1) +
    (((3 * b + 0 + 1 : ℕ) : ℝ) / 3 ^ (m + 1)) * I
  have hw_carpet : w ∈ sierpinskiCarpet :=
    frontier_carpetCell_subset_sierpinskiCarpet hadm0 (upperRight_mem_frontier_carpetCell _ _ _)
  have hpow : (0 : ℝ) < 3 ^ m := by positivity
  have hpow1 : (0 : ℝ) < 3 ^ (m + 1) := by positivity
  have hexp : (3 : ℝ) ^ (m + 1) = 3 * 3 ^ m := by ring
  have hbounds (c : ℕ) :
      (c : ℝ) / 3 ^ m < ((3 * c + 0 + 1 : ℕ) : ℝ) / 3 ^ (m + 1) ∧
        ((3 * c + 0 + 1 : ℕ) : ℝ) / 3 ^ (m + 1) < ((c + 1 : ℕ) : ℝ) / 3 ^ m :=
    ⟨by rw [div_lt_div_iff₀ hpow hpow1, hexp]; push_cast; linarith,
     by rw [div_lt_div_iff₀ hpow1 hpow, hexp]; push_cast; linarith⟩
  have hre_le : (((a : ℝ) / 3 ^ m + ((b : ℝ) / 3 ^ m) * I : ℂ)).re ≤
      ((((a + 1 : ℕ) : ℝ) / 3 ^ m + (((b + 1 : ℕ) : ℝ) / 3 ^ m) * I : ℂ)).re := by
    rw [re_carpetCorner, re_carpetCorner]; gcongr; exact_mod_cast Nat.le_succ a
  have him_le : (((a : ℝ) / 3 ^ m + ((b : ℝ) / 3 ^ m) * I : ℂ)).im ≤
      ((((a + 1 : ℕ) : ℝ) / 3 ^ m + (((b + 1 : ℕ) : ℝ) / 3 ^ m) * I : ℂ)).im := by
    rw [im_carpetCorner, im_carpetCorner]; gcongr; exact_mod_cast Nat.le_succ b
  refine ⟨w, ?_, hw_carpet⟩
  rw [carpetCell, interior_rectangle hre_le him_le, re_carpetCorner, re_carpetCorner,
    im_carpetCorner, im_carpetCorner, mem_reProdIm, mem_Ioo, mem_Ioo,
    re_carpetCorner, im_carpetCorner]
  exact ⟨hbounds a, hbounds b⟩

end StageDecomposition

/-! ### Positive and negative membership witnesses -/

section Witnesses

/-- Positive witness: `0 ∈ sierpinskiCarpet`. -/
theorem zero_mem_sierpinskiCarpet : (0 : ℂ) ∈ sierpinskiCarpet := by
  refine frontier_carpetCell_subset_sierpinskiCarpet (isAdmissibleCarpetCell_zero_zero 0) ?_
  rw [carpetCell, frontier_rectangle, re_carpetCorner, re_carpetCorner,
    im_carpetCorner, im_carpetCorner]
  exact .inl (by rw [mem_reProdIm]; norm_num)

/-- Positive witness: `1 ∈ sierpinskiCarpet`. -/
theorem one_mem_sierpinskiCarpet : (1 : ℂ) ∈ sierpinskiCarpet := by
  refine frontier_carpetCell_subset_sierpinskiCarpet (isAdmissibleCarpetCell_zero_zero 0) ?_
  rw [carpetCell, frontier_rectangle, re_carpetCorner, re_carpetCorner,
    im_carpetCorner, im_carpetCorner]
  exact .inl (by rw [mem_reProdIm]; norm_num)

/-- Negative witness: the center `(1 / 2) + (1 / 2) * I` of the unit square does not belong to
`sierpinskiCarpet` (it is excised at stage `k = 0`). -/
theorem half_add_half_I_notMem_sierpinskiCarpet :
    (1 / 2 : ℂ) + (1 / 2 : ℂ) * I ∉ sierpinskiCarpet := by
  rw [mem_sierpinskiCarpet_iff_re_im_and_notMem]
  exact fun ⟨_, _, hnot⟩ ↦ hnot 0 ⟨0, 0, by simp; norm_num, by simp; norm_num,
    by simp; norm_num, by simp; norm_num⟩

end Witnesses

/-! ### Topological properties of the Sierpiński carpet -/

section TopologicalProperties

/-- `sierpinskiCarpet` is contained in the closed unit square `[0, 1] ×ℂ [0, 1]`. -/
theorem sierpinskiCarpet_subset_unitSquare :
    sierpinskiCarpet ⊆ Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (0 : ℝ) 1 := by
  intro z hz
  have hz0 := mem_sierpinskiCarpet_iff.mp hz 0
  rwa [sierpinskiCarpetStage_zero] at hz0

/-- `sierpinskiCarpet` is closed in `ℂ`. -/
theorem isClosed_sierpinskiCarpet : IsClosed sierpinskiCarpet :=
  isClosed_iInter isClosed_sierpinskiCarpetStage

/-- `sierpinskiCarpet` is compact in `ℂ`. -/
theorem isCompact_sierpinskiCarpet : IsCompact sierpinskiCarpet :=
  (isCompact_Icc.reProdIm isCompact_Icc).of_isClosed_subset
    isClosed_sierpinskiCarpet sierpinskiCarpet_subset_unitSquare

/-- Any two points `z, w ∈ carpetCell m a b` satisfy `dist z w ≤ 2 / 3 ^ m`. -/
theorem carpetCell_dist_le {m a b : ℕ} {z w : ℂ}
    (hz : z ∈ carpetCell m a b) (hw : w ∈ carpetCell m a b) :
    dist z w ≤ (2 : ℝ) / 3 ^ m := by
  rw [dist_eq_norm]
  rw [mem_carpetCell_iff] at hz hw
  have habs (x y : ℝ) (c : ℕ)
      (hx : (c : ℝ) / 3 ^ m ≤ x ∧ x ≤ ((c + 1 : ℕ) : ℝ) / 3 ^ m)
      (hy : (c : ℝ) / 3 ^ m ≤ y ∧ y ≤ ((c + 1 : ℕ) : ℝ) / 3 ^ m) : |x - y| ≤ 1 / 3 ^ m := by
    rw [abs_le]
    have hd : ((c + 1 : ℕ) : ℝ) / 3 ^ m - (c : ℝ) / 3 ^ m = 1 / 3 ^ m := by push_cast; ring
    exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  calc ‖z - w‖ ≤ |(z - w).re| + |(z - w).im| := norm_le_abs_re_add_abs_im (z - w)
  _ ≤ 1 / 3 ^ m + 1 / 3 ^ m :=
      add_le_add (habs z.re w.re a hz.1 hw.1) (habs z.im w.im b hz.2 hw.2)
  _ = (2 : ℝ) / 3 ^ m := by ring

/-- If `z₀ ∈ carpetCell m a b` and `1 / 3 ^ m < ρ / 2`, then `carpetCell m a b` is contained
in `Metric.ball z₀ ρ`. -/
theorem carpetCell_subset_ball {m a b : ℕ} {z₀ : ℂ} {ρ : ℝ}
    (hz₀ : z₀ ∈ carpetCell m a b) (hm : (1 : ℝ) / 3 ^ m < ρ / 2) :
    carpetCell m a b ⊆ Metric.ball z₀ ρ := fun _ hz ↦
  Metric.mem_ball.mpr ((carpetCell_dist_le hz hz₀).trans_lt
    (by have h2 : (2 : ℝ) / 3 ^ m = 1 / 3 ^ m + 1 / 3 ^ m := by { ring }; linarith))

/-- `sierpinskiCarpet` is nowhere dense in `ℂ`. -/
theorem isNowhereDense_sierpinskiCarpet : IsNowhereDense sierpinskiCarpet := by
  rw [isClosed_sierpinskiCarpet.isNowhereDense_iff]
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro z hz
  have hz_mem : z ∈ sierpinskiCarpet := interior_subset hz
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < r / 2)
    (by norm_num : (1 / 3 : ℝ) < 1)
  have hm_pow : (1 : ℝ) / 3 ^ m < r / 2 := by simpa [one_div_pow] using hm
  have hz_stage : z ∈ sierpinskiCarpetStage m := mem_sierpinskiCarpet_iff.mp hz_mem m
  rw [sierpinskiCarpetStage_eq_biUnion_carpetCell] at hz_stage
  simp only [mem_iUnion, exists_prop] at hz_stage
  obtain ⟨a, b, _, hcell⟩ := hz_stage
  let w : ℂ := (((3 * (a : ℝ) + 3 / 2) / 3 ^ (m + 1) : ℝ) : ℂ) +
    (((3 * (b : ℝ) + 3 / 2) / 3 ^ (m + 1) : ℝ) : ℂ) * I
  have hw_re : w.re = (3 * (a : ℝ) + 3 / 2) / 3 ^ (m + 1) := re_ofReal_add_mul_I _ _
  have hw_im : w.im = (3 * (b : ℝ) + 3 / 2) / 3 ^ (m + 1) := im_ofReal_add_mul_I _ _
  have hpow : (0 : ℝ) < 3 ^ m := by positivity
  have hpow1 : (0 : ℝ) < 3 ^ (m + 1) := by positivity
  have hexp : (3 : ℝ) ^ (m + 1) = 3 * 3 ^ m := by ring
  have hmid (c : ℕ) :
      ((c : ℝ) / 3 ^ m ≤ (3 * (c : ℝ) + 3 / 2) / 3 ^ (m + 1) ∧
        (3 * (c : ℝ) + 3 / 2) / 3 ^ (m + 1) ≤ ((c + 1 : ℕ) : ℝ) / 3 ^ m) ∧
      (3 * (c : ℤ) + 1 : ℝ) / 3 ^ (m + 1) < (3 * (c : ℝ) + 3 / 2) / 3 ^ (m + 1) ∧
      (3 * (c : ℝ) + 3 / 2) / 3 ^ (m + 1) < (3 * (c : ℤ) + 2 : ℝ) / 3 ^ (m + 1) :=
    ⟨⟨by rw [div_le_div_iff₀ hpow hpow1, hexp]; linarith,
      by rw [div_le_div_iff₀ hpow1 hpow, hexp]; push_cast; linarith⟩,
     by rw [div_lt_div_iff_of_pos_right hpow1]; push_cast; linarith,
     by rw [div_lt_div_iff_of_pos_right hpow1]; push_cast; linarith⟩
  have hw_cell : w ∈ carpetCell m a b := by
    rw [mem_carpetCell_iff, hw_re, hw_im]; exact ⟨(hmid a).1, (hmid b).1⟩
  have hw_carpet := mem_sierpinskiCarpet_iff_re_im_and_notMem.mp
    (hball (carpetCell_subset_ball hcell hm_pow hw_cell))
  exact hw_carpet.2.2 m ⟨a, b, hw_re ▸ (hmid a).2.1, hw_re ▸ (hmid a).2.2,
    hw_im ▸ (hmid b).2.1, hw_im ▸ (hmid b).2.2⟩

/-- All four corners `(0, 0)`, `(1, 0)`, `(0, 1)`, `(1, 1)` of the unit square belong to
`sierpinskiCarpetStage m` for every `m : ℕ`. -/
private theorem corners_mem_sierpinskiCarpetStage (m : ℕ) :
    (0 : ℂ) ∈ sierpinskiCarpetStage m ∧ (1 : ℂ) ∈ sierpinskiCarpetStage m ∧
      (I : ℂ) ∈ sierpinskiCarpetStage m ∧ (1 + I : ℂ) ∈ sierpinskiCarpetStage m := by
  have hfr : frontier (carpetCell 0 0 0) ⊆ sierpinskiCarpetStage m := fun z hz ↦
    mem_sierpinskiCarpet_iff.mp
      (frontier_carpetCell_subset_sierpinskiCarpet (isAdmissibleCarpetCell_zero_zero 0) hz) m
  have hrect : frontier (carpetCell 0 0 0) =
      [[(0 : ℝ), 1]] ×ℂ {(0 : ℝ), 1} ∪ {(0 : ℝ), 1} ×ℂ [[(0 : ℝ), 1]] := by
    simpa [carpetCell, re_carpetCorner, im_carpetCorner] using frontier_rectangle (0 : ℂ) (1 + I)
  refine ⟨hfr ?_, hfr ?_, hfr ?_, hfr ?_⟩ <;> rw [hrect] <;> (left; rw [mem_reProdIm]; norm_num)

/-- Every finite stage `sierpinskiCarpetStage m` is path-connected. -/
theorem isPathConnected_sierpinskiCarpetStage (m : ℕ) :
    IsPathConnected (sierpinskiCarpetStage m) := by
  induction m with
  | zero =>
    rw [sierpinskiCarpetStage_zero]
    have hrect : Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (0 : ℝ) 1 = Rectangle 0 (1 + I) := by simp [Rectangle]
    rw [hrect]
    exact (convex_rectangle 0 (1 + I)).isPathConnected ⟨0, by rw [← hrect, mem_reProdIm]; norm_num⟩
  | succ m ih =>
    obtain ⟨h00, h10, h01, _⟩ := corners_mem_sierpinskiCarpetStage m
    let T (i j : ℕ) : Set ℂ := sierpinskiTileMap i j '' sierpinskiCarpetStage m
    have hT (i j : ℕ) : IsPathConnected (T i j) := ih.image (continuous_sierpinskiTileMap i j)
    let U := ((((((T 0 0 ∪ T 1 0) ∪ T 2 0) ∪ T 2 1) ∪ T 2 2) ∪ T 1 2) ∪ T 0 2) ∪ T 0 1
    have hp : IsPathConnected U :=
      (((((((hT 0 0).union (hT 1 0) ⟨1 / 3, ⟨1, h10, by rw [sierpinskiTileMap]; norm_num⟩,
          ⟨0, h00, by rw [sierpinskiTileMap]; norm_num⟩⟩).union (hT 2 0)
        ⟨2 / 3, .inr ⟨1, h10, by rw [sierpinskiTileMap]; norm_num⟩,
          ⟨0, h00, by rw [sierpinskiTileMap]; norm_num⟩⟩).union (hT 2 1)
        ⟨2 / 3 + (1 / 3 : ℂ) * I, .inr ⟨I, h01, by rw [sierpinskiTileMap]; push_cast; ring⟩,
          ⟨0, h00, by rw [sierpinskiTileMap]; push_cast; ring⟩⟩).union (hT 2 2)
        ⟨2 / 3 + (2 / 3 : ℂ) * I, .inr ⟨I, h01, by rw [sierpinskiTileMap]; push_cast; ring⟩,
          ⟨0, h00, by rw [sierpinskiTileMap]; push_cast; ring⟩⟩).union (hT 1 2)
        ⟨2 / 3 + (2 / 3 : ℂ) * I, .inr ⟨0, h00, by rw [sierpinskiTileMap]; push_cast; ring⟩,
          ⟨1, h10, by rw [sierpinskiTileMap]; push_cast; ring⟩⟩).union (hT 0 2)
        ⟨1 / 3 + (2 / 3 : ℂ) * I, .inr ⟨0, h00, by rw [sierpinskiTileMap]; push_cast; ring⟩,
          ⟨1, h10, by rw [sierpinskiTileMap]; push_cast; ring⟩⟩).union (hT 0 1)
        ⟨(1 / 3 : ℂ) * I + (1 / 3 : ℂ) * I,
          .inr ⟨0, h00, by rw [sierpinskiTileMap]; push_cast; ring⟩,
          ⟨I, h01, by rw [sierpinskiTileMap]; push_cast; ring⟩⟩
    have heq : sierpinskiCarpetStage (m + 1) = U := by
      rw [sierpinskiCarpetStage_succ]; ext z
      simp only [mem_iUnion, exists_prop, U, T, mem_union]
      constructor
      · rintro ⟨i, hi, j, hj, hij, hz⟩
        have h8 : (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 0) ∨ (i = 2 ∧ j = 1) ∨
            (i = 2 ∧ j = 2) ∨ (i = 1 ∧ j = 2) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 1) := by omega
        rcases h8 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl hz))))))
        · exact .inl (.inl (.inl (.inl (.inl (.inl (.inr hz))))))
        · exact .inl (.inl (.inl (.inl (.inl (.inr hz)))))
        · exact .inl (.inl (.inl (.inl (.inr hz))))
        · exact .inl (.inl (.inl (.inr hz)))
        · exact .inl (.inl (.inr hz))
        · exact .inl (.inr hz)
        · exact .inr hz
      · rintro (((((((hz | hz) | hz) | hz) | hz) | hz) | hz) | hz)
        · exact ⟨0, by omega, 0, by omega, by omega, hz⟩
        · exact ⟨1, by omega, 0, by omega, by omega, hz⟩
        · exact ⟨2, by omega, 0, by omega, by omega, hz⟩
        · exact ⟨2, by omega, 1, by omega, by omega, hz⟩
        · exact ⟨2, by omega, 2, by omega, by omega, hz⟩
        · exact ⟨1, by omega, 2, by omega, by omega, hz⟩
        · exact ⟨0, by omega, 2, by omega, by omega, hz⟩
        · exact ⟨0, by omega, 1, by omega, by omega, hz⟩
    rwa [heq]

/-- Every finite stage `sierpinskiCarpetStage m` is connected. -/
theorem isConnected_sierpinskiCarpetStage (m : ℕ) :
    IsConnected (sierpinskiCarpetStage m) :=
  (isPathConnected_sierpinskiCarpetStage m).isConnected

private theorem isPathConnected_frontier_rectangle {u v : ℂ} :
    IsPathConnected (frontier (Rectangle u v)) := by
  have h1 : segment ℝ u ((v.re : ℂ) + (u.im : ℂ) * I) = [[u.re, v.re]] ×ℂ {u.im} := by
    simpa using segment_eq_reProdIm_of_im_eq (u := u) (v := (v.re : ℂ) + (u.im : ℂ) * I) (by simp)
  have h2 : segment ℝ ((v.re : ℂ) + (u.im : ℂ) * I) v = {v.re} ×ℂ [[u.im, v.im]] := by
    simpa using segment_eq_reProdIm_of_re_eq (u := (v.re : ℂ) + (u.im : ℂ) * I) (v := v) (by simp)
  have h3 : segment ℝ ((u.re : ℂ) + (v.im : ℂ) * I) v = [[u.re, v.re]] ×ℂ {v.im} := by
    simpa using segment_eq_reProdIm_of_im_eq (u := (u.re : ℂ) + (v.im : ℂ) * I) (v := v) (by simp)
  have h4 : segment ℝ u ((u.re : ℂ) + (v.im : ℂ) * I) = {u.re} ×ℂ [[u.im, v.im]] := by
    simpa using segment_eq_reProdIm_of_re_eq (u := u) (v := (u.re : ℂ) + (v.im : ℂ) * I) (by simp)
  have hfr : frontier (Rectangle u v) =
      segment ℝ u ((v.re : ℂ) + (u.im : ℂ) * I) ∪ segment ℝ ((v.re : ℂ) + (u.im : ℂ) * I) v ∪
      segment ℝ ((u.re : ℂ) + (v.im : ℂ) * I) v ∪ segment ℝ u ((u.re : ℂ) + (v.im : ℂ) * I) := by
    rw [frontier_rectangle, h1, h2, h3, h4]
    ext z; simp only [mem_union, mem_reProdIm, mem_insert_iff, mem_singleton_iff]; tauto
  rw [hfr]
  exact ((((convex_segment u ((v.re : ℂ) + (u.im : ℂ) * I)).isPathConnected
      ⟨u, left_mem_segment _ _ _⟩).union
    ((convex_segment ((v.re : ℂ) + (u.im : ℂ) * I) v).isPathConnected
      ⟨v, right_mem_segment _ _ _⟩)
    ⟨(v.re : ℂ) + (u.im : ℂ) * I, right_mem_segment _ _ _, left_mem_segment _ _ _⟩).union
    ((convex_segment ((u.re : ℂ) + (v.im : ℂ) * I) v).isPathConnected
      ⟨v, right_mem_segment _ _ _⟩)
    ⟨v, .inr (right_mem_segment _ _ _), right_mem_segment _ _ _⟩).union
    ((convex_segment u ((u.re : ℂ) + (v.im : ℂ) * I)).isPathConnected
      ⟨u, left_mem_segment _ _ _⟩)
    ⟨u, .inl (.inl (left_mem_segment _ _ _)), left_mem_segment _ _ _⟩

private theorem lowerLeft_mem_frontier_carpetCell (m a b : ℕ) :
    ((a : ℝ) / 3 ^ m + ((b : ℝ) / 3 ^ m) * I : ℂ) ∈ frontier (carpetCell m a b) := by
  rw [carpetCell, frontier_rectangle, re_carpetCorner, re_carpetCorner,
    im_carpetCorner, im_carpetCorner]
  exact .inl (mem_reProdIm.mpr ⟨by rw [re_carpetCorner]; exact left_mem_uIcc,
    by rw [im_carpetCorner]; exact .inl rfl⟩)

private theorem subcell_coord_bounds {m c d : ℕ} (hd : d ≤ 3) :
    (c : ℝ) / 3 ^ m ≤ ((3 * c + d : ℕ) : ℝ) / 3 ^ (m + 1) ∧
      ((3 * c + d : ℕ) : ℝ) / 3 ^ (m + 1) ≤ ((c + 1 : ℕ) : ℝ) / 3 ^ m := by
  have hpow : (0 : ℝ) < 3 ^ m := by positivity
  have hpow1 : (0 : ℝ) < 3 ^ (m + 1) := by positivity
  have hexp : (3 : ℝ) ^ (m + 1) = 3 * 3 ^ m := by ring
  have hd_le : (d : ℝ) ≤ 3 := by exact_mod_cast hd
  have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  exact ⟨by rw [div_le_div_iff₀ hpow hpow1, hexp]; push_cast; nlinarith,
    by rw [div_le_div_iff₀ hpow1 hpow, hexp]; push_cast; nlinarith⟩

private theorem carpetCell_succ_subset {m a b i j : ℕ} (hi : i < 3) (hj : j < 3) :
    carpetCell (m + 1) (3 * a + i) (3 * b + j) ⊆ carpetCell m a b := fun _ hw ↦ by
  rw [mem_carpetCell_iff] at hw ⊢
  have ha0 := subcell_coord_bounds (m := m) (c := a) (Nat.le_of_lt hi)
  have ha1 := subcell_coord_bounds (m := m) (c := a) (d := i + 1) (by omega)
  have hb0 := subcell_coord_bounds (m := m) (c := b) (Nat.le_of_lt hj)
  have hb1 := subcell_coord_bounds (m := m) (c := b) (d := j + 1) (by omega)
  exact ⟨⟨ha0.1.trans hw.1.1, hw.1.2.trans (by simpa [add_assoc] using ha1.2)⟩,
    ⟨hb0.1.trans hw.2.1, hw.2.2.trans (by simpa [add_assoc] using hb1.2)⟩⟩

private theorem isPathConnected_carpetCell_frontier_union_subcell {m a b i j : ℕ}
    (hi : i < 3) (hj : j < 3) (hij : ¬ (i = 1 ∧ j = 1)) :
    IsPathConnected
      (frontier (carpetCell m a b) ∪ frontier (carpetCell (m + 1) (3 * a + i) (3 * b + j))) := by
  refine isPathConnected_frontier_rectangle.union isPathConnected_frontier_rectangle ?_
  have hexp : (3 : ℝ) ^ (m + 1) = 3 * 3 ^ m := by ring
  have hcases : i = 0 ∨ i = 2 ∨ j = 0 ∨ j = 2 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · refine ⟨((3 * a + 0 : ℕ) : ℝ) / 3 ^ (m + 1) + (((3 * b + j : ℕ) : ℝ) / 3 ^ (m + 1)) * I,
      ?_, lowerLeft_mem_frontier_carpetCell _ _ _⟩
    rw [frontier_rectangle, re_carpetCorner, re_carpetCorner, im_carpetCorner, im_carpetCorner]
    have hb := subcell_coord_bounds (m := m) (c := b) (Nat.le_of_lt hj)
    have hre : ((3 * a + 0 : ℕ) : ℝ) / 3 ^ (m + 1) = (a : ℝ) / 3 ^ m := by
      rw [hexp]; push_cast; field_simp; ring
    exact .inr (mem_reProdIm.mpr ⟨by rw [re_carpetCorner]; exact .inl hre,
      by rw [im_carpetCorner, uIcc_of_le (hb.1.trans hb.2)]; exact hb⟩)
  · refine ⟨((3 * a + 2 + 1 : ℕ) : ℝ) / 3 ^ (m + 1) +
        (((3 * b + j + 1 : ℕ) : ℝ) / 3 ^ (m + 1)) * I,
      ?_, upperRight_mem_frontier_carpetCell _ _ _⟩
    rw [frontier_rectangle, re_carpetCorner, re_carpetCorner, im_carpetCorner, im_carpetCorner]
    have hb := subcell_coord_bounds (m := m) (c := b) (d := j + 1) (by omega)
    have hre : ((3 * a + 2 + 1 : ℕ) : ℝ) / 3 ^ (m + 1) = ((a + 1 : ℕ) : ℝ) / 3 ^ m := by
      rw [hexp]; push_cast; field_simp; ring
    exact .inr (mem_reProdIm.mpr ⟨by rw [re_carpetCorner]; exact .inr hre,
      by rw [im_carpetCorner, uIcc_of_le (hb.1.trans hb.2)]; simpa [add_assoc] using hb⟩)
  · refine ⟨((3 * a + i : ℕ) : ℝ) / 3 ^ (m + 1) + (((3 * b + 0 : ℕ) : ℝ) / 3 ^ (m + 1)) * I,
      ?_, lowerLeft_mem_frontier_carpetCell _ _ _⟩
    rw [frontier_rectangle, re_carpetCorner, re_carpetCorner, im_carpetCorner, im_carpetCorner]
    have ha := subcell_coord_bounds (m := m) (c := a) (Nat.le_of_lt hi)
    have him : ((3 * b + 0 : ℕ) : ℝ) / 3 ^ (m + 1) = (b : ℝ) / 3 ^ m := by
      rw [hexp]; push_cast; field_simp; ring
    exact .inl (mem_reProdIm.mpr ⟨by rw [re_carpetCorner, uIcc_of_le (ha.1.trans ha.2)]; exact ha,
      by rw [im_carpetCorner]; exact .inl him⟩)
  · refine ⟨((3 * a + i + 1 : ℕ) : ℝ) / 3 ^ (m + 1) +
        (((3 * b + 2 + 1 : ℕ) : ℝ) / 3 ^ (m + 1)) * I,
      ?_, upperRight_mem_frontier_carpetCell _ _ _⟩
    rw [frontier_rectangle, re_carpetCorner, re_carpetCorner, im_carpetCorner, im_carpetCorner]
    have ha := subcell_coord_bounds (m := m) (c := a) (d := i + 1) (by omega)
    have him : ((3 * b + 2 + 1 : ℕ) : ℝ) / 3 ^ (m + 1) = ((b + 1 : ℕ) : ℝ) / 3 ^ m := by
      rw [hexp]; push_cast; field_simp; ring
    exact .inl (mem_reProdIm.mpr
      ⟨by rw [re_carpetCorner, uIcc_of_le (ha.1.trans ha.2)]; simpa [add_assoc] using ha,
        by rw [im_carpetCorner]; exact .inr him⟩)

private theorem exists_admissible_subcell {m a b : ℕ} {z : ℂ}
    (hz : z ∈ sierpinskiCarpet) (hcell : z ∈ carpetCell m a b) :
    ∃ i < 3, ∃ j < 3, ¬ (i = 1 ∧ j = 1) ∧ z ∈ carpetCell (m + 1) (3 * a + i) (3 * b + j) := by
  rw [mem_carpetCell_iff] at hcell
  rw [mem_sierpinskiCarpet_iff_re_im_and_notMem] at hz
  have hpow : (0 : ℝ) < 3 ^ m := by positivity
  have hpow1 : (0 : ℝ) < 3 ^ (m + 1) := by positivity
  have hexp : (3 : ℝ) ^ (m + 1) = 3 * 3 ^ m := by ring
  have hunit (t : ℝ) (c : ℕ) (ht : (c : ℝ) / 3 ^ m ≤ t ∧ t ≤ ((c + 1 : ℕ) : ℝ) / 3 ^ m) :
      0 ≤ t * 3 ^ m - c ∧ t * 3 ^ m - c ≤ 1 := by
    have h1 := (div_le_iff₀ hpow).mp ht.1; have h2 := (le_div_iff₀ hpow).mp ht.2
    push_cast at h2; exact ⟨by linarith, by linarith⟩
  have hnot_mid : ¬ (1 / 3 < z.re * 3 ^ m - a ∧ z.re * 3 ^ m - a < 2 / 3 ∧
      1 / 3 < z.im * 3 ^ m - b ∧ z.im * 3 ^ m - b < 2 / 3) := fun ⟨hx1, hx2, hy1, hy2⟩ ↦
    hz.2.2 m ⟨a, b, (div_lt_iff₀ hpow1).mpr (by rw [hexp]; push_cast; nlinarith),
      (lt_div_iff₀ hpow1).mpr (by rw [hexp]; push_cast; nlinarith),
      (div_lt_iff₀ hpow1).mpr (by rw [hexp]; push_cast; nlinarith),
      (lt_div_iff₀ hpow1).mpr (by rw [hexp]; push_cast; nlinarith)⟩
  obtain ⟨i, hi, j, hj, hij, hxi, hyj⟩ :=
    exists_tile_coords_of_mem_unitSquare (hunit z.re a hcell.1) (hunit z.im b hcell.2) hnot_mid
  exact ⟨i, hi, j, hj, hij, mem_carpetCell_iff.mpr
    ⟨⟨(div_le_iff₀ hpow1).mpr (by rw [hexp]; push_cast; nlinarith),
      (le_div_iff₀ hpow1).mpr (by rw [hexp]; push_cast; nlinarith)⟩,
     ⟨(div_le_iff₀ hpow1).mpr (by rw [hexp]; push_cast; nlinarith),
      (le_div_iff₀ hpow1).mpr (by rw [hexp]; push_cast; nlinarith)⟩⟩⟩

/-- Uniform-limit infinite path concatenation: if `(p m)` is a sequence in a closed set `F`
and each `(p m, p (m + 1))` is joined inside `S m ⊆ F` with `dist w z ≤ B m` on `S m` where
`B` is antitone and tends to `0`, then `p 0` is joined to `z` in `F`. -/
private theorem joinedIn_of_seq_tendsto {F : Set ℂ} {p : ℕ → ℂ} {z : ℂ} (S : ℕ → Set ℂ)
    (B : ℕ → ℝ) (hF : IsClosed F) (hS_sub : ∀ m, S m ⊆ F)
    (hjoin : ∀ m, JoinedIn (S m) (p m) (p (m + 1)))
    (hdiam : ∀ m, ∀ w ∈ S m, dist w z ≤ B m)
    (hB_anti : Antitone B) (hB : Tendsto B atTop (𝓝 0)) :
    JoinedIn F (p 0) z := by
  classical
  choose γ hγ using hjoin
  let tPt (m : ℕ) : ℝ := 1 - (1 / 2 : ℝ) ^ m
  let g : ℕ → ℝ → ℂ := fun n ↦ Nat.rec (fun _ ↦ p 0)
    (fun N prev t ↦ if t ≤ tPt N then prev t
      else (γ N).extend ((t - tPt N) / (tPt (N + 1) - tPt N))) n
  have hg_zero_step (t : ℝ) : g 0 t = p 0 := rfl
  have hg_succ (N : ℕ) (t : ℝ) : g (N + 1) t = if t ≤ tPt N then g N t
      else (γ N).extend ((t - tPt N) / (tPt (N + 1) - tPt N)) := rfl
  have hg_zero (N : ℕ) : g N 0 = p 0 := by
    induction N with
    | zero => rfl
    | succ N ih =>
      have ht0 : (0 : ℝ) ≤ tPt N := by
        dsimp only [tPt]
        have hp : (1 / 2 : ℝ) ^ N ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
        linarith
      simp only [hg_succ, ht0, ↓reduceIte, ih]
  have hg_end (N : ℕ) {t : ℝ} (ht : tPt N ≤ t) : g N t = p N := by
    cases N with
    | zero => rfl
    | succ N =>
      have hlt : tPt N < tPt (N + 1) := by
        dsimp only [tPt]
        have hp : (1 / 2 : ℝ) ^ (N + 1) < (1 / 2 : ℝ) ^ N :=
          pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) (Nat.lt_succ_self N)
        linarith
      have hnot : ¬ t ≤ tPt N := not_le.mpr (lt_of_lt_of_le hlt ht)
      simp only [hg_succ, hnot, ↓reduceIte]
      exact (γ N).extend_of_one_le (by rw [one_le_div (sub_pos.mpr hlt)]; linarith)
  have hg_cont (N : ℕ) : Continuous (g N) := by
    induction N with
    | zero => exact continuous_const
    | succ N ih =>
      change Continuous fun t ↦ if t ≤ tPt N then g N t
        else (γ N).extend ((t - tPt N) / (tPt (N + 1) - tPt N))
      refine Continuous.if_le ih ((γ N).continuous_extend.comp (by fun_prop))
        continuous_id continuous_const fun t ht ↦ ?_
      rw [ht, hg_end N le_rfl, sub_self, zero_div, (γ N).extend_zero]
  have hg_mem_S (N : ℕ) {t : ℝ} (ht : tPt N ≤ t) : g (N + 1) t ∈ S N := by
    rw [hg_succ]; split_ifs with hle
    · rw [le_antisymm hle ht, hg_end N le_rfl]; simpa using hγ N 0
    · obtain ⟨u, hu⟩ : (γ N).extend ((t - tPt N) / (tPt (N + 1) - tPt N)) ∈ range (γ N) := by
        rw [← Path.extend_range]; exact mem_range_self _
      exact hu ▸ hγ N u
  have hg_mem_F (N : ℕ) (t : ℝ) : g N t ∈ F := by
    induction N with
    | zero => rw [hg_zero_step]; exact hS_sub 0 (by simpa using hγ 0 0)
    | succ N ih =>
      by_cases hle : t ≤ tPt N
      · simp only [hg_succ, hle, ↓reduceIte]; exact ih
      · exact hS_sub N (hg_mem_S N (le_of_not_ge hle))
  have hg_agree {N M : ℕ} (hNM : N ≤ M) {t : ℝ} (ht : t ≤ tPt N) : g M t = g N t := by
    induction M, hNM using Nat.le_induction with
    | base => rfl
    | succ M hNM ih =>
      have hle : t ≤ tPt M := ht.trans (by
        dsimp only [tPt]
        linarith [pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by positivity) (by norm_num) hNM])
      simp only [hg_succ, hle, ↓reduceIte, ih]
  have hg_tail_dist {N M : ℕ} (hNM : N ≤ M) {t : ℝ} (ht : tPt N ≤ t) :
      dist (g M t) z ≤ B N := by
    induction M with
    | zero =>
      obtain rfl : N = 0 := Nat.eq_zero_of_le_zero hNM
      rw [hg_zero_step]; exact hdiam 0 (p 0) (by simpa using hγ 0 0)
    | succ M ih =>
      rcases eq_or_lt_of_le hNM with rfl | hlt
      · rw [hg_end (M + 1) ht]; exact hdiam (M + 1) _ (by simpa using hγ (M + 1) 0)
      · by_cases hle : t ≤ tPt M
        · simp only [hg_succ, hle, ↓reduceIte]; exact ih (Nat.le_of_lt_succ hlt)
        · exact (hdiam M _ (hg_mem_S M (le_of_not_ge hle))).trans
            (hB_anti (Nat.le_of_lt_succ hlt))
  have hcauchy : UniformCauchySeqOn g atTop univ := by
    rw [Metric.uniformCauchySeqOn_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hB).2 (ε / 2) (half_pos hε))
    refine ⟨N, fun m hm n hn t _ ↦ ?_⟩
    by_cases ht : t ≤ tPt N
    · rw [hg_agree hm ht, hg_agree hn ht, dist_self]; exact hε
    · calc dist (g m t) (g n t) ≤ dist (g m t) z + dist (g n t) z := dist_triangle_right _ _ _
      _ ≤ B N + B N := add_le_add (hg_tail_dist hm (le_of_not_ge ht))
          (hg_tail_dist hn (le_of_not_ge ht))
      _ < ε / 2 + ε / 2 := add_lt_add (hN N le_rfl) (hN N le_rfl)
      _ = ε := add_halves ε
  have hptwise (t : ℝ) : ∃ y : ℂ, Tendsto (fun N ↦ g N t) atTop (𝓝 y) := by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp hcauchy ε hε
    exact ⟨N, fun m hm n hn ↦ hN m hm n hn t (mem_univ t)⟩
  choose f hf_tendsto using hptwise
  have hunif : TendstoUniformly g f atTop :=
    tendstoUniformlyOn_univ.mp (hcauchy.tendstoUniformlyOn_of_tendsto fun t _ ↦ hf_tendsto t)
  have hf_cont : Continuous f :=
    hunif.continuous (Eventually.frequently (Eventually.of_forall hg_cont))
  have hf_zero : f 0 = p 0 :=
    tendsto_nhds_unique (hf_tendsto 0) (by simpa only [hg_zero] using tendsto_const_nhds)
  have hf_one : f 1 = z := by
    refine tendsto_nhds_unique (hf_tendsto 1) (tendsto_iff_dist_tendsto_zero.mpr ?_)
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun N ↦ hg_tail_dist le_rfl ?_) hB
    dsimp only [tPt]; linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) N]
  have hf_mem (t : ℝ) : f t ∈ F :=
    hF.mem_of_tendsto (hf_tendsto t) (Eventually.of_forall fun N ↦ hg_mem_F N t)
  exact JoinedIn.ofLine hf_cont.continuousOn hf_zero hf_one
    (by rintro _ ⟨t, _, rfl⟩; exact hf_mem t)

/-- **Path-connectedness of the planar Sierpiński carpet**: every two points of
`sierpinskiCarpet` can be joined by a continuous path inside `sierpinskiCarpet`. -/
theorem isPathConnected_sierpinskiCarpet : IsPathConnected sierpinskiCarpet := by
  refine ⟨0, zero_mem_sierpinskiCarpet, fun z hz ↦ ?_⟩
  have h0_cell : z ∈ carpetCell 0 0 0 := by
    rw [carpetCell_zero_zero_zero]; exact sierpinskiCarpet_subset_unitSquare hz
  let step (m : ℕ) (st : {ab : ℕ × ℕ // IsAdmissibleCarpetCell m ab.1 ab.2 ∧
      z ∈ carpetCell m ab.1 ab.2}) :
      {ab : ℕ × ℕ // IsAdmissibleCarpetCell (m + 1) ab.1 ab.2 ∧
        z ∈ carpetCell (m + 1) ab.1 ab.2} :=
    let hex := exists_admissible_subcell hz st.property.2
    let hi_spec := Classical.choose_spec hex
    let hj_spec := Classical.choose_spec hi_spec.2
    ⟨(3 * st.val.1 + Classical.choose hex, 3 * st.val.2 + Classical.choose hi_spec.2),
      isAdmissibleCarpetCell_mul_three_add st.property.1 hi_spec.1 hj_spec.1 hj_spec.2.1,
        hj_spec.2.2⟩
  let cellSeq : ∀ m : ℕ, {ab : ℕ × ℕ // IsAdmissibleCarpetCell m ab.1 ab.2 ∧
      z ∈ carpetCell m ab.1 ab.2} :=
    Nat.rec ⟨(0, 0), isAdmissibleCarpetCell_zero_zero 0, h0_cell⟩ step
  let a (m : ℕ) : ℕ := (cellSeq m).val.1
  let b (m : ℕ) : ℕ := (cellSeq m).val.2
  let p (m : ℕ) : ℂ := (a m : ℝ) / 3 ^ m + ((b m : ℝ) / 3 ^ m) * I
  let S (m : ℕ) : Set ℂ :=
    frontier (carpetCell m (a m) (b m)) ∪ frontier (carpetCell (m + 1) (a (m + 1)) (b (m + 1)))
  have hp0 : p 0 = 0 := by change ((0 : ℕ) : ℝ) / 3 ^ 0 + (((0 : ℕ) : ℝ) / 3 ^ 0) * I = 0; simp
  rw [← hp0]
  refine joinedIn_of_seq_tendsto S (fun m ↦ 2 * (1 / 3 : ℝ) ^ m)
    isClosed_sierpinskiCarpet ?_ ?_ ?_ ?_ ?_
  · exact fun m ↦ union_subset (frontier_carpetCell_subset_sierpinskiCarpet (cellSeq m).property.1)
      (frontier_carpetCell_subset_sierpinskiCarpet (cellSeq (m + 1)).property.1)
  · intro m
    let hi_spec := Classical.choose_spec (exists_admissible_subcell hz (cellSeq m).property.2)
    let hj_spec := Classical.choose_spec hi_spec.2
    exact (isPathConnected_carpetCell_frontier_union_subcell hi_spec.1 hj_spec.1
      hj_spec.2.1).joinedIn (p m) (.inl (lowerLeft_mem_frontier_carpetCell m (a m) (b m)))
      (p (m + 1)) (.inr (lowerLeft_mem_frontier_carpetCell (m + 1) (a (m + 1)) (b (m + 1))))
  · intro m w hw
    let hi_spec := Classical.choose_spec (exists_admissible_subcell hz (cellSeq m).property.2)
    let hj_spec := Classical.choose_spec hi_spec.2
    have hw_cell : w ∈ carpetCell m (a m) (b m) :=
      hw.elim (fun hw1 ↦ (isClosed_rectangle _ _).frontier_subset hw1) fun hw2 ↦
        carpetCell_succ_subset hi_spec.1 hj_spec.1 ((isClosed_rectangle _ _).frontier_subset hw2)
    simpa [one_div_pow, div_eq_mul_inv] using carpetCell_dist_le hw_cell (cellSeq m).property.2
  · exact fun m n hmn ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by positivity) (by norm_num) hmn) (by positivity)
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (by norm_num : (1 / 3 : ℝ) < 1)).const_mul 2

/-- The planar Sierpiński carpet `sierpinskiCarpet` is connected (and hence a continuum). -/
theorem isConnected_sierpinskiCarpet : IsConnected sierpinskiCarpet :=
  isPathConnected_sierpinskiCarpet.isConnected

end TopologicalProperties

/-! ### Local closed-frame theorem -/

section LocalFrame

/-- **Local closed-frame theorem for the Sierpiński carpet**: for every point
`z₀ ∈ sierpinskiCarpet` and every radius `ρ > 0`, there exists a non-degenerate axis-aligned
rectangle `Complex.Rectangle u v ⊆ Metric.ball z₀ ρ` whose boundary `frontier (Rectangle u v)`
lies completely inside `sierpinskiCarpet` and whose interior `interior (Rectangle u v)` meets
`sierpinskiCarpet`. -/
theorem sierpinskiCarpet_exists_rectangle_frontier_subset
    (z₀ : ℂ) (hz₀ : z₀ ∈ sierpinskiCarpet) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ u v : ℂ, u.re < v.re ∧ u.im < v.im ∧
      Complex.Rectangle u v ⊆ Metric.ball z₀ ρ ∧
      frontier (Complex.Rectangle u v) ⊆ sierpinskiCarpet ∧
      (interior (Complex.Rectangle u v) ∩ sierpinskiCarpet).Nonempty := by
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ρ / 2)
    (by norm_num : (1 / 3 : ℝ) < 1)
  have hm_pow : (1 : ℝ) / 3 ^ m < ρ / 2 := by simpa [one_div_pow] using hm
  have hz_stage : z₀ ∈ sierpinskiCarpetStage m := mem_sierpinskiCarpet_iff.mp hz₀ m
  rw [sierpinskiCarpetStage_eq_biUnion_carpetCell] at hz_stage
  simp only [mem_iUnion, exists_prop] at hz_stage
  obtain ⟨a, b, hadm, hz_cell⟩ := hz_stage
  refine ⟨(a : ℝ) / 3 ^ m + ((b : ℝ) / 3 ^ m) * I,
    ((a + 1 : ℕ) : ℝ) / 3 ^ m + (((b + 1 : ℕ) : ℝ) / 3 ^ m) * I, ?_, ?_,
    carpetCell_subset_ball hz_cell hm_pow,
    frontier_carpetCell_subset_sierpinskiCarpet hadm,
    interior_carpetCell_inter_sierpinskiCarpet_nonempty hadm⟩
  · rw [re_carpetCorner, re_carpetCorner]; gcongr; exact_mod_cast Nat.lt_succ_self a
  · rw [im_carpetCorner, im_carpetCorner]; gcongr; exact_mod_cast Nat.lt_succ_self b

end LocalFrame

end Complex
