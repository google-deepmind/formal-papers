module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Schedule-Indexed Anisotropic Dyadic Boxes, Content, Frostman Pushdown, and Grid Tilings

Develops schedule-indexed anisotropic dyadic decompositions on `[0, 1) × [0, 1)^d` in
`WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))`, weighted anisotropic dyadic content, the tree-pushdown
Frostman lemma on compact sets, global anisotropic and spatial grid tilings, and sharpness
witnesses.

## Main declarations

- Boxes & content: `MeasureTheory.AnisoDyadicBox`, `MeasureTheory.anisoHalfOpenUnitCube`,
  `MeasureTheory.AnisoDyadicBox.toSet`, `MeasureTheory.AnisoDyadicBox.root`,
  `MeasureTheory.AnisoDyadicBox.ofPoint`, `MeasureTheory.AnisoDyadicBox.ancestor`,
  `MeasureTheory.AnisoDyadicBox.dichotomy`,
  `MeasureTheory.AnisoDyadicBox.exists_pairwiseDisjoint_subcover`,
  `MeasureTheory.anisoDyadicContent`, `MeasureTheory.anisoDyadicContent_iUnion_of_monotone`.
- Frostman pushdown: `MeasureTheory.exists_anisoFrostmanMeasure_of_isCompact_closedBox`,
  `MeasureTheory.exists_anisoFrostmanMeasure_of_isCompact`.
- Global grids: `MeasureTheory.anisoGridCell`, `MeasureTheory.pairwiseDisjoint_anisoGridCell`,
  `MeasureTheory.iUnion_anisoGridCell_eq_univ`, `MeasureTheory.card_anisoGridCell_near_le`,
  `MeasureTheory.spaceGridCell`, `MeasureTheory.pairwiseDisjoint_spaceGridCell`,
  `MeasureTheory.iUnion_spaceGridCell_eq_univ`,
  `MeasureTheory.exists_finset_spaceGridCell_translate_cover`,
  `MeasureTheory.exists_finset_spaceGridCell_add_closedBall_cover`.
- Witnesses: `MeasureTheory.one_le_anisoDyadicContent_volume`,
  `MeasureTheory.anisoDyadicContent_halfOpenUnitCube_pos`,
  `MeasureTheory.anisoDyadicContent_singleton_eq_zero`.

## References

* Peter Kern, Leonard Pleschberger, *Parabolic Fractal Geometry of Stable L\'evy Processes with
  Drift*, arXiv:2312.13800 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped ENNReal NNReal Pointwise Topology MeasureTheory

namespace MeasureTheory

/-! ### Schedule-Indexed Anisotropic Dyadic Boxes -/

section AnisoDyadicBoxes

/-- An anisotropic dyadic subbox of `[0, 1) × [0, 1)^d` at generation `level : ℕ` with time
coordinate `tCoord : Fin (2 ^ a level)` and spatial coordinates
`xCoord : Fin d → Fin (2 ^ b level)`. -/
structure AnisoDyadicBox (d : ℕ) (a b : ℕ → ℕ) where
  /-- Generation index `k` determining dyadic scales `2 ^ (-a k)` and `2 ^ (-b k)`. -/
  level : ℕ
  /-- Time coordinate index in `{0, …, 2 ^ (a level) - 1}`. -/
  tCoord : Fin (2 ^ a level)
  /-- Spatial coordinate tuple in `{0, …, 2 ^ (b level) - 1}^d`. -/
  xCoord : Fin d → Fin (2 ^ b level)
  deriving DecidableEq

/-- Extensionality for `MeasureTheory.AnisoDyadicBox` by level and natural coordinates. -/
lemma AnisoDyadicBox.ext_level_coord {d : ℕ} {a b : ℕ → ℕ} {Q R : AnisoDyadicBox d a b}
    (hl : Q.level = R.level) (ht : (Q.tCoord : ℕ) = (R.tCoord : ℕ))
    (hx : ∀ j, (Q.xCoord j : ℕ) = (R.xCoord j : ℕ)) : Q = R := by
  cases Q; cases R; dsimp at hl ht hx; subst hl
  congr 1
  · exact Fin.ext ht
  · exact funext fun j ↦ Fin.ext (hx j)

/-- The collection of all schedule-indexed anisotropic dyadic boxes is countable. -/
instance instCountableAnisoDyadicBox (d : ℕ) (a b : ℕ → ℕ) :
    Countable (AnisoDyadicBox d a b) := by
  refine Function.Injective.countable (f := fun Q : AnisoDyadicBox d a b ↦
    (⟨Q.level, Q.tCoord, Q.xCoord⟩ : Σ k : ℕ, Fin (2 ^ a k) × (Fin d → Fin (2 ^ b k)))) ?_
  rintro ⟨l₁, t₁, x₁⟩ ⟨l₂, t₂, x₂⟩ h
  injection h with hl hc; subst hl; simp only [heq_eq_eq] at hc
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc; rfl

private lemma measurableSet_aniso_box {d : ℕ} {It : Set ℝ} {Ix : Fin d → Set ℝ}
    (ht : MeasurableSet It) (hx : ∀ j, MeasurableSet (Ix j)) :
    MeasurableSet {p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) |
      p.fst ∈ It ∧ ∀ j : Fin d, p.snd j ∈ Ix j} := by
  rw [show {p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) |
      p.fst ∈ It ∧ ∀ j : Fin d, p.snd j ∈ Ix j} = (WithLp.fst ⁻¹' It) ∩
      ⋂ j : Fin d, (fun p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ↦ p.snd j) ⁻¹' Ix j from by
    ext p; simp]
  exact ((WithLp.continuous_fst 2 ℝ (EuclideanSpace ℝ (Fin d))).measurable ht).inter
    (MeasurableSet.iInter fun j ↦ (((EuclideanSpace.proj j).continuous.comp
      (WithLp.continuous_snd 2 ℝ (EuclideanSpace ℝ (Fin d)))).measurable (hx j)))

/-- The half-open unit spacetime cube `[0, 1) × [0, 1)^d` in
`WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))`. -/
def anisoHalfOpenUnitCube (d : ℕ) : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :=
  {p | p.fst ∈ Ico (0 : ℝ) 1 ∧ ∀ j : Fin d, p.snd j ∈ Ico (0 : ℝ) 1}

/-- Definitional unfolding of `MeasureTheory.anisoHalfOpenUnitCube`. -/
lemma anisoHalfOpenUnitCube_def (d : ℕ) :
    anisoHalfOpenUnitCube d = {p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) |
      p.fst ∈ Ico (0 : ℝ) 1 ∧ ∀ j : Fin d, p.snd j ∈ Ico (0 : ℝ) 1} := rfl

/-- Membership characterization for `MeasureTheory.anisoHalfOpenUnitCube`. -/
@[simp, grind =]
lemma mem_anisoHalfOpenUnitCube_iff {d : ℕ} {p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))} :
    p ∈ anisoHalfOpenUnitCube d ↔
      p.fst ∈ Ico (0 : ℝ) 1 ∧ ∀ j : Fin d, p.snd j ∈ Ico (0 : ℝ) 1 := Iff.rfl

/-- The half-open unit spacetime cube `[0, 1) × [0, 1)^d` is Borel measurable. -/
lemma measurableSet_anisoHalfOpenUnitCube (d : ℕ) : MeasurableSet (anisoHalfOpenUnitCube d) :=
  measurableSet_aniso_box measurableSet_Ico fun _ ↦ measurableSet_Ico

/-- The half-open anisotropic dyadic box set
`[t * 2^{-a k}, (t + 1) * 2^{-a k}) × ∏ j, [x j * 2^{-b k}, (x j + 1) * 2^{-b k})`
in `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))`. -/
def AnisoDyadicBox.toSet {d : ℕ} {a b : ℕ → ℕ} (Q : AnisoDyadicBox d a b) :
    Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :=
  {p | p.fst ∈ Ico ((Q.tCoord : ℝ) * (2 : ℝ) ^ (-(a Q.level : ℤ)))
        (((Q.tCoord : ℕ) + 1 : ℝ) * (2 : ℝ) ^ (-(a Q.level : ℤ))) ∧
    ∀ j : Fin d, p.snd j ∈ Ico ((Q.xCoord j : ℝ) * (2 : ℝ) ^ (-(b Q.level : ℤ)))
      (((Q.xCoord j : ℕ) + 1 : ℝ) * (2 : ℝ) ^ (-(b Q.level : ℤ)))}

/-- Definitional unfolding of `MeasureTheory.AnisoDyadicBox.toSet`. -/
lemma AnisoDyadicBox.toSet_def {d : ℕ} {a b : ℕ → ℕ} (Q : AnisoDyadicBox d a b) :
    Q.toSet = {p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) |
      p.fst ∈ Ico ((Q.tCoord : ℝ) * (2 : ℝ) ^ (-(a Q.level : ℤ)))
        (((Q.tCoord : ℕ) + 1 : ℝ) * (2 : ℝ) ^ (-(a Q.level : ℤ))) ∧
      ∀ j : Fin d, p.snd j ∈ Ico ((Q.xCoord j : ℝ) * (2 : ℝ) ^ (-(b Q.level : ℤ)))
        (((Q.xCoord j : ℕ) + 1 : ℝ) * (2 : ℝ) ^ (-(b Q.level : ℤ)))} := rfl

/-- Membership characterization for `MeasureTheory.AnisoDyadicBox.toSet`. -/
@[simp, grind =]
lemma AnisoDyadicBox.mem_toSet_iff {d : ℕ} {a b : ℕ → ℕ} (Q : AnisoDyadicBox d a b)
    {p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))} :
    p ∈ Q.toSet ↔ p.fst ∈ Ico ((Q.tCoord : ℝ) * (2 : ℝ) ^ (-(a Q.level : ℤ)))
        (((Q.tCoord : ℕ) + 1 : ℝ) * (2 : ℝ) ^ (-(a Q.level : ℤ))) ∧
      ∀ j : Fin d, p.snd j ∈ Ico ((Q.xCoord j : ℝ) * (2 : ℝ) ^ (-(b Q.level : ℤ)))
        (((Q.xCoord j : ℕ) + 1 : ℝ) * (2 : ℝ) ^ (-(b Q.level : ℤ))) := Iff.rfl

private lemma coord_ico_subset_unit {m c : ℕ} (hc : c < 2 ^ m) :
    Ico ((c : ℝ) * (2 : ℝ) ^ (-(m : ℤ))) (((c : ℕ) + 1 : ℝ) * (2 : ℝ) ^ (-(m : ℤ))) ⊆
      Ico (0 : ℝ) 1 := fun y hy ↦ by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℤ)) := by positivity
  refine ⟨le_trans (mul_nonneg (Nat.cast_nonneg _) h2pos.le) hy.1, hy.2.trans_le ?_⟩
  calc (((c : ℕ) + 1 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)))
      ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℤ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hc) h2pos.le
    _ = 1 := by rw [← zpow_natCast, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]

/-- Every anisotropic dyadic box lies inside `[0, 1) × [0, 1)^d`. -/
lemma AnisoDyadicBox.toSet_subset_anisoHalfOpenUnitCube {d : ℕ} {a b : ℕ → ℕ}
    (Q : AnisoDyadicBox d a b) : Q.toSet ⊆ anisoHalfOpenUnitCube d := fun _ hp ↦
  ⟨coord_ico_subset_unit Q.tCoord.isLt hp.1,
    fun j ↦ coord_ico_subset_unit (Q.xCoord j).isLt (hp.2 j)⟩

/-- Every anisotropic dyadic box set is Borel measurable. -/
lemma AnisoDyadicBox.measurableSet_toSet {d : ℕ} {a b : ℕ → ℕ} (Q : AnisoDyadicBox d a b) :
    MeasurableSet Q.toSet :=
  measurableSet_aniso_box measurableSet_Ico fun _ ↦ measurableSet_Ico

/-- Every anisotropic dyadic box set is nonempty. -/
lemma AnisoDyadicBox.toSet_nonempty {d : ℕ} {a b : ℕ → ℕ} (Q : AnisoDyadicBox d a b) :
    Q.toSet.Nonempty :=
  ⟨WithLp.toLp 2 ((Q.tCoord : ℝ) * (2 : ℝ) ^ (-(a Q.level : ℤ)),
    WithLp.toLp 2 (fun j ↦ (Q.xCoord j : ℝ) * (2 : ℝ) ^ (-(b Q.level : ℤ)))),
    ⟨le_rfl, mul_lt_mul_of_pos_right (by linarith) (by positivity)⟩,
    fun _ ↦ ⟨le_rfl, mul_lt_mul_of_pos_right (by linarith) (by positivity)⟩⟩

/-- The root anisotropic dyadic box at level `0`. -/
def AnisoDyadicBox.root (d : ℕ) (a b : ℕ → ℕ) : AnisoDyadicBox d a b :=
  ⟨0, ⟨0, by positivity⟩, fun _ ↦ ⟨0, by positivity⟩⟩

/-- Under `a 0 = 0` and `b 0 = 0`, the root box equals `[0, 1) × [0, 1)^d`. -/
@[simp]
lemma AnisoDyadicBox.toSet_root {d : ℕ} {a b : ℕ → ℕ} (ha0 : a 0 = 0) (hb0 : b 0 = 0) :
    (AnisoDyadicBox.root d a b).toSet = anisoHalfOpenUnitCube d := by
  ext p; simp [AnisoDyadicBox.root, ha0, hb0]

/-- The unique level-`k` anisotropic dyadic box containing a point `p ∈ anisoHalfOpenUnitCube d`. -/
noncomputable def AnisoDyadicBox.ofPoint {d : ℕ} (a b : ℕ → ℕ) (k : ℕ)
    {p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))} (hp : p ∈ anisoHalfOpenUnitCube d) :
    AnisoDyadicBox d a b where
  level := k
  tCoord := ⟨Nat.floor (p.fst * (2 : ℝ) ^ a k), by
    have hmul : p.fst * (2 : ℝ) ^ a k < (2 : ℝ) ^ a k := by
      simpa using mul_lt_mul_of_pos_right hp.1.2 (by positivity : (0 : ℝ) < (2 : ℝ) ^ a k)
    exact (Nat.floor_lt (mul_nonneg hp.1.1 (by positivity))).mpr (by exact_mod_cast hmul)⟩
  xCoord j := ⟨Nat.floor (p.snd j * (2 : ℝ) ^ b k), by
    have hmul : p.snd j * (2 : ℝ) ^ b k < (2 : ℝ) ^ b k := by
      simpa using mul_lt_mul_of_pos_right (hp.2 j).2 (by positivity : (0 : ℝ) < (2 : ℝ) ^ b k)
    exact (Nat.floor_lt (mul_nonneg (hp.2 j).1 (by positivity))).mpr (by exact_mod_cast hmul)⟩

private lemma mem_ico_floor_pow {x : ℝ} (hx0 : 0 ≤ x) (m : ℕ) :
    x ∈ Ico ((Nat.floor (x * (2 : ℝ) ^ m) : ℝ) * (2 : ℝ) ^ (-(m : ℤ)))
      (((Nat.floor (x * (2 : ℝ) ^ m) : ℕ) + 1 : ℝ) * (2 : ℝ) ^ (-(m : ℤ))) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [show (2 : ℝ) ^ (-(m : ℤ)) = ((2 : ℝ) ^ m)⁻¹ by rw [zpow_neg, zpow_natCast], mem_Ico]
  exact ⟨(mul_inv_le_iff₀ h2pos).mpr (Nat.floor_le (mul_nonneg hx0 h2pos.le)),
    (lt_mul_inv_iff₀ h2pos).mpr (Nat.lt_floor_add_one _)⟩

/-- Any point `p ∈ anisoHalfOpenUnitCube d` belongs to `(AnisoDyadicBox.ofPoint a b k hp).toSet`. -/
lemma AnisoDyadicBox.mem_ofPoint {d : ℕ} {a b : ℕ → ℕ} (k : ℕ)
    {p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))} (hp : p ∈ anisoHalfOpenUnitCube d) :
    p ∈ (AnisoDyadicBox.ofPoint a b k hp).toSet :=
  ⟨mem_ico_floor_pow hp.1.1 (a k), fun j ↦ mem_ico_floor_pow (hp.2 j).1 (b k)⟩

/-- The ancestor of an anisotropic dyadic box `Q` at level `j ≤ Q.level` under monotone `a, b`. -/
def AnisoDyadicBox.ancestor {d : ℕ} {a b : ℕ → ℕ} (ha : Monotone a) (hb : Monotone b)
    (Q : AnisoDyadicBox d a b) (j : ℕ) (hj : j ≤ Q.level) : AnisoDyadicBox d a b where
  level := j
  tCoord := ⟨(Q.tCoord : ℕ) / 2 ^ (a Q.level - a j), by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have hlt := Q.tCoord.isLt
    simp [← pow_add, Nat.add_sub_of_le (ha hj), hlt]⟩
  xCoord i := ⟨(Q.xCoord i : ℕ) / 2 ^ (b Q.level - b j), by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have hlt := (Q.xCoord i).isLt
    simp [← pow_add, Nat.add_sub_of_le (hb hj), hlt]⟩

/-- The ancestor of an anisotropic dyadic box at its own level is itself. -/
@[simp]
lemma AnisoDyadicBox.ancestor_self {d : ℕ} {a b : ℕ → ℕ} (ha : Monotone a) (hb : Monotone b)
    (Q : AnisoDyadicBox d a b) : Q.ancestor ha hb Q.level le_rfl = Q :=
  AnisoDyadicBox.ext_level_coord rfl (by simp [AnisoDyadicBox.ancestor])
    fun _ ↦ by simp [AnisoDyadicBox.ancestor]

private lemma ico_subset_div_pow {m₁ m₂ c : ℕ} (hm : m₁ ≤ m₂) :
    Ico ((c : ℝ) * (2 : ℝ) ^ (-(m₂ : ℤ))) (((c : ℕ) + 1 : ℝ) * (2 : ℝ) ^ (-(m₂ : ℤ))) ⊆
      Ico (((c / 2 ^ (m₂ - m₁) : ℕ) : ℝ) * (2 : ℝ) ^ (-(m₁ : ℤ)))
        ((((c / 2 ^ (m₂ - m₁) : ℕ) + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(m₁ : ℤ))) := fun y hy ↦ by
  set gap := m₂ - m₁
  have hpow : (2 : ℝ) ^ (-(m₂ : ℤ)) * (2 : ℝ) ^ gap = (2 : ℝ) ^ (-(m₁ : ℤ)) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; omega
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-(m₂ : ℤ)) := by positivity
  have hdiv1 : (((c / 2 ^ gap : ℕ) : ℝ) * (2 : ℝ) ^ gap) ≤ (c : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self c (2 ^ gap)
  have hdiv2 : ((c : ℕ) + 1 : ℝ) ≤ (((c / 2 ^ gap : ℕ) + 1 : ℕ) : ℝ) * (2 : ℝ) ^ gap := by
    have hlt := Nat.lt_mul_div_succ c (by positivity : 0 < 2 ^ gap)
    rw [mul_comm] at hlt; exact_mod_cast Nat.succ_le_of_lt hlt
  refine ⟨?_, ?_⟩
  · calc (((c / 2 ^ gap : ℕ) : ℝ) * (2 : ℝ) ^ (-(m₁ : ℤ)))
        = (((c / 2 ^ gap : ℕ) : ℝ) * (2 : ℝ) ^ gap) * (2 : ℝ) ^ (-(m₂ : ℤ)) := by rw [← hpow]; ring
      _ ≤ y := (mul_le_mul_of_nonneg_right hdiv1 h2pos.le).trans hy.1
  · calc y < ((c : ℕ) + 1 : ℝ) * (2 : ℝ) ^ (-(m₂ : ℤ)) := hy.2
      _ ≤ (((c / 2 ^ gap : ℕ) + 1 : ℕ) : ℝ) * (2 : ℝ) ^ gap * (2 : ℝ) ^ (-(m₂ : ℤ)) :=
          mul_le_mul_of_nonneg_right hdiv2 h2pos.le
      _ = (((c / 2 ^ gap : ℕ) + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(m₁ : ℤ)) := by rw [← hpow]; ring

/-- Every anisotropic dyadic box is contained in its ancestor at any coarser level `j ≤ Q.level`. -/
lemma AnisoDyadicBox.toSet_subset_ancestor {d : ℕ} {a b : ℕ → ℕ}
    (ha : Monotone a) (hb : Monotone b) (Q : AnisoDyadicBox d a b) {j : ℕ} (hj : j ≤ Q.level) :
    Q.toSet ⊆ (Q.ancestor ha hb j hj).toSet := fun _ hp ↦
  ⟨by simpa [AnisoDyadicBox.ancestor] using ico_subset_div_pow (ha hj) hp.1,
    fun i ↦ by simpa [AnisoDyadicBox.ancestor] using ico_subset_div_pow (hb hj) (hp.2 i)⟩

private lemma coord_eq_of_ico_inter_nonempty {m c₁ c₂ : ℕ} {y : ℝ}
    (hy₁ : y ∈ Ico ((c₁ : ℝ) * (2 : ℝ) ^ (-(m : ℤ)))
      (((c₁ : ℕ) + 1 : ℝ) * (2 : ℝ) ^ (-(m : ℤ))))
    (hy₂ : y ∈ Ico ((c₂ : ℝ) * (2 : ℝ) ^ (-(m : ℤ)))
      (((c₂ : ℕ) + 1 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)))) : c₁ = c₂ := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℤ)) := by positivity
  have h1 : c₁ < c₂ + 1 := by exact_mod_cast lt_of_mul_lt_mul_right (hy₁.1.trans_lt hy₂.2) h2pos.le
  have h2 : c₂ < c₁ + 1 := by exact_mod_cast lt_of_mul_lt_mul_right (hy₂.1.trans_lt hy₁.2) h2pos.le
  omega

/-- Two anisotropic dyadic boxes of the same level with nonempty intersection are equal. -/
lemma AnisoDyadicBox.eq_of_level_eq_of_inter_nonempty {d : ℕ} {a b : ℕ → ℕ}
    {Q R : AnisoDyadicBox d a b} (hl : Q.level = R.level)
    (hne : (Q.toSet ∩ R.toSet).Nonempty) : Q = R := by
  cases Q; cases R; dsimp at hl; subst hl; obtain ⟨_, hpQ, hpR⟩ := hne
  exact AnisoDyadicBox.ext_level_coord rfl (coord_eq_of_ico_inter_nonempty hpQ.1 hpR.1)
    fun j ↦ coord_eq_of_ico_inter_nonempty (hpQ.2 j) (hpR.2 j)

/-- **Anisotropic dyadic nesting dichotomy**: under monotone schedules `a` and `b`, any two
anisotropic dyadic boxes are either disjoint or nested. -/
theorem AnisoDyadicBox.dichotomy {d : ℕ} {a b : ℕ → ℕ} (ha : Monotone a) (hb : Monotone b)
    (Q R : AnisoDyadicBox d a b) :
    Disjoint Q.toSet R.toSet ∨ Q.toSet ⊆ R.toSet ∨ R.toSet ⊆ Q.toSet := by
  by_cases hne : (Q.toSet ∩ R.toSet).Nonempty
  · obtain ⟨p, hpQ, hpR⟩ := hne
    rcases le_total Q.level R.level with hle | hle
    · right; right; have hsub := R.toSet_subset_ancestor ha hb hle
      have heq : Q = R.ancestor ha hb Q.level hle :=
        AnisoDyadicBox.eq_of_level_eq_of_inter_nonempty rfl ⟨p, hpQ, hsub hpR⟩
      exact heq ▸ hsub
    · right; left; have hsub := Q.toSet_subset_ancestor ha hb hle
      have heq : R = Q.ancestor ha hb R.level hle :=
        AnisoDyadicBox.eq_of_level_eq_of_inter_nonempty rfl ⟨p, hpR, hsub hpQ⟩
      exact heq ▸ hsub
  · left; exact Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hne)

/-- The extended `L²` diameter of a level-`k` anisotropic dyadic box is at most
`2 ^ (-a k) + √d * 2 ^ (-b k)`. -/
lemma AnisoDyadicBox.ediam_toSet_le {d : ℕ} {a b : ℕ → ℕ} (Q : AnisoDyadicBox d a b) :
    Metric.ediam Q.toSet ≤ ENNReal.ofReal
      ((2 : ℝ) ^ (-(a Q.level : ℤ)) + Real.sqrt d * (2 : ℝ) ^ (-(b Q.level : ℤ))) := by
  refine Metric.ediam_le_of_forall_dist_le fun p hp q hq ↦ ?_
  have h2x : (0 : ℝ) < (2 : ℝ) ^ (-(b Q.level : ℤ)) := by positivity
  have ht : dist p.fst q.fst ≤ (2 : ℝ) ^ (-(a Q.level : ℤ)) := by
    rw [Real.dist_eq, abs_le]; constructor <;> linarith [hp.1.1, hp.1.2, hq.1.1, hq.1.2]
  have hx : dist p.snd q.snd ≤ Real.sqrt d * (2 : ℝ) ^ (-(b Q.level : ℤ)) := by
    rw [EuclideanSpace.dist_eq]
    have hsum : ∑ j : Fin d, dist (p.snd j) (q.snd j) ^ 2 ≤
        (d : ℝ) * ((2 : ℝ) ^ (-(b Q.level : ℤ))) ^ 2 := by
      calc ∑ j : Fin d, dist (p.snd j) (q.snd j) ^ 2
          ≤ ∑ _j : Fin d, ((2 : ℝ) ^ (-(b Q.level : ℤ))) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            rw [Real.dist_eq]
            have habs : |p.snd j - q.snd j| ≤ (2 : ℝ) ^ (-(b Q.level : ℤ)) := by
              rw [abs_le]; constructor <;> linarith [(hp.2 j).1, (hp.2 j).2,
                (hq.2 j).1, (hq.2 j).2]
            exact sq_le_sq' (by linarith [abs_nonneg (p.snd j - q.snd j)]) habs
        _ = (d : ℝ) * ((2 : ℝ) ^ (-(b Q.level : ℤ))) ^ 2 := by simp
    calc Real.sqrt (∑ j : Fin d, dist (p.snd j) (q.snd j) ^ 2)
        ≤ Real.sqrt ((d : ℝ) * ((2 : ℝ) ^ (-(b Q.level : ℤ))) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt d * (2 : ℝ) ^ (-(b Q.level : ℤ)) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq h2x.le]
  rw [WithLp.prod_dist_eq_of_L2]
  exact (Real.sqrt_le_iff.mpr ⟨by positivity, by
    nlinarith [dist_nonneg (x := p.fst) (y := q.fst), dist_nonneg (x := p.snd) (y := q.snd)]⟩).trans
      (add_le_add ht hx)

/-- Under diverging schedules `a b : ℕ → ℕ`, the diameters of level-`k` anisotropic dyadic boxes
tend to `0` uniformly as `k → ∞`. -/
lemma AnisoDyadicBox.tendsto_ediam_toSet {d : ℕ} {a b : ℕ → ℕ}
    (ha_lim : Tendsto a atTop atTop) (hb_lim : Tendsto b atTop atTop) :
    Tendsto (fun k : ℕ ↦ ⨆ (Q : AnisoDyadicBox d a b) (_ : Q.level = k), Metric.ediam Q.toSet)
      atTop (𝓝 0) := by
  have h2pow : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (-(m : ℤ))) atTop (𝓝 0) := by
    rw [show (fun m : ℕ ↦ (2 : ℝ) ^ (-(m : ℤ))) = fun m : ℕ ↦ ((2 : ℝ)⁻¹) ^ m from by
      ext m; rw [zpow_neg, zpow_natCast, inv_pow]]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hsum : Tendsto (fun k : ℕ ↦
      (2 : ℝ) ^ (-(a k : ℤ)) + Real.sqrt d * (2 : ℝ) ^ (-(b k : ℤ))) atTop (𝓝 0) := by
    simpa using (h2pow.comp ha_lim).add
      ((tendsto_const_nhds (x := Real.sqrt d)).mul (h2pow.comp hb_lim))
  have hr : Tendsto (fun k : ℕ ↦
      ENNReal.ofReal ((2 : ℝ) ^ (-(a k : ℤ)) + Real.sqrt d * (2 : ℝ) ^ (-(b k : ℤ))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, zpow_neg, zpow_natCast, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hsum
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr (fun _ ↦ zero_le)
    fun k ↦ iSup₂_le fun Q hQ ↦ hQ ▸ Q.ediam_toSet_le

/-- Every anisotropic dyadic box family `𝒰` (under monotone schedules `a, b`) admits a
pairwise-disjoint subfamily `ℳ ⊆ 𝒰` of inclusion-maximal sets covering the same union with no
greater total weight `w Q.level`. -/
theorem AnisoDyadicBox.exists_pairwiseDisjoint_subcover {d : ℕ} {a b : ℕ → ℕ}
    (ha : Monotone a) (hb : Monotone b) (w : ℕ → ℝ≥0∞) (𝒰 : Set (AnisoDyadicBox d a b)) :
    ∃ ℳ : Set (AnisoDyadicBox d a b), ℳ ⊆ 𝒰 ∧ (⋃ Q ∈ 𝒰, Q.toSet) ⊆ (⋃ Q ∈ ℳ, Q.toSet) ∧
      ℳ.Pairwise (fun Q R ↦ Disjoint Q.toSet R.toSet) ∧
      (∀ M ∈ ℳ, ∀ R ∈ 𝒰, M.toSet ⊆ R.toSet → R.toSet = M.toSet) ∧
      (∑' Q : ℳ, w Q.val.level) ≤ ∑' Q : 𝒰, w Q.val.level := by
  classical
  let ℳ : Set (AnisoDyadicBox d a b) :=
    {Q ∈ 𝒰 | (∀ R ∈ 𝒰, Q.toSet ⊆ R.toSet → R.toSet = Q.toSet) ∧
      (∀ R ∈ 𝒰, R.toSet = Q.toSet → Q.level ≤ R.level)}
  refine ⟨ℳ, fun _ h ↦ h.1, ?_, ?_, fun _ hM ↦ hM.2.1, ?_⟩
  · intro p hp; obtain ⟨Q₀, hQ₀, hpQ₀⟩ := mem_iUnion₂.mp hp
    let S : Set ℕ := {k : ℕ | ∃ R ∈ 𝒰, R.level = k ∧ Q₀.toSet ⊆ R.toSet}
    obtain ⟨M, hM𝒰, hMl, hQ₀M⟩ := Nat.find_spec (⟨Q₀.level, Q₀, hQ₀, rfl, Subset.rfl⟩ : S.Nonempty)
    refine mem_iUnion₂.mpr ⟨M, ⟨hM𝒰, fun R hR hMR ↦ ?_,
      fun R hR hEq ↦ hMl ▸ Nat.find_min' _ ⟨R, hR, rfl, hQ₀M.trans hEq.symm.subset⟩⟩, hQ₀M hpQ₀⟩
    have hM_le_R : M.level ≤ R.level := hMl ▸ Nat.find_min' _ ⟨R, hR, rfl, hQ₀M.trans hMR⟩
    rcases AnisoDyadicBox.dichotomy ha hb M R with hdisj | hMR' | hRM
    · obtain ⟨y, hyM⟩ := M.toSet_nonempty; exact (Set.disjoint_left.mp hdisj hyM (hMR hyM)).elim
    · obtain ⟨p', hp'M⟩ := M.toSet_nonempty; have hsub := R.toSet_subset_ancestor ha hb hM_le_R
      have heq : M = R.ancestor ha hb M.level hM_le_R :=
        AnisoDyadicBox.eq_of_level_eq_of_inter_nonempty rfl ⟨p', hp'M, hsub (hMR' hp'M)⟩
      exact Subset.antisymm (heq ▸ hsub) hMR
    · exact Subset.antisymm hRM hMR
  · intro Q hQ R hR hQR
    rcases AnisoDyadicBox.dichotomy ha hb Q R with hdisj | hQR' | hRQ'
    · exact hdisj
    · have hEq := hQ.2.1 R hR.1 hQR'; obtain ⟨p, hpQ⟩ := Q.toSet_nonempty
      exact absurd (AnisoDyadicBox.eq_of_level_eq_of_inter_nonempty
        (le_antisymm (hQ.2.2 R hR.1 hEq) (hR.2.2 Q hQ.1 hEq.symm)) ⟨p, hpQ, hEq ▸ hpQ⟩) hQR
    · have hEq := hR.2.1 Q hQ.1 hRQ'; obtain ⟨p, hpQ⟩ := Q.toSet_nonempty
      exact absurd (AnisoDyadicBox.eq_of_level_eq_of_inter_nonempty
        (le_antisymm (hQ.2.2 R hR.1 hEq.symm) (hR.2.2 Q hQ.1 hEq)) ⟨p, hpQ, hEq ▸ hpQ⟩) hQR
  · exact tsum_comp_le_tsum_of_injective (f := fun Q : ℳ ↦ (⟨Q.val, Q.property.1⟩ : 𝒰))
      (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val (p :=
        (· ∈ 𝒰))) h)) (fun Q : 𝒰 ↦ w Q.val.level)

end AnisoDyadicBoxes

/-! ### Weighted Anisotropic Dyadic Content and Monotone-Union Continuity -/

section AnisoDyadicContent

/-- Weighted anisotropic dyadic content of a set `E ⊆ WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))`,
defined as the infimum of `∑' Q : 𝒰, w Q.1.level` over covers `𝒰` by `AnisoDyadicBox d a b`. -/
noncomputable def anisoDyadicContent (d : ℕ) (a b : ℕ → ℕ) (w : ℕ → ℝ≥0∞)
    (E : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) : ℝ≥0∞ :=
  ⨅ (𝒰 : Set (AnisoDyadicBox d a b)) (_ : E ⊆ ⋃ Q ∈ 𝒰, Q.toSet), ∑' Q : 𝒰, w Q.val.level

/-- Definitional unfolding of `MeasureTheory.anisoDyadicContent`. -/
lemma anisoDyadicContent_def (d : ℕ) (a b : ℕ → ℕ) (w : ℕ → ℝ≥0∞)
    (E : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    anisoDyadicContent d a b w E =
      ⨅ (𝒰 : Set (AnisoDyadicBox d a b)) (_ : E ⊆ ⋃ Q ∈ 𝒰, Q.toSet), ∑' Q : 𝒰, w Q.val.level :=
  rfl

/-- `MeasureTheory.anisoDyadicContent` is monotone in the set. -/
theorem anisoDyadicContent_mono {d : ℕ} {a b : ℕ → ℕ} {w : ℕ → ℝ≥0∞}
    {E F : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hEF : E ⊆ F) :
    anisoDyadicContent d a b w E ≤ anisoDyadicContent d a b w F :=
  le_iInf₂ fun 𝒰 h𝒰 ↦ iInf₂_le 𝒰 (hEF.trans h𝒰)

/-- The empty set has zero weighted anisotropic dyadic content. -/
@[simp]
theorem anisoDyadicContent_empty (d : ℕ) (a b : ℕ → ℕ) (w : ℕ → ℝ≥0∞) :
    anisoDyadicContent d a b w ∅ = 0 := by
  have hcov : (∅ : Set _) ⊆ ⋃ Q ∈ (∅ : Set (AnisoDyadicBox d a b)), Q.toSet := empty_subset _
  exact le_antisymm ((iInf₂_le (∅ : Set (AnisoDyadicBox d a b)) hcov).trans (by simp)) zero_le

/-- Every subset of `[0, 1) × [0, 1)^d` has weighted anisotropic dyadic content at most `w 0`
whenever `a 0 = 0` and `b 0 = 0`. -/
theorem anisoDyadicContent_le_of_subset {d : ℕ} {a b : ℕ → ℕ} (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    (w : ℕ → ℝ≥0∞) {E : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))}
    (hE : E ⊆ anisoHalfOpenUnitCube d) : anisoDyadicContent d a b w E ≤ w 0 := by
  have hcov : E ⊆ ⋃ Q ∈ ({AnisoDyadicBox.root d a b} : Set (AnisoDyadicBox d a b)), Q.toSet := by
    simpa [ha0, hb0] using hE
  refine (iInf₂_le ({AnisoDyadicBox.root d a b} : Set (AnisoDyadicBox d a b)) hcov).trans_eq ?_
  rw [tsum_fintype, Fintype.sum_unique]; rfl

/-- Finite subadditivity of weighted anisotropic dyadic content. -/
theorem anisoDyadicContent_union_le {d : ℕ} {a b : ℕ → ℕ} {w : ℕ → ℝ≥0∞}
    (E F : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) :
    anisoDyadicContent d a b w (E ∪ F) ≤
      anisoDyadicContent d a b w E + anisoDyadicContent d a b w F := by
  classical
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  by_cases hEtop : anisoDyadicContent d a b w E = ⊤
  · rw [hEtop, top_add, top_add]; exact le_top
  by_cases hFtop : anisoDyadicContent d a b w F = ⊤
  · rw [hFtop, add_top, top_add]; exact le_top
  have hε2 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 := ENNReal.half_pos (ENNReal.coe_pos.mpr hε).ne'
  obtain ⟨𝒰E, hltE⟩ := iInf_lt_iff.mp (ENNReal.lt_add_right hEtop hε2.ne')
  obtain ⟨hcovE, hsumE⟩ := iInf_lt_iff.mp hltE
  obtain ⟨𝒰F, hltF⟩ := iInf_lt_iff.mp (ENNReal.lt_add_right hFtop hε2.ne')
  obtain ⟨hcovF, hsumF⟩ := iInf_lt_iff.mp hltF
  have hcovEF : E ∪ F ⊆ ⋃ Q ∈ (𝒰E ∪ 𝒰F), Q.toSet := by
    rintro p (hpE | hpF)
    · obtain ⟨Q, hQ, hpQ⟩ := mem_iUnion₂.mp (hcovE hpE); exact mem_iUnion₂.mpr ⟨Q, Or.inl hQ, hpQ⟩
    · obtain ⟨Q, hQ, hpQ⟩ := mem_iUnion₂.mp (hcovF hpF); exact mem_iUnion₂.mpr ⟨Q, Or.inr hQ, hpQ⟩
  have htsum_u : ∑' Q : (𝒰E ∪ 𝒰F : Set (AnisoDyadicBox d a b)), w Q.val.level ≤
      (∑' Q : 𝒰E, w Q.val.level) + ∑' Q : 𝒰F, w Q.val.level := by
    rw [tsum_subtype (𝒰E ∪ 𝒰F) (fun Q ↦ w Q.level), tsum_subtype 𝒰E (fun Q ↦ w Q.level),
      tsum_subtype 𝒰F (fun Q ↦ w Q.level), ← tsum_add]
    exact tsum_le_tsum fun Q ↦ by by_cases hE : Q ∈ 𝒰E <;> by_cases hF : Q ∈ 𝒰F <;> simp [hE, hF]
  calc anisoDyadicContent d a b w (E ∪ F)
      ≤ ∑' Q : (𝒰E ∪ 𝒰F : Set (AnisoDyadicBox d a b)), w Q.val.level := iInf₂_le (𝒰E ∪ 𝒰F) hcovEF
    _ ≤ (∑' Q : 𝒰E, w Q.val.level) + ∑' Q : 𝒰F, w Q.val.level := htsum_u
    _ ≤ (anisoDyadicContent d a b w E + (ε : ℝ≥0∞) / 2) +
          (anisoDyadicContent d a b w F + (ε : ℝ≥0∞) / 2) := add_le_add hsumE.le hsumF.le
    _ = anisoDyadicContent d a b w E + anisoDyadicContent d a b w F + (ε : ℝ≥0∞) := by
        rw [add_add_add_comm, ENNReal.add_halves]

private lemma tsum_finset_sum_ennreal {ι κ : Type*} (s : Finset κ) (f : κ → ι → ℝ≥0∞) :
    ∑' i : ι, ∑ k ∈ s, f k i = ∑ k ∈ s, ∑' i : ι, f k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp_rw [Finset.sum_insert ha]; rw [tsum_add, ih]

/-- **Increasing-sets continuity of weighted anisotropic dyadic content**:
for any monotone sequence `E : ℕ → Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))` of subsets
of `[0, 1) × [0, 1)^d`, under `a 0 = 0`, `b 0 = 0`, `Monotone a`, `Monotone b`, and `w 0 < ⊤`,
`anisoDyadicContent d a b w (⋃ k, E k) = ⨆ k, anisoDyadicContent d a b w (E k)`. -/
theorem anisoDyadicContent_iUnion_of_monotone {d : ℕ} {a b : ℕ → ℕ}
    (ha0 : a 0 = 0) (hb0 : b 0 = 0) (ha : Monotone a) (hb : Monotone b) {w : ℕ → ℝ≥0∞}
    (hw0 : w 0 < ⊤) {E : ℕ → Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hmono : Monotone E)
    (hsub : ∀ k, E k ⊆ anisoHalfOpenUnitCube d) :
    anisoDyadicContent d a b w (⋃ k, E k) = ⨆ k, anisoDyadicContent d a b w (E k) := by
  classical
  refine le_antisymm ?_ (iSup_le fun k ↦ anisoDyadicContent_mono (subset_iUnion E k))
  set L : ℝ≥0∞ := ⨆ k, anisoDyadicContent d a b w (E k)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hpick : ∀ k : ℕ, ∃ 𝒰 : Set (AnisoDyadicBox d a b),
      E k ⊆ ⋃ Q ∈ 𝒰, Q.toSet ∧ 𝒰.Pairwise (fun Q R ↦ Disjoint Q.toSet R.toSet) ∧
      (∑' Q : 𝒰, w Q.val.level) ≤
        anisoDyadicContent d a b w (E k) + (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (k + 2) := fun k ↦ by
    have hη_pos : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (k + 2) :=
      ENNReal.mul_pos (ENNReal.coe_pos.mpr hε).ne'
        (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top))
    obtain ⟨𝒰₀, hlt⟩ := iInf_lt_iff.mp (ENNReal.lt_add_right
      ((anisoDyadicContent_le_of_subset ha0 hb0 w (hsub k)).trans_lt hw0).ne hη_pos.ne')
    obtain ⟨hcov₀, hsum₀⟩ := iInf_lt_iff.mp hlt
    obtain ⟨ℳ₀, _, hℳcov, hℳdisj, _, hℳle⟩ :=
      AnisoDyadicBox.exists_pairwiseDisjoint_subcover ha hb w 𝒰₀
    exact ⟨ℳ₀, hcov₀.trans hℳcov, hℳdisj, hℳle.trans hsum₀.le⟩
  choose 𝒰 h𝒰cov _ h𝒰sum using hpick
  obtain ⟨ℳ, hℳsub, hℳcov, hℳdisj, hℳmax, _⟩ :=
    AnisoDyadicBox.exists_pairwiseDisjoint_subcover ha hb w (⋃ k, 𝒰 k)
  refine (iInf₂_le ℳ ((iUnion_subset fun k ↦ (h𝒰cov k).trans
    (biUnion_subset_biUnion_left (subset_iUnion 𝒰 k))).trans hℳcov)).trans ?_
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun F ↦ ?_
  let idx : ℳ → ℕ := fun Q ↦ Nat.find (mem_iUnion.mp (hℳsub Q.property))
  have hidx_mem : ∀ Q : ℳ, Q.val ∈ 𝒰 (idx Q) :=
    fun Q ↦ Nat.find_spec (mem_iUnion.mp (hℳsub Q.property))
  let N : ℕ := F.sup idx
  let Fk : ℕ → Finset ℳ := fun k ↦ F.filter fun Q ↦ idx Q = k
  let subN : ℳ → Set (AnisoDyadicBox d a b) := fun Q ↦ {R ∈ 𝒰 N | R.toSet ⊆ Q.val.toSet}
  have hFk_bound : ∀ k ∈ Finset.range (N + 1), ∑ Q ∈ Fk k, w Q.val.level ≤
      (∑ Q ∈ Fk k, ∑' R : subN Q, w R.val.level) + (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (k + 2) := by
    intro k hk; have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    let Fk_set : Set (AnisoDyadicBox d a b) := Subtype.val '' (Fk k : Set ℳ)
    let keep : Set (AnisoDyadicBox d a b) := 𝒰 k \ Fk_set
    let repl : Set (AnisoDyadicBox d a b) := ⋃ Q ∈ Fk k, subN Q
    have hcov_k : E k ⊆ ⋃ R ∈ (keep ∪ repl), R.toSet := fun p hpEk ↦ by
      obtain ⟨Q₀, hQ₀k, hpQ₀⟩ := mem_iUnion₂.mp (h𝒰cov k hpEk)
      by_cases hQ₀F : Q₀ ∈ Fk_set
      · obtain ⟨Q, hQFk, rfl⟩ := hQ₀F
        obtain ⟨R, hRN, hpR⟩ := mem_iUnion₂.mp (h𝒰cov N (hmono hkN hpEk))
        have hRQ : R.toSet ⊆ Q.val.toSet := by
          rcases AnisoDyadicBox.dichotomy ha hb R Q.val with hdisj | hRQ | hQR
          · exact (Set.disjoint_left.mp hdisj hpR hpQ₀).elim
          · exact hRQ
          · rw [hℳmax Q.val Q.property R (mem_iUnion.mpr ⟨N, hRN⟩) hQR]
        exact mem_iUnion₂.mpr ⟨R, Or.inr (mem_iUnion₂.mpr ⟨Q, hQFk, hRN, hRQ⟩), hpR⟩
      · exact mem_iUnion₂.mpr ⟨Q₀, Or.inl ⟨hQ₀k, hQ₀F⟩, hpQ₀⟩
    have hrepl_le : (∑' R : repl, w R.val.level) ≤ ∑ Q ∈ Fk k, ∑' R : subN Q, w R.val.level := by
      rw [tsum_subtype repl (fun R ↦ w R.level)]
      simp_rw [tsum_subtype (subN _) (fun R ↦ w R.level)]
      rw [← tsum_finset_sum_ennreal]; refine tsum_le_tsum fun R ↦ ?_
      by_cases hR : R ∈ repl
      · rw [indicator_of_mem hR]; obtain ⟨Q, hQFk, hRQ⟩ := mem_iUnion₂.mp hR
        exact (indicator_of_mem (hRQ : R ∈ subN Q) (fun R ↦ w R.level)).symm.trans_le
          (Finset.single_le_sum (f := fun Q' ↦ (subN Q').indicator (fun R ↦ w R.level) R)
            (fun _ _ ↦ zero_le) hQFk)
      · rw [indicator_of_notMem hR]; exact zero_le
    have hunion_le : (∑' R : (keep ∪ repl : Set (AnisoDyadicBox d a b)), w R.val.level) ≤
        (∑' R : keep, w R.val.level) + ∑' R : repl, w R.val.level := by
      rw [tsum_subtype (keep ∪ repl) (fun R ↦ w R.level), tsum_subtype keep (fun R ↦ w R.level),
        tsum_subtype repl (fun R ↦ w R.level), ← tsum_add]
      refine tsum_le_tsum fun R ↦ ?_
      by_cases h1 : R ∈ keep <;> by_cases h2 : R ∈ repl <;> simp [h1, h2]
    have hsplit_Uk : (∑' R : 𝒰 k, w R.val.level) =
        (∑ Q ∈ Fk k, w Q.val.level) + ∑' R : keep, w R.val.level := by
      have h3 : ∑ Q ∈ Fk k, w Q.val.level =
          ∑' R : AnisoDyadicBox d a b, Fk_set.indicator (fun R ↦ w R.level) R := by
        rw [← Finset.sum_image (f := fun R : AnisoDyadicBox d a b ↦ w R.level)
          (fun _ _ _ _ h ↦ Subtype.ext h), tsum_eq_sum (s := (Fk k).image Subtype.val)
          fun (R : AnisoDyadicBox d a b) hR ↦ indicator_of_notMem (by simpa [Fk_set] using hR) _]
        exact Finset.sum_congr rfl fun (R : AnisoDyadicBox d a b) hR ↦ (indicator_of_mem
          (by simpa [Fk_set] using hR : R ∈ Fk_set) (fun R : AnisoDyadicBox d a b ↦ w R.level)).symm
      rw [tsum_subtype (𝒰 k) (fun R ↦ w R.level), tsum_subtype keep (fun R ↦ w R.level), h3,
        ← tsum_add]
      refine tsum_congr fun R ↦ ?_
      by_cases hR : R ∈ Fk_set
      · obtain ⟨Q, hQ, rfl⟩ := hR
        have hmem : Q.val ∈ 𝒰 k := by simpa [(Finset.mem_filter.mp hQ).2] using hidx_mem Q
        have hRFk : Q.val ∈ Fk_set := ⟨Q, hQ, rfl⟩
        rw [indicator_of_mem hmem, indicator_of_mem hRFk,
          indicator_of_notMem (fun hk' : Q.val ∈ keep ↦ hk'.2 hRFk), add_zero]
      · by_cases hRU : R ∈ 𝒰 k
        · rw [indicator_of_mem hRU, indicator_of_notMem hR, indicator_of_mem (⟨hRU, hR⟩ : R ∈ keep),
            zero_add]
        · rw [indicator_of_notMem hRU, indicator_of_notMem hR,
            indicator_of_notMem (fun hk' : R ∈ keep ↦ hRU hk'.1), zero_add]
    have hkeep_fin : ∑' R : keep, w R.val.level ≠ ⊤ :=
      ((le_add_self.trans_eq hsplit_Uk.symm).trans_lt
      ((h𝒰sum k).trans_lt (ENNReal.add_lt_top.mpr
        ⟨(anisoDyadicContent_le_of_subset ha0 hb0 w (hsub k)).trans_lt hw0,
          ENNReal.mul_lt_top ENNReal.coe_lt_top
            (ENNReal.pow_lt_top (ENNReal.inv_ne_top.mpr two_ne_zero).lt_top)⟩))).ne
    have hcomb : (∑ Q ∈ Fk k, w Q.val.level) + ∑' R : keep, w R.val.level ≤
        ((∑ Q ∈ Fk k, ∑' R : subN Q, w R.val.level) + (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (k + 2)) +
          ∑' R : keep, w R.val.level := by
      calc (∑ Q ∈ Fk k, w Q.val.level) + ∑' R : keep, w R.val.level
          = ∑' R : 𝒰 k, w R.val.level := hsplit_Uk.symm
        _ ≤ anisoDyadicContent d a b w (E k) + (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (k + 2) := h𝒰sum k
        _ ≤ ((∑' R : keep, w R.val.level) + ∑ Q ∈ Fk k, ∑' R : subN Q, w R.val.level) +
              (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (k + 2) := add_le_add_left
            ((iInf₂_le (keep ∪ repl) hcov_k).trans
              (hunion_le.trans (add_le_add_right hrepl_le _))) _
        _ = ((∑ Q ∈ Fk k, ∑' R : subN Q, w R.val.level) +
              (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (k + 2)) + ∑' R : keep, w R.val.level := by ac_rfl
    exact (ENNReal.add_le_add_iff_right hkeep_fin).mp hcomb
  have hsubN_sum : ∑ Q ∈ F, ∑' R : subN Q, w R.val.level ≤ ∑' R : 𝒰 N, w R.val.level := by
    simp_rw [tsum_subtype (subN _) (fun R ↦ w R.level)]
    rw [tsum_subtype (𝒰 N) (fun R ↦ w R.level), ← tsum_finset_sum_ennreal]
    refine tsum_le_tsum fun R ↦ ?_
    by_cases hex : ∃ Q ∈ F, R ∈ subN Q
    · obtain ⟨Q₀, hQ₀F, hRQ₀⟩ := hex
      have hsum_eq : (∑ Q ∈ F, (subN Q).indicator (fun R ↦ w R.level) R) = w R.level := by
        rw [Finset.sum_eq_single Q₀ (fun Q _ hne ↦ indicator_of_notMem (fun hRQ ↦ by
          obtain ⟨p, hpR⟩ := R.toSet_nonempty
          exact Set.disjoint_left.mp (hℳdisj Q.property Q₀.property (fun h ↦ hne (Subtype.ext h)))
            (hRQ.2 hpR) (hRQ₀.2 hpR)) _) (fun hnot ↦ (hnot hQ₀F).elim)]
        exact indicator_of_mem hRQ₀ _
      rw [hsum_eq, indicator_of_mem hRQ₀.1]
    · push Not at hex; rw [Finset.sum_eq_zero fun Q hQF ↦ indicator_of_notMem (hex Q hQF) _]
      exact zero_le
  have hgeom : ∑ k ∈ Finset.range (N + 1), (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (k + 2) +
      (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (N + 2) ≤ (ε : ℝ≥0∞) := by
    have hpow : ∀ m : ℕ, ∑ k ∈ Finset.range m, ((2 : ℝ≥0∞)⁻¹) ^ (k + 2) +
        ((2 : ℝ≥0∞)⁻¹) ^ (m + 1) ≤ 1 := fun m ↦ by
      induction m with
      | zero => simp [ENNReal.inv_le_one]
      | succ m ih =>
        rw [Finset.sum_range_succ, add_assoc]
        rwa [show ((2 : ℝ≥0∞)⁻¹) ^ (m + 2) + ((2 : ℝ≥0∞)⁻¹) ^ (m + 2) =
          ((2 : ℝ≥0∞)⁻¹) ^ (m + 1) by rw [pow_succ, ← mul_add, ENNReal.inv_two_add_inv_two,
            mul_one]]
    rw [← Finset.mul_sum, ← mul_add]; exact (mul_le_mul_right (hpow (N + 1)) _).trans_eq (mul_one _)
  calc ∑ Q ∈ F, w Q.val.level
      = ∑ k ∈ Finset.range (N + 1), ∑ Q ∈ Fk k, w Q.val.level := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := idx) (t := Finset.range (N + 1))
          (fun Q hQ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hQ)))]
    _ ≤ ∑ k ∈ Finset.range (N + 1), ((∑ Q ∈ Fk k, ∑' R : subN Q, w R.val.level) +
          (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (k + 2)) := Finset.sum_le_sum hFk_bound
    _ = (∑ Q ∈ F, ∑' R : subN Q, w R.val.level) +
          ∑ k ∈ Finset.range (N + 1), (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (k + 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_fiberwise_of_maps_to (g := idx)
          (t := Finset.range (N + 1)) (fun Q hQ ↦ Finset.mem_range.mpr
            (Nat.lt_succ_of_le (Finset.le_sup hQ))) fun Q ↦ ∑' R : subN Q, w R.val.level]
    _ ≤ (anisoDyadicContent d a b w (E N) + (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (N + 2)) +
          ∑ k ∈ Finset.range (N + 1), (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (k + 2) :=
        (add_le_add_left hsubN_sum _).trans (add_le_add_left (h𝒰sum N) _)
    _ = anisoDyadicContent d a b w (E N) + (∑ k ∈ Finset.range (N + 1),
          (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (k + 2) +
          (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (N + 2)) := by ac_rfl
    _ ≤ L + (ε : ℝ≥0∞) :=
        add_le_add (le_iSup (fun k ↦ anisoDyadicContent d a b w (E k)) N) hgeom

end AnisoDyadicContent

/-! ### Weighted Tree-Pushdown Frostman Theorem on Compact Sets -/

section CompactAnisoFrostman

private abbrev AnisoLevelBox (d : ℕ) (a b : ℕ → ℕ) (k : ℕ) :=
  Fin (2 ^ a k) × (Fin d → Fin (2 ^ b k))

private def mkAnisoBox {d : ℕ} {a b : ℕ → ℕ} (k : ℕ) (c : AnisoLevelBox d a b k) :
    AnisoDyadicBox d a b := ⟨k, c.1, c.2⟩

private noncomputable def anisoDescFinset {d : ℕ} {a b : ℕ → ℕ} (m : ℕ)
    (Q : AnisoDyadicBox d a b) : Finset (AnisoLevelBox d a b m) := by
  classical
  exact Finset.univ.filter fun c ↦ (mkAnisoBox m c).toSet ⊆ Q.toSet

private lemma mem_anisoDescFinset_iff {d : ℕ} {a b : ℕ → ℕ} {m : ℕ} {Q : AnisoDyadicBox d a b}
    {c : AnisoLevelBox d a b m} : c ∈ anisoDescFinset m Q ↔ (mkAnisoBox m c).toSet ⊆ Q.toSet := by
  classical
  simp [anisoDescFinset]

private lemma eq_ancestor_of_mem_anisoDescFinset {d : ℕ} {a b : ℕ → ℕ}
    (ha : Monotone a) (hb : Monotone b) {m : ℕ} {Q : AnisoDyadicBox d a b} (hQm : Q.level ≤ m)
    {c : AnisoLevelBox d a b m} (hc : c ∈ anisoDescFinset m Q) :
    Q = (mkAnisoBox m c).ancestor ha hb Q.level hQm := by
  obtain ⟨p, hp⟩ := (mkAnisoBox m c).toSet_nonempty
  exact AnisoDyadicBox.eq_of_level_eq_of_inter_nonempty rfl
    ⟨p, mem_anisoDescFinset_iff.mp hc hp, (mkAnisoBox m c).toSet_subset_ancestor ha hb hQm hp⟩

private noncomputable def anisoInitWeight {d : ℕ} {a b : ℕ → ℕ} (w : ℕ → ℝ≥0∞)
    (K : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) (m : ℕ) (c : AnisoLevelBox d a b m) :
    ℝ≥0∞ := by
  classical
  exact if (K ∩ (mkAnisoBox m c).toSet).Nonempty then w m else 0

private noncomputable def anisoRescaleAtLevel {d : ℕ} {a b : ℕ → ℕ}
    (ha : Monotone a) (hb : Monotone b) (w : ℕ → ℝ≥0∞) (m k : ℕ) (hk : k ≤ m)
    (u : AnisoLevelBox d a b m → ℝ≥0∞) (c : AnisoLevelBox d a b m) : ℝ≥0∞ :=
  let S := ∑ c' ∈ anisoDescFinset m ((mkAnisoBox m c).ancestor ha hb k hk), u c'
  if w k < S then u c * (w k / S) else u c

private noncomputable def anisoPushDownWeight {d : ℕ} {a b : ℕ → ℕ}
    (ha : Monotone a) (hb : Monotone b) (w : ℕ → ℝ≥0∞)
    (K : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) (m : ℕ) :
    ℕ → AnisoLevelBox d a b m → ℝ≥0∞
  | 0 => anisoInitWeight w K m
  | j + 1 => if _hj : j + 1 ≤ m then
      anisoRescaleAtLevel ha hb w m (m - (j + 1)) (Nat.sub_le m (j + 1))
        (anisoPushDownWeight ha hb w K m j)
    else anisoPushDownWeight ha hb w K m j

private lemma anisoRescaleAtLevel_le {d : ℕ} {a b : ℕ → ℕ}
    (ha : Monotone a) (hb : Monotone b) (w : ℕ → ℝ≥0∞) {m k : ℕ} (hk : k ≤ m)
    (u : AnisoLevelBox d a b m → ℝ≥0∞) (c : AnisoLevelBox d a b m) :
    anisoRescaleAtLevel ha hb w m k hk u c ≤ u c := by
  dsimp only [anisoRescaleAtLevel]; split_ifs with hlt
  · exact (mul_le_mul_right (ENNReal.div_le_of_le_mul (by rw [one_mul]; exact hlt.le)) _).trans_eq
      (mul_one _)
  · exact le_rfl

private lemma anisoRescaleAtLevel_sum_eq {d : ℕ} {a b : ℕ → ℕ}
    (ha : Monotone a) (hb : Monotone b) (w : ℕ → ℝ≥0∞) {m k : ℕ} (hk : k ≤ m)
    {u : AnisoLevelBox d a b m → ℝ≥0∞} (hu_fin : ∀ c, u c ≠ ⊤)
    (Q : AnisoDyadicBox d a b) (hQl : Q.level = k) :
    ∑ c ∈ anisoDescFinset m Q, anisoRescaleAtLevel ha hb w m k hk u c =
      min (∑ c ∈ anisoDescFinset m Q, u c) (w k) := by
  have hanc : ∀ c ∈ anisoDescFinset m Q, (mkAnisoBox m c).ancestor ha hb k hk = Q := fun c hc ↦ by
    have heq := eq_ancestor_of_mem_anisoDescFinset ha hb (hQl ▸ hk) hc; subst hQl; exact heq.symm
  have hcongr : ∑ c ∈ anisoDescFinset m Q, anisoRescaleAtLevel ha hb w m k hk u c =
      ∑ c ∈ anisoDescFinset m Q, if w k < ∑ c' ∈ anisoDescFinset m Q, u c' then
        u c * (w k / ∑ c' ∈ anisoDescFinset m Q, u c') else u c :=
    Finset.sum_congr rfl fun c hc ↦ by simp only [anisoRescaleAtLevel, hanc c hc]
  rw [hcongr]
  by_cases hlt : w k < ∑ c' ∈ anisoDescFinset m Q, u c'
  · simp only [hlt, ↓reduceIte, ← Finset.sum_mul, min_eq_right hlt.le]
    rw [mul_comm, ENNReal.div_mul_cancel (lt_of_le_of_lt zero_le hlt).ne'
      (ENNReal.sum_ne_top.mpr fun c' _ ↦ hu_fin c')]
  · simp only [hlt, ↓reduceIte, min_eq_left (not_lt.mp hlt)]

private lemma anisoPushDownWeight_ne_top {d : ℕ} {a b : ℕ → ℕ}
    (ha : Monotone a) (hb : Monotone b) {w : ℕ → ℝ≥0∞} (hw : ∀ k, w k < ⊤)
    (K : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) (m : ℕ) :
    ∀ j c, anisoPushDownWeight ha hb w K m j c ≠ ⊤ := fun j ↦ by
  induction j with
  | zero =>
    intro c
    classical
    dsimp only [anisoPushDownWeight, anisoInitWeight]
    split_ifs <;> [exact (hw m).ne; exact ENNReal.zero_ne_top]
  | succ j ih =>
    intro c; dsimp only [anisoPushDownWeight]; split_ifs
    · exact ne_top_of_le_ne_top (ih c) (anisoRescaleAtLevel_le ha hb w _ _ c)
    · exact ih c

private lemma anisoPushDownWeight_zero_of_disjoint {d : ℕ} {a b : ℕ → ℕ}
    (ha : Monotone a) (hb : Monotone b) (w : ℕ → ℝ≥0∞)
    (K : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) (m : ℕ) :
    ∀ j c, ¬ (K ∩ (mkAnisoBox m c).toSet).Nonempty →
      anisoPushDownWeight ha hb w K m j c = 0 := fun j ↦ by
  induction j with
  | zero =>
    intro c hc
    classical
    simp [anisoPushDownWeight, anisoInitWeight, hc]
  | succ j ih =>
    intro c hc; dsimp only [anisoPushDownWeight]; split_ifs
    · exact le_bot_iff.mp ((anisoRescaleAtLevel_le ha hb w _ _ c).trans_eq (ih c hc))
    · exact ih c hc

private lemma anisoPushDownWeight_sum_le {d : ℕ} {a b : ℕ → ℕ}
    (ha : Monotone a) (hb : Monotone b) {w : ℕ → ℝ≥0∞} (hw : ∀ k, w k < ⊤)
    (K : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) (m : ℕ) :
    ∀ j (Q : AnisoDyadicBox d a b), m - j ≤ Q.level → Q.level ≤ m →
      ∑ c ∈ anisoDescFinset m Q, anisoPushDownWeight ha hb w K m j c ≤ w Q.level := fun j ↦ by
  induction j with
  | zero =>
    intro Q hlo hhi; have hQm : Q.level = m := le_antisymm hhi hlo
    let c₀ : AnisoLevelBox d a b m :=
      (Fin.cast (by rw [hQm]) Q.tCoord, fun i ↦ Fin.cast (by rw [hQm]) (Q.xCoord i))
    have hsub : anisoDescFinset m Q ⊆ {c₀} := fun c hc ↦ by
      obtain ⟨p, hp⟩ := (mkAnisoBox m c).toSet_nonempty
      have heq := AnisoDyadicBox.eq_of_level_eq_of_inter_nonempty hQm.symm
        ⟨p, hp, mem_anisoDescFinset_iff.mp hc hp⟩
      rw [Finset.mem_singleton]
      exact Prod.ext (Fin.ext (congrArg (fun R : AnisoDyadicBox d a b ↦ (R.tCoord : ℕ)) heq))
        (funext fun i ↦ Fin.ext (congrArg (fun R : AnisoDyadicBox d a b ↦ (R.xCoord i : ℕ)) heq))
    refine (Finset.sum_le_sum_of_subset hsub).trans ?_
    rw [Finset.sum_singleton]
    classical
    dsimp only [anisoPushDownWeight, anisoInitWeight]; rw [hQm]
    split_ifs <;> [exact le_rfl; exact zero_le]
  | succ j ih =>
    intro Q hlo hhi; dsimp only [anisoPushDownWeight]; split_ifs with hj1
    · rcases eq_or_lt_of_le hlo with hEq | hLt
      · rw [anisoRescaleAtLevel_sum_eq ha hb w (Nat.sub_le m (j + 1))
          (anisoPushDownWeight_ne_top ha hb hw K m j) Q hEq.symm, hEq]; exact min_le_right _ _
      · exact (Finset.sum_le_sum fun c _ ↦ anisoRescaleAtLevel_le ha hb w _ _ c).trans
          (ih Q (by omega) hhi)
    · exact ih Q (by omega) hhi

private lemma exists_aniso_saturated_ancestor {d : ℕ} {a b : ℕ → ℕ}
    (ha : Monotone a) (hb : Monotone b) {w : ℕ → ℝ≥0∞} (hw : ∀ k, w k < ⊤)
    (K : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) (m : ℕ) :
    ∀ j, j ≤ m → ∀ (c : AnisoLevelBox d a b m), (K ∩ (mkAnisoBox m c).toSet).Nonempty →
      ∃ k, m - j ≤ k ∧ ∃ (hkm : k ≤ m),
        ∑ c' ∈ anisoDescFinset m ((mkAnisoBox m c).ancestor ha hb k hkm),
          anisoPushDownWeight ha hb w K m j c' = w k := fun j ↦ by
  induction j with
  | zero =>
    intro _ c hc; refine ⟨m, by omega, le_rfl, ?_⟩
    have hdesc : anisoDescFinset m (mkAnisoBox m c) = {c} := by
      ext c'; rw [mem_anisoDescFinset_iff, Finset.mem_singleton]
      refine ⟨fun hc' ↦ ?_, by rintro rfl; exact Subset.rfl⟩
      obtain ⟨p, hp⟩ := (mkAnisoBox m c').toSet_nonempty
      have heq := AnisoDyadicBox.eq_of_level_eq_of_inter_nonempty (Q := mkAnisoBox m c')
        (R := mkAnisoBox m c) rfl ⟨p, hp, hc' hp⟩
      exact Prod.ext (Fin.ext (congrArg (fun R : AnisoDyadicBox d a b ↦ (R.tCoord : ℕ)) heq))
        (funext fun i ↦ Fin.ext (congrArg (fun R : AnisoDyadicBox d a b ↦ (R.xCoord i : ℕ)) heq))
    have hanc : (mkAnisoBox m c).ancestor ha hb m le_rfl = mkAnisoBox m c :=
      AnisoDyadicBox.ancestor_self ha hb (mkAnisoBox m c)
    rw [hanc, hdesc, Finset.sum_singleton]
    classical
    simp [anisoPushDownWeight, anisoInitWeight, hc]
  | succ j ih =>
    intro hj1 c hc
    have hstep : anisoPushDownWeight ha hb w K m (j + 1) =
        anisoRescaleAtLevel ha hb w m (m - (j + 1)) (Nat.sub_le m (j + 1))
          (anisoPushDownWeight ha hb w K m j) := by simp [anisoPushDownWeight, hj1]
    set Q₀ := (mkAnisoBox m c).ancestor ha hb (m - (j + 1)) (Nat.sub_le m (j + 1))
    by_cases hgt : w (m - (j + 1)) <
        ∑ c' ∈ anisoDescFinset m Q₀, anisoPushDownWeight ha hb w K m j c'
    · refine ⟨m - (j + 1), le_rfl, Nat.sub_le m (j + 1), ?_⟩
      rw [hstep, anisoRescaleAtLevel_sum_eq ha hb w (Nat.sub_le m (j + 1))
        (anisoPushDownWeight_ne_top ha hb hw K m j) Q₀ rfl, min_eq_right hgt.le]
    · obtain ⟨k, hklo, hkhi, hsat⟩ := ih (by omega) c hc
      refine ⟨k, by omega, hkhi, ?_⟩
      set Qk := (mkAnisoBox m c).ancestor ha hb k hkhi
      have hsub : anisoDescFinset m Qk ⊆ anisoDescFinset m Q₀ := fun _ hc' ↦ by
        obtain ⟨p, hp⟩ := (mkAnisoBox m c).toSet_nonempty
        have hkl : m - (j + 1) ≤ k := by omega
        have heq : Q₀ = Qk.ancestor ha hb (m - (j + 1)) hkl :=
          AnisoDyadicBox.eq_of_level_eq_of_inter_nonempty rfl
            ⟨p, (mkAnisoBox m c).toSet_subset_ancestor ha hb _ hp,
              Qk.toSet_subset_ancestor ha hb hkl
                ((mkAnisoBox m c).toSet_subset_ancestor ha hb hkhi hp)⟩
        exact mem_anisoDescFinset_iff.mpr
          ((mem_anisoDescFinset_iff.mp hc').trans (heq ▸ Qk.toSet_subset_ancestor ha hb hkl))
      have hcongr : ∑ c' ∈ anisoDescFinset m Qk, anisoPushDownWeight ha hb w K m (j + 1) c' =
          ∑ c' ∈ anisoDescFinset m Qk, anisoPushDownWeight ha hb w K m j c' :=
        Finset.sum_congr rfl fun c' hc' ↦ by
          have hanc_d : (mkAnisoBox m c').ancestor ha hb (m - (j + 1)) (Nat.sub_le m (j + 1)) =
              Q₀ := (eq_ancestor_of_mem_anisoDescFinset ha hb (Q := Q₀)
                (Nat.sub_le m (j + 1)) (hsub hc')).symm
          simp only [hstep, anisoRescaleAtLevel, hanc_d, hgt, ↓reduceIte]
      rw [hcongr]; exact hsat

private noncomputable def anisoApproxAtom {d : ℕ} {a b : ℕ → ℕ}
    (w : ℕ → ℝ≥0∞) (ha : Monotone a) (hb : Monotone b)
    (K : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) (m : ℕ) (c : AnisoLevelBox d a b m) :
    Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) := by
  classical
  exact if h : (K ∩ (mkAnisoBox m c).toSet).Nonempty then
    anisoPushDownWeight ha hb w K m m c • Measure.dirac (Classical.choose h) else 0

private noncomputable def anisoApproxMeasure {d : ℕ} {a b : ℕ → ℕ}
    (ha : Monotone a) (hb : Monotone b) (w : ℕ → ℝ≥0∞)
    (K : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) (m : ℕ) :
    Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :=
  Measure.sum (anisoApproxAtom w ha hb K m)

private lemma anisoApproxMeasure_apply_toSet {d : ℕ} {a b : ℕ → ℕ}
    (ha : Monotone a) (hb : Monotone b) (w : ℕ → ℝ≥0∞)
    (K : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) (m : ℕ)
    (Q : AnisoDyadicBox d a b) (hQm : Q.level ≤ m) :
    anisoApproxMeasure ha hb w K m Q.toSet =
      ∑ c ∈ anisoDescFinset m Q, anisoPushDownWeight ha hb w K m m c := by
  classical
  dsimp only [anisoApproxMeasure]
  rw [Measure.sum_apply _ Q.measurableSet_toSet, tsum_fintype,
    ← Finset.sum_subset (Finset.subset_univ (anisoDescFinset m Q))]
  · refine Finset.sum_congr rfl fun c hc ↦ ?_
    dsimp only [anisoApproxAtom]; split_ifs with h
    · simp [Measure.dirac_apply' _ Q.measurableSet_toSet,
        (mem_anisoDescFinset_iff.mp hc) (Classical.choose_spec h).2]
    · simp [anisoPushDownWeight_zero_of_disjoint ha hb w K m m c h]
  · intro c _ hcnot; dsimp only [anisoApproxAtom]; split_ifs with h
    · have hdisj : Disjoint (mkAnisoBox m c).toSet Q.toSet := by
        rcases AnisoDyadicBox.dichotomy ha hb (mkAnisoBox m c) Q with hd | hsub | hsub
        · exact hd
        · exact (hcnot (mem_anisoDescFinset_iff.mpr hsub)).elim
        · obtain ⟨p, hpQ⟩ := Q.toSet_nonempty
          have hsub_anc := (mkAnisoBox m c).toSet_subset_ancestor ha hb hQm
          have heq : Q = (mkAnisoBox m c).ancestor ha hb Q.level hQm :=
            AnisoDyadicBox.eq_of_level_eq_of_inter_nonempty rfl ⟨p, hpQ, hsub_anc (hsub hpQ)⟩
          exact (hcnot (mem_anisoDescFinset_iff.mpr (heq ▸ hsub_anc))).elim
      simp [Measure.dirac_apply' _ Q.measurableSet_toSet,
        Set.disjoint_left.mp hdisj (Classical.choose_spec h).2]
    · simp

private lemma anisoApproxMeasure_compl_eq_zero {d : ℕ} {a b : ℕ → ℕ}
    (ha : Monotone a) (hb : Monotone b) (w : ℕ → ℝ≥0∞)
    (K : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) (hK : MeasurableSet K) (m : ℕ) :
    anisoApproxMeasure ha hb w K m Kᶜ = 0 := by
  classical
  dsimp only [anisoApproxMeasure]
  rw [Measure.sum_apply _ hK.compl, tsum_fintype]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  dsimp only [anisoApproxAtom]; split_ifs with h
  · simp [Measure.dirac_apply' _ hK.compl, (Classical.choose_spec h).1]
  · simp

private lemma anisoApproxMeasure_univ_le {d : ℕ} {a b : ℕ → ℕ}
    (ha0 : a 0 = 0) (hb0 : b 0 = 0) (ha : Monotone a) (hb : Monotone b)
    {w : ℕ → ℝ≥0∞} (hw : ∀ k, w k < ⊤)
    (K : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) (m : ℕ) :
    anisoApproxMeasure ha hb w K m univ ≤ w 0 := by
  classical
  have hroot : anisoDescFinset m (AnisoDyadicBox.root d a b) = Finset.univ := by
    ext c
    simp [mem_anisoDescFinset_iff, ha0, hb0, AnisoDyadicBox.toSet_subset_anisoHalfOpenUnitCube]
  dsimp only [anisoApproxMeasure]
  rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  rw [Finset.sum_congr rfl fun c _ ↦ show anisoApproxAtom w ha hb K m c univ =
      anisoPushDownWeight ha hb w K m m c by
    dsimp only [anisoApproxAtom]; split_ifs with h
    · simp
    · simp [anisoPushDownWeight_zero_of_disjoint ha hb w K m m c h], ← hroot]
  exact anisoPushDownWeight_sum_le ha hb hw K m m (AnisoDyadicBox.root d a b) (by simp)
    (Nat.zero_le m)

private lemma anisoDyadicContent_le_approxMeasure_univ {d : ℕ} {a b : ℕ → ℕ}
    (ha : Monotone a) (hb : Monotone b) {w : ℕ → ℝ≥0∞} (hw : ∀ k, w k < ⊤)
    {K : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hKsub : K ⊆ anisoHalfOpenUnitCube d)
    (m : ℕ) :
    anisoDyadicContent d a b w K ≤ anisoApproxMeasure ha hb w K m univ := by
  classical
  let 𝒰 : Set (AnisoDyadicBox d a b) :=
    {Q | Q.level ≤ m ∧ anisoApproxMeasure ha hb w K m Q.toSet = w Q.level}
  have hcov : K ⊆ ⋃ Q ∈ 𝒰, Q.toSet := fun p hpK ↦ by
    have hpU := hKsub hpK
    let c : AnisoLevelBox d a b m :=
      ((AnisoDyadicBox.ofPoint a b m hpU).tCoord, (AnisoDyadicBox.ofPoint a b m hpU).xCoord)
    have hpc := AnisoDyadicBox.mem_ofPoint (a := a) (b := b) m hpU
    obtain ⟨k, _, hkm, hsat⟩ :=
      exists_aniso_saturated_ancestor ha hb hw K m m le_rfl c ⟨p, hpK, hpc⟩
    exact mem_iUnion₂.mpr ⟨(mkAnisoBox m c).ancestor ha hb k hkm,
      ⟨hkm, by rw [anisoApproxMeasure_apply_toSet ha hb w K m _ hkm]; exact hsat⟩,
      (mkAnisoBox m c).toSet_subset_ancestor ha hb hkm hpc⟩
  obtain ⟨ℳ, hℳ𝒰, hℳcov, hℳdisj, _, _⟩ :=
    AnisoDyadicBox.exists_pairwiseDisjoint_subcover ha hb w 𝒰
  refine (iInf₂_le ℳ (hcov.trans hℳcov)).trans ?_
  let S0 : Set (AnisoDyadicBox d a b) := {Q | Q.level ≤ m}
  have hS0 : S0.Finite := by
    rw [show S0 = ⋃ k ∈ Finset.range (m + 1), range (mkAnisoBox (d := d) (a := a) (b := b) k) from
      by ext Q; simp only [S0, mem_ofPred_eq, mem_iUnion, Finset.mem_range, mem_range]
         exact ⟨fun hQ ↦ ⟨Q.level, Nat.lt_succ_of_le hQ, ⟨Q.tCoord, Q.xCoord⟩, by cases Q; rfl⟩,
           fun ⟨k, hk, c, h⟩ ↦ h ▸ Nat.lt_succ_iff.mp hk⟩]
    exact (Finset.finite_toSet _).biUnion fun _ _ ↦ finite_range _
  have hfin : ℳ.Finite := hS0.subset fun Q hQ ↦ (hℳ𝒰 hQ).1
  lift ℳ to Finset (AnisoDyadicBox d a b) using hfin
  have hcoe : ∑' Q : (ℳ : Set (AnisoDyadicBox d a b)), w Q.val.level = ∑ Q ∈ ℳ, w Q.level := by
    rw [tsum_fintype]; exact Finset.sum_coe_sort ℳ (fun Q ↦ w Q.level)
  calc ∑' Q : (ℳ : Set (AnisoDyadicBox d a b)), w Q.val.level
      = ∑ Q ∈ ℳ, w Q.level := hcoe
    _ = ∑ Q ∈ ℳ, anisoApproxMeasure ha hb w K m Q.toSet :=
        Finset.sum_congr rfl fun Q hQ ↦ (hℳ𝒰 hQ).2.symm
    _ = anisoApproxMeasure ha hb w K m (⋃ Q ∈ ℳ, Q.toSet) :=
        (measure_biUnion_finset hℳdisj (fun Q _ ↦ Q.measurableSet_toSet)).symm
    _ ≤ anisoApproxMeasure ha hb w K m univ := measure_mono (subset_univ _)

private def openAnisoBox {d : ℕ} (t₀ t₁ : ℝ) (x₀ x₁ : Fin d → ℝ) :
    Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :=
  {p | p.fst ∈ Ioo t₀ t₁ ∧ ∀ j : Fin d, p.snd j ∈ Ioo (x₀ j) (x₁ j)}

private lemma isOpen_openAnisoBox {d : ℕ} (t₀ t₁ : ℝ) (x₀ x₁ : Fin d → ℝ) :
    IsOpen (openAnisoBox t₀ t₁ x₀ x₁) := by
  rw [show openAnisoBox t₀ t₁ x₀ x₁ = (WithLp.fst ⁻¹' Ioo t₀ t₁) ∩
      ⋂ j : Fin d, (fun p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ↦ p.snd j) ⁻¹'
        Ioo (x₀ j) (x₁ j) from by ext p; simp [openAnisoBox]]
  exact (isOpen_Ioo.preimage (WithLp.continuous_fst 2 ℝ (EuclideanSpace ℝ (Fin d)))).inter
    (isOpen_iInter_of_finite fun j ↦ isOpen_Ioo.preimage ((EuclideanSpace.proj j).continuous.comp
      (WithLp.continuous_snd 2 ℝ (EuclideanSpace ℝ (Fin d)))))

private lemma anisoApproxMeasure_subset_finset_le {d : ℕ} {a b : ℕ → ℕ}
    (ha : Monotone a) (hb : Monotone b) {w : ℕ → ℝ≥0∞} (hw : ∀ k, w k < ⊤)
    {K : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hKsub : K ⊆ anisoHalfOpenUnitCube d)
    (hKm : MeasurableSet K) {k m : ℕ} (hkm : k ≤ m)
    {G : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))}
    {ℱ : Finset (AnisoLevelBox d a b k)}
    (hℱ : ∀ c : AnisoLevelBox d a b k, (G ∩ (mkAnisoBox k c).toSet).Nonempty → c ∈ ℱ) :
    anisoApproxMeasure ha hb w K m G ≤ (ℱ.card : ℝ≥0∞) * w k := by
  have hcov : K ∩ G ⊆ ⋃ c ∈ ℱ, (mkAnisoBox k c).toSet := fun p ⟨hpK, hpG⟩ ↦ by
    have hpU := hKsub hpK
    let c : AnisoLevelBox d a b k :=
      ((AnisoDyadicBox.ofPoint a b k hpU).tCoord, (AnisoDyadicBox.ofPoint a b k hpU).xCoord)
    have hpc := AnisoDyadicBox.mem_ofPoint (a := a) (b := b) k hpU
    exact mem_iUnion₂.mpr ⟨c, hℱ c ⟨p, hpG, hpc⟩, hpc⟩
  have hG_eq : anisoApproxMeasure ha hb w K m G = anisoApproxMeasure ha hb w K m (K ∩ G) := by
    refine le_antisymm ?_ (measure_mono inter_subset_right)
    have h0 := measure_mono_null (inter_subset_left (s := Kᶜ) (t := G))
      (anisoApproxMeasure_compl_eq_zero ha hb w K hKm m)
    have hsub : G ⊆ (K ∩ G) ∪ (Kᶜ ∩ G) := fun p hp ↦ by
      by_cases hpK : p ∈ K
      · exact Or.inl ⟨hpK, hp⟩
      · exact Or.inr ⟨hpK, hp⟩
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans_eq (by rw [h0, add_zero]))
  calc anisoApproxMeasure ha hb w K m G = anisoApproxMeasure ha hb w K m (K ∩ G) := hG_eq
    _ ≤ ∑ c ∈ ℱ, anisoApproxMeasure ha hb w K m (mkAnisoBox k c).toSet :=
        (measure_mono hcov).trans (measure_biUnion_finset_le ℱ _)
    _ ≤ ∑ _c ∈ ℱ, w k := Finset.sum_le_sum fun c _ ↦ by
        rw [anisoApproxMeasure_apply_toSet ha hb w K m _ hkm]
        exact anisoPushDownWeight_sum_le ha hb hw K m m _ (by omega) hkm
    _ = (ℱ.card : ℝ≥0∞) * w k := by simp

private lemma card_anisoLevelBox_le {d k : ℕ} {a b : ℕ → ℕ}
    {ℱ : Finset (AnisoLevelBox d a b k)} {lt ht : ℤ} {lx hx : Fin d → ℤ} {Bt Bx : ℕ}
    (hBt : ∀ c ∈ ℱ, lt ≤ (c.1 : ℤ) ∧ (c.1 : ℤ) ≤ ht)
    (hBx : ∀ c ∈ ℱ, ∀ j : Fin d, lx j ≤ (c.2 j : ℤ) ∧ (c.2 j : ℤ) ≤ hx j)
    (hct : (Finset.Icc lt ht).card ≤ Bt) (hcx : ∀ j : Fin d, (Finset.Icc (lx j) (hx j)).card ≤ Bx) :
    ℱ.card ≤ Bt * Bx ^ d := by
  classical
  let box := (Finset.Icc lt ht) ×ˢ Fintype.piFinset fun j ↦ Finset.Icc (lx j) (hx j)
  let emb : AnisoLevelBox d a b k → ℤ × (Fin d → ℤ) := fun c ↦ ((c.1 : ℤ), fun j ↦ (c.2 j : ℤ))
  have hinj : Set.InjOn emb ℱ := fun c₁ _ c₂ _ hEq ↦ Prod.ext
    (Fin.ext (Nat.cast_injective (Int.ofNat.inj (congrArg Prod.fst hEq))))
    (funext fun j ↦ Fin.ext (Nat.cast_injective (Int.ofNat.inj
      (congrArg (fun p : ℤ × (Fin d → ℤ) ↦ p.2 j) hEq))))
  have hmaps : ∀ c ∈ ℱ, emb c ∈ box := fun c hc ↦ Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr (hBt c hc),
      Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Icc.mpr (hBx c hc j)⟩
  calc ℱ.card ≤ box.card := Finset.card_le_card_of_injOn emb hmaps hinj
    _ = (Finset.Icc lt ht).card * ∏ j : Fin d, (Finset.Icc (lx j) (hx j)).card := by
        rw [Finset.card_product, Fintype.card_piFinset]
    _ ≤ Bt * ∏ _j : Fin d, Bx := by refine Nat.mul_le_mul hct ?_; gcongr with j _; exact hcx j
    _ = Bt * Bx ^ d := by simp

private lemma coord_inter_Ioo_bounds {M : ℕ} {u v s : ℝ} (hs : 0 < s) (huv : v - u < 2 * s)
    {c : Fin M} (h : (Ioo u v ∩ Ico ((c : ℝ) * s) (((c : ℕ) + 1 : ℝ) * s)).Nonempty) :
    ⌊u / s⌋ ≤ (c : ℤ) ∧ (c : ℤ) ≤ ⌊u / s⌋ + 2 := by
  obtain ⟨y, hyIoo, hyIco⟩ := h
  have h1 : (⌊u / s⌋ : ℝ) < (c : ℝ) + 1 :=
    (Int.floor_le _).trans_lt ((div_lt_iff₀ hs).mpr (hyIoo.1.trans hyIco.2))
  have h2 : (c : ℝ) < v / s := (lt_div_iff₀ hs).mpr (hyIco.1.trans_lt hyIoo.2)
  have hsplit : v / s = u / s + (v - u) / s := by ring
  have hdiv : (v - u) / s < 2 := (div_lt_iff₀ hs).mpr (by linarith)
  have hfl2 : u / s < (⌊u / s⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hlo : (⌊u / s⌋ : ℤ) < (c : ℤ) + 1 := by
    exact_mod_cast (by simpa using h1 : ((⌊u / s⌋ : ℤ) : ℝ) < (((c : ℤ) + 1 : ℤ) : ℝ))
  have hhi : (c : ℤ) < ⌊u / s⌋ + 3 := by
    have hhiR : (c : ℝ) < (⌊u / s⌋ : ℝ) + 3 := by linarith
    exact_mod_cast (by simpa using hhiR : ((c : ℤ) : ℝ) < ((⌊u / s⌋ + 3 : ℤ) : ℝ))
  exact ⟨by omega, by omega⟩

private lemma card_anisoBox_inter_openAnisoBox_le_three {d : ℕ} {a b : ℕ → ℕ} (k : ℕ)
    {t₀ t₁ : ℝ} {x₀ x₁ : Fin d → ℝ}
    (ht : t₁ - t₀ < 2 * (2 : ℝ) ^ (-(a k : ℤ)))
    (hx : ∀ j : Fin d, x₁ j - x₀ j < 2 * (2 : ℝ) ^ (-(b k : ℤ))) :
    ∃ ℱ : Finset (AnisoLevelBox d a b k), ℱ.card ≤ 3 ^ (1 + d) ∧
      ∀ c : AnisoLevelBox d a b k,
        (openAnisoBox t₀ t₁ x₀ x₁ ∩ (mkAnisoBox k c).toSet).Nonempty → c ∈ ℱ := by
  classical
  let ℱ := Finset.univ.filter fun c : AnisoLevelBox d a b k ↦
    (openAnisoBox t₀ t₁ x₀ x₁ ∩ (mkAnisoBox k c).toSet).Nonempty
  refine ⟨ℱ, ?_, fun c hc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩⟩
  simpa [pow_add, pow_one] using card_anisoLevelBox_le (ℱ := ℱ)
    (lt := ⌊t₀ / (2 : ℝ) ^ (-(a k : ℤ))⌋) (ht := ⌊t₀ / (2 : ℝ) ^ (-(a k : ℤ))⌋ + 2)
    (lx := fun j ↦ ⌊x₀ j / (2 : ℝ) ^ (-(b k : ℤ))⌋)
    (hx := fun j ↦ ⌊x₀ j / (2 : ℝ) ^ (-(b k : ℤ))⌋ + 2) (Bt := 3) (Bx := 3)
    (fun c hc ↦ let ⟨p, hpG, hpC⟩ := (Finset.mem_filter.mp hc).2
      coord_inter_Ioo_bounds (by positivity) ht ⟨p.fst, hpG.1, hpC.1⟩)
    (fun c hc j ↦ let ⟨p, hpG, hpC⟩ := (Finset.mem_filter.mp hc).2
      coord_inter_Ioo_bounds (by positivity) (hx j) ⟨p.snd j, hpG.2 j, hpC.2 j⟩)
    (by rw [Int.card_Icc]; omega) (fun _ ↦ by rw [Int.card_Icc]; omega)

private lemma card_anisoBox_inter_halfOpen_two {d : ℕ} {a b : ℕ → ℕ} (Q : AnisoDyadicBox d a b) :
    let st := (2 : ℝ) ^ (-(a Q.level : ℤ)); let sx := (2 : ℝ) ^ (-(b Q.level : ℤ))
    let t₀ := (Q.tCoord : ℝ) * st - st / 2; let t₁ := ((Q.tCoord : ℕ) + 1 : ℝ) * st
    let x₀ := fun j : Fin d ↦ (Q.xCoord j : ℝ) * sx - sx / 2
    let x₁ := fun j : Fin d ↦ ((Q.xCoord j : ℕ) + 1 : ℝ) * sx
    Q.toSet ⊆ openAnisoBox t₀ t₁ x₀ x₁ ∧ ∃ ℱ : Finset (AnisoLevelBox d a b Q.level),
      ℱ.card ≤ 2 ^ (1 + d) ∧ ∀ c : AnisoLevelBox d a b Q.level,
        (openAnisoBox t₀ t₁ x₀ x₁ ∩ (mkAnisoBox Q.level c).toSet).Nonempty → c ∈ ℱ := by
  classical
  dsimp only; set st := (2 : ℝ) ^ (-(a Q.level : ℤ)); set sx := (2 : ℝ) ^ (-(b Q.level : ℤ))
  have hst : 0 < st := by positivity
  have hsx : 0 < sx := by positivity
  refine ⟨fun p hp ↦ ⟨⟨by linarith [hp.1.1], hp.1.2⟩,
    fun j ↦ ⟨by linarith [(hp.2 j).1], (hp.2 j).2⟩⟩, ?_⟩
  let ℱ := Finset.univ.filter fun c : AnisoLevelBox d a b Q.level ↦
    (openAnisoBox ((Q.tCoord : ℝ) * st - st / 2) (((Q.tCoord : ℕ) + 1 : ℝ) * st)
      (fun j ↦ (Q.xCoord j : ℝ) * sx - sx / 2) (fun j ↦ ((Q.xCoord j : ℕ) + 1 : ℝ) * sx) ∩
      (mkAnisoBox Q.level c).toSet).Nonempty
  refine ⟨ℱ, ?_, fun c hc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩⟩
  have hbound : ∀ {M : ℕ} {q : Fin M} {s : ℝ} (_hs : 0 < s) {c : Fin M},
      (Ioo ((q : ℝ) * s - s / 2) (((q : ℕ) + 1 : ℝ) * s) ∩
        Ico ((c : ℝ) * s) (((c : ℕ) + 1 : ℝ) * s)).Nonempty →
      (q : ℤ) - 1 ≤ (c : ℤ) ∧ (c : ℤ) ≤ (q : ℤ) := fun {M q s} hs {c} ⟨y, hy1, hy2⟩ ↦ by
    have hmul1 : ((q : ℝ) - 1 / 2) * s < ((c : ℕ) + 1 : ℝ) * s := by
      have hsub : (q : ℝ) * s - s / 2 = ((q : ℝ) - 1 / 2) * s := by ring
      linarith [hy1.1, hy2.2, hsub]
    have h1 : (q : ℝ) - 1 / 2 < (c : ℕ) + 1 := lt_of_mul_lt_mul_right hmul1 hs.le
    have h2 : (c : ℝ) < (q : ℕ) + 1 := lt_of_mul_lt_mul_right (hy2.1.trans_lt hy1.2) hs.le
    have hloZ : (q : ℤ) - 1 < (c : ℤ) + 1 := by
      exact_mod_cast (by push_cast; linarith : (((q : ℤ) - 1 : ℤ) : ℝ) < (((c : ℤ) + 1 : ℤ) : ℝ))
    have hhiZ : (c : ℤ) < (q : ℤ) + 1 := by
      exact_mod_cast (by push_cast; exact h2 : ((c : ℤ) : ℝ) < (((q : ℤ) + 1 : ℤ) : ℝ))
    exact ⟨by omega, by omega⟩
  simpa [pow_add, pow_one] using card_anisoLevelBox_le (ℱ := ℱ)
    (lt := (Q.tCoord : ℤ) - 1) (ht := (Q.tCoord : ℤ))
    (lx := fun j ↦ (Q.xCoord j : ℤ) - 1) (hx := fun j ↦ (Q.xCoord j : ℤ)) (Bt := 2) (Bx := 2)
    (fun c hc ↦ let ⟨p, hpG, hpC⟩ := (Finset.mem_filter.mp hc).2
      hbound hst ⟨p.fst, hpG.1, hpC.1⟩)
    (fun c hc j ↦ let ⟨p, hpG, hpC⟩ := (Finset.mem_filter.mp hc).2
      hbound hsx ⟨p.snd j, hpG.2 j, hpC.2 j⟩)
    (by rw [Int.card_Icc]; omega) (fun _ ↦ by rw [Int.card_Icc]; omega)

private lemma measure_open_le_of_eventually_le {X : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [BorelSpace X] [HasOuterApproxClosed X]
    {L : Filter ℕ} [L.NeBot] {μs : ℕ → FiniteMeasure X} {μ : FiniteMeasure X}
    (hL : Tendsto μs L (𝓝 μ)) {G : Set X} (hG : IsOpen G) {B : ℝ≥0∞}
    (hev : ∀ᶠ m in L, (μs m : Measure X) G ≤ B) : (μ : Measure X) G ≤ B := by
  have hlimsup : L.limsup (fun m ↦ (μs m : Measure X) Gᶜ) ≤ (μ : Measure X) Gᶜ :=
    FiniteMeasure.limsup_measure_closed_le_of_tendsto hL (isClosed_compl_iff.mpr hG)
  have huniv_lim : Tendsto (fun m ↦ (μs m : Measure X) univ) L (𝓝 ((μ : Measure X) univ)) := by
    have h1 : Tendsto (fun m ↦ ((μs m).mass : ℝ≥0∞)) L (𝓝 (μ.mass : ℝ≥0∞)) :=
      (ENNReal.continuous_coe.tendsto _).comp hL.mass
    simpa only [FiniteMeasure.ennreal_mass] using h1
  have hev_le : ∀ᶠ m in L, (μs m : Measure X) univ ≤ B + (μs m : Measure X) Gᶜ :=
    hev.mono fun m hm ↦ (measure_add_measure_compl (μ := (μs m : Measure X))
      hG.measurableSet).symm.trans_le (add_le_add_left hm _)
  have hmono : Monotone (fun t : ℝ≥0∞ ↦ B + t) := fun _ _ h ↦ add_le_add_right h B
  have hμ_univ_le : (μ : Measure X) univ ≤ B + (μ : Measure X) Gᶜ := by
    calc (μ : Measure X) univ
        = L.limsup (fun m ↦ (μs m : Measure X) univ) := huniv_lim.limsup_eq.symm
      _ ≤ L.limsup (fun m ↦ B + (μs m : Measure X) Gᶜ) := limsup_le_limsup hev_le
      _ = B + L.limsup (fun m ↦ (μs m : Measure X) Gᶜ) :=
          (hmono.map_limsup_of_continuousAt (F := L) _
            (continuous_const.add continuous_id).continuousAt).symm
      _ ≤ B + (μ : Measure X) Gᶜ := add_le_add_right hlimsup B
  rw [← measure_add_measure_compl (μ := (μ : Measure X)) hG.measurableSet] at hμ_univ_le
  exact (ENNReal.add_le_add_iff_right (measure_ne_top (μ : Measure X) _)).mp hμ_univ_le

/-- **Weighted Tree-Pushdown Frostman Theorem on compact sets** (unscaled form with interior,
half-open dyadic, and arbitrary shifted closed-box bounds). -/
theorem exists_anisoFrostmanMeasure_of_isCompact_closedBox {d : ℕ} {a b : ℕ → ℕ}
    (ha0 : a 0 = 0) (hb0 : b 0 = 0) (ha : Monotone a) (hb : Monotone b)
    {w : ℕ → ℝ≥0∞} (hw : ∀ k, w k < ⊤)
    {K : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hK : IsCompact K)
    (hKsub : K ⊆ anisoHalfOpenUnitCube d) :
    ∃ μ : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))),
      IsFiniteMeasure μ ∧ μ Kᶜ = 0 ∧ anisoDyadicContent d a b w K ≤ μ K ∧
      (∀ Q : AnisoDyadicBox d a b, μ (interior Q.toSet) ≤ w Q.level) ∧
      (∀ Q : AnisoDyadicBox d a b, μ Q.toSet ≤ (2 : ℝ≥0∞) ^ (1 + d) * w Q.level) ∧
      (∀ (k : ℕ) (t₀ : ℝ) (x₀ : Fin d → ℝ) {r_t r_x : ℝ},
        0 ≤ r_t → r_t ≤ (2 : ℝ) ^ (-(a k : ℤ)) → 0 ≤ r_x → r_x ≤ (2 : ℝ) ^ (-(b k : ℤ)) →
        μ {p | p.fst ∈ Icc t₀ (t₀ + r_t) ∧ ∀ j : Fin d, p.snd j ∈ Icc (x₀ j) (x₀ j + r_x)} ≤
          (3 : ℝ≥0∞) ^ (1 + d) * w k) := by
  have hKm : MeasurableSet K := hK.measurableSet
  let ν : ℕ → FiniteMeasure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) := fun m ↦
    ⟨anisoApproxMeasure ha hb w K m,
      ⟨(anisoApproxMeasure_univ_le ha0 hb0 ha hb hw K m).trans_lt (hw 0)⟩⟩
  let C₀ : ℝ≥0 := (w 0).toNNReal
  have hC₀_eq : (C₀ : ℝ≥0∞) = w 0 := ENNReal.coe_toNNReal (hw 0).ne
  have hS_compact : IsCompact {μ : FiniteMeasure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) |
      μ.mass ≤ C₀ ∧ μ Kᶜ = 0} := isCompact_setOfPred_finiteMeasure_le_of_isCompact C₀ hK
  have hν_mem : ∀ m : ℕ, ν m ∈ {μ | μ.mass ≤ C₀ ∧ μ Kᶜ = 0} := fun m ↦ ⟨by
    change (anisoApproxMeasure ha hb w K m univ).toNNReal ≤ C₀
    simpa using ENNReal.toNNReal_mono ENNReal.coe_ne_top
      ((anisoApproxMeasure_univ_le ha0 hb0 ha hb hw K m).trans_eq hC₀_eq.symm), by
    change (anisoApproxMeasure ha hb w K m Kᶜ).toNNReal = 0
    simp [anisoApproxMeasure_compl_eq_zero ha hb w K hKm m]⟩
  obtain ⟨μ_fin, hμ_mem, _⟩ := hS_compact.exists_mapClusterPt_of_frequently
    (l := atTop) (Filter.Frequently.of_forall hν_mem)
  let L : Filter ℕ := atTop ⊓ comap ν (𝓝 μ_fin)
  have hL_neBot : L.NeBot := by
    have hmap' : (map ν atTop ⊓ 𝓝 μ_fin).NeBot := by rwa [inf_comm]
    rw [Filter.neBot_iff]; intro hbot
    have h2 : map ν L = map ν atTop ⊓ 𝓝 μ_fin := by dsimp only [L]; rw [Filter.push_pull]
    exact hmap'.ne (h2 ▸ by rw [hbot, map_bot])
  have hL_tendsto : Tendsto ν L (𝓝 μ_fin) := tendsto_comap.mono_left inf_le_right
  let μ : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) := μ_fin
  have hμ_compl : μ Kᶜ = 0 := (FiniteMeasure.null_iff_toMeasure_null μ_fin Kᶜ).mp hμ_mem.2
  have huniv_lim : Tendsto (fun m ↦ anisoApproxMeasure ha hb w K m univ) L (𝓝 (μ univ)) := by
    have h1 : Tendsto (fun m ↦ ((ν m).mass : ℝ≥0∞)) L (𝓝 (μ_fin.mass : ℝ≥0∞)) :=
      (ENNReal.continuous_coe.tendsto _).comp hL_tendsto.mass
    have hfun : (fun m ↦ ((ν m).mass : ℝ≥0∞)) = fun m ↦ anisoApproxMeasure ha hb w K m univ :=
      funext fun m ↦ FiniteMeasure.ennreal_mass (μ := ν m)
    rw [hfun, FiniteMeasure.ennreal_mass] at h1; exact h1
  have hμ_mass_ge : anisoDyadicContent d a b w K ≤ μ K := by
    rw [show μ K = μ univ from by
      have h1 := measure_add_measure_compl (μ := μ) hKm; rwa [hμ_compl, add_zero] at h1]
    exact ge_of_tendsto huniv_lim (Eventually.of_forall fun m ↦
      anisoDyadicContent_le_approxMeasure_univ ha hb hw hKsub m)
  refine ⟨μ, μ_fin.prop, hμ_compl, hμ_mass_ge, ?_, ?_, ?_⟩
  · intro Q
    refine measure_open_le_of_eventually_le hL_tendsto isOpen_interior
      ((eventually_ge_atTop Q.level).filter_mono inf_le_left |>.mono fun m hm ↦ ?_)
    change anisoApproxMeasure ha hb w K m (interior Q.toSet) ≤ w Q.level
    exact (measure_mono interior_subset).trans (by
      rw [anisoApproxMeasure_apply_toSet ha hb w K m Q hm]
      exact anisoPushDownWeight_sum_le ha hb hw K m m Q (by omega) hm)
  · intro Q; obtain ⟨hQsub, ℱ, hℱcard, hℱcov⟩ := card_anisoBox_inter_halfOpen_two Q
    exact (measure_mono hQsub).trans (measure_open_le_of_eventually_le hL_tendsto
      (isOpen_openAnisoBox _ _ _ _) ((eventually_ge_atTop Q.level).filter_mono inf_le_left |>.mono
        fun m hm ↦ (anisoApproxMeasure_subset_finset_le ha hb hw hKsub hKm hm hℱcov).trans
          (mul_le_mul_left (by exact_mod_cast hℱcard) _)))
  · intro k t₀ x₀ r_t r_x _ hrt _ hrx
    set st := (2 : ℝ) ^ (-(a k : ℤ)); set sx := (2 : ℝ) ^ (-(b k : ℤ))
    have hst : 0 < st := by positivity
    have hsx : 0 < sx := by positivity
    let t₀' := t₀ - st / 4; let t₁' := t₀ + r_t + st / 4
    let x₀' := fun j : Fin d ↦ x₀ j - sx / 4; let x₁' := fun j : Fin d ↦ x₀ j + r_x + sx / 4
    have hsub : {p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) |
        p.fst ∈ Icc t₀ (t₀ + r_t) ∧ ∀ j : Fin d, p.snd j ∈ Icc (x₀ j) (x₀ j + r_x)} ⊆
        openAnisoBox t₀' t₁' x₀' x₁' := fun _ hp ↦
      ⟨⟨by dsimp [t₀']; linarith [hp.1.1], by dsimp [t₁']; linarith [hp.1.2]⟩,
        fun j ↦ ⟨by dsimp [x₀']; linarith [(hp.2 j).1], by dsimp [x₁']; linarith [(hp.2 j).2]⟩⟩
    obtain ⟨ℱ, hℱcard, hℱcov⟩ := card_anisoBox_inter_openAnisoBox_le_three (d := d) (a := a)
      (b := b) k (t₀ := t₀') (t₁ := t₁') (x₀ := x₀') (x₁ := x₁')
      (by dsimp [t₀', t₁', st]; linarith) (fun j ↦ by dsimp [x₀', x₁', sx]; linarith)
    exact (measure_mono hsub).trans (measure_open_le_of_eventually_le hL_tendsto
      (isOpen_openAnisoBox _ _ _ _) ((eventually_ge_atTop k).filter_mono inf_le_left |>.mono
        fun m hm ↦ (anisoApproxMeasure_subset_finset_le ha hb hw hKsub hKm hm hℱcov).trans
          (mul_le_mul_left (by exact_mod_cast hℱcard) _)))

/-- **Weighted Tree-Pushdown Frostman Theorem on compact sets**: produces a finite nonzero Borel
measure `μ` supported on `K` (`μ Kᶜ = 0`, `0 < μ K`) with `μ Q.toSet ≤ w Q.level` for every
`Q : AnisoDyadicBox d a b`. -/
theorem exists_anisoFrostmanMeasure_of_isCompact {d : ℕ} {a b : ℕ → ℕ}
    (ha0 : a 0 = 0) (hb0 : b 0 = 0) (ha : Monotone a) (hb : Monotone b)
    {w : ℕ → ℝ≥0∞} (hw : ∀ k, w k < ⊤)
    {K : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hK : IsCompact K)
    (hKsub : K ⊆ anisoHalfOpenUnitCube d) (hpos : 0 < anisoDyadicContent d a b w K) :
    ∃ μ : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))),
      IsFiniteMeasure μ ∧ μ Kᶜ = 0 ∧ 0 < μ K ∧
      ((2 : ℝ≥0∞)⁻¹) ^ (1 + d) * anisoDyadicContent d a b w K ≤ μ K ∧
      (∀ Q : AnisoDyadicBox d a b, μ Q.toSet ≤ w Q.level) := by
  obtain ⟨μ₀, _, hcompl, hge, _, hQ, _⟩ :=
    exists_anisoFrostmanMeasure_of_isCompact_closedBox ha0 hb0 ha hb hw hK hKsub
  let c : ℝ≥0∞ := ((2 : ℝ≥0∞)⁻¹) ^ (1 + d)
  have hc_ne0 : c ≠ 0 := pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)
  have hc_ne_top : c ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero)
  let μ : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) := c • μ₀
  have hfin : IsFiniteMeasure μ := ⟨by
    simpa [μ, smul_apply] using ENNReal.mul_lt_top hc_ne_top.lt_top (measure_lt_top μ₀ univ)⟩
  have hge' : c * anisoDyadicContent d a b w K ≤ μ K := by
    simpa [μ, smul_apply] using mul_le_mul_right hge c
  refine ⟨μ, hfin, by simp [μ, hcompl], (ENNReal.mul_pos hc_ne0 hpos.ne').trans_le hge', hge',
    fun Q ↦ ?_⟩
  calc μ Q.toSet = c * μ₀ Q.toSet := by simp [μ]
    _ ≤ c * ((2 : ℝ≥0∞) ^ (1 + d) * w Q.level) := mul_le_mul_right (hQ Q) c
    _ = w Q.level := by rw [← mul_assoc, ← mul_pow,
        ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, one_mul]

end CompactAnisoFrostman

/-! ### Global Anisotropic and Spatial Grid Tilings -/

section GridTilings

private lemma int_eq_of_ico_inter_nonempty {a b : ℤ} {s y : ℝ}
    (ha : y ∈ Ico ((a : ℝ) * s) (((a : ℝ) + 1) * s))
    (hb : y ∈ Ico ((b : ℝ) * s) (((b : ℝ) + 1) * s)) : a = b := by
  have hs : 0 < s := by nlinarith [ha.1, ha.2]
  have h1 : a < b + 1 := by exact_mod_cast lt_of_mul_lt_mul_right (ha.1.trans_lt hb.2) hs.le
  have h2 : b < a + 1 := by exact_mod_cast lt_of_mul_lt_mul_right (hb.1.trans_lt ha.2) hs.le
  omega

private lemma mem_ico_int_floor {x s : ℝ} (hs : 0 < s) :
    x ∈ Ico ((⌊x / s⌋ : ℝ) * s) (((⌊x / s⌋ : ℝ) + 1) * s) :=
  ⟨(le_div_iff₀ hs).mp (Int.floor_le _), (div_lt_iff₀ hs).mp (Int.lt_floor_add_one _)⟩

private lemma int_near_of_ico_abs_le {z₀ z : ℤ} {s p q R : ℝ} (hs : 0 < s)
    (hp : p ∈ Ico ((z₀ : ℝ) * s) (((z₀ : ℝ) + 1) * s))
    (hq : q ∈ Ico ((z : ℝ) * s) (((z : ℝ) + 1) * s)) (hpq : |p - q| ≤ R * s) :
    z₀ - (Nat.ceil R : ℤ) ≤ z ∧ z ≤ z₀ + (Nat.ceil R : ℤ) := by
  set K : ℤ := (Nat.ceil R : ℤ)
  have hRK : R * s ≤ (K : ℝ) * s := mul_le_mul_of_nonneg_right (Nat.le_ceil R) hs.le
  have habs := abs_le.mp (hpq.trans hRK)
  have hloZ : z₀ - K < z + 1 := by exact_mod_cast lt_of_mul_lt_mul_right (by
    push_cast; linarith [hp.1, hq.2, habs.2] :
      (((z₀ - K : ℤ) : ℝ)) * s < (((z + 1 : ℤ) : ℝ)) * s) hs.le
  have hhiZ : z < z₀ + K + 1 := by exact_mod_cast lt_of_mul_lt_mul_right (by
    push_cast; linarith [hp.2, hq.1, habs.1] : (z : ℝ) * s < (((z₀ + K + 1 : ℤ) : ℝ)) * s) hs.le
  exact ⟨by omega, by omega⟩

private lemma card_Icc_symm (a : ℤ) (k : ℕ) : (Finset.Icc (a - k) (a + k)).card = 2 * k + 1 := by
  rw [Int.card_Icc]; omega

/-- Global anisotropic grid cell indexed by `z : ℤ × (Fin d → ℤ)` with steps `τ, σ`. -/
def anisoGridCell (d : ℕ) (τ σ : ℝ) (z : ℤ × (Fin d → ℤ)) :
    Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :=
  {p | p.fst ∈ Ico ((z.1 : ℝ) * τ) (((z.1 : ℝ) + 1) * τ) ∧
    ∀ j : Fin d, p.snd j ∈ Ico ((z.2 j : ℝ) * σ) (((z.2 j : ℝ) + 1) * σ)}

/-- Definitional unfolding of `MeasureTheory.anisoGridCell`. -/
lemma anisoGridCell_def (d : ℕ) (τ σ : ℝ) (z : ℤ × (Fin d → ℤ)) :
    anisoGridCell d τ σ z =
      {p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) |
        p.fst ∈ Ico ((z.1 : ℝ) * τ) (((z.1 : ℝ) + 1) * τ) ∧
        ∀ j : Fin d, p.snd j ∈ Ico ((z.2 j : ℝ) * σ) (((z.2 j : ℝ) + 1) * σ)} := rfl

/-- Membership characterization for `MeasureTheory.anisoGridCell`. -/
@[simp, grind =]
lemma mem_anisoGridCell_iff {d : ℕ} {τ σ : ℝ} {z : ℤ × (Fin d → ℤ)}
    {p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))} :
    p ∈ anisoGridCell d τ σ z ↔
      p.fst ∈ Ico ((z.1 : ℝ) * τ) (((z.1 : ℝ) + 1) * τ) ∧
        ∀ j : Fin d, p.snd j ∈ Ico ((z.2 j : ℝ) * σ) (((z.2 j : ℝ) + 1) * σ) := Iff.rfl

/-- Distinct global anisotropic grid cells are pairwise disjoint. -/
theorem pairwiseDisjoint_anisoGridCell (d : ℕ) (τ σ : ℝ) :
    Pairwise fun z₁ z₂ ↦ Disjoint (anisoGridCell d τ σ z₁) (anisoGridCell d τ σ z₂) :=
  fun _ _ hne ↦ Set.disjoint_left.mpr fun _ hp₁ hp₂ ↦ hne (Prod.ext
    (int_eq_of_ico_inter_nonempty hp₁.1 hp₂.1)
    (funext fun j ↦ int_eq_of_ico_inter_nonempty (hp₁.2 j) (hp₂.2 j)))

/-- For `0 < τ` and `0 < σ`, global anisotropic grid cells cover the ambient space. -/
theorem iUnion_anisoGridCell_eq_univ {d : ℕ} {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) :
    (⋃ z : ℤ × (Fin d → ℤ), anisoGridCell d τ σ z) = univ := by
  ext p; simp only [mem_iUnion, mem_univ, iff_true]
  exact ⟨(⌊p.fst / τ⌋, fun j ↦ ⌊p.snd j / σ⌋), mem_ico_int_floor hτ,
    fun j ↦ mem_ico_int_floor hσ⟩

/-- Every global anisotropic grid cell is Borel measurable. -/
lemma measurableSet_anisoGridCell (d : ℕ) (τ σ : ℝ) (z : ℤ × (Fin d → ℤ)) :
    MeasurableSet (anisoGridCell d τ σ z) :=
  measurableSet_aniso_box measurableSet_Ico fun _ ↦ measurableSet_Ico

/-- **Uniform neighbor-cardinality bound for global anisotropic grid cells**: all cells `z` within
time distance `R_t * τ` and spatial distance `R_x * σ` of `anisoGridCell d τ σ z₀` lie in a
`Finset` of size at most `(2 * Nat.ceil R_t + 3) * (2 * Nat.ceil R_x + 3) ^ d`. -/
theorem card_anisoGridCell_near_le {d : ℕ} {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    {R_t R_x : ℝ} (_hRt : 0 ≤ R_t) (_hRx : 0 ≤ R_x) (z₀ : ℤ × (Fin d → ℤ)) :
    ∃ S : Finset (ℤ × (Fin d → ℤ)),
      S.card ≤ (2 * Nat.ceil R_t + 3) * (2 * Nat.ceil R_x + 3) ^ d ∧
      ∀ z : ℤ × (Fin d → ℤ),
        (∃ p ∈ anisoGridCell d τ σ z₀, ∃ q ∈ anisoGridCell d τ σ z,
          |(WithLp.equiv 2 (ℝ × EuclideanSpace ℝ (Fin d)) p).1 -
            (WithLp.equiv 2 (ℝ × EuclideanSpace ℝ (Fin d)) q).1| ≤ R_t * τ ∧
          ‖(WithLp.equiv 2 (ℝ × EuclideanSpace ℝ (Fin d)) p).2 -
            (WithLp.equiv 2 (ℝ × EuclideanSpace ℝ (Fin d)) q).2‖ ≤ R_x * σ) → z ∈ S := by
  let S : Finset (ℤ × (Fin d → ℤ)) :=
    (Finset.Icc (z₀.1 - (Nat.ceil R_t : ℤ)) (z₀.1 + (Nat.ceil R_t : ℤ))) ×ˢ
      Fintype.piFinset fun j ↦ Finset.Icc (z₀.2 j - (Nat.ceil R_x : ℤ))
        (z₀.2 j + (Nat.ceil R_x : ℤ))
  refine ⟨S, ?_, ?_⟩
  · rw [Finset.card_product, Fintype.card_piFinset, card_Icc_symm]
    simp_rw [card_Icc_symm, Finset.prod_const, Finset.card_fin]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) d)
  · rintro z ⟨p, hp, q, hq, hpt, hpx⟩
    refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (int_near_of_ico_abs_le hτ hp.1 hq.1 hpt),
      Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Icc.mpr ?_⟩
    exact int_near_of_ico_abs_le hσ (hp.2 j) (hq.2 j)
      ((Real.norm_eq_abs _).symm.le.trans ((PiLp.norm_apply_le (p.snd - q.snd) j).trans hpx))

/-- Global spatial grid cell indexed by `z : Fin d → ℤ` with side length `σ`. -/
def spaceGridCell (d : ℕ) (σ : ℝ) (z : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ j : Fin d, x j ∈ Ico ((z j : ℝ) * σ) (((z j : ℝ) + 1) * σ)}

/-- Definitional unfolding of `MeasureTheory.spaceGridCell`. -/
lemma spaceGridCell_def (d : ℕ) (σ : ℝ) (z : Fin d → ℤ) :
    spaceGridCell d σ z =
      {x : EuclideanSpace ℝ (Fin d) |
        ∀ j : Fin d, x j ∈ Ico ((z j : ℝ) * σ) (((z j : ℝ) + 1) * σ)} := rfl

/-- Membership characterization for `MeasureTheory.spaceGridCell`. -/
@[simp, grind =]
lemma mem_spaceGridCell_iff {d : ℕ} {σ : ℝ} {z : Fin d → ℤ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ spaceGridCell d σ z ↔
      ∀ j : Fin d, x j ∈ Ico ((z j : ℝ) * σ) (((z j : ℝ) + 1) * σ) := Iff.rfl

/-- Distinct global spatial grid cells are pairwise disjoint. -/
theorem pairwiseDisjoint_spaceGridCell (d : ℕ) (σ : ℝ) :
    Pairwise fun z₁ z₂ ↦ Disjoint (spaceGridCell d σ z₁) (spaceGridCell d σ z₂) :=
  fun _ _ hne ↦ Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦
    hne (funext fun j ↦ int_eq_of_ico_inter_nonempty (hx₁ j) (hx₂ j))

/-- For `0 < σ`, global spatial grid cells cover `EuclideanSpace ℝ (Fin d)`. -/
theorem iUnion_spaceGridCell_eq_univ {d : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    (⋃ z : Fin d → ℤ, spaceGridCell d σ z) = univ := by
  ext x; simp only [mem_iUnion, mem_univ, iff_true]
  exact ⟨fun j ↦ ⌊x j / σ⌋, fun j ↦ mem_ico_int_floor hσ⟩

/-- Every global spatial grid cell is Borel measurable. -/
lemma measurableSet_spaceGridCell (d : ℕ) (σ : ℝ) (z : Fin d → ℤ) :
    MeasurableSet (spaceGridCell d σ z) := by
  rw [show spaceGridCell d σ z = ⋂ j : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x j) ⁻¹'
      Ico ((z j : ℝ) * σ) (((z j : ℝ) + 1) * σ) from by ext x; simp]
  exact MeasurableSet.iInter fun j ↦ (EuclideanSpace.proj j).continuous.measurable measurableSet_Ico

/-- For `0 < σ`, any spatial grid cell translated by `v` is covered by `≤ 2 ^ d` grid cells. -/
theorem exists_finset_spaceGridCell_translate_cover {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (v : EuclideanSpace ℝ (Fin d)) (z : Fin d → ℤ) :
    ∃ S : Finset (Fin d → ℤ), S.card ≤ 2 ^ d ∧
      (fun x ↦ v + x) '' spaceGridCell d σ z ⊆ ⋃ w ∈ S, spaceGridCell d σ w := by
  let S := Fintype.piFinset fun j ↦ Finset.Icc (z j + ⌊v j / σ⌋) (z j + ⌊v j / σ⌋ + 1)
  refine ⟨S, ?_, ?_⟩
  · have h2 : ∀ a : ℤ, (Finset.Icc a (a + 1)).card = 2 := fun a ↦ by rw [Int.card_Icc]; omega
    rw [Fintype.card_piFinset]; simp_rw [h2, Finset.prod_const, Finset.card_fin]; exact le_rfl
  · rintro _ ⟨x, hx, rfl⟩
    refine mem_iUnion₂.mpr ⟨fun j ↦ ⌊(v j + x j) / σ⌋, Fintype.mem_piFinset.mpr fun j ↦
      Finset.mem_Icc.mpr ?_, fun j ↦ mem_ico_int_floor hσ⟩
    have hfl := Int.floor_le (v j / σ); have hfl1 := Int.lt_floor_add_one (v j / σ)
    have hxlo := (le_div_iff₀ hσ).mpr (hx j).1; have hxhi := (div_lt_iff₀ hσ).mpr (hx j).2
    have hsplit : (v j + x j) / σ = v j / σ + x j / σ := add_div _ _ _
    have hloR : ((z j + ⌊v j / σ⌋ : ℤ) : ℝ) ≤ (v j + x j) / σ := by push_cast; linarith
    have hhiR : (v j + x j) / σ < ((z j + ⌊v j / σ⌋ + 2 : ℤ) : ℝ) := by push_cast; linarith
    exact ⟨Int.le_floor.mpr hloR, by have h := Int.floor_lt.mpr hhiR; omega⟩

/-- For `0 < σ` and `0 ≤ R`, `spaceGridCell d σ z + closedBall 0 (R * σ)` is covered by at most
`(2 * Nat.ceil R + 3) ^ d` spatial grid cells. -/
theorem exists_finset_spaceGridCell_add_closedBall_cover {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {R : ℝ} (_hR : 0 ≤ R) (z : Fin d → ℤ) :
    ∃ S : Finset (Fin d → ℤ), S.card ≤ (2 * Nat.ceil R + 3) ^ d ∧
      spaceGridCell d σ z + Metric.closedBall 0 (R * σ) ⊆ ⋃ w ∈ S, spaceGridCell d σ w := by
  let S := Fintype.piFinset fun j ↦ Finset.Icc (z j - (Nat.ceil R : ℤ)) (z j + (Nat.ceil R : ℤ))
  refine ⟨S, ?_, ?_⟩
  · rw [Fintype.card_piFinset]; simp_rw [card_Icc_symm, Finset.prod_const, Finset.card_fin]
    exact Nat.pow_le_pow_left (by omega) d
  · rintro _ ⟨x, hx, u, hu, rfl⟩
    refine mem_iUnion₂.mpr ⟨fun j ↦ ⌊(x + u) j / σ⌋, Fintype.mem_piFinset.mpr fun j ↦
      Finset.mem_Icc.mpr ?_, fun j ↦ mem_ico_int_floor hσ⟩
    have hnorm : ‖u‖ ≤ R * σ := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    have hxj : |x j - (x + u) j| ≤ R * σ := by
      rw [show x j - (x + u) j = -u j from by simp, abs_neg]
      exact (Real.norm_eq_abs _).symm.le.trans ((PiLp.norm_apply_le u j).trans hnorm)
    exact int_near_of_ico_abs_le hσ (hx j) (mem_ico_int_floor hσ) hxj

end GridTilings

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive lower bound on `MeasureTheory.anisoHalfOpenUnitCube d` under natural volume weights
`w k = ((2 : ℝ≥0∞)⁻¹) ^ (a k + d * b k)` for arbitrary schedules `a b : ℕ → ℕ`. -/
theorem one_le_anisoDyadicContent_volume (d : ℕ) (a b : ℕ → ℕ) :
    (1 : ℝ≥0∞) ≤ anisoDyadicContent d a b
      (fun k ↦ ((2 : ℝ≥0∞)⁻¹) ^ (a k + d * b k)) (anisoHalfOpenUnitCube d) := by
  let Φ : (Fin (d + 1) → ℝ) → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) :=
    fun v ↦ WithLp.toLp 2 (v 0, WithLp.toLp 2 fun j : Fin d ↦ v j.succ)
  have hΦ_meas : Measurable Φ :=
    ((WithLp.prod_continuous_toLp 2 ℝ (EuclideanSpace ℝ (Fin d))).comp
      ((continuous_apply 0).prodMk ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
        (continuous_pi fun j ↦ continuous_apply j.succ)))).measurable
  let μ₀ := (Measure.pi fun _ : Fin (d + 1) ↦ (volume : Measure ℝ)).map Φ
  have hμ₀_unit : μ₀ (anisoHalfOpenUnitCube d) = 1 := by
    rw [Measure.map_apply hΦ_meas (measurableSet_anisoHalfOpenUnitCube d),
      show Φ ⁻¹' anisoHalfOpenUnitCube d = Set.pi univ (fun _ : Fin (d + 1) ↦ Ico (0 : ℝ) 1) from by
        ext v; simp only [mem_preimage, mem_anisoHalfOpenUnitCube_iff, Set.mem_pi, mem_univ,
          true_implies, Φ, WithLp.toLp_fst, WithLp.toLp_snd, PiLp.toLp_apply]
        exact ⟨fun ⟨h0, hs⟩ i ↦ Fin.cases h0 hs i, fun h ↦ ⟨h 0, fun j ↦ h j.succ⟩⟩,
      Measure.pi_pi]
    simp [Real.volume_Ico]
  have hμ₀_box : ∀ Q : AnisoDyadicBox d a b,
      μ₀ Q.toSet = ((2 : ℝ≥0∞)⁻¹) ^ (a Q.level + d * b Q.level) := fun Q ↦ by
    rw [Measure.map_apply hΦ_meas Q.measurableSet_toSet]
    let It := Ico ((Q.tCoord : ℝ) * (2 : ℝ) ^ (-(a Q.level : ℤ)))
      (((Q.tCoord : ℕ) + 1 : ℝ) * (2 : ℝ) ^ (-(a Q.level : ℤ)))
    let Ix := fun j : Fin d ↦ Ico ((Q.xCoord j : ℝ) * (2 : ℝ) ^ (-(b Q.level : ℤ)))
      (((Q.xCoord j : ℕ) + 1 : ℝ) * (2 : ℝ) ^ (-(b Q.level : ℤ)))
    have hpre : Φ ⁻¹' Q.toSet = Set.pi univ (fun i : Fin (d + 1) ↦ Fin.cases It Ix i) := by
      ext v; simp only [mem_preimage, AnisoDyadicBox.mem_toSet_iff, Set.mem_pi, mem_univ,
        true_implies, Φ, WithLp.toLp_fst, WithLp.toLp_snd, PiLp.toLp_apply]
      exact ⟨fun ⟨h0, hs⟩ i ↦ Fin.cases h0 hs i, fun h ↦ ⟨h 0, fun j ↦ h j.succ⟩⟩
    have hvol : ∀ (c m : ℕ), volume (Ico ((c : ℝ) * (2 : ℝ) ^ (-(m : ℤ)))
        (((c : ℕ) + 1 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)))) = ((2 : ℝ≥0∞)⁻¹) ^ m := fun c m ↦ by
      rw [Real.volume_Ico, show (((c : ℕ) + 1 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) -
          (c : ℝ) * (2 : ℝ) ^ (-(m : ℤ))) = ((2 : ℝ) ^ m)⁻¹ by rw [zpow_neg, zpow_natCast]; ring]
      rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two,
        ENNReal.ofReal_ofNat, ENNReal.inv_pow]
    rw [hpre, Measure.pi_pi, Fin.prod_univ_succ]; simp only [Fin.cases_zero, Fin.cases_succ]
    dsimp only [It, Ix]; simp only [hvol, Finset.prod_const, Finset.card_fin, ← pow_mul, ← pow_add,
      mul_comm d]
  refine le_iInf₂ fun 𝒰 h𝒰 ↦ ?_
  calc (1 : ℝ≥0∞) = μ₀ (anisoHalfOpenUnitCube d) := hμ₀_unit.symm
    _ ≤ ∑' Q : 𝒰, μ₀ Q.val.toSet :=
      (measure_mono h𝒰).trans (measure_biUnion_le _ (to_countable 𝒰) _)
    _ = ∑' Q : 𝒰, ((2 : ℝ≥0∞)⁻¹) ^ (a Q.val.level + d * b Q.val.level) :=
        tsum_congr fun Q ↦ hμ₀_box Q.val

/-- Positive witness: whenever `∀ k, k ≤ a k + d * b k` (e.g. `a = id`, `b = id`),
`0 < anisoDyadicContent d a b (fun k ↦ (2⁻¹) ^ k) (anisoHalfOpenUnitCube d)`. -/
theorem anisoDyadicContent_halfOpenUnitCube_pos {d : ℕ} {a b : ℕ → ℕ}
    (hab : ∀ k, k ≤ a k + d * b k) :
    0 < anisoDyadicContent d a b (fun k ↦ ((2 : ℝ≥0∞)⁻¹) ^ k) (anisoHalfOpenUnitCube d) := by
  refine zero_lt_one.trans_le ((one_le_anisoDyadicContent_volume d a b).trans ?_)
  refine le_iInf₂ fun 𝒰 h𝒰 ↦ (iInf₂_le 𝒰 h𝒰).trans (tsum_le_tsum fun Q ↦ ?_)
  dsimp only; rw [← Nat.add_sub_of_le (hab Q.val.level), pow_add]
  exact mul_le_of_le_one_right' (pow_le_one (ENNReal.inv_le_one.mpr (by norm_num)) _)

/-- Negative witness: every singleton `{p}` inside `anisoHalfOpenUnitCube d` has zero content
whenever `Tendsto w atTop (𝓝 0)` (in particular for `w k = (2⁻¹) ^ k`). -/
theorem anisoDyadicContent_singleton_eq_zero {d : ℕ} (a b : ℕ → ℕ)
    {w : ℕ → ℝ≥0∞} (hw : Tendsto w atTop (𝓝 0))
    {p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))} (hp : p ∈ anisoHalfOpenUnitCube d) :
    anisoDyadicContent d a b w {p} = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
  rw [zero_add]
  obtain ⟨k, hk⟩ := (hw.eventually (gt_mem_nhds (ENNReal.coe_pos.mpr hε))).exists
  let Q := AnisoDyadicBox.ofPoint a b k hp
  have hcov : ({p} : Set _) ⊆ ⋃ R ∈ ({Q} : Set (AnisoDyadicBox d a b)), R.toSet := by
    simpa [singleton_subset_iff] using AnisoDyadicBox.mem_ofPoint k hp
  refine (iInf₂_le ({Q} : Set (AnisoDyadicBox d a b)) hcov).trans ?_
  have hsum : ∑' R : ({Q} : Set (AnisoDyadicBox d a b)), w R.val.level = w k := by
    rw [tsum_fintype, Fintype.sum_unique]; rfl
  exact hsum.le.trans hk.le

end Witnesses

end MeasureTheory
