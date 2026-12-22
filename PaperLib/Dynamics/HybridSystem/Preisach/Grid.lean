module

public import PaperLib.Computability.ComputableAnalysis.CauchyReal
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Measure.Prod

/-!
# Preisach Threshold Triangle, Discrete Grid, and Triangular Cells

Foundational geometric and discrete threshold spaces for the Preisach hysteresis model:

1. **Preisach threshold triangle (`Dynamics.preisachTriangle`)**: the compact planar domain
   $\mathcal{T} = \{(\alpha, \beta) \in \mathbb{R}^2 : 0 \le \beta \le \alpha \le 1\}$, its
   closedness, Borel measurability, compactness, finiteness of Lebesgue measure, and exact area
   $\mathrm{vol}(\mathcal{T}) = 1/2$.
2. **Discrete Preisach threshold grid (`Dynamics.PreisachGrid`)**: uniform grid points $i / L$
   ($0 \le i \le L$) with rational and real embeddings, linear and bounded order structure,
   finiteness and cardinality $L + 1$, primitive recursive encodability, and Type-2 computability
   into $\mathbb{Q}$ and the Cauchy real representation `Computability.cauchyRepReal`.
3. **Lower-triangular grid cells (`Dynamics.GridCell`)**: discrete cells $(i, j)$ with
   $0 \le j \le i < L$ indexing upper and lower grid thresholds in $\mathcal{G}_L$, bijectively
   equivalent to $\Sigma_{i : \mathrm{Fin}\,L} \mathrm{Fin}\,(i + 1)$ with cardinality
   $L(L + 1)/2 \le L^2$.

## Main declarations

- `Dynamics.preisachTriangle`, `Dynamics.preisachTriangle_def`,
  `Dynamics.mem_preisachTriangle_iff`, `Dynamics.isClosed_preisachTriangle`,
  `Dynamics.measurableSet_preisachTriangle`, `Dynamics.preisachTriangle_subset_unitSquare`,
  `Dynamics.isCompact_preisachTriangle`, `Dynamics.volume_preisachTriangle_ne_top`,
  `Dynamics.volume_real_preisachTriangle`: Preisach threshold triangle and volume $1/2$.
- `Dynamics.PreisachGrid`, `Dynamics.PreisachGrid.toRat`, `Dynamics.PreisachGrid.toReal`,
  `Dynamics.PreisachGrid.toRat_def`, `Dynamics.PreisachGrid.toReal_def`,
  `Dynamics.PreisachGrid.coe_toRat_eq_toReal`, `Dynamics.PreisachGrid.zero`,
  `Dynamics.PreisachGrid.one`, `Dynamics.PreisachGrid.equivFin`,
  `Dynamics.PreisachGrid.card_preisachGrid`, `Dynamics.PreisachGrid.zero_le_toReal`,
  `Dynamics.PreisachGrid.toReal_le_one`, `Dynamics.PreisachGrid.toReal_le_toReal_iff`,
  `Dynamics.PreisachGrid.toReal_lt_toReal_iff`, `Dynamics.PreisachGrid.toReal_inj`,
  `Dynamics.PreisachGrid.range_toReal`, `Dynamics.PreisachGrid.computable_toRat`,
  `Dynamics.PreisachGrid.representation`, `Dynamics.PreisachGrid.isComputableMap_toRat`,
  `Dynamics.PreisachGrid.isComputableMap_toReal`,
  `Dynamics.PreisachGrid.isComputablePoint_cauchyRepReal_toReal`: uniform threshold grid.
- `Dynamics.GridCell`, `Dynamics.GridCell.upperThreshold`, `Dynamics.GridCell.lowerThreshold`,
  `Dynamics.GridCell.lowerThreshold_le_upperThreshold`, `Dynamics.GridCell.equivSigma`,
  `Dynamics.card_gridCell`, `Dynamics.card_gridCell_le_sq`: lower-triangular grid cells.

## References

* Piotr Frydrych, *The Preisach Extremum Stack is a Shannon-Minimal Sufficient Statistic for
  Rate-Independent Functionals*, arXiv:2606.04784 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set

namespace Dynamics

/-! ### 1. Preisach threshold triangle -/

section PreisachTriangle

/-- The Preisach threshold triangle $\mathcal{T} = \{(\alpha, \beta) \in \mathbb{R}^2 :
0 \le \beta \le \alpha \le 1\}$. -/
def preisachTriangle : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1}

/-- Definitional expansion of `Dynamics.preisachTriangle`. -/
theorem preisachTriangle_def :
    preisachTriangle = {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1} :=
  rfl

/-- Membership characterization for `Dynamics.preisachTriangle`. -/
@[simp, grind =]
theorem mem_preisachTriangle_iff {p : ℝ × ℝ} :
    p ∈ preisachTriangle ↔ 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1 :=
  Iff.rfl

/-- The Preisach threshold triangle is closed in $\mathbb{R} \times \mathbb{R}$. -/
theorem isClosed_preisachTriangle : IsClosed preisachTriangle := by
  have heq : preisachTriangle =
      {p : ℝ × ℝ | (0 : ℝ) ≤ p.2} ∩ ({p : ℝ × ℝ | p.2 ≤ p.1} ∩ {p : ℝ × ℝ | p.1 ≤ 1}) := by
    ext p
    simp only [mem_preisachTriangle_iff, mem_inter_iff, mem_ofPred_eq]
  rw [heq]
  refine (isClosed_le continuous_const continuous_snd).inter ?_
  exact (isClosed_le continuous_snd continuous_fst).inter
    (isClosed_le continuous_fst continuous_const)

/-- The Preisach threshold triangle is Borel measurable. -/
theorem measurableSet_preisachTriangle : MeasurableSet preisachTriangle :=
  isClosed_preisachTriangle.measurableSet

/-- The Preisach threshold triangle is contained in the unit square $[0, 1] \times [0, 1]$. -/
theorem preisachTriangle_subset_unitSquare :
    preisachTriangle ⊆ (Icc (0 : ℝ) 1) ×ˢ (Icc (0 : ℝ) 1) := by
  intro p hp
  rw [mem_preisachTriangle_iff] at hp
  exact ⟨⟨hp.1.trans hp.2.1, hp.2.2⟩, ⟨hp.1, hp.2.1.trans hp.2.2⟩⟩

/-- The Preisach threshold triangle is compact in $\mathbb{R} \times \mathbb{R}$. -/
theorem isCompact_preisachTriangle : IsCompact preisachTriangle :=
  (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    isClosed_preisachTriangle preisachTriangle_subset_unitSquare

/-- The Lebesgue measure of `Dynamics.preisachTriangle` is finite. -/
theorem volume_preisachTriangle_ne_top : volume preisachTriangle ≠ ⊤ :=
  isCompact_preisachTriangle.measure_lt_top.ne

/-- The Lebesgue area of the Preisach threshold triangle $\mathcal{T}$ equals $1/2$. -/
theorem volume_real_preisachTriangle : volume.real preisachTriangle = 1 / 2 := by
  let S : Set (ℝ × ℝ) := (Icc (0 : ℝ) 1) ×ˢ (Icc (0 : ℝ) 1)
  let T₂ : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1}
  have hT₂_eq : T₂ = Prod.swap ⁻¹' preisachTriangle := by
    ext ⟨a, b⟩
    simp only [T₂, mem_preimage, mem_preisachTriangle_iff, mem_ofPred_eq, Prod.fst_swap,
      Prod.snd_swap]
  have hT₂_meas : MeasurableSet T₂ :=
    hT₂_eq ▸ measurableSet_preisachTriangle.preimage measurable_swap
  have hvol_T₂ : volume T₂ = volume preisachTriangle := by
    rw [hT₂_eq]
    exact (Measure.measurePreserving_swap (μ := volume) (ν := volume)).measure_preimage
      measurableSet_preisachTriangle.nullMeasurableSet
  have hunion : preisachTriangle ∪ T₂ = S := by
    ext p
    simp only [S, T₂, mem_union, mem_preisachTriangle_iff, mem_ofPred_eq, mem_prod, mem_Icc]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨⟨h1.trans h2, h3⟩, ⟨h1, h2.trans h3⟩⟩
      · exact ⟨⟨h1, h2.trans h3⟩, ⟨h1.trans h2, h3⟩⟩
    · rintro ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩⟩
      rcases le_total p.2 p.1 with hba | hab
      · exact Or.inl ⟨hb0, hba, ha1⟩
      · exact Or.inr ⟨ha0, hab, hb1⟩
  have hdiag_null : volume {p : ℝ × ℝ | p.1 = p.2} = 0 := by
    rw [Measure.volume_eq_prod]
    refine (Measure.measure_prod_null
      (isClosed_eq continuous_fst continuous_snd).measurableSet).mpr ?_
    filter_upwards with x
    have hpre : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by
      ext y
      simp [eq_comm]
    simp [hpre]
  have hinter_null : volume (preisachTriangle ∩ T₂) = 0 := by
    refine measure_mono_null (fun p hp ↦ ?_) hdiag_null
    rcases hp with ⟨⟨_, hba, _⟩, ⟨_, hab, _⟩⟩
    exact le_antisymm hab hba
  have hvol_S : volume S = 1 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
      one_mul]
  have hsum := measure_union_add_inter (μ := volume) preisachTriangle hT₂_meas
  rw [hunion, hvol_S, hinter_null, add_zero, hvol_T₂] at hsum
  have hreal_sum : (1 : ℝ) = volume.real preisachTriangle + volume.real preisachTriangle := by
    have htoReal := congrArg ENNReal.toReal hsum
    simpa [measureReal_def, ENNReal.toReal_add volume_preisachTriangle_ne_top
      volume_preisachTriangle_ne_top] using htoReal
  linarith

end PreisachTriangle

/-! ### 2. Discrete Preisach threshold grid -/

section PreisachGrid

/-- Discrete uniform Preisach grid point $i / L$ for $0 \le i \le L$. -/
@[ext]
structure PreisachGrid (L : ℕ) where
  /-- Integer grid coordinate $i \in \{0, \dots, L\}$. -/
  index : ℕ
  /-- Upper bound $i \le L$. -/
  le_limit : index ≤ L

namespace PreisachGrid

/-- Rational coordinate embedding $(i : \mathbb{Q}) / (L : \mathbb{Q})$. -/
def toRat {L : ℕ} (x : PreisachGrid L) : ℚ :=
  (x.index : ℚ) / (L : ℚ)

/-- Real coordinate embedding $(i : \mathbb{R}) / (L : \mathbb{R})$. -/
noncomputable def toReal {L : ℕ} (x : PreisachGrid L) : ℝ :=
  (x.index : ℝ) / (L : ℝ)

noncomputable instance {L : ℕ} : CoeOut (PreisachGrid L) ℝ :=
  ⟨PreisachGrid.toReal⟩

/-- Definitional expansion of `PreisachGrid.toRat`. -/
theorem toRat_def {L : ℕ} (x : PreisachGrid L) :
    x.toRat = (x.index : ℚ) / (L : ℚ) :=
  rfl

/-- Definitional expansion of `PreisachGrid.toReal`. -/
theorem toReal_def {L : ℕ} (x : PreisachGrid L) :
    x.toReal = (x.index : ℝ) / (L : ℝ) :=
  rfl

/-- Compatibility between `PreisachGrid.toRat` and `PreisachGrid.toReal`. -/
@[simp, grind =]
theorem coe_toRat_eq_toReal {L : ℕ} (x : PreisachGrid L) :
    (x.toRat : ℝ) = x.toReal := by
  simp [toRat_def, toReal_def]

instance {L : ℕ} : DecidableEq (PreisachGrid L) :=
  fun x y ↦ decidable_of_iff (x.index = y.index)
    ⟨fun h ↦ PreisachGrid.ext h, fun h ↦ congrArg PreisachGrid.index h⟩

instance {L : ℕ} : LinearOrder (PreisachGrid L) where
  le x y := x.index ≤ y.index
  lt x y := x.index < y.index
  le_refl x := le_rfl
  le_trans _ _ _ := Nat.le_trans
  lt_iff_le_not_ge _ _ := Nat.lt_iff_le_and_not_ge
  le_antisymm _ _ hxy hyx := PreisachGrid.ext (Nat.le_antisymm hxy hyx)
  le_total x y := le_total x.index y.index
  toDecidableLE x y := inferInstanceAs (Decidable (x.index ≤ y.index))
  toDecidableLT x y := inferInstanceAs (Decidable (x.index < y.index))
  toDecidableEq := inferInstance

/-- Characterization of `≤` on `PreisachGrid L` via `index`. -/
@[simp, grind =]
theorem le_iff_index_le {L : ℕ} {x y : PreisachGrid L} :
    x ≤ y ↔ x.index ≤ y.index :=
  Iff.rfl

/-- Characterization of `<` on `PreisachGrid L` via `index`. -/
@[simp, grind =]
theorem lt_iff_index_lt {L : ℕ} {x y : PreisachGrid L} :
    x < y ↔ x.index < y.index :=
  Iff.rfl

/-- Minimum grid element corresponding to index $0$. -/
def zero (L : ℕ) : PreisachGrid L :=
  ⟨0, Nat.zero_le L⟩

/-- Maximum grid element corresponding to index $L$. -/
def one (L : ℕ) : PreisachGrid L :=
  ⟨L, le_rfl⟩

/-- Index of `PreisachGrid.zero`. -/
@[simp, grind =]
theorem index_zero (L : ℕ) : (PreisachGrid.zero L).index = 0 :=
  rfl

/-- Index of `PreisachGrid.one`. -/
@[simp, grind =]
theorem index_one (L : ℕ) : (PreisachGrid.one L).index = L :=
  rfl

instance {L : ℕ} : Inhabited (PreisachGrid L) :=
  ⟨PreisachGrid.zero L⟩

instance {L : ℕ} : MeasurableSpace (PreisachGrid L) :=
  ⊤

instance {L : ℕ} : MeasurableSingletonClass (PreisachGrid L) :=
  ⟨fun _ ↦ trivial⟩

instance {L : ℕ} : BoundedOrder (PreisachGrid L) where
  bot := PreisachGrid.zero L
  bot_le x := Nat.zero_le x.index
  top := PreisachGrid.one L
  le_top x := x.le_limit

/-- `⊥` on `PreisachGrid L` equals `PreisachGrid.zero L`. -/
@[simp]
theorem bot_eq_zero (L : ℕ) : (⊥ : PreisachGrid L) = PreisachGrid.zero L :=
  rfl

/-- `⊤` on `PreisachGrid L` equals `PreisachGrid.one L`. -/
@[simp]
theorem top_eq_one (L : ℕ) : (⊤ : PreisachGrid L) = PreisachGrid.one L :=
  rfl

/-- Canonical equivalence between `PreisachGrid L` and `Fin (L + 1)`. -/
def equivFin (L : ℕ) : PreisachGrid L ≃ Fin (L + 1) where
  toFun x := ⟨x.index, Nat.lt_succ_of_le x.le_limit⟩
  invFun k := ⟨k.val, Nat.le_of_lt_succ k.isLt⟩
  left_inv x := by ext; rfl
  right_inv k := by ext; rfl

/-- Forward evaluation of `PreisachGrid.equivFin`. -/
@[simp, grind =]
theorem equivFin_apply_val {L : ℕ} (x : PreisachGrid L) :
    (equivFin L x).val = x.index :=
  rfl

/-- Inverse evaluation of `PreisachGrid.equivFin`. -/
@[simp, grind =]
theorem equivFin_symm_apply_index {L : ℕ} (k : Fin (L + 1)) :
    ((equivFin L).symm k).index = k.val :=
  rfl

instance {L : ℕ} : Fintype (PreisachGrid L) :=
  Fintype.ofEquiv (Fin (L + 1)) (equivFin L).symm

/-- Cardinality of `PreisachGrid L` equals `L + 1`. -/
theorem card_preisachGrid (L : ℕ) : Fintype.card (PreisachGrid L) = L + 1 := by
  rw [Fintype.card_congr (equivFin L), Fintype.card_fin]

instance {L : ℕ} : Encodable (PreisachGrid L) :=
  Encodable.ofEquiv (Fin (L + 1)) (equivFin L)

instance {L : ℕ} : Primcodable (PreisachGrid L) :=
  Primcodable.ofEquiv (Fin (L + 1)) (equivFin L)

/-- Rational value of `PreisachGrid.zero L` is `0`. -/
@[simp, grind =]
theorem toRat_zero (L : ℕ) : (PreisachGrid.zero L).toRat = 0 := by
  simp [toRat]

/-- Real value of `PreisachGrid.zero L` is `0`. -/
@[simp, grind =]
theorem toReal_zero (L : ℕ) : (PreisachGrid.zero L).toReal = 0 := by
  simp [toReal]

/-- Rational value of `PreisachGrid.one L` is `1` when `0 < L`. -/
theorem toRat_one {L : ℕ} (hL : 0 < L) : (PreisachGrid.one L).toRat = 1 := by
  simp [toRat, hL.ne']

/-- Real value of `PreisachGrid.one L` is `1` when `0 < L`. -/
theorem toReal_one {L : ℕ} (hL : 0 < L) : (PreisachGrid.one L).toReal = 1 := by
  simp [toReal, hL.ne']

/-- Every grid point has nonnegative real coordinate. -/
theorem zero_le_toReal {L : ℕ} (x : PreisachGrid L) : 0 ≤ x.toReal := by
  rw [toReal_def]
  positivity

/-- Every grid point has real coordinate at most `1`. -/
theorem toReal_le_one {L : ℕ} (x : PreisachGrid L) : x.toReal ≤ 1 := by
  rw [toReal_def]
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  · exact (div_le_one (Nat.cast_pos.mpr hL)).mpr (Nat.cast_le.mpr x.le_limit)

/-- Monotonicity equivalence for `PreisachGrid.toReal` when `0 < L`. -/
theorem toReal_le_toReal_iff {L : ℕ} (hL : 0 < L) {x y : PreisachGrid L} :
    x.toReal ≤ y.toReal ↔ x ≤ y := by
  rw [toReal_def, toReal_def, div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hL), Nat.cast_le]
  rfl

/-- Strict monotonicity equivalence for `PreisachGrid.toReal` when `0 < L`. -/
theorem toReal_lt_toReal_iff {L : ℕ} (hL : 0 < L) {x y : PreisachGrid L} :
    x.toReal < y.toReal ↔ x < y := by
  rw [toReal_def, toReal_def, div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hL), Nat.cast_lt]
  rfl

/-- Injectivity of `PreisachGrid.toReal` when `0 < L`. -/
theorem toReal_inj {L : ℕ} (hL : 0 < L) :
    Function.Injective (PreisachGrid.toReal (L := L)) := by
  intro x y hxy
  exact le_antisymm ((toReal_le_toReal_iff hL).mp hxy.le)
    ((toReal_le_toReal_iff hL).mp hxy.symm.le)

/-- Range of `PreisachGrid.toReal` as uniform grid fractions $\{k / L : 0 \le k \le L\}$. -/
theorem range_toReal (L : ℕ) :
    Set.range (PreisachGrid.toReal (L := L)) =
      {r : ℝ | ∃ k : ℕ, k ≤ L ∧ r = (k : ℝ) / (L : ℝ)} := by
  ext r
  simp only [mem_range, mem_ofPred_eq]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.index, x.le_limit, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨⟨k, hk⟩, rfl⟩

/-- The rational embedding `PreisachGrid.toRat` is computable. -/
theorem computable_toRat (L : ℕ) : Computable (PreisachGrid.toRat (L := L)) := by
  have hidx : Computable (fun x : PreisachGrid L ↦ x.index) :=
    Computable.encode.of_eq fun _ ↦ rfl
  exact (Computability.computable_rat_div.comp
    (Computability.computable_rat_ofNat.comp hidx) (Computable.const (L : ℚ))).of_eq
      fun _ ↦ rfl

/-- Canonical total Baire-space representation of `PreisachGrid L` clamping `p 0` at `L`. -/
def representation (L : ℕ) : Weihrauch.Representation (PreisachGrid L) :=
  Weihrauch.Representation.ofTotal
    (fun p : ℕ → ℕ ↦ ⟨min (p 0) L, Nat.min_le_right (p 0) L⟩)
    (fun x ↦ ⟨fun _ ↦ x.index, by ext; simp [x.le_limit]⟩)

/-- Definitional expansion of `PreisachGrid.representation`. -/
theorem representation_def (L : ℕ) :
    representation L =
      Weihrauch.Representation.ofTotal
        (fun p : ℕ → ℕ ↦ ⟨min (p 0) L, Nat.min_le_right (p 0) L⟩)
        (fun x ↦ ⟨fun _ ↦ x.index, by ext; simp [x.le_limit]⟩) :=
  rfl

/-- Characterization of naming under `PreisachGrid.representation L`. -/
@[simp, grind =]
theorem isName_representation_iff {L : ℕ} {p : ℕ → ℕ} {x : PreisachGrid L} :
    (representation L).IsName p x ↔
      (⟨min (p 0) L, Nat.min_le_right (p 0) L⟩ : PreisachGrid L) = x :=
  Weihrauch.Representation.isName_ofTotal_iff _
    (fun x ↦ ⟨fun _ ↦ x.index, by ext; simp [x.le_limit]⟩)

/-- Characterization of membership under `PreisachGrid.representation L`. -/
@[simp, grind =]
theorem mem_representation_iff {L : ℕ} {p : ℕ → ℕ} {x : PreisachGrid L} :
    x ∈ representation L p ↔
      (⟨min (p 0) L, Nat.min_le_right (p 0) L⟩ : PreisachGrid L) = x :=
  isName_representation_iff

/-- Every grid point is computable under `PreisachGrid.representation L`. -/
theorem isComputablePoint_representation {L : ℕ} (x : PreisachGrid L) :
    (representation L).IsComputablePoint x := by
  rw [Weihrauch.Representation.isComputablePoint_iff]
  refine ⟨fun _ ↦ x.index, Computable.const x.index, ?_⟩
  rw [mem_representation_iff]
  ext
  simp [x.le_limit]

/-- The rational embedding `PreisachGrid.toRat` is computable from `PreisachGrid.representation L`
to `Weihrauch.Representation.ofDenumerable ℚ`. -/
theorem isComputableMap_toRat (L : ℕ) :
    Computability.IsComputableMap (representation L)
      (Weihrauch.Representation.ofDenumerable ℚ)
      ((toRat (L := L) : PreisachGrid L → ℚ) : PreisachGrid L →. ℚ) := by
  let g : ℕ → ℕ := fun n ↦
    @Encodable.encode ℚ Primcodable.toEncodable (((min n L : ℕ) : ℚ) / (L : ℚ))
  have hg : Computable g :=
    Computable.encode.comp
      (Computability.computable_rat_div.comp
        (Computability.computable_rat_ofNat.comp
          (Primrec.nat_min.comp Primrec.id (Primrec.const L)).to_comp)
        (Computable.const (L : ℚ)))
  refine Computability.isComputableMap_iff.mpr
    ⟨fun p ↦ Part.some (fun _ ↦ g (p 0)),
      Computability.isType2Computable_apply_zero (hg.comp Computable.fst).to₂,
      Computability.isRealizer_lift_iff.mpr fun p x hxp ↦ ?_⟩
  rw [mem_representation_iff] at hxp
  refine ⟨fun _ ↦ g (p 0), Part.mem_some _, ?_⟩
  rw [Weihrauch.Representation.mem_ofDenumerable_iff]
  dsimp only [g]
  rw [Denumerable.ofNat_encode, ← hxp, toRat_def]

/-- The real embedding `PreisachGrid.toReal` is computable from `PreisachGrid.representation L`
to `Computability.cauchyRepReal`. -/
theorem isComputableMap_toReal (L : ℕ) :
    Computability.IsComputableMap (representation L)
      Computability.cauchyRepReal
      ((toReal (L := L) : PreisachGrid L → ℝ) : PreisachGrid L →. ℝ) := by
  have hcomp : ((Rat.cast : ℚ → ℝ) ∘ (toRat (L := L) : PreisachGrid L → ℚ)) =
      toReal (L := L) := by
    ext x
    exact coe_toRat_eq_toReal x
  rw [← hcomp]
  exact Computability.isComputableMap_ratCast.comp_total (isComputableMap_toRat L)

/-- Every discrete Preisach grid point has a computable real value under
`Computability.cauchyRepReal`. -/
theorem isComputablePoint_cauchyRepReal_toReal {L : ℕ} (x : PreisachGrid L) :
    Computability.cauchyRepReal.IsComputablePoint x.toReal :=
  (isComputableMap_toReal L).isComputablePoint_apply (isComputablePoint_representation x)

end PreisachGrid

end PreisachGrid

/-! ### 3. Discrete Preisach triangle cells -/

section GridCells

/-- Lower-triangular grid cell $(i, j)$ with $0 \le j \le i < L$ indexing a discrete Preisach
cell $[j/L, (j+1)/L] \times [i/L, (i+1)/L]$ in the threshold triangle. -/
@[ext]
structure GridCell (L : ℕ) where
  /-- Row index $i \in \{0, \dots, L - 1\}$ corresponding to upper threshold $(i+1)/L$. -/
  i : Fin L
  /-- Column index $j \in \{0, \dots, L - 1\}$ corresponding to lower threshold $j/L$. -/
  j : Fin L
  /-- Lower-triangular constraint $j \le i$. -/
  le : j.val ≤ i.val

namespace GridCell

/-- Upper grid threshold $(i + 1) / L$ of a cell `c : GridCell L`. -/
def upperThreshold {L : ℕ} (c : GridCell L) : PreisachGrid L :=
  ⟨c.i.val + 1, c.i.isLt⟩

/-- Definitional expansion of `GridCell.upperThreshold`. -/
theorem upperThreshold_def {L : ℕ} (c : GridCell L) :
    c.upperThreshold = ⟨c.i.val + 1, c.i.isLt⟩ :=
  rfl

/-- Index of `GridCell.upperThreshold`. -/
@[simp, grind =]
theorem upperThreshold_index {L : ℕ} (c : GridCell L) :
    c.upperThreshold.index = c.i.val + 1 :=
  rfl

/-- Lower grid threshold $j / L$ of a cell `c : GridCell L`. -/
def lowerThreshold {L : ℕ} (c : GridCell L) : PreisachGrid L :=
  ⟨c.j.val, Nat.le_of_lt c.j.isLt⟩

/-- Definitional expansion of `GridCell.lowerThreshold`. -/
theorem lowerThreshold_def {L : ℕ} (c : GridCell L) :
    c.lowerThreshold = ⟨c.j.val, Nat.le_of_lt c.j.isLt⟩ :=
  rfl

/-- Index of `GridCell.lowerThreshold`. -/
@[simp, grind =]
theorem lowerThreshold_index {L : ℕ} (c : GridCell L) :
    c.lowerThreshold.index = c.j.val :=
  rfl

/-- Every cell satisfies `lowerThreshold ≤ upperThreshold`. -/
theorem lowerThreshold_le_upperThreshold {L : ℕ} (c : GridCell L) :
    c.lowerThreshold ≤ c.upperThreshold :=
  Nat.le_succ_of_le c.le

instance {L : ℕ} : DecidableEq (GridCell L) :=
  fun a b ↦ decidable_of_iff (a.i = b.i ∧ a.j = b.j)
    ⟨fun ⟨hi, hj⟩ ↦ GridCell.ext hi hj,
      fun h ↦ ⟨congrArg GridCell.i h, congrArg GridCell.j h⟩⟩

/-- Canonical equivalence between `GridCell L` and the dependent sum
$\Sigma_{i : \mathrm{Fin}\,L} \mathrm{Fin}\,(i + 1)$. -/
def equivSigma (L : ℕ) : GridCell L ≃ Σ i : Fin L, Fin (i.val + 1) where
  toFun c := ⟨c.i, ⟨c.j.val, Nat.lt_succ_of_le c.le⟩⟩
  invFun p := ⟨p.1, ⟨p.2.val, Nat.lt_of_lt_of_le p.2.isLt p.1.isLt⟩, Nat.le_of_lt_succ p.2.isLt⟩
  left_inv c := by rcases c with ⟨i, j, le⟩; rfl
  right_inv p := by rcases p with ⟨i, k⟩; rfl

/-- First projection of `GridCell.equivSigma`. -/
@[simp, grind =]
theorem equivSigma_apply_fst {L : ℕ} (c : GridCell L) :
    (equivSigma L c).1 = c.i :=
  rfl

/-- Second projection value of `GridCell.equivSigma`. -/
@[simp, grind =]
theorem equivSigma_apply_snd_val {L : ℕ} (c : GridCell L) :
    (equivSigma L c).2.val = c.j.val :=
  rfl

instance {L : ℕ} : Fintype (GridCell L) :=
  Fintype.ofEquiv (Σ i : Fin L, Fin (i.val + 1)) (equivSigma L).symm

end GridCell

private lemma two_mul_sum_range_succ (L : ℕ) :
    2 * (∑ k ∈ Finset.range L, (k + 1)) = L * (L + 1) := by
  induction L with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- The number of discrete Preisach triangle cells `GridCell L` equals $L(L + 1) / 2$. -/
theorem card_gridCell (L : ℕ) : Fintype.card (GridCell L) = L * (L + 1) / 2 := by
  rw [Fintype.card_congr (GridCell.equivSigma L), Fintype.card_sigma]
  simp_rw [Fintype.card_fin]
  have hsum : (∑ i : Fin L, (i.val + 1)) = ∑ k ∈ Finset.range L, (k + 1) :=
    Fin.sum_univ_eq_sum_range (fun k ↦ k + 1) L
  rw [hsum]
  exact Nat.eq_div_of_mul_eq_right two_ne_zero (two_mul_sum_range_succ L)

/-- Quadratic upper bound `Fintype.card (GridCell L) ≤ L ^ 2`. -/
theorem card_gridCell_le_sq (L : ℕ) : Fintype.card (GridCell L) ≤ L ^ 2 := by
  rw [card_gridCell]
  refine Nat.div_le_of_le_mul ?_
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  · have hle : L + 1 ≤ 2 * L := by omega
    calc
      L * (L + 1) ≤ L * (2 * L) := Nat.mul_le_mul_left L hle
      _ = 2 * L ^ 2 := by ring

end GridCells

end Dynamics

end
