module

public import PaperLib.Topology.Coarse.Maps
public import PaperLib.Topology.Coarse.MetricCover
public import PaperLib.Topology.MetricSpace.QuasiIsometry

import PaperLib.Topology.Coarse.Invariance

/-!
# Assouad--Nagata Dimension and Asymptotic Assouad--Nagata Dimension

This module develops asymptotically Lipschitz maps (`Metric.IsAsymptoticallyLipschitz`),
Assouad--Nagata dimension (`Metric.HasAssouadNagataDimLE`, `Metric.assouadNagataDim`), and
asymptotic Assouad--Nagata dimension (`Metric.HasAsymptoticAssouadNagataDimLE`,
`Metric.asymptoticAssouadNagataDim`) on pseudometric spaces, valued in `WithTop ℕ`. We prove the
bornology bridge, Galois/monotonicity APIs (`asdim X ≤ asdim_AN X ≤ dim_AN X`), the four-way
Lang--Schlichenmaier TFAE, the five-way Dranishnikov--Smith TFAE (with large-scale linear forms),
two-scale thickening, bi-Lipschitz/quasi-isometry/coarse-density invariance, bounded/finite/
ultrametric vanishing, zero-dimensional product permanence, and `[Nontrivial]` witnesses on `ℝ`,
`ℤ`, and `[0, 1]`.

## Main declarations

- `Metric.IsAsymptoticallyLipschitz`, `Metric.isAsymptoticallyLipschitz_iff_pos`,
  `Metric.isAsymptoticallyLipschitz_id`, `Metric.IsAsymptoticallyLipschitz.comp`,
  `LipschitzWith.isAsymptoticallyLipschitz`, `Isometry.isAsymptoticallyLipschitz`,
  `Metric.IsQuasiIsometricEmbedding.isAsymptoticallyLipschitz`,
  `Metric.IsAsymptoticallyLipschitz.isBornologous`.
- `Metric.HasAssouadNagataDimLE`, `Metric.assouadNagataDim`,
  `Metric.HasAsymptoticAssouadNagataDimLE`, `Metric.asymptoticAssouadNagataDim`,
  `Metric.asymptoticAssouadNagataDim_le_assouadNagataDim`,
  `Metric.asymptoticDim_le_asymptoticAssouadNagataDim`, `Metric.asymptoticDim_le_assouadNagataDim`.
- `Metric.hasAssouadNagataDimLE_tfae`, `Metric.hasAsymptoticAssouadNagataDimLE_tfae`,
  `Metric.HasAssouadNagataDimLE.exists_cover_two_scales`,
  `Metric.HasAsymptoticAssouadNagataDimLE.exists_cover_two_scales`.
- `BiLipschitzWith.assouadNagataDim_le`, `Metric.assouadNagataDim_le_of_bilipschitz`,
  `Metric.IsQuasiIsometricEmbedding.asymptoticAssouadNagataDim_le`,
  `Metric.IsQuasiIsometry.asymptoticAssouadNagataDim_eq`,
  `Metric.IsQuasiIsometric.asymptoticAssouadNagataDim_eq`,
  `Metric.asymptoticAssouadNagataDim_subtype_eq_of_isCoarselyDense`.
- `Metric.asymptoticAssouadNagataDim_of_boundedSpace`, `Metric.assouadNagataDim_of_finite`,
  `Metric.assouadNagataDim_of_subsingleton`, `Metric.assouadNagataDim_of_isUltrametricDist`,
  `Metric.asymptoticAssouadNagataDim_of_isUltrametricDist`.
- `Metric.asymptoticDim_prod_le_of_eq_zero`, `Metric.asymptoticDim_prod_eq_of_eq_zero`,
  `Metric.asymptoticAssouadNagataDim_prod_le_of_eq_zero`,
  `Metric.asymptoticAssouadNagataDim_prod_eq_of_eq_zero`,
  `Metric.assouadNagataDim_prod_le_of_eq_zero`, `Metric.assouadNagataDim_prod_eq_of_eq_zero`.
- `Metric.assouadNagataDim_real`, `Metric.asymptoticAssouadNagataDim_real`,
  `Metric.asymptoticAssouadNagataDim_int`, `Metric.assouadNagataDim_int`,
  `Metric.asymptoticAssouadNagataDim_Icc_zero_one`,
  `Metric.not_hasAssouadNagataDimLE_zero_Icc_zero_one`, `Metric.assouadNagataDim_Icc_zero_one`,
  `Metric.not_isAsymptoticallyLipschitz_sq_real`.
-/

@[expose] public section

open Set
open scoped NNReal

namespace Metric

/-! ### Asymptotically Lipschitz Maps -/

section AsymptoticallyLipschitz

variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]

/-- A map `f : X → Y` between pseudometric spaces is **asymptotically Lipschitz** if there exist
`c ≥ 0` and `b ≥ 0` such that `dist (f x) (f y) ≤ c * dist x y + b` for all `x, y : X`. -/
def IsAsymptoticallyLipschitz (f : X → Y) : Prop :=
  ∃ c b : ℝ, 0 ≤ c ∧ 0 ≤ b ∧ ∀ x y : X, dist (f x) (f y) ≤ c * dist x y + b

theorem isAsymptoticallyLipschitz_def (f : X → Y) :
    IsAsymptoticallyLipschitz f ↔
      ∃ c b : ℝ, 0 ≤ c ∧ 0 ≤ b ∧ ∀ x y : X, dist (f x) (f y) ≤ c * dist x y + b := .rfl

/-- `IsAsymptoticallyLipschitz f` is equivalent to the same bound with `0 < c`. -/
theorem isAsymptoticallyLipschitz_iff_pos {f : X → Y} :
    IsAsymptoticallyLipschitz f ↔
      ∃ c b : ℝ, 0 < c ∧ 0 ≤ b ∧ ∀ x y : X, dist (f x) (f y) ≤ c * dist x y + b :=
  ⟨fun ⟨c, b, hc, hb, h⟩ ↦ ⟨c + 1, b, by linarith, hb, fun x y ↦ by
      have hd : 0 ≤ dist x y := dist_nonneg; nlinarith [h x y]⟩,
    fun ⟨c, b, hc, hb, h⟩ ↦ ⟨c, b, hc.le, hb, h⟩⟩

/-- The identity map on any pseudometric space is asymptotically Lipschitz. -/
theorem isAsymptoticallyLipschitz_id : IsAsymptoticallyLipschitz (id : X → X) :=
  ⟨1, 0, zero_le_one, le_rfl, fun x y ↦ by simp⟩

/-- Composition of asymptotically Lipschitz maps is asymptotically Lipschitz. -/
theorem IsAsymptoticallyLipschitz.comp {g : Y → Z} {f : X → Y}
    (hg : IsAsymptoticallyLipschitz g) (hf : IsAsymptoticallyLipschitz f) :
    IsAsymptoticallyLipschitz (g ∘ f) := by
  obtain ⟨c₁, b₁, hc₁, hb₁, h₁⟩ := hf; obtain ⟨c₂, b₂, hc₂, hb₂, h₂⟩ := hg
  refine ⟨c₂ * c₁, c₂ * b₁ + b₂, by positivity, by positivity, fun x y ↦ ?_⟩
  simp only [Function.comp_apply]
  linarith [mul_le_mul_of_nonneg_left (h₁ x y) hc₂, h₂ (f x) (f y)]

/-- Every `LipschitzWith` map between pseudometric spaces is asymptotically Lipschitz. -/
theorem _root_.LipschitzWith.isAsymptoticallyLipschitz {K : ℝ≥0} {f : X → Y}
    (hf : LipschitzWith K f) : IsAsymptoticallyLipschitz f :=
  ⟨K, 0, K.coe_nonneg, le_rfl, fun x y ↦ by
    simpa only [add_zero] using lipschitzWith_iff_dist_le_mul.mp hf x y⟩

/-- Every isometry between pseudometric spaces is asymptotically Lipschitz. -/
theorem _root_.Isometry.isAsymptoticallyLipschitz {f : X → Y} (hf : Isometry f) :
    IsAsymptoticallyLipschitz f := hf.lipschitzWith.isAsymptoticallyLipschitz

/-- Every `(L, C)`-quasi-isometric embedding is asymptotically Lipschitz. -/
theorem IsQuasiIsometricEmbedding.isAsymptoticallyLipschitz {L C : ℝ} {f : X → Y}
    (hf : IsQuasiIsometricEmbedding L C f) : IsAsymptoticallyLipschitz f :=
  ⟨L, C, hf.pos.le, hf.nonneg, fun x y ↦ hf.dist_le x y⟩

/-- Every asymptotically Lipschitz map is bornologous under `CoarseSpace.ofPseudoMetricSpace`. -/
theorem IsAsymptoticallyLipschitz.isBornologous {f : X → Y} (hf : IsAsymptoticallyLipschitz f) :
    @CoarseSpace.IsBornologous X Y
      (CoarseSpace.ofPseudoMetricSpace X) (CoarseSpace.ofPseudoMetricSpace Y) f := by
  obtain ⟨c, b, hc, hb, h⟩ := hf
  exact CoarseSpace.isBornologous_ofPseudoMetricSpace_iff.mpr fun R hR ↦
    ⟨c * R + b, by positivity, fun x y hxy ↦ by linarith [mul_le_mul_of_nonneg_left hxy hc, h x y]⟩

end AsymptoticallyLipschitz

/-! ### Assouad--Nagata and Asymptotic Assouad--Nagata Dimension Definitions -/

private lemma sInf_natCast_le_iff {P : ℕ → Prop} (hmono : ∀ {m n}, P m → m ≤ n → P n) (n : ℕ) :
    sInf ((Nat.cast : ℕ → WithTop ℕ) '' {k : ℕ | P k}) ≤ (n : WithTop ℕ) ↔ P n := by
  refine ⟨fun hle ↦ ?_, fun hn ↦ sInf_le ⟨n, hn, rfl⟩⟩
  by_contra hnot
  have hge : ((n + 1 : ℕ) : WithTop ℕ) ≤ sInf ((Nat.cast : ℕ → WithTop ℕ) '' {k : ℕ | P k}) :=
    le_sInf fun _ ⟨m, hm, hm'⟩ ↦ hm' ▸ WithTop.coe_le_coe.mpr
      (Nat.succ_le_of_lt (lt_of_not_ge fun hmn ↦ hnot (hmono hm hmn)))
  exact Nat.not_succ_le_self n (WithTop.coe_le_coe.mp (hge.trans hle))

private lemma sInf_natCast_eq_top_iff {P : ℕ → Prop} :
    sInf ((Nat.cast : ℕ → WithTop ℕ) '' {k : ℕ | P k}) = ⊤ ↔ ∀ n : ℕ, ¬ P n := by
  rw [sInf_eq_top]
  exact ⟨fun h n hn ↦ WithTop.coe_ne_top (h n ⟨n, hn, rfl⟩),
    fun h _ ⟨n, hn, hn'⟩ ↦ hn' ▸ (h n hn).elim⟩

private lemma sInf_natCast_eq_succ_iff {P : ℕ → Prop} (hmono : ∀ {m n}, P m → m ≤ n → P n)
    (n : ℕ) :
    sInf ((Nat.cast : ℕ → WithTop ℕ) '' {k : ℕ | P k}) = ((n + 1 : ℕ) : WithTop ℕ) ↔
      P (n + 1) ∧ ¬ P n := by
  set d := sInf ((Nat.cast : ℕ → WithTop ℕ) '' {k : ℕ | P k})
  have hle_iff : ∀ m : ℕ, d ≤ (m : WithTop ℕ) ↔ P m := sInf_natCast_le_iff hmono
  refine ⟨fun h ↦ ⟨(hle_iff (n + 1)).mp (h ▸ le_rfl), fun hn ↦ ?_⟩,
    fun ⟨hsucc, hnot⟩ ↦ le_antisymm ((hle_iff (n + 1)).mpr hsucc) ?_⟩
  · have hle : ((n + 1 : ℕ) : WithTop ℕ) ≤ (n : WithTop ℕ) := h ▸ (hle_iff n).mpr hn
    exact Nat.not_succ_le_self n (WithTop.coe_le_coe.mp hle)
  · cases hd : d with
    | top => exact le_top
    | coe m =>
      by_contra hlt
      exact hnot (hmono ((hle_iff m).mp (hd ▸ le_rfl))
        (Nat.lt_succ_iff.mp (WithTop.coe_lt_coe.mp (lt_of_not_ge hlt))))

private lemma withTop_le_of_natCast_imp {a b : WithTop ℕ} {P Q : ℕ → Prop}
    (ha : ∀ n : ℕ, a ≤ (n : WithTop ℕ) ↔ P n) (hb : ∀ n : ℕ, b ≤ (n : WithTop ℕ) ↔ Q n)
    (himp : ∀ n : ℕ, Q n → P n) : a ≤ b := by
  cases hb' : b with
  | top => exact le_top
  | coe n => exact (ha n).mpr (himp n ((hb n).mp (hb' ▸ le_rfl)))

section DimensionDefinitions

/-- A pseudometric space `X` has **Assouad--Nagata dimension at most `n`** if there exists `c > 0`
such that every scale `s > 0` admits a `(c * s)`-bounded cover of `s`-multiplicity `≤ n + 1`. -/
def HasAssouadNagataDimLE (n : ℕ) (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ s : ℝ, 0 < s →
    ∃ 𝒰 : Set (Set X), IsCoverFamily 𝒰 ∧ IsBoundedCover (c * s) 𝒰 ∧
      HasScaleMultiplicityLE s (n + 1) 𝒰

theorem hasAssouadNagataDimLE_def (n : ℕ) (X : Type*) [PseudoMetricSpace X] :
    HasAssouadNagataDimLE n X ↔ ∃ c : ℝ, 0 < c ∧ ∀ s : ℝ, 0 < s →
      ∃ 𝒰 : Set (Set X), IsCoverFamily 𝒰 ∧ IsBoundedCover (c * s) 𝒰 ∧
        HasScaleMultiplicityLE s (n + 1) 𝒰 := .rfl

/-- The **Assouad--Nagata dimension** `dim_AN(X) ∈ WithTop ℕ` of a pseudometric space `X`. -/
noncomputable def assouadNagataDim (X : Type*) [PseudoMetricSpace X] : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | HasAssouadNagataDimLE n X})

theorem assouadNagataDim_def (X : Type*) [PseudoMetricSpace X] :
    assouadNagataDim X =
      sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | HasAssouadNagataDimLE n X}) := rfl

/-- A pseudometric space `X` has **asymptotic Assouad--Nagata dimension at most `n`** if there
exist `c > 0, b ≥ 0` such that every `s > 0` admits a `(c * s + b)`-bounded cover of
`s`-multiplicity `≤ n + 1`. -/
def HasAsymptoticAssouadNagataDimLE (n : ℕ) (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∃ c b : ℝ, 0 < c ∧ 0 ≤ b ∧ ∀ s : ℝ, 0 < s →
    ∃ 𝒰 : Set (Set X), IsCoverFamily 𝒰 ∧ IsBoundedCover (c * s + b) 𝒰 ∧
      HasScaleMultiplicityLE s (n + 1) 𝒰

theorem hasAsymptoticAssouadNagataDimLE_def (n : ℕ) (X : Type*) [PseudoMetricSpace X] :
    HasAsymptoticAssouadNagataDimLE n X ↔ ∃ c b : ℝ, 0 < c ∧ 0 ≤ b ∧ ∀ s : ℝ, 0 < s →
      ∃ 𝒰 : Set (Set X), IsCoverFamily 𝒰 ∧ IsBoundedCover (c * s + b) 𝒰 ∧
        HasScaleMultiplicityLE s (n + 1) 𝒰 := .rfl

/-- The **asymptotic Assouad--Nagata dimension** `asdim_AN(X) ∈ WithTop ℕ` of `X`. -/
noncomputable def asymptoticAssouadNagataDim (X : Type*) [PseudoMetricSpace X] : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | HasAsymptoticAssouadNagataDimLE n X})

theorem asymptoticAssouadNagataDim_def (X : Type*) [PseudoMetricSpace X] :
    asymptoticAssouadNagataDim X =
      sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | HasAsymptoticAssouadNagataDimLE n X}) := rfl

variable {X : Type*} [PseudoMetricSpace X]

/-- Monotonicity of `HasAssouadNagataDimLE` in the dimension bound `n`. -/
theorem HasAssouadNagataDimLE.mono {m n : ℕ} (h : HasAssouadNagataDimLE m X) (hmn : m ≤ n) :
    HasAssouadNagataDimLE n X :=
  let ⟨c, hc, hcov⟩ := h
  ⟨c, hc, fun s hs ↦ let ⟨𝒰, hC, hB, hM⟩ := hcov s hs
    ⟨𝒰, hC, hB, hM.mono_nat (Nat.add_le_add_right hmn 1)⟩⟩

@[simp, grind =] theorem assouadNagataDim_le_natCast_iff {n : ℕ} :
    assouadNagataDim X ≤ (n : WithTop ℕ) ↔ HasAssouadNagataDimLE n X :=
  sInf_natCast_le_iff (fun h hmn ↦ h.mono hmn) n

@[simp, grind =] theorem assouadNagataDim_eq_zero_iff :
    assouadNagataDim X = 0 ↔ HasAssouadNagataDimLE 0 X := by
  rw [← nonpos_iff_eq_zero]; exact assouadNagataDim_le_natCast_iff (n := 0)

@[simp] theorem assouadNagataDim_eq_top_iff :
    assouadNagataDim X = ⊤ ↔ ∀ n : ℕ, ¬ HasAssouadNagataDimLE n X := sInf_natCast_eq_top_iff

theorem assouadNagataDim_eq_natCast_iff {n : ℕ} :
    assouadNagataDim X = ((n + 1 : ℕ) : WithTop ℕ) ↔
      HasAssouadNagataDimLE (n + 1) X ∧ ¬ HasAssouadNagataDimLE n X :=
  sInf_natCast_eq_succ_iff (fun h hmn ↦ h.mono hmn) n

/-- Monotonicity of `HasAsymptoticAssouadNagataDimLE` in the dimension bound `n`. -/
theorem HasAsymptoticAssouadNagataDimLE.mono {m n : ℕ}
    (h : HasAsymptoticAssouadNagataDimLE m X) (hmn : m ≤ n) :
    HasAsymptoticAssouadNagataDimLE n X :=
  let ⟨c, b, hc, hb, hcov⟩ := h
  ⟨c, b, hc, hb, fun s hs ↦ let ⟨𝒰, hC, hB, hM⟩ := hcov s hs
    ⟨𝒰, hC, hB, hM.mono_nat (Nat.add_le_add_right hmn 1)⟩⟩

@[simp, grind =] theorem asymptoticAssouadNagataDim_le_natCast_iff {n : ℕ} :
    asymptoticAssouadNagataDim X ≤ (n : WithTop ℕ) ↔ HasAsymptoticAssouadNagataDimLE n X :=
  sInf_natCast_le_iff (fun h hmn ↦ h.mono hmn) n

@[simp, grind =] theorem asymptoticAssouadNagataDim_eq_zero_iff :
    asymptoticAssouadNagataDim X = 0 ↔ HasAsymptoticAssouadNagataDimLE 0 X := by
  rw [← nonpos_iff_eq_zero]; exact asymptoticAssouadNagataDim_le_natCast_iff (n := 0)

@[simp] theorem asymptoticAssouadNagataDim_eq_top_iff :
    asymptoticAssouadNagataDim X = ⊤ ↔ ∀ n : ℕ, ¬ HasAsymptoticAssouadNagataDimLE n X :=
  sInf_natCast_eq_top_iff

theorem asymptoticAssouadNagataDim_eq_natCast_iff {n : ℕ} :
    asymptoticAssouadNagataDim X = ((n + 1 : ℕ) : WithTop ℕ) ↔
      HasAsymptoticAssouadNagataDimLE (n + 1) X ∧ ¬ HasAsymptoticAssouadNagataDimLE n X :=
  sInf_natCast_eq_succ_iff (fun h hmn ↦ h.mono hmn) n

/-- `HasAssouadNagataDimLE n X` implies `HasAsymptoticAssouadNagataDimLE n X` (`b = 0`). -/
theorem HasAssouadNagataDimLE.hasAsymptoticAssouadNagataDimLE {n : ℕ}
    (h : HasAssouadNagataDimLE n X) : HasAsymptoticAssouadNagataDimLE n X :=
  let ⟨c, hc, hcov⟩ := h
  ⟨c, 0, hc, le_rfl, fun s hs ↦ by simpa only [add_zero] using hcov s hs⟩

/-- `HasAsymptoticAssouadNagataDimLE n X` implies `CoarseSpace.HasAsymptoticDimLE n X`. -/
theorem HasAsymptoticAssouadNagataDimLE.hasAsymptoticDimLE {n : ℕ}
    (h : HasAsymptoticAssouadNagataDimLE n X) :
    @CoarseSpace.HasAsymptoticDimLE n X (CoarseSpace.ofPseudoMetricSpace X) := by
  obtain ⟨c, b, hc, hb, hcov⟩ := h
  refine CoarseSpace.hasAsymptoticDimLE_ofPseudoMetricSpace_iff_scaleMultiplicity.mpr fun r hr ↦ ?_
  obtain ⟨𝒰, hC, hB, hM⟩ := hcov r hr; exact ⟨c * r + b, by positivity, 𝒰, hC, hB, hM⟩

/-- `HasAssouadNagataDimLE n X` implies `CoarseSpace.HasAsymptoticDimLE n X`. -/
theorem HasAssouadNagataDimLE.hasAsymptoticDimLE {n : ℕ} (h : HasAssouadNagataDimLE n X) :
    @CoarseSpace.HasAsymptoticDimLE n X (CoarseSpace.ofPseudoMetricSpace X) :=
  h.hasAsymptoticAssouadNagataDimLE.hasAsymptoticDimLE

variable (X) in
/-- Canonical dimension inequality `asdim_AN(X) ≤ dim_AN(X)`. -/
theorem asymptoticAssouadNagataDim_le_assouadNagataDim :
    asymptoticAssouadNagataDim X ≤ assouadNagataDim X :=
  withTop_le_of_natCast_imp (fun _ ↦ asymptoticAssouadNagataDim_le_natCast_iff)
    (fun _ ↦ assouadNagataDim_le_natCast_iff) fun _ h ↦ h.hasAsymptoticAssouadNagataDimLE

variable (X) in
/-- Canonical dimension inequality `asdim(X) ≤ asdim_AN(X)`. -/
theorem asymptoticDim_le_asymptoticAssouadNagataDim :
    @CoarseSpace.asymptoticDim X (CoarseSpace.ofPseudoMetricSpace X) ≤
      asymptoticAssouadNagataDim X :=
  withTop_le_of_natCast_imp
    (fun n ↦ @CoarseSpace.asymptoticDim_le_natCast_iff X (CoarseSpace.ofPseudoMetricSpace X) n)
    (fun _ ↦ asymptoticAssouadNagataDim_le_natCast_iff) fun _ h ↦ h.hasAsymptoticDimLE

variable (X) in
/-- Canonical dimension inequality `asdim(X) ≤ dim_AN(X)`. -/
theorem asymptoticDim_le_assouadNagataDim :
    @CoarseSpace.asymptoticDim X (CoarseSpace.ofPseudoMetricSpace X) ≤ assouadNagataDim X :=
  (asymptoticDim_le_asymptoticAssouadNagataDim X).trans
    (asymptoticAssouadNagataDim_le_assouadNagataDim X)

end DimensionDefinitions

/-! ### Lang--Schlichenmaier and Dranishnikov--Smith TFAEs and Two-Scale Thickening -/

section Characterizations

/-- **Lang--Schlichenmaier four-way characterization of Assouad--Nagata dimension**: on any
pseudometric space `X`, `HasAssouadNagataDimLE n X` is equivalent to linear-mesh Lebesgue covers,
linear-mesh `(n + 1)`-metric colorings, and linear-mesh refinements of `s`-bounded covers. -/
theorem hasAssouadNagataDimLE_tfae (n : ℕ) (X : Type*) [PseudoMetricSpace X] :
    List.TFAE [
      HasAssouadNagataDimLE n X,
      ∃ c : ℝ, 0 < c ∧ ∀ s : ℝ, 0 < s →
        ∃ 𝒰 : Set (Set X), IsBoundedCover (c * s) 𝒰 ∧
          HasPointMultiplicityLE (n + 1) 𝒰 ∧ HasLebesgueNumberGE s 𝒰,
      ∃ c : ℝ, 0 < c ∧ ∀ s : ℝ, 0 < s →
        ∃ 𝒰 : Fin (n + 1) → Set (Set X), HasMetricColoring s (c * s) n 𝒰,
      ∃ c : ℝ, 0 < c ∧ ∀ s : ℝ, 0 < s → ∀ 𝒱 : Set (Set X), IsBoundedCover s 𝒱 →
        ∃ 𝒰 : Set (Set X), IsCoverFamily 𝒰 ∧ IsBoundedCover (c * s) 𝒰 ∧
          CoverRefines 𝒱 𝒰 ∧ HasPointMultiplicityLE (n + 1) 𝒰
    ] := by
  tfae_have 1 → 2 := by
    rintro ⟨c, hc, h⟩; refine ⟨c + 2, by linarith, fun s hs ↦ ?_⟩
    obtain ⟨𝒲, hCov, hBdd, hMult⟩ := h s hs
    exact ⟨thicken s '' 𝒲, by simpa only [add_mul] using isBoundedCover_image_thicken (s := s) hBdd,
      hasPointMultiplicityLE_image_thicken hMult, hasLebesgueNumberGE_image_thicken hCov⟩
  tfae_have 2 → 4 := by
    rintro ⟨c, hc, h⟩; refine ⟨c, hc, fun s hs 𝒱 h𝒱 ↦ ?_⟩
    obtain ⟨𝒰, hBdd, hMult, hLeb⟩ := h s hs
    refine ⟨insert ∅ 𝒰, (hLeb.isCoverFamily hs.le).mono (subset_insert ∅ 𝒰),
      hBdd.insert_empty, fun V hV ↦ ?_, hMult.insert_empty⟩
    rcases V.eq_empty_or_nonempty with rfl | hVne
    · exact ⟨∅, mem_insert ∅ 𝒰, Subset.rfl⟩
    · obtain ⟨U, hU, hVU⟩ := hLeb V hVne (h𝒱 V hV); exact ⟨U, mem_insert_of_mem ∅ hU, hVU⟩
  tfae_have 4 → 2 := by
    rintro ⟨c, hc, h⟩; refine ⟨c, hc, fun s hs ↦ ?_⟩
    obtain ⟨𝒰, _, hBdd, hRef, hMult⟩ :=
      h s hs {B : Set X | ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ s} fun _ hB ↦ hB
    exact ⟨𝒰, hBdd, hMult, fun B _ hB ↦ hRef B hB⟩
  tfae_have 2 → 3 := by
    rintro ⟨c, hc, h⟩; refine ⟨4 * (n + 1 : ℝ) * c, by positivity, fun s hs ↦ ?_⟩
    obtain ⟨𝒲, hBdd, hMult, hLeb⟩ := h (4 * (n + 1 : ℝ) * s) (by positivity)
    exact exists_metricColoring_of_lebesgue_pointMultiplicity hs
      (hBdd.mono_bound (by ring_nf; exact le_rfl)) hMult hLeb
  tfae_have 3 → 1 := by
    rintro ⟨c, hc, h⟩; refine ⟨2 * c, by positivity, fun s hs ↦ ?_⟩
    obtain ⟨𝒰, hCol⟩ := h (2 * s) (by positivity)
    exact ⟨⋃ i, 𝒰 i, hCol.2.2, hCol.isBoundedCover_iUnion.mono_bound (by ring_nf; exact le_rfl),
      hCol.hasScaleMultiplicityLE_iUnion⟩
  tfae_finish

theorem hasAssouadNagataDimLE_iff_lebesgue {n : ℕ} {X : Type*} [PseudoMetricSpace X] :
    HasAssouadNagataDimLE n X ↔
      ∃ c : ℝ, 0 < c ∧ ∀ s : ℝ, 0 < s →
        ∃ 𝒰 : Set (Set X), IsBoundedCover (c * s) 𝒰 ∧
          HasPointMultiplicityLE (n + 1) 𝒰 ∧ HasLebesgueNumberGE s 𝒰 :=
  (hasAssouadNagataDimLE_tfae n X).out 1 2

theorem hasAssouadNagataDimLE_iff_coloring {n : ℕ} {X : Type*} [PseudoMetricSpace X] :
    HasAssouadNagataDimLE n X ↔
      ∃ c : ℝ, 0 < c ∧ ∀ s : ℝ, 0 < s →
        ∃ 𝒰 : Fin (n + 1) → Set (Set X), HasMetricColoring s (c * s) n 𝒰 :=
  (hasAssouadNagataDimLE_tfae n X).out 1 3

theorem hasAssouadNagataDimLE_iff_refines {n : ℕ} {X : Type*} [PseudoMetricSpace X] :
    HasAssouadNagataDimLE n X ↔
      ∃ c : ℝ, 0 < c ∧ ∀ s : ℝ, 0 < s → ∀ 𝒱 : Set (Set X), IsBoundedCover s 𝒱 →
        ∃ 𝒰 : Set (Set X), IsCoverFamily 𝒰 ∧ IsBoundedCover (c * s) 𝒰 ∧
          CoverRefines 𝒱 𝒰 ∧ HasPointMultiplicityLE (n + 1) 𝒰 :=
  (hasAssouadNagataDimLE_tfae n X).out 1 4

/-- **Dranishnikov--Smith five-way characterization of asymptotic Assouad--Nagata dimension**: on
any pseudometric space `X`, `HasAsymptoticAssouadNagataDimLE n X` is equivalent to affine-mesh
Lebesgue covers, affine-mesh `(n + 1)`-metric colorings, large-scale linear-mesh multiplicity
covers, and large-scale linear-mesh `(n + 1)`-metric colorings. -/
theorem hasAsymptoticAssouadNagataDimLE_tfae (n : ℕ) (X : Type*) [PseudoMetricSpace X] :
    List.TFAE [
      HasAsymptoticAssouadNagataDimLE n X,
      ∃ c b : ℝ, 0 < c ∧ 0 ≤ b ∧ ∀ s : ℝ, 0 < s →
        ∃ 𝒰 : Set (Set X), IsBoundedCover (c * s + b) 𝒰 ∧
          HasPointMultiplicityLE (n + 1) 𝒰 ∧ HasLebesgueNumberGE s 𝒰,
      ∃ c b : ℝ, 0 < c ∧ 0 ≤ b ∧ ∀ s : ℝ, 0 < s →
        ∃ 𝒰 : Fin (n + 1) → Set (Set X), HasMetricColoring s (c * s + b) n 𝒰,
      ∃ c s₀ : ℝ, 0 < c ∧ 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s →
        ∃ 𝒰 : Set (Set X), IsCoverFamily 𝒰 ∧ IsBoundedCover (c * s) 𝒰 ∧
          HasScaleMultiplicityLE s (n + 1) 𝒰,
      ∃ c s₀ : ℝ, 0 < c ∧ 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s →
        ∃ 𝒰 : Fin (n + 1) → Set (Set X), HasMetricColoring s (c * s) n 𝒰
    ] := by
  tfae_have 1 → 2 := by
    rintro ⟨c, b, hc, hb, h⟩; refine ⟨c + 2, b, by linarith, hb, fun s hs ↦ ?_⟩
    obtain ⟨𝒲, hCov, hBdd, hMult⟩ := h s hs
    exact ⟨thicken s '' 𝒲, (isBoundedCover_image_thicken (s := s) hBdd).mono_bound (by linarith),
      hasPointMultiplicityLE_image_thicken hMult, hasLebesgueNumberGE_image_thicken hCov⟩
  tfae_have 2 → 3 := by
    rintro ⟨c, b, hc, hb, h⟩
    refine ⟨4 * (n + 1 : ℝ) * c, b, by positivity, hb, fun s hs ↦ ?_⟩
    obtain ⟨𝒲, hBdd, hMult, hLeb⟩ := h (4 * (n + 1 : ℝ) * s) (by positivity)
    exact exists_metricColoring_of_lebesgue_pointMultiplicity hs
      (hBdd.mono_bound (by ring_nf; exact le_rfl)) hMult hLeb
  tfae_have 3 → 5 := by
    rintro ⟨c, b, hc, hb, h⟩; refine ⟨c + b, 1, by linarith, zero_lt_one, fun s hs ↦ ?_⟩
    obtain ⟨𝒰, hCol⟩ := h s (zero_lt_one.trans_le hs)
    exact ⟨𝒰, hCol.mono_bound (by nlinarith)⟩
  tfae_have 5 → 4 := by
    rintro ⟨c, s₀, hc, hs₀, h⟩; refine ⟨2 * c, s₀, by positivity, hs₀, fun s hs ↦ ?_⟩
    obtain ⟨𝒰, hCol⟩ := h (2 * s) (by linarith)
    exact ⟨⋃ i, 𝒰 i, hCol.2.2, hCol.isBoundedCover_iUnion.mono_bound (by ring_nf; exact le_rfl),
      hCol.hasScaleMultiplicityLE_iUnion⟩
  tfae_have 4 → 1 := by
    rintro ⟨c, s₀, hc, hs₀, h⟩; refine ⟨c, c * s₀, hc, by positivity, fun s hs ↦ ?_⟩
    rcases le_or_gt s₀ s with hge | hlt
    · obtain ⟨𝒰, hCov, hBdd, hMult⟩ := h s hge
      exact ⟨𝒰, hCov, hBdd.mono_bound (by nlinarith), hMult⟩
    · obtain ⟨𝒰, hCov, hBdd, hMult⟩ := h s₀ le_rfl
      exact ⟨𝒰, hCov, hBdd.mono_bound (by nlinarith), hMult.anti_radius hlt.le⟩
  tfae_finish

theorem hasAsymptoticAssouadNagataDimLE_iff_lebesgue {n : ℕ} {X : Type*} [PseudoMetricSpace X] :
    HasAsymptoticAssouadNagataDimLE n X ↔
      ∃ c b : ℝ, 0 < c ∧ 0 ≤ b ∧ ∀ s : ℝ, 0 < s →
        ∃ 𝒰 : Set (Set X), IsBoundedCover (c * s + b) 𝒰 ∧
          HasPointMultiplicityLE (n + 1) 𝒰 ∧ HasLebesgueNumberGE s 𝒰 :=
  (hasAsymptoticAssouadNagataDimLE_tfae n X).out 1 2

theorem hasAsymptoticAssouadNagataDimLE_iff_coloring {n : ℕ} {X : Type*} [PseudoMetricSpace X] :
    HasAsymptoticAssouadNagataDimLE n X ↔
      ∃ c b : ℝ, 0 < c ∧ 0 ≤ b ∧ ∀ s : ℝ, 0 < s →
        ∃ 𝒰 : Fin (n + 1) → Set (Set X), HasMetricColoring s (c * s + b) n 𝒰 :=
  (hasAsymptoticAssouadNagataDimLE_tfae n X).out 1 3

theorem hasAsymptoticAssouadNagataDimLE_iff_largeScale {n : ℕ} {X : Type*} [PseudoMetricSpace X] :
    HasAsymptoticAssouadNagataDimLE n X ↔
      ∃ c s₀ : ℝ, 0 < c ∧ 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s →
        ∃ 𝒰 : Set (Set X), IsCoverFamily 𝒰 ∧ IsBoundedCover (c * s) 𝒰 ∧
          HasScaleMultiplicityLE s (n + 1) 𝒰 :=
  (hasAsymptoticAssouadNagataDimLE_tfae n X).out 1 4

theorem hasAsymptoticAssouadNagataDimLE_iff_largeScale_coloring {n : ℕ} {X : Type*}
    [PseudoMetricSpace X] :
    HasAsymptoticAssouadNagataDimLE n X ↔
      ∃ c s₀ : ℝ, 0 < c ∧ 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s →
        ∃ 𝒰 : Fin (n + 1) → Set (Set X), HasMetricColoring s (c * s) n 𝒰 :=
  (hasAsymptoticAssouadNagataDimLE_tfae n X).out 1 5

/-- **Two-scale linear thickening** for `HasAssouadNagataDimLE`: simultaneously achieves
`r`-multiplicity `≤ n + 1`, Lebesgue number `≥ s`, and diameter bound `c * (r + s)`. -/
theorem HasAssouadNagataDimLE.exists_cover_two_scales {n : ℕ} {X : Type*} [PseudoMetricSpace X]
    (h : HasAssouadNagataDimLE n X) :
    ∃ c : ℝ, 0 < c ∧ ∀ r s : ℝ, 0 < r → 0 ≤ s →
      ∃ 𝒰 : Set (Set X), IsBoundedCover (c * (r + s)) 𝒰 ∧
        HasScaleMultiplicityLE r (n + 1) 𝒰 ∧ HasLebesgueNumberGE s 𝒰 := by
  obtain ⟨c₀, hc₀, hcov⟩ := h
  refine ⟨c₀ + 2, by linarith, fun r s hr hs ↦ ?_⟩
  obtain ⟨𝒲, hCov, hBdd, hMult⟩ := hcov (r + s) (by linarith)
  exact ⟨thicken s '' 𝒲, (isBoundedCover_image_thicken hBdd).mono_bound (by nlinarith),
    hasScaleMultiplicityLE_image_thicken hMult, hasLebesgueNumberGE_image_thicken hCov⟩

/-- **Two-scale affine thickening** for `HasAsymptoticAssouadNagataDimLE`: simultaneously
achieves `r`-multiplicity `≤ n + 1`, Lebesgue number `≥ s`, and bound `c * (r + s) + b`. -/
theorem HasAsymptoticAssouadNagataDimLE.exists_cover_two_scales {n : ℕ} {X : Type*}
    [PseudoMetricSpace X] (h : HasAsymptoticAssouadNagataDimLE n X) :
    ∃ c b : ℝ, 0 < c ∧ 0 ≤ b ∧ ∀ r s : ℝ, 0 < r → 0 ≤ s →
      ∃ 𝒰 : Set (Set X), IsBoundedCover (c * (r + s) + b) 𝒰 ∧
        HasScaleMultiplicityLE r (n + 1) 𝒰 ∧ HasLebesgueNumberGE s 𝒰 := by
  obtain ⟨c₀, b, hc₀, hb, hcov⟩ := h
  refine ⟨c₀ + 2, b, by linarith, hb, fun r s hr hs ↦ ?_⟩
  obtain ⟨𝒲, hCov, hBdd, hMult⟩ := hcov (r + s) (by linarith)
  exact ⟨thicken s '' 𝒲, (isBoundedCover_image_thicken hBdd).mono_bound (by nlinarith),
    hasScaleMultiplicityLE_image_thicken hMult, hasLebesgueNumberGE_image_thicken hCov⟩

end Characterizations

/-! ### Pullback, Invariance, Vanishing, and Zero-Dimensional Product Permanence -/

private lemma isCoverFamily_image_preimage {X Y : Type*} (f : X → Y) {𝒲 : Set (Set Y)}
    (hCov : IsCoverFamily 𝒲) : IsCoverFamily ((fun W ↦ f ⁻¹' W) '' 𝒲) := fun x ↦
  let ⟨W, hW, hfx⟩ := hCov (f x); ⟨f ⁻¹' W, mem_image_of_mem _ hW, hfx⟩

private lemma isBoundedCover_image_preimage {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} {K A D : ℝ} (hK : 0 ≤ K)
    (hlo : ∀ x y : X, dist x y ≤ K * dist (f x) (f y) + A) {𝒲 : Set (Set Y)}
    (hBdd : IsBoundedCover D 𝒲) : IsBoundedCover (K * D + A) ((fun W ↦ f ⁻¹' W) '' 𝒲) := by
  rintro _ ⟨W, hW, rfl⟩ x hx y hy
  linarith [mul_le_mul_of_nonneg_left (hBdd W hW _ hx _ hy) hK, hlo x y]

private lemma hasScaleMultiplicityLE_image_preimage {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} {L C s : ℝ} {m : ℕ} (hL : 0 ≤ L)
    (hhi : ∀ x y : X, dist (f x) (f y) ≤ L * dist x y + C) {𝒲 : Set (Set Y)}
    (hMult : HasScaleMultiplicityLE (L * s + C) m 𝒲) :
    HasScaleMultiplicityLE s m ((fun W ↦ f ⁻¹' W) '' 𝒲) := fun x ↦ by
  have hsub : {U ∈ (fun W ↦ f ⁻¹' W) '' 𝒲 | (Metric.closedBall x s ∩ U).Nonempty} ⊆
      (fun W ↦ f ⁻¹' W) '' {W ∈ 𝒲 | (Metric.closedBall (f x) (L * s + C) ∩ W).Nonempty} := by
    rintro _ ⟨⟨W, hW, rfl⟩, y, hyB, hyW⟩
    refine ⟨W, ⟨hW, f y, ?_, hyW⟩, rfl⟩
    rw [Metric.mem_closedBall] at hyB ⊢
    linarith [mul_le_mul_of_nonneg_left hyB hL, hhi y x]
  exact (Set.encard_mono hsub).trans ((Set.encard_image_le _ _).trans (hMult (f x)))

section PullbackInvariance

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Pullback of `HasAssouadNagataDimLE` along any `(K₁, K₂)`-bi-Lipschitz map (unconditional in
`K₁, K₂ : ℝ≥0`). -/
theorem _root_.BiLipschitzWith.hasAssouadNagataDimLE {K₁ K₂ : ℝ≥0} {f : X → Y}
    (hf : BiLipschitzWith K₁ K₂ f) {n : ℕ} (hY : HasAssouadNagataDimLE n Y) :
    HasAssouadNagataDimLE n X := by
  obtain ⟨c, hc, hcov⟩ := hY
  set L₁ : ℝ := max 1 (K₁ : ℝ); set L₂ : ℝ := max 1 (K₂ : ℝ)
  have hL₁ : 0 < L₁ := zero_lt_one.trans_le (le_max_left _ _)
  have hL₂ : 0 < L₂ := zero_lt_one.trans_le (le_max_left _ _)
  have hdist := biLipschitzWith_iff_dist.mp hf
  refine ⟨L₁ * c * L₂, by positivity, fun s hs ↦ ?_⟩
  obtain ⟨𝒲, hCov, hBdd, hMult⟩ := hcov (L₂ * s) (by positivity)
  exact ⟨(fun W ↦ f ⁻¹' W) '' 𝒲, isCoverFamily_image_preimage f hCov,
    (isBoundedCover_image_preimage (A := 0) hL₁.le (fun x y ↦ by
      rw [add_zero]; exact (hdist x y).1.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)) hBdd).mono_bound
      (by ring_nf; exact le_rfl),
    hasScaleMultiplicityLE_image_preimage (C := 0) hL₂.le (fun x y ↦ by
      rw [add_zero]; exact (hdist x y).2.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg))
      (by simpa only [add_zero] using hMult)⟩

/-- Monotonicity of `assouadNagataDim` along a `(K₁, K₂)`-bi-Lipschitz map. -/
theorem _root_.BiLipschitzWith.assouadNagataDim_le {K₁ K₂ : ℝ≥0} {f : X → Y}
    (hf : BiLipschitzWith K₁ K₂ f) : assouadNagataDim X ≤ assouadNagataDim Y :=
  withTop_le_of_natCast_imp (fun _ ↦ assouadNagataDim_le_natCast_iff)
    (fun _ ↦ assouadNagataDim_le_natCast_iff) fun _ h ↦ hf.hasAssouadNagataDimLE h

/-- Bi-Lipschitz equivalences preserve `assouadNagataDim`. -/
theorem _root_.Equiv.assouadNagataDim_eq_of_biLipschitzWith {K₁ K₂ : ℝ≥0} {e : X ≃ Y}
    (he : BiLipschitzWith K₁ K₂ e) : assouadNagataDim X = assouadNagataDim Y :=
  le_antisymm he.assouadNagataDim_le (e.biLipschitzWith_symm he).assouadNagataDim_le

/-- Pullback of `HasAssouadNagataDimLE` along a map with positive real bi-Lipschitz constants. -/
theorem hasAssouadNagataDimLE_of_bilipschitz {c₁ c₂ : ℝ} {f : X → Y} (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) (hf : ∀ x y : X, c₁ * dist x y ≤ dist (f x) (f y) ∧
      dist (f x) (f y) ≤ c₂ * dist x y) {n : ℕ} (hY : HasAssouadNagataDimLE n Y) :
    HasAssouadNagataDimLE n X :=
  (biLipschitzWith_iff_dist.mpr fun x y ↦ ⟨by
      have hmul := mul_le_mul_of_nonneg_left (hf x y).1 (inv_nonneg.mpr hc₁.le)
      rwa [inv_mul_cancel_left₀ hc₁.ne'] at hmul, (hf x y).2⟩ :
    BiLipschitzWith ⟨c₁⁻¹, inv_nonneg.mpr hc₁.le⟩ ⟨c₂, hc₂.le⟩ f).hasAssouadNagataDimLE hY

/-- Monotonicity of `assouadNagataDim` along a map with positive real bi-Lipschitz constants. -/
theorem assouadNagataDim_le_of_bilipschitz {c₁ c₂ : ℝ} {f : X → Y} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hf : ∀ x y : X, c₁ * dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ c₂ * dist x y) :
    assouadNagataDim X ≤ assouadNagataDim Y :=
  withTop_le_of_natCast_imp (fun _ ↦ assouadNagataDim_le_natCast_iff)
    (fun _ ↦ assouadNagataDim_le_natCast_iff) fun _ h ↦
    hasAssouadNagataDimLE_of_bilipschitz hc₁ hc₂ hf h

/-- Pullback of `HasAssouadNagataDimLE` along an isometry. -/
theorem _root_.Isometry.hasAssouadNagataDimLE {f : X → Y} (hf : Isometry f) {n : ℕ}
    (hY : HasAssouadNagataDimLE n Y) : HasAssouadNagataDimLE n X :=
  hf.biLipschitzWith.hasAssouadNagataDimLE hY

/-- Monotonicity of `assouadNagataDim` along an isometry. -/
theorem _root_.Isometry.assouadNagataDim_le {f : X → Y} (hf : Isometry f) :
    assouadNagataDim X ≤ assouadNagataDim Y := hf.biLipschitzWith.assouadNagataDim_le

/-- Isometric equivalences preserve `assouadNagataDim`. -/
theorem _root_.IsometryEquiv.assouadNagataDim_eq (e : X ≃ᵢ Y) :
    assouadNagataDim X = assouadNagataDim Y :=
  le_antisymm e.isometry.assouadNagataDim_le e.symm.isometry.assouadNagataDim_le

/-- Subspace monotonicity of `HasAssouadNagataDimLE`. -/
theorem HasAssouadNagataDimLE.subtype {n : ℕ} (S : Set Y) (hY : HasAssouadNagataDimLE n Y) :
    HasAssouadNagataDimLE n S := isometry_subtypeVal.hasAssouadNagataDimLE hY

/-- Subspace monotonicity of `assouadNagataDim`. -/
theorem assouadNagataDim_subtype_le (S : Set Y) : assouadNagataDim S ≤ assouadNagataDim Y :=
  isometry_subtypeVal.assouadNagataDim_le

/-- **Quasi-isometric embedding pullback for `HasAsymptoticAssouadNagataDimLE`**. -/
theorem IsQuasiIsometricEmbedding.hasAsymptoticAssouadNagataDimLE {L C : ℝ} {f : X → Y}
    (hf : IsQuasiIsometricEmbedding L C f) {n : ℕ} (hY : HasAsymptoticAssouadNagataDimLE n Y) :
    HasAsymptoticAssouadNagataDimLE n X := by
  obtain ⟨c, b, hc, hb, hcov⟩ := hY; have hL : 0 < L := hf.pos; have hC : 0 ≤ C := hf.nonneg
  have hlo : ∀ x y : X, dist x y ≤ L * dist (f x) (f y) + L * C := fun x y ↦ by
    have hmul := mul_le_mul_of_nonneg_left (show L⁻¹ * dist x y ≤ dist (f x) (f y) + C by
      linarith [hf.le_dist x y]) hL.le
    rw [mul_inv_cancel_left₀ hL.ne'] at hmul; linarith
  refine ⟨c * L * L, L * ((c + 1) * C + b), by positivity, by positivity, fun s hs ↦ ?_⟩
  obtain ⟨𝒲, hCov, hBdd, hMult⟩ := hcov (L * s + C) (by positivity)
  exact ⟨(fun W ↦ f ⁻¹' W) '' 𝒲, isCoverFamily_image_preimage f hCov,
    (isBoundedCover_image_preimage hL.le hlo hBdd).mono_bound (by ring_nf; exact le_rfl),
    hasScaleMultiplicityLE_image_preimage hL.le (fun x y ↦ hf.dist_le x y) hMult⟩

/-- Monotonicity of `asymptoticAssouadNagataDim` along a quasi-isometric embedding. -/
theorem IsQuasiIsometricEmbedding.asymptoticAssouadNagataDim_le {L C : ℝ} {f : X → Y}
    (hf : IsQuasiIsometricEmbedding L C f) :
    asymptoticAssouadNagataDim X ≤ asymptoticAssouadNagataDim Y :=
  withTop_le_of_natCast_imp (fun _ ↦ asymptoticAssouadNagataDim_le_natCast_iff)
    (fun _ ↦ asymptoticAssouadNagataDim_le_natCast_iff) fun _ h ↦
    hf.hasAsymptoticAssouadNagataDimLE h

theorem IsQuasiIsometry.hasAsymptoticAssouadNagataDimLE_iff {L C : ℝ} {f : X → Y}
    (hf : IsQuasiIsometry L C f) {n : ℕ} :
    HasAsymptoticAssouadNagataDimLE n X ↔ HasAsymptoticAssouadNagataDimLE n Y := by
  obtain ⟨g, hg, -, -⟩ := hf.exists_quasiInverse
  exact ⟨hg.isQuasiIsometricEmbedding.hasAsymptoticAssouadNagataDimLE,
    hf.isQuasiIsometricEmbedding.hasAsymptoticAssouadNagataDimLE⟩

/-- **Quasi-isometry invariance of `asymptoticAssouadNagataDim`** (map form). -/
theorem IsQuasiIsometry.asymptoticAssouadNagataDim_eq {L C : ℝ} {f : X → Y}
    (hf : IsQuasiIsometry L C f) :
    asymptoticAssouadNagataDim X = asymptoticAssouadNagataDim Y := by
  obtain ⟨g, hg, -, -⟩ := hf.exists_quasiInverse
  exact le_antisymm hf.isQuasiIsometricEmbedding.asymptoticAssouadNagataDim_le
    hg.isQuasiIsometricEmbedding.asymptoticAssouadNagataDim_le

theorem IsQuasiIsometric.hasAsymptoticAssouadNagataDimLE_iff (h : IsQuasiIsometric X Y) {n : ℕ} :
    HasAsymptoticAssouadNagataDimLE n X ↔ HasAsymptoticAssouadNagataDimLE n Y :=
  let ⟨_, _, _, hf⟩ := h; hf.hasAsymptoticAssouadNagataDimLE_iff

/-- **Quasi-isometric equivalence invariance of `asymptoticAssouadNagataDim`**. -/
theorem IsQuasiIsometric.asymptoticAssouadNagataDim_eq (h : IsQuasiIsometric X Y) :
    asymptoticAssouadNagataDim X = asymptoticAssouadNagataDim Y :=
  let ⟨_, _, _, hf⟩ := h; hf.asymptoticAssouadNagataDim_eq

/-- Pullback of `HasAsymptoticAssouadNagataDimLE` along an isometry. -/
theorem _root_.Isometry.hasAsymptoticAssouadNagataDimLE {f : X → Y} (hf : Isometry f) {n : ℕ}
    (hY : HasAsymptoticAssouadNagataDimLE n Y) : HasAsymptoticAssouadNagataDimLE n X :=
  hf.isQuasiIsometricEmbedding.hasAsymptoticAssouadNagataDimLE hY

/-- Monotonicity of `asymptoticAssouadNagataDim` along an isometry. -/
theorem _root_.Isometry.asymptoticAssouadNagataDim_le {f : X → Y} (hf : Isometry f) :
    asymptoticAssouadNagataDim X ≤ asymptoticAssouadNagataDim Y :=
  hf.isQuasiIsometricEmbedding.asymptoticAssouadNagataDim_le

/-- Isometric equivalences preserve `asymptoticAssouadNagataDim`. -/
theorem _root_.IsometryEquiv.asymptoticAssouadNagataDim_eq (e : X ≃ᵢ Y) :
    asymptoticAssouadNagataDim X = asymptoticAssouadNagataDim Y :=
  e.isQuasiIsometry.asymptoticAssouadNagataDim_eq

/-- Subspace monotonicity of `HasAsymptoticAssouadNagataDimLE`. -/
theorem HasAsymptoticAssouadNagataDimLE.subtype {n : ℕ} (S : Set Y)
    (hY : HasAsymptoticAssouadNagataDimLE n Y) : HasAsymptoticAssouadNagataDimLE n S :=
  isometry_subtypeVal.hasAsymptoticAssouadNagataDimLE hY

/-- Subspace monotonicity of `asymptoticAssouadNagataDim`. -/
theorem asymptoticAssouadNagataDim_subtype_le (S : Set Y) :
    asymptoticAssouadNagataDim S ≤ asymptoticAssouadNagataDim Y :=
  isometry_subtypeVal.asymptoticAssouadNagataDim_le

/-- The inclusion of an `R`-coarsely dense subset `S ⊆ Y` (`0 ≤ R`) is a `(1, R)`-quasi-isometry. -/
theorem isQuasiIsometry_subtypeVal_of_forall_dist_le {S : Set Y} {R : ℝ} (hR : 0 ≤ R)
    (hS : ∀ y : Y, ∃ x ∈ S, dist x y ≤ R) : IsQuasiIsometry 1 R (Subtype.val : S → Y) :=
  ⟨isometry_subtypeVal.isQuasiIsometricEmbedding.mono le_rfl hR, fun y ↦
    let ⟨x, hx, hxy⟩ := hS y; ⟨⟨x, hx⟩, hxy⟩⟩

/-- Every `R`-coarsely dense subset `S ⊆ Y` has `asdim_AN S = asdim_AN Y`. -/
theorem asymptoticAssouadNagataDim_subtype_eq_of_forall_dist_le {S : Set Y} {R : ℝ} (hR : 0 ≤ R)
    (hS : ∀ y : Y, ∃ x ∈ S, dist x y ≤ R) :
    asymptoticAssouadNagataDim S = asymptoticAssouadNagataDim Y :=
  (isQuasiIsometry_subtypeVal_of_forall_dist_le hR hS).asymptoticAssouadNagataDim_eq

/-- Every coarsely dense subset `S ⊆ Y` has `asdim_AN S = asdim_AN Y`. -/
theorem asymptoticAssouadNagataDim_subtype_eq_of_isCoarselyDense {S : Set Y}
    (hS : @CoarseSpace.IsCoarselyDense Y (CoarseSpace.ofPseudoMetricSpace Y) S) :
    asymptoticAssouadNagataDim S = asymptoticAssouadNagataDim Y :=
  let ⟨_, hR, h⟩ := CoarseSpace.isCoarselyDense_ofPseudoMetricSpace_iff.mp hS
  asymptoticAssouadNagataDim_subtype_eq_of_forall_dist_le hR h

end PullbackInvariance

private lemma isCoverFamily_singleton_univ {X : Type*} :
    IsCoverFamily ({Set.univ} : Set (Set X)) :=
  fun x ↦ ⟨Set.univ, mem_singleton _, mem_univ x⟩

section Vanishing

variable {X : Type*} [PseudoMetricSpace X]

private lemma hasScaleMultiplicityLE_singleton_univ (s : ℝ) :
    HasScaleMultiplicityLE s 1 ({Set.univ} : Set (Set X)) := fun x ↦
  (Set.encard_mono (show {U ∈ ({Set.univ} : Set (Set X)) | (Metric.closedBall x s ∩ U).Nonempty} ⊆
      {Set.univ} from fun _ hU ↦ hU.1)).trans (by simp)

/-- Every bounded pseudometric space has `HasAsymptoticAssouadNagataDimLE 0 X`. -/
theorem hasAsymptoticAssouadNagataDimLE_zero_of_boundedSpace [BoundedSpace X] :
    HasAsymptoticAssouadNagataDimLE 0 X := by
  obtain ⟨D, hD⟩ := boundedSpace_iff.mp ‹BoundedSpace X›
  refine ⟨1, max 0 D, zero_lt_one, le_max_left _ _, fun s hs ↦
    ⟨{Set.univ}, isCoverFamily_singleton_univ, ?_, hasScaleMultiplicityLE_singleton_univ s⟩⟩
  rintro _ rfl x _ y _; linarith [(hD x y).trans (le_max_right 0 D)]

/-- Every bounded pseudometric space has `asymptoticAssouadNagataDim X = 0`. -/
theorem asymptoticAssouadNagataDim_of_boundedSpace [BoundedSpace X] :
    asymptoticAssouadNagataDim X = 0 :=
  asymptoticAssouadNagataDim_eq_zero_iff.mpr hasAsymptoticAssouadNagataDimLE_zero_of_boundedSpace

/-- Every finite pseudometric space has `HasAssouadNagataDimLE 0 X`. -/
theorem hasAssouadNagataDimLE_zero_of_finite [Finite X] : HasAssouadNagataDimLE 0 X := by
  classical
  cases nonempty_fintype X
  let S : Finset ℝ := ((Finset.univ ×ˢ Finset.univ : Finset (X × X)).image
    fun p ↦ dist p.1 p.2).filter (0 < ·)
  have hmemS : ∀ {x y : X}, 0 < dist x y → dist x y ∈ S := fun hpos ↦
    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨(_, _), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩, hpos⟩
  by_cases hS : S.Nonempty
  · set m : ℝ := S.min' hS; set D : ℝ := S.max' hS
    have hm_pos : 0 < m := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    have hD_pos : 0 < D := hm_pos.trans_le (Finset.min'_le S _ (Finset.max'_mem S hS))
    refine ⟨D / m, div_pos hD_pos hm_pos, fun s hs ↦ ?_⟩
    by_cases hms : m ≤ s
    · refine ⟨{Set.univ}, isCoverFamily_singleton_univ, ?_, hasScaleMultiplicityLE_singleton_univ s⟩
      rintro _ rfl x _ y _
      have hD_ge : dist x y ≤ D := (eq_or_lt_of_le dist_nonneg).elim
        (fun h0 ↦ h0.symm.le.trans hD_pos.le) (fun hpos ↦ Finset.le_max' S _ (hmemS hpos))
      calc dist x y ≤ D := hD_ge
        _ = D / m * m := by field_simp [hm_pos.ne']
        _ ≤ D / m * s := mul_le_mul_of_nonneg_left hms (div_nonneg hD_pos.le hm_pos.le)
    · refine ⟨Set.range (fun x : X ↦ Metric.closedBall x 0),
        isCoverFamily_range.mpr fun x ↦ ⟨x, Metric.mem_closedBall_self le_rfl⟩,
        isBoundedCover_range.mpr fun a x hx y hy ↦ (show dist x y ≤ 0 by
          linarith [dist_triangle x a y, dist_comm a y,
            Metric.mem_closedBall.mp hx, Metric.mem_closedBall.mp hy]).trans (by positivity),
        fun x ↦ (Set.encard_mono (b := {Metric.closedBall x 0}) ?_).trans (by simp)⟩
      rintro _ ⟨⟨a, rfl⟩, y, hyB, hyA⟩
      have hyx0 : dist y x = 0 := by
        by_contra hne
        exact ((Metric.mem_closedBall.mp hyB).trans_lt (lt_of_not_ge hms)).not_ge
          (Finset.min'_le S _ (hmemS (lt_of_le_of_ne dist_nonneg (Ne.symm hne))))
      have hax0 : dist a x = 0 := le_antisymm
        (by linarith [dist_triangle a y x, dist_comm a y, Metric.mem_closedBall.mp hyA, hyx0])
        dist_nonneg
      ext z; simp only [Metric.mem_closedBall]
      exact ⟨fun hz ↦ by linarith [dist_triangle z a x, hax0],
        fun hz ↦ by linarith [dist_triangle z x a, dist_comm x a, hax0]⟩
  · exact ⟨1, zero_lt_one, fun s hs ↦ ⟨{Set.univ}, isCoverFamily_singleton_univ,
      by rintro _ rfl x _ y _
         have h0 : dist x y = 0 := by
           by_contra hne; exact hS ⟨dist x y, hmemS (lt_of_le_of_ne dist_nonneg (Ne.symm hne))⟩
         linarith, hasScaleMultiplicityLE_singleton_univ s⟩⟩

/-- Every finite pseudometric space has `assouadNagataDim X = 0`. -/
theorem assouadNagataDim_of_finite [Finite X] : assouadNagataDim X = 0 :=
  assouadNagataDim_eq_zero_iff.mpr hasAssouadNagataDimLE_zero_of_finite

/-- Every subsingleton pseudometric space has `HasAssouadNagataDimLE 0 X`. -/
theorem hasAssouadNagataDimLE_zero_of_subsingleton [Subsingleton X] :
    HasAssouadNagataDimLE 0 X := hasAssouadNagataDimLE_zero_of_finite

/-- Every subsingleton pseudometric space has `assouadNagataDim X = 0`. -/
theorem assouadNagataDim_of_subsingleton [Subsingleton X] : assouadNagataDim X = 0 :=
  assouadNagataDim_of_finite

/-- Every ultrametric pseudometric space (`IsUltrametricDist X`) has `HasAssouadNagataDimLE 0 X`. -/
theorem hasAssouadNagataDimLE_zero_of_isUltrametricDist [IsUltrametricDist X] :
    HasAssouadNagataDimLE 0 X := by
  refine ⟨1, zero_lt_one, fun s hs ↦
    ⟨Set.range (fun x : X ↦ Metric.closedBall x s),
      isCoverFamily_range.mpr fun x ↦ ⟨x, Metric.mem_closedBall_self hs.le⟩,
      isBoundedCover_range.mpr fun a x hx y hy ↦ by
        rw [one_mul]; exact (dist_triangle_max x a y).trans
          (max_le (Metric.mem_closedBall.mp hx) (dist_comm a y ▸ Metric.mem_closedBall.mp hy)),
      fun x ↦ (Set.encard_mono (b := {Metric.closedBall x s}) ?_).trans (by simp)⟩⟩
  rintro _ ⟨⟨a, rfl⟩, y, hyB, hyA⟩
  have hax : dist a x ≤ s := (dist_triangle_max a y x).trans
    (max_le (dist_comm a y ▸ Metric.mem_closedBall.mp hyA) (Metric.mem_closedBall.mp hyB))
  ext z; simp only [Metric.mem_closedBall]
  exact ⟨fun hz ↦ (dist_triangle_max z a x).trans (max_le hz hax),
    fun hz ↦ (dist_triangle_max z x a).trans (max_le hz (by rwa [dist_comm]))⟩

/-- Every ultrametric pseudometric space has `assouadNagataDim X = 0`. -/
theorem assouadNagataDim_of_isUltrametricDist [IsUltrametricDist X] : assouadNagataDim X = 0 :=
  assouadNagataDim_eq_zero_iff.mpr hasAssouadNagataDimLE_zero_of_isUltrametricDist

/-- Every ultrametric pseudometric space has `asymptoticAssouadNagataDim X = 0`. -/
theorem asymptoticAssouadNagataDim_of_isUltrametricDist [IsUltrametricDist X] :
    asymptoticAssouadNagataDim X = 0 :=
  asymptoticAssouadNagataDim_eq_zero_iff.mpr
    hasAssouadNagataDimLE_zero_of_isUltrametricDist.hasAsymptoticAssouadNagataDimLE

end Vanishing

section ZeroDimProductPermanence

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

private lemma prod_cover_of_zero_dim {r D₁ D₂ : ℝ} {n : ℕ} {𝒰 : Set (Set X)} {𝒱 : Set (Set Y)}
    (hCovX : IsCoverFamily 𝒰) (hBddX : IsBoundedCover D₁ 𝒰)
    (hMultX : HasScaleMultiplicityLE r 1 𝒰)
    (hCovY : IsCoverFamily 𝒱) (hBddY : IsBoundedCover D₂ 𝒱)
    (hMultY : HasScaleMultiplicityLE r (n + 1) 𝒱) :
    ∃ 𝒲 : Set (Set (X × Y)), IsCoverFamily 𝒲 ∧ IsBoundedCover (max D₁ D₂) 𝒲 ∧
      HasScaleMultiplicityLE r (n + 1) 𝒲 := by
  let 𝒲 : Set (Set (X × Y)) := Set.image2 (· ×ˢ ·) 𝒰 𝒱
  refine ⟨𝒲, fun ⟨x, y⟩ ↦ let ⟨U, hU, hx⟩ := hCovX x; let ⟨V, hV, hy⟩ := hCovY y
      ⟨U ×ˢ V, ⟨U, hU, V, hV, rfl⟩, hx, hy⟩,
    by rintro _ ⟨U, hU, V, hV, rfl⟩ p hp q hq; rw [Prod.dist_eq]
       exact max_le_max (hBddX U hU p.1 hp.1 q.1 hq.1) (hBddY V hV p.2 hp.2 q.2 hq.2),
    fun ⟨x, y⟩ ↦ ?_⟩
  let A : Set (Set X) := {U ∈ 𝒰 | (Metric.closedBall x r ∩ U).Nonempty}
  rcases A.eq_empty_or_nonempty with hA | ⟨U₀, hU₀⟩
  · have hemp : {W ∈ 𝒲 | (Metric.closedBall (x, y) r ∩ W).Nonempty} = ∅ := by
      ext W; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      rintro ⟨U, hU, _, _, rfl⟩ ⟨⟨u, _⟩, huvB, huU, _⟩
      rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] at huvB
      have hUA : U ∈ A := ⟨hU, u, Metric.mem_closedBall.mpr huvB.1, huU⟩
      rw [hA] at hUA; exact hUA
    rw [hemp, Set.encard_empty]; exact bot_le
  · refine (Set.encard_mono (b := (fun V ↦ U₀ ×ˢ V) ''
        {V ∈ 𝒱 | (Metric.closedBall y r ∩ V).Nonempty}) ?_).trans
      ((Set.encard_image_le _ _).trans (hMultY y))
    rintro _ ⟨⟨U, hU, V, hV, rfl⟩, ⟨u, v⟩, huvB, huU, hvV⟩
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] at huvB
    have hUeq : U = U₀ :=
      Set.encard_le_one_iff.mp (hMultX x) U U₀ ⟨hU, u, Metric.mem_closedBall.mpr huvB.1, huU⟩ hU₀
    exact ⟨V, ⟨hV, v, Metric.mem_closedBall.mpr huvB.2, hvV⟩, hUeq ▸ rfl⟩

private lemma isometry_prodMk_right (x₀ : X) : Isometry (fun y : Y ↦ (x₀, y)) :=
  Isometry.of_dist_eq fun y₁ y₂ ↦ by simp [Prod.dist_eq]

/-- **Zero-dimensional product permanence for `asdim`** (`HasAsymptoticDimLE` form). -/
theorem hasAsymptoticDimLE_prod_of_zero {n : ℕ}
    (hX : @CoarseSpace.HasAsymptoticDimLE 0 X (CoarseSpace.ofPseudoMetricSpace X))
    (hY : @CoarseSpace.HasAsymptoticDimLE n Y (CoarseSpace.ofPseudoMetricSpace Y)) :
    @CoarseSpace.HasAsymptoticDimLE n (X × Y) (CoarseSpace.ofPseudoMetricSpace (X × Y)) := by
  rw [CoarseSpace.hasAsymptoticDimLE_ofPseudoMetricSpace_iff_scaleMultiplicity] at hX hY ⊢
  intro r hr
  obtain ⟨D₁, hD₁, 𝒰, hCovX, hBddX, hMultX⟩ := hX r hr
  obtain ⟨D₂, _, 𝒱, hCovY, hBddY, hMultY⟩ := hY r hr
  obtain ⟨𝒲, hCov, hBdd, hMult⟩ := prod_cover_of_zero_dim hCovX hBddX hMultX hCovY hBddY hMultY
  exact ⟨max D₁ D₂, le_max_of_le_left hD₁, 𝒲, hCov, hBdd, hMult⟩

/-- Unconditional zero-dimensional product upper bound for `CoarseSpace.asymptoticDim`. -/
theorem asymptoticDim_prod_le_of_eq_zero
    (hX : @CoarseSpace.asymptoticDim X (CoarseSpace.ofPseudoMetricSpace X) = 0) :
    @CoarseSpace.asymptoticDim (X × Y) (CoarseSpace.ofPseudoMetricSpace (X × Y)) ≤
      @CoarseSpace.asymptoticDim Y (CoarseSpace.ofPseudoMetricSpace Y) :=
  withTop_le_of_natCast_imp
    (fun n ↦ @CoarseSpace.asymptoticDim_le_natCast_iff (X × Y)
      (CoarseSpace.ofPseudoMetricSpace (X × Y)) n)
    (fun n ↦ @CoarseSpace.asymptoticDim_le_natCast_iff Y (CoarseSpace.ofPseudoMetricSpace Y) n)
    fun _ hY ↦ hasAsymptoticDimLE_prod_of_zero
      ((@CoarseSpace.asymptoticDim_eq_zero_iff X (CoarseSpace.ofPseudoMetricSpace X)).mp hX) hY

/-- Sharp zero-dimensional product equality for `CoarseSpace.asymptoticDim` under `[Nonempty X]`. -/
theorem asymptoticDim_prod_eq_of_eq_zero [Nonempty X]
    (hX : @CoarseSpace.asymptoticDim X (CoarseSpace.ofPseudoMetricSpace X) = 0) :
    @CoarseSpace.asymptoticDim (X × Y) (CoarseSpace.ofPseudoMetricSpace (X × Y)) =
      @CoarseSpace.asymptoticDim Y (CoarseSpace.ofPseudoMetricSpace Y) := by
  refine le_antisymm (asymptoticDim_prod_le_of_eq_zero hX) ?_
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact @CoarseSpace.IsCoarseEmbedding.asymptoticDim_le Y (X × Y)
    (CoarseSpace.ofPseudoMetricSpace Y) (CoarseSpace.ofPseudoMetricSpace (X × Y))
    (fun y : Y ↦ (x₀, y)) (CoarseSpace.isCoarseEmbedding_ofPseudoMetricSpace_iff.mpr
      ⟨id, id, monotone_id, monotone_id, Filter.tendsto_id,
        fun y₁ y₂ ↦ by simp [(isometry_prodMk_right x₀).dist_eq y₁ y₂]⟩)

/-- **Zero-dimensional product permanence for `asdim_AN`** (`HasAsymptoticAssouadNagataDimLE`). -/
theorem hasAsymptoticAssouadNagataDimLE_prod_of_zero {n : ℕ}
    (hX : HasAsymptoticAssouadNagataDimLE 0 X) (hY : HasAsymptoticAssouadNagataDimLE n Y) :
    HasAsymptoticAssouadNagataDimLE n (X × Y) := by
  obtain ⟨c₁, b₁, hc₁, hb₁, hcovX⟩ := hX; obtain ⟨c₂, b₂, _, _, hcovY⟩ := hY
  refine ⟨max c₁ c₂, max b₁ b₂, lt_max_of_lt_left hc₁, le_max_of_le_left hb₁, fun s hs ↦ ?_⟩
  obtain ⟨𝒰, hCovX, hBddX, hMultX⟩ := hcovX s hs; obtain ⟨𝒱, hCovY, hBddY, hMultY⟩ := hcovY s hs
  obtain ⟨𝒲, hCov, hBdd, hMult⟩ := prod_cover_of_zero_dim hCovX hBddX hMultX hCovY hBddY hMultY
  exact ⟨𝒲, hCov, hBdd.mono_bound (max_le
    (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hs.le) (le_max_left _ _))
    (add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) hs.le) (le_max_right _ _))), hMult⟩

/-- Unconditional zero-dimensional product upper bound for `asymptoticAssouadNagataDim`. -/
theorem asymptoticAssouadNagataDim_prod_le_of_eq_zero (hX : asymptoticAssouadNagataDim X = 0) :
    asymptoticAssouadNagataDim (X × Y) ≤ asymptoticAssouadNagataDim Y :=
  withTop_le_of_natCast_imp (fun _ ↦ asymptoticAssouadNagataDim_le_natCast_iff)
    (fun _ ↦ asymptoticAssouadNagataDim_le_natCast_iff) fun _ hY ↦
    hasAsymptoticAssouadNagataDimLE_prod_of_zero (asymptoticAssouadNagataDim_eq_zero_iff.mp hX) hY

/-- Sharp zero-dimensional product equality for `asdim_AN` under `[Nonempty X]`. -/
theorem asymptoticAssouadNagataDim_prod_eq_of_eq_zero [Nonempty X]
    (hX : asymptoticAssouadNagataDim X = 0) :
    asymptoticAssouadNagataDim (X × Y) = asymptoticAssouadNagataDim Y :=
  let ⟨x₀⟩ := ‹Nonempty X›
  le_antisymm (asymptoticAssouadNagataDim_prod_le_of_eq_zero hX)
    (isometry_prodMk_right x₀).asymptoticAssouadNagataDim_le

/-- **Zero-dimensional product permanence for `dim_AN`** (`HasAssouadNagataDimLE`). -/
theorem hasAssouadNagataDimLE_prod_of_zero {n : ℕ}
    (hX : HasAssouadNagataDimLE 0 X) (hY : HasAssouadNagataDimLE n Y) :
    HasAssouadNagataDimLE n (X × Y) := by
  obtain ⟨c₁, hc₁, hcovX⟩ := hX; obtain ⟨c₂, _, hcovY⟩ := hY
  refine ⟨max c₁ c₂, lt_max_of_lt_left hc₁, fun s hs ↦ ?_⟩
  obtain ⟨𝒰, hCovX, hBddX, hMultX⟩ := hcovX s hs; obtain ⟨𝒱, hCovY, hBddY, hMultY⟩ := hcovY s hs
  obtain ⟨𝒲, hCov, hBdd, hMult⟩ := prod_cover_of_zero_dim hCovX hBddX hMultX hCovY hBddY hMultY
  exact ⟨𝒲, hCov, hBdd.mono_bound (max_le
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hs.le)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hs.le)), hMult⟩

/-- Unconditional zero-dimensional product upper bound for `assouadNagataDim`. -/
theorem assouadNagataDim_prod_le_of_eq_zero (hX : assouadNagataDim X = 0) :
    assouadNagataDim (X × Y) ≤ assouadNagataDim Y :=
  withTop_le_of_natCast_imp (fun _ ↦ assouadNagataDim_le_natCast_iff)
    (fun _ ↦ assouadNagataDim_le_natCast_iff) fun _ hY ↦
    hasAssouadNagataDimLE_prod_of_zero (assouadNagataDim_eq_zero_iff.mp hX) hY

/-- Sharp zero-dimensional product equality for `assouadNagataDim` under `[Nonempty X]`. -/
theorem assouadNagataDim_prod_eq_of_eq_zero [Nonempty X] (hX : assouadNagataDim X = 0) :
    assouadNagataDim (X × Y) = assouadNagataDim Y :=
  let ⟨x₀⟩ := ‹Nonempty X›
  le_antisymm (assouadNagataDim_prod_le_of_eq_zero hX)
    (isometry_prodMk_right x₀).assouadNagataDim_le

end ZeroDimProductPermanence

/-! ### Concrete `[Nontrivial]` Witnesses on `ℝ`, `ℤ`, and `[0, 1]` -/

section Witnesses

/-- The real line `ℝ` satisfies `HasAssouadNagataDimLE 1 ℝ` via alternating `2s`-intervals. -/
theorem hasAssouadNagataDimLE_one_real : HasAssouadNagataDimLE 1 ℝ := by
  refine hasAssouadNagataDimLE_iff_coloring.mpr ⟨2, zero_lt_two, fun s hs ↦ ?_⟩
  let r : ℝ := 2 * s; have hr : 0 < r := by positivity
  let I : Fin 2 → ℤ → Set ℝ := fun c k ↦
    Set.Ico ((2 * (k : ℝ) + (c.val : ℝ)) * r) ((2 * (k : ℝ) + (c.val : ℝ) + 1) * r)
  refine ⟨fun c ↦ Set.range (I c),
    fun c ↦ isBoundedCover_range.mpr fun k x ⟨hx₁, hx₂⟩ y ⟨hy₁, hy₂⟩ ↦ by
      rw [Real.dist_eq, abs_le]; constructor <;> nlinarith,
    fun c ↦ isScaleDisjointFamily_range_of_indexed fun k₁ k₂ hk x ⟨hx₁, hx₂⟩ y ⟨hy₁, hy₂⟩ ↦ ?_,
    fun x ↦ ?_⟩
  · rw [Real.dist_eq]
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · have hk12 : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      exact (show s < y - x by nlinarith).trans_le (by rw [abs_sub_comm]; exact le_abs_self _)
    · have hk21 : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      exact (show s < x - y by nlinarith).trans_le (le_abs_self _)
  · let m : ℤ := ⌊x / r⌋; let k : ℤ := m / 2
    have hm₁ : (m : ℝ) * r ≤ x := (le_div_iff₀ hr).mp (Int.floor_le (x / r))
    have hm₂ : x < ((m : ℝ) + 1) * r := (div_lt_iff₀ hr).mp (Int.lt_floor_add_one (x / r))
    rcases Int.emod_two_eq_zero_or_one m with hm0 | hm1
    · have hmk : (m : ℝ) = 2 * (k : ℝ) := by exact_mod_cast (by omega : m = 2 * k)
      rw [hmk] at hm₁ hm₂; refine ⟨I 0 k, mem_iUnion.mpr ⟨0, k, rfl⟩, ?_, ?_⟩ <;> simpa [I]
    · have hmk : (m : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast (by omega : m = 2 * k + 1)
      rw [hmk] at hm₁ hm₂; refine ⟨I 1 k, mem_iUnion.mpr ⟨1, k, rfl⟩, ?_, ?_⟩ <;> simpa [I]

/-- The real line `ℝ` has exact Assouad--Nagata dimension `1`. -/
@[simp] theorem assouadNagataDim_real : assouadNagataDim ℝ = 1 :=
  le_antisymm (assouadNagataDim_le_natCast_iff.mpr hasAssouadNagataDimLE_one_real)
    (CoarseSpace.asymptoticDim_ofPseudoMetricSpace_real ▸ asymptoticDim_le_assouadNagataDim ℝ)

/-- The real line `ℝ` has exact asymptotic Assouad--Nagata dimension `1`. -/
@[simp] theorem asymptoticAssouadNagataDim_real : asymptoticAssouadNagataDim ℝ = 1 :=
  le_antisymm ((asymptoticAssouadNagataDim_le_assouadNagataDim ℝ).trans_eq assouadNagataDim_real)
    (CoarseSpace.asymptoticDim_ofPseudoMetricSpace_real ▸
      asymptoticDim_le_asymptoticAssouadNagataDim ℝ)

/-- The integer lattice `ℤ` has exact asymptotic Assouad--Nagata dimension `1`. -/
@[simp] theorem asymptoticAssouadNagataDim_int : asymptoticAssouadNagataDim ℤ = 1 :=
  isQuasiIsometric_int_real.asymptoticAssouadNagataDim_eq.trans asymptoticAssouadNagataDim_real

/-- The integer lattice `ℤ` has exact Assouad--Nagata dimension `1`. -/
@[simp] theorem assouadNagataDim_int : assouadNagataDim ℤ = 1 :=
  le_antisymm ((Isometry.of_dist_eq (f := ((↑) : ℤ → ℝ)) fun m n ↦ by
      simp only [Int.dist_eq, Real.dist_eq]).assouadNagataDim_le.trans_eq assouadNagataDim_real)
    (CoarseSpace.asymptoticDim_ofPseudoMetricSpace_int ▸ asymptoticDim_le_assouadNagataDim ℤ)

/-- The compact unit interval `[0, 1]` has asymptotic Assouad--Nagata dimension `0`. -/
@[simp] theorem asymptoticAssouadNagataDim_Icc_zero_one :
    asymptoticAssouadNagataDim (Set.Icc (0 : ℝ) 1) = 0 := by
  have hBdd : BoundedSpace (Set.Icc (0 : ℝ) 1) := boundedSpace_iff.mpr ⟨1, fun a b ↦ by
    rw [Subtype.dist_eq]
    simpa only [sub_zero] using Real.dist_le_of_mem_Icc a.property b.property⟩
  exact asymptoticAssouadNagataDim_of_boundedSpace

/-- Separation witness between `dim_AN` and `asdim_AN`: `[0, 1]` fails `HasAssouadNagataDimLE 0`. -/
theorem not_hasAssouadNagataDimLE_zero_Icc_zero_one :
    ¬ HasAssouadNagataDimLE 0 (Set.Icc (0 : ℝ) 1) := by
  rintro ⟨c, hc, hcov⟩
  set s : ℝ := 1 / (2 * (c + 1)); have hs : 0 < s := by positivity
  have hcs : c * s < 1 := by
    rw [show c * s = c / (2 * (c + 1)) by dsimp only [s]; ring, div_lt_one (by positivity)]
    linarith
  obtain ⟨𝒰, hCov, hBdd, hMult⟩ := hcov s hs
  set N : ℕ := ⌈1 / s⌉₊ + 1; have hNpos : 0 < (N : ℝ) := by positivity
  have hinv_le : 1 / (N : ℝ) ≤ s := by
    have h1 := mul_le_mul_of_nonneg_left
      ((Nat.le_ceil (1 / s)).trans (by exact_mod_cast Nat.le_succ ⌈1 / s⌉₊) : 1 / s ≤ (N : ℝ)) hs.le
    rw [mul_one_div_cancel hs.ne'] at h1; exact (div_le_iff₀ hNpos).mpr (by linarith)
  let p : (k : ℕ) → k ≤ N → Set.Icc (0 : ℝ) 1 := fun k hk ↦
    ⟨(k : ℝ) / (N : ℝ), div_nonneg (Nat.cast_nonneg k) hNpos.le,
      (div_le_one hNpos).mpr (Nat.cast_le.mpr hk)⟩
  obtain ⟨U₀, hU₀, hp0⟩ := hCov (p 0 (Nat.zero_le N))
  have hmem : ∀ k (hk : k ≤ N), p k hk ∈ U₀ := fun k ↦ by
    induction k with
    | zero => intro _; exact hp0
    | succ k ih =>
      intro hk; have hk' : k ≤ N := Nat.le_of_succ_le hk
      obtain ⟨U₁, hU₁, hp1⟩ := hCov (p (k + 1) hk)
      have hdist : dist (p k hk') (p (k + 1) hk) ≤ s := by
        rw [Subtype.dist_eq, Real.dist_eq,
          show (k : ℝ) / (N : ℝ) - ((k + 1 : ℕ) : ℝ) / (N : ℝ) = -(1 / (N : ℝ)) by push_cast; ring,
          abs_neg, abs_of_pos (one_div_pos.mpr hNpos)]; exact hinv_le
      exact (Set.encard_le_one_iff.mp (hMult (p (k + 1) hk)) U₁ U₀
        ⟨hU₁, p (k + 1) hk, Metric.mem_closedBall_self hs.le, hp1⟩
        ⟨hU₀, p k hk', Metric.mem_closedBall.mpr hdist, ih hk'⟩) ▸ hp1
  have h01 : dist (p 0 (Nat.zero_le N)) (p N le_rfl) ≤ c * s :=
    hBdd U₀ hU₀ _ hp0 _ (hmem N le_rfl)
  have hdist01 : dist (p 0 (Nat.zero_le N)) (p N le_rfl) = 1 := by
    rw [Subtype.dist_eq, Real.dist_eq]; simp [p, hNpos.ne']
  linarith

/-- The compact unit interval `[0, 1]` has exact Assouad--Nagata dimension `1` (strictly larger
than its asymptotic Assouad--Nagata dimension `0`). -/
@[simp] theorem assouadNagataDim_Icc_zero_one : assouadNagataDim (Set.Icc (0 : ℝ) 1) = 1 :=
  (assouadNagataDim_eq_natCast_iff (n := 0)).mpr
    ⟨assouadNagataDim_le_natCast_iff.mp
        ((assouadNagataDim_subtype_le (Set.Icc (0 : ℝ) 1)).trans_eq assouadNagataDim_real),
      not_hasAssouadNagataDimLE_zero_Icc_zero_one⟩

/-- Negative witness for `IsAsymptoticallyLipschitz`: `x ↦ x ^ 2` on `ℝ` is not asymptotically
Lipschitz. -/
theorem not_isAsymptoticallyLipschitz_sq_real :
    ¬ IsAsymptoticallyLipschitz (fun x : ℝ ↦ x ^ 2) := by
  rintro ⟨c, b, hc, hb, h⟩
  let x : ℝ := c + b + 1; have hx : 0 < x := by linarith
  have hle := h x 0; dsimp only at hle
  rw [Real.dist_eq, Real.dist_eq, zero_pow two_ne_zero, sub_zero, sub_zero,
    abs_of_pos hx, abs_of_pos (pow_pos hx 2)] at hle
  nlinarith

end Witnesses

end Metric
