module

public import PaperLib.MeasureTheory.MeasurableSpace.CountableCocountable
public import PaperLib.MeasureTheory.MeasurableSpace.SuperlevelMeasurable

import Mathlib.Analysis.Real.Cardinality

/-!
# The Countable-Cocountable $\sigma$-Algebra on $\mathbb{R}$ and Strict Borel Separation

Building on `MeasurableSpace.countableCocountable` and superlevel measurability characterizations,
this module contrasts the countable-cocountable $\sigma$-algebra
$\bm{\Sigma}_{\mathrm{cc}}(\mathbb{R})$ on the real line with the Borel $\sigma$-algebra `borel ℝ`:
- For every $a \in \mathbb{R}$, all four half-infinite rays $[a, +\infty)$, $(-\infty, a)$,
  $(a, +\infty)$, and $(-\infty, a]$ in $\mathbb{R}$ are uncountable (`Real.not_countable_Ici`,
  `Real.not_countable_Iio`, `Real.not_countable_Ioi`, `Real.not_countable_Iic`).
- On $\mathbb{R}$, both the rational subset `Set.range ((↑) : ℚ → ℝ)` and its irrational complement
  `(Set.range ((↑) : ℚ → ℝ))ᶜ` belong to $\bm{\Sigma}_{\mathrm{cc}}(\mathbb{R})$, whereas none of
  the four half-infinite rays belongs to $\bm{\Sigma}_{\mathrm{cc}}(\mathbb{R})$, and each bounded
  interval $(a, b)$, $[a, b]$, $[a, b)$, or $(a, b]$ belongs to
  $\bm{\Sigma}_{\mathrm{cc}}(\mathbb{R})$ if and only if it is degenerate ($b \le a$).
- Consequently, $\bm{\Sigma}_{\mathrm{cc}}(\mathbb{R})$ is strictly coarser than `borel ℝ` and is
  neither countably generated nor countably separated; Dirichlet-type indicators supported on the
  rationals are measurable on $(\mathbb{R}, \bm{\Sigma}_{\mathrm{cc}}(\mathbb{R}))$, whereas neither
  the identity to $(\mathbb{R}, \mathcal{B}(\mathbb{R}))$ nor `ENNReal.ofReal` is measurable.

## Main declarations

- `Real.not_countable_Ici`, `Real.not_countable_Iio`, `Real.not_countable_Ioi`,
  `Real.not_countable_Iic`: uncountability of all four half-infinite rays in $\mathbb{R}$.
- `MeasurableSpace.measurableSet_countableCocountable_range_ratCast`,
  `MeasurableSpace.measurableSet_countableCocountable_compl_range_ratCast`: measurability of the
  rational reals and their irrational complement in $\bm{\Sigma}_{\mathrm{cc}}(\mathbb{R})$.
- `MeasurableSpace.not_measurableSet_countableCocountable_Ici`,
  `MeasurableSpace.not_measurableSet_countableCocountable_Iio`,
  `MeasurableSpace.not_measurableSet_countableCocountable_Ioi`,
  `MeasurableSpace.not_measurableSet_countableCocountable_Iic`: non-measurability of half-infinite
  rays in $\bm{\Sigma}_{\mathrm{cc}}(\mathbb{R})$.
- `MeasurableSpace.measurableSet_countableCocountable_Ioo_iff`,
  `MeasurableSpace.not_measurableSet_countableCocountable_Ioo`,
  `MeasurableSpace.measurableSet_countableCocountable_Icc_iff`,
  `MeasurableSpace.not_measurableSet_countableCocountable_Icc`,
  `MeasurableSpace.measurableSet_countableCocountable_Ico_iff`,
  `MeasurableSpace.not_measurableSet_countableCocountable_Ico`,
  `MeasurableSpace.measurableSet_countableCocountable_Ioc_iff`,
  `MeasurableSpace.not_measurableSet_countableCocountable_Ioc`: sharp degeneracy characterizations
  and non-measurability of non-degenerate bounded intervals in
  $\bm{\Sigma}_{\mathrm{cc}}(\mathbb{R})$.
- `MeasurableSpace.countableCocountable_real_lt_borel`,
  `MeasurableSpace.not_countablyGenerated_countableCocountable_real`,
  `MeasurableSpace.not_countablySeparated_countableCocountable_real`,
  `MeasurableSpace.measurable_indicator_ratCast_countableCocountable`,
  `MeasurableSpace.not_measurable_id_countableCocountable_borel_real`,
  `MeasurableSpace.not_measurable_ofReal_countableCocountable_real`: strict Borel inclusion, failure
  of countable generation and countable separation on $\mathbb{R}$, and positive and negative
  function measurability witnesses.

## References

* S. S. Sangodele, M. E. Egwe, *Haar Measure on Fuzzy Lie Group*, arXiv:2607.11927 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set
open scoped MeasureTheory

namespace Real

/-- For every $a \in \mathbb{R}$, the closed upper ray $[a, +\infty)$ (`Set.Ici a`) is
uncountable. -/
@[simp]
theorem not_countable_Ici (a : ℝ) : ¬ (Set.Ici a).Countable := by
  rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Ici_real, not_le]
  exact Cardinal.aleph0_lt_continuum

/-- For every $a \in \mathbb{R}$, the open lower ray $(-\infty, a)$ (`Set.Iio a`) is
uncountable. -/
@[simp]
theorem not_countable_Iio (a : ℝ) : ¬ (Set.Iio a).Countable := by
  rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Iio_real, not_le]
  exact Cardinal.aleph0_lt_continuum

/-- For every $a \in \mathbb{R}$, the open upper ray $(a, +\infty)$ (`Set.Ioi a`) is
uncountable. -/
@[simp]
theorem not_countable_Ioi (a : ℝ) : ¬ (Set.Ioi a).Countable := by
  rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Ioi_real, not_le]
  exact Cardinal.aleph0_lt_continuum

/-- For every $a \in \mathbb{R}$, the closed lower ray $(-\infty, a]$ (`Set.Iic a`) is
uncountable. -/
@[simp]
theorem not_countable_Iic (a : ℝ) : ¬ (Set.Iic a).Countable := by
  rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Iic_real, not_le]
  exact Cardinal.aleph0_lt_continuum

end Real

namespace MeasurableSpace

/-- The rational subset `Set.range ((↑) : ℚ → ℝ)` of $\mathbb{R}$ is measurable in
`MeasurableSpace.countableCocountable ℝ`. -/
theorem measurableSet_countableCocountable_range_ratCast :
    MeasurableSet[countableCocountable ℝ] (Set.range ((↑) : ℚ → ℝ)) :=
  measurableSet_countableCocountable_range ((↑) : ℚ → ℝ)

/-- The irrational subset `(Set.range ((↑) : ℚ → ℝ))ᶜ` of $\mathbb{R}$ is measurable in
`MeasurableSpace.countableCocountable ℝ`. -/
theorem measurableSet_countableCocountable_compl_range_ratCast :
    MeasurableSet[countableCocountable ℝ] (Set.range ((↑) : ℚ → ℝ))ᶜ :=
  measurableSet_countableCocountable_compl_range ((↑) : ℚ → ℝ)

/-- For every $a \in \mathbb{R}$, the closed upper ray $[a, +\infty)$ is not measurable in
`MeasurableSpace.countableCocountable ℝ`. -/
theorem not_measurableSet_countableCocountable_Ici (a : ℝ) :
    ¬ MeasurableSet[countableCocountable ℝ] (Set.Ici a) := by
  rw [not_measurableSet_countableCocountable_iff, compl_Ici]
  exact ⟨Real.not_countable_Ici a, Real.not_countable_Iio a⟩

/-- For every $a \in \mathbb{R}$, the open lower ray $(-\infty, a)$ is not measurable in
`MeasurableSpace.countableCocountable ℝ`. -/
theorem not_measurableSet_countableCocountable_Iio (a : ℝ) :
    ¬ MeasurableSet[countableCocountable ℝ] (Set.Iio a) := by
  rw [not_measurableSet_countableCocountable_iff, compl_Iio]
  exact ⟨Real.not_countable_Iio a, Real.not_countable_Ici a⟩

/-- For every $a \in \mathbb{R}$, the open upper ray $(a, +\infty)$ is not measurable in
`MeasurableSpace.countableCocountable ℝ`. -/
theorem not_measurableSet_countableCocountable_Ioi (a : ℝ) :
    ¬ MeasurableSet[countableCocountable ℝ] (Set.Ioi a) := by
  rw [not_measurableSet_countableCocountable_iff, compl_Ioi]
  exact ⟨Real.not_countable_Ioi a, Real.not_countable_Iic a⟩

/-- For every $a \in \mathbb{R}$, the closed lower ray $(-\infty, a]$ is not measurable in
`MeasurableSpace.countableCocountable ℝ`. -/
theorem not_measurableSet_countableCocountable_Iic (a : ℝ) :
    ¬ MeasurableSet[countableCocountable ℝ] (Set.Iic a) := by
  rw [not_measurableSet_countableCocountable_iff, compl_Iic]
  exact ⟨Real.not_countable_Iic a, Real.not_countable_Ioi a⟩

/-- Any subset of $\mathbb{R}$ bounded above by $b$ has uncountable complement (since $(b, +\infty)$
lies in its complement), so it is measurable in `MeasurableSpace.countableCocountable ℝ` if and only
if it is countable. -/
private lemma measurableSet_countableCocountable_iff_countable_of_subset_Iic
    {s : Set ℝ} {b : ℝ} (hs : s ⊆ Iic b) :
    MeasurableSet[countableCocountable ℝ] s ↔ s.Countable := by
  rw [measurableSet_countableCocountable_iff]
  refine or_iff_left fun hc ↦ Real.not_countable_Ioi b ?_
  rw [← compl_Iic]
  exact hc.mono (compl_subset_compl.mpr hs)

/-- For any $a, b \in \mathbb{R}$, the open interval $(a, b)$ is measurable in
`MeasurableSpace.countableCocountable ℝ` if and only if $b \le a$ (so $(a, b) = \emptyset$). -/
theorem measurableSet_countableCocountable_Ioo_iff {a b : ℝ} :
    MeasurableSet[countableCocountable ℝ] (Set.Ioo a b) ↔ b ≤ a :=
  (measurableSet_countableCocountable_iff_countable_of_subset_Iic
    (Ioo_subset_Icc_self.trans Icc_subset_Iic_self)).trans Cardinal.Real.Ioo_countable_iff

/-- For any $a < b$ in $\mathbb{R}$, the open interval $(a, b)$ is not measurable in
`MeasurableSpace.countableCocountable ℝ`. -/
theorem not_measurableSet_countableCocountable_Ioo {a b : ℝ} (h : a < b) :
    ¬ MeasurableSet[countableCocountable ℝ] (Set.Ioo a b) :=
  measurableSet_countableCocountable_Ioo_iff.not.mpr h.not_ge

/-- For any $a, b \in \mathbb{R}$, the closed interval $[a, b]$ is measurable in
`MeasurableSpace.countableCocountable ℝ` if and only if $b \le a$ (so $[a, b]$ is empty or a
singleton). -/
theorem measurableSet_countableCocountable_Icc_iff {a b : ℝ} :
    MeasurableSet[countableCocountable ℝ] (Set.Icc a b) ↔ b ≤ a :=
  (measurableSet_countableCocountable_iff_countable_of_subset_Iic
    Icc_subset_Iic_self).trans Cardinal.Real.Icc_countable_iff

/-- For any $a < b$ in $\mathbb{R}$, the closed interval $[a, b]$ is not measurable in
`MeasurableSpace.countableCocountable ℝ`. -/
theorem not_measurableSet_countableCocountable_Icc {a b : ℝ} (h : a < b) :
    ¬ MeasurableSet[countableCocountable ℝ] (Set.Icc a b) :=
  measurableSet_countableCocountable_Icc_iff.not.mpr h.not_ge

/-- For any $a, b \in \mathbb{R}$, the half-open interval $[a, b)$ is measurable in
`MeasurableSpace.countableCocountable ℝ` if and only if $b \le a$ (so $[a, b) = \emptyset$). -/
theorem measurableSet_countableCocountable_Ico_iff {a b : ℝ} :
    MeasurableSet[countableCocountable ℝ] (Set.Ico a b) ↔ b ≤ a :=
  (measurableSet_countableCocountable_iff_countable_of_subset_Iic
    (Ico_subset_Icc_self.trans Icc_subset_Iic_self)).trans Cardinal.Real.Ico_countable_iff

/-- For any $a < b$ in $\mathbb{R}$, the half-open interval $[a, b)$ is not measurable in
`MeasurableSpace.countableCocountable ℝ`. -/
theorem not_measurableSet_countableCocountable_Ico {a b : ℝ} (h : a < b) :
    ¬ MeasurableSet[countableCocountable ℝ] (Set.Ico a b) :=
  measurableSet_countableCocountable_Ico_iff.not.mpr h.not_ge

/-- For any $a, b \in \mathbb{R}$, the half-open interval $(a, b]$ is measurable in
`MeasurableSpace.countableCocountable ℝ` if and only if $b \le a$ (so $(a, b] = \emptyset$). -/
theorem measurableSet_countableCocountable_Ioc_iff {a b : ℝ} :
    MeasurableSet[countableCocountable ℝ] (Set.Ioc a b) ↔ b ≤ a :=
  (measurableSet_countableCocountable_iff_countable_of_subset_Iic
    Ioc_subset_Iic_self).trans Cardinal.Real.Ioc_countable_iff

/-- For any $a < b$ in $\mathbb{R}$, the half-open interval $(a, b]$ is not measurable in
`MeasurableSpace.countableCocountable ℝ`. -/
theorem not_measurableSet_countableCocountable_Ioc {a b : ℝ} (h : a < b) :
    ¬ MeasurableSet[countableCocountable ℝ] (Set.Ioc a b) :=
  measurableSet_countableCocountable_Ioc_iff.not.mpr h.not_ge

/-- On $\mathbb{R}$, the countable-cocountable $\sigma$-algebra is strictly coarser than the Borel
$\sigma$-algebra `borel ℝ`. -/
theorem countableCocountable_real_lt_borel :
    countableCocountable ℝ < borel ℝ := by
  refine lt_of_le_of_ne (countableCocountable_le_borel ℝ) fun heq ↦ ?_
  have hborel : MeasurableSet[borel ℝ] (Ici (0 : ℝ)) := by
    rw [← BorelSpace.measurable_eq (α := ℝ)]
    exact measurableSet_Ici
  exact not_measurableSet_countableCocountable_Ici 0 (heq ▸ hborel)

/-- The countable-cocountable measurable space on $\mathbb{R}$ is not countably generated. -/
theorem not_countablyGenerated_countableCocountable_real :
    ¬ @CountablyGenerated ℝ (countableCocountable ℝ) :=
  countablyGenerated_countableCocountable_iff.not.mpr not_countable

/-- The countable-cocountable measurable space on $\mathbb{R}$ is not countably separated. -/
theorem not_countablySeparated_countableCocountable_real :
    ¬ @CountablySeparated ℝ (countableCocountable ℝ) :=
  countablySeparated_countableCocountable_iff.not.mpr not_countable

/-- For any measurable space $\alpha$ with zero and any value $c \in \alpha$, the Dirichlet-type
indicator function taking value $c$ on the rational reals and $0$ on the irrationals is measurable
from `MeasurableSpace.countableCocountable ℝ` to $\alpha$. -/
theorem measurable_indicator_ratCast_countableCocountable
    {α : Type*} [Zero α] [MeasurableSpace α] (c : α) :
    @Measurable ℝ α (countableCocountable ℝ) _
      (Set.indicator (Set.range ((↑) : ℚ → ℝ)) fun _ ↦ c) := by
  let : MeasurableSpace ℝ := countableCocountable ℝ
  exact measurable_const.indicator measurableSet_countableCocountable_range_ratCast

/-- The identity map on $\mathbb{R}$ is not measurable from
`MeasurableSpace.countableCocountable ℝ` to `borel ℝ`. -/
theorem not_measurable_id_countableCocountable_borel_real :
    ¬ @Measurable ℝ ℝ (countableCocountable ℝ) (borel ℝ) id :=
  fun h ↦ countableCocountable_real_lt_borel.not_ge fun _ hs ↦ h hs

/-- The truncation cast `ENNReal.ofReal : ℝ → ENNReal` is not measurable when $\mathbb{R}$ is
equipped with `MeasurableSpace.countableCocountable ℝ` and `ENNReal` carries its Borel
$\sigma$-algebra, since the strict superlevel set above $0$ is $(0, +\infty)$. -/
theorem not_measurable_ofReal_countableCocountable_real :
    ¬ @Measurable ℝ ENNReal (countableCocountable ℝ) inferInstance ENNReal.ofReal := by
  let : MeasurableSpace ℝ := countableCocountable ℝ
  rw [ENNReal.measurable_iff_measurableSet_gt]
  intro h
  have h0 : {x : ℝ | 0 < ENNReal.ofReal x} = Ioi 0 := by
    ext x
    simp
  exact not_measurableSet_countableCocountable_Ioi 0 (h0 ▸ h 0)

end MeasurableSpace
