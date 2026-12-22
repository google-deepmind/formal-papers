module

public import PaperLib.Analysis.PotentialTheory.BalayageSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Lattice

import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.NNReal
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Balayage Measures and Harmonicity on Balayage Spaces

Existence, uniqueness, superharmonic domination, and exterior concentration of Bliedtner–Hansen
balayage measures, together with harmonicity on open subsets, following Bliedtner and Hansen
(*Potential Theory — An Analytic and Probabilistic Approach to Balayage*, Springer, 1986, Ch. II,
§5) and Hansen (*Rev. Roumaine Math. Pures Appl.* **66**, 2021, 179–189).

## Main declarations

* `PaperLib.MeasureTheory.continuousPotentialDiffs`,
  `PaperLib.MeasureTheory.continuousPotentialDiffSubmodule`,
  `PaperLib.MeasureTheory.exists_continuousPotential_pos_lower_bound_of_isCompact`,
  `PaperLib.MeasureTheory.closure_restrict_continuousPotentialDiffs_eq_top`.
* `PaperLib.MeasureTheory.balayageMeasure`, `PaperLib.MeasureTheory.instRegular_balayageMeasure`,
  `PaperLib.MeasureTheory.lintegral_balayageMeasure_eq_reduite`,
  `PaperLib.MeasureTheory.eq_balayageMeasure_of_forall_continuousPotentials`,
  `PaperLib.MeasureTheory.lintegral_balayageMeasure_le_reduite`,
  `PaperLib.MeasureTheory.balayageMeasure_compl_apply_eq_zero`.
* `PaperLib.MeasureTheory.IsBalayageHarmonicOn`, `PaperLib.MeasureTheory.isBalayageHarmonicOn_zero`,
  `PaperLib.MeasureTheory.IsBalayageHarmonicOn.add`,
  `PaperLib.MeasureTheory.IsBalayageHarmonicOn.smul`,
  `PaperLib.MeasureTheory.IsBalayageHarmonicOn.mono`.

## References

* Wolfhard Hansen, *Compactness of integral operators and uniform integrability on measure
  spaces*, arXiv:2201.09080 (2022) (source licensed under CC BY 4.0).
-/

open Filter Function MeasureTheory Set TopologicalSpace CompactlySupportedContinuousMap
open scoped ENNReal NNReal Topology CompactlySupported

namespace PaperLib.MeasureTheory

public section
/-! ### Vector-Lattice Structure and Compact Uniform Density of $\mathcal{P}(X) - \mathcal{P}(X)$ -/
section AdaptedDensity

private lemma toReal_inf_of_ne_top {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    (a ⊓ b).toReal = min a.toReal b.toReal := by
  rcases le_total a b with h | h
  · rw [inf_eq_left.mpr h, min_eq_left ((ENNReal.toReal_le_toReal ha hb).mpr h)]
  · rw [inf_eq_right.mpr h, min_eq_right ((ENNReal.toReal_le_toReal hb ha).mpr h)]

private lemma abs_clamp_sub_le {a b c : ℝ} (hc0 : 0 ≤ c) (hcb : c ≤ b) :
    |min (max a 0) b - c| ≤ |a - c| := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hmax : c - |a - c| ≤ max a 0 := by
      rcases le_or_gt 0 a with h | h
      · rw [max_eq_left h]; linarith [neg_abs_le (a - c)]
      · rw [max_eq_right h.le]; linarith [h, neg_le_abs (a - c)]
    linarith [le_min hmax (by linarith [abs_nonneg (a - c)] : c - |a - c| ≤ b)]
  · have hmax : max a 0 ≤ c + |a - c| :=
      max_le (by linarith [le_abs_self (a - c)]) (by linarith [abs_nonneg (a - c)])
    linarith [(min_le_left (max a 0) b).trans hmax]
variable {X : Type*} [TopologicalSpace X]
private lemma continuous_toReal_of_lt_top {u : X → ℝ≥0∞} (hu : Continuous u)
    (hfin : ∀ x, u x < ⊤) : Continuous fun x ↦ (u x).toReal :=
  ENNReal.continuousOn_toReal.comp_continuous hu fun x ↦ (hfin x).ne

private lemma coneDiff_add {C : Set (X → ℝ≥0∞)} (hadd : ∀ {u v}, u ∈ C → v ∈ C → u + v ∈ C)
    (hfin : ∀ {u}, u ∈ C → ∀ x, u x < ⊤) {f g : C(X, ℝ)}
    (hf : ∃ u₁ ∈ C, ∃ u₂ ∈ C, ∀ x, f x = (u₁ x).toReal - (u₂ x).toReal)
    (hg : ∃ v₁ ∈ C, ∃ v₂ ∈ C, ∀ x, g x = (v₁ x).toReal - (v₂ x).toReal) :
    ∃ w₁ ∈ C, ∃ w₂ ∈ C, ∀ x, (f + g) x = (w₁ x).toReal - (w₂ x).toReal := by
  rcases hf with ⟨u₁, hu₁, u₂, hu₂, hf_eq⟩; rcases hg with ⟨v₁, hv₁, v₂, hv₂, hg_eq⟩
  refine ⟨u₁ + v₁, hadd hu₁ hv₁, u₂ + v₂, hadd hu₂ hv₂, fun x ↦ ?_⟩
  simp only [_root_.add_apply, hf_eq x, hg_eq x, Pi.add_apply,
    ENNReal.toReal_add (hfin hu₁ x).ne (hfin hv₁ x).ne,
    ENNReal.toReal_add (hfin hu₂ x).ne (hfin hv₂ x).ne]; ring

private lemma coneDiff_smul {C : Set (X → ℝ≥0∞)} (hsmul : ∀ (c : ℝ≥0) {u}, u ∈ C → c • u ∈ C)
    (c : ℝ) {f : C(X, ℝ)} (hf : ∃ u₁ ∈ C, ∃ u₂ ∈ C, ∀ x, f x = (u₁ x).toReal - (u₂ x).toReal) :
    ∃ w₁ ∈ C, ∃ w₂ ∈ C, ∀ x, (c • f) x = (w₁ x).toReal - (w₂ x).toReal := by
  have hnn : ∀ {d : ℝ} (_ : 0 ≤ d) {u₁ u₂ : X → ℝ≥0∞} (_hu₁ : u₁ ∈ C) (_hu₂ : u₂ ∈ C)
      {g : C(X, ℝ)}, (∀ x, g x = (u₁ x).toReal - (u₂ x).toReal) →
      ∃ w₁ ∈ C, ∃ w₂ ∈ C, ∀ x, (d • g) x = (w₁ x).toReal - (w₂ x).toReal := by
    intro d hd u₁ u₂ hu₁ hu₂ g hg; let d₀ : ℝ≥0 := ⟨d, hd⟩
    refine ⟨d₀ • u₁, hsmul d₀ hu₁, d₀ • u₂, hsmul d₀ hu₂, fun x ↦ ?_⟩
    simp only [_root_.smul_apply, smul_eq_mul, hg x, Pi.smul_apply, ENNReal.smul_def,
      ENNReal.toReal_mul, ENNReal.coe_toReal]
    change d * ((u₁ x).toReal - (u₂ x).toReal) = d * (u₁ x).toReal - d * (u₂ x).toReal; ring
  rcases hf with ⟨u₁, hu₁, u₂, hu₂, hf_eq⟩; rcases le_or_gt 0 c with hc | hc
  · exact hnn hc hu₁ hu₂ hf_eq
  · simpa [neg_smul, smul_neg] using hnn (neg_nonneg.mpr hc.le) hu₂ hu₁ (g := -f)
      fun x ↦ by simp [hf_eq x, neg_sub]

/-- For every continuous real potential $p$, $x \mapsto p(x).\mathrm{toReal}$ is continuous. -/
theorem IsContinuousPotential.continuous_toReal {W : Set (X → ℝ≥0∞)} {p : X → ℝ≥0∞}
    (hp : IsContinuousPotential W p) : Continuous fun x ↦ (p x).toReal :=
  continuous_toReal_of_lt_top hp.continuous hp.lt_top

/-- The set $\mathcal{P}(X) - \mathcal{P}(X) \subseteq \mathcal{C}(X, \mathbb{R})$ of continuous
real-valued differences of continuous real potentials associated with $W$. -/
@[expose] def continuousPotentialDiffs (W : Set (X → ℝ≥0∞)) : Set C(X, ℝ) :=
  {f : C(X, ℝ) | ∃ p₁ ∈ continuousPotentials W, ∃ p₂ ∈ continuousPotentials W,
    ∀ x, f x = (p₁ x).toReal - (p₂ x).toReal}

/-- Unfolding identity for `continuousPotentialDiffs`. -/
lemma continuousPotentialDiffs_def (W : Set (X → ℝ≥0∞)) :
    continuousPotentialDiffs W = {f : C(X, ℝ) | ∃ p₁ ∈ continuousPotentials W,
      ∃ p₂ ∈ continuousPotentials W, ∀ x, f x = (p₁ x).toReal - (p₂ x).toReal} := rfl

@[grind =] lemma mem_continuousPotentialDiffs_iff {W : Set (X → ℝ≥0∞)} {f : C(X, ℝ)} :
    f ∈ continuousPotentialDiffs W ↔ ∃ p₁ ∈ continuousPotentials W,
      ∃ p₂ ∈ continuousPotentials W, ∀ x, f x = (p₁ x).toReal - (p₂ x).toReal := Iff.rfl

/-- `continuousPotentialDiffs W` is closed under negation. -/
theorem neg_mem_continuousPotentialDiffs {W : Set (X → ℝ≥0∞)} {f : C(X, ℝ)}
    (hf : f ∈ continuousPotentialDiffs W) : -f ∈ continuousPotentialDiffs W := by
  rcases hf with ⟨p₁, hp₁, p₂, hp₂, hf_eq⟩
  exact ⟨p₂, hp₂, p₁, hp₁, fun x ↦ by simp [hf_eq x, neg_sub]⟩
section BalayageSpaceLinear
variable {W : Set (X → ℝ≥0∞)} [IsBalayageSpace X W]
/-- The zero continuous map belongs to `continuousPotentialDiffs W` in a balayage space. -/
theorem zero_mem_continuousPotentialDiffs : (0 : C(X, ℝ)) ∈ continuousPotentialDiffs W :=
  ⟨0, zero_mem_continuousPotentials, 0, zero_mem_continuousPotentials, fun _ ↦ by simp⟩

/-- `continuousPotentialDiffs W` is closed under pointwise addition in a balayage space. -/
theorem add_mem_continuousPotentialDiffs {f g : C(X, ℝ)} (hf : f ∈ continuousPotentialDiffs W)
    (hg : g ∈ continuousPotentialDiffs W) : f + g ∈ continuousPotentialDiffs W :=
  coneDiff_add add_mem_continuousPotentials (fun hp ↦ hp.lt_top) hf hg

/-- `continuousPotentialDiffs W` is closed under subtraction in a balayage space. -/
theorem sub_mem_continuousPotentialDiffs {f g : C(X, ℝ)} (hf : f ∈ continuousPotentialDiffs W)
    (hg : g ∈ continuousPotentialDiffs W) : f - g ∈ continuousPotentialDiffs W :=
  sub_eq_add_neg f g ▸ add_mem_continuousPotentialDiffs hf (neg_mem_continuousPotentialDiffs hg)

/-- `continuousPotentialDiffs W` is closed under real scalar multiplication in a balayage space. -/
theorem smul_mem_continuousPotentialDiffs (c : ℝ) {f : C(X, ℝ)}
    (hf : f ∈ continuousPotentialDiffs W) : c • f ∈ continuousPotentialDiffs W :=
  coneDiff_smul smul_mem_continuousPotentials c hf
end BalayageSpaceLinear
/-- The real linear subspace $\mathcal{P}(X) - \mathcal{P}(X) \le \mathcal{C}(X, \mathbb{R})$ of
differences of continuous real potentials in a balayage space. -/
@[expose] def continuousPotentialDiffSubmodule (W : Set (X → ℝ≥0∞)) [IsBalayageSpace X W] :
    Submodule ℝ C(X, ℝ) where
  carrier := continuousPotentialDiffs W
  zero_mem' := zero_mem_continuousPotentialDiffs
  add_mem' := add_mem_continuousPotentialDiffs
  smul_mem' := smul_mem_continuousPotentialDiffs

/-- Unfolding identity for `continuousPotentialDiffSubmodule`. -/
lemma continuousPotentialDiffSubmodule_def (W : Set (X → ℝ≥0∞)) [IsBalayageSpace X W] :
    (continuousPotentialDiffSubmodule W : Set C(X, ℝ)) = continuousPotentialDiffs W := rfl

@[simp, grind =] lemma mem_continuousPotentialDiffSubmodule_iff {W : Set (X → ℝ≥0∞)}
    [IsBalayageSpace X W] {f : C(X, ℝ)} :
    f ∈ continuousPotentialDiffSubmodule W ↔ f ∈ continuousPotentialDiffs W := Iff.rfl

@[simp] lemma coe_continuousPotentialDiffSubmodule (W : Set (X → ℝ≥0∞)) [IsBalayageSpace X W] :
    (continuousPotentialDiffSubmodule W : Set C(X, ℝ)) = continuousPotentialDiffs W := rfl
section BalayageSpaceDensity
variable {W : Set (X → ℝ≥0∞)} [IsBalayageSpace X W]
/-- `continuousPotentialDiffs W` is closed under binary pointwise minima $f \sqcap g$. -/
theorem inf_mem_continuousPotentialDiffs {f g : C(X, ℝ)} (hf : f ∈ continuousPotentialDiffs W)
    (hg : g ∈ continuousPotentialDiffs W) : f ⊓ g ∈ continuousPotentialDiffs W := by
  rcases hf with ⟨p₁, hp₁, p₂, hp₂, hf_eq⟩; rcases hg with ⟨r₁, hr₁, r₂, hr₂, hg_eq⟩
  have hp₁r₂ := add_mem_continuousPotentials hp₁ hr₂
  have hr₁p₂ := add_mem_continuousPotentials hr₁ hp₂
  refine ⟨(p₁ + r₂) ⊓ (r₁ + p₂), inf_mem_continuousPotentials hp₁r₂ hr₁p₂,
    p₂ + r₂, add_mem_continuousPotentials hp₂ hr₂, fun x ↦ ?_⟩
  change min (f x) (g x) = (((p₁ + r₂) ⊓ (r₁ + p₂)) x).toReal - ((p₂ + r₂) x).toReal
  rw [hf_eq x, hg_eq x, Pi.inf_apply, toReal_inf_of_ne_top (hp₁r₂.ne_top x) (hr₁p₂.ne_top x),
    Pi.add_apply, Pi.add_apply, Pi.add_apply, ENNReal.toReal_add (hp₁.ne_top x) (hr₂.ne_top x),
    ENNReal.toReal_add (hr₁.ne_top x) (hp₂.ne_top x),
    ENNReal.toReal_add (hp₂.ne_top x) (hr₂.ne_top x)]
  rcases le_total ((p₁ x).toReal - (p₂ x).toReal) ((r₁ x).toReal - (r₂ x).toReal) with h | h
  · rw [min_eq_left h, min_eq_left (by linarith)]; ring
  · rw [min_eq_right h, min_eq_right (by linarith)]; ring

/-- `continuousPotentialDiffs W` is closed under binary pointwise maxima $f \sqcup g$. -/
theorem sup_mem_continuousPotentialDiffs {f g : C(X, ℝ)} (hf : f ∈ continuousPotentialDiffs W)
    (hg : g ∈ continuousPotentialDiffs W) : f ⊔ g ∈ continuousPotentialDiffs W := by
  have heq : f ⊔ g = -((-f) ⊓ (-g)) := by
    ext x; change max (f x) (g x) = -min (-f x) (-g x)
    rcases le_total (f x) (g x) with h | h <;> simp [h]
  exact heq ▸ neg_mem_continuousPotentialDiffs
    (inf_mem_continuousPotentialDiffs (neg_mem_continuousPotentialDiffs hf)
      (neg_mem_continuousPotentialDiffs hg))

/-- `continuousPotentialDiffs W` is closed under pointwise absolute value $|f|$. -/
theorem abs_mem_continuousPotentialDiffs {f : C(X, ℝ)} (hf : f ∈ continuousPotentialDiffs W) :
    |f| ∈ continuousPotentialDiffs W := (show |f| = f ⊔ -f by ext x; exact abs_eq_max_neg) ▸
  sup_mem_continuousPotentialDiffs hf (neg_mem_continuousPotentialDiffs hf)

private lemma finset_sum_mem_continuousPotentials {ι : Type*} (s : Finset ι)
    {p : ι → X → ℝ≥0∞} (hp : ∀ i ∈ s, p i ∈ continuousPotentials W) :
    (∑ i ∈ s, p i) ∈ continuousPotentials W := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_continuousPotentials (X := X) (W := W)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact add_mem_continuousPotentials (hp i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hp j (Finset.mem_insert_of_mem hj))

/-- For every compact subset $K \subseteq X$ of a balayage space, there exist $p \in \mathcal{P}(X)$
and a constant $c > 0$ such that $c \le p(z)$ for all $z \in K$. -/
theorem exists_continuousPotential_pos_lower_bound_of_isCompact {K : Set X} (hK : IsCompact K) :
    ∃ p ∈ continuousPotentials W, ∃ c : ℝ≥0, 0 < c ∧ ∀ z ∈ K, (c : ℝ≥0∞) ≤ p z := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, zero_mem_continuousPotentials, 1, zero_lt_one, fun _ hz ↦ hz.elim⟩
  · choose p hp_mem hp_pos using
      fun z : X ↦ IsBalayageSpace.exists_pos_continuousPotential (W := W) z
    obtain ⟨t, htcov⟩ := hK.elim_finite_subcover (fun z : X ↦ {w : X | 0 < p z w})
      (fun z ↦ isOpen_lt continuous_const (hp_mem z).continuous)
      fun z _ ↦ mem_iUnion.mpr ⟨z, hp_pos z⟩
    let pK : X → ℝ≥0∞ := ∑ z ∈ t, p z
    have hpK := finset_sum_mem_continuousPotentials t fun z _ ↦ hp_mem z
    obtain ⟨w₀, hw₀K, hw₀_min⟩ := hK.exists_isMinOn hKne hpK.continuous_toReal.continuousOn
    let c : ℝ≥0 := (pK w₀).toNNReal
    have hc_coe : (c : ℝ≥0∞) = pK w₀ := ENNReal.coe_toNNReal (hpK.ne_top w₀)
    have hpK_pos : 0 < pK w₀ := by
      obtain ⟨z, hzt, hwz⟩ := mem_iUnion₂.mp (htcov hw₀K)
      exact hwz.trans_le (by simpa [pK] using
        (Finset.single_le_sum (f := fun y ↦ p y w₀) (fun _ _ ↦ zero_le) hzt))
    exact ⟨pK, hpK, c, ENNReal.coe_pos.mp (hc_coe.symm ▸ hpK_pos), fun w hwK ↦
      hc_coe ▸ (ENNReal.toReal_le_toReal (hpK.ne_top w₀) (hpK.ne_top w)).mp (hw₀_min hwK)⟩

/-- For every compact subset $K \subseteq X$ of a balayage space, some $p \in \mathcal{P}(X)$
satisfies $\inf_{z \in K} p(z) > 0$. -/
theorem exists_continuousPotential_biInf_pos_of_isCompact {K : Set X} (hK : IsCompact K) :
    ∃ p ∈ continuousPotentials W, 0 < ⨅ z ∈ K, p z := by
  obtain ⟨p, hp, c, hc_pos, hc_le⟩ :=
    exists_continuousPotential_pos_lower_bound_of_isCompact (W := W) hK
  exact ⟨p, hp, lt_of_lt_of_le (ENNReal.coe_pos.mpr hc_pos) (le_iInf₂ hc_le)⟩

/-- In a balayage space, `continuousPotentialDiffs W` separates points strongly on $X$. -/
theorem separatesPointsStrongly_continuousPotentialDiffs :
    (continuousPotentialDiffs W).SeparatesPointsStrongly := by
  intro v x y
  have hmem : ∀ {p}, (hp : p ∈ continuousPotentials W) →
      (⟨fun z ↦ (p z).toReal, hp.continuous_toReal⟩ : C(X, ℝ)) ∈ continuousPotentialDiffs W :=
    fun {p} hp ↦ ⟨p, hp, 0, zero_mem_continuousPotentials, fun _ ↦ by simp⟩
  by_cases hxy : x = y
  · subst hxy; obtain ⟨p, hp, hpx⟩ := IsBalayageSpace.exists_pos_continuousPotential (W := W) x
    have hpxR : (p x).toReal ≠ 0 := (ENNReal.toReal_pos hpx.ne' (hp.ne_top x)).ne'
    exact ⟨(v x / (p x).toReal) • ⟨_, hp.continuous_toReal⟩,
      smul_mem_continuousPotentialDiffs _ (hmem hp),
      div_mul_cancel₀ (v x) hpxR, div_mul_cancel₀ (v x) hpxR⟩
  · obtain ⟨p, hp, q, hq, hsep⟩ := IsBalayageSpace.separates_continuousPotentials (W := W) hxy
    have hprod_ne : (p x * q y).toReal ≠ (p y * q x).toReal := fun heq ↦
      hsep ((ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_lt_top (hp.lt_top x) (hq.lt_top y)).ne
        (ENNReal.mul_lt_top (hp.lt_top y) (hq.lt_top x)).ne).mp heq)
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul] at hprod_ne
    set px := (p x).toReal; set py := (p y).toReal; set qx := (q x).toReal; set qy := (q y).toReal
    have hD : px * qy - py * qx ≠ 0 := sub_ne_zero.mpr hprod_ne
    let a := (v x * qy - v y * qx) / (px * qy - py * qx)
    let b := (px * v y - py * v x) / (px * qy - py * qx)
    refine ⟨a • ⟨_, hp.continuous_toReal⟩ + b • ⟨_, hq.continuous_toReal⟩,
      add_mem_continuousPotentialDiffs (smul_mem_continuousPotentialDiffs a (hmem hp))
        (smul_mem_continuousPotentialDiffs b (hmem hq)), ?_, ?_⟩
    · change a * px + b * qx = v x; dsimp only [a, b]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD]; ring
    · change a * py + b * qy = v y; dsimp only [a, b]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD]; ring

/-- On every compact subset $L \subseteq X$ of a balayage space, the restrictions of functions in
$\mathcal{P}(X) - \mathcal{P}(X)$ are dense in $\mathcal{C}(L, \mathbb{R})$. -/
theorem closure_restrict_continuousPotentialDiffs_eq_top {L : Set X} (hL : IsCompact L) :
    closure (ContinuousMap.restrict L '' continuousPotentialDiffs W) = (⊤ : Set C(L, ℝ)) := by
  classical
  have : CompactSpace L := isCompact_iff_compactSpace.mp hL
  refine ContinuousMap.sublattice_closure_eq_top _ ⟨0, 0, zero_mem_continuousPotentialDiffs, rfl⟩
    (by rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
        exact ⟨f ⊓ g, inf_mem_continuousPotentialDiffs hf hg, rfl⟩)
    (by rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
        exact ⟨f ⊔ g, sup_mem_continuousPotentialDiffs hf hg, rfl⟩)
    fun v x y ↦ by
      let v' : X → ℝ := fun z ↦ if hz : z ∈ L then v ⟨z, hz⟩ else 0
      obtain ⟨f, hf, hfx, hfy⟩ :=
        separatesPointsStrongly_continuousPotentialDiffs (W := W) v' x.val y.val
      exact ⟨f.restrict L, ⟨f, hf, rfl⟩, by simpa [v', x.property] using hfx,
        by simpa [v', y.property] using hfy⟩

/-- Compact uniform density of $\mathcal{P}(X) - \mathcal{P}(X)$ in $\mathcal{C}(L, \mathbb{R})$. -/
theorem exists_mem_continuousPotentialDiffs_approx_on_isCompact {L : Set X} (hL : IsCompact L)
    (g : C(L, ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ h ∈ continuousPotentialDiffs W, ∀ z : L, |h z - g z| < δ := by
  have : CompactSpace L := isCompact_iff_compactSpace.mp hL
  have hmem : g ∈ closure (ContinuousMap.restrict L '' continuousPotentialDiffs W) := by
    rw [closure_restrict_continuousPotentialDiffs_eq_top (W := W) hL]; trivial
  obtain ⟨_, hball, h, hh_mem, rfl⟩ :=
    (Metric.nhds_basis_ball.frequently_iff.mp (mem_closure_iff_frequently.mp hmem)) δ hδ
  rw [Metric.mem_ball, ContinuousMap.dist_lt_iff hδ] at hball
  exact ⟨h, hh_mem, fun z ↦ by simpa [Real.dist_eq] using hball z⟩

/-- Unbundled compact uniform density of $\mathcal{P}(X) - \mathcal{P}(X)$ on compact $L$. -/
theorem exists_continuousPotential_sub_approx_on_isCompact {L : Set X} (hL : IsCompact L)
    {g : X → ℝ} (hg : ContinuousOn g L) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p₁ ∈ continuousPotentials W, ∃ p₂ ∈ continuousPotentials W,
      ∀ z ∈ L, |((p₁ z).toReal - (p₂ z).toReal) - g z| < δ := by
  obtain ⟨h, ⟨p₁, hp₁, p₂, hp₂, hh_eq⟩, happrox⟩ :=
    exists_mem_continuousPotentialDiffs_approx_on_isCompact (W := W) hL
      ⟨L.domRestrict g, continuousOn_iff_continuous_domRestrict.mp hg⟩ hδ
  exact ⟨p₁, hp₁, p₂, hp₂, fun z hzL ↦ hh_eq z ▸ happrox ⟨z, hzL⟩⟩

private lemma exists_truncated_potential_diff_approx {φ : C_c(X, ℝ)} (hφ : ∀ z, 0 ≤ φ z)
    {pM : X → ℝ≥0∞} (hpM : pM ∈ continuousPotentials W)
    (hdom : ∀ z, φ z ≤ (pM z).toReal) {L : Set X} (hL : IsCompact L) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r₁ ∈ continuousPotentials W, ∃ r₂ ∈ continuousPotentials W,
      (∀ z, 0 ≤ (r₁ z).toReal - (r₂ z).toReal ∧ (r₁ z).toReal - (r₂ z).toReal ≤ (pM z).toReal) ∧
      (∀ z ∈ L, |((r₁ z).toReal - (r₂ z).toReal) - φ z| < δ) := by
  obtain ⟨h₀, hh₀_mem, hh₀_approx⟩ := exists_mem_continuousPotentialDiffs_approx_on_isCompact
    (W := W) hL (φ.toContinuousMap.restrict L) hδ
  have hpM_mem : (⟨fun z ↦ (pM z).toReal, hpM.continuous_toReal⟩ : C(X, ℝ)) ∈
      continuousPotentialDiffs W := ⟨pM, hpM, 0, zero_mem_continuousPotentials, fun _ ↦ by simp⟩
  rcases inf_mem_continuousPotentialDiffs
    (sup_mem_continuousPotentialDiffs hh₀_mem zero_mem_continuousPotentialDiffs) hpM_mem
    with ⟨r₁, hr₁, r₂, hr₂, hh_eq⟩
  refine ⟨r₁, hr₁, r₂, hr₂, fun z ↦ ?_, fun z hzL ↦ ?_⟩
  · rw [← hh_eq z]; exact ⟨le_inf (le_max_right _ _) ENNReal.toReal_nonneg, inf_le_right⟩
  · rw [← hh_eq z]; exact (abs_clamp_sub_le (hφ z) (hdom z)).trans_lt (hh₀_approx ⟨z, hzL⟩)

end BalayageSpaceDensity
end AdaptedDensity
/-! ### Construction of Balayage Measures via M. Riesz Extension and Riesz–Markov–Kakutani -/
section BalayageMeasureConstruction
variable {X : Type*} [TopologicalSpace X]
private def finiteContinuousCone (W : Set (X → ℝ≥0∞)) : Set (X → ℝ≥0∞) :=
  {u | u ∈ W ∧ Continuous u ∧ ∀ z, u z < ⊤}

private def coneElemToContinuousMap {W : Set (X → ℝ≥0∞)} {u : X → ℝ≥0∞}
    (hu : u ∈ finiteContinuousCone W) : C(X, ℝ) :=
  ⟨fun z ↦ (u z).toReal, continuous_toReal_of_lt_top hu.2.1 hu.2.2⟩

private lemma reduite_ne_top_of_mem_finiteContinuousCone {W : Set (X → ℝ≥0∞)} {u : X → ℝ≥0∞}
    (hu : u ∈ finiteContinuousCone W) (A : Set X) (x : X) : reduite W u A x ≠ ⊤ :=
  ((reduite_le_self_of_mem hu.1 A x).trans_lt (hu.2.2 x)).ne

private def ccToContinuousMapLinear : C_c(X, ℝ) →ₗ[ℝ] C(X, ℝ) :=
  { toFun := fun φ ↦ φ.toContinuousMap, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
section ConeExtension
variable {W : Set (X → ℝ≥0∞)} [IsBalayageSpace X W]

private lemma zero_mem_finiteContinuousCone : (0 : X → ℝ≥0∞) ∈ finiteContinuousCone W :=
  ⟨IsBalayageSpace.zero_mem, continuous_const, fun _ ↦ ENNReal.zero_lt_top⟩

private lemma add_mem_finiteContinuousCone {u v : X → ℝ≥0∞}
    (hu : u ∈ finiteContinuousCone W) (hv : v ∈ finiteContinuousCone W) :
    u + v ∈ finiteContinuousCone W :=
  ⟨IsBalayageSpace.add_mem hu.1 hv.1, hu.2.1.add hv.2.1,
    fun z ↦ ENNReal.add_lt_top.mpr ⟨hu.2.2 z, hv.2.2 z⟩⟩

private lemma smul_mem_finiteContinuousCone (c : ℝ≥0) {u : X → ℝ≥0∞}
    (hu : u ∈ finiteContinuousCone W) : c • u ∈ finiteContinuousCone W :=
  ⟨IsBalayageSpace.smul_mem c hu.1, hu.2.1.const_smul c,
    fun z ↦ ENNReal.mul_lt_top ENNReal.coe_lt_top (hu.2.2 z)⟩

private lemma toReal_reduite_add_of_mem_finiteContinuousCone {u₁ u₂ : X → ℝ≥0∞}
    (hu₁ : u₁ ∈ finiteContinuousCone W) (hu₂ : u₂ ∈ finiteContinuousCone W) (A : Set X) (x : X) :
    (reduite W (u₁ + u₂) A x).toReal = (reduite W u₁ A x).toReal + (reduite W u₂ A x).toReal := by
  rw [reduite_add_of_mem_of_lt_top hu₁.1 hu₂.1 (fun z _ ↦ hu₁.2.2 z) (fun z _ ↦ hu₂.2.2 z),
    Pi.add_apply, ENNReal.toReal_add (reduite_ne_top_of_mem_finiteContinuousCone hu₁ A x)
      (reduite_ne_top_of_mem_finiteContinuousCone hu₂ A x)]

private def coneDiffSubmodule : Submodule ℝ C(X, ℝ) where
  carrier := {f : C(X, ℝ) | ∃ u₁ ∈ finiteContinuousCone W, ∃ u₂ ∈ finiteContinuousCone W,
    ∀ z, f z = (u₁ z).toReal - (u₂ z).toReal}
  zero_mem' := ⟨0, zero_mem_finiteContinuousCone, 0, zero_mem_finiteContinuousCone,
    fun _ ↦ by simp⟩
  add_mem' := coneDiff_add add_mem_finiteContinuousCone (fun hu ↦ hu.2.2)
  smul_mem' := coneDiff_smul smul_mem_finiteContinuousCone

private lemma coneElemToContinuousMap_mem {u : X → ℝ≥0∞} (hu : u ∈ finiteContinuousCone W) :
    coneElemToContinuousMap hu ∈ coneDiffSubmodule (W := W) :=
  ⟨u, hu, 0, zero_mem_finiteContinuousCone, fun _ ↦ by simp [coneElemToContinuousMap]⟩

private noncomputable def coneDiffFunctionalFun (A : Set X) (x : X)
    (f : coneDiffSubmodule (W := W)) : ℝ :=
  (reduite W f.property.choose A x).toReal - (reduite W f.property.choose_spec.2.choose A x).toReal

private lemma coneDiffFunctionalFun_eq {A : Set X} {x : X} {f : coneDiffSubmodule (W := W)}
    {u₁ u₂ : X → ℝ≥0∞} (hu₁ : u₁ ∈ finiteContinuousCone W) (hu₂ : u₂ ∈ finiteContinuousCone W)
    (hf : ∀ z, (f : C(X, ℝ)) z = (u₁ z).toReal - (u₂ z).toReal) :
    coneDiffFunctionalFun A x f = (reduite W u₁ A x).toReal - (reduite W u₂ A x).toReal := by
  let w₁ := f.property.choose; have hw₁ := f.property.choose_spec.1
  let w₂ := f.property.choose_spec.2.choose; have hw₂ := f.property.choose_spec.2.choose_spec.1
  have hsum_eq : u₁ + w₂ = w₁ + u₂ := funext fun z ↦
    (ENNReal.toReal_eq_toReal_iff' ((add_mem_finiteContinuousCone hu₁ hw₂).2.2 z).ne
      ((add_mem_finiteContinuousCone hw₁ hu₂).2.2 z).ne).mp (by
        simp only [Pi.add_apply, ENNReal.toReal_add (hu₁.2.2 z).ne (hw₂.2.2 z).ne,
          ENNReal.toReal_add (hw₁.2.2 z).ne (hu₂.2.2 z).ne]
        linarith [hf z, f.property.choose_spec.2.choose_spec.2 z])
  have hred := congr_arg (fun g ↦ (reduite W g A x).toReal) hsum_eq
  rw [toReal_reduite_add_of_mem_finiteContinuousCone hu₁ hw₂ A x,
    toReal_reduite_add_of_mem_finiteContinuousCone hw₁ hu₂ A x] at hred
  change (reduite W w₁ A x).toReal - (reduite W w₂ A x).toReal = _; linarith

private noncomputable def coneDiffLinearMap (A : Set X) (x : X) :
    coneDiffSubmodule (W := W) →ₗ[ℝ] ℝ where
  toFun := coneDiffFunctionalFun A x
  map_add' f g := by
    rcases f.property with ⟨u₁, hu₁, u₂, hu₂, hf⟩; rcases g.property with ⟨v₁, hv₁, v₂, hv₂, hg⟩
    rw [coneDiffFunctionalFun_eq hu₁ hu₂ hf, coneDiffFunctionalFun_eq hv₁ hv₂ hg,
      coneDiffFunctionalFun_eq (add_mem_finiteContinuousCone hu₁ hv₁)
        (add_mem_finiteContinuousCone hu₂ hv₂) fun z ↦ by
          simp only [Submodule.coe_add, _root_.add_apply, hf z, hg z, Pi.add_apply,
            ENNReal.toReal_add (hu₁.2.2 z).ne (hv₁.2.2 z).ne,
            ENNReal.toReal_add (hu₂.2.2 z).ne (hv₂.2.2 z).ne]; ring,
      toReal_reduite_add_of_mem_finiteContinuousCone hu₁ hv₁ A x,
      toReal_reduite_add_of_mem_finiteContinuousCone hu₂ hv₂ A x]; ring
  map_smul' c f := by
    have hnn : ∀ {d : ℝ} (_ : 0 ≤ d) (g : coneDiffSubmodule (W := W)),
        coneDiffFunctionalFun A x (d • g) = d * coneDiffFunctionalFun A x g := fun {d} hd g ↦ by
      rcases g.property with ⟨u₁, hu₁, u₂, hu₂, hg⟩; let d₀ : ℝ≥0 := ⟨d, hd⟩
      rw [coneDiffFunctionalFun_eq hu₁ hu₂ hg, coneDiffFunctionalFun_eq
        (smul_mem_finiteContinuousCone d₀ hu₁) (smul_mem_finiteContinuousCone d₀ hu₂) fun z ↦ by
          simp only [SetLike.val_smul, _root_.smul_apply, smul_eq_mul, hg z, Pi.smul_apply,
            ENNReal.smul_def, ENNReal.toReal_mul, ENNReal.coe_toReal]
          change d * ((u₁ z).toReal - (u₂ z).toReal) = d * (u₁ z).toReal - d * (u₂ z).toReal; ring,
        IsBalayageSpace.reduite_smul, IsBalayageSpace.reduite_smul]
      simp only [Pi.smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul,
        ENNReal.coe_toReal]
      change d * (reduite W u₁ A x).toReal - d * (reduite W u₂ A x).toReal = _; ring
    rw [RingHom.id_apply, smul_eq_mul]; rcases le_or_gt 0 c with hc | hc
    · exact hnn hc f
    · have hneg : ∀ g : coneDiffSubmodule (W := W),
          coneDiffFunctionalFun A x (-g) = -coneDiffFunctionalFun A x g := fun g ↦ by
        rcases g.property with ⟨u₁, hu₁, u₂, hu₂, hg⟩
        rw [coneDiffFunctionalFun_eq hu₁ hu₂ hg, coneDiffFunctionalFun_eq hu₂ hu₁
          fun z ↦ by simp [hg z, neg_sub]]; ring
      have hcf : c • f = -((-c) • f) := Subtype.ext (ContinuousMap.ext fun z ↦ by
        change c * (f : C(X, ℝ)) z = -(-c * (f : C(X, ℝ)) z); ring)
      rw [hcf, hneg, hnn (neg_nonneg.mpr hc.le) f]; ring

private lemma coneDiffLinearMap_nonneg {A : Set X} {x : X} {f : coneDiffSubmodule (W := W)}
    (hf_nonneg : ∀ z, 0 ≤ (f : C(X, ℝ)) z) : 0 ≤ coneDiffLinearMap A x f := by
  rcases f.property with ⟨u₁, hu₁, u₂, hu₂, hf⟩
  change 0 ≤ coneDiffFunctionalFun A x f; rw [coneDiffFunctionalFun_eq hu₁ hu₂ hf, sub_nonneg]
  exact (ENNReal.toReal_le_toReal (reduite_ne_top_of_mem_finiteContinuousCone hu₂ A x)
    (reduite_ne_top_of_mem_finiteContinuousCone hu₁ A x)).mpr
      (reduite_mono_fun (fun z ↦ (ENNReal.toReal_le_toReal (hu₂.2.2 z).ne (hu₁.2.2 z).ne).mp
        (sub_nonneg.mp (hf z ▸ hf_nonneg z))) A x)

private def extendedSpace : Submodule ℝ C(X, ℝ) :=
  LinearMap.range (ccToContinuousMapLinear (X := X)) ⊔ coneDiffSubmodule (W := W)

private lemma exists_continuousPotential_dominating_cc (φ : C_c(X, ℝ)) :
    ∃ p ∈ continuousPotentials W, ∀ z, |φ z| ≤ (p z).toReal := by
  have hK : IsCompact (tsupport φ) := φ.hasCompactSupport
  rcases (tsupport φ).eq_empty_or_nonempty with hKempty | hKne
  · exact ⟨0, zero_mem_continuousPotentials, fun z ↦ by
      simp [image_eq_zero_of_notMem_tsupport (show z ∉ tsupport φ by simp [hKempty])]⟩
  · obtain ⟨pK, hpK, c, hc_pos, hc_le⟩ :=
      exists_continuousPotential_pos_lower_bound_of_isCompact (W := W) hK
    obtain ⟨z₀, _, hz₀_max⟩ :=
      hK.exists_isMaxOn hKne (continuous_abs.comp φ.continuous).continuousOn
    let M : ℝ≥0 := ⟨|φ z₀|, abs_nonneg _⟩ / c
    refine ⟨M • pK, smul_mem_continuousPotentials M hpK, fun z ↦ ?_⟩
    by_cases hz : z ∈ tsupport φ
    · have hc_real : (c : ℝ) ≤ (pK z).toReal := by
        simpa using (ENNReal.toReal_le_toReal ENNReal.coe_ne_top (hpK.ne_top z)).mpr (hc_le z hz)
      have hMc : |φ z₀| = (M : ℝ) * (c : ℝ) := by
        dsimp only [M]; exact (div_mul_cancel₀ |φ z₀| (NNReal.coe_ne_zero.mpr hc_pos.ne')).symm
      exact (hz₀_max hz).trans (hMc.trans_le ((mul_le_mul_of_nonneg_left hc_real
        M.coe_nonneg).trans_eq (by simp [Pi.smul_apply, ENNReal.smul_def, ENNReal.toReal_mul])))
    · rw [image_eq_zero_of_notMem_tsupport hz, abs_zero]; exact ENNReal.toReal_nonneg

private lemma exists_positive_extension_on_extendedSpace (A : Set X) (x : X) :
    ∃ I : extendedSpace (W := W) →ₗ[ℝ] ℝ,
      (∀ (f : coneDiffSubmodule (W := W)),
        I ⟨f.val, Submodule.mem_sup_right f.property⟩ = coneDiffLinearMap A x f) ∧
      (∀ (y : extendedSpace (W := W)), (∀ z, 0 ≤ (y : C(X, ℝ)) z) → 0 ≤ I y) := by
  let E := extendedSpace (W := W)
  let s : PointedCone ℝ E :=
    { carrier := {y : E | ∀ z, 0 ≤ (y : C(X, ℝ)) z}, zero_mem' := fun _ ↦ le_rfl,
      smul_mem' := fun c _ hy z ↦ mul_nonneg c.val_nonneg (hy z),
      add_mem' := fun hy₁ hy₂ z ↦ add_nonneg (hy₁ z) (hy₂ z) }
  let fPMap : E →ₗ.[ℝ] ℝ :=
    { domain := (coneDiffSubmodule (W := W)).comap E.subtype
      toFun :=
        { toFun := fun y ↦ coneDiffLinearMap A x ⟨(y : E).val, y.property⟩
          map_add' := fun y₁ y₂ ↦
            (coneDiffLinearMap A x).map_add ⟨(y₁ : E).val, y₁.property⟩ ⟨(y₂ : E).val, y₂.property⟩
          map_smul' := fun c y ↦ (coneDiffLinearMap A x).map_smul c ⟨(y : E).val, y.property⟩ } }
  have h_dense : ∀ y : E, ∃ w : fPMap.domain, (w : E) + y ∈ s := fun y ↦ by
    rcases Submodule.mem_sup.mp y.property with ⟨_, ⟨φ, rfl⟩, g, hg, hy_eq⟩
    obtain ⟨p, hp, hdom⟩ := exists_continuousPotential_dominating_cc (W := W) φ
    have hpWc : p ∈ finiteContinuousCone W := ⟨hp.mem, hp.continuous, hp.lt_top⟩
    let h := coneElemToContinuousMap hpWc - g
    have hh_mem := (coneDiffSubmodule (W := W)).sub_mem (coneElemToContinuousMap_mem hpWc) hg
    refine ⟨⟨⟨h, Submodule.mem_sup_right hh_mem⟩, hh_mem⟩, fun z ↦ ?_⟩
    have hz_eq : (((⟨h, Submodule.mem_sup_right hh_mem⟩ : E) + y : E) : C(X, ℝ)) z =
        (p z).toReal + φ z := by
      change h z + (y : C(X, ℝ)) z = (p z).toReal + φ z
      rw [← hy_eq]; change ((p z).toReal - g z) + (φ z + g z) = (p z).toReal + φ z; ring
    rw [hz_eq]; linarith [neg_abs_le (φ z), hdom z]
  obtain ⟨I, hI_ext, hI_nonneg⟩ := riesz_extension s fPMap
    (fun _ hy ↦ coneDiffLinearMap_nonneg hy) h_dense
  exact ⟨I, fun f ↦ hI_ext ⟨⟨f.val, Submodule.mem_sup_right f.property⟩, f.property⟩,
    fun y hy ↦ hI_nonneg y hy⟩

private noncomputable def balayageExtFunctional (A : Set X) (x : X) :
    extendedSpace (W := W) →ₗ[ℝ] ℝ :=
  (exists_positive_extension_on_extendedSpace (W := W) A x).choose

private lemma balayageExtFunctional_coneElem (A : Set X) (x : X) {u : X → ℝ≥0∞}
    (hu : u ∈ finiteContinuousCone W) :
    balayageExtFunctional (W := W) A x
        ⟨coneElemToContinuousMap hu, Submodule.mem_sup_right (coneElemToContinuousMap_mem hu)⟩ =
      (reduite W u A x).toReal := by
  have h := (exists_positive_extension_on_extendedSpace (W := W) A x).choose_spec.1
    ⟨coneElemToContinuousMap hu, coneElemToContinuousMap_mem hu⟩
  change balayageExtFunctional (W := W) A x _ = coneDiffFunctionalFun A x _ at h
  rw [h, coneDiffFunctionalFun_eq hu zero_mem_finiteContinuousCone
    (fun _ ↦ by simp [coneElemToContinuousMap]),
    IsBalayageSpace.reduite_zero, Pi.zero_apply, ENNReal.toReal_zero, sub_zero]

private lemma balayageExtFunctional_mono {A : Set X} {x : X} {y₁ y₂ : extendedSpace (W := W)}
    (hle : ∀ z, (y₁ : C(X, ℝ)) z ≤ (y₂ : C(X, ℝ)) z) :
    balayageExtFunctional (W := W) A x y₁ ≤ balayageExtFunctional (W := W) A x y₂ := by
  rw [← sub_nonneg, ← map_sub]
  exact (exists_positive_extension_on_extendedSpace (W := W) A x).choose_spec.2 (y₂ - y₁)
    fun z ↦ sub_nonneg.mpr (hle z)

private noncomputable def balayageCcFunctional (A : Set X) (x : X) : C_c(X, ℝ) →ₚ[ℝ] ℝ where
  toFun φ := balayageExtFunctional (W := W) A x ⟨φ.toContinuousMap, Submodule.mem_sup_left ⟨φ, rfl⟩⟩
  map_add' φ₁ φ₂ := (balayageExtFunctional (W := W) A x).map_add
    ⟨φ₁.toContinuousMap, Submodule.mem_sup_left ⟨φ₁, rfl⟩⟩
    ⟨φ₂.toContinuousMap, Submodule.mem_sup_left ⟨φ₂, rfl⟩⟩
  map_smul' c φ := (balayageExtFunctional (W := W) A x).map_smul c
    ⟨φ.toContinuousMap, Submodule.mem_sup_left ⟨φ, rfl⟩⟩
  monotone' _ _ h := balayageExtFunctional_mono h

end ConeExtension
/-- The **balayage measure** $\varepsilon_x^A$ associated with a balayage space $(X, W)$, a subset
$A \subseteq X$, and a point $x \in X$, constructed via M. Riesz extension and
`RealRMK.rieszMeasure`. -/
noncomputable def balayageMeasure [T2Space X] [LocallyCompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (W : Set (X → ℝ≥0∞)) [IsBalayageSpace X W] (A : Set X) (x : X) : Measure X :=
  RealRMK.rieszMeasure (balayageCcFunctional (W := W) A x)

/-- Every balayage measure `balayageMeasure W A x` is a regular Borel measure. -/
instance instRegular_balayageMeasure [T2Space X] [LocallyCompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (W : Set (X → ℝ≥0∞)) [IsBalayageSpace X W] (A : Set X) (x : X) :
    (balayageMeasure W A x).Regular :=
  RealRMK.regular_rieszMeasure (balayageCcFunctional (W := W) A x)

private lemma integral_balayageMeasure_cc [T2Space X] [LocallyCompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (W : Set (X → ℝ≥0∞)) [IsBalayageSpace X W] (A : Set X) (x : X) (φ : C_c(X, ℝ)) :
    ∫ z, φ z ∂(balayageMeasure W A x) =
      balayageExtFunctional (W := W) A x ⟨φ.toContinuousMap, Submodule.mem_sup_left ⟨φ, rfl⟩⟩ :=
  RealRMK.integral_rieszMeasure (balayageCcFunctional (W := W) A x) φ
end BalayageMeasureConstruction
attribute [local irreducible] balayageExtFunctional balayageMeasure
/-! ### Representation, Uniqueness, Superharmonic Domination, and Exterior Support -/
section BalayageMeasureProperties

private lemma exists_cc_cutoff_of_isCompact {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] {W : Set (X → ℝ≥0∞)} {K : Set X} (hK : IsCompact K) {p : X → ℝ≥0∞}
    (hp : p ∈ finiteContinuousCone W) :
    ∃ φ : C_c(X, ℝ), (∀ z, 0 ≤ φ z) ∧ (∀ z, φ z ≤ (p z).toReal) ∧
      ∀ z ∈ K, φ z = (p z).toReal := by
  obtain ⟨χ, hχ_one, hχ_supp, -, hχ_Icc⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK isOpen_univ (subset_univ K)
  refine ⟨⟨χ * coneElemToContinuousMap hp, (hasCompactSupport_def.mpr hχ_supp).mul_right⟩,
    fun z ↦ mul_nonneg (hχ_Icc z).1 ENNReal.toReal_nonneg,
    fun z ↦ mul_le_of_le_one_left ENNReal.toReal_nonneg (hχ_Icc z).2, fun z hz ↦ ?_⟩
  change χ z * (p z).toReal = (p z).toReal; rw [hχ_one hz, Pi.one_apply, one_mul]

private lemma exists_potential_diff_approx_of_tail_lt {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {W : Set (X → ℝ≥0∞)} [IsBalayageSpace X W]
    (ν₁ ν₂ : Measure X) [IsFiniteMeasureOnCompacts ν₁] [IsFiniteMeasureOnCompacts ν₂]
    (hν₁ : ∀ p ∈ continuousPotentials W, Integrable (fun z ↦ (p z).toReal) ν₁)
    (hν₂ : ∀ p ∈ continuousPotentials W, Integrable (fun z ↦ (p z).toReal) ν₂)
    {φ : C_c(X, ℝ)} (hφ : ∀ z, 0 ≤ φ z) {pM : X → ℝ≥0∞} (hpM : pM ∈ continuousPotentials W)
    (hdom : ∀ z, φ z ≤ (pM z).toReal) {L : Set X} (hL : IsCompact L) (hKL : tsupport φ ⊆ L)
    {ε δ₀ : ℝ} (hε : 0 < ε) (hδ₀ : 0 < δ₀)
    (ht₁ : ∫ z in Lᶜ, (pM z).toReal ∂ν₁ < ε / 2)
    (ht₂ : ∫ z in Lᶜ, (pM z).toReal ∂ν₂ < ε / 2) :
    ∃ r₁ ∈ continuousPotentials W, ∃ r₂ ∈ continuousPotentials W,
      (∀ z, 0 ≤ (r₁ z).toReal - (r₂ z).toReal ∧ (r₁ z).toReal - (r₂ z).toReal ≤ (pM z).toReal) ∧
      (∀ z ∈ L, |((r₁ z).toReal - (r₂ z).toReal) - φ z| < δ₀) ∧
      |∫ z, φ z ∂ν₁ - ((∫ z, (r₁ z).toReal ∂ν₁) - (∫ z, (r₂ z).toReal ∂ν₁))| ≤ ε ∧
      |∫ z, φ z ∂ν₂ - ((∫ z, (r₁ z).toReal ∂ν₂) - (∫ z, (r₂ z).toReal ∂ν₂))| ≤ ε := by
  have hε2 : 0 < ε / 2 := half_pos hε
  let denom : ℝ := 1 + ν₁.real L + ν₂.real L; have hdenom_pos : 0 < denom := by positivity
  let δ := min ((ε / 2) / denom) δ₀
  obtain ⟨r₁, hr₁, r₂, hr₂, hbounds, happrox⟩ :=
    exists_truncated_potential_diff_approx hφ hpM hdom hL (lt_min (div_pos hε2 hdenom_pos) hδ₀)
  have hbound : ∀ (ν : Measure X) [IsFiniteMeasureOnCompacts ν],
      (∀ p ∈ continuousPotentials W, Integrable (fun z ↦ (p z).toReal) ν) → ν.real L ≤ denom →
      ∫ z in Lᶜ, (pM z).toReal ∂ν < ε / 2 →
      |∫ z, φ z ∂ν - ((∫ z, (r₁ z).toReal ∂ν) - (∫ z, (r₂ z).toReal ∂ν))| ≤ ε :=
    fun ν _ hν hLle htail ↦ by
      let h : X → ℝ := fun z ↦ (r₁ z).toReal - (r₂ z).toReal
      have hh_int : Integrable h ν := (hν r₁ hr₁).sub (hν r₂ hr₂)
      have hdiff_int : Integrable (fun z ↦ φ z - h z) ν := φ.integrable.sub hh_int
      have hnorm : |∫ z, φ z ∂ν - (∫ z, (r₁ z).toReal ∂ν - ∫ z, (r₂ z).toReal ∂ν)| ≤
          ∫ z, |φ z - h z| ∂ν := by
        rw [← integral_sub (hν r₁ hr₁) (hν r₂ hr₂), show ∫ z, φ z ∂ν - ∫ z, h z ∂ν =
          ∫ z, φ z - h z ∂ν from (integral_sub φ.integrable hh_int).symm]
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm fun z ↦ φ z - h z
      have hsplit : ∫ z, |φ z - h z| ∂ν ≤ δ * ν.real L + ∫ z in Lᶜ, (pM z).toReal ∂ν := by
        rw [← integral_add_compl hL.isClosed.measurableSet hdiff_int.abs]
        exact add_le_add ((setIntegral_mono_on hdiff_int.abs.integrableOn
            (integrableOn_const hL.measure_ne_top) hL.isClosed.measurableSet fun z hzL ↦
              abs_sub_comm (φ z) (h z) ▸ (happrox z hzL).le).trans_eq
            (by rw [setIntegral_const, smul_eq_mul, mul_comm]))
          (setIntegral_mono_on hdiff_int.abs.integrableOn (hν pM hpM).integrableOn
            hL.isClosed.measurableSet.compl fun z hzL ↦ by
              rw [image_eq_zero_of_notMem_tsupport fun hz ↦ hzL (hKL hz), zero_sub, abs_neg,
                abs_of_nonneg (hbounds z).1]; exact (hbounds z).2)
      have hδν : δ * ν.real L ≤ ε / 2 := (mul_le_mul (min_le_left _ _) hLle measureReal_nonneg
        (div_pos hε2 hdenom_pos).le).trans_eq (div_mul_cancel₀ (ε / 2) hdenom_pos.ne')
      linarith
  have h₁ : 0 ≤ ν₁.real L := measureReal_nonneg; have h₂ : 0 ≤ ν₂.real L := measureReal_nonneg
  exact ⟨r₁, hr₁, r₂, hr₂, hbounds, fun z hzL ↦ (happrox z hzL).trans_le (min_le_right _ _),
    hbound ν₁ hν₁ (by dsimp [denom]; linarith) ht₁, hbound ν₂ hν₂ (by dsimp [denom]; linarith) ht₂⟩

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  {W : Set (X → ℝ≥0∞)} [IsBalayageSpace X W]

/-- **Bliedtner–Hansen Theorem II.5.4 (representation)**: for every continuous real potential
$p \in \mathcal{P}(X)$, $A \subseteq X$, and $x \in X$, the Lebesgue integral of $p$ with respect
to `balayageMeasure W A x` equals `reduite W p A x`. -/
theorem lintegral_balayageMeasure_eq_reduite {p : X → ℝ≥0∞} (hp : p ∈ continuousPotentials W)
    (A : Set X) (x : X) : ∫⁻ z, p z ∂(balayageMeasure W A x) = reduite W p A x := by
  let μ := balayageMeasure W A x
  have hpWc : p ∈ finiteContinuousCone W := ⟨hp.mem, hp.continuous, hp.lt_top⟩
  refine le_antisymm ?_ ?_
  · have hcov_le : ∀ n : ℕ, ∫⁻ z in compactCovering X n, p z ∂μ ≤ reduite W p A x := fun n ↦ by
      have hKn := isCompact_compactCovering X n
      obtain ⟨φ, hφ_nn, hφ_le_p, hφ_eq_on⟩ := exists_cc_cutoff_of_isCompact hKn hpWc
      have hI_le : ∫ z, φ z ∂μ ≤ (reduite W p A x).toReal := by
        rw [integral_balayageMeasure_cc, ← balayageExtFunctional_coneElem A x hpWc]
        exact balayageExtFunctional_mono (W := W) (A := A) (x := x)
          (y₁ := ⟨φ.toContinuousMap, Submodule.mem_sup_left ⟨φ, rfl⟩⟩)
          (y₂ := ⟨coneElemToContinuousMap hpWc,
            Submodule.mem_sup_right (coneElemToContinuousMap_mem hpWc)⟩) hφ_le_p
      calc
        ∫⁻ z in compactCovering X n, p z ∂μ
            ≤ ∫⁻ z in compactCovering X n, ENNReal.ofReal (φ z) ∂μ :=
              setLIntegral_mono' hKn.isClosed.measurableSet fun z hz ↦ by
                rw [hφ_eq_on z hz, ENNReal.ofReal_toReal (hp.ne_top z)]
        _ ≤ ENNReal.ofReal (∫ z, φ z ∂μ) := (setLIntegral_le_lintegral _ _).trans_eq
          (ofReal_integral_eq_lintegral_ofReal φ.integrable (Eventually.of_forall hφ_nn)).symm
        _ ≤ reduite W p A x := (ENNReal.ofReal_le_ofReal hI_le).trans_eq
          (ENNReal.ofReal_toReal (reduite_ne_top_of_mem_finiteContinuousCone hpWc A x))
    have hp_iSup : ∀ z, p z = ⨆ n : ℕ, (compactCovering X n).indicator p z := fun z ↦
      le_antisymm (let ⟨n, hn⟩ := exists_mem_compactCovering z; le_iSup_of_le n (by simp [hn]))
        (iSup_le fun _ ↦ indicator_le_self _ _ z)
    rw [lintegral_congr hp_iSup, lintegral_iSup
      (fun n ↦ hp.continuous.measurable.indicator
        (isCompact_compactCovering X n).isClosed.measurableSet)
      (fun _ _ hmn _ ↦ indicator_le_indicator_of_subset (compactCovering_subset X hmn)
        (fun _ ↦ zero_le) _)]
    exact iSup_le fun n ↦ (lintegral_indicator
      (isCompact_compactCovering X n).isClosed.measurableSet p).trans_le (hcov_le n)
  · obtain ⟨q, hqW, hq_cont, hq_pos_fin, hq_dom⟩ := hp.exists_dominating
    have hqWc : q ∈ finiteContinuousCone W := ⟨hqW, hq_cont, fun z ↦ (hq_pos_fin z).2⟩
    let qx := (q x).toNNReal; have hqx1 : 0 < qx + 1 := add_pos_of_nonneg_of_pos zero_le zero_lt_one
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    let ε := δ / (qx + 1); obtain ⟨K, hK, hKdom⟩ := hq_dom ε (div_pos hδ hqx1)
    obtain ⟨φ, hφ_nn, hφ_le_p, hφ_eq_on⟩ := exists_cc_cutoff_of_isCompact hK hpWc
    have hp_le_sum : ∀ z, (p z).toReal ≤ φ z + (ε : ℝ) * (q z).toReal := fun z ↦ by
      by_cases hzK : z ∈ K
      · exact hφ_eq_on z hzK ▸
          le_add_of_nonneg_right (mul_nonneg ε.coe_nonneg ENNReal.toReal_nonneg)
      · have hdom_real : (p z).toReal ≤ (ε : ℝ) * (q z).toReal := by
          simpa [ENNReal.toReal_mul] using (ENNReal.toReal_le_toReal (hp.ne_top z)
            (ENNReal.mul_lt_top ENNReal.coe_lt_top (hq_pos_fin z).2).ne).mpr (hKdom z hzK)
        exact hdom_real.trans (le_add_of_nonneg_left (hφ_nn z))
    let yφ : extendedSpace (W := W) := ⟨φ.toContinuousMap, Submodule.mem_sup_left ⟨φ, rfl⟩⟩
    let yq : extendedSpace (W := W) :=
      ⟨coneElemToContinuousMap hqWc, Submodule.mem_sup_right (coneElemToContinuousMap_mem hqWc)⟩
    have hI_bound :
        (reduite W p A x).toReal ≤ ∫ z, φ z ∂μ + (ε : ℝ) * (reduite W q A x).toReal := by
      have hmono := balayageExtFunctional_mono (W := W) (A := A) (x := x)
        (y₁ := ⟨coneElemToContinuousMap hpWc,
          Submodule.mem_sup_right (coneElemToContinuousMap_mem hpWc)⟩)
        (y₂ := yφ + (ε : ℝ) • yq) hp_le_sum
      rw [balayageExtFunctional_coneElem A x hpWc, map_add, map_smul, smul_eq_mul,
        balayageExtFunctional_coneElem A x hqWc] at hmono
      rwa [integral_balayageMeasure_cc]
    have h1 : reduite W p A x ≤
        (∫⁻ z, ENNReal.ofReal (φ z) ∂μ) + (ε : ℝ≥0∞) * reduite W q A x := by
      rw [← ENNReal.ofReal_toReal (reduite_ne_top_of_mem_finiteContinuousCone hpWc A x)]
      refine (ENNReal.ofReal_le_ofReal hI_bound).trans_eq ?_
      rw [ENNReal.ofReal_add (integral_nonneg hφ_nn)
          (mul_nonneg ε.coe_nonneg ENNReal.toReal_nonneg),
        ofReal_integral_eq_lintegral_ofReal φ.integrable (Eventually.of_forall hφ_nn),
        ENNReal.ofReal_mul ε.coe_nonneg, ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_toReal (reduite_ne_top_of_mem_finiteContinuousCone hqWc A x)]
    have h2 : (∫⁻ z, ENNReal.ofReal (φ z) ∂μ) + (ε : ℝ≥0∞) * reduite W q A x ≤
        (∫⁻ z, p z ∂μ) + (ε : ℝ≥0∞) * q x :=
      add_le_add (lintegral_mono fun z ↦ (ENNReal.ofReal_le_ofReal (hφ_le_p z)).trans_eq
        (ENNReal.ofReal_toReal (hp.ne_top z)))
        (mul_le_mul_of_nonneg_left (reduite_le_self_of_mem hqW A x) zero_le)
    refine (h1.trans h2).trans (add_le_add le_rfl ?_)
    rw [← ENNReal.coe_toNNReal (hq_pos_fin x).2.ne, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      zero_le).trans_eq (div_mul_cancel₀ δ hqx1.ne')

/-- For every $p \in \mathcal{P}(X)$, $z \mapsto p(z).\mathrm{toReal}$ is integrable with respect
to `balayageMeasure W A x`. -/
theorem integrable_toReal_of_mem_continuousPotentials {p : X → ℝ≥0∞}
    (hp : p ∈ continuousPotentials W) (A : Set X) (x : X) :
    Integrable (fun z ↦ (p z).toReal) (balayageMeasure W A x) := by
  refine integrable_toReal_of_lintegral_ne_top hp.continuous.aemeasurable ?_
  rw [lintegral_balayageMeasure_eq_reduite hp A x]
  exact ((reduite_le_self_of_mem hp.mem A x).trans_lt (hp.lt_top x)).ne

/-- Bochner integral form of the representation identity for `balayageMeasure W A x`. -/
theorem integral_balayageMeasure_eq_toReal_reduite {p : X → ℝ≥0∞}
    (hp : p ∈ continuousPotentials W) (A : Set X) (x : X) :
    ∫ z, (p z).toReal ∂(balayageMeasure W A x) = (reduite W p A x).toReal := by
  rw [integral_toReal hp.continuous.aemeasurable (Eventually.of_forall hp.lt_top),
    lintegral_balayageMeasure_eq_reduite hp A x]

private lemma exists_compact_tail_lt (ν₁ ν₂ : Measure X) {g : X → ℝ}
    (hg₁ : Integrable g ν₁) (hg₂ : Integrable g ν₂) {K₀ : Set X} (hK₀ : IsCompact K₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L : Set X, IsCompact L ∧ K₀ ⊆ L ∧
      ∫ z in Lᶜ, g z ∂ν₁ < ε ∧ ∫ z in Lᶜ, g z ∂ν₂ < ε := by
  have ht : ∀ (ν : Measure X), Integrable g ν →
      Tendsto (fun n ↦ ∫ z in (K₀ ∪ compactCovering X n)ᶜ, g z ∂ν) atTop (𝓝 0) := fun ν hg ↦ by
    let S : ℕ → Set X := fun n ↦ (K₀ ∪ compactCovering X n)ᶜ
    have hS : ∀ n, MeasurableSet (S n) :=
      fun n ↦ (hK₀.union (isCompact_compactCovering X n)).isClosed.measurableSet.compl
    rw [show (fun n ↦ ∫ z in S n, g z ∂ν) = fun n ↦ ∫ z, (S n).indicator g z ∂ν from
        funext fun n ↦ (integral_indicator (hS n)).symm, show (0 : ℝ) = ∫ _ : X, (0 : ℝ) ∂ν by simp]
    refine tendsto_integral_of_dominated_convergence (fun z ↦ ‖g z‖)
      (fun n ↦ hg.aestronglyMeasurable.indicator (hS n)) hg.norm
      (fun _ ↦ Eventually.of_forall fun z ↦ norm_indicator_le_norm_self g z)
      (Eventually.of_forall fun z ↦ ?_)
    obtain ⟨N, hN⟩ := exists_mem_compactCovering z
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ indicator_of_notMem ?_ g
    simp only [S, mem_compl_iff, mem_union, not_not]; exact Or.inr (compactCovering_subset X hn hN)
  obtain ⟨n, hn₁, hn₂⟩ := (((ht ν₁ hg₁).eventually (Iio_mem_nhds hε)).and
    ((ht ν₂ hg₂).eventually (Iio_mem_nhds hε))).exists
  exact ⟨K₀ ∪ compactCovering X n, hK₀.union (isCompact_compactCovering X n),
    subset_union_left, hn₁, hn₂⟩

/-- **Bliedtner–Hansen Theorem II.5.4 (uniqueness)**: any regular Borel measure $\mu$ on $X$
satisfying $\int^- z, p(z)\,d\mu = R_p^A(x)$ for every $p \in \mathcal{P}(X)$ coincides with
`balayageMeasure W A x`. -/
theorem eq_balayageMeasure_of_forall_continuousPotentials {μ : Measure X} [μ.Regular]
    {A : Set X} {x : X}
    (h : ∀ p ∈ continuousPotentials W, ∫⁻ z, p z ∂μ = reduite W p A x) :
    μ = balayageMeasure W A x := by
  let ν := balayageMeasure W A x
  have hμ_int : ∀ p ∈ continuousPotentials W, Integrable (fun z ↦ (p z).toReal) μ := fun p hp ↦
    integrable_toReal_of_lintegral_ne_top hp.continuous.aemeasurable
      ((h p hp).symm ▸ ((reduite_le_self_of_mem hp.mem A x).trans_lt (hp.lt_top x)).ne)
  have hμ_eq_ν : ∀ p ∈ continuousPotentials W, ∫ z, (p z).toReal ∂μ = ∫ z, (p z).toReal ∂ν :=
    fun p hp ↦ by rw [integral_toReal hp.continuous.aemeasurable (Eventually.of_forall hp.lt_top),
      h p hp, integral_balayageMeasure_eq_toReal_reduite hp A x]
  refine Measure.ext_of_integral_eq_on_compactlySupported_nnreal fun f ↦ ?_
  let φ : C_c(X, ℝ) := f.toReal
  simp_rw [← CompactlySupportedContinuousMap.toReal_apply f]; change ∫ z, φ z ∂μ = ∫ z, φ z ∂ν
  refine eq_of_sub_eq_zero (eq_of_abs_sub_le_all fun ε hε ↦ ?_); rw [sub_zero]
  obtain ⟨pM, hpM, hdom_abs⟩ := exists_continuousPotential_dominating_cc (W := W) φ
  obtain ⟨L, hL, hKL, ht₁, ht₂⟩ := exists_compact_tail_lt μ ν (hμ_int pM hpM)
    (integrable_toReal_of_mem_continuousPotentials hpM A x) φ.hasCompactSupport
    (half_pos (half_pos hε))
  obtain ⟨r₁, hr₁, r₂, hr₂, _, _, herr_μ, herr_ν⟩ := exists_potential_diff_approx_of_tail_lt μ ν
    hμ_int (fun p hp ↦ integrable_toReal_of_mem_continuousPotentials hp A x)
    (fun z ↦ f.toReal_nonneg z) hpM (fun z ↦ (le_abs_self (φ z)).trans (hdom_abs z))
    hL hKL (half_pos hε) zero_lt_one ht₁ ht₂
  rw [hμ_eq_ν r₁ hr₁, hμ_eq_ν r₂ hr₂] at herr_μ
  set Ir := (∫ z, (r₁ z).toReal ∂ν) - (∫ z, (r₂ z).toReal ∂ν)
  have htri := (congr_arg abs (by ring : ∫ z, φ z ∂μ - ∫ z, φ z ∂ν =
    (∫ z, φ z ∂μ - Ir) - (∫ z, φ z ∂ν - Ir))).trans_le (abs_sub _ _)
  linarith

/-- Existence and uniqueness of the regular Borel balayage measure representing
$p \mapsto R_p^A(x)$ on `continuousPotentials W`. -/
theorem existsUnique_regular_lintegral_eq_reduite (A : Set X) (x : X) :
    ∃! μ : Measure X, μ.Regular ∧
      ∀ p ∈ continuousPotentials W, ∫⁻ z, p z ∂μ = reduite W p A x :=
  ⟨balayageMeasure W A x, ⟨inferInstance, fun _ hp ↦ lintegral_balayageMeasure_eq_reduite hp A x⟩,
    fun _ ⟨_, hμ_eq⟩ ↦ eq_balayageMeasure_of_forall_continuousPotentials hμ_eq⟩

/-- **Superharmonic domination by the réduite**: $\int^- z, u(z)\,d\varepsilon_x^A \le R_u^A(x)$
for $u \in W$. -/
theorem lintegral_balayageMeasure_le_reduite {u : X → ℝ≥0∞} (hu : u ∈ W) (A : Set X) (x : X) :
    ∫⁻ z, u z ∂(balayageMeasure W A x) ≤ reduite W u A x := by
  obtain ⟨p, hp_mem, hp_mono, hp_sup⟩ := IsBalayageSpace.exists_monotone_continuousPotential_iSup hu
  rw [lintegral_congr fun z ↦ by rw [← hp_sup, iSup_apply],
    lintegral_iSup (fun k ↦ (hp_mem k).continuous.measurable) hp_mono]
  exact iSup_le fun k ↦ (lintegral_balayageMeasure_eq_reduite (hp_mem k) A x).trans_le
    (reduite_mono_fun (hp_sup ▸ le_iSup p k) A x)

/-- **Superharmonic domination**: $\int^- z, u(z)\,d\varepsilon_x^A \le u(x)$ for $u \in W$. -/
theorem lintegral_balayageMeasure_le {u : X → ℝ≥0∞} (hu : u ∈ W) (A : Set X) (x : X) :
    ∫⁻ z, u z ∂(balayageMeasure W A x) ≤ u x :=
  (lintegral_balayageMeasure_le_reduite hu A x).trans (reduite_le_self_of_mem hu A x)

/-- Set-integral domination by a subset réduite:
$\int^-_{z \in B} f(z)\,d\varepsilon_x^A \le R_f^B(x)$ for measurable $B \subseteq X$. -/
theorem setLIntegral_balayageMeasure_le_reduite {B : Set X} (hB : MeasurableSet B)
    (f : X → ℝ≥0∞) (A : Set X) (x : X) :
    ∫⁻ z in B, f z ∂(balayageMeasure W A x) ≤ reduite W f B x := by
  rw [reduite_apply]
  exact le_iInf₂ fun v hv ↦ le_iInf fun hvB ↦ (setLIntegral_mono' hB hvB).trans
    ((setLIntegral_le_lintegral B v).trans (lintegral_balayageMeasure_le hv A x))

private lemma integral_balayageMeasure_compl_eq_zero_of_tsupport_subset {V : Set X}
    (x : X) {φ : C_c(X, ℝ)} (hφ_nonneg : ∀ z, 0 ≤ φ z) (hφV : tsupport φ ⊆ V) :
    ∫ z, φ z ∂(balayageMeasure W Vᶜ x) = 0 := by
  let μ := balayageMeasure W Vᶜ x
  refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_) (integral_nonneg hφ_nonneg)
  rw [zero_add]; have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨pM, hpM, hdom_abs⟩ := exists_continuousPotential_dominating_cc (W := W) φ
  obtain ⟨qK, hqKW, hqK_cont, hqK_pos_fin, hqK_dom⟩ := hpM.exists_dominating
  have hqKWc : qK ∈ finiteContinuousCone W := ⟨hqKW, hqK_cont, fun z ↦ (hqK_pos_fin z).2⟩
  let qx := (qK x).toNNReal; have hqx1 : 0 < qx + 1 := add_pos_of_nonneg_of_pos zero_le zero_lt_one
  let η : ℝ≥0 := ⟨ε / 2, hε2.le⟩ / (qx + 1)
  have hη_pos : 0 < η := div_pos (by exact_mod_cast hε2) hqx1
  obtain ⟨L₁, hL₁, hL₁_dom⟩ := hqK_dom η hη_pos
  obtain ⟨L, hL, hK₀L, ht, _⟩ := exists_compact_tail_lt μ μ
    (integrable_toReal_of_mem_continuousPotentials hpM Vᶜ x)
    (integrable_toReal_of_mem_continuousPotentials hpM Vᶜ x)
    ((φ.hasCompactSupport.union hL₁).insert x) (half_pos hε2)
  obtain ⟨zm, _, hzm_min⟩ := hL.exists_isMinOn ⟨x, hK₀L (mem_insert _ _)⟩
    (continuous_toReal_of_lt_top hqK_cont (fun z ↦ (hqK_pos_fin z).2)).continuousOn
  have hδ₀ : 0 < (η : ℝ) * (qK zm).toReal := mul_pos (NNReal.coe_pos.mpr hη_pos)
    (ENNReal.toReal_pos (hqK_pos_fin zm).1.ne' (hqK_pos_fin zm).2.ne)
  obtain ⟨r₁, hr₁, r₂, hr₂, hbounds, happrox, herr, _⟩ := exists_potential_diff_approx_of_tail_lt
    μ μ (fun p hp ↦ integrable_toReal_of_mem_continuousPotentials hp Vᶜ x)
    (fun p hp ↦ integrable_toReal_of_mem_continuousPotentials hp Vᶜ x)
    hφ_nonneg hpM (fun z ↦ (le_abs_self (φ z)).trans (hdom_abs z)) hL
    ((subset_union_left.trans (subset_insert _ _)).trans hK₀L) hε2 hδ₀ ht ht
  have hL₁L : L₁ ⊆ L := (subset_union_right.trans (subset_insert _ _)).trans hK₀L
  have hdom_Vc : ∀ z ∈ Vᶜ, r₁ z ≤ (r₂ + η • qK) z := fun z hzVc ↦ by
    have hrhs_ne : (r₂ + η • qK) z ≠ ⊤ := ((add_mem_finiteContinuousCone
      ⟨hr₂.mem, hr₂.continuous, hr₂.lt_top⟩ (smul_mem_finiteContinuousCone η hqKWc)).2.2 z).ne
    refine (ENNReal.toReal_le_toReal (hr₁.ne_top z) hrhs_ne).mp ?_
    rw [Pi.add_apply, ENNReal.toReal_add (hr₂.ne_top z)
      ((smul_mem_finiteContinuousCone η hqKWc).2.2 z).ne,
      Pi.smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal]
    suffices (r₁ z).toReal - (r₂ z).toReal ≤ (η : ℝ) * (qK z).toReal by linarith
    by_cases hzL : z ∈ L
    · have hlt := happrox z hzL
      rw [image_eq_zero_of_notMem_tsupport fun hz ↦ hzVc (hφV hz),
        sub_zero, abs_of_nonneg (hbounds z).1] at hlt
      exact hlt.le.trans (mul_le_mul_of_nonneg_left (hzm_min hzL) η.coe_nonneg)
    · exact (hbounds z).2.trans (by
        simpa [ENNReal.toReal_mul] using (ENNReal.toReal_le_toReal (hpM.ne_top z)
          (ENNReal.mul_lt_top ENNReal.coe_lt_top (hqK_pos_fin z).2).ne).mpr
            (hL₁_dom z fun hz ↦ hzL (hL₁L hz)))
  have hred_le : reduite W r₁ Vᶜ x ≤ reduite W r₂ Vᶜ x + (η : ℝ≥0∞) * qK x := by
    have h1 : reduite W r₁ Vᶜ x ≤ reduite W (r₂ + η • qK) Vᶜ x :=
      le_iInf₂ fun v hv ↦ le_iInf fun hvVc ↦
        reduite_le_of_mem hv (fun z hz ↦ (hdom_Vc z hz).trans (hvVc z hz)) x
    rw [reduite_add_of_mem_of_lt_top hr₂.mem (IsBalayageSpace.smul_mem η hqKW)
      (fun z _ ↦ hr₂.lt_top z) (fun z _ ↦ (smul_mem_finiteContinuousCone η hqKWc).2.2 z),
      Pi.add_apply, IsBalayageSpace.reduite_smul, Pi.smul_apply, ENNReal.smul_def,
      smul_eq_mul] at h1
    exact h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (reduite_le_self_of_mem hqKW Vᶜ x) zero_le))
  have hIr_lt : (∫ z, (r₁ z).toReal ∂μ) - (∫ z, (r₂ z).toReal ∂μ) < ε / 2 := by
    rw [integral_balayageMeasure_eq_toReal_reduite hr₁ Vᶜ x,
      integral_balayageMeasure_eq_toReal_reduite hr₂ Vᶜ x]
    have hreal := (ENNReal.toReal_le_toReal
      ((reduite_le_self_of_mem hr₁.mem Vᶜ x).trans_lt (hr₁.lt_top x)).ne
      (ENNReal.add_lt_top.mpr ⟨(reduite_le_self_of_mem hr₂.mem Vᶜ x).trans_lt (hr₂.lt_top x),
        ENNReal.mul_lt_top ENNReal.coe_lt_top (hqK_pos_fin x).2⟩).ne).mpr hred_le
    rw [ENNReal.toReal_add ((reduite_le_self_of_mem hr₂.mem Vᶜ x).trans_lt (hr₂.lt_top x)).ne
      (ENNReal.mul_lt_top ENNReal.coe_lt_top (hqK_pos_fin x).2).ne,
      ENNReal.toReal_mul, ENNReal.coe_toReal] at hreal
    have hdenom_q : (0 : ℝ) < (qx : ℝ) + 1 := by positivity
    have hηq : (η : ℝ) * (qK x).toReal < ε / 2 := by
      rw [show (η : ℝ) = (ε / 2) / ((qx : ℝ) + 1) by rfl,
        ← show (qx : ℝ) = (qK x).toReal from by
          rw [← ENNReal.coe_toNNReal (hqK_pos_fin x).2.ne, ENNReal.coe_toReal]]
      exact (mul_lt_mul_of_pos_left (lt_add_one _) (div_pos hε2 hdenom_q)).trans_eq
        (div_mul_cancel₀ (ε / 2) hdenom_q.ne')
    linarith
  linarith [(le_abs_self _).trans herr]

/-- **Bliedtner–Hansen Theorem II.5.4(2) (concentration on complements of open sets)**: for every
open set $V \subseteq X$ and every $x \in X$, `balayageMeasure W Vᶜ x` assigns measure zero to $V$.
-/
theorem balayageMeasure_compl_apply_eq_zero {V : Set X} (hV : IsOpen V) (x : X) :
    balayageMeasure W Vᶜ x V = 0 := by
  let μ := balayageMeasure W Vᶜ x; rw [hV.measure_eq_iSup_isCompact μ]
  refine iSup₂_eq_bot.mpr fun K hKV ↦ iSup_eq_bot.mpr fun hK ↦ le_bot_iff.mp ?_
  obtain ⟨φ_map, hφ_one, hφ_supp, hφ_subV, hφ_Icc⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK hV hKV
  let φ : C_c(X, ℝ) := ⟨φ_map, hasCompactSupport_def.mpr hφ_supp⟩
  have hφ_nn : ∀ z, 0 ≤ φ z := fun z ↦ (hφ_Icc z).1
  calc
    μ K = ∫⁻ _ in K, 1 ∂μ := by simp
    _ ≤ ∫⁻ z in K, ENNReal.ofReal (φ z) ∂μ := setLIntegral_mono' hK.isClosed.measurableSet
      fun z hzK ↦ by have h1 : φ z = 1 := hφ_one hzK; simp [h1]
    _ ≤ ENNReal.ofReal (∫ z, φ z ∂μ) := (setLIntegral_le_lintegral _ _).trans_eq
      (ofReal_integral_eq_lintegral_ofReal φ.integrable (Eventually.of_forall hφ_nn)).symm
    _ = 0 := by rw [integral_balayageMeasure_compl_eq_zero_of_tsupport_subset x hφ_nn hφ_subV,
      ENNReal.ofReal_zero]

/-- Restricting `balayageMeasure W Vᶜ x` to $V^c$ for open $V$ leaves the measure unchanged. -/
@[simp] theorem restrict_compl_balayageMeasure_compl {V : Set X} (hV : IsOpen V) (x : X) :
    (balayageMeasure W Vᶜ x).restrict Vᶜ = balayageMeasure W Vᶜ x :=
  Measure.restrict_eq_self_of_ae_mem
    (ae_iff.mpr (by simpa using balayageMeasure_compl_apply_eq_zero (W := W) hV x))

/-- Integrating any $f : X \to [0, \infty]$ against `balayageMeasure W Vᶜ x` for open $V$
coincides with integrating $f$ over $V^c$. -/
theorem lintegral_balayageMeasure_compl_eq_setLIntegral_compl {V : Set X} (hV : IsOpen V)
    (f : X → ℝ≥0∞) (x : X) :
    ∫⁻ z, f z ∂(balayageMeasure W Vᶜ x) = ∫⁻ z in Vᶜ, f z ∂(balayageMeasure W Vᶜ x) := by
  rw [restrict_compl_balayageMeasure_compl hV x]

/-- For open $V$, `∫⁻ z, f z ∂(balayageMeasure W Vᶜ x)` depends on $f$ only through $V^c$. -/
theorem lintegral_balayageMeasure_compl_congr_on {V : Set X} (hV : IsOpen V) {f g : X → ℝ≥0∞}
    (hfg : EqOn f g Vᶜ) (x : X) :
    ∫⁻ z, f z ∂(balayageMeasure W Vᶜ x) = ∫⁻ z, g z ∂(balayageMeasure W Vᶜ x) := by
  rw [lintegral_balayageMeasure_compl_eq_setLIntegral_compl hV f x,
    lintegral_balayageMeasure_compl_eq_setLIntegral_compl hV g x,
    setLIntegral_congr_fun hV.isClosed_compl.measurableSet hfg]

end BalayageMeasureProperties
/-! ### Harmonic Functions on Open Sets -/
section HarmonicOn
variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- A function $h : X \to [0, \infty]$ is *harmonic on $U$* with respect to $(X, W)$ if $h$ is
continuous and finite on $U$, and satisfies $\int^- z, h(z)\,d\varepsilon_x^{V^c} = h(x)$ for every
relatively compact open set $V$ with $\overline{V} \subseteq U$ and every $x \in V$. -/
@[expose] def IsBalayageHarmonicOn (W : Set (X → ℝ≥0∞)) [IsBalayageSpace X W] (U : Set X)
    (h : X → ℝ≥0∞) : Prop :=
  ContinuousOn h U ∧ (∀ x ∈ U, h x < ⊤) ∧
    ∀ V : Set X, IsOpen V → IsCompact (closure V) → closure V ⊆ U →
      ∀ x ∈ V, ∫⁻ z, h z ∂(balayageMeasure W Vᶜ x) = h x

/-- Unfolding identity for `IsBalayageHarmonicOn`. -/
lemma isBalayageHarmonicOn_def (W : Set (X → ℝ≥0∞)) [IsBalayageSpace X W] (U : Set X)
    (h : X → ℝ≥0∞) :
    IsBalayageHarmonicOn W U h ↔ ContinuousOn h U ∧ (∀ x ∈ U, h x < ⊤) ∧
      ∀ V : Set X, IsOpen V → IsCompact (closure V) → closure V ⊆ U →
        ∀ x ∈ V, ∫⁻ z, h z ∂(balayageMeasure W Vᶜ x) = h x := Iff.rfl

@[grind =] lemma isBalayageHarmonicOn_iff {W : Set (X → ℝ≥0∞)} [IsBalayageSpace X W]
    {U : Set X} {h : X → ℝ≥0∞} :
    IsBalayageHarmonicOn W U h ↔ ContinuousOn h U ∧ (∀ x ∈ U, h x < ⊤) ∧
      ∀ V : Set X, IsOpen V → IsCompact (closure V) → closure V ⊆ U →
        ∀ x ∈ V, ∫⁻ z, h z ∂(balayageMeasure W Vᶜ x) = h x := Iff.rfl

section BasicAPI
variable {W : Set (X → ℝ≥0∞)} [IsBalayageSpace X W]
/-- A function harmonic on $U$ is continuous on $U$. -/
theorem IsBalayageHarmonicOn.continuousOn {U : Set X} {h : X → ℝ≥0∞}
    (hh : IsBalayageHarmonicOn W U h) :
    ContinuousOn h U := hh.1

/-- A function harmonic on $U$ takes finite values everywhere on $U$. -/
theorem IsBalayageHarmonicOn.lt_top {U : Set X} {h : X → ℝ≥0∞}
    (hh : IsBalayageHarmonicOn W U h) {x : X}
    (hx : x ∈ U) : h x < ⊤ := hh.2.1 x hx

/-- A function harmonic on $U$ is nowhere equal to $\infty$ on $U$. -/
theorem IsBalayageHarmonicOn.ne_top {U : Set X} {h : X → ℝ≥0∞}
    (hh : IsBalayageHarmonicOn W U h) {x : X}
    (hx : x ∈ U) : h x ≠ ⊤ := (hh.lt_top hx).ne

/-- Mean-value invariance of a function harmonic on $U$ on any relatively compact open set $V$ with
$\overline{V} \subseteq U$. -/
theorem IsBalayageHarmonicOn.lintegral_balayageMeasure_eq {U V : Set X} {h : X → ℝ≥0∞}
    (hh : IsBalayageHarmonicOn W U h) (hV : IsOpen V) (hVc : IsCompact (closure V))
    (hVU : closure V ⊆ U) {x : X} (hx : x ∈ V) :
    ∫⁻ z, h z ∂(balayageMeasure W Vᶜ x) = h x := hh.2.2 V hV hVc hVU x hx

/-- If $h$ is harmonic on $U$, then $x \mapsto h(x).\mathrm{toReal}$ is continuous on $U$. -/
theorem IsBalayageHarmonicOn.continuousOn_toReal {U : Set X} {h : X → ℝ≥0∞}
    (hh : IsBalayageHarmonicOn W U h) :
    ContinuousOn (fun x ↦ (h x).toReal) U :=
  ENNReal.continuousOn_toReal.comp hh.continuousOn fun _ hx ↦ (hh.2.1 _ hx).ne

/-- The zero function is harmonic on every subset $U \subseteq X$. -/
theorem isBalayageHarmonicOn_zero (U : Set X) : IsBalayageHarmonicOn W U 0 :=
  ⟨continuousOn_const, fun _ _ ↦ ENNReal.zero_lt_top, fun _ _ _ _ _ _ ↦ by simp⟩

/-- Pointwise sum of two harmonic functions on $U$ (when the first is measurable) is harmonic. -/
theorem IsBalayageHarmonicOn.add {U : Set X} {h₁ h₂ : X → ℝ≥0∞} (hh₁ : IsBalayageHarmonicOn W U h₁)
    (hh₂ : IsBalayageHarmonicOn W U h₂) (hm₁ : Measurable h₁) :
    IsBalayageHarmonicOn W U (h₁ + h₂) := by
  refine ⟨hh₁.continuousOn.add hh₂.continuousOn,
    fun x hx ↦ ENNReal.add_lt_top.mpr ⟨hh₁.2.1 x hx, hh₂.2.1 x hx⟩, fun V hV hVc hVU x hx ↦ ?_⟩
  simp only [Pi.add_apply]
  rw [lintegral_add_left hm₁, hh₁.2.2 V hV hVc hVU x hx, hh₂.2.2 V hV hVc hVU x hx]

/-- Scalar multiple $c \cdot h$ ($c \in \mathbb{R}_{\ge 0}$) of a harmonic function on $U$ is
harmonic on $U$. -/
theorem IsBalayageHarmonicOn.smul {U : Set X} {h : X → ℝ≥0∞}
    (hh : IsBalayageHarmonicOn W U h) (c : ℝ≥0) :
    IsBalayageHarmonicOn W U (c • h) := by
  refine ⟨hh.continuousOn.const_smul c,
    fun x hx ↦ ENNReal.mul_lt_top ENNReal.coe_lt_top (hh.2.1 x hx), fun V hV hVc hVU x hx ↦ ?_⟩
  simp only [Pi.smul_apply, ENNReal.smul_def, smul_eq_mul]
  rw [lintegral_const_mul' (c : ℝ≥0∞) h ENNReal.coe_ne_top, hh.2.2 V hV hVc hVU x hx]

/-- Restriction monotonicity of `IsBalayageHarmonicOn` under $U' \subseteq U$. -/
theorem IsBalayageHarmonicOn.mono {U U' : Set X} {h : X → ℝ≥0∞} (hh : IsBalayageHarmonicOn W U h)
    (hsub : U' ⊆ U) : IsBalayageHarmonicOn W U' h :=
  ⟨hh.continuousOn.mono hsub, fun x hx ↦ hh.2.1 x (hsub hx),
    fun V hV hVc hVU x hx ↦ hh.2.2 V hV hVc (hVU.trans hsub) x hx⟩
end BasicAPI

section SecondCountableAPI
variable [SecondCountableTopology X] {W : Set (X → ℝ≥0∞)} [IsBalayageSpace X W]
/-- Exterior set-integral mean-value identity for a harmonic function on $U$. -/
theorem IsBalayageHarmonicOn.setLIntegral_balayageMeasure_eq {U V : Set X} {h : X → ℝ≥0∞}
    (hh : IsBalayageHarmonicOn W U h) (hV : IsOpen V) (hVc : IsCompact (closure V))
    (hVU : closure V ⊆ U) {x : X} (hx : x ∈ V) :
    ∫⁻ z in Vᶜ, h z ∂(balayageMeasure W Vᶜ x) = h x := by
  rw [← lintegral_balayageMeasure_compl_eq_setLIntegral_compl hV h x,
    hh.lintegral_balayageMeasure_eq hV hVc hVU hx]

/-- Bochner mean-value identity for a measurable harmonic function finite on $V^c$. -/
theorem IsBalayageHarmonicOn.integral_toReal_balayageMeasure_eq {U V : Set X} {h : X → ℝ≥0∞}
    (hh : IsBalayageHarmonicOn W U h) (hm : Measurable h) (hV : IsOpen V)
    (hVc : IsCompact (closure V))
    (hVU : closure V ⊆ U) (hfin : ∀ z ∈ Vᶜ, h z < ⊤) {x : X} (hx : x ∈ V) :
    ∫ z, (h z).toReal ∂(balayageMeasure W Vᶜ x) = (h x).toReal := by
  have hae : ∀ᵐ z ∂(balayageMeasure W Vᶜ x), h z < ⊤ := by
    have hmem : ∀ᵐ z ∂(balayageMeasure W Vᶜ x), z ∈ Vᶜ := by
      rw [ae_iff]; simpa using balayageMeasure_compl_apply_eq_zero (W := W) hV x
    filter_upwards [hmem] with z hz using hfin z hz
  rw [integral_toReal hm.aemeasurable hae, hh.lintegral_balayageMeasure_eq hV hVc hVU hx]
end SecondCountableAPI
end HarmonicOn

end

end PaperLib.MeasureTheory
