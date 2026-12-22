module

public import PaperLib.Probability.EmpiricalProcess.Generalization
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Coordinate-Lipschitz Covering Numbers and Rademacher Complexity Rates

Pointwise separability from finite uniform covering numbers, coordinate-Lipschitz function classes
(`IsCoordLipschitzClass`), Kolmogorov–Tikhomirov $L^\infty$ covering-number bounds via McShane
extension and grid-tree quantization, Euclidean specializations, Gottlieb–Kontorovich–Krauthgamer /
Dudley Rademacher complexity rates across dimensions $d = 1$, $d = 2$, and $d \ge 3$, and
Khintchine sharpness witnesses.

## Main declarations

- `ProbabilityTheory.hasCountablePointwiseDense_of_supCoveringNumber_lt_top`
- `ProbabilityTheory.IsCoordLipschitzClass`,
  `ProbabilityTheory.supCoveringNumber_le_of_isCoordLipschitzClass`,
  `ProbabilityTheory.IsCoordLipschitzClass.hasCountablePointwiseDense`
- `ProbabilityTheory.isCoordLipschitzClass_of_lipschitzOnEuclidean`,
  `ProbabilityTheory.isCoordLipschitzClass_of_lipschitz_euclideanSubtype`,
  `ProbabilityTheory.supCoveringNumber_le_of_lipschitzOnEuclidean`,
  `ProbabilityTheory.supCoveringNumber_le_of_lipschitz_euclideanSubtype`
- `ProbabilityTheory.lipschitzRadConst`, `ProbabilityTheory.lipschitzRadConst1`,
  `ProbabilityTheory.lipschitzRadConst2`, and Rademacher complexity rate bounds in $d \ge 3, 1, 2$
- `ProbabilityTheory.exists_lipschitz_rademacher_dim_one_lower_bound`,
  `ProbabilityTheory.exists_lipschitz_euclidean_dim_three_witness`

## References

* Jesse Friedbaum, Sudarshan Adiga, Ravi Tandon, *Trustworthy Actionable Perturbations*,
  arXiv:2405.11195 (2024) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Pointwise Separability from Finite Uniform Covering Numbers -/
section PointwiseSeparable

/-- Any function class `ℱ ⊆ ℝ^α` whose global uniform `(k + 1)⁻¹`-covering numbers are finite for
every `k : ℕ` admits a countable pointwise-dense subclass. -/
theorem hasCountablePointwiseDense_of_supCoveringNumber_lt_top {α : Type*} {ℱ : Set (α → ℝ)}
    (hcov : ∀ k : ℕ, supCoveringNumber (Set.univ : Set α) (1 / ((k : ℝ) + 1)) ℱ < ⊤) :
    HasCountablePointwiseDense ℱ := by
  rcases ℱ.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩; · exact hasCountablePointwiseDense_empty
  classical
  have hex : ∀ k : ℕ, ∃ 𝒩 : Finset (α → ℝ), IsSupNet Set.univ (1 / ((k : ℝ) + 1)) ℱ 𝒩 := fun k ↦ by
    by_contra hnone; push Not at hnone
    exact (hcov k).ne ((supCoveringNumber_def ..).trans
      (iInf_eq_top.mpr fun 𝒩 ↦ iInf_eq_top.mpr fun h𝒩 ↦ False.elim (hnone 𝒩 h𝒩)))
  choose 𝒩 h𝒩 using hex
  let Near : ℕ → (α → ℝ) → Prop := fun k g ↦ ∃ f ∈ ℱ, ∀ x : α, |f x - g x| ≤ 1 / ((k : ℝ) + 1)
  let rep : ℕ → (α → ℝ) → (α → ℝ) := fun k g ↦ if h : Near k g then h.choose else f₀
  have hrep_mem : ∀ k g, rep k g ∈ ℱ := fun k g ↦ by
    by_cases h : Near k g <;> simp only [rep, h, ↓reduceDIte]; exacts [h.choose_spec.1, hf₀]
  refine ⟨⋃ k : ℕ, rep k '' (𝒩 k : Set (α → ℝ)),
    iUnion_subset fun k _ ⟨g, _, h⟩ ↦ h ▸ hrep_mem k g,
    countable_iUnion fun k ↦ ((𝒩 k).finite_toSet.image (rep k)).countable, fun f hf ↦ ?_⟩
  choose g hg_mem hg_dist using fun k ↦ h𝒩 k f hf
  have ht0 : Tendsto (fun k : ℕ ↦ 2 * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
  refine ⟨fun k ↦ rep k (g k), fun k ↦ mem_iUnion.mpr ⟨k, mem_image_of_mem _ (hg_mem k)⟩,
    fun x ↦ tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) ht0⟩
  have hnear : Near k (g k) := ⟨f, hf, fun z ↦ hg_dist k z (mem_univ z)⟩
  have h1 : |rep k (g k) x - g k x| ≤ 1 / ((k : ℝ) + 1) := by
    simp only [rep, hnear, ↓reduceDIte]; exact hnear.choose_spec.2 x
  rw [Real.norm_eq_abs, abs_sub_comm (rep k (g k) x)]
  exact ((abs_sub_le (f x) (g k x) _).trans (add_le_add (hg_dist k x (mem_univ x))
    (abs_sub_comm (g k x) _ ▸ h1))).trans_eq (by ring)

end PointwiseSeparable

/-! ### 2. Coordinate-Lipschitz Classes & Kolmogorov–Tikhomirov Covering Numbers -/
section CoordLipschitz

/-- A real-valued function class `ℱ ⊆ ℝ^α` is `(R, M, L)`-coordinate-Lipschitz on `Ω ⊆ α` with
respect to `coord : α → Fin d → ℝ` if `coord` maps `Ω` into `[-R, R]^d`, every `f ∈ ℱ` is bounded
by `M` on `Ω`, and every `f ∈ ℱ` is `L`-Lipschitz on `Ω` in the `ℓ¹` coordinate semi-metric. -/
def IsCoordLipschitzClass {α : Type*} {d : ℕ} (coord : α → Fin d → ℝ) (Ω : Set α)
    (R M L : ℝ) (ℱ : Set (α → ℝ)) : Prop :=
  (∀ x ∈ Ω, ∀ j : Fin d, |coord x j| ≤ R) ∧ (∀ f ∈ ℱ, ∀ x ∈ Ω, |f x| ≤ M) ∧
    (∀ f ∈ ℱ, ∀ x ∈ Ω, ∀ y ∈ Ω, |f x - f y| ≤ L * ∑ j : Fin d, |coord x j - coord y j|)

/-- Definitional expansion of `IsCoordLipschitzClass`. -/
theorem isCoordLipschitzClass_def {α : Type*} {d : ℕ} (coord : α → Fin d → ℝ) (Ω : Set α)
    (R M L : ℝ) (ℱ : Set (α → ℝ)) :
    IsCoordLipschitzClass coord Ω R M L ℱ =
      ((∀ x ∈ Ω, ∀ j : Fin d, |coord x j| ≤ R) ∧ (∀ f ∈ ℱ, ∀ x ∈ Ω, |f x| ≤ M) ∧
        (∀ f ∈ ℱ, ∀ x ∈ Ω, ∀ y ∈ Ω,
          |f x - f y| ≤ L * ∑ j : Fin d, |coord x j - coord y j|)) := by rfl

@[simp] theorem isCoordLipschitzClass_iff {α : Type*} {d : ℕ} {coord : α → Fin d → ℝ}
    {Ω : Set α} {R M L : ℝ} {ℱ : Set (α → ℝ)} :
    IsCoordLipschitzClass coord Ω R M L ℱ ↔
      (∀ x ∈ Ω, ∀ j : Fin d, |coord x j| ≤ R) ∧ (∀ f ∈ ℱ, ∀ x ∈ Ω, |f x| ≤ M) ∧
        (∀ f ∈ ℱ, ∀ x ∈ Ω, ∀ y ∈ Ω,
          |f x - f y| ≤ L * ∑ j : Fin d, |coord x j - coord y j|) := by rfl

/-- Subclasses of an `(R, M, L)`-coordinate-Lipschitz class inherit the same parameters. -/
theorem IsCoordLipschitzClass.mono_set {α : Type*} {d : ℕ} {coord : α → Fin d → ℝ} {Ω : Set α}
    {R M L : ℝ} {ℱ 𝒢 : Set (α → ℝ)} (hℱ : IsCoordLipschitzClass coord Ω R M L ℱ)
    (hsub : 𝒢 ⊆ ℱ) : IsCoordLipschitzClass coord Ω R M L 𝒢 :=
  ⟨hℱ.1, fun f hf ↦ hℱ.2.1 f (hsub hf), fun f hf ↦ hℱ.2.2 f (hsub hf)⟩

/-- Pointwise negation preserves `IsCoordLipschitzClass`. -/
theorem IsCoordLipschitzClass.neg {α : Type*} {d : ℕ} {coord : α → Fin d → ℝ} {Ω : Set α}
    {R M L : ℝ} {ℱ : Set (α → ℝ)} (hℱ : IsCoordLipschitzClass coord Ω R M L ℱ) :
    IsCoordLipschitzClass coord Ω R M L ((-·) '' ℱ) := by
  refine ⟨hℱ.1, fun _ ⟨f, hf, h⟩ x hx ↦ h ▸ by simpa using hℱ.2.1 f hf x hx, ?_⟩
  rintro _ ⟨f, hf, rfl⟩ x hx y hy
  have heq : |(-f) x - (-f) y| = |f x - f y| := by
    simp only [Pi.neg_apply]; rw [← neg_sub, abs_neg]; congr 1; ring
  exact heq.trans_le (hℱ.2.2 f hf x hx y hy)

/-- Binary unions preserve `IsCoordLipschitzClass` with shared parameters. -/
theorem IsCoordLipschitzClass.union {α : Type*} {d : ℕ} {coord : α → Fin d → ℝ} {Ω : Set α}
    {R M L : ℝ} {ℱ 𝒢 : Set (α → ℝ)} (hℱ : IsCoordLipschitzClass coord Ω R M L ℱ)
    (h𝒢 : IsCoordLipschitzClass coord Ω R M L 𝒢) :
    IsCoordLipschitzClass coord Ω R M L (ℱ ∪ 𝒢) :=
  ⟨hℱ.1, fun f hf ↦ hf.elim (hℱ.2.1 f) (h𝒢.2.1 f), fun f hf ↦ hf.elim (hℱ.2.2 f) (h𝒢.2.2 f)⟩

/-- Adjoining the zero function preserves `IsCoordLipschitzClass` when `0 ≤ M` and `0 ≤ L`. -/
theorem IsCoordLipschitzClass.insert_zero {α : Type*} {d : ℕ} {coord : α → Fin d → ℝ}
    {Ω : Set α} {R M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L) {ℱ : Set (α → ℝ)}
    (hℱ : IsCoordLipschitzClass coord Ω R M L ℱ) :
    IsCoordLipschitzClass coord Ω R M L (insert 0 ℱ) :=
  ⟨hℱ.1, fun f hf x hx ↦ hf.elim (fun h ↦ by simpa [h] using hM) (fun h ↦ hℱ.2.1 f h x hx),
    fun f hf x hx y hy ↦ hf.elim
      (fun h ↦ by simpa [h] using mul_nonneg hL (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
      (fun h ↦ hℱ.2.2 f h x hx y hy)⟩

private def mcshaneExt {α : Type*} {d : ℕ} (coord : α → Fin d → ℝ) (Ω : Set α) (M L : ℝ)
    (f : α → ℝ) (u : Fin d → ℝ) : ℝ :=
  max (-M) (min M (sInf ((fun y ↦ f y + L * ∑ j : Fin d, |u j - coord y j|) '' Ω)))

private lemma mcshaneExt_props {α : Type*} {d : ℕ} {coord : α → Fin d → ℝ} {Ω : Set α}
    (hΩ : Ω.Nonempty) {R M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L) {ℱ : Set (α → ℝ)}
    (hℱ : IsCoordLipschitzClass coord Ω R M L ℱ) {f : α → ℝ} (hf : f ∈ ℱ) :
    (∀ u, |mcshaneExt coord Ω M L f u| ≤ M) ∧
      (∀ x ∈ Ω, mcshaneExt coord Ω M L f (coord x) = f x) ∧
      (∀ u v, |mcshaneExt coord Ω M L f u - mcshaneExt coord Ω M L f v| ≤
        L * ∑ j : Fin d, |u j - v j|) := by
  let S : (Fin d → ℝ) → Set ℝ := fun w ↦ (fun y ↦ f y + L * ∑ j : Fin d, |w j - coord y j|) '' Ω
  have hbdd : ∀ w, BddBelow (S w) := fun w ↦ ⟨-M, fun _ ⟨y, hy, hr⟩ ↦ hr ▸ by
    linarith [(abs_le.mp (hℱ.2.1 f hf y hy)).1,
      mul_nonneg hL (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ abs_nonneg (w j - coord y j))]⟩
  refine ⟨fun u ↦ abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩,
    fun x hx ↦ ?_, fun u v ↦ ?_⟩
  · have hle : sInf (S (coord x)) ≤ f x := csInf_le (hbdd _) ⟨x, hx, by simp⟩
    have hge : f x ≤ sInf (S (coord x)) := le_csInf (hΩ.image _) fun _ ⟨y, hy, hr⟩ ↦
      hr ▸ by linarith [(le_abs_self (f x - f y)).trans (hℱ.2.2 f hf x hx y hy)]
    have hfx := abs_le.mp (hℱ.2.1 f hf x hx)
    dsimp [mcshaneExt]; rw [le_antisymm hle hge, min_eq_right hfx.2, max_eq_right hfx.1]
  · have hclamp : ∀ a b : ℝ, |max (-M) (min M a) - max (-M) (min M b)| ≤ |a - b| := fun a b ↦ by
      simp only [max_def, min_def]
      split_ifs <;> (rw [abs_le]; exact ⟨by linarith [le_abs_self (a - b), neg_le_abs (a - b)],
        by linarith [le_abs_self (a - b), neg_le_abs (a - b)]⟩)
    have hhalf : ∀ w₁ w₂ : Fin d → ℝ,
        sInf (S w₁) - sInf (S w₂) ≤ L * ∑ j : Fin d, |w₁ j - w₂ j| := fun w₁ w₂ ↦ by
      rw [sub_le_comm]; refine le_csInf (s := S w₂) (hΩ.image _) fun _ ⟨y, hy, hr⟩ ↦ ?_
      subst hr; rw [sub_le_iff_le_add]
      refine (csInf_le (hbdd w₁) (mem_image_of_mem _ hy)).trans ?_
      have htri : L * ∑ j : Fin d, |w₁ j - coord y j| ≤
          L * ∑ j : Fin d, |w₂ j - coord y j| + L * ∑ j : Fin d, |w₁ j - w₂ j| := by
        rw [← mul_add, ← Finset.sum_add_distrib]
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ ↦ by linarith [abs_sub_le (w₁ j) (w₂ j) (coord y j)]) hL
      linarith
    exact (hclamp (sInf (S u)) (sInf (S v))).trans (abs_sub_le_iff.mpr ⟨hhalf u v,
      (hhalf v u).trans_eq (congrArg (L * ·) (Finset.sum_congr rfl fun _ _ ↦ abs_sub_comm ..))⟩)

private lemma floor_div_sub_mem_Icc {a b δ : ℝ} (hδ : 0 < δ) (hab : |a - b| ≤ δ) :
    -1 ≤ ⌊a / δ⌋ - ⌊b / δ⌋ ∧ ⌊a / δ⌋ - ⌊b / δ⌋ ≤ 1 := by
  have h1 : a / δ - b / δ ≤ 1 :=
    (sub_div a b δ).symm.trans_le ((div_le_one hδ).mpr ((le_abs_self _).trans hab))
  have h2 : b / δ - a / δ ≤ 1 := (sub_div b a δ).symm.trans_le
    ((div_le_one hδ).mpr ((abs_sub_comm a b ▸ le_abs_self (b - a)).trans hab))
  have hlt1 : (⌊a / δ⌋ : ℝ) < ((⌊b / δ⌋ + 2 : ℤ) : ℝ) := by
    push_cast; linarith [Int.floor_le (a / δ), Int.lt_floor_add_one (b / δ)]
  have hlt2 : (⌊b / δ⌋ : ℝ) < ((⌊a / δ⌋ + 2 : ℤ) : ℝ) := by
    push_cast; linarith [Int.floor_le (b / δ), Int.lt_floor_add_one (a / δ)]
  have hi1 := Int.cast_lt.mp hlt1; have hi2 := Int.cast_lt.mp hlt2; omega

/-- Kolmogorov–Tikhomirov $L^\infty$ covering-number bound for `(R, M, L)`-coordinate-Lipschitz
function classes on any subset `Ω ⊆ α`. -/
theorem supCoveringNumber_le_of_isCoordLipschitzClass {α : Type*} {d : ℕ}
    {coord : α → Fin d → ℝ} {Ω : Set α} {R M L : ℝ} (hR : 0 ≤ R) (hM : 0 < M) (hL : 0 ≤ L)
    {ℱ : Set (α → ℝ)} (hℱ : IsCoordLipschitzClass coord Ω R M L ℱ) {ε : ℝ} (hε : 0 < ε) :
    supCoveringNumber Ω ε ℱ ≤
      ENNReal.ofReal ((4 * M / ε + 5) * (3 : ℝ) ^ ((⌈4 * R * L * (d : ℝ) / ε⌉₊ + 1) ^ d)) := by
  classical
  let K : ℕ := ⌈4 * R * L * (d : ℝ) / ε⌉₊ + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  have hbound_ge_one : 1 ≤ (4 * M / ε + 5) * (3 : ℝ) ^ (K ^ d) := by
    have h1 : 1 ≤ 4 * M / ε + 5 := by linarith [div_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hM) hε]
    nlinarith [show (1 : ℝ) ≤ (3 : ℝ) ^ (K ^ d) from one_le_pow₀ (by norm_num)]
  rcases Ω.eq_empty_or_nonempty with rfl | hΩ
  · have hnet : IsSupNet (∅ : Set α) ε ℱ {(0 : α → ℝ)} :=
      fun _ _ ↦ ⟨0, Finset.mem_singleton_self 0, fun _ hx ↦ False.elim hx⟩
    exact (ENat.toENNReal_mono hnet.supCoveringNumber_le_card).trans (by
      simp only [Finset.card_singleton, Nat.cast_one, ENat.toENNReal_one, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hbound_ge_one)
  have hNeZeroK : NeZero K := ⟨hK_pos.ne'⟩
  let ηg : ℝ := ε / (2 * (L * (d : ℝ) + 1))
  have hηg_pos : 0 < ηg := div_pos hε (by positivity)
  let w : ℝ := (2 * R + ηg) / (K : ℝ)
  have hw_pos : 0 < w := div_pos (by linarith) (Nat.cast_pos.mpr hK_pos)
  have hKw : (K : ℝ) * w = 2 * R + ηg := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hK_pos.ne')
  have hLdw_le : L * ((d : ℝ) * w) ≤ ε / 2 := by
    have h1 : 2 * R * L * (d : ℝ) ≤ (⌈4 * R * L * (d : ℝ) / ε⌉₊ : ℝ) * (ε / 2) := by
      have := (div_le_iff₀ hε).mp (Nat.le_ceil (4 * R * L * (d : ℝ) / ε)); linarith
    have h2 : L * (d : ℝ) * ηg ≤ ε / 2 := by
      dsimp [ηg]; rw [mul_div_assoc', div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
    rw [show L * ((d : ℝ) * w) = (2 * R * L * (d : ℝ) + L * (d : ℝ) * ηg) / (K : ℝ) by
      dsimp [w]; ring, div_le_iff₀ (Nat.cast_pos.mpr hK_pos)]
    dsimp [K]; push_cast; linarith
  let gridPt : (Fin d → Fin K) → Fin d → ℝ := fun m j ↦ -R + ((m j : ℕ) : ℝ) * w
  let cellIdx : ℝ → Fin K := fun t ↦
    if ht : |t| ≤ R then ⟨⌊(t + R) / w⌋₊, (Nat.floor_lt (div_nonneg (by linarith [(abs_le.mp ht).1])
      hw_pos.le)).mpr ((div_lt_iff₀ hw_pos).mpr (by linarith [(abs_le.mp ht).2, hKw]))⟩
    else ⟨0, hK_pos⟩
  have hcell_dist : ∀ t : ℝ, |t| ≤ R → |t - (-R + ((cellIdx t : ℕ) : ℝ) * w)| ≤ w := fun t ht ↦ by
    simp only [cellIdx, ht, ↓reduceDIte]; rw [abs_le]
    have hq_nn : 0 ≤ (t + R) / w := div_nonneg (by linarith [(abs_le.mp ht).1]) hw_pos.le
    have hlo : (t + R) / w < (⌊(t + R) / w⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hhi : (⌊(t + R) / w⌋₊ : ℝ) ≤ (t + R) / w := Nat.floor_le hq_nn
    have hlo_mul : t + R < (⌊(t + R) / w⌋₊ : ℝ) * w + w := by
      linarith [(div_lt_iff₀ hw_pos).mp hlo,
        show ((⌊(t + R) / w⌋₊ : ℝ) + 1) * w = (⌊(t + R) / w⌋₊ : ℝ) * w + w by ring]
    have hhi_mul : (⌊(t + R) / w⌋₊ : ℝ) * w ≤ t + R := (le_div_iff₀ hw_pos).mp hhi
    exact ⟨by linarith [hhi_mul, hw_pos], by linarith [hlo_mul, hw_pos]⟩
  let cell : α → Fin d → Fin K := fun x j ↦ cellIdx (coord x j)
  have hex_j : ∀ m : {m : Fin d → Fin K // m ≠ 0}, ∃ j : Fin d, (m.val j : ℕ) ≠ 0 := fun m ↦ by
    by_contra hall; push Not at hall; exact m.property (funext fun j ↦ Fin.ext
        (by simpa using hall j))
  let j₀ : {m : Fin d → Fin K // m ≠ 0} → Fin d := fun m ↦ (hex_j m).choose
  let parent : {m : Fin d → Fin K // m ≠ 0} → (Fin d → Fin K) := fun m j ↦
    if j = j₀ m then ⟨(m.val (j₀ m) : ℕ) - 1, lt_of_lt_of_le
      (Nat.sub_lt (Nat.pos_of_ne_zero (hex_j m).choose_spec) zero_lt_one) (m.val (j₀ m)).isLt.le⟩
    else m.val j
  have hparent_sum : ∀ m : {m : Fin d → Fin K // m ≠ 0},
      ∑ j : Fin d, (parent m j : ℕ) + 1 = ∑ j : Fin d, (m.val j : ℕ) := fun m ↦ by
    have hj_pos : 0 < (m.val (j₀ m) : ℕ) := Nat.pos_of_ne_zero (hex_j m).choose_spec
    have hs1 :=
      (Finset.add_sum_erase Finset.univ (fun j ↦ (parent m j : ℕ)) (Finset.mem_univ (j₀ m))).symm
    have hs2 :=
      (Finset.add_sum_erase Finset.univ (fun j ↦ (m.val j : ℕ)) (Finset.mem_univ (j₀ m))).symm
    have her : ∑ j ∈ Finset.univ.erase (j₀ m), (parent m j : ℕ) =
        ∑ j ∈ Finset.univ.erase (j₀ m), (m.val j : ℕ) :=
      Finset.sum_congr rfl fun j hj ↦ by simp [parent, Finset.ne_of_mem_erase hj]
    have hv : (parent m (j₀ m) : ℕ) = (m.val (j₀ m) : ℕ) - 1 := by simp [parent]
    omega
  have hparent_dist : ∀ m : {m : Fin d → Fin K // m ≠ 0},
      L * ∑ j : Fin d, |gridPt m.val j - gridPt (parent m) j| ≤ ε / 2 := fun m ↦ by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := mod_cast (Fin.pos_iff_nonempty.mpr ⟨j₀ m⟩)
    have hj_pos : 1 ≤ (m.val (j₀ m) : ℕ) := Nat.pos_of_ne_zero (hex_j m).choose_spec
    have hsum_eq : ∑ j : Fin d, |gridPt m.val j - gridPt (parent m) j| = w := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (j₀ m))]
      have hrest : ∑ j ∈ Finset.univ.erase (j₀ m), |gridPt m.val j - gridPt (parent m) j| = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [gridPt, parent, Finset.ne_of_mem_erase hj]
      have hp : ((parent m (j₀ m) : ℕ) : ℝ) = ((m.val (j₀ m) : ℕ) : ℝ) - 1 := by
        simp [parent, Nat.cast_sub hj_pos]
      have hhead : |gridPt m.val (j₀ m) - gridPt (parent m) (j₀ m)| = w := by
        dsimp [gridPt]; rw [hp, show -R + ((m.val (j₀ m) : ℕ) : ℝ) * w -
          (-R + (((m.val (j₀ m) : ℕ) : ℝ) - 1) * w) = w by ring, abs_of_nonneg hw_pos.le]
      rw [hhead, hrest, add_zero]
    rw [hsum_eq]; exact (mul_le_mul_of_nonneg_left (by nlinarith) hL).trans hLdw_le
  set B : ℕ := ⌈2 * M / ε⌉₊
  let RootSet : Finset ℤ := Finset.Icc (-(B : ℤ)) (B : ℤ)
  let ValidQ : ((Fin d → Fin K) → ℤ) → Prop := fun q ↦ q 0 ∈ RootSet ∧
    ∀ m : {m : Fin d → Fin K // m ≠ 0}, -1 ≤ q m.val - q (parent m) ∧ q m.val - q (parent m) ≤ 1
  let Code := {z : ℤ // z ∈ RootSet} × ({m : Fin d → Fin K // m ≠ 0} → Fin 3)
  let enc : {q : (Fin d → Fin K) → ℤ // ValidQ q} → Code := fun q ↦
    (⟨q.val 0, q.property.1⟩, fun m ↦
      ⟨(q.val m.val - q.val (parent m) + 1).toNat, by have := q.property.2 m; omega⟩)
  have henc_inj : Function.Injective enc := by
    intro q₁ q₂ heq
    have h0 : q₁.val 0 = q₂.val 0 := congrArg (fun c : Code ↦ c.1.val) heq
    have hstep : ∀ m : {m : Fin d → Fin K // m ≠ 0},
        q₁.val m.val - q₁.val (parent m) = q₂.val m.val - q₂.val (parent m) := fun m ↦ by
      have hm := congrArg (fun c : Code ↦ (c.2 m : ℕ)) heq
      dsimp [enc] at hm; have := q₁.property.2 m; have := q₂.property.2 m; omega
    have hind : ∀ s : ℕ, ∀ m : Fin d → Fin K, ∑ j : Fin d, (m j : ℕ) = s → q₁.val m = q₂.val m := by
      intro s; induction s using Nat.strong_induction_on with
      | _ s ih =>
        intro m hs; by_cases hm0 : m = 0
        · subst hm0; exact h0
        · have hp := hparent_sum ⟨m, hm0⟩; dsimp at hp
          linarith [ih _ (by omega) (parent ⟨m, hm0⟩) rfl, hstep ⟨m, hm0⟩]
    exact Subtype.ext (funext fun m ↦ hind _ m rfl)
  let instFT : Fintype {q : (Fin d → Fin K) → ℤ // ValidQ q} := Fintype.ofInjective enc henc_inj
  let 𝒩 : Finset (α → ℝ) := (@Finset.univ _ instFT).image (fun q x ↦ (ε / 2) * (q.val (cell x) : ℝ))
  have hε2_pos : 0 < ε / 2 := half_pos hε
  have hnet : IsSupNet Ω ε ℱ 𝒩 := by
    intro f hf; obtain ⟨hmc_bdd, hmc_eq, hmc_lip⟩ := mcshaneExt_props hΩ hM.le hL hℱ hf
    let fext := mcshaneExt coord Ω M L f
    let qf : (Fin d → Fin K) → ℤ := fun m ↦ ⌊fext (gridPt m) / (ε / 2)⌋
    have hqf : ValidQ qf := by
      refine ⟨Finset.mem_Icc.mpr ?_, fun m ↦ floor_div_sub_mem_Icc hε2_pos
        ((hmc_lip (gridPt m.val) (gridPt (parent m))).trans (hparent_dist m))⟩
      have hdiv_le : |fext (gridPt 0) / (ε / 2)| ≤ (B : ℝ) := by
        rw [abs_div, abs_of_pos hε2_pos]
        exact (div_le_div_of_nonneg_right (hmc_bdd (gridPt 0)) hε2_pos.le).trans
          ((show M / (ε / 2) = 2 * M / ε by ring) ▸ Nat.le_ceil _)
      have hlu := abs_le.mp hdiv_le
      have hlo : ((-(B : ℤ) : ℤ) : ℝ) < ((qf 0 + 1 : ℤ) : ℝ) := by
        dsimp [qf]; push_cast; linarith [Int.lt_floor_add_one (fext (gridPt 0) / (ε / 2)), hlu.1]
      have hhi : (qf 0 : ℝ) ≤ ((B : ℤ) : ℝ) :=
        (Int.floor_le (fext (gridPt 0) / (ε / 2))).trans (by exact_mod_cast hlu.2)
      exact ⟨by linarith [Int.cast_lt.mp hlo], Int.cast_le.mp hhi⟩
    refine ⟨fun x ↦ (ε / 2) * (qf (cell x) : ℝ),
      Finset.mem_image_of_mem _ (@Finset.mem_univ _ instFT ⟨qf, hqf⟩), fun x hx ↦ ?_⟩
    have hcell_lip : |fext (coord x) - fext (gridPt (cell x))| ≤ ε / 2 :=
      (hmc_lip (coord x) (gridPt (cell x))).trans <|
        (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun j _ ↦
          hcell_dist (coord x j) (hℱ.1 x hx j)).trans_eq (by simp)) hL).trans hLdw_le
    have hquant : |fext (gridPt (cell x)) - (ε / 2) * (qf (cell x) : ℝ)| ≤ ε / 2 := by
      have hlo := (le_div_iff₀ hε2_pos).mp (Int.floor_le (fext (gridPt (cell x)) / (ε / 2)))
      have hhi := (div_lt_iff₀ hε2_pos).mp (Int.lt_floor_add_one (fext (gridPt (cell x)) / (ε / 2)))
      dsimp [qf]; rw [abs_le]; exact ⟨by linarith, by linarith⟩
    rw [← hmc_eq x hx]; exact (abs_sub_le _ (fext (gridPt (cell x))) _).trans (by linarith)
  have hcard : (𝒩.card : ℝ) ≤ (4 * M / ε + 5) * (3 : ℝ) ^ (K ^ d) := by
    have hroot : RootSet.card = 2 * B + 1 := by dsimp [RootSet]; rw [Int.card_Icc]; omega
    have hsub_card : Fintype.card {m : Fin d → Fin K // m ≠ 0} ≤ K ^ d :=
      (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans_eq (by simp)
    have hcode : Fintype.card Code ≤ (2 * B + 1) * 3 ^ (K ^ d) := by
      dsimp [Code]
      rw [Fintype.card_prod, Fintype.card_coe, hroot, Fintype.card_fun, Fintype.card_fin]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hsub_card)
    have hnat : (𝒩.card : ℝ) ≤ ((2 * B + 1 : ℕ) : ℝ) * (3 : ℝ) ^ (K ^ d) := by
      exact_mod_cast (Finset.card_image_le.trans
        ((@Fintype.card_le_of_injective _ _ instFT _ enc henc_inj).trans hcode))
    have hB_lt : (B : ℝ) < 2 * M / ε + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2B : ((2 * B + 1 : ℕ) : ℝ) ≤ 4 * M / ε + 5 := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
        show 4 * M / ε = 2 * (2 * M / ε) by ring]; linarith
    exact hnat.trans (mul_le_mul_of_nonneg_right h2B (by positivity))
  exact (ENat.toENNReal_mono hnet.supCoveringNumber_le_card).trans (by
    rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hcard)

/-- Any global `(R, M, L)`-coordinate-Lipschitz class on `Set.univ` with `0 ≤ R`, `0 < M`, and
`0 ≤ L` admits a countable pointwise-dense subclass. -/
theorem IsCoordLipschitzClass.hasCountablePointwiseDense {α : Type*} {d : ℕ}
    {coord : α → Fin d → ℝ} {R M L : ℝ} (hR : 0 ≤ R) (hM : 0 < M) (hL : 0 ≤ L)
    {ℱ : Set (α → ℝ)} (hℱ : IsCoordLipschitzClass coord Set.univ R M L ℱ) :
    HasCountablePointwiseDense ℱ :=
  hasCountablePointwiseDense_of_supCoveringNumber_lt_top fun _ ↦
    ENat.toENNReal_lt_top.mp
      ((supCoveringNumber_le_of_isCoordLipschitzClass hR hM hL hℱ (by positivity)).trans_lt
        ENNReal.ofReal_lt_top)

end CoordLipschitz

/-! ### 3. Euclidean Specialization -/
section Euclidean

private lemma euclidean_coord_abs_le {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    |x.ofLp j| ≤ ‖x‖ := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  rw [show (x.ofLp j) ^ 2 = ‖x.ofLp j‖ ^ 2 by rw [Real.norm_eq_abs, sq_abs]]
  exact Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖x.ofLp i‖) (Finset.mem_univ j)

private lemma euclidean_dist_le_sum_abs {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    dist x y ≤ ∑ j : Fin d, |x.ofLp j - y.ofLp j| := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  rw [sq, Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [PiLp.sub_apply, Real.norm_eq_abs, sq]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun k : Fin d ↦ |x.ofLp k - y.ofLp k|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)) (abs_nonneg _)

/-- Bounded Lipschitz function classes on a subset `Ω ⊆ EuclideanSpace ℝ (Fin d)` of norm radius
at most `R` satisfy `IsCoordLipschitzClass` in standard coordinates. -/
theorem isCoordLipschitzClass_of_lipschitzOnEuclidean {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {R M L : ℝ} (hΩ : ∀ x ∈ Ω, ‖x‖ ≤ R)
    {ℱ : Set (EuclideanSpace ℝ (Fin d) → ℝ)} (hbdd : ∀ f ∈ ℱ, ∀ x ∈ Ω, |f x| ≤ M)
    (hlip : ∀ f ∈ ℱ, ∀ x ∈ Ω, ∀ y ∈ Ω, |f x - f y| ≤ L * dist x y) :
    IsCoordLipschitzClass (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp) Ω R M L ℱ := by
  refine ⟨fun x hx j ↦ (euclidean_coord_abs_le x j).trans (hΩ x hx), hbdd, fun f hf x hx y hy ↦ ?_⟩
  rcases eq_or_ne x y with rfl | hxy; · simp
  exact (hlip f hf x hx y hy).trans (mul_le_mul_of_nonneg_left (euclidean_dist_le_sum_abs x y)
    (nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hlip f hf x hx y hy)) (dist_pos.mpr hxy)))

/-- Bounded Lipschitz function classes on a subtype `X : Set (EuclideanSpace ℝ (Fin d))` of norm
radius at most `R` satisfy `IsCoordLipschitzClass` globally on `Set.univ`. -/
theorem isCoordLipschitzClass_of_lipschitz_euclideanSubtype {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} {R M L : ℝ}
    (hX : ∀ x : X, ‖(x : EuclideanSpace ℝ (Fin d))‖ ≤ R) {ℱ : Set (X → ℝ)}
    (hbdd : ∀ f ∈ ℱ, ∀ x : X, |f x| ≤ M)
    (hlip : ∀ f ∈ ℱ, ∀ x y : X, |f x - f y| ≤ L * dist x y) :
    IsCoordLipschitzClass (fun x : X ↦ (x : EuclideanSpace ℝ (Fin d)).ofLp) Set.univ R M L ℱ := by
  refine ⟨fun x _ j ↦ (euclidean_coord_abs_le x.val j).trans (hX x),
    fun f hf x _ ↦ hbdd f hf x, fun f hf x _ y _ ↦ ?_⟩
  rcases eq_or_ne x y with rfl | hxy; · simp
  exact (hlip f hf x y).trans (mul_le_mul_of_nonneg_left (euclidean_dist_le_sum_abs x.val y.val)
    (nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hlip f hf x y)) (dist_pos.mpr hxy)))

/-- Kolmogorov–Tikhomirov $L^\infty$ covering-number bound for bounded `L`-Lipschitz function
classes on `Ω ⊆ EuclideanSpace ℝ (Fin d)`. -/
theorem supCoveringNumber_le_of_lipschitzOnEuclidean {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {R M L : ℝ} (hR : 0 ≤ R) (hM : 0 < M) (hL : 0 ≤ L)
    (hΩ : ∀ x ∈ Ω, ‖x‖ ≤ R) {ℱ : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hbdd : ∀ f ∈ ℱ, ∀ x ∈ Ω, |f x| ≤ M)
    (hlip : ∀ f ∈ ℱ, ∀ x ∈ Ω, ∀ y ∈ Ω, |f x - f y| ≤ L * dist x y) {ε : ℝ} (hε : 0 < ε) :
    supCoveringNumber Ω ε ℱ ≤
      ENNReal.ofReal ((4 * M / ε + 5) * (3 : ℝ) ^ ((⌈4 * R * L * (d : ℝ) / ε⌉₊ + 1) ^ d)) :=
  supCoveringNumber_le_of_isCoordLipschitzClass hR hM hL
    (isCoordLipschitzClass_of_lipschitzOnEuclidean hΩ hbdd hlip) hε

/-- Kolmogorov–Tikhomirov $L^\infty$ covering-number bound for bounded `L`-Lipschitz function
classes on a subtype `X : Set (EuclideanSpace ℝ (Fin d))`. -/
theorem supCoveringNumber_le_of_lipschitz_euclideanSubtype {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} {R M L : ℝ} (hR : 0 ≤ R) (hM : 0 < M) (hL : 0 ≤ L)
    (hX : ∀ x : X, ‖(x : EuclideanSpace ℝ (Fin d))‖ ≤ R) {ℱ : Set (X → ℝ)}
    (hbdd : ∀ f ∈ ℱ, ∀ x : X, |f x| ≤ M)
    (hlip : ∀ f ∈ ℱ, ∀ x y : X, |f x - f y| ≤ L * dist x y) {ε : ℝ} (hε : 0 < ε) :
    supCoveringNumber (Set.univ : Set X) ε ℱ ≤
      ENNReal.ofReal ((4 * M / ε + 5) * (3 : ℝ) ^ ((⌈4 * R * L * (d : ℝ) / ε⌉₊ + 1) ^ d)) :=
  supCoveringNumber_le_of_isCoordLipschitzClass hR hM hL
    (isCoordLipschitzClass_of_lipschitz_euclideanSubtype hX hbdd hlip) hε

end Euclidean

/-! ### 4. Gottlieb–Kontorovich–Krauthgamer / Dudley Rademacher Complexity Rates -/
section RademacherRates

/-- Explicit constant governing the $O(n^{-1/d})$ Rademacher complexity rate of
`(R, M, L)`-coordinate-Lipschitz function classes in dimension `d ≥ 3`. -/
def lipschitzRadConst (d : ℕ) (R M L : ℝ) : ℝ :=
  3 * M + (96 / ((d : ℝ) - 2)) *
    (4 * R * L * (d : ℝ) + 2 * M) ^ ((d : ℝ) / 2) * M ^ (1 - (d : ℝ) / 2)

/-- Definitional expansion of `lipschitzRadConst`. -/
theorem lipschitzRadConst_def (d : ℕ) (R M L : ℝ) :
    lipschitzRadConst d R M L = 3 * M + (96 / ((d : ℝ) - 2)) *
      (4 * R * L * (d : ℝ) + 2 * M) ^ ((d : ℝ) / 2) * M ^ (1 - (d : ℝ) / 2) := by rfl

/-- Nonnegativity of `lipschitzRadConst` for `3 ≤ d`, `0 ≤ R`, `0 ≤ M`, and `0 ≤ L`. -/
theorem lipschitzRadConst_nonneg {d : ℕ} (hd : 3 ≤ d) {R M L : ℝ}
    (hR : 0 ≤ R) (hM : 0 ≤ M) (hL : 0 ≤ L) : 0 ≤ lipschitzRadConst d R M L := by
  have hd2 : 0 < (d : ℝ) - 2 := by have : (3 : ℝ) ≤ (d : ℝ) := mod_cast hd; linarith
  dsimp [lipschitzRadConst]; positivity

/-- Explicit constant governing the $O(n^{-1/2})$ Rademacher complexity rate in dimension `1`. -/
def lipschitzRadConst1 (R M L : ℝ) : ℝ := 147 * M + 192 * R * L

/-- Definitional expansion of `lipschitzRadConst1`. -/
theorem lipschitzRadConst1_def (R M L : ℝ) :
    lipschitzRadConst1 R M L = 147 * M + 192 * R * L := by rfl

/-- Nonnegativity of `lipschitzRadConst1` for `0 ≤ R`, `0 ≤ M`, and `0 ≤ L`. -/
theorem lipschitzRadConst1_nonneg {R M L : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M) (hL : 0 ≤ L) :
    0 ≤ lipschitzRadConst1 R M L := by dsimp [lipschitzRadConst1]; positivity

/-- Explicit constant governing the $O(\log(n + 2) / \sqrt{n})$ Rademacher complexity rate in
dimension `2`. -/
def lipschitzRadConst2 (R M L : ℝ) : ℝ := 51 * M + 192 * R * L

/-- Definitional expansion of `lipschitzRadConst2`. -/
theorem lipschitzRadConst2_def (R M L : ℝ) :
    lipschitzRadConst2 R M L = 51 * M + 192 * R * L := by rfl

/-- Nonnegativity of `lipschitzRadConst2` for `0 ≤ R`, `0 ≤ M`, and `0 ≤ L`. -/
theorem lipschitzRadConst2_nonneg {R M L : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M) (hL : 0 ≤ L) :
    0 ≤ lipschitzRadConst2 R M L := by dsimp [lipschitzRadConst2]; positivity

private def smoothLipCover (d : ℕ) (R M L ε : ℝ) : ℝ :=
  (9 * M / ε) * Real.exp (Real.log 3 * ((4 * R * L * (d : ℝ) + 2 * M) / ε) ^ d)

private lemma smoothLipCover_anti {d : ℕ} {R M L : ℝ} (hR : 0 ≤ R) (hM : 0 < M) (hL : 0 ≤ L)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    smoothLipCover d R M L b ≤ smoothLipCover d R M L a := by
  have hS : 0 ≤ 4 * R * L * (d : ℝ) + 2 * M := by positivity
  exact mul_le_mul (div_le_div_of_nonneg_left (by positivity) ha hab)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg hS (ha.trans_le hab).le)
        (div_le_div_of_nonneg_left hS ha hab) d) (Real.log_nonneg (by norm_num))))
    (Real.exp_nonneg _) (by positivity)

private lemma one_le_smoothLipCover {d : ℕ} {R M L : ℝ} (hR : 0 ≤ R) (hM : 0 < M) (hL : 0 ≤ L)
    {ε : ℝ} (hε : 0 < ε) (hεM : ε ≤ M) : 1 ≤ smoothLipCover d R M L ε := by
  have h9 : 1 ≤ 9 * M / ε := by
    rw [show 9 * M / ε = 9 * (M / ε) by ring]; linarith [(one_le_div hε).mpr hεM]
  dsimp [smoothLipCover]
  nlinarith [Real.one_le_exp (mul_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3))
    (pow_nonneg (div_nonneg (by positivity : 0 ≤ 4 * R * L * (d : ℝ) + 2 * M) hε.le) d))]

private lemma supCoveringNumber_le_smoothLipCover {α : Type*} {d : ℕ} {coord : α → Fin d → ℝ}
    {Ω : Set α} {R M L : ℝ} (hR : 0 ≤ R) (hM : 0 < M) (hL : 0 ≤ L) {ℱ : Set (α → ℝ)}
    (hℱ : IsCoordLipschitzClass coord Ω R M L ℱ) {ε : ℝ} (hε : 0 < ε) (hεM : ε ≤ M) :
    supCoveringNumber Ω ε ℱ ≤ ENNReal.ofReal (smoothLipCover d R M L ε) := by
  refine (supCoveringNumber_le_of_isCoordLipschitzClass hR hM hL hℱ hε).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hMe : 1 ≤ M / ε := (one_le_div hε).mpr hεM
  have h1 : 4 * M / ε + 5 ≤ 9 * M / ε := by
    rw [show 4 * M / ε = 4 * (M / ε) by ring, show 9 * M / ε = 9 * (M / ε) by ring]; linarith
  have hx_nn : 0 ≤ 4 * R * L * (d : ℝ) / ε := by positivity
  have hc : (⌈4 * R * L * (d : ℝ) / ε⌉₊ : ℝ) ≤ 4 * R * L * (d : ℝ) / ε + 1 :=
    (eq_or_lt_of_le hx_nn).elim (fun h ↦ by rw [← h]; simp) fun _ ↦ (Nat.ceil_lt_add_one hx_nn).le
  have hceil_le : (⌈4 * R * L * (d : ℝ) / ε⌉₊ : ℝ) + 1 ≤ (4 * R * L * (d : ℝ) + 2 * M) / ε := by
    rw [add_div, show 2 * M / ε = 2 * (M / ε) by ring]; linarith
  have h3pow : (3 : ℝ) ^ ((⌈4 * R * L * (d : ℝ) / ε⌉₊ + 1) ^ d) ≤
      Real.exp (Real.log 3 * ((4 * R * L * (d : ℝ) + 2 * M) / ε) ^ d) := by
    rw [← Real.rpow_natCast 3, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (Real.log_nonneg (by norm_num)))
    rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    exact pow_le_pow_left₀ (by positivity) hceil_le d
  exact mul_le_mul h1 h3pow (by positivity) (by positivity)

private lemma intervalIntegral_sqrt_log_smoothLipCover_le {d : ℕ} (hd : 1 ≤ d) {R M L : ℝ}
    (hR : 0 ≤ R) (hM : 0 < M) (hL : 0 ≤ L) {δ : ℝ} (hδ_pos : 0 < δ) (hδM : δ ≤ M) :
    ∫ ε in δ..M, √(Real.log (smoothLipCover d R M L ε)) ≤
      4 * (4 * R * L * (d : ℝ) + 2 * M) ^ ((d : ℝ) / 2) * ∫ ε in δ..M, ε ^ (-(d : ℝ) / 2) := by
  have hne0 : ∀ ε ∈ Icc δ M, ε ≠ 0 := fun ε hε ↦ (hδ_pos.trans_le hε.1).ne'
  have hcov_cont : ContinuousOn (smoothLipCover d R M L) (Icc δ M) :=
    (continuousOn_const.div continuousOn_id hne0).mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul ((continuousOn_const.div continuousOn_id hne0).pow d)))
  have hcont_N : ContinuousOn (fun ε ↦ √(Real.log (smoothLipCover d R M L ε))) (Icc δ M) :=
    Real.continuous_sqrt.comp_continuousOn (hcov_cont.log fun ε hε ↦
      (lt_of_lt_of_le zero_lt_one (one_le_smoothLipCover hR hM hL (hδ_pos.trans_le hε.1) hε.2)).ne')
  have hcont_pow : ContinuousOn
      (fun ε : ℝ ↦ 4 * (4 * R * L * (d : ℝ) + 2 * M) ^ ((d : ℝ) / 2) * ε ^ (-(d : ℝ) / 2))
      (Icc δ M) :=
    continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun ε hε ↦ Or.inl (hne0 ε hε))
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hδM (hcont_N.intervalIntegrable_of_Icc hδM)
    (hcont_pow.intervalIntegrable_of_Icc hδM) fun ε hε ↦ ?_
  have hε_pos : 0 < ε := hδ_pos.trans_le hε.1
  set S : ℝ := 4 * R * L * (d : ℝ) + 2 * M
  have hS_pos : 0 < S := by positivity
  have hMe_pow : M / ε ≤ (S / ε) ^ d := ((pow_one (M / ε)).symm.le.trans
    (pow_le_pow_right₀ ((one_le_div hε_pos).mpr hε.2) hd)).trans
    (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (by linarith [show 0 ≤ 4 * R * L * (d : ℝ) by positivity])
        hε_pos.le) d)
  have hlog9 : Real.log (9 * M / ε) ≤ 9 * (S / ε) ^ d := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 9 * M / ε),
      show 9 * M / ε = 9 * (M / ε) by ring]
  have hlog3 : Real.log 3 ≤ 2 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  have hlog_eq : Real.log (smoothLipCover d R M L ε) =
      Real.log (9 * M / ε) + Real.log 3 * (S / ε) ^ d := by
    dsimp [smoothLipCover]
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  have hlog_le : Real.log (smoothLipCover d R M L ε) ≤ 16 * (S / ε) ^ d := by
    have hpow_nn : 0 ≤ (S / ε) ^ d := by positivity
    rw [hlog_eq]
    linarith [mul_le_mul_of_nonneg_right hlog3 hpow_nn]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, hlog_le.trans_eq ?_⟩
  have hsplit : S ^ ((d : ℝ) / 2) * ε ^ (-(d : ℝ) / 2) = (S / ε) ^ ((d : ℝ) / 2) := by
    rw [show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg hε_pos.le, ← div_eq_mul_inv,
      ← Real.div_rpow hS_pos.le hε_pos.le]
  have hsq : ((S / ε) ^ ((d : ℝ) / 2)) ^ 2 = (S / ε) ^ d := by
    rw [← Real.rpow_natCast ((S / ε) ^ ((d : ℝ) / 2)) 2,
      ← Real.rpow_mul (div_pos hS_pos hε_pos).le]
    norm_num [Real.rpow_natCast]
  calc 16 * (S / ε) ^ d = 4 ^ 2 * ((S / ε) ^ ((d : ℝ) / 2)) ^ 2 := by rw [hsq]; ring
    _ = (4 * S ^ ((d : ℝ) / 2) * ε ^ (-(d : ℝ) / 2)) ^ 2 := by rw [← hsplit]; ring

private lemma absEmpiricalRademacherComplexity_le_dudley_coordLipschitz {α : Type*} {d n : ℕ}
    (hn : 0 < n) {coord : α → Fin d → ℝ} {Ω : Set α} {x : Fin n → α} (hx : ∀ i, x i ∈ Ω)
    {R M L : ℝ} (hR : 0 ≤ R) (hM : 0 < M) (hL : 0 ≤ L) {ℱ : Set (α → ℝ)}
    (hℱ : IsCoordLipschitzClass coord Ω R M L ℱ) {δ : ℝ} (hδ_pos : 0 < δ) (hδM : δ ≤ M) :
    absEmpiricalRademacherComplexity ℱ x ≤
      3 * δ + (12 / √(n : ℝ)) * ∫ ε in δ..M, √(Real.log (smoothLipCover d R M L ε)) := by
  rcases ℱ.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
  · rw [absEmpiricalRademacherComplexity_empty]
    exact add_nonneg (by positivity) (mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg hδM fun _ _ ↦ Real.sqrt_nonneg _))
  classical
  let ℱsym : Set (α → ℝ) := ℱ ∪ (-·) '' ℱ
  have hℱsym : IsCoordLipschitzClass coord Ω R M L ℱsym := hℱ.union hℱ.neg
  let η : ℝ := δ / 4
  have hη_pos : 0 < η := by positivity
  have hη_lt_M : η < M := by dsimp [η]; linarith
  obtain ⟨𝒩η, h𝒩η_net, h𝒩η_card⟩ := exists_isSupNet_card_le_of_supCoveringNumber_le
    (zero_le_one.trans (one_le_smoothLipCover hR hM hL hη_pos hη_lt_M.le))
    (supCoveringNumber_le_smoothLipCover hR hM hL hℱsym hη_pos hη_lt_M.le)
  let Near : (α → ℝ) → Prop := fun g ↦ ∃ f ∈ ℱsym, ∀ z ∈ Ω, |f z - g z| ≤ η
  let rep : (α → ℝ) → (α → ℝ) := fun g ↦ if h : Near g then h.choose else 0
  let 𝒮 : Finset (α → ℝ) := (𝒩η.filter Near).image rep
  have h𝒮_sub : (𝒮 : Set (α → ℝ)) ⊆ ℱsym := by
    rintro _ hf; obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
    have hgn : Near g := (Finset.mem_filter.mp hg).2
    simp only [rep, hgn, ↓reduceDIte]; exact hgn.choose_spec.1
  have h𝒮_approx : ∀ f ∈ ℱsym, ∃ h ∈ 𝒮, ∀ z ∈ Ω, |f z - h z| ≤ 2 * η := fun f hf ↦ by
    obtain ⟨g, hg, hd⟩ := h𝒩η_net f hf; have hgn : Near g := ⟨f, hf, hd⟩
    refine ⟨rep g, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hg, hgn⟩), fun z hz ↦ ?_⟩
    have hrep : |rep g z - g z| ≤ η := by
      simp only [rep, hgn, ↓reduceDIte]; exact hgn.choose_spec.2 z hz
    exact ((abs_sub_le (f z) (g z) _).trans (add_le_add (hd z hz)
      (abs_sub_comm (g z) _ ▸ hrep))).trans_eq (by ring)
  have h𝒮_ne : (𝒮 : Set (α → ℝ)).Nonempty :=
    let ⟨h, hh, _⟩ := h𝒮_approx f₀ (Or.inl hf₀); ⟨h, hh⟩
  have h𝒮_card : (𝒮.card : ℝ) ≤ smoothLipCover d R M L η :=
    (Nat.cast_le.mpr (Finset.card_image_le.trans (Finset.card_filter_le _ _))).trans h𝒩η_card
  have hℱsym_le_𝒮 : empiricalRademacherComplexity ℱsym x ≤
      2 * η + empiricalRademacherComplexity (𝒮 : Set (α → ℝ)) x := by
    simp_rw [empiricalRademacherComplexity_def]
    have hpt : ∀ ε : Fin n → ℤˣ,
        sSup ((fun f : α → ℝ ↦ (Fintype.card (Fin n) : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * f (x i)) ''
          ℱsym) ≤ 2 * η + sSup ((fun f : α → ℝ ↦ (Fintype.card (Fin n) : ℝ)⁻¹ *
            ∑ i, ((ε i : ℤ) : ℝ) * f (x i)) '' (𝒮 : Set (α → ℝ))) := fun ε ↦ by
      let rad : (α → ℝ) → ℝ := fun f ↦ (Fintype.card (Fin n) : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * f (x i)
      have hrad_bdd : ∀ (g : α → ℝ) {B : ℝ}, 0 ≤ B → (∀ i, |g (x i)| ≤ B) → |rad g| ≤ B := by
        intro g B _ hg; dsimp [rad]
        rw [Fintype.card_fin, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
        have hsum : |∑ i : Fin n, ((ε i : ℤ) : ℝ) * g (x i)| ≤ (n : ℝ) * B :=
          (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ B) fun i _ ↦ by
            rcases Int.units_eq_one_or (ε i) with h | h <;>
              simpa [h] using hg i).trans_eq (by simp))
        exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg n))).trans_eq
          (inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne') B)
      have h𝒮_bdd_sup : BddAbove (rad '' (𝒮 : Set (α → ℝ))) :=
        ⟨M, fun _ ⟨h, hh, hr⟩ ↦ hr ▸ (le_abs_self _).trans
          (hrad_bdd h hM.le fun i ↦ hℱsym.2.1 h (h𝒮_sub hh) (x i) (hx i))⟩
      change sSup (rad '' ℱsym) ≤ 2 * η + sSup (rad '' (𝒮 : Set (α → ℝ)))
      have hne_sym : ℱsym.Nonempty := ⟨f₀, Or.inl hf₀⟩
      refine csSup_le (hne_sym.image rad) fun _ ⟨f, hf, hr⟩ ↦ ?_
      subst hr; obtain ⟨h, hh, hd⟩ := h𝒮_approx f hf
      have heq : rad f - rad h = rad (f - h) := by
        dsimp [rad]; simp only [mul_sub, Finset.sum_sub_distrib]
      have hdiff : rad f - rad h ≤ 2 * η :=
        heq ▸ (le_abs_self _).trans (hrad_bdd (f - h) (by positivity) fun i ↦ hd (x i) (hx i))
      linarith [le_csSup h𝒮_bdd_sup (mem_image_of_mem rad (Finset.mem_coe.mpr hh))]
    exact (Finset.expect_le_expect fun ε _ ↦ hpt ε).trans_eq
      (by rw [Finset.expect_add_distrib, Finset.expect_const ⟨fun _ ↦ 1, by simp⟩])
  let Nreg : ℝ → ℝ := fun ε ↦ smoothLipCover d R M L (max ε η)
  have hNreg_cov : ∀ ε ∈ Ioo 0 M,
      supCoveringNumber Ω ε (𝒮 : Set (α → ℝ)) ≤ ENNReal.ofReal (Nreg ε) := by
    intro ε hε; by_cases hηε : η ≤ ε
    · dsimp [Nreg]; rw [max_eq_left hηε]
      exact (ENat.toENNReal_mono (supCoveringNumber_mono_set _ ε h𝒮_sub)).trans
        (supCoveringNumber_le_smoothLipCover hR hM hL hℱsym hε.1 hε.2.le)
    · push Not at hηε; dsimp [Nreg]; rw [max_eq_right hηε.le]
      have hself : IsSupNet Ω ε (𝒮 : Set (α → ℝ)) 𝒮 :=
        fun f hf ↦ ⟨f, hf, fun _ _ ↦ by simpa using hε.1.le⟩
      exact (ENat.toENNReal_mono hself.supCoveringNumber_le_card).trans (by
        rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal h𝒮_card)
  have hNreg_cont : Continuous fun ε : ℝ ↦ √(Real.log (Nreg ε)) := by
    have hmax_cont : Continuous fun ε : ℝ ↦ max ε η := continuous_id.max continuous_const
    have hmax_ne : ∀ ε : ℝ, max ε η ≠ 0 := fun _ ↦ (lt_max_of_lt_right hη_pos).ne'
    have hcov_cont : Continuous Nreg :=
      (continuous_const.div hmax_cont hmax_ne).mul (Real.continuous_exp.comp
        (continuous_const.mul ((continuous_const.div hmax_cont hmax_ne).pow d)))
    exact Real.continuous_sqrt.comp (hcov_cont.log fun ε ↦
      mul_ne_zero (div_ne_zero (by positivity) (hmax_ne ε)) (Real.exp_pos _).ne')
  have hdud := empiricalRademacherComplexity_le_two_mul_dudley_truncated hn hx
    h𝒮_ne (HasCountablePointwiseDense.of_countable 𝒮.countable_toSet) hM
    (fun f hf z hz ↦ hℱsym.2.1 f (h𝒮_sub hf) z hz)
    (fun _ _ _ hab _ ↦ smoothLipCover_anti hR hM hL (lt_max_of_lt_right hη_pos)
      (max_le_max_right η hab))
    (fun ε hε ↦ one_le_smoothLipCover hR hM hL (lt_max_of_lt_right hη_pos)
      (max_le hε.2.le hη_lt_M.le))
    hNreg_cov hδ_pos.le hδM (fun t _ ↦ hNreg_cont.intervalIntegrable t M)
  have hint_eq : ∫ ε in δ..M, √(Real.log (Nreg ε)) =
      ∫ ε in δ..M, √(Real.log (smoothLipCover d R M L ε)) :=
    intervalIntegral.integral_congr fun ε hε ↦ by
      rw [uIcc_of_le hδM] at hε; dsimp [Nreg]
      rw [max_eq_left (show η ≤ ε by dsimp [η]; linarith [hε.1])]
  rw [absEmpiricalRademacherComplexity_eq_union_neg]; rw [hint_eq] at hdud
  have h2η : 2 * η + 2 * δ ≤ 3 * δ := by dsimp [η]; linarith
  linarith

private lemma absPopulationRademacherComplexity_le_of_pointwise_coordLipschitz {α : Type*}
    [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] {d n : ℕ}
    {coord : α → Fin d → ℝ} {R M L : ℝ} (hR : 0 ≤ R) (hM : 0 < M) (hL : 0 ≤ L)
    {ℱ : Set (α → ℝ)} (hℱ : IsCoordLipschitzClass coord Set.univ R M L ℱ)
    (hmeas : ∀ f ∈ ℱ, Measurable f) {B : ℝ}
    (hpt : ∀ x : Fin n → α, absEmpiricalRademacherComplexity ℱ x ≤ B) :
    absPopulationRademacherComplexity (Fin n) P ℱ ≤ B := by
  obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hℱ.hasCountablePointwiseDense hR hM hL
  have hbdd : ∀ f ∈ ℱ, ∀ z : α, |f z| ≤ M := fun f hf z ↦ hℱ.2.1 f hf z (mem_univ z)
  rw [absPopulationRademacherComplexity_eq_of_pointwiseDense P (Fin n) hsub hbdd hlim,
    absPopulationRademacherComplexity_def]
  refine (integral_mono_ae
    (integrable_absEmpiricalRademacherComplexity_of_bdd P hcnt (fun f hf ↦ hmeas f (hsub hf))
      hM.le (fun f hf ↦ hbdd f (hsub hf)))
    (integrable_const B) (ae_of_all _ fun x ↦ ?_)).trans_eq (by simp)
  rw [← absEmpiricalRademacherComplexity_eq_of_pointwiseDense hsub hbdd hlim x]; exact hpt x

/-- Explicit $O(n^{-1/d})$ empirical two-sided Rademacher complexity bound for
`(R, M, L)`-coordinate-Lipschitz function classes in dimension `d ≥ 3`. -/
theorem absEmpiricalRademacherComplexity_le_of_isCoordLipschitzClass {α : Type*} {d n : ℕ}
    (hd : 3 ≤ d) (hn : 0 < n) {coord : α → Fin d → ℝ} {Ω : Set α} {x : Fin n → α}
    (hx : ∀ i, x i ∈ Ω) {R M L : ℝ} (hR : 0 ≤ R) (hM : 0 < M) (hL : 0 ≤ L)
    {ℱ : Set (α → ℝ)} (hℱ : IsCoordLipschitzClass coord Ω R M L ℱ) :
    absEmpiricalRademacherComplexity ℱ x ≤
      lipschitzRadConst d R M L * (n : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := mod_cast hn
  let δ : ℝ := M * (n : ℝ) ^ (-(1 : ℝ) / (d : ℝ))
  have hrpow_pos : 0 < (n : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := Real.rpow_pos_of_pos hn_pos _
  have hrpow_le1 : (n : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (mod_cast hn)
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hd_pos.le)
  have hδ_pos : 0 < δ := mul_pos hM hrpow_pos
  have hδM : δ ≤ M := by dsimp [δ]; nlinarith
  have hdud := absEmpiricalRademacherComplexity_le_dudley_coordLipschitz hn hx hR hM hL hℱ
    hδ_pos hδM
  have hint_mono := intervalIntegral_sqrt_log_smoothLipCover_le (d := d) (by omega) hR hM hL
    hδ_pos hδM
  have hd3 : (3 : ℝ) ≤ d := mod_cast hd
  have h0_not : (0 : ℝ) ∉ uIcc δ M := by rw [uIcc_of_le hδM]; intro h0; linarith [h0.1]
  set p : ℝ := -(d : ℝ) / 2 + 1
  have hp_eq : p = 1 - (d : ℝ) / 2 := by dsimp [p]; ring
  have hp_ne : p ≠ 0 := by dsimp [p]; linarith
  have hd2_ne : (d : ℝ) - 2 ≠ 0 := by linarith
  have hint_eval : ∫ ε in δ..M, ε ^ (-(d : ℝ) / 2) ≤ (2 / ((d : ℝ) - 2)) * δ ^ p := by
    rw [integral_rpow (Or.inr ⟨by linarith, h0_not⟩)]
    have h1 : (M ^ p - δ ^ p) / p = (δ ^ p - M ^ p) / (((d : ℝ) - 2) / 2) := by
      field_simp [hp_ne, hd2_ne]; dsimp [p]; ring
    have h2 : (2 / ((d : ℝ) - 2)) * δ ^ p = δ ^ p / (((d : ℝ) - 2) / 2) := by field_simp [hd2_ne]
    rw [h1, h2]
    exact div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg hM.le _)) (by linarith)
  have hint_le : ∫ ε in δ..M, √(Real.log (smoothLipCover d R M L ε)) ≤
      4 * (4 * R * L * (d : ℝ) + 2 * M) ^ ((d : ℝ) / 2) *
        ((2 / ((d : ℝ) - 2)) * δ ^ (1 - (d : ℝ) / 2)) :=
    hint_mono.trans (mul_le_mul_of_nonneg_left (hp_eq ▸ hint_eval) (by positivity))
  have hexp_alg : δ ^ (1 - (d : ℝ) / 2) / √(n : ℝ) =
      M ^ (1 - (d : ℝ) / 2) * (n : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := by
    dsimp [δ]; rw [Real.mul_rpow hM.le hrpow_pos.le, ← Real.rpow_mul hn_pos.le,
      Real.sqrt_eq_rpow, mul_div_assoc, ← Real.rpow_sub hn_pos]
    congr 2; have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'; field_simp; ring
  calc absEmpiricalRademacherComplexity ℱ x
      ≤ 3 * δ + (12 / √(n : ℝ)) * (4 * (4 * R * L * (d : ℝ) + 2 * M) ^ ((d : ℝ) / 2) *
          ((2 / ((d : ℝ) - 2)) * δ ^ (1 - (d : ℝ) / 2))) :=
        hdud.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hint_le (by positivity)))
    _ = 3 * (M * (n : ℝ) ^ (-(1 : ℝ) / (d : ℝ))) + (96 / ((d : ℝ) - 2)) *
          (4 * R * L * (d : ℝ) + 2 * M) ^ ((d : ℝ) / 2) * (δ ^ (1 - (d : ℝ) / 2) / √(n : ℝ)) := by
        dsimp [δ]; ring
    _ = lipschitzRadConst d R M L * (n : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := by
        rw [hexp_alg]; dsimp [lipschitzRadConst]; ring

/-- Explicit $O(n^{-1/d})$ empirical one-sided Rademacher complexity bound in dimension `d ≥ 3`. -/
theorem empiricalRademacherComplexity_le_of_isCoordLipschitzClass {α : Type*} {d n : ℕ}
    (hd : 3 ≤ d) (hn : 0 < n) {coord : α → Fin d → ℝ} {Ω : Set α} {x : Fin n → α}
    (hx : ∀ i, x i ∈ Ω) {R M L : ℝ} (hR : 0 ≤ R) (hM : 0 < M) (hL : 0 ≤ L)
    {ℱ : Set (α → ℝ)} (hℱ : IsCoordLipschitzClass coord Ω R M L ℱ) :
    empiricalRademacherComplexity ℱ x ≤
      lipschitzRadConst d R M L * (n : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) :=
  (empiricalRademacherComplexity_le_absEmpiricalRademacherComplexity
    ⟨M, fun f hf i ↦ hℱ.2.1 f hf (x i) (hx i)⟩).trans
    (absEmpiricalRademacherComplexity_le_of_isCoordLipschitzClass hd hn hx hR hM hL hℱ)

/-- Explicit $O(n^{-1/d})$ population two-sided Rademacher complexity bound in dimension `d ≥ 3`. -/
theorem absPopulationRademacherComplexity_le_of_isCoordLipschitzClass {α : Type*}
    [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] {d n : ℕ}
    (hd : 3 ≤ d) (hn : 0 < n) {coord : α → Fin d → ℝ} {R M L : ℝ}
    (hR : 0 ≤ R) (hM : 0 < M) (hL : 0 ≤ L) {ℱ : Set (α → ℝ)}
    (hℱ : IsCoordLipschitzClass coord Set.univ R M L ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f) :
    absPopulationRademacherComplexity (Fin n) P ℱ ≤
      lipschitzRadConst d R M L * (n : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) :=
  absPopulationRademacherComplexity_le_of_pointwise_coordLipschitz P hR hM hL hℱ hmeas
    fun _ ↦ absEmpiricalRademacherComplexity_le_of_isCoordLipschitzClass hd hn
      (fun _ ↦ mem_univ _) hR hM hL hℱ

/-- Explicit $O(n^{-1/d})$ population one-sided Rademacher complexity bound in dimension `d ≥ 3`. -/
theorem populationRademacherComplexity_le_of_isCoordLipschitzClass {α : Type*}
    [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] {d n : ℕ}
    (hd : 3 ≤ d) (hn : 0 < n) {coord : α → Fin d → ℝ} {R M L : ℝ}
    (hR : 0 ≤ R) (hM : 0 < M) (hL : 0 ≤ L) {ℱ : Set (α → ℝ)}
    (hℱ : IsCoordLipschitzClass coord Set.univ R M L ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f) :
    populationRademacherComplexity (Fin n) P ℱ ≤
      lipschitzRadConst d R M L * (n : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := by
  obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hℱ.hasCountablePointwiseDense hR hM hL
  have hbdd : ∀ f ∈ ℱ, ∀ z : α, |f z| ≤ M := fun f hf z ↦ hℱ.2.1 f hf z (mem_univ z)
  refine (le_of_eq (populationRademacherComplexity_eq_of_pointwiseDense P (Fin n) hsub hbdd
    hlim)).trans ((integral_mono_ae
      (integrable_empiricalRademacherComplexity_of_bdd P hcnt (fun f hf ↦ hmeas f (hsub hf))
        hM.le (fun f hf ↦ hbdd f (hsub hf)))
      (integrable_absEmpiricalRademacherComplexity_of_bdd P hcnt (fun f hf ↦ hmeas f (hsub hf))
        hM.le (fun f hf ↦ hbdd f (hsub hf)))
      (ae_of_all _ fun x ↦ empiricalRademacherComplexity_le_absEmpiricalRademacherComplexity
        ⟨M, fun f hf i ↦ hbdd f (hsub hf) (x i)⟩)).trans ?_)
  rw [← absPopulationRademacherComplexity_def,
    ← absPopulationRademacherComplexity_eq_of_pointwiseDense P (Fin n) hsub hbdd hlim]
  exact absPopulationRademacherComplexity_le_of_isCoordLipschitzClass P hd hn hR hM hL hℱ hmeas

/-- Explicit $O(n^{-1/2})$ empirical two-sided Rademacher complexity bound for
`(R, M, L)`-coordinate-Lipschitz function classes in dimension `d = 1`. -/
theorem absEmpiricalRademacherComplexity_le_of_isCoordLipschitzClass_dim_one {α : Type*} {n : ℕ}
    (hn : 0 < n) {coord : α → Fin 1 → ℝ} {Ω : Set α} {x : Fin n → α} (hx : ∀ i, x i ∈ Ω)
    {R M L : ℝ} (hR : 0 ≤ R) (hM : 0 < M) (hL : 0 ≤ L) {ℱ : Set (α → ℝ)}
    (hℱ : IsCoordLipschitzClass coord Ω R M L ℱ) :
    absEmpiricalRademacherComplexity ℱ x ≤ lipschitzRadConst1 R M L / √(n : ℝ) := by
  have hsqrtn_ge1 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (mod_cast hn)
  let δ : ℝ := M / √(n : ℝ)
  have hδ_pos : 0 < δ := div_pos hM (zero_lt_one.trans_le hsqrtn_ge1)
  have hδM : δ ≤ M := div_le_self hM.le hsqrtn_ge1
  have hdud := absEmpiricalRademacherComplexity_le_dudley_coordLipschitz hn hx hR hM hL hℱ
    hδ_pos hδM
  have hint_mono := intervalIntegral_sqrt_log_smoothLipCover_le (d := 1) le_rfl hR hM hL hδ_pos hδM
  have hint_eval : ∫ ε in δ..M, ε ^ (-((1 : ℕ) : ℝ) / 2) ≤ 2 * √M := by
    rw [show -((1 : ℕ) : ℝ) / 2 = -(1 : ℝ) / 2 by norm_num,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 2)),
      show -(1 : ℝ) / 2 + 1 = 1 / 2 by ring, Real.sqrt_eq_rpow]
    linarith [Real.rpow_nonneg hδ_pos.le (1 / 2 : ℝ)]
  set S : ℝ := 4 * R * L * ((1 : ℕ) : ℝ) + 2 * M
  have hamgm : 2 * (S ^ (((1 : ℕ) : ℝ) / 2) * √M) ≤ S + M := by
    have hS_nn : 0 ≤ S := by positivity
    rw [Nat.cast_one, ← Real.sqrt_eq_rpow]
    nlinarith [sq_nonneg (√S - √M), Real.sq_sqrt hS_nn, Real.sq_sqrt hM.le]
  have hint_le : ∫ ε in δ..M, √(Real.log (smoothLipCover 1 R M L ε)) ≤ 4 * (S + M) :=
    hint_mono.trans ((mul_le_mul_of_nonneg_left hint_eval (by positivity)).trans (by linarith))
  calc absEmpiricalRademacherComplexity ℱ x
      ≤ 3 * δ + (12 / √(n : ℝ)) * (4 * (S + M)) :=
        hdud.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hint_le (by positivity)))
    _ = lipschitzRadConst1 R M L / √(n : ℝ) := by
        dsimp [δ, S, lipschitzRadConst1]; push_cast; ring

/-- Explicit $O(n^{-1/2})$ empirical one-sided Rademacher complexity bound in dimension `d = 1`. -/
theorem empiricalRademacherComplexity_le_of_isCoordLipschitzClass_dim_one {α : Type*} {n : ℕ}
    (hn : 0 < n) {coord : α → Fin 1 → ℝ} {Ω : Set α} {x : Fin n → α} (hx : ∀ i, x i ∈ Ω)
    {R M L : ℝ} (hR : 0 ≤ R) (hM : 0 < M) (hL : 0 ≤ L) {ℱ : Set (α → ℝ)}
    (hℱ : IsCoordLipschitzClass coord Ω R M L ℱ) :
    empiricalRademacherComplexity ℱ x ≤ lipschitzRadConst1 R M L / √(n : ℝ) :=
  (empiricalRademacherComplexity_le_absEmpiricalRademacherComplexity
    ⟨M, fun f hf i ↦ hℱ.2.1 f hf (x i) (hx i)⟩).trans
    (absEmpiricalRademacherComplexity_le_of_isCoordLipschitzClass_dim_one hn hx hR hM hL hℱ)

/-- Explicit $O(n^{-1/2})$ population two-sided Rademacher complexity bound in dimension `d = 1`. -/
theorem absPopulationRademacherComplexity_le_of_isCoordLipschitzClass_dim_one {α : Type*}
    [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {coord : α → Fin 1 → ℝ} {R M L : ℝ} (hR : 0 ≤ R) (hM : 0 < M) (hL : 0 ≤ L)
    {ℱ : Set (α → ℝ)} (hℱ : IsCoordLipschitzClass coord Set.univ R M L ℱ)
    (hmeas : ∀ f ∈ ℱ, Measurable f) :
    absPopulationRademacherComplexity (Fin n) P ℱ ≤ lipschitzRadConst1 R M L / √(n : ℝ) :=
  absPopulationRademacherComplexity_le_of_pointwise_coordLipschitz P hR hM hL hℱ hmeas
    fun _ ↦ absEmpiricalRademacherComplexity_le_of_isCoordLipschitzClass_dim_one hn
      (fun _ ↦ mem_univ _) hR hM hL hℱ

/-- Explicit $O(\log(n + 2) / \sqrt{n})$ empirical two-sided Rademacher complexity bound for
`(R, M, L)`-coordinate-Lipschitz function classes in dimension `d = 2`. -/
theorem absEmpiricalRademacherComplexity_le_of_isCoordLipschitzClass_dim_two {α : Type*} {n : ℕ}
    (hn : 0 < n) {coord : α → Fin 2 → ℝ} {Ω : Set α} {x : Fin n → α} (hx : ∀ i, x i ∈ Ω)
    {R M L : ℝ} (hR : 0 ≤ R) (hM : 0 < M) (hL : 0 ≤ L) {ℱ : Set (α → ℝ)}
    (hℱ : IsCoordLipschitzClass coord Ω R M L ℱ) :
    absEmpiricalRademacherComplexity ℱ x ≤
      lipschitzRadConst2 R M L * (Real.log ((n : ℝ) + 2) / √(n : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ n := mod_cast hn
  have hsqrtn_ge1 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.mpr hn1
  let δ : ℝ := M / √(n : ℝ)
  have hδ_pos : 0 < δ := div_pos hM (zero_lt_one.trans_le hsqrtn_ge1)
  have hδM : δ ≤ M := div_le_self hM.le hsqrtn_ge1
  have hdud := absEmpiricalRademacherComplexity_le_dudley_coordLipschitz hn hx hR hM hL hℱ
    hδ_pos hδM
  have hint_mono := intervalIntegral_sqrt_log_smoothLipCover_le (d := 2) (by decide) hR hM hL
    hδ_pos hδM
  set S : ℝ := 4 * R * L * ((2 : ℕ) : ℝ) + 2 * M
  have hint_eval : 4 * S ^ (((2 : ℕ) : ℝ) / 2) * ∫ ε in δ..M, ε ^ (-((2 : ℕ) : ℝ) / 2) =
      2 * S * Real.log (n : ℝ) := by
    have hpowS : S ^ (((2 : ℕ) : ℝ) / 2) = S := by norm_num
    have hpowe : (fun ε : ℝ ↦ ε ^ (-((2 : ℕ) : ℝ) / 2)) = fun ε ↦ ε⁻¹ :=
      funext fun ε ↦ by rw [show -((2 : ℕ) : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
    rw [hpowS, hpowe, integral_inv_of_pos hδ_pos hM]
    have hdiv : M / δ = √(n : ℝ) := by
      dsimp [δ]; field_simp [hM.ne', (zero_lt_one.trans_le hsqrtn_ge1).ne']
    rw [hdiv, Real.log_sqrt (by positivity)]; ring
  have hexp1_le3 : Real.exp 1 ≤ 3 := by
    have h56 : (5 / 6 : ℝ) ≤ Real.exp (-1 / 6 : ℝ) := by
      linarith [Real.add_one_le_exp (-1 / 6 : ℝ)]
    have h13 : (1 / 3 : ℝ) ≤ Real.exp (-1 : ℝ) := (by norm_num : (1 / 3 : ℝ) ≤ (5 / 6) ^ 6).trans
      ((pow_le_pow_left₀ (by norm_num) h56 6).trans_eq (by rw [← Real.exp_natCast_mul]; norm_num))
    have hmul := mul_le_mul_of_nonneg_right h13 (Real.exp_pos 1).le
    rw [← Real.exp_add (-1) 1, neg_add_cancel, Real.exp_zero] at hmul; linarith
  have hlog_ge1 : 1 ≤ Real.log ((n : ℝ) + 2) :=
    (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos 1) (by linarith))
  have hlog_mono : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_le_log (by positivity) (by linarith)
  have hsqrtn_pos : 0 < √(n : ℝ) := zero_lt_one.trans_le hsqrtn_ge1
  calc absEmpiricalRademacherComplexity ℱ x
      ≤ 3 * (M / √(n : ℝ)) + (12 / √(n : ℝ)) * (2 * S * Real.log (n : ℝ)) :=
        hdud.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (hint_mono.trans_eq hint_eval) (by positivity)))
    _ ≤ 3 * M * (Real.log ((n : ℝ) + 2) / √(n : ℝ)) +
          (12 / √(n : ℝ)) * (2 * S * Real.log ((n : ℝ) + 2)) :=
        add_le_add ((show 3 * (M / √(n : ℝ)) = 3 * M * (1 / √(n : ℝ)) by ring).trans_le
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog_ge1 hsqrtn_pos.le)
            (by positivity)))
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_mono (by positivity))
            (by positivity))
    _ = lipschitzRadConst2 R M L * (Real.log ((n : ℝ) + 2) / √(n : ℝ)) := by
        dsimp [S, lipschitzRadConst2]; ring

/-- Explicit $O(\log(n + 2) / \sqrt{n})$ empirical one-sided Rademacher complexity bound in
dimension `d = 2`. -/
theorem empiricalRademacherComplexity_le_of_isCoordLipschitzClass_dim_two {α : Type*} {n : ℕ}
    (hn : 0 < n) {coord : α → Fin 2 → ℝ} {Ω : Set α} {x : Fin n → α} (hx : ∀ i, x i ∈ Ω)
    {R M L : ℝ} (hR : 0 ≤ R) (hM : 0 < M) (hL : 0 ≤ L) {ℱ : Set (α → ℝ)}
    (hℱ : IsCoordLipschitzClass coord Ω R M L ℱ) :
    empiricalRademacherComplexity ℱ x ≤
      lipschitzRadConst2 R M L * (Real.log ((n : ℝ) + 2) / √(n : ℝ)) :=
  (empiricalRademacherComplexity_le_absEmpiricalRademacherComplexity
    ⟨M, fun f hf i ↦ hℱ.2.1 f hf (x i) (hx i)⟩).trans
    (absEmpiricalRademacherComplexity_le_of_isCoordLipschitzClass_dim_two hn hx hR hM hL hℱ)

/-- Explicit $O(\log(n + 2) / \sqrt{n})$ population two-sided Rademacher complexity bound in
dimension `d = 2`. -/
theorem absPopulationRademacherComplexity_le_of_isCoordLipschitzClass_dim_two {α : Type*}
    [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {coord : α → Fin 2 → ℝ} {R M L : ℝ} (hR : 0 ≤ R) (hM : 0 < M) (hL : 0 ≤ L)
    {ℱ : Set (α → ℝ)} (hℱ : IsCoordLipschitzClass coord Set.univ R M L ℱ)
    (hmeas : ∀ f ∈ ℱ, Measurable f) :
    absPopulationRademacherComplexity (Fin n) P ℱ ≤
      lipschitzRadConst2 R M L * (Real.log ((n : ℝ) + 2) / √(n : ℝ)) :=
  absPopulationRademacherComplexity_le_of_pointwise_coordLipschitz P hR hM hL hℱ hmeas
    fun _ ↦ absEmpiricalRademacherComplexity_le_of_isCoordLipschitzClass_dim_two hn
      (fun _ ↦ mem_univ _) hR hM hL hℱ

end RademacherRates

/-! ### 5. Khintchine Sharpness & Euclidean Non-Vacuity Witnesses -/
section SharpnessWitnesses

private lemma expect_units_fin_succ {n : ℕ} (φ : (Fin (n + 1) → ℤˣ) → ℝ) :
    (𝔼 ε : Fin (n + 1) → ℤˣ, φ ε) =
      (1 / 2 : ℝ) * (𝔼 ε : Fin n → ℤˣ, (φ (Fin.cons 1 ε) + φ (Fin.cons (-1) ε))) := by
  let e : ℤˣ × (Fin n → ℤˣ) ≃ (Fin (n + 1) → ℤˣ) :=
    { toFun := fun p ↦ Fin.cons p.1 p.2, invFun := fun ε ↦ (ε 0, Fin.tail ε),
      left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp, right_inv := fun ε ↦ Fin.cons_self_tail ε }
  rw [← Fintype.expect_equiv e _ φ (fun _ ↦ rfl)]
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_prod,
    show Fintype.card ℤˣ = 2 by decide, Nat.cast_mul, Nat.cast_ofNat]
  rw [Fintype.sum_prod_type_right]
  simp_rw [show (Finset.univ : Finset ℤˣ) = {1, -1} from rfl,
    Finset.sum_pair (by decide : (1 : ℤˣ) ≠ -1)]
  simp only [e, Equiv.coe_fn_mk]; ring

private lemma expect_rademacher_sq_and_fourth (n : ℕ) :
    (𝔼 ε : Fin n → ℤˣ, (∑ i : Fin n, ((ε i : ℤ) : ℝ)) ^ 2) = (n : ℝ) ∧
      (𝔼 ε : Fin n → ℤˣ, (∑ i : Fin n, ((ε i : ℤ) : ℝ)) ^ 4) ≤ 3 * (n : ℝ) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases ih with ⟨ih2, ih4⟩
    let S : (Fin n → ℤˣ) → ℝ := fun ε ↦ ∑ i : Fin n, ((ε i : ℤ) : ℝ)
    have hcons : ∀ (u : ℤˣ) (ε : Fin n → ℤˣ),
        (∑ i : Fin (n + 1), ((Fin.cons (α := fun _ ↦ ℤˣ) u ε i : ℤ) : ℝ)) =
          ((u : ℤ) : ℝ) + S ε := fun u ε ↦ by rw [Fin.sum_univ_succ]; simp [S]
    refine ⟨?_, ?_⟩ <;> rw [expect_units_fin_succ]
    · have hsq : (fun ε : Fin n → ℤˣ ↦
          (∑ i : Fin (n + 1), ((Fin.cons (α := fun _ ↦ ℤˣ) 1 ε i : ℤ) : ℝ)) ^ 2 +
            (∑ i : Fin (n + 1), ((Fin.cons (α := fun _ ↦ ℤˣ) (-1) ε i : ℤ) : ℝ)) ^ 2) =
          fun ε ↦ 2 + 2 * (S ε) ^ 2 := funext fun ε ↦ by rw [hcons 1, hcons (-1)]; push_cast; ring
      rw [hsq, Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty,
        ← Finset.mul_expect, ih2]
      push_cast; ring
    · have h4 : (fun ε : Fin n → ℤˣ ↦
          (∑ i : Fin (n + 1), ((Fin.cons (α := fun _ ↦ ℤˣ) 1 ε i : ℤ) : ℝ)) ^ 4 +
            (∑ i : Fin (n + 1), ((Fin.cons (α := fun _ ↦ ℤˣ) (-1) ε i : ℤ) : ℝ)) ^ 4) =
          fun ε ↦ 2 + 12 * (S ε) ^ 2 + 2 * (S ε) ^ 4 := funext fun ε ↦ by
        rw [hcons 1, hcons (-1)]; push_cast; ring
      rw [h4, Finset.expect_add_distrib, Finset.expect_add_distrib,
        Finset.expect_const Finset.univ_nonempty, ← Finset.mul_expect, ih2, ← Finset.mul_expect]
      push_cast; linarith

private lemma khintchine_rademacher_abs_lower {n : ℕ} (hn : 0 < n) :
    1 / √(3 * (n : ℝ)) ≤
      𝔼 ε : Fin n → ℤˣ, |(n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ)| := by
  obtain ⟨h2, h4⟩ := expect_rademacher_sq_and_fourth n
  let S : (Fin n → ℤˣ) → ℝ := fun ε ↦ ∑ i : Fin n, ((ε i : ℤ) : ℝ)
  let a : ℝ := √(3 * (n : ℝ))
  have hn_pos : (0 : ℝ) < n := mod_cast hn
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have ha_sq : a ^ 2 = 3 * (n : ℝ) := Real.sq_sqrt (by positivity)
  have hpt : ∀ ε : Fin n → ℤˣ, 3 * a ^ 2 * (S ε) ^ 2 ≤ 2 * a ^ 3 * |S ε| + (S ε) ^ 4 := fun ε ↦ by
    have hnn : 0 ≤ (|S ε| - a) ^ 2 * (|S ε| + 2 * a) * |S ε| := by positivity
    have h4_abs : |S ε| ^ 4 = (S ε) ^ 4 := by
      rw [show |S ε| ^ 4 = (|S ε| ^ 2) ^ 2 by ring, sq_abs]; ring
    nlinarith [sq_abs (S ε)]
  have hexp := Finset.expect_le_expect fun ε (_ : ε ∈ Finset.univ) ↦ hpt ε
  rw [← Finset.mul_expect, h2, Finset.expect_add_distrib, ← Finset.mul_expect] at hexp
  have ha3 : 2 * a ^ 3 = 6 * (n : ℝ) * a := by
    rw [show 2 * a ^ 3 = 2 * a ^ 2 * a by ring, ha_sq]; ring
  have hE_ge : (n : ℝ) ≤ a * (𝔼 ε : Fin n → ℤˣ, |S ε|) := by
    have : 9 * (n : ℝ) ^ 2 = 3 * a ^ 2 * (n : ℝ) := by rw [ha_sq]; ring
    nlinarith
  simp_rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le), ← Finset.mul_expect]
  rw [div_le_iff₀ ha_pos]
  exact ((inv_mul_cancel₀ hn_pos.ne').symm.le.trans
    (mul_le_mul_of_nonneg_left hE_ge (inv_nonneg.mpr hn_pos.le))).trans_eq (by ring)

private lemma empiricalRademacherComplexity_pair_neg_eq {α : Type*} {f : α → ℝ} {z₀ : α}
    (hz₀ : f z₀ = 1) (n : ℕ) :
    empiricalRademacherComplexity ({f, -f} : Set (α → ℝ)) (fun _ : Fin n ↦ z₀) =
      𝔼 ε : Fin n → ℤˣ, |(n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ)| := by
  have hcl : ∀ φ : (Fin n → ℤˣ) → ℝ,
      (let _ := Classical.decEq (Fin n); 𝔼 ε : Fin n → ℤˣ, φ ε) = 𝔼 ε : Fin n → ℤˣ, φ ε :=
    fun φ ↦ congrArg (fun s : Finset (Fin n → ℤˣ) ↦ s.expect φ) (by ext; simp)
  rw [empiricalRademacherComplexity_def, hcl]
  refine Finset.expect_congr rfl fun ε _ ↦ ?_
  have himg : ((fun g : α → ℝ ↦ (Fintype.card (Fin n) : ℝ)⁻¹ *
      ∑ i : Fin n, ((ε i : ℤ) : ℝ) * g z₀) '' ({f, -f} : Set (α → ℝ))) =
      {(n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ),
        -((n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ))} := by
    ext r; simp [hz₀, Fintype.card_fin, mul_neg, Finset.sum_neg_distrib]
  rw [himg, sSup_pair, ← abs_eq_max_neg]

private lemma expect_abs_fin_one :
    (𝔼 ε : Fin 1 → ℤˣ, |((1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 1, ((ε i : ℤ) : ℝ)|) = 1 := by
  let e : ℤˣ ≃ (Fin 1 → ℤˣ) := (Equiv.funUnique (Fin 1) ℤˣ).symm
  rw [← Fintype.expect_equiv e _ _ (fun _ ↦ rfl), Fintype.expect_eq_sum_div_card]
  simp only [Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one, e, Equiv.funUnique_symm_apply]
  rw [show (Finset.univ : Finset ℤˣ) = {1, -1} from rfl, Finset.sum_pair (by decide),
    show Fintype.card ℤˣ = 2 by decide]
  norm_num

/-- Khintchine sharpness witness on `Icc (-1 : ℝ) 1` (`d = 1`, `R = M = L = 1`): the non-constant
`1`-Lipschitz class `{y ↦ y, y ↦ -y}` satisfies `IsCoordLipschitzClass`, attains complexity `1` at
`n = 1`, and satisfies `empiricalRademacherComplexity ℱ x ≥ 1 / √(3 n)` (and hence
`absEmpiricalRademacherComplexity ℱ x ≥ 1 / √(3 n)`) for every `n ≥ 1`, refuting any `o(n^{-1/2})`
rate in dimension `1`. -/
theorem exists_lipschitz_rademacher_dim_one_lower_bound :
    let ℱ : Set (↥(Icc (-1 : ℝ) 1) → ℝ) :=
      {fun y : ↥(Icc (-1 : ℝ) 1) ↦ (y : ℝ), -(fun y : ↥(Icc (-1 : ℝ) 1) ↦ (y : ℝ))}
    IsCoordLipschitzClass (fun (y : ↥(Icc (-1 : ℝ) 1)) (_ : Fin 1) ↦ (y : ℝ)) Set.univ 1 1 1 ℱ ∧
      empiricalRademacherComplexity ℱ
        (fun _ : Fin 1 ↦ (⟨1, by norm_num, by norm_num⟩ : ↥(Icc (-1 : ℝ) 1))) = 1 ∧
      ∀ (n : ℕ), 0 < n →
        1 / √(3 * (n : ℝ)) ≤ empiricalRademacherComplexity ℱ
          (fun _ : Fin n ↦ (⟨1, by norm_num, by norm_num⟩ : ↥(Icc (-1 : ℝ) 1))) ∧
        1 / √(3 * (n : ℝ)) ≤ absEmpiricalRademacherComplexity ℱ
          (fun _ : Fin n ↦ (⟨1, by norm_num, by norm_num⟩ : ↥(Icc (-1 : ℝ) 1))) := by
  let f₁ : ↥(Icc (-1 : ℝ) 1) → ℝ := fun y ↦ (y : ℝ)
  let z₀ : ↥(Icc (-1 : ℝ) 1) := ⟨1, by norm_num, by norm_num⟩
  let ℱ : Set (↥(Icc (-1 : ℝ) 1) → ℝ) := {f₁, -f₁}
  have hlip : IsCoordLipschitzClass
      (fun (y : ↥(Icc (-1 : ℝ) 1)) (_ : Fin 1) ↦ (y : ℝ)) Set.univ 1 1 1 ℱ := by
    refine ⟨fun y _ _ ↦ abs_le.mpr ⟨y.property.1, y.property.2⟩,
      fun f hf y _ ↦ ?_, fun f hf x _ y _ ↦ ?_⟩
    · rcases hf with rfl | rfl <;> simpa [f₁] using abs_le.mpr ⟨y.property.1, y.property.2⟩
    · rcases hf with rfl | rfl; · simp [f₁]
      simp only [f₁, Pi.neg_apply, Fin.sum_univ_one, one_mul]
      exact le_of_eq (by rw [← neg_sub, abs_neg]; congr 1; ring)
  refine ⟨hlip,
    (empiricalRademacherComplexity_pair_neg_eq (f := f₁) (z₀ := z₀) rfl 1).trans expect_abs_fin_one,
    fun n hn ↦ ?_⟩
  have hlo := (khintchine_rademacher_abs_lower hn).trans_eq
    (empiricalRademacherComplexity_pair_neg_eq (f := f₁) (z₀ := z₀) rfl n).symm
  exact ⟨hlo, hlo.trans (empiricalRademacherComplexity_le_absEmpiricalRademacherComplexity
    ⟨1, fun f hf _ ↦ hlip.2.1 f hf _ (mem_univ _)⟩)⟩

/-- Active Euclidean closed-ball witness in dimension `d = 3`: the signed coordinate projection
class `{x ↦ x₀, x ↦ -x₀}` on the unit closed ball of `EuclideanSpace ℝ (Fin 3)` satisfies the
Euclidean Lipschitz covering and $O(n^{-1/3})$ Rademacher complexity bounds with strictly positive
complexity. -/
theorem exists_lipschitz_euclidean_dim_three_witness :
    let ℱ : Set (↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) → ℝ) :=
      {fun x : ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) ↦ (x.val).ofLp 0,
        -(fun x : ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) ↦ (x.val).ofLp 0)}
    let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 0 then 1 else 0)
    ∃ hx₀ : x₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      IsCoordLipschitzClass
        (fun x : ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) ↦ (x.val).ofLp)
        Set.univ 1 1 1 ℱ ∧
      0 < absEmpiricalRademacherComplexity ℱ (fun _ : Fin 1 ↦ ⟨x₀, hx₀⟩) ∧
      ∀ (n : ℕ), 0 < n →
        ∀ x : Fin n → ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1),
          absEmpiricalRademacherComplexity ℱ x ≤
            lipschitzRadConst 3 1 1 1 * (n : ℝ) ^ (-(1 : ℝ) / (3 : ℝ)) := by
  let f₁ : ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) → ℝ := fun x ↦ (x.val).ofLp 0
  let ℱ : Set (↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) → ℝ) := {f₁, -f₁}
  let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 0 then 1 else 0)
  have hx₀ : x₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [x₀]
  have hX : ∀ x : ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1), ‖x.val‖ ≤ 1 := fun x ↦ by
    have hx := x.property; rwa [Metric.mem_closedBall, dist_zero_right] at hx
  have hlip : IsCoordLipschitzClass
      (fun x : ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) ↦ (x.val).ofLp)
      Set.univ 1 1 1 ℱ := by
    refine isCoordLipschitzClass_of_lipschitz_euclideanSubtype hX ?_ ?_
    · rintro f (rfl | rfl) x <;> simpa [f₁] using (euclidean_coord_abs_le x.val 0).trans (hX x)
    · rintro f (rfl | rfl) x y
      · rw [one_mul, Subtype.dist_eq, dist_eq_norm]; exact euclidean_coord_abs_le (x.val - y.val) 0
      · rw [one_mul, Subtype.dist_eq, dist_eq_norm]
        have heq : |(-f₁) x - (-f₁) y| = |(x.val - y.val).ofLp 0| := by
          simp only [f₁, Pi.neg_apply, PiLp.sub_apply]; rw [← neg_sub, abs_neg]; congr 1; ring
        exact heq.trans_le (euclidean_coord_abs_le (x.val - y.val) 0)
  have hpos : 0 < absEmpiricalRademacherComplexity ℱ (fun _ : Fin 1 ↦ ⟨x₀, hx₀⟩) := by
    have h1 : empiricalRademacherComplexity ℱ (fun _ : Fin 1 ↦ ⟨x₀, hx₀⟩) = 1 :=
      (empiricalRademacherComplexity_pair_neg_eq (by simp [f₁, x₀]) 1).trans expect_abs_fin_one
    exact zero_lt_one.trans_le (h1.symm.le.trans
      (empiricalRademacherComplexity_le_absEmpiricalRademacherComplexity
        ⟨1, fun f hf _ ↦ hlip.2.1 f hf _ (mem_univ _)⟩))
  exact ⟨hx₀, hlip, hpos, fun n hn x ↦
    absEmpiricalRademacherComplexity_le_of_isCoordLipschitzClass (by decide) hn
      (fun _ ↦ mem_univ _) zero_le_one zero_lt_one zero_le_one hlip⟩

end SharpnessWitnesses

end ProbabilityTheory
