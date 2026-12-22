module

public import PaperLib.Analysis.Fourier.Vilenkin.System
public import Mathlib.Probability.Martingale.Basic

import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# Vilenkin Cylinder Filtration, Martingale Hardy Spaces, and Martingale `p`-Atoms

This module develops the cylinder filtration `\{\mathcal{F}_n\}_{n \in \mathbb{N}}` on
`Vilenkin.Group m`, conditional expectations as radix-scale Fourier partial sums `S_{M_n}`,
martingale maximal functions and Hardy spaces `H_p(G_m)`, stabilized martingale Vilenkin--Fourier
coefficients, partial sums, Fejér means, maximal Fejér operators with `liminf` lower bounds, and
Vilenkin martingale `p`-atoms.

## Main declarations

- `Vilenkin.filtration`: the cylinder filtration `ℱ_n` of events depending only on coordinates
  `k < n`, with characterizations of `ℱ_n`-measurable sets
  (`Vilenkin.measurableSet_filtration_iff`), `ℱ_n`-strongly measurable maps
  (`Vilenkin.stronglyMeasurable_filtration_iff`), measurability and
  boundedness of finite-coordinate maps (`Vilenkin.measurable_of_dependsOn_range`,
  `Vilenkin.bounded_of_stronglyMeasurable_filtration`), and conditional expectations
  `Vilenkin.condExp_filtration_ae_eq`, `Vilenkin.martingale_partialSum`,
  `Vilenkin.partialSum_radix_martingale_eq`.
- `Vilenkin.martingaleMax`, `Vilenkin.martingaleHardyLinteg`, `Vilenkin.martingaleHardyNorm`,
  `Vilenkin.IsMartingaleHardy`: martingale maximal function `f^*`, `H_p` Lebesgue integral
  `∫⁻ (f^*)^p dμ`, Hardy quasi-norm `‖f‖_{H_p}`, and Hardy space membership `f ∈ H_p(G_m)`.
- `Vilenkin.fourierCoeffMg`, `Vilenkin.partialSumMg`, `Vilenkin.fejerMeanMg`, `Vilenkin.fejerMax`,
  `Vilenkin.fejerMaxMg`, `Vilenkin.logFejerMax`, `Vilenkin.logFejerMaxMg`: stabilized martingale
  Fourier coefficients, partial sums, Fejér means, and maximal Fejér operators with `liminf` lower
  bounds.
- `Vilenkin.IsMartingaleAtomOn`, `Vilenkin.IsMartingaleAtom`: Vilenkin martingale `p`-atoms on
  cylinders `I_N(x₀)`, translation invariance (`Vilenkin.isMartingaleAtomOn_translate`),
  integrability (`Vilenkin.integrable_of_isMartingaleAtomOn`), and cylinder `L^p` bounds
  (`Vilenkin.lintegral_cylinder_rpow_le_of_bound`).

## References

* George Tephnadze, *On The maximal operators of Vilenkin-Fejér means*, arXiv:1410.6416 (2014)
  (source licensed under CC-PDDC).
-/

@[expose] public section

open Complex Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal Real

namespace Vilenkin

open PaperLib.Vilenkin

private lemma hm_pos {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (k : ℕ) : 0 < m k :=
  lt_of_lt_of_le (by omega) (hm k)

private lemma hm_neZero {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (k : ℕ) : NeZero (m k) :=
  ⟨(hm_pos hm k).ne'⟩

private lemma zmod_countable (k : ℕ) : Countable (ZMod k) := by
  cases k with
  | zero => exact (inferInstance : Countable ℤ)
  | succ _ => exact Finite.to_countable

private lemma zmod_measurableSingletonClass (k : ℕ) : MeasurableSingletonClass (ZMod k) := by
  cases k with
  | zero => exact (inferInstance : MeasurableSingletonClass ℤ)
  | succ k => exact (inferInstance : MeasurableSingletonClass (Fin (k + 1)))

private lemma cylinder_updateFinset_disjoint (m : ℕ → ℕ) (n : ℕ)
    {w₁ w₂ : ∀ k : Finset.range n, ZMod (m k)} (hne : w₁ ≠ w₂) :
    Disjoint (cylinder m n (Function.updateFinset (0 : Group m) (Finset.range n) w₁))
      (cylinder m n (Function.updateFinset (0 : Group m) (Finset.range n) w₂)) := by
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  apply hne
  ext ⟨k, hk⟩
  have hkn : k < n := Finset.mem_range.1 hk
  have h1 : Function.updateFinset (0 : Group m) (Finset.range n) w₁ k = w₁ ⟨k, hk⟩ := by
    simp [Function.updateFinset, hk]
  have h2 : Function.updateFinset (0 : Group m) (Finset.range n) w₂ k = w₂ ⟨k, hk⟩ := by
    simp [Function.updateFinset, hk]
  rw [← h1, ← h2]
  exact (mem_cylinder_iff.1 hz₁ k hkn).symm.trans (mem_cylinder_iff.1 hz₂ k hkn)

/-! ### Section 1: Vilenkin cylinder filtration and martingales -/

/-- The canonical cylinder filtration `ℱ_n` on `Vilenkin.Group m`, consisting of events
depending only on the coordinates `k < n`. -/
def filtration (m : ℕ → ℕ) :
    Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (Group m)) where
  seq n := Filtration.piFinset (Finset.range n)
  mono' _ _ h := Filtration.piFinset.mono (Finset.range_mono h)
  le' n := Filtration.piFinset.le (Finset.range n)

/-- Definitional unfolding of `Vilenkin.filtration`. -/
theorem filtration_def (m : ℕ → ℕ) (n : ℕ) :
    filtration m n = Filtration.piFinset (Finset.range n) := rfl

/-- Characterization of `Vilenkin.filtration m n`-measurable sets as unions of rank-`n`
cylinders. -/
theorem measurableSet_filtration_iff {m : ℕ → ℕ} {n : ℕ} {s : Set (Group m)} :
    MeasurableSet[filtration m n] s ↔
      ∀ x y : Group m, (∀ k < n, x k = y k) → (x ∈ s ↔ y ∈ s) := by
  constructor
  · rintro ⟨t, -, rfl⟩ x y hxy
    simp [show (Finset.range n).restrict x = (Finset.range n).restrict y from
      funext fun ⟨k, hk⟩ ↦ hxy k (Finset.mem_range.mp hk)]
  · intro hconst
    have (k : ℕ) : Countable (ZMod (m k)) := zmod_countable (m k)
    have (k : ℕ) : MeasurableSingletonClass (ZMod (m k)) := zmod_measurableSingletonClass (m k)
    let t : Set (∀ k : Finset.range n, ZMod (m k)) :=
      {w | (fun k ↦ if hk : k < n then w ⟨k, Finset.mem_range.mpr hk⟩ else 0) ∈ s}
    have ht : MeasurableSet t := by
      rw [← Set.biUnion_of_singleton t]
      exact MeasurableSet.biUnion (Set.to_countable _) fun w _ ↦ MeasurableSet.singleton w
    refine ⟨t, ht, ?_⟩
    ext x
    exact hconst _ x fun k hk ↦ by simp [hk]

/-- Every rank-`n` cylinder `cylinder m n x` is `ℱ_n`-measurable. -/
@[measurability]
theorem measurableSet_cylinder_filtration (m : ℕ → ℕ) (n : ℕ) (x : Group m) :
    MeasurableSet[filtration m n] (cylinder m n x) :=
  measurableSet_filtration_iff.mpr fun _ _ hyz ↦ ⟨fun hy k hk ↦
    (hyz k hk).symm.trans (hy k hk), fun hz k hk ↦ (hyz k hk).trans (hz k hk)⟩

/-- At time `0`, the Vilenkin cylinder `σ`-algebra is the trivial `σ`-algebra `⊥`. -/
@[simp, grind =]
theorem filtration_zero (m : ℕ → ℕ) : filtration m 0 = ⊥ := by
  refine le_antisymm (fun s hs ↦ ?_) bot_le
  rw [measurableSet_filtration_iff] at hs
  by_cases h0 : (0 : Group m) ∈ s
  · rw [show s = Set.univ from Set.eq_univ_iff_forall.mpr fun x ↦
      (hs 0 x fun _ hk ↦ absurd hk (Nat.not_lt_zero _)).mp h0]
    exact @MeasurableSet.univ _ ⊥
  · rw [show s = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun x ↦
      mt (hs x 0 fun _ hk ↦ absurd hk (Nat.not_lt_zero _)).mp h0]
    exact @MeasurableSet.empty _ ⊥

/-- A function into a pseudo-metrizable `T1` space is `ℱ_n`-strongly measurable if and only if
it depends only on coordinates `k < n`. -/
theorem stronglyMeasurable_filtration_iff {m : ℕ → ℕ} {n : ℕ}
    {E : Type*} [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E] [T1Space E]
    {f : Group m → E} :
    StronglyMeasurable[filtration m n] f ↔ DependsOn f (Finset.range n) := by
  refine ⟨fun hf ↦ hf.dependsOn_of_piFinset, fun hconst ↦ ?_⟩
  have (k : ℕ) : Countable (ZMod (m k)) := zmod_countable (m k)
  have (k : ℕ) : MeasurableSingletonClass (ZMod (m k)) := zmod_measurableSingletonClass (m k)
  let g : (∀ k : Finset.range n, ZMod (m k)) → E :=
    fun w ↦ f (fun k ↦ if hk : k < n then w ⟨k, Finset.mem_range.mpr hk⟩ else 0)
  rw [show f = g ∘ (Finset.range n).restrict from
    funext fun x ↦ hconst fun k hk ↦ by simp [Finset.mem_range.1 (Finset.mem_coe.1 hk)]]
  refine StronglyMeasurable.comp_measurable (by
    borelize E
    refine stronglyMeasurable_iff_measurable_separable.mpr
      ⟨fun s _ ↦ ?_, (Set.countable_range g).isSeparable⟩
    rw [← Set.biUnion_of_singleton (g ⁻¹' s)]
    exact MeasurableSet.biUnion (Set.to_countable _) fun w _ ↦ MeasurableSet.singleton w)
    (comap_measurable _)

/-- Any function on `Vilenkin.Group m` depending only on coordinates `k < n` is Borel-measurable
(with respect to any measurable space structure on the codomain). -/
theorem measurable_of_dependsOn_range {m : ℕ → ℕ} {n : ℕ} {E : Type*} [MeasurableSpace E]
    {f : Group m → E} (hf : DependsOn f (Finset.range n)) : Measurable f := by
  have (k : ℕ) : Countable (ZMod (m k)) := zmod_countable (m k)
  have (k : ℕ) : MeasurableSingletonClass (ZMod (m k)) := zmod_measurableSingletonClass (m k)
  let s := Finset.range n
  let g : (∀ k : s, ZMod (m k)) → E :=
    fun w ↦ f (fun k ↦ if hk : k < n then w ⟨k, Finset.mem_range.mpr hk⟩ else 0)
  rw [show f = g ∘ s.restrict from
    funext fun x ↦ hf fun k hk ↦ by simp [s, Finset.mem_range.1 (Finset.mem_coe.1 hk)]]
  have hg : @Measurable (∀ k : s, ZMod (m k)) E MeasurableSpace.pi _ g := fun t _ ↦ by
    rw [← Set.biUnion_of_singleton (g ⁻¹' t)]
    exact MeasurableSet.biUnion (Set.to_countable _) fun w _ ↦ MeasurableSet.singleton w
  exact hg.comp (Finset.measurable_restrict s)

/-- Two `ℱ_n`-strongly measurable functions that agree `haarMeasure m hm`-almost everywhere
are equal everywhere on `Vilenkin.Group m`. -/
theorem eq_of_ae_eq_of_stronglyMeasurable_filtration {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {n : ℕ} {E : Type*} [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    [T1Space E] {f g : Group m → E}
    (hf : StronglyMeasurable[filtration m n] f) (hg : StronglyMeasurable[filtration m n] g)
    (hfg : f =ᵐ[haarMeasure m hm] g) : ∀ x : Group m, f x = g x := fun x ↦ by
  by_contra hne
  have hle := (measure_mono (show cylinder m n x ⊆ {y | f y ≠ g y} from fun y hy ↦ by
    rw [Set.mem_ofPred_eq,
      stronglyMeasurable_filtration_iff.mp hf fun k hk ↦
        mem_cylinder_iff.1 hy k (Finset.mem_range.1 (Finset.mem_coe.1 hk)),
      stronglyMeasurable_filtration_iff.mp hg fun k hk ↦
        mem_cylinder_iff.1 hy k (Finset.mem_range.1 (Finset.mem_coe.1 hk))]
    exact hne)).trans_eq (ae_iff.mp hfg)
  rw [haarMeasure_cylinder hm] at hle
  exact not_lt_of_ge hle (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _))

/-- Any `ℱ_n`-strongly measurable function into a normed space is bounded. -/
theorem bounded_of_stronglyMeasurable_filtration {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] {f : Group m → E}
    (hf : StronglyMeasurable[filtration m n] f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : Group m, ‖f x‖ ≤ B := by
  let _ : ∀ k, NeZero (m k) := hm_neZero hm
  let s := Finset.range n
  let S : Finset ℝ :=
    Finset.univ.image fun w : ∀ k : s, ZMod (m k) ↦
      ‖f (Function.updateFinset (0 : Group m) s w)‖
  have h0 : ‖f (Function.updateFinset (0 : Group m) s 0)‖ ∈ S :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  refine ⟨S.max' ⟨_, h0⟩, (norm_nonneg _).trans (Finset.le_max' S _ h0), fun x ↦ ?_⟩
  have heq : f x = f (Function.updateFinset (0 : Group m) s (s.restrict x)) :=
    (stronglyMeasurable_filtration_iff.mp hf) fun k hk ↦ by
      have hks : k ∈ s := Finset.mem_coe.1 hk
      simp [Function.updateFinset, hks]
  rw [heq]
  exact Finset.le_max' S _ (Finset.mem_image_of_mem _ (Finset.mem_univ (s.restrict x)))

/-- Any `ℱ_n`-strongly measurable function into a normed space is `haarMeasure m hm`-integrable. -/
theorem integrable_of_stronglyMeasurable_filtration {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] {f : Group m → E}
    (hf : StronglyMeasurable[filtration m n] f) : Integrable f (haarMeasure m hm) :=
  integrable_of_dependsOn_range hm (stronglyMeasurable_filtration_iff.mp hf)

/-- The Dirichlet partial sum `S_{M_n} f` is `ℱ_n`-strongly measurable. -/
theorem stronglyMeasurable_partialSum_radix {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    (n : ℕ) (f : Group m → ℂ) :
    StronglyMeasurable[filtration m n] (partialSum m hm (radix m n) f) :=
  stronglyMeasurable_filtration_iff.mpr (dependsOn_partialSum hm le_rfl f)

/-- If `g` depends only on coordinates `k < K` and `K ≤ n`, then `S_{M_n} g = g` everywhere. -/
theorem partialSum_radix_eq_self_of_dependsOn {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {K n : ℕ} (hKn : K ≤ n) {g : Group m → ℂ} (hg : DependsOn g (Finset.range K))
    (x : Group m) : partialSum m hm (radix m n) g x = g x := by
  rw [partialSum_radix_eq_setAverage hm n (integrable_of_dependsOn_range hm hg) x,
    setIntegral_congr_fun (measurableSet_cylinder m n x) fun y hy ↦ hg fun k hk ↦
      mem_cylinder_iff.1 hy k ((Finset.mem_range.1 (Finset.mem_coe.1 hk)).trans_le hKn),
    setIntegral_const, measureReal_def, haarMeasure_cylinder hm,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul]
  push_cast
  rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (radix_ne_zero (hm_pos hm) n)), one_mul]

/-- The conditional expectation of an integrable function `f` with respect to `ℱ_n` agrees
almost everywhere with the Fourier partial sum `S_{M_n} f`. -/
theorem condExp_filtration_ae_eq {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (n : ℕ)
    {f : Group m → ℂ} (hf : Integrable f (haarMeasure m hm)) :
    (haarMeasure m hm)[f | filtration m n] =ᵐ[haarMeasure m hm]
      partialSum m hm (radix m n) f := by
  classical
  have hsm := stronglyMeasurable_partialSum_radix hm n f
  refine (ae_eq_condExp_of_forall_setIntegral_eq (filtration m |>.le n) hf
    (fun s _ _ ↦ (integrable_of_stronglyMeasurable_filtration hm hsm).integrableOn)
    (fun s hs _ ↦ ?_) hsm.aestronglyMeasurable).symm
  let _ : ∀ k, NeZero (m k) := hm_neZero hm
  have hconst_s := measurableSet_filtration_iff.mp hs
  let embed : (∀ k : Finset.range n, ZMod (m k)) → Group m :=
    fun w ↦ Function.updateFinset (0 : Group m) (Finset.range n) w
  let W : Finset (∀ k : Finset.range n, ZMod (m k)) := Finset.univ.filter fun w ↦ embed w ∈ s
  have hdisj : (W : Set (∀ k : Finset.range n, ZMod (m k))).PairwiseDisjoint
      (fun w ↦ cylinder m n (embed w)) :=
    fun _ _ _ _ h ↦ cylinder_updateFinset_disjoint m n h
  rw [show s = ⋃ w ∈ W, cylinder m n (embed w) from by
      ext y
      simp only [Set.mem_iUnion, exists_prop, mem_cylinder_iff, W, Finset.mem_filter,
        Finset.mem_univ, true_and]
      refine ⟨fun hy ↦ ?_, fun ⟨w, hws, hyw⟩ ↦ (hconst_s _ y fun k hk ↦ (hyw k hk).symm).mp hws⟩
      let w : ∀ k : Finset.range n, ZMod (m k) := (Finset.range n).restrict y
      have heq : ∀ k < n, y k = embed w k := fun k hk ↦ by
        simp [embed, w, Function.updateFinset, hk]
      exact ⟨w, (hconst_s y _ heq).mp hy, heq⟩,
    integral_biUnion_finset W (fun w _ ↦ measurableSet_cylinder m n _) hdisj
      (fun w _ ↦ (integrable_of_stronglyMeasurable_filtration hm hsm).integrableOn),
    integral_biUnion_finset W (fun w _ ↦ measurableSet_cylinder m n _) hdisj
      (fun w _ ↦ hf.integrableOn)]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hdep := dependsOn_partialSum hm (n := radix m n) le_rfl f
  rw [setIntegral_congr_fun (measurableSet_cylinder m n _) (fun y hy ↦ hdep fun k hk ↦
      mem_cylinder_iff.1 hy k (Finset.mem_range.1 (Finset.mem_coe.1 hk))),
    setIntegral_const, measureReal_def, haarMeasure_cylinder hm, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Complex.real_smul, partialSum_radix_eq_setAverage hm n hf (embed w)]
  push_cast
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (radix_ne_zero (hm_pos hm) n)), one_mul]

/-- The radix-block Fourier partial sums `(S_{M_n} f)_{n ∈ ℕ}` of any integrable function `f`
form a martingale with respect to `(Vilenkin.filtration m, Vilenkin.haarMeasure m hm)`. -/
theorem martingale_partialSum {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {f : Group m → ℂ} (hf : Integrable f (haarMeasure m hm)) :
    Martingale (fun n ↦ partialSum m hm (radix m n) f) (filtration m) (haarMeasure m hm) :=
  (martingale_condExp f (filtration m) (haarMeasure m hm)).congr
    (fun n ↦ stronglyMeasurable_partialSum_radix hm n f)
    (fun n ↦ condExp_filtration_ae_eq hm n hf)

/-- For any martingale `(f_n)_{n ∈ ℕ}` with respect to `Vilenkin.filtration m` and `n ≤ K`,
`S_{M_n} (f_K) = f_n` everywhere on `Vilenkin.Group m`. -/
theorem partialSum_radix_martingale_eq_of_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {f : ℕ → Group m → ℂ} (hf : Martingale f (filtration m) (haarMeasure m hm))
    {n K : ℕ} (hnK : n ≤ K) (x : Group m) :
    partialSum m hm (radix m n) (f K) x = f n x :=
  eq_of_ae_eq_of_stronglyMeasurable_filtration hm
    (stronglyMeasurable_partialSum_radix hm n (f K)) (hf.stronglyMeasurable n)
    ((condExp_filtration_ae_eq hm n (hf.integrable K)).symm.trans (hf.condExp_ae_eq hnK)) x

/-- For any martingale `(f_n)_{n ∈ ℕ}`, `S_{M_n} (f_K) = f_{min n K}` everywhere. -/
theorem partialSum_radix_martingale_eq {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {f : ℕ → Group m → ℂ} (hf : Martingale f (filtration m) (haarMeasure m hm))
    (n K : ℕ) (x : Group m) :
    partialSum m hm (radix m n) (f K) x = f (min n K) x := by
  rcases le_total n K with h | h
  · rw [min_eq_left h]
    exact partialSum_radix_martingale_eq_of_le hm hf h x
  · rw [min_eq_right h]
    exact partialSum_radix_eq_self_of_dependsOn hm h
      (stronglyMeasurable_filtration_iff.mp (hf.stronglyMeasurable K)) x

/-! ### Section 2: Martingale maximal function, Hardy spaces, and martingale Fejér means -/

/-- The martingale maximal function `f^*(x) = sup_{n ∈ ℕ} ‖f_n(x)‖`. -/
noncomputable def martingaleMax {m : ℕ → ℕ}
    (f : ℕ → Group m → ℂ) (x : Group m) : ℝ≥0∞ := ⨆ n : ℕ, (‖f n x‖₊ : ℝ≥0∞)

/-- Definitional unfolding of `Vilenkin.martingaleMax`. -/
theorem martingaleMax_def {m : ℕ → ℕ} (f : ℕ → Group m → ℂ) (x : Group m) :
    martingaleMax f x = ⨆ n : ℕ, (‖f n x‖₊ : ℝ≥0∞) := rfl

/-- Pointwise domination of `‖f_n(x)‖₊` by `martingaleMax f x`. -/
theorem norm_le_martingaleMax {m : ℕ → ℕ} (f : ℕ → Group m → ℂ) (n : ℕ) (x : Group m) :
    (‖f n x‖₊ : ℝ≥0∞) ≤ martingaleMax f x :=
  le_iSup (fun k ↦ (‖f k x‖₊ : ℝ≥0∞)) n

/-- Measurability of `Vilenkin.martingaleMax`. -/
@[fun_prop]
theorem measurable_martingaleMax {m : ℕ → ℕ} {f : ℕ → Group m → ℂ}
    (hf : ∀ n, Measurable (f n)) : Measurable (martingaleMax f) :=
  Measurable.iSup fun n ↦ (hf n).eNorm

/-- Subadditivity of `Vilenkin.martingaleMax`. -/
theorem martingaleMax_add_le {m : ℕ → ℕ} (f g : ℕ → Group m → ℂ) (x : Group m) :
    martingaleMax (f + g) x ≤ martingaleMax f x + martingaleMax g x :=
  iSup_le fun n ↦ (eNorm_add_le (f n x) (g n x)).trans
    (add_le_add (norm_le_martingaleMax f n x) (norm_le_martingaleMax g n x))

/-- The `p`-th power Hardy integral `∫⁻ x, (f^*(x))^p dμ(x)`. -/
noncomputable def martingaleHardyLinteg (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (p : ℝ)
    (f : ℕ → Group m → ℂ) : ℝ≥0∞ :=
  ∫⁻ x, (martingaleMax f x) ^ p ∂(haarMeasure m hm)

/-- Definitional unfolding of `Vilenkin.martingaleHardyLinteg`. -/
theorem martingaleHardyLinteg_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (p : ℝ)
    (f : ℕ → Group m → ℂ) :
    martingaleHardyLinteg m hm p f = ∫⁻ x, (martingaleMax f x) ^ p ∂(haarMeasure m hm) := rfl

/-- The martingale Hardy `H_p(G_m)` quasi-norm `‖f‖_{H_p} = (∫⁻ (f^*)^p dμ)^{1/p}`. -/
noncomputable def martingaleHardyNorm (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (p : ℝ)
    (f : ℕ → Group m → ℂ) : ℝ≥0∞ :=
  (martingaleHardyLinteg m hm p f) ^ (1 / p)

/-- Definitional unfolding of `Vilenkin.martingaleHardyNorm`. -/
theorem martingaleHardyNorm_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (p : ℝ)
    (f : ℕ → Group m → ℂ) :
    martingaleHardyNorm m hm p f = (martingaleHardyLinteg m hm p f) ^ (1 / p) := rfl

/-- Membership in the Vilenkin martingale Hardy space `H_p(G_m)`. -/
def IsMartingaleHardy (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (p : ℝ)
    (f : ℕ → Group m → ℂ) : Prop :=
  Martingale f (filtration m) (haarMeasure m hm) ∧ martingaleHardyNorm m hm p f < ⊤

/-- Definitional unfolding of `Vilenkin.IsMartingaleHardy`. -/
theorem isMartingaleHardy_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (p : ℝ)
    (f : ℕ → Group m → ℂ) :
    IsMartingaleHardy m hm p f =
      (Martingale f (filtration m) (haarMeasure m hm) ∧ martingaleHardyNorm m hm p f < ⊤) := rfl

/-- Characterization of `Vilenkin.IsMartingaleHardy`. -/
@[grind =]
theorem isMartingaleHardy_iff {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k} {p : ℝ}
    {f : ℕ → Group m → ℂ} :
    IsMartingaleHardy m hm p f ↔
      Martingale f (filtration m) (haarMeasure m hm) ∧ martingaleHardyNorm m hm p f < ⊤ := Iff.rfl

/-- The `i`-th Vilenkin--Fourier coefficient of a martingale `f = (f_n)_{n ∈ ℕ}`, defined via
the stabilized time `i + 1` (since `i < M_{i+1}`). -/
noncomputable def fourierCoeffMg (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k)
    (f : ℕ → Group m → ℂ) (i : ℕ) : ℂ :=
  fourierCoeff m hm (f (i + 1)) i

/-- Definitional unfolding of `Vilenkin.fourierCoeffMg`. -/
theorem fourierCoeffMg_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k)
    (f : ℕ → Group m → ℂ) (i : ℕ) :
    fourierCoeffMg m hm f i = fourierCoeff m hm (f (i + 1)) i := rfl

private theorem fourierCoeff_eq_of_martingale_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {f : ℕ → Group m → ℂ} (hf : Martingale f (filtration m) (haarMeasure m hm))
    {i k l : ℕ} (hkl : k ≤ l) (hik : i < radix m k) :
    fourierCoeff m hm (f k) i = fourierCoeff m hm (f l) i := by
  classical
  let _ : ∀ j, NeZero (m j) := hm_neZero hm
  let embed : (∀ j : Finset.range k, ZMod (m j)) → Group m :=
    fun w ↦ Function.updateFinset (0 : Group m) (Finset.range k) w
  have hdisj : ((Finset.univ : Finset (∀ j : Finset.range k, ZMod (m j))) :
      Set (∀ j : Finset.range k, ZMod (m j))).PairwiseDisjoint
      (fun w ↦ cylinder m k (embed w)) :=
    fun _ _ _ _ h ↦ cylinder_updateFinset_disjoint m k h
  have huniv : (Set.univ : Set (Group m)) =
      ⋃ w ∈ (Finset.univ : Finset (∀ j : Finset.range k, ZMod (m j))), cylinder m k (embed w) := by
    ext y
    simp only [Set.mem_univ, Set.mem_iUnion, Finset.mem_univ, exists_true_left, mem_cylinder_iff,
      true_iff]
    refine ⟨(Finset.range k).restrict y, fun j hj ↦ ?_⟩
    simp [embed, Function.updateFinset, hj]
  have hint : ∀ n, Integrable (fun x ↦ f n x * star (vilenkinFun m i x)) (haarMeasure m hm) :=
    fun n ↦ (hf.integrable n).mul_bdd (c := 1)
      ((continuous_star (R := ℂ)).measurable.comp
        (measurable_vilenkinFun m i)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by simp [norm_vilenkinFun])
  rw [fourierCoeff_def, fourierCoeff_def, ← setIntegral_univ,
    ← setIntegral_univ (f := fun x ↦ f l x * star (vilenkinFun m i x)), huniv,
    integral_biUnion_finset Finset.univ (fun w _ ↦ measurableSet_cylinder m k _) hdisj
      (fun w _ ↦ (hint k).integrableOn),
    integral_biUnion_finset Finset.univ (fun w _ ↦ measurableSet_cylinder m k _) hdisj
      (fun w _ ↦ (hint l).integrableOn)]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hcongr (n : ℕ) : Set.EqOn (fun x ↦ f n x * star (vilenkinFun m i x))
      (fun x ↦ f n x * star (vilenkinFun m i (embed w))) (cylinder m k (embed w)) :=
    fun y hy ↦ by dsimp only; rw [vilenkinFun_const_on_cylinder hm hik hy]
  rw [setIntegral_congr_fun (measurableSet_cylinder m k _) (hcongr k),
    setIntegral_congr_fun (measurableSet_cylinder m k _) (hcongr l),
    integral_mul_const, integral_mul_const,
    hf.setIntegral_eq hkl (measurableSet_cylinder_filtration m k _)]

/-- Stabilization of martingale Fourier coefficients: whenever `i < M_k`, the `i`-th Fourier
coefficient of `f_k` equals `fourierCoeffMg m hm f i`. -/
theorem fourierCoeff_martingale_eq {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {f : ℕ → Group m → ℂ} (hf : Martingale f (filtration m) (haarMeasure m hm))
    {i k : ℕ} (hik : i < radix m k) :
    fourierCoeff m hm (f k) i = fourierCoeffMg m hm f i := by
  have h1 : i < 2 ^ i := Nat.lt_two_pow_self
  have h2 : 2 ^ i < 2 ^ (i + 1) := by rw [pow_succ']; omega
  rw [fourierCoeffMg_def,
    fourierCoeff_eq_of_martingale_le hm hf (le_max_left k (i + 1)) hik,
    ← fourierCoeff_eq_of_martingale_le hm hf (le_max_right k (i + 1))
      ((h1.trans h2).trans_le (two_pow_le_radix hm (i + 1)))]

/-- The `n`-th Vilenkin--Fourier partial sum `S_n f` of a martingale `f`. -/
noncomputable def partialSumMg (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (n : ℕ)
    (f : ℕ → Group m → ℂ) (x : Group m) : ℂ :=
  ∑ k ∈ Finset.range n, fourierCoeffMg m hm f k * vilenkinFun m k x

/-- Definitional unfolding of `Vilenkin.partialSumMg`. -/
theorem partialSumMg_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (n : ℕ)
    (f : ℕ → Group m → ℂ) (x : Group m) :
    partialSumMg m hm n f x =
      ∑ k ∈ Finset.range n, fourierCoeffMg m hm f k * vilenkinFun m k x := rfl

/-- The `0`-th martingale partial sum is identically zero. -/
@[simp, grind =]
theorem partialSumMg_zero (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k)
    (f : ℕ → Group m → ℂ) (x : Group m) : partialSumMg m hm 0 f x = 0 := by
  simp [partialSumMg_def]

/-- Whenever `n ≤ M_K`, `S_n (f_K)` agrees with the martingale partial sum `S_n f`. -/
theorem partialSum_martingale_eq {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {f : ℕ → Group m → ℂ} (hf : Martingale f (filtration m) (haarMeasure m hm))
    {n K : ℕ} (hnK : n ≤ radix m K) (x : Group m) :
    partialSum m hm n (f K) x = partialSumMg m hm n f x := by
  rw [partialSum_def, partialSumMg_def]
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [fourierCoeff_martingale_eq hm hf ((Finset.mem_range.mp hk).trans_le hnK)]

/-- The `n`-th Vilenkin--Fejér mean `σ_n f` of a martingale `f`. -/
noncomputable def fejerMeanMg (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (n : ℕ)
    (f : ℕ → Group m → ℂ) (x : Group m) : ℂ :=
  (n : ℂ)⁻¹ * ∑ k ∈ Finset.range n, partialSumMg m hm k f x

/-- Definitional unfolding of `Vilenkin.fejerMeanMg`. -/
theorem fejerMeanMg_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (n : ℕ)
    (f : ℕ → Group m → ℂ) (x : Group m) :
    fejerMeanMg m hm n f x =
      (n : ℂ)⁻¹ * ∑ k ∈ Finset.range n, partialSumMg m hm k f x := rfl

/-- The `0`-th martingale Fejér mean is identically zero. -/
@[simp, grind =]
theorem fejerMeanMg_zero (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k)
    (f : ℕ → Group m → ℂ) (x : Group m) : fejerMeanMg m hm 0 f x = 0 := by
  simp [fejerMeanMg_def]

/-- The `1`-st martingale Fejér mean is identically zero. -/
@[simp, grind =]
theorem fejerMeanMg_one (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k)
    (f : ℕ → Group m → ℂ) (x : Group m) : fejerMeanMg m hm 1 f x = 0 := by
  simp [fejerMeanMg_def]

/-- Whenever `n ≤ M_K`, `σ_n (f_K)` agrees with the martingale Fejér mean `σ_n f`. -/
theorem fejerMean_martingale_eq {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {f : ℕ → Group m → ℂ} (hf : Martingale f (filtration m) (haarMeasure m hm))
    {n K : ℕ} (hnK : n ≤ radix m K) (x : Group m) :
    fejerMean m hm n (f K) x = fejerMeanMg m hm n f x := by
  rw [fejerMean_def, fejerMeanMg_def]
  congr 1
  exact Finset.sum_congr rfl fun k hk ↦
    partialSum_martingale_eq hm hf ((Finset.mem_range.mp hk).le.trans hnK) x

/-- The maximal Vilenkin--Fejér operator `σ^* g(x) = sup_{n ≥ 1} ‖σ_n g(x)‖`. -/
noncomputable def fejerMax (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (g : Group m → ℂ)
    (x : Group m) : ℝ≥0∞ :=
  ⨆ n : ℕ+, (‖fejerMean m hm n g x‖₊ : ℝ≥0∞)

/-- Definitional unfolding of `Vilenkin.fejerMax`. -/
theorem fejerMax_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (g : Group m → ℂ) (x : Group m) :
    fejerMax m hm g x = ⨆ n : ℕ+, (‖fejerMean m hm n g x‖₊ : ℝ≥0∞) := rfl

/-- The martingale maximal Vilenkin--Fejér operator `σ^* f(x) = sup_{n ≥ 1} ‖σ_n f(x)‖`. -/
noncomputable def fejerMaxMg (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (f : ℕ → Group m → ℂ)
    (x : Group m) : ℝ≥0∞ :=
  ⨆ n : ℕ+, (‖fejerMeanMg m hm n f x‖₊ : ℝ≥0∞)

/-- Definitional unfolding of `Vilenkin.fejerMaxMg`. -/
theorem fejerMaxMg_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (f : ℕ → Group m → ℂ) (x : Group m) :
    fejerMaxMg m hm f x = ⨆ n : ℕ+, (‖fejerMeanMg m hm n f x‖₊ : ℝ≥0∞) := rfl

/-- The logarithmic maximal Vilenkin--Fejér operator
`σ̃^* g(x) = sup_{n ≥ 1} ‖σ_n g(x)‖ / log²(n + 1)`. -/
noncomputable def logFejerMax (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (g : Group m → ℂ)
    (x : Group m) : ℝ≥0∞ :=
  ⨆ n : ℕ+, (‖fejerMean m hm n g x‖₊ : ℝ≥0∞) / ENNReal.ofReal ((Real.log ((n : ℝ) + 1)) ^ 2)

/-- Definitional unfolding of `Vilenkin.logFejerMax`. -/
theorem logFejerMax_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (g : Group m → ℂ) (x : Group m) :
    logFejerMax m hm g x = ⨆ n : ℕ+,
      (‖fejerMean m hm n g x‖₊ : ℝ≥0∞) / ENNReal.ofReal ((Real.log ((n : ℝ) + 1)) ^ 2) := rfl

/-- The martingale logarithmic maximal Vilenkin--Fejér operator
`σ̃^* f(x) = sup_{n ≥ 1} ‖σ_n f(x)‖ / log²(n + 1)`. -/
noncomputable def logFejerMaxMg (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (f : ℕ → Group m → ℂ)
    (x : Group m) : ℝ≥0∞ :=
  ⨆ n : ℕ+, (‖fejerMeanMg m hm n f x‖₊ : ℝ≥0∞) / ENNReal.ofReal ((Real.log ((n : ℝ) + 1)) ^ 2)

/-- Definitional unfolding of `Vilenkin.logFejerMaxMg`. -/
theorem logFejerMaxMg_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (f : ℕ → Group m → ℂ)
    (x : Group m) :
    logFejerMaxMg m hm f x = ⨆ n : ℕ+,
      (‖fejerMeanMg m hm n f x‖₊ : ℝ≥0∞) / ENNReal.ofReal ((Real.log ((n : ℝ) + 1)) ^ 2) := rfl

/-- Measurability of `Vilenkin.fejerMax`. -/
@[fun_prop]
theorem measurable_fejerMax (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (g : Group m → ℂ) :
    Measurable (fejerMax m hm g) :=
  Measurable.iSup fun n ↦ (measurable_fejerMean m hm n g).eNorm

/-- Measurability of `Vilenkin.logFejerMax`. -/
@[fun_prop]
theorem measurable_logFejerMax (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (g : Group m → ℂ) :
    Measurable (logFejerMax m hm g) :=
  Measurable.iSup fun n ↦ ((measurable_fejerMean m hm n g).eNorm).div_const _

/-- Subadditivity of `Vilenkin.fejerMax` on integrable functions. -/
theorem fejerMax_add_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {g₁ g₂ : Group m → ℂ} (hg₁ : Integrable g₁ (haarMeasure m hm))
    (hg₂ : Integrable g₂ (haarMeasure m hm)) (x : Group m) :
    fejerMax m hm (g₁ + g₂) x ≤ fejerMax m hm g₁ x + fejerMax m hm g₂ x :=
  iSup_le fun n ↦ by
    rw [fejerMean_add hm n hg₁ hg₂ x]
    exact (eNorm_add_le (fejerMean m hm n g₁ x) (fejerMean m hm n g₂ x)).trans
      (add_le_add (le_iSup (fun k : ℕ+ ↦ (‖fejerMean m hm k g₁ x‖₊ : ℝ≥0∞)) n)
        (le_iSup (fun k : ℕ+ ↦ (‖fejerMean m hm k g₂ x‖₊ : ℝ≥0∞)) n))

/-- Subadditivity of `Vilenkin.logFejerMax` on integrable functions. -/
theorem logFejerMax_add_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {g₁ g₂ : Group m → ℂ} (hg₁ : Integrable g₁ (haarMeasure m hm))
    (hg₂ : Integrable g₂ (haarMeasure m hm)) (x : Group m) :
    logFejerMax m hm (g₁ + g₂) x ≤ logFejerMax m hm g₁ x + logFejerMax m hm g₂ x :=
  iSup_le fun n ↦ by
    rw [fejerMean_add hm n hg₁ hg₂ x]
    exact (((ENNReal.div_le_div_right (eNorm_add_le (fejerMean m hm n g₁ x)
      (fejerMean m hm n g₂ x)) _).trans_eq ENNReal.add_div).trans (add_le_add
        (le_iSup (fun k : ℕ+ ↦ (‖fejerMean m hm k g₁ x‖₊ : ℝ≥0∞) /
          ENNReal.ofReal ((Real.log ((k : ℝ) + 1)) ^ 2)) n)
        (le_iSup (fun k : ℕ+ ↦ (‖fejerMean m hm k g₂ x‖₊ : ℝ≥0∞) /
          ENNReal.ofReal ((Real.log ((k : ℝ) + 1)) ^ 2)) n)))

/-- Scalar homogeneity bound for `Vilenkin.fejerMax`. -/
theorem fejerMax_smul_le (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (c : ℂ) (g : Group m → ℂ)
    (x : Group m) :
    fejerMax m hm (fun t ↦ c * g t) x ≤ (‖c‖₊ : ℝ≥0∞) * fejerMax m hm g x :=
  iSup_le fun n ↦ by
    change (‖fejerMean m hm n (c • g) x‖₊ : ℝ≥0∞) ≤ _
    rw [fejerMean_smul]
    simp only [nnNorm_mul, ENNReal.coe_mul]
    gcongr
    exact le_iSup (fun k : ℕ+ ↦ (‖fejerMean m hm k g x‖₊ : ℝ≥0∞)) n

/-- Scalar homogeneity bound for `Vilenkin.logFejerMax`. -/
theorem logFejerMax_smul_le (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (c : ℂ) (g : Group m → ℂ)
    (x : Group m) :
    logFejerMax m hm (fun t ↦ c * g t) x ≤ (‖c‖₊ : ℝ≥0∞) * logFejerMax m hm g x :=
  iSup_le fun n ↦ by
    change (‖fejerMean m hm n (c • g) x‖₊ : ℝ≥0∞) / _ ≤ _
    rw [fejerMean_smul]
    simp only [nnNorm_mul, ENNReal.coe_mul, mul_div_assoc]
    gcongr
    exact le_iSup (fun k : ℕ+ ↦ (‖fejerMean m hm k g x‖₊ : ℝ≥0∞) /
      ENNReal.ofReal ((Real.log ((k : ℝ) + 1)) ^ 2)) n

/-- Pointwise `liminf` lower bound for the martingale maximal Fejér operator. -/
theorem fejerMaxMg_le_liminf {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {f : ℕ → Group m → ℂ} (hf : Martingale f (filtration m) (haarMeasure m hm))
    (x : Group m) :
    fejerMaxMg m hm f x ≤ liminf (fun K ↦ fejerMax m hm (f K) x) atTop :=
  iSup_le fun n ↦ le_liminf_of_le (by isBoundedDefault) (eventually_atTop.mpr ⟨n, fun K hK ↦ by
    rw [← fejerMean_martingale_eq hm hf
      ((hK.trans Nat.lt_two_pow_self.le).trans (two_pow_le_radix hm K)) x]
    exact le_iSup (fun k : ℕ+ ↦ (‖fejerMean m hm k (f K) x‖₊ : ℝ≥0∞)) n⟩)

/-- Pointwise `liminf` lower bound for the martingale logarithmic maximal Fejér operator. -/
theorem logFejerMaxMg_le_liminf {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {f : ℕ → Group m → ℂ} (hf : Martingale f (filtration m) (haarMeasure m hm))
    (x : Group m) :
    logFejerMaxMg m hm f x ≤ liminf (fun K ↦ logFejerMax m hm (f K) x) atTop :=
  iSup_le fun n ↦ le_liminf_of_le (by isBoundedDefault) (eventually_atTop.mpr ⟨n, fun K hK ↦ by
    rw [← fejerMean_martingale_eq hm hf
      ((hK.trans Nat.lt_two_pow_self.le).trans (two_pow_le_radix hm K)) x]
    exact le_iSup (fun k : ℕ+ ↦ (‖fejerMean m hm k (f K) x‖₊ : ℝ≥0∞) /
      ENNReal.ofReal ((Real.log ((k : ℝ) + 1)) ^ 2)) n⟩)

/-! ### Section 3: Vilenkin martingale `p`-atoms -/

/-- A function `a : Group m → ℂ` is a Vilenkin martingale `p`-atom on the cylinder `I_N(x₀)` if
it is measurable, vanishes outside `I_N(x₀)`, satisfies `‖a x‖ ≤ M_N^{1/p}` everywhere, and has
zero integral over `I_N(x₀)`. -/
def IsMartingaleAtomOn (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (p : ℝ) (N : ℕ) (x₀ : Group m)
    (a : Group m → ℂ) : Prop :=
  Measurable a ∧ (∀ x, x ∉ cylinder m N x₀ → a x = 0) ∧
    (∀ x, (‖a x‖₊ : ℝ≥0∞) ≤ (radix m N : ℝ≥0∞) ^ (1 / p)) ∧
    ∫ x in cylinder m N x₀, a x ∂(haarMeasure m hm) = 0

/-- Definitional unfolding of `Vilenkin.IsMartingaleAtomOn`. -/
theorem isMartingaleAtomOn_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (p : ℝ) (N : ℕ) (x₀ : Group m)
    (a : Group m → ℂ) :
    IsMartingaleAtomOn m hm p N x₀ a =
      (Measurable a ∧ (∀ x, x ∉ cylinder m N x₀ → a x = 0) ∧
        (∀ x, (‖a x‖₊ : ℝ≥0∞) ≤ (radix m N : ℝ≥0∞) ^ (1 / p)) ∧
        ∫ x in cylinder m N x₀, a x ∂(haarMeasure m hm) = 0) := rfl

/-- Characterization of `Vilenkin.IsMartingaleAtomOn`. -/
@[grind =]
theorem isMartingaleAtomOn_iff {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k} {p : ℝ} {N : ℕ}
    {x₀ : Group m} {a : Group m → ℂ} :
    IsMartingaleAtomOn m hm p N x₀ a ↔
      Measurable a ∧ (∀ x, x ∉ cylinder m N x₀ → a x = 0) ∧
        (∀ x, (‖a x‖₊ : ℝ≥0∞) ≤ (radix m N : ℝ≥0∞) ^ (1 / p)) ∧
        ∫ x in cylinder m N x₀, a x ∂(haarMeasure m hm) = 0 := Iff.rfl

/-- A function `a : Group m → ℂ` is a Vilenkin martingale `p`-atom if it is a Vilenkin martingale
`p`-atom on some cylinder `I_N(x₀)`. -/
def IsMartingaleAtom (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (p : ℝ) (a : Group m → ℂ) : Prop :=
  ∃ N x₀, IsMartingaleAtomOn m hm p N x₀ a

/-- Definitional unfolding of `Vilenkin.IsMartingaleAtom`. -/
theorem isMartingaleAtom_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (p : ℝ) (a : Group m → ℂ) :
    IsMartingaleAtom m hm p a = ∃ N x₀, IsMartingaleAtomOn m hm p N x₀ a := rfl

/-- Characterization of `Vilenkin.IsMartingaleAtom`. -/
@[grind =]
theorem isMartingaleAtom_iff {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k} {p : ℝ} {a : Group m → ℂ} :
    IsMartingaleAtom m hm p a ↔ ∃ N x₀, IsMartingaleAtomOn m hm p N x₀ a := Iff.rfl

/-- Pointwise real norm bound `‖a x‖ ≤ M_N^{1/p}` for a Vilenkin martingale `p`-atom. -/
theorem norm_le_of_isMartingaleAtomOn {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k}
    {p : ℝ} {N : ℕ} {x₀ : Group m} {a : Group m → ℂ}
    (ha : IsMartingaleAtomOn m hm p N x₀ a) (x : Group m) :
    ‖a x‖ ≤ (radix m N : ℝ) ^ (1 / p) := by
  have hMpos : (0 : ℝ) < radix m N := Nat.cast_pos.mpr (radix_pos (hm_pos hm) N)
  exact ((ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg'
    (Nat.cast_pos.mpr (radix_pos (hm_pos hm) N)) (ENNReal.natCast_ne_top _))
    (ha.2.2.1 x)).trans_eq (by rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_pos hMpos,
      ENNReal.toReal_ofReal (by positivity)])).trans' (by simp)

/-- Every Vilenkin martingale `p`-atom is bounded and `haarMeasure m hm`-integrable. -/
theorem integrable_of_isMartingaleAtomOn {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k}
    {p : ℝ} {N : ℕ} {x₀ : Group m} {a : Group m → ℂ}
    (ha : IsMartingaleAtomOn m hm p N x₀ a) : Integrable a (haarMeasure m hm) :=
  Integrable.of_bound ha.1.aestronglyMeasurable
    ((radix m N : ℝ) ^ (1 / p)) (ae_of_all _ (norm_le_of_isMartingaleAtomOn ha))

/-- Translating a Vilenkin martingale `p`-atom on `I_N(x₀)` by `x₀` yields a Vilenkin martingale
`p`-atom supported on the zero-centered cylinder `I_N = cylinder m N 0`. -/
theorem isMartingaleAtomOn_translate {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k}
    {p : ℝ} {N : ℕ} {x₀ : Group m} {a : Group m → ℂ}
    (ha : IsMartingaleAtomOn m hm p N x₀ a) :
    IsMartingaleAtomOn m hm p N 0 (fun y ↦ a (x₀ + y)) := by
  have hmem : ∀ y, y ∈ cylinder m N 0 ↔ x₀ + y ∈ cylinder m N x₀ := fun y ↦ by
    simp only [mem_cylinder_iff, Pi.add_apply, Pi.zero_apply]
    refine ⟨fun h k hk ↦ by rw [h k hk, add_zero], fun h k hk ↦ ?_⟩
    exact add_left_cancel ((h k hk).trans (add_zero (x₀ k)).symm)
  refine ⟨ha.1.comp (measurable_const_add x₀), fun y hy ↦ ha.2.1 _ (mt (hmem y).2 hy),
    fun y ↦ ha.2.2.1 (x₀ + y), ?_⟩
  rw [← integral_indicator (measurableSet_cylinder m N 0),
    show (cylinder m N 0).indicator (fun y ↦ a (x₀ + y)) =
        fun y ↦ (cylinder m N x₀).indicator a (x₀ + y) from funext fun y ↦ by
      by_cases hy : y ∈ cylinder m N 0
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem ((hmem y).mp hy)]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (mt (hmem y).mpr hy)],
    integral_add_left_eq_self hm ((cylinder m N x₀).indicator a) x₀,
    integral_indicator (measurableSet_cylinder m N x₀), ha.2.2.2]

/-- Cylinder `L^p` integral bound from a uniform pointwise bound scaled by `M_N ^ (1 / p)`. -/
theorem lintegral_cylinder_rpow_le_of_bound {m : ℕ → ℕ} {hm : ∀ k, 2 ≤ m k}
    {p : ℝ} (hp : 0 < p) {N : ℕ} {x₀ : Group m} {f : Group m → ℝ≥0∞} {C_inf : ℝ}
    (hf : ∀ x, f x ≤ ENNReal.ofReal C_inf * (radix m N : ℝ≥0∞) ^ (1 / p)) :
    ∫⁻ x in cylinder m N x₀, (f x) ^ p ∂(haarMeasure m hm) ≤
      (ENNReal.ofReal C_inf) ^ p :=
  (setLIntegral_mono' (measurableSet_cylinder m N x₀) fun x _ ↦
    ENNReal.rpow_le_rpow (hf x) hp.le).trans_eq (by
    rw [setLIntegral_const, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
      haarMeasure_cylinder hm, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne',
      ENNReal.rpow_one, mul_assoc, ENNReal.mul_inv_cancel
        (Nat.cast_ne_zero.mpr (radix_ne_zero (hm_pos hm) N)) (ENNReal.natCast_ne_top _),
      mul_one])

end Vilenkin
