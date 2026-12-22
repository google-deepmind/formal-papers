module

public import PaperLib.Analysis.HarmonicAnalysis.MultilinearMuckenhoupt.Extrapolation

import TauCeti.MeasureTheory.Integral.Average

/-!
# Weighted Multilinear Sparse-Form Domination on `ℝ`

This module defines bounded intervals, $\eta$-sparse families of bounded intervals on `ℝ`, and the
multilinear $q$-sparse form $\Lambda_{q, \mathcal{S}}(f_0, f_1, \dots, f_m)$. It establishes the
weighted multilinear sparse-form bound in the Banach range ($r > 1$), deduces the Banach-range
weighted $L^r(v)$ estimate by duality, extends it to the full multilinear range ($r > 0$) via
multilinear upward extrapolation (Li--Martell--Ombrosi, Corollary 2.15), and records the unweighted
specialization.

## Main declarations

* `MeasureTheory.IsBoundedInterval`, `MeasureTheory.not_isBoundedInterval_empty`,
  `MeasureTheory.not_isBoundedInterval_Ici`, `MeasureTheory.IsSparseBoundedIntervalFamily`,
  `MeasureTheory.multilinearSparseForm`: bounded intervals, $\eta$-sparse families, and the
  multilinear $q$-sparse form on `ℝ`, with `_def`/`_iff` APIs and positive/negative witnesses.
* `MeasureTheory.multilinearSparseForm_le`: weighted multilinear sparse-form bound in the Banach
  range $1 < r < q'$.
* `MeasureTheory.multilinear_sparse_weighted_banach_real`: Banach-range ($r > 1$) weighted
  $L^r(v)$ estimate from multilinear sparse-form domination.
* `MeasureTheory.multilinear_sparse_weighted_real`: full-range weighted multilinear sparse-form
  domination theorem on `(ℝ, volume)` (Li--Martell--Ombrosi, Corollary 2.15).
* `MeasureTheory.multilinear_sparse_unweighted_real`: unweighted multilinear $L^r(\mathbb{R})$
  estimate from sparse-form domination.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Bounded Intervals, Sparse Families, and Multilinear Sparse Forms on `ℝ` -/

section Definitions

/-- A subset `I : Set ℝ` is a nondegenerate bounded interval if `Ioo a b ⊆ I ⊆ Icc a b` for some
`a < b`. This uniformly covers open, half-open, closed intervals, and open metric balls. -/
def IsBoundedInterval (I : Set ℝ) : Prop :=
  ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ I ∧ I ⊆ Icc a b

/-- Definitional unfolding of `MeasureTheory.IsBoundedInterval`. -/
theorem isBoundedInterval_def (I : Set ℝ) :
    IsBoundedInterval I = ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ I ∧ I ⊆ Icc a b := rfl

@[simp, grind =]
theorem isBoundedInterval_iff {I : Set ℝ} :
    IsBoundedInterval I ↔ ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ I ∧ I ⊆ Icc a b := Iff.rfl

/-- Every nondegenerate open interval `Ioo a b` (`a < b`) is a bounded interval. -/
theorem isBoundedInterval_Ioo {a b : ℝ} (hab : a < b) : IsBoundedInterval (Ioo a b) :=
  ⟨a, b, hab, Subset.rfl, Ioo_subset_Icc_self⟩

/-- Every nondegenerate half-open interval `Ico a b` (`a < b`) is a bounded interval. -/
theorem isBoundedInterval_Ico {a b : ℝ} (hab : a < b) : IsBoundedInterval (Ico a b) :=
  ⟨a, b, hab, Ioo_subset_Ico_self, Ico_subset_Icc_self⟩

/-- Every nondegenerate half-open interval `Ioc a b` (`a < b`) is a bounded interval. -/
theorem isBoundedInterval_Ioc {a b : ℝ} (hab : a < b) : IsBoundedInterval (Ioc a b) :=
  ⟨a, b, hab, Ioo_subset_Ioc_self, Ioc_subset_Icc_self⟩

/-- Every nondegenerate closed interval `Icc a b` (`a < b`) is a bounded interval. -/
theorem isBoundedInterval_Icc {a b : ℝ} (hab : a < b) : IsBoundedInterval (Icc a b) :=
  ⟨a, b, hab, Ioo_subset_Icc_self, Subset.rfl⟩

/-- Every open metric ball `ball c ρ` (`0 < ρ`) on `ℝ` is a bounded interval. -/
theorem isBoundedInterval_ball (c : ℝ) {ρ : ℝ} (hρ : 0 < ρ) : IsBoundedInterval (ball c ρ) := by
  rw [Real.ball_eq_Ioo]; exact isBoundedInterval_Ioo (by linarith)

/-- Negative witness: the empty set is not a bounded interval. -/
theorem not_isBoundedInterval_empty : ¬ IsBoundedInterval (∅ : Set ℝ) := by
  rintro ⟨a, b, hab, hlo, _⟩
  exact hlo (⟨by linarith, by linarith⟩ : (a + b) / 2 ∈ Ioo a b)

/-- Negative witness: the unbounded half-line `Ici 0` is not a bounded interval. -/
theorem not_isBoundedInterval_Ici : ¬ IsBoundedInterval (Ici (0 : ℝ)) := by
  rintro ⟨a, b, _, _, hhi⟩
  have hmem : max 0 (b + 1) ∈ Icc a b := hhi (le_max_left 0 (b + 1))
  linarith [hmem.2, le_max_right (0 : ℝ) (b + 1)]

/-- Every bounded interval `I` agrees almost everywhere with an open ball `ball c ρ` (`0 < ρ`)
contained in `I`, and satisfies `0 < volume I < ∞`. -/
theorem IsBoundedInterval.exists_ball_ae_eq {I : Set ℝ} (hI : IsBoundedInterval I) :
    ∃ c ρ : ℝ, 0 < ρ ∧ ball c ρ ⊆ I ∧ I =ᵐ[volume] ball c ρ ∧
      volume I = volume (ball c ρ) ∧ 0 < volume I ∧ volume I < ∞ := by
  obtain ⟨a, b, hab, hlo, hhi⟩ := hI
  have hball : ball ((a + b) / 2) ((b - a) / 2) = Ioo a b := by
    rw [Real.ball_eq_Ioo]; congr 1 <;> ring
  have hae : I =ᵐ[volume] Ioo a b :=
    ae_eq_set.mpr
      ⟨measure_mono_null (sdiff_subset_sdiff_left hhi) (ae_eq_set.mp Ioo_ae_eq_Icc).2,
        measure_mono_null (sdiff_eq_empty.mpr hlo ▸ subset_rfl) measure_empty⟩
  refine ⟨(a + b) / 2, (b - a) / 2, by linarith, hball ▸ hlo, hball ▸ hae,
    hball ▸ measure_congr hae, ?_, ?_⟩
  · exact (Real.volume_Ioo (a := a) (b := b) ▸ ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).trans_le
      (measure_mono hlo)
  · exact (measure_mono hhi).trans_lt (Real.volume_Icc (a := a) (b := b) ▸ ENNReal.ofReal_lt_top)

/-- A family `𝒮 : Set (Set ℝ)` of bounded intervals is `η`-sparse if there exist pairwise disjoint
measurable subsets `E I ⊆ I` (`I ∈ 𝒮`) with `ENNReal.ofReal η * volume I ≤ volume (E I)`. -/
def IsSparseBoundedIntervalFamily (η : ℝ) (𝒮 : Set (Set ℝ)) : Prop :=
  (∀ I ∈ 𝒮, IsBoundedInterval I) ∧
    ∃ E : 𝒮 → Set ℝ,
      (∀ I : 𝒮, E I ⊆ I.val ∧ MeasurableSet (E I) ∧
          ENNReal.ofReal η * volume I.val ≤ volume (E I)) ∧
      Pairwise (Disjoint on E)

/-- Definitional unfolding of `MeasureTheory.IsSparseBoundedIntervalFamily`. -/
theorem isSparseBoundedIntervalFamily_def (η : ℝ) (𝒮 : Set (Set ℝ)) :
    IsSparseBoundedIntervalFamily η 𝒮 =
      ((∀ I ∈ 𝒮, IsBoundedInterval I) ∧
        ∃ E : 𝒮 → Set ℝ,
          (∀ I : 𝒮, E I ⊆ I.val ∧ MeasurableSet (E I) ∧
            ENNReal.ofReal η * volume I.val ≤ volume (E I)) ∧
          Pairwise (Disjoint on E)) := rfl

@[simp, grind =]
theorem isSparseBoundedIntervalFamily_iff {η : ℝ} {𝒮 : Set (Set ℝ)} :
    IsSparseBoundedIntervalFamily η 𝒮 ↔
      (∀ I ∈ 𝒮, IsBoundedInterval I) ∧
        ∃ E : 𝒮 → Set ℝ,
          (∀ I : 𝒮, E I ⊆ I.val ∧ MeasurableSet (E I) ∧
            ENNReal.ofReal η * volume I.val ≤ volume (E I)) ∧
          Pairwise (Disjoint on E) := Iff.rfl

/-- The empty family of intervals is `η`-sparse for every `η : ℝ`. -/
theorem isSparseBoundedIntervalFamily_empty (η : ℝ) :
    IsSparseBoundedIntervalFamily η (∅ : Set (Set ℝ)) :=
  ⟨fun _ h ↦ h.elim, fun I ↦ I.property.elim, fun I ↦ I.property.elim, fun I ↦ I.property.elim⟩

/-- Every singleton `{I}` of a bounded interval is `η`-sparse whenever `η ≤ 1`. -/
theorem isSparseBoundedIntervalFamily_singleton {η : ℝ} (hη : η ≤ 1) {I : Set ℝ}
    (hI : IsBoundedInterval I) : IsSparseBoundedIntervalFamily η {I} := by
  obtain ⟨c, ρ, _, hball_sub, _, hvol_eq, _, _⟩ := hI.exists_ball_ae_eq
  refine ⟨fun J hJ ↦ by rwa [mem_singleton_iff.mp hJ], fun _ ↦ ball c ρ, fun J ↦ ?_,
    fun J₁ J₂ hne ↦ (hne (Subtype.ext ((mem_singleton_iff.mp J₁.property).trans
      (mem_singleton_iff.mp J₂.property).symm))).elim⟩
  have hJI : J.val = I := mem_singleton_iff.mp J.property
  refine ⟨by rw [hJI]; exact hball_sub, measurableSet_ball, ?_⟩
  rw [hJI, hvol_eq]
  exact (mul_le_mul_left (ENNReal.ofReal_le_one.mpr hη) _).trans_eq (one_mul _)

/-- Positive witness: for every `η ≤ 1`, there exists an infinite `η`-sparse family of bounded
intervals on `ℝ`. -/
theorem exists_isSparseBoundedIntervalFamily_infinite {η : ℝ} (hη : η ≤ 1) :
    ∃ 𝒮 : Set (Set ℝ), 𝒮.Infinite ∧ IsSparseBoundedIntervalFamily η 𝒮 := by
  let g : ℕ → Set ℝ := fun n ↦ Ioo (n : ℝ) ((n : ℝ) + 1)
  have hg_inj : Function.Injective g := fun n₁ n₂ h ↦ by
    have hmem : ((n₁ : ℝ) + 1 / 2) ∈ g n₂ := h ▸ ⟨by linarith, by linarith⟩
    have hmem2 : ((n₂ : ℝ) + 1 / 2) ∈ g n₁ := h.symm ▸ ⟨by linarith, by linarith⟩
    have hlt1 : (n₂ : ℝ) < (n₁ : ℝ) + 1 / 2 := hmem.1
    have hlt2 : (n₁ : ℝ) < (n₂ : ℝ) + 1 / 2 := hmem2.1
    have hlt1' : (n₂ : ℤ) < (n₁ : ℤ) + 1 :=
      by exact_mod_cast (by linarith : (n₂ : ℝ) < (n₁ : ℝ) + 1)
    have hlt2' : (n₁ : ℤ) < (n₂ : ℤ) + 1 :=
      by exact_mod_cast (by linarith : (n₁ : ℝ) < (n₂ : ℝ) + 1)
    omega
  refine ⟨range g, infinite_range_of_injective hg_inj, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩; exact isBoundedInterval_Ioo (by linarith)
  · refine ⟨fun I ↦ I.val, fun I ↦ ?_, fun I₁ I₂ hne ↦ ?_⟩
    · obtain ⟨n, hn⟩ := I.property
      refine ⟨Subset.rfl, by dsimp only; rw [← hn]; exact measurableSet_Ioo,
        (mul_le_mul_left (ENNReal.ofReal_le_one.mpr hη) _).trans_eq (one_mul _)⟩
    · obtain ⟨n₁, hn₁⟩ := I₁.property
      obtain ⟨n₂, hn₂⟩ := I₂.property
      have hne_n : n₁ ≠ n₂ := fun heq ↦ hne (Subtype.ext (by rw [← hn₁, ← hn₂, heq]))
      rw [Function.onFun, ← hn₁, ← hn₂, Set.disjoint_left]
      intro x hx₁ hx₂
      rcases lt_or_gt_of_ne hne_n with hlt | hlt
      · have hle : (n₁ : ℝ) + 1 ≤ (n₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        linarith [hx₁.2, hx₂.1]
      · have hle : (n₂ : ℝ) + 1 ≤ (n₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        linarith [hx₂.2, hx₁.1]

/-- Negative witness: for every `0 < η`, there exists a family of bounded intervals on `ℝ` that is
not `η`-sparse. -/
theorem exists_not_isSparseBoundedIntervalFamily {η : ℝ} (hη : 0 < η) :
    ∃ 𝒮 : Set (Set ℝ), (∀ I ∈ 𝒮, IsBoundedInterval I) ∧ ¬ IsSparseBoundedIntervalFamily η 𝒮 := by
  let g : ℕ → Set ℝ := fun n ↦ Ioo (0 : ℝ) (1 + 1 / ((n : ℝ) + 1))
  have hg_inj : Function.Injective g := fun n₁ n₂ h ↦ by
    by_contra hne
    wlog hlt : n₁ < n₂ generalizing n₁ n₂
    · exact this n₂ n₁ h.symm (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
    have hfrac : 1 / ((n₂ : ℝ) + 1) < 1 / ((n₁ : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.add_lt_add_right hlt 1)
    let x : ℝ := 1 + (1 / ((n₂ : ℝ) + 1) + 1 / ((n₁ : ℝ) + 1)) / 2
    have hx1 : x ∈ g n₁ := ⟨by positivity, by dsimp [x]; linarith⟩
    have hx2 : x ∉ g n₂ := fun hx ↦ by dsimp [x] at hx; linarith [hx.2]
    exact hx2 (h ▸ hx1)
  refine ⟨range g, ?_, fun hsp ↦ ?_⟩
  · rintro _ ⟨n, rfl⟩; exact isBoundedInterval_Ioo (by positivity)
  · obtain ⟨_, E, hE, hdisj⟩ := hsp
    have hη_pos : 0 < ENNReal.ofReal η := ENNReal.ofReal_pos.mpr hη
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / η)
    let emb : Fin N ↪ range g :=
      ⟨fun k ↦ ⟨g k.val, ⟨k.val, rfl⟩⟩, fun k₁ k₂ h ↦ Fin.ext (hg_inj (congrArg Subtype.val h))⟩
    let F : Finset (range g) := Finset.univ.map emb
    have hcard : F.card = N := by simp [F]
    have hsum_le : ∑ I ∈ F, volume (E I) ≤ volume (Ioo (0 : ℝ) 2) := by
      rw [← measure_biUnion_finset (fun I _ J _ hne ↦ hdisj hne) (fun I _ ↦ (hE I).2.1)]
      refine measure_mono (iUnion₂_subset fun I _ ↦ (hE I).1.trans ?_)
      obtain ⟨n, hn⟩ := I.property
      rw [← hn]
      refine Ioo_subset_Ioo le_rfl ?_
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      linarith
    have hsum_ge : (N : ℝ≥0∞) * ENNReal.ofReal η ≤ ∑ I ∈ F, volume (E I) := by
      have hterm : ∀ I ∈ F, ENNReal.ofReal η ≤ volume (E I) := fun I _ ↦ by
        obtain ⟨n, hn⟩ := I.property
        have hvol : (1 : ℝ≥0∞) ≤ volume I.val := by
          rw [← hn, Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_one]
          have hpos_inv : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          exact ENNReal.ofReal_le_ofReal (by linarith)
        exact (mul_one (ENNReal.ofReal η) ▸ mul_le_mul_right hvol (ENNReal.ofReal η)).trans
          (hE I).2.2
      calc (N : ℝ≥0∞) * ENNReal.ofReal η
        _ = ∑ _I ∈ F, ENNReal.ofReal η := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
        _ ≤ ∑ I ∈ F, volume (E I) := Finset.sum_le_sum hterm
    have hle2 : (N : ℝ≥0∞) * ENNReal.ofReal η ≤ ENNReal.ofReal 2 := by
      simpa [Real.volume_Ioo] using hsum_ge.trans hsum_le
    have hle2_real : (N : ℝ) * η ≤ 2 := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)] at hle2
      exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hle2
    have hgt2 : 2 < (N : ℝ) * η := (div_lt_iff₀ hη).mp hN
    linarith

/-- The multilinear $q$-sparse form
$\Lambda_{q, \mathcal{S}}(f_0, f_1, \dots, f_m) =
\sum_{I \in \mathcal{S}} |I| \bigl(\fint_I f_0^q\bigr)^{1/q}
\prod_{j=1}^m \bigl(\fint_I f_j^q\bigr)^{1/q}$. -/
noncomputable def multilinearSparseForm {m : ℕ} (q : ℝ) (𝒮 : Set (Set ℝ))
    (f₀ : ℝ → ℝ≥0∞) (f : Fin m → ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' I : 𝒮,
    volume I.val * (⨍⁻ x in I.val, f₀ x ^ q ∂volume) ^ (1 / q) *
      ∏ j : Fin m, (⨍⁻ x in I.val, f j x ^ q ∂volume) ^ (1 / q)

/-- Definitional unfolding of `MeasureTheory.multilinearSparseForm`. -/
theorem multilinearSparseForm_def {m : ℕ} (q : ℝ) (𝒮 : Set (Set ℝ))
    (f₀ : ℝ → ℝ≥0∞) (f : Fin m → ℝ → ℝ≥0∞) :
    multilinearSparseForm q 𝒮 f₀ f =
      ∑' I : 𝒮,
        volume I.val * (⨍⁻ x in I.val, f₀ x ^ q ∂volume) ^ (1 / q) *
          ∏ j : Fin m, (⨍⁻ x in I.val, f j x ^ q ∂volume) ^ (1 / q) := rfl

end Definitions

/-! ### 2. Discrete Generalized H\"older and Technical Measure Helpers -/

section Helpers

private lemma finset_prod_rpow_of_nonneg_sf {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞)
    {r : ℝ} (hr : 0 ≤ r) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.one_rpow]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, ENNReal.mul_rpow_of_nonneg _ _ hr, ih, Finset.prod_insert ha]

private lemma tsum_prod_rpow_le {α ι : Type*} (s : Finset ι) {β : ι → ℝ}
    (hβ_pos : ∀ i ∈ s, 0 < β i) (hβ_sum : ∑ i ∈ s, β i = 1) (a : ι → α → ℝ≥0∞) :
    ∑' x : α, ∏ i ∈ s, a i x ^ β i ≤ ∏ i ∈ s, (∑' x : α, a i x) ^ β i := by
  classical
  let _ : MeasurableSpace α := ⊤
  have _ : DiscreteMeasurableSpace α := ⟨fun _ ↦ trivial⟩
  have hcount : ∀ g : α → ℝ≥0∞, ∑' x : α, g x = ∫⁻ x, g x ∂Measure.count := fun g ↦
    (lintegral_count g).symm
  simp_rw [hcount]
  clear hcount
  induction s using Finset.induction_on generalizing β with
  | empty => simp at hβ_sum
  | insert i₀ t hi₀ ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht_ne
    · rw [Finset.sum_insert hi₀, Finset.sum_empty, add_zero] at hβ_sum
      simp [hβ_sum]
    · set c : ℝ := ∑ i ∈ t, β i
      have hc_pos : 0 < c :=
        Finset.sum_pos (fun i hi ↦ hβ_pos i (Finset.mem_insert_of_mem hi)) ht_ne
      have hi₀_pos : 0 < β i₀ := hβ_pos i₀ (Finset.mem_insert_self i₀ t)
      have hac : β i₀ + c = 1 := by simpa [c, Finset.sum_insert hi₀] using hβ_sum
      have hpq : (β i₀)⁻¹.HolderConjugate c⁻¹ := by
        rw [Real.holderConjugate_iff]
        exact ⟨(one_lt_inv₀ hi₀_pos).mpr (by linarith), by simp [hac]⟩
      have hm : ∀ g : α → ℝ≥0∞, AEMeasurable g Measure.count := fun g ↦
        (Measurable.of_discrete (f := g)).aemeasurable
      have hsplit : ∫⁻ x, ∏ i ∈ insert i₀ t, a i x ^ β i ∂Measure.count ≤
          (∫⁻ x, a i₀ x ∂Measure.count) ^ β i₀ *
            (∫⁻ x, ∏ i ∈ t, a i x ^ (β i / c) ∂Measure.count) ^ c := by
        calc ∫⁻ x, ∏ i ∈ insert i₀ t, a i x ^ β i ∂Measure.count
          _ = ∫⁻ x, a i₀ x ^ β i₀ * ∏ i ∈ t, a i x ^ β i ∂Measure.count :=
            lintegral_congr fun x ↦ Finset.prod_insert hi₀
          _ ≤ (∫⁻ x, (a i₀ x ^ β i₀) ^ (β i₀)⁻¹ ∂Measure.count) ^ (1 / (β i₀)⁻¹) *
                (∫⁻ x, (∏ i ∈ t, a i x ^ β i) ^ c⁻¹ ∂Measure.count) ^ (1 / c⁻¹) :=
            ENNReal.lintegral_mul_le_Lp_mul_Lq Measure.count hpq (hm _) (hm _)
          _ = (∫⁻ x, a i₀ x ∂Measure.count) ^ β i₀ *
                (∫⁻ x, ∏ i ∈ t, a i x ^ (β i / c) ∂Measure.count) ^ c := by
            simp_rw [one_div, inv_inv, ← ENNReal.rpow_mul, mul_inv_cancel₀ hi₀_pos.ne',
              ENNReal.rpow_one]
            congr 2
            refine lintegral_congr fun x ↦ ?_
            rw [finset_prod_rpow_of_nonneg_sf t _ (inv_nonneg.mpr hc_pos.le)]
            exact Finset.prod_congr rfl fun i _ ↦ by rw [← ENNReal.rpow_mul, div_eq_mul_inv]
      have hih : ∫⁻ x, ∏ i ∈ t, a i x ^ (β i / c) ∂Measure.count ≤
          ∏ i ∈ t, (∫⁻ x, a i x ∂Measure.count) ^ (β i / c) :=
        ih (fun i hi ↦ div_pos (hβ_pos i (Finset.mem_insert_of_mem hi)) hc_pos)
          (by rw [← Finset.sum_div, div_self hc_pos.ne'])
      refine hsplit.trans ?_
      rw [Finset.prod_insert hi₀]
      refine mul_le_mul_right ((ENNReal.rpow_le_rpow hih hc_pos.le).trans_eq ?_) _
      rw [finset_prod_rpow_of_nonneg_sf t _ hc_pos.le]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ hc_pos.ne']

private lemma tsum_setLIntegral_le_lintegral {ι : Type*} {ν : Measure ℝ} {E : ι → Set ℝ}
    (hEm : ∀ i, MeasurableSet (E i)) (hdisj : Pairwise (Disjoint on E)) (g : ℝ → ℝ≥0∞) :
    ∑' i : ι, ∫⁻ x in E i, g x ∂ν ≤ ∫⁻ x, g x ∂ν := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun F ↦ ?_
  rw [← lintegral_biUnion_finset (fun i _ j _ hne ↦ hdisj hne) (fun i _ ↦ hEm i)]
  exact setLIntegral_le_lintegral _ _

private lemma volume_ball_real_pos_lt_top (x : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < (volume : Measure ℝ) (ball x ρ) ∧ (volume : Measure ℝ) (ball x ρ) < ∞ := by
  rw [Real.volume_ball]
  exact ⟨ENNReal.ofReal_pos.mpr (by positivity), ENNReal.ofReal_lt_top⟩

private lemma ae_eq_zero_of_compact_test {F : ℝ → ℝ≥0∞} (hF : AEMeasurable F volume)
    (htest : ∀ f₀ : ℝ → ℝ≥0∞,
      (Measurable f₀ ∧ (∃ M : ℝ≥0, ∀ x, f₀ x ≤ M) ∧ ∃ R : ℝ, ∀ x, R < |x| → f₀ x = 0) →
      ∫⁻ x, F x * f₀ x ∂volume = 0) :
    F =ᵐ[volume] 0 := by
  have hball0 : ∀ n : ℕ, ∫⁻ x in Icc (-(n : ℝ)) (n : ℝ), F x ∂volume = 0 := fun n ↦ by
    let f₀ : ℝ → ℝ≥0∞ := fun x ↦ if |x| ≤ (n : ℝ) then 1 else 0
    have hf₀_m : Measurable f₀ :=
      Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
        measurable_const measurable_const
    have hf₀_b : ∃ M : ℝ≥0, ∀ x, f₀ x ≤ M := ⟨1, fun x ↦ by dsimp [f₀]; split_ifs <;> simp⟩
    have hf₀_c : ∃ R : ℝ, ∀ x, R < |x| → f₀ x = 0 :=
      ⟨n, fun x hx ↦ by dsimp [f₀]; exact ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hx h).elim⟩
    have h0 := htest f₀ ⟨hf₀_m, hf₀_b, hf₀_c⟩
    have hpt : (fun x ↦ F x * f₀ x) = (Icc (-(n : ℝ)) (n : ℝ)).indicator F := by
      ext x
      by_cases hx : |x| ≤ (n : ℝ)
      · rw [indicator_of_mem (abs_le.mp hx)]; simp [f₀, hx]
      · rw [indicator_of_notMem (fun h ↦ hx (abs_le.mpr h))]; simp [f₀, hx]
    rwa [hpt, lintegral_indicator measurableSet_Icc] at h0
  have htot : ∫⁻ x, F x ∂volume = 0 := by
    have hunion : (⋃ n : ℕ, Icc (-(n : ℝ)) (n : ℝ)) = univ := by
      ext x; simp only [mem_iUnion, mem_Icc, mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_ge |x|
      exact ⟨n, abs_le.mp hn⟩
    rw [← setLIntegral_univ, ← hunion]
    exact le_antisymm ((lintegral_iUnion_le _ _).trans_eq (by simp [hball0])) zero_le
  exact (lintegral_eq_zero_iff' hF).mp htot

private lemma multilinearSparseForm_eq_zero_of_ae_zero {m : ℕ} {q : ℝ} (hq : 0 < q)
    (𝒮 : Set (Set ℝ)) (f₀ : ℝ → ℝ≥0∞) {f : Fin m → ℝ → ℝ≥0∞}
    {j₀ : Fin m} (hj₀ : f j₀ =ᵐ[volume] 0) :
    multilinearSparseForm q 𝒮 f₀ f = 0 := by
  rw [multilinearSparseForm_def]
  refine tsum_eq_zero_iff.mpr fun I ↦ ?_
  have havg0 : ⨍⁻ x in I.val, f j₀ x ^ q ∂volume = 0 := by
    have hae : (fun x ↦ f j₀ x ^ q) =ᵐ[volume.restrict I.val] fun _ ↦ 0 :=
      (ae_restrict_of_ae hj₀).mono fun x hx ↦ by simp [hx, ENNReal.zero_rpow_of_pos hq]
    rw [laverage_congr hae, setLAverage_eq, lintegral_zero, ENNReal.zero_div]
  rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (by
    rw [havg0, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq)]), mul_zero]

end Helpers

/-! ### 3. Weighted Multilinear Sparse-Form Bound in the Banach Range -/

section BanachRange

private noncomputable def sparseFormConst {m : ℕ} (p : Fin m → ℝ) (q η : ℝ) (κ : ℝ≥0) : ℝ≥0 :=
  let q' := q / (q - 1)
  let r := multilinearHarmonicExp p
  let r₀ := r / (r - 1)
  let P : Option (Fin m) → ℝ := Option.elim' r₀ p
  let α : Option (Fin m) → ℝ :=
    Option.elim' (multilinearAlphaZero p (fun _ ↦ q) q')
      (multilinearAlphaCoord p (fun _ ↦ q) q')
  let θ := multilinearTheta (fun _ : Fin m ↦ q) q'
  max κ 1 * ∏ k : Option (Fin m),
    (Real.toNNReal η)⁻¹ ^ max (1 / (α k * P k)) 0 *
      Real.toNNReal ((P k / q) * 2 ^ (P k / q) / (P k / q - 1)) ^ max (1 / P k) 0 *
      (2 : ℝ≥0) ^ max (18 / (α k * P k)) 0 *
      max κ 1 ^ max (7 * θ / (α k * P k)) 0

private lemma sparseFormConst_mono {m : ℕ} (p : Fin m → ℝ) (q η : ℝ) :
    Monotone (sparseFormConst p q η) := fun κ₁ κ₂ hκ ↦ by
  dsimp only [sparseFormConst]
  have hm : max κ₁ 1 ≤ max κ₂ 1 := max_le_max_right 1 hκ
  refine mul_le_mul hm (Finset.prod_le_prod fun k _ ↦ ?_) zero_le zero_le
  exact mul_le_mul_right (NNReal.rpow_le_rpow hm (le_max_right _ 0)) _

private lemma sparseFormConst_pos {m : ℕ} {p : Fin m → ℝ} {q η : ℝ}
    (hq : 1 < q) (hpq : IsMultilinearExponentTuple p (fun _ ↦ q) (q / (q - 1)))
    (hr_gt : 1 < multilinearHarmonicExp p) (hη : 0 < η) (κ : ℝ≥0) :
    0 < sparseFormConst p q η κ := by
  dsimp only [sparseFormConst]
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hr_pos : 0 < multilinearHarmonicExp p := hpq.pos_harmonicExp
  have hr1 : 0 < multilinearHarmonicExp p - 1 := sub_pos.mpr hr_gt
  let Pk : Option (Fin m) → ℝ :=
    Option.elim' (multilinearHarmonicExp p / (multilinearHarmonicExp p - 1)) p
  have hr₀_gt_q : q < multilinearHarmonicExp p / (multilinearHarmonicExp p - 1) := by
    have hlt := hpq.harmonicExp_lt_rMax
    rw [lt_div_iff₀ hr1]
    have h1 : multilinearHarmonicExp p * (q - 1) < q := (lt_div_iff₀ hq1).mp hlt
    linarith
  refine mul_pos (lt_of_lt_of_le one_pos (le_max_right κ 1)) (Finset.prod_pos fun k _ ↦ ?_)
  have hPk_gt_q : q < Pk k := by
    cases k with
    | none => exact hr₀_gt_q
    | some j => exact hpq.q_lt_p j
  have hrat : 1 < Pk k / q := (one_lt_div hq_pos).mpr hPk_gt_q
  have hM_pos : 0 < Real.toNNReal (Pk k / q * 2 ^ (Pk k / q) / (Pk k / q - 1)) :=
    Real.toNNReal_pos.mpr (div_pos
      (mul_pos (zero_lt_one.trans hrat) (Real.rpow_pos_of_pos zero_lt_two _))
      (sub_pos.mpr hrat))
  refine mul_pos (mul_pos (mul_pos ?_ ?_) ?_) ?_
  · exact NNReal.rpow_pos (inv_pos.mpr (Real.toNNReal_pos.mpr hη))
  · exact NNReal.rpow_pos hM_pos
  · exact NNReal.rpow_pos zero_lt_two
  · exact NNReal.rpow_pos (lt_of_lt_of_le one_pos (le_max_right κ 1))

/-- **Weighted multilinear sparse-form estimate in the Banach range** ($1 < r < q'$): for any
`η`-sparse family `𝒮` of bounded intervals on `ℝ`, any weight tuple
`w ∈ A_{p, q, q'}(volume)`, and `volume`-a.e. measurable functions `f₀, f₁, ..., f_m`, the
multilinear $q$-sparse form is bounded by a monotone function of `[w]_{A_{p, q, q'}}` times the
product of the weighted $L^{r'}(v^{1-r'})$ and $L^{p_j}(w_j)$ norms. -/
theorem multilinearSparseForm_le {m : ℕ} {p : Fin m → ℝ} {q η : ℝ}
    (hq : 1 < q) (hpq : IsMultilinearExponentTuple p (fun _ ↦ q) (q / (q - 1)))
    (hr_gt : 1 < multilinearHarmonicExp p) (hη : 0 < η) :
    ∃ Φ : ℝ≥0 → ℝ≥0, Monotone Φ ∧ (∀ κ : ℝ≥0, 0 < Φ κ) ∧
      ∀ {𝒮 : Set (Set ℝ)}, IsSparseBoundedIntervalFamily η 𝒮 →
        ∀ {f₀ : ℝ → ℝ≥0∞} {f : Fin m → ℝ → ℝ≥0∞},
          AEMeasurable f₀ volume → (∀ j : Fin m, AEMeasurable (f j) volume) →
          ∀ {w : Fin m → ℝ → ℝ≥0∞},
            IsMultilinearMuckenhoupt volume p (fun _ ↦ q) (q / (q - 1)) w →
            let r := multilinearHarmonicExp p
            let r₀ := r / (r - 1)
            multilinearSparseForm q 𝒮 f₀ f ≤
              (Φ (multilinearMuckenhouptConst volume p (fun _ ↦ q) (q / (q - 1)) w).toNNReal :
                  ℝ≥0∞) *
                (∫⁻ x, f₀ x ^ r₀ * multilinearWeight p w x ^ (1 - r₀) ∂volume) ^ (1 / r₀) *
                ∏ j : Fin m, (∫⁻ x, f j x ^ p j * w j x ∂volume) ^ (1 / p j) := by
  refine ⟨sparseFormConst p q η, sparseFormConst_mono p q η,
    sparseFormConst_pos hq hpq hr_gt hη, ?_⟩
  intro 𝒮 h𝒮 f₀ f hf₀ hf w hw
  dsimp only
  set q' : ℝ := q / (q - 1)
  set r : ℝ := multilinearHarmonicExp p
  set r₀ : ℝ := r / (r - 1)
  set K : ℝ≥0∞ := multilinearMuckenhouptConst volume p (fun _ ↦ q) q' w
  set θ : ℝ := multilinearTheta (fun _ : Fin m ↦ q) q'
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hr_pos : 0 < r := hpq.pos_harmonicExp
  have hr1 : 0 < r - 1 := sub_pos.mpr hr_gt
  have hr_lt_q' : r < q' := hpq.harmonicExp_lt_rMax
  have hr₀_pos : 0 < r₀ := div_pos hr_pos hr1
  have hr₀_gt_q : q < r₀ := by
    rw [show r₀ = r / (r - 1) from rfl, lt_div_iff₀ hr1]
    have h1 : r * (q - 1) < q := (lt_div_iff₀ hq1).mp hr_lt_q'
    linarith
  have hθ_pos : 0 < θ := hpq.theta_pos
  have hK_lt_top : K < ∞ := hw.2
  have hK_ge_one : 1 ≤ K :=
    one_le_multilinearMuckenhouptConst hpq (fun j ↦ (hw.1 j).1) one_pos
      (volume_ball_real_pos_lt_top 0 one_pos).1 (volume_ball_real_pos_lt_top 0 one_pos).2
      (fun j ↦ ae_restrict_of_ae (hw.1 j).2)
  have hK_nn : ((max K.toNNReal 1 : ℝ≥0) : ℝ≥0∞) = K := by
    have h1K : (1 : ℝ≥0) ≤ K.toNNReal := by
      simpa only [ENNReal.toNNReal_one] using ENNReal.toNNReal_mono hK_lt_top.ne hK_ge_one
    rw [max_eq_left h1K, ENNReal.coe_toNNReal hK_lt_top.ne]
  let P : Option (Fin m) → ℝ := Option.elim' r₀ p
  let α : Option (Fin m) → ℝ :=
    Option.elim' (multilinearAlphaZero p (fun _ ↦ q) q')
      (multilinearAlphaCoord p (fun _ ↦ q) q')
  let σ : Option (Fin m) → ℝ → ℝ≥0∞ :=
    Option.elim' (multilinearSigmaZero p q' w) (multilinearSigmaCoord p (fun _ ↦ q) w)
  let F_k : Option (Fin m) → ℝ → ℝ≥0∞ := Option.elim' f₀ f
  let ν : Option (Fin m) → Measure ℝ := fun k ↦ volume.withDensity (σ k)
  have hP_gt_q : ∀ k, q < P k := fun k ↦ by
    cases k with | none => exact hr₀_gt_q | some j => exact hpq.q_lt_p j
  have hP_pos : ∀ k, 0 < P k := fun k ↦ hq_pos.trans (hP_gt_q k)
  have hP_sum : ∑ k : Option (Fin m), (1 / P k) = 1 := by
    rw [Fintype.sum_option]
    dsimp only [P, Option.elim'_none, Option.elim'_some]
    simp_rw [one_div]
    rw [← inv_multilinearHarmonicExp p]
    change r₀⁻¹ + r⁻¹ = 1
    dsimp only [r₀]; field_simp [hr_pos.ne', hr1.ne']; ring
  have hα_pos : ∀ k, 0 < α k := fun k ↦ by
    cases k with | none => exact hpq.alphaZero_pos | some j => exact hpq.alphaCoord_pos j
  have hα_gt_one : ∀ k, 1 < 1 / α k := fun k ↦ by
    cases k with
    | none => exact hpq.one_lt_inv_alphaZero
    | some j => exact hpq.one_lt_inv_alphaCoord j
  have hσ_wt : ∀ k, IsMuckenhouptWeight volume (1 / α k) (σ k) := fun k ↦ by
    cases k with
    | none => exact hw.isMuckenhouptWeight_sigmaZero hpq
    | some j => exact hw.isMuckenhouptWeight_sigmaCoord hpq j
  have hσ_const : ∀ k, muckenhouptConst volume (1 / α k) (σ k) ≤ K ^ (θ / α k) := fun k ↦ by
    cases k with
    | none => exact hw.muckenhouptConst_sigmaZero_le hpq
    | some j => exact hw.muckenhouptConst_sigmaCoord_le hpq j
  have hF_meas : ∀ k, AEMeasurable (F_k k) volume := fun k ↦ by
    cases k with | none => exact hf₀ | some j => exact hf j
  have hexp_diff : 1 / q - 1 / r₀ = r⁻¹ - q'⁻¹ := by
    dsimp only [r₀, q']; field_simp [hq_pos.ne', hq1.ne', hr_pos.ne', hr1.ne']; ring
  obtain ⟨h𝒮_int, E, hE, hE_disj⟩ := h𝒮
  -- For each interval `I : 𝒮`, extract an a.e.-equal open ball `B I ⊆ I` and trimmed set `E' I`.
  have hball_ex : ∀ I : 𝒮, ∃ c ρ : ℝ, 0 < ρ ∧ ball c ρ ⊆ I.val ∧ I.val =ᵐ[volume] ball c ρ ∧
      volume I.val = volume (ball c ρ) ∧ 0 < volume I.val ∧ volume I.val < ∞ :=
    fun I ↦ (h𝒮_int I.val I.property).exists_ball_ae_eq
  choose cI ρI hρI hBI_sub hBI_ae hBI_vol hI_pos hI_top using hball_ex
  let B : 𝒮 → Set ℝ := fun I ↦ ball (cI I) (ρI I)
  let E' : 𝒮 → Set ℝ := fun I ↦ E I ∩ B I
  have hE'_meas : ∀ I : 𝒮, MeasurableSet (E' I) := fun I ↦ (hE I).2.1.inter measurableSet_ball
  have hE'_disj : Pairwise (Disjoint on E') := fun I₁ I₂ hne ↦
    (hE_disj hne).mono inter_subset_left inter_subset_left
  have hE'_vol : ∀ I : 𝒮, volume (E' I) = volume (E I) := fun I ↦ by
    refine measure_congr (ae_eq_set.mpr
      ⟨measure_mono_null (sdiff_eq_empty.mpr inter_subset_left ▸ subset_rfl) measure_empty,
        measure_mono_null ?_ (ae_eq_set.mp (hBI_ae I)).1⟩)
    intro x ⟨hxE, hxnot⟩
    exact ⟨(hE I).1 hxE, fun hxB ↦ hxnot ⟨hxE, hxB⟩⟩
  -- Define the per-coordinate uncentered maximal functions on `ν k`.
  let g : Option (Fin m) → ℝ → ℝ≥0∞ := fun k x ↦ F_k k x ^ q * (σ k x)⁻¹
  let M : Option (Fin m) → ℝ → ℝ≥0∞ := fun k ↦ TauCeti.uncenteredMaximalFunction (ν k) (g k)
  -- Per-interval upper bound.
  have hterm : ∀ I : 𝒮,
      volume I.val * (⨍⁻ x in I.val, f₀ x ^ q ∂volume) ^ (1 / q) *
          ∏ j : Fin m, (⨍⁻ x in I.val, f j x ^ q ∂volume) ^ (1 / q) ≤
        (K * ∏ k : Option (Fin m),
          (((ENNReal.ofReal η)⁻¹ ^ (1 / α k) * K ^ (θ / α k)) ^ (1 / P k))) *
          ∏ k : Option (Fin m), (∫⁻ x in E' I, M k x ^ (P k / q) ∂ν k) ^ (1 / P k) := by
    intro I
    have hvolB_pos : 0 < volume (B I) := (hBI_vol I) ▸ hI_pos I
    have hvolB_top : volume (B I) < ∞ := (hBI_vol I) ▸ hI_top I
    have hνB_pos : ∀ k, 0 < ν k (B I) := fun k ↦ (hσ_wt k).withDensity_ball_pos hvolB_pos
    have hνB_top : ∀ k, ν k (B I) < ∞ := fun k ↦
      (hσ_wt k).withDensity_ball_lt_top (hα_gt_one k) (hρI I) hvolB_top
    -- Rewrite LHS over `B I` and unify `k : Option (Fin m)`.
    have hlhs_eq :
        volume I.val * (⨍⁻ x in I.val, f₀ x ^ q ∂volume) ^ (1 / q) *
            ∏ j : Fin m, (⨍⁻ x in I.val, f j x ^ q ∂volume) ^ (1 / q) =
          volume (B I) * ∏ k : Option (Fin m), (⨍⁻ x in B I, F_k k x ^ q ∂volume) ^ (1 / q) := by
      rw [hBI_vol I, mul_assoc, Fintype.prod_option]
      have hrest : volume.restrict I.val = volume.restrict (B I) :=
        Measure.restrict_congr_set (hBI_ae I)
      congr 1; congr 1
      · simp only [F_k, Option.elim'_none, setLAverage_eq, hrest]
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        simp only [F_k, Option.elim'_some, setLAverage_eq, hrest]
    -- Factor each coordinate average into `⨍ σ_k`, `ν_k(B) / vol(B)`, and `⨍_{ν_k} g_k`.
    have havg_factor : ∀ k : Option (Fin m),
        (⨍⁻ x in B I, F_k k x ^ q ∂volume) ^ (1 / q) =
          (⨍⁻ x in B I, σ k x ∂volume) ^ (1 / q - 1 / P k) *
            ((ν k (B I)) ^ (1 / P k) * (volume (B I) ^ (1 / P k))⁻¹) *
            (⨍⁻ x in B I, g k x ∂ν k) ^ (1 / q) := fun k ↦ by
      have hint_eq : ∫⁻ x in B I, F_k k x ^ q ∂volume = ∫⁻ x in B I, g k x ∂ν k := by
        rw [setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ volume
          (hσ_wt k).1.restrict _ measurableSet_ball
          (ae_restrict_of_ae ((hσ_wt k).2.1.mono fun _ h ↦ h.2))]
        refine lintegral_congr_ae ((ae_restrict_of_ae (hσ_wt k).2.1).mono fun x ⟨h0, htop⟩ ↦ ?_)
        dsimp only [Pi.mul_apply, g]
        rw [mul_left_comm, ENNReal.mul_inv_cancel h0.ne' htop.ne, mul_one]
      have havg_eq : ⨍⁻ x in B I, F_k k x ^ q ∂volume =
          (⨍⁻ x in B I, σ k x ∂volume) * (⨍⁻ x in B I, g k x ∂ν k) := by
        rw [setLAverage_eq, hint_eq, ← measure_mul_setLAverage (μ := ν k) (g k) (hνB_top k).ne,
          ENNReal.mul_div_right_comm]
        congr 1
        rw [setLAverage_eq, withDensity_apply (σ k) measurableSet_ball]
      have hσavg_pos : 0 < ⨍⁻ x in B I, σ k x ∂volume := by
        rw [setLAverage_eq, ← withDensity_apply (σ k) measurableSet_ball]
        exact ENNReal.div_pos (hνB_pos k).ne' hvolB_top.ne
      have hσavg_top : ⨍⁻ x in B I, σ k x ∂volume < ∞ := by
        rw [setLAverage_eq, ← withDensity_apply (σ k) measurableSet_ball]
        exact ENNReal.div_lt_top (hνB_top k).ne hvolB_pos.ne'
      have hσ_div : (⨍⁻ x in B I, σ k x ∂volume) ^ (1 / P k) =
          ν k (B I) ^ (1 / P k) * (volume (B I) ^ (1 / P k))⁻¹ := by
        rw [setLAverage_eq, ← withDensity_apply (σ k) measurableSet_ball,
          ENNReal.div_rpow_of_nonneg _ _ (one_div_pos.mpr (hP_pos k)).le,
          ENNReal.div_eq_inv_mul, mul_comm]
      conv_lhs =>
        rw [havg_eq, ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hq_pos).le]
        arg 1
        rw [show (1 / q : ℝ) = (1 / q - 1 / P k) + 1 / P k by ring,
          ENNReal.rpow_add _ _ hσavg_pos.ne' hσavg_top.ne, hσ_div]
    -- Cancellation of `volume (B I)`.
    have hvol_cancel : volume (B I) * ∏ k : Option (Fin m), (volume (B I) ^ (1 / P k))⁻¹ = 1 := by
      have hprod : ∏ k : Option (Fin m), volume (B I) ^ (1 / P k) = volume (B I) := by
        have hsum : ∀ s : Finset (Option (Fin m)),
            ∏ k ∈ s, volume (B I) ^ (1 / P k) = volume (B I) ^ (∑ k ∈ s, (1 / P k)) := fun s ↦ by
          induction s using Finset.induction_on with
          | empty => simp
          | insert a t ha ih =>
            rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
              ENNReal.rpow_add _ _ hvolB_pos.ne' hvolB_top.ne]
        rw [hsum Finset.univ, hP_sum, ENNReal.rpow_one]
      rw [← ENNReal.prod_inv_distrib fun k _ _ _ _ ↦
        .inl (ENNReal.rpow_pos hvolB_pos hvolB_top.ne).ne',
        hprod, ENNReal.mul_inv_cancel hvolB_pos.ne' hvolB_top.ne]
    -- Bound the Muckenhoupt ball product by `K`.
    have hK_ball : ∏ k : Option (Fin m), (⨍⁻ x in B I, σ k x ∂volume) ^ (1 / q - 1 / P k) ≤ K := by
      rw [Fintype.prod_option]
      dsimp only [σ, P, Option.elim'_none, Option.elim'_some]
      rw [hexp_diff]
      simpa only [one_div] using
        mul_prod_rpow_setLAverage_le_multilinearMuckenhouptConst volume p (fun _ ↦ q) q' w
          (cI I) (hρI I)
    -- Bound each factor `k` using subset concentration and `M k`.
    have hcoord_le : ∀ k : Option (Fin m),
        (ν k (B I)) ^ (1 / P k) * (⨍⁻ x in B I, g k x ∂ν k) ^ (1 / q) ≤
          ((ENNReal.ofReal η)⁻¹ ^ (1 / α k) * K ^ (θ / α k)) ^ (1 / P k) *
            (∫⁻ x in E' I, M k x ^ (P k / q) ∂ν k) ^ (1 / P k) := fun k ↦ by
      have hη_div : ENNReal.ofReal η ≤ volume (E' I) / volume (B I) := by
        rw [hE'_vol I, ← hBI_vol I,
          ENNReal.le_div_iff_mul_le (.inl (hI_pos I).ne') (.inl (hI_top I).ne)]
        exact (hE I).2.2
      have hconc := (hσ_wt k).rpow_div_measure_mul_withDensity_ball_le (hα_gt_one k) (hρI I)
        hvolB_pos hvolB_top.ne (hE'_meas I) inter_subset_right
      have hη_pos : 0 < ENNReal.ofReal η := ENNReal.ofReal_pos.mpr hη
      have hνB_le : ν k (B I) ≤
          (ENNReal.ofReal η)⁻¹ ^ (1 / α k) * K ^ (θ / α k) * ν k (E' I) := by
        have h1 : ENNReal.ofReal η ^ (1 / α k) * ν k (B I) ≤ K ^ (θ / α k) * ν k (E' I) :=
          (mul_le_mul_left (ENNReal.rpow_le_rpow hη_div (one_div_pos.mpr (hα_pos k)).le) _).trans
            (hconc.trans (mul_le_mul_left (hσ_const k) _))
        have h2 := mul_le_mul_right h1 ((ENNReal.ofReal η)⁻¹ ^ (1 / α k))
        rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr (hα_pos k)).le,
          ENNReal.inv_mul_cancel hη_pos.ne' ENNReal.ofReal_ne_top, ENNReal.one_rpow, one_mul,
          ← mul_assoc] at h2
        exact h2
      have hmax_int :
          ν k (E' I) ^ (1 / P k) * (⨍⁻ x in B I, g k x ∂ν k) ^ (1 / q) ≤
            (∫⁻ x in E' I, M k x ^ (P k / q) ∂ν k) ^ (1 / P k) := by
        have hpt : ∀ x ∈ E' I, (⨍⁻ y in B I, g k y ∂ν k) ^ (P k / q) ≤ M k x ^ (P k / q) :=
          fun x hx ↦ ENNReal.rpow_le_rpow
            (by simpa only [eNorm_eq_self] using
              TauCeti.setLAverage_le_uncenteredMaximalFunction (ν k) (g k) hx.2)
            (div_pos (hP_pos k) hq_pos).le
        have hint : (⨍⁻ y in B I, g k y ∂ν k) ^ (P k / q) * ν k (E' I) ≤
            ∫⁻ x in E' I, M k x ^ (P k / q) ∂ν k := by
          rw [← setLIntegral_const]
          exact setLIntegral_mono_ae' (hE'_meas I) (.of_forall hpt)
        have hpow := ENNReal.rpow_le_rpow hint (one_div_pos.mpr (hP_pos k)).le
        rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr (hP_pos k)).le, ← ENNReal.rpow_mul,
          show P k / q * (1 / P k) = 1 / q by field_simp [(hP_pos k).ne', hq_pos.ne'],
          mul_comm] at hpow
        exact hpow
      calc ν k (B I) ^ (1 / P k) * (⨍⁻ x in B I, g k x ∂ν k) ^ (1 / q)
        _ ≤ (((ENNReal.ofReal η)⁻¹ ^ (1 / α k) * K ^ (θ / α k)) ^ (1 / P k) *
              ν k (E' I) ^ (1 / P k)) * (⨍⁻ x in B I, g k x ∂ν k) ^ (1 / q) := by
          refine mul_le_mul_left ?_ _
          exact (ENNReal.rpow_le_rpow hνB_le (one_div_pos.mpr (hP_pos k)).le).trans_eq
            (ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr (hP_pos k)).le)
        _ = ((ENNReal.ofReal η)⁻¹ ^ (1 / α k) * K ^ (θ / α k)) ^ (1 / P k) *
              (ν k (E' I) ^ (1 / P k) * (⨍⁻ x in B I, g k x ∂ν k) ^ (1 / q)) := mul_assoc _ _ _
        _ ≤ ((ENNReal.ofReal η)⁻¹ ^ (1 / α k) * K ^ (θ / α k)) ^ (1 / P k) *
              (∫⁻ x in E' I, M k x ^ (P k / q) ∂ν k) ^ (1 / P k) :=
          mul_le_mul_right hmax_int _
    -- Combine the factors for interval `I`.
    rw [hlhs_eq]
    simp_rw [havg_factor]
    calc volume (B I) *
          ∏ k : Option (Fin m),
            (⨍⁻ x in B I, σ k x ∂volume) ^ (1 / q - 1 / P k) *
              (ν k (B I) ^ (1 / P k) * (volume (B I) ^ (1 / P k))⁻¹) *
              (⨍⁻ x in B I, g k x ∂ν k) ^ (1 / q)
      _ = (volume (B I) * ∏ k : Option (Fin m), (volume (B I) ^ (1 / P k))⁻¹) *
            (∏ k : Option (Fin m), (⨍⁻ x in B I, σ k x ∂volume) ^ (1 / q - 1 / P k)) *
            ∏ k : Option (Fin m),
              (ν k (B I) ^ (1 / P k) * (⨍⁻ x in B I, g k x ∂ν k) ^ (1 / q)) := by
        simp_rw [Finset.prod_mul_distrib]; ring
      _ = (∏ k : Option (Fin m), (⨍⁻ x in B I, σ k x ∂volume) ^ (1 / q - 1 / P k)) *
            ∏ k : Option (Fin m),
              (ν k (B I) ^ (1 / P k) * (⨍⁻ x in B I, g k x ∂ν k) ^ (1 / q)) := by
        rw [hvol_cancel, one_mul]
      _ ≤ K * ∏ k : Option (Fin m),
            (((ENNReal.ofReal η)⁻¹ ^ (1 / α k) * K ^ (θ / α k)) ^ (1 / P k) *
              (∫⁻ x in E' I, M k x ^ (P k / q) ∂ν k) ^ (1 / P k)) :=
        mul_le_mul hK_ball (Finset.prod_le_prod fun k _ ↦ hcoord_le k) zero_le zero_le
      _ = (K * ∏ k : Option (Fin m),
            ((ENNReal.ofReal η)⁻¹ ^ (1 / α k) * K ^ (θ / α k)) ^ (1 / P k)) *
            ∏ k : Option (Fin m), (∫⁻ x in E' I, M k x ^ (P k / q) ∂ν k) ^ (1 / P k) := by
        rw [Finset.prod_mul_distrib, mul_assoc]
  -- Apply strong-type `(P k / q, P k / q)` maximal bound for each coordinate `k`.
  have hmax_global : ∀ k : Option (Fin m),
      (∫⁻ x, M k x ^ (P k / q) ∂ν k) ^ (1 / P k) ≤
        (ENNReal.ofReal ((P k / q) * 2 ^ (P k / q) / (P k / q - 1)) ^ (1 / P k) *
          (2 : ℝ≥0∞) ^ (18 / (α k * P k)) * K ^ (6 * θ / (α k * P k))) *
          (∫⁻ x, F_k k x ^ P k * σ k x ^ (1 - P k / q) ∂volume) ^ (1 / P k) := fun k ↦ by
    have hD_k := (hσ_wt k).isDoublingMeasureWith_withDensity
      isDoublingMeasureWith_two_volume_real volume_ball_real_pos_lt_top (hα_gt_one k)
    have hrat_gt : 1 < P k / q := (one_lt_div hq_pos).mpr (hP_gt_q k)
    have hg_meas : AEMeasurable (g k) (ν k) :=
      (((hF_meas k).pow_const q).mul (hσ_wt k).1.inv).mono_ac
        (withDensity_absolutelyContinuous volume (σ k))
    have hstrong := hD_k.lintegral_rpow_uncenteredMaximalFunction_ennreal_le hg_meas hrat_gt
    have hCk_le : ((((muckenhouptConst volume (1 / α k) (σ k)).toNNReal *
          (2 : ℝ≥0) ^ (3 * (1 / α k)) : ℝ≥0) : ℝ≥0∞)) ^ 6 ≤
        (2 : ℝ≥0∞) ^ (18 / α k) * K ^ (6 * θ / α k) := by
      have hκ_le : ((muckenhouptConst volume (1 / α k) (σ k)).toNNReal : ℝ≥0∞) ≤
          K ^ (θ / α k) := by
        rw [ENNReal.coe_toNNReal (hσ_wt k).2.2.ne]; exact hσ_const k
      rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ (by positivity [hα_pos k]),
        ENNReal.coe_ofNat, mul_pow, mul_comm]
      refine mul_le_mul ?_ ?_ zero_le zero_le
      · rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        exact le_of_eq (by congr 1; ring)
      · exact (pow_le_pow_left hκ_le 6).trans_eq (by
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; congr 1; push_cast; ring)
    have hrhs_int : ∫⁻ x, g k x ^ (P k / q) ∂ν k =
        ∫⁻ x, F_k k x ^ P k * σ k x ^ (1 - P k / q) ∂volume := by
      rw [lintegral_withDensity_eq_lintegral_mul_non_measurable₀ volume (hσ_wt k).1
        ((hσ_wt k).2.1.mono fun _ h ↦ h.2)]
      refine lintegral_congr_ae ((hσ_wt k).2.1.mono fun x ⟨h0, htop⟩ ↦ ?_)
      dsimp only [Pi.mul_apply, g]
      have hσ_mul : σ k x * (σ k x)⁻¹ ^ (P k / q) = σ k x ^ (1 - P k / q) := by
        rw [← ENNReal.rpow_neg_one, ← ENNReal.rpow_mul, neg_one_mul]
        have h := (ENNReal.rpow_add (x := σ k x) 1 (-(P k / q)) h0.ne' htop.ne).symm
        rwa [ENNReal.rpow_one, ← sub_eq_add_neg] at h
      rw [ENNReal.mul_rpow_of_nonneg _ _ (div_pos (hP_pos k) hq_pos).le, ← ENNReal.rpow_mul,
        mul_div_cancel₀ _ hq_pos.ne', mul_left_comm, hσ_mul, mul_comm]
    rw [hrhs_int] at hstrong
    have hcomb : ∫⁻ x, M k x ^ (P k / q) ∂ν k ≤
        (ENNReal.ofReal ((P k / q) * 2 ^ (P k / q) / (P k / q - 1)) *
          ((2 : ℝ≥0∞) ^ (18 / α k) * K ^ (6 * θ / α k))) *
          ∫⁻ x, F_k k x ^ P k * σ k x ^ (1 - P k / q) ∂volume :=
      hstrong.trans (mul_le_mul_left (mul_le_mul_right hCk_le _) _)
    have hpow := ENNReal.rpow_le_rpow hcomb (one_div_pos.mpr (hP_pos k)).le
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr (hP_pos k)).le,
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr (hP_pos k)).le,
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr (hP_pos k)).le,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show 18 / α k * (1 / P k) = 18 / (α k * P k) by ring,
      show 6 * θ / α k * (1 / P k) = 6 * θ / (α k * P k) by ring, ← mul_assoc] at hpow
    exact hpow
  -- Match the simplified target integrals for `k = none` and `k = some j`.
  have htarget_none :
      ∫⁻ x, F_k none x ^ P none * σ none x ^ (1 - P none / q) ∂volume =
        ∫⁻ x, f₀ x ^ r₀ * multilinearWeight p w x ^ (1 - r₀) ∂volume := by
    refine lintegral_congr fun x ↦ ?_
    dsimp only [F_k, P, σ, Option.elim'_none]
    rw [multilinearSigmaZero_apply, ← ENNReal.rpow_mul]
    congr 2
    have hqr : q' - r ≠ 0 := (sub_pos.mpr hr_lt_q').ne'
    change q' / (q' - r) * (1 - r₀ / q) = 1 - r₀
    rw [div_mul_eq_mul_div, div_eq_iff hqr]
    have hq'_id : q' * (q - 1) = q := div_mul_cancel₀ q hq1.ne'
    have hr₀_id : r₀ * (r - 1) = r := div_mul_cancel₀ r hr1.ne'
    apply mul_right_cancel₀ hq_pos.ne'
    apply mul_right_cancel₀ hq1.ne'
    apply mul_right_cancel₀ hr1.ne'
    have hlhs : q' * (1 - r₀ / q) * q * (q - 1) * (r - 1) =
        (q' * (q - 1)) * (q * (r - 1) - (r₀ * (r - 1))) := by
      have hdiv_q : r₀ / q * q = r₀ := div_mul_cancel₀ r₀ hq_pos.ne'
      calc q' * (1 - r₀ / q) * q * (q - 1) * (r - 1)
        _ = (q' * (q - 1)) * ((1 - r₀ / q) * q * (r - 1)) := by ring
        _ = (q' * (q - 1)) * ((q - r₀ / q * q) * (r - 1)) := by ring
        _ = (q' * (q - 1)) * ((q - r₀) * (r - 1)) := by rw [hdiv_q]
        _ = (q' * (q - 1)) * (q * (r - 1) - (r₀ * (r - 1))) := by ring
    have hrhs : (1 - r₀) * (q' - r) * q * (q - 1) * (r - 1) =
        ((r - 1) - (r₀ * (r - 1))) * ((q' * (q - 1)) - r * (q - 1)) * q := by ring
    rw [hlhs, hrhs, hq'_id, hr₀_id]
    ring
  have htarget_some : ∀ j : Fin m,
      ∫⁻ x, F_k (some j) x ^ P (some j) * σ (some j) x ^ (1 - P (some j) / q) ∂volume =
        ∫⁻ x, f j x ^ p j * w j x ∂volume := fun j ↦ by
    refine lintegral_congr fun x ↦ ?_
    dsimp only [F_k, P, σ, Option.elim'_some]
    rw [multilinearSigmaCoord_apply, ← ENNReal.rpow_mul,
      show -(q / (p j - q)) * (1 - p j / q) = 1 by
        field_simp [hq_pos.ne', (sub_pos.mpr (hpq.q_lt_p j)).ne']; ring,
      ENNReal.rpow_one]
  -- Match the explicit constant with `sparseFormConst`.
  have hconst_eq :
      K * (∏ k : Option (Fin m),
          ((ENNReal.ofReal η)⁻¹ ^ (1 / α k) * K ^ (θ / α k)) ^ (1 / P k)) *
        (∏ k : Option (Fin m),
          ENNReal.ofReal ((P k / q) * 2 ^ (P k / q) / (P k / q - 1)) ^ (1 / P k) *
            (2 : ℝ≥0∞) ^ (18 / (α k * P k)) * K ^ (6 * θ / (α k * P k))) =
        (sparseFormConst p q η K.toNNReal : ℝ≥0∞) := by
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    dsimp only [sparseFormConst]
    rw [ENNReal.coe_mul, hK_nn]
    congr 1
    push_cast
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have h1 : 0 ≤ 1 / (α k * P k) := (div_pos one_pos (mul_pos (hα_pos k) (hP_pos k))).le
    have h2 : 0 ≤ 1 / P k := (one_div_pos.mpr (hP_pos k)).le
    have h3 : 0 ≤ 18 / (α k * P k) := (div_pos (by norm_num) (mul_pos (hα_pos k) (hP_pos k))).le
    have h4 : 0 ≤ 7 * θ / (α k * P k) :=
      (div_pos (mul_pos (by norm_num) hθ_pos) (mul_pos (hα_pos k) (hP_pos k))).le
    have hK_pos : K ≠ 0 := (zero_lt_one.trans_le hK_ge_one).ne'
    have hK_rpow : K ^ (θ / (α k * P k)) * K ^ (6 * θ / (α k * P k)) =
        K ^ (7 * θ / (α k * P k)) := by
      rw [← ENNReal.rpow_add _ _ hK_pos hK_lt_top.ne]; congr 1; ring
    have hη_coe : (((Real.toNNReal η)⁻¹ : ℝ≥0) : ℝ≥0∞) = (ENNReal.ofReal η)⁻¹ := by
      rw [ENNReal.coe_inv (Real.toNNReal_pos.mpr hη).ne']; rfl
    have hM_coe :
        ((Real.toNNReal ((P k / q) * 2 ^ (P k / q) / (P k / q - 1)) : ℝ≥0) : ℝ≥0∞) =
          ENNReal.ofReal ((P k / q) * 2 ^ (P k / q) / (P k / q - 1)) := rfl
    change ((ENNReal.ofReal η)⁻¹ ^ (1 / α k) * K ^ (θ / α k)) ^ (1 / P k) *
        (ENNReal.ofReal ((P k / q) * 2 ^ (P k / q) / (P k / q - 1)) ^ (1 / P k) *
          (2 : ℝ≥0∞) ^ (18 / (α k * P k)) * K ^ (6 * θ / (α k * P k))) =
      (((Real.toNNReal η)⁻¹ ^ max (1 / (α k * P k)) 0 : ℝ≥0) : ℝ≥0∞) *
        ((Real.toNNReal ((P k / q) * 2 ^ (P k / q) / (P k / q - 1)) ^ max (1 / P k) 0 : ℝ≥0) :
          ℝ≥0∞) *
        (((2 : ℝ≥0) ^ max (18 / (α k * P k)) 0 : ℝ≥0) : ℝ≥0∞) *
        ((max K.toNNReal 1 ^ max (7 * θ / (α k * P k)) 0 : ℝ≥0) : ℝ≥0∞)
    rw [max_eq_left h1, max_eq_left h2, max_eq_left h3, max_eq_left h4,
      ENNReal.coe_rpow_of_nonneg _ h1, ENNReal.coe_rpow_of_nonneg _ h2,
      ENNReal.coe_rpow_of_nonneg _ h3, ENNReal.coe_rpow_of_nonneg _ h4,
      hη_coe, hM_coe, ENNReal.coe_ofNat, hK_nn,
      ENNReal.mul_rpow_of_nonneg _ _ h2, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show 1 / α k * (1 / P k) = 1 / (α k * P k) by ring,
      show θ / α k * (1 / P k) = θ / (α k * P k) by ring, ← hK_rpow]
    ring
  -- Assemble the full chain: `tsum` -> discrete Hölder -> disjointness -> maximal bound.
  calc multilinearSparseForm q 𝒮 f₀ f
    _ ≤ ∑' I : 𝒮,
          (K * ∏ k : Option (Fin m),
            ((ENNReal.ofReal η)⁻¹ ^ (1 / α k) * K ^ (θ / α k)) ^ (1 / P k)) *
            ∏ k : Option (Fin m), (∫⁻ x in E' I, M k x ^ (P k / q) ∂ν k) ^ (1 / P k) :=
      tsum_le_tsum hterm
    _ = (K * ∏ k : Option (Fin m),
          ((ENNReal.ofReal η)⁻¹ ^ (1 / α k) * K ^ (θ / α k)) ^ (1 / P k)) *
          ∑' I : 𝒮, ∏ k : Option (Fin m), (∫⁻ x in E' I, M k x ^ (P k / q) ∂ν k) ^ (1 / P k) :=
      ENNReal.tsum_mul_left
    _ ≤ (K * ∏ k : Option (Fin m),
          ((ENNReal.ofReal η)⁻¹ ^ (1 / α k) * K ^ (θ / α k)) ^ (1 / P k)) *
          ∏ k : Option (Fin m), (∑' I : 𝒮, ∫⁻ x in E' I, M k x ^ (P k / q) ∂ν k) ^ (1 / P k) :=
      mul_le_mul_right (tsum_prod_rpow_le Finset.univ
        (fun k _ ↦ one_div_pos.mpr (hP_pos k)) hP_sum _) _
    _ ≤ (K * ∏ k : Option (Fin m),
          ((ENNReal.ofReal η)⁻¹ ^ (1 / α k) * K ^ (θ / α k)) ^ (1 / P k)) *
          ∏ k : Option (Fin m), (∫⁻ x, M k x ^ (P k / q) ∂ν k) ^ (1 / P k) :=
      mul_le_mul_right (Finset.prod_le_prod fun k _ ↦
        ENNReal.rpow_le_rpow (tsum_setLIntegral_le_lintegral hE'_meas hE'_disj _)
          (one_div_pos.mpr (hP_pos k)).le) _
    _ ≤ (K * ∏ k : Option (Fin m),
          ((ENNReal.ofReal η)⁻¹ ^ (1 / α k) * K ^ (θ / α k)) ^ (1 / P k)) *
          ∏ k : Option (Fin m),
            ((ENNReal.ofReal ((P k / q) * 2 ^ (P k / q) / (P k / q - 1)) ^ (1 / P k) *
                (2 : ℝ≥0∞) ^ (18 / (α k * P k)) * K ^ (6 * θ / (α k * P k))) *
              (∫⁻ x, F_k k x ^ P k * σ k x ^ (1 - P k / q) ∂volume) ^ (1 / P k)) :=
      mul_le_mul_right (Finset.prod_le_prod fun k _ ↦ hmax_global k) _
    _ = (sparseFormConst p q η K.toNNReal : ℝ≥0∞) *
          (∫⁻ x, f₀ x ^ r₀ * multilinearWeight p w x ^ (1 - r₀) ∂volume) ^ (1 / r₀) *
          ∏ j : Fin m, (∫⁻ x, f j x ^ p j * w j x ∂volume) ^ (1 / p j) := by
      rw [Finset.prod_mul_distrib, ← mul_assoc, hconst_eq, Fintype.prod_option]
      dsimp only [P, Option.elim'_none, Option.elim'_some] at htarget_none htarget_some ⊢
      rw [htarget_none]
      simp_rw [htarget_some]
      rw [← mul_assoc]

/-- **Banach-range weighted multilinear sparse-form domination theorem** ($1 < r < q'$):
if `∫⁻ F * f₀ ≤ C₀ * ⨆_{𝒮 η-sparse} Λ_{q, 𝒮}(f₀, f)` holds for every measurable, bounded,
compactly supported `f₀ : ℝ → ℝ≥0∞`, then
`‖F‖_{L^r(v)} ≤ C₀ * Φ([w]_{A_{p, q, q'}}) * ∏_j ‖f_j‖_{L^{p_j}(w_j)}`
for every multilinear Muckenhoupt weight `w ∈ A_{p, q, q'}(volume)`. -/
theorem multilinear_sparse_weighted_banach_real {m : ℕ} {p : Fin m → ℝ} {q η : ℝ}
    (hq : 1 < q) (hpq : IsMultilinearExponentTuple p (fun _ ↦ q) (q / (q - 1)))
    (hr_gt : 1 < multilinearHarmonicExp p) (hη : 0 < η) :
    ∃ Φ : ℝ≥0 → ℝ≥0, Monotone Φ ∧
      ∀ (C₀ : ℝ≥0∞) (F : ℝ → ℝ≥0∞) (f : Fin m → ℝ → ℝ≥0∞),
        AEMeasurable F volume → (∀ j : Fin m, AEMeasurable (f j) volume) →
        (∀ f₀ : ℝ → ℝ≥0∞,
          (Measurable f₀ ∧ (∃ M : ℝ≥0, ∀ x, f₀ x ≤ M) ∧ ∃ R : ℝ, ∀ x, R < |x| → f₀ x = 0) →
          ∫⁻ x, F x * f₀ x ∂volume ≤
            C₀ * ⨆ (𝒮 : Set (Set ℝ)) (_ : IsSparseBoundedIntervalFamily η 𝒮),
              multilinearSparseForm q 𝒮 f₀ f) →
        ∀ w : Fin m → ℝ → ℝ≥0∞,
          IsMultilinearMuckenhoupt volume p (fun _ ↦ q) (q / (q - 1)) w →
          (∫⁻ x, F x ^ multilinearHarmonicExp p * multilinearWeight p w x ∂volume) ^
              (1 / multilinearHarmonicExp p) ≤
            C₀ * (Φ (multilinearMuckenhouptConst volume p (fun _ ↦ q) (q / (q - 1)) w).toNNReal :
                ℝ≥0∞) *
              ∏ j : Fin m, (∫⁻ x, f j x ^ p j * w j x ∂volume) ^ (1 / p j) := by
  obtain ⟨Φ, hΦ_mono, _, hsparse⟩ := multilinearSparseForm_le hq hpq hr_gt hη
  refine ⟨Φ, hΦ_mono, fun C₀ F f hF hf hdom w hw ↦ ?_⟩
  set r : ℝ := multilinearHarmonicExp p
  set r₀ : ℝ := r / (r - 1)
  set v : ℝ → ℝ≥0∞ := multilinearWeight p w
  set K : ℝ≥0 := (multilinearMuckenhouptConst volume p (fun _ ↦ q) (q / (q - 1)) w).toNNReal
  set Pf : ℝ≥0∞ := ∏ j : Fin m, (∫⁻ x, f j x ^ p j * w j x ∂volume) ^ (1 / p j)
  have hr_pos : 0 < r := hpq.pos_harmonicExp
  have hr1 : 0 < r - 1 := sub_pos.mpr hr_gt
  have hr₀_pos : 0 < r₀ := div_pos hr_pos hr1
  have hr₀_gt_one : 1 < r₀ := (one_lt_div hr1).mpr (by linarith)
  have hv_meas : AEMeasurable v volume := aemeasurable_multilinearWeight fun j ↦ (hw.1 j).1
  have hv_pos : ∀ᵐ x ∂volume, 0 < v x ∧ v x < ∞ :=
    ae_pos_lt_top_multilinearWeight fun j ↦ (hw.1 j).2
  let Fmk : ℝ → ℝ≥0∞ := hF.mk F
  let vmk : ℝ → ℝ≥0∞ := hv_meas.mk v
  have hFmk_ae : F =ᵐ[volume] Fmk := hF.ae_eq_mk
  have hvmk_ae : v =ᵐ[volume] vmk := hv_meas.ae_eq_mk
  have hvmk_pos : ∀ᵐ x ∂volume, 0 < vmk x ∧ vmk x < ∞ := by
    filter_upwards [hv_pos, hvmk_ae] with x hx heq; rwa [← heq]
  let Fn : ℕ → ℝ → ℝ≥0∞ := fun n x ↦ if |x| ≤ (n : ℝ) then min (Fmk x) (n : ℝ≥0∞) else 0
  let vn : ℕ → ℝ → ℝ≥0∞ := fun n x ↦ min (vmk x) (n : ℝ≥0∞)
  -- Bound the truncated integral `In n` for every `n : ℕ`.
  have htrunc : ∀ n : ℕ, (∫⁻ x, Fn n x ^ r * vn n x ∂volume) ^ (1 / r) ≤
      C₀ * (Φ K : ℝ≥0∞) * Pf := fun n ↦ by
    set In : ℝ≥0∞ := ∫⁻ x, Fn n x ^ r * vn n x ∂volume
    rcases eq_or_ne In 0 with hIn0 | hIn0
    · rw [hIn0, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hr_pos)]; exact zero_le
    have hIn_top : In < ∞ := by
      have hle : ∀ x, Fn n x ^ r * vn n x ≤
          (Icc (-(n : ℝ)) (n : ℝ)).indicator (fun _ ↦ (n : ℝ≥0∞) ^ r * (n : ℝ≥0∞)) x := fun x ↦ by
        by_cases hx : |x| ≤ (n : ℝ)
        · rw [indicator_of_mem (abs_le.mp hx)]
          simp only [Fn, vn, hx, ↓reduceIte]
          exact mul_le_mul (ENNReal.rpow_le_rpow (min_le_right _ _) hr_pos.le)
            (min_le_right _ _) zero_le zero_le
        · rw [indicator_of_notMem (fun h ↦ hx (abs_le.mpr h))]
          simp [Fn, hx, ENNReal.zero_rpow_of_pos hr_pos]
      refine (lintegral_mono hle).trans_lt ?_
      rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc]
      exact ENNReal.mul_lt_top
        (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hr_pos.le (ENNReal.natCast_ne_top n))
          (ENNReal.natCast_lt_top n)) ENNReal.ofReal_lt_top
    let f₀ : ℝ → ℝ≥0∞ := fun x ↦ Fn n x ^ (r - 1) * vn n x
    have hf₀_meas : Measurable f₀ :=
      ((Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
        (hF.measurable_mk.min measurable_const) measurable_const).pow_const (r - 1)).mul
        (hv_meas.measurable_mk.min measurable_const)
    have hf₀_bdd : ∃ M : ℝ≥0, ∀ x, f₀ x ≤ M := by
      refine ⟨(n : ℝ≥0) ^ (r - 1) * (n : ℝ≥0), fun x ↦ ?_⟩
      rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ hr1.le, ENNReal.coe_natCast]
      have hFn_le : Fn n x ≤ (n : ℝ≥0∞) := by
        dsimp only [Fn]; split_ifs; exacts [min_le_right _ _, zero_le]
      exact mul_le_mul (ENNReal.rpow_le_rpow hFn_le hr1.le) (min_le_right _ _) zero_le zero_le
    have hf₀_supp : ∃ R : ℝ, ∀ x, R < |x| → f₀ x = 0 := ⟨n, fun x hx ↦ by
      simp [f₀, Fn, not_le.mpr hx, ENNReal.zero_rpow_of_pos hr1]⟩
    have hIn_le_dom : In ≤ ∫⁻ x, F x * f₀ x ∂volume := by
      refine lintegral_mono_ae (hFmk_ae.mono fun x hFx ↦ ?_)
      rw [hFx]
      dsimp only [f₀]
      have hFn_le : Fn n x ≤ Fmk x := by
        dsimp only [Fn]; split_ifs; exacts [min_le_left _ _, zero_le]
      have hpow : Fn n x ^ r = Fn n x * Fn n x ^ (r - 1) := by
        rcases eq_or_ne (Fn n x) 0 with h0 | h0
        · rw [h0, ENNReal.zero_rpow_of_pos hr_pos, zero_mul]
        · have htop : Fn n x ≠ ∞ := by
            dsimp only [Fn]; split_ifs
            · exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_right _ _)
            · exact ENNReal.zero_ne_top
          have h := ENNReal.rpow_add (x := Fn n x) 1 (r - 1) h0 htop
          rwa [ENNReal.rpow_one, add_sub_cancel] at h
      rw [hpow, mul_assoc]
      exact mul_le_mul_left hFn_le _
    have hf₀_dual : ∫⁻ x, f₀ x ^ r₀ * v x ^ (1 - r₀) ∂volume ≤ In := by
      refine lintegral_mono_ae ((hvmk_ae.and hvmk_pos).mono fun x ⟨hvx, hv0, hvtop⟩ ↦ ?_)
      rw [hvx]
      dsimp only [f₀]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hr₀_pos.le, ← ENNReal.rpow_mul,
        show (r - 1) * r₀ = r by dsimp only [r₀]; field_simp [hr1.ne'], mul_assoc]
      refine mul_le_mul_right ?_ _
      rcases eq_or_ne (vn n x) 0 with h0 | h0
      · rw [h0, ENNReal.zero_rpow_of_pos hr₀_pos, zero_mul]
      · have hvntop : vn n x ≠ ∞ :=
          ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_right _ _)
        have hvn_le : vn n x ≤ vmk x := min_le_left _ _
        have hsplit : vn n x ^ r₀ = vn n x * vn n x ^ (r₀ - 1) := by
          have h := ENNReal.rpow_add (x := vn n x) 1 (r₀ - 1) h0 hvntop
          rwa [ENNReal.rpow_one, add_sub_cancel] at h
        rw [hsplit, mul_assoc]
        calc vn n x * (vn n x ^ (r₀ - 1) * vmk x ^ (1 - r₀))
          _ ≤ vn n x * (vmk x ^ (r₀ - 1) * vmk x ^ (1 - r₀)) :=
            mul_le_mul_right (mul_le_mul_left
              (ENNReal.rpow_le_rpow hvn_le (sub_pos.mpr hr₀_gt_one).le) _) _
          _ = vn n x := by
            rw [← ENNReal.rpow_add _ _ hv0.ne' hvtop.ne, show (r₀ - 1) + (1 - r₀) = 0 by ring,
              ENNReal.rpow_zero, mul_one]
    have hsup_le : ⨆ (𝒮 : Set (Set ℝ)) (_ : IsSparseBoundedIntervalFamily η 𝒮),
        multilinearSparseForm q 𝒮 f₀ f ≤ (Φ K : ℝ≥0∞) * In ^ (1 / r₀) * Pf :=
      iSup₂_le fun 𝒮 h𝒮 ↦
        (hsparse h𝒮 hf₀_meas.aemeasurable hf hw).trans
          (mul_le_mul_left (mul_le_mul_right
            (ENNReal.rpow_le_rpow hf₀_dual (one_div_pos.mpr hr₀_pos).le) _) _)
    have hIn_ineq : In ≤ (C₀ * (Φ K : ℝ≥0∞) * Pf) * In ^ (1 / r₀) := by
      calc In ≤ ∫⁻ x, F x * f₀ x ∂volume := hIn_le_dom
        _ ≤ C₀ * ⨆ (𝒮 : Set (Set ℝ)) (_ : IsSparseBoundedIntervalFamily η 𝒮),
              multilinearSparseForm q 𝒮 f₀ f := hdom f₀ ⟨hf₀_meas, hf₀_bdd, hf₀_supp⟩
        _ ≤ C₀ * ((Φ K : ℝ≥0∞) * In ^ (1 / r₀) * Pf) := mul_le_mul_right hsup_le _
        _ = (C₀ * (Φ K : ℝ≥0∞) * Pf) * In ^ (1 / r₀) := by ring
    have hIn_rpow_pos : In ^ (1 / r₀) ≠ 0 :=
      (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hIn0) hIn_top.ne).ne'
    have hIn_rpow_top : In ^ (1 / r₀) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg (one_div_pos.mpr hr₀_pos).le hIn_top.ne
    have hdiv := mul_le_mul_left hIn_ineq (In ^ (1 / r₀))⁻¹
    rw [mul_assoc, ENNReal.mul_inv_cancel hIn_rpow_pos hIn_rpow_top, mul_one] at hdiv
    refine (Eq.le ?_).trans hdiv
    rw [← ENNReal.rpow_neg]
    nth_rw 2 [← ENNReal.rpow_one In]
    rw [← ENNReal.rpow_add _ _ hIn0 hIn_top.ne]
    congr 1; dsimp only [r₀]; field_simp [hr_pos.ne', hr1.ne']; ring
  -- Pass to the limit `n → ∞` by monotone convergence.
  have hmono_pt : Monotone (fun n x ↦ Fn n x ^ r * vn n x) := fun n₁ n₂ hle x ↦ by
    have hFn_le : Fn n₁ x ≤ Fn n₂ x := by
      by_cases h1 : |x| ≤ (n₁ : ℝ)
      · have h2 : |x| ≤ (n₂ : ℝ) := h1.trans (Nat.cast_le.mpr hle)
        simp only [Fn, h1, h2, ↓reduceIte]
        exact min_le_min le_rfl (Nat.cast_le.mpr hle)
      · simp [Fn, h1]
    exact mul_le_mul (ENNReal.rpow_le_rpow hFn_le hr_pos.le)
      (min_le_min le_rfl (Nat.cast_le.mpr hle)) zero_le zero_le
  have hmeas_n : ∀ n : ℕ, Measurable (fun x ↦ Fn n x ^ r * vn n x) := fun n ↦
    ((Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      (hF.measurable_mk.min measurable_const) measurable_const).pow_const r).mul
      (hv_meas.measurable_mk.min measurable_const)
  have hsup_ae : (fun x ↦ F x ^ r * v x) =ᵐ[volume]
      fun x ↦ ⨆ n : ℕ, Fn n x ^ r * vn n x := by
    filter_upwards [hFmk_ae, hvmk_ae, hvmk_pos] with x hFx hvx ⟨hv0, hvtop⟩
    rw [hFx, hvx]
    have hFn_tend : Tendsto (fun n : ℕ ↦ Fn n x) atTop (𝓝 (Fmk x)) := by
      have hmin : Tendsto (fun n : ℕ ↦ min (Fmk x) (n : ℝ≥0∞)) atTop (𝓝 (Fmk x)) := by
        simpa only [min_top_right] using tendsto_const_nhds.min ENNReal.tendsto_nat_nhds_top
      refine hmin.congr' ?_
      filter_upwards [eventually_ge_atTop (Nat.ceil |x|)] with n hn
      have hxle : |x| ≤ (n : ℝ) := (Nat.le_ceil |x|).trans (Nat.cast_le.mpr hn)
      simp [Fn, hxle]
    have hvn_tend : Tendsto (fun n : ℕ ↦ vn n x) atTop (𝓝 (vmk x)) := by
      simpa only [min_top_right] using tendsto_const_nhds.min ENNReal.tendsto_nat_nhds_top
    have hprod_tend : Tendsto (fun n : ℕ ↦ Fn n x ^ r * vn n x) atTop (𝓝 (Fmk x ^ r * vmk x)) := by
      rcases eq_or_ne (Fmk x) 0 with h0 | h0
      · have hconst0 : (fun n : ℕ ↦ Fn n x ^ r * vn n x) = fun _ ↦ 0 := funext fun n ↦ by
          have : Fn n x = 0 := by dsimp only [Fn]; split_ifs <;> simp [h0]
          rw [this, ENNReal.zero_rpow_of_pos hr_pos, zero_mul]
        rw [hconst0, h0, ENNReal.zero_rpow_of_pos hr_pos, zero_mul]
        exact tendsto_const_nhds
      · have hrpow_tend : Tendsto (fun n : ℕ ↦ Fn n x ^ r) atTop (𝓝 (Fmk x ^ r)) :=
          ((ENNReal.continuous_rpow_const (y := r)).tendsto (Fmk x)).comp hFn_tend
        exact ENNReal.Tendsto.mul hrpow_tend (.inr hvtop.ne) hvn_tend (.inl hv0.ne')
    exact tendsto_nhds_unique hprod_tend (tendsto_atTop_iSup fun n₁ n₂ hle ↦ hmono_pt hle x)
  have hlim : ∫⁻ x, F x ^ r * v x ∂volume ≤ (C₀ * (Φ K : ℝ≥0∞) * Pf) ^ r := by
    rw [lintegral_congr_ae hsup_ae, lintegral_iSup hmeas_n hmono_pt]
    refine iSup_le fun n ↦ ?_
    have h := ENNReal.rpow_le_rpow (htrunc n) hr_pos.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hr_pos.ne', ENNReal.rpow_one] at h
  have hfinal := ENNReal.rpow_le_rpow hlim (one_div_pos.mpr hr_pos).le
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hr_pos.ne', ENNReal.rpow_one] at hfinal

end BanachRange

/-! ### 4. Full-Range Weighted and Unweighted Multilinear Sparse-Form Domination -/

section FullRange

/-- **Full-range weighted multilinear sparse-form domination** on `(ℝ, volume)`:
for any `1 < q`, any admissible multilinear exponent tuple `(p, q, q')` (with
`q' = q / (q - 1)`, allowing both Banach `r > 1` and quasi-Banach `r ≤ 1`), and any `0 < η`,
there exists a monotone `Φ : ℝ≥0 → ℝ≥0` such that multilinear `η`-sparse-form domination implies
the weighted $L^{p_1}(w_1) \times \dots \times L^{p_m}(w_m) \to L^r(v)$ bound for every
multilinear Muckenhoupt weight `w ∈ A_{p, q, q'}(volume)`. -/
theorem multilinear_sparse_weighted_real {m : ℕ} {p : Fin m → ℝ} {q η : ℝ}
    (hq : 1 < q) (hpq : IsMultilinearExponentTuple p (fun _ ↦ q) (q / (q - 1)))
    (hη : 0 < η) :
    ∃ Φ : ℝ≥0 → ℝ≥0, Monotone Φ ∧
      ∀ (C₀ : ℝ≥0∞) (F : ℝ → ℝ≥0∞) (f : Fin m → ℝ → ℝ≥0∞),
        AEMeasurable F volume → (∀ j : Fin m, AEMeasurable (f j) volume) →
        (∀ f₀ : ℝ → ℝ≥0∞,
          (Measurable f₀ ∧ (∃ M : ℝ≥0, ∀ x, f₀ x ≤ M) ∧ ∃ R : ℝ, ∀ x, R < |x| → f₀ x = 0) →
          ∫⁻ x, F x * f₀ x ∂volume ≤
            C₀ * ⨆ (𝒮 : Set (Set ℝ)) (_ : IsSparseBoundedIntervalFamily η 𝒮),
              multilinearSparseForm q 𝒮 f₀ f) →
        ∀ w : Fin m → ℝ → ℝ≥0∞,
          IsMultilinearMuckenhoupt volume p (fun _ ↦ q) (q / (q - 1)) w →
          (∫⁻ x, F x ^ multilinearHarmonicExp p * multilinearWeight p w x ∂volume) ^
              (1 / multilinearHarmonicExp p) ≤
            C₀ * (Φ (multilinearMuckenhouptConst volume p (fun _ ↦ q) (q / (q - 1)) w).toNNReal :
                ℝ≥0∞) *
              ∏ j : Fin m, (∫⁻ x, f j x ^ p j * w j x ∂volume) ^ (1 / p j) := by
  by_cases hr_gt : 1 < multilinearHarmonicExp p
  · exact multilinear_sparse_weighted_banach_real hq hpq hr_gt hη
  · push Not at hr_gt
    set q' : ℝ := q / (q - 1)
    set r : ℝ := multilinearHarmonicExp p
    have hq_pos : 0 < q := zero_lt_one.trans hq
    have hq1 : 0 < q - 1 := sub_pos.mpr hq
    have hq'_gt_one : 1 < q' := (one_lt_div hq1).mpr (by linarith)
    have hr_pos : 0 < r := hpq.pos_harmonicExp
    set t : ℝ := (1 + q') / (2 * r)
    have ht_gt_one : 1 < t := (one_lt_div (by positivity)).mpr (by linarith)
    have ht_pos : 0 < t := zero_lt_one.trans ht_gt_one
    let p' : Fin m → ℝ := fun j ↦ t * p j
    have hp_le_p' : ∀ j : Fin m, p j ≤ p' j := fun j ↦
      le_mul_of_one_le_left (hpq.pos_p j).le ht_gt_one.le
    have hr'_eq : multilinearHarmonicExp p' = (1 + q') / 2 := by
      have hinv : (multilinearHarmonicExp p')⁻¹ = ((1 + q') / 2)⁻¹ := by
        rw [inv_multilinearHarmonicExp]
        simp_rw [p', mul_inv, ← Finset.mul_sum, ← inv_multilinearHarmonicExp p]
        change t⁻¹ * r⁻¹ = ((1 + q') / 2)⁻¹
        dsimp only [t]; field_simp [hr_pos.ne', (show 0 < 1 + q' by linarith).ne']
      exact inv_injective hinv
    have hr'_gt_one : 1 < multilinearHarmonicExp p' := by rw [hr'_eq]; linarith
    have hr'_lt_q' : multilinearHarmonicExp p' < q' := by rw [hr'_eq]; linarith
    have hp'q : IsMultilinearExponentTuple p' (fun _ ↦ q) q' :=
      ⟨hpq.pos_m, hpq.pos_rMax,
        fun j ↦ ⟨hpq.pos_q j, (hpq.q_lt_p j).trans_le (hp_le_p' j)⟩, hr'_lt_q'⟩
    obtain ⟨Φ', hΦ'_mono, hbanach⟩ :=
      multilinear_sparse_weighted_banach_real hq hp'q hr'_gt_one hη
    obtain ⟨Ψ, hΨ_mono, hextrap⟩ :=
      multilinear_extrapolation_of_le_real hpq hp'q hp_le_p' hΦ'_mono
    refine ⟨fun κ ↦ Ψ κ + 1,
      fun _ _ h ↦ add_le_add_left (hΨ_mono h) 1, fun C₀ F f hF hf hdom w hw ↦ ?_⟩
    set K : ℝ≥0 := (multilinearMuckenhouptConst volume p (fun _ ↦ q) q' w).toNNReal
    set Pf : ℝ≥0∞ := ∏ j : Fin m, (∫⁻ x, f j x ^ p j * w j x ∂volume) ^ (1 / p j)
    rcases eq_or_ne C₀ 0 with rfl | hC₀_ne0
    · have hF0 : F =ᵐ[volume] 0 := ae_eq_zero_of_compact_test hF fun f₀ hf₀ ↦
        nonpos_iff_eq_zero.mp ((hdom f₀ hf₀).trans_eq (zero_mul _))
      have hint0 : ∫⁻ x, F x ^ r * multilinearWeight p w x ∂volume = 0 := by
        rw [lintegral_congr_ae (g := fun _ ↦ 0) (hF0.mono fun x hx ↦ by
          simp [hx, ENNReal.zero_rpow_of_pos hr_pos]), lintegral_zero]
      rw [hint0, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hr_pos)]; exact zero_le
    rcases eq_or_ne C₀ ∞ with rfl | hC₀_top
    · rcases eq_or_ne Pf 0 with hPf0 | hPf0
      · obtain ⟨j₀, _, hj₀⟩ := Finset.prod_eq_zero_iff.mp hPf0
        have hj₀_int : ∫⁻ x, f j₀ x ^ p j₀ * w j₀ x ∂volume = 0 :=
          ((ENNReal.rpow_eq_zero_iff.mp hj₀).resolve_right
            fun h ↦ not_lt.mpr (one_div_pos.mpr (hpq.pos_p j₀)).le h.2).1
        have hf₀_ae : f j₀ =ᵐ[volume] 0 := by
          filter_upwards [(lintegral_eq_zero_iff' ((hf j₀).pow_const _ |>.mul (hw.1 j₀).1)).mp
            hj₀_int, (hw.1 j₀).2] with x hx ⟨hw0, _⟩
          rcases mul_eq_zero.mp hx with hfp0 | hwj0
          · exact ((ENNReal.rpow_eq_zero_iff.mp hfp0).resolve_right
              fun h ↦ not_lt.mpr (hpq.pos_p j₀).le h.2).1
          · exact (hw0.ne' hwj0).elim
        have hF0 : F =ᵐ[volume] 0 := ae_eq_zero_of_compact_test hF fun f₀ hf₀ ↦ by
          refine nonpos_iff_eq_zero.mp ((hdom f₀ hf₀).trans_eq ?_)
          have hsup0 : ⨆ (𝒮 : Set (Set ℝ)) (_ : IsSparseBoundedIntervalFamily η 𝒮),
              multilinearSparseForm q 𝒮 f₀ f = 0 :=
            nonpos_iff_eq_zero.mp (iSup₂_le fun 𝒮 _ ↦
              (multilinearSparseForm_eq_zero_of_ae_zero hq_pos 𝒮 f₀ hf₀_ae).le)
          rw [hsup0, mul_zero]
        have hint0 : ∫⁻ x, F x ^ r * multilinearWeight p w x ∂volume = 0 := by
          rw [lintegral_congr_ae (g := fun _ ↦ 0) (hF0.mono fun x hx ↦ by
            simp [hx, ENNReal.zero_rpow_of_pos hr_pos]), lintegral_zero]
        rw [hint0, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hr_pos)]; exact zero_le
      · have hpos : ((Ψ K + 1 : ℝ≥0) : ℝ≥0∞) ≠ 0 :=
          ENNReal.coe_ne_zero.mpr (add_pos_of_nonneg_of_pos zero_le one_pos).ne'
        rw [ENNReal.top_mul hpos, ENNReal.top_mul hPf0]; exact le_top
    -- Main case: `0 < C₀ < ∞`. Scale `F` to `F_s := C₀⁻¹ * F` and extrapolate at constant `1`.
    let Fs : ℝ → ℝ≥0∞ := fun x ↦ C₀⁻¹ * F x
    have hFs_dom : ∀ f₀ : ℝ → ℝ≥0∞,
        (Measurable f₀ ∧ (∃ M : ℝ≥0, ∀ x, f₀ x ≤ M) ∧ ∃ R : ℝ, ∀ x, R < |x| → f₀ x = 0) →
        ∫⁻ x, Fs x * f₀ x ∂volume ≤
          1 * ⨆ (𝒮 : Set (Set ℝ)) (_ : IsSparseBoundedIntervalFamily η 𝒮),
            multilinearSparseForm q 𝒮 f₀ f := fun f₀ hf₀ ↦ by
      rw [one_mul]
      calc ∫⁻ x, Fs x * f₀ x ∂volume
        _ = C₀⁻¹ * ∫⁻ x, F x * f₀ x ∂volume := by
          simp_rw [Fs, mul_assoc]
          exact lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hC₀_ne0)
        _ ≤ C₀⁻¹ * (C₀ * ⨆ (𝒮 : Set (Set ℝ)) (_ : IsSparseBoundedIntervalFamily η 𝒮),
              multilinearSparseForm q 𝒮 f₀ f) := mul_le_mul_right (hdom f₀ hf₀) _
        _ = ⨆ (𝒮 : Set (Set ℝ)) (_ : IsSparseBoundedIntervalFamily η 𝒮),
              multilinearSparseForm q 𝒮 f₀ f := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hC₀_ne0 hC₀_top, one_mul]
    have hFs_p' : ∀ w' : Fin m → ℝ → ℝ≥0∞, IsMultilinearMuckenhoupt volume p' (fun _ ↦ q) q' w' →
        (∫⁻ x, Fs x ^ multilinearHarmonicExp p' * multilinearWeight p' w' x ∂volume) ^
            (1 / multilinearHarmonicExp p') ≤
          (Φ' (multilinearMuckenhouptConst volume p' (fun _ ↦ q) q' w').toNNReal : ℝ≥0∞) *
            ∏ j : Fin m, (∫⁻ x, f j x ^ p' j * w' j x ∂volume) ^ (1 / p' j) := fun w' hw' ↦ by
      simpa only [one_mul] using hbanach 1 Fs f (hF.const_mul C₀⁻¹) hf hFs_dom w' hw'
    have hFs_p := hextrap Fs f hf hFs_p' w hw
    have hscale_eq :
        (∫⁻ x, Fs x ^ r * multilinearWeight p w x ∂volume) ^ (1 / r) =
          C₀⁻¹ * (∫⁻ x, F x ^ r * multilinearWeight p w x ∂volume) ^ (1 / r) := by
      have hpt : (fun x ↦ Fs x ^ r * multilinearWeight p w x) =
          fun x ↦ (C₀⁻¹) ^ r * (F x ^ r * multilinearWeight p w x) := funext fun x ↦ by
        dsimp only [Fs]; rw [ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le, mul_assoc]
      rw [hpt, lintegral_const_mul' _ _
          (ENNReal.rpow_ne_top_of_nonneg hr_pos.le (ENNReal.inv_ne_top.mpr hC₀_ne0)),
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hr_pos).le, ← ENNReal.rpow_mul,
        mul_one_div_cancel hr_pos.ne', ENNReal.rpow_one]
    rw [hscale_eq] at hFs_p
    have hmul := mul_le_mul_right hFs_p C₀
    rw [← mul_assoc, ENNReal.mul_inv_cancel hC₀_ne0 hC₀_top, one_mul] at hmul
    refine hmul.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_left (mul_le_mul_right (ENNReal.coe_le_coe.mpr le_self_add) C₀) _

/-- **Unweighted multilinear sparse-form domination theorem** on `(ℝ, volume)`: specialization of
`multilinear_sparse_weighted_real` to constant unit weights `w j = 1`. -/
theorem multilinear_sparse_unweighted_real {m : ℕ} {p : Fin m → ℝ} {q η : ℝ}
    (hq : 1 < q) (hpq : IsMultilinearExponentTuple p (fun _ ↦ q) (q / (q - 1)))
    (hη : 0 < η) :
    ∃ C : ℝ≥0, 0 < C ∧
      ∀ (C₀ : ℝ≥0∞) (F : ℝ → ℝ≥0∞) (f : Fin m → ℝ → ℝ≥0∞),
        AEMeasurable F volume → (∀ j : Fin m, AEMeasurable (f j) volume) →
        (∀ f₀ : ℝ → ℝ≥0∞,
          (Measurable f₀ ∧ (∃ M : ℝ≥0, ∀ x, f₀ x ≤ M) ∧ ∃ R : ℝ, ∀ x, R < |x| → f₀ x = 0) →
          ∫⁻ x, F x * f₀ x ∂volume ≤
            C₀ * ⨆ (𝒮 : Set (Set ℝ)) (_ : IsSparseBoundedIntervalFamily η 𝒮),
              multilinearSparseForm q 𝒮 f₀ f) →
        (∫⁻ x, F x ^ multilinearHarmonicExp p ∂volume) ^ (1 / multilinearHarmonicExp p) ≤
          C₀ * (C : ℝ≥0∞) * ∏ j : Fin m, (∫⁻ x, f j x ^ p j ∂volume) ^ (1 / p j) := by
  obtain ⟨Φ, _, hbound⟩ := multilinear_sparse_weighted_real hq hpq hη
  let w₁ : Fin m → ℝ → ℝ≥0∞ := fun _ _ ↦ 1
  have hw₁ : IsMultilinearMuckenhoupt volume p (fun _ ↦ q) (q / (q - 1)) w₁ :=
    isMultilinearMuckenhoupt_const volume hpq (fun _ ↦ ⟨zero_lt_one, ENNReal.one_lt_top⟩)
  let C : ℝ≥0 := Φ (multilinearMuckenhouptConst volume p (fun _ ↦ q) (q / (q - 1)) w₁).toNNReal + 1
  refine ⟨C, add_pos_of_nonneg_of_pos zero_le one_pos, fun C₀ F f hF hf hdom ↦ ?_⟩
  have h := hbound C₀ F f hF hf hdom w₁ hw₁
  have hv₁ : ∀ x, multilinearWeight p w₁ x = 1 := fun x ↦ by
    simp [multilinearWeight_apply, w₁]
  simp_rw [hv₁, w₁, mul_one] at h
  exact h.trans (mul_le_mul_left (mul_le_mul_right (ENNReal.coe_le_coe.mpr le_self_add) C₀) _)

end FullRange

end MeasureTheory

end
