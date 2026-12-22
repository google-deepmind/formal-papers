module

public import PaperLib.Combinatorics.Additive.ZeroSum.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Steinitz Vector-Sum Reordering, Integer Boxes, and Subset Davenport Bounds

Quantitative subset zero-sum theory over finite-dimensional seminormed real vector spaces and
integer lattices $\mathbb{Z}^d$: Shapley--Folkman linear-dependence weight rounding and
Grinberg--Sevast'yanov / Steinitz prefix-sum reordering; symmetric and asymmetric integer boxes and
discrete Euclidean balls in `Fin d → ℤ`; the polynomial Steinitz upper bound
$\mathsf{D}(\llbracket -m, m \rrbracket^d) \le (2(d + 1)m + 1)^d$; exact one-dimensional constants
$\mathsf{D}(\llbracket -1, 1 \rrbracket) = 2$ and $\mathsf{D}(\llbracket -m, m \rrbracket) = 2m - 1$
($m \ge 2$); and `Fin.succAbove` coordinate-projection rank reduction.

## Main declarations

- `PaperLib.exists_mem_Icc_sum_smul_eq_card_Ioo_le`,
  `PaperLib.exists_perm_norm_prefix_sum_le_of_sum_eq_zero`,
  `PaperLib.exists_perm_norm_prefix_sum_sub_le`: Shapley--Folkman rounding and Steinitz reordering.
- `PaperLib.Set.intSymmBox`, `PaperLib.Set.intAsymmBox`, `PaperLib.Set.intEuclideanBall`,
  `PaperLib.Set.ncard_intSymmBox`, `PaperLib.Set.intEuclideanBall_subset_intSymmBox`,
  `PaperLib.Set.intSymmBox_subset_intEuclideanBall_of_le`: integer boxes and discrete Euclidean
  balls in `Fin d → ℤ`.
- `PaperLib.subsetDavenportConst_intSymmBox_le`,
  `PaperLib.subsetDavenportConst_intEuclideanBall_le`,
  `PaperLib.subsetDavenportConst_Icc_neg_one_one`,
  `PaperLib.subsetDavenportConst_intSymmBox_one_one`,
  `PaperLib.subsetDavenportConst_Icc_neg_self`,
  `PaperLib.subsetDavenportConst_intSymmBox_one`: polynomial box bounds and exact one-dimensional
  Davenport constants.
- `PaperLib.isMinimalZeroSumSeq_succAbove_of_orthogonal`,
  `PaperLib.le_subsetDavenportConst_of_orthogonal_intSymmBox`,
  `PaperLib.le_subsetDavenportConst_of_orthogonal_intEuclideanBall`,
  `PaperLib.le_subsetDavenportConst_intSymmBox_of_finrank_span_le`,
  `PaperLib.le_subsetDavenportConst_intEuclideanBall_of_finrank_span_le`: coordinate-projection rank
  reduction.
-/

public section

namespace PaperLib

section ShapleyFolkmanRounding

private lemma shapley_folkman_step {ι W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] {s : Finset ι} (u : ι → W) {w : ι → ℝ}
    (hw : ∀ i ∈ s, w i ∈ Set.Icc 0 1)
    (hgt : Module.finrank ℝ W < (s.filter (fun i ↦ 0 < w i ∧ w i < 1)).card) :
    ∃ w₁ : ι → ℝ, (∀ i ∈ s, w₁ i ∈ Set.Icc 0 1) ∧
      ∑ i ∈ s, w₁ i • u i = ∑ i ∈ s, w i • u i ∧
      (s.filter (fun i ↦ 0 < w₁ i ∧ w₁ i < 1)).card <
        (s.filter (fun i ↦ 0 < w i ∧ w i < 1)).card := by
  classical
  let F : Finset ι := s.filter (fun i ↦ 0 < w i ∧ w i < 1)
  have hdep : ¬LinearIndepOn ℝ u (F : Set ι) := fun hind ↦
    not_le_of_gt hgt (by simpa using hind.fintype_card_le_finrank)
  obtain ⟨f, hf_sum, j₀, hj₀F, hfj₀⟩ := not_linearIndepOn_finset_iff.mp hdep
  let δ : ι → ℝ := fun i ↦ if i ∈ F then f i else 0
  have hδ_sum : ∑ i ∈ s, δ i • u i = 0 := by
    have hsub : F ⊆ s := Finset.filter_subset _ s
    rw [← Finset.sum_subset hsub (fun i _ hiF ↦ by simp [δ, hiF])]
    simpa [δ] using hf_sum
  let S : Finset ι := F.filter (fun i ↦ δ i ≠ 0)
  have hj₀S : j₀ ∈ S := Finset.mem_filter.mpr ⟨hj₀F, by simp [δ, hj₀F, hfj₀]⟩
  let step : ι → ℝ := fun i ↦ if 0 < δ i then (1 - w i) / δ i else -w i / δ i
  have hstep_pos : ∀ i ∈ S, 0 < step i := fun i hiS ↦ by
    obtain ⟨hiF, hδi⟩ := Finset.mem_filter.mp hiS
    obtain ⟨_, hwi0, hwi1⟩ := Finset.mem_filter.mp hiF
    dsimp only [step]; split_ifs with hpos
    · exact div_pos (sub_pos.mpr hwi1) hpos
    · exact div_pos_of_neg_of_neg (neg_neg_of_pos hwi0) (lt_of_le_of_ne (not_lt.mp hpos) hδi)
  obtain ⟨i₀, hi₀S, hmin⟩ := S.exists_min_image step ⟨j₀, hj₀S⟩
  let t : ℝ := step i₀
  have ht_pos : 0 < t := hstep_pos i₀ hi₀S
  let w₁ : ι → ℝ := fun i ↦ w i + t * δ i
  have hw₁_out : ∀ i, i ∉ S → w₁ i = w i := fun i hiS ↦ by
    have hδ0 : δ i = 0 := by
      by_cases hiF : i ∈ F
      · exact not_not.mp fun hne ↦ hiS (Finset.mem_filter.mpr ⟨hiF, hne⟩)
      · simp [δ, hiF]
    simp [w₁, hδ0]
  have hw₁_Icc : ∀ i ∈ s, w₁ i ∈ Set.Icc 0 1 := fun i his ↦ by
    by_cases hiS : i ∈ S
    · obtain ⟨hiF, hδi⟩ := Finset.mem_filter.mp hiS
      obtain ⟨_, hwi0, hwi1⟩ := Finset.mem_filter.mp hiF
      have htle : t ≤ step i := hmin i hiS
      dsimp only [w₁, Set.mem_Icc]
      by_cases hpos : 0 < δ i
      · have hmul_le : t * δ i ≤ 1 - w i := (mul_le_mul_of_nonneg_right htle hpos.le).trans_eq
          (by simp only [step, hpos, ↓reduceIte]; exact div_mul_cancel₀ _ hpos.ne')
        exact ⟨by linarith [mul_nonneg ht_pos.le hpos.le], by linarith⟩
      · have hneg : δ i < 0 := lt_of_le_of_ne (not_lt.mp hpos) hδi
        have hstep_eq : step i * δ i = -w i := by
          simp only [step, hpos, ↓reduceIte]; exact div_mul_cancel₀ _ hneg.ne
        exact ⟨by linarith [mul_le_mul_of_nonpos_right htle hneg.le],
          by linarith [mul_nonpos_of_nonneg_of_nonpos ht_pos.le hneg.le]⟩
    · rw [hw₁_out i hiS]; exact hw i his
  have hw₁_sum : ∑ i ∈ s, w₁ i • u i = ∑ i ∈ s, w i • u i := by
    simp only [w₁, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hδ_sum,
      smul_zero, add_zero]
  have hw₁_i₀_bdry : ¬(0 < w₁ i₀ ∧ w₁ i₀ < 1) := by
    obtain ⟨_, hδi₀⟩ := Finset.mem_filter.mp hi₀S; dsimp only [w₁, t, step]; split_ifs with hpos
    · rw [div_mul_cancel₀ _ hpos.ne']; simp
    · rw [div_mul_cancel₀ _ (lt_of_le_of_ne (not_lt.mp hpos) hδi₀).ne]; simp
  have hsub_erase : s.filter (fun i ↦ 0 < w₁ i ∧ w₁ i < 1) ⊆ F.erase i₀ := fun i hi ↦ by
    obtain ⟨his, h01⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_erase.mpr ⟨fun heq ↦ hw₁_i₀_bdry (heq ▸ h01), ?_⟩
    by_contra hiF
    rw [hw₁_out i (fun hS ↦ hiF (Finset.mem_filter.mp hS).1)] at h01
    exact hiF (Finset.mem_filter.mpr ⟨his, h01⟩)
  exact ⟨w₁, hw₁_Icc, hw₁_sum, (Finset.card_le_card hsub_erase).trans_lt
    (Finset.card_erase_lt_of_mem (Finset.mem_filter.mp hi₀S).1)⟩

/-- **Shapley--Folkman linear-dependence weight rounding**: for any finite index set `s : Finset ι`,
vectors `u : ι → W` in a finite-dimensional real vector space `W`, and weights `w : ι → ℝ` taking
values in `[0, 1]` on `s`, there exist weights `w' : ι → ℝ` in `[0, 1]` on `s` preserving
`∑ i ∈ s, w' i • u i = ∑ i ∈ s, w i • u i` with at most `Module.finrank ℝ W` strictly fractional
coordinates on `s`. -/
theorem exists_mem_Icc_sum_smul_eq_card_Ioo_le {ι W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] {s : Finset ι} (u : ι → W) {w : ι → ℝ}
    (hw : ∀ i ∈ s, w i ∈ Set.Icc 0 1) :
    ∃ w' : ι → ℝ, (∀ i ∈ s, w' i ∈ Set.Icc 0 1) ∧
      ∑ i ∈ s, w' i • u i = ∑ i ∈ s, w i • u i ∧
      (s.filter (fun i ↦ 0 < w' i ∧ w' i < 1)).card ≤ Module.finrank ℝ W := by
  suffices ∀ m : ℕ, ∀ w : ι → ℝ, (∀ i ∈ s, w i ∈ Set.Icc 0 1) →
      (s.filter (fun i ↦ 0 < w i ∧ w i < 1)).card = m →
      ∃ w' : ι → ℝ, (∀ i ∈ s, w' i ∈ Set.Icc 0 1) ∧
        ∑ i ∈ s, w' i • u i = ∑ i ∈ s, w i • u i ∧
        (s.filter (fun i ↦ 0 < w' i ∧ w' i < 1)).card ≤ Module.finrank ℝ W from
    this _ w hw rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro w hw hm
    by_cases hle : m ≤ Module.finrank ℝ W
    · exact ⟨w, hw, rfl, hm ▸ hle⟩
    · obtain ⟨w₁, hw₁, hsum₁, hlt₁⟩ := shapley_folkman_step u hw (hm ▸ not_le.mp hle)
      obtain ⟨w', hw', hsum', hcard'⟩ := ih _ (hm ▸ hlt₁) w₁ hw₁ rfl
      exact ⟨w', hw', hsum'.trans hsum₁, hcard'⟩

end ShapleyFolkmanRounding

section SteinitzReordering

private lemma card_filter_val_lt {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter (fun j : Fin n ↦ j.val < k)).card = k := by
  have hmap : (Finset.univ : Finset (Fin k)).map (Fin.castLEEmb hk) =
      Finset.univ.filter (fun j : Fin n ↦ j.val < k) := by
    ext j
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Fin.castLEEmb_apply, Finset.mem_filter]
    exact ⟨by rintro ⟨i, rfl⟩; exact i.isLt, fun hj ↦ ⟨⟨j.val, hj⟩, rfl⟩⟩
  rw [← hmap, Finset.card_map, Finset.card_fin]

private lemma exists_perm_of_nested_finsets {n : ℕ} {I : ℕ → Finset (Fin n)}
    (hcard : ∀ k ≤ n, (I k).card = k) (hsub : ∀ k < n, I k ⊆ I (k + 1)) :
    ∃ π : Equiv.Perm (Fin n), ∀ k ≤ n,
      (Finset.univ.filter (fun j : Fin n ↦ j.val < k)).map π.toEmbedding = I k := by
  have hmono : ∀ {a b : ℕ}, a ≤ b → b ≤ n → I a ⊆ I b := by
    intro a b hab hbn
    induction b with
    | zero => obtain rfl : a = 0 := Nat.le_zero.mp hab; exact Finset.Subset.refl _
    | succ b ih =>
      rcases hab.eq_or_lt with rfl | hlt
      · exact Finset.Subset.refl _
      · exact (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hbn)).trans (hsub b hbn)
  have hex : ∀ j : Fin n, ∃ x ∈ I (j.val + 1), x ∉ I j.val := fun j ↦ by
    refine Finset.not_subset.mp fun hle ↦ ?_
    have hc := Finset.card_le_card hle
    rw [hcard (j.val + 1) j.isLt, hcard j.val j.isLt.le] at hc; omega
  choose f hf_mem hf_nmem using hex
  have hf_inj : Function.Injective f := fun j₁ j₂ hfj ↦ by
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · exact (hf_nmem j₂ (hfj ▸ hmono (Nat.succ_le_of_lt hlt) j₂.isLt.le (hf_mem j₁))).elim
    · rfl
    · exact (hf_nmem j₁ (hfj.symm ▸ hmono (Nat.succ_le_of_lt hgt) j₁.isLt.le (hf_mem j₂))).elim
  let π : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨π, fun k hk ↦ Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_⟩
  · rcases Finset.mem_map.mp hx with ⟨j, hj, rfl⟩
    exact hmono (Nat.succ_le_of_lt (Finset.mem_filter.mp hj).2) hk (hf_mem j)
  · rw [Finset.card_map, card_filter_val_lt hk, hcard k hk]

private def IsSteinitzDownStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (v : Fin n → E) (cur p : Finset (Fin n) × (Fin n → ℝ)) : Prop :=
  p.1 ⊆ cur.1 ∧ p.1.card = cur.1.card - 1 ∧ (∀ i ∈ p.1, p.2 i ∈ Set.Icc 0 1) ∧
    ∑ i ∈ p.1, p.2 i • v i = 0 ∧
    ∑ i ∈ p.1, p.2 i = ((cur.1.card - 1 : ℕ) : ℝ) - (Module.finrank ℝ E + 1 : ℝ)

private lemma downward_step_zero_sum {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {n k : ℕ} (v : Fin n → E)
    (hk : Module.finrank ℝ E + 1 < k) {I : Finset (Fin n)} (hIcard : I.card = k)
    {w : Fin n → ℝ} (hw : ∀ i ∈ I, w i ∈ Set.Icc 0 1) (hw_vec : ∑ i ∈ I, w i • v i = 0)
    (hw_sum : ∑ i ∈ I, w i = (k : ℝ) - (Module.finrank ℝ E + 1 : ℝ)) :
    ∃ p, IsSteinitzDownStep v (I, w) p := by
  let D : ℕ := Module.finrank ℝ E + 1
  have hD_cast : (D : ℝ) = (Module.finrank ℝ E + 1 : ℝ) := by simp [D]
  have hkD_ge1 : (1 : ℝ) ≤ (k : ℝ) - (D : ℝ) := by
    have hcast : ((D + 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    push_cast at hcast; linarith
  have hkD_pos : 0 < (k : ℝ) - (D : ℝ) := by linarith
  let c : ℝ := ((k : ℝ) - 1 - (D : ℝ)) / ((k : ℝ) - (D : ℝ))
  have hc0 : 0 ≤ c := div_nonneg (by linarith) hkD_pos.le
  have hc1 : c ≤ 1 := (div_le_one hkD_pos).mpr (by linarith)
  have hw_scaled : ∀ i ∈ I, c * w i ∈ Set.Icc 0 1 := fun i hi ↦
    ⟨mul_nonneg hc0 (hw i hi).1, by linarith [mul_le_mul hc1 (hw i hi).2 (hw i hi).1 zero_le_one]⟩
  obtain ⟨w', hw', hprod, hcard'⟩ :=
    exists_mem_Icc_sum_smul_eq_card_Ioo_le (W := E × ℝ) (fun i ↦ (v i, (1 : ℝ))) hw_scaled
  rw [Module.finrank_prod, Module.finrank_self] at hcard'
  have hvec_zero : ∑ i ∈ I, w' i • v i = 0 := by
    have hfst : ∑ i ∈ I, w' i • v i = ∑ i ∈ I, (c * w i) • v i := by
      simpa [Prod.fst_sum] using congrArg Prod.fst hprod
    rw [hfst]; simp only [mul_smul, ← Finset.smul_sum, hw_vec, smul_zero]
  have hsum_val : ∑ i ∈ I, w' i = (k : ℝ) - 1 - (D : ℝ) := by
    have hsnd : ∑ i ∈ I, w' i = ∑ i ∈ I, c * w i := by
      simpa [Prod.snd_sum] using congrArg Prod.snd hprod
    rw [hsnd, ← Finset.mul_sum, hw_sum, ← hD_cast]; exact div_mul_cancel₀ _ hkD_pos.ne'
  have hex_zero : ∃ i₀ ∈ I, w' i₀ = 0 := by
    by_contra! hne
    let F : Finset (Fin n) := I.filter (fun i ↦ 0 < w' i ∧ w' i < 1)
    have hones : ∀ i ∈ I \ F, w' i = 1 := fun i hi ↦ by
      obtain ⟨hiI, hiF⟩ := Finset.mem_sdiff.mp hi; obtain ⟨h0, h1⟩ := hw' i hiI
      have hpos : 0 < w' i := lt_of_le_of_ne h0 (hne i hiI).symm
      have hge1 : 1 ≤ w' i := not_lt.mp fun hlt1 ↦ hiF (Finset.mem_filter.mpr ⟨hiI, hpos, hlt1⟩)
      linarith
    have hsdiff_le : ((I \ F).card : ℝ) ≤ (k : ℝ) - 1 - (D : ℝ) := by
      have hsum_ones : ∑ i ∈ I \ F, w' i = ((I \ F).card : ℝ) := by
        rw [Finset.sum_congr rfl hones, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [← hsum_ones, ← hsum_val]
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun i hi _ ↦ (hw' i hi).1
    have hcard_add : (I \ F).card + F.card = k := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ I), hIcard]
    have hF_le : F.card ≤ D := hcard'
    have hcast : (k : ℝ) ≤ (((I \ F).card + D : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    push_cast at hcast; linarith
  obtain ⟨i₀, hi₀I, hw'i₀⟩ := hex_zero
  refine ⟨(I.erase i₀, w'), Finset.erase_subset i₀ I, ?_,
    fun i hi ↦ hw' i (Finset.mem_of_mem_erase hi), ?_, ?_⟩
  · dsimp only; rw [Finset.card_erase_of_mem hi₀I]
  · dsimp only; rw [Finset.sum_erase_eq_sub hi₀I, hvec_zero, hw'i₀, zero_smul, sub_zero]
  · have hk1 : 1 ≤ k := by omega
    dsimp only; rw [Finset.sum_erase_eq_sub hi₀I, hsum_val, hw'i₀, sub_zero, hIcard,
      Nat.cast_sub hk1, Nat.cast_one, hD_cast]

private noncomputable def steinitzDownChain {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (v : Fin n → E) : ℕ → Finset (Fin n) × (Fin n → ℝ)
  | 0 => (Finset.univ, fun _ ↦ ((n : ℝ) - (Module.finrank ℝ E + 1 : ℝ)) / (n : ℝ))
  | t + 1 =>
    let cur := steinitzDownChain v t
    have : Decidable (∃ p, IsSteinitzDownStep v cur p) := Classical.propDecidable _
    if h : ∃ p, IsSteinitzDownStep v cur p then Classical.choose h else cur

/-- **Grinberg--Sevast'yanov / Steinitz zero-sum vector reordering**: for any finite family
`v : Fin n → E` in a finite-dimensional seminormed real vector space `E` with `∑ i, v i = 0` and
`∀ i, ‖v i‖ ≤ M` (`0 ≤ M`), there exists a permutation `π : Equiv.Perm (Fin n)` such that every
prefix sum has norm at most `(Module.finrank ℝ E + 1) * M`. -/
theorem exists_perm_norm_prefix_sum_le_of_sum_eq_zero {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ} {v : Fin n → E} {M : ℝ} (hM : 0 ≤ M)
    (hsum : ∑ i, v i = 0) (hnorm : ∀ i, ‖v i‖ ≤ M) :
    ∃ π : Equiv.Perm (Fin n), ∀ k ≤ n,
      ‖∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k), v (π j)‖ ≤
        (Module.finrank ℝ E + 1 : ℝ) * M := by
  let D : ℕ := Module.finrank ℝ E + 1
  have hD_cast : (D : ℝ) = (Module.finrank ℝ E + 1 : ℝ) := by simp [D]
  by_cases hnD : n ≤ D
  · refine ⟨Equiv.refl (Fin n), fun k hk ↦ ?_⟩
    let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ j.val < k)
    calc
      ‖∑ j ∈ S, v j‖ ≤ ∑ j ∈ S, ‖v j‖ := norm_sum_le S v
      _ ≤ ∑ _ ∈ S, M := Finset.sum_le_sum fun j _ ↦ hnorm j
      _ = (k : ℝ) * M := by rw [Finset.sum_const, card_filter_val_lt hk, nsmul_eq_mul]
      _ ≤ (D : ℝ) * M := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hk.trans hnD)) hM
      _ = (Module.finrank ℝ E + 1 : ℝ) * M := by rw [hD_cast]
  · push Not at hnD
    let st := steinitzDownChain v
    have hst_sub : ∀ t, (st (t + 1)).1 ⊆ (st t).1 := fun t ↦ by
      dsimp only [st, steinitzDownChain]; split_ifs with h
      · exact (Classical.choose_spec h).1
      · exact Finset.Subset.refl _
    have hst_inv : ∀ t ≤ n - D,
        (st t).1.card = n - t ∧ (∀ i ∈ (st t).1, (st t).2 i ∈ Set.Icc 0 1) ∧
          ∑ i ∈ (st t).1, (st t).2 i • v i = 0 ∧
          ∑ i ∈ (st t).1, (st t).2 i = ((n - t : ℕ) : ℝ) - (D : ℝ) := by
      intro t ht
      induction t with
      | zero =>
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        dsimp only [st, steinitzDownChain]; rw [← hD_cast, Nat.sub_zero]
        refine ⟨by simp, fun _ _ ↦ ⟨div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hnD.le))
          hn_pos.le, (div_le_one hn_pos).mpr (by linarith [Nat.cast_nonneg D (α := ℝ)])⟩, ?_, ?_⟩
        · rw [← Finset.smul_sum, hsum, smul_zero]
        · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact mul_div_cancel₀ _ hn_pos.ne'
      | succ t ih =>
        obtain ⟨hcard_t, hw_t, hvec_t, hsum_t⟩ := ih (Nat.le_of_succ_le ht)
        have hex : ∃ p, IsSteinitzDownStep v (steinitzDownChain v t) p :=
          downward_step_zero_sum v (k := n - t) (by omega) hcard_t hw_t hvec_t
            (by rw [← hD_cast]; exact hsum_t)
        have hsub_idx : (steinitzDownChain v t).1.card - 1 = n - (t + 1) := by
          change (st t).1.card - 1 = _; rw [hcard_t, Nat.sub_sub]
        dsimp only [st, steinitzDownChain]; split_ifs
        have hspec := Classical.choose_spec hex
        exact ⟨hspec.2.1.trans hsub_idx, hspec.2.2.1, hspec.2.2.2.1,
          by simpa only [hsub_idx, hD_cast] using hspec.2.2.2.2⟩
    have hID_card : Fintype.card ↥(st (n - D)).1 = D := by
      rw [Fintype.card_coe, (hst_inv (n - D) le_rfl).1, Nat.sub_sub_self hnD.le]
    let eD : Fin D ≃ ↥(st (n - D)).1 := (Fintype.equivFinOfCardEq hID_card).symm
    let embD : Fin D ↪ Fin n := ⟨fun r ↦ (eD r).val, Subtype.val_injective.comp eD.injective⟩
    let I_full : ℕ → Finset (Fin n) := fun k ↦
      if k < D then (Finset.univ.filter (fun r : Fin D ↦ r.val < k)).map embD else (st (n - k)).1
    have hfull_card : ∀ k ≤ n, (I_full k).card = k := fun k hkn ↦ by
      dsimp only [I_full]; split_ifs with hkD
      · rw [Finset.card_map, card_filter_val_lt hkD.le]
      · rw [(hst_inv (n - k) (by omega)).1, Nat.sub_sub_self hkn]
    have hfull_sub : ∀ k < n, I_full k ⊆ I_full (k + 1) := fun k hkn ↦ by
      dsimp only [I_full]
      by_cases hk1 : k + 1 < D
      · have hkD : k < D := by omega
        simp only [hkD, hk1, ↓reduceIte]
        refine Finset.map_subset_map.mpr fun r hr ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; omega
      · by_cases hkD : k < D
        · have hDk : k + 1 = D := by omega
          simp only [hkD, hk1, ↓reduceIte]; rw [hDk]
          rintro x hx; rcases Finset.mem_map.mp hx with ⟨r, _, rfl⟩; exact (eD r).property
        · simp only [hkD, hk1, ↓reduceIte]
          have hstep : n - k = (n - (k + 1)) + 1 := by omega
          rw [hstep]; exact hst_sub (n - (k + 1))
    obtain ⟨π, hπ⟩ := exists_perm_of_nested_finsets hfull_card hfull_sub
    refine ⟨π, fun k hkn ↦ ?_⟩
    have hsum_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k), v (π j) =
        ∑ i ∈ I_full k, v i := by rw [← hπ k hkn, Finset.sum_map]; rfl
    rw [hsum_eq, ← hD_cast]; dsimp only [I_full]; split_ifs with hkD
    · let S_low := (Finset.univ.filter (fun r : Fin D ↦ r.val < k)).map embD
      have hcard_low : (∑ _ ∈ S_low, M) = (k : ℝ) * M := by
        rw [Finset.sum_const, Finset.card_map, card_filter_val_lt hkD.le, nsmul_eq_mul]
      exact (norm_sum_le S_low v).trans (((Finset.sum_le_sum fun i _ ↦ hnorm i).trans_eq
        hcard_low).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkD.le) hM))
    · obtain ⟨hck, hwk, hvk, hsk⟩ := hst_inv (n - k) (by omega)
      have hnk : n - (n - k) = k := Nat.sub_sub_self hkn
      have hrewrite : ∑ i ∈ (st (n - k)).1, v i =
          ∑ i ∈ (st (n - k)).1, (1 - (st (n - k)).2 i) • v i := by
        simp only [sub_smul, one_smul, Finset.sum_sub_distrib, hvk, sub_zero]
      have h1w_sum : ∑ i ∈ (st (n - k)).1, (1 - (st (n - k)).2 i) = (D : ℝ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, hck, hnk, nsmul_eq_mul, mul_one, hsk, hnk]
        ring
      rw [hrewrite]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i hi ↦ ?_).trans_eq
        (by rw [← Finset.sum_mul, h1w_sum]))
      have hnn : 0 ≤ 1 - (st (n - k)).2 i := sub_nonneg.mpr (hwk i hi).2
      have hle := norm_smul_le (1 - (st (n - k)).2 i) (v i)
      rw [Real.norm_of_nonneg hnn] at hle
      exact hle.trans (mul_le_mul_of_nonneg_left (hnorm i) hnn)

/-- **Grinberg--Sevast'yanov / Steinitz centered prefix-sum reordering**: for any `v : Fin n → E`
with `∀ i, ‖v i‖ ≤ M` (`0 ≤ M`), there exists a permutation `π : Equiv.Perm (Fin n)` such that for
every `k ≤ n`, `‖(∑_{j < k} v (π j)) - (k / n) • ∑ i, v i‖ ≤ 2 * (Module.finrank ℝ E + 1) * M`. -/
theorem exists_perm_norm_prefix_sum_sub_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ} {v : Fin n → E} {M : ℝ} (hM : 0 ≤ M)
    (hnorm : ∀ i, ‖v i‖ ≤ M) :
    ∃ π : Equiv.Perm (Fin n), ∀ k ≤ n,
      ‖(∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k), v (π j)) -
          ((k : ℝ) / (n : ℝ)) • ∑ i, v i‖ ≤
        2 * (Module.finrank ℝ E + 1 : ℝ) * M := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · refine ⟨Equiv.refl (Fin 0), fun k hk ↦ ?_⟩
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    simp only [Nat.cast_zero, div_zero, zero_smul, Finset.univ_eq_empty, Finset.filter_empty,
      Finset.sum_empty, sub_zero, norm_zero]
    positivity
  · have hn_pos_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    let s : E := ∑ r, v r
    let v' : Fin n → E := fun i ↦ v i - (1 / (n : ℝ)) • s
    have hv'_sum : ∑ i, v' i = 0 := by
      dsimp only [v']
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_one_div_cancel hn_pos_real.ne', one_smul]
      exact sub_self s
    have hv'_norm : ∀ i, ‖v' i‖ ≤ 2 * M := fun i ↦ by
      have hs_norm : ‖s‖ ≤ (n : ℝ) * M :=
        (norm_sum_le _ _).trans ((Finset.sum_le_sum fun r _ ↦ hnorm r).trans_eq
          (by simp [nsmul_eq_mul]))
      have h1n_nn : 0 ≤ 1 / (n : ℝ) := one_div_nonneg.mpr hn_pos_real.le
      have hsm := norm_smul_le (1 / (n : ℝ)) s
      rw [Real.norm_of_nonneg h1n_nn] at hsm
      calc
        ‖v' i‖ ≤ ‖v i‖ + ‖(1 / (n : ℝ)) • s‖ := norm_sub_le _ _
        _ ≤ M + (1 / (n : ℝ)) * ((n : ℝ) * M) :=
          add_le_add (hnorm i) (hsm.trans (mul_le_mul_of_nonneg_left hs_norm h1n_nn))
        _ = 2 * M := by rw [← mul_assoc, one_div_mul_cancel hn_pos_real.ne']; ring
    obtain ⟨π, hπ⟩ := exists_perm_norm_prefix_sum_le_of_sum_eq_zero (by linarith) hv'_sum hv'_norm
    refine ⟨π, fun k hk ↦ ?_⟩
    let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ j.val < k)
    have hS_eq : ∑ j ∈ S, v' (π j) = (∑ j ∈ S, v (π j)) - ((k : ℝ) / (n : ℝ)) • s := by
      dsimp only [v']
      rw [Finset.sum_sub_distrib, Finset.sum_const, card_filter_val_lt hk,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_one_div]
    have hbound := hπ k hk
    rw [hS_eq] at hbound
    exact hbound.trans_eq (by ring)

end SteinitzReordering

namespace Set

/-- The $d$-dimensional *symmetric integer box* $\llbracket -m, m \rrbracket^d$ of radius `m`. -/
@[expose] def intSymmBox (d m : ℕ) : _root_.Set (Fin d → ℤ) :=
  {u | ∀ j, u j ∈ _root_.Set.Icc (-(m : ℤ)) (m : ℤ)}

/-- Explicit definition of `PaperLib.Set.intSymmBox`. -/
theorem intSymmBox_def (d m : ℕ) :
    Set.intSymmBox d m = {u | ∀ j, u j ∈ _root_.Set.Icc (-(m : ℤ)) (m : ℤ)} := rfl

@[grind =] theorem mem_intSymmBox_iff {d m : ℕ} {u : Fin d → ℤ} :
    u ∈ Set.intSymmBox d m ↔ ∀ j, u j ∈ _root_.Set.Icc (-(m : ℤ)) (m : ℤ) := Iff.rfl

/-- The $d$-dimensional *asymmetric integer box* $\prod_j \llbracket -m_j, M_j \rrbracket$. -/
@[expose] def intAsymmBox {d : ℕ} (m M : Fin d → ℕ) : _root_.Set (Fin d → ℤ) :=
  {u | ∀ j, u j ∈ _root_.Set.Icc (-(m j : ℤ)) (M j : ℤ)}

/-- Explicit definition of `PaperLib.Set.intAsymmBox`. -/
theorem intAsymmBox_def {d : ℕ} (m M : Fin d → ℕ) :
    Set.intAsymmBox m M = {u | ∀ j, u j ∈ _root_.Set.Icc (-(m j : ℤ)) (M j : ℤ)} := rfl

@[grind =] theorem mem_intAsymmBox_iff {d : ℕ} {m M : Fin d → ℕ} {u : Fin d → ℤ} :
    u ∈ Set.intAsymmBox m M ↔ ∀ j, u j ∈ _root_.Set.Icc (-(m j : ℤ)) (M j : ℤ) := Iff.rfl

/-- The *discrete Euclidean ball* $\{u \in \mathbb{Z}^d \mid \sum_j u_j^2 \le m^2\}$ of radius
`m`. -/
@[expose] def intEuclideanBall (d m : ℕ) : _root_.Set (Fin d → ℤ) :=
  {u | ∑ j, (u j) ^ 2 ≤ (m : ℤ) ^ 2}

/-- Explicit definition of `PaperLib.Set.intEuclideanBall`. -/
theorem intEuclideanBall_def (d m : ℕ) :
    Set.intEuclideanBall d m = {u | ∑ j, (u j) ^ 2 ≤ (m : ℤ) ^ 2} := rfl

@[simp, grind =] theorem mem_intEuclideanBall_iff {d m : ℕ} {u : Fin d → ℤ} :
    u ∈ Set.intEuclideanBall d m ↔ ∑ j, (u j) ^ 2 ≤ (m : ℤ) ^ 2 := Iff.rfl

/-- The origin `0` belongs to `PaperLib.Set.intSymmBox d m`. -/
theorem zero_mem_intSymmBox (d m : ℕ) : (0 : Fin d → ℤ) ∈ Set.intSymmBox d m :=
  fun _ ↦ ⟨neg_nonpos.mpr (Nat.cast_nonneg m), Nat.cast_nonneg m⟩

/-- The origin `0` belongs to `PaperLib.Set.intAsymmBox m M`. -/
theorem zero_mem_intAsymmBox {d : ℕ} (m M : Fin d → ℕ) : (0 : Fin d → ℤ) ∈ Set.intAsymmBox m M :=
  fun j ↦ ⟨neg_nonpos.mpr (Nat.cast_nonneg (m j)), Nat.cast_nonneg (M j)⟩

/-- The origin `0` belongs to `PaperLib.Set.intEuclideanBall d m`. -/
theorem zero_mem_intEuclideanBall (d m : ℕ) : (0 : Fin d → ℤ) ∈ Set.intEuclideanBall d m := by
  simp only [mem_intEuclideanBall_iff, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, Finset.sum_const_zero]
  exact sq_nonneg (m : ℤ)

/-- `PaperLib.Set.intSymmBox d m` coincides with `PaperLib.Set.intAsymmBox` for constant bound
tuples `m`. -/
theorem intSymmBox_eq_intAsymmBox (d m : ℕ) :
    Set.intSymmBox d m = Set.intAsymmBox (fun _ ↦ m) (fun _ ↦ m) := rfl

/-- Every point of `PaperLib.Set.intEuclideanBall d m` belongs to
`PaperLib.Set.intSymmBox d m`. -/
theorem intEuclideanBall_subset_intSymmBox (d m : ℕ) :
    Set.intEuclideanBall d m ⊆ Set.intSymmBox d m := fun u hu j ↦
  abs_le.mp ((sq_le_sq.mp ((Finset.single_le_sum (fun r _ ↦ sq_nonneg (u r))
    (Finset.mem_univ j)).trans hu)).trans_eq (abs_of_nonneg (Nat.cast_nonneg m)))

/-- Whenever `d * m ^ 2 ≤ R ^ 2`,
`PaperLib.Set.intSymmBox d m ⊆ PaperLib.Set.intEuclideanBall d R`. -/
theorem intSymmBox_subset_intEuclideanBall_of_le {d m R : ℕ} (hR : d * m ^ 2 ≤ R ^ 2) :
    Set.intSymmBox d m ⊆ Set.intEuclideanBall d R := fun u hu ↦ by
  have hcoord : ∀ j : Fin d, (u j) ^ 2 ≤ (m : ℤ) ^ 2 := fun j ↦
    (sq_abs (u j)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (hu j)) 2)
  exact (Finset.sum_le_sum fun j _ ↦ hcoord j).trans
    ((by simp : _ = (d : ℤ) * (m : ℤ) ^ 2).trans_le (by exact_mod_cast hR))

private lemma coe_piFinset_Icc_eq_intAsymmBox {d : ℕ} (m M : Fin d → ℕ) :
    ((Fintype.piFinset fun j : Fin d ↦ Finset.Icc (-(m j : ℤ)) (M j : ℤ)) :
      _root_.Set (Fin d → ℤ)) = Set.intAsymmBox m M := by
  ext u; simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc, mem_intAsymmBox_iff,
    _root_.Set.mem_Icc]

/-- Every asymmetric integer box `PaperLib.Set.intAsymmBox m M` is finite. -/
theorem finite_intAsymmBox {d : ℕ} (m M : Fin d → ℕ) : (Set.intAsymmBox m M).Finite := by
  rw [← coe_piFinset_Icc_eq_intAsymmBox m M]; exact Finset.finite_toSet _

/-- Every symmetric integer box `PaperLib.Set.intSymmBox d m` is finite. -/
theorem finite_intSymmBox (d m : ℕ) : (Set.intSymmBox d m).Finite :=
  intSymmBox_eq_intAsymmBox d m ▸ finite_intAsymmBox _ _

/-- Every discrete Euclidean ball `PaperLib.Set.intEuclideanBall d m` is finite. -/
theorem finite_intEuclideanBall (d m : ℕ) : (Set.intEuclideanBall d m).Finite :=
  (finite_intSymmBox d m).subset (intEuclideanBall_subset_intSymmBox d m)

/-- Exact cardinality formula `(PaperLib.Set.intSymmBox d m).ncard = (2 * m + 1) ^ d`. -/
theorem ncard_intSymmBox (d m : ℕ) : (Set.intSymmBox d m).ncard = (2 * m + 1) ^ d := by
  rw [intSymmBox_eq_intAsymmBox, ← coe_piFinset_Icc_eq_intAsymmBox, _root_.Set.ncard_coe_finset,
    Fintype.card_piFinset]
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; congr 1; omega

end Set

section PolynomialBoxBounds

private lemma injective_sum_of_chain_of_isMinimalZeroSumSeq {G : Type*} [AddCommGroup G]
    {ℓ q : ℕ} {b : Fin ℓ → G} (hb : IsMinimalZeroSumSeq b) {C : Fin q → Finset (Fin ℓ)}
    (hsub : ∀ {x y : Fin q}, x < y → C x ⊆ C y)
    (hcard_lt : ∀ {x y : Fin q}, x < y → 0 < (C y).card - (C x).card ∧
      (C y).card - (C x).card < ℓ) :
    Function.Injective (fun x : Fin q ↦ ∑ t ∈ C x, b t) := fun r s hrs ↦ by
  have hlt_false : ∀ {x y : Fin q}, x < y → ∑ t ∈ C x, b t ≠ ∑ t ∈ C y, b t :=
    fun {x y} hxy heq ↦ by
      let J : Finset (Fin ℓ) := C y \ C x
      have hcs : J.card + (C x).card = (C y).card := Finset.card_sdiff_add_card_eq_card (hsub hxy)
      obtain ⟨hpos, hlt_len⟩ := hcard_lt hxy
      have hJcard : J.card = (C y).card - (C x).card := by omega
      have hJsum : ∑ t ∈ J, b t = 0 := by
        have hadd : (∑ t ∈ J, b t) + ∑ t ∈ C x, b t = ∑ t ∈ C y, b t :=
          Finset.sum_sdiff (hsub hxy)
        rw [heq] at hadd; exact add_right_cancel (hadd.trans (zero_add _).symm)
      have huniv : J = Finset.univ :=
        (isMinimalZeroSumSeq_iff_forall_nonempty_sum_eq_zero.mp hb).2 J
          (Finset.card_pos.mp (hJcard ▸ hpos)) hJsum
      have hc := congrArg Finset.card huniv
      rw [hJcard, Finset.card_univ, Fintype.card_fin] at hc; omega
  rcases lt_trichotomy r s with hlt | rfl | hgt
  · exact (hlt_false hlt hrs).elim
  · rfl
  · exact (hlt_false hgt hrs.symm).elim

/-- **Polynomial Steinitz box bound**: for every dimension `d : ℕ` and radius `m : ℕ`,
`PaperLib.subsetDavenportConst (PaperLib.Set.intSymmBox d m) ≤ (2 * (d + 1) * m + 1) ^ d`. -/
theorem subsetDavenportConst_intSymmBox_le (d m : ℕ) :
    subsetDavenportConst (Set.intSymmBox d m) ≤ (2 * (d + 1) * m + 1) ^ d := by
  rw [subsetDavenportConst_def]
  by_cases hne :
      ({ℓ : ℕ | 1 ≤ ℓ ∧ ∃ a : Fin ℓ → Fin d → ℤ,
        Set.range a ⊆ Set.intSymmBox d m ∧ IsMinimalZeroSumSeq a}).Nonempty
  · refine csSup_le hne fun ℓ ⟨_, a, haX, ha⟩ ↦ ?_
    let v : Fin ℓ → Fin d → ℝ := fun i j ↦ (a i j : ℝ)
    have hv_sum : ∑ i, v i = 0 := by
      ext j
      have hj : ∑ i, a i j = 0 := by simpa using congrFun (isZeroSumSeq_iff.mp ha.isZeroSumSeq) j
      simp only [Finset.sum_apply, Pi.zero_apply, v]; exact_mod_cast hj
    have hv_norm : ∀ i, ‖v i‖ ≤ (m : ℝ) := fun i ↦ by
      refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg m)).mpr fun j ↦ ?_
      obtain ⟨h1, h2⟩ := haX ⟨i, rfl⟩ j
      have h1' := Int.cast_le (R := ℝ).mpr h1; have h2' := Int.cast_le (R := ℝ).mpr h2
      push_cast at h1' h2'; rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨h1', h2'⟩
    obtain ⟨π, hπ⟩ :=
      exists_perm_norm_prefix_sum_le_of_sum_eq_zero (Nat.cast_nonneg m) hv_sum hv_norm
    rw [Module.finrank_fin_fun] at hπ
    let C : Fin ℓ → Finset (Fin ℓ) := fun k ↦ Finset.univ.filter (fun r : Fin ℓ ↦ r.val < k.val)
    let p : Fin ℓ → Fin d → ℤ := fun k ↦ ∑ r ∈ C k, (a ∘ π) r
    have hp_mem : Set.range p ⊆ Set.intSymmBox d ((d + 1) * m) := by
      rintro _ ⟨k, rfl⟩ j
      have hk_norm := (norm_le_pi_norm (∑ r ∈ C k, v (π r)) j).trans (hπ k.val k.isLt.le)
      have hcast_eq : (∑ r ∈ C k, v (π r)) j = ((p k j : ℤ) : ℝ) := by simp [p, C, v]
      rw [hcast_eq, Real.norm_eq_abs] at hk_norm
      obtain ⟨h1, h2⟩ := abs_le.mp hk_norm
      have h1' : ((-( ((d + 1) * m : ℕ) : ℤ) : ℤ) : ℝ) ≤ (p k j : ℝ) := by push_cast; linarith
      have h2' : (p k j : ℝ) ≤ ((((d + 1) * m : ℕ) : ℤ) : ℝ) := by push_cast; linarith
      exact ⟨Int.cast_le.mp h1', Int.cast_le.mp h2'⟩
    have hp_inj : Function.Injective p :=
      injective_sum_of_chain_of_isMinimalZeroSumSeq ((Equiv.isMinimalZeroSumSeq_comp_iff π).mpr ha)
        (fun {x y} hxy t ht ↦ by
          simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; exact ht.trans hxy)
        (fun {x y} hxy ↦ by
          have hxy_val : x.val < y.val := hxy
          rw [card_filter_val_lt y.isLt.le, card_filter_val_lt x.isLt.le]; omega)
    have hcard_le := Set.ncard_le_ncard hp_mem (Set.finite_intSymmBox d ((d + 1) * m))
    rw [Set.ncard_range_of_injective hp_inj, Nat.card_fin, Set.ncard_intSymmBox, ← mul_assoc]
      at hcard_le
    exact hcard_le
  · simp [Set.not_nonempty_iff_eq_empty.mp hne]

/-- **Polynomial Steinitz ball bound**: for every dimension `d : ℕ` and radius `m : ℕ`,
`PaperLib.subsetDavenportConst (PaperLib.Set.intEuclideanBall d m) ≤ (2 * (d + 1) * m + 1) ^ d`. -/
theorem subsetDavenportConst_intEuclideanBall_le (d m : ℕ) :
    subsetDavenportConst (Set.intEuclideanBall d m) ≤ (2 * (d + 1) * m + 1) ^ d :=
  (subsetDavenportConst_mono (Set.intEuclideanBall_subset_intSymmBox d m)
    (Set.finite_intSymmBox d m)).trans (subsetDavenportConst_intSymmBox_le d m)

end PolynomialBoxBounds

section OneDimensionalEvaluations

private lemma subsetDavenportConst_intSymmBox_one_eq_Icc (m : ℕ) :
    subsetDavenportConst (Set.intSymmBox 1 m) =
      subsetDavenportConst (Set.Icc (-(m : ℤ)) (m : ℤ)) := by
  let e : (Fin 1 → ℤ) ≃+ ℤ := AddEquiv.piUnique (fun _ : Fin 1 ↦ ℤ)
  have himg : e '' Set.intSymmBox 1 m = Set.Icc (-(m : ℤ)) (m : ℤ) := by
    ext x; exact ⟨by rintro ⟨u, hu, rfl⟩; exact hu 0, fun hx ↦ ⟨fun _ ↦ x, fun _ ↦ hx, rfl⟩⟩
  rw [← himg, AddEquiv.subsetDavenportConst_image e]

/-- In `ℤ`, `PaperLib.subsetDavenportConst (Set.Icc (-1 : ℤ) 1) = 2`. -/
theorem subsetDavenportConst_Icc_neg_one_one :
    subsetDavenportConst (Set.Icc (-1 : ℤ) 1) = 2 := by
  have heq : Set.Icc (-1 : ℤ) 1 = ({-1, 0, 1} : Set ℤ) := by
    ext x; simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]; omega
  rw [heq, subsetDavenportConst_neg_one_zero_one_int]

/-- In `Fin 1 → ℤ`, `PaperLib.subsetDavenportConst (PaperLib.Set.intSymmBox 1 1) = 2`. -/
theorem subsetDavenportConst_intSymmBox_one_one :
    subsetDavenportConst (Set.intSymmBox 1 1) = 2 := by
  rw [subsetDavenportConst_intSymmBox_one_eq_Icc, Nat.cast_one,
    subsetDavenportConst_Icc_neg_one_one]

private noncomputable def prefixChain1D {ℓ : ℕ} (m : ℕ) (a : Fin ℓ → ℤ) (i₀ : Fin ℓ) :
    ℕ → Finset (Fin ℓ)
  | 0 => {i₀}
  | k + 1 =>
    let T := prefixChain1D m a i₀ k
    have : Decidable (∃ j ∉ T, (∑ i ∈ T, a i) + a j ∈ Set.Icc (-((m : ℤ) - 1)) ((m : ℤ) - 1)) :=
      Classical.propDecidable _
    if h : ∃ j ∉ T, (∑ i ∈ T, a i) + a j ∈ Set.Icc (-((m : ℤ) - 1)) ((m : ℤ) - 1)
    then insert (Classical.choose h) T else T

private lemma length_le_two_mul_sub_one_of_no_neg_max {m ℓ : ℕ} (hm : 2 ≤ m) (hℓ3 : 3 ≤ ℓ)
    {a : Fin ℓ → ℤ} (ha : IsMinimalZeroSumSeq a) (hne0 : ∀ i, a i ≠ 0)
    (hbnd : ∀ i, -((m : ℤ) - 1) ≤ a i ∧ a i ≤ (m : ℤ)) : ℓ ≤ 2 * m - 1 := by
  have ha_sum : ∑ i, a i = 0 := isZeroSumSeq_iff.mp ha.isZeroSumSeq
  have hmin : ∀ I : Finset (Fin ℓ), I.Nonempty → ∑ i ∈ I, a i = 0 → I = Finset.univ :=
    (isMinimalZeroSumSeq_iff_forall_nonempty_sum_eq_zero.mp ha).2
  have hex_neg0 : ∃ i₀ : Fin ℓ, a i₀ < 0 := by
    by_contra! hall_nonneg
    have hpos_sum : 0 < ∑ i : Fin ℓ, a i :=
      Finset.sum_pos (fun i _ ↦ lt_of_le_of_ne (hall_nonneg i) (hne0 i).symm)
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    omega
  rcases hex_neg0 with ⟨i₀, hi₀⟩
  let S := prefixChain1D m a i₀
  have hS_sub : ∀ k, S k ⊆ S (k + 1) := fun k ↦ by
    dsimp only [S, prefixChain1D]; split_ifs with h
    · exact Finset.subset_insert _ _
    · exact Finset.Subset.refl _
  have hS_mono : Monotone S := monotone_nat_of_le_succ hS_sub
  have hS_inv : ∀ k ≤ ℓ - 2,
      (S k).card = k + 1 ∧ ∑ i ∈ S k, a i ∈ Set.Icc (-((m : ℤ) - 1)) ((m : ℤ) - 1) := by
    intro k hk
    induction k with
    | zero =>
      dsimp only [S, prefixChain1D]
      rw [Finset.card_singleton, Finset.sum_singleton, Set.mem_Icc]
      exact ⟨rfl, (hbnd i₀).1, by omega⟩
    | succ k ih =>
      obtain ⟨hcard_k, hlo_k, hhi_k⟩ := ih (by omega)
      let pk : ℤ := ∑ i ∈ S k, a i
      have hpk_ne : pk ≠ 0 := fun hp0 ↦ by
        have hc := congrArg Finset.card (hmin (S k) (Finset.card_pos.mp (by omega)) hp0)
        rw [hcard_k, Finset.card_univ, Fintype.card_fin] at hc; omega
      have hcompl_sum : ∑ i ∈ Finset.univ \ S k, a i = -pk := by
        have hadd := Finset.sum_sdiff (Finset.subset_univ (S k)) (f := a)
        change (∑ i ∈ Finset.univ \ S k, a i) + pk = ∑ i, a i at hadd; linarith
      have hex : ∃ j ∉ S k, pk + a j ∈ Set.Icc (-((m : ℤ) - 1)) ((m : ℤ) - 1) := by
        rcases lt_or_gt_of_ne hpk_ne with hneg_p | hpos_p
        · have hex_pos : ∃ j ∈ Finset.univ \ S k, 0 < a j := by
            by_contra! hall_nonpos; have hle0 := Finset.sum_nonpos hall_nonpos; omega
          rcases hex_pos with ⟨j, hj, _⟩; have haj_hi := (hbnd j).2
          exact ⟨j, (Finset.mem_sdiff.mp hj).2, by omega, by omega⟩
        · have hex_neg : ∃ j ∈ Finset.univ \ S k, a j < 0 := by
            by_contra! hall_nonneg; have hge0 := Finset.sum_nonneg hall_nonneg; omega
          rcases hex_neg with ⟨j, hj, _⟩; have haj_lo := (hbnd j).1
          exact ⟨j, (Finset.mem_sdiff.mp hj).2, by omega, by omega⟩
      dsimp only [S, prefixChain1D]; split_ifs with h
      · obtain ⟨hj_nmem, hj_Icc⟩ := Classical.choose_spec h
        change (insert (Classical.choose h) (S k)).card = k + 1 + 1 ∧
          ∑ i ∈ insert (Classical.choose h) (S k), a i ∈ _
        rw [Finset.card_insert_of_notMem hj_nmem, hcard_k, Finset.sum_insert hj_nmem]
        exact ⟨rfl, by simpa only [add_comm] using hj_Icc⟩
      · exact (h hex).elim
  let B : Finset ℤ := (Finset.Icc (-((m : ℤ) - 1)) ((m : ℤ) - 1)).erase 0
  have hB_card : B.card = 2 * m - 2 := by
    have h0_mem : (0 : ℤ) ∈ Finset.Icc (-((m : ℤ) - 1)) ((m : ℤ) - 1) := by simp; omega
    rw [Finset.card_erase_of_mem h0_mem, Int.card_Icc]; omega
  have hp_mem_B : ∀ r : Fin (ℓ - 1), ∑ i ∈ S r.val, a i ∈ B := fun r ↦ by
    obtain ⟨hrc, hlo, hhi⟩ := hS_inv r.val (by omega)
    have hne : ∑ i ∈ S r.val, a i ≠ 0 := fun h0 ↦ by
      have hc := congrArg Finset.card (hmin (S r.val) (Finset.card_pos.mp (by omega)) h0)
      rw [hrc, Finset.card_univ, Fintype.card_fin] at hc; omega
    exact Finset.mem_erase.mpr ⟨hne, Finset.mem_Icc.mpr ⟨hlo, hhi⟩⟩
  have hsum_inj : Function.Injective (fun r : Fin (ℓ - 1) ↦ ∑ i ∈ S r.val, a i) :=
    injective_sum_of_chain_of_isMinimalZeroSumSeq ha
      (fun {x y} hxy ↦ hS_mono (le_of_lt hxy))
      (fun {x y} hxy ↦ by
        have hxy_val : x.val < y.val := hxy
        rw [(hS_inv y.val (by omega)).1, (hS_inv x.val (by omega)).1]; omega)
  let f : Fin (ℓ - 1) → ↥B := fun r ↦ ⟨∑ i ∈ S r.val, a i, hp_mem_B r⟩
  have hle_B := Fintype.card_le_of_injective f fun _ _ h ↦ hsum_inj (congrArg Subtype.val h)
  rw [Fintype.card_fin, Fintype.card_coe, hB_card] at hle_B; omega

/-- **Exact one-dimensional box Davenport constant**: for every `m ≥ 2`,
`PaperLib.subsetDavenportConst (Set.Icc (-(m : ℤ)) (m : ℤ)) = 2 * m - 1`. -/
theorem subsetDavenportConst_Icc_neg_self {m : ℕ} (hm : 2 ≤ m) :
    subsetDavenportConst (Set.Icc (-(m : ℤ)) (m : ℤ)) = 2 * m - 1 := by
  apply le_antisymm
  · rw [subsetDavenportConst_def]
    by_cases hne :
        ({ℓ : ℕ | 1 ≤ ℓ ∧ ∃ a : Fin ℓ → ℤ,
          Set.range a ⊆ Set.Icc (-(m : ℤ)) (m : ℤ) ∧ IsMinimalZeroSumSeq a}).Nonempty
    · refine csSup_le hne fun ℓ ⟨_, a, haX, ha⟩ ↦ ?_
      by_cases hℓ2 : ℓ ≤ 2
      · omega
      · have hℓ3 : 3 ≤ ℓ := by omega
        have hno_opp : ∀ i j, i ≠ j → a i + a j ≠ 0 := fun i j hij h0 ↦ by
          let I : Finset (Fin ℓ) := {i, j}
          have huniv := (isMinimalZeroSumSeq_iff_forall_nonempty_sum_eq_zero.mp ha).2 I
            ⟨i, by simp [I]⟩ (by rw [Finset.sum_pair hij, h0])
          have hc := congrArg Finset.card huniv
          rw [Finset.card_pair hij, Finset.card_univ, Fintype.card_fin] at hc; omega
        by_cases hneg_m : -(m : ℤ) ∈ Set.range a
        · rcases hneg_m with ⟨i₀, hi₀⟩
          let b : Fin ℓ → ℤ := (AddEquiv.neg ℤ) ∘ a
          have hb_min : IsMinimalZeroSumSeq b :=
            (AddEquiv.neg ℤ).isMinimalZeroSumSeq_comp_iff.mpr ha
          refine length_le_two_mul_sub_one_of_no_neg_max hm hℓ3 hb_min
            (hb_min.ne_zero (by omega)) fun i ↦ ?_
          obtain ⟨h1, h2⟩ := haX ⟨i, rfl⟩
          have hbi : b i = -a i := rfl
          have hai_ne_m : a i ≠ (m : ℤ) := fun ham ↦
            hno_opp i i₀ (fun heq ↦ by subst heq; omega) (by omega)
          omega
        · refine length_le_two_mul_sub_one_of_no_neg_max hm hℓ3 ha (ha.ne_zero (by omega))
            fun i ↦ ?_
          obtain ⟨h1, h2⟩ := haX ⟨i, rfl⟩
          have hne_neg : a i ≠ -(m : ℤ) := fun heq ↦ hneg_m ⟨i, heq⟩
          omega
    · simp [Set.not_nonempty_iff_eq_empty.mp hne]
  · let v : Fin 2 → ℤ := ![(m : ℤ), -((m : ℤ) - 1)]
    let r : Fin 2 → ℤ := ![(m : ℤ) - 1, (m : ℤ)]
    have hr_pos : ∀ i : Fin 2, 0 < r i :=
      Fin.forall_fin_two.mpr ⟨by simp [r]; omega, by simp [r]; omega⟩
    have hker : ∀ c : Fin 2 → ℤ, ∑ i, c i • v i = 0 ↔ ∃ t : ℤ, ∀ i, c i = t * r i := fun c ↦ by
      simp only [Fin.sum_univ_two, smul_eq_mul, v, r, Matrix.cons_val_zero, Matrix.cons_val_one]
      refine ⟨fun hsum ↦ ⟨c 1 - c 0, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩, fun ⟨t, ht⟩ ↦ ?_⟩
      · simp only [Matrix.cons_val_zero]; nlinarith
      · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; nlinarith
      · have h0 := ht 0; have h1 := ht 1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1; rw [h0, h1]; ring
    have hmin := isMinimalZeroSumSeq_seqOfMultiplicity_of_pos_intKernel (v := v) hr_pos hker
    have hlen : ∑ i : Fin 2, (r i).natAbs = 2 * m - 1 := by
      simp only [Fin.sum_univ_two, r, Matrix.cons_val_zero, Matrix.cons_val_one]; omega
    have hrange : Set.range (seqOfMultiplicity v (fun i ↦ (r i).natAbs)) ⊆
        Set.Icc (-(m : ℤ)) (m : ℤ) := by
      refine (range_seqOfMultiplicity_subset v _).trans ?_
      rintro _ ⟨i, rfl⟩; revert i; exact Fin.forall_fin_two.mpr ⟨by simp [v], by simp [v]; omega⟩
    exact hlen ▸
      IsMinimalZeroSumSeq.le_subsetDavenportConst (by omega) hrange (Set.finite_Icc _ _) hmin

/-- **Exact one-dimensional `PaperLib.Set.intSymmBox` Davenport constant**: for every `m ≥ 2`,
`PaperLib.subsetDavenportConst (PaperLib.Set.intSymmBox 1 m) = 2 * m - 1`. -/
theorem subsetDavenportConst_intSymmBox_one {m : ℕ} (hm : 2 ≤ m) :
    subsetDavenportConst (Set.intSymmBox 1 m) = 2 * m - 1 := by
  rw [subsetDavenportConst_intSymmBox_one_eq_Icc, subsetDavenportConst_Icc_neg_self hm]

end OneDimensionalEvaluations

section CoordinateProjectionRankReduction

/-- Deleting the `j`-th coordinate along `j.succAbove` preserves inclusion in
`PaperLib.Set.intSymmBox`. -/
theorem range_succAbove_subset_intSymmBox {d m ℓ : ℕ} {a : Fin ℓ → Fin (d + 1) → ℤ}
    (haX : Set.range a ⊆ Set.intSymmBox (d + 1) m) (j : Fin (d + 1)) :
    Set.range (fun i ↦ a i ∘ j.succAbove) ⊆ Set.intSymmBox d m := by
  rintro _ ⟨i, rfl⟩ r; exact haX ⟨i, rfl⟩ (j.succAbove r)

/-- Deleting the `j`-th coordinate along `j.succAbove` preserves inclusion in
`PaperLib.Set.intEuclideanBall`. -/
theorem range_succAbove_subset_intEuclideanBall {d m ℓ : ℕ} {a : Fin ℓ → Fin (d + 1) → ℤ}
    (haX : Set.range a ⊆ Set.intEuclideanBall (d + 1) m) (j : Fin (d + 1)) :
    Set.range (fun i ↦ a i ∘ j.succAbove) ⊆ Set.intEuclideanBall d m := by
  rintro _ ⟨i, rfl⟩
  have hi : ∑ r : Fin (d + 1), (a i r) ^ 2 ≤ (m : ℤ) ^ 2 := haX ⟨i, rfl⟩
  rw [Fin.sum_univ_succAbove _ j] at hi
  have hsq : 0 ≤ (a i j) ^ 2 := sq_nonneg (a i j)
  simpa only [Set.mem_intEuclideanBall_iff, Function.comp_apply] using by linarith

/-- **Coordinate-projection minimality preservation**: if `a : Fin ℓ → Fin (d + 1) → ℤ` is a
minimal zero-sum sequence orthogonal to `n : Fin (d + 1) → ℤ` with `n j ≠ 0`, then deleting the
`j`-th coordinate yields a minimal zero-sum sequence `fun i ↦ a i ∘ j.succAbove` in `Fin d → ℤ`. -/
theorem isMinimalZeroSumSeq_succAbove_of_orthogonal {d ℓ : ℕ} {a : Fin ℓ → Fin (d + 1) → ℤ}
    (ha : IsMinimalZeroSumSeq a) {n : Fin (d + 1) → ℤ} {j : Fin (d + 1)} (hnj : n j ≠ 0)
    (horth : ∀ i, ∑ r, n r * a i r = 0) :
    IsMinimalZeroSumSeq (fun i ↦ a i ∘ j.succAbove) := by
  let φ : (Fin (d + 1) → ℤ) →+ (Fin d → ℤ) :=
    { toFun := fun u ↦ u ∘ j.succAbove, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let H : AddSubgroup (Fin (d + 1) → ℤ) :=
    { carrier := {x | ∑ r, n r * x r = 0}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy ↦ by
        change ∑ r, n r * (x r + y r) = 0
        simp_rw [mul_add]; rw [Finset.sum_add_distrib, hx, hy, add_zero]
      neg_mem' := fun {x} hx ↦ by
        change ∑ r, n r * (-x r) = 0
        simp_rw [mul_neg]; rw [Finset.sum_neg_distrib, hx, neg_zero] }
  have hcl_le : AddSubgroup.closure (Set.range a) ≤ H := by
    rw [AddSubgroup.closure_le]; rintro _ ⟨i, rfl⟩; exact horth i
  have hinj_H : Set.InjOn φ H := fun x hx y hy hxy ↦ by
    have hz_orth : ∑ r, n r * (x - y) r = 0 := H.sub_mem hx hy
    have hφz : φ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    rw [Fin.sum_univ_succAbove _ j] at hz_orth
    have hsucc_zero : ∀ k : Fin d, (x - y) (j.succAbove k) = 0 := fun k ↦ congrFun hφz k
    simp only [hsucc_zero, mul_zero, Finset.sum_const_zero, add_zero] at hz_orth
    have hzj : (x - y) j = 0 := (mul_eq_zero.mp hz_orth).resolve_left hnj
    refine sub_eq_zero.mp (funext fun r ↦ ?_)
    by_cases hrj : r = j
    · subst hrj; exact hzj
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hrj; exact hsucc_zero k
  exact (AddMonoidHom.isMinimalZeroSumSeq_comp_iff_of_injOn_closure φ (Set.Subset.refl _)
    (hinj_H.mono hcl_le)).mpr ha

/-- If a minimal zero-sum sequence `a : Fin ℓ → Fin (d + 1) → ℤ` of positive length in
`PaperLib.Set.intSymmBox (d + 1) m` is orthogonal to a nonzero integer vector `n`, then
`ℓ ≤ PaperLib.subsetDavenportConst (PaperLib.Set.intSymmBox d m)`. -/
theorem le_subsetDavenportConst_of_orthogonal_intSymmBox {d m ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {a : Fin ℓ → Fin (d + 1) → ℤ} (haX : Set.range a ⊆ Set.intSymmBox (d + 1) m)
    (ha : IsMinimalZeroSumSeq a) {n : Fin (d + 1) → ℤ} (hn : n ≠ 0)
    (horth : ∀ i, ∑ r, n r * a i r = 0) :
    ℓ ≤ subsetDavenportConst (Set.intSymmBox d m) := by
  obtain ⟨j, hnj⟩ := Function.ne_iff.mp hn
  exact IsMinimalZeroSumSeq.le_subsetDavenportConst hℓ
    (range_succAbove_subset_intSymmBox haX j) (Set.finite_intSymmBox d m)
    (isMinimalZeroSumSeq_succAbove_of_orthogonal ha hnj horth)

/-- If a minimal zero-sum sequence `a : Fin ℓ → Fin (d + 1) → ℤ` of positive length in
`PaperLib.Set.intEuclideanBall (d + 1) m` is orthogonal to a nonzero integer vector `n`, then
`ℓ ≤ PaperLib.subsetDavenportConst (PaperLib.Set.intEuclideanBall d m)`. -/
theorem le_subsetDavenportConst_of_orthogonal_intEuclideanBall {d m ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {a : Fin ℓ → Fin (d + 1) → ℤ} (haX : Set.range a ⊆ Set.intEuclideanBall (d + 1) m)
    (ha : IsMinimalZeroSumSeq a) {n : Fin (d + 1) → ℤ} (hn : n ≠ 0)
    (horth : ∀ i, ∑ r, n r * a i r = 0) :
    ℓ ≤ subsetDavenportConst (Set.intEuclideanBall d m) := by
  obtain ⟨j, hnj⟩ := Function.ne_iff.mp hn
  exact IsMinimalZeroSumSeq.le_subsetDavenportConst hℓ
    (range_succAbove_subset_intEuclideanBall haX j) (Set.finite_intEuclideanBall d m)
    (isMinimalZeroSumSeq_succAbove_of_orthogonal ha hnj horth)

private lemma exists_ne_zero_orthogonal_of_finrank_span_le {d : ℕ} {S : Set (Fin (d + 1) → ℤ)}
    (hrank : Module.finrank ℚ
      (Submodule.span ℚ ((fun (u : Fin (d + 1) → ℤ) (r : Fin (d + 1)) ↦ (u r : ℚ)) '' S)) ≤ d) :
    ∃ n : Fin (d + 1) → ℤ, n ≠ 0 ∧ ∀ u ∈ S, ∑ r, n r * u r = 0 := by
  let ιℚ : (Fin (d + 1) → ℤ) → (Fin (d + 1) → ℚ) := fun u r ↦ (u r : ℚ)
  let V : Submodule ℚ (Fin (d + 1) → ℚ) := Submodule.span ℚ (ιℚ '' S)
  let T : (Fin (d + 1) → ℚ) →ₗ[ℚ] (V →ₗ[ℚ] ℚ) :=
    { toFun := fun q ↦
        { toFun := fun x ↦ ∑ r, q r * x.val r
          map_add' := fun x y ↦ by
            change ∑ r, q r * (x.val r + y.val r) = (∑ r, q r * x.val r) + ∑ r, q r * y.val r
            simp_rw [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c x ↦ by
            change ∑ r, q r * (c * x.val r) = c * ∑ r, q r * x.val r
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring }
      map_add' := fun q₁ q₂ ↦ by
        ext x; simp_rw [LinearMap.add_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]; rfl
      map_smul' := fun c q ↦ by
        ext x; change ∑ r, (c * q r) * x.val r = c * ∑ r, q r * x.val r
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ mul_assoc c (q r) (x.val r) }
  have hker_pos : 0 < Module.finrank ℚ (LinearMap.ker T) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker T
    rw [Module.finrank_fin_fun] at hrn
    have hrange_le : Module.finrank ℚ (LinearMap.range T) ≤ d :=
      (Submodule.finrank_le (LinearMap.range T)).trans
        ((Module.finrank_linearMap_self (R := ℚ) (S := ℚ) (M := V)).le.trans hrank)
    omega
  have hker_ne_bot : LinearMap.ker T ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hker_pos; omega
  obtain ⟨q, hq_ker, hq_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
  let D : ℕ := ∏ s : Fin (d + 1), (q s).den
  have hD_ne : (D : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.prod_pos fun s _ ↦ (q s).den_pos).ne'
  let n : Fin (d + 1) → ℤ := fun r ↦ (q r).num * ↑(∏ s ∈ Finset.univ.erase r, (q s).den)
  have hn_cast : ∀ r : Fin (d + 1), (n r : ℚ) = (D : ℚ) * q r := fun r ↦ by
    have hprod : (D : ℚ) = ((q r).den : ℚ) * ∏ s ∈ Finset.univ.erase r, ((q s).den : ℚ) := by
      exact_mod_cast
        (Finset.mul_prod_erase Finset.univ (fun s ↦ (q s).den) (Finset.mem_univ r)).symm
    have hden_mul : ((q r).den : ℚ) * q r = ((q r).num : ℚ) := by rw [mul_comm, Rat.mul_den_eq_num]
    dsimp only [n]; push_cast; rw [← hden_mul, hprod]; ring
  have hn_ne : n ≠ 0 := by
    obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hq_ne; simp only [Pi.zero_apply] at hr₀
    refine Function.ne_iff.mpr ⟨r₀, fun h0 ↦ mul_ne_zero hD_ne hr₀ ?_⟩
    simp only [Pi.zero_apply] at h0; rw [← hn_cast r₀, h0, Int.cast_zero]
  refine ⟨n, hn_ne, fun u hu ↦ Int.cast_eq_zero (α := ℚ).mp ?_⟩
  have hq_orth : ∑ r, q r * (u r : ℚ) = 0 := by
    simpa [T, ιℚ] using LinearMap.congr_fun (LinearMap.mem_ker.mp hq_ker)
      ⟨ιℚ u, Submodule.subset_span ⟨u, hu, rfl⟩⟩
  push_cast; simp_rw [hn_cast, mul_assoc, ← Finset.mul_sum, hq_orth, mul_zero]

/-- **Rational-span coordinate-projection rank reduction (box version)**: any minimal zero-sum
sequence `a : Fin ℓ → Fin (d + 1) → ℤ` of positive length in `PaperLib.Set.intSymmBox (d + 1) m`
whose support spans a `ℚ`-subspace of `finrank` at most `d` satisfies
`ℓ ≤ PaperLib.subsetDavenportConst (PaperLib.Set.intSymmBox d m)`. -/
theorem le_subsetDavenportConst_intSymmBox_of_finrank_span_le {d m ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {a : Fin ℓ → Fin (d + 1) → ℤ} (haX : Set.range a ⊆ Set.intSymmBox (d + 1) m)
    (ha : IsMinimalZeroSumSeq a)
    (hrank : Module.finrank ℚ (Submodule.span ℚ
      ((fun (u : Fin (d + 1) → ℤ) (r : Fin (d + 1)) ↦ (u r : ℚ)) '' Set.range a)) ≤ d) :
    ℓ ≤ subsetDavenportConst (Set.intSymmBox d m) := by
  obtain ⟨n, hn, horth⟩ := exists_ne_zero_orthogonal_of_finrank_span_le hrank
  exact le_subsetDavenportConst_of_orthogonal_intSymmBox hℓ haX ha hn fun i ↦ horth (a i) ⟨i, rfl⟩

/-- **Rational-span coordinate-projection rank reduction (ball version)**: any minimal zero-sum
sequence `a : Fin ℓ → Fin (d + 1) → ℤ` of positive length in
`PaperLib.Set.intEuclideanBall (d + 1) m` whose support spans a `ℚ`-subspace of `finrank` at most
`d` satisfies `ℓ ≤ PaperLib.subsetDavenportConst (PaperLib.Set.intEuclideanBall d m)`. -/
theorem le_subsetDavenportConst_intEuclideanBall_of_finrank_span_le {d m ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {a : Fin ℓ → Fin (d + 1) → ℤ} (haX : Set.range a ⊆ Set.intEuclideanBall (d + 1) m)
    (ha : IsMinimalZeroSumSeq a)
    (hrank : Module.finrank ℚ (Submodule.span ℚ
      ((fun (u : Fin (d + 1) → ℤ) (r : Fin (d + 1)) ↦ (u r : ℚ)) '' Set.range a)) ≤ d) :
    ℓ ≤ subsetDavenportConst (Set.intEuclideanBall d m) := by
  obtain ⟨n, hn, horth⟩ := exists_ne_zero_orthogonal_of_finrank_span_le hrank
  exact le_subsetDavenportConst_of_orthogonal_intEuclideanBall hℓ haX ha hn
    fun i ↦ horth (a i) ⟨i, rfl⟩

end CoordinateProjectionRankReduction

end PaperLib
