module

public import PaperLib.Probability.RandomMatrixUniversality.BeyLocalLaw
public import PaperLib.Probability.RandomMatrixUniversality.WignerEnsemble

import PaperLib.Probability.RandomMatrixUniversality.LocalSemicircleLaw
import Mathlib.Analysis.MeanInequalities
import Mathlib.Probability.Independence.Integration

/-!
# Coarse Spectral Radius Bound and Outlier Eigenvalue Elimination

Establishes two (under standard Lean axioms) uniform high-probability spectral norm bounds for
asymptotic generalized
Wigner matrices with uniform entry moments (and `GUE(N)` as a specialization), serving as the
first step from the uniform local semicircle law (`BulkLocalLaw`) to bulk eigenvalue rigidity:

1. **Closed-walk even-moment bound**: For every `k ≥ 1`,
   `E[∑_j λ_j(H)^{2k}] ≤ (k + 1)^{2k} * μ_mom (2k) * N`, proved via closed-walk expansion of
   `Tr(H^{2k})`, edge-multiplicity factorization using upper-triangular independence, a prefix
   vertex-vs-edge induction (`|V| ≤ |E| + 1`), and weighted AM--GM. By Markov's inequality this
   yields `P(∃ j, N^α < |λ_j|) ≤ N^{-D}` for any `α > 0, D > 0`.
2. **Outlier elimination beyond `± 3`**: Using the exterior uniform local semicircle law
   (`exterior_uniform_local_law`) at scale `η = N^{-2/3}` together with the deterministic exterior
   semicircle Stieltjes bound `Im m_sc(z) ≤ z.im / (R - 2)^2` (`|Re z| ≥ R > 2`), no eigenvalue
   lies outside `[-3, 3]` except on an event of probability at most `N^{-D}`.

## Main declarations

* `integral_sum_eigenvalues₀_pow_even_le`: closed-walk even-moment trace bound
  `∫ ∑_j λ_j(H)^{2k} ∂P ≤ (k + 1)^{2k} * μ_mom (2k) * N`.
* `prob_exists_eigenvalue_gt_rpow_le`: uniform coarse spectral radius bound
  `P(∃ j, N^α < |λ_j|) ≤ N^{-D}`.
* `inv_mul_im_le_im_stieltjes_at_eigenvalue`: deterministic Stieltjes lower bound at eigenvalues.
* `prob_exists_eigenvalue_gt_three_le`: uniform outlier elimination
  `P(∃ j, 3 < |λ_j|) ≤ N^{-D}`.
* `prob_exists_eigenvalue_gt_three_le_gue`: `GUE(N)` specialization.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators Matrix NNReal ENNReal

namespace ProbabilityTheory

private lemma exists_nat_rpow_le {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → C ≤ (N : ℝ) ^ δ := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (C ^ (1 / δ))
  refine ⟨max 1 N₀, fun N hN ↦ ?_⟩
  have hle : C ^ (1 / δ) ≤ (N : ℝ) :=
    (lt_of_lt_of_le hN₀ (Nat.cast_le.mpr ((le_max_right _ _).trans hN))).le
  have hpow := Real.rpow_le_rpow (by positivity) hle hδ.le
  rwa [← Real.rpow_mul hC, one_div_mul_cancel hδ.ne', Real.rpow_one] at hpow

/-! ### Section 1: Closed-walk expansion and coarse even-moment bound -/

section CoarseSpectralRadius

private lemma pow_apply_eq_sum_walks {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    ∀ (k : ℕ) (i j : Fin N),
      (A ^ k) i j =
        ∑ w ∈ Finset.univ.filter
            (fun w : Fin (k + 1) → Fin N ↦ w 0 = i ∧ w (Fin.last k) = j),
          ∏ r : Fin k, A (w r.castSucc) (w r.succ)
  | 0, i, j => by
    simp only [pow_zero, Matrix.one_apply, Fin.last_zero, Finset.univ_eq_empty,
      Finset.prod_empty, Finset.sum_const, nsmul_eq_mul, mul_one]
    by_cases hij : i = j
    · subst hij
      have hcard : (Finset.univ.filter (fun w : Fin 1 → Fin N ↦ w 0 = i)).card = 1 := by
        rw [Finset.card_eq_one]
        refine ⟨fun _ ↦ i, ?_⟩
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h ↦ funext fun x ↦ by fin_cases x; exact h, fun h ↦ by rw [h]⟩
      simp [and_self, hcard]
    · have hempty :
          Finset.univ.filter (fun w : Fin 1 → Fin N ↦ w 0 = i ∧ w 0 = j) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro w _ h; exact hij (h.1.symm.trans h.2)
      simp only [hij, ↓reduceIte]
      have hcard :
          (Finset.univ.filter (fun w : Fin 1 → Fin N ↦ w 0 = i ∧ w 0 = j)).card = 0 := by
        rw [hempty]; rfl
      simpa using congrArg (Nat.cast (R := ℂ)) hcard.symm
  | k + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [pow_apply_eq_sum_walks A k i, Finset.sum_mul]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij
      (fun (p : Σ _ : Fin N, Fin (k + 1) → Fin N) _ ↦ Fin.snoc p.2 j)
      (fun p hp ↦ ?_)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
      (fun w hw ↦ ?_)
      (fun p hp ↦ ?_)
    · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
      refine ⟨?_, by simp [Fin.snoc_last]⟩
      have h0 : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := rfl
      rw [h0, Fin.snoc_castSucc]; exact hp.1
    · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp₁ hp₂
      have h2 : p₁.2 = p₂.2 := by
        funext t
        have := congrFun heq t.castSucc
        simpa only [Fin.snoc_castSucc] using this
      have h1 : p₁.1 = p₂.1 := by rw [← hp₁.2, ← hp₂.2, h2]
      exact Sigma.ext h1 (heq_of_eq h2)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine ⟨⟨w (Fin.last k).castSucc, Fin.init w⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
        exact ⟨hw.1, rfl⟩
      · funext t
        refine Fin.lastCases ?_ (fun r ↦ ?_) t
        · simp [Fin.snoc_last, hw.2]
        · simp [Fin.snoc_castSucc, Fin.init]
    · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun r _ ↦ ?_
        have h2 : r.castSucc.succ = r.succ.castSucc := rfl
        rw [Fin.snoc_castSucc, h2, Fin.snoc_castSucc]
      · rw [show (Fin.last k).castSucc = (Fin.last k).castSucc from rfl,
          show (Fin.last k).succ = Fin.last (k + 1) from rfl,
          Fin.snoc_castSucc, Fin.snoc_last, hp.2]

private lemma trace_pow_eq_sum_closed_walks {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (k : ℕ) :
    (A ^ k).trace =
      ∑ w ∈ Finset.univ.filter
          (fun w : Fin (k + 1) → Fin N ↦ w 0 = w (Fin.last k)),
        ∏ r : Fin k, A (w r.castSucc) (w r.succ) := by
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply, pow_apply_eq_sum_walks A k]
  rw [← Finset.sum_biUnion]
  · congr 1
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    exact ⟨fun ⟨i, h1, h2⟩ ↦ h1.trans h2.symm, fun h ↦ ⟨w 0, rfl, h.symm⟩⟩
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro w hwi hwj
    exact hij ((Finset.mem_filter.mp hwi).2.1.symm.trans (Finset.mem_filter.mp hwj).2.1)

private def walkEdge {N k : ℕ} (w : Fin (k + 1) → Fin N) (r : Fin k) : BUpIdx N :=
  ⟨(min (w r.castSucc) (w r.succ), max (w r.castSucc) (w r.succ)), min_le_max⟩

private lemma card_walkVerts_le_card_walkEdges_add_one {N k : ℕ}
    (w : Fin (k + 1) → Fin N) :
    ∀ (m : ℕ) (hm : m ≤ k),
      ((Finset.univ : Finset (Fin (m + 1))).image fun t ↦ w ⟨t.val, by omega⟩).card ≤
        ((Finset.univ : Finset (Fin m)).image fun r ↦ walkEdge w ⟨r.val, by omega⟩).card + 1
  | 0, _ => by
    have hV : ((Finset.univ : Finset (Fin 1)).image fun t ↦ w ⟨t.val, by omega⟩) = {w 0} := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨t, ht⟩ ↦ by fin_cases t; exact ht.symm, fun h ↦ ⟨0, h.symm⟩⟩
    rw [hV, Finset.card_singleton]; omega
  | m + 1, hm => by
    have ih := card_walkVerts_le_card_walkEdges_add_one w m (by omega)
    set Vm := (Finset.univ : Finset (Fin (m + 1))).image fun t ↦ w ⟨t.val, by omega⟩
    set Vm1 := (Finset.univ : Finset (Fin (m + 2))).image fun t ↦ w ⟨t.val, by omega⟩
    set Em := (Finset.univ : Finset (Fin m)).image fun r ↦ walkEdge w ⟨r.val, by omega⟩
    set Em1 := (Finset.univ : Finset (Fin (m + 1))).image fun r ↦ walkEdge w ⟨r.val, by omega⟩
    let v : Fin N := w ⟨m + 1, by omega⟩
    let e : BUpIdx N := walkEdge w ⟨m, by omega⟩
    have hV_eq : Vm1 = insert v Vm := by
      ext x
      simp only [Vm1, Vm, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨t, rfl⟩
        by_cases ht : t.val = m + 1
        · left; congr 1; exact Fin.ext ht
        · right; refine ⟨⟨t.val, by omega⟩, rfl⟩
      · rintro (rfl | ⟨t, rfl⟩)
        · exact ⟨⟨m + 1, by omega⟩, rfl⟩
        · exact ⟨⟨t.val, by omega⟩, rfl⟩
    have hE_eq : Em1 = insert e Em := by
      ext x
      simp only [Em1, Em, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨r, rfl⟩
        by_cases hr : r.val = m
        · left; congr 1; exact Fin.ext hr
        · right; refine ⟨⟨r.val, by omega⟩, rfl⟩
      · rintro (rfl | ⟨r, rfl⟩)
        · exact ⟨⟨m, by omega⟩, rfl⟩
        · exact ⟨⟨r.val, by omega⟩, rfl⟩
    rw [hV_eq, hE_eq]
    by_cases hv : v ∈ Vm
    · rw [Finset.insert_eq_of_mem hv]
      exact ih.trans (Nat.add_le_add_right (Finset.card_le_card (Finset.subset_insert e Em)) 1)
    · have he : e ∉ Em := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨r, _, hre⟩
        have hpair : (min (w ⟨r.val, by omega⟩) (w ⟨r.val + 1, by omega⟩),
            max (w ⟨r.val, by omega⟩) (w ⟨r.val + 1, by omega⟩)) =
            (min (w ⟨m, by omega⟩) v, max (w ⟨m, by omega⟩) v) :=
          congrArg Subtype.val hre
        have hmin := (Prod.mk.inj hpair).1
        have hmax := (Prod.mk.inj hpair).2
        have hv_eq : v = w ⟨r.val, by omega⟩ ∨ v = w ⟨r.val + 1, by omega⟩ := by
          rcases le_total (w ⟨m, by omega⟩) v with hle | hle
          · rw [max_eq_right hle] at hmax
            rcases max_choice (w ⟨r.val, by omega⟩) (w ⟨r.val + 1, by omega⟩) with h | h
            · left; exact hmax.symm.trans h
            · right; exact hmax.symm.trans h
          · rw [min_eq_right hle] at hmin
            rcases min_choice (w ⟨r.val, by omega⟩) (w ⟨r.val + 1, by omega⟩) with h | h
            · left; exact hmin.symm.trans h
            · right; exact hmin.symm.trans h
        apply hv
        rcases hv_eq with h | h
        · rw [h]; exact Finset.mem_image.mpr ⟨⟨r.val, by omega⟩, Finset.mem_univ _, rfl⟩
        · rw [h]
          exact Finset.mem_image.mpr ⟨⟨r.val + 1, by omega⟩, Finset.mem_univ _, rfl⟩
      rw [Finset.card_insert_of_notMem hv, Finset.card_insert_of_notMem he]
      omega

private lemma card_closed_walks_verts_le {N k : ℕ} (hk : 1 ≤ k) :
    (Finset.univ.filter fun w : Fin (2 * k + 1) → Fin N ↦
        w 0 = w (Fin.last (2 * k)) ∧ (Finset.univ.image w).card ≤ k + 1).card ≤
      (k + 1) ^ (2 * k) * N ^ (k + 1) := by
  let S := Finset.univ.filter fun w : Fin (2 * k + 1) → Fin N ↦
    w 0 = w (Fin.last (2 * k)) ∧ (Finset.univ.image w).card ≤ k + 1
  let f : (Fin (k + 1) → Fin N) × (Fin (2 * k) → Fin (k + 1)) →
      (Fin (2 * k + 1) → Fin N) :=
    fun p ↦ Fin.snoc (fun r ↦ p.1 (p.2 r)) (p.1 (p.2 ⟨0, by omega⟩))
  have hsurj : Set.SurjOn f
      ((Finset.univ : Finset ((Fin (k + 1) → Fin N) × (Fin (2 * k) → Fin (k + 1)))) : Set _)
      (S : Set _) := by
    intro w hw
    rw [Finset.mem_coe, Finset.mem_filter] at hw
    let V := Finset.univ.image w
    let L := V.toList
    have hL_len : L.length ≤ k + 1 := by
      simpa only [L, Finset.length_toList] using hw.2.2
    let v : Fin (k + 1) → Fin N := fun j ↦
      if h : j.val < L.length then L[j.val] else w 0
    have hpick : ∀ r : Fin (2 * k), ∃ j : Fin (k + 1), v j = w r.castSucc := by
      intro r
      have hmem : w r.castSucc ∈ L :=
        Finset.mem_toList.mpr (Finset.mem_image.mpr ⟨r.castSucc, Finset.mem_univ _, rfl⟩)
      rcases List.mem_iff_getElem.mp hmem with ⟨idx, hidx, hval⟩
      refine ⟨⟨idx, by omega⟩, ?_⟩
      simp [v, hidx, hval]
    choose c hc using hpick
    refine ⟨(v, c), Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
    funext t
    refine Fin.lastCases ?_ (fun r ↦ ?_) t
    · simp only [f, Fin.snoc_last]
      have h0 := hc ⟨0, by omega⟩
      exact h0.trans hw.2.1
    · simp only [f, Fin.snoc_castSucc]; exact hc r
  calc S.card
      ≤ (Finset.univ : Finset ((Fin (k + 1) → Fin N) × (Fin (2 * k) → Fin (k + 1)))).card :=
        Finset.card_le_card_of_surjOn f hsurj
    _ = N ^ (k + 1) * (k + 1) ^ (2 * k) := by simp [Fintype.card_pi]
    _ = (k + 1) ^ (2 * k) * N ^ (k + 1) := mul_comm _ _

private lemma integral_walkProd_eq_zero_of_singleton_edge {Ω : Type*} [MeasurableSpace Ω]
    {N k : ℕ} {P : Measure Ω}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hHerm : ∀ ω, (H ω).IsHermitian)
    (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j)
    (hindep : iIndepFun (fun p : BUpIdx N ↦ fun ω ↦ H ω p.val.1 p.val.2) P)
    (hzero : ∀ i j : Fin N, ∫ ω, H ω i j ∂P = 0)
    (w : Fin (2 * k + 1) → Fin N)
    {e₀ : BUpIdx N}
    (hcard1 : (Finset.univ.filter fun r : Fin (2 * k) ↦ walkEdge w r = e₀).card = 1) :
    ∫ ω, (∏ r : Fin (2 * k), H ω (w r.castSucc) (w r.succ)) ∂P = 0 := by
  let F : BUpIdx N → Finset (Fin (2 * k)) := fun e ↦
    Finset.univ.filter fun r ↦ walkEdge w r = e
  let φ : BUpIdx N → ℂ → ℂ := fun e z ↦
    ∏ r ∈ F e, if w r.castSucc ≤ w r.succ then z else star z
  have hφ_meas (e : BUpIdx N) : Measurable (φ e) :=
    Finset.measurable_prod (F e) fun r _ ↦ by
      split_ifs
      · exact measurable_id
      · exact Complex.continuous_conj.measurable
  have hprod_eq (ω : Ω) :
      ∏ r : Fin (2 * k), H ω (w r.castSucc) (w r.succ) =
        ∏ e : BUpIdx N, φ e (H ω e.val.1 e.val.2) := by
    rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := walkEdge w) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun e _ ↦ Finset.prod_congr rfl fun r hr ↦ ?_
    have hre : walkEdge w r = e := (Finset.mem_filter.mp hr).2
    have hpair : (min (w r.castSucc) (w r.succ), max (w r.castSucc) (w r.succ)) = e.val :=
      congrArg Subtype.val hre
    split_ifs with hle
    · rw [min_eq_left hle, max_eq_right hle] at hpair
      rw [← (Prod.mk.inj hpair).1, ← (Prod.mk.inj hpair).2]
    · have hge : w r.succ ≤ w r.castSucc := le_of_not_ge hle
      rw [min_eq_right hge, max_eq_left hge] at hpair
      rw [← (Prod.mk.inj hpair).1, ← (Prod.mk.inj hpair).2]
      have hst := (congr_fun (congr_fun (hHerm ω) (w r.castSucc)) (w r.succ)).symm
      simpa [Matrix.conjTranspose_apply] using hst
  simp_rw [hprod_eq]
  have hindep_φ : iIndepFun (fun e : BUpIdx N ↦ fun ω ↦ φ e (H ω e.val.1 e.val.2)) P :=
    hindep.comp φ hφ_meas
  rw [hindep_φ.integral_fun_prod_eq_prod_integral fun e ↦
    ((hφ_meas e).comp (hmeas e.val.1 e.val.2)).aestronglyMeasurable]
  refine Finset.prod_eq_zero (Finset.mem_univ e₀) ?_
  rcases Finset.card_eq_one.mp hcard1 with ⟨r₀, hr₀⟩
  have hφe₀ (z : ℂ) : φ e₀ z = if w r₀.castSucc ≤ w r₀.succ then z else star z := by
    dsimp only [φ, F]; rw [hr₀, Finset.prod_singleton]
  simp_rw [hφe₀]
  split_ifs
  · exact hzero e₀.val.1 e₀.val.2
  · simpa [Complex.star_def, integral_conj] using congrArg star (hzero e₀.val.1 e₀.val.2)

private lemma integrable_and_norm_integral_walkProd_le {Ω : Type*} [MeasurableSpace Ω]
    {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) {P : Measure Ω}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j)
    {M : ℝ}
    (hMom : ∀ i j : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) ((2 * k : ℕ) : ℝ≥0∞) P ∧
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (2 * k) ∂P ≤ M)
    (w : Fin (2 * k + 1) → Fin N) :
    Integrable (fun ω ↦ ∏ r : Fin (2 * k), H ω (w r.castSucc) (w r.succ)) P ∧
    ‖∫ ω, (∏ r : Fin (2 * k), H ω (w r.castSucc) (w r.succ)) ∂P‖ ≤
      M / (N : ℝ) ^ k := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsq_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have h2k_pos : (0 : ℝ) < (2 * k : ℕ) := Nat.cast_pos.mpr (by omega)
  have hpow_int (i j : Fin N) :
      Integrable (fun ω ↦ ‖H ω i j‖ ^ (2 * k)) P ∧
      ∫ ω, ‖H ω i j‖ ^ (2 * k) ∂P ≤ M / (N : ℝ) ^ k := by
    have hmem := (hMom i j).1
    have hscaled : Integrable
        (fun ω ↦ ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (2 * k)) P :=
      hmem.integrable_norm_pow (by omega)
    have heq (ω : Ω) :
        ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (2 * k) =
          (N : ℝ) ^ k * ‖H ω i j‖ ^ (2 * k) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsq_pos, mul_pow,
        pow_mul, Real.sq_sqrt hN_pos.le]
    have hrew : (fun ω ↦ ‖H ω i j‖ ^ (2 * k)) =
        fun ω ↦ ((N : ℝ) ^ k)⁻¹ *
          ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (2 * k) := by
      ext ω; rw [heq ω, inv_mul_cancel_left₀ (by positivity)]
    refine ⟨hrew ▸ hscaled.const_mul _, ?_⟩
    rw [hrew, integral_const_mul, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (hMom i j).2 (by positivity)
  let dom : Ω → ℝ := fun ω ↦
    ((2 * k : ℕ) : ℝ)⁻¹ * ∑ r : Fin (2 * k), ‖H ω (w r.castSucc) (w r.succ)‖ ^ (2 * k)
  have hdom_int : Integrable dom P :=
    (integrable_finsetSum Finset.univ
      fun r _ ↦ (hpow_int (w r.castSucc) (w r.succ)).1).const_mul _
  have hbound (ω : Ω) :
      ‖∏ r : Fin (2 * k), H ω (w r.castSucc) (w r.succ)‖ ≤ dom ω := by
    rw [norm_prod]
    have hsum1 : ∑ _r : Fin (2 * k), (((2 * k : ℕ) : ℝ)⁻¹) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_inv_cancel₀ h2k_pos.ne']
    have hamgm := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin (2 * k)))
      (fun _ ↦ ((2 * k : ℕ) : ℝ)⁻¹)
      (fun r ↦ ‖H ω (w r.castSucc) (w r.succ)‖ ^ (2 * k))
      (fun _ _ ↦ by positivity) hsum1 (fun _ _ ↦ by positivity)
    have hlhs : ∏ r : Fin (2 * k),
        (‖H ω (w r.castSucc) (w r.succ)‖ ^ (2 * k)) ^ (((2 * k : ℕ) : ℝ)⁻¹) =
        ∏ r : Fin (2 * k), ‖H ω (w r.castSucc) (w r.succ)‖ := by
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
        mul_inv_cancel₀ h2k_pos.ne', Real.rpow_one]
    rw [hlhs, ← Finset.mul_sum] at hamgm
    exact hamgm
  have hmeas_prod : AEStronglyMeasurable
      (fun ω ↦ ∏ r : Fin (2 * k), H ω (w r.castSucc) (w r.succ)) P :=
    (Finset.measurable_prod Finset.univ
      fun r _ ↦ hmeas (w r.castSucc) (w r.succ)).aestronglyMeasurable
  have hint_prod : Integrable (fun ω ↦ ∏ r : Fin (2 * k), H ω (w r.castSucc) (w r.succ)) P :=
    hdom_int.mono' hmeas_prod (ae_of_all P hbound)
  refine ⟨hint_prod, ?_⟩
  calc ‖∫ ω, (∏ r : Fin (2 * k), H ω (w r.castSucc) (w r.succ)) ∂P‖
      ≤ ∫ ω, ‖∏ r : Fin (2 * k), H ω (w r.castSucc) (w r.succ)‖ ∂P :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ ω, dom ω ∂P := integral_mono hint_prod.norm hdom_int hbound
    _ = ((2 * k : ℕ) : ℝ)⁻¹ * ∑ r : Fin (2 * k),
          ∫ ω, ‖H ω (w r.castSucc) (w r.succ)‖ ^ (2 * k) ∂P := by
        dsimp only [dom]
        rw [integral_const_mul, integral_finsetSum Finset.univ fun r _ ↦
          (hpow_int (w r.castSucc) (w r.succ)).1]
    _ ≤ ((2 * k : ℕ) : ℝ)⁻¹ * ∑ _r : Fin (2 * k), (M / (N : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun r _ ↦ (hpow_int (w r.castSucc) (w r.succ)).2) (by positivity)
    _ = M / (N : ℝ) ^ k := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← mul_assoc, inv_mul_cancel₀ h2k_pos.ne', one_mul]

/-- **Closed-walk even-moment trace bound** for asymptotic Wigner matrices: for every `k ≥ 1`,
`E[∑_j λ_j(H)^{2k}] ≤ (k + 1)^{2k} * M * N`, where `M` bounds `E[‖√N H_{ij}‖^{2k}]`. -/
theorem integral_sum_eigenvalues₀_pow_even_le {Ω : Type*} [MeasurableSpace Ω]
    {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) {P : Measure Ω}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ M : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hMom : ∀ i j : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) ((2 * k : ℕ) : ℝ≥0∞) P ∧
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (2 * k) ∂P ≤ M) :
    Integrable (fun ω ↦ ∑ j : Fin (Fintype.card (Fin N)),
      (hW.isHermitian ω).eigenvalues₀ j ^ (2 * k)) P ∧
    ∫ ω, (∑ j : Fin (Fintype.card (Fin N)),
        (hW.isHermitian ω).eigenvalues₀ j ^ (2 * k)) ∂P ≤
      ((k + 1 : ℝ) ^ (2 * k)) * M * (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rcases (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW with
    ⟨_, _, _, hHerm, hmeas, hindep, _, hzero, _, _, _⟩
  let W := Finset.univ.filter fun w : Fin (2 * k + 1) → Fin N ↦ w 0 = w (Fin.last (2 * k))
  let Wgood := Finset.univ.filter fun w : Fin (2 * k + 1) → Fin N ↦
    w 0 = w (Fin.last (2 * k)) ∧ (Finset.univ.image w).card ≤ k + 1
  have htr_eq (ω : Ω) :
      (∑ j : Fin (Fintype.card (Fin N)), (hHerm ω).eigenvalues₀ j ^ (2 * k)) =
        (∑ w ∈ W, ∏ r : Fin (2 * k), H ω (w r.castSucc) (w r.succ)).re := by
    rw [← trace_pow_eq_sum_closed_walks (H ω) (2 * k),
      (hHerm ω).trace_pow_eq_sum_eigenvalues_pow (2 * k), Complex.re_sum]
    have hsum_re : ∑ j : Fin N, (((hHerm ω).eigenvalues j : ℂ) ^ (2 * k)).re =
        ∑ j : Fin N, (hHerm ω).eigenvalues j ^ (2 * k) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [← Complex.ofReal_pow]; exact Complex.ofReal_re _
    change _ = ∑ j : Fin N, (((hHerm ω).eigenvalues j : ℂ) ^ (2 * k)).re
    rw [hsum_re]
    exact (Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))).symm
      (fun j ↦ (hHerm ω).eigenvalues₀ j ^ (2 * k))).symm
  have hw_int (w : Fin (2 * k + 1) → Fin N) :=
    integrable_and_norm_integral_walkProd_le hN hk hmeas hMom w
  have hsum_int : Integrable (fun ω ↦
      ∑ w ∈ W, ∏ r : Fin (2 * k), H ω (w r.castSucc) (w r.succ)) P :=
    integrable_finsetSum W fun w _ ↦ (hw_int w).1
  have hreal_int : Integrable (fun ω ↦ ∑ j : Fin (Fintype.card (Fin N)),
      (hHerm ω).eigenvalues₀ j ^ (2 * k)) P := by
    simp_rw [htr_eq]
    exact Complex.reCLM.integrable_comp hsum_int
  refine ⟨hreal_int, ?_⟩
  have hM_nn : 0 ≤ M := by
    have i0 : Fin N := ⟨0, by omega⟩
    exact (integral_nonneg fun _ ↦ by positivity).trans (hMom i0 i0).2
  have hvanish (w : Fin (2 * k + 1) → Fin N) (hw : w ∈ W) (hnot : w ∉ Wgood) :
      ∫ ω, (∏ r : Fin (2 * k), H ω (w r.castSucc) (w r.succ)) ∂P = 0 := by
    have hw0 : w 0 = w (Fin.last (2 * k)) := (Finset.mem_filter.mp hw).2
    have hV_gt : k + 1 < (Finset.univ.image w).card := by
      simp only [Wgood, Finset.mem_filter, Finset.mem_univ, true_and, hw0, not_le] at hnot
      exact hnot
    have hE_gt : k < (Finset.univ.image (walkEdge w)).card := by
      have hve := card_walkVerts_le_card_walkEdges_add_one w (2 * k) le_rfl
      have hV_eq :
          ((Finset.univ : Finset (Fin (2 * k + 1))).image fun t ↦ w ⟨t.val, t.isLt⟩) =
          Finset.univ.image w := by rfl
      have hE_eq :
          ((Finset.univ : Finset (Fin (2 * k))).image fun r ↦ walkEdge w ⟨r.val, r.isLt⟩) =
          Finset.univ.image (walkEdge w) := by rfl
      rw [hV_eq, hE_eq] at hve
      omega
    have hex : ∃ e₀ ∈ Finset.univ.image (walkEdge w),
        (Finset.univ.filter fun r : Fin (2 * k) ↦ walkEdge w r = e₀).card = 1 := by
      by_contra hall
      push Not at hall
      have hge2 : ∀ e ∈ Finset.univ.image (walkEdge w),
          2 ≤ (Finset.univ.filter fun r : Fin (2 * k) ↦ walkEdge w r = e).card := by
        intro e he
        have hpos : 0 < (Finset.univ.filter fun r : Fin (2 * k) ↦ walkEdge w r = e).card := by
          rcases Finset.mem_image.mp he with ⟨r, _, rfl⟩
          exact Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        have hne1 := hall e he
        omega
      have hsum_card : ∑ e ∈ Finset.univ.image (walkEdge w),
          (Finset.univ.filter fun r : Fin (2 * k) ↦ walkEdge w r = e).card = 2 * k := by
        simpa [Finset.card_univ] using Finset.sum_card_fiberwise_eq_card_filter
          (s := Finset.univ) (t := Finset.univ.image (walkEdge w)) (g := walkEdge w)
      have h2le : 2 * (Finset.univ.image (walkEdge w)).card ≤ 2 * k := by
        calc 2 * (Finset.univ.image (walkEdge w)).card
            = ∑ _e ∈ Finset.univ.image (walkEdge w), 2 := by simp [mul_comm]
          _ ≤ ∑ e ∈ Finset.univ.image (walkEdge w),
                (Finset.univ.filter fun r : Fin (2 * k) ↦ walkEdge w r = e).card :=
              Finset.sum_le_sum hge2
          _ = 2 * k := hsum_card
      omega
    rcases hex with ⟨e₀, _, hcard1⟩
    exact integral_walkProd_eq_zero_of_singleton_edge hHerm hmeas hindep hzero w hcard1
  have hsub_W : Wgood ⊆ W := fun w hw ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.1⟩
  have hint_eq : ∫ ω, (∑ j : Fin (Fintype.card (Fin N)),
        (hHerm ω).eigenvalues₀ j ^ (2 * k)) ∂P =
      (∑ w ∈ Wgood, ∫ ω, (∏ r : Fin (2 * k), H ω (w r.castSucc) (w r.succ)) ∂P).re := by
    simp_rw [htr_eq]
    have hre_comm :
        ∫ ω, (∑ w ∈ W, ∏ r : Fin (2 * k), H ω (w r.castSucc) (w r.succ)).re ∂P =
        (∫ ω, (∑ w ∈ W, ∏ r : Fin (2 * k), H ω (w r.castSucc) (w r.succ)) ∂P).re :=
      Complex.reCLM.integral_comp_comm hsum_int
    rw [hre_comm, integral_finsetSum W fun w _ ↦ (hw_int w).1]
    congr 1
    exact (Finset.sum_subset hsub_W fun w hw hnot ↦ hvanish w hw hnot).symm
  rw [hint_eq]
  calc (∑ w ∈ Wgood, ∫ ω, (∏ r : Fin (2 * k), H ω (w r.castSucc) (w r.succ)) ∂P).re
      ≤ ‖∑ w ∈ Wgood,
          ∫ ω, (∏ r : Fin (2 * k), H ω (w r.castSucc) (w r.succ)) ∂P‖ :=
        (le_abs_self _).trans (Complex.abs_re_le_norm _)
    _ ≤ ∑ w ∈ Wgood,
          ‖∫ ω, (∏ r : Fin (2 * k), H ω (w r.castSucc) (w r.succ)) ∂P‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _w ∈ Wgood, (M / (N : ℝ) ^ k) := Finset.sum_le_sum fun w _ ↦ (hw_int w).2
    _ = (Wgood.card : ℝ) * (M / (N : ℝ) ^ k) := by simp
    _ ≤ ((k + 1 : ℝ) ^ (2 * k) * (N : ℝ) ^ (k + 1)) * (M / (N : ℝ) ^ k) := by
        have hcard : (Wgood.card : ℝ) ≤ (k + 1 : ℝ) ^ (2 * k) * (N : ℝ) ^ (k + 1) := by
          exact_mod_cast card_closed_walks_verts_le (N := N) hk
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = ((k + 1 : ℝ) ^ (2 * k)) * M * (N : ℝ) := by
        rw [pow_succ]; field_simp [hN_pos.ne']

/-- **Uniform coarse spectral radius bound**: for every `α > 0` and `D : ℝ`, there exists `N₀`
(depending only on `μ_mom, α, D`) such that for every `N ≥ N₀` and every asymptotic Wigner
matrix with uniform entry moments `μ_mom`, all eigenvalues satisfy `|λ_j| ≤ N ^ α` outside an
event of probability at most `N ^ (-D)`. -/
theorem prob_exists_eigenvalue_gt_rpow_le.{u}
    {c₁ c₂ c₃ : ℝ} (μ_mom : ℕ → ℝ) {α D : ℝ} (hα : 0 < α) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (N : ℕ), N₀ ≤ N →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (H : Ω → Matrix (Fin N) (Fin N) ℂ)
        (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃),
        (∀ p : ℕ, 1 ≤ p → ∀ i j : Fin N,
          MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) p P ∧
          ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ p ∂P ≤ μ_mom p) →
        P.real {ω : Ω | ∃ j : Fin (Fintype.card (Fin N)),
          (N : ℝ) ^ α < |(hW.isHermitian ω).eigenvalues₀ j|} ≤ (N : ℝ) ^ (-D) := by
  let k : ℕ := max 1 (Nat.ceil ((D + 2) / (2 * α)))
  have hk : 1 ≤ k := le_max_left _ _
  have hk_exp : D + 2 ≤ 2 * (k : ℝ) * α := by
    have h1 : (D + 2) / (2 * α) ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    have h2 := (div_le_iff₀ (by positivity : 0 < 2 * α)).mp h1
    linarith
  let C : ℝ := ((k + 1 : ℝ) ^ (2 * k)) * max 1 (μ_mom (2 * k))
  have hC_pos : 0 < C := by positivity
  obtain ⟨N1, hN1⟩ := exists_nat_rpow_le (C := C) (δ := 1) hC_pos.le zero_lt_one
  refine ⟨max 1 N1, le_max_left _ _, fun N hN {Ω} _ P _ H hW hMom ↦ ?_⟩
  have hN_ge1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_ge1
  have hN1_real : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN_ge1
  have hC_le_N : C ≤ (N : ℝ) := by
    simpa only [Real.rpow_one] using hN1 N ((le_max_right _ _).trans hN)
  have htr := integral_sum_eigenvalues₀_pow_even_le hN_ge1 hk hW
    (M := max 1 (μ_mom (2 * k)))
    (fun i j ↦ ⟨(hMom (2 * k) (by omega) i j).1,
      (hMom (2 * k) (by omega) i j).2.trans (le_max_right _ _)⟩)
  set thresh : ℝ := ((N : ℝ) ^ α) ^ (2 * k)
  have hthresh_pos : 0 < thresh := by positivity
  have hnonneg : ∀ ω : Ω, 0 ≤ ∑ j : Fin (Fintype.card (Fin N)),
      (hW.isHermitian ω).eigenvalues₀ j ^ (2 * k) := fun ω ↦
    Finset.sum_nonneg fun j _ ↦ by
      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k
  have hsub : {ω : Ω | ∃ j : Fin (Fintype.card (Fin N)),
        (N : ℝ) ^ α < |(hW.isHermitian ω).eigenvalues₀ j|} ⊆
      {ω : Ω | thresh ≤ ∑ j : Fin (Fintype.card (Fin N)),
        (hW.isHermitian ω).eigenvalues₀ j ^ (2 * k)} := by
    rintro ω ⟨j, hj⟩
    have hpow : thresh ≤ (hW.isHermitian ω).eigenvalues₀ j ^ (2 * k) := by
      have h1 : thresh ≤ |(hW.isHermitian ω).eigenvalues₀ j| ^ (2 * k) :=
        pow_le_pow_left₀ (by positivity) hj.le (2 * k)
      rwa [pow_mul, sq_abs, ← pow_mul] at h1
    exact hpow.trans (Finset.single_le_sum
      (f := fun r ↦ (hW.isHermitian ω).eigenvalues₀ r ^ (2 * k))
      (fun r _ ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k) (Finset.mem_univ j))
  have hmk : thresh * P.real {ω : Ω | thresh ≤ ∑ j : Fin (Fintype.card (Fin N)),
        (hW.isHermitian ω).eigenvalues₀ j ^ (2 * k)} ≤
      ∫ ω, (∑ j : Fin (Fintype.card (Fin N)),
        (hW.isHermitian ω).eigenvalues₀ j ^ (2 * k)) ∂P := by
    have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all P hnonneg) htr.1 thresh
    simpa only [measureReal_def] using h
  have hthresh_eq : thresh = (N : ℝ) ^ (2 * (k : ℝ) * α) := by
    dsimp only [thresh]
    rw [← Real.rpow_natCast ((N : ℝ) ^ α), ← Real.rpow_mul hN_pos.le]
    congr 1; push_cast; ring
  calc P.real {ω : Ω | ∃ j : Fin (Fintype.card (Fin N)),
          (N : ℝ) ^ α < |(hW.isHermitian ω).eigenvalues₀ j|}
      ≤ P.real {ω : Ω | thresh ≤ ∑ j : Fin (Fintype.card (Fin N)),
          (hW.isHermitian ω).eigenvalues₀ j ^ (2 * k)} := measureReal_mono hsub
    _ ≤ (C * (N : ℝ)) / thresh := (le_div_iff₀' hthresh_pos).mpr (hmk.trans htr.2)
    _ ≤ ((N : ℝ) * (N : ℝ)) / (N : ℝ) ^ (2 * (k : ℝ) * α) := by
        rw [hthresh_eq]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le_N hN_pos.le)
          (by positivity)
    _ = (N : ℝ) ^ (2 - 2 * (k : ℝ) * α) := by
        rw [← sq, ← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_sub hN_pos]; norm_num
    _ ≤ (N : ℝ) ^ (-D) := Real.rpow_le_rpow_of_exponent_le hN1_real (by linarith)

end CoarseSpectralRadius

/-! ### Section 2: Outlier eigenvalue elimination beyond `± 3` -/

section OutlierElimination

/-- Deterministic lower bound on `Im m_N(λ_j + i η)`: at any eigenvalue `λ_j` of a Hermitian
`N × N` matrix `A`, `((N : ℝ) * η)⁻¹ ≤ Im m_A(λ_j + i η)`. -/
theorem inv_mul_im_le_im_stieltjes_at_eigenvalue {N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (j : Fin (Fintype.card (Fin N))) {η : ℝ} (hη : 0 < η) :
    ((N : ℝ) * η)⁻¹ ≤
      (((N : ℂ)⁻¹) * ∑ i : Fin N,
        (A - (⟨hA.eigenvalues₀ j, η⟩ : ℂ) • 1)⁻¹ i i).im := by
  have _ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  set z : ℂ := ⟨hA.eigenvalues₀ j, η⟩
  have hz_im : z.im = η := rfl
  have hz_re : z.re = hA.eigenvalues₀ j := rfl
  have hspec : z ∉ spectrum ℂ A :=
    hA.notMem_spectrum_of_im_ne_zero (show RCLike.im z ≠ 0 by simpa [hz_im] using hη.ne')
  have hst : ((N : ℂ)⁻¹) * ∑ i : Fin N, (A - z • 1)⁻¹ i i =
      resolventTransform (A.spectralMeasure hA : Measure ℝ) z := by
    rw [Matrix.resolventTransform_spectralMeasure A hA hspec,
      Matrix.normalizedResolventTrace_def, Fintype.card_fin, Matrix.trace]
    rfl
  rw [hst, MeasureTheory.im_resolventTransform,
    Matrix.integral_spectralMeasure_eq_sum_eigenvalues₀, smul_eq_mul, hz_re, hz_im]
  have hcard : ((Fintype.card (Fin N) : ℕ) : ℝ) = (N : ℝ) := by simp
  rw [hcard]
  have hsingle : η⁻¹ ≤ ∑ k : Fin (Fintype.card (Fin N)),
      η / ((hA.eigenvalues₀ k - hA.eigenvalues₀ j) ^ 2 + η ^ 2) := by
    have hval : η / ((hA.eigenvalues₀ j - hA.eigenvalues₀ j) ^ 2 + η ^ 2) = η⁻¹ := by
      rw [sub_self, zero_pow two_ne_zero, zero_add]; field_simp [hη.ne']
    rw [← hval]
    exact Finset.single_le_sum
      (f := fun k ↦ η / ((hA.eigenvalues₀ k - hA.eigenvalues₀ j) ^ 2 + η ^ 2))
      (fun k _ ↦ by positivity) (Finset.mem_univ j)
  rw [mul_inv]
  exact mul_le_mul_of_nonneg_left hsingle (by positivity)

/-- **Uniform outlier elimination beyond `± 3`**: for Wigner parameters `(c₁, c₂, c₃, μ_mom)`
and `D > 0`, there exists `N₀ ≥ 1` such that for all `N ≥ N₀` and every asymptotic Wigner
matrix with uniform moments `μ_mom`, every eigenvalue satisfies `|λ_j| ≤ 3` outside an event
of probability at most `N ^ (-D)`. -/
theorem prob_exists_eigenvalue_gt_three_le.{u}
    {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃)
    (μ_mom : ℕ → ℝ) {D : ℝ} (hD : 0 < D) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (N : ℕ), N₀ ≤ N →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (H : Ω → Matrix (Fin N) (Fin N) ℂ)
        (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃),
        (∀ p : ℕ, 1 ≤ p → ∀ i j : Fin N,
          MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) p P ∧
          ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ p ∂P ≤ μ_mom p) →
        P.real {ω : Ω | ∃ j : Fin (Fintype.card (Fin N)),
          (3 : ℝ) < |(hW.isHermitian ω).eigenvalues₀ j|} ≤ (N : ℝ) ^ (-D) := by
  obtain ⟨N1, hN1_ge1, hN1⟩ := prob_exists_eigenvalue_gt_rpow_le.{u}
    (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) μ_mom (α := 1 / 10) (D := D + 1) (by norm_num)
  obtain ⟨N2, hN2_ge1, hN2⟩ := exterior_uniform_local_law.{u} hc₁ hc₂ hc₃ μ_mom
    (κ := 1 / 2) (α := 1 / 10) (γ := 1 / 3) (Y₀ := 2) (ε := 1 / 20) (D := D + 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by linarith)
  obtain ⟨N3, hN3⟩ := exists_nat_rpow_le (C := 11) (δ := 17 / 60) (by norm_num) (by norm_num)
  refine ⟨max 2 (max N1 (max N2 N3)), (by norm_num : 1 ≤ 2).trans (le_max_left _ _),
    fun N hN {Ω} _ P _ H hW hMom ↦ ?_⟩
  have hN_ge2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hN_ge1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_ge1
  have hN1_real : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN_ge1
  have hN2_real : (2 : ℝ) ≤ N := by exact_mod_cast hN_ge2
  have hge1 : N1 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hge2 : N2 ≤ N := ((le_max_left _ _).trans ((le_max_right _ _).trans
    (le_max_right _ _))).trans hN
  have hge3 : N3 ≤ N := ((le_max_right _ _).trans ((le_max_right _ _).trans
    (le_max_right _ _))).trans hN
  let E_rad : Set Ω := {ω : Ω | ∃ j : Fin (Fintype.card (Fin N)),
    (N : ℝ) ^ ((1 : ℝ) / 10) < |(hW.isHermitian ω).eigenvalues₀ j|}
  let E_ext : Set Ω := {ω : Ω | ¬ ∀ z : ℂ, 2 + (1 / 2 : ℝ) ≤ |z.re| →
    |z.re| ≤ (N : ℝ) ^ ((1 : ℝ) / 10) →
    (N : ℝ) ^ (-(1 - (1 / 3 : ℝ))) ≤ z.im → z.im ≤ 2 →
    (∀ i : Fin N,
      ‖(H ω - z • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z‖ ≤
        (N : ℝ) ^ ((1 : ℝ) / 20) * localLawPsi N z) ∧
    (∀ i j : Fin N, i ≠ j →
      ‖(H ω - z • 1)⁻¹ i j‖ ≤
        (N : ℝ) ^ ((1 : ℝ) / 20) * localLawPsi N z / (‖z‖ + 1) ^ 2) ∧
    ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (H ω - z • 1)⁻¹ i i -
        resolventTransform (semicircleReal 0 1) z‖ ≤
      (N : ℝ) ^ ((1 : ℝ) / 20) * localLawAveragedScale N z}
  have hsub : {ω : Ω | ∃ j : Fin (Fintype.card (Fin N)),
      (3 : ℝ) < |(hW.isHermitian ω).eigenvalues₀ j|} ⊆ E_rad ∪ E_ext := by
    intro ω hω
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨hnot_rad, hnot_ext⟩
    simp only [E_rad, Set.mem_ofPred_eq, not_exists, not_lt] at hnot_rad
    simp only [E_ext, Set.mem_ofPred_eq, not_not] at hnot_ext
    rcases hω with ⟨j, hj⟩
    set lam : ℝ := (hW.isHermitian ω).eigenvalues₀ j
    set η : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 3)
    have hη_pos : 0 < η := Real.rpow_pos_of_pos hN_pos _
    have hη_le2 : η ≤ 2 :=
      (Real.rpow_le_one_of_one_le_of_nonpos hN1_real (by norm_num)).trans (by norm_num)
    set z : ℂ := ⟨lam, η⟩
    have hz_re : z.re = lam := rfl
    have hz_im : z.im = η := rfl
    have hgood := (hnot_ext z (by rw [hz_re]; linarith) (by rw [hz_re]; exact hnot_rad j)
      (by rw [hz_im]; dsimp only [η]; exact le_of_eq (by congr 1; norm_num))
      (by rw [hz_im]; exact hη_le2)).2.2
    have hNη_inv : ((N : ℝ) * η)⁻¹ = (N : ℝ) ^ (-(1 : ℝ) / 3) := by
      calc ((N : ℝ) * η)⁻¹
          = ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / 3))⁻¹ := by
              dsimp only [η]; rw [Real.rpow_one]
        _ = ((N : ℝ) ^ ((1 : ℝ) + -(2 : ℝ) / 3))⁻¹ := by rw [← Real.rpow_add hN_pos]
        _ = (N : ℝ) ^ (-((1 : ℝ) + -(2 : ℝ) / 3)) := (Real.rpow_neg hN_pos.le _).symm
        _ = (N : ℝ) ^ (-(1 : ℝ) / 3) := by congr 1; norm_num
    have hlo : (N : ℝ) ^ (-(1 : ℝ) / 3) ≤
        (((N : ℂ)⁻¹) * ∑ i : Fin N, (H ω - z • 1)⁻¹ i i).im := by
      have h1 := inv_mul_im_le_im_stieltjes_at_eigenvalue hN_ge1 (hW.isHermitian ω) j hη_pos
      rwa [hNη_inv] at h1
    have hmsc_le : (resolventTransform (semicircleReal 0 1) z).im ≤ 4 * η := by
      have h := im_resolventTransform_semicircleReal_zero_one_le_div_sq
        (hz_im ▸ hη_pos) (κ := 1 / 2) (by norm_num) (by rw [hz_re]; linarith)
      rw [hz_im] at h
      have h4 : η / (1 / 2 : ℝ) ^ 2 = 4 * η := by ring
      linarith
    have hscale_le : localLawAveragedScale N z ≤ 6 * (N : ℝ) ^ (-(2 : ℝ) / 3) := by
      rw [localLawAveragedScale_def, hz_im]
      have h1 : (N : ℝ)⁻¹ ≤ (N : ℝ) ^ (-(2 : ℝ) / 3) := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hN1_real (by norm_num)
      have h2 : (resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * η) ≤
          4 * (N : ℝ) ^ (-(2 : ℝ) / 3) := by
        calc (resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * η)
            ≤ (4 * η) / ((N : ℝ) * η) := div_le_div_of_nonneg_right hmsc_le (by positivity)
          _ = 4 * (N : ℝ)⁻¹ := by field_simp [hN_pos.ne', hη_pos.ne']
          _ ≤ 4 * (N : ℝ) ^ (-(2 : ℝ) / 3) := by linarith
      have h3 : ((N : ℝ) * η)⁻¹ ^ 2 = (N : ℝ) ^ (-(2 : ℝ) / 3) := by
        rw [hNη_inv, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hN_pos.le]
        congr 1; norm_num
      linarith
    have him_diff :
        (((N : ℂ)⁻¹) * ∑ i : Fin N, (H ω - z • 1)⁻¹ i i).im -
          (resolventTransform (semicircleReal 0 1) z).im ≤
        6 * (N : ℝ) ^ (-(37 : ℝ) / 60) := by
      have h1 : (((N : ℂ)⁻¹) * ∑ i : Fin N, (H ω - z • 1)⁻¹ i i).im -
          (resolventTransform (semicircleReal 0 1) z).im ≤
          ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (H ω - z • 1)⁻¹ i i -
            resolventTransform (semicircleReal 0 1) z‖ := by
        have hsub_im : (((N : ℂ)⁻¹) * ∑ i : Fin N, (H ω - z • 1)⁻¹ i i -
            resolventTransform (semicircleReal 0 1) z).im =
          (((N : ℂ)⁻¹) * ∑ i : Fin N, (H ω - z • 1)⁻¹ i i).im -
            (resolventTransform (semicircleReal 0 1) z).im := rfl
        rw [← hsub_im]
        exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
      calc _ ≤ (N : ℝ) ^ ((1 : ℝ) / 20) * localLawAveragedScale N z := h1.trans hgood
        _ ≤ (N : ℝ) ^ ((1 : ℝ) / 20) * (6 * (N : ℝ) ^ (-(2 : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_left hscale_le (by positivity)
        _ = 6 * ((N : ℝ) ^ ((1 : ℝ) / 20) * (N : ℝ) ^ (-(2 : ℝ) / 3)) := by ring
        _ = 6 * (N : ℝ) ^ (-(37 : ℝ) / 60) := by
            rw [← Real.rpow_add hN_pos]; congr 2; norm_num
    have hη_le_37 : (N : ℝ) ^ (-(2 : ℝ) / 3) ≤ (N : ℝ) ^ (-(37 : ℝ) / 60) :=
      Real.rpow_le_rpow_of_exponent_le hN1_real (by norm_num)
    have hcomb : (N : ℝ) ^ (-(1 : ℝ) / 3) ≤ 10 * (N : ℝ) ^ (-(37 : ℝ) / 60) := by
      dsimp only [η] at hmsc_le; linarith
    have hcontra : (N : ℝ) ^ ((17 : ℝ) / 60) ≤ 10 := by
      have hmul := mul_le_mul_of_nonneg_right hcomb
        (Real.rpow_pos_of_pos hN_pos ((37 : ℝ) / 60)).le
      have hL : (N : ℝ) ^ (-(1 : ℝ) / 3) * (N : ℝ) ^ ((37 : ℝ) / 60) =
          (N : ℝ) ^ ((17 : ℝ) / 60) := by
        rw [← Real.rpow_add hN_pos]; congr 1; norm_num
      have hR : 10 * (N : ℝ) ^ (-(37 : ℝ) / 60) * (N : ℝ) ^ ((37 : ℝ) / 60) = 10 := by
        rw [mul_assoc, ← Real.rpow_add hN_pos, show -(37 : ℝ) / 60 + 37 / 60 = 0 by ring,
          Real.rpow_zero, mul_one]
      linarith
    have h11 : (11 : ℝ) ≤ (N : ℝ) ^ ((17 : ℝ) / 60) := hN3 N hge3
    linarith
  calc P.real {ω : Ω | ∃ j : Fin (Fintype.card (Fin N)),
          (3 : ℝ) < |(hW.isHermitian ω).eigenvalues₀ j|}
      ≤ P.real (E_rad ∪ E_ext) := measureReal_mono hsub
    _ ≤ P.real E_rad + P.real E_ext := measureReal_union_le _ _
    _ ≤ (N : ℝ) ^ (-(D + 1)) + (N : ℝ) ^ (-(D + 1)) :=
        add_le_add (hN1 N hge1 P H hW hMom) (hN2 N hge2 P H hW hMom)
    _ = 2 * ((N : ℝ) ^ (-1 : ℝ) * (N : ℝ) ^ (-D)) := by
        have hsplit : (N : ℝ) ^ (-(D + 1)) = (N : ℝ) ^ (-1 : ℝ) * (N : ℝ) ^ (-D) := by
          rw [← Real.rpow_add hN_pos]; congr 1; ring
        rw [hsplit]; ring
    _ = (2 * (N : ℝ)⁻¹) * (N : ℝ) ^ (-D) := by
        rw [Real.rpow_neg_one]; ring
    _ ≤ 1 * (N : ℝ) ^ (-D) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [← div_eq_mul_inv, div_le_one hN_pos]; exact hN2_real
    _ = (N : ℝ) ^ (-D) := one_mul _

/-- **`GUE(N)` outlier elimination beyond `± 3`**: for every `D > 0`, there exists `N₀ ≥ 1`
such that for all `N ≥ N₀`, every eigenvalue of `gaussianEnsemble 2 N` lies in `[-3, 3]` outside
an event of probability at most `N ^ (-D)`. -/
theorem prob_exists_eigenvalue_gt_three_le_gue {D : ℝ} (hD : 0 < D) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (N : ℕ), N₀ ≤ N →
      (gaussianMatrixMeasure N).real {g | ∃ j : Fin (Fintype.card (Fin N)),
        (3 : ℝ) < |(isHermitian_gaussianEnsemble 2 N g).eigenvalues₀ j|} ≤
        (N : ℝ) ^ (-D) := by
  have hM := (hasUniformMoments_def _ _ _).mp hasUniformMoments_gaussianEnsemble_two
  obtain ⟨N₀, hN₀_ge1, hN₀⟩ := prob_exists_eigenvalue_gt_three_le.{0}
    (c₁ := 1) (c₂ := 1) (c₃ := 0) zero_lt_one le_rfl le_rfl
    (fun p ↦ 4 * Real.exp (1 / 2) * Real.Gamma ((p : ℝ) + 1)) hD
  refine ⟨N₀, hN₀_ge1, fun N hN ↦ ?_⟩
  have hN_ge1 : 1 ≤ N := hN₀_ge1.trans hN
  exact hN₀ N hN (gaussianMatrixMeasure N) (gaussianEnsemble 2 N)
    (isGeneralizedWignerMatrix_gaussianEnsemble_two N hN_ge1).isAsymptoticWignerMatrix
    (fun p hp i j ↦ (hM p hp).2 N hN_ge1 i j)

end OutlierElimination

end ProbabilityTheory

end
