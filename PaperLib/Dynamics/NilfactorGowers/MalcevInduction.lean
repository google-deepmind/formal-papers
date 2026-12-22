module

public import PaperLib.Dynamics.NilfactorGowers.MalcevFactorStep

/-!
# Full Coordinate Induction for Green–Tao Nilmanifold Equidistribution

Assembles the well-founded induction on the lexicographic degree profile `degProfile s deg`
using the abelian base case, Fejér vertical Fourier decomposition, central quotient reduction,
van der Corput joining, Cases B1 / A / B2, and the Malcev basis factorization step, yielding
a uniform coordinate dichotomy exponent depending only on `(s, d)`.

## Main declarations

* `QuotientGroup.isCoordMalcev_zero`: abelian zero-structure witness for any valid degree profile.
* `QuotientGroup.fejer_mode_pigeonhole`, `QuotientGroup.vdc_h_pigeonhole`,
  `QuotientGroup.char_box_pigeonhole`: quantitative pigeonhole lemmas for Fejér modes,
  van der Corput shifts, and horizontal character boxes.
* `QuotientGroup.coord_malcev_dichotomy_for_deg`: quantitative coordinate dichotomy by
  well-founded induction on `degProfileRel s`.
* `QuotientGroup.coord_malcev_dichotomy_uniform`: uniform exponent depending only on `(s, d)`.
-/

@[expose] public section

open AddCircle MeasureTheory
open scoped BigOperators

namespace QuotientGroup

/-! ### Section 1: Abelian Zero-Structure Witness and Pigeonhole Lemmas -/

/-- The trivial abelian structure constant array `c = 0` satisfies `IsCoordMalcev` for any
valid monotone degree profile `deg : Fin d → ℕ`. -/
theorem isCoordMalcev_zero {s d : ℕ} (hs : 1 ≤ s) (hd : 1 ≤ d)
    {deg : Fin d → ℕ} (hdeg : ∀ r : Fin d, 1 ≤ deg r ∧ deg r ≤ s) (hmono : Monotone deg) :
    IsCoordMalcev s d (max 2 (d : ℝ)) deg (fun _ _ _ ↦ 0) := by
  have hstrict : ∀ i j r : Fin d, r ≤ max i j → (0 : ℝ) = 0 := fun _ _ _ _ ↦ rfl
  have hbch (u v : Fin d → ℝ) : bchCoord (fun _ _ _ ↦ 0) u v = fun r ↦ u r + v r := by
    funext r
    let e_r : Fin d → ℤ := Pi.single r 1
    have hk : IsCoordHorizChar (fun _ _ _ : Fin d ↦ (0 : ℝ)) e_r := fun _ _ ↦ by simp
    have hsum := sum_mul_bchCoord_of_isCoordHorizChar (A := ℝ) hstrict hk u v
    have hsingle (w : Fin d → ℝ) : ∑ a : Fin d, (e_r a : ℝ) * w a = w r := by
      rw [Finset.sum_eq_single r]
      · simp [e_r]
      · intro a _ ha; simp [e_r, Pi.single_eq_of_ne ha]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    simpa only [Algebra.algebraMap_self, RingHom.id_apply, hsingle] using hsum
  refine ⟨hs, hd, le_max_left _ _, le_max_right _ _, hdeg, hmono,
    fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ by simp, fun _ _ _ h ↦ absurd rfl h,
    fun _ _ _ ↦ ⟨0, by simp, by simp, ?_⟩, fun x y z ↦ ?_⟩
  · simp only [Rat.den_ofNat, Nat.cast_one]
    linarith [le_max_left (2 : ℝ) (d : ℝ)]
  · rw [hbch, hbch, hbch, hbch]; funext r; ring

/-- Pigeonhole on the `2K - 1` modes of a Fejér-weighted sum: if the weighted sum exceeds `δ / 2`,
some mode `k ∈ (-K, K)` has norm exceeding `δ / (4K)`. -/
theorem fejer_mode_pigeonhole {K : ℕ} (hK : 1 ≤ K) {δ : ℝ} (hδ0 : 0 < δ)
    (a : ℤ → ℂ)
    (hsum : δ / 2 <
      ‖∑ k ∈ Finset.Ioo (-(K : ℤ)) (K : ℤ), (fejerWeight K k : ℂ) * a k‖) :
    ∃ k ∈ Finset.Ioo (-(K : ℤ)) (K : ℤ), δ / (4 * (K : ℝ)) < ‖a k‖ := by
  by_contra hno
  push Not at hno
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcard : ((Finset.Ioo (-(K : ℤ)) (K : ℤ)).card : ℝ) ≤ 2 * (K : ℝ) := by
    have h1 : (Finset.Ioo (-(K : ℤ)) (K : ℤ)).card ≤ 2 * K := by rw [Int.card_Ioo]; omega
    exact_mod_cast h1
  have hbd :
      ‖∑ k ∈ Finset.Ioo (-(K : ℤ)) (K : ℤ), (fejerWeight K k : ℂ) * a k‖ ≤ δ / 2 := by
    calc ‖∑ k ∈ Finset.Ioo (-(K : ℤ)) (K : ℤ), (fejerWeight K k : ℂ) * a k‖
      _ ≤ ∑ k ∈ Finset.Ioo (-(K : ℤ)) (K : ℤ), ‖(fejerWeight K k : ℂ) * a k‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.Ioo (-(K : ℤ)) (K : ℤ), (δ / (4 * (K : ℝ))) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (fejerWeight_nonneg K k)]
          calc fejerWeight K k * ‖a k‖
            _ ≤ 1 * (δ / (4 * (K : ℝ))) :=
                mul_le_mul (fejerWeight_le_one K k) (hno k hk) (norm_nonneg _) zero_le_one
            _ = δ / (4 * (K : ℝ)) := one_mul _
      _ = ((Finset.Ioo (-(K : ℤ)) (K : ℤ)).card : ℝ) * (δ / (4 * (K : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (K : ℝ)) * (δ / (4 * (K : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = δ / 2 := by field_simp [ne_of_gt hK_pos]; ring
  linarith

/-- Van der Corput shift pigeonhole: when `‖avg a‖ > δ` and the boundary terms `6 H / N` and
`1 / H` are each at most `δ² / 4`, at least `(δ² / 8) H` shifts `h ∈ [1, H]` satisfy
`‖avg_n a(n + h) star(a(n))‖ > δ² / 8`. -/
theorem vdc_h_pigeonhole {N H : ℕ} (hN : 1 ≤ N) (hH : 1 ≤ H)
    {δ : ℝ} (hδ0 : 0 < δ)
    (hHN : 6 * ((H : ℝ) / (N : ℝ)) ≤ δ ^ 2 / 4)
    (hH_inv : 1 / (H : ℝ) ≤ δ ^ 2 / 4)
    {a : ℤ → ℂ} (ha : ∀ n : ℤ, ‖a n‖ ≤ 1)
    (havg : δ < ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, a (n : ℤ)‖) :
    let S := (Finset.Icc 1 H).filter fun h : ℕ ↦
      δ ^ 2 / 8 <
        ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, a ((n : ℤ) + (h : ℤ)) * star (a (n : ℤ))‖
    (δ ^ 2 / 8) * (H : ℝ) ≤ (S.card : ℝ) := by
  dsimp only
  let φ : ℕ → ℝ := fun h ↦
    ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, a ((n : ℤ) + (h : ℤ)) * star (a (n : ℤ))‖
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have hφ_le1 (h : ℕ) : φ h ≤ 1 := by
    dsimp only [φ]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc 1 N, a ((n : ℤ) + (h : ℤ)) * star (a (n : ℤ))‖
      _ ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖a ((n : ℤ) + (h : ℤ)) * star (a (n : ℤ))‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (N : ℝ)⁻¹ * ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ ?_) (by positivity)
          rw [norm_mul, norm_star]
          calc ‖a ((n : ℤ) + (h : ℤ))‖ * ‖a (n : ℤ)‖
            _ ≤ 1 * 1 := mul_le_mul (ha _) (ha _) (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
      _ = 1 := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one,
            inv_mul_cancel₀ (ne_of_gt hN_pos)]
  have hvdc := van_der_corput_avg hN hH ha
  have hsq : δ ^ 2 < ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, a (n : ℤ)‖ ^ 2 := by
    nlinarith [norm_nonneg ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, a (n : ℤ))]
  have hsum_lb : (δ ^ 2 / 4) * (H : ℝ) < ∑ h ∈ Finset.Icc 1 H, φ h := by
    have h1 : δ ^ 2 / 2 < (2 / (H : ℝ)) * ∑ h ∈ Finset.Icc 1 H, φ h := by
      have hv : ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, a (n : ℤ)‖ ^ 2 ≤
          6 * ((H : ℝ) / (N : ℝ)) + 1 / (H : ℝ) +
            (2 / (H : ℝ)) * ∑ h ∈ Finset.Icc 1 H, φ h := hvdc
      linarith
    have h2 : (H : ℝ) * (δ ^ 2 / 2) <
        (H : ℝ) * ((2 / (H : ℝ)) * ∑ h ∈ Finset.Icc 1 H, φ h) :=
      mul_lt_mul_of_pos_left h1 hH_pos
    have h3 : (H : ℝ) * ((2 / (H : ℝ)) * ∑ h ∈ Finset.Icc 1 H, φ h) =
        2 * ∑ h ∈ Finset.Icc 1 H, φ h := by field_simp [ne_of_gt hH_pos]
    linarith
  let S := (Finset.Icc 1 H).filter fun h ↦ δ ^ 2 / 8 < φ h
  let Sc := (Finset.Icc 1 H).filter fun h ↦ ¬(δ ^ 2 / 8 < φ h)
  have hsplit : ∑ h ∈ Finset.Icc 1 H, φ h = (∑ h ∈ S, φ h) + (∑ h ∈ Sc, φ h) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 H) (fun h ↦ δ ^ 2 / 8 < φ h) φ).symm
  have hS_le : ∑ h ∈ S, φ h ≤ (S.card : ℝ) := by
    calc ∑ h ∈ S, φ h
      _ ≤ ∑ _h ∈ S, (1 : ℝ) := Finset.sum_le_sum fun h _ ↦ hφ_le1 h
      _ = (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hSc_le : ∑ h ∈ Sc, φ h ≤ (δ ^ 2 / 8) * (H : ℝ) := by
    have hcard : (Sc.card : ℝ) ≤ (H : ℝ) := by
      have h1 : Sc.card ≤ (Finset.Icc 1 H).card := Finset.card_filter_le _ _
      rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
      exact_mod_cast h1
    calc ∑ h ∈ Sc, φ h
      _ ≤ ∑ _h ∈ Sc, (δ ^ 2 / 8) := Finset.sum_le_sum fun h hh ↦ by
          have := (Finset.mem_filter.mp hh).2; linarith
      _ = (Sc.card : ℝ) * (δ ^ 2 / 8) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (H : ℝ) * (δ ^ 2 / 8) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (δ ^ 2 / 8) * (H : ℝ) := mul_comm _ _
  linarith

/-- Box pigeonhole for integer frequency vectors: if `f h ∈ [-M, M]^m` for all `h ∈ S` with
`1 ≤ M`, some vector `k ∈ [-M, M]^m` is achieved on a subset `S' ⊆ S` of size at least
`|S| / (3 M)^m`. -/
theorem char_box_pigeonhole {m : ℕ} {S : Finset ℕ} {M : ℝ} (hM : 1 ≤ M)
    (f : ℕ → Fin m → ℤ) (hf : ∀ h ∈ S, ∀ i : Fin m, |(f h i : ℝ)| ≤ M) :
    ∃ k : Fin m → ℤ,
      (∀ i : Fin m, |(k i : ℝ)| ≤ M) ∧
      ∃ S' ⊆ S, (∀ h ∈ S', f h = k) ∧
        (S.card : ℝ) / (3 * M) ^ m ≤ (S'.card : ℝ) := by
  let Mz : ℤ := ⌊M⌋
  have hMz_pos : 1 ≤ Mz := Int.le_floor.mpr (by exact_mod_cast hM)
  let B : Finset ℤ := Finset.Icc (-Mz) Mz
  let Box : Finset (Fin m → ℤ) := Fintype.piFinset fun _ : Fin m ↦ B
  have hB_card : (B.card : ℝ) ≤ 3 * M := by
    have h1 : B.card = (2 * Mz + 1).toNat := by
      dsimp only [B]; rw [Int.card_Icc]; congr 1; omega
    have h2 : ((2 * Mz + 1).toNat : ℤ) = 2 * Mz + 1 := Int.toNat_of_nonneg (by omega)
    have h3 : (B.card : ℝ) = 2 * (Mz : ℝ) + 1 := by
      rw [h1]
      have h4 : ((2 * Mz + 1).toNat : ℝ) = ((2 * Mz + 1 : ℤ) : ℝ) := by exact_mod_cast h2
      rw [h4]; push_cast; rfl
    have hMz_le : (Mz : ℝ) ≤ M := Int.floor_le M
    linarith
  have hBox_card_pos : (0 : ℝ) < (Box.card : ℝ) := by
    have h0 : (0 : Fin m → ℤ) ∈ Box := by
      refine Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_Icc.mpr ?_
      simp only [Pi.zero_apply]; exact ⟨by omega, by omega⟩
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, h0⟩)
  have hBox_card_le : (Box.card : ℝ) ≤ (3 * M) ^ m := by
    have hcard : Box.card = B.card ^ m := by
      dsimp only [Box]
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hcard, Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hB_card m
  have hf_mem (h : ℕ) (hh : h ∈ S) : f h ∈ Box := by
    refine Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ?_
    have hab := abs_le.mp (hf h hh i)
    refine ⟨?_, Int.le_floor.mpr hab.2⟩
    have hneg : -f h i ≤ Mz := Int.le_floor.mpr (by rw [Int.cast_neg]; linarith)
    omega
  have hfib : (S.card : ℝ) = ∑ k ∈ Box, ((S.filter fun h ↦ f h = k).card : ℝ) := by
    have hnat : S.card = ∑ k ∈ Box, (S.filter fun h ↦ f h = k).card :=
      Finset.card_eq_sum_card_fiberwise hf_mem
    exact_mod_cast hnat
  have hex : ∃ k ∈ Box, (S.card : ℝ) / (Box.card : ℝ) ≤ ((S.filter fun h ↦ f h = k).card : ℝ) := by
    by_contra hno
    push Not at hno
    have hlt : ∑ k ∈ Box, ((S.filter fun h ↦ f h = k).card : ℝ) <
        ∑ _k ∈ Box, ((S.card : ℝ) / (Box.card : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (Nat.cast_pos.mp hBox_card_pos)) hno
    rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (ne_of_gt hBox_card_pos), ← hfib] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨k, hk_box, hk_card⟩ := hex
  refine ⟨k, fun i ↦ ?_, S.filter fun h ↦ f h = k, Finset.filter_subset _ _,
    fun h hh ↦ (Finset.mem_filter.mp hh).2, ?_⟩
  · have hi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hk_box i)
    have hMz_le : (Mz : ℝ) ≤ M := Int.floor_le M
    have hlo : -(Mz : ℝ) ≤ (k i : ℝ) := by exact_mod_cast hi.1
    have hhi : (k i : ℝ) ≤ (Mz : ℝ) := by exact_mod_cast hi.2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hBox_card_pos hBox_card_le).trans hk_card

/-! ### Section 2: Normalization and Nonzero-Frequency Reduction Helpers -/

private lemma smoothnessNorm_shift_eq {s d N : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    {k : Fin d → ℤ} (hk : IsCoordHorizChar c k)
    {g g₁ g₂ : ℤ → Fin d → ℝ} {g₀ : Fin d → ℝ} {γ₀ : Fin d → ℤ} {γ₁ : ℤ → Fin d → ℤ}
    (h1 : ∀ n : ℤ, malcevMul c g₀ (g₁ n) = malcevMul c (g n) (fun r ↦ (γ₀ r : ℝ)))
    (h2 : ∀ n : ℤ, g₂ n = malcevMul c (g₁ n) (fun r ↦ (γ₁ n r : ℝ))) :
    smoothnessNorm s N
        (fun n ↦ ((∑ r : Fin d, (k r : ℝ) * g₂ n r : ℝ) : AddCircle (1 : ℝ))) =
      smoothnessNorm s N
        (fun n ↦ ((∑ r : Fin d, (k r : ℝ) * g n r : ℝ) : AddCircle (1 : ℝ))) := by
  rw [smoothnessNorm_sum_mul_rightInt hc hk h2]
  have hshift :
      (fun n : ℤ ↦ ((∑ r : Fin d, (k r : ℝ) * malcevMul c g₀ (g₁ n) r : ℝ) : AddCircle (1 : ℝ))) =
      fun n : ℤ ↦ ((∑ r : Fin d, (k r : ℝ) * g₁ n r : ℝ) : AddCircle (1 : ℝ)) +
        ((∑ r : Fin d, (k r : ℝ) * g₀ r : ℝ) : AddCircle (1 : ℝ)) := by
    funext n
    have hlin := sum_mul_malcevMul_of_isCoordHorizChar (A := ℝ) hc.strict hk g₀ (g₁ n)
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at hlin
    rw [hlin, add_comm, QuotientAddGroup.mk_add]
  have hsm_const :
      smoothnessNorm s N
        (fun n ↦ ((∑ r : Fin d, (k r : ℝ) * g₁ n r : ℝ) : AddCircle (1 : ℝ))) =
      smoothnessNorm s N
        (fun n ↦ ((∑ r : Fin d, (k r : ℝ) * malcevMul c g₀ (g₁ n) r : ℝ) :
          AddCircle (1 : ℝ))) := by
    rw [hshift, smoothnessNorm_add_const]
  rw [hsm_const]
  exact smoothnessNorm_sum_mul_rightInt hc hk (γ := fun _ ↦ γ₀) h1

/-- Normalizes `(g, F)` to a mean-zero, bounded-by-1, origin-shifted, degree-1-normalized pair
`(g₂, F₂)` preserving horizontal smoothness norms. -/
private lemma coord_dichotomy_normalize {s d N E_ls : ℕ} {Q δ B L C_ls : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} {g : ℤ → Fin d → ℝ} {F : (Fin d → ℝ) → ℂ}
    (hc : IsCoordMalcev s d Q deg c) (hlat : IsCoordLattice c) (hg : IsCoordPolySeq deg c g)
    (hδ0 : 0 < δ) (hN : 1 ≤ N) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hF_cont : Continuous F) (hF_per : IsRightIntPeriodic c F)
    (hF_bd : ∀ x, ‖F x‖ ≤ B) (hF_lip : IsLeftMalcevLip c L F)
    (hfail : δ * (B + L) <
      ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (g (n : ℤ)) - ∫ u, F u ∂unitCubeMeasure d‖)
    (hC_ls1 : 1 ≤ C_ls)
    (hls_lip : ∀ {s : ℕ} {Q B L : ℝ} {deg : Fin d → ℕ} {c : Fin d → Fin d → Fin d → ℝ}
      {g₀ : Fin d → ℝ} {F : (Fin d → ℝ) → ℂ},
      IsCoordMalcev s d Q deg c → (∀ r : Fin d, |g₀ r| ≤ 1) →
      0 ≤ B → (∀ x, ‖F x‖ ≤ B) → 0 ≤ L → IsLeftMalcevLip c L F →
      IsLeftMalcevLip c (2 * B + L * C_ls * Q ^ E_ls) (fun x ↦ F (malcevMul c g₀ x))) :
    ∃ (g₂ : ℤ → Fin d → ℝ) (F₂ : (Fin d → ℝ) → ℂ),
      IsCoordPolySeq deg c g₂ ∧ g₂ 0 = 0 ∧
      (∀ r : Fin d, deg r = 1 → |g₂ 1 r| ≤ 1 / 2) ∧
      Continuous F₂ ∧ IsRightIntPeriodic c F₂ ∧
      (∀ x, ‖F₂ x‖ ≤ 1) ∧ ∫ u, F₂ u ∂unitCubeMeasure d = 0 ∧
      IsLeftMalcevLip c (2 * 1 + 1 * C_ls * Q ^ E_ls) F₂ ∧
      δ / 2 < ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F₂ (g₂ (n : ℤ))‖ ∧
      ∀ k : Fin d → ℤ, IsCoordHorizChar c k →
        smoothnessNorm s N
          (fun n ↦ ((∑ r : Fin d, (k r : ℝ) * g₂ n r : ℝ) : AddCircle (1 : ℝ))) =
        smoothnessNorm s N
          (fun n ↦ ((∑ r : Fin d, (k r : ℝ) * g n r : ℝ) : AddCircle (1 : ℝ))) := by
  have hB_pos : 0 < B := by
    by_contra hle; push Not at hle
    have hB0 : B = 0 := le_antisymm hle hB
    have hF0 : F = fun _ ↦ 0 := funext fun x ↦
      norm_eq_zero.mp (le_antisymm (hB0 ▸ hF_bd x) (norm_nonneg _))
    rw [hF0] at hfail
    simp only [Finset.sum_const_zero, mul_zero, integral_zero, sub_self, norm_zero] at hfail
    linarith [mul_nonneg (le_of_lt hδ0) (add_nonneg hB hL)]
  let S_norm : ℝ := 2 * (B + L)
  have hS_pos : 0 < S_norm := by dsimp only [S_norm]; linarith
  let I_F : ℂ := ∫ u, F u ∂unitCubeMeasure d
  have hIF_bd : ‖I_F‖ ≤ B := by
    dsimp only [I_F]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ u, ‖F u‖ ∂unitCubeMeasure d
      _ ≤ ∫ _u, B ∂unitCubeMeasure d :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const B)
            (ae_of_all _ hF_bd)
      _ = B := by simp
  let F₁ : (Fin d → ℝ) → ℂ := fun x ↦ ((S_norm : ℝ) : ℂ)⁻¹ * (F x - I_F)
  have hF₁_cont : Continuous F₁ := continuous_const.mul (hF_cont.sub continuous_const)
  have hF₁_per : IsRightIntPeriodic c F₁ := fun x γ ↦ by dsimp only [F₁]; rw [hF_per x γ]
  have hF₁_bd (x : Fin d → ℝ) : ‖F₁ x‖ ≤ 1 := by
    dsimp only [F₁]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hS_pos]
    have hsub : ‖F x - I_F‖ ≤ S_norm := by
      calc ‖F x - I_F‖ ≤ ‖F x‖ + ‖I_F‖ := norm_sub_le _ _
        _ ≤ B + B := add_le_add (hF_bd x) hIF_bd
        _ ≤ S_norm := by dsimp only [S_norm]; linarith
    calc S_norm⁻¹ * ‖F x - I_F‖ ≤ S_norm⁻¹ * S_norm :=
          mul_le_mul_of_nonneg_left hsub (by positivity)
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hS_pos)
  have hF₁_int : ∫ u, F₁ u ∂unitCubeMeasure d = 0 := by
    dsimp only [F₁]
    have hintF : Integrable F (unitCubeMeasure d) :=
      Integrable.of_bound hF_cont.aestronglyMeasurable B (ae_of_all _ hF_bd)
    rw [integral_const_mul, integral_sub hintF (integrable_const I_F), integral_const]
    simp [I_F]
  have hF₁_lip : IsLeftMalcevLip c 1 F₁ := by
    intro ε x; dsimp only [F₁]
    rw [← mul_sub, sub_sub_sub_cancel_right, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hS_pos]
    calc S_norm⁻¹ * ‖F (malcevMul c ε x) - F x‖
      _ ≤ S_norm⁻¹ * (L * ∑ r : Fin d, |ε r|) :=
          mul_le_mul_of_nonneg_left (hF_lip ε x) (by positivity)
      _ = (L / S_norm) * ∑ r : Fin d, |ε r| := by ring
      _ ≤ 1 * ∑ r : Fin d, |ε r| := by
          refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          rw [div_le_one hS_pos]; dsimp only [S_norm]; linarith
  have havg₁ : δ / 2 < ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F₁ (g (n : ℤ))‖ := by
    have heq : (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F₁ (g (n : ℤ)) =
        ((S_norm : ℝ) : ℂ)⁻¹ * ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (g (n : ℤ)) - I_F) := by
      dsimp only [F₁]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
        Nat.add_sub_cancel, nsmul_eq_mul]
      have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hNc]
    rw [heq, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hS_pos]
    have h1 := mul_lt_mul_of_pos_left hfail (inv_pos.mpr hS_pos)
    have h2 : S_norm⁻¹ * (δ * (B + L)) = δ / 2 := by
      dsimp only [S_norm]
      have hBL : B + L ≠ 0 := by linarith
      field_simp [hBL]
    linarith
  obtain ⟨g₀, γ₀, g₁, hg₀_box, hg₁, hg₁0, hg₁_rel⟩ := exists_coordPolySeq_zero_origin hc hg
  obtain ⟨g₂, γ₁, hg₂, hg₂0, hg₂_deg1, hg₂_rel⟩ := exists_coordPolySeq_deg1_normalized hc hg₁ hg₁0
  let F₂ : (Fin d → ℝ) → ℂ := fun x ↦ F₁ (malcevMul c g₀ x)
  have hg₀_abs (r : Fin d) : |g₀ r| ≤ 1 := by
    have h := hg₀_box r; rw [abs_of_nonneg h.1]; linarith
  have hF₂_lip : IsLeftMalcevLip c (2 * 1 + 1 * C_ls * Q ^ E_ls) F₂ :=
    hls_lip hc hg₀_abs zero_le_one hF₁_bd zero_le_one hF₁_lip
  have hL₂_nn : 0 ≤ 2 * 1 + 1 * C_ls * Q ^ E_ls := by
    have hQ1 : (0 : ℝ) ≤ Q := by linarith [hc.2.2.1]
    have : 0 ≤ C_ls := by linarith
    positivity
  have hF₂_cont : Continuous F₂ := hF₂_lip.continuous hc hL₂_nn
  have hF₂_per : IsRightIntPeriodic c F₂ := fun x γ ↦ by
    dsimp only [F₂]; rw [← hc.malcevMul_assoc_real, hF₁_per]
  have hF₂_int : ∫ u, F₂ u ∂unitCubeMeasure d = 0 := by
    dsimp only [F₂]
    rw [integral_unitCubeMeasure_malcevMul_left hc.strict hF₁_per
      hF₁_cont.aestronglyMeasurable g₀, hF₁_int]
  have hF₂_eval (n : ℤ) : F₂ (g₂ n) = F₁ (g n) := by
    dsimp only [F₂]
    rw [hg₂_rel n, ← hc.malcevMul_assoc_real, hg₁_rel n, hc.malcevMul_assoc_real]
    obtain ⟨γ_tot, hγ_tot⟩ := hlat.exists_mul γ₀ (γ₁ n)
    have hcast : malcevMul c (fun r ↦ (γ₀ r : ℝ)) (fun r ↦ (γ₁ n r : ℝ)) =
        fun r ↦ (γ_tot r : ℝ) := hγ_tot
    rw [hcast, hF₁_per]
  exact ⟨g₂, F₂, hg₂, hg₂0, hg₂_deg1, hF₂_cont, hF₂_per, fun x ↦ hF₁_bd _, hF₂_int, hF₂_lip,
    by simpa only [hF₂_eval] using havg₁,
    fun k hk ↦ smoothnessNorm_shift_eq hc hk hg₁_rel hg₂_rel⟩

/-- Bundled Case B2 induction step hypothesis for all degree-`≥ 2` coordinates at exponent
`C_B2`. -/
private def HasCaseB2Step (s d₁ C_B2 : ℕ) (deg : Fin (d₁ + 1) → ℕ) : Prop :=
  ∀ (r_star : Fin (d₁ + 1)), 2 ≤ deg r_star →
    ∀ {Q δ_F L M_m M_ap R : ℝ} {N q_tot : ℕ}
      {c : Fin (d₁ + 1) → Fin (d₁ + 1) → Fin (d₁ + 1) → ℝ}
      {g : ℤ → Fin (d₁ + 1) → ℝ} {F : (Fin (d₁ + 1) → ℝ) → ℂ}
      {m : Fin (d₁ + 1) → ℤ} {β : ℕ → ℝ} {a : ℕ → ℤ},
      IsCoordMalcev s (d₁ + 1) Q deg c → IsCoordLattice c → IsCoordPolySeq deg c g →
      Continuous F → IsRightIntPeriodic c F → (∀ x, ‖F x‖ ≤ 1) →
      ∫ u, F u ∂unitCubeMeasure (d₁ + 1) = 0 → IsLeftMalcevLip c L F →
      IsCoordHorizChar c m → m r_star ≠ 0 →
      (∀ i : Fin (d₁ + 1), r_star < i → m i = 0) →
      (∀ n : ℤ, ∑ i : Fin (d₁ + 1), (m i : ℝ) * g n i =
        ∑ j ∈ Finset.range (deg r_star + 1), ((Ring.choose n j : ℤ) : ℝ) * β j) →
      0 < δ_F → δ_F ≤ 1 → 1 ≤ N → 1 ≤ L → 1 ≤ M_m →
      (∀ i : Fin (d₁ + 1), |(m i : ℝ)| ≤ M_m) → 1 ≤ q_tot → 1 ≤ M_ap →
      2 ≤ R → Q ≤ R → 1 / δ_F ≤ R → L ≤ R → M_m ≤ R → (q_tot : ℝ) ≤ R → M_ap ≤ R →
      (∀ j ∈ Finset.Icc 2 (deg r_star),
        |β j - (a j : ℝ) / (q_tot : ℝ)| ≤ M_ap / (N : ℝ) ^ j) →
      δ_F < ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (g (n : ℤ))‖ →
      ∃ k : Fin (d₁ + 1) → ℤ, k ≠ 0 ∧ IsCoordHorizChar c k ∧
        (∀ r : Fin (d₁ + 1), |(k r : ℝ)| ≤ R ^ C_B2) ∧
        smoothnessNorm s N
          (fun n ↦ ((∑ r : Fin (d₁ + 1), (k r : ℝ) * g n r : ℝ) : AddCircle (1 : ℝ))) ≤
            R ^ C_B2

/-- Bundled Case A bracket obstruction hypothesis at exponent `C_br`. -/
private def HasCaseABracket (s d₁ C_br : ℕ) : Prop :=
  ∀ {H N : ℕ} {Q ρ M_k M_sm : ℝ} {deg : Fin (d₁ + 1) → ℕ}
    {c : Fin (d₁ + 1) → Fin (d₁ + 1) → Fin (d₁ + 1) → ℝ}
    {g : ℤ → Fin (d₁ + 1) → ℝ} {k_sq : Fin (joinQuotDim deg + 1) → ℤ} {S : Finset ℕ},
    IsCoordMalcev s (d₁ + 1) Q deg c → (h2 : ∃ r : Fin (d₁ + 1), 2 ≤ deg r) →
    IsCoordPolySeq deg c g → g 0 = 0 →
    (∀ r : Fin (d₁ + 1), deg r = 1 → |g 1 r| ≤ 1 / 2) →
    IsCoordHorizChar (cJoin deg h2 c) k_sq → 1 ≤ M_k → (∀ a, |(k_sq a : ℝ)| ≤ M_k) →
    (∃ i₀ j₀ : Fin (d₁ + 1), joinBilinearB c (joinCharM deg h2 k_sq) i₀ j₀ ≠ 0) →
    1 ≤ H → 1 ≤ N → 0 < ρ → ρ ≤ 1 → 1 ≤ M_sm → S ⊆ Finset.Icc 1 H →
    ρ * (H : ℝ) ≤ (S.card : ℝ) →
    (∀ h ∈ S, smoothnessNorm s N
      (fun n ↦ ((∑ a : Fin (joinQuotDim deg + 1),
        (k_sq a : ℝ) * gJoinSeq deg h2 c g (h : ℤ) n a : ℝ) : AddCircle (1 : ℝ))) ≤ M_sm) →
    ∃ k : Fin (d₁ + 1) → ℤ, k ≠ 0 ∧ IsCoordHorizChar c k ∧
      (∀ r : Fin (d₁ + 1), |(k r : ℝ)| ≤
        Q ^ ((d₁ + 1) ^ 3) * (((d₁ + 1 : ℕ) : ℝ) * M_k * Q) *
          (2 * (((d₁ + 1 : ℕ) : ℝ) ^ 2 * M_k * Q) / ρ) ^ C_br) ∧
      smoothnessNorm s N
        (fun n ↦ ((∑ r : Fin (d₁ + 1), (k r : ℝ) * g n r : ℝ) : AddCircle (1 : ℝ))) ≤
        Q ^ ((d₁ + 1) ^ 3) * (((N : ℝ) / (H : ℝ)) + 1) *
          (2 * (((d₁ + 1 : ℕ) : ℝ) ^ 2 * M_k * Q) / ρ) ^ C_br * M_sm

/-- Bundled Lipschitz constant bound for `FJoin`. -/
private def HasFJoinLip (d₁ E_fj : ℕ) (C_fj : ℝ) : Prop :=
  ∀ (s : ℕ) (Q : ℝ) (deg : Fin (d₁ + 1) → ℕ)
    (c : Fin (d₁ + 1) → Fin (d₁ + 1) → Fin (d₁ + 1) → ℝ),
    IsCoordMalcev s (d₁ + 1) Q deg c →
    ∀ (h2 : ∃ r : Fin (d₁ + 1), 2 ≤ deg r) (g : ℤ → Fin (d₁ + 1) → ℝ) (h : ℤ)
    (F : (Fin (d₁ + 1) → ℝ) → ℂ) (B L : ℝ),
    0 ≤ B → 0 ≤ L → (∀ x, ‖F x‖ ≤ B) → IsLeftMalcevLip c L F →
    IsLeftMalcevLip (cJoin deg h2 c) (C_fj * Q ^ E_fj * (B ^ 2 + B * L))
      (FJoin deg h2 c g h F)

/-- Three-way dispatch (Case B1 / Case A / Case B2) once a single joining horizontal character
`k_sq` and dense shift set `S' ⊆ Icc 1 H` have been pigeonholed. -/
private lemma coord_dichotomy_dispatch
    {s d₁ N H h₀ C_B2 C_br E_L2 E_MJ E_rho E_alpha E_s32 E_caseA E_RB2 C_nz : ℕ}
    {Q δ δ₀ L₂ M_J ρ R : ℝ}
    {deg : Fin (d₁ + 1) → ℕ} {c : Fin (d₁ + 1) → Fin (d₁ + 1) → Fin (d₁ + 1) → ℝ}
    {g₂ : ℤ → Fin (d₁ + 1) → ℝ} {F₂ : (Fin (d₁ + 1) → ℝ) → ℂ}
    {k_sq : Fin (joinQuotDim deg + 1) → ℤ} {S' : Finset ℕ}
    (hc : IsCoordMalcev s (d₁ + 1) Q deg c) (hlat : IsCoordLattice c)
    (hg₂ : IsCoordPolySeq deg c g₂) (hg₂0 : g₂ 0 = 0)
    (hg₂_deg1 : ∀ r : Fin (d₁ + 1), deg r = 1 → |g₂ 1 r| ≤ 1 / 2)
    (h2 : ∃ r : Fin (d₁ + 1), 2 ≤ deg r)
    (hB2_fn : HasCaseB2Step s d₁ C_B2 deg) (hcaseA : HasCaseABracket s d₁ C_br)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδ₀_eq : δ₀ = δ / 2)
    (hN : 1 ≤ N) (hH1 : 1 ≤ H) (hHN : H ≤ N) (hL₂1 : 1 ≤ L₂) (hMJ1 : 1 ≤ M_J)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hR2 : 2 ≤ R) (hQR : Q ≤ R) (hδR : 1 / δ ≤ R)
    (hL₂_le_R : L₂ ≤ R ^ E_L2) (hMJ_le : M_J ≤ R ^ E_MJ) (hρ_inv : 1 / ρ ≤ R ^ E_rho)
    (hNH_le : (N : ℝ) / (H : ℝ) ≤ R ^ (1 + E_alpha))
    (hbase_s32 : (32 * ((s : ℝ) + 2) / ρ) * ((N : ℝ) / (H : ℝ)) ≤
      R ^ (E_s32 + E_rho + 1 + E_alpha))
    (hH_lb : 32 ≤ ρ * (H : ℝ))
    (hN_lb : 64 * (((s : ℝ) + 1) * (M_J *
      ((32 * ((s : ℝ) + 2) / ρ) * ((N : ℝ) / (H : ℝ))) ^ s)) ≤ ρ * (N : ℝ))
    (hF₂_cont : Continuous F₂) (hF₂_per : IsRightIntPeriodic c F₂)
    (hF₂_bd : ∀ x, ‖F₂ x‖ ≤ 1) (hF₂_int : ∫ u, F₂ u ∂unitCubeMeasure (d₁ + 1) = 0)
    (hF₂_lip : IsLeftMalcevLip c L₂ F₂)
    (havg₂ : δ₀ < ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F₂ (g₂ (n : ℤ))‖)
    (hksq_ne : k_sq ≠ 0) (hksq_char : IsCoordHorizChar (cJoin deg h2 c) k_sq)
    (hksq_bd : ∀ a : Fin (joinQuotDim deg + 1), |(k_sq a : ℝ)| ≤ M_J)
    (hS'_sub : S' ⊆ Finset.Icc 1 H) (hS'_card : ρ * (H : ℝ) ≤ (S'.card : ℝ))
    (hS'_sm : ∀ h ∈ S', smoothnessNorm s N
      (fun n ↦ ((∑ a : Fin (joinQuotDim deg + 1),
        (k_sq a : ℝ) * gJoinSeq deg h2 c g₂ (h : ℤ) n a : ℝ) : AddCircle (1 : ℝ))) ≤ M_J)
    (hh₀ : h₀ ∈ S')
    (hE_caseA : (d₁ + 1) ^ 3 + (2 + E_alpha) + (4 + E_MJ + E_rho) * C_br + E_MJ + 2 ≤ E_caseA)
    (hE_caseA_bd : (d₁ + 1) ^ 3 + (2 + E_MJ) + (4 + E_MJ + E_rho) * C_br ≤ E_caseA)
    (hERB2_2 : 2 ≤ E_RB2) (hERB2_L2 : E_L2 ≤ E_RB2) (hERB2_MJ : E_MJ ≤ E_RB2)
    (hERB2_q : s * (2 + E_rho) ≤ E_RB2)
    (hERB2_ap : E_MJ + s * (E_s32 + E_rho + 1 + E_alpha) ≤ E_RB2)
    (hC_MJ : E_MJ ≤ C_nz) (hC_A : E_caseA ≤ C_nz) (hC_B2 : E_RB2 * C_B2 ≤ C_nz) :
    ∃ k : Fin (d₁ + 1) → ℤ, k ≠ 0 ∧ IsCoordHorizChar c k ∧
      (∀ r : Fin (d₁ + 1), |(k r : ℝ)| ≤ R ^ C_nz) ∧
      smoothnessNorm s N
        (fun n ↦ ((∑ r : Fin (d₁ + 1), (k r : ℝ) * g₂ n r : ℝ) : AddCircle (1 : ℝ))) ≤
          R ^ C_nz := by
  have hR1 : (1 : ℝ) ≤ R := by linarith
  have hQ0 : (0 : ℝ) ≤ Q := by linarith [hc.2.2.1]
  have hdR : ((d₁ + 1 : ℕ) : ℝ) ≤ R := hc.2.2.2.1.trans hQR
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have hδ₀0 : 0 < δ₀ := by rw [hδ₀_eq]; linarith
  have hδ₀1 : δ₀ ≤ 1 := by rw [hδ₀_eq]; linarith
  let m : Fin (d₁ + 1) → ℤ := joinCharM deg h2 k_sq
  by_cases hm0 : m = 0
  · obtain ⟨k, hk_ne, hk_char, hk_bd, hk_sm⟩ :=
      case_B1_obstruction hc h2 hg₂ hg₂0 hksq_ne hksq_char hksq_bd hm0 (h₀ : ℤ) (hS'_sm h₀ hh₀)
    have hpow : R ^ E_MJ ≤ R ^ C_nz := pow_le_pow_right₀ hR1 hC_MJ
    exact ⟨k, hk_ne, hk_char, fun r ↦ (hk_bd r).trans (hMJ_le.trans hpow),
      hk_sm.trans (hMJ_le.trans hpow)⟩
  · by_cases hcaseA_cond : ∃ i₀ j₀ : Fin (d₁ + 1), joinBilinearB c m i₀ j₀ ≠ 0
    · obtain ⟨k, hk_ne, hk_char, hk_bd, hk_sm⟩ :=
        hcaseA hc h2 hg₂ hg₂0 hg₂_deg1 hksq_char hMJ1 hksq_bd hcaseA_cond
          hH1 hN hρ0 hρ1 hMJ1 hS'_sub hS'_card hS'_sm
      have hbr_base :
          2 * (((d₁ + 1 : ℕ) : ℝ) ^ 2 * M_J * Q) / ρ ≤ R ^ (4 + E_MJ + E_rho) := by
        have heq : 2 * (((d₁ + 1 : ℕ) : ℝ) ^ 2 * M_J * Q) / ρ =
            2 * ((d₁ + 1 : ℕ) : ℝ) ^ 2 * Q * M_J * (1 / ρ) := by ring
        rw [heq]
        calc 2 * ((d₁ + 1 : ℕ) : ℝ) ^ 2 * Q * M_J * (1 / ρ)
          _ ≤ R * R ^ 2 * R * R ^ E_MJ * R ^ E_rho :=
              mul_le_mul
                (mul_le_mul
                  (mul_le_mul (mul_le_mul hR2 (pow_le_pow_left₀ (Nat.cast_nonneg _) hdR 2)
                    (by positivity) (by positivity)) hQR (by positivity) (by positivity))
                  hMJ_le (by positivity) (by positivity))
                hρ_inv (by positivity) (by positivity)
          _ = R ^ (4 + E_MJ + E_rho) := by
              have : R * R ^ 2 * R * R ^ E_MJ * R ^ E_rho =
                  R ^ 4 * R ^ E_MJ * R ^ E_rho := by ring
              rw [this, ← pow_add, ← pow_add]
      have hbr_pow :
          (2 * (((d₁ + 1 : ℕ) : ℝ) ^ 2 * M_J * Q) / ρ) ^ C_br ≤
            R ^ ((4 + E_MJ + E_rho) * C_br) := by
        calc _ ≤ (R ^ (4 + E_MJ + E_rho)) ^ C_br := pow_le_pow_left₀ (by positivity) hbr_base C_br
          _ = R ^ ((4 + E_MJ + E_rho) * C_br) := by rw [← pow_mul]
      have hpow_A : R ^ E_caseA ≤ R ^ C_nz := pow_le_pow_right₀ hR1 hC_A
      refine ⟨k, hk_ne, hk_char, fun r ↦ (hk_bd r).trans ?_, hk_sm.trans ?_⟩
      · calc Q ^ ((d₁ + 1) ^ 3) * (((d₁ + 1 : ℕ) : ℝ) * M_J * Q) *
              (2 * (((d₁ + 1 : ℕ) : ℝ) ^ 2 * M_J * Q) / ρ) ^ C_br
          _ ≤ R ^ ((d₁ + 1) ^ 3) * (R * R ^ E_MJ * R) *
                R ^ ((4 + E_MJ + E_rho) * C_br) :=
              mul_le_mul
                (mul_le_mul (pow_le_pow_left₀ hQ0 hQR _)
                  (mul_le_mul (mul_le_mul hdR hMJ_le (by positivity) (by positivity))
                    hQR (by positivity) (by positivity))
                  (by positivity) (by positivity))
                hbr_pow (by positivity) (by positivity)
          _ = R ^ ((d₁ + 1) ^ 3 + (2 + E_MJ) + (4 + E_MJ + E_rho) * C_br) := by
              have : R ^ ((d₁ + 1) ^ 3) * (R * R ^ E_MJ * R) *
                    R ^ ((4 + E_MJ + E_rho) * C_br) =
                  R ^ ((d₁ + 1) ^ 3) * R ^ (2 + E_MJ) *
                    R ^ ((4 + E_MJ + E_rho) * C_br) := by rw [pow_add]; ring
              rw [this, ← pow_add, ← pow_add]
          _ ≤ R ^ E_caseA := pow_le_pow_right₀ hR1 hE_caseA_bd
          _ ≤ R ^ C_nz := hpow_A
      · have hNH1 : (N : ℝ) / (H : ℝ) + 1 ≤ R ^ (2 + E_alpha) := by
          have h1 : 1 ≤ R ^ (1 + E_alpha) := one_le_pow₀ hR1
          calc (N : ℝ) / (H : ℝ) + 1 ≤ 2 * R ^ (1 + E_alpha) := by linarith
            _ ≤ R * R ^ (1 + E_alpha) := mul_le_mul_of_nonneg_right hR2 (by positivity)
            _ = R ^ (2 + E_alpha) := by rw [← pow_succ']; congr 1; omega
        calc Q ^ ((d₁ + 1) ^ 3) * ((N : ℝ) / (H : ℝ) + 1) *
              (2 * (((d₁ + 1 : ℕ) : ℝ) ^ 2 * M_J * Q) / ρ) ^ C_br * M_J
          _ ≤ R ^ ((d₁ + 1) ^ 3) * R ^ (2 + E_alpha) *
                R ^ ((4 + E_MJ + E_rho) * C_br) * R ^ E_MJ :=
              mul_le_mul
                (mul_le_mul
                  (mul_le_mul (pow_le_pow_left₀ hQ0 hQR _) hNH1 (by positivity) (by positivity))
                  hbr_pow (by positivity) (by positivity))
                hMJ_le (by positivity) (by positivity)
          _ = R ^ ((d₁ + 1) ^ 3 + (2 + E_alpha) + (4 + E_MJ + E_rho) * C_br + E_MJ) := by
              rw [← pow_add, ← pow_add, ← pow_add]
          _ ≤ R ^ E_caseA := pow_le_pow_right₀ hR1 (by omega)
          _ ≤ R ^ C_nz := hpow_A
    · push Not at hcaseA_cond
      obtain ⟨hm_char, r_star, β, q_tot, a, hm_r, hmax_r, hr_deg2, _, hGm,
        hq1, hq_le, happrox⟩ :=
        case_B2_vinogradov_coeffs hc h2 hg₂ hg₂0 hksq_char hm0 hcaseA_cond
          hH1 hHN hρ0 hρ1 hMJ1 hS'_sub hS'_card hH_lb hN_lb hS'_sm
      let M_ap : ℝ := M_J * ((32 * ((s : ℝ) + 2) / ρ) * ((N : ℝ) / (H : ℝ))) ^ s
      have hMap1 : 1 ≤ M_ap := by
        dsimp only [M_ap]
        have hNH_ge1 : 1 ≤ (N : ℝ) / (H : ℝ) := (one_le_div hH_pos).mpr (by exact_mod_cast hHN)
        have h32_ge1 : 1 ≤ 32 * ((s : ℝ) + 2) / ρ := by rw [one_le_div hρ0]; linarith
        exact one_le_mul_of_one_le_of_one_le hMJ1
          (one_le_pow₀ (one_le_mul_of_one_le_of_one_le h32_ge1 hNH_ge1))
      have hm_bd (i : Fin (d₁ + 1)) : |(m i : ℝ)| ≤ M_J := by
        dsimp only [m]; rw [joinCharM_apply]; split_ifs
        · exact hksq_bd _
        · simp; linarith
      let R_B2 : ℝ := R ^ E_RB2
      have hRB2_ge2 : 2 ≤ R_B2 := by
        calc (2 : ℝ) ≤ R := hR2
          _ = R ^ 1 := (pow_one R).symm
          _ ≤ R ^ E_RB2 := pow_le_pow_right₀ hR1 (by omega)
      have hQ_RB2 : Q ≤ R_B2 :=
        hQR.trans (by simpa [pow_one] using pow_le_pow_right₀ hR1 (by omega : 1 ≤ E_RB2))
      have hδ0_RB2 : 1 / δ₀ ≤ R_B2 := by
        have h1 : 1 / δ₀ ≤ R ^ 2 := by
          rw [hδ₀_eq]
          calc 1 / (δ / 2) = 2 * (1 / δ) := by ring
            _ ≤ R * R := mul_le_mul hR2 hδR (by positivity) (by positivity)
            _ = R ^ 2 := (sq R).symm
        exact h1.trans (pow_le_pow_right₀ hR1 hERB2_2)
      have hL2_RB2 : L₂ ≤ R_B2 := hL₂_le_R.trans (pow_le_pow_right₀ hR1 hERB2_L2)
      have hMJ_RB2 : M_J ≤ R_B2 := hMJ_le.trans (pow_le_pow_right₀ hR1 hERB2_MJ)
      have hq_RB2 : (q_tot : ℝ) ≤ R_B2 := by
        have h4 : (4 : ℝ) ≤ R ^ 2 :=
          (show (4 : ℝ) = 2 ^ 2 by norm_num).le.trans (pow_le_pow_left₀ zero_le_two hR2 2)
        have hbase : 4 / ρ ≤ R ^ (2 + E_rho) := by
          calc 4 / ρ = 4 * (1 / ρ) := by ring
            _ ≤ R ^ 2 * R ^ E_rho := mul_le_mul h4 hρ_inv (by positivity) (by positivity)
            _ = R ^ (2 + E_rho) := by rw [← pow_add]
        calc (q_tot : ℝ) ≤ (4 / ρ) ^ s := hq_le
          _ ≤ (R ^ (2 + E_rho)) ^ s := pow_le_pow_left₀ (by positivity) hbase s
          _ = R ^ (s * (2 + E_rho)) := by rw [← pow_mul, mul_comm]
          _ ≤ R_B2 := pow_le_pow_right₀ hR1 hERB2_q
      have hMap_RB2 : M_ap ≤ R_B2 := by
        calc M_ap ≤ R ^ E_MJ * (R ^ (E_s32 + E_rho + 1 + E_alpha)) ^ s :=
              mul_le_mul hMJ_le (pow_le_pow_left₀ (by positivity) hbase_s32 s)
                (by positivity) (by positivity)
          _ = R ^ (E_MJ + s * (E_s32 + E_rho + 1 + E_alpha)) := by
              rw [← pow_mul, mul_comm _ s, ← pow_add]
          _ ≤ R_B2 := pow_le_pow_right₀ hR1 hERB2_ap
      obtain ⟨k, hk_ne, hk_char, hk_bd, hk_sm⟩ :=
        hB2_fn r_star hr_deg2 hc hlat hg₂ hF₂_cont hF₂_per hF₂_bd hF₂_int hF₂_lip
          hm_char hm_r hmax_r hGm hδ₀0 hδ₀1 hN hL₂1 hMJ1 hm_bd hq1 hMap1
          hRB2_ge2 hQ_RB2 hδ0_RB2 hL2_RB2 hMJ_RB2 hq_RB2 hMap_RB2 happrox havg₂
      have hpow_B2 : R_B2 ^ C_B2 ≤ R ^ C_nz := by
        dsimp only [R_B2]; rw [← pow_mul]; exact pow_le_pow_right₀ hR1 hC_B2
      exact ⟨k, hk_ne, hk_char, fun r ↦ (hk_bd r).trans hpow_B2, hk_sm.trans hpow_B2⟩

/-- Van der Corput joining + character-box pigeonhole step: given a dense set of shifts `h ∈ [1, H]`
with large shifted correlations for vertical mode `Fk`, applies the joining quotient IH and
pigeonholes a common horizontal character `k_sq` on the joining nilmanifold. -/
private lemma coord_dichotomy_join_pigeonhole
    {s d₁ N H C_join E_fj : ℕ} {Q δ_k L₂ ρ₀ L_J δ_J M_J ρ C_fj : ℝ}
    {deg : Fin (d₁ + 1) → ℕ} {c : Fin (d₁ + 1) → Fin (d₁ + 1) → Fin (d₁ + 1) → ℝ}
    {g₂ : ℤ → Fin (d₁ + 1) → ℝ} {Fk : (Fin (d₁ + 1) → ℝ) → ℂ} {k_mode : ℤ}
    (hc : IsCoordMalcev s (d₁ + 1) Q deg c) (hlat : IsCoordLattice c)
    (hg₂ : IsCoordPolySeq deg c g₂) (hg₂0 : g₂ 0 = 0)
    (h2 : ∃ r : Fin (d₁ + 1), 2 ≤ deg r) (h2_last : 2 ≤ deg (Fin.last d₁))
    (hd_J : 1 ≤ joinQuotDim deg)
    (hC_join : CoordDichotomyForDeg s (joinQuotDim deg) (degQuot (degJoin deg h2)) C_join)
    (hfj_lip : HasFJoinLip d₁ E_fj C_fj)
    (hN : 1 ≤ N) (hL₂1 : 1 ≤ L₂)
    (hL_J0 : 0 ≤ L_J) (hLJ_eq : L_J = C_fj * Q ^ E_fj * ((1 : ℝ) ^ 2 + 1 * L₂))
    (hδJ0 : 0 < δ_J) (hδJ1 : δ_J ≤ 1) (hδJ_eq : δ_J = ρ₀ / (1 + L_J))
    (hMJ1 : 1 ≤ M_J) (hMJ_eq : M_J = (2 * Q / δ_J) ^ C_join)
    (hρ_eq : ρ = ρ₀ / (3 * M_J) ^ (joinQuotDim deg))
    (hρ₀_eq : ρ₀ = δ_k ^ 2 / 8) (hH_lb : 32 ≤ ρ * (H : ℝ))
    (hFk_cont : Continuous Fk) (hFk_per : IsRightIntPeriodic c Fk)
    (hFk_bd : ∀ x, ‖Fk x‖ ≤ 1) (hFk_lip : IsLeftMalcevLip c L₂ Fk)
    (hk0 : k_mode ≠ 0)
    (hFk_freq : ∀ (x : Fin (d₁ + 1) → ℝ) (t : ℝ),
      Fk (Function.update x (Fin.last d₁) (x (Fin.last d₁) + t)) =
        charExp ((((k_mode : ℝ) * t : ℝ) : AddCircle (1 : ℝ))) * Fk x)
    (hS_card :
      (δ_k ^ 2 / 8) * (H : ℝ) ≤
        (((Finset.Icc 1 H).filter fun h : ℕ ↦
          δ_k ^ 2 / 8 <
            ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
              Fk (g₂ ((n : ℤ) + (h : ℤ))) * star (Fk (g₂ (n : ℤ)))‖).card : ℝ)) :
    let d_J := joinQuotDim deg
    ∃ (k_sq : Fin (d_J + 1) → ℤ) (S' : Finset ℕ),
      k_sq ≠ 0 ∧ IsCoordHorizChar (cJoin deg h2 c) k_sq ∧
      (∀ a : Fin (d_J + 1), |(k_sq a : ℝ)| ≤ M_J) ∧
      S' ⊆ Finset.Icc 1 H ∧ ρ * (H : ℝ) ≤ (S'.card : ℝ) ∧
      (∀ h ∈ S', smoothnessNorm s N
        (fun n ↦ ((∑ a : Fin (d_J + 1),
          (k_sq a : ℝ) * gJoinSeq deg h2 c g₂ (h : ℤ) n a : ℝ) : AddCircle (1 : ℝ))) ≤ M_J) ∧
      S'.Nonempty := by
  intro d_J
  have hlast : ∀ i : Fin (d₁ + 1), i ≤ Fin.last d₁ := fun i ↦ Fin.le_last i
  let S : Finset ℕ := (Finset.Icc 1 H).filter fun h : ℕ ↦
    δ_k ^ 2 / 8 <
      ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
        Fk (g₂ ((n : ℤ) + (h : ℤ))) * star (Fk (g₂ (n : ℤ)))‖
  have hS_sub : S ⊆ Finset.Icc 1 H := Finset.filter_subset _ _
  have hjoin_all (h : ℕ) :
      ∃ k_q : Fin d_J → ℤ,
        (h ∈ S →
          k_q ≠ 0 ∧
          IsCoordHorizChar (cQuot (cJoin deg h2 c)) k_q ∧
          (∀ a : Fin d_J, |(k_q a : ℝ)| ≤ M_J) ∧
          smoothnessNorm s N
            (fun n ↦ ((∑ a : Fin d_J,
              (k_q a : ℝ) * gJoinSeq deg h2 c g₂ (h : ℤ) n a.castSucc : ℝ) :
              AddCircle (1 : ℝ))) ≤ M_J) := by
    by_cases hh : h ∈ S
    · have hh_avg : ρ₀ < ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
          Fk (g₂ ((n : ℤ) + (h : ℤ))) * star (Fk (g₂ (n : ℤ)))‖ := by
        rw [hρ₀_eq]; exact (Finset.mem_filter.mp hh).2
      let FJ := FJoin deg h2 c g₂ (h : ℤ) Fk
      have hFJ_cont : Continuous FJ := continuous_FJoin hc h2 g₂ (h : ℤ) hFk_cont
      have hFJ_per : IsRightIntPeriodic (cJoin deg h2 c) FJ :=
        FJoin_rightIntPeriodic hc hlat h2 g₂ (h : ℤ) hFk_per
      have hFJ_bd (w : Fin (d_J + 1) → ℝ) : ‖FJ w‖ ≤ 1 :=
        (norm_FJoin_le deg h2 c g₂ (h : ℤ) zero_le_one hFk_bd w).trans_eq (one_pow 2)
      have hFJ_inv (w : Fin (d_J + 1) → ℝ) (t : ℝ) :
          FJ (Function.update w (Fin.last d_J) (w (Fin.last d_J) + t)) = FJ w :=
        FJoin_last_inv hc hlast h2 g₂ (h : ℤ) hFk_freq w t
      have hFJ_int : ∫ w, FJ w ∂unitCubeMeasure (d_J + 1) = 0 :=
        integral_FJoin_eq_zero hc hlat hlast h2_last g₂ (h : ℤ) hFk_cont hFk_per hk0 hFk_freq
      have hFJ_lip : IsLeftMalcevLip (cJoin deg h2 c) L_J FJ := by
        rw [hLJ_eq]
        exact hfj_lip s Q deg c hc h2 g₂ (h : ℤ) Fk 1 L₂ zero_le_one (by linarith) hFk_bd hFk_lip
      have hfail_J : δ_J * (1 + L_J) <
          ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
              FQuot FJ (fun a ↦ gJoinSeq deg h2 c g₂ (h : ℤ) (n : ℤ) a.castSucc) -
            ∫ u, FQuot FJ u ∂unitCubeMeasure d_J‖ := by
        rw [integral_FQuot hFJ_cont hFJ_bd hFJ_inv, hFJ_int, sub_zero]
        have hsum_eq : ∑ n ∈ Finset.Icc 1 N,
            FQuot FJ (fun a ↦ gJoinSeq deg h2 c g₂ (h : ℤ) (n : ℤ) a.castSucc) =
            ∑ n ∈ Finset.Icc 1 N,
              Fk (g₂ ((n : ℤ) + (h : ℤ))) * star (Fk (g₂ (n : ℤ))) :=
          Finset.sum_congr rfl fun n _ ↦ by
            rw [FQuot_eq_of_last_inv hFJ_inv]
            exact FJoin_gJoinSeq hc h2 hg₂ hg₂0 hFk_per (h : ℤ) (n : ℤ)
        rw [hsum_eq, hδJ_eq, div_mul_cancel₀ ρ₀ (by positivity)]
        exact hh_avg
      have hc_join := hc.join h2
      have hlat_join := hlat.join hc h2
      obtain ⟨k_q, hkq_ne, hkq_char, hkq_bd, hkq_sm⟩ :=
        hC_join.apply (hc_join.quot hd_J) (hlat_join.quot (cJoin_strict hc h2))
          (isCoordPolySeq_gJoinSeq hc h2 hg₂ hg₂0 (h : ℤ)).quot
          hδJ0 hδJ1 hN zero_le_one hL_J0 (continuous_FQuot hFJ_cont)
          (FQuot_rightIntPeriodic (cJoin_strict hc h2) hFJ_inv hFJ_per)
          (norm_FQuot_le hFJ_bd)
          (FQuot_leftMalcevLip (cJoin_strict hc h2) hFJ_inv hFJ_lip) hfail_J
      rw [← hMJ_eq] at hkq_bd hkq_sm
      exact ⟨k_q, fun _ ↦ ⟨hkq_ne, hkq_char, hkq_bd, hkq_sm⟩⟩
    · exact ⟨0, fun h' ↦ absurd h' hh⟩
  choose k_q_of hk_q_of using hjoin_all
  obtain ⟨k_q, hkq_bd, S', hS'_sub_S, hS'_eq, hS'_card_div⟩ :=
    char_box_pigeonhole hMJ1 k_q_of (fun h hh ↦ (hk_q_of h hh).2.2.1)
  have hS'_sub : S' ⊆ Finset.Icc 1 H := hS'_sub_S.trans hS_sub
  have hS'_card : ρ * (H : ℝ) ≤ (S'.card : ℝ) := by
    have hS_card' : ρ₀ * (H : ℝ) ≤ (S.card : ℝ) := by rw [hρ₀_eq]; exact hS_card
    calc ρ * (H : ℝ) = (ρ₀ * (H : ℝ)) / (3 * M_J) ^ d_J := by rw [hρ_eq]; ring
      _ ≤ (S.card : ℝ) / (3 * M_J) ^ d_J :=
          div_le_div_of_nonneg_right hS_card' (by positivity)
      _ ≤ (S'.card : ℝ) := hS'_card_div
  have hS'_ne : S'.Nonempty := Finset.card_pos.mp (by
    have : (0 : ℝ) < (S'.card : ℝ) := by linarith
    exact_mod_cast this)
  obtain ⟨h₀, hh₀⟩ := hS'_ne
  have hh₀_S : h₀ ∈ S := hS'_sub_S hh₀
  have hkq_ne : k_q ≠ 0 := by rw [← hS'_eq h₀ hh₀]; exact (hk_q_of h₀ hh₀_S).1
  have hkq_char : IsCoordHorizChar (cQuot (cJoin deg h2 c)) k_q := by
    rw [← hS'_eq h₀ hh₀]; exact (hk_q_of h₀ hh₀_S).2.1
  let k_sq : Fin (d_J + 1) → ℤ := Fin.snoc (α := fun _ ↦ ℤ) k_q 0
  have hksq_ne : k_sq ≠ 0 := snoc_zero_ne_zero hkq_ne
  have hksq_char : IsCoordHorizChar (cJoin deg h2 c) k_sq :=
    isCoordHorizChar_snoc_zero (cJoin_strict hc h2) hkq_char
  have hksq_bd (a : Fin (d_J + 1)) : |(k_sq a : ℝ)| ≤ M_J :=
    abs_snoc_zero_le (by linarith) hkq_bd a
  have hS'_sm (h : ℕ) (hh : h ∈ S') :
      smoothnessNorm s N
        (fun n ↦ ((∑ a : Fin (d_J + 1),
          (k_sq a : ℝ) * gJoinSeq deg h2 c g₂ (h : ℤ) n a : ℝ) : AddCircle (1 : ℝ))) ≤ M_J := by
    have hfun :
        (fun n : ℤ ↦ ((∑ a : Fin (d_J + 1),
          (k_sq a : ℝ) * gJoinSeq deg h2 c g₂ (h : ℤ) n a : ℝ) : AddCircle (1 : ℝ))) =
        fun n : ℤ ↦ ((∑ a : Fin d_J,
          (k_q a : ℝ) * gJoinSeq deg h2 c g₂ (h : ℤ) n a.castSucc : ℝ) : AddCircle (1 : ℝ)) := by
      funext n; exact congrArg _ (sum_snoc_zero_mul k_q _)
    rw [hfun, ← hS'_eq h hh]
    exact (hk_q_of h (hS'_sub_S hh)).2.2.2
  exact ⟨k_sq, S', hksq_ne, hksq_char, hksq_bd, hS'_sub, hS'_card, hS'_sm, ⟨h₀, hh₀⟩⟩

/-- Nonzero vertical frequency reduction: given a vertical Fourier mode `Fk` of frequency
`k_mode ≠ 0` whose orbit average exceeds `δ_k`, applies van der Corput + joining IH +
`coord_dichotomy_dispatch` to produce a horizontal obstruction for `g₂` at an exponent `C_nz`
depending only on the structural parameters. -/
private lemma exists_coord_dichotomy_nonzero_mode
    {s d₁ C_join C_B2 C_br E_fj E_L2 E_dk : ℕ} {C_fj : ℝ}
    {deg : Fin (d₁ + 1) → ℕ}
    (h2 : ∃ r : Fin (d₁ + 1), 2 ≤ deg r) (h2_last : 2 ≤ deg (Fin.last d₁))
    (hd_J : 1 ≤ joinQuotDim deg)
    (hC_join : CoordDichotomyForDeg s (joinQuotDim deg) (degQuot (degJoin deg h2)) C_join)
    (hB2_fn : HasCaseB2Step s d₁ C_B2 deg)
    (hC_fj1 : 1 ≤ C_fj) (hfj_lip : HasFJoinLip d₁ E_fj C_fj)
    (hcaseA : HasCaseABracket s d₁ C_br) :
    ∃ C_nz : ℕ,
      ∀ {Q δ δ₀ δ_k L₂ : ℝ} {N : ℕ}
        {c : Fin (d₁ + 1) → Fin (d₁ + 1) → Fin (d₁ + 1) → ℝ}
        {g₂ : ℤ → Fin (d₁ + 1) → ℝ} {F₂ Fk : (Fin (d₁ + 1) → ℝ) → ℂ} {k_mode : ℤ},
        IsCoordMalcev s (d₁ + 1) Q deg c → IsCoordLattice c →
        IsCoordPolySeq deg c g₂ → g₂ 0 = 0 →
        (∀ r : Fin (d₁ + 1), deg r = 1 → |g₂ 1 r| ≤ 1 / 2) →
        0 < δ → δ ≤ 1 → δ₀ = δ / 2 →
        0 < δ_k → δ_k ≤ 1 → 1 ≤ N → 1 ≤ L₂ →
        L₂ ≤ (Q / δ) ^ E_L2 → 1 / δ_k ≤ (Q / δ) ^ E_dk →
        Continuous F₂ → IsRightIntPeriodic c F₂ →
        (∀ x, ‖F₂ x‖ ≤ 1) → ∫ u, F₂ u ∂unitCubeMeasure (d₁ + 1) = 0 →
        IsLeftMalcevLip c L₂ F₂ →
        δ₀ < ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F₂ (g₂ (n : ℤ))‖ →
        Continuous Fk → IsRightIntPeriodic c Fk →
        (∀ x, ‖Fk x‖ ≤ 1) → IsLeftMalcevLip c L₂ Fk →
        k_mode ≠ 0 →
        (∀ (x : Fin (d₁ + 1) → ℝ) (t : ℝ),
          Fk (Function.update x (Fin.last d₁) (x (Fin.last d₁) + t)) =
            charExp ((((k_mode : ℝ) * t : ℝ) : AddCircle (1 : ℝ))) * Fk x) →
        δ_k < ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, Fk (g₂ (n : ℤ))‖ →
        ∃ k : Fin (d₁ + 1) → ℤ, k ≠ 0 ∧ IsCoordHorizChar c k ∧
          (∀ r : Fin (d₁ + 1), |(k r : ℝ)| ≤ (Q / δ) ^ C_nz) ∧
          smoothnessNorm s N
            (fun n ↦ ((∑ r : Fin (d₁ + 1), (k r : ℝ) * g₂ n r : ℝ) : AddCircle (1 : ℝ))) ≤
              (Q / δ) ^ C_nz := by
  let d_J := joinQuotDim deg
  let E_rho0 := 3 + 2 * E_dk
  let E_LJ_c := Nat.ceil (max (1 + 2 * C_fj) 1)
  let E_LJ := E_LJ_c + E_fj + E_L2
  let E_MJ := (2 + E_LJ + E_rho0) * C_join
  let E_rho := E_rho0 + d_J * (2 + E_MJ)
  let E_alpha := 5 + 2 * E_dk
  let E_s64 := Nat.ceil (max (64 * ((s : ℝ) + 1)) 1)
  let E_s32 := Nat.ceil (max (32 * ((s : ℝ) + 2)) 1)
  let E_Nmin := E_s64 + E_MJ + s * (E_s32 + E_rho + 1 + E_alpha) +
    2 * E_rho + E_alpha + 2 * E_dk + 6
  let E_caseA := (d₁ + 1) ^ 3 + (2 + E_alpha) + (4 + E_MJ + E_rho) * C_br + E_MJ + 2
  let E_RB2 := max 2 (max E_L2 (max E_MJ (max (s * (2 + E_rho))
    (E_MJ + s * (E_s32 + E_rho + 1 + E_alpha)))))
  let C_nz := max (s * E_Nmin) (max E_MJ (max E_caseA (E_RB2 * C_B2)))
  refine ⟨C_nz, ?_⟩
  intro Q δ δ₀ δ_k L₂ N c g₂ F₂ Fk k_mode
    hc hlat hg₂ hg₂0 hg₂_deg1 hδ0 hδ1 hδ₀_eq hδk0 hδk1 hN hL₂1 hL₂_le_R hδk_inv
    hF₂_cont hF₂_per hF₂_bd hF₂_int hF₂_lip havg₂
    hFk_cont hFk_per hFk_bd hFk_lip hk0 hFk_freq hk_avg
  let R : ℝ := Q / δ
  have hQ2 : (2 : ℝ) ≤ Q := hc.2.2.1
  have hQ1 : (1 : ℝ) ≤ Q := by linarith
  have hR2 : 2 ≤ R := by
    dsimp only [R]; rw [le_div_iff₀ hδ0]
    exact (mul_le_mul_of_nonneg_left hδ1 zero_le_two).trans (by linarith)
  have hR1 : 1 ≤ R := by linarith
  have hQR : Q ≤ R := by
    dsimp only [R]; rw [le_div_iff₀ hδ0]
    exact (mul_le_mul_of_nonneg_left hδ1 (by linarith)).trans (by linarith)
  have hδR : 1 / δ ≤ R := div_le_div_of_nonneg_right hQ1 (le_of_lt hδ0)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let ρ₀ : ℝ := δ_k ^ 2 / 8
  have hρ₀0 : 0 < ρ₀ := by dsimp only [ρ₀]; positivity
  have hρ₀1 : ρ₀ ≤ 1 := by
    dsimp only [ρ₀]; have hsq : δ_k ^ 2 ≤ 1 := by nlinarith
    linarith
  have hρ₀_inv : 1 / ρ₀ ≤ R ^ E_rho0 := by
    have heq : 1 / ρ₀ = 8 * (1 / δ_k) ^ 2 := by dsimp only [ρ₀]; field_simp [ne_of_gt hδk0]
    rw [heq]
    have h8 : (8 : ℝ) ≤ R ^ 3 :=
      (show (8 : ℝ) = 2 ^ 3 by norm_num).le.trans (pow_le_pow_left₀ zero_le_two hR2 3)
    calc 8 * (1 / δ_k) ^ 2
      _ ≤ R ^ 3 * (R ^ E_dk) ^ 2 :=
          mul_le_mul h8 (pow_le_pow_left₀ (by positivity) hδk_inv 2) (by positivity) (by positivity)
      _ = R ^ E_rho0 := by dsimp only [E_rho0]; rw [← pow_mul, mul_comm E_dk 2, ← pow_add]
  let L_J : ℝ := C_fj * Q ^ E_fj * ((1 : ℝ) ^ 2 + 1 * L₂)
  have hL_J0 : 0 ≤ L_J := by dsimp only [L_J]; positivity
  have h1LJ_le : 1 + L_J ≤ R ^ E_LJ := by
    have h1 : 1 + L_J ≤ (1 + 2 * C_fj) * R ^ E_fj * R ^ E_L2 := by
      dsimp only [L_J]
      have hpowQ : Q ^ E_fj ≤ R ^ E_fj := pow_le_pow_left₀ (by linarith) hQR E_fj
      have h1pL2 : (1 : ℝ) ^ 2 + 1 * L₂ ≤ 2 * R ^ E_L2 := by
        have : 1 ≤ R ^ E_L2 := one_le_pow₀ hR1; linarith
      have hprod : C_fj * Q ^ E_fj * ((1 : ℝ) ^ 2 + 1 * L₂) ≤
          (2 * C_fj) * R ^ E_fj * R ^ E_L2 := by
        have ha := mul_le_mul_of_nonneg_left hpowQ (by linarith : 0 ≤ C_fj)
        have hb := mul_le_mul ha h1pL2 (by positivity) (by positivity)
        linarith
      have h1le : 1 ≤ 1 * R ^ E_fj * R ^ E_L2 := by
        rw [one_mul]; exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hR1) (one_le_pow₀ hR1)
      linarith
    calc 1 + L_J ≤ (1 + 2 * C_fj) * R ^ E_fj * R ^ E_L2 := h1
      _ ≤ R ^ E_LJ_c * R ^ E_fj * R ^ E_L2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_pow_nat_ceil_max hR2) (by positivity)) (by positivity)
      _ = R ^ E_LJ := by dsimp only [E_LJ]; rw [← pow_add, ← pow_add]
  let δ_J : ℝ := ρ₀ / (1 + L_J)
  have hδJ0 : 0 < δ_J := by dsimp only [δ_J]; positivity
  have hδJ1 : δ_J ≤ 1 := by dsimp only [δ_J]; rw [div_le_one (by positivity)]; linarith
  let M_J : ℝ := (2 * Q / δ_J) ^ C_join
  have hMJ1 : 1 ≤ M_J := one_le_pow₀ ((one_le_div hδJ0).mpr (by linarith))
  have hMJ_le : M_J ≤ R ^ E_MJ := by
    have hbase : 2 * Q / δ_J ≤ R ^ (2 + E_LJ + E_rho0) := by
      have heq : 2 * Q / δ_J = 2 * Q * (1 + L_J) * (1 / ρ₀) := by
        dsimp only [δ_J]; field_simp [ne_of_gt hρ₀0, (by linarith : 1 + L_J ≠ 0)]
      rw [heq]
      calc 2 * Q * (1 + L_J) * (1 / ρ₀)
        _ ≤ R * R * R ^ E_LJ * R ^ E_rho0 :=
            mul_le_mul
              (mul_le_mul (mul_le_mul hR2 hQR (by linarith) (by linarith)) h1LJ_le
                (by positivity) (by positivity))
              hρ₀_inv (by positivity) (by positivity)
        _ = R ^ (2 + E_LJ + E_rho0) := by
            have : R * R * R ^ E_LJ * R ^ E_rho0 = R ^ 2 * R ^ E_LJ * R ^ E_rho0 := by ring
            rw [this, ← pow_add, ← pow_add]
    calc M_J ≤ (R ^ (2 + E_LJ + E_rho0)) ^ C_join :=
          pow_le_pow_left₀ (by positivity) hbase C_join
      _ = R ^ E_MJ := by dsimp only [E_MJ]; rw [← pow_mul]
  let ρ : ℝ := ρ₀ / (3 * M_J) ^ d_J
  have hρ0 : 0 < ρ := by dsimp only [ρ]; positivity
  have hρ1 : ρ ≤ 1 := by
    dsimp only [ρ]
    have hden : 1 ≤ (3 * M_J) ^ d_J := one_le_pow₀ (by linarith)
    rw [div_le_one (by positivity)]; linarith
  have hρ_inv : 1 / ρ ≤ R ^ E_rho := by
    have heq : 1 / ρ = (1 / ρ₀) * (3 * M_J) ^ d_J := by
      dsimp only [ρ]; field_simp [ne_of_gt hρ₀0, (by positivity : (3 * M_J) ^ d_J ≠ 0)]
    rw [heq]
    have h3MJ : 3 * M_J ≤ R ^ (2 + E_MJ) := by
      have h3 : (3 : ℝ) ≤ R ^ 2 :=
        (show (3 : ℝ) ≤ 2 ^ 2 by norm_num).trans (pow_le_pow_left₀ zero_le_two hR2 2)
      calc 3 * M_J ≤ R ^ 2 * R ^ E_MJ := mul_le_mul h3 hMJ_le (by positivity) (by positivity)
        _ = R ^ (2 + E_MJ) := by rw [← pow_add]
    calc (1 / ρ₀) * (3 * M_J) ^ d_J
      _ ≤ R ^ E_rho0 * (R ^ (2 + E_MJ)) ^ d_J :=
          mul_le_mul hρ₀_inv (pow_le_pow_left₀ (by positivity) h3MJ d_J)
            (by positivity) (by positivity)
      _ = R ^ E_rho := by dsimp only [E_rho]; rw [← pow_mul, mul_comm (2 + E_MJ) d_J, ← pow_add]
  let α_H : ℝ := δ_k ^ 2 / 24
  have hαH0 : 0 < α_H := by dsimp only [α_H]; positivity
  have hαH_inv : 1 / α_H ≤ R ^ E_alpha := by
    have heq : 1 / α_H = 24 * (1 / δ_k) ^ 2 := by dsimp only [α_H]; field_simp [ne_of_gt hδk0]
    rw [heq]
    have h24 : (24 : ℝ) ≤ R ^ 5 :=
      (show (24 : ℝ) ≤ 2 ^ 5 by norm_num).trans (pow_le_pow_left₀ zero_le_two hR2 5)
    calc 24 * (1 / δ_k) ^ 2
      _ ≤ R ^ 5 * (R ^ E_dk) ^ 2 :=
          mul_le_mul h24 (pow_le_pow_left₀ (by positivity) hδk_inv 2)
            (by positivity) (by positivity)
      _ = R ^ E_alpha := by dsimp only [E_alpha]; rw [← pow_mul, mul_comm E_dk 2, ← pow_add]
  by_cases hN_small : (N : ℝ) < R ^ E_Nmin
  · obtain ⟨k, hk_ne, hk_char, hk_bd, hk_sm⟩ := small_N_coord_obstruction hc hN g₂
    have hle : R ^ (s * E_Nmin) ≤ R ^ C_nz := pow_le_pow_right₀ hR1 (le_max_left _ _)
    refine ⟨k, hk_ne, hk_char, fun r ↦ (hk_bd r).trans (one_le_pow₀ hR1), ?_⟩
    calc smoothnessNorm s N
          (fun n ↦ ((∑ r : Fin (d₁ + 1), (k r : ℝ) * g₂ n r : ℝ) : AddCircle (1 : ℝ)))
      _ ≤ (N : ℝ) ^ s := hk_sm
      _ ≤ (R ^ E_Nmin) ^ s := pow_le_pow_left₀ (Nat.cast_nonneg _) hN_small.le s
      _ = R ^ (s * E_Nmin) := by rw [← pow_mul, mul_comm]
      _ ≤ R ^ C_nz := hle
  · push Not at hN_small
    let H : ℕ := Nat.floor (α_H * (N : ℝ))
    have hαN_ge2 : 2 ≤ α_H * (N : ℝ) := by
      have h1 : 2 / α_H ≤ (N : ℝ) := by
        calc 2 / α_H = 2 * (1 / α_H) := by ring
          _ ≤ R * R ^ E_alpha := mul_le_mul hR2 hαH_inv (by positivity) (by positivity)
          _ = R ^ (1 + E_alpha) := by rw [add_comm 1 E_alpha, pow_succ, mul_comm]
          _ ≤ R ^ E_Nmin := pow_le_pow_right₀ hR1 (by dsimp only [E_Nmin]; omega)
          _ ≤ (N : ℝ) := hN_small
      rw [mul_comm]; exact (div_le_iff₀ hαH0).mp h1
    have hH_ge_half : α_H * (N : ℝ) / 2 ≤ (H : ℝ) := by
      have hlt : α_H * (N : ℝ) - 1 < (H : ℝ) := Nat.sub_one_lt_floor _
      linarith
    have hH_le_αN : (H : ℝ) ≤ α_H * (N : ℝ) := Nat.floor_le (by positivity)
    have hH1 : 1 ≤ H := by
      have : (1 : ℝ) ≤ (H : ℝ) := by linarith
      exact_mod_cast this
    have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
    have hHN : H ≤ N := by
      have hα1 : α_H ≤ 1 := by
        dsimp only [α_H]; have : δ_k ^ 2 ≤ 1 := by nlinarith
        linarith
      have : (H : ℝ) ≤ (N : ℝ) := hH_le_αN.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hα1)
      exact_mod_cast this
    have hNH_le : (N : ℝ) / (H : ℝ) ≤ R ^ (1 + E_alpha) := by
      have h1 : (N : ℝ) / (H : ℝ) ≤ 2 / α_H := by
        rw [div_le_div_iff₀ hH_pos hαH0]; linarith
      calc (N : ℝ) / (H : ℝ) ≤ 2 / α_H := h1
        _ = 2 * (1 / α_H) := by ring
        _ ≤ R * R ^ E_alpha := mul_le_mul hR2 hαH_inv (by positivity) (by positivity)
        _ = R ^ (1 + E_alpha) := by rw [add_comm 1 E_alpha, pow_succ, mul_comm]
    have h6HN : 6 * ((H : ℝ) / (N : ℝ)) ≤ δ_k ^ 2 / 4 := by
      have h1 : (H : ℝ) / (N : ℝ) ≤ α_H := (div_le_iff₀ hN_pos).mpr hH_le_αN
      dsimp only [α_H] at h1; linarith
    have hH_inv : 1 / (H : ℝ) ≤ δ_k ^ 2 / 4 := by
      rw [div_le_iff₀ hH_pos]
      have h1 : 8 / (α_H * δ_k ^ 2) ≤ (N : ℝ) := by
        have h8 : (8 : ℝ) ≤ R ^ 3 :=
          (show (8 : ℝ) = 2 ^ 3 by norm_num).le.trans (pow_le_pow_left₀ zero_le_two hR2 3)
        calc 8 / (α_H * δ_k ^ 2) = 8 * (1 / α_H) * (1 / δ_k) ^ 2 := by
              field_simp [ne_of_gt hαH0, ne_of_gt hδk0]
          _ ≤ R ^ 3 * R ^ E_alpha * (R ^ E_dk) ^ 2 :=
              mul_le_mul (mul_le_mul h8 hαH_inv (by positivity) (by positivity))
                (pow_le_pow_left₀ (by positivity) hδk_inv 2) (by positivity) (by positivity)
          _ = R ^ (3 + E_alpha + 2 * E_dk) := by
              rw [← pow_mul, mul_comm E_dk 2, ← pow_add, ← pow_add]
          _ ≤ R ^ E_Nmin := pow_le_pow_right₀ hR1 (by dsimp only [E_Nmin]; omega)
          _ ≤ (N : ℝ) := hN_small
      have h2 : 8 ≤ (N : ℝ) * (α_H * δ_k ^ 2) := (div_le_iff₀ (by positivity)).mp h1
      have h3 : (1 : ℝ) ≤ δ_k ^ 2 / 4 * (α_H * (N : ℝ) / 2) := by linarith
      exact h3.trans (mul_le_mul_of_nonneg_left hH_ge_half (by positivity))
    have hH_lb : 32 ≤ ρ * (H : ℝ) := by
      have h1 : 64 / (ρ * α_H) ≤ (N : ℝ) := by
        have h64 : (64 : ℝ) ≤ R ^ 6 :=
          (show (64 : ℝ) = 2 ^ 6 by norm_num).le.trans (pow_le_pow_left₀ zero_le_two hR2 6)
        calc 64 / (ρ * α_H) = 64 * (1 / ρ) * (1 / α_H) := by
              field_simp [ne_of_gt hρ0, ne_of_gt hαH0]
          _ ≤ R ^ 6 * R ^ E_rho * R ^ E_alpha :=
              mul_le_mul (mul_le_mul h64 hρ_inv (by positivity) (by positivity))
                hαH_inv (by positivity) (by positivity)
          _ = R ^ (6 + E_rho + E_alpha) := by rw [← pow_add, ← pow_add]
          _ ≤ R ^ E_Nmin := pow_le_pow_right₀ hR1 (by dsimp only [E_Nmin]; omega)
          _ ≤ (N : ℝ) := hN_small
      have h2 : 64 ≤ (N : ℝ) * (ρ * α_H) := (div_le_iff₀ (by positivity)).mp h1
      have h3 : (32 : ℝ) ≤ ρ * (α_H * (N : ℝ) / 2) := by linarith
      exact h3.trans (mul_le_mul_of_nonneg_left hH_ge_half hρ0.le)
    have hbase_s32 : (32 * ((s : ℝ) + 2) / ρ) * ((N : ℝ) / (H : ℝ)) ≤
        R ^ (E_s32 + E_rho + 1 + E_alpha) := by
      have heq : (32 * ((s : ℝ) + 2) / ρ) * ((N : ℝ) / (H : ℝ)) =
          (32 * ((s : ℝ) + 2)) * (1 / ρ) * ((N : ℝ) / (H : ℝ)) := by ring
      rw [heq]
      calc (32 * ((s : ℝ) + 2)) * (1 / ρ) * ((N : ℝ) / (H : ℝ))
        _ ≤ R ^ E_s32 * R ^ E_rho * R ^ (1 + E_alpha) :=
            mul_le_mul
              (mul_le_mul (le_pow_nat_ceil_max hR2) hρ_inv (by positivity) (by positivity))
              hNH_le (by positivity) (by positivity)
        _ = R ^ (E_s32 + E_rho + 1 + E_alpha) := by
            rw [← pow_add, ← pow_add]; congr 1; omega
    have hN_lb :
        64 * (((s : ℝ) + 1) * (M_J *
          ((32 * ((s : ℝ) + 2) / ρ) * ((N : ℝ) / (H : ℝ))) ^ s)) ≤ ρ * (N : ℝ) := by
      have hdiv :
          64 * (((s : ℝ) + 1) * (M_J *
            ((32 * ((s : ℝ) + 2) / ρ) * ((N : ℝ) / (H : ℝ))) ^ s)) * (1 / ρ) ≤ (N : ℝ) := by
        have hLHS :
            64 * (((s : ℝ) + 1) * (M_J *
              ((32 * ((s : ℝ) + 2) / ρ) * ((N : ℝ) / (H : ℝ))) ^ s)) * (1 / ρ) =
            (64 * ((s : ℝ) + 1)) * M_J *
              ((32 * ((s : ℝ) + 2) / ρ) * ((N : ℝ) / (H : ℝ))) ^ s * (1 / ρ) := by ring
        rw [hLHS]
        calc (64 * ((s : ℝ) + 1)) * M_J *
              ((32 * ((s : ℝ) + 2) / ρ) * ((N : ℝ) / (H : ℝ))) ^ s * (1 / ρ)
          _ ≤ R ^ E_s64 * R ^ E_MJ * (R ^ (E_s32 + E_rho + 1 + E_alpha)) ^ s * R ^ E_rho :=
              mul_le_mul
                (mul_le_mul
                  (mul_le_mul (le_pow_nat_ceil_max hR2) hMJ_le (by positivity) (by positivity))
                  (pow_le_pow_left₀ (by positivity) hbase_s32 s) (by positivity) (by positivity))
                hρ_inv (by positivity) (by positivity)
          _ = R ^ (E_s64 + E_MJ + s * (E_s32 + E_rho + 1 + E_alpha) + E_rho) := by
              rw [← pow_mul, mul_comm _ s, ← pow_add, ← pow_add, ← pow_add]
          _ ≤ R ^ E_Nmin := pow_le_pow_right₀ hR1 (by dsimp only [E_Nmin]; omega)
          _ ≤ (N : ℝ) := hN_small
      have hmul := mul_le_mul_of_nonneg_left hdiv (le_of_lt hρ0)
      have hcancel : ρ * (64 * (((s : ℝ) + 1) * (M_J *
          ((32 * ((s : ℝ) + 2) / ρ) * ((N : ℝ) / (H : ℝ))) ^ s)) * (1 / ρ)) =
          64 * (((s : ℝ) + 1) * (M_J *
            ((32 * ((s : ℝ) + 2) / ρ) * ((N : ℝ) / (H : ℝ))) ^ s)) := by
        field_simp [ne_of_gt hρ0]
      linarith
    have hS_card :=
      vdc_h_pigeonhole (a := fun n ↦ Fk (g₂ n)) hN hH1 hδk0 h6HN hH_inv
        (fun n ↦ hFk_bd (g₂ n)) hk_avg
    obtain ⟨k_sq, S', hksq_ne, hksq_char, hksq_bd, hS'_sub, hS'_card, hS'_sm, ⟨h₀, hh₀⟩⟩ :=
      coord_dichotomy_join_pigeonhole hc hlat hg₂ hg₂0 h2 h2_last hd_J hC_join hfj_lip
        hN hL₂1 hL_J0 rfl hδJ0 hδJ1 rfl hMJ1 rfl rfl rfl hH_lb
        hFk_cont hFk_per hFk_bd hFk_lip hk0 hFk_freq hS_card
    exact coord_dichotomy_dispatch hc hlat hg₂ hg₂0 hg₂_deg1 h2 hB2_fn hcaseA
      hδ0 hδ1 hδ₀_eq hN hH1 hHN hL₂1 hMJ1 hρ0 hρ1 hR2 hQR hδR hL₂_le_R hMJ_le hρ_inv
      hNH_le hbase_s32 hH_lb hN_lb hF₂_cont hF₂_per hF₂_bd hF₂_int hF₂_lip havg₂
      hksq_ne hksq_char hksq_bd hS'_sub hS'_card hS'_sm hh₀
      (by dsimp only [E_caseA]; omega) (by dsimp only [E_caseA]; omega)
      (le_max_left _ _)
      (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _))))
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _))))
      (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))

/-- Zero vertical frequency reduction: descends to the `(d₁)`-dimensional quotient `G / Z_last`
and applies the quotient induction hypothesis `hC_quot`. -/
private lemma coord_dichotomy_zero_mode
    {s d₁ N C_quot E_L2 E_dk E_quot C_tot : ℕ}
    {Q δ_k L₂ R : ℝ}
    {deg : Fin (d₁ + 1) → ℕ} {c : Fin (d₁ + 1) → Fin (d₁ + 1) → Fin (d₁ + 1) → ℝ}
    {g₂ : ℤ → Fin (d₁ + 1) → ℝ} {Fk : (Fin (d₁ + 1) → ℝ) → ℂ}
    (hd₁ : 1 ≤ d₁) (hc : IsCoordMalcev s (d₁ + 1) Q deg c) (hlat : IsCoordLattice c)
    (hg₂ : IsCoordPolySeq deg c g₂)
    (hC_quot : CoordDichotomyForDeg s d₁ (degQuot deg) C_quot)
    (hδk0 : 0 < δ_k) (hδk1 : δ_k ≤ 1) (hN : 1 ≤ N) (hL₂1 : 1 ≤ L₂)
    (hR2 : 2 ≤ R) (hQR : Q ≤ R) (hL₂_le_R : L₂ ≤ R ^ E_L2) (hδk_inv : 1 / δ_k ≤ R ^ E_dk)
    (hFk_cont : Continuous Fk) (hFk_per : IsRightIntPeriodic c Fk)
    (hFk_bd : ∀ x, ‖Fk x‖ ≤ 1) (hFk_int : ∫ u, Fk u ∂unitCubeMeasure (d₁ + 1) = 0)
    (hFk_lip : IsLeftMalcevLip c L₂ Fk)
    (hFk_inv : ∀ (x : Fin (d₁ + 1) → ℝ) (t : ℝ),
      Fk (Function.update x (Fin.last d₁) (x (Fin.last d₁) + t)) = Fk x)
    (hk_avg : δ_k < ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, Fk (g₂ (n : ℤ))‖)
    (hE_quot : (2 + E_L2 + E_dk) * C_quot = E_quot) (hE_le : E_quot ≤ C_tot) :
    ∃ k : Fin (d₁ + 1) → ℤ, k ≠ 0 ∧ IsCoordHorizChar c k ∧
      (∀ r : Fin (d₁ + 1), |(k r : ℝ)| ≤ R ^ C_tot) ∧
      smoothnessNorm s N
        (fun n ↦ ((∑ r : Fin (d₁ + 1), (k r : ℝ) * g₂ n r : ℝ) : AddCircle (1 : ℝ))) ≤
          R ^ C_tot := by
  have hQ0 : (0 : ℝ) ≤ Q := by linarith [hc.2.2.1]
  have hR1 : (1 : ℝ) ≤ R := by linarith
  let δ_q : ℝ := δ_k / (1 + L₂)
  have hδq0 : 0 < δ_q := by dsimp only [δ_q]; positivity
  have hδq1 : δ_q ≤ 1 := by dsimp only [δ_q]; rw [div_le_one (by positivity)]; linarith
  have hfail_q : δ_q * (1 + L₂) <
      ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, FQuot Fk (fun i ↦ g₂ (n : ℤ) i.castSucc) -
        ∫ u, FQuot Fk u ∂unitCubeMeasure d₁‖ := by
    rw [integral_FQuot hFk_cont hFk_bd hFk_inv, hFk_int, sub_zero]
    have hsum_eq : ∑ n ∈ Finset.Icc 1 N, FQuot Fk (fun i ↦ g₂ (n : ℤ) i.castSucc) =
        ∑ n ∈ Finset.Icc 1 N, Fk (g₂ (n : ℤ)) :=
      Finset.sum_congr rfl fun n _ ↦ FQuot_eq_of_last_inv hFk_inv (g₂ (n : ℤ))
    rw [hsum_eq, div_mul_cancel₀ δ_k (by positivity)]
    exact hk_avg
  obtain ⟨k_q, hkq_ne, hkq_char, hkq_bd, hkq_sm⟩ :=
    hC_quot.apply (hc.quot hd₁) (hlat.quot hc.strict) hg₂.quot hδq0 hδq1 hN zero_le_one
      (by linarith) (continuous_FQuot hFk_cont)
      (FQuot_rightIntPeriodic hc.strict hFk_inv hFk_per)
      (norm_FQuot_le hFk_bd) (FQuot_leftMalcevLip hc.strict hFk_inv hFk_lip) hfail_q
  have hQδq_le : (Q / δ_q) ^ C_quot ≤ R ^ C_tot := by
    have hbase : Q / δ_q ≤ R ^ (2 + E_L2 + E_dk) := by
      have heq : Q / δ_q = Q * (1 + L₂) * (1 / δ_k) := by
        dsimp only [δ_q]; field_simp [ne_of_gt hδk0, (by linarith : 1 + L₂ ≠ 0)]
      rw [heq]
      have h1L2 : 1 + L₂ ≤ R * R ^ E_L2 := by
        have h1R : 1 ≤ R ^ E_L2 := one_le_pow₀ hR1
        calc 1 + L₂ ≤ 2 * R ^ E_L2 := by linarith
          _ ≤ R * R ^ E_L2 := mul_le_mul_of_nonneg_right hR2 (by positivity)
      calc Q * (1 + L₂) * (1 / δ_k)
        _ ≤ R * (R * R ^ E_L2) * R ^ E_dk :=
            mul_le_mul (mul_le_mul hQR h1L2 (by positivity) (by positivity))
              hδk_inv (by positivity) (by positivity)
        _ = R ^ (2 + E_L2 + E_dk) := by
            have : R * (R * R ^ E_L2) * R ^ E_dk = R ^ 2 * R ^ E_L2 * R ^ E_dk := by ring
            rw [this, ← pow_add, ← pow_add]
    calc (Q / δ_q) ^ C_quot
      _ ≤ (R ^ (2 + E_L2 + E_dk)) ^ C_quot := pow_le_pow_left₀ (by positivity) hbase C_quot
      _ = R ^ E_quot := by rw [← pow_mul, hE_quot]
      _ ≤ R ^ C_tot := pow_le_pow_right₀ hR1 hE_le
  let k := Fin.snoc (α := fun _ ↦ ℤ) k_q 0
  have hk_char : IsCoordHorizChar c k := isCoordHorizChar_snoc_zero hc.strict hkq_char
  refine ⟨k, snoc_zero_ne_zero hkq_ne, hk_char,
    fun r ↦ (abs_snoc_zero_le (by positivity) hkq_bd r).trans hQδq_le, ?_⟩
  have hfun : (fun n : ℤ ↦ ((∑ r : Fin (d₁ + 1), (k r : ℝ) * g₂ n r : ℝ) :
        AddCircle (1 : ℝ))) =
      fun n : ℤ ↦ ((∑ i : Fin d₁, (k_q i : ℝ) * g₂ n i.castSucc : ℝ) :
        AddCircle (1 : ℝ)) := by
    funext n; exact congrArg _ (sum_snoc_zero_mul k_q _)
  rw [hfun]
  exact hkq_sm.trans hQδq_le


/-! ### Section 3: Main Well-Founded Induction and Uniform Exponent -/

/-- **Quantitative Coordinate Dichotomy by Well-Founded Induction**: for every step `s ≥ 1`,
dimension `d ≥ 1`, and monotone degree profile `deg : Fin d → ℕ` with `1 ≤ deg r ≤ s`, there
exists an exponent `C ≥ 1` (depending only on `s`, `d`, `deg`) satisfying
`CoordDichotomyForDeg s d deg C`. -/
theorem coord_malcev_dichotomy_for_deg (s : ℕ) (hs : 1 ≤ s) :
    ∀ (p : Fin s → ℕ) (d : ℕ), 1 ≤ d → ∀ (deg : Fin d → ℕ),
      (∀ r : Fin d, 1 ≤ deg r ∧ deg r ≤ s) →
      Monotone deg →
      degProfile s deg = p →
      ∃ C : ℕ, CoordDichotomyForDeg s d deg C := by
  intro p
  refine (wf_degProfileRel s).induction
    (C := fun p ↦ ∀ (d : ℕ), 1 ≤ d → ∀ (deg : Fin d → ℕ),
      (∀ r : Fin d, 1 ≤ deg r ∧ deg r ≤ s) → Monotone deg → degProfile s deg = p →
      ∃ C : ℕ, CoordDichotomyForDeg s d deg C)
    p fun p ih ↦ ?_
  intro d hd deg hdeg hmono hp
  by_cases hab : d = 1 ∨ ∀ r : Fin d, deg r = 1
  · exact exists_coordDichotomy_abelian hs hd deg hab
  · push Not at hab
    rcases hab with ⟨hd_ne1, ⟨r_deg2, hr_deg2_ne1⟩⟩
    cases d with
    | zero => omega
    | succ d₁ =>
      have hd₁ : 1 ≤ d₁ := by omega
      have h2 : ∃ r : Fin (d₁ + 1), 2 ≤ deg r :=
        ⟨r_deg2, by have := (hdeg r_deg2).1; omega⟩
      let r_last : Fin (d₁ + 1) := Fin.last d₁
      have hlast : ∀ i : Fin (d₁ + 1), i ≤ r_last := fun i ↦ Fin.le_last i
      have h2_last : 2 ≤ deg r_last := by
        rcases h2 with ⟨r₀, hr₀⟩; exact hr₀.trans (hmono (hlast r₀))
      have hc₀ := isCoordMalcev_zero hs hd hdeg hmono
      have hlt_q : degProfileRel s (degProfile s (degQuot deg)) p := by
        rw [← hp]; exact degProfile_quot_lt hdeg hmono
      obtain ⟨C_quot, hC_quot⟩ := ih _ hlt_q d₁ hd₁ (degQuot deg)
        (fun r ↦ hdeg r.castSucc) (fun _ _ h ↦ hmono h) rfl
      let d_J : ℕ := joinQuotDim deg
      have hd_J : 1 ≤ d_J := by
        have hcard := card_joinIdx_eq h2
        have hsub : 1 ≤ Fintype.card {r : Fin (d₁ + 1) // 2 ≤ deg r} :=
          Fintype.card_pos_iff.mpr ⟨⟨r_last, h2_last⟩⟩
        have hsum : Fintype.card (JoinIdx deg) =
            (d₁ + 1) + Fintype.card {r : Fin (d₁ + 1) // 2 ≤ deg r} := by
          change Fintype.card (Fin (d₁ + 1) ⊕ {r : Fin (d₁ + 1) // 2 ≤ deg r}) = _
          rw [Fintype.card_sum, Fintype.card_fin]
        dsimp only [d_J]; omega
      have hc₀_jq := (hc₀.join h2).quot hd_J
      have hlt_j : degProfileRel s (degProfile s (degQuot (degJoin deg h2))) p := by
        rw [← hp]; exact degProfile_joinQuot_lt hc₀ hlast h2
      obtain ⟨C_join, hC_join⟩ := ih _ hlt_j d_J hd_J (degQuot (degJoin deg h2))
        hc₀_jq.2.2.2.2.1 hc₀_jq.2.2.2.2.2.1 rfl
      have hB2_all (r_star : Fin (d₁ + 1)) :
          ∃ C_r : ℕ, 1 ≤ C_r ∧
            (2 ≤ deg r_star →
              ∀ {Q δ_F L M_m M_ap R : ℝ} {N q_tot : ℕ}
                {c : Fin (d₁ + 1) → Fin (d₁ + 1) → Fin (d₁ + 1) → ℝ}
                {g : ℤ → Fin (d₁ + 1) → ℝ} {F : (Fin (d₁ + 1) → ℝ) → ℂ}
                {m : Fin (d₁ + 1) → ℤ} {β : ℕ → ℝ} {a : ℕ → ℤ},
                IsCoordMalcev s (d₁ + 1) Q deg c → IsCoordLattice c → IsCoordPolySeq deg c g →
                Continuous F → IsRightIntPeriodic c F → (∀ x, ‖F x‖ ≤ 1) →
                ∫ u, F u ∂unitCubeMeasure (d₁ + 1) = 0 → IsLeftMalcevLip c L F →
                IsCoordHorizChar c m → m r_star ≠ 0 →
                (∀ i : Fin (d₁ + 1), r_star < i → m i = 0) →
                (∀ n : ℤ, ∑ i : Fin (d₁ + 1), (m i : ℝ) * g n i =
                  ∑ j ∈ Finset.range (deg r_star + 1), ((Ring.choose n j : ℤ) : ℝ) * β j) →
                0 < δ_F → δ_F ≤ 1 → 1 ≤ N → 1 ≤ L → 1 ≤ M_m →
                (∀ i : Fin (d₁ + 1), |(m i : ℝ)| ≤ M_m) → 1 ≤ q_tot → 1 ≤ M_ap →
                2 ≤ R → Q ≤ R → 1 / δ_F ≤ R → L ≤ R → M_m ≤ R → (q_tot : ℝ) ≤ R → M_ap ≤ R →
                (∀ j ∈ Finset.Icc 2 (deg r_star),
                  |β j - (a j : ℝ) / (q_tot : ℝ)| ≤ M_ap / (N : ℝ) ^ j) →
                δ_F < ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (g (n : ℤ))‖ →
                ∃ k : Fin (d₁ + 1) → ℤ, k ≠ 0 ∧ IsCoordHorizChar c k ∧
                  (∀ r : Fin (d₁ + 1), |(k r : ℝ)| ≤ R ^ C_r) ∧
                  smoothnessNorm s N
                    (fun n ↦ ((∑ r : Fin (d₁ + 1), (k r : ℝ) * g n r : ℝ) :
                      AddCircle (1 : ℝ))) ≤ R ^ C_r) := by
        by_cases hr2 : 2 ≤ deg r_star
        · have hlt_b : degProfileRel s (degProfile s (basisDeg deg r_star)) p := by
            rw [← hp]; exact degProfile_basisDeg_lt hc₀ hr2
          obtain ⟨C_ih_r, hC_ih_r⟩ := ih _ hlt_b (d₁ + 1) hd (basisDeg deg r_star)
            (basisDeg_bounds hc₀ r_star) (basisDeg_mono hc₀ r_star) rfl
          obtain ⟨C_out_r, hC_out_r1, hstep⟩ := exists_case_B2_factor_step hs r_star hC_ih_r
          refine ⟨C_out_r, hC_out_r1, fun _ ↦ ?_⟩
          intro Q δ_F L M_m M_ap R N q_tot c g F m β a
            hc hlat hg hFc hFp hFb hFi hFl hm hmr hmax hGm
            hδ0 hδ1 hN hL hMm hmb hq hMap hR hQ hδR hLR hMR hqR hApR hap havg
          exact hstep hc hlat hg hFc hFp hFb hFi hFl hm hmr hmax hr2 hGm
            hδ0 hδ1 hN hL hMm hmb hq hMap hR hQ hδR hLR hMR hqR hApR hap havg
        · exact ⟨1, le_rfl, fun h ↦ absurd h hr2⟩
      choose C_B2_fn _ hB2_raw using hB2_all
      let C_B2 : ℕ := max 1 (Finset.univ.sup C_B2_fn)
      have hB2_unif : HasCaseB2Step s d₁ C_B2 deg := by
        intro r_star hr2 Q δ_F L M_m M_ap R N q_tot c g F m β a
          hc hlat hg hFc hFp hFb hFi hFl hm hmr hmax hGm
          hδ0 hδ1 hN hL hMm hmb hq hMap hR hQ hδR hLR hMR hqR hApR hap havg
        obtain ⟨k, hk_ne, hk_char, hk_bd, hk_sm⟩ :=
          hB2_raw r_star hr2 hc hlat hg hFc hFp hFb hFi hFl hm hmr hmax hGm
            hδ0 hδ1 hN hL hMm hmb hq hMap hR hQ hδR hLR hMR hqR hApR hap havg
        have hCle : C_B2_fn r_star ≤ C_B2 :=
          (Finset.le_sup (f := C_B2_fn) (Finset.mem_univ r_star)).trans (le_max_right _ _)
        have hpow : R ^ C_B2_fn r_star ≤ R ^ C_B2 := pow_le_pow_right₀ (by linarith) hCle
        exact ⟨k, hk_ne, hk_char, fun r ↦ (hk_bd r).trans hpow, hk_sm.trans hpow⟩
      obtain ⟨C_ls, hC_ls1, E_ls, hls_lip⟩ := exists_leftShift_leftMalcevLip (d₁ + 1)
      obtain ⟨C_fj, hC_fj1, E_fj, hfj_lip⟩ := exists_FJoin_leftMalcevLip (d₁ + 1)
      obtain ⟨C_br, _, hcaseA⟩ := exists_case_A_bracket_obstruction s (d₁ + 1) hs hd
      let E_L2_c : ℕ := Nat.ceil (max (2 + C_ls) 1)
      let E_L2 : ℕ := E_L2_c + E_ls
      let E_K : ℕ := 9 + 2 * E_L2 + 3
      let E_dk : ℕ := E_K + 4
      let E_quot : ℕ := (2 + E_L2 + E_dk) * C_quot
      obtain ⟨C_nz, hnz_step⟩ :=
        exists_coord_dichotomy_nonzero_mode (E_L2 := E_L2) (E_dk := E_dk)
          h2 h2_last hd_J hC_join hB2_unif hC_fj1 hfj_lip hcaseA
      let C_tot : ℕ := max 1 (max E_quot C_nz)
      refine ⟨C_tot, le_max_left _ _, ?_⟩
      intro Q δ B L N c g F hc hlat hg hδ0 hδ1 hN hB hL hF_cont hF_per hF_bd hF_lip hfail
      have hQ2 : (2 : ℝ) ≤ Q := hc.2.2.1
      have hQ1 : (1 : ℝ) ≤ Q := by linarith
      let R : ℝ := Q / δ
      have hR2 : 2 ≤ R := by
        dsimp only [R]; rw [le_div_iff₀ hδ0]
        exact (mul_le_mul_of_nonneg_left hδ1 zero_le_two).trans (by linarith)
      have hR1 : 1 ≤ R := by linarith
      have hQR : Q ≤ R := by
        dsimp only [R]; rw [le_div_iff₀ hδ0]
        exact (mul_le_mul_of_nonneg_left hδ1 (by linarith)).trans (by linarith)
      have hδR : 1 / δ ≤ R := div_le_div_of_nonneg_right hQ1 (le_of_lt hδ0)
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      obtain ⟨g₂, F₂, hg₂, hg₂0, hg₂_deg1, hF₂_cont, hF₂_per, hF₂_bd, hF₂_int,
        hF₂_lip, havg₂, hsm_eq⟩ :=
        coord_dichotomy_normalize hc hlat hg hδ0 hN hB hL hF_cont hF_per hF_bd hF_lip hfail
          hC_ls1 hls_lip
      let L₂ : ℝ := 2 * 1 + 1 * C_ls * Q ^ E_ls
      have hL₂1 : 1 ≤ L₂ := by
        dsimp only [L₂]
        have : 1 ≤ C_ls * Q ^ E_ls := one_le_mul_of_one_le_of_one_le hC_ls1 (one_le_pow₀ hQ1)
        linarith
      have hL₂_le_R : L₂ ≤ R ^ E_L2 := by
        have h1 : L₂ ≤ (2 + C_ls) * R ^ E_ls := by
          dsimp only [L₂]
          have hpow : Q ^ E_ls ≤ R ^ E_ls := pow_le_pow_left₀ (by linarith) hQR E_ls
          have h1R : 1 ≤ R ^ E_ls := one_le_pow₀ hR1
          have hmul : C_ls * Q ^ E_ls ≤ C_ls * R ^ E_ls :=
            mul_le_mul_of_nonneg_left hpow (by linarith)
          linarith
        calc L₂ ≤ (2 + C_ls) * R ^ E_ls := h1
          _ ≤ R ^ E_L2_c * R ^ E_ls :=
              mul_le_mul_of_nonneg_right (le_pow_nat_ceil_max hR2) (by positivity)
          _ = R ^ E_L2 := by dsimp only [E_L2]; rw [← pow_add]
      let δ₀ : ℝ := δ / 2
      have hδ₀0 : 0 < δ₀ := by dsimp only [δ₀]; linarith
      let η_f : ℝ := δ₀ / (4 * L₂)
      have hη_pos : 0 < η_f := by dsimp only [η_f]; positivity
      let K : ℕ := Nat.ceil (2 / (δ₀ * η_f ^ 2))
      have hK_arg_ge : 1 ≤ 2 / (δ₀ * η_f ^ 2) := by
        have heq : 2 / (δ₀ * η_f ^ 2) = 256 * L₂ ^ 2 / δ ^ 3 := by
          dsimp only [η_f, δ₀]; field_simp [ne_of_gt hδ0, (by linarith : L₂ ≠ 0)]; ring
        rw [heq, one_le_div (by positivity)]
        have hδ3 : δ ^ 3 ≤ 1 := pow_le_one₀ (le_of_lt hδ0) hδ1
        have hL2 : 1 ≤ L₂ ^ 2 := one_le_pow₀ hL₂1
        linarith
      have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr (by
        intro h0
        have := Nat.le_ceil (2 / (δ₀ * η_f ^ 2))
        rw [show Nat.ceil (2 / (δ₀ * η_f ^ 2)) = 0 from h0] at this
        simp only [Nat.cast_zero] at this; linarith)
      have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
      have hK_le_R : (K : ℝ) ≤ R ^ E_K := by
        have h1 : (K : ℝ) ≤ 2 / (δ₀ * η_f ^ 2) + 1 := (Nat.ceil_lt_add_one (by linarith)).le
        have h2 : 2 / (δ₀ * η_f ^ 2) = 256 * L₂ ^ 2 / δ ^ 3 := by
          dsimp only [η_f, δ₀]; field_simp [ne_of_gt hδ0, (by linarith : L₂ ≠ 0)]; ring
        have h3 : (K : ℝ) ≤ 257 * L₂ ^ 2 * (1 / δ) ^ 3 := by
          have hL2 : 1 ≤ L₂ ^ 2 := one_le_pow₀ hL₂1
          have hδ3 : 1 ≤ (1 / δ) ^ 3 := one_le_pow₀ ((one_le_div hδ0).mpr hδ1)
          have h1prod : 1 ≤ L₂ ^ 2 * (1 / δ) ^ 3 := one_le_mul_of_one_le_of_one_le hL2 hδ3
          have hpow : 256 * L₂ ^ 2 / δ ^ 3 = 256 * (L₂ ^ 2 * (1 / δ) ^ 3) := by ring
          linarith
        have h257 : (257 : ℝ) ≤ R ^ 9 :=
          (show (257 : ℝ) ≤ 2 ^ 9 by norm_num).trans (pow_le_pow_left₀ zero_le_two hR2 9)
        calc (K : ℝ) ≤ 257 * L₂ ^ 2 * (1 / δ) ^ 3 := h3
          _ ≤ R ^ 9 * (R ^ E_L2) ^ 2 * R ^ 3 :=
              mul_le_mul (mul_le_mul h257 (pow_le_pow_left₀ (by linarith) hL₂_le_R 2)
                (by positivity) (by positivity))
                (pow_le_pow_left₀ (by positivity) hδR 3) (by positivity) (by positivity)
          _ = R ^ E_K := by dsimp only [E_K]; rw [← pow_mul, mul_comm E_L2 2, ← pow_add, ← pow_add]
      have hfejer_pt (x : Fin (d₁ + 1) → ℝ) :
          ‖(∑ k ∈ Finset.Ioo (-(K : ℤ)) (K : ℤ),
              (fejerWeight K k : ℂ) * vertMode r_last F₂ k x) - F₂ x‖ ≤ δ₀ / 2 := by
        have h := norm_sum_fejerWeight_vertMode_sub_le hc hlast zero_le_one
          (by linarith) hη_pos hF₂_cont hF₂_bd hF₂_per hF₂_lip hK1 x
        have hterm1 : L₂ * η_f = δ₀ / 4 := by dsimp only [η_f]; field_simp [(by linarith : L₂ ≠ 0)]
        have hterm2 : 1 / (2 * (K : ℝ) * η_f ^ 2) ≤ δ₀ / 4 := by
          have hK_ge : 2 / (δ₀ * η_f ^ 2) ≤ (K : ℝ) := Nat.le_ceil _
          rw [div_le_iff₀ (by positivity)]
          have hmul := mul_le_mul_of_nonneg_right hK_ge (show 0 ≤ δ₀ * η_f ^ 2 by positivity)
          rw [div_mul_cancel₀ 2 (by positivity)] at hmul
          linarith
        linarith
      have hfejer_avg :
          δ₀ / 2 < ‖∑ k ∈ Finset.Ioo (-(K : ℤ)) (K : ℤ), (fejerWeight K k : ℂ) *
            ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, vertMode r_last F₂ k (g₂ (n : ℤ)))‖ := by
        have hswap :
            ∑ k ∈ Finset.Ioo (-(K : ℤ)) (K : ℤ), (fejerWeight K k : ℂ) *
              ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, vertMode r_last F₂ k (g₂ (n : ℤ))) =
            (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
              ∑ k ∈ Finset.Ioo (-(K : ℤ)) (K : ℤ),
                (fejerWeight K k : ℂ) * vertMode r_last F₂ k (g₂ (n : ℤ)) := by
          calc ∑ k ∈ Finset.Ioo (-(K : ℤ)) (K : ℤ), (fejerWeight K k : ℂ) *
                  ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, vertMode r_last F₂ k (g₂ (n : ℤ)))
            _ = ∑ k ∈ Finset.Ioo (-(K : ℤ)) (K : ℤ), (N : ℂ)⁻¹ *
                  ∑ n ∈ Finset.Icc 1 N,
                    (fejerWeight K k : ℂ) * vertMode r_last F₂ k (g₂ (n : ℤ)) :=
                Finset.sum_congr rfl fun k _ ↦ by rw [mul_left_comm, Finset.mul_sum]
            _ = (N : ℂ)⁻¹ * ∑ k ∈ Finset.Ioo (-(K : ℤ)) (K : ℤ),
                  ∑ n ∈ Finset.Icc 1 N,
                    (fejerWeight K k : ℂ) * vertMode r_last F₂ k (g₂ (n : ℤ)) :=
                (Finset.mul_sum _ _ _).symm
            _ = _ := by rw [Finset.sum_comm]
        have hdiff :
            ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
                (∑ k ∈ Finset.Ioo (-(K : ℤ)) (K : ℤ),
                  (fejerWeight K k : ℂ) * vertMode r_last F₂ k (g₂ (n : ℤ))) -
              (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F₂ (g₂ (n : ℤ))‖ ≤ δ₀ / 2 := by
          rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
          calc (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc 1 N, _‖
            _ ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
                  ‖(∑ k ∈ Finset.Ioo (-(K : ℤ)) (K : ℤ),
                    (fejerWeight K k : ℂ) * vertMode r_last F₂ k (g₂ (n : ℤ))) -
                    F₂ (g₂ (n : ℤ))‖ :=
                mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
            _ ≤ (N : ℝ)⁻¹ * ∑ _n ∈ Finset.Icc 1 N, (δ₀ / 2) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ hfejer_pt _) (by positivity)
            _ = δ₀ / 2 := by
                rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
                  ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hN_pos), one_mul]
        rw [hswap]
        have htri := norm_sub_norm_le
          ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F₂ (g₂ (n : ℤ)))
          ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
            ∑ k ∈ Finset.Ioo (-(K : ℤ)) (K : ℤ),
              (fejerWeight K k : ℂ) * vertMode r_last F₂ k (g₂ (n : ℤ)))
        rw [norm_sub_rev] at htri
        have havg₂' : δ₀ < ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F₂ (g₂ (n : ℤ))‖ := havg₂
        linarith
      obtain ⟨k_mode, _, hk_avg⟩ := fejer_mode_pigeonhole hK1 hδ₀0 _ hfejer_avg
      let δ_k : ℝ := δ₀ / (4 * (K : ℝ))
      have hδk0 : 0 < δ_k := by dsimp only [δ_k]; positivity
      have hδk1 : δ_k ≤ 1 := by
        dsimp only [δ_k]; have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
        rw [div_le_one (by positivity)]; dsimp only [δ₀]; linarith
      have hδk_inv : 1 / δ_k ≤ R ^ E_dk := by
        have h1 : 1 / δ_k = 8 * (K : ℝ) * (1 / δ) := by
          dsimp only [δ_k, δ₀]; field_simp [ne_of_gt hδ0, ne_of_gt hK_pos]; ring
        rw [h1]
        have h8 : (8 : ℝ) ≤ R ^ 3 :=
          (show (8 : ℝ) = 2 ^ 3 by norm_num).le.trans (pow_le_pow_left₀ zero_le_two hR2 3)
        calc 8 * (K : ℝ) * (1 / δ)
          _ ≤ R ^ 3 * R ^ E_K * R :=
              mul_le_mul (mul_le_mul h8 hK_le_R (by positivity) (by positivity))
                hδR (by positivity) (by positivity)
          _ = R ^ E_dk := by dsimp only [E_dk]; rw [← pow_add, ← pow_succ]; congr 1; omega
      let Fk : (Fin (d₁ + 1) → ℝ) → ℂ := vertMode r_last F₂ k_mode
      have hFk_bd (x : Fin (d₁ + 1) → ℝ) : ‖Fk x‖ ≤ 1 := norm_vertMode_le r_last hF₂_bd k_mode x
      have hFk_per : IsRightIntPeriodic c Fk := vertMode_rightIntPeriodic hc hlast hF₂_per k_mode
      have hFk_lip : IsLeftMalcevLip c L₂ Fk :=
        vertMode_leftMalcevLip hc hlast hF₂_cont hF₂_lip k_mode
      have hFk_cont : Continuous Fk :=
        continuous_vertMode hc hlast (by linarith) hF₂_cont hF₂_lip k_mode
      have hFk_freq (x : Fin (d₁ + 1) → ℝ) (t : ℝ) :
          Fk (Function.update x (Fin.last d₁) (x (Fin.last d₁) + t)) =
            charExp ((((k_mode : ℝ) * t : ℝ) : AddCircle (1 : ℝ))) * Fk x :=
        vertMode_update_last_add hc hlast hF₂_cont hF₂_per k_mode x t
      by_cases hk0 : k_mode = 0
      · have hFk_inv (x : Fin (d₁ + 1) → ℝ) (t : ℝ) :
            Fk (Function.update x (Fin.last d₁) (x (Fin.last d₁) + t)) = Fk x := by
          have h := hFk_freq x t; rw [hk0] at h; simpa using h
        have hFk_int : ∫ u, Fk u ∂unitCubeMeasure (d₁ + 1) = 0 := by
          dsimp only [Fk]
          rw [hk0, integral_vertMode_zero hc hlast hF₂_cont hF₂_bd hF₂_per, hF₂_int]
        obtain ⟨k, hk_ne, hk_char, hk_bd, hk_sm⟩ :=
          coord_dichotomy_zero_mode hd₁ hc hlat hg₂ hC_quot hδk0 hδk1 hN hL₂1 hR2 hQR
            hL₂_le_R hδk_inv hFk_cont hFk_per hFk_bd hFk_int hFk_lip hFk_inv hk_avg rfl
            (le_trans (le_max_left _ _) (le_max_right _ _))
        refine ⟨k, hk_ne, hk_char, hk_bd, ?_⟩
        rw [← hsm_eq k hk_char]
        exact hk_sm
      · obtain ⟨k, hk_ne, hk_char, hk_bd, hk_sm⟩ :=
          hnz_step hc hlat hg₂ hg₂0 hg₂_deg1 hδ0 hδ1 rfl hδk0 hδk1 hN hL₂1 hL₂_le_R hδk_inv
            hF₂_cont hF₂_per hF₂_bd hF₂_int hF₂_lip havg₂ hFk_cont hFk_per hFk_bd hFk_lip
            hk0 hFk_freq hk_avg
        have hpow : R ^ C_nz ≤ R ^ C_tot :=
          pow_le_pow_right₀ hR1 (le_trans (le_max_right _ _) (le_max_right _ _))
        refine ⟨k, hk_ne, hk_char, fun r ↦ (hk_bd r).trans hpow, ?_⟩
        rw [← hsm_eq k hk_char]
        exact hk_sm.trans hpow

/-- **Uniform Quantitative Coordinate Dichotomy**: for every step `s ≥ 1` and dimension `d ≥ 1`,
there exists a single exponent `C ≥ 1` depending ONLY on `(s, d)` such that
`CoordDichotomyForDeg s d deg C` holds for every valid monotone degree profile
`deg : Fin d → ℕ`. -/
theorem coord_malcev_dichotomy_uniform (s d : ℕ) (hs : 1 ≤ s) (hd : 1 ≤ d) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ (deg : Fin d → ℕ), (∀ r : Fin d, 1 ≤ deg r ∧ deg r ≤ s) → Monotone deg →
        CoordDichotomyForDeg s d deg C := by
  let degOf : (Fin d → Fin s) → Fin d → ℕ := fun f r ↦ (f r).val + 1
  have hdegOf_bd (f : Fin d → Fin s) (r : Fin d) :
      1 ≤ degOf f r ∧ degOf f r ≤ s :=
    ⟨Nat.succ_le_succ (Nat.zero_le _), (f r).isLt⟩
  have hall (f : Fin d → Fin s) :
      ∃ C : ℕ, 1 ≤ C ∧ (Monotone (degOf f) → CoordDichotomyForDeg s d (degOf f) C) := by
    by_cases hmono : Monotone (degOf f)
    · obtain ⟨C, hC⟩ :=
        coord_malcev_dichotomy_for_deg s hs (degProfile s (degOf f)) d hd (degOf f)
          (hdegOf_bd f) hmono rfl
      exact ⟨C, hC.one_le, fun _ ↦ hC⟩
    · exact ⟨1, le_rfl, fun h ↦ absurd h hmono⟩
  choose C_fn _ hC_fn using hall
  let C_unif : ℕ := max 1 (Finset.univ.sup C_fn)
  refine ⟨C_unif, le_max_left _ _, fun deg hdeg hmono ↦ ?_⟩
  let f : Fin d → Fin s := fun r ↦ ⟨deg r - 1, by have := hdeg r; omega⟩
  have hf_eq : degOf f = deg := funext fun r ↦ by
    dsimp only [degOf, f]; have := (hdeg r).1; omega
  have hCf := hC_fn f (hf_eq.symm ▸ hmono)
  have hCle : C_fn f ≤ C_unif :=
    (Finset.le_sup (f := C_fn) (Finset.mem_univ f)).trans (le_max_right _ _)
  refine ⟨le_max_left _ _, ?_⟩
  intro Q δ B L N c g F hc hlat hg hδ0 hδ1 hN hB hL hF_cont hF_per hF_bd hF_lip hfail
  have hR1 : (1 : ℝ) ≤ Q / δ := by rw [one_le_div hδ0]; linarith [hc.2.2.1]
  have hpow : (Q / δ) ^ C_fn f ≤ (Q / δ) ^ C_unif := pow_le_pow_right₀ hR1 hCle
  rw [← hf_eq] at hc hg
  obtain ⟨k, hk_ne, hk_char, hk_bd, hk_sm⟩ :=
    hCf.apply hc hlat hg hδ0 hδ1 hN hB hL hF_cont hF_per hF_bd hF_lip hfail
  exact ⟨k, hk_ne, hk_char, fun r ↦ (hk_bd r).trans hpow, hk_sm.trans hpow⟩

end QuotientGroup
