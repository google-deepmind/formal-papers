module

public import PaperLib.Analysis.OperatorAlgebraClassification.PopaQuantization

import PaperLib.Analysis.OperatorAlgebraClassification.PopaBlock
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Order.Zorn
import TauCeti.Analysis.CStarAlgebra.SelfAdjointSpectrumInterval

/-!
# Popa's Algebraic Exhaustion Theorem for Injective Type $\mathrm{II}_1$ Factors

This module proves Popa's exhaustion theorem: in any injective concrete Type $\mathrm{II}_1$
factor $(M, D)$ with unique tracial state $\tau$, any finite subset of $M$ can be approximated
arbitrarily well in $\|\cdot\|_2$ by a finite direct sum of finite-dimensional matrix subalgebras
$\bigoplus_{l} M_{k_l}(\mathbb{C}) \subseteq M$ whose units partition $1$.
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder ENNReal NNReal

namespace VonNeumannAlgebra

section PopaExhaustion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

/-- Any self-adjoint element `a ∈ M` is a real linear combination of a unitary `w` and `star w`. -/
lemma decompose_selfAdjoint_two_unitaries (a : M) (ha : IsSelfAdjoint a) :
    ∃ (w : M) (c : ℝ),
      star w * w = 1 ∧ w * star w = 1 ∧ a = (c : ℂ) • w + (c : ℂ) • star w := by
  set r : ℝ := ‖a‖ + 1
  have hr_pos : 0 < r := by positivity
  let a' : M := ((r⁻¹ : ℝ) : ℂ) • a
  have ha'_sa : IsSelfAdjoint a' := by
    change star (((r⁻¹ : ℝ) : ℂ) • a) = ((r⁻¹ : ℝ) : ℂ) • a
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, ha.star_eq]
  have ha'_norm : ‖a'‖ ≤ 1 := by
    dsimp only [a']
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
    have h1 : ‖a‖ ≤ r := by dsimp only [r]; linarith
    calc r⁻¹ * ‖a‖ ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hr_pos.le)
      _ = 1 := inv_mul_cancel₀ hr_pos.ne'
  let f : ℝ → ℝ := fun t ↦ Real.sqrt (1 - t ^ 2)
  have hf_cont : Continuous f := Continuous.sqrt (continuous_const.sub (continuous_pow 2))
  let s : M := cfc f a'
  have hs_sa : IsSelfAdjoint s := by
    change star (cfc f a') = cfc f a'
    rw [← cfc_star f a']
    exact cfc_congr fun _ _ ↦ star_trivial _
  have ha'_comm_s : a' * s = s * a' := by
    have h1 : a' = cfc (id : ℝ → ℝ) a' := (cfc_id ℝ a' ha'_sa).symm
    conv_lhs => rw [h1]
    conv_rhs => rw [h1]
    rw [← cfc_mul id f a' continuous_id.continuousOn hf_cont.continuousOn,
      ← cfc_mul f id a' hf_cont.continuousOn continuous_id.continuousOn]
    exact cfc_congr fun t _ ↦ mul_comm t (f t)
  have hpyth : a' * a' + s * s = 1 := by
    have hspec : spectrum ℝ a' ⊆ Set.Icc (-1) 1 :=
      (ha'_sa.norm_le_iff_spectrum_subset_Icc zero_le_one).mp ha'_norm
    have h1 : a' * a' = cfc (fun t : ℝ ↦ t * t) a' := by
      conv_lhs => rw [← cfc_id ℝ a' ha'_sa]
      exact (cfc_mul id id a' continuous_id.continuousOn continuous_id.continuousOn).symm
    have h2 : s * s = cfc (fun t : ℝ ↦ f t * f t) a' :=
      (cfc_mul f f a' hf_cont.continuousOn hf_cont.continuousOn).symm
    rw [h1, h2, ← cfc_add a' (fun t : ℝ ↦ t * t) (fun t : ℝ ↦ f t * f t)
      (continuous_id.mul continuous_id).continuousOn (hf_cont.mul hf_cont).continuousOn]
    have hcongr : cfc (fun t : ℝ ↦ t * t + f t * f t) a' = cfc (1 : ℝ → ℝ) a' := by
      refine cfc_congr fun t ht ↦ ?_
      have hIcc := hspec ht
      have hnn : 0 ≤ 1 - t ^ 2 := by nlinarith [hIcc.1, hIcc.2]
      dsimp only [f]
      rw [Real.mul_self_sqrt hnn, Pi.one_apply]
      ring
    rw [hcongr, cfc_one ℝ a']
  let w : M := a' + Complex.I • s
  have hw_star : star w = a' - Complex.I • s := by
    dsimp only [w]
    rw [star_add, ha'_sa.star_eq, star_smul, Complex.star_def, Complex.conj_I, hs_sa.star_eq,
      neg_smul, sub_eq_add_neg]
  have h1 : (Complex.I • s) * (Complex.I • s) = -(s * s) := by
    rw [smul_mul_smul_comm, Complex.I_mul_I, neg_one_smul]
  have h2 : a' * (Complex.I • s) = Complex.I • (s * a') := by rw [mul_smul_comm, ha'_comm_s]
  have h3 : (Complex.I • s) * a' = Complex.I • (s * a') := smul_mul_assoc _ _ _
  have hwu1 : star w * w = 1 := by
    rw [hw_star]; dsimp only [w]
    rw [sub_mul, mul_add, mul_add, h1, h2, h3]
    calc a' * a' + Complex.I • (s * a') - (Complex.I • (s * a') + -(s * s))
        = a' * a' + s * s := by abel
      _ = 1 := hpyth
  have hwu2 : w * star w = 1 := by
    rw [hw_star]; dsimp only [w]
    rw [add_mul, mul_sub, mul_sub, h1, h2, h3]
    calc a' * a' - Complex.I • (s * a') + (Complex.I • (s * a') - -(s * s))
        = a' * a' + s * s := by abel
      _ = 1 := hpyth
  refine ⟨w, r / 2, hwu1, hwu2, ?_⟩
  have hsum : w + star w = (2 : ℂ) • a' := by
    rw [hw_star]; dsimp only [w]
    rw [show (2 : ℂ) • a' = a' + a' by rw [two_smul]]
    abel
  rw [← smul_add, hsum, smul_smul]
  dsimp only [a']
  rw [smul_smul]
  have hcoeff : ((r / 2 : ℝ) : ℂ) * (2 : ℂ) * ((r⁻¹ : ℝ) : ℂ) = 1 := by
    push_cast
    have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    field_simp [hrne]
  rw [hcoeff, one_smul]

/-- Every element `x ∈ M` is a `ℂ`-linear combination of 4 unitaries in `M`. -/
lemma decompose_four_unitaries (x : M) :
    ∃ (u : Fin 4 → M) (c : Fin 4 → ℂ),
      (∀ i, star (u i) * u i = 1 ∧ u i * star (u i) = 1) ∧
      x = ∑ i : Fin 4, c i • u i := by
  let a : M := ((2 : ℂ)⁻¹) • (x + star x)
  let b : M := (-(Complex.I / 2)) • (x - star x)
  have ha : IsSelfAdjoint a := by
    change star (((2 : ℂ)⁻¹) • (x + star x)) = ((2 : ℂ)⁻¹) • (x + star x)
    rw [star_smul, star_add, star_star, add_comm, Complex.star_def, map_inv₀, Complex.conj_ofNat]
  have hb : IsSelfAdjoint b := by
    change star ((-(Complex.I / 2)) • (x - star x)) = (-(Complex.I / 2)) • (x - star x)
    rw [star_smul, star_sub, star_star, Complex.star_def, map_neg, map_div₀, Complex.conj_I,
      Complex.conj_ofNat, neg_div, neg_neg, ← neg_sub x (star x), smul_neg, ← neg_smul]
  have hx_ab : x = a + Complex.I • b := by
    dsimp only [a, b]
    rw [smul_smul, smul_add, smul_sub]
    have hI : Complex.I * -(Complex.I / 2) = (2 : ℂ)⁻¹ := by
      have : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination -(1 / 2 : ℂ) * this
    rw [hI]
    have hhalf : (2 : ℂ)⁻¹ • x + (2 : ℂ)⁻¹ • x = x := by
      rw [← add_smul, show (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ = 1 by norm_num, one_smul]
    calc x = (2 : ℂ)⁻¹ • x + (2 : ℂ)⁻¹ • x := hhalf.symm
      _ = (2 : ℂ)⁻¹ • x + (2 : ℂ)⁻¹ • star x + ((2 : ℂ)⁻¹ • x - (2 : ℂ)⁻¹ • star x) := by abel
  obtain ⟨w₁, c₁, hw₁1, hw₁2, ha_eq⟩ := decompose_selfAdjoint_two_unitaries a ha
  obtain ⟨w₂, c₂, hw₂1, hw₂2, hb_eq⟩ := decompose_selfAdjoint_two_unitaries b hb
  let u : Fin 4 → M := ![w₁, star w₁, w₂, star w₂]
  let c : Fin 4 → ℂ := ![(c₁ : ℂ), (c₁ : ℂ), Complex.I * (c₂ : ℂ), Complex.I * (c₂ : ℂ)]
  refine ⟨u, c, fun i ↦ ?_, ?_⟩
  · fin_cases i <;> simp [u, hw₁1, hw₁2, hw₂1, hw₂2]
  · rw [Fin.sum_univ_four]
    simp only [u, c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_smul]
    rw [hx_ab, ha_eq, hb_eq, smul_add]
    abel

/-- For any family of pairwise orthogonal projections `p : S → M` with strictly positive trace,
the trace of `projSupFamily p` equals the supremum of all finite partial sums. -/
lemma projSupFamily_trace_eq_sSup {D : M → ℝ≥0∞} (hT : StarProjection.IsTypeII1Factor M D)
    {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    (hτ_proj : ∀ p : M, IsStarProjection p → τ p = ((D p).toReal : ℂ))
    {S : Type*} (p : S → M) (hp : ∀ x, IsStarProjection (p x))
    (horth : ∀ x y, x ≠ y → p x * p y = 0) (hp_pos : ∀ x, 0 < (τ (p x)).re) :
    (τ (projSupFamily p)).re =
      sSup { r : ℝ | ∃ F : Finset S, r = ∑ x ∈ F, (τ (p x)).re } := by
  have hP := isStarProjection_projSupFamily p
  have hfin_le : ∀ F : Finset S, ∑ x ∈ F, (τ (p x)).re ≤ (τ (projSupFamily p)).re := fun F ↦ by
    have hFp : IsStarProjection (∑ x ∈ F, p x) :=
      isStarProjection_finset_sum F p (fun x _ ↦ hp x) (fun x _ y _ hxy ↦ horth x y hxy)
    have hFle : StarProjection.ProjLe (∑ x ∈ F, p x) (projSupFamily p) := by
      rw [StarProjection.projLe_iff, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ ↦ (projLe_projSupFamily p hp x).mul_eq
    have hsubp := projLe_isStarProjection_sub hP hFp hFle
    have hnn : 0 ≤ (τ (projSupFamily p - ∑ x ∈ F, p x)).re := by
      rw [hτ_proj _ hsubp, Complex.ofReal_re]; exact ENNReal.toReal_nonneg
    rw [map_sub, map_sum, Complex.sub_re, Complex.re_sum] at hnn
    linarith
  have hS_cnt : Countable S := by
    let A : ℕ → Set S := fun n ↦ { x : S | ((n : ℝ) + 1)⁻¹ ≤ (τ (p x)).re }
    have hA_fin : ∀ n : ℕ, (A n).Finite := fun n ↦ by
      by_contra hinf
      obtain ⟨F, hFA, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf (n + 2)
      have h1 : (F.card : ℝ) * ((n : ℝ) + 1)⁻¹ ≤ 1 := by
        have hsum_le : ∑ x ∈ F, ((n : ℝ) + 1)⁻¹ ≤ ∑ x ∈ F, (τ (p x)).re :=
          Finset.sum_le_sum fun x hx ↦ hFA hx
        have hP_le1 : (τ (projSupFamily p)).re ≤ 1 := by
          have hsub := projLe_isStarProjection_sub isStarProjection_one_mem hP
            (by rw [StarProjection.projLe_iff, mul_one])
          have hnn : 0 ≤ (τ (1 - projSupFamily p)).re := by
            rw [hτ_proj _ hsub, Complex.ofReal_re]; exact ENNReal.toReal_nonneg
          rw [map_sub, hτ.map_one, Complex.sub_re, Complex.one_re] at hnn
          linarith
        have hcard_eq : ∑ _x ∈ F, ((n : ℝ) + 1)⁻¹ = (F.card : ℝ) * ((n : ℝ) + 1)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
        linarith [hfin_le F]
      rw [hFcard] at h1
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hmul := mul_le_mul_of_nonneg_right h1 hpos.le
      rw [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one, one_mul] at hmul
      have hcast : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
      linarith
    have huniv : (Set.univ : Set S) = ⋃ n : ℕ, A n := by
      ext x; simp only [Set.mem_univ, Set.mem_iUnion, true_iff, A, Set.mem_ofPred_eq]
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hp_pos x)
      exact ⟨n, by simpa [one_div] using hn.le⟩
    exact Set.countable_univ_iff.mp (huniv ▸ Set.countable_iUnion fun n ↦ (hA_fin n).countable)
  classical
  obtain ⟨f, hf_inj⟩ := @exists_injective_nat S hS_cnt
  let q : ℕ → M := fun n ↦ if h : ∃ x : S, f x = n then p h.choose else 0
  have hqp : ∀ n, IsStarProjection (q n) := fun n ↦ by
    dsimp only [q]
    split_ifs with h
    · exact hp h.choose
    · exact ⟨by change (0 : M) * 0 = 0; exact zero_mul 0,
        by change star (0 : M) = 0; exact star_zero M⟩
  have hqo : ∀ i j, i ≠ j → q i * q j = 0 := fun i j hij ↦ by
    dsimp only [q]
    split_ifs with hi hj
    · exact horth hi.choose hj.choose fun h ↦ hij (by rw [← hi.choose_spec, ← hj.choose_spec, h])
    · exact mul_zero _
    · exact zero_mul _
    · exact zero_mul _
  have hq_sup_eq : projSupFamily q = projSupFamily p := by
    have h1 : StarProjection.ProjLe (projSupFamily q) (projSupFamily p) :=
      projSupFamily_projLe hqp hP fun n ↦ by
        dsimp only [q]
        split_ifs with h
        · exact projLe_projSupFamily p hp h.choose
        · rw [StarProjection.projLe_iff, zero_mul]
    have h2 : StarProjection.ProjLe (projSupFamily p) (projSupFamily q) :=
      projSupFamily_projLe hp (isStarProjection_projSupFamily q) fun x ↦ by
        have hqfx : q (f x) = p x := by
          have hex : ∃ y : S, f y = f x := ⟨x, rfl⟩
          dsimp only [q]
          simp only [hex, ↓reduceDIte]
          rw [hf_inj hex.choose_spec]
        rw [← hqfx]
        exact projLe_projSupFamily q hqp (f x)
    calc projSupFamily q = projSupFamily q * projSupFamily p := h1.mul_eq.symm
      _ = star (projSupFamily p * projSupFamily q) := by
          rw [star_mul, hP.isSelfAdjoint.star_eq,
            (isStarProjection_projSupFamily q).isSelfAdjoint.star_eq]
      _ = projSupFamily p := by rw [h2.mul_eq, hP.isSelfAdjoint.star_eq]
  have hD_tsum : D (projSupFamily p) = ∑' n : ℕ, D (q n) := by
    rw [← hq_sup_eq]
    exact dimension_projSupFamily_eq_tsum hT hqp hqo
  have hDq_ne_top : ∀ n : ℕ, D (q n) ≠ ⊤ := fun n ↦ by
    have hm : D (q n) ∈ StarProjection.dimensionRange M D :=
      StarProjection.mem_dimensionRange_iff.mpr ⟨q n, hqp n, rfl⟩
    rw [hT.2.2.2, StarProjection.mem_typeII1Range_iff] at hm
    exact (hm.trans_lt ENNReal.one_lt_top).ne
  set E : Set ℝ := { r : ℝ | ∃ F : Finset S, r = ∑ x ∈ F, (τ (p x)).re }
  have hE_ne : E.Nonempty := ⟨0, ∅, by simp⟩
  have hE_bdd : BddAbove E := ⟨(τ (projSupFamily p)).re, fun _ ⟨F, hF⟩ ↦ hF ▸ hfin_le F⟩
  refine le_antisymm ?_ (csSup_le hE_ne fun _ ⟨F, hF⟩ ↦ hF ▸ hfin_le F)
  have htsum_eq : (τ (projSupFamily p)).re = ∑' n : ℕ, (τ (q n)).re := by
    rw [hτ_proj _ hP, Complex.ofReal_re, hD_tsum, ENNReal.tsum_toReal_eq hDq_ne_top]
    refine tsum_congr fun n ↦ ?_
    rw [hτ_proj _ (hqp n), Complex.ofReal_re]
  rw [htsum_eq]
  have hsum_q : Summable (fun n : ℕ ↦ (τ (q n)).re) := by
    refine summable_of_sum_le (c := (τ (projSupFamily q)).re) (fun n ↦ ?_) (fun G ↦ ?_)
    · rw [hτ_proj _ (hqp n), Complex.ofReal_re]; exact ENNReal.toReal_nonneg
    · have hGp := isStarProjection_finset_sum G q (fun n _ ↦ hqp n) (fun i _ j _ hij ↦ hqo i j hij)
      have hGle : StarProjection.ProjLe (∑ n ∈ G, q n) (projSupFamily q) := by
        rw [StarProjection.projLe_iff, Finset.sum_mul]
        exact Finset.sum_congr rfl fun n _ ↦ (projLe_projSupFamily q hqp n).mul_eq
      have hsub := projLe_isStarProjection_sub (isStarProjection_projSupFamily q) hGp hGle
      have hnn : 0 ≤ (τ (projSupFamily q - ∑ n ∈ G, q n)).re := by
        rw [hτ_proj _ hsub, Complex.ofReal_re]; exact ENNReal.toReal_nonneg
      rw [map_sub, map_sum, Complex.sub_re, Complex.re_sum] at hnn
      linarith
  refine hsum_q.tsum_le_of_sum_range_le fun N ↦ ?_
  let G := (Finset.range N).filter fun n ↦ ∃ x : S, f x = n
  let F : Finset S := G.attach.image fun n ↦ (Finset.mem_filter.mp n.property).2.choose
  have hsum_F : ∑ n ∈ G.attach, (τ (p (Finset.mem_filter.mp n.property).2.choose)).re =
      ∑ n ∈ G.attach, (τ (q n.val)).re := by
    refine Finset.sum_congr rfl fun ⟨n, hn⟩ _ ↦ ?_
    have hex : ∃ x : S, f x = n := (Finset.mem_filter.mp hn).2
    dsimp only [q]
    simp only [hex, ↓reduceDIte]
  have hsum_eq' : ∑ n ∈ Finset.range N, (τ (q n)).re = ∑ x ∈ F, (τ (p x)).re := by
    calc ∑ n ∈ Finset.range N, (τ (q n)).re = ∑ n ∈ G, (τ (q n)).re := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          by_cases h : ∃ x : S, f x = n
          · simp only [h, ↓reduceIte]
          · simp only [h, ↓reduceIte, q, ↓reduceDIte, map_zero, Complex.zero_re]
      _ = ∑ n ∈ G.attach, (τ (q n.val)).re := (Finset.sum_attach G _).symm
      _ = ∑ n ∈ G.attach, (τ (p (Finset.mem_filter.mp n.property).2.choose)).re := hsum_F.symm
      _ = ∑ x ∈ F, (τ (p x)).re := by
          symm
          refine Finset.sum_image ?_
          rintro ⟨n₁, hn₁⟩ _ ⟨n₂, hn₂⟩ _ heq
          apply Subtype.ext
          dsimp only at heq ⊢
          rw [← (Finset.mem_filter.mp hn₁).2.choose_spec,
            ← (Finset.mem_filter.mp hn₂).2.choose_spec, heq]
  rw [hsum_eq']
  exact le_csSup hE_bdd ⟨F, rfl⟩

/-- Off-diagonal $L^2$-defect bound for the supremum projection `P` of an orthogonal family of
quantized blocks and its complement `Q = 1 - P`. -/
private lemma popaBlock_offDiag_sum_le {D : M → ℝ≥0∞}
    {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    (hτ_proj : ∀ p : M, IsStarProjection p → τ p = ((D p).toReal : ℂ))
    {m : ℕ} (u : Fin m → M) (hu : ∀ j, star (u j) * u j = 1 ∧ u j * star (u j) = 1)
    {α t : ℝ} (S : Set (PopaBlock M m))
    (hS_orth : S.Pairwise fun β₁ β₂ ↦ β₁.p * β₂.p = 0)
    (ht_def : t = sSup { r : ℝ | ∃ F : Finset S, r = ∑ β ∈ F, (τ β.val.p).re })
    (ht_le1 : t ≤ 1)
    (hS_err : ∀ F : Finset S,
      ∑ β ∈ F, ∑ j : Fin m, ‖τ.toGNS (u j * β.val.p - β.val.b j)‖ ^ 2 ≤ popaBarrier α t)
    {P : M} (hP_def : P = projSupFamily (fun β : S ↦ β.val.p))
    (hPp : IsStarProjection P) (hP_τ : (τ P).re = t) :
    ∑ j : Fin m, ‖τ.toGNS (P * u j * (1 - P))‖ ^ 2 ≤ popaBarrier α t := by
  let Q : M := 1 - P
  have hQp : IsStarProjection Q := hPp.one_sub
  have hQP : Q * P = 0 := by
    dsimp only [Q]; rw [sub_mul, one_mul, hPp.isIdempotentElem.eq, sub_self]
  have h_QuP_le : ∑ j : Fin m, ‖τ.toGNS (Q * u j * P)‖ ^ 2 ≤ popaBarrier α t := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let δ₀ : ℝ := min 1 (δ / (3 * ((m : ℝ) + 1)))
    have hδ₀_pos : 0 < δ₀ := lt_min one_pos (by positivity)
    have hF_ex : ∃ F : Finset S, t - δ₀ ^ 2 < ∑ β ∈ F, (τ β.val.p).re := by
      have hne : { r : ℝ | ∃ F : Finset S, r = ∑ β ∈ F, (τ β.val.p).re }.Nonempty := ⟨0, ∅, by simp⟩
      have hlt : t - δ₀ ^ 2 < sSup { r : ℝ | ∃ F : Finset S, r = ∑ β ∈ F, (τ β.val.p).re } := by
        rw [← ht_def]; nlinarith [sq_pos_of_pos hδ₀_pos]
      obtain ⟨_, ⟨F, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hne hlt
      exact ⟨F, hr⟩
    obtain ⟨F, hF_gt⟩ := hF_ex
    let P_F : M := ∑ β ∈ F, β.val.p
    have hPFp : IsStarProjection P_F :=
      isStarProjection_finset_sum F (fun β : S ↦ β.val.p) (fun β _ ↦ β.val.hp)
        (fun β₁ _ β₂ _ hne ↦ hS_orth β₁.property β₂.property (Subtype.coe_ne_coe.mpr hne))
    have hPFle : StarProjection.ProjLe P_F P := by
      rw [StarProjection.projLe_iff, Finset.sum_mul, hP_def]
      exact Finset.sum_congr rfl fun β _ ↦ (projLe_projSupFamily _ (fun b : S ↦ b.val.hp) β).mul_eq
    have hdiffp := projLe_isStarProjection_sub hPp hPFp hPFle
    have hdiff_norm : ‖τ.toGNS (P - P_F)‖ ≤ δ₀ := by
      have hsq : ‖τ.toGNS (P - P_F)‖ ^ 2 ≤ δ₀ ^ 2 := by
        rw [norm_toGNS_proj_sq τ hdiffp, map_sub, map_sum, Complex.sub_re, Complex.re_sum, hP_τ]
        linarith
      nlinarith [norm_nonneg (τ.toGNS (P - P_F)), hδ₀_pos]
    have hQp0 : ∀ β ∈ F, Q * β.val.p = 0 := fun β _ ↦ by
      have hle : StarProjection.ProjLe β.val.p P :=
        hP_def ▸ projLe_projSupFamily (fun b : S ↦ b.val.p) (fun b ↦ b.val.hp) β
      calc Q * β.val.p = Q * (P * β.val.p) := by rw [hle.mul_eq_right β.val.hp hPp]
        _ = (Q * P) * β.val.p := by rw [mul_assoc]
        _ = 0 := by rw [hQP, zero_mul]
    have hPF_le1 : (τ P_F).re ≤ 1 := by
      have hdiff_nn : 0 ≤ (τ (P - P_F)).re := by
        rw [hτ_proj _ hdiffp, Complex.ofReal_re]; exact ENNReal.toReal_nonneg
      rw [map_sub, Complex.sub_re, hP_τ] at hdiff_nn
      linarith
    have hmδ : (m : ℝ) * (3 * δ₀) ≤ δ := by
      have h1 : δ₀ ≤ δ / (3 * ((m : ℝ) + 1)) := min_le_right _ _
      have h2 : 3 * ((m : ℝ) + 1) * δ₀ ≤ δ := by
        have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 3 * ((m : ℝ) + 1) by positivity)
        rwa [mul_div_cancel₀ _ (show 3 * ((m : ℝ) + 1) ≠ 0 by positivity)] at this
      nlinarith
    exact popaBlock_offDiag_delta_le hτ u hu hQp F hS_orth hQp0 rfl hPFp hPF_le1
      (hS_err F) (min_le_left _ _) hmδ hdiff_norm
  have heq : ∑ j : Fin m, ‖τ.toGNS (P * u j * (1 - P))‖ ^ 2 =
      ∑ j : Fin m, ‖τ.toGNS (Q * u j * P)‖ ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ norm_toGNS_proj_unitary_orth_eq hτ hPp (hu j)
  exact heq.trans_le h_QuP_le

/-- Abstract corner quantization step: given an injective Type $\mathrm{II}_1$ corner algebra `N`
embedding into `M` via `ι : N →⋆ₙₐ[ℂ] M` with `ι 1 = Q = 1 - P`, produces a new quantized block
`β₀` orthogonal to `P` satisfying Popa's convex barrier increment bound. -/
private lemma popaBlock_from_corner
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {N : VonNeumannAlgebra K} {D : M → ℝ≥0∞} {D_N : N → ℝ≥0∞}
    (hN_inj : N.IsInjective) (hN_T : StarProjection.IsTypeII1Factor N D_N)
    {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    (hτ_proj : ∀ p : M, IsStarProjection p → τ p = ((D p).toReal : ℂ))
    (ι : N →⋆ₙₐ[ℂ] M) {P Q : M} (hPp : IsStarProjection P) (hQp : IsStarProjection Q)
    (hPQ : P * Q = 0) (hQP : Q * P = 0) (hPQ1 : P + Q = 1)
    (hι1 : ι 1 = Q) (hD_N : ∀ r : N, D_N r = (D Q)⁻¹ * D (ι r))
    {m : ℕ} (u : Fin m → M) (hu : ∀ j, star (u j) * u j = 1 ∧ u j * star (u j) = 1)
    (X : Fin m → N) (hιX : ∀ j, ι (X j) = Q * u j * Q) (hX_norm : ∀ j, ‖X j‖ ≤ 1)
    {α γ t : ℝ} (hα : 0 < α) (hγ : 0 < γ) (ht_nn : 0 ≤ t) (ht_lt : t < 1 - γ)
    (hQ_τ : (τ Q).re = 1 - t)
    (h_PuQ_le : ∑ j : Fin m, ‖τ.toGNS (P * u j * Q)‖ ^ 2 ≤ popaBarrier α t) :
    ∃ β₀ : PopaBlock M m,
      0 < (τ β₀.p).re ∧
      P * β₀.p = 0 ∧ β₀.p * P = 0 ∧
      t + (τ β₀.p).re ≤ 1 - γ ∧
      ∑ j : Fin m, ‖τ.toGNS (u j * β₀.p - β₀.b j)‖ ^ 2 ≤
        popaBarrier α (t + (τ β₀.p).re) - popaBarrier α t := by
  have hQ_pos : 0 < (τ Q).re := by rw [hQ_τ]; linarith
  let τ_N : N →ₚ[ℂ] ℂ := scaledPullbackState τ ι (inv_nonneg.mpr hQ_pos.le)
  have hτ_N_re : ∀ x : N, (τ_N x).re = (1 - t)⁻¹ * (τ (ι x)).re := fun x ↦ by
    rw [scaledPullbackState_re, hQ_τ]
  have hτ_N_norm : ∀ x : N, ‖τ_N.toGNS x‖ ^ 2 = (1 - t)⁻¹ * ‖τ.toGNS (ι x)‖ ^ 2 := fun x ↦ by
    rw [scaledPullbackState_norm_sq, hQ_τ]
  have hτ_N : τ_N.IsTracialState := by
    refine ⟨?_, fun x y ↦ ?_⟩
    · have hQ_τC : τ Q = ((τ Q).re : ℂ) := by rw [hτ_proj Q hQp, Complex.ofReal_re]
      rw [scaledPullbackState_apply, hι1]
      conv_lhs => rhs; rw [hQ_τC]
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ hQ_pos.ne', Complex.ofReal_one]
    · rw [scaledPullbackState_apply, scaledPullbackState_apply, nu_map_mul ι, nu_map_mul ι,
        hτ.map_mul_comm]
  have hτ_N_proj : ∀ r : N, IsStarProjection r → τ_N r = ((D_N r).toReal : ℂ) := fun r hr ↦ by
    have hιr : IsStarProjection (ι r) :=
      ⟨by change ι r * ι r = ι r; rw [← nu_map_mul ι, hr.isIdempotentElem.eq],
       by change star (ι r) = ι r; rw [← nu_map_star ι, hr.isSelfAdjoint.star_eq]⟩
    have hDQ_toReal : (D Q).toReal = (τ Q).re := by rw [hτ_proj Q hQp, Complex.ofReal_re]
    rw [scaledPullbackState_apply, hτ_proj (ι r) hιr, hD_N r, ENNReal.toReal_mul,
      ENNReal.toReal_inv, hDQ_toReal, Complex.ofReal_mul]
  have hι_mul_Q : ∀ x : N, ι x * Q = ι x ∧ Q * ι x = ι x := fun x ↦
    ⟨by rw [← hι1, ← nu_map_mul ι, mul_one], by rw [← hι1, ← nu_map_mul ι, one_mul]⟩
  have hι_defect : ∀ j : Fin m, ι (1 - star (X j) * X j) = star (P * u j * Q) * (P * u j * Q) :=
    fun j ↦ corner_defect_eq ι hPp hQp hPQ1 (hu j).1 hι1 (hιX j)
  choose v hv1 hv2 hv_bound using fun j : Fin m ↦
    exists_unitary_polar_completion hN_T (τ := τ_N) (hX_norm j)
  let h_N : N := ∑ j : Fin m, (1 - star (X j) * X j)
  have hh_N : 0 ≤ h_N := Finset.sum_nonneg fun j _ ↦
    sub_nonneg.mpr (star_mul_self_le_one_of_norm_le_one (hX_norm j))
  have hh_N_tr : (τ_N h_N).re ≤ popaBarrier α t / (1 - t) := by
    rw [hτ_N_re, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by linarith))
    dsimp only [h_N]
    rw [nu_map_sum ι, map_sum, Complex.re_sum]
    calc ∑ j : Fin m, (τ (ι (1 - star (X j) * X j))).re
        = ∑ j : Fin m, ‖τ.toGNS (P * u j * Q)‖ ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hι_defect j, norm_toGNS_sq_eq_re]
      _ ≤ popaBarrier α t := h_PuQ_le
  have hτ_max_pos : 0 < (1 - γ - t) / (1 - t) := div_pos (by linarith) (by linarith)
  obtain ⟨p_N, k, e_N, b_N, hp_N, hp_N_pos, hp_N_le, hk_pos, he_N_star, he_N_mul, he_N_sum,
      hb_N_span, hb_N_err, hh_N_bound⟩ :=
    exists_quantized_matrix_subalgebra hN_inj hN_T hτ_N hτ_N_proj v (fun j ↦ ⟨hv1 j, hv2 j⟩)
      hh_N (div_pos hα (by norm_num : (0 : ℝ) < 6)) (div_pos hα (by norm_num : (0 : ℝ) < 4))
      hτ_max_pos
  exact popaBlock_lift_from_corner ι hPp hQp hPQ hQP hPQ1 hι_mul_Q u X v hιX hι_defect hv_bound
    hα hγ ht_nn ht_lt hτ_N_re hτ_N_norm rfl hh_N_tr hp_N hp_N_pos hp_N_le hk_pos he_N_star
    he_N_mul he_N_sum hb_N_span hb_N_err hh_N_bound

/-- Corner extension step for Popa's Zorn exhaustion: given a set `S` of pairwise orthogonal blocks
whose total trace `t` satisfies `t < 1 - γ` and whose total error is bounded by `popaBarrier α t`,
there exists a new nonzero block `β₀` orthogonal to all blocks in `S` whose trace `s` satisfies
`t + s ≤ 1 - γ` and whose error is at most `popaBarrier α (t + s) - popaBarrier α t`. -/
private lemma popaBlock_extension_step {D : M → ℝ≥0∞} (hM : M.IsInjective)
    (hT : StarProjection.IsTypeII1Factor M D) {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    (hτ_proj : ∀ p : M, IsStarProjection p → τ p = ((D p).toReal : ℂ))
    {m : ℕ} (u : Fin m → M) (hu : ∀ j, star (u j) * u j = 1 ∧ u j * star (u j) = 1)
    {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (S : Set (PopaBlock M m))
    (hS_pos : ∀ β ∈ S, 0 < (τ β.p).re)
    (hS_orth : S.Pairwise fun β₁ β₂ ↦ β₁.p * β₂.p = 0)
    (t : ℝ) (ht_def : t = sSup { r : ℝ | ∃ F : Finset S, r = ∑ β ∈ F, (τ β.val.p).re })
    (ht_lt : t < 1 - γ)
    (hS_err : ∀ F : Finset S,
      ∑ β ∈ F, ∑ j : Fin m, ‖τ.toGNS (u j * β.val.p - β.val.b j)‖ ^ 2 ≤ popaBarrier α t) :
    ∃ β₀ : PopaBlock M m,
      0 < (τ β₀.p).re ∧
      (∀ β ∈ S, β.p * β₀.p = 0 ∧ β₀.p * β.p = 0) ∧
      t + (τ β₀.p).re ≤ 1 - γ ∧
      ∑ j : Fin m, ‖τ.toGNS (u j * β₀.p - β₀.b j)‖ ^ 2 ≤
        popaBarrier α (t + (τ β₀.p).re) - popaBarrier α t := by
  let P : M := projSupFamily (fun β : S ↦ β.val.p)
  have hPp : IsStarProjection P := isStarProjection_projSupFamily _
  let Q : M := 1 - P
  have hQp : IsStarProjection Q := hPp.one_sub
  have hPQ : P * Q = 0 := by
    dsimp only [Q]; rw [mul_sub, mul_one, hPp.isIdempotentElem.eq, sub_self]
  have hQP : Q * P = 0 := by
    dsimp only [Q]; rw [sub_mul, one_mul, hPp.isIdempotentElem.eq, sub_self]
  have hPQ1 : P + Q = 1 := by dsimp only [Q]; abel
  have hP_τ : (τ P).re = t := by
    rw [ht_def]
    exact projSupFamily_trace_eq_sSup hT hτ hτ_proj (fun β : S ↦ β.val.p) (fun β ↦ β.val.hp)
      (fun β₁ β₂ hne ↦ hS_orth β₁.property β₂.property (Subtype.coe_ne_coe.mpr hne))
          (fun β ↦ hS_pos β.val β.property)
  have ht_nn : 0 ≤ t := by
    rw [← hP_τ, hτ_proj P hPp, Complex.ofReal_re]; exact ENNReal.toReal_nonneg
  have hQ_τ : (τ Q).re = 1 - t := by
    dsimp only [Q]; rw [map_sub, hτ.map_one, Complex.sub_re, Complex.one_re, hP_τ]
  have hQ_ne0 : Q ≠ 0 := fun h0 ↦ by rw [h0, map_zero, Complex.zero_re] at hQ_τ; linarith
  have h_PuQ_le : ∑ j : Fin m, ‖τ.toGNS (P * u j * Q)‖ ^ 2 ≤ popaBarrier α t :=
    popaBlock_offDiag_sum_le hτ hτ_proj u hu S hS_orth ht_def (by linarith) hS_err rfl hPp hP_τ
  let hQp' := isStarProjection_coe hQp
  let N := cornerVonNeumannAlgebra M Q.property hQp'
  let ι := cornerEmbed M Q.property hQp'
  let X : Fin m → N := fun j ↦
    ⟨compressOp Q.val (u j).val, compressOp_mem_cornerVonNeumannAlgebra Q.property hQp'
        (u j).property⟩
  have hX_norm : ∀ j, ‖X j‖ ≤ 1 := fun j ↦ by
    have hQ1 : ‖Q.val‖ ≤ 1 := by change ‖Q‖ ≤ 1; exact norm_le_one_of_isStarProjection hQp
    have hu1 : ‖(u j).val‖ ≤ 1 := by
      change ‖u j‖ ≤ 1; exact norm_le_one_of_star_mul_self_eq_one (hu j).1
    change ‖compressOp Q.val (u j).val‖ ≤ 1
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    calc ‖compressOp Q.val (u j).val x‖
        = ‖(cornerSubspace Q.val).starProjection ((u j).val x.val)‖ := rfl
      _ = ‖Q.val ((u j).val x.val)‖ := by rw [starProjection_cornerSubspace_eq hQp']
      _ ≤ ‖Q.val‖ * ‖(u j).val x.val‖ := Q.val.le_opNorm _
      _ ≤ 1 * (‖(u j).val‖ * ‖x.val‖) :=
          mul_le_mul hQ1 ((u j).val.le_opNorm x.val) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (1 * ‖x‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu1 (norm_nonneg _)) zero_le_one
      _ = 1 * ‖x‖ := by ring
  obtain ⟨β₀, hp_pos, hPp0, hpP0, hts_le, herr⟩ := popaBlock_from_corner
    (hM.cornerVonNeumannAlgebra Q.property hQp')
        (isTypeII1Factor_cornerVonNeumannAlgebra hT hQp hQ_ne0)
    hτ hτ_proj ι hPp hQp hPQ hQP hPQ1 (Subtype.ext (liftCornerOp_one hQp'))
    (fun r ↦ cornerDimension_def D hQp r) u hu X
    (fun j ↦ Subtype.ext (liftCornerOp_compressOp hQp' (u j).val)) hX_norm
    hα hγ ht_nn ht_lt hQ_τ h_PuQ_le
  refine ⟨β₀, hp_pos, fun β hβ ↦ ?_, hts_le, herr⟩
  have hle := projLe_projSupFamily (fun b : S ↦ b.val.p) (fun b ↦ b.val.hp) ⟨β, hβ⟩
  refine ⟨?_, ?_⟩
  · calc β.p * β₀.p = (β.p * P) * β₀.p := by rw [hle.mul_eq]
      _ = β.p * (P * β₀.p) := by rw [mul_assoc]
      _ = 0 := by rw [hPp0, mul_zero]
  · calc β₀.p * β.p = β₀.p * (P * β.p) := by rw [hle.mul_eq_right β.hp hPp]
      _ = (β₀.p * P) * β.p := by rw [mul_assoc]
      _ = 0 := by rw [hpP0, zero_mul]

/-- Zorn exhaustion producing a finite set `F₀` of pairwise orthogonal quantized blocks whose
total trace exceeds `1 - 2 * γ` and whose total error is bounded by `popaBarrier α (1 - γ)`. -/
private lemma popaBlock_zorn_exhaustion {D : M → ℝ≥0∞} (hM : M.IsInjective)
    (hT : StarProjection.IsTypeII1Factor M D) {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    (hτ_proj : ∀ p : M, IsStarProjection p → τ p = ((D p).toReal : ℂ))
    {m : ℕ} (u : Fin m → M) (hu : ∀ j, star (u j) * u j = 1 ∧ u j * star (u j) = 1)
    {α γ : ℝ} (hα_pos : 0 < α) (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / 4) :
    ∃ (S : Set (PopaBlock M m)) (F₀ : Finset S),
      (∀ β ∈ S, 0 < (τ β.p).re) ∧
      (S.Pairwise fun β₁ β₂ ↦ β₁.p * β₂.p = 0) ∧
      1 - 2 * γ < ∑ β ∈ F₀, (τ β.val.p).re ∧
      ∑ β ∈ F₀, ∑ j : Fin m, ‖τ.toGNS (u j * β.val.p - β.val.b j)‖ ^ 2 ≤
        popaBarrier α (1 - γ) := by
  let tot : Set (PopaBlock M m) → ℝ :=
    fun S ↦ sSup { r : ℝ | ∃ F : Finset S, r = ∑ β ∈ F, (τ β.val.p).re }
  let 𝔓 : Set (Set (PopaBlock M m)) :=
    { S | (∀ β ∈ S, 0 < (τ β.p).re) ∧
          (S.Pairwise fun β₁ β₂ ↦ β₁.p * β₂.p = 0) ∧
          (∀ F : Finset S, ∑ β ∈ F, (τ β.val.p).re ≤ 1 - γ) ∧
          (∀ F : Finset S,
            ∑ β ∈ F, ∑ j : Fin m, ‖τ.toGNS (u j * β.val.p - β.val.b j)‖ ^ 2 ≤
                popaBarrier α (tot S)) }
  have htot_nonneg : ∀ S ∈ 𝔓, 0 ≤ tot S := fun S hS ↦
    le_csSup ⟨1 - γ, fun _ ⟨F, hF⟩ ↦ hF ▸ hS.2.2.1 F⟩ ⟨∅, by simp⟩
  have htot_le : ∀ S ∈ 𝔓, tot S ≤ 1 - γ := fun S hS ↦
    csSup_le ⟨0, ∅, by simp⟩ fun _ ⟨F, hF⟩ ↦ hF ▸ hS.2.2.1 F
  obtain ⟨S, hSmax⟩ := zorn_subset 𝔓 fun c hc hch ↦ by
    by_cases hc_ne : c.Nonempty
    · let U := ⋃₀ c
      have hU_pos : ∀ β ∈ U, 0 < (τ β.p).re := fun β ⟨T, hTc, hβT⟩ ↦ (hc hTc).1 β hβT
      have hU_orth : U.Pairwise fun β₁ β₂ ↦ β₁.p * β₂.p = 0 :=
        fun β₁ ⟨T₁, hT₁, h1⟩ β₂ ⟨T₂, hT₂, h2⟩ hne ↦
          (hch.total hT₁ hT₂).elim (fun h ↦ (hc hT₂).2.1 (h h1) h2 hne)
            (fun h ↦ (hc hT₁).2.1 h1 (h h2) hne)
      have hU_tr : ∀ F : Finset U, ∑ β ∈ F, (τ β.val.p).re ≤ 1 - γ := fun F ↦ by
        obtain ⟨T, hTc, FT, hsum⟩ := exists_finset_mem_chain_of_sUnion hc_ne hch F
        rw [hsum fun β ↦ (τ β.p).re]; exact (hc hTc).2.2.1 FT
      have hU_err : ∀ F : Finset U,
          ∑ β ∈ F, ∑ j : Fin m, ‖τ.toGNS (u j * β.val.p - β.val.b j)‖ ^ 2 ≤ popaBarrier α (tot U) :=
        fun F ↦ by
          obtain ⟨T, hTc, FT, hsum⟩ := exists_finset_mem_chain_of_sUnion hc_ne hch F
          rw [hsum fun β ↦ ∑ j : Fin m, ‖τ.toGNS (u j * β.p - β.b j)‖ ^ 2]
          have hT_le_U : tot T ≤ tot U := by
            refine csSup_le ⟨0, ∅, by simp⟩ fun _ ⟨G, hG⟩ ↦ ?_
            rw [hG]
            let GU : Finset U := G.map ⟨fun β ↦ ⟨β.val, Set.subset_sUnion_of_mem hTc β.property⟩,
              fun a b h ↦ Subtype.ext (by simpa using h)⟩
            have hsum' : ∑ β ∈ G, (τ β.val.p).re = ∑ β ∈ GU, (τ β.val.p).re := by
              rw [Finset.sum_map]; rfl
            rw [hsum']
            exact le_csSup ⟨1 - γ, fun _ ⟨H, hH⟩ ↦ hH ▸ hU_tr H⟩ ⟨GU, rfl⟩
          have hU_le : tot U ≤ 1 - γ := csSup_le ⟨0, ∅, by simp⟩ fun _ ⟨H, hH⟩ ↦ hH ▸ hU_tr H
          exact ((hc hTc).2.2.2 FT).trans
            (popaBarrier_mono hα_pos.le (htot_nonneg T (hc hTc)) hT_le_U (by linarith))
      exact ⟨U, ⟨hU_pos, hU_orth, hU_tr, hU_err⟩, fun _ hT ↦ Set.subset_sUnion_of_mem hT⟩
    · refine ⟨∅, ⟨by simp, by simp, fun F ↦ ?_, fun F ↦ ?_⟩, fun T hTc ↦ (hc_ne ⟨T, hTc⟩).elim⟩
      · rw [Finset.eq_empty_of_isEmpty F, Finset.sum_empty]; linarith
      · have htot0 : tot ∅ = 0 := by
          dsimp only [tot]
          have hset : { r : ℝ | ∃ G : Finset (∅ : Set (PopaBlock M m)),
              r = ∑ β ∈ G, (τ β.val.p).re } = {0} := by
            ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
            exact ⟨fun ⟨G, hG⟩ ↦ by rw [Finset.eq_empty_of_isEmpty G] at hG; simpa using hG,
              fun hr ↦ ⟨∅, by simpa using hr⟩⟩
          rw [hset, csSup_singleton]
        rw [Finset.eq_empty_of_isEmpty F, Finset.sum_empty, htot0, popaBarrier_zero]
  have hSP := hSmax.prop
  have htot_eq : tot S = 1 - γ := by
    refine le_antisymm (htot_le S hSP) ?_
    by_contra hlt
    push Not at hlt
    obtain ⟨β₀, hβ₀_pos, hβ₀_orth, hts_le, hβ₀_err⟩ :=
      popaBlock_extension_step hM hT hτ hτ_proj u hu hα_pos hγ_pos S hSP.1 hSP.2.1 (tot S) rfl
        hlt hSP.2.2.2
    have hβ₀_not_mem : β₀ ∉ S := fun hmem ↦ by
      have h0 := (hβ₀_orth β₀ hmem).1
      rw [β₀.hp.isIdempotentElem.eq] at h0
      rw [h0, map_zero, Complex.zero_re] at hβ₀_pos
      linarith
    let S' : Set (PopaBlock M m) := insert β₀ S
    have hS'_pos : ∀ β ∈ S', 0 < (τ β.p).re := by
      rintro β (rfl | hβ)
      · exact hβ₀_pos
      · exact hSP.1 β hβ
    have hS'_orth : S'.Pairwise fun β₁ β₂ ↦ β₁.p * β₂.p = 0 := by
      rintro β₁ (rfl | h1) β₂ (rfl | h2) hne
      · exact absurd rfl hne
      · exact (hβ₀_orth β₂ h2).2
      · exact (hβ₀_orth β₁ h1).1
      · exact hSP.2.1 h1 h2 hne
    have hS'_tr : ∀ F' : Finset S', ∑ β ∈ F', (τ β.val.p).re ≤ 1 - γ := fun F' ↦ by
      obtain ⟨F, hsplit⟩ := finset_insert_split_sum S β₀ F'
      have h1 := hsplit (fun β ↦ (τ β.p).re) hβ₀_pos.le
      have hF_le : ∑ β ∈ F, (τ β.val.p).re ≤ tot S :=
        le_csSup ⟨1 - γ, fun _ ⟨G, hG⟩ ↦ hG ▸ hSP.2.2.1 G⟩ ⟨F, rfl⟩
      linarith
    have htot_S'_ge : tot S + (τ β₀.p).re ≤ tot S' := by
      have hbdd : BddAbove { r : ℝ | ∃ F' : Finset S', r = ∑ β ∈ F', (τ β.val.p).re } :=
        ⟨1 - γ, fun _ ⟨F', hF'⟩ ↦ hF' ▸ hS'_tr F'⟩
      have hsub : tot S ≤ tot S' - (τ β₀.p).re := by
        refine csSup_le ⟨0, ∅, by simp⟩ fun _ ⟨F, hF⟩ ↦ ?_
        rw [hF]
        let β₀' : S' := ⟨β₀, Set.mem_insert β₀ S⟩
        let F_in : Finset S' := F.map
          ⟨fun β ↦ ⟨β.val, Set.mem_insert_of_mem β₀ β.property⟩,
            fun a b h ↦ Subtype.ext (by simpa using h)⟩
        have hnot : β₀' ∉ F_in := fun hm ↦ by
          obtain ⟨β, _, hβ⟩ := Finset.mem_map.mp hm
          have heq : β.val = β₀ := congrArg Subtype.val hβ
          exact hβ₀_not_mem (heq ▸ β.property)
        classical
        let F' : Finset S' := insert β₀' F_in
        have hsum : ∑ β ∈ F', (τ β.val.p).re = (τ β₀.p).re + ∑ β ∈ F, (τ β.val.p).re := by
          rw [Finset.sum_insert hnot, Finset.sum_map]; rfl
        have hle := le_csSup hbdd ⟨F', rfl⟩
        linarith
      linarith
    have hS'_err : ∀ F' : Finset S',
        ∑ β ∈ F', ∑ j : Fin m, ‖τ.toGNS (u j * β.val.p - β.val.b j)‖ ^ 2 ≤ popaBarrier α (tot S') :=
      fun F' ↦ by
        obtain ⟨F, hsplit⟩ := finset_insert_split_sum S β₀ F'
        have h2 := hsplit (fun β ↦ ∑ j : Fin m, ‖τ.toGNS (u j * β.p - β.b j)‖ ^ 2)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        have htot_S'_le : tot S' ≤ 1 - γ :=
          csSup_le ⟨0, ∅, by simp⟩ fun _ ⟨G, hG⟩ ↦ hG ▸ hS'_tr G
        calc ∑ β ∈ F', ∑ j : Fin m, ‖τ.toGNS (u j * β.val.p - β.val.b j)‖ ^ 2
            ≤ (∑ β ∈ F, ∑ j : Fin m, ‖τ.toGNS (u j * β.val.p - β.val.b j)‖ ^ 2) +
                ∑ j : Fin m, ‖τ.toGNS (u j * β₀.p - β₀.b j)‖ ^ 2 := h2
          _ ≤ popaBarrier α (tot S) +
                (popaBarrier α (tot S + (τ β₀.p).re) - popaBarrier α (tot S)) :=
              add_le_add (hSP.2.2.2 F) hβ₀_err
          _ = popaBarrier α (tot S + (τ β₀.p).re) := by ring
          _ ≤ popaBarrier α (tot S') :=
              popaBarrier_mono hα_pos.le (by linarith [htot_nonneg S hSP]) htot_S'_ge (by linarith)
    have hS'_mem : S' ∈ 𝔓 := ⟨hS'_pos, hS'_orth, hS'_tr, hS'_err⟩
    have heq := hSmax.eq_of_le hS'_mem (Set.subset_insert β₀ S)
    exact hβ₀_not_mem (heq ▸ Set.mem_insert β₀ S)
  have hne : { r : ℝ | ∃ F : Finset S, r = ∑ β ∈ F, (τ β.val.p).re }.Nonempty := ⟨0, ∅, by simp⟩
  have hlt : 1 - 2 * γ < sSup { r : ℝ | ∃ F : Finset S, r = ∑ β ∈ F, (τ β.val.p).re } := by
    change 1 - 2 * γ < tot S; linarith
  obtain ⟨_, ⟨F₀, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hne hlt
  exact ⟨S, F₀, hSP.1, hSP.2.1, hr, htot_eq ▸ hSP.2.2.2 F₀⟩

/-- **Popa's algebraic exhaustion theorem for unitaries**: any finite family of unitaries in an
injective Type $\mathrm{II}_1$ factor is approximated in total $L^2$-error by a finite direct sum
of matrix algebras whose units partition $1$. -/
theorem exists_finDim_matrixSum_approx_unitaries {D : M → ℝ≥0∞} (hM : M.IsInjective)
    (hT : StarProjection.IsTypeII1Factor M D) {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    (hτ_proj : ∀ p : M, IsStarProjection p → τ p = ((D p).toReal : ℂ))
    {m : ℕ} (u : Fin m → M) (hu : ∀ j, star (u j) * u j = 1 ∧ u j * star (u j) = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : ℕ) (k : Fin L → ℕ) (e : (l : Fin L) → Fin (k l) → Fin (k l) → M)
      (c : Fin m → (l : Fin L) → Fin (k l) → Fin (k l) → ℂ),
      (∀ l, 0 < k l) ∧
      (∀ l r s, star (e l r s) = e l s r) ∧
      (∀ l r s t w, e l r s * e l t w = if s = t then e l r w else 0) ∧
      (∀ l₁ l₂, l₁ ≠ l₂ → ∀ r s t w, e l₁ r s * e l₂ t w = 0) ∧
      (∑ l : Fin L, ∑ r : Fin (k l), e l r r = 1) ∧
      (∀ l r, 0 < (τ (e l r r)).re) ∧
      ∑ j : Fin m, ‖τ.toGNS (u j -
        ∑ l : Fin L, ∑ r : Fin (k l), ∑ s : Fin (k l), c j l r s • e l r s)‖ ^ 2 < ε := by
  set γ : ℝ := min (1 / 4 : ℝ) (ε / (8 * ((m : ℝ) + 1)))
  have hγ_pos : 0 < γ := lt_min (by norm_num) (by positivity)
  have hγ_le : γ ≤ 1 / 4 := min_le_left _ _
  have hγ_eps : 2 * (m : ℝ) * γ ≤ ε / 2 := by
    have h1 : γ ≤ ε / (8 * ((m : ℝ) + 1)) := min_le_right _ _
    have h2 : 8 * ((m : ℝ) + 1) * γ ≤ ε := by
      have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 8 * ((m : ℝ) + 1) by positivity)
      rwa [mul_div_cancel₀ _ (show 8 * ((m : ℝ) + 1) ≠ 0 by positivity)] at this
    nlinarith
  set α : ℝ := (ε / 2) * γ ^ 4
  have hα_pos : 0 < α := by positivity
  obtain ⟨S, F₀, hS_pos, hS_orth, hF₀_gt, hF₀_err⟩ :=
    popaBlock_zorn_exhaustion hM hT hτ hτ_proj u hu hα_pos hγ_pos hγ_le
  let P₀ : M := ∑ β ∈ F₀, β.val.p
  have hP₀p : IsStarProjection P₀ :=
    isStarProjection_finset_sum F₀ (fun β : S ↦ β.val.p) (fun β _ ↦ β.val.hp)
      (fun β₁ _ β₂ _ hne ↦ hS_orth β₁.property β₂.property (Subtype.coe_ne_coe.mpr hne))
  let q₀ : M := 1 - P₀
  have hq₀p : IsStarProjection q₀ := hP₀p.one_sub
  have hB_err : ∑ j : Fin m, ‖τ.toGNS (u j - ∑ β ∈ F₀, β.val.b j)‖ ^ 2 < ε :=
    popaBlock_finset_approx_err_lt hτ u hu F₀ hS_orth hγ_pos rfl hγ_eps hε hF₀_gt hF₀_err
  by_cases hq₀_zero : q₀ = 0
  · have hP₀_one : P₀ = 1 := by dsimp only [q₀] at hq₀_zero; exact (sub_eq_zero.mp hq₀_zero).symm
    let L : ℕ := F₀.card
    let eqL : Fin L ≃ F₀ := (Fintype.equivFinOfCardEq (Fintype.card_coe F₀)).symm
    let k : Fin L → ℕ := fun l ↦ (eqL l).val.val.k
    let e : (l : Fin L) → Fin (k l) → Fin (k l) → M := fun l ↦ (eqL l).val.val.e
    choose c_fn hc_fn using fun (l : Fin L) (j : Fin m) ↦ (eqL l).val.val.hb_span j
    refine ⟨L, k, e, fun j l ↦ c_fn l j, fun l ↦ (eqL l).val.val.hk,
      fun l ↦ (eqL l).val.val.he_star, fun l ↦ (eqL l).val.val.he_mul,
      fun l₁ l₂ hne ↦ PopaBlock.e_mul_e_eq_zero (hS_orth (eqL l₁).val.property (eqL l₂).val.property
        (fun h ↦ hne (eqL.injective (Subtype.ext (Subtype.ext h))))), ?_,
      fun l r ↦ PopaBlock.diag_pos hτ _ (hS_pos _ (eqL l).val.property) r, ?_⟩
    · calc ∑ l : Fin L, ∑ r : Fin (k l), e l r r
          = ∑ l : Fin L, (eqL l).val.val.p := Finset.sum_congr rfl fun l _ ↦ (eqL l).val.val.he_sum
        _ = ∑ β : F₀, β.val.val.p := Equiv.sum_comp eqL (fun β : F₀ ↦ β.val.val.p)
        _ = P₀ := Finset.sum_coe_sort F₀ (fun β : S ↦ β.val.p)
        _ = 1 := hP₀_one
    · have hB_eq : ∀ j : Fin m,
          ∑ l : Fin L, ∑ r : Fin (k l), ∑ s : Fin (k l), c_fn l j r s • e l r s =
            ∑ β ∈ F₀, β.val.b j := fun j ↦ by
        calc ∑ l : Fin L, ∑ r : Fin (k l), ∑ s : Fin (k l), c_fn l j r s • e l r s
            = ∑ l : Fin L, (eqL l).val.val.b j :=
              Finset.sum_congr rfl fun l _ ↦ (hc_fn l j).symm
          _ = ∑ β : F₀, β.val.val.b j := Equiv.sum_comp eqL (fun β : F₀ ↦ β.val.val.b j)
          _ = ∑ β ∈ F₀, β.val.b j := Finset.sum_coe_sort F₀ (fun β : S ↦ β.val.b j)
      simpa only [hB_eq] using hB_err
  · have hq₀_pos : 0 < (τ q₀).re := by
      rw [hτ_proj q₀ hq₀p, Complex.ofReal_re]
      have hpos : 0 < D q₀ := hT.2.2.1.pos_of_ne_zero hq₀p hq₀_zero
      have hnt : D q₀ ≠ ⊤ := by
        have hm : D q₀ ∈ StarProjection.dimensionRange M D :=
          StarProjection.mem_dimensionRange_iff.mpr ⟨q₀, hq₀p, rfl⟩
        rw [hT.2.2.2, StarProjection.mem_typeII1Range_iff] at hm
        exact (hm.trans_lt ENNReal.one_lt_top).ne
      exact ENNReal.toReal_pos hpos.ne' hnt
    let β_extra : PopaBlock M m :=
      { p := q₀
        k := 1
        e := fun _ _ ↦ q₀
        b := fun _ ↦ 0
        hp := hq₀p
        hk := one_pos
        he_star := fun _ _ ↦ hq₀p.isSelfAdjoint.star_eq
        he_mul := fun _ s t _ ↦ by
          have hst : s = t := Subsingleton.elim s t
          subst hst; simp only [↓reduceIte]; exact hq₀p.isIdempotentElem.eq
        he_sum := by simp
        hb_span := fun _ ↦ ⟨fun _ _ ↦ 0, by simp⟩ }
    let L : ℕ := F₀.card + 1
    let eqF : Fin F₀.card ≃ F₀ := (Fintype.equivFinOfCardEq (Fintype.card_coe F₀)).symm
    let blk : Fin L → PopaBlock M m := Fin.lastCases β_extra (fun l ↦ (eqF l).val.val)
    have hblk_pos : ∀ l : Fin L, 0 < (τ (blk l).p).re := fun l ↦
      Fin.lastCases (by simpa [blk, β_extra] using hq₀_pos)
        (fun i ↦ by simpa [blk] using hS_pos _ (eqF i).val.property) l
    have hblk_orth : ∀ l₁ l₂ : Fin L, l₁ ≠ l₂ → (blk l₁).p * (blk l₂).p = 0 := by
      have hβq : ∀ β ∈ F₀, β.val.p * q₀ = 0 := fun β hβ ↦ by
        have hle : StarProjection.ProjLe β.val.p P₀ :=
          projLe_finset_sum (fun b _ ↦ b.val.hp)
            (fun b₁ _ b₂ _ hne ↦ hS_orth b₁.property b₂.property (Subtype.coe_ne_coe.mpr hne)) hβ
        dsimp only [q₀]; rw [mul_sub, mul_one, hle.mul_eq, sub_self]
      intro l₁
      refine Fin.lastCases ?_ (fun i₁ ↦ ?_) l₁
      · intro l₂
        refine Fin.lastCases (fun h ↦ absurd rfl h) (fun i₂ _ ↦ ?_) l₂
        simp only [blk, Fin.lastCases_last, Fin.lastCases_castSucc, β_extra]
        exact StarProjection.mul_eq_zero_symm_of_isStarProjection (eqF i₂).val.val.hp hq₀p
          (hβq (eqF i₂).val (eqF i₂).property)
      · intro l₂
        refine Fin.lastCases (fun _ ↦ ?_) (fun i₂ h ↦ ?_) l₂
        · simp only [blk, Fin.lastCases_last, Fin.lastCases_castSucc, β_extra]
          exact hβq (eqF i₁).val (eqF i₁).property
        · simp only [blk, Fin.lastCases_castSucc]
          exact hS_orth (eqF i₁).val.property (eqF i₂).val.property (fun heq ↦
            h (congrArg Fin.castSucc (eqF.injective (Subtype.ext (Subtype.ext heq)))))
    choose c_fn hc_fn using fun (l : Fin L) (j : Fin m) ↦ (blk l).hb_span j
    refine ⟨L, fun l ↦ (blk l).k, fun l ↦ (blk l).e, fun j l ↦ c_fn l j,
      fun l ↦ (blk l).hk, fun l ↦ (blk l).he_star, fun l ↦ (blk l).he_mul,
      fun l₁ l₂ hne ↦ PopaBlock.e_mul_e_eq_zero (hblk_orth l₁ l₂ hne), ?_,
      fun l r ↦ PopaBlock.diag_pos hτ _ (hblk_pos l) r, ?_⟩
    · calc ∑ l : Fin L, ∑ r : Fin (blk l).k, (blk l).e r r
          = ∑ l : Fin L, (blk l).p := Finset.sum_congr rfl fun l _ ↦ (blk l).he_sum
        _ = (∑ l : Fin F₀.card, (eqF l).val.val.p) + q₀ := by
            rw [Fin.sum_univ_castSucc]; simp [blk, β_extra]
        _ = P₀ + q₀ := by
            rw [Equiv.sum_comp eqF (fun β : F₀ ↦ β.val.val.p),
              Finset.sum_coe_sort F₀ (fun β : S ↦ β.val.p)]
        _ = 1 := by dsimp only [q₀]; abel
    · have hB_eq : ∀ j : Fin m,
          ∑ l : Fin L, ∑ r : Fin (blk l).k, ∑ s : Fin (blk l).k, c_fn l j r s • (blk l).e r s =
            ∑ β ∈ F₀, β.val.b j := fun j ↦ by
        calc ∑ l : Fin L, ∑ r : Fin (blk l).k, ∑ s : Fin (blk l).k,
                c_fn l j r s • (blk l).e r s
            = ∑ l : Fin L, (blk l).b j := Finset.sum_congr rfl fun l _ ↦ (hc_fn l j).symm
          _ = (∑ l : Fin F₀.card, (eqF l).val.val.b j) + 0 := by
              rw [Fin.sum_univ_castSucc]; simp [blk, β_extra]
          _ = ∑ β ∈ F₀, β.val.b j := by
              rw [add_zero, Equiv.sum_comp eqF (fun β : F₀ ↦ β.val.val.b j),
                Finset.sum_coe_sort F₀ (fun β : S ↦ β.val.b j)]
      simpa only [hB_eq] using hB_err

/-- **Popa's algebraic exhaustion theorem**: in an injective concrete Type $\mathrm{II}_1$ factor
$(M, D)$ with unique tracial state $\tau$, for any finite family $x_0, \dots, x_{n-1} \in M$ and
$\varepsilon > 0$, there exists a finite direct sum of finite-dimensional matrix subalgebras
$\bigoplus_{l} M_{k_l}(\mathbb{C}) \subseteq M$ whose diagonal matrix units are nonzero and
partition $1$, approximating every $x_i$ within $\varepsilon$ in $\|\cdot\|_2$. -/
theorem exists_finDim_matrixSum_approx {D : M → ℝ≥0∞} (hM : M.IsInjective)
    (hT : StarProjection.IsTypeII1Factor M D) {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    (hτ_proj : ∀ p : M, IsStarProjection p → τ p = ((D p).toReal : ℂ))
    {n : ℕ} (x : Fin n → M) {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : ℕ) (k : Fin L → ℕ) (e : (l : Fin L) → Fin (k l) → Fin (k l) → M)
      (c : Fin n → (l : Fin L) → Fin (k l) → Fin (k l) → ℂ),
      (∀ l, 0 < k l) ∧
      (∀ l r s, star (e l r s) = e l s r) ∧
      (∀ l r s t w, e l r s * e l t w = if s = t then e l r w else 0) ∧
      (∀ l₁ l₂, l₁ ≠ l₂ → ∀ r s t w, e l₁ r s * e l₂ t w = 0) ∧
      (∑ l : Fin L, ∑ r : Fin (k l), e l r r = 1) ∧
      (∀ l r, 0 < (τ (e l r r)).re) ∧
      ∀ i : Fin n, ‖τ.toGNS (x i -
        ∑ l : Fin L, ∑ r : Fin (k l), ∑ s : Fin (k l), c i l r s • e l r s)‖ < ε := by
  choose ux cx hux_u hux_eq using fun i : Fin n ↦ decompose_four_unitaries (x i)
  let eqP : Fin (n * 4) ≃ Fin n × Fin 4 := finProdFinEquiv.symm
  let u : Fin (n * 4) → M := fun idx ↦ ux (eqP idx).1 (eqP idx).2
  have hu : ∀ idx, star (u idx) * u idx = 1 ∧ u idx * star (u idx) = 1 :=
    fun idx ↦ hux_u (eqP idx).1 (eqP idx).2
  set C_max : ℝ := 1 + ∑ i : Fin n, ∑ j : Fin 4, ‖cx i j‖
  have hC_pos : 0 < C_max := by
    have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin 4, ‖cx i j‖ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp only [C_max]; linarith
  set ε' : ℝ := (ε / C_max) ^ 2
  have hε'_pos : 0 < ε' := sq_pos_of_pos (div_pos hε hC_pos)
  obtain ⟨L, k, e, cu, hk, he_star, he_mul, he_orth, he_sum, hdiag_pos, herr⟩ :=
    exists_finDim_matrixSum_approx_unitaries hM hT hτ hτ_proj u hu hε'_pos
  let c : Fin n → (l : Fin L) → Fin (k l) → Fin (k l) → ℂ :=
    fun i l r s ↦ ∑ j : Fin 4, cx i j * cu (eqP.symm (i, j)) l r s
  refine ⟨L, k, e, c, hk, he_star, he_mul, he_orth, he_sum, hdiag_pos, fun i ↦ ?_⟩
  have hbu_lt : ∀ j : Fin 4,
      ‖τ.toGNS (ux i j - ∑ l : Fin L, ∑ r : Fin (k l), ∑ s : Fin (k l),
        cu (eqP.symm (i, j)) l r s • e l r s)‖ < ε / C_max := fun j ↦ by
    have hsq : ‖τ.toGNS (u (eqP.symm (i, j)) - ∑ l : Fin L, ∑ r : Fin (k l), ∑ s : Fin (k l),
        cu (eqP.symm (i, j)) l r s • e l r s)‖ ^ 2 < ε' := by
      have hsingle : ‖τ.toGNS (u (eqP.symm (i, j)) -
          ∑ l : Fin L, ∑ r : Fin (k l), ∑ s : Fin (k l),
            cu (eqP.symm (i, j)) l r s • e l r s)‖ ^ 2 ≤
          ∑ idx : Fin (n * 4), ‖τ.toGNS (u idx -
            ∑ l : Fin L, ∑ r : Fin (k l), ∑ s : Fin (k l),
              cu idx l r s • e l r s)‖ ^ 2 :=
        Finset.single_le_sum
          (f := fun idx ↦ ‖τ.toGNS (u idx -
            ∑ l : Fin L, ∑ r : Fin (k l), ∑ s : Fin (k l), cu idx l r s • e l r s)‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (eqP.symm (i, j)))
      exact hsingle.trans_lt herr
    have hu_eq : u (eqP.symm (i, j)) = ux i j := by simp [u]
    rw [hu_eq] at hsq
    dsimp only [ε'] at hsq
    nlinarith [norm_nonneg (τ.toGNS (ux i j - ∑ l : Fin L, ∑ r : Fin (k l), ∑ s : Fin (k l),
      cu (eqP.symm (i, j)) l r s • e l r s)), div_pos hε hC_pos]
  have hdiff : x i - ∑ l : Fin L, ∑ r : Fin (k l), ∑ s : Fin (k l), c i l r s • e l r s =
      ∑ j : Fin 4, cx i j • (ux i j -
        ∑ l : Fin L, ∑ r : Fin (k l), ∑ s : Fin (k l),
          cu (eqP.symm (i, j)) l r s • e l r s) := by
    have h1 : ∑ l : Fin L, ∑ r : Fin (k l), ∑ s : Fin (k l), c i l r s • e l r s =
        ∑ j : Fin 4, cx i j • ∑ l : Fin L, ∑ r : Fin (k l), ∑ s : Fin (k l),
          cu (eqP.symm (i, j)) l r s • e l r s := by
      dsimp only [c]
      simp_rw [Finset.sum_smul, mul_smul]
      calc ∑ l : Fin L, ∑ r : Fin (k l), ∑ s : Fin (k l), ∑ j : Fin 4,
              cx i j • cu (eqP.symm (i, j)) l r s • e l r s
          = ∑ l : Fin L, ∑ r : Fin (k l), ∑ j : Fin 4, ∑ s : Fin (k l),
              cx i j • cu (eqP.symm (i, j)) l r s • e l r s :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ l : Fin L, ∑ j : Fin 4, ∑ r : Fin (k l), ∑ s : Fin (k l),
              cx i j • cu (eqP.symm (i, j)) l r s • e l r s :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ j : Fin 4, ∑ l : Fin L, ∑ r : Fin (k l), ∑ s : Fin (k l),
              cx i j • cu (eqP.symm (i, j)) l r s • e l r s := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun j _ ↦ by
            simp_rw [← Finset.smul_sum]
    rw [hux_eq i, h1, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (smul_sub _ _ _).symm
  have hsum_cx : ∑ j : Fin 4, ‖cx i j‖ < C_max := by
    have hle : ∑ j : Fin 4, ‖cx i j‖ ≤ ∑ i' : Fin n, ∑ j : Fin 4, ‖cx i' j‖ :=
      Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
    dsimp only [C_max]; linarith
  calc ‖τ.toGNS (x i - ∑ l : Fin L, ∑ r : Fin (k l), ∑ s : Fin (k l), c i l r s • e l r s)‖
      = ‖∑ j : Fin 4, cx i j • τ.toGNS (ux i j -
          ∑ l : Fin L, ∑ r : Fin (k l), ∑ s : Fin (k l),
            cu (eqP.symm (i, j)) l r s • e l r s)‖ := by
        rw [hdiff, map_sum τ.toGNS]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ map_smul τ.toGNS _ _
    _ ≤ ∑ j : Fin 4, ‖cx i j‖ * ‖τ.toGNS (ux i j -
          ∑ l : Fin L, ∑ r : Fin (k l), ∑ s : Fin (k l),
            cu (eqP.symm (i, j)) l r s • e l r s)‖ := by
        refine (norm_sum_le _ _).trans_eq ?_
        exact Finset.sum_congr rfl fun j _ ↦ norm_smul _ _
    _ ≤ ∑ j : Fin 4, ‖cx i j‖ * (ε / C_max) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hbu_lt j).le (norm_nonneg _)
    _ = (∑ j : Fin 4, ‖cx i j‖) * (ε / C_max) := (Finset.sum_mul _ _ _).symm
    _ < C_max * (ε / C_max) := mul_lt_mul_of_pos_right hsum_cx (div_pos hε hC_pos)
    _ = ε := mul_div_cancel₀ ε hC_pos.ne'

end PopaExhaustion

end VonNeumannAlgebra
