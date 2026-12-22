module

public import PaperLib.Analysis.OperatorAlgebraClassification.DixmierAverage
public import PaperLib.Analysis.VonNeumannAlgebra.BasicConstruction
public import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology
import TauCeti.Analysis.LocallyConvex.WeakOperatorTopology
import TauCeti.Analysis.LocallyConvex.StrongOperatorTopology.Basic
import TauCeti.Analysis.LocallyConvex.StrongOperatorTopology.RankOneNet

/-!
# Normal Faithful Unique Tracial State on Type $\mathrm{II}_1$ Factors

This module constructs the unique normal faithful tracial state $\tau : M \to \mathbb{C}$ on any
concrete Type $\mathrm{II}_1$ factor $(M, D)$ acting on a complex Hilbert space $H$, proves its
agreement with the Murray–von Neumann dimension function $D$ on projections, proves uniqueness of
tracial states via Dixmier unitary averaging, and proves uniform operator-norm approximation by
finite sums of vector states (implying WOT continuity on norm-bounded balls).
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace ComplexOrder ENNReal NNReal

namespace VonNeumannAlgebra

section TypeII1Trace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

/-! ### Section 3: Countable Exhaustion and Vector-State Oscillation Shrinking -/

private lemma countable_pairwise_orthog_nonzero_proj {D : M → ℝ≥0∞}
    (hT : StarProjection.IsTypeII1Factor M D) {S : Set M}
    (hSp : ∀ p ∈ S, IsStarProjection p) (hSnz : ∀ p ∈ S, p ≠ 0)
    (hSo : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p * q = 0) :
    S.Countable := by
  have hD := hT.2.2.1
  have hD1 := hT.apply_one_eq_one
  let Sn : ℕ → Set M := fun n ↦ {p ∈ S | ((n + 1 : ℝ)⁻¹ : ℝ) ≤ (D p).toReal}
  have hSn_fin : ∀ n, (Sn n).Finite := fun n ↦ by
    by_contra hinf
    obtain ⟨F, hF_sub, hF_card⟩ := Set.Infinite.exists_subset_card_eq hinf (n + 2)
    have hF_le : ∑ p ∈ F, D p ≤ 1 := by
      have hFp : ∀ p ∈ F, IsStarProjection p := fun p hp ↦ hSp p (hF_sub hp).1
      have hFo : ∀ p ∈ F, ∀ q ∈ F, p ≠ q → p * q = 0 := fun p hp q hq hpq ↦
        hSo p (hF_sub hp).1 q (hF_sub hq).1 hpq
      have hsumD : D (∑ p ∈ F, p) = ∑ p ∈ F, D p := by
        simpa only [id_eq] using dimension_finset_sum hD F id hFp hFo
      rw [← hsumD, ← hD1]
      exact hD.mono_of_projLe isStarProjection_one_mem
        (isStarProjection_finset_sum F id hFp hFo) (StarProjection.projLe_one_right _)
    have hF_toReal : ∑ p ∈ F, (D p).toReal ≤ 1 := by
      have hfin : ∀ p ∈ F, D p ≠ ⊤ := fun p hp ↦
        ((hD.mono_of_projLe isStarProjection_one_mem (hSp p (hF_sub hp).1)
          (StarProjection.projLe_one_right p)).trans_lt (hD1.symm ▸ ENNReal.one_lt_top)).ne
      rw [← ENNReal.toReal_sum hfin]
      exact (ENNReal.toReal_le_toReal (ENNReal.sum_ne_top.mpr hfin) ENNReal.one_ne_top).mpr hF_le
    have hlower : ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℝ)⁻¹) ≤ ∑ p ∈ F, (D p).toReal := by
      calc ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℝ)⁻¹)
          = ∑ _p ∈ F, ((n + 1 : ℝ)⁻¹) := by
            rw [Finset.sum_const, hF_card, nsmul_eq_mul]
        _ ≤ ∑ p ∈ F, (D p).toReal := Finset.sum_le_sum fun p hp ↦ (hF_sub hp).2
    have h1 : (1 : ℝ) < ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℝ)⁻¹) := by
      rw [← div_eq_mul_inv, one_lt_div (by positivity : (0 : ℝ) < n + 1)]
      push_cast; linarith
    linarith
  have hcov : S ⊆ ⋃ n : ℕ, Sn n := fun p hp ↦ by
    have hDp_ne0 : D p ≠ 0 := fun h0 ↦ hSnz p hp ((hD.eq_zero_iff (hSp p hp)).mp h0)
    have hDp_lt : D p < ⊤ :=
      (hD.mono_of_projLe isStarProjection_one_mem (hSp p hp)
        (StarProjection.projLe_one_right p)).trans_lt (hD1.symm ▸ ENNReal.one_lt_top)
    have hpos : 0 < (D p).toReal := ENNReal.toReal_pos hDp_ne0 hDp_lt.ne
    obtain ⟨n, hn⟩ := exists_nat_gt ((D p).toReal)⁻¹
    refine Set.mem_iUnion.mpr ⟨n, hp, ?_⟩
    have hinv : ((n + 1 : ℝ)⁻¹) ≤ (D p).toReal := by
      rw [inv_le_comm₀ (by positivity) hpos]
      linarith
    exact hinv
  exact (Set.countable_iUnion fun n ↦ (hSn_fin n).countable).mono hcov

private lemma zorn_maximal_orthog_proj {D : M → ℝ≥0∞}
    (hT : StarProjection.IsTypeII1Factor M D) (ξ : H) {q : M} (hq : IsStarProjection q)
    (P : M → Prop) :
    ∃ (f : ℕ → M) (Z : M),
      (∀ n, IsStarProjection (f n)) ∧
      (∀ i j, i ≠ j → f i * f j = 0) ∧
      (∀ n, f n = 0 ∨ (f n ≠ 0 ∧ StarProjection.ProjLe (f n) q ∧ P (f n))) ∧
      Z = projSupFamily f ∧
      IsStarProjection Z ∧ StarProjection.ProjLe Z q ∧
      (D Z).toReal = ∑' n, (D (f n)).toReal ∧
      (⟪ξ, (Z : H →L[ℂ] H) ξ⟫_ℂ).re = ∑' n, (⟪ξ, (f n : H →L[ℂ] H) ξ⟫_ℂ).re ∧
      (∀ e : M, IsStarProjection e → e ≠ 0 → StarProjection.ProjLe e (q - Z) → ¬ P e) := by
  have hD := hT.2.2.1
  have hD1 := hT.apply_one_eq_one
  let 𝒜 : Set (Set M) :=
    {S | (∀ e ∈ S, IsStarProjection e ∧ e ≠ 0 ∧ StarProjection.ProjLe e q ∧ P e) ∧
      (∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → e₁ * e₂ = 0)}
  have hchain : ∀ c ⊆ 𝒜, IsChain (· ⊆ ·) c → ∃ ub ∈ 𝒜, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩,
      fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · obtain ⟨s, hs, hes⟩ := Set.mem_sUnion.mp he
      exact (hc hs).1 e hes
    · obtain ⟨s₁, hs₁, he₁s⟩ := Set.mem_sUnion.mp he₁
      obtain ⟨s₂, hs₂, he₂s⟩ := Set.mem_sUnion.mp he₂
      rcases hch.total hs₁ hs₂ with h12 | h21
      · exact (hc hs₂).2 e₁ (h12 he₁s) e₂ he₂s hne
      · exact (hc hs₁).2 e₁ he₁s e₂ (h21 he₂s) hne
  obtain ⟨S, hS_mem, hS_max⟩ := zorn_subset 𝒜 hchain
  have hS_count : S.Countable := countable_pairwise_orthog_nonzero_proj hT
    (fun e he ↦ (hS_mem.1 e he).1) (fun e he ↦ (hS_mem.1 e he).2.1) hS_mem.2
  obtain ⟨ι, hι_inj⟩ := Set.countable_iff_exists_injective.mp hS_count
  classical
  let f : ℕ → M := fun n ↦ if h : ∃ s : S, ι s = n then (Classical.choose h).val else 0
  have hf_mem : ∀ n, f n = 0 ∨ f n ∈ S := fun n ↦ by
    dsimp [f]; split_ifs with h
    · right; exact (Classical.choose h).property
    · left; rfl
  have hfp : ∀ n, IsStarProjection (f n) := fun n ↦ by
    rcases hf_mem n with h0 | hs
    · rw [h0]; exact IsStarProjection.zero M
    · exact (hS_mem.1 _ hs).1
  have hfle : ∀ n, StarProjection.ProjLe (f n) q := fun n ↦ by
    rcases hf_mem n with h0 | hs
    · rw [h0]; exact StarProjection.projLe_zero_left q
    · exact (hS_mem.1 _ hs).2.2.1
  have hfo : ∀ i j, i ≠ j → f i * f j = 0 := fun i j hij ↦ by
    dsimp [f]
    split_ifs with hi hj
    · have hne : Classical.choose hi ≠ Classical.choose hj := fun heq ↦
        hij ((Classical.choose_spec hi).symm.trans
          ((congrArg ι heq).trans (Classical.choose_spec hj)))
      exact hS_mem.2 _ (Classical.choose hi).property _ (Classical.choose hj).property
        (fun hval ↦ hne (Subtype.ext hval))
    · exact mul_zero _
    · exact zero_mul _
    · exact zero_mul _
  have hS_in_range : ∀ e ∈ S, ∃ n, f n = e := fun e he ↦ by
    refine ⟨ι ⟨e, he⟩, ?_⟩
    have hex : ∃ s : S, ι s = ι ⟨e, he⟩ := ⟨⟨e, he⟩, rfl⟩
    dsimp [f]; simp only [hex, ↓reduceDIte]
    exact congrArg Subtype.val (hι_inj (Classical.choose_spec hex))
  set Z : M := projSupFamily f
  have hZp : IsStarProjection Z := isStarProjection_projSupFamily f
  have hZle : StarProjection.ProjLe Z q := projSupFamily_projLe hfp hq hfle
  have hDZ_toReal : (D Z).toReal = ∑' n, (D (f n)).toReal := by
    have htsum := dimension_projSupFamily_eq_tsum hT hfp hfo
    rw [htsum, ENNReal.tsum_toReal_eq fun n ↦
      ((hD.mono_of_projLe isStarProjection_one_mem (hfp n)
        (StarProjection.projLe_one_right _)).trans_lt (hD1.symm ▸ ENNReal.one_lt_top)).ne]
  have hinner_re : ∀ p : M, IsStarProjection p →
      (⟪ξ, (p : H →L[ℂ] H) ξ⟫_ℂ).re = ‖(p : H →L[ℂ] H) ξ‖ ^ 2 := fun p hp ↦ by
    have hp' := isStarProjection_coe hp
    have h1 : ⟪ξ, (p : H →L[ℂ] H) ξ⟫_ℂ = ((‖(p : H →L[ℂ] H) ξ‖ ^ 2 : ℝ) : ℂ) := by
      calc ⟪ξ, (p : H →L[ℂ] H) ξ⟫_ℂ
          = ⟪ξ, ((p : H →L[ℂ] H) * (p : H →L[ℂ] H)) ξ⟫_ℂ := by rw [hp'.isIdempotentElem.eq]
        _ = ⟪(p : H →L[ℂ] H) ξ, (p : H →L[ℂ] H) ξ⟫_ℂ := by
            rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
              ← ContinuousLinearMap.star_eq_adjoint, hp'.isSelfAdjoint.star_eq]
        _ = ((‖(p : H →L[ℂ] H) ξ‖ ^ 2 : ℝ) : ℂ) := by
            rw [inner_self_eq_norm_sq_to_K]; simp
    rw [h1, Complex.ofReal_re]
  have hω_tsum : (⟪ξ, (Z : H →L[ℂ] H) ξ⟫_ℂ).re = ∑' n, (⟪ξ, (f n : H →L[ℂ] H) ξ⟫_ℂ).re := by
    rw [hinner_re Z hZp]
    simp_rw [fun n ↦ hinner_re (f n) (hfp n)]
    exact (hasSum_projSupFamily_apply hfp hfo ξ).2.tsum_eq.symm
  refine ⟨f, Z, hfp, hfo, fun n ↦ ?_, rfl, hZp, hZle, hDZ_toReal, hω_tsum, ?_⟩
  · rcases hf_mem n with h0 | hs
    · left; exact h0
    · right; exact ⟨(hS_mem.1 _ hs).2.1, (hS_mem.1 _ hs).2.2.1, (hS_mem.1 _ hs).2.2.2⟩
  · intro e hep henz hele hPe
    have he_le_q : StarProjection.ProjLe e q :=
      projLe_trans hele (projLe_sub_left hq hZp hZle)
    have heZ : e * Z = 0 := by
      have h1 : (q - Z) * Z = 0 := by
        rw [sub_mul, hZle.mul_eq_right hZp hq, hZp.isIdempotentElem.eq,
          sub_self]
      calc e * Z = (e * (q - Z)) * Z := by rw [StarProjection.projLe_iff.mp hele]
        _ = e * ((q - Z) * Z) := by rw [mul_assoc]
        _ = 0 := by rw [h1, mul_zero]
    have he_orth_S : ∀ s ∈ S, e * s = 0 := fun s hs ↦ by
      obtain ⟨n, hn⟩ := hS_in_range s hs
      have hns : StarProjection.ProjLe s Z := hn ▸ projLe_projSupFamily f hfp n
      calc e * s = e * (Z * s) := by rw [hns.mul_eq_right (hS_mem.1 s hs).1 hZp]
        _ = (e * Z) * s := by rw [mul_assoc]
        _ = 0 := by rw [heZ, zero_mul]
    have he_not_mem : e ∉ S := fun heS ↦
      henz (by simpa [hep.isIdempotentElem.eq] using he_orth_S e heS)
    have hins : insert e S ∈ 𝒜 := by
      refine ⟨fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
      · rcases Set.mem_insert_iff.mp hx with rfl | hxS
        · exact ⟨hep, henz, he_le_q, hPe⟩
        · exact hS_mem.1 x hxS
      · rcases Set.mem_insert_iff.mp hx with rfl | hxS
        · rcases Set.mem_insert_iff.mp hy with rfl | hyS
          · exact (hxy rfl).elim
          · exact he_orth_S y hyS
        · rcases Set.mem_insert_iff.mp hy with rfl | hyS
          · exact StarProjection.mul_eq_zero_symm_of_isStarProjection hep (hS_mem.1 x hxS).1
              (he_orth_S x hxS)
          · exact hS_mem.2 x hxS y hyS hxy
    exact he_not_mem (hS_max hins (Set.subset_insert e S) (Set.mem_insert e S))

/-- Given a unit vector $\xi \in H$ and $\varepsilon > 0$ in a Type $\mathrm{II}_1$ factor $(M, D)$,
there is a projection $e_1 \in M$ of dimension $1/N$ and $c > 0$ on which the vector state
$\langle \xi, e \xi \rangle$ lies between $c D(e)$ and $(1 + \varepsilon) c D(e)$ for all
projections $e \le e_1$. -/
theorem exists_proj_oscillation_bound {D : M → ℝ≥0∞}
    (hT : StarProjection.IsTypeII1Factor M D) (ξ : H) (hξ : ‖ξ‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (_ : 0 < N) (e₁ : M) (c : ℝ),
      IsStarProjection e₁ ∧ D e₁ = (N : ℝ≥0∞)⁻¹ ∧ 0 < c ∧
      (∀ e : M, IsStarProjection e → StarProjection.ProjLe e e₁ →
        c * (D e).toReal ≤ (⟪ξ, (e : H →L[ℂ] H) ξ⟫_ℂ).re ∧
        (⟪ξ, (e : H →L[ℂ] H) ξ⟫_ℂ).re ≤ (1 + ε) * c * (D e).toReal) := by
  have hD := hT.2.2.1
  have hD1 := hT.apply_one_eq_one
  let d : M → ℝ := fun p ↦ (D p).toReal
  let w : M → ℝ := fun p ↦ (⟪ξ, (p : H →L[ℂ] H) ξ⟫_ℂ).re
  have hd_nn : ∀ p, 0 ≤ d p := fun _ ↦ ENNReal.toReal_nonneg
  have hd_pos : ∀ {p}, IsStarProjection p → p ≠ 0 → 0 < d p := fun {p} hp hnz ↦
    ENNReal.toReal_pos (fun h0 ↦ hnz ((hD.eq_zero_iff hp).mp h0))
      ((hD.mono_of_projLe isStarProjection_one_mem hp (StarProjection.projLe_one_right p)).trans_lt
        (hD1.symm ▸ ENNReal.one_lt_top)).ne
  have hw_nn : ∀ {p}, IsStarProjection p → 0 ≤ w p := fun {p} hp ↦ by
    have hp' := isStarProjection_coe hp
    have h1 : ⟪ξ, (p : H →L[ℂ] H) ξ⟫_ℂ = ((‖(p : H →L[ℂ] H) ξ‖ ^ 2 : ℝ) : ℂ) := by
      calc ⟪ξ, (p : H →L[ℂ] H) ξ⟫_ℂ
          = ⟪ξ, ((p : H →L[ℂ] H) * (p : H →L[ℂ] H)) ξ⟫_ℂ := by rw [hp'.isIdempotentElem.eq]
        _ = ⟪(p : H →L[ℂ] H) ξ, (p : H →L[ℂ] H) ξ⟫_ℂ := by
            rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
              ← ContinuousLinearMap.star_eq_adjoint, hp'.isSelfAdjoint.star_eq]
        _ = ((‖(p : H →L[ℂ] H) ξ‖ ^ 2 : ℝ) : ℂ) := by
            rw [inner_self_eq_norm_sq_to_K]; simp
    dsimp [w]; rw [h1, Complex.ofReal_re]; positivity
  have hw_one : w 1 = 1 := by
    dsimp [w]
    rw [one_apply_eq_self, inner_self_eq_norm_sq_to_K, hξ]; simp
  have hw_sub : ∀ {a b : M}, w (a - b) = w a - w b := fun {a b} ↦ by
    dsimp [w]; change (⟪ξ, ((a : H →L[ℂ] H) - (b : H →L[ℂ] H)) ξ⟫_ℂ).re = _
    rw [sub_apply, inner_sub_right, Complex.sub_re]
  have hd_sub : ∀ {a b : M}, IsStarProjection a → IsStarProjection b →
      StarProjection.ProjLe b a → d (a - b) = d a - d b := fun {a b} ha hb hba ↦ by
    have hadd := hD.apply_eq_add_sub ha hb hba
    have ha_ne : D a ≠ ⊤ :=
      ((hD.mono_of_projLe isStarProjection_one_mem ha (StarProjection.projLe_one_right a)).trans_lt
        (hD1.symm ▸ ENNReal.one_lt_top)).ne
    have hb_ne : D b ≠ ⊤ :=
      ((hD.mono_of_projLe isStarProjection_one_mem hb (StarProjection.projLe_one_right b)).trans_lt
        (hD1.symm ▸ ENNReal.one_lt_top)).ne
    have hab_ne : D (a - b) ≠ ⊤ :=
      ((hD.mono_of_projLe isStarProjection_one_mem (projLe_isStarProjection_sub ha hb hba)
        (StarProjection.projLe_one_right _)).trans_lt (hD1.symm ▸ ENNReal.one_lt_top)).ne
    have hto := congrArg ENNReal.toReal hadd
    rw [ENNReal.toReal_add hb_ne hab_ne] at hto
    dsimp [d]; linarith
  -- Upper cut lemma
  have hupper : ∀ {q : M}, IsStarProjection q → q ≠ 0 → ∀ {β : ℝ}, 0 ≤ β →
      w q < β * d q → ∃ q' : M, IsStarProjection q' ∧ q' ≠ 0 ∧ StarProjection.ProjLe q' q ∧
        ∀ e : M, IsStarProjection e → StarProjection.ProjLe e q' → w e ≤ β * d e := by
    intro q hq hqnz β hβ hlt
    obtain ⟨f, Z, hfp, hfo, hfP, _, hZp, hZle, hDZ, hωZ, hmax⟩ :=
      zorn_maximal_orthog_proj hT ξ hq (fun e ↦ β * d e ≤ w e)
    have hsumm_d : Summable (fun n ↦ d (f n)) := by
      have htsum := dimension_projSupFamily_eq_tsum hT hfp hfo
      have hne : (∑' n, D (f n)) ≠ ⊤ := by
        rw [← htsum]
        exact ((hD.mono_of_projLe isStarProjection_one_mem (isStarProjection_projSupFamily f)
          (StarProjection.projLe_one_right _)).trans_lt (hD1.symm ▸ ENNReal.one_lt_top)).ne
      exact ENNReal.summable_toReal hne
    have hsumm_w : Summable (fun n ↦ w (f n)) := by
      have h1 := (hasSum_projSupFamily_apply hfp hfo ξ).2.summable
      have hfn : (fun n ↦ w (f n)) = (fun n ↦ ‖(f n : H →L[ℂ] H) ξ‖ ^ 2) := by
        ext n
        have hp' := isStarProjection_coe (hfp n)
        have heq : ⟪ξ, (f n : H →L[ℂ] H) ξ⟫_ℂ = ((‖(f n : H →L[ℂ] H) ξ‖ ^ 2 : ℝ) : ℂ) := by
          calc ⟪ξ, (f n : H →L[ℂ] H) ξ⟫_ℂ
              = ⟪ξ, ((f n : H →L[ℂ] H) * (f n : H →L[ℂ] H)) ξ⟫_ℂ := by rw [hp'.isIdempotentElem.eq]
            _ = ⟪(f n : H →L[ℂ] H) ξ, (f n : H →L[ℂ] H) ξ⟫_ℂ := by
                rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
                  ← ContinuousLinearMap.star_eq_adjoint, hp'.isSelfAdjoint.star_eq]
            _ = ((‖(f n : H →L[ℂ] H) ξ‖ ^ 2 : ℝ) : ℂ) := by
                rw [inner_self_eq_norm_sq_to_K]; simp
        dsimp [w]; rw [heq, Complex.ofReal_re]
      exact hfn ▸ h1
    have hZ_ge : β * d Z ≤ w Z := by
      change β * (D Z).toReal ≤ (⟪ξ, (Z : H →L[ℂ] H) ξ⟫_ℂ).re
      rw [hDZ, hωZ, ← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun n ↦ ?_) (hsumm_d.mul_left β) hsumm_w
      rcases hfP n with h0 | ⟨_, _, hP⟩
      · simp [h0, hD.apply_zero]
      · exact hP
    have hqZ_nz : q - Z ≠ 0 := fun h0 ↦ by
      have hZq : Z = q := (sub_eq_zero.mp h0).symm
      rw [hZq] at hZ_ge; linarith
    refine ⟨q - Z, projLe_isStarProjection_sub hq hZp hZle, hqZ_nz,
      projLe_sub_left hq hZp hZle, fun e hep hele ↦ ?_⟩
    by_cases he0 : e = 0
    · simp [d, w, he0, hD.apply_zero]
    · exact le_of_not_ge (hmax e hep he0 hele)
  -- Lower cut lemma
  have hlower : ∀ {q : M}, IsStarProjection q → q ≠ 0 → ∀ {α : ℝ}, 0 ≤ α →
      α * d q < w q → ∃ q' : M, IsStarProjection q' ∧ q' ≠ 0 ∧ StarProjection.ProjLe q' q ∧
        ∀ e : M, IsStarProjection e → StarProjection.ProjLe e q' → α * d e ≤ w e := by
    intro q hq hqnz α hα hlt
    obtain ⟨f, Z, hfp, hfo, hfP, _, hZp, hZle, hDZ, hωZ, hmax⟩ :=
      zorn_maximal_orthog_proj hT ξ hq (fun e ↦ w e ≤ α * d e)
    have hsumm_d : Summable (fun n ↦ d (f n)) := by
      have htsum := dimension_projSupFamily_eq_tsum hT hfp hfo
      have hne : (∑' n, D (f n)) ≠ ⊤ := by
        rw [← htsum]
        exact ((hD.mono_of_projLe isStarProjection_one_mem (isStarProjection_projSupFamily f)
          (StarProjection.projLe_one_right _)).trans_lt (hD1.symm ▸ ENNReal.one_lt_top)).ne
      exact ENNReal.summable_toReal hne
    have hsumm_w : Summable (fun n ↦ w (f n)) := by
      have h1 := (hasSum_projSupFamily_apply hfp hfo ξ).2.summable
      have hfn : (fun n ↦ w (f n)) = (fun n ↦ ‖(f n : H →L[ℂ] H) ξ‖ ^ 2) := by
        ext n
        have hp' := isStarProjection_coe (hfp n)
        have heq : ⟪ξ, (f n : H →L[ℂ] H) ξ⟫_ℂ = ((‖(f n : H →L[ℂ] H) ξ‖ ^ 2 : ℝ) : ℂ) := by
          calc ⟪ξ, (f n : H →L[ℂ] H) ξ⟫_ℂ
              = ⟪ξ, ((f n : H →L[ℂ] H) * (f n : H →L[ℂ] H)) ξ⟫_ℂ := by rw [hp'.isIdempotentElem.eq]
            _ = ⟪(f n : H →L[ℂ] H) ξ, (f n : H →L[ℂ] H) ξ⟫_ℂ := by
                rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
                  ← ContinuousLinearMap.star_eq_adjoint, hp'.isSelfAdjoint.star_eq]
            _ = ((‖(f n : H →L[ℂ] H) ξ‖ ^ 2 : ℝ) : ℂ) := by
                rw [inner_self_eq_norm_sq_to_K]; simp
        dsimp [w]; rw [heq, Complex.ofReal_re]
      exact hfn ▸ h1
    have hZ_le : w Z ≤ α * d Z := by
      change (⟪ξ, (Z : H →L[ℂ] H) ξ⟫_ℂ).re ≤ α * (D Z).toReal
      rw [hDZ, hωZ, ← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun n ↦ ?_) hsumm_w (hsumm_d.mul_left α)
      rcases hfP n with h0 | ⟨_, _, hP⟩
      · simp [h0, hD.apply_zero]
      · exact hP
    have hqZ_nz : q - Z ≠ 0 := fun h0 ↦ by
      have hZq : Z = q := (sub_eq_zero.mp h0).symm
      rw [hZq] at hZ_le; linarith
    refine ⟨q - Z, projLe_isStarProjection_sub hq hZp hZle, hqZ_nz,
      projLe_sub_left hq hZp hZle, fun e hep hele ↦ ?_⟩
    by_cases he0 : e = 0
    · simp [d, w, he0, hD.apply_zero]
    · exact le_of_not_ge (hmax e hep he0 hele)
  -- Step A: support projection `q₀` where `w e > 0` for all nonzero `e ≤ q₀`
  obtain ⟨f₀, Z₀, _, _, hf₀P, _, hZ₀p, hZ₀le, _, hωZ₀, hmax₀⟩ :=
    zorn_maximal_orthog_proj hT ξ isStarProjection_one_mem (fun e ↦ w e = 0)
  have hωZ₀_zero : w Z₀ = 0 := by
    change (⟪ξ, (Z₀ : H →L[ℂ] H) ξ⟫_ℂ).re = 0
    rw [hωZ₀]
    have hfn0 : (fun n ↦ (⟪ξ, (f₀ n : H →L[ℂ] H) ξ⟫_ℂ).re) = fun _ ↦ 0 := by
      ext n
      rcases hf₀P n with h0 | ⟨_, _, hP⟩
      · simp [h0]
      · exact hP
    rw [hfn0, tsum_zero]
  set q₀ : M := 1 - Z₀
  have hq₀p : IsStarProjection q₀ := hZ₀p.one_sub
  have hωq₀ : w q₀ = 1 := by rw [hw_sub, hw_one, hωZ₀_zero, sub_zero]
  have hq₀nz : q₀ ≠ 0 := fun h0 ↦ by
    have : w q₀ = 0 := by simp [w, h0]
    linarith
  have hq₀_pos : ∀ e : M, IsStarProjection e → e ≠ 0 → StarProjection.ProjLe e q₀ → 0 < w e := by
    intro e hep henz hele
    exact lt_of_le_of_ne (hw_nn hep) (Ne.symm (hmax₀ e hep henz hele))
  -- Step B: upper cut on `q₀` at `β₀ = 2 / d q₀`
  have hdq₀_pos : 0 < d q₀ := hd_pos hq₀p hq₀nz
  set β₀ : ℝ := 2 / d q₀
  have hβ₀_pos : 0 < β₀ := div_pos two_pos hdq₀_pos
  have hlt_β₀ : w q₀ < β₀ * d q₀ := by
    rw [hωq₀]; dsimp [β₀]; rw [div_mul_cancel₀ 2 hdq₀_pos.ne']; linarith
  obtain ⟨p₀, hp₀p, hp₀nz, hp₀le, hp₀_hi⟩ := hupper hq₀p hq₀nz hβ₀_pos.le hlt_β₀
  -- Step C: lower cut on `p₀` at `α₁ = (w p₀ / d p₀) / 2 > 0`
  have hdp₀_pos : 0 < d p₀ := hd_pos hp₀p hp₀nz
  have hwp₀_pos : 0 < w p₀ := hq₀_pos p₀ hp₀p hp₀nz hp₀le
  set α₁ : ℝ := w p₀ / (2 * d p₀)
  have hα₁_pos : 0 < α₁ := div_pos hwp₀_pos (by positivity)
  have hlt_α₁ : α₁ * d p₀ < w p₀ := by
    have : α₁ * d p₀ = w p₀ / 2 := by dsimp [α₁]; field_simp
    linarith
  obtain ⟨p₁, hp₁p, hp₁nz, hp₁le, hp₁_lo⟩ := hlower hp₀p hp₀nz hα₁_pos.le hlt_α₁
  have hα₁_le_β₀ : α₁ ≤ β₀ := by
    have h1 : w p₀ ≤ β₀ * d p₀ := hp₀_hi p₀ hp₀p (StarProjection.projLe_refl hp₀p)
    have h2 : α₁ * d p₀ ≤ β₀ * d p₀ := hlt_α₁.le.trans h1
    exact le_of_mul_le_mul_right h2 hdp₀_pos
  -- Step D: geometric shrinking by 3/4 per step
  have hshrink : ∀ k : ℕ, ∃ (pk : M) (αk βk : ℝ),
      IsStarProjection pk ∧ pk ≠ 0 ∧ α₁ ≤ αk ∧ αk ≤ βk ∧
      βk - αk ≤ ((3 : ℝ) / 4) ^ k * (β₀ - α₁) ∧
      ∀ e : M, IsStarProjection e → StarProjection.ProjLe e pk →
        αk * d e ≤ w e ∧ w e ≤ βk * d e := by
    intro k
    induction k with
    | zero =>
      refine ⟨p₁, α₁, β₀, hp₁p, hp₁nz, le_rfl, hα₁_le_β₀, by simp, fun e hep hele ↦
        ⟨hp₁_lo e hep hele, hp₀_hi e hep (projLe_trans hele hp₁le)⟩⟩
    | succ k ih =>
      obtain ⟨pk, αk, βk, hpkp, hpknz, hα1k, hαβ, hgap, hbd⟩ := ih
      by_cases heq : αk = βk
      · refine ⟨pk, αk, βk, hpkp, hpknz, hα1k, hαβ, ?_, hbd⟩
        rw [heq, sub_self]; exact mul_nonneg (by positivity) (sub_nonneg.mpr hα₁_le_β₀)
      · have hlt_αβ : αk < βk := lt_of_le_of_ne hαβ heq
        have hdpk : 0 < d pk := hd_pos hpkp hpknz
        have hαk_pos : 0 < αk := hα₁_pos.trans_le hα1k
        by_cases hmid : w pk ≤ ((αk + βk) / 2) * d pk
        · set β' : ℝ := (αk + 3 * βk) / 4
          have hβ'_gt : w pk < β' * d pk := by
            have h1 : (αk + βk) / 2 < β' := by dsimp [β']; linarith
            exact hmid.trans_lt (mul_lt_mul_of_pos_right h1 hdpk)
          obtain ⟨p', hp'p, hp'nz, hp'le, hp'_hi⟩ :=
            hupper hpkp hpknz (by dsimp [β']; linarith) hβ'_gt
          refine ⟨p', αk, β', hp'p, hp'nz, hα1k, by dsimp [β']; linarith, ?_, fun e hep hele ↦
            ⟨(hbd e hep (projLe_trans hele hp'le)).1, hp'_hi e hep hele⟩⟩
          calc β' - αk = (3 / 4) * (βk - αk) := by dsimp [β']; ring
            _ ≤ (3 / 4) * (((3 : ℝ) / 4) ^ k * (β₀ - α₁)) :=
                mul_le_mul_of_nonneg_left hgap (by positivity)
            _ = ((3 : ℝ) / 4) ^ (k + 1) * (β₀ - α₁) := by rw [pow_succ']; ring
        · set α' : ℝ := (3 * αk + βk) / 4
          have hα'_lt : α' * d pk < w pk := by
            have h1 : α' < (αk + βk) / 2 := by dsimp [α']; linarith
            exact (mul_lt_mul_of_pos_right h1 hdpk).trans (lt_of_not_ge hmid)
          obtain ⟨p', hp'p, hp'nz, hp'le, hp'_lo⟩ :=
            hlower hpkp hpknz (by dsimp [α']; linarith) hα'_lt
          refine ⟨p', α', βk, hp'p, hp'nz, by dsimp [α']; linarith, by dsimp [α']; linarith, ?_,
            fun e hep hele ↦ ⟨hp'_lo e hep hele,
              (hbd e hep (projLe_trans hele hp'le)).2⟩⟩
          calc βk - α' = (3 / 4) * (βk - αk) := by dsimp [α']; ring
            _ ≤ (3 / 4) * (((3 : ℝ) / 4) ^ k * (β₀ - α₁)) :=
                mul_le_mul_of_nonneg_left hgap (by positivity)
            _ = ((3 : ℝ) / 4) ^ (k + 1) * (β₀ - α₁) := by rw [pow_succ']; ring
  -- Choose `k` so `(3/4)^k * (β₀ - α₁) < ε * α₁`
  have htend : Tendsto (fun k : ℕ ↦ ((3 : ℝ) / 4) ^ k * (β₀ - α₁)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ ((3 : ℝ) / 4) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using h1.mul_const (β₀ - α₁)
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp htend (ε * α₁) (mul_pos hε hα₁_pos)
  have hgap_lt : ((3 : ℝ) / 4) ^ k * (β₀ - α₁) < ε * α₁ := by
    have h1 := hk k le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity)
      (sub_nonneg.mpr hα₁_le_β₀))] at h1
    exact h1
  obtain ⟨pk, αk, βk, hpkp, hpknz, hα1k, _, hgap, hbd⟩ := hshrink k
  have hαk_pos : 0 < αk := hα₁_pos.trans_le hα1k
  have hβk_le : βk ≤ (1 + ε) * αk := by
    have h1 : βk - αk ≤ ε * α₁ := hgap.trans hgap_lt.le
    nlinarith
  have hdpk_pos : 0 < d pk := hd_pos hpkp hpknz
  obtain ⟨N, hN⟩ := exists_nat_gt (d pk)⁻¹
  have hN_pos : 0 < N := by
    have : (0 : ℝ) < N := (inv_pos.mpr hdpk_pos).trans hN
    exact_mod_cast this
  have hinv_le : (N : ℝ≥0∞)⁻¹ ≤ D pk := by
    have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    have h1 : (N : ℝ)⁻¹ ≤ d pk := by
      rw [inv_le_comm₀ hN_real_pos hdpk_pos]; exact hN.le
    calc (N : ℝ≥0∞)⁻¹ = ENNReal.ofReal (N : ℝ)⁻¹ := by
          rw [ENNReal.ofReal_inv_of_pos hN_real_pos, ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (D pk).toReal := ENNReal.ofReal_le_ofReal h1
      _ = D pk := ENNReal.ofReal_toReal ((hD.mono_of_projLe isStarProjection_one_mem hpkp
          (StarProjection.projLe_one_right pk)).trans_lt (hD1.symm ▸ ENNReal.one_lt_top)).ne
  obtain ⟨e₁, he₁p, he₁le, hDe₁⟩ := exists_projLe_with_dimension hT hpkp hinv_le
  refine ⟨N, hN_pos, e₁, αk, he₁p, hDe₁, hαk_pos, fun e hep hele ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hbd e hep (projLe_trans hele he₁le)
  exact ⟨hlo, hhi.trans (mul_le_mul_of_nonneg_right hβk_le (hd_nn e))⟩

/-! ### Section 4: Approximate Normal Tracial States via Finite Sums of Vector States -/

/-- If a positive element $A \in M$ is supported under a projection $e_1$ (i.e. $e_1 A = A$), then
for every $t > 0$ its upper spectral projection $\mathbf{1}_{(t,\infty)}(A)$ satisfies
$\mathbf{1}_{(t,\infty)}(A) \le e_1$. -/
theorem spectralProjGt_projLe_of_corner {e₁ A : M} (he₁ : IsStarProjection e₁)
    (hA : 0 ≤ A) (hAe : e₁ * A = A) {t : ℝ} (ht : 0 < t) :
    StarProjection.ProjLe (spectralProjGt A hA t) e₁ := by
  have hcomm_e₁ : Commute e₁ A := by
    have h1 : A * e₁ = A := by
      have hs := congrArg star hAe
      rwa [star_mul, he₁.isSelfAdjoint.star_eq, hA.isSelfAdjoint.star_eq] at hs
    exact hAe.trans h1.symm
  have hcomm_p : Commute e₁ (spectralProjGt A hA t) := by
    have hle := commute_spectralProjLe_of_commute hA hcomm_e₁ t
    change e₁ * (1 - spectralProjLe A hA t) = (1 - spectralProjLe A hA t) * e₁
    rw [mul_sub, sub_mul, mul_one, one_mul, hle.eq]
  set p := spectralProjGt A hA t
  have hp : IsStarProjection p := isStarProjection_spectralProjGt A hA t
  have hq : IsStarProjection ((1 - e₁) * p) := by
    have hcomm1 : Commute (1 - e₁) p := by
      change (1 - e₁) * p = p * (1 - e₁)
      rw [sub_mul, mul_sub, one_mul, mul_one, hcomm_p.eq]
    refine ⟨?_, ?_⟩
    · change ((1 - e₁) * p) * ((1 - e₁) * p) = (1 - e₁) * p
      rw [mul_assoc, ← mul_assoc p, ← hcomm1.eq, mul_assoc (1 - e₁) p p,
        ← mul_assoc (1 - e₁), he₁.one_sub.isIdempotentElem.eq, hp.isIdempotentElem.eq]
    · change star ((1 - e₁) * p) = (1 - e₁) * p
      rw [star_mul, hp.isSelfAdjoint.star_eq, he₁.one_sub.isSelfAdjoint.star_eq, ← hcomm1.eq]
  have hleA : (t : ℂ) • p ≤ p * A * p := le_spectralProjGt_mul A hA t
  have hconj := star_left_conjugate_le_of_le (u := 1 - e₁) hleA
  have h0_rhs : star (1 - e₁) * (p * A * p) * (1 - e₁) = 0 := by
    have h1A : (1 - e₁) * A = 0 := by rw [sub_mul, one_mul, hAe, sub_self]
    have hcomm1 : (1 - e₁) * p = p * (1 - e₁) := by
      rw [sub_mul, mul_sub, one_mul, mul_one, hcomm_p.eq]
    rw [he₁.one_sub.isSelfAdjoint.star_eq, ← mul_assoc, ← mul_assoc, hcomm1, mul_assoc p, h1A,
      mul_zero, zero_mul, zero_mul]
  have hlhs : star (1 - e₁) * ((t : ℂ) • p) * (1 - e₁) = (t : ℂ) • ((1 - e₁) * p) := by
    have hcomm1 : p * (1 - e₁) = (1 - e₁) * p := by
      rw [mul_sub, sub_mul, mul_one, one_mul, hcomm_p.eq]
    rw [he₁.one_sub.isSelfAdjoint.star_eq, mul_smul_comm, smul_mul_assoc, mul_assoc, hcomm1,
      ← mul_assoc (1 - e₁), he₁.one_sub.isIdempotentElem.eq]
  rw [hlhs, h0_rhs] at hconj
  have hq_le0 : (1 - e₁) * p ≤ 0 := by
    have h1 := smul_le_smul_of_le (inv_nonneg.mpr ht.le) hconj
    rwa [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ ht.ne', Complex.ofReal_one, one_smul,
      smul_zero] at h1
  have hq0 : (1 - e₁) * p = 0 := le_antisymm hq_le0 (isStarProjection_nonneg hq)
  refine (StarProjection.projLe_iff_mul_eq_right hp he₁).mpr ?_
  rw [sub_mul, one_mul, sub_eq_zero] at hq0
  exact hq0.symm

private lemma exists_approx_vector_tracial_state {D : M → ℝ≥0∞}
    (hT : StarProjection.IsTypeII1Factor M D) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (_ : 0 < N) (η : Fin N → H) (φ : M →ₚ[ℂ] ℂ),
      (∀ x : M, φ x = ∑ j : Fin N, ⟪η j, (x : H →L[ℂ] H) (η j)⟫_ℂ) ∧
      φ 1 = 1 ∧
      (∀ y : M,
        (φ (y * star y)).re ≤ (1 + ε) * (φ (star y * y)).re ∧
        (φ (star y * y)).re ≤ (1 + ε) * (φ (y * star y)).re) := by
  have hD := hT.2.2.1
  have hD1 := hT.apply_one_eq_one
  -- Extract a unit vector `ξ : H` from `1 ≠ 0` in `M`
  have h1_ne0 : (1 : M) ≠ 0 := fun h0 ↦ by
    have h10 : (1 : ℝ≥0∞) = 0 := by rw [← hD1, h0, hD.apply_zero]
    exact one_ne_zero h10
  have hH_nontriv : ∃ v : H, v ≠ 0 := by
    by_contra h
    push Not at h
    apply h1_ne0; apply Subtype.ext; ext v
    exact h v
  obtain ⟨v₀, hv₀⟩ := hH_nontriv
  set ξ : H := ‖v₀‖⁻¹ • v₀
  have hξ : ‖ξ‖ = 1 := by
    dsimp [ξ]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]
  obtain ⟨N, hN_pos, e₁, c, he₁p, hDe₁, hc_pos, hosc⟩ :=
    exists_proj_oscillation_bound hT ξ hξ hε
  obtain ⟨v, hv0, hv_star, hv_mul, hv_sum, _, _⟩ :=
    exists_matrixUnits_of_dimension_inv hT hN_pos he₁p hDe₁
  let w : M → ℝ := fun x ↦ (⟪ξ, (x : H →L[ℂ] H) ξ⟫_ℂ).re
  have hw_mono : ∀ {a b : M}, a ≤ b → w a ≤ w b := fun {a b} hab ↦ by
    have h0 : 0 ≤ (b - a : H →L[ℂ] H) := Subtype.coe_le_coe.mpr (sub_nonneg.mpr hab)
    have hin : 0 ≤ ⟪ξ, (b - a : H →L[ℂ] H) ξ⟫_ℂ :=
      (ContinuousLinearMap.nonneg_iff_isPositive.mp h0).inner_nonneg_right ξ
    have hre : 0 ≤ (⟪ξ, (b - a : H →L[ℂ] H) ξ⟫_ℂ).re := (Complex.nonneg_iff.mp hin).1
    dsimp [w]
    change 0 ≤ (⟪ξ, ((b : H →L[ℂ] H) - (a : H →L[ℂ] H)) ξ⟫_ℂ).re at hre
    rw [sub_apply, inner_sub_right, Complex.sub_re] at hre
    linarith
  have hw_add : ∀ a b : M, w (a + b) = w a + w b := fun a b ↦ by
    dsimp [w]; change (⟪ξ, ((a : H →L[ℂ] H) + (b : H →L[ℂ] H)) ξ⟫_ℂ).re = _
    rw [add_apply, inner_add_right, Complex.add_re]
  have hw_smul : ∀ (r : ℝ) (a : M), w ((r : ℂ) • a) = r * w a := fun r a ↦ by
    dsimp [w]; change (⟪ξ, ((r : ℂ) • (a : H →L[ℂ] H)) ξ⟫_ℂ).re = _
    rw [smul_apply, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  have hw_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → M), w (∑ i ∈ s, f i) = ∑ i ∈ s, w (f i) := by
    intro ι s f; classical
    induction s using Finset.induction_on with
    | empty => simp [w]
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hw_add, ih]
  -- Corner inequality: for `z = e₁ * z * e₁`, `w (z * star z) ≤ (1 + ε) * w (star z * z)`
  have hcorner : ∀ z : M, e₁ * z = z → z * e₁ = z →
      w (z * star z) ≤ (1 + ε) * w (star z * z) := by
    intro z hzl hzr
    set A : M := star z * z
    set B : M := z * star z
    have hA : 0 ≤ A := star_mul_self_nonneg z
    have hB : 0 ≤ B := mul_star_self_nonneg z
    have hAe : e₁ * A = A := by
      have h1 : e₁ * star z = star z := by
        simpa [star_mul, he₁p.isSelfAdjoint.star_eq] using congrArg star hzr
      dsimp [A]; rw [← mul_assoc, h1]
    have hBe : e₁ * B = B := by dsimp [B]; rw [← mul_assoc, hzl]
    have hBe_r : B * e₁ = B := by
      have h1 : star z * e₁ = star z := by
        simpa [star_mul, he₁p.isSelfAdjoint.star_eq] using congrArg star hzl
      dsimp [B]; rw [mul_assoc, h1]
    set C : ℝ := max ‖A‖ ‖B‖ + 1
    have hC : 0 < C := by positivity
    have hA_le : A ≤ (C : ℂ) • (1 : M) :=
      (le_norm_smul_one_of_nonneg hA).trans
        (smul_le_smul_of_nonneg (by linarith [le_max_left ‖A‖ ‖B‖]) zero_le_one)
    have hB_le : B ≤ (C : ℂ) • (1 : M) :=
      (le_norm_smul_one_of_nonneg hB).trans
        (smul_le_smul_of_nonneg (by linarith [le_max_right ‖A‖ ‖B‖]) zero_le_one)
    have hstep : ∀ K : ℕ, 0 < K → w B ≤ (C / K) * w e₁ + (1 + ε) * w A := fun K hK ↦ by
      obtain ⟨hA_lo, _⟩ := spectral_sandwich hA hC hA_le hK
      obtain ⟨_, hB_hi⟩ := spectral_sandwich hB hC hB_le hK
      have hB_conj := star_right_conjugate_le_of_le (u := e₁) hB_hi
      rw [he₁p.isSelfAdjoint.star_eq, hBe, hBe_r] at hB_conj
      have hsplit : Finset.range K = insert 0 (Finset.Ico 1 K) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      have h0_not : (0 : ℕ) ∉ Finset.Ico 1 K := by simp
      have hB_rhs : e₁ * (((C / K : ℝ) : ℂ) •
          ∑ m ∈ Finset.range K, spectralProjGt B hB ((m : ℝ) * C / K)) * e₁ ≤
          ((C / K : ℝ) : ℂ) • e₁ + ((C / K : ℝ) : ℂ) •
            ∑ m ∈ Finset.Ico 1 K, spectralProjGt B hB ((m : ℝ) * C / K) := by
        rw [hsplit, Finset.sum_insert h0_not, smul_add, mul_add, add_mul]
        refine add_le_add ?_ ?_
        · rw [mul_smul_comm, smul_mul_assoc]
          refine smul_le_smul_of_le (by positivity) ?_
          have h1 := star_right_conjugate_le_of_le (u := e₁)
            (isStarProjection_le_one (isStarProjection_spectralProjGt B hB ((0 : ℕ) * C / K)))
          rwa [he₁p.isSelfAdjoint.star_eq, mul_one, he₁p.isIdempotentElem.eq] at h1
        · rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
          refine le_of_eq (congrArg _ (Finset.sum_congr rfl fun m hm ↦ ?_))
          have hm_pos : 0 < (m : ℝ) * C / K := by
            have h1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
            have h2 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
            have h3 : (0 : ℝ) < K := Nat.cast_pos.mpr hK
            positivity
          have hle_e₁ := spectralProjGt_projLe_of_corner he₁p hB hBe hm_pos
          rw [hle_e₁.mul_eq_right (isStarProjection_spectralProjGt B hB _) he₁p,
            StarProjection.projLe_iff.mp hle_e₁]
      have hB_bound := hB_conj.trans hB_rhs
      have hwB := hw_mono hB_bound
      rw [hw_add, hw_smul, hw_smul, hw_sum] at hwB
      have hwA := hw_mono hA_lo
      rw [hw_smul, hw_sum] at hwA
      have hterm : ∀ m ∈ Finset.Ico 1 K,
          w (spectralProjGt B hB ((m : ℝ) * C / K)) ≤
          (1 + ε) * w (spectralProjGt A hA ((m : ℝ) * C / K)) := fun m hm ↦ by
        have hm_pos : 0 < (m : ℝ) * C / K := by
          have h1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
          have h2 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
          have h3 : (0 : ℝ) < K := Nat.cast_pos.mpr hK
          positivity
        have hpm_le := spectralProjGt_projLe_of_corner he₁p hA hAe hm_pos
        have hqm_le := spectralProjGt_projLe_of_corner he₁p hB hBe hm_pos
        have hpm_p := isStarProjection_spectralProjGt A hA ((m : ℝ) * C / K)
        have hqm_p := isStarProjection_spectralProjGt B hB ((m : ℝ) * C / K)
        have heq_pq := murrayVonNeumannEquiv_spectralProjGt_star_mul z hm_pos.le
        have hD_eq : D (spectralProjGt A hA ((m : ℝ) * C / K)) =
            D (spectralProjGt B hB ((m : ℝ) * C / K)) :=
          hD.congr_of_murrayVonNeumannEquiv hpm_p hqm_p heq_pq
        have hlo_A := (hosc _ hpm_p hpm_le).1
        have hhi_B := (hosc _ hqm_p hqm_le).2
        rw [← hD_eq] at hhi_B
        calc w (spectralProjGt B hB ((m : ℝ) * C / K))
            ≤ (1 + ε) * c * (D (spectralProjGt A hA ((m : ℝ) * C / K))).toReal := hhi_B
          _ = (1 + ε) * (c * (D (spectralProjGt A hA ((m : ℝ) * C / K))).toReal) := by ring
          _ ≤ (1 + ε) * w (spectralProjGt A hA ((m : ℝ) * C / K)) :=
              mul_le_mul_of_nonneg_left hlo_A (by linarith)
      have hsum_le : ∑ m ∈ Finset.Ico 1 K, w (spectralProjGt B hB ((m : ℝ) * C / K)) ≤
          (1 + ε) * ∑ m ∈ Finset.Ico 1 K, w (spectralProjGt A hA ((m : ℝ) * C / K)) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      calc w B ≤ C / K * w e₁ + C / K *
              ∑ m ∈ Finset.Ico 1 K, w (spectralProjGt B hB ((m : ℝ) * C / K)) := hwB
        _ ≤ C / K * w e₁ + C / K *
              ((1 + ε) * ∑ m ∈ Finset.Ico 1 K, w (spectralProjGt A hA ((m : ℝ) * C / K))) :=
            add_le_add_right (mul_le_mul_of_nonneg_left hsum_le (by positivity)) _
        _ = C / K * w e₁ + (1 + ε) *
              (C / K * ∑ m ∈ Finset.Ico 1 K, w (spectralProjGt A hA ((m : ℝ) * C / K))) := by ring
        _ ≤ C / K * w e₁ + (1 + ε) * w A :=
            add_le_add_right (mul_le_mul_of_nonneg_left hwA (by linarith)) _
    -- Let `K → ∞`
    by_contra hgt
    push Not at hgt
    have hdiff_pos : 0 < w B - (1 + ε) * w A := sub_pos.mpr hgt
    have hwe1_nn : 0 ≤ w e₁ := by
      have h := (hosc e₁ he₁p (StarProjection.projLe_refl he₁p)).1
      exact (mul_nonneg hc_pos.le ENNReal.toReal_nonneg).trans h
    obtain ⟨K, hK⟩ := exists_nat_gt (C * w e₁ / (w B - (1 + ε) * w A))
    have hK_pos : 0 < K + 1 := Nat.succ_pos K
    have hK1_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hK_pos
    have hlt1 : C / ((K + 1 : ℕ) : ℝ) * w e₁ < w B - (1 + ε) * w A := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hK1_pos]
      have h1 : C * w e₁ < K * (w B - (1 + ε) * w A) := (div_lt_iff₀ hdiff_pos).mp hK
      have h2 : (K : ℝ) < ((K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self K
      nlinarith
    linarith [hstep (K + 1) hK_pos]
  -- Normalize finite sum of vector states
  have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hwe1_pos : 0 < w e₁ := by
    have hlo := (hosc e₁ he₁p (StarProjection.projLe_refl he₁p)).1
    have hDe1_toReal : (D e₁).toReal = (N : ℝ)⁻¹ := by
      rw [hDe₁, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    rw [hDe1_toReal] at hlo
    exact (mul_pos hc_pos (inv_pos.mpr hN_real_pos)).trans_le hlo
  set α : ℝ := ((N : ℝ) * w e₁)⁻¹
  have hα_pos : 0 < α := inv_pos.mpr (mul_pos hN_real_pos hwe1_pos)
  set z0 : Fin N := ⟨0, hN_pos⟩
  let η : Fin N → H := fun j ↦ (Real.sqrt α : ℂ) • (v j z0 : H →L[ℂ] H) ξ
  have hterm_eq : ∀ (x : M) (j : Fin N),
      ⟪η j, (x : H →L[ℂ] H) (η j)⟫_ℂ =
        (α : ℂ) * ⟪ξ, ((v z0 j * x * v j z0 : M) : H →L[ℂ] H) ξ⟫_ℂ :=
    fun x j ↦ by
      change ⟪(Real.sqrt α : ℂ) • (v j z0 : H →L[ℂ] H) ξ,
        (x : H →L[ℂ] H) ((Real.sqrt α : ℂ) • (v j z0 : H →L[ℂ] H) ξ)⟫_ℂ = _
      rw [ContinuousLinearMap.map_smul, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt hα_pos.le]
      congr 1
      have h1 : (v z0 j : H →L[ℂ] H) = ((v j z0 : H →L[ℂ] H)).adjoint := by
        rw [← ContinuousLinearMap.star_eq_adjoint]
        exact congrArg Subtype.val (hv_star j z0).symm
      change ⟪(v j z0 : H →L[ℂ] H) ξ, (x : H →L[ℂ] H) ((v j z0 : H →L[ℂ] H) ξ)⟫_ℂ =
        ⟪ξ, ((v z0 j : H →L[ℂ] H) * (x : H →L[ℂ] H) * (v j z0 : H →L[ℂ] H)) ξ⟫_ℂ
      rw [mul_assoc, mul_apply_eq_comp, mul_apply_eq_comp, h1,
        ContinuousLinearMap.adjoint_inner_right]
  let φ_lin : M →ₗ[ℂ] ℂ :=
    { toFun := fun x ↦ ∑ j : Fin N, ⟪η j, (x : H →L[ℂ] H) (η j)⟫_ℂ
      map_add' := fun x y ↦ by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by
          change ⟪η j, ((x : H →L[ℂ] H) + (y : H →L[ℂ] H)) (η j)⟫_ℂ = _
          rw [add_apply, inner_add_right]
      map_smul' := fun c' x ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by
          change ⟪η j, (c' • (x : H →L[ℂ] H)) (η j)⟫_ℂ = _
          rw [smul_apply, inner_smul_right] }
  let φ : M →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ φ_lin fun x hx ↦ by
    change 0 ≤ ∑ j : Fin N, ⟪η j, (x : H →L[ℂ] H) (η j)⟫_ℂ
    refine Finset.sum_nonneg fun j _ ↦ ?_
    exact (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (Subtype.coe_le_coe.mpr hx)).inner_nonneg_right (η j)
  have hφ_re : ∀ x : M, (φ x).re = α * ∑ j : Fin N, w (v z0 j * x * v j z0) := fun x ↦ by
    change (∑ j : Fin N, ⟪η j, (x : H →L[ℂ] H) (η j)⟫_ℂ).re = _
    rw [Finset.sum_congr rfl fun j _ ↦ hterm_eq x j, ← Finset.mul_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
  have hφ1 : φ 1 = 1 := by
    have hnn : 0 ≤ φ 1 := map_nonneg φ zero_le_one
    have him : (φ 1).im = 0 := (Complex.nonneg_iff.mp hnn).2.symm
    have hre : (φ 1).re = 1 := by
      rw [hφ_re 1]
      have hterm1 : ∀ j : Fin N, v z0 j * 1 * v j z0 = e₁ := fun j ↦ by
        rw [mul_one, hv_mul]; simp only [↓reduceIte]; exact hv0
      simp_rw [hterm1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp [α]; exact inv_mul_cancel₀ (mul_pos hN_real_pos hwe1_pos).ne'
    exact Complex.ext hre him
  have htr_ineq : ∀ y : M, (φ (y * star y)).re ≤ (1 + ε) * (φ (star y * y)).re := fun y ↦ by
    rw [hφ_re, hφ_re]
    have hexp_l : ∀ k : Fin N, w (v z0 k * (y * star y) * v k z0) =
        ∑ j : Fin N, w ((v z0 k * y * v j z0) * star (v z0 k * y * v j z0)) := fun k ↦ by
      rw [← hw_sum]
      congr 1
      calc v z0 k * (y * star y) * v k z0
          = v z0 k * y * (1 : M) * star y * v k z0 := by simp only [mul_one, mul_assoc]
        _ = v z0 k * y * (∑ j : Fin N, v j j) * star y * v k z0 := by rw [hv_sum]
        _ = ∑ j : Fin N, v z0 k * y * v j j * star y * v k z0 := by
            simp only [Finset.mul_sum, Finset.sum_mul]
        _ = ∑ j : Fin N, (v z0 k * y * v j z0) * star (v z0 k * y * v j z0) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [star_mul, star_mul, hv_star, hv_star]
            have hjj : v j z0 * v z0 j = v j j := by simp [hv_mul]
            calc v z0 k * y * v j j * star y * v k z0
                = v z0 k * y * (v j z0 * v z0 j) * star y * v k z0 := by rw [hjj]
              _ = v z0 k * y * v j z0 * (v z0 j * (star y * v k z0)) := by simp only [mul_assoc]
    have hexp_r : ∀ j : Fin N, w (v z0 j * (star y * y) * v j z0) =
        ∑ k : Fin N, w (star (v z0 k * y * v j z0) * (v z0 k * y * v j z0)) := fun j ↦ by
      rw [← hw_sum]
      congr 1
      calc v z0 j * (star y * y) * v j z0
          = v z0 j * star y * (1 : M) * y * v j z0 := by simp only [mul_one, mul_assoc]
        _ = v z0 j * star y * (∑ k : Fin N, v k k) * y * v j z0 := by rw [hv_sum]
        _ = ∑ k : Fin N, v z0 j * star y * v k k * y * v j z0 := by
            simp only [Finset.mul_sum, Finset.sum_mul]
        _ = ∑ k : Fin N, star (v z0 k * y * v j z0) * (v z0 k * y * v j z0) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [star_mul, star_mul, hv_star, hv_star]
            have hkk : v k z0 * v z0 k = v k k := by simp [hv_mul]
            calc v z0 j * star y * v k k * y * v j z0
                = v z0 j * star y * (v k z0 * v z0 k) * y * v j z0 := by rw [hkk]
              _ = v z0 j * (star y * v k z0) * (v z0 k * y * v j z0) := by simp only [mul_assoc]
    simp_rw [hexp_l, hexp_r]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun k j ↦ w ((v z0 k * y * v j z0) * star (v z0 k * y * v j z0)))]
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hα_pos.le
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ hcorner (v z0 k * y * v j z0) ?_ ?_
    · rw [← hv0, ← mul_assoc, ← mul_assoc, hv_mul]; simp
    · rw [← hv0, mul_assoc, hv_mul]; simp
  refine ⟨N, hN_pos, η, φ, fun _ ↦ rfl, hφ1, fun y ↦ ⟨htr_ineq y, ?_⟩⟩
  simpa only [star_star] using htr_ineq (star y)

/-! ### Section 5: Norm-Cauchy Limit, Faithfulness, Uniqueness, and Continuity -/

private lemma decompose_four_nonneg (a : M) :
    ∃ a₁ a₂ a₃ a₄ : M, 0 ≤ a₁ ∧ 0 ≤ a₂ ∧ 0 ≤ a₃ ∧ 0 ≤ a₄ ∧
      ‖a₁‖ ≤ ‖a‖ ∧ ‖a₂‖ ≤ ‖a‖ ∧ ‖a₃‖ ≤ ‖a‖ ∧ ‖a₄‖ ≤ ‖a‖ ∧
      a = (a₁ - a₂) + Complex.I • (a₃ - a₄) := by
  have hsplit : ∀ b : M, IsSelfAdjoint b →
      ∃ b₁ b₂ : M, 0 ≤ b₁ ∧ 0 ≤ b₂ ∧ ‖b₁‖ ≤ ‖b‖ ∧ ‖b₂‖ ≤ ‖b‖ ∧ b = b₁ - b₂ := by
    intro b hb
    let b₁ : M := cfc (fun t : ℝ ↦ max t 0) b
    let b₂ : M := cfc (fun t : ℝ ↦ max (-t) 0) b
    have hcont₁ : ContinuousOn (fun t : ℝ ↦ max t 0) (spectrum ℝ b) :=
      (continuous_id.max continuous_const).continuousOn
    have hcont₂ : ContinuousOn (fun t : ℝ ↦ max (-t) 0) (spectrum ℝ b) :=
      (continuous_neg.max continuous_const).continuousOn
    refine ⟨b₁, b₂,
      cfc_nonneg fun t _ ↦ le_max_right t 0,
      cfc_nonneg fun t _ ↦ le_max_right (-t) 0, ?_, ?_, ?_⟩
    · refine norm_cfc_le (norm_nonneg b) fun t ht ↦ ?_
      rw [Real.norm_of_nonneg (le_max_right t 0)]
      exact max_le ((le_abs_self t).trans (by
        simpa [Real.norm_eq_abs] using
          quasispectrum.norm_le_norm_of_mem (spectrum_subset_quasispectrum ℝ b ht)))
        (norm_nonneg b)
    · refine norm_cfc_le (norm_nonneg b) fun t ht ↦ ?_
      rw [Real.norm_of_nonneg (le_max_right (-t) 0)]
      exact max_le ((neg_le_abs t).trans (by
        simpa [Real.norm_eq_abs] using
          quasispectrum.norm_le_norm_of_mem (spectrum_subset_quasispectrum ℝ b ht)))
        (norm_nonneg b)
    · dsimp [b₁, b₂]
      rw [← cfc_sub (fun t : ℝ ↦ max t 0) (fun t : ℝ ↦ max (-t) 0) b hcont₁ hcont₂]
      have hfn : (fun t : ℝ ↦ max t 0 - max (-t) 0) = id := by
        ext t; rcases le_total t 0 with h | h
        · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; simp
        · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; simp
      rw [hfn, cfc_id ℝ b]
  let reA : M := ((2 : ℂ)⁻¹) • (a + star a)
  let imA : M := ((2 * Complex.I : ℂ)⁻¹) • (a - star a)
  have hre_sa : IsSelfAdjoint reA := by
    rw [IsSelfAdjoint]; dsimp [reA]
    rw [star_smul, star_add, star_star, add_comm]
    congr 1; simp
  have him_sa : IsSelfAdjoint imA := by
    rw [IsSelfAdjoint]; dsimp [imA]
    rw [star_smul, star_sub, star_star, ← neg_sub a (star a), smul_neg, ← neg_smul]
    congr 1; simp [Complex.conj_I]
  have hre_norm : ‖reA‖ ≤ ‖a‖ := by
    dsimp [reA]
    calc ‖((2 : ℂ)⁻¹) • (a + star a)‖ = ‖(2 : ℂ)⁻¹‖ * ‖a + star a‖ := norm_smul _ _
      _ ≤ (2 : ℝ)⁻¹ * (‖a‖ + ‖star a‖) := by
          gcongr
          · simp
          · exact norm_add_le a (star a)
      _ = ‖a‖ := by rw [norm_star]; ring
  have him_norm : ‖imA‖ ≤ ‖a‖ := by
    dsimp [imA]
    calc ‖((2 * Complex.I : ℂ)⁻¹) • (a - star a)‖ = ‖(2 * Complex.I : ℂ)⁻¹‖ * ‖a - star a‖ :=
          norm_smul _ _
      _ ≤ (2 : ℝ)⁻¹ * (‖a‖ + ‖star a‖) := by
          gcongr
          · simp [Complex.norm_I]
          · exact norm_sub_le a (star a)
      _ = ‖a‖ := by rw [norm_star]; ring
  obtain ⟨a₁, a₂, ha₁, ha₂, hna₁, hna₂, hre_eq⟩ := hsplit reA hre_sa
  obtain ⟨a₃, a₄, ha₃, ha₄, hna₃, hna₄, him_eq⟩ := hsplit imA him_sa
  refine ⟨a₁, a₂, a₃, a₄, ha₁, ha₂, ha₃, ha₄, hna₁.trans hre_norm, hna₂.trans hre_norm,
    hna₃.trans him_norm, hna₄.trans him_norm, ?_⟩
  rw [← hre_eq, ← him_eq]; dsimp [reA, imA]
  rw [smul_smul, mul_inv, ← mul_assoc, mul_comm Complex.I, mul_assoc,
    mul_inv_cancel₀ Complex.I_ne_zero, mul_one, ← smul_add, add_add_sub_cancel, ← two_smul ℂ a,
    smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

private noncomputable def posCLM (φ : M →ₚ[ℂ] ℂ) : M →P[ℂ] ℂ :=
  { __ := φ
    cont := by
      obtain ⟨C, hC⟩ := φ.exists_norm_apply_le
      exact AddMonoidHomClass.continuous_of_bound φ C hC }

private lemma norm_apply_le_of_state (φ : M →ₚ[ℂ] ℂ) (hφ1 : φ 1 = 1) (x : M) :
    ‖φ x‖ ≤ ‖x‖ := by
  let φc : M →P[ℂ] ℂ := posCLM φ
  have hnorm : ‖(φc : M →L[ℂ] ℂ)‖ = 1 := by
    have h := φc.ofReal_opNorm_eq_map_one
    have h1 : φc 1 = 1 := hφ1
    rw [h1] at h
    exact Complex.ofReal_eq_one.mp h
  calc ‖φ x‖ = ‖(φc : M →L[ℂ] ℂ) x‖ := rfl
    _ ≤ ‖(φc : M →L[ℂ] ℂ)‖ * ‖x‖ := (φc : M →L[ℂ] ℂ).le_opNorm x
    _ = ‖x‖ := by rw [hnorm, one_mul]

private lemma isTracialState_of_star_mul_eq (τ : M →ₚ[ℂ] ℂ) (hτ1 : τ 1 = 1)
    (hτ_star_mul : ∀ y : M, τ (star y * y) = τ (y * star y)) :
    τ.IsTracialState := by
  refine ⟨hτ1, fun a b ↦ ?_⟩
  have hpol : ∀ c : ℂ,
      c * τ (a * b) + star c * τ (star b * star a) =
      c * τ (b * a) + star c * τ (star a * star b) := fun c ↦ by
    have h := hτ_star_mul (star a + c • b)
    have hl : star (star a + c • b) * (star a + c • b) =
        a * star a + c • (a * b) + star c • (star b * star a) +
          (star c * c) • (star b * b) := by
      rw [star_add, star_star, star_smul, add_mul, mul_add, mul_add,
        mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]; abel
    have hr : (star a + c • b) * star (star a + c • b) =
        star a * a + c • (b * a) + star c • (star a * star b) +
          (c * star c) • (b * star b) := by
      rw [star_add, star_star, star_smul, add_mul, mul_add, mul_add,
        mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]; abel
    rw [hl, hr] at h
    simp only [map_add, map_smul, smul_eq_mul] at h
    rw [← hτ_star_mul a, hτ_star_mul b, mul_comm (star c) c] at h
    linear_combination h
  have h1 := hpol 1
  have hi := hpol Complex.I
  simp only [one_mul, star_one, RCLike.star_def, Complex.conj_I] at h1 hi
  have hcomb : (2 : ℂ) * (τ (a * b) - τ (b * a)) = 0 := by
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination h1 - Complex.I * hi +
      (τ (a * b) - τ (b * a) - τ (star b * star a) + τ (star a * star b)) * hI2
  exact sub_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_left two_ne_zero)

private lemma tracialState_eq_dimension_on_proj {D : M → ℝ≥0∞}
    (hT : StarProjection.IsTypeII1Factor M D) {τ : M →ₚ[ℂ] ℂ} (hτ_tr : τ.IsTracialState)
    (p : M) (hp : IsStarProjection p) : τ p = ((D p).toReal : ℂ) := by
  have hD := hT.2.2.1
  have hD1 := hT.apply_one_eq_one
  have hτ_proj_inv : ∀ {N : ℕ}, 0 < N → ∀ {q : M}, IsStarProjection q →
      D q = (N : ℝ≥0∞)⁻¹ → τ q = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by
    intro N hN q hq hDq
    obtain ⟨v, hv0, _, hv_mul, hv_sum, _, _⟩ :=
      exists_matrixUnits_of_dimension_inv hT hN hq hDq
    set z0 : Fin N := ⟨0, hN⟩
    have hdiag : ∀ i : Fin N, τ (v i i) = τ q := fun i ↦ by
      have h1 : v i i = v i z0 * v z0 i := by simp [hv_mul]
      have h2 : v z0 i * v i z0 = q := by rw [hv_mul]; simp only [↓reduceIte]; exact hv0
      rw [h1, hτ_tr.map_mul_comm, h2]
    have hsum : (N : ℂ) * τ q = 1 := by
      calc (N : ℂ) * τ q = ∑ _i : Fin N, τ q := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ∑ i : Fin N, τ (v i i) := Finset.sum_congr rfl fun i _ ↦ (hdiag i).symm
        _ = τ (∑ i : Fin N, v i i) := (map_sum τ _ _).symm
        _ = 1 := by rw [hv_sum, hτ_tr.map_one]
    have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    calc τ q = (N : ℂ)⁻¹ * ((N : ℂ) * τ q) := by rw [← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul]
      _ = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by
          rw [hsum, mul_one, Complex.ofReal_inv, Complex.ofReal_natCast]
  have hnn := map_nonneg τ (isStarProjection_nonneg hp)
  have hre : (τ p).re = (D p).toReal := by
    have happrox : ∀ N : ℕ, 0 < N → |(τ p).re - (D p).toReal| ≤ (N : ℝ)⁻¹ := fun N hN ↦ by
      obtain ⟨m, e, r, hep, _, heo, heD, hrp, _, her, hsum_er, hDr⟩ :=
        exists_fin_split_of_dimension hT hp hN
      have hN_ne0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      have h1N_le : (N : ℝ≥0∞)⁻¹ ≤ D (1 : M) := by
        rw [hD1, ENNReal.inv_le_one]; exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hN.ne')
      obtain ⟨g, hgp, _, hDg⟩ := exists_projLe_with_dimension hT isStarProjection_one_mem h1N_le
      have hτr_le : (τ r).re ≤ (N : ℝ)⁻¹ := by
        rcases murrayVonNeumannSubequiv_or_of_isProjectionCentral hT.1 hrp hgp with hsub | hsub
        · obtain ⟨q', hq'p, hq'le, heq⟩ := StarProjection.murrayVonNeumannSubequiv_iff.mp hsub
          obtain ⟨u, hu1, hu2⟩ := StarProjection.murrayVonNeumannEquiv_iff.mp heq
          have hτrq' : τ r = τ q' := by rw [← hu1, hτ_tr.map_mul_comm, hu2]
          have hle : q' ≤ g := by
            have h := projLe_isStarProjection_sub hgp hq'p hq'le
            exact sub_nonneg.mp (isStarProjection_nonneg h)
          have hτle : 0 ≤ τ (g - q') := map_nonneg τ (sub_nonneg.mpr hle)
          rw [map_sub] at hτle
          have hre_le : (τ q').re ≤ (τ g).re := by
            have := (Complex.nonneg_iff.mp hτle).1; rw [Complex.sub_re] at this; linarith
          rw [← hτrq', hτ_proj_inv hN hgp hDg, Complex.ofReal_re] at hre_le
          exact hre_le
        · exfalso
          have h1 := hD.mono_of_murrayVonNeumannSubequiv hrp hgp hsub
          rw [hDg] at h1
          exact not_lt_of_ge h1 hDr
      have hτp_eq : (τ p).re = (m : ℝ) * (N : ℝ)⁻¹ + (τ r).re := by
        rw [← hsum_er, map_add, map_sum, Complex.add_re, Complex.re_sum]
        congr 1
        have hterm : ∀ i : Fin m, (τ (e i)).re = (N : ℝ)⁻¹ := fun i ↦ by
          rw [hτ_proj_inv hN (hep i) (heD i), Complex.ofReal_re]
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hDp_eq : (D p).toReal = (m : ℝ) * (N : ℝ)⁻¹ + (D r).toReal := by
        have hSp := isStarProjection_finset_sum Finset.univ e (fun i _ ↦ hep i)
          (fun i _ j _ hij ↦ heo i j hij)
        have hSr : (∑ i : Fin m, e i) * r = 0 := by
          rw [Finset.sum_mul]; exact Finset.sum_eq_zero fun i _ ↦ her i
        have hDS : D (∑ i : Fin m, e i) = (m : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ := by
          rw [dimension_finset_sum hD Finset.univ e (fun i _ ↦ hep i)
            (fun i _ j _ hij ↦ heo i j hij)]
          simp [heD]
        have hDS_ne : D (∑ i : Fin m, e i) ≠ ⊤ := by
          rw [hDS]; exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top m)
            (ENNReal.inv_ne_top.mpr hN_ne0)
        have hDr_ne : D r ≠ ⊤ := (hDr.trans ((ENNReal.inv_ne_top.mpr hN_ne0).lt_top)).ne
        rw [← hsum_er, hD.map_add_of_mul_eq_zero hSp hrp hSr, ENNReal.toReal_add hDS_ne hDr_ne, hDS,
          ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      have hDr_lt : (D r).toReal < (N : ℝ)⁻¹ := by
        have h1 := ENNReal.toReal_strict_mono (ENNReal.inv_ne_top.mpr hN_ne0) hDr
        rwa [ENNReal.toReal_inv, ENNReal.toReal_natCast] at h1
      have hτr_nn : 0 ≤ (τ r).re :=
        (Complex.nonneg_iff.mp (map_nonneg τ (isStarProjection_nonneg hrp))).1
      rw [hτp_eq, hDp_eq, abs_le]
      constructor <;> linarith [ENNReal.toReal_nonneg (a := D r)]
    by_contra hne
    have hpos : 0 < |(τ p).re - (D p).toReal| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨N, hN⟩ := exists_nat_gt |(τ p).re - (D p).toReal|⁻¹
    have hN_pos : 0 < N := by
      have : (0 : ℝ) < N := (inv_pos.mpr hpos).trans hN
      exact_mod_cast this
    have h1 := happrox N hN_pos
    have h2 : (N : ℝ)⁻¹ < |(τ p).re - (D p).toReal| :=
      (inv_lt_comm₀ (Nat.cast_pos.mpr hN_pos) hpos).mpr hN
    linarith
  exact Complex.ext hre (Complex.nonneg_iff.mp hnn).2.symm

private lemma isFaithful_of_eq_dimension {D : M → ℝ≥0∞}
    (hT : StarProjection.IsTypeII1Factor M D) {τ : M →ₚ[ℂ] ℂ}
    (hτ_proj : ∀ p : M, IsStarProjection p → τ p = ((D p).toReal : ℂ)) :
    τ.IsFaithful := by
  have hD := hT.2.2.1
  have hD1 := hT.apply_one_eq_one
  intro x hx
  set A : M := star x * x
  have hA : 0 ≤ A := star_mul_self_nonneg x
  have hA_le_all : ∀ t : ℝ, 0 < t → ‖A‖ ≤ t := fun t ht ↦ by
    have hle := le_spectralProjGt_mul A hA t
    have hle' : (t : ℂ) • spectralProjGt A hA t ≤ A := by
      have hcomm := commute_spectralProjLe A hA t
      have hp := isStarProjection_spectralProjLe A hA t
      have hq := isStarProjection_spectralProjGt A hA t
      have hcomm_gt : Commute A (spectralProjGt A hA t) := by
        change A * (1 - spectralProjLe A hA t) = (1 - spectralProjLe A hA t) * A
        rw [mul_sub, sub_mul, mul_one, one_mul, hcomm.eq]
      have h1 : A - spectralProjGt A hA t * A * spectralProjGt A hA t =
          spectralProjLe A hA t * A * spectralProjLe A hA t := by
        have h_gt : spectralProjGt A hA t * A * spectralProjGt A hA t =
            spectralProjGt A hA t * A := by
          rw [mul_assoc, hcomm_gt.eq, ← mul_assoc, hq.isIdempotentElem.eq]
        have h_le : spectralProjLe A hA t * A * spectralProjLe A hA t =
            spectralProjLe A hA t * A := by
          rw [mul_assoc, hcomm.eq, ← mul_assoc, hp.isIdempotentElem.eq]
        rw [h_gt, h_le]
        change A - (1 - spectralProjLe A hA t) * A = spectralProjLe A hA t * A
        rw [sub_mul, one_mul]; abel
      have h2 : 0 ≤ spectralProjLe A hA t * A * spectralProjLe A hA t := by
        have h := star_right_conjugate_nonneg hA (spectralProjLe A hA t)
        rwa [hp.isSelfAdjoint.star_eq] at h
      exact hle.trans (sub_nonneg.mp (h1 ▸ h2))
    have hτ_le : t * (τ (spectralProjGt A hA t)).re ≤ (τ A).re := by
      have h0 := map_nonneg τ (sub_nonneg.mpr hle')
      rw [map_sub, map_smul, smul_eq_mul] at h0
      have hre := (Complex.nonneg_iff.mp h0).1
      rw [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero] at hre
      linarith
    rw [hx, Complex.zero_re, hτ_proj _ (isStarProjection_spectralProjGt A hA t),
      Complex.ofReal_re] at hτ_le
    have hDto0 : (D (spectralProjGt A hA t)).toReal = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hτ_le ht) ENNReal.toReal_nonneg
    have hD0 : D (spectralProjGt A hA t) = 0 := by
      have hlt : D (spectralProjGt A hA t) < ⊤ :=
        (hD.mono_of_projLe isStarProjection_one_mem (isStarProjection_spectralProjGt A hA t)
          (StarProjection.projLe_one_right _)).trans_lt (hD1.symm ▸ ENNReal.one_lt_top)
      exact (ENNReal.toReal_eq_zero_iff _).mp hDto0 |>.resolve_right hlt.ne
    have hgt0 : spectralProjGt A hA t = 0 :=
      (hD.eq_zero_iff (isStarProjection_spectralProjGt A hA t)).mp hD0
    have hle1 : spectralProjLe A hA t = 1 := by
      have h1 : (1 : M) - spectralProjLe A hA t = 0 := hgt0
      exact (sub_eq_zero.mp h1).symm
    have hAt : A ≤ (t : ℂ) • (1 : M) := by
      have h := spectralProjLe_mul_le A hA t
      rwa [hle1, one_mul, mul_one] at h
    have hneg : -((t : ℂ) • (1 : M)) ≤ A := by
      have hpos : (0 : M) ≤ (t : ℂ) • (1 : M) := by
        simpa [Complex.real_smul] using smul_nonneg ht.le (zero_le_one (α := M))
      exact (neg_nonpos.mpr hpos).trans hA
    exact norm_le_of_neg_smul_le_of_le_smul hA.isSelfAdjoint ht.le hneg hAt
  have hA0 : A = 0 := by
    rw [← norm_eq_zero]
    exact le_antisymm (le_of_forall_pos_le_add fun t ht ↦ by simpa using hA_le_all t ht)
      (norm_nonneg A)
  have hxnorm : ‖x‖ ^ 2 = 0 := by
    rw [sq, ← CStarRing.norm_star_mul_self]; exact norm_eq_zero.mpr hA0
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hxnorm)

/-- **Existence of the normal faithful tracial state on a Type $\mathrm{II}_1$ factor**: every
concrete Type $\mathrm{II}_1$ factor $(M, D)$ admits a faithful tracial state
$\tau : M \to_{\mathrm{p}} \mathbb{C}$ satisfying $\tau(p) = D(p).\mathrm{toReal}$ on all
projections and uniformly approximable in operator norm by finite sums of vector states. -/
theorem exists_normal_faithful_tracialState_of_isTypeII1Factor {D : M → ℝ≥0∞}
    (hT : StarProjection.IsTypeII1Factor M D) :
    ∃ τ : M →ₚ[ℂ] ℂ,
      τ.IsTracialState ∧ τ.IsFaithful ∧
      (∀ p : M, IsStarProjection p → τ p = ((D p).toReal : ℂ)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (η : Fin N → H),
        ∀ x : M, ‖τ x - ∑ j : Fin N, ⟪η j, (x : H →L[ℂ] H) (η j)⟫_ℂ‖ ≤ ε * ‖x‖) := by
  let eps : ℕ → ℝ := fun n ↦ ((n + 1 : ℝ)⁻¹)
  have heps_pos : ∀ n, 0 < eps n := fun n ↦ by dsimp [eps]; positivity
  choose Nn hNn ηn φn hφn_eq hφn1 hφn_tr using
    fun n : ℕ ↦ exists_approx_vector_tracial_state hT (heps_pos n)
  -- Approximate unitary invariance on positive elements
  have hφ_unit : ∀ (n : ℕ) {x : M}, 0 ≤ x → ∀ u : M,
      star u * u = 1 → u * star u = 1 →
      ‖φn n (u * x * star u) - φn n x‖ ≤ eps n * ‖x‖ := by
    intro n x hx u hu1 hu2
    let sx : M := cfc (Real.sqrt : ℝ → ℝ) x
    have hsx_sa : IsSelfAdjoint sx :=
      (cfc_nonneg fun t _ ↦ Real.sqrt_nonneg t).isSelfAdjoint
    have hsx_sq : sx * sx = x := by
      dsimp [sx]
      rw [← cfc_mul (Real.sqrt : ℝ → ℝ) (Real.sqrt : ℝ → ℝ) x
        Real.continuous_sqrt.continuousOn Real.continuous_sqrt.continuousOn]
      have h1 : cfc (fun t : ℝ ↦ Real.sqrt t * Real.sqrt t) x = cfc id x :=
        cfc_congr fun t ht ↦ Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hx ht)
      rw [h1, cfc_id ℝ x]
    let y : M := u * sx
    have hsy : star y * y = x := by
      dsimp [y]; rw [star_mul, hsx_sa.star_eq, mul_assoc, ← mul_assoc (star u), hu1, one_mul,
        hsx_sq]
    have hys : y * star y = u * x * star u := by
      dsimp [y]; rw [star_mul, hsx_sa.star_eq, mul_assoc, ← mul_assoc sx, hsx_sq, ← mul_assoc]
    obtain ⟨h1, h2⟩ := hφn_tr n y
    rw [hsy, hys] at h1 h2
    have him1 : (φn n (u * x * star u)).im = 0 :=
      (Complex.nonneg_iff.mp (map_nonneg (φn n) (star_right_conjugate_nonneg hx u))).2.symm
    have him2 : (φn n x).im = 0 := (Complex.nonneg_iff.mp (map_nonneg (φn n) hx)).2.symm
    have hre_nn1 : 0 ≤ (φn n (u * x * star u)).re :=
      (Complex.nonneg_iff.mp (map_nonneg (φn n) (star_right_conjugate_nonneg hx u))).1
    have hre_nn2 : 0 ≤ (φn n x).re := (Complex.nonneg_iff.mp (map_nonneg (φn n) hx)).1
    have hre_le1 : (φn n (u * x * star u)).re ≤ ‖x‖ := by
      calc (φn n (u * x * star u)).re ≤ ‖φn n (u * x * star u)‖ := Complex.re_le_norm _
        _ ≤ ‖u * x * star u‖ := norm_apply_le_of_state (φn n) (hφn1 n) _
        _ ≤ ‖x‖ := by
            have hu_norm : ‖u‖ ≤ 1 := by
              have hsq : ‖u‖ ^ 2 = ‖star u * u‖ := by rw [CStarRing.norm_star_mul_self, sq]
              rw [hu1] at hsq
              have h1' : ‖(1 : M)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
              nlinarith [norm_nonneg u]
            calc ‖u * x * star u‖ ≤ ‖u‖ * ‖x‖ * ‖star u‖ :=
                  (norm_mul_le _ _).trans
                    (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
              _ ≤ 1 * ‖x‖ * 1 := by rw [norm_star]; gcongr
              _ = ‖x‖ := by ring
    have hre_le2 : (φn n x).re ≤ ‖x‖ :=
      (Complex.re_le_norm _).trans (norm_apply_le_of_state (φn n) (hφn1 n) x)
    have hdiff_eq : φn n (u * x * star u) - φn n x =
        (((φn n (u * x * star u)).re - (φn n x).re : ℝ) : ℂ) :=
      Complex.ext (by simp) (by simp [him1, him2])
    rw [hdiff_eq, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor
    · nlinarith [heps_pos n]
    · nlinarith [heps_pos n]
  -- Operator-norm Cauchy bound via Dixmier approximation
  have hcauchy_pos : ∀ (n m : ℕ) {x : M}, 0 ≤ x →
      ‖φn n x - φn m x‖ ≤ (eps n + eps m) * ‖x‖ := by
    intro n m x hx
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨k, hk_pos, u, μ, _, hu_unit, havg⟩ :=
      exists_dixmier_unitary_average hT hx (half_pos hδ)
    set avg : M := (((k : ℝ)⁻¹ : ℂ) • ∑ i : Fin k, u i * x * star (u i))
    have hclose : ∀ j : ℕ, ‖φn j x - (μ : ℂ)‖ ≤ eps j * ‖x‖ + δ / 2 := fun j ↦ by
      have h1 : ‖φn j avg - (μ : ℂ)‖ < δ / 2 := by
        have heq : φn j avg - (μ : ℂ) = φn j (avg - (μ : ℂ) • (1 : M)) := by
          rw [map_sub, map_smul (φn j) (μ : ℂ) (1 : M), hφn1 j, smul_eq_mul, mul_one]
        rw [heq]
        exact (norm_apply_le_of_state (φn j) (hφn1 j) _).trans_lt havg
      have h2 : ‖φn j x - φn j avg‖ ≤ eps j * ‖x‖ := by
        have hk_real : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
        have hk_c : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
        have heq : φn j avg - φn j x =
            ((k : ℝ)⁻¹ : ℂ) * ∑ i : Fin k, (φn j (u i * x * star (u i)) - φn j x) := by
          dsimp [avg]
          rw [map_smul, map_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hk_c,
            one_mul, smul_eq_mul]
        rw [norm_sub_rev, heq, norm_mul, ← Complex.ofReal_inv, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hk_real.le)]
        calc (k : ℝ)⁻¹ * ‖∑ i : Fin k, (φn j (u i * x * star (u i)) - φn j x)‖
            ≤ (k : ℝ)⁻¹ * ∑ i : Fin k, ‖φn j (u i * x * star (u i)) - φn j x‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hk_real.le)
          _ ≤ (k : ℝ)⁻¹ * ∑ _i : Fin k, (eps j * ‖x‖) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
                hφ_unit j hx (u i) (hu_unit i).1 (hu_unit i).2) (inv_nonneg.mpr hk_real.le)
          _ = eps j * ‖x‖ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← mul_assoc, inv_mul_cancel₀ hk_real.ne', one_mul]
      calc ‖φn j x - (μ : ℂ)‖ = ‖(φn j x - φn j avg) + (φn j avg - (μ : ℂ))‖ := by ring_nf
        _ ≤ ‖φn j x - φn j avg‖ + ‖φn j avg - (μ : ℂ)‖ := norm_add_le _ _
        _ ≤ eps j * ‖x‖ + δ / 2 := add_le_add h2 h1.le
    calc ‖φn n x - φn m x‖ = ‖(φn n x - (μ : ℂ)) - (φn m x - (μ : ℂ))‖ := by ring_nf
      _ ≤ ‖φn n x - (μ : ℂ)‖ + ‖φn m x - (μ : ℂ)‖ := norm_sub_le _ _
      _ ≤ (eps n * ‖x‖ + δ / 2) + (eps m * ‖x‖ + δ / 2) := add_le_add (hclose n) (hclose m)
      _ = (eps n + eps m) * ‖x‖ + δ := by ring
  have hcauchy_all : ∀ (n m : ℕ) (a : M),
      ‖φn n a - φn m a‖ ≤ 4 * (eps n + eps m) * ‖a‖ := by
    intro n m a
    obtain ⟨a₁, a₂, a₃, a₄, ha₁, ha₂, ha₃, ha₄, hna₁, hna₂, hna₃, hna₄, ha_eq⟩ :=
      decompose_four_nonneg a
    have hdiff : φn n a - φn m a =
        (φn n a₁ - φn m a₁) - (φn n a₂ - φn m a₂) +
        Complex.I * ((φn n a₃ - φn m a₃) - (φn n a₄ - φn m a₄)) := by
      conv_lhs => rw [ha_eq]
      simp only [map_add, map_sub, map_smul, smul_eq_mul]; ring
    rw [hdiff]
    have h1 := (hcauchy_pos n m ha₁).trans (mul_le_mul_of_nonneg_left hna₁ (by positivity))
    have h2 := (hcauchy_pos n m ha₂).trans (mul_le_mul_of_nonneg_left hna₂ (by positivity))
    have h3 := (hcauchy_pos n m ha₃).trans (mul_le_mul_of_nonneg_left hna₃ (by positivity))
    have h4 := (hcauchy_pos n m ha₄).trans (mul_le_mul_of_nonneg_left hna₄ (by positivity))
    calc ‖(φn n a₁ - φn m a₁) - (φn n a₂ - φn m a₂) +
            Complex.I * ((φn n a₃ - φn m a₃) - (φn n a₄ - φn m a₄))‖
        ≤ ‖(φn n a₁ - φn m a₁) - (φn n a₂ - φn m a₂)‖ +
          ‖Complex.I * ((φn n a₃ - φn m a₃) - (φn n a₄ - φn m a₄))‖ := norm_add_le _ _
      _ ≤ (‖φn n a₁ - φn m a₁‖ + ‖φn n a₂ - φn m a₂‖) +
          (‖φn n a₃ - φn m a₃‖ + ‖φn n a₄ - φn m a₄‖) := by
          rw [norm_mul, Complex.norm_I, one_mul]
          exact add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
      _ ≤ 4 * (eps n + eps m) * ‖a‖ := by linarith
  -- Construct operator-norm limit `τ : M →L[ℂ] ℂ`
  let φCLM : ℕ → M →L[ℂ] ℂ := fun n ↦ (posCLM (φn n)).toContinuousLinearMap
  have hcauchy_clm : CauchySeq φCLM := by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_gt (8 / δ)
    refine ⟨N, fun n hn m hm ↦ ?_⟩
    rw [dist_eq_norm]
    have hbound : ‖φCLM n - φCLM m‖ ≤ 4 * (eps n + eps m) :=
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a ↦ hcauchy_all n m a
    have hlt : 4 * (eps n + eps m) < δ := by
      have hn' : (N : ℝ) < (n + 1 : ℝ) := by exact_mod_cast (Nat.lt_succ_of_le hn)
      have hm' : (N : ℝ) < (m + 1 : ℝ) := by exact_mod_cast (Nat.lt_succ_of_le hm)
      have h1 : eps n < δ / 8 := by
        dsimp [eps]; rw [inv_lt_comm₀ (by positivity) (by positivity), inv_div]
        exact hN.trans hn'
      have h2 : eps m < δ / 8 := by
        dsimp [eps]; rw [inv_lt_comm₀ (by positivity) (by positivity), inv_div]
        exact hN.trans hm'
      linarith
    exact hbound.trans_lt hlt
  obtain ⟨τCLM, hτ_tend⟩ := cauchySeq_tendsto_of_complete hcauchy_clm
  have hτ_pt : ∀ a : M, Tendsto (fun n ↦ φn n a) atTop (𝓝 (τCLM a)) := fun a ↦
    ((ContinuousLinearMap.apply ℂ ℂ a).continuous.tendsto _).comp hτ_tend
  have hτ_nonneg : ∀ a : M, 0 ≤ a → 0 ≤ τCLM a := fun a ha ↦ by
    have hre : Tendsto (fun n ↦ (φn n a).re) atTop (𝓝 (τCLM a).re) :=
      (Complex.continuous_re.tendsto _).comp (hτ_pt a)
    have him : Tendsto (fun n ↦ (φn n a).im) atTop (𝓝 (τCLM a).im) :=
      (Complex.continuous_im.tendsto _).comp (hτ_pt a)
    refine Complex.nonneg_iff.mpr ⟨?_, ?_⟩
    · exact ge_of_tendsto' hre fun n ↦ (Complex.nonneg_iff.mp (map_nonneg (φn n) ha)).1
    · have h0 : (fun n ↦ (φn n a).im) = fun _ ↦ 0 := by
        ext n; exact (Complex.nonneg_iff.mp (map_nonneg (φn n) ha)).2.symm
      rw [h0] at him
      exact tendsto_nhds_unique tendsto_const_nhds him
  let τ : M →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ τCLM.toLinearMap hτ_nonneg
  have hτ1 : τ 1 = 1 := by
    have h1 := hτ_pt 1
    simp_rw [hφn1] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hτ_star_mul : ∀ y : M, τ (star y * y) = τ (y * star y) := fun y ↦ by
    have hnn1 := hτ_nonneg (star y * y) (star_mul_self_nonneg y)
    have hnn2 := hτ_nonneg (y * star y) (mul_star_self_nonneg y)
    have hre1 : Tendsto (fun n ↦ (φn n (star y * y)).re) atTop (𝓝 (τ (star y * y)).re) :=
      (Complex.continuous_re.tendsto _).comp (hτ_pt (star y * y))
    have hre2 : Tendsto (fun n ↦ (φn n (y * star y)).re) atTop (𝓝 (τ (y * star y)).re) :=
      (Complex.continuous_re.tendsto _).comp (hτ_pt (y * star y))
    have heps0 : Tendsto (fun n ↦ (1 + eps n) : ℕ → ℝ) atTop (𝓝 1) := by
      have h0 : Tendsto eps atTop (𝓝 0) := by
        have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        simpa only [eps, one_div] using h
      simpa using tendsto_const_nhds.add h0
    have hle1 : (τ (y * star y)).re ≤ (τ (star y * y)).re :=
      le_of_tendsto_of_tendsto hre2 (by simpa using heps0.mul hre1)
        (Eventually.of_forall fun n ↦ (hφn_tr n y).1)
    have hle2 : (τ (star y * y)).re ≤ (τ (y * star y)).re :=
      le_of_tendsto_of_tendsto hre1 (by simpa using heps0.mul hre2)
        (Eventually.of_forall fun n ↦ (hφn_tr n y).2)
    exact Complex.ext (le_antisymm hle2 hle1)
      ((Complex.nonneg_iff.mp hnn1).2.symm.trans (Complex.nonneg_iff.mp hnn2).2)
  have hτ_tr : τ.IsTracialState := isTracialState_of_star_mul_eq τ hτ1 hτ_star_mul
  have hτ_proj : ∀ p : M, IsStarProjection p → τ p = ((D p).toReal : ℂ) :=
    tracialState_eq_dimension_on_proj hT hτ_tr
  have hτ_faith : τ.IsFaithful := isFaithful_of_eq_dimension hT hτ_proj
  have happrox_vec : ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (η : Fin N → H),
      ∀ x : M, ‖τ x - ∑ j : Fin N, ⟪η j, (x : H →L[ℂ] H) (η j)⟫_ℂ‖ ≤ ε * ‖x‖ := by
    intro ε hε
    obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp hτ_tend ε hε
    refine ⟨Nn n, ηn n, fun x ↦ ?_⟩
    have hdist : ‖φCLM n - τCLM‖ < ε := by
      rw [← dist_eq_norm]; exact hn n le_rfl
    have h1 : τ x - ∑ j : Fin (Nn n), ⟪ηn n j, (x : H →L[ℂ] H) (ηn n j)⟫_ℂ =
        (τCLM - φCLM n) x := by
      change τCLM x - ∑ j, _ = τCLM x - φn n x
      rw [hφn_eq n x]
    rw [h1]
    calc ‖(τCLM - φCLM n) x‖ ≤ ‖τCLM - φCLM n‖ * ‖x‖ := (τCLM - φCLM n).le_opNorm x
      _ = ‖φCLM n - τCLM‖ * ‖x‖ := by rw [norm_sub_rev]
      _ ≤ ε * ‖x‖ := mul_le_mul_of_nonneg_right hdist.le (norm_nonneg x)
  exact ⟨τ, hτ_tr, hτ_faith, hτ_proj, happrox_vec⟩

/-- **Uniqueness of tracial states on a Type $\mathrm{II}_1$ factor**: any two tracial states
$\tau_1, \tau_2 : M \to_{\mathrm{p}} \mathbb{C}$ on a concrete Type $\mathrm{II}_1$ factor
coincide. -/
theorem eq_of_isTracialState_of_isTypeII1Factor {D : M → ℝ≥0∞}
    (hT : StarProjection.IsTypeII1Factor M D) {τ₁ τ₂ : M →ₚ[ℂ] ℂ}
    (h₁ : τ₁.IsTracialState) (h₂ : τ₂.IsTracialState) : τ₁ = τ₂ := by
  have hpos_eq : ∀ {x : M}, 0 ≤ x → τ₁ x = τ₂ x := by
    intro x hx
    apply eq_of_forall_dist_le
    intro ε hε
    obtain ⟨m, hm_pos, u, μ, _, hu_unit, havg⟩ :=
      exists_dixmier_unitary_average hT hx (half_pos hε)
    set avg : M := (((m : ℝ)⁻¹ : ℂ) • ∑ i : Fin m, u i * x * star (u i))
    have hinv : ∀ (τ : M →ₚ[ℂ] ℂ), τ.IsTracialState → τ avg = τ x := fun τ hτ ↦ by
      have hm_c : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      dsimp [avg]
      rw [map_smul, map_sum, smul_eq_mul]
      have hterm : ∀ i : Fin m, τ (u i * x * star (u i)) = τ x := fun i ↦ by
        rw [hτ.map_mul_comm (u i * x), ← mul_assoc, (hu_unit i).1, one_mul]
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ hm_c, one_mul]
    have hclose : ∀ (τ : M →ₚ[ℂ] ℂ), τ.IsTracialState → ‖τ x - (μ : ℂ)‖ < ε / 2 := fun τ hτ ↦ by
      rw [← hinv τ hτ]
      have heq : τ avg - (μ : ℂ) = τ (avg - (μ : ℂ) • (1 : M)) := by
        rw [map_sub, map_smul τ (μ : ℂ) (1 : M), hτ.map_one, smul_eq_mul, mul_one]
      rw [heq]
      exact (norm_apply_le_of_state τ hτ.map_one _).trans_lt havg
    rw [dist_eq_norm]
    calc ‖τ₁ x - τ₂ x‖ = ‖(τ₁ x - (μ : ℂ)) - (τ₂ x - (μ : ℂ))‖ := by ring_nf
      _ ≤ ‖τ₁ x - (μ : ℂ)‖ + ‖τ₂ x - (μ : ℂ)‖ := norm_sub_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add (hclose τ₁ h₁).le (hclose τ₂ h₂).le
      _ = ε := add_halves ε
  ext a
  obtain ⟨a₁, a₂, a₃, a₄, ha₁, ha₂, ha₃, ha₄, _, _, _, _, ha_eq⟩ := decompose_four_nonneg a
  rw [ha_eq]
  simp only [map_add, map_sub, map_smul, hpos_eq ha₁, hpos_eq ha₂, hpos_eq ha₃, hpos_eq ha₄]

/-- If $\tau : M \to_{\mathrm{p}} \mathbb{C}$ is uniformly approximable in operator norm by finite
sums of vector states, then $\tau$ is WOT-continuous on every norm-bounded ball of $M$. -/
theorem continuous_wot_of_approx_vector_state (τ : M →ₚ[ℂ] ℂ)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (η : Fin N → H),
      ∀ x : M, ‖τ x - ∑ j : Fin N, ⟪η j, (x : H →L[ℂ] H) (η j)⟫_ℂ‖ ≤ ε * ‖x‖)
    (R : ℝ) :
    Continuous (fun T : {T : H →WOT[ℂ] H //
        ContinuousLinearMapWOT.toCLM T ∈ M ∧ ‖ContinuousLinearMapWOT.toCLM T‖ ≤ R} ↦
      τ ⟨ContinuousLinearMapWOT.toCLM T.val, T.property.1⟩) := by
  let S := {T : H →WOT[ℂ] H //
    ContinuousLinearMapWOT.toCLM T ∈ M ∧ ‖ContinuousLinearMapWOT.toCLM T‖ ≤ R}
  let f : S → ℂ := fun T ↦ τ ⟨ContinuousLinearMapWOT.toCLM T.val, T.property.1⟩
  have hR_pos : 0 < max R 0 + 1 := by positivity
  rw [continuous_iff_continuousAt]
  intro T₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, η, hη⟩ := happrox (ε / (3 * (max R 0 + 1))) (div_pos hε (by positivity))
  let g : S → ℂ := fun T ↦ ∑ j : Fin N, ⟪η j, T.val (η j)⟫_ℂ
  have hg_cont : Continuous g := by
    have h0 : Continuous (fun T : H →WOT[ℂ] H ↦ ∑ j : Fin N, ⟪η j, T (η j)⟫_ℂ) := by fun_prop
    exact h0.comp continuous_subtypeVal
  have hgf : ∀ T : S, ‖f T - g T‖ ≤ ε / 3 := fun T ↦ by
    have hnormA : ‖(⟨ContinuousLinearMapWOT.toCLM T.val, T.property.1⟩ : M)‖ ≤ max R 0 + 1 :=
      T.property.2.trans ((le_max_left R 0).trans (by linarith))
    calc ‖f T - g T‖
        ≤ (ε / (3 * (max R 0 + 1))) *
            ‖(⟨ContinuousLinearMapWOT.toCLM T.val, T.property.1⟩ : M)‖ :=
          hη ⟨ContinuousLinearMapWOT.toCLM T.val, T.property.1⟩
      _ ≤ (ε / (3 * (max R 0 + 1))) * (max R 0 + 1) :=
          mul_le_mul_of_nonneg_left hnormA (by positivity)
      _ = ε / 3 := by field_simp
  have hnbhd : ∀ᶠ T in 𝓝 T₀, dist (g T) (g T₀) < ε / 3 :=
    Metric.tendsto_nhds.mp hg_cont.continuousAt (ε / 3) (by positivity)
  filter_upwards [hnbhd] with T hTclose
  change dist (g T) (g T₀) < ε / 3 at hTclose
  rw [dist_eq_norm] at hTclose ⊢
  calc ‖f T - f T₀‖ = ‖(f T - g T) + (g T - g T₀) - (f T₀ - g T₀)‖ := by ring_nf
    _ ≤ ‖(f T - g T) + (g T - g T₀)‖ + ‖f T₀ - g T₀‖ := norm_sub_le _ _
    _ ≤ (‖f T - g T‖ + ‖g T - g T₀‖) + ‖f T₀ - g T₀‖ := by gcongr; exact norm_add_le _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith [hgf T, hgf T₀]
    _ = ε := by ring

end TypeII1Trace

end VonNeumannAlgebra
