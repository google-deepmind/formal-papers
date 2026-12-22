module

public import PaperLib.Analysis.OperatorAlgebraClassification.TorusMatrixStab
public import PaperLib.Analysis.OperatorAlgebraClassification.CompactStabilization
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import PaperLib.Analysis.OperatorAlgebraClassification.CompactStability
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Compact Stabilization and Isometry Conjugation Invariance in $K$-Theory

Establishes compact stabilization (`nk0_compactTopLeft_bijective`, `nk1_compactTopLeft_bijective`)
for $\mathcal{K}_\pi(A) \subseteq \mathcal{B}(\ell^2(\mathbb{N}, H))$ (factored onto
`CompactStabilization A` and `CompactStability`) and isometry conjugation invariance
(`nk0_map_eq_id_of_isometry_ad`, `nk1_map_eq_id_of_isometry_ad`) for nonunital $C^*$-algebra
$K$-theory (`NK0`, `NK1`).

## Main declarations

- `CStarAlgebra.HilbertSeq`, `CStarAlgebra.coordIncl`, `CStarAlgebra.coordEval`,
  `CStarAlgebra.hilbertShift`: Hilbert direct sum $\ell^2(\mathbb{N}, H)$, coordinate maps, and
  unilateral shift.
- `CStarAlgebra.compactEmbed`, `CStarAlgebra.nonUnitalMatrixPad`,
  `CStarAlgebra.compactSubalgebra`, `CStarAlgebra.CompactStabAlg`, `CStarAlgebra.compactTopLeft`:
  compact stabilization $\mathcal{K}_\pi(A)$ and top-left embedding.
- `CStarAlgebra.compactStabilizationFinMat`, `CStarAlgebra.compactOfStabilization`,
  `CStarAlgebra.compactToStabilization`: canonical $*$-isomorphism between
  `CompactStabilization A` and `CompactStabAlg π`.
- `CStarAlgebra.nk0_compactTopLeft_bijective`, `CStarAlgebra.nk1_compactTopLeft_bijective`:
  compact stabilization invariance on `NK0` and `NK1`.
- `CStarAlgebra.nk0_map_eq_id_of_isometry_ad`, `CStarAlgebra.nk1_map_eq_id_of_isometry_ad`,
  `CStarAlgebra.compactShiftAd`, `CStarAlgebra.nk0_compactShiftAd_eq_id`,
  `CStarAlgebra.nk1_compactShiftAd_eq_id`: isometry conjugation invariance on `NK0` and `NK1`.
-/

public section

open scoped CStarAlgebra ComplexOrder Topology InnerProductSpace

namespace CStarAlgebra

/-! ### Section 1: Compact Stabilization on $\ell^2(\mathbb{N}, H)$ -/

section CompactStabAlg

private lemma clm_comp_sum {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {ι : Type*} (s : Finset ι) (T : F →L[ℂ] G) (f : ι → (E →L[ℂ] F)) :
    T.comp (∑ i ∈ s, f i) = ∑ i ∈ s, T.comp (f i) := by
  ext x; simp

private lemma clm_sum_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {ι : Type*} (s : Finset ι) (f : ι → (F →L[ℂ] G)) (T : E →L[ℂ] F) :
    (∑ i ∈ s, f i).comp T = ∑ i ∈ s, (f i).comp T := by
  ext x; simp

/-- The Hilbert direct sum $\ell^2(\mathbb{N}, H)$. -/
@[nolint unusedArguments]
abbrev HilbertSeq (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] : Type _ :=
  lp (fun _ : ℕ ↦ H) 2

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Coordinate inclusion $V_i : H \to \ell^2(\mathbb{N}, H)$ into the $i$-th summand. -/
@[expose] noncomputable def coordIncl (i : ℕ) : H →L[ℂ] HilbertSeq H :=
  lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ H) 2 i

/-- Coordinate projection $V_i^* : \ell^2(\mathbb{N}, H) \to H$ onto the $i$-th summand. -/
@[expose] noncomputable def coordEval (i : ℕ) : HilbertSeq H →L[ℂ] H :=
  lp.evalCLM ℂ (fun _ : ℕ ↦ H) 2 i

/-- Evaluation formula for the coordinate inclusion `coordIncl`. -/
@[simp] lemma coordIncl_apply (i : ℕ) (x : H) : coordIncl H i x = lp.single 2 i x := rfl

/-- Evaluation formula for the coordinate projection `coordEval`. -/
@[simp] lemma coordEval_apply (i : ℕ) (f : HilbertSeq H) : coordEval H i f = f i := rfl

/-- Orthogonality relation $V_i^* V_j = \delta_{ij} \mathrm{id}_H$. -/
lemma coordEval_comp_coordIncl (i j : ℕ) :
    (coordEval H i).comp (coordIncl H j) =
      if i = j then ContinuousLinearMap.id ℂ H else 0 := by
  ext x
  by_cases h : i = j
  · subst h; simp [lp.single_apply]
  · simp [h, lp.single_apply]

/-- Matrix-unit multiplication $(V_i T V_j^*)(V_k S V_l^*) = \delta_{jk} V_i (T S) V_l^*$. -/
lemma coordIncl_comp_coordEval_mul (i j k l : ℕ) (T S : H →L[ℂ] H) :
    ((coordIncl H i).comp (T.comp (coordEval H j))) *
      ((coordIncl H k).comp (S.comp (coordEval H l))) =
      if j = k then (coordIncl H i).comp ((T * S).comp (coordEval H l)) else 0 := by
  change ((coordIncl H i).comp (T.comp (coordEval H j))).comp
      ((coordIncl H k).comp (S.comp (coordEval H l))) = _
  rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc (coordEval H j), coordEval_comp_coordIncl]
  by_cases hjk : j = k
  · subst hjk; simp [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.mul_def]
  · simp [hjk]

/-- Right-shifting an $\ell^2(\mathbb{N}, H)$ sequence preserves $\ell^2$-summability. -/
lemma memℓp_hilbertShift (f : HilbertSeq H) :
    Memℓp (fun n ↦ match n with | 0 => (0 : H) | k + 1 => f k) 2 := by
  have hpos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  rw [memℓp_gen_iff hpos]
  have hf := (lp.memℓp f).summable hpos
  rw [← summable_nat_add_iff 1]
  simpa using hf

/-- Underlying right-shift map on $\ell^2(\mathbb{N}, H)$. -/
@[expose] noncomputable def hilbertShiftFun (f : HilbertSeq H) : HilbertSeq H :=
  ⟨fun n ↦ match n with | 0 => 0 | k + 1 => f k, memℓp_hilbertShift H f⟩

/-- The underlying right shift `hilbertShiftFun` is isometric. -/
lemma norm_hilbertShiftFun (f : HilbertSeq H) : ‖hilbertShiftFun H f‖ = ‖f‖ := by
  have hpos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  refine Real.rpow_left_injOn hpos.ne' (norm_nonneg _) (norm_nonneg _) ?_
  have h1 := lp.hasSum_norm hpos f
  have h2 := lp.hasSum_norm hpos (hilbertShiftFun H f)
  have h3 : HasSum (fun n : ℕ ↦ ‖hilbertShiftFun H f n‖ ^ (2 : ENNReal).toReal)
      (‖f‖ ^ (2 : ENNReal).toReal) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [hilbertShiftFun, Real.zero_rpow hpos.ne'] using h1
  exact h2.unique h3

/-- Unilateral right shift $S \in \mathcal{B}(\ell^2(\mathbb{N}, H))$, sending
$(x_0, x_1, \dots) \mapsto (0, x_0, x_1, \dots)$. -/
@[expose] noncomputable def hilbertShift : HilbertSeq H →L[ℂ] HilbertSeq H :=
  LinearIsometry.toContinuousLinearMap
    { toFun := hilbertShiftFun H
      map_add' := fun f g ↦ by
        ext n; rw [FunLike.coe_add, Pi.add_apply]
        cases n <;> simp [hilbertShiftFun]
      map_smul' := fun c f ↦ by
        ext n; rw [FunLike.coe_smul, Pi.smul_apply]
        cases n <;> simp [hilbertShiftFun]
      norm_map' := norm_hilbertShiftFun H }

/-- The zeroth coordinate of `hilbertShift H f` vanishes. -/
@[simp] lemma hilbertShift_apply_zero (f : HilbertSeq H) : hilbertShift H f 0 = 0 := rfl

/-- The $(k+1)$-st coordinate of `hilbertShift H f` equals $f(k)$. -/
@[simp] lemma hilbertShift_apply_succ (f : HilbertSeq H) (k : ℕ) :
    hilbertShift H f (k + 1) = f k := rfl

/-- The unilateral shift satisfies $S V_i = V_{i+1}$. -/
lemma hilbertShift_comp_coordIncl (i : ℕ) :
    (hilbertShift H).comp (coordIncl H i) = coordIncl H (i + 1) := by
  ext x n
  cases n with
  | zero => simp [lp.single_apply]
  | succ m =>
    simp only [ContinuousLinearMap.comp_apply, coordIncl_apply, hilbertShift_apply_succ,
      lp.single_apply]
    by_cases h : m = i
    · subst h; simp
    · simp [h]

variable [CompleteSpace H]

/-- The adjoint of `coordIncl H i` is `coordEval H i`. -/
lemma adjoint_coordIncl (i : ℕ) : (coordIncl H i).adjoint = coordEval H i := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro f x
  simp [coordEval_apply, coordIncl_apply, lp.inner_single_right]

/-- The adjoint of `coordEval H i` is `coordIncl H i`. -/
lemma adjoint_coordEval (i : ℕ) : (coordEval H i).adjoint = coordIncl H i := by
  rw [← adjoint_coordIncl, ContinuousLinearMap.adjoint_adjoint]

/-- Adjoint formula $(V_i T V_j^*)^* = V_j T^* V_i^*$. -/
lemma star_coordIncl_comp_coordEval (i j : ℕ) (T : H →L[ℂ] H) :
    star ((coordIncl H i).comp (T.comp (coordEval H j))) =
      (coordIncl H j).comp ((star T).comp (coordEval H i)) := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    adjoint_coordIncl, adjoint_coordEval, ContinuousLinearMap.comp_assoc]

/-- Coordinate formula for the adjoint shift: $(S^* f)(k) = f(k + 1)$. -/
lemma star_hilbertShift_apply (f : HilbertSeq H) (k : ℕ) :
    (star (hilbertShift H)) f k = f (k + 1) := by
  have h : ∀ x : H,
      ⟪x, (star (hilbertShift H)) f k⟫_ℂ = ⟪x, f (k + 1)⟫_ℂ := fun x ↦ by
    rw [← lp.inner_single_left k x ((star (hilbertShift H)) f),
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    have hshift : hilbertShift H (lp.single 2 k x) = lp.single 2 (k + 1) x := by
      ext n
      cases n with
      | zero => simp [lp.single_apply]
      | succ m =>
        simp only [hilbertShift_apply_succ, lp.single_apply]
        by_cases hmk : m = k
        · subst hmk; simp
        · simp [hmk]
    rw [hshift, lp.inner_single_left]
  exact ext_inner_left ℂ h

/-- The unilateral shift is an isometry: $S^* S = 1$. -/
lemma star_hilbertShift_mul_self : star (hilbertShift H) * hilbertShift H = 1 := by
  ext f k
  change (star (hilbertShift H)) (hilbertShift H f) k = f k
  rw [star_hilbertShift_apply, hilbertShift_apply_succ]

/-- Range projection formula $S S^* = 1 - V_0 V_0^*$ for the unilateral shift. -/
lemma hilbertShift_mul_star :
    hilbertShift H * star (hilbertShift H) =
      1 - (coordIncl H 0).comp (coordEval H 0) := by
  ext f n
  change hilbertShift H ((star (hilbertShift H)) f) n =
    f n - (lp.single 2 0 (f 0) : HilbertSeq H) n
  cases n with
  | zero => simp [lp.single_apply]
  | succ k => simp [star_hilbertShift_apply, lp.single_apply]

/-- The adjoint shift annihilates the zeroth summand: $S^* V_0 = 0$. -/
lemma star_hilbertShift_comp_coordIncl_zero :
    (star (hilbertShift H)).comp (coordIncl H 0) = 0 := by
  ext x n; simp [star_hilbertShift_apply, lp.single_apply]

/-- The adjoint shift satisfies $S^* V_{i+1} = V_i$. -/
lemma star_hilbertShift_comp_coordIncl_succ (i : ℕ) :
    (star (hilbertShift H)).comp (coordIncl H (i + 1)) = coordIncl H i := by
  ext x n
  simp only [ContinuousLinearMap.comp_apply, coordIncl_apply, star_hilbertShift_apply,
    lp.single_apply]
  by_cases h : n = i
  · subst h; simp
  · simp [h]

/-- Composition formula $V_i^* S^* = V_{i+1}^*$. -/
lemma coordEval_comp_star_hilbertShift (i : ℕ) :
    (coordEval H i).comp (star (hilbertShift H)) = coordEval H (i + 1) := by
  ext f; simp [star_hilbertShift_apply]

variable {H}

/-- Constructor for `NonUnitalMatrix N A` from a scalar-free unitized matrix. -/
@[expose] def nonUnitalMatrixMk (N : ℕ) (A : Type*) [NonUnitalCStarAlgebra A]
    (M : CStarMatrix (Fin N) (Fin N) (Unitization ℂ A))
    (hM : M ∈ nonUnitalMatrixSubalgebra N A) : NonUnitalMatrix N A :=
  ⟨M, hM⟩

/-- Value of `nonUnitalMatrixVal` on `nonUnitalMatrixMk`. -/
@[simp] lemma nonUnitalMatrixVal_mk {N : ℕ} {A : Type*} [NonUnitalCStarAlgebra A]
    (M : CStarMatrix (Fin N) (Fin N) (Unitization ℂ A))
    (hM : M ∈ nonUnitalMatrixSubalgebra N A) :
    nonUnitalMatrixVal N A (nonUnitalMatrixMk N A M hM) = M := rfl

private lemma nonUnitalMatrixVal_fst_eq_zero {A : Type*} [NonUnitalCStarAlgebra A]
    {N : ℕ} (M : NonUnitalMatrix N A) (i j : Fin N) :
    (nonUnitalMatrixVal N A M i j).fst = 0 :=
  (unitizationFstHom_apply A (nonUnitalMatrixVal N A M i j)).symm.trans (M.property i j)

private lemma nonUnitalMatrixVal_eq_inr_snd {A : Type*} [NonUnitalCStarAlgebra A]
    {N : ℕ} (M : NonUnitalMatrix N A) (i j : Fin N) :
    nonUnitalMatrixVal N A M i j = Unitization.inr (nonUnitalMatrixVal N A M i j).snd := by
  have h := Unitization.inl_fst_add_inr_snd_eq (nonUnitalMatrixVal N A M i j)
  rw [nonUnitalMatrixVal_fst_eq_zero M i j, Unitization.inl_zero, zero_add] at h
  exact h.symm

/-- Embedding $\mathrm{M}_N^{\mathrm{nu}}(A) \hookrightarrow \mathcal{B}(\ell^2(\mathbb{N}, H))$
induced by a faithful representation $\pi : A \to \mathcal{B}(H)$. -/
@[expose] noncomputable def compactEmbed {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (N : ℕ) :
    NonUnitalMatrix N A →⋆ₙₐ[ℂ] (HilbertSeq H →L[ℂ] HilbertSeq H) where
  toFun M := ∑ i : Fin N, ∑ j : Fin N,
    (coordIncl H i.val).comp ((π (nonUnitalMatrixVal N A M i j).snd).comp (coordEval H j.val))
  map_zero' := by
    simp only [map_zero, CStarMatrix.zero_apply, Unitization.snd_zero,
      ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, Finset.sum_const_zero]
  map_add' M₁ M₂ := by
    simp only [map_add, CStarMatrix.add_apply, Unitization.snd_add,
      ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, Finset.sum_add_distrib]
  map_smul' c M := by
    simp only [map_smul, CStarMatrix.smul_apply, Unitization.snd_smul,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, Finset.smul_sum]
    rfl
  map_mul' M₁ M₂ := by
    have hmul : ∀ i j : Fin N, (nonUnitalMatrixVal N A (M₁ * M₂) i j).snd =
        ∑ k : Fin N, (nonUnitalMatrixVal N A M₁ i k).snd *
          (nonUnitalMatrixVal N A M₂ k j).snd := fun i j ↦ by
      rw [map_mul, CStarMatrix.mul_apply]
      have hsum : ∑ k : Fin N, nonUnitalMatrixVal N A M₁ i k * nonUnitalMatrixVal N A M₂ k j =
          Unitization.inr (∑ k : Fin N, (nonUnitalMatrixVal N A M₁ i k).snd *
            (nonUnitalMatrixVal N A M₂ k j).snd) := by
        change _ = (Unitization.inrNonUnitalStarAlgHom ℂ A) _
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        conv_lhs =>
          rw [nonUnitalMatrixVal_eq_inr_snd M₁ i k, nonUnitalMatrixVal_eq_inr_snd M₂ k j]
        change (Unitization.inr _ : Unitization ℂ A) * Unitization.inr _ = Unitization.inr _
        rw [← Unitization.inr_mul]
      rw [hsum, Unitization.snd_inr]
    calc ∑ i : Fin N, ∑ j : Fin N, (coordIncl H i.val).comp
            ((π (nonUnitalMatrixVal N A (M₁ * M₂) i j).snd).comp (coordEval H j.val))
        = ∑ i : Fin N, ∑ k : Fin N, ∑ l : Fin N, ∑ j : Fin N,
            ((coordIncl H i.val).comp
              ((π (nonUnitalMatrixVal N A M₁ i k).snd).comp (coordEval H k.val))) *
            ((coordIncl H l.val).comp
              ((π (nonUnitalMatrixVal N A M₂ l j).snd).comp (coordEval H j.val))) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          calc ∑ j : Fin N, (coordIncl H i.val).comp
                  ((π (nonUnitalMatrixVal N A (M₁ * M₂) i j).snd).comp (coordEval H j.val))
              = ∑ j : Fin N, ∑ k : Fin N, (coordIncl H i.val).comp
                  ((π (nonUnitalMatrixVal N A M₁ i k).snd *
                    π (nonUnitalMatrixVal N A M₂ k j).snd).comp (coordEval H j.val)) := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [hmul i j, map_sum, clm_sum_comp, clm_comp_sum]
                refine Finset.sum_congr rfl fun k _ ↦ by rw [map_mul]
            _ = ∑ k : Fin N, ∑ j : Fin N, (coordIncl H i.val).comp
                  ((π (nonUnitalMatrixVal N A M₁ i k).snd *
                    π (nonUnitalMatrixVal N A M₂ k j).snd).comp (coordEval H j.val)) :=
                Finset.sum_comm
            _ = ∑ k : Fin N, ∑ l : Fin N, ∑ j : Fin N,
                  ((coordIncl H i.val).comp
                    ((π (nonUnitalMatrixVal N A M₁ i k).snd).comp (coordEval H k.val))) *
                  ((coordIncl H l.val).comp
                    ((π (nonUnitalMatrixVal N A M₂ l j).snd).comp (coordEval H j.val))) := by
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                symm
                rw [Finset.sum_eq_single k]
                · refine Finset.sum_congr rfl fun j _ ↦ ?_
                  simp only [coordIncl_comp_coordEval_mul, ↓reduceIte]
                · intro l _ hlk
                  refine Finset.sum_eq_zero fun j _ ↦ ?_
                  have hne : k.val ≠ l.val := fun h ↦ hlk (Fin.ext h.symm)
                  simp only [coordIncl_comp_coordEval_mul, hne, ↓reduceIte]
                · intro hk; exact absurd (Finset.mem_univ k) hk
      _ = (∑ i : Fin N, ∑ k : Fin N, (coordIncl H i.val).comp
              ((π (nonUnitalMatrixVal N A M₁ i k).snd).comp (coordEval H k.val))) *
            (∑ l : Fin N, ∑ j : Fin N, (coordIncl H l.val).comp
              ((π (nonUnitalMatrixVal N A M₂ l j).snd).comp (coordEval H j.val))) := by
          symm
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.mul_sum]
  map_star' M := by
    simp only [star_sum, star_coordIncl_comp_coordEval]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_star, CStarMatrix.star_apply, Unitization.snd_star, map_star]

/-- `compactEmbed π N` is injective whenever the representation `π` is injective. -/
lemma compactEmbed_injective {A : Type*} [NonUnitalCStarAlgebra A]
    {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) (N : ℕ) :
    Function.Injective (compactEmbed π N) := by
  intro M₁ M₂ h
  refine nonUnitalMatrixVal_injective N A (CStarMatrix.ext fun i j ↦ ?_)
  have heq : (coordEval H i.val).comp ((compactEmbed π N M₁).comp (coordIncl H j.val)) =
      (coordEval H i.val).comp ((compactEmbed π N M₂).comp (coordIncl H j.val)) := by rw [h]
  have hcomp : ∀ M : NonUnitalMatrix N A,
      (coordEval H i.val).comp ((compactEmbed π N M).comp (coordIncl H j.val)) =
        π (nonUnitalMatrixVal N A M i j).snd := by
    intro M
    change (coordEval H i.val).comp ((∑ k : Fin N, ∑ l : Fin N, (coordIncl H k.val).comp
      ((π (nonUnitalMatrixVal N A M k l).snd).comp (coordEval H l.val))).comp
          (coordIncl H j.val)) = _
    simp only [clm_sum_comp, clm_comp_sum, ContinuousLinearMap.comp_assoc]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · rw [← ContinuousLinearMap.comp_assoc (coordEval H i.val), coordEval_comp_coordIncl]
        simp only [↓reduceIte, ContinuousLinearMap.id_comp, coordEval_comp_coordIncl,
          ContinuousLinearMap.comp_id]
      · intro l _ hlj
        have hne : l.val ≠ j.val := fun he ↦ hlj (Fin.ext he)
        simp only [coordEval_comp_coordIncl, hne, ↓reduceIte, ContinuousLinearMap.comp_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro k _ hki
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      have hne : i.val ≠ k.val := fun he ↦ hki (Fin.ext he.symm)
      rw [← ContinuousLinearMap.comp_assoc (coordEval H i.val), coordEval_comp_coordIncl]
      simp only [hne, ↓reduceIte, ContinuousLinearMap.zero_comp]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hcomp M₁, hcomp M₂] at heq
  have hsnd := hπ heq
  exact Unitization.ext
    ((nonUnitalMatrixVal_fst_eq_zero M₁ i j).trans (nonUnitalMatrixVal_fst_eq_zero M₂ i j).symm)
    hsnd

/-- Zero-padding connecting homomorphism $\mathrm{M}_N^{\mathrm{nu}}(A) \to
\mathrm{M}_M^{\mathrm{nu}}(A)$ for $N \le M$, factored onto `padZeroHom`. -/
@[expose] noncomputable def nonUnitalMatrixPad {A : Type*} [NonUnitalCStarAlgebra A]
    {N M : ℕ} (h : N ≤ M) :
    NonUnitalMatrix N A →⋆ₙₐ[ℂ] NonUnitalMatrix M A :=
  (cstarMatrixToNonUnitalMatrix M A).comp
    ((padZeroHom h A).comp (nonUnitalMatrixToCStarMatrix N A))

/-- Entrywise evaluation formula for `nonUnitalMatrixPad`. -/
lemma nonUnitalMatrixPad_apply {A : Type*} [NonUnitalCStarAlgebra A] {N M : ℕ} (h : N ≤ M)
    (X : NonUnitalMatrix N A) (i j : Fin M) :
    nonUnitalMatrixVal M A (nonUnitalMatrixPad h X) i j =
      if hi : i.val < N then if hj : j.val < N then
        nonUnitalMatrixVal N A X ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0 := by
  change Unitization.inr (padZeroHom h A (nonUnitalMatrixToCStarMatrix N A X) i j) = _
  change Unitization.inr
      (if hi : i.val < N then if hj : j.val < N then
        (nonUnitalMatrixVal N A X ⟨i.val, hi⟩ ⟨j.val, hj⟩).snd else 0 else 0) = _
  split_ifs with hi hj
  · exact (nonUnitalMatrixVal_eq_inr_snd X ⟨i.val, hi⟩ ⟨j.val, hj⟩).symm
  · exact Unitization.inr_zero ℂ
  · exact Unitization.inr_zero ℂ

/-- `compactEmbed` is compatible with the zero-padding maps `nonUnitalMatrixPad`. -/
lemma compactEmbed_comp_pad {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) {N M : ℕ} (h : N ≤ M) :
    (compactEmbed π M).comp (nonUnitalMatrixPad h) = compactEmbed π N := by
  refine NonUnitalStarAlgHom.ext fun X ↦ ?_
  change ∑ i : Fin M, ∑ j : Fin M,
      (coordIncl H i.val).comp
        ((π (nonUnitalMatrixVal M A (nonUnitalMatrixPad h X) i j).snd).comp (coordEval H j.val)) =
    ∑ i : Fin N, ∑ j : Fin N,
      (coordIncl H i.val).comp ((π (nonUnitalMatrixVal N A X i j).snd).comp (coordEval H j.val))
  let rowN : Fin N → (HilbertSeq H →L[ℂ] HilbertSeq H) := fun i ↦
    ∑ j : Fin N, (coordIncl H i.val).comp
      ((π (nonUnitalMatrixVal N A X i j).snd).comp (coordEval H j.val))
  have hrow : ∀ i : Fin M,
      (∑ j : Fin M, (coordIncl H i.val).comp
          ((π (nonUnitalMatrixVal M A (nonUnitalMatrixPad h X) i j).snd).comp
            (coordEval H j.val))) =
        if hi : i.val < N then rowN ⟨i.val, hi⟩ else 0 := fun i ↦ by
    by_cases hi : i.val < N
    · simp only [hi, ↓reduceDIte]
      calc ∑ j : Fin M, (coordIncl H i.val).comp
              ((π (nonUnitalMatrixVal M A (nonUnitalMatrixPad h X) i j).snd).comp
                (coordEval H j.val))
          = ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.val < N), (coordIncl H i.val).comp
              ((π (nonUnitalMatrixVal M A (nonUnitalMatrixPad h X) i j).snd).comp
                (coordEval H j.val)) := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            simp only [nonUnitalMatrixPad_apply, hi, hj, ↓reduceDIte, Unitization.snd_zero,
              map_zero, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
        _ = rowN ⟨i.val, hi⟩ := by
            refine Finset.sum_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ heq ↦ Fin.ext (by simpa using congrArg Fin.val heq))
              (fun j _ ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt h⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
              (fun j hj ↦ by
                have hj' : j.val < N := (Finset.mem_filter.mp hj).2
                simp only [nonUnitalMatrixPad_apply, hi, hj', ↓reduceDIte])
    · simp only [hi, ↓reduceDIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp only [nonUnitalMatrixPad_apply, hi, ↓reduceDIte, Unitization.snd_zero, map_zero,
        ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
  trans ∑ i : Fin M, if hi : i.val < N then rowN ⟨i.val, hi⟩ else 0
  · exact Finset.sum_congr rfl fun i _ ↦ hrow i
  calc ∑ i : Fin M, (if hi : i.val < N then rowN ⟨i.val, hi⟩ else 0)
      = ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ i.val < N),
          (if hi : i.val < N then rowN ⟨i.val, hi⟩ else 0) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp [hi]
    _ = ∑ i : Fin N, rowN i := by
        refine Finset.sum_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ heq ↦ Fin.ext (by simpa using congrArg Fin.val heq))
          (fun i _ ↦ ⟨⟨i.val, lt_of_lt_of_le i.isLt h⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
          (fun i hi ↦ by
            have hi' : i.val < N := (Finset.mem_filter.mp hi).2
            simp [hi'])

/-- The closed compact-stabilization subalgebra
$\mathcal{K}_\pi(A) = \overline{\bigcup_{N \ge 1} \mathrm{M}_N^{\mathrm{nu}}(A)} \subseteq
\mathcal{B}(\ell^2(\mathbb{N}, H))$. -/
@[expose] noncomputable def compactSubalgebra {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    NonUnitalStarSubalgebra ℂ (HilbertSeq H →L[ℂ] HilbertSeq H) :=
  (⨆ n : ℕ, (compactEmbed π (n + 1)).range).topologicalClosure

/-- The compact-stabilization subalgebra `compactSubalgebra π` is closed. -/
instance isClosed_compactSubalgebra {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    IsClosed (compactSubalgebra π : Set (HilbertSeq H →L[ℂ] HilbertSeq H)) :=
  NonUnitalStarSubalgebra.isClosed_topologicalClosure _

/-- The compact stabilization $C^*$-algebra $\mathcal{K}_\pi(A)$. -/
@[expose] def CompactStabAlg {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) : Type _ :=
  compactSubalgebra π

/-- Nonunital $C^*$-algebra structure on `CompactStabAlg π`. -/
noncomputable instance instNonUnitalCStarAlgebraCompactStabilization
    {A : Type*} [NonUnitalCStarAlgebra A] (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    NonUnitalCStarAlgebra (CompactStabAlg π) :=
  inferInstanceAs <| NonUnitalCStarAlgebra (compactSubalgebra π)

/-- Spectral partial order on `CompactStabAlg π`. -/
noncomputable instance instPartialOrderCompactStabilization
    {A : Type*} [NonUnitalCStarAlgebra A] (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    PartialOrder (CompactStabAlg π) :=
  CStarAlgebra.spectralOrder _

/-- Spectral `StarOrderedRing` structure on `CompactStabAlg π`. -/
noncomputable instance instStarOrderedRingCompactStabilization
    {A : Type*} [NonUnitalCStarAlgebra A] (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    StarOrderedRing (CompactStabAlg π) :=
  CStarAlgebra.spectralOrderedRing _

/-- Subtype inclusion $\mathcal{K}_\pi(A) \hookrightarrow \mathcal{B}(\ell^2(\mathbb{N}, H))$. -/
@[expose] noncomputable def compactVal {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    CompactStabAlg π →⋆ₙₐ[ℂ] (HilbertSeq H →L[ℂ] HilbertSeq H) :=
  NonUnitalStarSubalgebraClass.subtype (compactSubalgebra π)

/-- Constructor for `CompactStabAlg π` from a member of `compactSubalgebra π`. -/
@[expose] def compactMk {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H))
    (T : HilbertSeq H →L[ℂ] HilbertSeq H) (hT : T ∈ compactSubalgebra π) :
    CompactStabAlg π :=
  ⟨T, hT⟩

/-- Value of `compactVal` on `compactMk`. -/
@[simp] lemma compactVal_mk {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H))
    (T : HilbertSeq H →L[ℂ] HilbertSeq H) (hT : T ∈ compactSubalgebra π) :
    compactVal π (compactMk π T hT) = T := rfl

/-- The subtype inclusion `compactVal π` is injective. -/
lemma compactVal_injective {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) : Function.Injective (compactVal π) :=
  Subtype.val_injective

/-- Stage-$N$ embedding $\mathrm{M}_{N+1}^{\mathrm{nu}}(A) \hookrightarrow \mathcal{K}_\pi(A)$. -/
@[expose] noncomputable def compactStage {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (n : ℕ) :
    NonUnitalMatrix (n + 1) A →⋆ₙₐ[ℂ] CompactStabAlg π where
  toFun M := compactMk π (compactEmbed π (n + 1) M)
    (NonUnitalStarSubalgebra.le_topologicalClosure _
      (le_iSup (fun k ↦ (compactEmbed π (k + 1)).range) n ⟨M, rfl⟩))
  map_zero' := compactVal_injective π (map_zero (compactEmbed π (n + 1)))
  map_add' x y := compactVal_injective π (map_add (compactEmbed π (n + 1)) x y)
  map_smul' c x := compactVal_injective π (map_smul (compactEmbed π (n + 1)) c x)
  map_mul' x y := compactVal_injective π (map_mul (compactEmbed π (n + 1)) x y)
  map_star' x := compactVal_injective π (map_star (compactEmbed π (n + 1)) x)

/-- Value of `compactVal` on `compactStage`. -/
lemma compactVal_compactStage {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (n : ℕ) (M : NonUnitalMatrix (n + 1) A) :
    compactVal π (compactStage π n M) = compactEmbed π (n + 1) M := rfl

/-- Top-left corner embedding $A \hookrightarrow \mathcal{K}_\pi(A)$, sending
$a \mapsto V_0 \pi(a) V_0^*$. -/
@[expose] noncomputable def compactTopLeft {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    A →⋆ₙₐ[ℂ] CompactStabAlg π :=
  (compactStage π 0).comp (nonUnitalMatrixTopLeft 1 A)

/-- Operator formula `compactVal π (compactTopLeft π a) = V_0 ∘ π(a) ∘ V_0^*`. -/
lemma compactVal_compactTopLeft {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (a : A) :
    compactVal π (compactTopLeft π a) = (coordIncl H 0).comp ((π a).comp (coordEval H 0)) := by
  change ∑ i : Fin 1, ∑ j : Fin 1, (coordIncl H i.val).comp
      ((π (nonUnitalMatrixVal 1 A (nonUnitalMatrixTopLeft 1 A a) i j).snd).comp
        (coordEval H j.val)) = _
  rw [Fin.sum_univ_one, Fin.sum_univ_one]
  change (coordIncl H 0).comp
      ((π (if (0 : Fin 1) = 0 ∧ (0 : Fin 1) = 0 then
        (Unitization.inr a : Unitization ℂ A) else 0).snd).comp (coordEval H 0)) = _
  simp

private lemma compactSubalgebra_carrier_eq {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    (compactSubalgebra π : Set (HilbertSeq H →L[ℂ] HilbertSeq H)) =
      closure (⋃ k : ℕ, ((compactEmbed π (k + 1)).range :
        Set (HilbertSeq H →L[ℂ] HilbertSeq H))) := by
  have hmono : Monotone (fun k : ℕ ↦ (compactEmbed π (k + 1)).range) := by
    intro k m hkm x ⟨M, hM⟩
    exact ⟨nonUnitalMatrixPad (Nat.add_le_add_right hkm 1) M, by
      rw [← hM]
      exact DFunLike.congr_fun
        (compactEmbed_comp_pad π (Nat.add_le_add_right hkm 1)) M⟩
  have hdir : Directed (· ≤ ·) (fun k : ℕ ↦ (compactEmbed π (k + 1)).range) :=
    hmono.directed_le
  have hcar : ((⨆ k : ℕ, (compactEmbed π (k + 1)).range :
        NonUnitalStarSubalgebra ℂ (HilbertSeq H →L[ℂ] HilbertSeq H)) :
        Set (HilbertSeq H →L[ℂ] HilbertSeq H)) =
      ⋃ k : ℕ, ((compactEmbed π (k + 1)).range :
        Set (HilbertSeq H →L[ℂ] HilbertSeq H)) := by
    refine le_antisymm ?_ (Set.iUnion_subset fun k ↦
      le_iSup (fun n ↦ (compactEmbed π (n + 1)).range) k)
    let U : NonUnitalStarSubalgebra ℂ (HilbertSeq H →L[ℂ] HilbertSeq H) :=
      { carrier := ⋃ k : ℕ, ((compactEmbed π (k + 1)).range :
          Set (HilbertSeq H →L[ℂ] HilbertSeq H))
        add_mem' := fun {x y} hx hy ↦ by
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
          obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
          obtain ⟨m, him, hjm⟩ := hdir i j
          exact Set.mem_iUnion.mpr ⟨m, add_mem (him hi) (hjm hj)⟩
        zero_mem' := Set.mem_iUnion.mpr ⟨0, zero_mem _⟩
        mul_mem' := fun {x y} hx hy ↦ by
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
          obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
          obtain ⟨m, him, hjm⟩ := hdir i j
          exact Set.mem_iUnion.mpr ⟨m, mul_mem (him hi) (hjm hj)⟩
        smul_mem' := fun c {x} hx ↦ by
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
          exact Set.mem_iUnion.mpr ⟨i, SMulMemClass.smul_mem c hi⟩
        star_mem' := fun {x} hx ↦ by
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
          exact Set.mem_iUnion.mpr ⟨i, star_mem hi⟩ }
    exact (iSup_le fun k ↦ show (compactEmbed π (k + 1)).range ≤ U from
      fun _ hx ↦ Set.mem_iUnion.mpr ⟨k, hx⟩)
  change closure (((⨆ k : ℕ, (compactEmbed π (k + 1)).range :
      NonUnitalStarSubalgebra ℂ (HilbertSeq H →L[ℂ] HilbertSeq H)) :
      NonUnitalStarSubalgebra ℂ (HilbertSeq H →L[ℂ] HilbertSeq H)) :
      Set (HilbertSeq H →L[ℂ] HilbertSeq H)) = _
  rw [hcar]

private lemma compactStage_toMatrix_eq {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) {X : FinMat A} {m n : ℕ}
    (hm : X.bound ≤ m) (hmn : m ≤ n) :
    compactStage π n (cstarMatrixToNonUnitalMatrix (n + 1) A (X.toMatrix (n + 1))) =
      compactStage π m (cstarMatrixToNonUnitalMatrix (m + 1) A (X.toMatrix (m + 1))) := by
  have hm' : X.bound ≤ m + 1 := hm.trans (Nat.le_succ m)
  have hmn' : m + 1 ≤ n + 1 := Nat.add_le_add_right hmn 1
  have hpad : cstarMatrixToNonUnitalMatrix (n + 1) A (X.toMatrix (n + 1)) =
      nonUnitalMatrixPad hmn' (cstarMatrixToNonUnitalMatrix (m + 1) A (X.toMatrix (m + 1))) := by
    rw [FinMat.toMatrix_eq_padZero hm' hmn']
    have hid := DFunLike.congr_fun
      (nonUnitalMatrixToCStarMatrix_comp_cstarMatrixToNonUnitalMatrix (m + 1) A)
      (X.toMatrix (m + 1))
    change (nonUnitalMatrixToCStarMatrix (m + 1) A)
        ((cstarMatrixToNonUnitalMatrix (m + 1) A) (X.toMatrix (m + 1))) = X.toMatrix (m + 1) at hid
    change (cstarMatrixToNonUnitalMatrix (n + 1) A) (padZeroHom hmn' A (X.toMatrix (m + 1))) =
      (cstarMatrixToNonUnitalMatrix (n + 1) A)
        (padZeroHom hmn' A ((nonUnitalMatrixToCStarMatrix (m + 1) A)
          ((cstarMatrixToNonUnitalMatrix (m + 1) A) (X.toMatrix (m + 1)))))
    rw [hid]
  refine compactVal_injective π ?_
  rw [compactVal_compactStage, compactVal_compactStage, hpad]
  exact DFunLike.congr_fun (compactEmbed_comp_pad π hmn') _

/-- Dense $*$-homomorphism `FinMat A →⋆ₙₐ[ℂ] CompactStabAlg π` for finitely supported
matrices on $\ell^2(\mathbb{N}, H)$. -/
@[expose] noncomputable def compactStabilizationFinMat {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    FinMat A →⋆ₙₐ[ℂ] CompactStabAlg π where
  toFun X :=
    compactStage π X.bound
      (cstarMatrixToNonUnitalMatrix (X.bound + 1) A (X.toMatrix (X.bound + 1)))
  map_zero' := by
    change compactStage π (0 : FinMat A).bound
      (cstarMatrixToNonUnitalMatrix _ A ((0 : FinMat A).toMatrix _)) = 0
    rw [FinMat.toMatrix_zero, map_zero, map_zero]
  map_add' X Y := by
    let N := max X.bound Y.bound
    have hXY : (X + Y).bound ≤ N := FinMat.bound_add_le X Y
    rw [← compactStage_toMatrix_eq π (X := X + Y) le_rfl hXY,
      ← compactStage_toMatrix_eq π (X := X) le_rfl (le_max_left X.bound Y.bound),
      ← compactStage_toMatrix_eq π (X := Y) le_rfl (le_max_right X.bound Y.bound),
      FinMat.toMatrix_add, map_add, map_add]
  map_smul' c X := by
    have hcX : (c • X).bound ≤ X.bound := FinMat.bound_smul_le c X
    rw [← compactStage_toMatrix_eq π (X := c • X) le_rfl hcX,
      FinMat.toMatrix_smul, map_smul, map_smul]
    rfl
  map_mul' X Y := by
    let N := max X.bound Y.bound
    have hX : X.bound ≤ N := le_max_left X.bound Y.bound
    have hY : Y.bound ≤ N := le_max_right X.bound Y.bound
    have hXY : (X * Y).bound ≤ N := FinMat.bound_mul_le X Y
    rw [← compactStage_toMatrix_eq π (X := X * Y) le_rfl hXY,
      ← compactStage_toMatrix_eq π (X := X) le_rfl hX,
      ← compactStage_toMatrix_eq π (X := Y) le_rfl hY,
      FinMat.toMatrix_mul (hX.trans (Nat.le_succ N)) (hY.trans (Nat.le_succ N)),
      map_mul, map_mul]
  map_star' X := by
    have hX : (star X).bound ≤ X.bound := FinMat.bound_star X
    rw [← compactStage_toMatrix_eq π (X := star X) le_rfl hX, FinMat.toMatrix_star, map_star,
      map_star]

/-- Canonical $*$-homomorphism `CompactStabilization A →⋆ₙₐ[ℂ] CompactStabAlg π`
induced by a representation $\pi : A \to \mathcal{B}(H)$. -/
@[expose] noncomputable def compactOfStabilization {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    CompactStabilization A →⋆ₙₐ[ℂ] CompactStabAlg π :=
  CompactStabilization.lift (compactStabilizationFinMat π)

/-- Compatibility of `compactOfStabilization π` with the finite-matrix corner embedding
`CompactStabilization.cornerMat A (n + 1)`. -/
lemma compactOfStabilization_comp_cornerMat {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (n : ℕ) :
    (compactOfStabilization π).comp (CompactStabilization.cornerMat A (n + 1)) =
      (compactStage π n).comp (cstarMatrixToNonUnitalMatrix (n + 1) A) := by
  refine NonUnitalStarAlgHom.ext fun M ↦ ?_
  change compactOfStabilization π
      (CompactStabilization.ofFinMat A (FinMat.ofMatrix (n + 1) M)) =
    compactStage π n (cstarMatrixToNonUnitalMatrix (n + 1) A M)
  rw [compactOfStabilization, CompactStabilization.lift_ofFinMat, compactStabilizationFinMat]
  change compactStage π (FinMat.ofMatrix (n + 1) M).bound _ = _
  have hbd : (FinMat.ofMatrix (n + 1) M).bound ≤ n + 1 := FinMat.bound_ofMatrix_le (n + 1) M
  rw [← compactStage_toMatrix_eq π (X := FinMat.ofMatrix (n + 1) M)
      (m := (FinMat.ofMatrix (n + 1) M).bound) (n := n + 1) le_rfl hbd]
  have hpad := FinMat.toMatrix_eq_padZero (X := FinMat.ofMatrix (n + 1) M) hbd (Nat.le_succ (n + 1))
  rw [FinMat.toMatrix_ofMatrix] at hpad
  have hid := DFunLike.congr_fun
    (nonUnitalMatrixToCStarMatrix_comp_cstarMatrixToNonUnitalMatrix (n + 1) A) M
  refine compactVal_injective π ?_
  rw [compactVal_compactStage, compactVal_compactStage, hpad]
  have hpad' : cstarMatrixToNonUnitalMatrix (n + 2) A (padZeroHom (Nat.le_succ (n + 1)) A M) =
      nonUnitalMatrixPad (Nat.le_succ (n + 1)) (cstarMatrixToNonUnitalMatrix (n + 1) A M) := by
    change (cstarMatrixToNonUnitalMatrix (n + 2) A) (padZeroHom (Nat.le_succ (n + 1)) A M) =
      (cstarMatrixToNonUnitalMatrix (n + 2) A) (padZeroHom (Nat.le_succ (n + 1)) A
        (((nonUnitalMatrixToCStarMatrix (n + 1) A).comp
          (cstarMatrixToNonUnitalMatrix (n + 1) A)) M))
    rw [hid]
    rfl
  rw [hpad']
  exact DFunLike.congr_fun (compactEmbed_comp_pad π (Nat.le_succ (n + 1))) _

/-- Compatibility of `compactOfStabilization π` with the corner inclusions:
`compactOfStabilization π ∘ CompactStabilization.cornerToCompact A = compactTopLeft π`. -/
lemma compactOfStabilization_comp_cornerToCompact {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    (compactOfStabilization π).comp (CompactStabilization.cornerToCompact A) =
      compactTopLeft π := by
  rw [CompactStabilization.cornerToCompact, ← NonUnitalStarAlgHom.comp_assoc,
    compactOfStabilization_comp_cornerMat π 0, NonUnitalStarAlgHom.comp_assoc, compactTopLeft]
  rfl

/-- Operator formula for `compactOfStabilization π` on a matrix unit `single A i j a`. -/
lemma compactVal_compactOfStabilization_single {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (i j : ℕ) (a : A) :
    compactVal π (compactOfStabilization π (CompactStabilization.single A i j a)) =
      (coordIncl H i).comp ((π a).comp (coordEval H j)) := by
  let n := max i j
  have hi : i < n + 2 := Nat.lt_succ_of_lt (Nat.lt_succ_of_le (le_max_left i j))
  have hj : j < n + 2 := Nat.lt_succ_of_lt (Nat.lt_succ_of_le (le_max_right i j))
  have hbd : (FinMat.single i j a).bound ≤ n + 1 := Finset.sup_le fun p hp ↦ by
    have hp' := Finsupp.mem_support_iff.mp hp
    rw [FinMat.single_toFinsupp] at hp'
    have hp0 : p = (i, j) := by
      by_contra hne
      exact hp' (Finsupp.single_eq_of_ne hne)
    subst hp0
    exact Nat.add_le_add_right le_rfl 1
  rw [CompactStabilization.single, compactOfStabilization, CompactStabilization.lift_ofFinMat,
    compactStabilizationFinMat]
  change compactVal π (compactStage π (FinMat.single i j a).bound _) = _
  rw [← compactStage_toMatrix_eq π (X := FinMat.single i j a)
      (m := (FinMat.single i j a).bound) (n := n + 1) le_rfl hbd,
    compactVal_compactStage]
  change ∑ r : Fin (n + 2), ∑ s : Fin (n + 2), (coordIncl H r.val).comp
      ((π (nonUnitalMatrixVal (n + 2) A (cstarMatrixToNonUnitalMatrix (n + 2) A
        ((FinMat.single i j a).toMatrix (n + 2))) r s).snd).comp (coordEval H s.val)) = _
  have hentry : ∀ r s : Fin (n + 2),
      (nonUnitalMatrixVal (n + 2) A (cstarMatrixToNonUnitalMatrix (n + 2) A
        ((FinMat.single i j a).toMatrix (n + 2))) r s).snd =
        if r.val = i ∧ s.val = j then a else 0 := fun r s ↦ by
    rw [nonUnitalMatrixVal_cstarMatrixToNonUnitalMatrix, Unitization.snd_inr,
      FinMat.toMatrix_apply, FinMat.single_toFinsupp, Finsupp.single_apply]
    simp only [Prod.mk.injEq, eq_comm]
  simp_rw [hentry]
  rw [Finset.sum_eq_single (⟨i, hi⟩ : Fin (n + 2))]
  · rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin (n + 2))]
    · simp
    · intro s _ hs
      have hne : s.val ≠ j := fun hsj ↦ hs (Fin.ext hsj)
      simp [hne]
    · intro hjmem; exact absurd (Finset.mem_univ _) hjmem
  · intro r _ hr
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hne : r.val ≠ i := fun hri ↦ hr (Fin.ext hri)
    simp [hne]
  · intro himem; exact absurd (Finset.mem_univ _) himem

/-- Whenever `π` is injective, `compactOfStabilization π` is an isometry. -/
lemma compactOfStabilization_isometry {A : Type*} [NonUnitalCStarAlgebra A]
    {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) :
    Isometry (compactOfStabilization π) := by
  have hnorm_fin : ∀ X : FinMat A,
      ‖compactOfStabilization π (CompactStabilization.ofFinMat A X)‖ =
        ‖CompactStabilization.ofFinMat A X‖ := fun X ↦ by
    let _ : PartialOrder A := CStarAlgebra.spectralOrder A
    let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
    have hX : CompactStabilization.ofFinMat A X =
        CompactStabilization.cornerMat A (X.bound + 1) (X.toMatrix (X.bound + 1)) := by
      change CompactStabilization.ofFinMat A X =
        CompactStabilization.ofFinMat A (FinMat.ofMatrix (X.bound + 1) (X.toMatrix (X.bound + 1)))
      rw [FinMat.ofMatrix_toMatrix (Nat.le_succ X.bound)]
    have hhom : compactOfStabilization π (CompactStabilization.ofFinMat A X) =
        ((compactStage π X.bound).comp (cstarMatrixToNonUnitalMatrix (X.bound + 1) A))
          (X.toMatrix (X.bound + 1)) := by
      rw [hX]
      exact DFunLike.congr_fun (compactOfStabilization_comp_cornerMat π X.bound) _
    have hinj : Function.Injective
        ((compactStage π X.bound).comp (cstarMatrixToNonUnitalMatrix (X.bound + 1) A)) :=
      fun _ _ h ↦ (cstarMatrixToNonUnitalMatrix_bijective (X.bound + 1) A).1
        (compactEmbed_injective hπ (X.bound + 1) (congrArg (compactVal π) h))
    have hiso1 := NonUnitalStarAlgHom.isometry _ hinj
    have hiso2 := CompactStabilization.cornerMat_isometry A (X.bound + 1)
    rw [hhom, hX]
    calc ‖((compactStage π X.bound).comp (cstarMatrixToNonUnitalMatrix (X.bound + 1) A))
            (X.toMatrix (X.bound + 1))‖
        = ‖X.toMatrix (X.bound + 1)‖ := by
          simpa using hiso1.dist_eq (X.toMatrix (X.bound + 1)) 0
      _ = ‖CompactStabilization.cornerMat A (X.bound + 1) (X.toMatrix (X.bound + 1))‖ := by
          simpa using (hiso2.dist_eq (X.toMatrix (X.bound + 1)) 0).symm
  have hnorm : ∀ x : CompactStabilization A,
      ‖compactOfStabilization π x‖ = ‖x‖ := fun x ↦
    (CompactStabilization.denseRange_ofFinMat A).induction_on x
      (isClosed_eq ((map_continuous (compactOfStabilization π)).norm) continuous_norm) hnorm_fin
  exact Isometry.of_dist_eq fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, hnorm (x - y)]

/-- Whenever `π` is injective, `compactOfStabilization π` is surjective onto `CompactStabAlg π`.
-/
lemma compactOfStabilization_surjective {A : Type*} [NonUnitalCStarAlgebra A]
    {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) :
    Function.Surjective (compactOfStabilization π) := by
  let Φ : CompactStabilization A →⋆ₙₐ[ℂ] (HilbertSeq H →L[ℂ] HilbertSeq H) :=
    (compactVal π).comp (compactOfStabilization π)
  have hΦiso : Isometry Φ :=
    (Isometry.of_dist_eq fun _ _ ↦ rfl).comp (compactOfStabilization_isometry hπ)
  have hclosed : IsClosed (Φ.range : Set (HilbertSeq H →L[ℂ] HilbertSeq H)) :=
    hΦiso.isClosedEmbedding.isClosed_range
  have hsub : compactSubalgebra π ≤ Φ.range := by
    refine (⨆ n : ℕ, (compactEmbed π (n + 1)).range).topologicalClosure_minimal
      (iSup_le fun n T hT ↦ ?_) hclosed
    obtain ⟨M, rfl⟩ := hT
    refine ⟨CompactStabilization.cornerMat A (n + 1) (nonUnitalMatrixToCStarMatrix (n + 1) A M),
      ?_⟩
    have hcomp := DFunLike.congr_fun (compactOfStabilization_comp_cornerMat π n)
      (nonUnitalMatrixToCStarMatrix (n + 1) A M)
    change compactVal π (compactOfStabilization π
      (CompactStabilization.cornerMat A (n + 1) (nonUnitalMatrixToCStarMatrix (n + 1) A M))) = _
    change compactOfStabilization π
      (CompactStabilization.cornerMat A (n + 1) (nonUnitalMatrixToCStarMatrix (n + 1) A M)) =
      compactStage π n (((cstarMatrixToNonUnitalMatrix (n + 1) A).comp
        (nonUnitalMatrixToCStarMatrix (n + 1) A)) M) at hcomp
    rw [cstarMatrixToNonUnitalMatrix_comp_nonUnitalMatrixToCStarMatrix] at hcomp
    rw [hcomp]
    rfl
  intro y
  obtain ⟨x, hx⟩ := hsub y.property
  exact ⟨x, compactVal_injective π hx⟩

/-- Inverse $*$-isomorphism `CompactStabAlg π →⋆ₙₐ[ℂ] CompactStabilization A`
for a faithful representation $\pi : A \to \mathcal{B}(H)$. -/
@[expose] noncomputable def compactToStabilization {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (hπ : Function.Injective π) :
    CompactStabAlg π →⋆ₙₐ[ℂ] CompactStabilization A :=
  let hiso := compactOfStabilization_isometry hπ
  let hsurj := compactOfStabilization_surjective hπ
  let g := Function.surjInv hsurj
  have hg : ∀ y, compactOfStabilization π (g y) = y := Function.surjInv_eq hsurj
  { toFun := g
    map_zero' := hiso.injective (by rw [hg, map_zero])
    map_add' := fun x y ↦ hiso.injective (by rw [hg, map_add, hg, hg])
    map_smul' := fun c x ↦ hiso.injective (by rw [hg, map_smul, hg, MonoidHom.id_apply])
    map_mul' := fun x y ↦ hiso.injective (by rw [hg, map_mul, hg, hg])
    map_star' := fun x ↦ hiso.injective (by rw [hg, map_star, hg]) }

/-- Right inverse identity `compactOfStabilization ∘ compactToStabilization = id`. -/
lemma compactOfStabilization_comp_compactToStabilization {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (hπ : Function.Injective π) :
    (compactOfStabilization π).comp (compactToStabilization π hπ) =
      NonUnitalStarAlgHom.id ℂ (CompactStabAlg π) :=
  NonUnitalStarAlgHom.ext fun y ↦ Function.surjInv_eq (compactOfStabilization_surjective hπ) y

/-- Left inverse identity `compactToStabilization ∘ compactOfStabilization = id`. -/
lemma compactToStabilization_comp_compactOfStabilization {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (hπ : Function.Injective π) :
    (compactToStabilization π hπ).comp (compactOfStabilization π) =
      NonUnitalStarAlgHom.id ℂ (CompactStabilization A) :=
  NonUnitalStarAlgHom.ext fun x ↦ (compactOfStabilization_isometry hπ).injective
    (Function.surjInv_eq (compactOfStabilization_surjective hπ) (compactOfStabilization π x))

/-- Compatibility of `compactToStabilization` with the corner inclusions. -/
lemma compactToStabilization_comp_compactTopLeft {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (hπ : Function.Injective π) :
    (compactToStabilization π hπ).comp (compactTopLeft π) =
      CompactStabilization.cornerToCompact A := by
  rw [← compactOfStabilization_comp_cornerToCompact π, ← NonUnitalStarAlgHom.comp_assoc,
    compactToStabilization_comp_compactOfStabilization π hπ, NonUnitalStarAlgHom.id_comp]

/-- **Compact stabilization on `NK0`**: for every faithful representation
$\pi : A \to \mathcal{B}(H)$, the top-left embedding $A \hookrightarrow \mathcal{K}_\pi(A)$
induces a bijection on `NK0`, factored onto
`CompactStability.NonUnitalK0.map_cornerToCompact_bijective`. -/
@[nolint unusedArguments]
theorem nk0_compactTopLeft_bijective {A : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) :
    Function.Bijective (NK0.map (compactTopLeft π)) := by
  have hcorner : Function.Bijective (NK0.map (CompactStabilization.cornerToCompact A)) :=
    (nk0_map_bijective_iff_nonUnitalK0 (CompactStabilization.cornerToCompact A)).mpr
      (NonUnitalK0.map_cornerToCompact_bijective A)
  have hiso : Function.Bijective (NK0.map (compactOfStabilization π)) := by
    refine Function.bijective_iff_has_inverse.mpr ⟨NK0.map (compactToStabilization π hπ),
      fun x ↦ ?_, fun y ↦ ?_⟩
    · change ((NK0.map (compactToStabilization π hπ)).comp
        (NK0.map (compactOfStabilization π))) x = x
      rw [← NK0.map_comp, compactToStabilization_comp_compactOfStabilization, NK0.map_id]
      rfl
    · change ((NK0.map (compactOfStabilization π)).comp
        (NK0.map (compactToStabilization π hπ))) y = y
      rw [← NK0.map_comp, compactOfStabilization_comp_compactToStabilization, NK0.map_id]
      rfl
  rw [← compactOfStabilization_comp_cornerToCompact π, NK0.map_comp]
  exact hiso.comp hcorner

/-- **Compact stabilization on `NK1`**: for every faithful representation
$\pi : A \to \mathcal{B}(H)$, the top-left embedding $A \hookrightarrow \mathcal{K}_\pi(A)$
induces a bijection on `NK1`, factored onto
`CompactStability.NonUnitalK1.map_cornerToCompact_bijective`. -/
theorem nk1_compactTopLeft_bijective {A : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) :
    Function.Bijective (NK1.map (compactTopLeft π)) := by
  let _ : PartialOrder (CompactStabilization A) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (CompactStabilization A) := CStarAlgebra.spectralOrderedRing _
  have hcorner : Function.Bijective (NK1.map (CompactStabilization.cornerToCompact A)) :=
    (nk1_map_bijective_iff_nonUnitalK1 (CompactStabilization.cornerToCompact A)).mpr
      (NonUnitalK1.map_cornerToCompact_bijective A)
  have hiso : Function.Bijective (NK1.map (compactOfStabilization π)) := by
    refine Function.bijective_iff_has_inverse.mpr ⟨NK1.map (compactToStabilization π hπ),
      fun x ↦ ?_, fun y ↦ ?_⟩
    · change ((NK1.map (compactToStabilization π hπ)).comp
        (NK1.map (compactOfStabilization π))) x = x
      rw [← NK1.map_comp, compactToStabilization_comp_compactOfStabilization, NK1.map_id]
      rfl
    · change ((NK1.map (compactOfStabilization π)).comp
        (NK1.map (compactToStabilization π hπ))) y = y
      rw [← NK1.map_comp, compactOfStabilization_comp_compactToStabilization, NK1.map_id]
      rfl
  rw [← compactOfStabilization_comp_cornerToCompact π, NK1.map_comp]
  exact hiso.comp hcorner

/-- Left multiplication by the unilateral shift preserves $\mathcal{K}_\pi(A)$. -/
theorem hilbertShift_mul_mem_compactSubalgebra {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) {x : HilbertSeq H →L[ℂ] HilbertSeq H}
    (hx : x ∈ compactSubalgebra π) :
    hilbertShift H * x ∈ compactSubalgebra π := by
  have hx' : x ∈ closure (⋃ k : ℕ, ((compactEmbed π (k + 1)).range : Set _)) := by
    rw [← compactSubalgebra_carrier_eq π]; exact hx
  have hclosed : IsClosed {y : HilbertSeq H →L[ℂ] HilbertSeq H |
      hilbertShift H * y ∈ compactSubalgebra π} :=
    (isClosed_compactSubalgebra π).preimage (continuous_const.mul continuous_id)
  refine closure_minimal (fun y hy ↦ ?_) hclosed hx'
  obtain ⟨k, M, rfl⟩ := Set.mem_iUnion.mp hy
  have heq : hilbertShift H * compactEmbed π (k + 1) M =
      ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), compactVal π (compactOfStabilization π
        (CompactStabilization.single A (i.val + 1) j.val
          (nonUnitalMatrixVal (k + 1) A M i j).snd)) := by
    change (hilbertShift H).comp (∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
        (coordIncl H i.val).comp
          ((π (nonUnitalMatrixVal (k + 1) A M i j).snd).comp (coordEval H j.val))) = _
    simp only [clm_comp_sum, ← ContinuousLinearMap.comp_assoc, hilbertShift_comp_coordIncl,
      compactVal_compactOfStabilization_single]
  change hilbertShift H * compactEmbed π (k + 1) M ∈ compactSubalgebra π
  rw [heq]
  exact sum_mem fun i _ ↦ sum_mem fun j _ ↦ (compactOfStabilization π _).property

/-- Left multiplication by the adjoint shift $S^*$ preserves $\mathcal{K}_\pi(A)$. -/
theorem star_hilbertShift_mul_mem_compactSubalgebra {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) {x : HilbertSeq H →L[ℂ] HilbertSeq H}
    (hx : x ∈ compactSubalgebra π) :
    star (hilbertShift H) * x ∈ compactSubalgebra π := by
  have hx' : x ∈ closure (⋃ k : ℕ, ((compactEmbed π (k + 1)).range : Set _)) := by
    rw [← compactSubalgebra_carrier_eq π]; exact hx
  have hclosed : IsClosed {y : HilbertSeq H →L[ℂ] HilbertSeq H |
      star (hilbertShift H) * y ∈ compactSubalgebra π} :=
    (isClosed_compactSubalgebra π).preimage (continuous_const.mul continuous_id)
  refine closure_minimal (fun y hy ↦ ?_) hclosed hx'
  obtain ⟨k, M, rfl⟩ := Set.mem_iUnion.mp hy
  change (star (hilbertShift H)).comp (∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
      (coordIncl H i.val).comp ((π (nonUnitalMatrixVal (k + 1) A M i j).snd).comp
        (coordEval H j.val))) ∈ compactSubalgebra π
  simp only [clm_comp_sum, ← ContinuousLinearMap.comp_assoc]
  refine sum_mem fun i _ ↦ sum_mem fun j _ ↦ ?_
  cases hi : i.val with
  | zero =>
    rw [star_hilbertShift_comp_coordIncl_zero, ContinuousLinearMap.zero_comp]
    exact zero_mem _
  | succ m =>
    rw [star_hilbertShift_comp_coordIncl_succ, ContinuousLinearMap.comp_assoc,
      ← compactVal_compactOfStabilization_single]
    exact (compactOfStabilization π _).property

end CompactStabAlg

/-! ### Section 2: Isometry Conjugation Invariance on `NK0` and `NK1` -/

section IsometryAd

/-- The 3-component column homotopy $v(t) = (c^2 + s^2 S,\; c s (S^* - 1),\; c s (1 - S S^*))$
associated with an isometry $S \in D$ ($S^* S = 1$), where $c = \cos(\frac{\pi}{2} t)$ and
$s = \sin(\frac{\pi}{2} t)$. -/
private noncomputable def isometryHomotopyVec {D : Type*} [CStarAlgebra D]
    (S : D) (t : unitInterval) : Fin 3 → D :=
  let c : ℂ := ((Real.cos (Real.pi / 2 * (t : ℝ)) : ℝ) : ℂ)
  let s : ℂ := ((Real.sin (Real.pi / 2 * (t : ℝ)) : ℝ) : ℂ)
  fun i ↦ match i with
    | ⟨0, _⟩ => (c ^ 2) • (1 : D) + (s ^ 2) • S
    | ⟨1, _⟩ => (c * s) • (star S - 1)
    | ⟨2, _⟩ => (c * s) • (1 - S * star S)

private lemma sum_star_mul_isometryHomotopyVec {D : Type*} [CStarAlgebra D]
    {S : D} (hS : star S * S = 1) (t : unitInterval) :
    ∑ k : Fin 3, star (isometryHomotopyVec S t k) * isometryHomotopyVec S t k = 1 := by
  set c : ℂ := ((Real.cos (Real.pi / 2 * (t : ℝ)) : ℝ) : ℂ)
  set s : ℂ := ((Real.sin (Real.pi / 2 * (t : ℝ)) : ℝ) : ℂ)
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp only [c, s]
    have h := Real.cos_sq_add_sin_sq (Real.pi / 2 * (t : ℝ))
    exact_mod_cast h
  have hc_star : star c = c := by rw [Complex.star_def, Complex.conj_ofReal]
  have hs_star : star s = s := by rw [Complex.star_def, Complex.conj_ofReal]
  have hp_idem : (1 - S * star S) * (1 - S * star S) = 1 - S * star S := by
    calc (1 - S * star S) * (1 - S * star S)
        = 1 - S * star S - S * star S + S * (star S * S) * star S := by
          simp [sub_mul, mul_sub, mul_assoc]; abel
      _ = 1 - S * star S := by rw [hS, mul_one]; abel
  rw [Fin.sum_univ_three]
  change star ((c ^ 2) • (1 : D) + (s ^ 2) • S) * ((c ^ 2) • (1 : D) + (s ^ 2) • S) +
      star ((c * s) • (star S - 1)) * ((c * s) • (star S - 1)) +
      star ((c * s) • (1 - S * star S)) * ((c * s) • (1 - S * star S)) = 1
  simp only [star_add, star_smul, star_pow, star_mul, star_sub, star_one, star_star,
    hc_star, hs_star]
  have ht0 : ((c ^ 2) • (1 : D) + (s ^ 2) • star S) * ((c ^ 2) • (1 : D) + (s ^ 2) • S) =
      (c ^ 4 + s ^ 4) • (1 : D) + (c ^ 2 * s ^ 2) • (S + star S) := by
    rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
      smul_mul_smul_comm, one_mul, one_mul, mul_one, hS, add_smul, smul_add]
    have h1 : c ^ 2 * c ^ 2 = c ^ 4 := by ring
    have h2 : s ^ 2 * s ^ 2 = s ^ 4 := by ring
    have h3 : s ^ 2 * c ^ 2 = c ^ 2 * s ^ 2 := by ring
    rw [h1, h2, h3]; abel
  have ht1 : ((s * c) • (S - 1)) * ((c * s) • (star S - 1)) =
      (c ^ 2 * s ^ 2) • (S * star S - S - star S + 1) := by
    rw [smul_mul_smul_comm, show (s * c) * (c * s) = c ^ 2 * s ^ 2 by ring]
    congr 1
    rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul]; abel
  have ht2 : ((s * c) • (1 - S * star S)) * ((c * s) • (1 - S * star S)) =
      (c ^ 2 * s ^ 2) • (1 - S * star S) := by
    rw [smul_mul_smul_comm, show (s * c) * (c * s) = c ^ 2 * s ^ 2 by ring, hp_idem]
  rw [ht0, ht1, ht2]
  have hsum : (c ^ 2 * s ^ 2) • (S + star S) + (c ^ 2 * s ^ 2) • (S * star S - S - star S + 1) +
      (c ^ 2 * s ^ 2) • (1 - S * star S) = (2 * c ^ 2 * s ^ 2) • (1 : D) := by
    rw [← smul_add, ← smul_add]
    have hlin : (S + star S) + (S * star S - S - star S + 1) + (1 - S * star S) =
        (2 : ℂ) • (1 : D) := by
      rw [two_smul]; abel
    rw [hlin, smul_smul]; ring_nf
  calc (c ^ 4 + s ^ 4) • (1 : D) + (c ^ 2 * s ^ 2) • (S + star S) +
        (c ^ 2 * s ^ 2) • (S * star S - S - star S + 1) +
        (c ^ 2 * s ^ 2) • (1 - S * star S)
      = (c ^ 4 + s ^ 4) • (1 : D) + ((c ^ 2 * s ^ 2) • (S + star S) +
          (c ^ 2 * s ^ 2) • (S * star S - S - star S + 1) +
          (c ^ 2 * s ^ 2) • (1 - S * star S)) := by abel
    _ = (c ^ 4 + s ^ 4 + 2 * c ^ 2 * s ^ 2) • (1 : D) := by rw [hsum, ← add_smul]
    _ = ((c ^ 2 + s ^ 2) ^ 2) • (1 : D) := by congr 1; ring
    _ = 1 := by rw [hcs, one_pow, one_smul]

/-- The $(i, j)$-entry of the 3x3 isometry conjugation homotopy applied to $b \in B$. -/
private noncomputable def isometryEntry {D B : Type*}
    [CStarAlgebra D] [NonUnitalCStarAlgebra B]
    (ι : B →⋆ₙₐ[ℂ] D) (S : D)
    (hSB : ∀ b : B, ∃ b' : B, ι b' = S * ι b)
    (hSstarB : ∀ b : B, ∃ b' : B, ι b' = star S * ι b)
    (t : unitInterval) (i j : Fin 3) (b : B) : B :=
  let LS : B → B := fun x ↦ Classical.choose (hSB x)
  let LSstar : B → B := fun x ↦ Classical.choose (hSstarB x)
  let RS : B → B := fun x ↦ star (LSstar (star x))
  let RSstar : B → B := fun x ↦ star (LS (star x))
  let c : ℂ := ((Real.cos (Real.pi / 2 * (t : ℝ)) : ℝ) : ℂ)
  let s : ℂ := ((Real.sin (Real.pi / 2 * (t : ℝ)) : ℝ) : ℂ)
  let Lv : Fin 3 → B → B := fun k x ↦ match k with
    | ⟨0, _⟩ => (c ^ 2) • x + (s ^ 2) • LS x
    | ⟨1, _⟩ => (c * s) • (LSstar x - x)
    | ⟨2, _⟩ => (c * s) • (x - LS (LSstar x))
  let Rv : Fin 3 → B → B := fun k x ↦ match k with
    | ⟨0, _⟩ => (c ^ 2) • x + (s ^ 2) • RSstar x
    | ⟨1, _⟩ => (c * s) • (RS x - x)
    | ⟨2, _⟩ => (c * s) • (x - RSstar (RS x))
  Rv j (Lv i b)

private lemma iota_isometryEntry {D B : Type*}
    [CStarAlgebra D] [NonUnitalCStarAlgebra B]
    (ι : B →⋆ₙₐ[ℂ] D) (S : D)
    (hSB : ∀ b : B, ∃ b' : B, ι b' = S * ι b)
    (hSstarB : ∀ b : B, ∃ b' : B, ι b' = star S * ι b)
    (t : unitInterval) (i j : Fin 3) (b : B) :
    ι (isometryEntry ι S hSB hSstarB t i j b) =
      isometryHomotopyVec S t i * ι b * star (isometryHomotopyVec S t j) := by
  dsimp only [isometryEntry]
  set LS : B → B := fun x ↦ Classical.choose (hSB x)
  set LSstar : B → B := fun x ↦ Classical.choose (hSstarB x)
  set RS : B → B := fun x ↦ star (LSstar (star x))
  set RSstar : B → B := fun x ↦ star (LS (star x))
  have hLS : ∀ x, ι (LS x) = S * ι x := fun x ↦ Classical.choose_spec (hSB x)
  have hLSstar : ∀ x, ι (LSstar x) = star S * ι x := fun x ↦ Classical.choose_spec (hSstarB x)
  have hRS : ∀ x, ι (RS x) = ι x * S := fun x ↦ by
    dsimp only [RS]; rw [map_star, hLSstar, map_star, star_mul, star_star, star_star]
  have hRSstar : ∀ x, ι (RSstar x) = ι x * star S := fun x ↦ by
    dsimp only [RSstar]; rw [map_star, hLS, map_star, star_mul, star_star]
  set c : ℂ := ((Real.cos (Real.pi / 2 * (t : ℝ)) : ℝ) : ℂ)
  set s : ℂ := ((Real.sin (Real.pi / 2 * (t : ℝ)) : ℝ) : ℂ)
  have hLv (k : Fin 3) (x : B) : ι (match k with
      | ⟨0, _⟩ => (c ^ 2) • x + (s ^ 2) • LS x
      | ⟨1, _⟩ => (c * s) • (LSstar x - x)
      | ⟨2, _⟩ => (c * s) • (x - LS (LSstar x))) =
      isometryHomotopyVec S t k * ι x := by
    fin_cases k
    · change ι ((c ^ 2) • x + (s ^ 2) • LS x) = ((c ^ 2) • (1 : D) + (s ^ 2) • S) * ι x
      rw [map_add, map_smul, map_smul, hLS, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
    · change ι ((c * s) • (LSstar x - x)) = ((c * s) • (star S - 1)) * ι x
      rw [map_smul, map_sub, hLSstar, smul_mul_assoc, sub_mul, one_mul]
    · change ι ((c * s) • (x - LS (LSstar x))) = ((c * s) • (1 - S * star S)) * ι x
      rw [map_smul, map_sub, hLS, hLSstar, smul_mul_assoc, sub_mul, one_mul, mul_assoc]
  have hRv (k : Fin 3) (x : B) : ι (match k with
      | ⟨0, _⟩ => (c ^ 2) • x + (s ^ 2) • RSstar x
      | ⟨1, _⟩ => (c * s) • (RS x - x)
      | ⟨2, _⟩ => (c * s) • (x - RSstar (RS x))) =
      ι x * star (isometryHomotopyVec S t k) := by
    have hc_star : star c = c := by rw [Complex.star_def, Complex.conj_ofReal]
    have hs_star : star s = s := by rw [Complex.star_def, Complex.conj_ofReal]
    fin_cases k
    · change ι ((c ^ 2) • x + (s ^ 2) • RSstar x) =
        ι x * star ((c ^ 2) • (1 : D) + (s ^ 2) • S)
      rw [map_add, map_smul, map_smul, hRSstar, star_add, star_smul, star_smul, star_one,
        star_pow, star_pow, hc_star, hs_star, mul_add, mul_smul_comm, mul_smul_comm, mul_one]
    · change ι ((c * s) • (RS x - x)) = ι x * star ((c * s) • (star S - 1))
      rw [map_smul, map_sub, hRS, star_smul, star_mul, hc_star, hs_star, mul_comm s c,
        star_sub, star_star, star_one, mul_smul_comm, mul_sub, mul_one]
    · change ι ((c * s) • (x - RSstar (RS x))) = ι x * star ((c * s) • (1 - S * star S))
      rw [map_smul, map_sub, hRSstar, hRS, star_smul, star_mul, hc_star, hs_star, mul_comm s c,
        star_sub, star_one, star_mul, star_star, mul_smul_comm, mul_sub, mul_one, mul_assoc]
  rw [hRv j, hLv i b]

/-- Explicit homotopy $H : [0, 1] \to (B \to_{\star na} \mathrm{M}_3^{\mathrm{nu}}(B))$
connecting `nonUnitalMatrixTopLeft 3 B` to `(nonUnitalMatrixTopLeft 3 B).comp ψ` for an isometry
conjugation $\psi(b) = S b S^*$. -/
private noncomputable def isometryMatrixHomotopy {D B : Type*}
    [CStarAlgebra D] [NonUnitalCStarAlgebra B]
    (ι : B →⋆ₙₐ[ℂ] D) (hι : Function.Injective ι)
    (S : D) (hS : star S * S = 1)
    (hSB : ∀ b : B, ∃ b' : B, ι b' = S * ι b)
    (hSstarB : ∀ b : B, ∃ b' : B, ι b' = star S * ι b)
    (t : unitInterval) :
    B →⋆ₙₐ[ℂ] NonUnitalMatrix 3 B where
  toFun b :=
    nonUnitalMatrixMk 3 B
      (CStarMatrix.ofMatrix (Matrix.of fun i j ↦
        Unitization.inr (isometryEntry ι S hSB hSstarB t i j b)))
      (fun i j ↦ by change unitizationFstHom B (Unitization.inr _) = 0; simp)
  map_zero' := nonUnitalMatrixVal_injective 3 B (CStarMatrix.ext fun i j ↦ by
    change (Unitization.inr (isometryEntry ι S hSB hSstarB t i j 0) : Unitization ℂ B) = 0
    have h0 : isometryEntry ι S hSB hSstarB t i j 0 = 0 :=
      hι (by rw [iota_isometryEntry, map_zero, mul_zero, zero_mul])
    rw [h0, Unitization.inr_zero])
  map_add' a b := nonUnitalMatrixVal_injective 3 B (CStarMatrix.ext fun i j ↦ by
    change (Unitization.inr (isometryEntry ι S hSB hSstarB t i j (a + b)) : Unitization ℂ B) =
      Unitization.inr (isometryEntry ι S hSB hSstarB t i j a) +
      Unitization.inr (isometryEntry ι S hSB hSstarB t i j b)
    rw [← Unitization.inr_add]
    congr 1; apply hι
    rw [iota_isometryEntry, map_add, map_add, iota_isometryEntry, iota_isometryEntry,
      mul_add, add_mul])
  map_smul' r a := nonUnitalMatrixVal_injective 3 B (CStarMatrix.ext fun i j ↦ by
    change (Unitization.inr (isometryEntry ι S hSB hSstarB t i j (r • a)) : Unitization ℂ B) =
      r • Unitization.inr (isometryEntry ι S hSB hSstarB t i j a)
    rw [← Unitization.inr_smul]
    congr 1; apply hι
    rw [iota_isometryEntry, map_smul, map_smul, iota_isometryEntry,
      mul_smul_comm, smul_mul_assoc])
  map_mul' a b := nonUnitalMatrixVal_injective 3 B (CStarMatrix.ext fun i j ↦ by
    change (Unitization.inr (isometryEntry ι S hSB hSstarB t i j (a * b)) : Unitization ℂ B) =
      ∑ k : Fin 3,
        (Unitization.inr (isometryEntry ι S hSB hSstarB t i k a) : Unitization ℂ B) *
        Unitization.inr (isometryEntry ι S hSB hSstarB t k j b)
    simp_rw [← Unitization.inr_mul]
    change (Unitization.inrNonUnitalStarAlgHom ℂ B)
        (isometryEntry ι S hSB hSstarB t i j (a * b)) =
      ∑ k : Fin 3, (Unitization.inrNonUnitalStarAlgHom ℂ B)
        (isometryEntry ι S hSB hSstarB t i k a * isometryEntry ι S hSB hSstarB t k j b)
    rw [← map_sum]
    congr 1; apply hι
    rw [iota_isometryEntry, map_mul, map_sum]
    simp_rw [map_mul, iota_isometryEntry]
    calc isometryHomotopyVec S t i * (ι a * ι b) * star (isometryHomotopyVec S t j)
        = isometryHomotopyVec S t i * ι a * 1 * ι b * star (isometryHomotopyVec S t j) := by
          simp [mul_assoc]
      _ = isometryHomotopyVec S t i * ι a *
            (∑ k : Fin 3, star (isometryHomotopyVec S t k) * isometryHomotopyVec S t k) *
            ι b * star (isometryHomotopyVec S t j) := by
          rw [sum_star_mul_isometryHomotopyVec hS t]
      _ = ∑ k : Fin 3,
            (isometryHomotopyVec S t i * ι a * star (isometryHomotopyVec S t k)) *
              (isometryHomotopyVec S t k * ι b * star (isometryHomotopyVec S t j)) := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc])
  map_star' a := nonUnitalMatrixVal_injective 3 B (CStarMatrix.ext fun i j ↦ by
    change (Unitization.inr (isometryEntry ι S hSB hSstarB t i j (star a)) : Unitization ℂ B) =
      star (Unitization.inr (isometryEntry ι S hSB hSstarB t j i a))
    rw [← Unitization.inr_star]
    congr 1; apply hι
    rw [iota_isometryEntry, map_star, map_star, iota_isometryEntry,
      star_mul, star_mul, star_star, mul_assoc])

private lemma continuous_isometryMatrixHomotopy {D B : Type*}
    [CStarAlgebra D] [NonUnitalCStarAlgebra B]
    (ι : B →⋆ₙₐ[ℂ] D) (hι : Function.Injective ι)
    (S : D) (hS : star S * S = 1)
    (hSB : ∀ b : B, ∃ b' : B, ι b' = S * ι b)
    (hSstarB : ∀ b : B, ∃ b' : B, ι b' = star S * ι b)
    (b : B) :
    Continuous (fun t : unitInterval ↦
      isometryMatrixHomotopy ι hι S hS hSB hSstarB t b) := by
  have hc : Continuous (fun t : unitInterval ↦
      ((Real.cos (Real.pi / 2 * (t : ℝ)) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (Real.continuous_cos.comp (continuous_const.mul continuous_subtypeVal))
  have hs : Continuous (fun t : unitInterval ↦
      ((Real.sin (Real.pi / 2 * (t : ℝ)) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (Real.continuous_sin.comp (continuous_const.mul continuous_subtypeVal))
  have hLcont : Continuous (fun x : B ↦ Classical.choose (hSB x)) := by
    have hlin : ∀ x y : B,
        ‖Classical.choose (hSB x) - Classical.choose (hSB y)‖ ≤
          ‖S‖ * ‖x - y‖ := fun x y ↦ by
      rw [← NonUnitalStarAlgHom.norm_map ι hι, map_sub, Classical.choose_spec (hSB x),
        Classical.choose_spec (hSB y), ← mul_sub, ← map_sub]
      calc ‖S * ι (x - y)‖ ≤ ‖S‖ * ‖ι (x - y)‖ := norm_mul_le _ _
        _ = ‖S‖ * ‖x - y‖ := by rw [NonUnitalStarAlgHom.norm_map ι hι]
    exact (LipschitzWith.of_dist_le_mul (K := ‖S‖₊) fun x y ↦ by
      simpa [dist_eq_norm] using hlin x y).continuous
  have hLstar_cont : Continuous (fun x : B ↦ Classical.choose (hSstarB x)) := by
    have hlin : ∀ x y : B,
        ‖Classical.choose (hSstarB x) - Classical.choose (hSstarB y)‖ ≤
          ‖star S‖ * ‖x - y‖ := fun x y ↦ by
      rw [← NonUnitalStarAlgHom.norm_map ι hι, map_sub, Classical.choose_spec (hSstarB x),
        Classical.choose_spec (hSstarB y), ← mul_sub, ← map_sub]
      calc ‖star S * ι (x - y)‖ ≤ ‖star S‖ * ‖ι (x - y)‖ := norm_mul_le _ _
        _ = ‖star S‖ * ‖x - y‖ := by rw [NonUnitalStarAlgHom.norm_map ι hι]
    exact (LipschitzWith.of_dist_le_mul (K := ‖star S‖₊) fun x y ↦ by
      simpa [dist_eq_norm] using hlin x y).continuous
  have hRS_cont : Continuous (fun x : B ↦ star (Classical.choose (hSstarB (star x)))) :=
    continuous_star.comp (hLstar_cont.comp continuous_star)
  have hRSstar_cont : Continuous (fun x : B ↦ star (Classical.choose (hSB (star x)))) :=
    continuous_star.comp (hLcont.comp continuous_star)
  refine continuous_induced_rng.mpr ?_
  refine CStarMatrix.uniformEmbedding_ofMatrix.isEmbedding.continuous.comp
    (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
  refine Unitization.continuous_inr.comp ?_
  have hLv_cont : Continuous (fun t : unitInterval ↦
      let c : ℂ := ((Real.cos (Real.pi / 2 * (t : ℝ)) : ℝ) : ℂ)
      let s : ℂ := ((Real.sin (Real.pi / 2 * (t : ℝ)) : ℝ) : ℂ)
      match i with
      | ⟨0, _⟩ => (c ^ 2) • b + (s ^ 2) • Classical.choose (hSB b)
      | ⟨1, _⟩ => (c * s) • (Classical.choose (hSstarB b) - b)
      | ⟨2, _⟩ => (c * s) • (b - Classical.choose (hSB (Classical.choose (hSstarB b))))) := by
    fin_cases i
    · exact ((hc.pow 2).smul continuous_const).add ((hs.pow 2).smul continuous_const)
    · exact (hc.mul hs).smul continuous_const
    · exact (hc.mul hs).smul continuous_const
  fin_cases j
  · exact ((hc.pow 2).smul hLv_cont).add ((hs.pow 2).smul (hRSstar_cont.comp hLv_cont))
  · exact (hc.mul hs).smul ((hRS_cont.comp hLv_cont).sub hLv_cont)
  · exact (hc.mul hs).smul (hLv_cont.sub (hRSstar_cont.comp (hRS_cont.comp hLv_cont)))

private lemma isometryMatrixHomotopy_zero {D B : Type*}
    [CStarAlgebra D] [NonUnitalCStarAlgebra B]
    (ι : B →⋆ₙₐ[ℂ] D) (hι : Function.Injective ι)
    (S : D) (hS : star S * S = 1)
    (hSB : ∀ b : B, ∃ b' : B, ι b' = S * ι b)
    (hSstarB : ∀ b : B, ∃ b' : B, ι b' = star S * ι b) :
    isometryMatrixHomotopy ι hι S hS hSB hSstarB 0 = nonUnitalMatrixTopLeft 3 B := by
  refine NonUnitalStarAlgHom.ext fun b ↦ nonUnitalMatrixVal_injective 3 B
    (CStarMatrix.ext fun i j ↦ ?_)
  have hv0 : ∀ k : Fin 3, isometryHomotopyVec S 0 k = if k = 0 then 1 else 0 := fun k ↦ by
    fin_cases k <;> simp [isometryHomotopyVec]
  change nonUnitalMatrixVal 3 B (isometryMatrixHomotopy ι hι S hS hSB hSstarB 0 b) i j =
    nonUnitalMatrixVal 3 B (nonUnitalMatrixTopLeft 3 B b) i j
  rw [nonUnitalMatrixVal_nonUnitalMatrixTopLeft]
  change (Unitization.inr (isometryEntry ι S hSB hSstarB 0 i j b) : Unitization ℂ B) =
    if i = 0 ∧ j = 0 then Unitization.inr b else 0
  have heq : ι (isometryEntry ι S hSB hSstarB 0 i j b) =
      if i = 0 ∧ j = 0 then ι b else 0 := by
    rw [iota_isometryEntry, hv0 i, hv0 j]
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj]
  by_cases h : i = 0 ∧ j = 0
  · simp only [h, and_self, ↓reduceIte] at heq ⊢
    exact congrArg (Unitization.inr (R := ℂ)) (hι heq)
  · simp only [h, ↓reduceIte] at heq ⊢
    have h0 : isometryEntry ι S hSB hSstarB 0 i j b = 0 := hι (by rw [heq, map_zero])
    rw [h0, Unitization.inr_zero]

private lemma isometryMatrixHomotopy_one {D B : Type*}
    [CStarAlgebra D] [NonUnitalCStarAlgebra B]
    (ι : B →⋆ₙₐ[ℂ] D) (hι : Function.Injective ι)
    (S : D) (hS : star S * S = 1)
    (hSB : ∀ b : B, ∃ b' : B, ι b' = S * ι b)
    (hSstarB : ∀ b : B, ∃ b' : B, ι b' = star S * ι b)
    (ψ : B →⋆ₙₐ[ℂ] B) (hψ : ∀ b : B, ι (ψ b) = S * ι b * star S) :
    isometryMatrixHomotopy ι hι S hS hSB hSstarB 1 =
      (nonUnitalMatrixTopLeft 3 B).comp ψ := by
  refine NonUnitalStarAlgHom.ext fun b ↦ nonUnitalMatrixVal_injective 3 B
    (CStarMatrix.ext fun i j ↦ ?_)
  have hv1 : ∀ k : Fin 3, isometryHomotopyVec S 1 k = if k = 0 then S else 0 := fun k ↦ by
    fin_cases k <;> simp [isometryHomotopyVec, Real.cos_pi_div_two, Real.sin_pi_div_two]
  change nonUnitalMatrixVal 3 B (isometryMatrixHomotopy ι hι S hS hSB hSstarB 1 b) i j =
    nonUnitalMatrixVal 3 B (nonUnitalMatrixTopLeft 3 B (ψ b)) i j
  rw [nonUnitalMatrixVal_nonUnitalMatrixTopLeft]
  change (Unitization.inr (isometryEntry ι S hSB hSstarB 1 i j b) : Unitization ℂ B) =
    if i = 0 ∧ j = 0 then Unitization.inr (ψ b) else 0
  have heq : ι (isometryEntry ι S hSB hSstarB 1 i j b) =
      if i = 0 ∧ j = 0 then ι (ψ b) else 0 := by
    rw [iota_isometryEntry, hv1 i, hv1 j, hψ b]
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj]
  by_cases h : i = 0 ∧ j = 0
  · simp only [h, and_self, ↓reduceIte] at heq ⊢
    exact congrArg (Unitization.inr (R := ℂ)) (hι heq)
  · simp only [h, ↓reduceIte] at heq ⊢
    have h0 : isometryEntry ι S hSB hSstarB 1 i j b = 0 := hι (by rw [heq, map_zero])
    rw [h0, Unitization.inr_zero]

/-- **Isometry conjugation invariance on `NK0`**: if an isometry $S \in D$ preserves a faithfully
embedded nonunital $C^*$-algebra $B \hookrightarrow D$ under left multiplication by $S$ and $S^*$,
then $\psi(b) = S b S^*$ induces the identity on `NK0 B`. -/
theorem nk0_map_eq_id_of_isometry_ad {D B : Type*}
    [CStarAlgebra D] [NonUnitalCStarAlgebra B]
    (ι : B →⋆ₙₐ[ℂ] D) (hι : Function.Injective ι)
    (S : D) (hS : star S * S = 1)
    (hSB : ∀ b : B, ∃ b' : B, ι b' = S * ι b)
    (hSstarB : ∀ b : B, ∃ b' : B, ι b' = star S * ι b)
    (ψ : B →⋆ₙₐ[ℂ] B) (hψ : ∀ b : B, ι (ψ b) = S * ι b * star S) :
    NK0.map ψ = AddMonoidHom.id (NK0 B) := by
  have hhom := NK0.map_eq_of_homotopy
    (H := isometryMatrixHomotopy ι hι S hS hSB hSstarB)
    (continuous_isometryMatrixHomotopy ι hι S hS hSB hSstarB)
  rw [isometryMatrixHomotopy_zero, isometryMatrixHomotopy_one ι hι S hS hSB hSstarB ψ hψ,
    NK0.map_comp] at hhom
  refine AddMonoidHom.ext fun x ↦ (nk0_nonUnitalMatrixTopLeft_bijective 3 B).1 ?_
  exact (DFunLike.congr_fun hhom x).symm

/-- **Isometry conjugation invariance on `NK1`**: if an isometry $S \in D$ preserves a faithfully
embedded nonunital $C^*$-algebra $B \hookrightarrow D$ under left multiplication by $S$ and $S^*$,
then $\psi(b) = S b S^*$ induces the identity on `NK1 B`. -/
theorem nk1_map_eq_id_of_isometry_ad {D B : Type*}
    [CStarAlgebra D] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (ι : B →⋆ₙₐ[ℂ] D) (hι : Function.Injective ι)
    (S : D) (hS : star S * S = 1)
    (hSB : ∀ b : B, ∃ b' : B, ι b' = S * ι b)
    (hSstarB : ∀ b : B, ∃ b' : B, ι b' = star S * ι b)
    (ψ : B →⋆ₙₐ[ℂ] B) (hψ : ∀ b : B, ι (ψ b) = S * ι b * star S) :
    NK1.map ψ = AddMonoidHom.id (NK1 B) := by
  have hhom := NK1.map_eq_of_homotopy
    (H := isometryMatrixHomotopy ι hι S hS hSB hSstarB)
    (continuous_isometryMatrixHomotopy ι hι S hS hSB hSstarB)
  rw [isometryMatrixHomotopy_zero, isometryMatrixHomotopy_one ι hι S hS hSB hSstarB ψ hψ,
    NK1.map_comp] at hhom
  refine AddMonoidHom.ext fun x ↦ (nk1_nonUnitalMatrixTopLeft_bijective 3 B).1 ?_
  exact (DFunLike.congr_fun hhom x).symm

/-- Shift conjugation endomorphism $x \mapsto S x S^*$ on $\mathcal{K}_\pi(A)$. -/
@[expose] noncomputable def compactShiftAd {H A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NonUnitalCStarAlgebra A] (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    CompactStabAlg π →⋆ₙₐ[ℂ] CompactStabAlg π where
  toFun x := compactMk π (hilbertShift H * compactVal π x * star (hilbertShift H)) (by
    have h1 : hilbertShift H * star (compactVal π x) ∈ compactSubalgebra π :=
      hilbertShift_mul_mem_compactSubalgebra π (star_mem x.property)
    have h2 : compactVal π x * star (hilbertShift H) ∈ compactSubalgebra π := by
      simpa [star_mul, star_star] using star_mem h1
    rw [mul_assoc]
    exact hilbertShift_mul_mem_compactSubalgebra π h2)
  map_zero' := compactVal_injective π (by
    change hilbertShift H * compactVal π 0 * star (hilbertShift H) = 0
    rw [map_zero, mul_zero, zero_mul])
  map_add' x y := compactVal_injective π (by
    change hilbertShift H * compactVal π (x + y) * star (hilbertShift H) =
      hilbertShift H * compactVal π x * star (hilbertShift H) +
      hilbertShift H * compactVal π y * star (hilbertShift H)
    rw [map_add, mul_add, add_mul])
  map_smul' c x := compactVal_injective π (by
    change hilbertShift H * compactVal π (c • x) * star (hilbertShift H) =
      c • (hilbertShift H * compactVal π x * star (hilbertShift H))
    rw [map_smul, mul_smul_comm, smul_mul_assoc])
  map_mul' x y := compactVal_injective π (by
    change hilbertShift H * compactVal π (x * y) * star (hilbertShift H) =
      (hilbertShift H * compactVal π x * star (hilbertShift H)) *
      (hilbertShift H * compactVal π y * star (hilbertShift H))
    rw [map_mul]
    calc hilbertShift H * (compactVal π x * compactVal π y) * star (hilbertShift H)
        = hilbertShift H * compactVal π x * 1 * compactVal π y * star (hilbertShift H) := by
          simp [mul_assoc]
      _ = hilbertShift H * compactVal π x * (star (hilbertShift H) * hilbertShift H) *
            compactVal π y * star (hilbertShift H) := by rw [star_hilbertShift_mul_self]
      _ = _ := by simp [mul_assoc])
  map_star' x := compactVal_injective π (by
    change hilbertShift H * compactVal π (star x) * star (hilbertShift H) =
      star (hilbertShift H * compactVal π x * star (hilbertShift H))
    rw [map_star, star_mul, star_mul, star_star, mul_assoc])

/-- Shift conjugation $x \mapsto S x S^*$ induces the identity on `NK0 (CompactStabAlg π)`. -/
theorem nk0_compactShiftAd_eq_id {H A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NonUnitalCStarAlgebra A] (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    NK0.map (compactShiftAd π) = AddMonoidHom.id (NK0 (CompactStabAlg π)) :=
  nk0_map_eq_id_of_isometry_ad (compactVal π) (compactVal_injective π) (hilbertShift H)
    (star_hilbertShift_mul_self H)
    (fun x ↦ ⟨compactMk π (hilbertShift H * compactVal π x)
      (hilbertShift_mul_mem_compactSubalgebra π x.property), rfl⟩)
    (fun x ↦ ⟨compactMk π (star (hilbertShift H) * compactVal π x)
      (star_hilbertShift_mul_mem_compactSubalgebra π x.property), rfl⟩)
    (compactShiftAd π) (fun _ ↦ rfl)

/-- Shift conjugation $x \mapsto S x S^*$ induces the identity on `NK1 (CompactStabAlg π)`. -/
theorem nk1_compactShiftAd_eq_id {H A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NonUnitalCStarAlgebra A] (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    NK1.map (compactShiftAd π) = AddMonoidHom.id (NK1 (CompactStabAlg π)) :=
  nk1_map_eq_id_of_isometry_ad (compactVal π) (compactVal_injective π) (hilbertShift H)
    (star_hilbertShift_mul_self H)
    (fun x ↦ ⟨compactMk π (hilbertShift H * compactVal π x)
      (hilbertShift_mul_mem_compactSubalgebra π x.property), rfl⟩)
    (fun x ↦ ⟨compactMk π (star (hilbertShift H) * compactVal π x)
      (star_hilbertShift_mul_mem_compactSubalgebra π x.property), rfl⟩)
    (compactShiftAd π) (fun _ ↦ rfl)

end IsometryAd

end CStarAlgebra
