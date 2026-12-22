module

public import PaperLib.Analysis.OperatorAlgebraClassification.QuantumCorrelations

import PaperLib.Analysis.OperatorAlgebraClassification.QwepLiftHelper
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology.Compact

/-!
# WOT-Compact Minimax and Finite-Dimensional Density Bell Separation

This helper module proves the finite-dimensional minimax reduction used in the proof that
Kirchberg's QWEP conjecture implies Tsirelson's problem:
* WOT-compact minimax dichotomy for operator-valued Bell functionals on $\mathcal{B}(H_u)$.
* Elimination of the operator-bound branch via a WEP compression into the commutant.
* Finite-dimensional subspace compression, spectral trace-norm control, and marginal padding to a
  finite-dimensional density-matrix POVM model strictly violating a Bell inequality.

## Main declarations
* `CStarAlgebra.exists_finDim_bell_density_of_wep`: given a unital $C^*$-algebra with Lance's WEP
  carrying a lifted Alice POVM commuting with a complete Bob PVM that strictly violates a Bell
  bound `c`, constructs a finite-dimensional density-matrix POVM model still strictly violating `c`.
-/

@[expose] public section
noncomputable section

open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Topology
open Filter TopologicalSpace

namespace CStarAlgebra

private abbrev Espace (d : ℕ) := EuclideanSpace ℂ (Fin d)

private abbrev EndE (d : ℕ) := Espace d →L[ℂ] Espace d

/-! ### Shared Algebraic Helpers -/

section SmallHelpers

private lemma isSelfAdjoint_ofReal_smul_one {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (r : ℝ) :
    IsSelfAdjoint ((r : ℂ) • (1 : H →L[ℂ] H)) := by
  rw [IsSelfAdjoint, star_smul, star_one, Complex.star_def, Complex.conj_ofReal]

private lemma isSelfAdjoint_ofReal_smul {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (r : ℝ) {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) : IsSelfAdjoint ((r : ℂ) • A) := by
  rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal, hA.star_eq]

private lemma isSelfAdjoint_finset_sum {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (s : Finset ι) (f : ι → H →L[ℂ] H) (hf : ∀ i ∈ s, IsSelfAdjoint (f i)) :
    IsSelfAdjoint (∑ i ∈ s, f i) := by
  rw [IsSelfAdjoint, star_sum]; exact Finset.sum_congr rfl fun i hi ↦ (hf i hi).star_eq

private lemma re_ofReal_mul (r : ℝ) (z : ℂ) : ((r : ℂ) * z).re = r * z.re := by
  simp [Complex.mul_re]

private lemma re_inner_ofReal_smul_one {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (r : ℝ) (v : H) :
    (⟪v, ((r : ℂ) • (1 : H →L[ℂ] H)) v⟫_ℂ).re = r * ‖v‖ ^ 2 := by
  rw [smul_apply, one_apply_eq_self, inner_smul_right, inner_self_eq_norm_sq_to_K, re_ofReal_mul]
  simp [sq, Complex.mul_re]

private lemma isSelfAdjoint_nonneg_iff_re_inner {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) : 0 ≤ A ↔ ∀ v : H, 0 ≤ (⟪v, A v⟫_ℂ).re := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  have hsym := hA.isSymmetric
  refine ⟨fun h v ↦ ?_, fun h v ↦ ⟨hsym.coe_re_inner_apply_self v, ?_⟩⟩
  · have heq : ⟪A v, v⟫_ℂ = ⟪v, A v⟫_ℂ := hsym v v; have hv := (h v).2; rwa [heq] at hv
  · have heq : ⟪A v, v⟫_ℂ = ⟪v, A v⟫_ℂ := hsym v v; rw [heq]; exact h v

private lemma isSelfAdjoint_le_iff_re_inner {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    A ≤ B ↔ ∀ v : H, (⟪v, A v⟫_ℂ).re ≤ (⟪v, B v⟫_ℂ).re := by
  rw [← sub_nonneg, isSelfAdjoint_nonneg_iff_re_inner (hB.sub hA)]
  exact forall_congr' fun v ↦ by rw [sub_apply, inner_sub_right, Complex.sub_re, sub_nonneg]

private lemma isSelfAdjoint_iff_inner_eq {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) :
    IsSelfAdjoint A ↔ ∀ u v : H, ⟪u, A v⟫_ℂ = star ⟪v, A u⟫_ℂ := by
  refine ⟨fun hA u v ↦ by rw [RCLike.star_def, inner_conj_symm]; exact (hA.isSymmetric u v).symm,
    fun h ↦ ?_⟩
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
  ext1 v; apply ext_inner_left ℂ; intro u
  rw [ContinuousLinearMap.adjoint_inner_right, h u v, RCLike.star_def, inner_conj_symm]

private lemma real_smul_one_le_iff {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (r : ℝ) {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    (r : ℂ) • (1 : H →L[ℂ] H) ≤ A ↔ ∀ v : H, r * ‖v‖ ^ 2 ≤ (⟪v, A v⟫_ℂ).re := by
  rw [isSelfAdjoint_le_iff_re_inner (isSelfAdjoint_ofReal_smul_one r) hA]
  exact forall_congr' fun v ↦ by rw [re_inner_ofReal_smul_one]

private lemma le_real_smul_one_iff {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (r : ℝ) {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    A ≤ (r : ℂ) • (1 : H →L[ℂ] H) ↔ ∀ v : H, (⟪v, A v⟫_ℂ).re ≤ r * ‖v‖ ^ 2 := by
  rw [isSelfAdjoint_le_iff_re_inner hA (isSelfAdjoint_ofReal_smul_one r)]
  exact forall_congr' fun v ↦ by rw [re_inner_ofReal_smul_one]

private lemma isSelfAdjoint_neg_norm_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) {r : ℝ} (hr : ‖A‖ ≤ r) :
    ((-r : ℝ) : ℂ) • (1 : H →L[ℂ] H) ≤ A ∧ A ≤ (r : ℂ) • (1 : H →L[ℂ] H) := by
  have hbd (v : H) : |(⟪v, A v⟫_ℂ).re| ≤ r * ‖v‖ ^ 2 := by
    calc |(⟪v, A v⟫_ℂ).re| ≤ ‖v‖ * ‖A v‖ :=
          (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
      _ ≤ ‖v‖ * (r * ‖v‖) := by
          gcongr; exact (A.le_opNorm v).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg v))
      _ = r * ‖v‖ ^ 2 := by ring
  exact ⟨(real_smul_one_le_iff (-r) hA).mpr fun v ↦ by linarith [(abs_le.mp (hbd v)).1],
    (le_real_smul_one_iff r hA).mpr fun v ↦ (abs_le.mp (hbd v)).2⟩

private lemma orthonormal_inner_self {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {v : ι → H} (hv : Orthonormal ℂ v) (i : ι) :
    ⟪v i, v i⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, hv.1 i]; simp

end SmallHelpers

/-! ### WOT-Compact Minimax Dichotomy and Case 1 Elimination -/

section WOTMinimax

private def listEval {H_u Y B : Type*} [NormedAddCommGroup H_u] [InnerProductSpace ℂ H_u]
    [Fintype Y] [Fintype B]
    (T : Y → B → H_u →L[ℂ] H_u) (F : Y → B → List H_u) (S : Y → H_u →L[ℂ] H_u) : ℝ :=
  ∑ y : Y, ∑ b : B, ((F y b).map fun v ↦ (⟪v, (T y b - S y) v⟫_ℂ).re).sum

private def listNormSq {H_u Y B : Type*} [NormedAddCommGroup H_u]
    [Fintype Y] [Fintype B] (F : Y → B → List H_u) : ℝ :=
  ∑ y : Y, ∑ b : B, ((F y b).map fun v ↦ ‖v‖ ^ 2).sum

private lemma listEval_continuous_wot {H_u Y B : Type*}
    [NormedAddCommGroup H_u] [InnerProductSpace ℂ H_u] [CompleteSpace H_u]
    [Fintype Y] [Fintype B] (T : Y → B → H_u →L[ℂ] H_u) (F : Y → B → List H_u) :
    Continuous fun S : Y → (H_u →WOT[ℂ] H_u) ↦
      listEval T F (fun y ↦ ContinuousLinearMapWOT.toCLM (S y)) := by
  unfold listEval
  refine continuous_finsetSum _ fun y _ ↦ continuous_finsetSum _ fun b _ ↦ ?_
  induction F y b with
  | nil => simpa using continuous_const
  | cons v _ ih =>
    simp only [List.map_cons, List.sum_cons]
    refine Continuous.add ?_ ih
    rw [show (fun S : Y → (H_u →WOT[ℂ] H_u) ↦
        (⟪v, (T y b - ContinuousLinearMapWOT.toCLM (S y)) v⟫_ℂ).re) =
        fun S ↦ (⟪v, T y b v⟫_ℂ).re - (⟪v, (S y) v⟫_ℂ).re by ext S; simp [sub_apply]]
    exact continuous_const.sub (Complex.continuous_re.comp
      (ContinuousLinearMapWOT.continuous_inner_apply (continuous_apply y) v v))

private lemma listEval_convexComb {H_u Y B : Type*}
    [NormedAddCommGroup H_u] [InnerProductSpace ℂ H_u] [Fintype Y] [Fintype B]
    (T : Y → B → H_u →L[ℂ] H_u) (F : Y → B → List H_u)
    (S₁ S₂ : Y → H_u →L[ℂ] H_u) {a b : ℝ} (hab : a + b = 1) :
    listEval T F (fun y ↦ (a : ℂ) • S₁ y + (b : ℂ) • S₂ y) =
      a * listEval T F S₁ + b * listEval T F S₂ := by
  unfold listEval
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  induction F y c with
  | nil => simp
  | cons v _ ih =>
    simp only [List.map_cons, List.sum_cons]
    have hpt : (⟪v, (T y c - ((a : ℂ) • S₁ y + (b : ℂ) • S₂ y)) v⟫_ℂ).re =
        a * (⟪v, (T y c - S₁ y) v⟫_ℂ).re + b * (⟪v, (T y c - S₂ y) v⟫_ℂ).re := by
      simp only [sub_apply, add_apply, smul_apply, inner_sub_right, inner_add_right,
        inner_smul_right, Complex.sub_re, Complex.add_re, re_ofReal_mul]
      linear_combination (⟪v, T y c v⟫_ℂ).re * hab.symm
    linarith

private lemma wot_minimax_dichotomy {H_u Y B : Type*}
    [NormedAddCommGroup H_u] [InnerProductSpace ℂ H_u] [CompleteSpace H_u]
    [Fintype Y] [Fintype B] [Nonempty Y] (T : Y → B → H_u →L[ℂ] H_u) (c M ε : ℝ) (hM : |c| ≤ M) :
    let R_ball : ℝ := |c| + (Fintype.card Y : ℝ) * M
    let Sset : Set (Y → H_u →L[ℂ] H_u) :=
      {S | (∀ y, ‖S y‖ ≤ R_ball) ∧ (∀ y, IsSelfAdjoint (S y)) ∧
        (∀ y, ((-M : ℝ) : ℂ) • 1 ≤ S y) ∧ (∑ y : Y, S y ≤ (c : ℂ) • 1)}
    (∃ S ∈ Sset, ∀ F : Y → B → List H_u, listNormSq F = (Fintype.card Y : ℝ) →
      listEval T F S ≤ ε) ∨
    (∃ F : Y → B → List H_u, listNormSq F = (Fintype.card Y : ℝ) ∧
      ∀ S ∈ Sset, ε < listEval T F S) := by
  classical
  intro R_ball Sset
  by_cases hcase1 : ∃ S ∈ Sset, ∀ F : Y → B → List H_u,
      listNormSq F = (Fintype.card Y : ℝ) → listEval T F S ≤ ε
  · exact Or.inl hcase1
  · right; push Not at hcase1
    let toWOT : (Y → H_u →L[ℂ] H_u) → (Y → H_u →WOT[ℂ] H_u) :=
      fun S y ↦ ContinuousLinearMapWOT.ofCLM (S y)
    let fromWOT : (Y → H_u →WOT[ℂ] H_u) → (Y → H_u →L[ℂ] H_u) :=
      fun S y ↦ ContinuousLinearMapWOT.toCLM (S y)
    let SW : Set (Y → H_u →WOT[ℂ] H_u) := toWOT '' Sset
    have hSW_compact : IsCompact SW := by
      have hbox : IsCompact (Set.univ.pi fun _ : Y ↦
          ContinuousLinearMapWOT.ofCLM '' Metric.closedBall (0 : H_u →L[ℂ] H_u) R_ball) :=
        isCompact_univ_pi fun _ ↦ ContinuousLinearMapWOT.isCompact_image_ofCLM_closedBall 0 R_ball
      have hcl_sa : IsClosed {S : Y → H_u →WOT[ℂ] H_u | ∀ y, IsSelfAdjoint (fromWOT S y)} := by
        rw [show {S : Y → H_u →WOT[ℂ] H_u | ∀ y, IsSelfAdjoint (fromWOT S y)} =
            ⋂ y : Y, ⋂ u : H_u, ⋂ v : H_u, {S | ⟪u, (S y) v⟫_ℂ = star ⟪v, (S y) u⟫_ℂ} by
          ext S; simp [isSelfAdjoint_iff_inner_eq, fromWOT]]
        exact isClosed_iInter fun y ↦ isClosed_iInter fun u ↦ isClosed_iInter fun v ↦
          isClosed_eq (ContinuousLinearMapWOT.continuous_inner_apply (continuous_apply y) v u)
            (continuous_star.comp
              (ContinuousLinearMapWOT.continuous_inner_apply (continuous_apply y) u v))
      have hcl_lo : IsClosed
          (⋂ y : Y, ⋂ v : H_u, {S : Y → H_u →WOT[ℂ] H_u | (-M) * ‖v‖ ^ 2 ≤ (⟪v, (S y) v⟫_ℂ).re}) :=
        isClosed_iInter fun y ↦ isClosed_iInter fun v ↦ isClosed_le continuous_const
          (Complex.continuous_re.comp
            (ContinuousLinearMapWOT.continuous_inner_apply (continuous_apply y) v v))
      have hcl_hi : IsClosed
          (⋂ v : H_u, {S : Y → H_u →WOT[ℂ] H_u | ∑ y : Y, (⟪v, (S y) v⟫_ℂ).re ≤ c * ‖v‖ ^ 2}) :=
        isClosed_iInter fun v ↦ isClosed_le
          (continuous_finsetSum _ fun y _ ↦ Complex.continuous_re.comp
            (ContinuousLinearMapWOT.continuous_inner_apply (continuous_apply y) v v))
          continuous_const
      have hSW_eq : SW =
          (Set.univ.pi fun _ : Y ↦
            ContinuousLinearMapWOT.ofCLM '' Metric.closedBall (0 : H_u →L[ℂ] H_u) R_ball) ∩
          ({S | ∀ y, IsSelfAdjoint (fromWOT S y)} ∩
            (⋂ y : Y, ⋂ v : H_u, {S | (-M) * ‖v‖ ^ 2 ≤ (⟪v, (S y) v⟫_ℂ).re}) ∩
            (⋂ v : H_u, {S | ∑ y : Y, (⟪v, (S y) v⟫_ℂ).re ≤ c * ‖v‖ ^ 2})) := by
        ext S; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_univ_pi]
        constructor
        · rintro ⟨S₀, ⟨h1, h2, h3, h4⟩, rfl⟩
          refine ⟨fun y ↦ ⟨S₀ y, ?_, rfl⟩,
            ⟨h2, fun y v ↦ (real_smul_one_le_iff (-M) (h2 y)).mp (h3 y) v⟩, fun v ↦ ?_⟩
          · rw [Metric.mem_closedBall, dist_zero_right]; exact h1 y
          · have hsaS := isSelfAdjoint_finset_sum Finset.univ S₀ fun y _ ↦ h2 y
            simpa [sum_apply, inner_sum, Complex.re_sum, toWOT] using
              (le_real_smul_one_iff c hsaS).mp h4 v
        · rintro ⟨hball, ⟨hsa, hlo⟩, hhi⟩
          refine ⟨fromWOT S, ⟨fun y ↦ ?_, hsa,
            fun y ↦ (real_smul_one_le_iff (-M) (hsa y)).mpr (hlo y), ?_⟩, by ext y v; rfl⟩
          · rcases hball y with ⟨A, hA, hAS⟩
            rw [Metric.mem_closedBall, dist_zero_right] at hA; simpa [fromWOT, ← hAS] using hA
          · have hsaS := isSelfAdjoint_finset_sum Finset.univ (fromWOT S) fun y _ ↦ hsa y
            refine (le_real_smul_one_iff c hsaS).mpr fun v ↦ ?_
            simpa [sum_apply, inner_sum, Complex.re_sum, fromWOT] using hhi v
      rw [hSW_eq]; exact hbox.inter_right ((hcl_sa.inter hcl_lo).inter hcl_hi)
    let nY : ℝ := (Fintype.card Y : ℝ)
    have hnY_pos : 0 < nY := Nat.cast_pos.mpr Fintype.card_pos
    have hnY1 : (1 : ℝ) ≤ nY := Nat.one_le_cast.mpr Fintype.card_pos
    have hSset_ne : Sset.Nonempty := by
      refine ⟨fun _ ↦ ((c / nY : ℝ) : ℂ) • 1, fun _ ↦ ?_,
        fun _ ↦ isSelfAdjoint_ofReal_smul_one _, fun _ ↦ ?_, ?_⟩
      · have h1 : ‖((c / nY : ℝ) : ℂ) • (1 : H_u →L[ℂ] H_u)‖ ≤ |c| := by
          calc _ = |c / nY| * ‖(1 : H_u →L[ℂ] H_u)‖ := by
                rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
            _ ≤ |c / nY| * 1 :=
                mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (abs_nonneg _)
            _ = |c| / nY := by rw [mul_one, abs_div, abs_of_pos hnY_pos]
            _ ≤ |c| := div_le_self (abs_nonneg c) hnY1
        have hM_nn : 0 ≤ M := (abs_nonneg c).trans hM; exact h1.trans (by nlinarith)
      · rw [real_smul_one_le_iff (-M) (isSelfAdjoint_ofReal_smul_one _)]; intro v
        rw [re_inner_ofReal_smul_one]
        have hle : -M ≤ c / nY := (abs_le.mp (by
          rw [abs_div, abs_of_pos hnY_pos]
          exact (div_le_self (abs_nonneg c) hnY1).trans hM : |c / nY| ≤ M)).1
        exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      · rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
          ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
          show (Fintype.card Y : ℝ) * (c / nY) = c from mul_div_cancel₀ c hnY_pos.ne']
    have hSset_conv : ∀ S₁ ∈ Sset, ∀ S₂ ∈ Sset,
        ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        (fun y ↦ (a : ℂ) • S₁ y + (b : ℂ) • S₂ y) ∈ Sset := by
      rintro S₁ ⟨h11, h12, h13, h14⟩ S₂ ⟨h21, h22, h23, h24⟩ a b ha hb hab
      have hsa (y : Y) : IsSelfAdjoint ((a : ℂ) • S₁ y + (b : ℂ) • S₂ y) :=
        (isSelfAdjoint_ofReal_smul a (h12 y)).add (isSelfAdjoint_ofReal_smul b (h22 y))
      refine ⟨fun y ↦ ?_, hsa, fun y ↦ ?_, ?_⟩
      · calc ‖(a : ℂ) • S₁ y + (b : ℂ) • S₂ y‖
          _ ≤ a * ‖S₁ y‖ + b * ‖S₂ y‖ := (norm_add_le _ _).trans_eq (by
              rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
                Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
          _ ≤ a * R_ball + b * R_ball := add_le_add
              (mul_le_mul_of_nonneg_left (h11 y) ha) (mul_le_mul_of_nonneg_left (h21 y) hb)
          _ = R_ball := by linear_combination R_ball * hab
      · rw [real_smul_one_le_iff (-M) (hsa y)]; intro v
        have hv1 := (real_smul_one_le_iff (-M) (h12 y)).mp (h13 y) v
        have hv2 := (real_smul_one_le_iff (-M) (h22 y)).mp (h23 y) v
        simp only [add_apply, smul_apply, inner_add_right, inner_smul_right, Complex.add_re,
          re_ofReal_mul]
        calc -M * ‖v‖ ^ 2 = a * (-M * ‖v‖ ^ 2) + b * (-M * ‖v‖ ^ 2) := by
              linear_combination -(-M * ‖v‖ ^ 2) * hab
          _ ≤ a * (⟪v, S₁ y v⟫_ℂ).re + b * (⟪v, S₂ y v⟫_ℂ).re :=
              add_le_add (mul_le_mul_of_nonneg_left hv1 ha) (mul_le_mul_of_nonneg_left hv2 hb)
      · rw [le_real_smul_one_iff c (isSelfAdjoint_finset_sum _ _ fun y _ ↦ hsa y)]; intro v
        have hsa1 := isSelfAdjoint_finset_sum Finset.univ S₁ fun y _ ↦ h12 y
        have hsa2 := isSelfAdjoint_finset_sum Finset.univ S₂ fun y _ ↦ h22 y
        have hv1 := (le_real_smul_one_iff c hsa1).mp h14 v
        have hv2 := (le_real_smul_one_iff c hsa2).mp h24 v
        simp only [sum_apply, add_apply, smul_apply, inner_sum, inner_add_right, inner_smul_right,
          Complex.re_sum, Complex.add_re, re_ofReal_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum] at hv1 hv2 ⊢
        calc a * ∑ y, (⟪v, S₁ y v⟫_ℂ).re + b * ∑ y, (⟪v, S₂ y v⟫_ℂ).re
          _ ≤ a * (c * ‖v‖ ^ 2) + b * (c * ‖v‖ ^ 2) :=
              add_le_add (mul_le_mul_of_nonneg_left hv1 ha) (mul_le_mul_of_nonneg_left hv2 hb)
          _ = c * ‖v‖ ^ 2 := by linear_combination (c * ‖v‖ ^ 2) * hab
    let FType := {F : Y → B → List H_u // listNormSq F = nY}
    let U : FType → Set (Y → H_u →WOT[ℂ] H_u) :=
      fun F ↦ {S | ε < listEval T F.val (fromWOT S)}
    obtain ⟨t, ht_cover⟩ := hSW_compact.elim_finite_subcover U
      (fun F ↦ isOpen_lt continuous_const (listEval_continuous_wot T F.val))
      (fun _ ⟨S, hS, hEq⟩ ↦ by
        subst hEq; obtain ⟨F, hFn, hFgt⟩ := hcase1 S hS
        exact Set.mem_iUnion.mpr ⟨⟨F, hFn⟩, hFgt⟩)
    let r := Fintype.card t; let eT : Fin r ≃ t := (Fintype.equivFin t).symm
    let Fs : Fin r → FType := fun j ↦ (eT j).val
    let Φ : (Y → H_u →WOT[ℂ] H_u) → (Fin r → ℝ) :=
      fun S j ↦ listEval T (Fs j).val (fromWOT S)
    let K : Set (Fin r → ℝ) := Φ '' SW
    let Q : Set (Fin r → ℝ) := Set.univ.pi fun _ : Fin r ↦ Set.Iic ε
    have hK_conv : Convex ℝ K := by
      rintro _ ⟨_, ⟨S₁, hS₁, rfl⟩, rfl⟩ _ ⟨_, ⟨S₂, hS₂, rfl⟩, rfl⟩
        a b ha hb hab
      refine ⟨toWOT (fun y ↦ (a : ℂ) • S₁ y + (b : ℂ) • S₂ y),
        ⟨_, hSset_conv S₁ hS₁ S₂ hS₂ a b ha hb hab, rfl⟩,
        funext fun j ↦ listEval_convexComb T (Fs j).val S₁ S₂ hab⟩
    have hdisj : Disjoint Q K := by
      rw [Set.disjoint_left]; rintro z hzQ ⟨S, hSW, rfl⟩
      have hcov := ht_cover hSW; simp only [Set.mem_iUnion] at hcov
      obtain ⟨F, hFt, hSU⟩ := hcov
      have hgt : ε < Φ S (eT.symm ⟨F, hFt⟩) := by
        change ε < listEval T (Fs (eT.symm ⟨F, hFt⟩)).val (fromWOT S)
        simp only [Fs, Equiv.apply_symm_apply]; exact hSU
      have hle : Φ S (eT.symm ⟨F, hFt⟩) ≤ ε := hzQ (eT.symm ⟨F, hFt⟩) (Set.mem_univ _)
      linarith
    obtain ⟨f, u, v, hfQ, huv, hfK⟩ := geometric_hahn_banach_closed_compact
      (convex_pi fun _ _ ↦ convex_Iic ε) (isClosed_set_pi fun _ _ ↦ isClosed_Iic)
      hK_conv (hSW_compact.image (continuous_pi fun j ↦ listEval_continuous_wot T (Fs j).val)) hdisj
    let w : Fin r → ℝ := fun j ↦ f (Pi.single j 1)
    have hf_eval (z : Fin r → ℝ) : f z = ∑ j : Fin r, w j * z j := by
      have hz : z = ∑ j : Fin r, z j • Pi.single j (1 : ℝ) := by ext k; simp [Pi.single_apply]
      conv_lhs => rw [hz]
      rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    have hw_nn (j : Fin r) : 0 ≤ w j := by
      by_contra hneg; push Not at hneg
      let s_big : ℝ := (|f (fun _ ↦ ε)| + |u| + 1) / (-w j)
      have hs_pos : 0 < s_big := div_pos (by positivity) (by linarith)
      let z : Fin r → ℝ := (fun _ ↦ ε) - s_big • Pi.single j 1
      have hzQ : z ∈ Q := fun k _ ↦ by
        simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Set.mem_Iic]
        split_ifs <;> linarith
      have hfz : f z = f (fun _ ↦ ε) - s_big * w j := by
        simp [z, map_sub, map_smul, smul_eq_mul, w]
      have hcalc : -(s_big * w j) = |f (fun _ ↦ ε)| + |u| + 1 := by
        have hne : -w j ≠ 0 := by linarith
        dsimp [s_big]; rw [← mul_neg, div_mul_cancel₀ _ hne]
      linarith [hfQ z hzQ, neg_abs_le (f (fun _ ↦ ε)), le_abs_self u]
    have hsum_w_pos : 0 < ∑ j : Fin r, w j := by
      rcases eq_or_lt_of_le (Finset.sum_nonneg fun j _ ↦ hw_nn j) with hzero | hpos
      · exfalso
        have hw0 : ∀ j : Fin r, w j = 0 := fun j ↦
          (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ hw_nn k)).mp
            hzero.symm j (Finset.mem_univ j)
        have hf0 : ∀ z, f z = 0 := fun z ↦ by rw [hf_eval]; simp [hw0]
        obtain ⟨S₀, hS₀⟩ := hSset_ne
        have h1 := hfQ (fun _ ↦ ε) (fun _ _ ↦ le_rfl)
        have h2 := hfK (Φ (toWOT S₀)) ⟨toWOT S₀, ⟨S₀, hS₀, rfl⟩, rfl⟩
        rw [hf0] at h1 h2; linarith
      · exact hpos
    let lam : Fin r → ℝ := fun j ↦ w j / ∑ k : Fin r, w k
    have hlam_nn (j : Fin r) : 0 ≤ lam j := div_nonneg (hw_nn j) hsum_w_pos.le
    have hlam_sum : ∑ j : Fin r, lam j = 1 := by rw [← Finset.sum_div, div_self hsum_w_pos.ne']
    let Fstar : Y → B → List H_u := fun y b ↦
      (List.finRange r).flatMap fun j ↦
        ((Fs j).val y b).map fun x ↦ ((Real.sqrt (lam j) : ℝ) : ℂ) • x
    have hlist_scale (L : List H_u) (s : ℝ) (hs : 0 ≤ s) (A : H_u →L[ℂ] H_u) :
        ((L.map fun x ↦ ((Real.sqrt s : ℝ) : ℂ) • x).map
          fun x ↦ (⟪x, A x⟫_ℂ).re).sum = s * (L.map fun x ↦ (⟪x, A x⟫_ℂ).re).sum := by
      induction L with
      | nil => simp
      | cons _ _ ih =>
        simp only [List.map_cons, List.sum_cons, map_smul, inner_smul_left, inner_smul_right,
          Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt hs,
          re_ofReal_mul]
        linarith
    have hlist_norm_scale (L : List H_u) (s : ℝ) (hs : 0 ≤ s) :
        ((L.map fun x ↦ ((Real.sqrt s : ℝ) : ℂ) • x).map fun x ↦ ‖x‖ ^ 2).sum =
          s * (L.map fun x ↦ ‖x‖ ^ 2).sum := by
      induction L with
      | nil => simp
      | cons _ _ ih =>
        simp only [List.map_cons, List.sum_cons, norm_smul, mul_pow, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg s), Real.sq_sqrt hs]; linarith
    have hflat_sum (L : List (Fin r)) (g : Fin r → List H_u) (h : H_u → ℝ) :
        ((L.flatMap g).map h).sum = (L.map fun j ↦ ((g j).map h).sum).sum := by
      induction L with
      | nil => simp
      | cons _ _ ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
    refine ⟨Fstar, ?_, ?_⟩
    · unfold listNormSq
      calc ∑ y : Y, ∑ b : B, ((Fstar y b).map fun x ↦ ‖x‖ ^ 2).sum
        _ = ∑ y : Y, ∑ b : B, ∑ j : Fin r,
              lam j * (((Fs j).val y b).map fun x ↦ ‖x‖ ^ 2).sum :=
            Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun b _ ↦ by
              rw [hflat_sum, ← Fin.sum_univ_def]
              exact Finset.sum_congr rfl fun j _ ↦ hlist_norm_scale _ _ (hlam_nn j)
        _ = ∑ j : Fin r, lam j * listNormSq (Fs j).val := by
            conv_lhs => arg 2; ext y; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ by simp_rw [listNormSq, Finset.mul_sum]
        _ = nY := by simp_rw [fun j ↦ (Fs j).property, ← Finset.sum_mul, hlam_sum, one_mul]
    · intro S hS
      have heval_eq : listEval T Fstar S = ∑ j : Fin r, lam j * listEval T (Fs j).val S := by
        unfold listEval
        calc ∑ y : Y, ∑ b : B, ((Fstar y b).map fun x ↦ (⟪x, (T y b - S y) x⟫_ℂ).re).sum
          _ = ∑ y : Y, ∑ b : B, ∑ j : Fin r,
                lam j * (((Fs j).val y b).map fun x ↦ (⟪x, (T y b - S y) x⟫_ℂ).re).sum :=
              Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun b _ ↦ by
                rw [hflat_sum, ← Fin.sum_univ_def]
                exact Finset.sum_congr rfl fun j _ ↦ hlist_scale _ _ (hlam_nn j) _
          _ = ∑ j : Fin r, lam j * ∑ y : Y, ∑ b : B,
                (((Fs j).val y b).map fun x ↦ (⟪x, (T y b - S y) x⟫_ℂ).re).sum := by
              conv_lhs => arg 2; ext y; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun j _ ↦ by simp_rw [Finset.mul_sum]
      rw [heval_eq]
      have h1 : f (fun _ ↦ ε) < u := hfQ (fun _ ↦ ε) (fun _ _ ↦ le_rfl)
      have h2 : v < f (Φ (toWOT S)) := hfK (Φ (toWOT S)) ⟨toWOT S, ⟨S, hS, rfl⟩, rfl⟩
      have h3 : (∑ j : Fin r, w j) * ε < ∑ j : Fin r, w j * listEval T (Fs j).val S := by
        rw [hf_eval, ← Finset.sum_mul] at h1; rw [hf_eval] at h2; linarith
      calc ε = ((∑ j : Fin r, w j) * ε) / (∑ j : Fin r, w j) :=
            (mul_div_cancel_left₀ ε hsum_w_pos.ne').symm
        _ < (∑ j : Fin r, w j * listEval T (Fs j).val S) / (∑ j : Fin r, w j) :=
            div_lt_div_of_pos_right h3 hsum_w_pos
        _ = ∑ j : Fin r, lam j * listEval T (Fs j).val S := by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by dsimp [lam]; ring

private lemma not_case1_of_wep_compression {H H_u Y B : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H_u] [InnerProductSpace ℂ H_u] [CompleteSpace H_u]
    [Fintype Y] [Fintype B] [Nonempty Y]
    (T : Y → B → H_u →L[ℂ] H_u) (hT_sa : ∀ y b, IsSelfAdjoint (T y b))
    (F : Y → B → H →L[ℂ] H) (hF : IsCompletePVMSystem H F) (ξ : H) (hξ : ‖ξ‖ = 1)
    (Ψ : (H_u →L[ℂ] H_u) →ₗ[ℂ] (H →L[ℂ] H))
    (hΨ1 : Ψ 1 = 1) (hΨ_mono : ∀ X Y : H_u →L[ℂ] H_u, X ≤ Y → Ψ X ≤ Ψ Y)
    (hΨ_comm : ∀ (X : H_u →L[ℂ] H_u) (y : Y) (b : B), Ψ X * F y b = F y b * Ψ X)
    {c ε : ℝ}
    (hε_lt : c + ε < ∑ y : Y, ∑ b : B, (⟪ξ, (Ψ (T y b) * F y b) ξ⟫_ℂ).re)
    (S : Y → H_u →L[ℂ] H_u) (hS_sa : ∀ y, IsSelfAdjoint (S y))
    (hS_sum : ∑ y : Y, S y ≤ (c : ℂ) • 1)
    (hcase1 : ∀ G : Y → B → List H_u,
      listNormSq G = (Fintype.card Y : ℝ) → listEval T G S ≤ ε) : False := by
  classical
  let nY : ℝ := (Fintype.card Y : ℝ)
  have hnY_pos : 0 < nY := Nat.cast_pos.mpr Fintype.card_pos
  have hT_le_S (y : Y) (b : B) : T y b ≤ S y + ((ε / nY : ℝ) : ℂ) • 1 := by
    rw [isSelfAdjoint_le_iff_re_inner (hT_sa y b) ((hS_sa y).add (isSelfAdjoint_ofReal_smul_one _))]
    intro v; rw [add_apply, inner_add_right, Complex.add_re, re_inner_ofReal_smul_one]
    by_cases hv : v = 0
    · simp [hv]
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u : H_u := ((Real.sqrt nY / ‖v‖ : ℝ) : ℂ) • v
      have hu_norm : ‖u‖ ^ 2 = nY := by
        rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          div_pow, Real.sq_sqrt hnY_pos.le, div_mul_cancel₀ _ (pow_ne_zero 2 hvn.ne')]
      let G : Y → B → List H_u := fun y' b' ↦ if y' = y ∧ b' = b then [u] else []
      have hGe := hcase1 G (by
        unfold listNormSq
        rw [Finset.sum_eq_single y
              (fun y' _ hy' ↦ Finset.sum_eq_zero fun b' _ ↦ by simp [G, hy']) (by simp),
            Finset.sum_eq_single b (fun b' _ hb' ↦ by simp [G, hb']) (by simp)]
        simp [G, hu_norm, nY])
      have hGval : listEval T G S = (nY / ‖v‖ ^ 2) * (⟪v, (T y b - S y) v⟫_ℂ).re := by
        unfold listEval
        rw [Finset.sum_eq_single y
              (fun y' _ hy' ↦ Finset.sum_eq_zero fun b' _ ↦ by simp [G, hy']) (by simp),
            Finset.sum_eq_single b (fun b' _ hb' ↦ by simp [G, hb']) (by simp)]
        simp only [G, and_self, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero, u, map_smul, inner_smul_left, inner_smul_right,
          Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul]
        rw [show (Real.sqrt nY / ‖v‖) * (Real.sqrt nY / ‖v‖) = nY / ‖v‖ ^ 2 by
          rw [div_mul_div_comm, Real.mul_self_sqrt hnY_pos.le, sq], re_ofReal_mul]
      rw [hGval] at hGe
      have hmul := mul_le_mul_of_nonneg_left hGe (div_nonneg (sq_pos_of_pos hvn).le hnY_pos.le)
      have h1 : (‖v‖ ^ 2 / nY) * ((nY / ‖v‖ ^ 2) * (⟪v, (T y b - S y) v⟫_ℂ).re) =
          (⟪v, (T y b - S y) v⟫_ℂ).re := by field_simp
      rw [h1, sub_apply, inner_sub_right, Complex.sub_re] at hmul
      linarith [show (‖v‖ ^ 2 / nY) * ε = (ε / nY) * ‖v‖ ^ 2 by ring]
  have hterm (y : Y) (b : B) :
      (⟪ξ, (Ψ (T y b) * F y b) ξ⟫_ℂ).re ≤
        (⟪ξ, (Ψ (S y) * F y b) ξ⟫_ℂ).re + (ε / nY) * (⟪ξ, F y b ξ⟫_ℂ).re := by
    let D : H →L[ℂ] H := Ψ (S y + ((ε / nY : ℝ) : ℂ) • 1) - Ψ (T y b)
    have hD_pos := ContinuousLinearMap.nonneg_iff_isPositive.mp
      (sub_nonneg.mpr (hΨ_mono _ _ (hT_le_S y b)))
    have hcomm_D : D * F y b = F y b * D := by dsimp [D]; rw [sub_mul, mul_sub, hΨ_comm, hΨ_comm]
    have hproj := hF.1 y b
    have hinner : ⟪ξ, (D * F y b) ξ⟫_ℂ = ⟪F y b ξ, D (F y b ξ)⟫_ℂ := by
      calc ⟪ξ, (D * F y b) ξ⟫_ℂ
        _ = ⟪ξ, (D * (F y b * F y b)) ξ⟫_ℂ := by rw [hproj.isIdempotentElem.eq]
        _ = ⟪ξ, (F y b * D * F y b) ξ⟫_ℂ := by rw [← mul_assoc, hcomm_D]
        _ = ⟪ξ, (F y b).adjoint (D (F y b ξ))⟫_ℂ := by
            rw [← ContinuousLinearMap.star_eq_adjoint, hproj.isSelfAdjoint.star_eq]; rfl
        _ = ⟪F y b ξ, D (F y b ξ)⟫_ℂ := ContinuousLinearMap.adjoint_inner_right _ _ _
    have hre_nn : 0 ≤ (⟪ξ, (D * F y b) ξ⟫_ℂ).re := by
      rw [hinner]; exact (Complex.nonneg_iff.mp (hD_pos.inner_nonneg_right (F y b ξ))).1
    have hD_exp : D * F y b =
        Ψ (S y) * F y b + ((ε / nY : ℝ) : ℂ) • F y b - Ψ (T y b) * F y b := by
      change (Ψ (S y + ((ε / nY : ℝ) : ℂ) • 1) - Ψ (T y b)) * F y b = _
      rw [map_add, Ψ.map_smul, hΨ1, sub_mul, add_mul, smul_mul_assoc, one_mul]
    rw [hD_exp, sub_apply, add_apply, smul_apply, inner_sub_right, inner_add_right,
      inner_smul_right, Complex.sub_re, Complex.add_re, re_ofReal_mul] at hre_nn
    linarith
  have hsum_b (y : Y) :
      ∑ b : B, (⟪ξ, (Ψ (T y b) * F y b) ξ⟫_ℂ).re ≤
        (⟪ξ, Ψ (S y) ξ⟫_ℂ).re + ε / nY := by
    calc ∑ b : B, (⟪ξ, (Ψ (T y b) * F y b) ξ⟫_ℂ).re
      _ ≤ (∑ b : B, (⟪ξ, (Ψ (S y) * F y b) ξ⟫_ℂ).re) +
            (ε / nY) * ∑ b : B, (⟪ξ, F y b ξ⟫_ℂ).re := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun b _ ↦ hterm y b
      _ = (⟪ξ, Ψ (S y) ξ⟫_ℂ).re + (ε / nY) * 1 := by
          congr 1
          · rw [← Complex.re_sum, ← inner_sum, ← sum_apply, ← Finset.mul_sum,
              hF.2.2 y, mul_one]
          · congr 1
            rw [← Complex.re_sum, ← inner_sum, ← sum_apply, hF.2.2 y,
              one_apply_eq_self, inner_self_eq_norm_sq_to_K, hξ]; simp
      _ = (⟪ξ, Ψ (S y) ξ⟫_ℂ).re + ε / nY := by ring
  have hΨ_re : (⟪ξ, Ψ (∑ y : Y, S y) ξ⟫_ℂ).re ≤ c := by
    have hle : Ψ (∑ y : Y, S y) ≤ (c : ℂ) • 1 := by
      have h := hΨ_mono _ _ hS_sum; rwa [Ψ.map_smul, hΨ1] at h
    have hnn := (Complex.nonneg_iff.mp
      ((ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr hle)).inner_nonneg_right ξ)).1
    rw [sub_apply, inner_sub_right, Complex.sub_re, re_inner_ofReal_smul_one, hξ] at hnn; linarith
  have hsum_y : ∑ y : Y, ∑ b : B, (⟪ξ, (Ψ (T y b) * F y b) ξ⟫_ℂ).re ≤ c + ε := by
    calc _ ≤ ∑ y : Y, ((⟪ξ, Ψ (S y) ξ⟫_ℂ).re + ε / nY) :=
          Finset.sum_le_sum fun y _ ↦ hsum_b y
      _ = (⟪ξ, Ψ (∑ y : Y, S y) ξ⟫_ℂ).re + ε := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            map_sum, sum_apply, inner_sum, Complex.re_sum, mul_div_cancel₀ _ hnY_pos.ne']
      _ ≤ c + ε := by linarith
  linarith

end WOTMinimax

/-! ### Finite-Dimensional Trace, Spectral Padding, and Bell Density Separation -/

section FiniteDimTraceAndPadding

private def rankOneCLM {d : ℕ} (w : Espace d) : EndE d :=
  ContinuousLinearMap.smulRight (InnerProductSpace.toDual ℂ (Espace d) w) w

private lemma rankOneCLM_nonneg {d : ℕ} (w : Espace d) : 0 ≤ rankOneCLM w := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  intro x
  have h : ⟪rankOneCLM w x, x⟫_ℂ = ((‖⟪w, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    change ⟪⟪w, x⟫_ℂ • w, x⟫_ℂ = _
    rw [inner_smul_left, ← inner_conj_symm w x, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq]
  rw [h, RCLike.re_to_complex, Complex.ofReal_re]
  exact ⟨rfl, sq_nonneg _⟩

private def euclTrace {d : ℕ} (X : EndE d) : ℂ :=
  ∑ i : Fin d, ⟪PiLp.single 2 i (1 : ℂ), X (PiLp.single 2 i (1 : ℂ))⟫_ℂ

private lemma euclTrace_add {d : ℕ} (X Y : EndE d) :
    euclTrace (X + Y) = euclTrace X + euclTrace Y := by simp [euclTrace, Finset.sum_add_distrib]

private lemma euclTrace_sub {d : ℕ} (X Y : EndE d) :
    euclTrace (X - Y) = euclTrace X - euclTrace Y := by simp [euclTrace, Finset.sum_sub_distrib]

private lemma euclTrace_smul {d : ℕ} (c : ℂ) (X : EndE d) :
    euclTrace (c • X) = c * euclTrace X := by simp [euclTrace, Finset.mul_sum]

private lemma euclTrace_sum {d : ℕ} {ι : Type*} (s : Finset ι) (X : ι → EndE d) :
    euclTrace (∑ i ∈ s, X i) = ∑ i ∈ s, euclTrace (X i) := by
  classical
  exact Finset.induction_on s (by simp [euclTrace]) fun a t hat ih ↦ by
    rw [Finset.sum_insert hat, Finset.sum_insert hat, euclTrace_add, ih]

private lemma euclTrace_zero {d : ℕ} : euclTrace (0 : EndE d) = 0 := by simp [euclTrace]

private lemma euclTrace_mul_rankOne {d : ℕ} (X : EndE d) (w : Espace d) :
    euclTrace (X * rankOneCLM w) = ⟪w, X w⟫_ℂ := by
  unfold euclTrace
  let e : Fin d → Espace d := fun i ↦ PiLp.single 2 i (1 : ℂ)
  have hw : w = ∑ i : Fin d, ⟪e i, w⟫_ℂ • e i := by
    ext j; simp [e, PiLp.inner_apply, Pi.single_apply]
  calc ∑ i : Fin d, ⟪e i, (X * rankOneCLM w) (e i)⟫_ℂ
    _ = ∑ i : Fin d, ⟪⟪e i, w⟫_ℂ • e i, X w⟫_ℂ := Finset.sum_congr rfl fun i _ ↦ by
        change ⟪e i, X (⟪w, e i⟫_ℂ • w)⟫_ℂ = _
        rw [map_smul, inner_smul_right, inner_smul_left, inner_conj_symm]
    _ = ⟪w, X w⟫_ℂ := by rw [← sum_inner, ← hw]

private lemma euclTrace_eq_sum_orthonormalBasis {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℂ (Espace d)) (X : EndE d) :
    euclTrace X = ∑ k : Fin d, ⟪b k, X (b k)⟫_ℂ := by
  let e : Fin d → Espace d := fun i ↦ PiLp.single 2 i (1 : ℂ)
  have hb_exp (k : Fin d) : b k = ∑ i : Fin d, ⟪e i, b k⟫_ℂ • e i := by
    ext j; simp [e, PiLp.inner_apply, Pi.single_apply]
  have h1 (k : Fin d) : ⟪b k, X (b k)⟫_ℂ =
      ∑ i : Fin d, ∑ j : Fin d, ⟪b k, e i⟫_ℂ * ⟪e j, b k⟫_ℂ * ⟪e i, X (e j)⟫_ℂ := by
    conv_lhs => rw [hb_exp k]
    rw [sum_inner, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left, inner_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, inner_smul_right, inner_conj_symm]; ring
  simp_rw [h1]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
  have hsum_j (j : Fin d) :
      (∑ k : Fin d, ⟪b k, e i⟫_ℂ * ⟪e j, b k⟫_ℂ * ⟪e i, X (e j)⟫_ℂ) =
        ⟪e j, e i⟫_ℂ * ⟪e i, X (e j)⟫_ℂ := by
    rw [← Finset.sum_mul]; congr 1; conv_rhs => rw [(b.sum_repr' (e i)).symm]
    rw [inner_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [inner_smul_right]
  simp_rw [hsum_j]; rw [Finset.sum_eq_single i]
  · simp [e]
  · intro j _ hji; simp [show ⟪e j, e i⟫_ℂ = 0 by simp [e, PiLp.inner_apply, hji]]
  · simp

private lemma euclTrace_mul_nonneg {d : ℕ} {X Y : EndE d} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    0 ≤ (euclTrace (X * Y)).re := by
  have hYsym : Y.toLinearMap.IsSymmetric := hY.isSelfAdjoint.isSymmetric
  let hn : Module.finrank ℂ (Espace d) = d := finrank_euclideanSpace_fin
  let b := hYsym.eigenvectorBasis hn; let lam := hYsym.eigenvalues hn
  rw [euclTrace_eq_sum_orthonormalBasis b, Complex.re_sum]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  have hYk : Y (b k) = (lam k : ℂ) • b k := hYsym.apply_eigenvectorBasis hn k
  have hlam_nn : 0 ≤ lam k := by
    have hnn := (isSelfAdjoint_nonneg_iff_re_inner hY.isSelfAdjoint).mp hY (b k)
    rwa [hYk, inner_smul_right, orthonormal_inner_self b.orthonormal k, mul_one,
      Complex.ofReal_re] at hnn
  change 0 ≤ (⟪b k, X (Y (b k))⟫_ℂ).re
  rw [hYk, map_smul, inner_smul_right, re_ofReal_mul]
  exact mul_nonneg hlam_nn ((isSelfAdjoint_nonneg_iff_re_inner hX.isSelfAdjoint).mp hX (b k))

private lemma euclTrace_mul_le_mul_of_le {d : ℕ} {X₁ X₂ Y : EndE d}
    (hX : X₁ ≤ X₂) (hY : 0 ≤ Y) : (euclTrace (X₁ * Y)).re ≤ (euclTrace (X₂ * Y)).re := by
  have h := euclTrace_mul_nonneg (sub_nonneg.mpr hX) hY
  rwa [sub_mul, euclTrace_sub, Complex.sub_re, sub_nonneg] at h

private lemma euclTrace_nonneg_re {d : ℕ} {Y : EndE d} (hY : 0 ≤ Y) :
    0 ≤ (euclTrace Y).re := by
  simpa using euclTrace_mul_nonneg (zero_le_one (α := EndE d)) hY

private def diagBasisOp {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℂ (Espace d)) (f : Fin d → ℝ) : EndE d :=
  ∑ k : Fin d, (f k : ℂ) • rankOneCLM (b k)

private lemma diagBasisOp_apply_basis {d : ℕ} (b : OrthonormalBasis (Fin d) ℂ (Espace d))
    (f : Fin d → ℝ) (k : Fin d) : diagBasisOp b f (b k) = (f k : ℂ) • b k := by
  simp only [diagBasisOp, sum_apply, smul_apply]
  rw [Finset.sum_eq_single k]
  · change (f k : ℂ) • (⟪b k, b k⟫_ℂ • b k) = _
    rw [orthonormal_inner_self b.orthonormal k, one_smul]
  · intro j _ hjk; change (f j : ℂ) • (⟪b j, b k⟫_ℂ • b j) = _
    rw [b.orthonormal.2 hjk, zero_smul, smul_zero]
  · simp

private lemma diagBasisOp_isSelfAdjoint {d : ℕ} (b : OrthonormalBasis (Fin d) ℂ (Espace d))
    (f : Fin d → ℝ) : IsSelfAdjoint (diagBasisOp b f) :=
  isSelfAdjoint_finset_sum _ _ fun k _ ↦
    isSelfAdjoint_ofReal_smul _ (rankOneCLM_nonneg (b k)).isSelfAdjoint

private lemma diagBasisOp_nonneg {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℂ (Espace d)) {f : Fin d → ℝ}
    (hf : ∀ k, 0 ≤ f k) : 0 ≤ diagBasisOp b f :=
  Finset.sum_nonneg fun k _ ↦
    smul_nonneg (Complex.zero_le_real.mpr (hf k)) (rankOneCLM_nonneg (b k))

private lemma norm_diagBasisOp_le {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℂ (Espace d)) {f : Fin d → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ k, |f k| ≤ C) : ‖diagBasisOp b f‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ ?_
  have hAv : diagBasisOp b f v = ∑ k : Fin d, ((f k : ℂ) * ⟪b k, v⟫_ℂ) • b k := by
    conv_lhs => rw [(b.sum_repr' v).symm]
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [map_smul, diagBasisOp_apply_basis, smul_smul, mul_comm]
  have hrepr (k : Fin d) : b.repr (diagBasisOp b f v) k = (f k : ℂ) * b.repr v k := by
    rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply, hAv, inner_sum]
    rw [Finset.sum_eq_single k]
    · rw [inner_smul_right, orthonormal_inner_self b.orthonormal k, mul_one]
    · intro j _ hjk; rw [inner_smul_right, b.orthonormal.2 hjk.symm, mul_zero]
    · simp
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg v))).mp ?_
  rw [← b.repr.norm_map (diagBasisOp b f v), ← b.repr.norm_map v, mul_pow,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [hrepr k, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (abs_nonneg _) hC).mpr (hf k)) (sq_nonneg _)

private lemma exists_finDim_compression {H_u X Y A B : Type*}
    [NormedAddCommGroup H_u] [InnerProductSpace ℂ H_u] [CompleteSpace H_u]
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Nonempty Y]
    (W : X → Y → A → B → ℝ) (c M ε : ℝ)
    (P_u : X → A → H_u →L[ℂ] H_u)
    (hP_nn : ∀ x a, 0 ≤ P_u x a) (hP_sum : ∀ x, ∑ a : A, P_u x a = 1)
    (C_T : ℝ)
    (hT_norm : ∀ y b, ‖∑ x : X, ∑ a : A, (W x y a b : ℂ) • P_u x a‖ ≤ C_T)
    (hM_c : 2 * |c| ≤ M) (F : Y → B → List H_u) (hFn : listNormSq F = (Fintype.card Y : ℝ))
    (hcase2 : ∀ S : Y → H_u →L[ℂ] H_u,
      (∀ y, ‖S y‖ ≤ |c| + (Fintype.card Y : ℝ) * M) → (∀ y, IsSelfAdjoint (S y)) →
      (∀ y, ((-M : ℝ) : ℂ) • 1 ≤ S y) → (∑ y : Y, S y ≤ (c : ℂ) • 1) →
      ε < listEval (fun y b ↦ ∑ x : X, ∑ a : A, (W x y a b : ℂ) • P_u x a) F S) :
    ∃ (d : ℕ) (_ : 1 ≤ d) (A_op : X → A → EndE d) (F_d : Y → B → EndE d),
      (∀ x a, 0 ≤ A_op x a) ∧ (∀ x, ∑ a : A, A_op x a = 1) ∧
      (∀ y b, 0 ≤ F_d y b) ∧
      (∑ y : Y, ∑ b : B, (euclTrace (F_d y b)).re = (Fintype.card Y : ℝ)) ∧
      (∀ y b, ‖∑ x : X, ∑ a : A, (W x y a b : ℂ) • A_op x a‖ ≤ C_T) ∧
      (∀ R : Y → EndE d, (∀ y, IsSelfAdjoint (R y)) →
        ∑ y : Y, R y = 0 → (∀ y, ‖R y‖ ≤ M / 2) →
        ε < (∑ y : Y, ∑ b : B, (euclTrace
            ((∑ x : X, ∑ a : A, (W x y a b : ℂ) • A_op x a) * F_d y b)).re) - c -
          ∑ y : Y, (euclTrace (R y * (∑ b : B, F_d y b))).re) := by
  classical
  let T : Y → B → H_u →L[ℂ] H_u :=
    fun y b ↦ ∑ x : X, ∑ a : A, (W x y a b : ℂ) • P_u x a
  let nY : ℝ := (Fintype.card Y : ℝ)
  have hnY_pos : 0 < nY := Nat.cast_pos.mpr Fintype.card_pos
  have hnY1 : (1 : ℝ) ≤ nY := Nat.one_le_cast.mpr Fintype.card_pos
  let Vset : Finset H_u :=
    Finset.univ.biUnion fun y ↦ Finset.univ.biUnion fun b ↦ (F y b).toFinset
  let H₀ : Submodule ℂ H_u := Submodule.span ℂ (Vset : Set H_u)
  have hV_mem {y : Y} {b : B} {v : H_u} (hv : v ∈ F y b) : v ∈ H₀ :=
    Submodule.subset_span (Finset.mem_biUnion.mpr ⟨y, Finset.mem_univ y,
      Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, List.mem_toFinset.mpr hv⟩⟩)
  have _ : FiniteDimensional ℂ H₀ := FiniteDimensional.span_of_finite ℂ Vset.finite_toSet
  let d : ℕ := Module.finrank ℂ H₀
  have hd_pos : 1 ≤ d := by
    by_contra h0
    have _ : Subsingleton H₀ := Module.finrank_zero_iff.mp (by omega : d = 0)
    have hzero : listNormSq F = 0 := Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun b _ ↦
      List.sum_eq_zero fun r hr ↦ by
        rcases List.mem_map.mp hr with ⟨v, hv, rfl⟩
        have hv0 : v = 0 := congrArg Subtype.val (Subsingleton.elim (⟨v, hV_mem hv⟩ : H₀) 0)
        simp [hv0]
    linarith
  let b₀ : OrthonormalBasis (Fin d) ℂ H₀ := stdOrthonormalBasis ℂ H₀
  let J : Espace d →L[ℂ] H_u :=
    H₀.subtypeL ∘L b₀.repr.symm.toLinearIsometry.toContinuousLinearMap
  have hJ_iso (u : Espace d) : ‖J u‖ = ‖u‖ := by
    change ‖((b₀.repr.symm u : H₀) : H_u)‖ = ‖u‖
    rw [Submodule.norm_coe, b₀.repr.symm.norm_map]
  have hJ_norm : ‖J‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [hJ_iso, one_mul]
  have hJ_adj_norm : ‖J.adjoint‖ ≤ 1 := by rw [LinearIsometryEquiv.norm_map]; exact hJ_norm
  have hJ_adj_J : J.adjoint ∘L J = 1 := by
    ext1 u; apply ext_inner_left ℂ; intro w
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, one_apply_eq_self]
    exact b₀.repr.symm.inner_map_map w u
  have hJ_proj {v : H_u} (hv : v ∈ H₀) : J (J.adjoint v) = v := by
    have hJu : J (b₀.repr ⟨v, hv⟩) = v := by
      change ((b₀.repr.symm (b₀.repr ⟨v, hv⟩) : H₀) : H_u) = v; simp
    conv_lhs => rw [← hJu]
    have h1 : J.adjoint (J (b₀.repr ⟨v, hv⟩)) = b₀.repr ⟨v, hv⟩ := congr($hJ_adj_J _)
    rw [h1, hJu]
  let A_op : X → A → EndE d := fun x a ↦ J.adjoint ∘L P_u x a ∘L J
  let T_d : Y → B → EndE d := fun y b ↦ J.adjoint ∘L T y b ∘L J
  have hTd_eq (y : Y) (b : B) : T_d y b = ∑ x : X, ∑ a : A, (W x y a b : ℂ) • A_op x a := by
    ext1 u; simp only [T_d, T, A_op, ContinuousLinearMap.comp_apply, sum_apply, smul_apply,
      map_sum, map_smul]
  let F_d : Y → B → EndE d := fun y b ↦ ((F y b).map fun v ↦ rankOneCLM (J.adjoint v)).sum
  have htr_Fd (y : Y) (b : B) (X : EndE d) :
      euclTrace (X * F_d y b) =
        ((F y b).map fun v ↦ ⟪J.adjoint v, X (J.adjoint v)⟫_ℂ).sum := by
    dsimp [F_d]; induction F y b with
    | nil => simp [euclTrace_zero]
    | cons _ _ ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, euclTrace_add, euclTrace_mul_rankOne, ih]
  have htr_Fd_one (y : Y) (b : B) :
      (euclTrace (F_d y b)).re = ((F y b).map fun v ↦ ‖v‖ ^ 2).sum := by
    have h1 := htr_Fd y b 1; rw [one_mul] at h1; rw [h1]
    have hsub : ∀ L : List H_u, (∀ v ∈ L, v ∈ H₀) →
        ((L.map fun v ↦ ⟪J.adjoint v, (1 : EndE d) (J.adjoint v)⟫_ℂ).sum).re =
        (L.map fun v ↦ ‖v‖ ^ 2).sum := fun L hL ↦ by
      induction L with
      | nil => simp
      | cons v _ ih =>
        rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, Complex.add_re,
          ih fun w hw ↦ hL w (by simp [hw])]
        have hvn : ‖J.adjoint v‖ = ‖v‖ := by
          rw [← hJ_iso (J.adjoint v), hJ_proj (hL v (by simp))]
        rw [show (⟪J.adjoint v, (1 : EndE d) (J.adjoint v)⟫_ℂ).re = ‖v‖ ^ 2 by
          rw [one_apply_eq_self, inner_self_eq_norm_sq_to_K, hvn]; simp [sq, Complex.mul_re]]
    exact hsub (F y b) fun v hv ↦ hV_mem hv
  refine ⟨d, hd_pos, A_op, F_d, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x a
    have hpos := ContinuousLinearMap.nonneg_iff_isPositive.mp (hP_nn x a)
    rw [ContinuousLinearMap.isPositive_iff_complex] at hpos
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
    intro u; rw [show ⟪A_op x a u, u⟫_ℂ = ⟪P_u x a (J u), J u⟫_ℂ from
      ContinuousLinearMap.adjoint_inner_left J _ _]; exact hpos (J u)
  · intro x; ext1 u; rw [sum_apply, one_apply_eq_self]
    calc ∑ a : A, J.adjoint (P_u x a (J u)) = J.adjoint ((∑ a : A, P_u x a) (J u)) := by
          rw [← map_sum, ← sum_apply]
      _ = u := by rw [hP_sum x, one_apply_eq_self]; exact congr($hJ_adj_J u)
  · intro y b; dsimp [F_d]; induction F y b with
    | nil => simp
    | cons _ _ ih =>
      simp only [List.map_cons, List.sum_cons]; exact add_nonneg (rankOneCLM_nonneg _) ih
  · simp_rw [htr_Fd_one]; exact hFn
  · intro y b; rw [← hTd_eq y b]
    have hCT : 0 ≤ C_T := (norm_nonneg _).trans (hT_norm y b)
    calc ‖J.adjoint ∘L T y b ∘L J‖
      _ ≤ ‖J.adjoint‖ * (‖T y b‖ * ‖J‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ 1 * (C_T * 1) := mul_le_mul hJ_adj_norm
          (mul_le_mul (hT_norm y b) hJ_norm (norm_nonneg _) hCT) (by positivity) zero_le_one
      _ = C_T := by ring
  · intro R hR_sa hR_sum hR_norm
    let S : Y → H_u →L[ℂ] H_u :=
      fun y ↦ ((c / nY : ℝ) : ℂ) • 1 + J ∘L R y ∘L J.adjoint
    have hJRJ_sa (y : Y) : IsSelfAdjoint (J ∘L R y ∘L J.adjoint) := by
      rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
        ← ContinuousLinearMap.star_eq_adjoint, (hR_sa y).star_eq, ContinuousLinearMap.comp_assoc]
    have hS_sa (y : Y) : IsSelfAdjoint (S y) := (isSelfAdjoint_ofReal_smul_one _).add (hJRJ_sa y)
    have hM_nn : 0 ≤ M := by linarith [abs_nonneg c]
    have hJRJ_norm (y : Y) : ‖J ∘L R y ∘L J.adjoint‖ ≤ M / 2 := by
      calc _ ≤ ‖J‖ * (‖R y‖ * ‖J.adjoint‖) :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
        _ ≤ 1 * ((M / 2) * 1) := mul_le_mul hJ_norm
            (mul_le_mul (hR_norm y) hJ_adj_norm (norm_nonneg _) (by linarith))
            (by positivity) zero_le_one
        _ = M / 2 := by ring
    have hS_norm (y : Y) : ‖S y‖ ≤ |c| + nY * M := by
      have h1 : ‖((c / nY : ℝ) : ℂ) • (1 : H_u →L[ℂ] H_u)‖ ≤ |c| := by
        calc _ = |c / nY| * ‖(1 : H_u →L[ℂ] H_u)‖ := by
              rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ |c / nY| * 1 :=
              mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (abs_nonneg _)
          _ = |c| / nY := by rw [mul_one, abs_div, abs_of_pos hnY_pos]
          _ ≤ |c| := div_le_self (abs_nonneg c) hnY1
      exact (norm_add_le _ _).trans ((add_le_add h1 (hJRJ_norm y)).trans (by nlinarith))
    have hS_lo (y : Y) : ((-M : ℝ) : ℂ) • 1 ≤ S y := by
      have hlo := (real_smul_one_le_iff (-(M / 2)) (hJRJ_sa y)).mp
        (isSelfAdjoint_neg_norm_le (hJRJ_sa y) (hJRJ_norm y)).1
      have hc_lo : -(M / 2) ≤ c / nY := (abs_le.mp (by
        rw [abs_div, abs_of_pos hnY_pos]
        exact (div_le_self (abs_nonneg c) hnY1).trans (by linarith) : |c / nY| ≤ M / 2)).1
      rw [real_smul_one_le_iff (-M) (hS_sa y)]; intro v
      have hsplit : (⟪v, S y v⟫_ℂ).re =
          (c / nY) * ‖v‖ ^ 2 + (⟪v, (J ∘L R y ∘L J.adjoint) v⟫_ℂ).re := by
        change (⟪v, (((c / nY : ℝ) : ℂ) • (1 : H_u →L[ℂ] H_u)) v +
          (J ∘L R y ∘L J.adjoint) v⟫_ℂ).re = _
        rw [inner_add_right, Complex.add_re, re_inner_ofReal_smul_one]
      rw [hsplit]; nlinarith [hlo v, sq_nonneg ‖v‖]
    have hS_sum : ∑ y : Y, S y ≤ (c : ℂ) • 1 := by
      rw [show ∑ y : Y, S y = (c : ℂ) • 1 by
        simp only [S, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ← Complex.ofReal_natCast,
          ← Complex.ofReal_mul]
        have h2 : ∑ y : Y, J ∘L R y ∘L J.adjoint = 0 := by
          ext1 v; rw [sum_apply, zero_apply]
          calc ∑ y : Y, J (R y (J.adjoint v)) = J ((∑ y : Y, R y) (J.adjoint v)) := by
                rw [← map_sum, ← sum_apply]
            _ = 0 := by rw [hR_sum]; simp
        rw [show (Fintype.card Y : ℝ) * (c / nY) = c from mul_div_cancel₀ c hnY_pos.ne',
          h2, add_zero]]
    have hgt := hcase2 S hS_norm hS_sa hS_lo hS_sum
    have hSJ (y : Y) : J.adjoint ∘L S y ∘L J = ((c / nY : ℝ) : ℂ) • 1 + R y := by
      ext1 u; simp only [S, ContinuousLinearMap.comp_apply, add_apply, smul_apply,
        one_apply_eq_self, map_add, map_smul]
      have hJu : J.adjoint (J u) = u := congr($hJ_adj_J u)
      rw [hJu, show J.adjoint (J (R y u)) = R y u from congr($hJ_adj_J _)]
    have hterm_eq (y : Y) (b : B) :
        ((F y b).map fun v ↦ (⟪v, (T y b - S y) v⟫_ℂ).re).sum =
          (euclTrace ((T_d y b - (((c / nY : ℝ) : ℂ) • 1 + R y)) * F_d y b)).re := by
      rw [htr_Fd]
      have hsub : ∀ L : List H_u, (∀ v ∈ L, v ∈ H₀) →
          (L.map fun v ↦ (⟪v, (T y b - S y) v⟫_ℂ).re).sum =
          ((L.map fun v ↦ ⟪J.adjoint v, (T_d y b -
            (((c / nY : ℝ) : ℂ) • 1 + R y)) (J.adjoint v)⟫_ℂ).sum).re := fun L hL ↦ by
        induction L with
        | nil => simp
        | cons v _ ih =>
          simp only [List.map_cons, List.sum_cons, Complex.add_re]; congr 1
          · congr 1; have hJv := hJ_proj (hL v (by simp))
            calc ⟪v, (T y b - S y) v⟫_ℂ
              _ = ⟪J (J.adjoint v), (T y b - S y) (J (J.adjoint v))⟫_ℂ := by rw [hJv]
              _ = ⟪J.adjoint v, J.adjoint ((T y b - S y) (J (J.adjoint v)))⟫_ℂ :=
                  (ContinuousLinearMap.adjoint_inner_right J _ _).symm
              _ = ⟪J.adjoint v,
                    (T_d y b - (((c / nY : ℝ) : ℂ) • 1 + R y)) (J.adjoint v)⟫_ℂ := by
                  rw [← hSJ y]; simp [T_d]
          · exact ih fun w hw ↦ hL w (by simp [hw])
      exact hsub (F y b) fun v hv ↦ hV_mem hv
    have heval_tr : listEval T F S =
        (∑ y : Y, ∑ b : B, (euclTrace (T_d y b * F_d y b)).re) - c -
        ∑ y : Y, (euclTrace (R y * (∑ b : B, F_d y b))).re := by
      unfold listEval
      simp_rw [hterm_eq, sub_mul, add_mul, euclTrace_sub, euclTrace_add, smul_mul_assoc, one_mul,
        euclTrace_smul, Complex.sub_re, Complex.add_re, re_ofReal_mul]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hmid : (c / nY) * (∑ y : Y, ∑ b : B, (euclTrace (F_d y b)).re) = c := by
        simp_rw [htr_Fd_one]; change (c / nY) * listNormSq F = c
        rw [hFn, div_mul_cancel₀ _ hnY_pos.ne']
      have hR_eq : ∑ y : Y, ∑ b : B, (euclTrace (R y * F_d y b)).re =
          ∑ y : Y, (euclTrace (R y * (∑ b : B, F_d y b))).re :=
        Finset.sum_congr rfl fun y _ ↦ by rw [Finset.mul_sum, euclTrace_sum, Complex.re_sum]
      linarith
    simp_rw [← hTd_eq]; linarith

private lemma exists_marginal_padded_separation {d : ℕ} {X Y A B : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Nonempty Y] [Nonempty B]
    (W : X → Y → A → B → ℝ) (c M ε C_T : ℝ) (hε : 0 < ε) (hCT_pos : 0 ≤ C_T)
    (hM_big : 8 * (C_T * (Fintype.card Y : ℝ) + |c|) ^ 2 < M * ε)
    (A_op : X → A → EndE d) (hA_nn : ∀ x a, 0 ≤ A_op x a)
    (F_d : Y → B → EndE d) (hFd_nn : ∀ y b, 0 ≤ F_d y b)
    (hFd_tr : ∑ y : Y, ∑ b : B, (euclTrace (F_d y b)).re = (Fintype.card Y : ℝ))
    (hTd_norm : ∀ y b, ‖∑ x : X, ∑ a : A, (W x y a b : ℂ) • A_op x a‖ ≤ C_T)
    (hlift : ∀ R : Y → EndE d, (∀ y, IsSelfAdjoint (R y)) → ∑ y : Y, R y = 0 →
      (∀ y, ‖R y‖ ≤ M / 2) →
      ε < (∑ y : Y, ∑ b : B, (euclTrace
          ((∑ x : X, ∑ a : A, (W x y a b : ℂ) • A_op x a) * F_d y b)).re) - c -
        ∑ y : Y, (euclTrace (R y * (∑ b : B, F_d y b))).re) :
    ∃ (ρ_tilde : EndE d) (F_tilde : Y → B → EndE d),
      0 ≤ ρ_tilde ∧ (euclTrace ρ_tilde).re = 1 ∧
      (∀ y b, 0 ≤ F_tilde y b) ∧ (∀ y, ∑ b : B, F_tilde y b = ρ_tilde) ∧
      c < ∑ x : X, ∑ y : Y, ∑ a : A, ∑ b : B,
        W x y a b * (euclTrace (A_op x a * F_tilde y b)).re := by
  classical
  let T_d : Y → B → EndE d := fun y b ↦ ∑ x : X, ∑ a : A, (W x y a b : ℂ) • A_op x a
  let nY : ℝ := (Fintype.card Y : ℝ)
  have hnY_pos : 0 < nY := Nat.cast_pos.mpr Fintype.card_pos
  have hM_pos : 0 < M :=
    pos_of_mul_pos_left ((by positivity : (0 : ℝ) ≤ _).trans_lt hM_big) hε.le
  have hTd_sa (y : Y) (b : B) : IsSelfAdjoint (T_d y b) :=
    isSelfAdjoint_finset_sum _ _ fun x _ ↦ isSelfAdjoint_finset_sum _ _ fun a _ ↦
      isSelfAdjoint_ofReal_smul _ (hA_nn x a).isSelfAdjoint
  let ρ : Y → EndE d := fun y ↦ ∑ b : B, F_d y b
  have hρ_nn (y : Y) : 0 ≤ ρ y := Finset.sum_nonneg fun b _ ↦ hFd_nn y b
  let ρbar : EndE d := ((nY⁻¹ : ℝ) : ℂ) • ∑ y, ρ y
  have hρbar_nn : 0 ≤ ρbar := smul_nonneg (Complex.zero_le_real.mpr (inv_nonneg.mpr hnY_pos.le))
    (Finset.sum_nonneg fun y _ ↦ hρ_nn y)
  have htr_ρ_sum : ∑ y : Y, (euclTrace (ρ y)).re = nY := by
    simp_rw [ρ, euclTrace_sum, Complex.re_sum]; exact hFd_tr
  have htr_ρbar : (euclTrace ρbar).re = 1 := by
    rw [euclTrace_smul, euclTrace_sum, re_ofReal_mul, Complex.re_sum, htr_ρ_sum,
      inv_mul_cancel₀ hnY_pos.ne']
  let D : Y → EndE d := fun y ↦ ρ y - ρbar
  have hD_sa (y : Y) : IsSelfAdjoint (D y) := (hρ_nn y).isSelfAdjoint.sub hρbar_nn.isSelfAdjoint
  have hD_sum : ∑ y : Y, D y = 0 := by
    simp only [D, ρbar, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    rw [show (Fintype.card Y : ℝ) * nY⁻¹ = 1 from mul_inv_cancel₀ hnY_pos.ne',
      Complex.ofReal_one, one_smul, sub_self]
  let Val_orig : ℝ := ∑ y : Y, ∑ b : B, (euclTrace (T_d y b * F_d y b)).re
  have hVal_gt : c + ε < Val_orig := by
    have h0 := hlift (fun _ ↦ 0) (fun _ ↦ by rw [IsSelfAdjoint, star_zero]) (by simp)
      (fun _ ↦ by simp; linarith)
    simp only [zero_mul, euclTrace_zero, Complex.zero_re, Finset.sum_const_zero, sub_zero] at h0
    linarith
  have hVal_le : Val_orig ≤ C_T * nY := by
    calc Val_orig ≤ ∑ y : Y, ∑ b : B, (euclTrace (((C_T : ℝ) : ℂ) • 1 * F_d y b)).re :=
          Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun b _ ↦
            euclTrace_mul_le_mul_of_le (isSelfAdjoint_neg_norm_le (hTd_sa y b) (hTd_norm y b)).2
              (hFd_nn y b)
      _ = C_T * nY := by
          simp only [smul_mul_assoc, one_mul, euclTrace_smul, re_ofReal_mul, ← Finset.mul_sum]
          rw [hFd_tr]
  let hn : Module.finrank ℂ (Espace d) = d := finrank_euclideanSpace_fin
  let eigB : Y → OrthonormalBasis (Fin d) ℂ (Espace d) :=
    fun y ↦ (hD_sa y).isSymmetric.eigenvectorBasis hn
  let eigL : Y → Fin d → ℝ := fun y ↦ (hD_sa y).isSymmetric.eigenvalues hn
  let U : Y → EndE d :=
    fun y ↦ diagBasisOp (eigB y) (fun k ↦ if 0 ≤ eigL y k then 1 else -1)
  let Dpos : Y → EndE d := fun y ↦ diagBasisOp (eigB y) (fun k ↦ max (eigL y k) 0)
  have hU_sa (y : Y) : IsSelfAdjoint (U y) := diagBasisOp_isSelfAdjoint _ _
  have hU_norm (y : Y) : ‖U y‖ ≤ 1 := norm_diagBasisOp_le _ zero_le_one fun k ↦ by
    split_ifs <;> norm_num
  have hDpos_nn (y : Y) : 0 ≤ Dpos y := diagBasisOp_nonneg _ fun k ↦ le_max_right _ _
  have hD_apply_eig (y : Y) (k : Fin d) : D y (eigB y k) = (eigL y k : ℂ) • eigB y k :=
    (hD_sa y).isSymmetric.apply_eigenvectorBasis hn k
  have hD_le_Dpos (y : Y) : D y ≤ Dpos y := by
    rw [isSelfAdjoint_le_iff_re_inner (hD_sa y) (hDpos_nn y).isSelfAdjoint]; intro v
    have hinner_diag (g : Fin d → ℝ) (A : EndE d)
        (hA : ∀ k, A (eigB y k) = (g k : ℂ) • eigB y k) :
        (⟪v, A v⟫_ℂ).re = ∑ k : Fin d, g k * ‖⟪eigB y k, v⟫_ℂ‖ ^ 2 := by
      conv_lhs => rw [((eigB y).sum_repr' v).symm]
      rw [sum_inner, map_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_smul_left, inner_sum, Finset.sum_eq_single k]
      · rw [map_smul, hA k, smul_smul, inner_smul_right,
          orthonormal_inner_self (eigB y).orthonormal k, mul_one,
          show (starRingEnd ℂ) ⟪eigB y k, v⟫_ℂ * (⟪eigB y k, v⟫_ℂ * (g k : ℂ)) =
            (g k : ℂ) * ((starRingEnd ℂ) ⟪eigB y k, v⟫_ℂ * ⟪eigB y k, v⟫_ℂ) by ring,
          ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, re_ofReal_mul,
          Complex.ofReal_re]
      · intro j _ hjk
        rw [map_smul, hA j, smul_smul, inner_smul_right, (eigB y).orthonormal.2 hjk.symm, mul_zero]
      · simp
    rw [hinner_diag (eigL y) (D y) (hD_apply_eig y),
      hinner_diag (fun k ↦ max (eigL y k) 0) (Dpos y) fun k ↦ diagBasisOp_apply_basis _ _ k]
    exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  have htr_Dpos_le_UD (y : Y) : (euclTrace (Dpos y)).re ≤ (euclTrace (U y * D y)).re := by
    rw [euclTrace_eq_sum_orthonormalBasis (eigB y), euclTrace_eq_sum_orthonormalBasis (eigB y),
      Complex.re_sum, Complex.re_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have h1 : Dpos y (eigB y k) = ((max (eigL y k) 0 : ℝ) : ℂ) • eigB y k :=
      diagBasisOp_apply_basis _ _ k
    have h2 : (U y * D y) (eigB y k) =
        (((if 0 ≤ eigL y k then (1 : ℝ) else -1) * eigL y k : ℝ) : ℂ) • eigB y k := by
      change U y (D y (eigB y k)) = _
      rw [hD_apply_eig y k, map_smul, diagBasisOp_apply_basis, smul_smul, mul_comm,
        Complex.ofReal_mul]
    rw [h1, h2, inner_smul_right, inner_smul_right, orthonormal_inner_self (eigB y).orthonormal k,
      mul_one, mul_one, Complex.ofReal_re, Complex.ofReal_re]
    split_ifs with h
    · rw [max_eq_left h]; linarith
    · push Not at h; rw [max_eq_right h.le]; linarith
  let Ubar : EndE d := ((nY⁻¹ : ℝ) : ℂ) • ∑ y : Y, U y
  have hUbar_sa : IsSelfAdjoint Ubar :=
    isSelfAdjoint_ofReal_smul _ (isSelfAdjoint_finset_sum _ _ fun y _ ↦ hU_sa y)
  have hUbar_norm : ‖Ubar‖ ≤ 1 := by
    calc ‖Ubar‖ = nY⁻¹ * ‖∑ y : Y, U y‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnY_pos.le)]
      _ ≤ nY⁻¹ * ∑ _y : Y, (1 : ℝ) := mul_le_mul_of_nonneg_left
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ ↦ hU_norm y))
          (inv_nonneg.mpr hnY_pos.le)
      _ = 1 := by simp [nY]
  let R : Y → EndE d := fun y ↦ ((M / 4 : ℝ) : ℂ) • (U y - Ubar)
  have hR_sum : ∑ y : Y, R y = 0 := by
    simp only [R, ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℂ, Ubar, smul_smul, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul]
    rw [show nY⁻¹ * (Fintype.card Y : ℝ) = 1 from inv_mul_cancel₀ hnY_pos.ne',
      Complex.ofReal_one, one_smul, sub_self, smul_zero]
  have hR_bound := hlift R (fun y ↦ isSelfAdjoint_ofReal_smul _ ((hU_sa y).sub hUbar_sa))
    hR_sum fun y ↦ by
      calc ‖R y‖ = (M / 4) * ‖U y - Ubar‖ := by
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        _ ≤ (M / 4) * (1 + 1) := mul_le_mul_of_nonneg_left
            ((norm_sub_le _ _).trans (add_le_add (hU_norm y) hUbar_norm)) (by linarith)
        _ = M / 2 := by ring
  have hR_trace : ∑ y : Y, (euclTrace (R y * ρ y)).re =
      (M / 4) * ∑ y : Y, (euclTrace (U y * D y)).re := by
    have h1 : ∑ y : Y, euclTrace (R y * ρ y) = ∑ y : Y, euclTrace (R y * D y) := by
      have hz : ∑ y : Y, euclTrace (R y * ρbar) = 0 := by
        rw [← euclTrace_sum, ← Finset.sum_mul, hR_sum, zero_mul, euclTrace_zero]
      simp only [D, mul_sub, euclTrace_sub, Finset.sum_sub_distrib, hz, sub_zero]
    have h2 : ∑ y : Y, euclTrace (R y * D y) =
        ((M / 4 : ℝ) : ℂ) * ∑ y : Y, euclTrace (U y * D y) := by
      have hz : ∑ y : Y, euclTrace (Ubar * D y) = 0 := by
        rw [← euclTrace_sum, ← Finset.mul_sum, hD_sum, mul_zero, euclTrace_zero]
      simp only [R, smul_mul_assoc, sub_mul, euclTrace_smul, euclTrace_sub, ← Finset.mul_sum,
        Finset.sum_sub_distrib, hz, sub_zero]
    rw [← Complex.re_sum, h1, h2, re_ofReal_mul, Complex.re_sum]
  let δ_sum : ℝ := ∑ y : Y, (euclTrace (Dpos y)).re
  have hδ_nn : 0 ≤ δ_sum := Finset.sum_nonneg fun y _ ↦ euclTrace_nonneg_re (hDpos_nn y)
  have hδ_bound : M * δ_sum ≤ 4 * (C_T * nY + |c|) := by
    have h1 : δ_sum ≤ ∑ y : Y, (euclTrace (U y * D y)).re :=
      Finset.sum_le_sum fun y _ ↦ htr_Dpos_le_UD y
    have h2 : (M / 4) * ∑ y : Y, (euclTrace (U y * D y)).re ≤ C_T * nY + |c| := by
      linarith [hR_bound, hR_trace, hVal_le, neg_le_abs c]
    have h3 := mul_le_mul_of_nonneg_left h1 hM_pos.le
    linarith only [h2, h3]
  let ρ₀ : EndE d := ρbar + ∑ y : Y, Dpos y
  have hρ₀_nn : 0 ≤ ρ₀ := add_nonneg hρbar_nn (Finset.sum_nonneg fun y _ ↦ hDpos_nn y)
  let Z : ℝ := (euclTrace ρ₀).re
  have hZ_eq : Z = 1 + δ_sum := by
    dsimp [Z, ρ₀]; rw [euclTrace_add, euclTrace_sum, Complex.add_re, htr_ρbar, Complex.re_sum]
  have hZ_pos : 0 < Z := by linarith
  let Δ : Y → EndE d := fun y ↦ ρ₀ - ρ y
  have hΔ_nn (y : Y) : 0 ≤ Δ y := by
    rw [show Δ y = (Dpos y - D y) + ∑ y' ∈ Finset.univ.erase y, Dpos y' by
      have hser := (Finset.add_sum_erase Finset.univ Dpos (Finset.mem_univ y)).symm
      dsimp [Δ, ρ₀, D]; rw [hser]; abel]
    exact add_nonneg (sub_nonneg.mpr (hD_le_Dpos y)) (Finset.sum_nonneg fun y' _ ↦ hDpos_nn y')
  have htr_Δ_sum : ∑ y : Y, (euclTrace (Δ y)).re = nY * δ_sum := by
    simp only [Δ, euclTrace_sub, Complex.sub_re, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, htr_ρ_sum]
    change nY * Z - nY = nY * δ_sum; rw [hZ_eq]; ring
  obtain ⟨b₀⟩ := ‹Nonempty B›
  let F' : Y → B → EndE d := fun y b ↦ if b = b₀ then F_d y b + Δ y else F_d y b
  have hF'_nn (y : Y) (b : B) : 0 ≤ F' y b := by
    dsimp [F']; split_ifs
    · exact add_nonneg (hFd_nn y b) (hΔ_nn y)
    · exact hFd_nn y b
  have hF'_sum (y : Y) : ∑ b : B, F' y b = ρ₀ := by
    calc ∑ b : B, F' y b = ∑ b : B, (F_d y b + if b = b₀ then Δ y else 0) :=
          Finset.sum_congr rfl fun b _ ↦ by dsimp [F']; split_ifs <;> simp
      _ = ρ y + Δ y := by rw [Finset.sum_add_distrib]; simp [ρ]
      _ = ρ₀ := add_sub_cancel _ _
  let ρ_tilde : EndE d := ((Z⁻¹ : ℝ) : ℂ) • ρ₀
  let F_tilde : Y → B → EndE d := fun y b ↦ ((Z⁻¹ : ℝ) : ℂ) • F' y b
  refine ⟨ρ_tilde, F_tilde,
    smul_nonneg (Complex.zero_le_real.mpr (inv_nonneg.mpr hZ_pos.le)) hρ₀_nn,
    by rw [euclTrace_smul, re_ofReal_mul]; exact inv_mul_cancel₀ hZ_pos.ne',
    fun y b ↦ smul_nonneg (Complex.zero_le_real.mpr (inv_nonneg.mpr hZ_pos.le)) (hF'_nn y b),
    fun y ↦ by simp only [F_tilde, ← Finset.smul_sum, hF'_sum]; rfl, ?_⟩
  have hVal_new_eq :
      (∑ x : X, ∑ y : Y, ∑ a : A, ∑ b : B,
        W x y a b * (euclTrace (A_op x a * F_tilde y b)).re) =
      Z⁻¹ * (Val_orig + ∑ y : Y, (euclTrace (T_d y b₀ * Δ y)).re) := by
    have h1 : (∑ x : X, ∑ y : Y, ∑ a : A, ∑ b : B,
          W x y a b * (euclTrace (A_op x a * F_tilde y b)).re) =
        ∑ y : Y, ∑ b : B, (euclTrace (T_d y b * F_tilde y b)).re := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      dsimp only [T_d]; rw [Finset.sum_mul, euclTrace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_mul, euclTrace_sum, Complex.re_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [smul_mul_assoc, euclTrace_smul, re_ofReal_mul]
    rw [h1]
    have h2 (y : Y) (b : B) :
        (euclTrace (T_d y b * F_tilde y b)).re = Z⁻¹ * (euclTrace (T_d y b * F' y b)).re := by
      simp only [F_tilde, mul_smul_comm, euclTrace_smul, re_ofReal_mul]
    simp_rw [h2, ← Finset.mul_sum]; congr 1
    have h3 (y : Y) : ∑ b : B, (euclTrace (T_d y b * F' y b)).re =
        (∑ b : B, (euclTrace (T_d y b * F_d y b)).re) + (euclTrace (T_d y b₀ * Δ y)).re := by
      have hsplit (b : B) : (euclTrace (T_d y b * F' y b)).re =
          (euclTrace (T_d y b * F_d y b)).re +
          if b = b₀ then (euclTrace (T_d y b * Δ y)).re else 0 := by
        dsimp [F']; split_ifs <;> simp [mul_add, euclTrace_add]
      simp_rw [hsplit, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [h3, Finset.sum_add_distrib]; rfl
  rw [hVal_new_eq]
  have hΔ_low : -(C_T * nY * δ_sum) ≤ ∑ y : Y, (euclTrace (T_d y b₀ * Δ y)).re := by
    have h1 (y : Y) : -(C_T * (euclTrace (Δ y)).re) ≤ (euclTrace (T_d y b₀ * Δ y)).re := by
      have h := euclTrace_mul_le_mul_of_le
        (isSelfAdjoint_neg_norm_le (hTd_sa y b₀) (hTd_norm y b₀)).1 (hΔ_nn y)
      simp only [smul_mul_assoc, one_mul, euclTrace_smul, re_ofReal_mul] at h; linarith
    calc -(C_T * nY * δ_sum) = -(C_T * (nY * δ_sum)) := by ring
      _ = ∑ y : Y, -(C_T * (euclTrace (Δ y)).re) := by
          rw [← htr_Δ_sum, Finset.mul_sum, Finset.sum_neg_distrib]
      _ ≤ ∑ y : Y, (euclTrace (T_d y b₀ * Δ y)).re := Finset.sum_le_sum fun y _ ↦ h1 y
  have herr : (C_T * nY + |c|) * δ_sum < ε / 2 := by
    have hnn : 0 ≤ C_T * nY + |c| := by positivity
    have hmul : M * ((C_T * nY + |c|) * δ_sum) < M * (ε / 2) :=
      calc M * ((C_T * nY + |c|) * δ_sum)
          = (C_T * nY + |c|) * (M * δ_sum) := by ring
        _ ≤ (C_T * nY + |c|) * (4 * (C_T * nY + |c|)) :=
            mul_le_mul_of_nonneg_left hδ_bound hnn
        _ = 4 * (C_T * nY + |c|) ^ 2 := by ring
        _ < M * (ε / 2) := by
            have h8 : 8 * (C_T * nY + |c|) ^ 2 < M * ε := hM_big
            linarith only [h8]
    exact lt_of_mul_lt_mul_left hmul hM_pos.le
  have hZc : Z * c < Val_orig + ∑ y : Y, (euclTrace (T_d y b₀ * Δ y)).re := by
    have h1 : c * δ_sum ≤ |c| * δ_sum := mul_le_mul_of_nonneg_right (le_abs_self c) hδ_nn
    rw [hZ_eq]; linarith only [hVal_gt, hΔ_low, herr, h1, hε]
  have hmul := mul_lt_mul_of_pos_left hZc (inv_pos.mpr hZ_pos)
  rwa [inv_mul_cancel_left₀ hZ_pos.ne'] at hmul

/-- Given a unital $C^*$-algebra `D` with Lance's WEP, a representation `π_D` carrying a lifted
Alice POVM `d_lift` commuting with a complete Bob PVM `F` on finite alphabets (`Y`, `B` nonempty),
and a unit vector `ξ` strictly violating a real Bell bound `c`, produces a finite-dimensional
(`1 ≤ d`) density-matrix POVM model `(A_op, ρ_tilde, F_tilde)` still strictly violating `c`. -/
theorem exists_finDim_bell_density_of_wep
    {D H X Y A B : Type} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Nonempty Y] [Nonempty B]
    (hWEP : HasLanceWEP D) (π_D : D →⋆ₐ[ℂ] (H →L[ℂ] H))
    (d_lift : X → A → D) (hd_nn : ∀ x a, 0 ≤ d_lift x a)
    (hd_sum : ∀ x, ∑ a : A, d_lift x a = 1)
    (F : Y → B → H →L[ℂ] H) (hF : IsCompletePVMSystem H F) (ξ : H) (hξ : ‖ξ‖ = 1)
    (hcomm : ∀ a y b, π_D a * F y b = F y b * π_D a)
    (W : X → Y → A → B → ℝ) (c : ℝ)
    (hviol : c < ∑ x : X, ∑ y : Y, ∑ a : A, ∑ b : B,
      W x y a b * (⟪ξ, (π_D (d_lift x a) * F y b) ξ⟫_ℂ).re) :
    ∃ (d : ℕ) (_ : 1 ≤ d)
      (A_op : X → A → EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))
      (ρ_tilde : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))
      (F_tilde : Y → B → EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)),
      (∀ x a, 0 ≤ A_op x a) ∧ (∀ x, ∑ a : A, A_op x a = 1) ∧
      0 ≤ ρ_tilde ∧
      (∑ i : Fin d,
        ⟪PiLp.single 2 i (1 : ℂ), ρ_tilde (PiLp.single 2 i (1 : ℂ))⟫_ℂ).re = 1 ∧
      (∀ y b, 0 ≤ F_tilde y b) ∧ (∀ y, ∑ b : B, F_tilde y b = ρ_tilde) ∧
      c < ∑ x : X, ∑ y : Y, ∑ a : A, ∑ b : B,
        W x y a b * (∑ i : Fin d, ⟪PiLp.single 2 i (1 : ℂ),
          (A_op x a * F_tilde y b) (PiLp.single 2 i (1 : ℂ))⟫_ℂ).re := by
  classical
  obtain ⟨H_u, _, _, _, π_u, Ψ, hΨ1, hΨ_mono, hΨ_fix, hΨ_comm⟩ :=
    exists_wep_compression hWEP π_D F hcomm
  let P_u : X → A → H_u →L[ℂ] H_u := fun x a ↦ π_u (d_lift x a)
  have hP_nn (x : X) (a : A) : 0 ≤ P_u x a := map_nonneg π_u (hd_nn x a)
  have hP_sum (x : X) : ∑ a : A, P_u x a = 1 := by simp only [P_u, ← map_sum, hd_sum x, map_one]
  let T : Y → B → H_u →L[ℂ] H_u :=
    fun y b ↦ ∑ x : X, ∑ a : A, (W x y a b : ℂ) • P_u x a
  have hT_sa (y : Y) (b : B) : IsSelfAdjoint (T y b) :=
    isSelfAdjoint_finset_sum _ _ fun x _ ↦ isSelfAdjoint_finset_sum _ _ fun a _ ↦
      isSelfAdjoint_ofReal_smul _ (hP_nn x a).isSelfAdjoint
  let C_T : ℝ := ∑ x : X, ∑ y : Y, ∑ a : A, ∑ b : B, |W x y a b| * ‖P_u x a‖
  have hCT_nn : 0 ≤ C_T := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  have hT_norm (y : Y) (b : B) : ‖T y b‖ ≤ C_T := by
    calc ‖T y b‖ ≤ ∑ x : X, ∑ a : A, ‖(W x y a b : ℂ) • P_u x a‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ norm_sum_le _ _)
      _ = ∑ x : X, ∑ a : A, |W x y a b| * ‖P_u x a‖ := Finset.sum_congr rfl fun x _ ↦
          Finset.sum_congr rfl fun a _ ↦ by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ x : X, ∑ a : A, ∑ b' : B, |W x y a b'| * ‖P_u x a‖ :=
          Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun a _ ↦
            Finset.single_le_sum (f := fun b' ↦ |W x y a b'| * ‖P_u x a‖)
              (fun _ _ ↦ by positivity) (Finset.mem_univ b)
      _ ≤ C_T := Finset.sum_le_sum fun x _ ↦
          Finset.single_le_sum (f := fun y' ↦ ∑ a : A, ∑ b' : B, |W x y' a b'| * ‖P_u x a‖)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
            (Finset.mem_univ y)
  have hsum_eq : ∑ y : Y, ∑ b : B, (⟪ξ, (Ψ (T y b) * F y b) ξ⟫_ℂ).re =
      ∑ x : X, ∑ y : Y, ∑ a : A, ∑ b : B,
        W x y a b * (⟪ξ, (π_D (d_lift x a) * F y b) ξ⟫_ℂ).re := by
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    conv_rhs => arg 2; ext x; rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp only [T]
    simp only [map_sum, LinearMap.map_smul, Finset.sum_mul, smul_mul_assoc, sum_apply, smul_apply,
      inner_sum, inner_smul_right, Complex.re_sum, re_ofReal_mul, P_u, hΨ_fix]
  let Val := ∑ x : X, ∑ y : Y, ∑ a : A, ∑ b : B,
    W x y a b * (⟪ξ, (π_D (d_lift x a) * F y b) ξ⟫_ℂ).re
  let ε : ℝ := (Val - c) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hviol)
  have hε_lt : c + ε < ∑ y : Y, ∑ b : B, (⟪ξ, (Ψ (T y b) * F y b) ξ⟫_ℂ).re := by
    rw [hsum_eq]; dsimp [ε, Val]; linarith
  let nY : ℝ := (Fintype.card Y : ℝ)
  let M : ℝ := max (2 * |c|) ((8 * (C_T * nY + |c|) ^ 2 + 1) / ε)
  have hM_c : 2 * |c| ≤ M := le_max_left _ _
  have hM_big : 8 * (C_T * nY + |c|) ^ 2 < M * ε := by
    have h1 : (8 * (C_T * nY + |c|) ^ 2 + 1) / ε ≤ M := le_max_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hε.le
    rw [div_mul_cancel₀ _ hε.ne'] at h2; linarith
  rcases wot_minimax_dichotomy T c M ε (by linarith [abs_nonneg c]) with
    ⟨S, ⟨-, hS_sa, -, hS_sum⟩, hcase1⟩ | ⟨F_list, hFn, hcase2⟩
  · exact (not_case1_of_wep_compression T hT_sa F hF ξ hξ Ψ hΨ1 hΨ_mono hΨ_comm
      hε_lt S hS_sa hS_sum hcase1).elim
  · obtain ⟨d, hd, A_op, F_d, hA_nn, hA_sum, hFd_nn, hFd_tr, hTd_norm, hlift⟩ :=
      exists_finDim_compression W c M ε P_u hP_nn hP_sum C_T hT_norm hM_c F_list hFn
        (fun S h1 h2 h3 h4 ↦ hcase2 S ⟨h1, h2, h3, h4⟩)
    obtain ⟨ρ_tilde, F_tilde, hρ_nn, hρ_tr, hF_nn, hF_sum, hgt⟩ :=
      exists_marginal_padded_separation W c M ε C_T hε hCT_nn hM_big A_op hA_nn F_d hFd_nn
        hFd_tr hTd_norm hlift
    exact ⟨d, hd, A_op, ρ_tilde, F_tilde, hA_nn, hA_sum, hρ_nn, hρ_tr, hF_nn, hF_sum, hgt⟩

end FiniteDimTraceAndPadding

end CStarAlgebra
