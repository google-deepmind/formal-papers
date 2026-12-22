module

public import PaperLib.Analysis.OperatorAlgebraClassification.TorusCompactStab
public import PaperLib.Analysis.OperatorAlgebraClassification.BottLoop
public import PaperLib.Analysis.OperatorAlgebraClassification.BottMap

/-!
# Concrete Toeplitz Operators on $\ell^2(\mathbb{N}, H)$

This module builds concrete Toeplitz operators $T_f \in \mathcal{B}(\ell^2(\mathbb{N}, H))$
for continuous loops $f \in \mathrm{LoopCStar}\, A$ acting via a $*$-representation
$\pi : A \to^{\star} \mathcal{B}(H)$, without introducing $L^2$-spaces or quotient $C^*$-algebras:

1. **Truncation and diagonal operators** on `HilbertSeq H`: `truncSeq`, `diagOp`, `diagRp`.
2. **Shift powers and Laurent Toeplitz operators**: `shiftPow`, `laurentLoop`, `laurentToeplitz`,
   with the Parseval operator-norm bound $\|T_p\| \le \|p\|_\infty$ and uniform Laurent
   approximation on `LoopCStar A`.
3. **Continuous Toeplitz operator** `toeplitzOp π : LoopCStar A → (HilbertSeq H →L[ℂ] HilbertSeq H)`
   obtained by Cauchy extension from Laurent polynomials, satisfying linearity, $*$-preservation,
   $\|T_f\| \le \|f\|_\infty$, multiplicativity modulo `compactSubalgebra π`, ideal absorption,
   and functoriality.

## Main declarations

- `CStarAlgebra.truncSeq`, `CStarAlgebra.diagOp`, `CStarAlgebra.diagRp`: finite truncations,
  bounded diagonal operators, and constant diagonal representations on `HilbertSeq H`.
- `CStarAlgebra.shiftPow`, `CStarAlgebra.laurentLoop`, `CStarAlgebra.laurentToeplitz`,
  `CStarAlgebra.phaseMulConst`: integer shift powers, Laurent polynomial loops, Laurent Toeplitz
  operators, and phase-shifted loops.
- `CStarAlgebra.norm_laurentToeplitz_le`, `CStarAlgebra.exists_laurentLoop_norm_sub_lt`: Parseval
  operator-norm bound and uniform Laurent density in `LoopCStar A`.
- `CStarAlgebra.toeplitzOp`, `CStarAlgebra.toeplitzOp_mul_sub_mem_compactSubalgebra`,
  `CStarAlgebra.toeplitzOp_comp_map`: continuous Toeplitz calculus, semi-multiplicativity and
  ideal absorption modulo `compactSubalgebra π`, and functoriality.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace
open Filter Topology

namespace CStarAlgebra

/-! ### Section 1: Truncation and Diagonal Operators on `HilbertSeq H` -/

section DiagAndTrunc

/-- Finite truncation $\xi \mapsto \sum_{k < M} V_k(\xi_k)$ on $\ell^2(\mathbb{N}, H)$. -/
noncomputable def truncSeq (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M : ℕ) (ξ : HilbertSeq H) : HilbertSeq H :=
  ∑ k ∈ Finset.range M, coordIncl H k (ξ k)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Coordinatewise evaluation of the finite truncation `truncSeq H M ξ`. -/
lemma truncSeq_apply (M : ℕ) (ξ : HilbertSeq H) (n : ℕ) :
    truncSeq H M ξ n = if n < M then ξ n else 0 := by
  classical
  have heval : ∀ (S : Finset ℕ) (f : ℕ → HilbertSeq H),
      (∑ k ∈ S, f k) n = ∑ k ∈ S, f k n := by
    intro S f
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, Finset.sum_insert ha, ih]
  change (∑ k ∈ Finset.range M, coordIncl H k (ξ k)) n = _
  rw [heval]
  by_cases hn : n < M
  · simp only [hn, ↓reduceIte]
    rw [Finset.sum_eq_single n]
    · simp [lp.single_apply]
    · intro k _ hkn
      simp [lp.single_apply, Ne.symm hkn]
    · intro hmem; exact absurd (Finset.mem_range.mpr hn) hmem
  · simp only [hn, ↓reduceIte]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkn : n ≠ k := fun h ↦ hn (h ▸ Finset.mem_range.mp hk)
    simp [lp.single_apply, hkn]

/-- The squared coordinate norms of `ξ : HilbertSeq H` sum to `‖ξ‖ ^ 2`. -/
lemma hasSum_norm_sq_hilbertSeq (ξ : HilbertSeq H) :
    HasSum (fun k : ℕ ↦ ‖ξ k‖ ^ 2) (‖ξ‖ ^ 2) := by
  have hpos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have h := lp.hasSum_norm hpos ξ
  simpa using h

/-- Every partial sum of squared coordinate norms is bounded by `‖ξ‖ ^ 2`. -/
lemma sum_norm_sq_le_norm_sq (M : ℕ) (ξ : HilbertSeq H) :
    ∑ k ∈ Finset.range M, ‖ξ k‖ ^ 2 ≤ ‖ξ‖ ^ 2 :=
  sum_le_hasSum (Finset.range M) (fun k _ ↦ sq_nonneg ‖ξ k‖) (hasSum_norm_sq_hilbertSeq ξ)

/-- Finite truncations `truncSeq H M ξ` converge to `ξ` in `HilbertSeq H` as `M → ∞`. -/
lemma tendsto_truncSeq (ξ : HilbertSeq H) :
    Tendsto (fun M ↦ truncSeq H M ξ) atTop (𝓝 ξ) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsum := (hasSum_norm_sq_hilbertSeq ξ).tendsto_sum_nat
  rw [Metric.tendsto_atTop] at hsum
  obtain ⟨N, hN⟩ := hsum (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, fun M hM ↦ ?_⟩
  have hdiff_sq : ‖ξ - truncSeq H M ξ‖ ^ 2 = ‖ξ‖ ^ 2 - ∑ k ∈ Finset.range M, ‖ξ k‖ ^ 2 := by
    have h1 := hasSum_norm_sq_hilbertSeq (ξ - truncSeq H M ξ)
    have h2 : HasSum (fun k : ℕ ↦ if k < M then ‖ξ k‖ ^ 2 else 0)
        (∑ k ∈ Finset.range M, ‖ξ k‖ ^ 2) := by
      have h2' : HasSum (fun k : ℕ ↦ ∑ j ∈ Finset.range M, if k = j then ‖ξ j‖ ^ 2 else 0)
          (∑ j ∈ Finset.range M, ‖ξ j‖ ^ 2) :=
        hasSum_sum fun j _ ↦ hasSum_ite_eq j (‖ξ j‖ ^ 2)
      refine h2'.congr_fun fun k ↦ ?_
      by_cases hk : k < M
      · simp only [hk, ↓reduceIte]
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk; simp [Ne.symm hjk]
        · intro hmem; exact absurd (Finset.mem_range.mpr hk) hmem
      · simp only [hk, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hkj : k ≠ j := fun h ↦ hk (h ▸ Finset.mem_range.mp hj)
        simp [hkj]
    have hadd := h1.add h2
    have hfun : (fun k : ℕ ↦ ‖(ξ - truncSeq H M ξ) k‖ ^ 2 +
        if k < M then ‖ξ k‖ ^ 2 else 0) = fun k ↦ ‖ξ k‖ ^ 2 := by
      ext k
      rw [FunLike.coe_sub, Pi.sub_apply, truncSeq_apply]
      by_cases hk : k < M <;> simp [hk]
    rw [hfun] at hadd
    have heq := hadd.unique (hasSum_norm_sq_hilbertSeq ξ)
    linarith
  have hlt : ‖ξ - truncSeq H M ξ‖ ^ 2 < ε ^ 2 := by
    have hdist := hN M hM
    rw [Real.dist_eq] at hdist
    have hle := sum_norm_sq_le_norm_sq M ξ
    rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hdist
    linarith
  rw [dist_comm, dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hlt

/-- Applying a uniformly bounded sequence of operators coordinatewise preserves `Memℓp · 2`. -/
lemma memℓp_diagOp {T : ℕ → (H →L[ℂ] H)} {C : ℝ} (hT : ∀ k, ‖T k‖ ≤ C)
    (ξ : HilbertSeq H) :
    Memℓp (fun k ↦ T k (ξ k)) 2 := by
  have hpos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  rw [memℓp_gen_iff hpos]
  have hsum : Summable (fun k ↦ C ^ 2 * ‖ξ k‖ ^ 2) :=
    (hasSum_norm_sq_hilbertSeq ξ).summable.mul_left (C ^ 2)
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hsum
  have h1 : ‖T k (ξ k)‖ ≤ C * ‖ξ k‖ :=
    le_trans (ContinuousLinearMap.le_opNorm (T k) (ξ k))
      (mul_le_mul_of_nonneg_right (hT k) (norm_nonneg _))
  have h2 : ‖T k (ξ k)‖ ^ 2 ≤ (C * ‖ξ k‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  simpa [mul_pow] using h2

/-- Bounded diagonal operator $\mathrm{diag}(T_0, T_1, \dots)$ on $\ell^2(\mathbb{N}, H)$. -/
noncomputable def diagOp (T : ℕ → (H →L[ℂ] H)) {C : ℝ} (hC : 0 ≤ C)
    (hT : ∀ k, ‖T k‖ ≤ C) : HilbertSeq H →L[ℂ] HilbertSeq H :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ ⟨fun k ↦ T k (ξ k), memℓp_diagOp hT ξ⟩
      map_add' := fun ξ η ↦ by ext k; exact map_add (T k) (ξ k) (η k)
      map_smul' := fun c ξ ↦ by ext k; exact map_smul (T k) c (ξ k) }
    C fun ξ ↦ by
      have h1 := hasSum_norm_sq_hilbertSeq ⟨fun k ↦ T k (ξ k), memℓp_diagOp hT ξ⟩
      have h2 := (hasSum_norm_sq_hilbertSeq ξ).mul_left (C ^ 2)
      have hle : ‖(⟨fun k ↦ T k (ξ k), memℓp_diagOp hT ξ⟩ : HilbertSeq H)‖ ^ 2 ≤
          (C * ‖ξ‖) ^ 2 := by
        rw [mul_pow]
        refine hasSum_le (fun k ↦ ?_) h1 h2
        have hle1 : ‖T k (ξ k)‖ ≤ C * ‖ξ k‖ :=
          le_trans (ContinuousLinearMap.le_opNorm (T k) (ξ k))
            (mul_le_mul_of_nonneg_right (hT k) (norm_nonneg _))
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hle1 2
      exact le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0)
        (mul_nonneg hC (norm_nonneg _)) hle

/-- Coordinatewise action of the bounded diagonal operator `diagOp`. -/
@[simp] lemma diagOp_apply (T : ℕ → (H →L[ℂ] H)) {C : ℝ} (hC : 0 ≤ C)
    (hT : ∀ k, ‖T k‖ ≤ C) (ξ : HilbertSeq H) (k : ℕ) :
    diagOp T hC hT ξ k = T k (ξ k) := rfl

/-- The operator norm of `diagOp T hC hT` is at most the uniform bound `C`. -/
lemma norm_diagOp_le (T : ℕ → (H →L[ℂ] H)) {C : ℝ} (hC : 0 ≤ C)
    (hT : ∀ k, ‖T k‖ ≤ C) : ‖diagOp T hC hT‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

/-- The adjoint of a bounded diagonal operator is the diagonal operator of adjoints. -/
lemma diagOp_star [CompleteSpace H] (T : ℕ → (H →L[ℂ] H)) {C : ℝ} (hC : 0 ≤ C)
    (hT : ∀ k, ‖T k‖ ≤ C) :
    star (diagOp T hC hT) =
      diagOp (fun k ↦ star (T k)) hC (fun k ↦ by rw [norm_star]; exact hT k) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro ξ η
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  change ⟪star (T k) (ξ k), η k⟫_ℂ = ⟪ξ k, T k (η k)⟫_ℂ
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

/-- Diagonal representation $a \mapsto \mathrm{diag}(\pi(a), \pi(a), \dots)$ on
$\ell^2(\mathbb{N}, H)$. -/
noncomputable def diagRp {A : Type*} [NonUnitalCStarAlgebra A] [CompleteSpace H]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) : A →⋆ₙₐ[ℂ] (HilbertSeq H →L[ℂ] HilbertSeq H) where
  toFun a := diagOp (fun _ ↦ π a) (norm_nonneg (π a)) (fun _ ↦ le_rfl)
  map_zero' := by ext ξ k; simp
  map_add' a b := by ext ξ k; simp [map_add]
  map_smul' c a := by ext ξ k; simp [map_smul]
  map_mul' a b := by ext ξ k; simp [map_mul]
  map_star' a := by
    change diagOp (fun _ ↦ π (star a)) _ _ = star (diagOp (fun _ ↦ π a) _ _)
    rw [diagOp_star]
    ext ξ k
    simp [map_star]

/-- Coordinatewise action of the constant diagonal representation `diagRp π a`. -/
@[simp] lemma diagRp_apply {A : Type*} [NonUnitalCStarAlgebra A] [CompleteSpace H]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (a : A) (ξ : HilbertSeq H) (k : ℕ) :
    diagRp π a ξ k = π a (ξ k) := rfl

/-- The constant diagonal representation of a unital representation maps `1` to `1`. -/
lemma diagRep_one {R : Type*} [CStarAlgebra R] [CompleteSpace H]
    (π : R →⋆ₐ[ℂ] (H →L[ℂ] H)) : diagRp π.toNonUnitalStarAlgHom 1 = 1 := by
  ext ξ k; simp

/-- The diagonal representation intertwines the coordinate inclusion `coordIncl H i`. -/
lemma diagRep_comp_coordIncl {A : Type*} [NonUnitalCStarAlgebra A] [CompleteSpace H]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (a : A) (i : ℕ) :
    (diagRp π a).comp (coordIncl H i) = (coordIncl H i).comp (π a) := by
  ext x k
  simp only [ContinuousLinearMap.comp_apply, diagRp_apply, coordIncl_apply, lp.single_apply]
  by_cases h : k = i
  · subst h; simp
  · simp [h]

/-- The unilateral shift `hilbertShift H` commutes with the diagonal representation `diagRp π a`. -/
lemma hilbertShift_comm_diagRep {A : Type*} [NonUnitalCStarAlgebra A] [CompleteSpace H]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (a : A) :
    hilbertShift H * diagRp π a = diagRp π a * hilbertShift H := by
  ext ξ k
  cases k with
  | zero =>
    change hilbertShift H (diagRp π a ξ) 0 = π a (hilbertShift H ξ 0)
    simp
  | succ m =>
    change hilbertShift H (diagRp π a ξ) (m + 1) = π a (hilbertShift H ξ (m + 1))
    simp

/-- The adjoint shift `star (hilbertShift H)` commutes with `diagRp π a`. -/
lemma star_hilbertShift_comm_diagRep {A : Type*} [NonUnitalCStarAlgebra A] [CompleteSpace H]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (a : A) :
    star (hilbertShift H) * diagRp π a = diagRp π a * star (hilbertShift H) := by
  ext ξ k
  change (star (hilbertShift H)) (diagRp π a ξ) k = π a ((star (hilbertShift H)) ξ k)
  rw [star_hilbertShift_apply, star_hilbertShift_apply, diagRp_apply]

private lemma mem_iSup_compactEmbed {A : Type*} [NonUnitalCStarAlgebra A] [CompleteSpace H]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) {y : HilbertSeq H →L[ℂ] HilbertSeq H}
    (hy : y ∈ ⨆ n : ℕ, (compactEmbed π (n + 1)).range) :
    ∃ (n : ℕ) (M : NonUnitalMatrix (n + 1) A), compactEmbed π (n + 1) M = y := by
  have hmono : Monotone (fun k : ℕ ↦ (compactEmbed π (k + 1)).range) := by
    intro k m hkm z ⟨M, hM⟩
    exact ⟨nonUnitalMatrixPad (Nat.add_le_add_right hkm 1) M, by
      rw [← hM]
      exact DFunLike.congr_fun
        (compactEmbed_comp_pad π (Nat.add_le_add_right hkm 1)) M⟩
  have hdir : Directed (· ≤ ·) (fun k : ℕ ↦ (compactEmbed π (k + 1)).range) := hmono.directed_le
  let U : NonUnitalStarSubalgebra ℂ (HilbertSeq H →L[ℂ] HilbertSeq H) :=
    { carrier := ⋃ k : ℕ, ((compactEmbed π (k + 1)).range : Set (HilbertSeq H →L[ℂ] HilbertSeq H))
      add_mem' := fun {u v} hu hv ↦ by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hv
        obtain ⟨m, him, hjm⟩ := hdir i j
        exact Set.mem_iUnion.mpr ⟨m, add_mem (him hi) (hjm hj)⟩
      zero_mem' := Set.mem_iUnion.mpr ⟨0, zero_mem (compactEmbed π 1).range⟩
      mul_mem' := fun {u v} hu hv ↦ by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hv
        obtain ⟨m, him, hjm⟩ := hdir i j
        exact Set.mem_iUnion.mpr ⟨m, mul_mem (him hi) (hjm hj)⟩
      smul_mem' := fun c {u} hu ↦ by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu
        exact Set.mem_iUnion.mpr ⟨i, SMulMemClass.smul_mem c hi⟩
      star_mem' := fun {u} hu ↦ by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu
        exact Set.mem_iUnion.mpr ⟨i, star_mem hi⟩ }
  have hle : (⨆ k : ℕ, (compactEmbed π (k + 1)).range) ≤ U :=
    iSup_le fun k _ hz ↦ Set.mem_iUnion.mpr ⟨k, hz⟩
  obtain ⟨n, M, hM⟩ := Set.mem_iUnion.mp (hle hy)
  exact ⟨n, M, hM⟩

/-- Left multiplication by `diagRp π a` preserves `compactSubalgebra π`. -/
lemma diagRep_mul_mem_compactSubalgebra {A : Type*} [NonUnitalCStarAlgebra A] [CompleteSpace H]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (a : A) {x : HilbertSeq H →L[ℂ] HilbertSeq H}
    (hx : x ∈ compactSubalgebra π) :
    diagRp π a * x ∈ compactSubalgebra π := by
  have hclosed : IsClosed {y : HilbertSeq H →L[ℂ] HilbertSeq H |
      diagRp π a * y ∈ compactSubalgebra π} :=
    (isClosed_compactSubalgebra π).preimage (continuous_const.mul continuous_id)
  refine closure_minimal (fun y hy ↦ ?_) hclosed hx
  obtain ⟨n, M, rfl⟩ := mem_iSup_compactEmbed π hy
  let M' : NonUnitalMatrix (n + 1) A :=
    ⟨CStarMatrix.ofMatrix (Matrix.of fun i j ↦
        Unitization.inr (a * (nonUnitalMatrixVal (n + 1) A M i j).snd)),
      fun i j ↦ by
        change unitizationFstHom A (Unitization.inr _) = 0; simp⟩
  have heq : diagRp π a * compactEmbed π (n + 1) M = compactEmbed π (n + 1) M' := by
    change diagRp π a * (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        (coordIncl H i.val).comp
          ((π (nonUnitalMatrixVal (n + 1) A M i j).snd).comp (coordEval H j.val))) =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        (coordIncl H i.val).comp
          ((π (nonUnitalMatrixVal (n + 1) A M' i j).snd).comp (coordEval H j.val))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (diagRp π a).comp ((coordIncl H i.val).comp
        ((π (nonUnitalMatrixVal (n + 1) A M i j).snd).comp (coordEval H j.val))) = _
    rw [← ContinuousLinearMap.comp_assoc, diagRep_comp_coordIncl,
      ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (π a)]
    have hmul : (π a).comp (π (nonUnitalMatrixVal (n + 1) A M i j).snd) =
        π (nonUnitalMatrixVal (n + 1) A M' i j).snd := by
      change π a * π (nonUnitalMatrixVal (n + 1) A M i j).snd =
        π (a * (nonUnitalMatrixVal (n + 1) A M i j).snd)
      exact (map_mul π _ _).symm
    rw [hmul]
  change diagRp π a * compactEmbed π (n + 1) M ∈ compactSubalgebra π
  rw [heq]
  exact NonUnitalStarSubalgebra.le_topologicalClosure _
    (le_iSup (fun k ↦ (compactEmbed π (k + 1)).range) n ⟨M', rfl⟩)

/-- Right multiplication by `diagRp π a` preserves `compactSubalgebra π`. -/
lemma mul_diagRep_mem_compactSubalgebra {A : Type*} [NonUnitalCStarAlgebra A] [CompleteSpace H]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (a : A) {x : HilbertSeq H →L[ℂ] HilbertSeq H}
    (hx : x ∈ compactSubalgebra π) :
    x * diagRp π a ∈ compactSubalgebra π := by
  have h1 := diagRep_mul_mem_compactSubalgebra π (star a) (star_mem hx)
  have h2 := star_mem h1
  simpa [star_mul, map_star] using h2

end DiagAndTrunc

/-! ### Section 2: Shift Powers, Laurent Polynomials, and the Parseval Norm Bound -/

section LaurentToeplitz

/-- Signed powers of the unilateral shift: $S^{[k]} = S^k$ for $k \ge 0$ and
$S^{[k]} = (S^*)^{-k}$ for $k < 0$. -/
noncomputable def shiftPow (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : ℤ → (HilbertSeq H →L[ℂ] HilbertSeq H)
  | Int.ofNat n => hilbertShift H ^ n
  | Int.negSucc n => star (hilbertShift H) ^ (n + 1)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The zeroth integer shift power is the identity operator. -/
@[simp] lemma shiftPow_zero : shiftPow H 0 = 1 := rfl

/-- The first integer shift power is the unilateral shift `hilbertShift H`. -/
@[simp] lemma shiftPow_one : shiftPow H 1 = hilbertShift H := by simp [shiftPow]

/-- Nonnegative integer shift powers agree with natural powers of `hilbertShift H`. -/
@[simp] lemma shiftPow_ofNat (n : ℕ) : shiftPow H (n : ℤ) = hilbertShift H ^ n := rfl

/-- Nonpositive integer shift powers agree with natural powers of `star (hilbertShift H)`. -/
lemma shiftPow_neg_ofNat (n : ℕ) : shiftPow H (-(n : ℤ)) = star (hilbertShift H) ^ n := by
  cases n with
  | zero => simp [shiftPow]
  | succ m => rfl

/-- Taking the adjoint of `shiftPow H k` negates the exponent `k`. -/
lemma shiftPow_star (k : ℤ) : star (shiftPow H k) = shiftPow H (-k) := by
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, shiftPow_ofNat, shiftPow_neg_ofNat, star_pow]
  | negSucc n =>
    have hneg : -(Int.negSucc n) = ((n + 1 : ℕ) : ℤ) := rfl
    rw [hneg, shiftPow_ofNat]
    change star (star (hilbertShift H) ^ (n + 1)) = hilbertShift H ^ (n + 1)
    rw [star_pow, star_star]

/-- Every integer shift power `shiftPow H k` commutes with `diagRp π a`. -/
lemma shiftPow_comm_diagRep {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (k : ℤ) (a : A) :
    shiftPow H k * diagRp π a = diagRp π a * shiftPow H k := by
  have hcomm_nat : ∀ (T : HilbertSeq H →L[ℂ] HilbertSeq H),
      T * diagRp π a = diagRp π a * T →
      ∀ n : ℕ, T ^ n * diagRp π a = diagRp π a * T ^ n := by
    intro T hT n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_assoc, ih, ← mul_assoc, hT, mul_assoc]
  cases k with
  | ofNat n => exact hcomm_nat (hilbertShift H) (hilbertShift_comm_diagRep π a) n
  | negSucc n =>
    exact hcomm_nat (star (hilbertShift H)) (star_hilbertShift_comm_diagRep π a) (n + 1)

/-- Left multiplication by `shiftPow H k` preserves `compactSubalgebra π`. -/
lemma shiftPow_mul_mem_compactSubalgebra {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (k : ℤ) {x : HilbertSeq H →L[ℂ] HilbertSeq H}
    (hx : x ∈ compactSubalgebra π) :
    shiftPow H k * x ∈ compactSubalgebra π := by
  cases k with
  | ofNat n =>
    induction n with
    | zero => simpa using hx
    | succ m ih =>
      change hilbertShift H ^ (m + 1) * x ∈ compactSubalgebra π
      rw [pow_succ', mul_assoc]
      exact hilbertShift_mul_mem_compactSubalgebra π ih
  | negSucc n =>
    have hstep : ∀ m : ℕ, star (hilbertShift H) ^ m * x ∈ compactSubalgebra π := by
      intro m
      induction m with
      | zero => simpa using hx
      | succ j ih =>
        rw [pow_succ', mul_assoc]
        exact star_hilbertShift_mul_mem_compactSubalgebra π ih
    exact hstep (n + 1)

/-- Right multiplication by `shiftPow H k` preserves `compactSubalgebra π`. -/
lemma mul_shiftPow_mem_compactSubalgebra {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (k : ℤ) {x : HilbertSeq H →L[ℂ] HilbertSeq H}
    (hx : x ∈ compactSubalgebra π) :
    x * shiftPow H k ∈ compactSubalgebra π := by
  have h1 := shiftPow_mul_mem_compactSubalgebra π (-k) (star_mem hx)
  have h2 := star_mem h1
  simpa [star_mul, shiftPow_star] using h2

private lemma star_hilbertShift_pow_mul_hilbertShift_pow (r k : ℕ) :
    star (hilbertShift H) ^ r * hilbertShift H ^ k = shiftPow H ((k : ℤ) - (r : ℤ)) := by
  induction r generalizing k with
  | zero => simp [shiftPow_ofNat]
  | succ r ih =>
    cases k with
    | zero =>
      rw [show ((0 : ℕ) : ℤ) - ((r + 1 : ℕ) : ℤ) = -((r + 1 : ℕ) : ℤ) by ring,
        shiftPow_neg_ofNat, pow_zero, mul_one]
    | succ k =>
      have hmid : star (hilbertShift H) ^ (r + 1) * hilbertShift H ^ (k + 1) =
          star (hilbertShift H) ^ r * hilbertShift H ^ k := by
        rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc (star (hilbertShift H)),
          star_hilbertShift_mul_self, one_mul]
      rw [hmid, ih k]
      congr 1; omega

private lemma hilbertShift_pow_mul_star_pow_sub_mem {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (a : A) (k r : ℕ) :
    (hilbertShift H ^ k * star (hilbertShift H) ^ r - shiftPow H ((k : ℤ) - (r : ℤ))) *
      diagRp π a ∈ compactSubalgebra π := by
  induction k generalizing r with
  | zero => simp [shiftPow_neg_ofNat]
  | succ k ih =>
    cases r with
    | zero =>
      rw [show (((k + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) = ((k + 1 : ℕ) : ℤ) by ring,
        shiftPow_ofNat, pow_zero, mul_one, sub_self, zero_mul]
      exact zero_mem _
    | succ r =>
      have hdecomp :
          hilbertShift H ^ (k + 1) * star (hilbertShift H) ^ (r + 1) =
            hilbertShift H ^ k * star (hilbertShift H) ^ r -
              hilbertShift H ^ k * ((coordIncl H 0).comp (coordEval H 0)) *
                star (hilbertShift H) ^ r := by
        calc hilbertShift H ^ (k + 1) * star (hilbertShift H) ^ (r + 1)
            = hilbertShift H ^ k * (hilbertShift H * star (hilbertShift H)) *
                star (hilbertShift H) ^ r := by
              rw [pow_succ, pow_succ']; simp only [mul_assoc]
          _ = hilbertShift H ^ k * (1 - (coordIncl H 0).comp (coordEval H 0)) *
                star (hilbertShift H) ^ r := by
              rw [hilbertShift_mul_star]
          _ = hilbertShift H ^ k * star (hilbertShift H) ^ r -
                hilbertShift H ^ k * ((coordIncl H 0).comp (coordEval H 0)) *
                  star (hilbertShift H) ^ r := by
              rw [mul_sub, sub_mul, mul_one]
      have hsub_eq : (((k + 1 : ℕ) : ℤ) - ((r + 1 : ℕ) : ℤ)) = (k : ℤ) - (r : ℤ) := by omega
      have hterm :
          (hilbertShift H ^ k * ((coordIncl H 0).comp (coordEval H 0)) *
            star (hilbertShift H) ^ r) * diagRp π a ∈ compactSubalgebra π := by
        have hcomm : star (hilbertShift H) ^ r * diagRp π a =
            diagRp π a * star (hilbertShift H) ^ r := by
          simpa [shiftPow_neg_ofNat] using shiftPow_comm_diagRep π (-(r : ℤ)) a
        have htop : ((coordIncl H 0).comp (coordEval H 0)) * diagRp π a =
            compactVal π (compactTopLeft π a) := by
          rw [compactVal_compactTopLeft]
          ext ξ n
          change (coordIncl H 0) ((diagRp π a ξ) 0) n = (coordIncl H 0) (π a (ξ 0)) n
          rfl
        have hrewrite :
            (hilbertShift H ^ k * ((coordIncl H 0).comp (coordEval H 0)) *
              star (hilbertShift H) ^ r) * diagRp π a =
            shiftPow H (k : ℤ) * (compactVal π (compactTopLeft π a) * shiftPow H (-(r : ℤ))) := by
          rw [shiftPow_ofNat, shiftPow_neg_ofNat, mul_assoc, hcomm, ← mul_assoc,
            mul_assoc (hilbertShift H ^ k), htop, mul_assoc]
        rw [hrewrite]
        exact shiftPow_mul_mem_compactSubalgebra π (k : ℤ)
          (mul_shiftPow_mem_compactSubalgebra π (-(r : ℤ)) (compactTopLeft π a).property)
      rw [hdecomp, hsub_eq]
      have hlin :
          (hilbertShift H ^ k * star (hilbertShift H) ^ r -
              hilbertShift H ^ k * ((coordIncl H 0).comp (coordEval H 0)) *
                star (hilbertShift H) ^ r -
              shiftPow H ((k : ℤ) - (r : ℤ))) * diagRp π a =
            (hilbertShift H ^ k * star (hilbertShift H) ^ r -
              shiftPow H ((k : ℤ) - (r : ℤ))) * diagRp π a -
            (hilbertShift H ^ k * ((coordIncl H 0).comp (coordEval H 0)) *
              star (hilbertShift H) ^ r) * diagRp π a := by
        rw [sub_right_comm, sub_mul]
      rw [hlin]
      exact sub_mem (ih r) hterm

/-- The shift-power product defect multiplied by `diagRp π a` lies in `compactSubalgebra π`. -/
lemma shiftPow_mul_sub_mem_compactSubalgebra {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (a : A) (k l : ℤ) :
    (shiftPow H k * shiftPow H l - shiftPow H (k + l)) * diagRp π a ∈ compactSubalgebra π := by
  cases k with
  | ofNat m =>
    cases l with
    | ofNat n =>
      have h : shiftPow H (Int.ofNat m) * shiftPow H (Int.ofNat n) =
          shiftPow H (Int.ofNat m + Int.ofNat n) := by
        change hilbertShift H ^ m * hilbertShift H ^ n = hilbertShift H ^ (m + n)
        rw [← pow_add]
      rw [h, sub_self, zero_mul]; exact zero_mem _
    | negSucc n =>
      have heq : (Int.ofNat m + Int.negSucc n : ℤ) = (m : ℤ) - ((n + 1 : ℕ) : ℤ) := by
        rw [Int.ofNat_eq_natCast]; omega
      rw [heq]
      exact hilbertShift_pow_mul_star_pow_sub_mem π a m (n + 1)
  | negSucc m =>
    cases l with
    | ofNat n =>
      have heq : (Int.negSucc m + Int.ofNat n : ℤ) = (n : ℤ) - ((m + 1 : ℕ) : ℤ) := by
        rw [Int.ofNat_eq_natCast]; omega
      rw [heq]
      change (star (hilbertShift H) ^ (m + 1) * hilbertShift H ^ n -
          shiftPow H ((n : ℤ) - ((m + 1 : ℕ) : ℤ))) * diagRp π a ∈ compactSubalgebra π
      rw [star_hilbertShift_pow_mul_hilbertShift_pow (m + 1) n, sub_self, zero_mul]
      exact zero_mem _
    | negSucc n =>
      have h : shiftPow H (Int.negSucc m) * shiftPow H (Int.negSucc n) =
          shiftPow H (Int.negSucc m + Int.negSucc n) := by
        have hsum : Int.negSucc m + Int.negSucc n = -(((m + 1) + (n + 1) : ℕ) : ℤ) := by omega
        rw [hsum, shiftPow_neg_ofNat]
        change star (hilbertShift H) ^ (m + 1) * star (hilbertShift H) ^ (n + 1) =
          star (hilbertShift H) ^ ((m + 1) + (n + 1))
        rw [← pow_add]
      rw [h, sub_self, zero_mul]; exact zero_mem _

omit [CompleteSpace H] in
private lemma hilbertShift_pow_coordIncl (n i : ℕ) (x : H) :
    (hilbertShift H ^ n) (coordIncl H i x) = coordIncl H (i + n) x := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ']
    change hilbertShift H ((hilbertShift H ^ m) (coordIncl H i x)) = _
    rw [ih]
    exact DFunLike.congr_fun (hilbertShift_comp_coordIncl H (i + m)) x

private lemma star_hilbertShift_pow_coordIncl (n i : ℕ) (x : H) :
    (star (hilbertShift H) ^ n) (coordIncl H i x) =
      if n ≤ i then coordIncl H (i - n) x else 0 := by
  induction n generalizing i with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    change (star (hilbertShift H) ^ m) ((star (hilbertShift H)) (coordIncl H i x)) = _
    cases i with
    | zero =>
      have h0 : (star (hilbertShift H)) (coordIncl H 0 x) = 0 :=
        DFunLike.congr_fun (star_hilbertShift_comp_coordIncl_zero H) x
      rw [h0, map_zero]
      simp
    | succ j =>
      have h1 : (star (hilbertShift H)) (coordIncl H (j + 1) x) = coordIncl H j x :=
        DFunLike.congr_fun (star_hilbertShift_comp_coordIncl_succ H j) x
      rw [h1, ih j]
      by_cases hm : m ≤ j
      · have hm' : m + 1 ≤ j + 1 := Nat.succ_le_succ hm
        simp [hm, hm']
      · have hm' : ¬ m + 1 ≤ j + 1 := fun h ↦ hm (Nat.le_of_succ_le_succ h)
        simp [hm, hm']

private lemma inner_coordIncl_shiftPow_diagRep {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (k : ℤ) (a : A) (j m : ℕ) (y x : H) :
    ⟪coordIncl H j y, (shiftPow H k * diagRp π a) (coordIncl H m x)⟫_ℂ =
      if (m : ℤ) + k - (j : ℤ) = 0 then ⟪y, π a x⟫_ℂ else 0 := by
  have hd : diagRp π a (coordIncl H m x) = coordIncl H m (π a x) :=
    DFunLike.congr_fun (diagRep_comp_coordIncl π a m) x
  change ⟪coordIncl H j y, shiftPow H k (diagRp π a (coordIncl H m x))⟫_ℂ = _
  rw [hd]
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast]
    change ⟪coordIncl H j y, (hilbertShift H ^ n) (coordIncl H m (π a x))⟫_ℂ = _
    rw [hilbertShift_pow_coordIncl, coordIncl_apply, coordIncl_apply, lp.inner_single_left,
      lp.single_apply, Pi.single_apply]
    have hiff : j = m + n ↔ (m : ℤ) + (n : ℤ) - (j : ℤ) = 0 := by omega
    by_cases h : j = m + n
    · subst h
      simp only [show (m : ℤ) + (n : ℤ) - ((m + n : ℕ) : ℤ) = 0 by omega, ↓reduceIte]
    · have h0 : ¬ ((m : ℤ) + (n : ℤ) - (j : ℤ) = 0) := fun h' ↦ h (hiff.mpr h')
      simp only [h, h0, ↓reduceIte, inner_zero_right]
  | negSucc n =>
    change ⟪coordIncl H j y, (star (hilbertShift H) ^ (n + 1)) (coordIncl H m (π a x))⟫_ℂ = _
    rw [star_hilbertShift_pow_coordIncl]
    by_cases hle : n + 1 ≤ m
    · simp only [hle, ↓reduceIte, coordIncl_apply, lp.inner_single_left, lp.single_apply,
        Pi.single_apply]
      have hiff : j = m - (n + 1) ↔ (m : ℤ) + Int.negSucc n - (j : ℤ) = 0 := by omega
      by_cases h : j = m - (n + 1)
      · subst h
        simp only [show (m : ℤ) + Int.negSucc n - ((m - (n + 1) : ℕ) : ℤ) = 0 by omega, ↓reduceIte]
      · have h0 : ¬ ((m : ℤ) + Int.negSucc n - (j : ℤ) = 0) := fun h' ↦ h (hiff.mpr h')
        simp only [h, h0, ↓reduceIte, inner_zero_right]
    · simp only [hle, ↓reduceIte, inner_zero_right]
      have hne : (m : ℤ) + Int.negSucc n - (j : ℤ) ≠ 0 := by omega
      simp [hne]

/-- Finite Laurent polynomial loop $t \mapsto \sum_{k=-N}^{N} e^{2\pi i k t} c_k$ in
`LoopCStar A`. -/
noncomputable def laurentLoop {A : Type*} [NonUnitalCStarAlgebra A] (N : ℕ) (c : ℤ → A) :
    LoopCStar A :=
  LoopCStar.mk
    ⟨fun t ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), circlePhase (t : ℝ) ^ k • c k,
      continuous_finsetSum _ fun k _ ↦
        ((continuous_circlePhase.comp continuous_subtypeVal).zpow₀ k
          (fun (t : unitInterval) ↦ Or.inl (circlePhase_ne_zero (t : ℝ)))).smul continuous_const⟩
    (by
      change (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), circlePhase (0 : ℝ) ^ k • c k) =
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), circlePhase (1 : ℝ) ^ k • c k
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [circlePhase_zero, circlePhase_one])

/-- Pointwise evaluation of the Laurent polynomial loop `laurentLoop N c`. -/
@[simp] lemma laurentLoop_apply {A : Type*} [NonUnitalCStarAlgebra A]
    (N : ℕ) (c : ℤ → A) (t : unitInterval) :
    (laurentLoop N c).toContinuousMap t =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), circlePhase (t : ℝ) ^ k • c k := rfl

/-- Finite Laurent Toeplitz operator $\sum_{k=-N}^{N} S^{[k]} \mathrm{diag}_\pi(c_k)$ on
$\ell^2(\mathbb{N}, H)$. -/
noncomputable def laurentToeplitz {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (N : ℕ) (c : ℤ → A) :
    HilbertSeq H →L[ℂ] HilbertSeq H :=
  ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), shiftPow H k * diagRp π (c k)

private noncomputable def truncEval (M : ℕ) (ξ : HilbertSeq H) (t : ℝ) : H :=
  ∑ m ∈ Finset.range M, circlePhase t ^ (m : ℤ) • ξ m

omit [CompleteSpace H] in
private lemma continuous_truncEval (M : ℕ) (ξ : HilbertSeq H) :
    Continuous (truncEval M ξ) :=
  continuous_finsetSum _ fun m _ ↦
    (continuous_circlePhase.zpow₀ (m : ℤ)
      (fun t ↦ Or.inl (circlePhase_ne_zero t))).smul continuous_const

private lemma inner_truncSeq_laurentToeplitz {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (N M : ℕ) (c : ℤ → A) (η ξ : HilbertSeq H) :
    ⟪truncSeq H M η, laurentToeplitz π N c (truncSeq H M ξ)⟫_ℂ =
      ∫ t in (0 : ℝ)..1,
        ⟪truncEval M η t,
          π (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), circlePhase t ^ k • c k)
            (truncEval M ξ t)⟫_ℂ := by
  have hcont : ∀ (k : ℤ) (j m : ℕ),
      Continuous (fun t : ℝ ↦ circlePhase t ^ ((m : ℤ) + k - (j : ℤ)) * ⟪η j, π (c k) (ξ m)⟫_ℂ) :=
    fun k j m ↦ ((continuous_circlePhase.zpow₀ _
      (fun t ↦ Or.inl (circlePhase_ne_zero t))).mul continuous_const)
  have hpoint : ∀ t : ℝ,
      ⟪truncEval M η t,
          π (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), circlePhase t ^ k • c k) (truncEval M ξ t)⟫_ℂ =
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ∑ j ∈ Finset.range M, ∑ m ∈ Finset.range M,
          circlePhase t ^ ((m : ℤ) + k - (j : ℤ)) * ⟪η j, π (c k) (ξ m)⟫_ℂ := fun t ↦ by
    rw [map_sum π, FunLike.coe_sum, Finset.sum_apply, inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_apply, truncEval, truncEval, map_sum, Finset.smul_sum,
      sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, smul_smul, inner_smul_left, inner_smul_right]
    have hstar : starRingEnd ℂ (circlePhase t ^ (j : ℤ)) = circlePhase t ^ (-(j : ℤ)) := by
      change star (circlePhase t ^ (j : ℤ)) = _
      rw [star_zpow₀, star_circlePhase, circlePhase_neg, inv_zpow', zpow_neg]
    rw [hstar, ← mul_assoc]
    congr 1
    have hz := circlePhase_ne_zero t
    calc circlePhase t ^ (-(j : ℤ)) * (circlePhase t ^ k * circlePhase t ^ (m : ℤ))
        = circlePhase t ^ (-(j : ℤ)) * circlePhase t ^ (k + (m : ℤ)) := by
          rw [zpow_add₀ hz]
      _ = circlePhase t ^ (-(j : ℤ) + (k + (m : ℤ))) := by rw [← zpow_add₀ hz]
      _ = circlePhase t ^ ((m : ℤ) + k - (j : ℤ)) := by congr 1; ring
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum (fun k _ ↦
      (continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun m _ ↦
        hcont k j m).intervalIntegrable 0 1)]
  have hlhs :
      ⟪truncSeq H M η, laurentToeplitz π N c (truncSeq H M ξ)⟫_ℂ =
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ∑ j ∈ Finset.range M, ∑ m ∈ Finset.range M,
          ⟪coordIncl H j (η j), (shiftPow H k * diagRp π (c k)) (coordIncl H m (ξ m))⟫_ℂ := by
    rw [laurentToeplitz, FunLike.coe_sum, Finset.sum_apply, inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [truncSeq, truncSeq, map_sum, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_sum]
  rw [hlhs]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum (fun j _ ↦
      (continuous_finsetSum _ fun m _ ↦ hcont k j m).intervalIntegrable 0 1)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum (fun m _ ↦ (hcont k j m).intervalIntegrable 0 1)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [intervalIntegral.integral_mul_const, integral_circlePhase_zpow,
    inner_coordIncl_shiftPow_diagRep]
  split_ifs <;> simp

omit [CompleteSpace H] in
private lemma integral_norm_sq_truncEval (M : ℕ) (ξ : HilbertSeq H) :
    ∫ t in (0 : ℝ)..1, ‖truncEval M ξ t‖ ^ 2 = ∑ m ∈ Finset.range M, ‖ξ m‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal, Complex.ofReal_sum]
  have hpoint : ∀ t : ℝ, ((‖truncEval M ξ t‖ ^ 2 : ℝ) : ℂ) =
      ∑ j ∈ Finset.range M, ∑ m ∈ Finset.range M,
        circlePhase t ^ ((m : ℤ) - (j : ℤ)) * ⟪ξ j, ξ m⟫_ℂ := fun t ↦ by
    have hsq : ((‖truncEval M ξ t‖ ^ 2 : ℝ) : ℂ) = ⟪truncEval M ξ t, truncEval M ξ t⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; push_cast; rfl
    rw [hsq, truncEval, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [inner_smul_left, inner_smul_right]
    have hstar : starRingEnd ℂ (circlePhase t ^ (j : ℤ)) = circlePhase t ^ (-(j : ℤ)) := by
      change star (circlePhase t ^ (j : ℤ)) = _
      rw [star_zpow₀, star_circlePhase, circlePhase_neg, inv_zpow', zpow_neg]
    rw [hstar, ← mul_assoc]
    congr 1
    rw [← zpow_add₀ (circlePhase_ne_zero t)]
    congr 1; ring
  have hcont : ∀ j m : ℕ,
      Continuous (fun t : ℝ ↦ circlePhase t ^ ((m : ℤ) - (j : ℤ)) * ⟪ξ j, ξ m⟫_ℂ) :=
    fun j m ↦ (continuous_circlePhase.zpow₀ _
      (fun t ↦ Or.inl (circlePhase_ne_zero t))).mul continuous_const
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum (fun j _ ↦
      (continuous_finsetSum _ fun m _ ↦ hcont j m).intervalIntegrable 0 1)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [intervalIntegral.integral_finsetSum (fun m _ ↦ (hcont j m).intervalIntegrable 0 1)]
  rw [Finset.sum_eq_single j]
  · rw [intervalIntegral.integral_mul_const, sub_self, integral_circlePhase_zpow]
    simp [inner_self_eq_norm_sq_to_K]
  · intro m _ hmj
    rw [intervalIntegral.integral_mul_const, integral_circlePhase_zpow]
    have hne : (m : ℤ) - (j : ℤ) ≠ 0 := by omega
    simp [hne]
  · intro hmem; exact absurd hj hmem

/-- **Parseval operator-norm bound for Laurent Toeplitz operators**:
$\|T_p\| \le \|p\|_\infty$. -/
theorem norm_laurentToeplitz_le {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (N : ℕ) (c : ℤ → A) :
    ‖laurentToeplitz π N c‖ ≤ ‖laurentLoop N c‖ := by
  set p := laurentLoop N c
  set T := laurentToeplitz π N c
  have hinner_le : ∀ η ξ : HilbertSeq H,
      ‖⟪η, T ξ⟫_ℂ‖ ≤ (‖p‖ / 2) * (‖η‖ ^ 2 + ‖ξ‖ ^ 2) := by
    intro η ξ
    have htend : Tendsto (fun M ↦ ‖⟪truncSeq H M η, T (truncSeq H M ξ)⟫_ℂ‖) atTop
        (𝓝 ‖⟪η, T ξ⟫_ℂ‖) :=
      ((tendsto_truncSeq η).inner ((T.continuous.tendsto ξ).comp (tendsto_truncSeq ξ))).norm
    refine le_of_tendsto htend (Eventually.of_forall fun M ↦ ?_)
    rw [inner_truncSeq_laurentToeplitz]
    let g : ℝ → ℂ := fun t ↦
      ⟪truncEval M η t,
        π (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), circlePhase t ^ k • c k) (truncEval M ξ t)⟫_ℂ
    let h : ℝ → ℝ := fun t ↦ (‖p‖ / 2) * (‖truncEval M η t‖ ^ 2 + ‖truncEval M ξ t‖ ^ 2)
    have hcont_g : Continuous g := by
      have hp_cont : Continuous (fun t : ℝ ↦
          π (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), circlePhase t ^ k • c k)) :=
        (map_continuous π).comp (continuous_finsetSum _ fun k _ ↦
          (continuous_circlePhase.zpow₀ k
            (fun t ↦ Or.inl (circlePhase_ne_zero t))).smul continuous_const)
      exact (continuous_truncEval M η).inner
        (hp_cont.clm_apply (continuous_truncEval M ξ))
    have hcont_h : Continuous h :=
      continuous_const.mul
        (((continuous_truncEval M η).norm.pow 2).add ((continuous_truncEval M ξ).norm.pow 2))
    have hpoint_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖g t‖ ≤ h t := by
      intro t ht
      let tI : unitInterval := ⟨t, ht⟩
      have hp_norm : ‖∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), circlePhase t ^ k • c k‖ ≤ ‖p‖ :=
        ContinuousMap.norm_coe_le_norm p.toContinuousMap tI
      have hπ_norm :
          ‖π (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), circlePhase t ^ k • c k)‖ ≤ ‖p‖ :=
        le_trans (NonUnitalStarAlgHom.norm_apply_le π _) hp_norm
      have hcs : ‖g t‖ ≤ ‖truncEval M η t‖ *
          ‖π (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), circlePhase t ^ k • c k) (truncEval M ξ t)‖ :=
        norm_inner_le_norm _ _
      have hop :
          ‖π (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), circlePhase t ^ k • c k) (truncEval M ξ t)‖ ≤
            ‖p‖ * ‖truncEval M ξ t‖ :=
        le_trans (ContinuousLinearMap.le_opNorm _ _)
          (mul_le_mul_of_nonneg_right hπ_norm (norm_nonneg _))
      have hmul : ‖g t‖ ≤ ‖p‖ * (‖truncEval M η t‖ * ‖truncEval M ξ t‖) := by
        calc ‖g t‖ ≤ ‖truncEval M η t‖ * (‖p‖ * ‖truncEval M ξ t‖) :=
              le_trans hcs (mul_le_mul_of_nonneg_left hop (norm_nonneg _))
          _ = ‖p‖ * (‖truncEval M η t‖ * ‖truncEval M ξ t‖) := by ring
      have hsq : 2 * (‖truncEval M η t‖ * ‖truncEval M ξ t‖) ≤
          ‖truncEval M η t‖ ^ 2 + ‖truncEval M ξ t‖ ^ 2 := by
        nlinarith [sq_nonneg (‖truncEval M η t‖ - ‖truncEval M ξ t‖)]
      have hp0 : 0 ≤ ‖p‖ := norm_nonneg p
      dsimp only [h]
      nlinarith
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ ‖truncEval M η t‖ ^ 2) MeasureTheory.volume 0 1 :=
      ((continuous_truncEval M η).norm.pow 2).intervalIntegrable 0 1
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ ‖truncEval M ξ t‖ ^ 2) MeasureTheory.volume 0 1 :=
      ((continuous_truncEval M ξ).norm.pow 2).intervalIntegrable 0 1
    calc ‖∫ t in (0 : ℝ)..1, g t‖
        ≤ ∫ t in (0 : ℝ)..1, ‖g t‖ := intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ t in (0 : ℝ)..1, h t :=
          intervalIntegral.integral_mono_on zero_le_one
            (hcont_g.norm.intervalIntegrable 0 1) (hcont_h.intervalIntegrable 0 1) hpoint_le
      _ = (‖p‖ / 2) * ((∫ t in (0 : ℝ)..1, ‖truncEval M η t‖ ^ 2) +
            (∫ t in (0 : ℝ)..1, ‖truncEval M ξ t‖ ^ 2)) := by
          dsimp only [h]
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint1 hint2]
      _ = (‖p‖ / 2) * ((∑ m ∈ Finset.range M, ‖η m‖ ^ 2) +
            (∑ m ∈ Finset.range M, ‖ξ m‖ ^ 2)) := by
          rw [integral_norm_sq_truncEval, integral_norm_sq_truncEval]
      _ ≤ (‖p‖ / 2) * (‖η‖ ^ 2 + ‖ξ‖ ^ 2) := by
          exact mul_le_mul_of_nonneg_left
            (add_le_add (sum_norm_sq_le_norm_sq M η) (sum_norm_sq_le_norm_sq M ξ))
            (by positivity)
  refine ContinuousLinearMap.opNorm_le_bound T (norm_nonneg p) fun ξ ↦ ?_
  by_cases hξ : ξ = 0
  · subst hξ; simp
  by_cases hTξ : T ξ = 0
  · rw [hTξ, norm_zero]; positivity
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hTξ_pos : 0 < ‖T ξ‖ := norm_pos_iff.mpr hTξ
  let ξ' : HilbertSeq H := ((‖ξ‖ : ℂ)⁻¹) • ξ
  let η' : HilbertSeq H := ((‖T ξ‖ : ℂ)⁻¹) • T ξ
  have hξ'_norm : ‖ξ'‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hξ_pos.le,
      inv_mul_cancel₀ hξ_pos.ne']
  have hη'_norm : ‖η'‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hTξ_pos.le,
      inv_mul_cancel₀ hTξ_pos.ne']
  have hval : ‖⟪η', T ξ'⟫_ℂ‖ = ‖T ξ‖ / ‖ξ‖ := by
    have h1 : ⟪η', T ξ'⟫_ℂ = (((‖T ξ‖ / ‖ξ‖ : ℝ) : ℂ)) := by
      dsimp only [η', ξ']
      rw [map_smul, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
      simp only [map_inv₀, Complex.conj_ofReal]
      have h1' : (‖T ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hTξ_pos.ne'
      have h2' : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ_pos.ne'
      simp only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_div]
      field_simp [h1', h2']
    rw [h1, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hTξ_pos.le hξ_pos.le)]
  have hbound := hinner_le η' ξ'
  rw [hval, hη'_norm, hξ'_norm] at hbound
  have hdiv : ‖T ξ‖ / ‖ξ‖ ≤ ‖p‖ := by linarith
  exact (div_le_iff₀ hξ_pos).mp hdiv

/-- Uniform Laurent polynomial approximation in `LoopCStar A` for any nonunital
$C^*$-algebra $A$. -/
theorem exists_laurentLoop_norm_sub_lt {A : Type*} [NonUnitalCStarAlgebra A]
    (f : LoopCStar A) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (c : ℤ → A), ‖f - laurentLoop N c‖ < ε := by
  let fU : UnitalLoop (Unitization ℂ A) :=
    UnitalLoop.ofLoopCStar (Unitization ℂ A)
      (LoopCStar.map (Unitization.inrNonUnitalStarAlgHom ℂ A) f)
  obtain ⟨N, cU, hcU⟩ := exists_laurentPoly_norm_sub_lt fU (half_pos hε)
  refine ⟨N, fun k ↦ (cU k).snd, ?_⟩
  have hsnd_norm : ∀ x : Unitization ℂ A, ‖x.snd‖ ≤ 2 * ‖x‖ := fun x ↦ by
    have hinr : ‖x.snd‖ = ‖(Unitization.inr x.snd : Unitization ℂ A)‖ :=
      (Unitization.norm_inr x.snd).symm
    have hsplit : (Unitization.inr x.snd : Unitization ℂ A) = x - Unitization.inl x.fst :=
      eq_sub_of_add_eq' (Unitization.inl_fst_add_inr_snd_eq x)
    have hfst : ‖(Unitization.inl x.fst : Unitization ℂ A)‖ ≤ ‖x‖ := by
      have h1 : ‖x.fst‖ ≤ ‖x‖ := by
        simpa using NonUnitalStarAlgHom.norm_apply_le
          (unitizationFstHom A).toNonUnitalStarAlgHom x
      have hinl : (Unitization.inl x.fst : Unitization ℂ A) = x.fst • (1 : Unitization ℂ A) := by
        rw [← Unitization.algebraMap_eq_inl, Algebra.algebraMap_eq_smul_one]
      have h1norm : ‖(1 : Unitization ℂ A)‖ ≤ 1 := by
        have hnt : Nontrivial (Unitization ℂ A) :=
          ⟨⟨1, 0, fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0)
            (by simpa using congrArg (unitizationFstHom A) h)⟩⟩
        rw [norm_one]
      rw [hinl, norm_smul]
      calc ‖x.fst‖ * ‖(1 : Unitization ℂ A)‖ ≤ ‖x.fst‖ * 1 :=
            mul_le_mul_of_nonneg_left h1norm (norm_nonneg _)
        _ = ‖x.fst‖ := mul_one _
        _ ≤ ‖x‖ := h1
    rw [hinr, hsplit]
    calc ‖x - Unitization.inl x.fst‖ ≤ ‖x‖ + ‖(Unitization.inl x.fst : Unitization ℂ A)‖ :=
          norm_sub_le _ _
      _ ≤ ‖x‖ + ‖x‖ := add_le_add_right hfst _
      _ = 2 * ‖x‖ := by ring
  have hpt : ∀ t : unitInterval,
      ‖(f - laurentLoop N (fun k ↦ (cU k).snd)).toContinuousMap t‖ < ε := by
    intro t
    have hdiff : (f - laurentLoop N (fun k ↦ (cU k).snd)).toContinuousMap t =
        (fU.toContinuousMap t -
          ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), circlePhase (t : ℝ) ^ k • cU k).snd := by
      have hsum_snd : ∀ (S : Finset ℤ) (g : ℤ → Unitization ℂ A),
          (∑ k ∈ S, g k).snd = ∑ k ∈ S, (g k).snd := by
        intro S g
        induction S using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Unitization.snd_add, Finset.sum_insert ha, ih]
      change f.toContinuousMap t -
          ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), circlePhase (t : ℝ) ^ k • (cU k).snd = _
      rw [sub_eq_add_neg (fU.toContinuousMap t), Unitization.snd_add, Unitization.snd_neg,
        ← sub_eq_add_neg, hsum_snd]
      rfl
    rw [hdiff]
    calc ‖(fU.toContinuousMap t -
            ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), circlePhase (t : ℝ) ^ k • cU k).snd‖
        ≤ 2 * ‖fU.toContinuousMap t -
            ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), circlePhase (t : ℝ) ^ k • cU k‖ := hsnd_norm _
      _ < 2 * (ε / 2) := mul_lt_mul_of_pos_left (hcU t) (by norm_num)
      _ = ε := by ring
  change ‖(f - laurentLoop N (fun k ↦ (cU k).snd)).toContinuousMap‖ < ε
  rw [ContinuousMap.norm_lt_iff _ hε]
  exact hpt

end LaurentToeplitz

/-! ### Section 3: Continuous Toeplitz Operator `toeplitzOp` -/

section ContinuousToeplitz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma laurentLoop_sub {A : Type*} [NonUnitalCStarAlgebra A]
    (N₁ N₂ : ℕ) (c₁ c₂ : ℤ → A) :
    laurentLoop N₁ c₁ - laurentLoop N₂ c₂ =
      laurentLoop (max N₁ N₂)
        (fun k ↦ (if k ∈ Finset.Icc (-(N₁ : ℤ)) (N₁ : ℤ) then c₁ k else 0) -
          (if k ∈ Finset.Icc (-(N₂ : ℤ)) (N₂ : ℤ) then c₂ k else 0)) := by
  set M := max N₁ N₂
  have hsub₁ : Finset.Icc (-(N₁ : ℤ)) (N₁ : ℤ) ⊆ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
    intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
  have hsub₂ : Finset.Icc (-(N₂ : ℤ)) (N₂ : ℤ) ⊆ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
    intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
  refine LoopCStar.ext fun t ↦ ?_
  change (laurentLoop N₁ c₁).toContinuousMap t - (laurentLoop N₂ c₂).toContinuousMap t = _
  simp only [laurentLoop_apply, smul_sub, Finset.sum_sub_distrib]
  congr 1
  · rw [← Finset.sum_subset hsub₁]
    · refine Finset.sum_congr rfl fun k hk ↦ by simp [hk]
    · intro k _ hk; simp [hk]
  · rw [← Finset.sum_subset hsub₂]
    · refine Finset.sum_congr rfl fun k hk ↦ by simp [hk]
    · intro k _ hk; simp [hk]

private lemma laurentToeplitz_sub {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (N₁ N₂ : ℕ) (c₁ c₂ : ℤ → A) :
    laurentToeplitz π N₁ c₁ - laurentToeplitz π N₂ c₂ =
      laurentToeplitz π (max N₁ N₂)
        (fun k ↦ (if k ∈ Finset.Icc (-(N₁ : ℤ)) (N₁ : ℤ) then c₁ k else 0) -
          (if k ∈ Finset.Icc (-(N₂ : ℤ)) (N₂ : ℤ) then c₂ k else 0)) := by
  set M := max N₁ N₂
  have hsub₁ : Finset.Icc (-(N₁ : ℤ)) (N₁ : ℤ) ⊆ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
    intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
  have hsub₂ : Finset.Icc (-(N₂ : ℤ)) (N₂ : ℤ) ⊆ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
    intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
  simp only [laurentToeplitz, map_sub, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · rw [← Finset.sum_subset hsub₁]
    · refine Finset.sum_congr rfl fun k hk ↦ by simp [hk]
    · intro k _ hk; simp [hk]
  · rw [← Finset.sum_subset hsub₂]
    · refine Finset.sum_congr rfl fun k hk ↦ by simp [hk]
    · intro k _ hk; simp [hk]

private lemma norm_laurentToeplitz_sub_le {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (N₁ N₂ : ℕ) (c₁ c₂ : ℤ → A) :
    ‖laurentToeplitz π N₁ c₁ - laurentToeplitz π N₂ c₂‖ ≤
      ‖laurentLoop N₁ c₁ - laurentLoop N₂ c₂‖ := by
  rw [laurentToeplitz_sub, laurentLoop_sub]
  exact norm_laurentToeplitz_le π _ _

/-- Every loop `f : LoopCStar A` has a unique limit of approximating Laurent Toeplitz operators. -/
lemma exists_toeplitzOp_limit {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (f : LoopCStar A) :
    ∃ T : HilbertSeq H →L[ℂ] HilbertSeq H,
      ∀ (N : ℕ → ℕ) (c : ℕ → ℤ → A),
        Tendsto (fun n ↦ laurentLoop (N n) (c n)) atTop (𝓝 f) →
        Tendsto (fun n ↦ laurentToeplitz π (N n) (c n)) atTop (𝓝 T) := by
  have hseq : ∀ n : ℕ, ∃ N c, ‖f - laurentLoop N c‖ < (1 : ℝ) / ((n : ℝ) + 1) :=
    fun n ↦ exists_laurentLoop_norm_sub_lt f (by positivity)
  let N₀ : ℕ → ℕ := fun n ↦ (hseq n).choose
  let c₀ : ℕ → ℤ → A := fun n ↦ (hseq n).choose_spec.choose
  have happrox : ∀ n, ‖f - laurentLoop (N₀ n) (c₀ n)‖ < (1 : ℝ) / ((n : ℝ) + 1) :=
    fun n ↦ (hseq n).choose_spec.choose_spec
  have hT_cauchy : CauchySeq (fun n ↦ laurentToeplitz π (N₀ n) (c₀ n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
    refine ⟨K, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    calc ‖laurentToeplitz π (N₀ m) (c₀ m) - laurentToeplitz π (N₀ n) (c₀ n)‖
        ≤ ‖laurentLoop (N₀ m) (c₀ m) - laurentLoop (N₀ n) (c₀ n)‖ :=
          norm_laurentToeplitz_sub_le π _ _ _ _
      _ = ‖(f - laurentLoop (N₀ n) (c₀ n)) - (f - laurentLoop (N₀ m) (c₀ m))‖ := by
          congr 1; abel
      _ ≤ ‖f - laurentLoop (N₀ n) (c₀ n)‖ + ‖f - laurentLoop (N₀ m) (c₀ m)‖ := norm_sub_le _ _
      _ < 1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1) := add_lt_add (happrox n) (happrox m)
      _ ≤ 1 / ((K : ℝ) + 1) + 1 / ((K : ℝ) + 1) := by
          have hm' : (K : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hm
          have hn' : (K : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn
          exact add_le_add (one_div_le_one_div_of_le (by positivity) hn')
            (one_div_le_one_div_of_le (by positivity) hm')
      _ < ε := by
          have hK' : 2 / ε < (K : ℝ) + 1 := lt_trans hK (by linarith)
          have h1 : 2 < ((K : ℝ) + 1) * ε := (div_lt_iff₀ hε).mp hK'
          have h2 : 2 / ((K : ℝ) + 1) < ε := (div_lt_iff₀ (by positivity)).mpr (by linarith)
          have hadd : 1 / ((K : ℝ) + 1) + 1 / ((K : ℝ) + 1) = 2 / ((K : ℝ) + 1) := by ring
          linarith
  obtain ⟨T, hT⟩ := cauchySeq_tendsto_of_complete hT_cauchy
  refine ⟨T, fun N c hNc ↦ ?_⟩
  rw [Metric.tendsto_atTop] at hNc hT ⊢
  intro ε hε
  obtain ⟨K₁, hK₁⟩ := hNc (ε / 3) (by positivity)
  obtain ⟨K₂, hK₂⟩ := hT (ε / 3) (by positivity)
  obtain ⟨K₃, hK₃⟩ := exists_nat_gt (3 / ε)
  refine ⟨max K₁ (max K₂ K₃), fun n hn ↦ ?_⟩
  have hn₁ : K₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn₂ : K₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn₃ : K₃ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have h1 : ‖laurentLoop (N n) (c n) - f‖ < ε / 3 := by
    simpa [dist_eq_norm] using hK₁ n hn₁
  have h2 : ‖laurentToeplitz π (N₀ n) (c₀ n) - T‖ < ε / 3 := by
    simpa [dist_eq_norm] using hK₂ n hn₂
  have h3 : ‖f - laurentLoop (N₀ n) (c₀ n)‖ < ε / 3 := by
    have hK₃' : 3 / ε < (n : ℝ) + 1 :=
      lt_of_lt_of_le hK₃ (by have : (K₃ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn₃; linarith)
    have hinv : 1 / ((n : ℝ) + 1) < ε / 3 := by
      have hmul : 3 < ((n : ℝ) + 1) * ε := (div_lt_iff₀ hε).mp hK₃'
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact lt_trans (happrox n) hinv
  rw [dist_eq_norm]
  calc ‖laurentToeplitz π (N n) (c n) - T‖
      = ‖(laurentToeplitz π (N n) (c n) - laurentToeplitz π (N₀ n) (c₀ n)) +
          (laurentToeplitz π (N₀ n) (c₀ n) - T)‖ := by congr 1; abel
    _ ≤ ‖laurentToeplitz π (N n) (c n) - laurentToeplitz π (N₀ n) (c₀ n)‖ +
          ‖laurentToeplitz π (N₀ n) (c₀ n) - T‖ := norm_add_le _ _
    _ ≤ ‖laurentLoop (N n) (c n) - laurentLoop (N₀ n) (c₀ n)‖ +
          ‖laurentToeplitz π (N₀ n) (c₀ n) - T‖ :=
        add_le_add_left (norm_laurentToeplitz_sub_le π _ _ _ _) _
    _ = ‖(laurentLoop (N n) (c n) - f) + (f - laurentLoop (N₀ n) (c₀ n))‖ +
          ‖laurentToeplitz π (N₀ n) (c₀ n) - T‖ := by congr 2; abel
    _ ≤ (‖laurentLoop (N n) (c n) - f‖ + ‖f - laurentLoop (N₀ n) (c₀ n)‖) +
          ‖laurentToeplitz π (N₀ n) (c₀ n) - T‖ :=
        add_le_add_left (norm_add_le _ _) _
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- The continuous **Toeplitz operator** $T_f \in \mathcal{B}(\ell^2(\mathbb{N}, H))$
associated to a representation $\pi : A \to^{\star} \mathcal{B}(H)$ and a continuous loop
$f \in \mathrm{LoopCStar}\, A$. -/
noncomputable def toeplitzOp {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (f : LoopCStar A) :
    HilbertSeq H →L[ℂ] HilbertSeq H :=
  (exists_toeplitzOp_limit π f).choose

/-- Laurent Toeplitz operators along any sequence converging to `f` converge to `toeplitzOp π f`. -/
theorem tendsto_laurentToeplitz_toeplitzOp {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (f : LoopCStar A) (N : ℕ → ℕ) (c : ℕ → ℤ → A)
    (h : Tendsto (fun n ↦ laurentLoop (N n) (c n)) atTop (𝓝 f)) :
    Tendsto (fun n ↦ laurentToeplitz π (N n) (c n)) atTop (𝓝 (toeplitzOp π f)) :=
  (exists_toeplitzOp_limit π f).choose_spec N c h

/-- On a Laurent polynomial loop, `toeplitzOp π` agrees with `laurentToeplitz π`. -/
theorem toeplitzOp_laurentLoop {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (N : ℕ) (c : ℤ → A) :
    toeplitzOp π (laurentLoop N c) = laurentToeplitz π N c :=
  tendsto_nhds_unique
    (tendsto_laurentToeplitz_toeplitzOp π (laurentLoop N c) (fun _ ↦ N) (fun _ ↦ c)
      tendsto_const_nhds)
    tendsto_const_nhds

private lemma exists_laurentSeq_tendsto {A : Type*} [NonUnitalCStarAlgebra A] (f : LoopCStar A) :
    ∃ (N : ℕ → ℕ) (c : ℕ → ℤ → A),
      Tendsto (fun n ↦ laurentLoop (N n) (c n)) atTop (𝓝 f) := by
  have h := fun n : ℕ ↦ exists_laurentLoop_norm_sub_lt f (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨fun n ↦ (h n).choose, fun n ↦ (h n).choose_spec.choose, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
  refine ⟨K, fun n hn ↦ ?_⟩
  rw [dist_comm, dist_eq_norm]
  have h1 := (h n).choose_spec.choose_spec
  have h2 : 1 / ((n : ℝ) + 1) < ε := by
    have hK' : 1 / ε < (n : ℝ) + 1 :=
      lt_of_lt_of_le hK (by have : (K : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith)
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith [(div_lt_iff₀ hε).mp hK'])
  exact lt_trans h1 h2

/-- The continuous Toeplitz operator is contractive: `‖toeplitzOp π f‖ ≤ ‖f‖`. -/
theorem norm_toeplitzOp_le {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (f : LoopCStar A) :
    ‖toeplitzOp π f‖ ≤ ‖f‖ := by
  obtain ⟨N, c, h⟩ := exists_laurentSeq_tendsto f
  exact le_of_tendsto_of_tendsto (tendsto_laurentToeplitz_toeplitzOp π f N c h).norm h.norm
    (Eventually.of_forall fun n ↦ norm_laurentToeplitz_le π (N n) (c n))

/-- The Toeplitz operator of the zero loop is zero. -/
@[simp] theorem toeplitzOp_zero {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) : toeplitzOp π 0 = 0 := by
  have h0 : (0 : LoopCStar A) = laurentLoop 0 (fun _ ↦ 0) :=
    LoopCStar.ext fun t ↦ by
      change (0 : A) = ∑ k ∈ Finset.Icc (-(0 : ℤ)) (0 : ℤ), circlePhase (t : ℝ) ^ k • (0 : A)
      simp
  rw [h0, toeplitzOp_laurentLoop]
  simp [laurentToeplitz]

/-- The Toeplitz map `toeplitzOp π` is additive. -/
theorem toeplitzOp_add {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (f g : LoopCStar A) :
    toeplitzOp π (f + g) = toeplitzOp π f + toeplitzOp π g := by
  obtain ⟨N₁, c₁, h₁⟩ := exists_laurentSeq_tendsto f
  obtain ⟨N₂, c₂, h₂⟩ := exists_laurentSeq_tendsto g
  let N : ℕ → ℕ := fun n ↦ max (N₁ n) (N₂ n)
  let c : ℕ → ℤ → A := fun n k ↦
    (if k ∈ Finset.Icc (-(N₁ n : ℤ)) (N₁ n : ℤ) then c₁ n k else 0) +
    (if k ∈ Finset.Icc (-(N₂ n : ℤ)) (N₂ n : ℤ) then c₂ n k else 0)
  have hloop : ∀ n,
      laurentLoop (N n) (c n) = laurentLoop (N₁ n) (c₁ n) + laurentLoop (N₂ n) (c₂ n) :=
    fun n ↦ by
      have hsub₁ : Finset.Icc (-(N₁ n : ℤ)) (N₁ n : ℤ) ⊆ Finset.Icc (-(N n : ℤ)) (N n : ℤ) := by
        intro k hk; simp only [Finset.mem_Icc] at hk ⊢; dsimp only [N]; omega
      have hsub₂ : Finset.Icc (-(N₂ n : ℤ)) (N₂ n : ℤ) ⊆ Finset.Icc (-(N n : ℤ)) (N n : ℤ) := by
        intro k hk; simp only [Finset.mem_Icc] at hk ⊢; dsimp only [N]; omega
      refine LoopCStar.ext fun t ↦ ?_
      change ∑ k ∈ Finset.Icc (-(N n : ℤ)) (N n : ℤ), circlePhase (t : ℝ) ^ k • c n k =
        (laurentLoop (N₁ n) (c₁ n)).toContinuousMap t +
          (laurentLoop (N₂ n) (c₂ n)).toContinuousMap t
      simp only [c, smul_add, Finset.sum_add_distrib, laurentLoop_apply]
      congr 1
      · rw [← Finset.sum_subset hsub₁]
        · refine Finset.sum_congr rfl fun k hk ↦ by simp [hk]
        · intro k _ hk; simp [hk]
      · rw [← Finset.sum_subset hsub₂]
        · refine Finset.sum_congr rfl fun k hk ↦ by simp [hk]
        · intro k _ hk; simp [hk]
  have htop : ∀ n, laurentToeplitz π (N n) (c n) =
      laurentToeplitz π (N₁ n) (c₁ n) + laurentToeplitz π (N₂ n) (c₂ n) := fun n ↦ by
    have hsub₁ : Finset.Icc (-(N₁ n : ℤ)) (N₁ n : ℤ) ⊆ Finset.Icc (-(N n : ℤ)) (N n : ℤ) := by
      intro k hk; simp only [Finset.mem_Icc] at hk ⊢; dsimp only [N]; omega
    have hsub₂ : Finset.Icc (-(N₂ n : ℤ)) (N₂ n : ℤ) ⊆ Finset.Icc (-(N n : ℤ)) (N n : ℤ) := by
      intro k hk; simp only [Finset.mem_Icc] at hk ⊢; dsimp only [N]; omega
    simp only [laurentToeplitz, c, map_add, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_subset hsub₁]
      · refine Finset.sum_congr rfl fun k hk ↦ by simp [hk]
      · intro k _ hk; simp [hk]
    · rw [← Finset.sum_subset hsub₂]
      · refine Finset.sum_congr rfl fun k hk ↦ by simp [hk]
      · intro k _ hk; simp [hk]
  have hsum_t : Tendsto (fun n ↦ laurentLoop (N n) (c n)) atTop (𝓝 (f + g)) := by
    simp_rw [hloop]; exact h₁.add h₂
  have h1 := tendsto_laurentToeplitz_toeplitzOp π (f + g) N c hsum_t
  have h2 : Tendsto (fun n ↦ laurentToeplitz π (N n) (c n)) atTop
      (𝓝 (toeplitzOp π f + toeplitzOp π g)) := by
    simp_rw [htop]
    exact (tendsto_laurentToeplitz_toeplitzOp π f N₁ c₁ h₁).add
      (tendsto_laurentToeplitz_toeplitzOp π g N₂ c₂ h₂)
  exact tendsto_nhds_unique h1 h2

/-- The Toeplitz map `toeplitzOp π` is `ℂ`-homogeneous. -/
theorem toeplitzOp_smul {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (z : ℂ) (f : LoopCStar A) :
    toeplitzOp π (z • f) = z • toeplitzOp π f := by
  obtain ⟨N, c, h⟩ := exists_laurentSeq_tendsto f
  have hloop : ∀ n, laurentLoop (N n) (fun k ↦ z • c n k) = z • laurentLoop (N n) (c n) :=
    fun n ↦ LoopCStar.ext fun t ↦ by
      change ∑ k ∈ Finset.Icc (-(N n : ℤ)) (N n : ℤ), circlePhase (t : ℝ) ^ k • (z • c n k) =
        z • ∑ k ∈ Finset.Icc (-(N n : ℤ)) (N n : ℤ), circlePhase (t : ℝ) ^ k • c n k
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ smul_comm _ _ _
  have htop : ∀ n, laurentToeplitz π (N n) (fun k ↦ z • c n k) =
      z • laurentToeplitz π (N n) (c n) := fun n ↦ by
    simp only [laurentToeplitz, map_smul, mul_smul_comm, Finset.smul_sum]
  have h1 := tendsto_laurentToeplitz_toeplitzOp π (z • f) N (fun n k ↦ z • c n k)
    (by simp_rw [hloop]; exact h.const_smul z)
  have h2 : Tendsto (fun n ↦ laurentToeplitz π (N n) (fun k ↦ z • c n k)) atTop
      (𝓝 (z • toeplitzOp π f)) := by
    simp_rw [htop]
    exact (tendsto_laurentToeplitz_toeplitzOp π f N c h).const_smul z
  exact tendsto_nhds_unique h1 h2

/-- The Toeplitz map `toeplitzOp π` preserves subtraction. -/
theorem toeplitzOp_sub {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (f g : LoopCStar A) :
    toeplitzOp π (f - g) = toeplitzOp π f - toeplitzOp π g := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℂ g, toeplitzOp_add, toeplitzOp_smul,
    neg_one_smul]

/-- The Toeplitz map `toeplitzOp π` preserves the star involution. -/
theorem toeplitzOp_star {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (f : LoopCStar A) :
    toeplitzOp π (star f) = star (toeplitzOp π f) := by
  obtain ⟨N, c, h⟩ := exists_laurentSeq_tendsto f
  let cs : ℕ → ℤ → A := fun n k ↦ star (c n (-k))
  have hloop : ∀ n, laurentLoop (N n) (cs n) = star (laurentLoop (N n) (c n)) := fun n ↦ by
    refine LoopCStar.ext fun t ↦ ?_
    change ∑ k ∈ Finset.Icc (-(N n : ℤ)) (N n : ℤ), circlePhase (t : ℝ) ^ k • star (c n (-k)) =
      star (∑ k ∈ Finset.Icc (-(N n : ℤ)) (N n : ℤ), circlePhase (t : ℝ) ^ k • c n k)
    rw [star_sum]
    refine Finset.sum_bij (fun k _ ↦ -k) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ neg_inj.mp h)
      (fun k hk ↦ ⟨-k, ?_, neg_neg k⟩) (fun k _ ↦ ?_)
    · simp only [Finset.mem_Icc] at hk ⊢; omega
    · simp only [Finset.mem_Icc] at hk ⊢; omega
    · rw [star_smul, star_zpow₀, star_circlePhase, circlePhase_neg, inv_zpow', neg_neg]
  have htop : ∀ n, laurentToeplitz π (N n) (cs n) = star (laurentToeplitz π (N n) (c n)) :=
    fun n ↦ by
      simp only [laurentToeplitz, star_sum]
      refine Finset.sum_bij (fun k _ ↦ -k) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ neg_inj.mp h)
        (fun k hk ↦ ⟨-k, ?_, neg_neg k⟩) (fun k _ ↦ ?_)
      · simp only [Finset.mem_Icc] at hk ⊢; omega
      · simp only [Finset.mem_Icc] at hk ⊢; omega
      · rw [star_mul, shiftPow_star, neg_neg, ← map_star,
          shiftPow_comm_diagRep π k (star (c n (-k)))]
  have h1 := tendsto_laurentToeplitz_toeplitzOp π (star f) N cs
    (by simp_rw [hloop]; exact h.star)
  have h2 : Tendsto (fun n ↦ laurentToeplitz π (N n) (cs n)) atTop
      (𝓝 (star (toeplitzOp π f))) := by
    simp_rw [htop]
    exact (tendsto_laurentToeplitz_toeplitzOp π f N c h).star
  exact tendsto_nhds_unique h1 h2

/-- The Toeplitz map `toeplitzOp π` is norm-continuous. -/
theorem continuous_toeplitzOp {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) : Continuous (toeplitzOp π) := by
  refine Metric.continuous_iff.mpr fun f ε hε ↦ ⟨ε, hε, fun g hg ↦ ?_⟩
  rw [dist_eq_norm, ← toeplitzOp_sub]
  exact lt_of_le_of_lt (norm_toeplitzOp_le π (g - f)) (by simpa [dist_eq_norm] using hg)

/-- The Toeplitz operator of a constant loop `a` is the diagonal operator `diagRp π a`. -/
theorem toeplitzOp_const {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (a : A) :
    toeplitzOp π (LoopCStar.const A a) = diagRp π a := by
  have heq : LoopCStar.const A a = laurentLoop 0 (fun _ ↦ a) :=
    LoopCStar.ext fun t ↦ by simp [laurentLoop_apply]
  rw [heq, toeplitzOp_laurentLoop]
  simp [laurentToeplitz]

/-- Elementary phase-shifted loop $t \mapsto e^{2\pi i t} a$. -/
noncomputable def phaseMulConst {A : Type*} [NonUnitalCStarAlgebra A] (a : A) : LoopCStar A :=
  LoopCStar.mk
    ⟨fun t ↦ circlePhase (t : ℝ) • a,
      (continuous_circlePhase.comp continuous_subtypeVal).smul continuous_const⟩
    (by
      change circlePhase (0 : ℝ) • a = circlePhase (1 : ℝ) • a
      rw [circlePhase_zero, circlePhase_one])

/-- Pointwise evaluation of the phase-shifted loop `phaseMulConst a`. -/
@[simp] lemma phaseMulConst_apply {A : Type*} [NonUnitalCStarAlgebra A]
    (a : A) (t : unitInterval) :
    (phaseMulConst a).toContinuousMap t = circlePhase (t : ℝ) • a := rfl

/-- The Toeplitz operator of `phaseMulConst a` equals `hilbertShift H * diagRp π a`. -/
theorem toeplitzOp_phaseMulConst {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (a : A) :
    toeplitzOp π (phaseMulConst a) = hilbertShift H * diagRp π a := by
  have heq : phaseMulConst a = laurentLoop 1 (fun k ↦ if k = 1 then a else 0) := by
    refine LoopCStar.ext fun t ↦ ?_
    rw [phaseMulConst_apply, laurentLoop_apply]
    rw [Finset.sum_eq_single (1 : ℤ)]
    · simp
    · intro k _ hk; simp [hk]
    · intro hmem; exact absurd (by simp : (1 : ℤ) ∈ Finset.Icc (-1 : ℤ) 1) hmem
  rw [heq, toeplitzOp_laurentLoop, laurentToeplitz]
  rw [Finset.sum_eq_single (1 : ℤ)]
  · simp
  · intro k _ hk; simp [hk]
  · intro hmem; exact absurd (by simp : (1 : ℤ) ∈ Finset.Icc (-1 : ℤ) 1) hmem

/-- Left multiplication by `toeplitzOp π f` preserves `compactSubalgebra π`. -/
theorem toeplitzOp_mul_mem_compactSubalgebra {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (f : LoopCStar A) {x : HilbertSeq H →L[ℂ] HilbertSeq H}
    (hx : x ∈ compactSubalgebra π) :
    toeplitzOp π f * x ∈ compactSubalgebra π := by
  obtain ⟨N, c, h⟩ := exists_laurentSeq_tendsto f
  have ht : Tendsto (fun n ↦ laurentToeplitz π (N n) (c n) * x) atTop
      (𝓝 (toeplitzOp π f * x)) :=
    (tendsto_laurentToeplitz_toeplitzOp π f N c h).mul_const x
  refine (isClosed_compactSubalgebra π).mem_of_tendsto ht (Eventually.of_forall fun n ↦ ?_)
  rw [laurentToeplitz, Finset.sum_mul]
  refine sum_mem fun k _ ↦ ?_
  rw [mul_assoc]
  exact shiftPow_mul_mem_compactSubalgebra π k (diagRep_mul_mem_compactSubalgebra π (c n k) hx)

/-- Right multiplication by `toeplitzOp π f` preserves `compactSubalgebra π`. -/
theorem mul_toeplitzOp_mem_compactSubalgebra {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (f : LoopCStar A) {x : HilbertSeq H →L[ℂ] HilbertSeq H}
    (hx : x ∈ compactSubalgebra π) :
    x * toeplitzOp π f ∈ compactSubalgebra π := by
  have h1 := toeplitzOp_mul_mem_compactSubalgebra π (star f) (star_mem hx)
  have h2 := star_mem h1
  simpa [star_mul, toeplitzOp_star] using h2

private lemma laurentToeplitz_mul_sub_mem {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (N₁ N₂ : ℕ) (c₁ c₂ : ℤ → A) :
    laurentToeplitz π N₁ c₁ * laurentToeplitz π N₂ c₂ -
      toeplitzOp π (laurentLoop N₁ c₁ * laurentLoop N₂ c₂) ∈ compactSubalgebra π := by
  let S₁ := Finset.Icc (-(N₁ : ℤ)) (N₁ : ℤ)
  let S₂ := Finset.Icc (-(N₂ : ℤ)) (N₂ : ℤ)
  let c₃ : ℤ → A := fun m ↦
    ∑ k ∈ S₁, if m - k ∈ S₂ then c₁ k * c₂ (m - k) else 0
  have hprod : laurentLoop N₁ c₁ * laurentLoop N₂ c₂ = laurentLoop (N₁ + N₂) c₃ := by
    refine LoopCStar.ext fun t ↦ ?_
    change (∑ k ∈ S₁, circlePhase (t : ℝ) ^ k • c₁ k) *
        (∑ l ∈ S₂, circlePhase (t : ℝ) ^ l • c₂ l) =
      ∑ m ∈ Finset.Icc (-((N₁ + N₂ : ℕ) : ℤ)) ((N₁ + N₂ : ℕ) : ℤ),
        circlePhase (t : ℝ) ^ m • c₃ m
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, smul_mul_smul_comm, ← zpow_add₀ (circlePhase_ne_zero (t : ℝ))]
    trans ∑ k ∈ S₁, ∑ m ∈ Finset.Icc (-((N₁ + N₂ : ℕ) : ℤ)) ((N₁ + N₂ : ℕ) : ℤ),
        if m - k ∈ S₂ then circlePhase (t : ℝ) ^ m • (c₁ k * c₂ (m - k)) else 0
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun l _ ↦ k + l) (fun l hl ↦ ?_)
        (fun l₁ _ l₂ _ h ↦ add_left_cancel h) (fun m hm ↦ ?_) (fun l _ ↦ by simp)
      · simp only [S₁, S₂, Finset.mem_filter, Finset.mem_Icc, Nat.cast_add, neg_add] at hk hl ⊢
        refine ⟨⟨by omega, by omega⟩, by simp only [add_sub_cancel_left]; exact hl⟩
      · simp only [Finset.mem_filter] at hm
        exact ⟨m - k, hm.2, by ring⟩
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [c₃, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
  rw [hprod, toeplitzOp_laurentLoop]
  have hT₃ : laurentToeplitz π (N₁ + N₂) c₃ =
      ∑ k ∈ S₁, ∑ l ∈ S₂, shiftPow H (k + l) * diagRp π (c₁ k * c₂ l) := by
    rw [laurentToeplitz]
    trans ∑ m ∈ Finset.Icc (-((N₁ + N₂ : ℕ) : ℤ)) ((N₁ + N₂ : ℕ) : ℤ),
        ∑ k ∈ S₁, if m - k ∈ S₂ then shiftPow H m * diagRp π (c₁ k * c₂ (m - k)) else 0
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [c₃, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun l _ ↦ k + l) (fun l hl ↦ ?_)
        (fun l₁ _ l₂ _ h ↦ add_left_cancel h) (fun m hm ↦ ?_) (fun l _ ↦ by simp)
      · simp only [S₁, S₂, Finset.mem_filter, Finset.mem_Icc, Nat.cast_add, neg_add] at hk hl ⊢
        refine ⟨⟨by omega, by omega⟩, by simp only [add_sub_cancel_left]; exact hl⟩
      · simp only [Finset.mem_filter] at hm
        exact ⟨m - k, hm.2, by ring⟩
  rw [hT₃, laurentToeplitz, laurentToeplitz, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  refine sum_mem fun k _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine sum_mem fun l _ ↦ ?_
  have hterm :
      shiftPow H k * diagRp π (c₁ k) * (shiftPow H l * diagRp π (c₂ l)) -
        shiftPow H (k + l) * diagRp π (c₁ k * c₂ l) =
      (shiftPow H k * shiftPow H l - shiftPow H (k + l)) * diagRp π (c₁ k * c₂ l) := by
    rw [mul_assoc, ← mul_assoc (diagRp π (c₁ k)), ← shiftPow_comm_diagRep π l (c₁ k),
      mul_assoc (shiftPow H l), ← map_mul, ← mul_assoc, sub_mul]
  rw [hterm]
  exact shiftPow_mul_sub_mem_compactSubalgebra π (c₁ k * c₂ l) k l

/-- **Semi-multiplicativity modulo compacts**: $T_f T_g - T_{fg} \in \mathcal{K}_\pi(A)$. -/
theorem toeplitzOp_mul_sub_mem_compactSubalgebra {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (f g : LoopCStar A) :
    toeplitzOp π f * toeplitzOp π g - toeplitzOp π (f * g) ∈ compactSubalgebra π := by
  obtain ⟨N₁, c₁, h₁⟩ := exists_laurentSeq_tendsto f
  obtain ⟨N₂, c₂, h₂⟩ := exists_laurentSeq_tendsto g
  have ht : Tendsto (fun n ↦ laurentToeplitz π (N₁ n) (c₁ n) * laurentToeplitz π (N₂ n) (c₂ n) -
      toeplitzOp π (laurentLoop (N₁ n) (c₁ n) * laurentLoop (N₂ n) (c₂ n))) atTop
      (𝓝 (toeplitzOp π f * toeplitzOp π g - toeplitzOp π (f * g))) :=
    ((tendsto_laurentToeplitz_toeplitzOp π f N₁ c₁ h₁).mul
      (tendsto_laurentToeplitz_toeplitzOp π g N₂ c₂ h₂)).sub
      (((continuous_toeplitzOp π).tendsto (f * g)).comp (h₁.mul h₂))
  exact (isClosed_compactSubalgebra π).mem_of_tendsto ht
    (Eventually.of_forall fun n ↦ laurentToeplitz_mul_sub_mem π (N₁ n) (N₂ n) (c₁ n) (c₂ n))

/-- Functoriality of `toeplitzOp`: `toeplitzOp (π.comp ψ) f = toeplitzOp π (LoopCStar.map ψ f)`. -/
theorem toeplitzOp_comp_map {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ψ : B →⋆ₙₐ[ℂ] A) (f : LoopCStar B) :
    toeplitzOp (π.comp ψ) f = toeplitzOp π (LoopCStar.map ψ f) := by
  obtain ⟨N, c, h⟩ := exists_laurentSeq_tendsto f
  have hmap : ∀ n, LoopCStar.map ψ (laurentLoop (N n) (c n)) =
      laurentLoop (N n) (fun k ↦ ψ (c n k)) := fun n ↦
    LoopCStar.ext fun t ↦ by
      simp only [LoopCStar.map_apply, laurentLoop_apply, map_sum, map_smul]
  have h1 := tendsto_laurentToeplitz_toeplitzOp (π.comp ψ) f N c h
  have h2 := tendsto_laurentToeplitz_toeplitzOp π (LoopCStar.map ψ f) N (fun n k ↦ ψ (c n k))
    (by simp_rw [← hmap]; exact ((map_continuous (LoopCStar.map ψ)).tendsto f).comp h)
  have heq : ∀ n, laurentToeplitz (π.comp ψ) (N n) (c n) =
      laurentToeplitz π (N n) (fun k ↦ ψ (c n k)) := fun n ↦
    Finset.sum_congr rfl fun k _ ↦ rfl
  simp_rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

end ContinuousToeplitz

end CStarAlgebra
