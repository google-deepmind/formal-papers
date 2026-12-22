module

public import PaperLib.Analysis.CStarAlgebra.UnitaryComponent
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import TauCeti.Analysis.CStarAlgebra.Exponential
public import TauCeti.Analysis.CStarAlgebra.Quotient

/-!
# C*-Sequence Algebra `B_∞ = ℓ^∞(ℕ, B) / c₀(ℕ, B)`, Path Lifting, and Diagonalization

This module constructs the C*-sequence algebra
`CStarSequenceAlgebra B := (ℕ →ᵇ B) ⧸ c0Ideal B` for any unital complex C*-algebra `B`
(universe-polymorphic in `u`), together with:

1. The closed two-sided ideal `c0Ideal B` of norm-null sequences and the canonical isometric
   unital `⋆`-embedding `seqIota B : B →⋆ₐ[ℂ] CStarSequenceAlgebra B`.
2. Quotient-norm evaluation bounds (`norm_seqQuot_le_of_eventually`,
   `eventually_norm_lt_norm_seqQuot_add`, `norm_seqIota`).
3. **Continuous `U₀` path lifting (`exists_unitaryPath_lift_of_seqPath`)**: any continuous
   unitary path `Z : I → unitary (CStarSequenceAlgebra B)` with `Z 0 = 1` tracking a homotopy
   `H : I → (A →⋆ₐ[ℂ] B)` within `δ` on a finite set `F ⊆ A` lifts (via finite grid
   partition, `Unitary.argSelfAdjoint`, self-adjoint lifting, and `selfAdjoint.expUnitary`) to
   a continuous unitary path `u : I → unitary B` with `u 0 = 1` tracking `H` within `δ + ε`.
4. **Countable central diagonalization (`exists_ortho_isometries_comm_countable`)**: if `B` admits
   approximately central orthogonal isometries, then any countable family in
   `CStarSequenceAlgebra B` commutes with an exact pair of orthogonal isometries in
   `CStarSequenceAlgebra B`.
-/

@[expose] public section

open Filter Topology unitInterval
open scoped BoundedContinuousFunction CStarAlgebra

namespace CStarAlgebra.Kirchberg

section SequenceAlgebra

/-- Construct a bounded sequence `ℕ →ᵇ B` from a norm-bounded function `ℕ → B`. -/
noncomputable def seqOfFun {B : Type*} [CStarAlgebra B] (f : ℕ → B)
    (C : ℝ) (hC : ∀ n, ‖f n‖ ≤ C) : ℕ →ᵇ B :=
  BoundedContinuousFunction.mkOfBound ⟨f, continuous_of_discreteTopology⟩ (2 * C) fun n m ↦ by
    calc dist (f n) (f m) ≤ ‖f n‖ + ‖f m‖ := dist_le_norm_add_norm (f n) (f m)
      _ ≤ C + C := add_le_add (hC n) (hC m)
      _ = 2 * C := by ring

@[simp]
lemma seqOfFun_apply {B : Type*} [CStarAlgebra B] (f : ℕ → B) (C : ℝ)
    (hC : ∀ n, ‖f n‖ ≤ C) (n : ℕ) : seqOfFun f C hC n = f n := rfl

lemma norm_seqOfFun_le {B : Type*} [CStarAlgebra B] (f : ℕ → B) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ n, ‖f n‖ ≤ C) : ‖seqOfFun f C hC‖ ≤ C :=
  (BoundedContinuousFunction.norm_le hC0).mpr hC

/-- The two-sided ideal `c₀(ℕ, B) ◁ ℓ^∞(ℕ, B)` of norm-null sequences. -/
noncomputable def c0Ideal (B : Type*) [CStarAlgebra B] : TwoSidedIdeal (ℕ →ᵇ B) :=
  TwoSidedIdeal.mk'
    {x : ℕ →ᵇ B | Tendsto (fun n ↦ ‖x n‖) atTop (𝓝 0)}
    (by
      change Tendsto (fun _ : ℕ ↦ ‖(0 : B)‖) atTop (𝓝 0)
      simp)
    (fun {x y} hx hy ↦ by
      have hx' : Tendsto (fun n ↦ ‖x n‖) atTop (𝓝 0) := hx
      have hy' : Tendsto (fun n ↦ ‖y n‖) atTop (𝓝 0) := hy
      change Tendsto (fun n ↦ ‖x n + y n‖) atTop (𝓝 0)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ norm_add_le (x n) (y n)) ?_
      simpa only [add_zero] using hx'.add hy')
    (fun {x} hx ↦ by
      have hx' : Tendsto (fun n ↦ ‖x n‖) atTop (𝓝 0) := hx
      change Tendsto (fun n ↦ ‖-(x n)‖) atTop (𝓝 0)
      simpa only [norm_neg] using hx')
    (fun {a x} hx ↦ by
      have hx' : Tendsto (fun n ↦ ‖x n‖) atTop (𝓝 0) := hx
      change Tendsto (fun n ↦ ‖a n * x n‖) atTop (𝓝 0)
      refine squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ (norm_mul_le (a n) (x n)).trans
          (mul_le_mul_of_nonneg_right (BoundedContinuousFunction.norm_coe_le_norm a n)
            (norm_nonneg _))) ?_
      simpa only [mul_zero] using tendsto_const_nhds.mul hx')
    (fun {x b} hx ↦ by
      have hx' : Tendsto (fun n ↦ ‖x n‖) atTop (𝓝 0) := hx
      change Tendsto (fun n ↦ ‖x n * b n‖) atTop (𝓝 0)
      refine squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ (norm_mul_le (x n) (b n)).trans
          (mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm b n)
            (norm_nonneg _))) ?_
      simpa only [zero_mul] using hx'.mul tendsto_const_nhds)

lemma mem_c0Ideal_iff {B : Type*} [CStarAlgebra B] (x : ℕ →ᵇ B) :
    x ∈ c0Ideal B ↔ Tendsto (fun n ↦ ‖x n‖) atTop (𝓝 0) := by
  simp [c0Ideal, TwoSidedIdeal.mem_mk']

/-- `c₀(ℕ, B)` is norm-closed in `ℓ^∞(ℕ, B)`. -/
instance isClosed_c0Ideal (B : Type*) [CStarAlgebra B] :
    IsClosed (c0Ideal B : Set (ℕ →ᵇ B)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u x hu hux
  rw [SetLike.mem_coe, mem_c0Ideal_iff, Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.tendsto_atTop] at hux
  obtain ⟨K, hK⟩ := hux (ε / 2) (half_pos hε)
  have huK : Tendsto (fun n ↦ ‖u K n‖) atTop (𝓝 0) := (mem_c0Ideal_iff (u K)).mp (hu K)
  rw [Metric.tendsto_atTop] at huK
  obtain ⟨N, hN⟩ := huK (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have h1 : ‖x n - u K n‖ < ε / 2 := by
    calc ‖x n - u K n‖ = ‖(x - u K) n‖ := rfl
      _ ≤ ‖x - u K‖ := BoundedContinuousFunction.norm_coe_le_norm _ n
      _ = dist (u K) x := by rw [dist_eq_norm, norm_sub_rev]
      _ < ε / 2 := hK K le_rfl
  have h2 : ‖u K n‖ < ε / 2 := by
    have := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
  calc ‖x n‖ = ‖(x n - u K n) + u K n‖ := by rw [sub_add_cancel]
    _ ≤ ‖x n - u K n‖ + ‖u K n‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- The C*-sequence algebra `B_∞ := ℓ^∞(ℕ, B) / c₀(ℕ, B)`. -/
abbrev CStarSequenceAlgebra (B : Type*) [CStarAlgebra B] : Type _ := (ℕ →ᵇ B) ⧸ c0Ideal B

/-- The canonical surjective quotient `⋆`-homomorphism `ℓ^∞(ℕ, B) →⋆ₐ[ℂ] B_∞`. -/
noncomputable def seqQuot (B : Type*) [CStarAlgebra B] :
    (ℕ →ᵇ B) →⋆ₐ[ℂ] CStarSequenceAlgebra B :=
  TwoSidedIdeal.Quotient.mkUnitalStarAlgHom (c0Ideal B)

lemma seqQuot_apply {B : Type*} [CStarAlgebra B] (x : ℕ →ᵇ B) :
    seqQuot B x = TwoSidedIdeal.Quotient.mk (c0Ideal B) x :=
  TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply (c0Ideal B) x

lemma seqQuot_surjective (B : Type*) [CStarAlgebra B] : Function.Surjective (seqQuot B) :=
  TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_surjective (c0Ideal B)

lemma seqQuot_eq_zero_iff {B : Type*} [CStarAlgebra B] (x : ℕ →ᵇ B) :
    seqQuot B x = 0 ↔ Tendsto (fun n ↦ ‖x n‖) atTop (𝓝 0) := by
  rw [seqQuot_apply, TwoSidedIdeal.Quotient.eq_zero_iff_mem, mem_c0Ideal_iff]

/-- The constant-sequence `⋆`-homomorphism `B →⋆ₐ[ℂ] ℓ^∞(ℕ, B)`. -/
def constSeqHom (B : Type*) [CStarAlgebra B] : B →⋆ₐ[ℂ] (ℕ →ᵇ B) where
  toFun b := BoundedContinuousFunction.const ℕ b
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

@[simp]
lemma constSeqHom_apply {B : Type*} [CStarAlgebra B] (b : B) (n : ℕ) :
    constSeqHom B b n = b := rfl

/-- The canonical unital `⋆`-embedding `ι : B →⋆ₐ[ℂ] B_∞` as constant sequences. -/
noncomputable def seqIota (B : Type*) [CStarAlgebra B] : B →⋆ₐ[ℂ] CStarSequenceAlgebra B :=
  (seqQuot B).comp (constSeqHom B)

@[simp]
lemma seqIota_apply {B : Type*} [CStarAlgebra B] (b : B) :
    seqIota B b = seqQuot B (constSeqHom B b) := rfl

/-- Tail bound: if `‖x n‖ ≤ C` eventually, then `‖seqQuot B x‖ ≤ C`. -/
lemma norm_seqQuot_le_of_eventually {B : Type*} [CStarAlgebra B] (x : ℕ →ᵇ B) {C : ℝ}
    (hC : 0 ≤ C) (hev : ∀ᶠ n in atTop, ‖x n‖ ≤ C) : ‖seqQuot B x‖ ≤ C := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  let y : ℕ →ᵇ B := seqOfFun (fun n ↦ if n < N then -x n else 0) ‖x‖ fun n ↦ by
    split_ifs
    · rw [norm_neg]; exact BoundedContinuousFunction.norm_coe_le_norm x n
    · rw [norm_zero]; exact norm_nonneg x
  have hy : Tendsto (fun n ↦ ‖y n‖) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    simp [y, Nat.not_lt.mpr hn]
  have hmk : seqQuot B x = seqQuot B (x + y) := by
    rw [map_add, (seqQuot_eq_zero_iff y).mpr hy, add_zero]
  rw [hmk, seqQuot_apply]
  calc ‖TwoSidedIdeal.Quotient.mk (c0Ideal B) (x + y)‖
      ≤ ‖x + y‖ := TwoSidedIdeal.Quotient.norm_mk_le (c0Ideal B) (x + y)
    _ ≤ C := by
      refine (BoundedContinuousFunction.norm_le hC).mpr fun n ↦ ?_
      change ‖x n + y n‖ ≤ C
      by_cases hlt : n < N
      · simp [y, hlt, hC]
      · simp only [y, seqOfFun_apply, ite_eq_right hlt, add_zero]
        exact hN n (Nat.le_of_not_lt hlt)

/-- Eventual coordinate bound from the quotient norm: for every `ε > 0`, eventually
`‖x n‖ < ‖seqQuot B x‖ + ε`. -/
lemma eventually_norm_lt_norm_seqQuot_add {B : Type*} [CStarAlgebra B] (x : ℕ →ᵇ B)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ‖x n‖ < ‖seqQuot B x‖ + ε := by
  have hnorm_eq :
      ‖seqQuot B x‖ = sInf ((fun y ↦ ‖x + y‖) '' (c0Ideal B : Set (ℕ →ᵇ B))) := by
    rw [seqQuot_apply]; exact TwoSidedIdeal.Quotient.norm_mk_eq (c0Ideal B) x
  have hne : ((fun y ↦ ‖x + y‖) '' (c0Ideal B : Set (ℕ →ᵇ B))).Nonempty :=
    ⟨‖x + 0‖, 0, (c0Ideal B).zero_mem, rfl⟩
  have hlt :
      sInf ((fun y ↦ ‖x + y‖) '' (c0Ideal B : Set (ℕ →ᵇ B))) <
        ‖seqQuot B x‖ + ε / 2 := by
    rw [← hnorm_eq]; linarith
  obtain ⟨r, ⟨y, hy, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hne hlt
  have hy_ev : ∀ᶠ n in atTop, ‖y n‖ < ε / 2 := by
    have hlim : Tendsto (fun n ↦ ‖y n‖) atTop (𝓝 0) := (mem_c0Ideal_iff y).mp hy
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨N, hN⟩ := hlim (ε / 2) (half_pos hε)
    exact eventually_atTop.mpr ⟨N, fun n hn ↦ by
      have := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this⟩
  filter_upwards [hy_ev] with n hn
  have hxy : ‖(x + y) n‖ ≤ ‖x + y‖ := BoundedContinuousFunction.norm_coe_le_norm (x + y) n
  calc ‖x n‖ = ‖(x n + y n) - y n‖ := by rw [add_sub_cancel_right]
    _ ≤ ‖x n + y n‖ + ‖y n‖ := norm_sub_le _ _
    _ ≤ ‖x + y‖ + ‖y n‖ := add_le_add hxy le_rfl
    _ < (‖seqQuot B x‖ + ε / 2) + ε / 2 := add_lt_add hr hn
    _ = ‖seqQuot B x‖ + ε := by ring

/-- `seqIota B : B →⋆ₐ[ℂ] CStarSequenceAlgebra B` is isometric. -/
lemma norm_seqIota {B : Type*} [CStarAlgebra B] (b : B) : ‖seqIota B b‖ = ‖b‖ := by
  refine le_antisymm ?_ ?_
  · exact norm_seqQuot_le_of_eventually (constSeqHom B b) (norm_nonneg b)
      (Eventually.of_forall fun _ ↦ le_rfl)
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨n, hn⟩ := (eventually_norm_lt_norm_seqQuot_add (constSeqHom B b) hε).exists
    exact hn.le

/-- Evaluation at coordinate `n : ℕ` as a unital `⋆`-homomorphism. -/
def evalSeqHom (B : Type*) [CStarAlgebra B] (n : ℕ) : (ℕ →ᵇ B) →⋆ₐ[ℂ] B where
  toFun x := x n
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

@[simp]
lemma evalSeqHom_apply {B : Type*} [CStarAlgebra B] (n : ℕ) (x : ℕ →ᵇ B) :
    evalSeqHom B n x = x n := rfl

/-- Lift any self-adjoint element of `CStarSequenceAlgebra B` to a self-adjoint sequence. -/
lemma exists_selfAdjoint_seqQuot_eq {B : Type*} [CStarAlgebra B]
    (h : selfAdjoint (CStarSequenceAlgebra B)) :
    ∃ L : selfAdjoint (ℕ →ᵇ B),
      seqQuot B (L : ℕ →ᵇ B) = (h : CStarSequenceAlgebra B) := by
  obtain ⟨z, hz⟩ := seqQuot_surjective B (h : CStarSequenceAlgebra B)
  have hsa : IsSelfAdjoint (((2 : ℂ)⁻¹ : ℂ) • (z + star z)) := by
    rw [IsSelfAdjoint, star_smul, star_add, star_star, add_comm]
    congr 1; simp
  refine ⟨⟨((2 : ℂ)⁻¹ : ℂ) • (z + star z), hsa⟩, ?_⟩
  change seqQuot B (((2 : ℂ)⁻¹ : ℂ) • (z + star z)) = (h : CStarSequenceAlgebra B)
  rw [map_smul, map_add, map_star, hz, h.property.star_eq, Algebra.smul_def, mul_add, ← add_mul,
    ← map_add]
  have h1 : ((2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ : ℂ) = 1 := by norm_num
  rw [h1, map_one, one_mul]

end SequenceAlgebra

section ContinuousPathLift

/-- Norm bound `‖expUnitary x - 1‖ ≤ ‖x‖` for self-adjoint `x` with `‖x‖ ≤ π`. -/
lemma norm_expUnitary_sub_one_le {E : Type*} [CStarAlgebra E] (x : selfAdjoint E)
    (hx : ‖x‖ ≤ Real.pi) : ‖(selfAdjoint.expUnitary x : E) - 1‖ ≤ ‖x‖ := by
  have hsq : ‖(selfAdjoint.expUnitary x : E) - 1‖ ^ 2 = 2 * (1 - Real.cos ‖x‖) :=
    selfAdjoint.norm_sq_expUnitary_sub_one hx
  have hcos : 1 - Real.cos ‖x‖ = 2 * Real.sin (‖x‖ / 2) ^ 2 := by
    have h2 := Real.cos_two_mul' (‖x‖ / 2)
    have hmul : 2 * (‖x‖ / 2) = ‖x‖ := by ring
    rw [hmul] at h2
    nlinarith [Real.sin_sq_add_cos_sq (‖x‖ / 2)]
  have hsin : |Real.sin (‖x‖ / 2)| ≤ ‖x‖ / 2 := by
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by linarith [Real.pi_pos]))]
    exact Real.sin_le (by positivity)
  have hsq_le : ‖(selfAdjoint.expUnitary x : E) - 1‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [hsq, hcos]
    have hsin2 : Real.sin (‖x‖ / 2) ^ 2 ≤ (‖x‖ / 2) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hsin 2
    nlinarith
  exact le_of_sq_le_sq hsq_le (norm_nonneg x)

/-- Product of the first `k` exponentials of a finite list of self-adjoints. -/
noncomputable def expPrefixProd {E : Type*} [CStarAlgebra E] {M : ℕ}
    (L : Fin M → selfAdjoint E) : (k : ℕ) → k ≤ M → unitary E
  | 0, _ => 1
  | k + 1, hk => expPrefixProd L k (Nat.le_of_succ_le hk) * selfAdjoint.expUnitary (L ⟨k, hk⟩)

/-- Piecewise-exponential unitary path on `I` determined by `L : Fin M → selfAdjoint E`:
on `[k/M, (k+1)/M]`, equals `expPrefixProd L k * expUnitary ((M * t - k) • L k)`. -/
noncomputable def piecewiseExpPath {E : Type*} [CStarAlgebra E] {M : ℕ} (hM : 0 < M)
    (L : Fin M → selfAdjoint E) (t : I) : unitary E :=
  if _h1 : (t : ℝ) = 1 then
    expPrefixProd L M le_rfl
  else
    let k : ℕ := min (M - 1) (Nat.floor ((M : ℝ) * (t : ℝ)))
    have hk : k < M := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hM zero_lt_one)
    let r : ℝ := (M : ℝ) * (t : ℝ) - (k : ℝ)
    expPrefixProd L k hk.le * selfAdjoint.expUnitary (r • L ⟨k, hk⟩)

lemma piecewiseExpPath_zero {E : Type*} [CStarAlgebra E] {M : ℕ} (hM : 0 < M)
    (L : Fin M → selfAdjoint E) : piecewiseExpPath hM L 0 = 1 := by
  simp [piecewiseExpPath, expPrefixProd]

lemma piecewiseExpPath_eq_on {E : Type*} [CStarAlgebra E] {M : ℕ} (hM : 0 < M)
    (L : Fin M → selfAdjoint E) {k : ℕ} (hk : k < M) {t : I}
    (ht1 : (k : ℝ) ≤ (M : ℝ) * (t : ℝ)) (ht2 : (M : ℝ) * (t : ℝ) ≤ (k : ℝ) + 1) :
    piecewiseExpPath hM L t =
      expPrefixProd L k hk.le *
        selfAdjoint.expUnitary (((M : ℝ) * (t : ℝ) - (k : ℝ)) • L ⟨k, hk⟩) := by
  have hMt_nn : 0 ≤ (M : ℝ) * (t : ℝ) := mul_nonneg (Nat.cast_nonneg M) t.property.1
  by_cases h1 : (t : ℝ) = 1
  · have hkM : k + 1 = M := by
      have hle : (M : ℝ) ≤ (k : ℝ) + 1 := by simpa [h1] using ht2
      have hle' : M ≤ k + 1 := by exact_mod_cast hle
      omega
    have hr : (M : ℝ) * (t : ℝ) - (k : ℝ) = 1 := by
      rw [h1, mul_one, ← hkM]; push_cast; ring
    rw [piecewiseExpPath, dite_eq_left h1, hr, one_smul]
    subst hkM
    rfl
  · rw [piecewiseExpPath, dite_eq_right h1]
    have ht_lt : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 h1
    by_cases hlt : (M : ℝ) * (t : ℝ) < (k : ℝ) + 1
    · have hfl : Nat.floor ((M : ℝ) * (t : ℝ)) = k :=
        (Nat.floor_eq_iff hMt_nn).mpr ⟨ht1, hlt⟩
      have hmin : min (M - 1) (Nat.floor ((M : ℝ) * (t : ℝ))) = k := by
        rw [hfl]; exact min_eq_right (Nat.le_sub_one_of_lt hk)
      simp only [hmin]
    · have heq : (M : ℝ) * (t : ℝ) = (k + 1 : ℕ) := by
        push_cast; exact le_antisymm ht2 (le_of_not_gt hlt)
      have hk1_lt : k + 1 < M := by
        have hltM : ((k + 1 : ℕ) : ℝ) < (M : ℝ) := by
          rw [← heq]
          exact mul_lt_of_lt_one_right (Nat.cast_pos.mpr hM) ht_lt
        exact_mod_cast hltM
      have hfl : Nat.floor ((M : ℝ) * (t : ℝ)) = k + 1 := by rw [heq, Nat.floor_natCast]
      have hmin : min (M - 1) (Nat.floor ((M : ℝ) * (t : ℝ))) = k + 1 := by
        rw [hfl]; exact min_eq_right (Nat.le_sub_one_of_lt hk1_lt)
      simp only [hmin]
      have hsub0 : (M : ℝ) * (t : ℝ) - ((k + 1 : ℕ) : ℝ) = 0 := by rw [heq, sub_self]
      have hsub1 : (M : ℝ) * (t : ℝ) - (k : ℝ) = 1 := by rw [heq]; push_cast; ring
      rw [hsub0, hsub1, zero_smul, one_smul, selfAdjoint.expUnitary_zero, mul_one]
      rfl

lemma continuous_piecewiseExpPath {E : Type*} [CStarAlgebra E] {M : ℕ} (hM : 0 < M)
    (L : Fin M → selfAdjoint E) : Continuous (piecewiseExpPath hM L) := by
  have hcov : (Set.univ : Set I) =
      ⋃ k : Fin M,
        {t : I | (k.val : ℝ) ≤ (M : ℝ) * (t : ℝ) ∧
          (M : ℝ) * (t : ℝ) ≤ (k.val : ℝ) + 1} := by
    ext t
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
    have hMt_nn : 0 ≤ (M : ℝ) * (t : ℝ) := mul_nonneg (Nat.cast_nonneg M) t.property.1
    by_cases h1 : (t : ℝ) = 1
    · refine ⟨⟨M - 1, Nat.sub_lt hM zero_lt_one⟩, ?_, ?_⟩
      · have hsub : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
          rw [Nat.cast_sub (Nat.one_le_of_lt hM)]; simp
        dsimp only; rw [h1, mul_one, hsub]; linarith
      · have hsub : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
          rw [Nat.cast_sub (Nat.one_le_of_lt hM)]; simp
        dsimp only; rw [h1, mul_one, hsub]; linarith
    · have ht_lt : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 h1
      let k : ℕ := Nat.floor ((M : ℝ) * (t : ℝ))
      have hk : k < M := by
        have hlt : (M : ℝ) * (t : ℝ) < (M : ℝ) :=
          mul_lt_of_lt_one_right (Nat.cast_pos.mpr hM) ht_lt
        exact (Nat.floor_lt hMt_nn).mpr hlt
      exact ⟨⟨k, hk⟩, Nat.floor_le hMt_nn, (Nat.lt_floor_add_one _).le⟩
  rw [← continuousOn_univ, hcov]
  refine (locallyFinite_of_finite _).continuousOn_iUnion
    (fun k : Fin M ↦ ?_) (fun k : Fin M ↦ ?_)
  · exact (isClosed_le continuous_const (continuous_const.mul continuous_subtypeVal)).inter
      (isClosed_le (continuous_const.mul continuous_subtypeVal) continuous_const)
  · have hc : Continuous fun t : I ↦
        expPrefixProd L k.val k.isLt.le *
          selfAdjoint.expUnitary (((M : ℝ) * (t : ℝ) - (k.val : ℝ)) • L k) :=
      continuous_const.mul
        (selfAdjoint.continuous_expUnitary.comp
          (((continuous_const.mul continuous_subtypeVal).sub continuous_const).smul
            continuous_const))
    exact hc.continuousOn.congr fun t ht ↦ piecewiseExpPath_eq_on hM L k.isLt ht.1 ht.2

lemma mapStarAlgHom_expPrefixProd {E F : Type*} [CStarAlgebra E] [CStarAlgebra F]
    (φ : E →⋆ₐ[ℂ] F) {M : ℕ} (L : Fin M → selfAdjoint E) :
    ∀ (k : ℕ) (hk : k ≤ M),
      Unitary.mapStarAlgHom φ (expPrefixProd L k hk) =
        expPrefixProd (fun j ↦ ⟨φ (L j : E), (L j).property.map φ⟩) k hk
  | 0, _ => map_one _
  | k + 1, hk => by
    simp only [expPrefixProd, map_mul, Unitary.mapStarAlgHom_expUnitary]
    rw [mapStarAlgHom_expPrefixProd φ L k (Nat.le_of_succ_le hk)]

lemma mapStarAlgHom_piecewiseExpPath {E F : Type*} [CStarAlgebra E] [CStarAlgebra F]
    (φ : E →⋆ₐ[ℂ] F) {M : ℕ} (hM : 0 < M) (L : Fin M → selfAdjoint E) (t : I) :
    Unitary.mapStarAlgHom φ (piecewiseExpPath hM L t) =
      piecewiseExpPath hM (fun j ↦ ⟨φ (L j : E), (L j).property.map φ⟩) t := by
  by_cases h1 : (t : ℝ) = 1
  · simp only [piecewiseExpPath, dite_eq_left h1]
    exact mapStarAlgHom_expPrefixProd φ L M le_rfl
  · simp only [piecewiseExpPath, dite_eq_right h1, map_mul, Unitary.mapStarAlgHom_expUnitary]
    congr 1
    · exact mapStarAlgHom_expPrefixProd φ L _ _
    · congr 1; ext; exact LinearMapClass.map_smul_of_tower φ _ _

/-- On any single subinterval `[k/M, (k+1)/M]`, `piecewiseExpPath` is Lipschitz with constant
`M * ‖L k‖` provided `M * |t - s| * ‖L k‖ ≤ π`. -/
lemma norm_piecewiseExpPath_sub_on {E : Type*} [CStarAlgebra E] {M : ℕ} (hM : 0 < M)
    (L : Fin M → selfAdjoint E) {k : ℕ} (hk : k < M) {t s : I}
    (ht1 : (k : ℝ) ≤ (M : ℝ) * (t : ℝ)) (ht2 : (M : ℝ) * (t : ℝ) ≤ (k : ℝ) + 1)
    (hs1 : (k : ℝ) ≤ (M : ℝ) * (s : ℝ)) (hs2 : (M : ℝ) * (s : ℝ) ≤ (k : ℝ) + 1)
    (hsmall : (M : ℝ) * |(t : ℝ) - (s : ℝ)| * ‖L ⟨k, hk⟩‖ ≤ Real.pi) :
    ‖(piecewiseExpPath hM L t : E) - (piecewiseExpPath hM L s : E)‖ ≤
      (M : ℝ) * |(t : ℝ) - (s : ℝ)| * ‖L ⟨k, hk⟩‖ := by
  rw [piecewiseExpPath_eq_on hM L hk ht1 ht2, piecewiseExpPath_eq_on hM L hk hs1 hs2]
  set p := expPrefixProd L k hk.le
  set rt : ℝ := (M : ℝ) * (t : ℝ) - (k : ℝ)
  set rs : ℝ := (M : ℝ) * (s : ℝ) - (k : ℝ)
  set w := selfAdjoint.expUnitary (rs • L ⟨k, hk⟩)
  set d := selfAdjoint.expUnitary ((rt - rs) • L ⟨k, hk⟩)
  have hcomm : Commute (rs • (L ⟨k, hk⟩ : E)) ((rt - rs) • (L ⟨k, hk⟩ : E)) :=
    ((Commute.refl _).smul_left rs).smul_right (rt - rs)
  have hadd : w * d = selfAdjoint.expUnitary (rt • L ⟨k, hk⟩) := by
    rw [← Commute.expUnitary_add hcomm]
    congr 1; ext
    change rs • (L ⟨k, hk⟩ : E) + (rt - rs) • (L ⟨k, hk⟩ : E) =
      rt • (L ⟨k, hk⟩ : E)
    rw [← add_smul, add_sub_cancel]
  have hdiff : ((p * selfAdjoint.expUnitary (rt • L ⟨k, hk⟩) : unitary E) : E) -
      ((p * w : unitary E) : E) =
      ((p * w : unitary E) : E) * ((d : E) - 1) := by
    rw [← hadd]; simp only [Submonoid.coe_mul]; noncomm_ring
  rw [hdiff]
  have hnorm_u : ‖((p * w : unitary E) : E) * ((d : E) - 1)‖ = ‖(d : E) - 1‖ :=
    CStarRing.norm_coe_unitary_mul (p * w) ((d : E) - 1)
  rw [hnorm_u]
  have hrt_rs : rt - rs = (M : ℝ) * ((t : ℝ) - (s : ℝ)) := by ring
  have hnorm_x :
      ‖(rt - rs) • L ⟨k, hk⟩‖ =
        (M : ℝ) * |(t : ℝ) - (s : ℝ)| * ‖L ⟨k, hk⟩‖ := by
    rw [norm_smul, Real.norm_eq_abs, hrt_rs, abs_mul, abs_of_nonneg (Nat.cast_nonneg M)]
  calc ‖(d : E) - 1‖
      ≤ ‖(rt - rs) • L ⟨k, hk⟩‖ :=
        norm_expUnitary_sub_one_le _ (hnorm_x.symm ▸ hsmall)
    _ = (M : ℝ) * |(t : ℝ) - (s : ℝ)| * ‖L ⟨k, hk⟩‖ := hnorm_x

/-- Global Lipschitz bound for `piecewiseExpPath` with constant `M * C` whenever `‖L j‖ ≤ C`
and `M * |t - s| * C ≤ π`, splitting across at most one grid boundary if `|t - s| ≤ 1/M`. -/
lemma norm_piecewiseExpPath_sub_le {E : Type*} [CStarAlgebra E] {M : ℕ} (hM : 0 < M)
    (L : Fin M → selfAdjoint E) {C : ℝ} (hC : ∀ j, ‖L j‖ ≤ C)
    {t s : I} (hstep : (M : ℝ) * |(t : ℝ) - (s : ℝ)| ≤ 1)
    (hsmall : (M : ℝ) * |(t : ℝ) - (s : ℝ)| * C ≤ Real.pi) :
    ‖(piecewiseExpPath hM L t : E) - (piecewiseExpPath hM L s : E)‖ ≤
      (M : ℝ) * |(t : ℝ) - (s : ℝ)| * C := by
  wlog hts : (t : ℝ) ≤ (s : ℝ) generalizing t s
  · rw [norm_sub_rev, abs_sub_comm] at *
    exact this (by simpa [abs_sub_comm] using hstep) (by simpa [abs_sub_comm] using hsmall)
      (le_of_not_ge hts)
  have habs : |(t : ℝ) - (s : ℝ)| = (s : ℝ) - (t : ℝ) := by
    rw [abs_of_nonpos (sub_nonpos.mpr hts), neg_sub]
  have hMt_nn : 0 ≤ (M : ℝ) * (t : ℝ) := mul_nonneg (Nat.cast_nonneg M) t.property.1
  have hMs_nn : 0 ≤ (M : ℝ) * (s : ℝ) := mul_nonneg (Nat.cast_nonneg M) s.property.1
  have hC0 : 0 ≤ C := le_trans (norm_nonneg (L ⟨0, hM⟩)) (hC ⟨0, hM⟩)
  -- Find cell `k < M` containing `t`
  obtain ⟨k, hk, ht1, ht2⟩ : ∃ k : ℕ, ∃ _ : k < M,
      (k : ℝ) ≤ (M : ℝ) * (t : ℝ) ∧ (M : ℝ) * (t : ℝ) ≤ (k : ℝ) + 1 := by
    by_cases h1 : (t : ℝ) = 1
    · refine ⟨M - 1, Nat.sub_lt hM zero_lt_one, ?_, ?_⟩
      · have hsub : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
          rw [Nat.cast_sub (Nat.one_le_of_lt hM)]; simp
        rw [h1, mul_one, hsub]; linarith
      · have hsub : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
          rw [Nat.cast_sub (Nat.one_le_of_lt hM)]; simp
        rw [h1, mul_one, hsub]; linarith
    · have ht_lt : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 h1
      let k := Nat.floor ((M : ℝ) * (t : ℝ))
      have hk : k < M := (Nat.floor_lt hMt_nn).mpr
        (mul_lt_of_lt_one_right (Nat.cast_pos.mpr hM) ht_lt)
      exact ⟨k, hk, Nat.floor_le hMt_nn, (Nat.lt_floor_add_one _).le⟩
  by_cases hs2 : (M : ℝ) * (s : ℝ) ≤ (k : ℝ) + 1
  · have hs1 : (k : ℝ) ≤ (M : ℝ) * (s : ℝ) :=
      ht1.trans (mul_le_mul_of_nonneg_left hts (Nat.cast_nonneg M))
    have hsmk : (M : ℝ) * |(t : ℝ) - (s : ℝ)| * ‖L ⟨k, hk⟩‖ ≤ Real.pi :=
      (mul_le_mul_of_nonneg_left (hC ⟨k, hk⟩) (by positivity)).trans hsmall
    exact (norm_piecewiseExpPath_sub_on hM L hk ht1 ht2 hs1 hs2 hsmk).trans
      (mul_le_mul_of_nonneg_left (hC ⟨k, hk⟩) (by positivity))
  · -- `s` lies in the adjacent cell `k + 1 < M`, split at `m = (k + 1) / M`
    have hMs_gt : (k : ℝ) + 1 < (M : ℝ) * (s : ℝ) := lt_of_not_ge hs2
    have hk1_lt : k + 1 < M := by
      have hltM : ((k + 1 : ℕ) : ℝ) < (M : ℝ) := by
        push_cast
        exact hMs_gt.trans_le
          (by simpa using mul_le_mul_of_nonneg_left s.property.2 (Nat.cast_nonneg M))
      exact_mod_cast hltM
    let m : I := ⟨((k : ℝ) + 1) / (M : ℝ), by positivity,
      div_le_one_of_le₀ (by exact_mod_cast hk1_lt.le) (Nat.cast_nonneg M)⟩
    have hm_mul : (M : ℝ) * (m : ℝ) = (k : ℝ) + 1 :=
      mul_div_cancel₀ ((k : ℝ) + 1) (Nat.cast_ne_zero.mpr hM.ne')
    have htm : (t : ℝ) ≤ (m : ℝ) := by
      have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
      exact le_of_mul_le_mul_left (by rw [hm_mul]; exact ht2) hMpos
    have hms : (m : ℝ) ≤ (s : ℝ) := by
      have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
      exact le_of_mul_le_mul_left (by rw [hm_mul]; exact hMs_gt.le) hMpos
    have hMs_le : (M : ℝ) * (s : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 1 := by
      rw [habs] at hstep
      push_cast
      linarith
    have htm_abs : |(t : ℝ) - (m : ℝ)| = (m : ℝ) - (t : ℝ) := by
      rw [abs_of_nonpos (sub_nonpos.mpr htm), neg_sub]
    have hms_abs : |(m : ℝ) - (s : ℝ)| = (s : ℝ) - (m : ℝ) := by
      rw [abs_of_nonpos (sub_nonpos.mpr hms), neg_sub]
    have hsum_abs :
        |(t : ℝ) - (m : ℝ)| + |(m : ℝ) - (s : ℝ)| = |(t : ℝ) - (s : ℝ)| := by
      rw [htm_abs, hms_abs, habs]; ring
    have hsm1 : (M : ℝ) * |(t : ℝ) - (m : ℝ)| * ‖L ⟨k, hk⟩‖ ≤ Real.pi := by
      calc (M : ℝ) * |(t : ℝ) - (m : ℝ)| * ‖L ⟨k, hk⟩‖
          ≤ (M : ℝ) * |(t : ℝ) - (s : ℝ)| * C := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg M))
              (hC ⟨k, hk⟩) (norm_nonneg _) (by positivity)
            linarith [abs_nonneg ((m : ℝ) - (s : ℝ))]
        _ ≤ Real.pi := hsmall
    have hsm2 : (M : ℝ) * |(m : ℝ) - (s : ℝ)| * ‖L ⟨k + 1, hk1_lt⟩‖ ≤ Real.pi := by
      calc (M : ℝ) * |(m : ℝ) - (s : ℝ)| * ‖L ⟨k + 1, hk1_lt⟩‖
          ≤ (M : ℝ) * |(t : ℝ) - (s : ℝ)| * C := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg M))
              (hC ⟨k + 1, hk1_lt⟩) (norm_nonneg _) (by positivity)
            linarith [abs_nonneg ((t : ℝ) - (m : ℝ))]
        _ ≤ Real.pi := hsmall
    have hb1 := (norm_piecewiseExpPath_sub_on hM L hk ht1 ht2
      (by rw [hm_mul]; linarith) (by rw [hm_mul]) hsm1).trans
      (mul_le_mul_of_nonneg_left (hC ⟨k, hk⟩) (by positivity))
    have hb2 := (norm_piecewiseExpPath_sub_on hM L hk1_lt
      (by rw [hm_mul]; push_cast; rfl) (by rw [hm_mul]; push_cast; linarith)
      (by push_cast; exact hMs_gt.le) hMs_le hsm2).trans
      (mul_le_mul_of_nonneg_left (hC ⟨k + 1, hk1_lt⟩) (by positivity))
    calc ‖(piecewiseExpPath hM L t : E) - (piecewiseExpPath hM L s : E)‖
        = ‖((piecewiseExpPath hM L t : E) - (piecewiseExpPath hM L m : E)) +
            ((piecewiseExpPath hM L m : E) - (piecewiseExpPath hM L s : E))‖ := by
            rw [sub_add_sub_cancel]
      _ ≤ ‖(piecewiseExpPath hM L t : E) - (piecewiseExpPath hM L m : E)‖ +
            ‖(piecewiseExpPath hM L m : E) - (piecewiseExpPath hM L s : E)‖ := norm_add_le _ _
      _ ≤ (M : ℝ) * |(t : ℝ) - (m : ℝ)| * C + (M : ℝ) * |(m : ℝ) - (s : ℝ)| * C :=
            add_le_add hb1 hb2
      _ = (M : ℝ) * |(t : ℝ) - (s : ℝ)| * C := by rw [← hsum_abs]; ring

/-- Perturbation bound for unitary conjugation:
`‖(u * x * star u) - (v * x * star v)‖ ≤ 2 * ‖x‖ * ‖u - v‖`. -/
lemma norm_unitary_conj_sub_le {E : Type*} [CStarAlgebra E] (u v : unitary E) (x : E) :
    ‖(u : E) * x * star (u : E) - (v : E) * x * star (v : E)‖ ≤
      2 * ‖x‖ * ‖(u : E) - (v : E)‖ := by
  have hsplit : (u : E) * x * star (u : E) - (v : E) * x * star (v : E) =
      ((u : E) - (v : E)) * (x * star (u : E)) +
        (v : E) * (x * (star (u : E) - star (v : E))) := by
    noncomm_ring
  rw [hsplit]
  have h1 :
      ‖((u : E) - (v : E)) * (x * star (u : E))‖ ≤ ‖(u : E) - (v : E)‖ * ‖x‖ := by
    calc ‖((u : E) - (v : E)) * (x * star (u : E))‖
        ≤ ‖(u : E) - (v : E)‖ * ‖x * star (u : E)‖ := norm_mul_le _ _
      _ = ‖(u : E) - (v : E)‖ * ‖x‖ := by
            rw [← Unitary.coe_star, CStarRing.norm_mul_coe_unitary x (star u)]
  have h2 :
      ‖(v : E) * (x * (star (u : E) - star (v : E)))‖ ≤
        ‖x‖ * ‖(u : E) - (v : E)‖ := by
    rw [CStarRing.norm_coe_unitary_mul v]
    calc ‖x * (star (u : E) - star (v : E))‖
        ≤ ‖x‖ * ‖star (u : E) - star (v : E)‖ := norm_mul_le _ _
      _ = ‖x‖ * ‖(u : E) - (v : E)‖ := by rw [← star_sub, norm_star]
  calc ‖((u : E) - (v : E)) * (x * star (u : E)) +
          (v : E) * (x * (star (u : E) - star (v : E)))‖
      ≤ ‖((u : E) - (v : E)) * (x * star (u : E))‖ +
          ‖(v : E) * (x * (star (u : E) - star (v : E)))‖ := norm_add_le _ _
    _ ≤ ‖(u : E) - (v : E)‖ * ‖x‖ + ‖x‖ * ‖(u : E) - (v : E)‖ := add_le_add h1 h2
    _ = 2 * ‖x‖ * ‖(u : E) - (v : E)‖ := by ring

/-- Polymorphic approximation of any continuous unitary path `Z : I → unitary E` (`Z 0 = 1`)
by `piecewiseExpPath` using `Unitary.argSelfAdjoint` on an `M`-step uniform mesh. -/
lemma norm_piecewiseExpPath_argSelfAdjoint_sub_lt {E : Type*} [CStarAlgebra E]
    {M : ℕ} (hM : 0 < M) {η : ℝ} (hη_lt1 : η < 1)
    (Z : I → unitary E) (hZ0 : Z 0 = 1)
    (hstep_Z : ∀ t s : I, |(t : ℝ) - (s : ℝ)| ≤ 1 / (M : ℝ) →
      ‖(Z t : E) - (Z s : E)‖ < η) :
    let grid : Fin (M + 1) → I := fun j ↦
      ⟨(j.val : ℝ) / (M : ℝ), by positivity,
        div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ j.isLt) (Nat.cast_nonneg M)⟩
    let w : Fin M → unitary E := fun j ↦ (Z (grid j.castSucc))⁻¹ * Z (grid j.succ)
    let h : Fin M → selfAdjoint E := fun j ↦ Unitary.argSelfAdjoint (w j)
    ∀ t : I, ‖(piecewiseExpPath hM h t : E) - (Z t : E)‖ < 2 * η := by
  intro grid w h t
  have hw_sub : ∀ j : Fin M, ‖(w j : E) - 1‖ < η := by
    intro j
    let u0 : unitary E := (Z (grid j.castSucc))⁻¹
    have hrew : (w j : E) - 1 =
        (u0 : E) * ((Z (grid j.succ) : E) - (Z (grid j.castSucc) : E)) := by
      simp only [w, u0, Submonoid.coe_mul, mul_sub]
      congr 1
      symm
      change (((Z (grid j.castSucc))⁻¹ : unitary E) : E) * (Z (grid j.castSucc) : E) = 1
      rw [← Submonoid.coe_mul, inv_mul_cancel]; rfl
    rw [hrew, CStarRing.norm_coe_unitary_mul u0]
    refine hstep_Z (grid j.succ) (grid j.castSucc) ?_
    change |((j.val + 1 : ℕ) : ℝ) / (M : ℝ) - (j.val : ℝ) / (M : ℝ)| ≤ 1 / (M : ℝ)
    rw [← sub_div, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, abs_of_nonneg (by positivity)]
  have hexp_h : ∀ j : Fin M, selfAdjoint.expUnitary (h j) = w j := fun j ↦
    expUnitary_argSelfAdjoint ((hw_sub j).trans (hη_lt1.trans (by norm_num)))
  have hpref_Z : ∀ (k : ℕ) (hk : k ≤ M),
      expPrefixProd h k hk = Z (grid ⟨k, Nat.lt_succ_of_le hk⟩) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : grid ⟨0, Nat.lt_succ_of_le (Nat.zero_le M)⟩ = 0 := by
        apply Subtype.ext; simp [grid]
      rw [h0, hZ0]; rfl
    | succ k ih =>
      intro hk
      have hk' : k ≤ M := Nat.le_of_succ_le hk
      simp only [expPrefixProd, ih hk', hexp_h ⟨k, hk⟩]
      change Z (grid ⟨k, Nat.lt_succ_of_le hk'⟩) *
        ((Z (grid ⟨k, Nat.lt_succ_of_le hk'⟩))⁻¹ *
          Z (grid ⟨k + 1, Nat.lt_succ_of_le hk⟩)) = _
      rw [← mul_assoc, mul_inv_cancel, one_mul]
  have hMt_nn : 0 ≤ (M : ℝ) * (t : ℝ) := mul_nonneg (Nat.cast_nonneg M) t.property.1
  obtain ⟨k, hk, ht1, ht2⟩ : ∃ k : ℕ, ∃ _ : k < M,
      (k : ℝ) ≤ (M : ℝ) * (t : ℝ) ∧ (M : ℝ) * (t : ℝ) ≤ (k : ℝ) + 1 := by
    by_cases h1 : (t : ℝ) = 1
    · refine ⟨M - 1, Nat.sub_lt hM zero_lt_one, ?_, ?_⟩
      · have hsub : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
          rw [Nat.cast_sub (Nat.one_le_of_lt hM)]; simp
        rw [h1, mul_one, hsub]; linarith
      · have hsub : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
          rw [Nat.cast_sub (Nat.one_le_of_lt hM)]; simp
        rw [h1, mul_one, hsub]; linarith
    · have ht_lt : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 h1
      let k := Nat.floor ((M : ℝ) * (t : ℝ))
      have hk : k < M := (Nat.floor_lt hMt_nn).mpr
        (mul_lt_of_lt_one_right (Nat.cast_pos.mpr hM) ht_lt)
      exact ⟨k, hk, Nat.floor_le hMt_nn, (Nat.lt_floor_add_one _).le⟩
  rw [piecewiseExpPath_eq_on hM h hk ht1 ht2, hpref_Z k hk.le]
  let gk := grid ⟨k, Nat.lt_succ_of_le hk.le⟩
  let r : ℝ := (M : ℝ) * (t : ℝ) - (k : ℝ)
  have hr : r ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h1 :
      ‖((Z gk * selfAdjoint.expUnitary (r • h ⟨k, hk⟩) : unitary E) : E) - (Z gk : E)‖ <
        η := by
    have hrew :
        ((Z gk * selfAdjoint.expUnitary (r • h ⟨k, hk⟩) : unitary E) : E) - (Z gk : E) =
          (Z gk : E) * ((selfAdjoint.expUnitary (r • h ⟨k, hk⟩) : E) - 1) := by
      simp only [Submonoid.coe_mul, mul_sub, mul_one]
    rw [hrew, CStarRing.norm_coe_unitary_mul]
    exact (Unitary.norm_expUnitary_smul_argSelfAdjoint_sub_one_le (w ⟨k, hk⟩) hr
      ((hw_sub ⟨k, hk⟩).trans (hη_lt1.trans (by norm_num)))).trans_lt (hw_sub ⟨k, hk⟩)
  have h2 : ‖(Z gk : E) - (Z t : E)‖ < η := by
    refine hstep_Z gk t ?_
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    change |(k : ℝ) / (M : ℝ) - (t : ℝ)| ≤ 1 / (M : ℝ)
    rw [abs_le]
    constructor
    · have hle : (-1 / (M : ℝ) + (t : ℝ)) * (M : ℝ) ≤ (k : ℝ) := by
        have : (-1 / (M : ℝ) + (t : ℝ)) * (M : ℝ) = (M : ℝ) * (t : ℝ) - 1 := by
          field_simp [hM_pos.ne']; ring
        linarith
      have hle' := (le_div_iff₀ hM_pos).mpr hle
      have hneg : -(1 / (M : ℝ)) = -1 / (M : ℝ) := by ring
      linarith
    · have hle : ((k : ℝ) / (M : ℝ) - (t : ℝ)) * (M : ℝ) ≤ 1 := by
        have :
            ((k : ℝ) / (M : ℝ) - (t : ℝ)) * (M : ℝ) =
              (k : ℝ) - (M : ℝ) * (t : ℝ) := by
          field_simp [hM_pos.ne']
        linarith
      exact (le_div_iff₀ hM_pos).mpr hle
  calc ‖((Z gk * selfAdjoint.expUnitary (r • h ⟨k, hk⟩) : unitary E) : E) - (Z t : E)‖
      = ‖(((Z gk * selfAdjoint.expUnitary (r • h ⟨k, hk⟩) : unitary E) : E) - (Z gk : E)) +
          ((Z gk : E) - (Z t : E))‖ := by rw [sub_add_sub_cancel]
    _ ≤ _ := norm_add_le _ _
    _ < η + η := add_lt_add h1 h2
    _ = 2 * η := by ring

/-- **Continuous `U₀` Path Lifting from `CStarSequenceAlgebra B` to `B`**:
Given `H : I → (A →⋆ₐ[ℂ] B)`, a finite set `F : Finset A`, and a continuous unitary
path `Z : I → unitary (CStarSequenceAlgebra B)` with `Z 0 = 1` such that
`‖Z t * ι(H 0 a) * star (Z t) - ι(H t a)‖ < δ` for all `t : I` and `a ∈ F`,
for every `ε > 0` there exists a continuous unitary path `u : I → unitary B` with `u 0 = 1`
such that `‖u t * H 0 a * star (u t) - H t a‖ < δ + ε` for all `t : I` and `a ∈ F`. -/
theorem exists_unitaryPath_lift_of_seqPath_end {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (H : I → (A →⋆ₐ[ℂ] B)) (hH : ∀ a : A, Continuous fun t ↦ H t a)
    (F : Finset A) {δ ε : ℝ} (hε : 0 < ε)
    (Z : I → unitary (CStarSequenceAlgebra B)) (hZ_cont : Continuous Z) (hZ0 : Z 0 = 1)
    (hZ_track : ∀ t : I, ∀ a ∈ F,
      ‖(Z t : CStarSequenceAlgebra B) * seqIota B (H 0 a) *
          star (Z t : CStarSequenceAlgebra B) - seqIota B (H t a)‖ < δ) :
    ∃ u : I → unitary B, Continuous u ∧ u 0 = 1 ∧
      (∀ c : B, (Z 1 : CStarSequenceAlgebra B) = seqIota B c → ‖(u 1 : B) - c‖ < ε) ∧
      ∀ t : I, ∀ a ∈ F, ‖(u t : B) * H 0 a * star (u t : B) - H t a‖ < δ + ε := by
  -- Norm bound `K ≥ 1` covering `‖H 0 a‖` for all `a ∈ F`
  let K : ℝ := 1 + ∑ a ∈ F, ‖H 0 a‖
  have hK_ge_one : 1 ≤ K := by
    have : 0 ≤ ∑ a ∈ F, ‖H 0 a‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK_ge_one
  have hK_ge : ∀ a ∈ F, ‖H 0 a‖ ≤ K := fun a ha ↦ by
    have hle : ‖H 0 a‖ ≤ ∑ x ∈ F, ‖H 0 x‖ :=
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) ha
    linarith
  let η : ℝ := min (1 / 4) (ε / (12 * K))
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hε (by positivity))
  have hη_lt1 : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hη_bound : 12 * η * K ≤ ε := by
    have h1 : η ≤ ε / (12 * K) := min_le_right _ _
    have h12 : 0 < 12 * K := by positivity
    calc 12 * η * K = η * (12 * K) := by ring
      _ ≤ (ε / (12 * K)) * (12 * K) := mul_le_mul_of_nonneg_right h1 h12.le
      _ = ε := div_mul_cancel₀ ε h12.ne'
  -- Step 1: Uniform continuity of `Z` gives grid size `M > 0` with step oscillation `< η`
  have hZ_uc : UniformContinuous fun t : I ↦ (Z t : CStarSequenceAlgebra B) :=
    CompactSpace.uniformContinuous_of_continuous (continuous_subtypeVal.comp hZ_cont)
  rw [Metric.uniformContinuous_iff] at hZ_uc
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hZ_uc η hη_pos
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (1 / δ₁)
  have hM : 0 < M := by
    by_contra h0
    have hM0 : M = 0 := Nat.eq_zero_of_not_pos h0
    rw [hM0] at hM_gt
    exact not_lt_of_ge (div_nonneg zero_le_one hδ₁_pos.le) (by simpa using hM_gt)
  let grid : Fin (M + 1) → I := fun i ↦
    ⟨(i.val : ℝ) / (M : ℝ), by positivity,
      div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ i.isLt) (Nat.cast_nonneg M)⟩
  have hstep_Z : ∀ t s : I, |(t : ℝ) - (s : ℝ)| ≤ 1 / (M : ℝ) →
      ‖(Z t : CStarSequenceAlgebra B) - (Z s : CStarSequenceAlgebra B)‖ < η := by
    intro t s hts
    have hdist : dist t s < δ₁ := by
      change |(t : ℝ) - (s : ℝ)| < δ₁
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
      have h1 : 1 < δ₁ * (M : ℝ) := by
        rw [mul_comm]; exact (div_lt_iff₀ hδ₁_pos).mp hM_gt
      calc |(t : ℝ) - (s : ℝ)| ≤ 1 / (M : ℝ) := hts
        _ < δ₁ := (div_lt_iff₀ hM_pos).mpr h1
    simpa [dist_eq_norm] using hδ₁ hdist
  -- Step 2: Take logarithms `h_j := argSelfAdjoint (Z(j/M)⁻¹ * Z((j+1)/M))` and lift
  let w : Fin M → unitary (CStarSequenceAlgebra B) := fun j ↦
    (Z (grid j.castSucc))⁻¹ * Z (grid j.succ)
  let h : Fin M → selfAdjoint (CStarSequenceAlgebra B) := fun j ↦ Unitary.argSelfAdjoint (w j)
  have hpath_close : ∀ t : I,
      ‖(piecewiseExpPath hM h t : CStarSequenceAlgebra B) - (Z t : CStarSequenceAlgebra B)‖ <
        2 * η :=
    norm_piecewiseExpPath_argSelfAdjoint_sub_lt hM hη_lt1 Z hZ0 hstep_Z
  -- Lift each `h j` to a self-adjoint `L j : selfAdjoint (ℕ →ᵇ B)`
  have hlift : ∀ j : Fin M, ∃ L : selfAdjoint (ℕ →ᵇ B),
      seqQuot B (L : ℕ →ᵇ B) = (h j : CStarSequenceAlgebra B) :=
    fun j ↦ exists_selfAdjoint_seqQuot_eq (h j)
  choose L hL using hlift
  -- Step 3: Coordinate paths `u n t := piecewiseExpPath hM (Ln n) t` with Lipschitz bound
  let Ln : ℕ → Fin M → selfAdjoint B := fun n j ↦
    ⟨(L j : ℕ →ᵇ B) n, (L j).property.map (evalSeqHom B n)⟩
  let u : ℕ → I → unitary B := fun n t ↦ piecewiseExpPath hM (Ln n) t
  have hu_cont : ∀ n, Continuous (u n) := fun n ↦ continuous_piecewiseExpPath hM (Ln n)
  have hu0 : ∀ n, u n 0 = 1 := fun n ↦ piecewiseExpPath_zero hM (Ln n)
  let C : ℝ := 1 + ∑ j : Fin M, ‖L j‖
  have hC_pos : 0 < C := by
    have : 0 ≤ ∑ j : Fin M, ‖L j‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  have hLn_le : ∀ n (j : Fin M), ‖Ln n j‖ ≤ C := fun n j ↦ by
    have h1 : ‖Ln n j‖ ≤ ‖L j‖ :=
      BoundedContinuousFunction.norm_coe_le_norm (L j : ℕ →ᵇ B) n
    have h2 : ‖L j‖ ≤ ∑ i : Fin M, ‖L i‖ :=
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
    linarith
  -- Step 4: Uniform modulus `δ_net > 0` for all `H · a` (`a ∈ F`) and all `u n`
  let δ_u : ℝ := min (1 / (M : ℝ)) (min (Real.pi / ((M : ℝ) * C)) (η / ((M : ℝ) * C)))
  have hδu_pos : 0 < δ_u := lt_min (by positivity)
    (lt_min (div_pos Real.pi_pos (by positivity)) (div_pos hη_pos (by positivity)))
  have hδ_all_gen : ∀ S : Finset A, ∃ δ_net > 0, δ_net ≤ δ_u ∧
      ∀ a ∈ S, ∀ t s : I, |(t : ℝ) - (s : ℝ)| < δ_net → ‖H t a - H s a‖ < η := by
    classical
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨δ_u, hδu_pos, le_rfl, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
    | @insert a s _ ih =>
      obtain ⟨d₁, hd₁_pos, hd₁_le, hd₁⟩ := ih
      have huc := CompactSpace.uniformContinuous_of_continuous (hH a)
      rw [Metric.uniformContinuous_iff] at huc
      obtain ⟨d₂, hd₂_pos, hd₂⟩ := huc η hη_pos
      refine ⟨min d₁ d₂, lt_min hd₁_pos hd₂_pos, (min_le_left _ _).trans hd₁_le,
        fun x hx t r htr ↦ ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · simpa [dist_eq_norm] using hd₂ (lt_of_lt_of_le htr (min_le_right _ _))
      · exact hd₁ x hxs t r (lt_of_lt_of_le htr (min_le_left _ _))
  obtain ⟨δ_net, hδnet_pos, hδnet_le, hH_step⟩ := hδ_all_gen F
  obtain ⟨P, hP_gt⟩ := exists_nat_gt (1 / δ_net)
  have hP : 0 < P := by
    by_contra h0
    have hP0 : P = 0 := Nat.eq_zero_of_not_pos h0
    rw [hP0] at hP_gt
    exact not_lt_of_ge (div_nonneg zero_le_one hδnet_pos.le) (by simpa using hP_gt)
  have hinvP_lt : 1 / (P : ℝ) < δ_net :=
    (div_lt_iff₀ (Nat.cast_pos.mpr hP)).mpr
      (by rw [mul_comm]; exact (div_lt_iff₀ hδnet_pos).mp hP_gt)
  let net : Fin (P + 1) → I := fun p ↦
    ⟨(p.val : ℝ) / (P : ℝ), by positivity,
      div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ p.isLt) (Nat.cast_nonneg P)⟩
  -- Step 5: Intersect eventual bounds over the finite set `(Fin (P + 1)) × F`
  have hev_pair : ∀ p : Fin (P + 1), ∀ a ∈ F,
      ∀ᶠ n in atTop, ‖(u n (net p) : B) * H 0 a * star (u n (net p) : B) - H (net p) a‖ <
        δ + 4 * η * K + η := by
    intro p a ha
    let Up : unitary (ℕ →ᵇ B) := piecewiseExpPath hM L (net p)
    let x : ℕ →ᵇ B :=
      (Up : ℕ →ᵇ B) * constSeqHom B (H 0 a) * star (Up : ℕ →ᵇ B) -
        constSeqHom B (H (net p) a)
    have hx_eval : ∀ n,
        x n = (u n (net p) : B) * H 0 a * star (u n (net p) : B) - H (net p) a := by
      intro n
      have hUp_n : (Up : ℕ →ᵇ B) n = (u n (net p) : B) := by
        have := congrArg Subtype.val
          (mapStarAlgHom_piecewiseExpPath (evalSeqHom B n) hM L (net p))
        simpa [Up, u, Ln] using this
      change (Up : ℕ →ᵇ B) n * H 0 a * star ((Up : ℕ →ᵇ B) n) - H (net p) a = _
      rw [hUp_n]
    have hx_quot : seqQuot B x =
        (piecewiseExpPath hM h (net p) : CStarSequenceAlgebra B) * seqIota B (H 0 a) *
          star (piecewiseExpPath hM h (net p) : CStarSequenceAlgebra B) -
            seqIota B (H (net p) a) := by
      have hUp_q : seqQuot B (Up : ℕ →ᵇ B) =
          (piecewiseExpPath hM h (net p) : CStarSequenceAlgebra B) := by
        have hmap := congrArg Subtype.val
          (mapStarAlgHom_piecewiseExpPath (seqQuot B) hM L (net p))
        have hstep : (seqQuot B) (Up : ℕ →ᵇ B) =
            (piecewiseExpPath hM
              (fun j ↦ (⟨seqQuot B (L j : ℕ →ᵇ B), (L j).property.map (seqQuot B)⟩ :
                selfAdjoint (CStarSequenceAlgebra B))) (net p) :
                  CStarSequenceAlgebra B) := hmap
        rw [hstep]
        congr 2
        funext j
        exact Subtype.ext (hL j)
      simp only [x, map_sub, map_mul, map_star, seqIota_apply, hUp_q]
    have hnorm_q : ‖seqQuot B x‖ < δ + 4 * η * K := by
      rw [hx_quot]
      let Wp : unitary (CStarSequenceAlgebra B) := piecewiseExpPath hM h (net p)
      let Zp : unitary (CStarSequenceAlgebra B) := Z (net p)
      let x0 : CStarSequenceAlgebra B := seqIota B (H 0 a)
      let xp : CStarSequenceAlgebra B := seqIota B (H (net p) a)
      have htri : (Wp : CStarSequenceAlgebra B) * x0 * star (Wp : CStarSequenceAlgebra B) - xp =
          ((Wp : CStarSequenceAlgebra B) * x0 * star (Wp : CStarSequenceAlgebra B) -
            (Zp : CStarSequenceAlgebra B) * x0 * star (Zp : CStarSequenceAlgebra B)) +
          ((Zp : CStarSequenceAlgebra B) * x0 * star (Zp : CStarSequenceAlgebra B) - xp) := by
        abel
      change ‖(Wp : CStarSequenceAlgebra B) * x0 * star (Wp : CStarSequenceAlgebra B) - xp‖ < _
      rw [htri]
      have h1 : ‖(Wp : CStarSequenceAlgebra B) * x0 * star (Wp : CStarSequenceAlgebra B) -
          (Zp : CStarSequenceAlgebra B) * x0 * star (Zp : CStarSequenceAlgebra B)‖ ≤
          4 * η * K := by
        calc _ ≤ 2 * ‖x0‖ *
                ‖(Wp : CStarSequenceAlgebra B) - (Zp : CStarSequenceAlgebra B)‖ :=
              norm_unitary_conj_sub_le Wp Zp x0
          _ = 2 * ‖H 0 a‖ *
                ‖(Wp : CStarSequenceAlgebra B) - (Zp : CStarSequenceAlgebra B)‖ := by
              rw [norm_seqIota]
          _ ≤ 2 * K * (2 * η) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hK_ge a ha) (by positivity))
                (hpath_close (net p)).le (norm_nonneg _) (by positivity)
          _ = 4 * η * K := by ring
      have h2 : ‖(Zp : CStarSequenceAlgebra B) * x0 * star (Zp : CStarSequenceAlgebra B) - xp‖ <
          δ := hZ_track (net p) a ha
      calc ‖((Wp : CStarSequenceAlgebra B) * x0 * star (Wp : CStarSequenceAlgebra B) -
              (Zp : CStarSequenceAlgebra B) * x0 * star (Zp : CStarSequenceAlgebra B)) +
            ((Zp : CStarSequenceAlgebra B) * x0 * star (Zp : CStarSequenceAlgebra B) - xp)‖
          ≤ _ := norm_add_le _ _
        _ < 4 * η * K + δ := add_lt_add_of_le_of_lt h1 h2
        _ = δ + 4 * η * K := by ring
    filter_upwards [eventually_norm_lt_norm_seqQuot_add x hη_pos] with n hn
    rw [← hx_eval n]
    linarith
  have hev_all : ∀ᶠ n in atTop, ∀ p : Fin (P + 1), ∀ a ∈ F,
      ‖(u n (net p) : B) * H 0 a * star (u n (net p) : B) - H (net p) a‖ <
        δ + 4 * η * K + η := by
    rw [Filter.eventually_all]
    intro p
    exact Filter.eventually_all_finset F |>.mpr fun a ha ↦ hev_pair p a ha
  have hev_end : ∀ᶠ n in atTop, ∀ c : B, (Z 1 : CStarSequenceAlgebra B) = seqIota B c →
      ‖(u n 1 : B) - c‖ < ε := by
    by_cases hex : ∃ c : B, (Z 1 : CStarSequenceAlgebra B) = seqIota B c
    · obtain ⟨c₀, hc₀⟩ := hex
      let Up1 : unitary (ℕ →ᵇ B) := piecewiseExpPath hM L 1
      let xend : ℕ →ᵇ B := (Up1 : ℕ →ᵇ B) - constSeqHom B c₀
      have hUp1_n : ∀ n, (Up1 : ℕ →ᵇ B) n = (u n 1 : B) := fun n ↦ by
        have := congrArg Subtype.val
          (mapStarAlgHom_piecewiseExpPath (evalSeqHom B n) hM L 1)
        simpa [Up1, u, Ln] using this
      have hUp1_q : seqQuot B (Up1 : ℕ →ᵇ B) =
          (piecewiseExpPath hM h 1 : CStarSequenceAlgebra B) := by
        have hmap := congrArg Subtype.val
          (mapStarAlgHom_piecewiseExpPath (seqQuot B) hM L 1)
        have hstep : (seqQuot B) (Up1 : ℕ →ᵇ B) =
            (piecewiseExpPath hM
              (fun j ↦ (⟨seqQuot B (L j : ℕ →ᵇ B), (L j).property.map (seqQuot B)⟩ :
                selfAdjoint (CStarSequenceAlgebra B))) 1 :
                  CStarSequenceAlgebra B) := hmap
        rw [hstep]
        congr 2; funext j; exact Subtype.ext (hL j)
      have hnorm_end : ‖seqQuot B xend‖ < 2 * η := by
        simp only [xend, map_sub, hUp1_q, ← seqIota_apply, ← hc₀]
        exact hpath_close 1
      filter_upwards [eventually_norm_lt_norm_seqQuot_add xend hη_pos] with n hn c hc
      have hceq : c = c₀ := by
        have h0 : seqIota B (c - c₀) = 0 := by
          rw [map_sub, ← hc, ← hc₀, sub_self]
        have hn0 : ‖c - c₀‖ = 0 := by
          rw [← norm_seqIota (c - c₀), h0, norm_zero]
        exact sub_eq_zero.mp (norm_eq_zero.mp hn0)
      rw [hceq]
      have hx_n : xend n = (u n 1 : B) - c₀ := by
        change (Up1 : ℕ →ᵇ B) n - c₀ = _; rw [hUp1_n n]
      rw [← hx_n]
      have h3η : 3 * η < ε := by
        have : 12 * η ≤ 12 * η * K := le_mul_of_one_le_right (by positivity) hK_ge_one
        linarith
      linarith
    · exact Eventually.of_forall fun _ c hc ↦ absurd ⟨c, hc⟩ hex
  obtain ⟨n, hn, hn_end⟩ := (hev_all.and hev_end).exists
  -- Step 6: `u n` tracks `H` within `δ + ε` for ALL `t : I` and ALL `a ∈ F`
  refine ⟨u n, hu_cont n, hu0 n, hn_end, fun t a ha ↦ ?_⟩
  have hPt_nn : 0 ≤ (P : ℝ) * (t : ℝ) := mul_nonneg (Nat.cast_nonneg P) t.property.1
  let k : ℕ := min P (Nat.floor ((P : ℝ) * (t : ℝ)))
  have hk_le : k ≤ P := min_le_left _ _
  let p : Fin (P + 1) := ⟨k, Nat.lt_succ_of_le hk_le⟩
  have hdist_tp : |(t : ℝ) - (net p : ℝ)| ≤ 1 / (P : ℝ) := by
    have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
    change |(t : ℝ) - (k : ℝ) / (P : ℝ)| ≤ 1 / (P : ℝ)
    by_cases h1 : (t : ℝ) = 1
    · have hkP : k = P := by
        dsimp [k]; rw [h1, mul_one, Nat.floor_natCast, min_self]
      rw [h1, hkP, div_self hP_pos.ne', sub_self, abs_zero]
      positivity
    · have ht_lt : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 h1
      have hfl_lt : Nat.floor ((P : ℝ) * (t : ℝ)) < P :=
        (Nat.floor_lt hPt_nn).mpr (mul_lt_of_lt_one_right hP_pos ht_lt)
      have hk_eq : k = Nat.floor ((P : ℝ) * (t : ℝ)) := min_eq_right hfl_lt.le
      rw [hk_eq]
      have h1' : (Nat.floor ((P : ℝ) * (t : ℝ)) : ℝ) ≤ (P : ℝ) * (t : ℝ) :=
        Nat.floor_le hPt_nn
      have h2' : (P : ℝ) * (t : ℝ) < (Nat.floor ((P : ℝ) * (t : ℝ)) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hsub_nn : 0 ≤ (t : ℝ) - (Nat.floor ((P : ℝ) * (t : ℝ)) : ℝ) / (P : ℝ) := by
        rw [sub_nonneg, div_le_iff₀ hP_pos]; linarith
      rw [abs_of_nonneg hsub_nn]
      have hmul :
          ((t : ℝ) - (Nat.floor ((P : ℝ) * (t : ℝ)) : ℝ) / (P : ℝ)) *
            (P : ℝ) ≤ 1 := by
        have : ((t : ℝ) - (Nat.floor ((P : ℝ) * (t : ℝ)) : ℝ) / (P : ℝ)) * (P : ℝ) =
            (P : ℝ) * (t : ℝ) - (Nat.floor ((P : ℝ) * (t : ℝ)) : ℝ) := by
          field_simp [hP_pos.ne']
        linarith
      exact (le_div_iff₀ hP_pos).mpr hmul
  have hdist_lt : |(t : ℝ) - (net p : ℝ)| < δ_net := hdist_tp.trans_lt hinvP_lt
  have hdist_le_u : |(t : ℝ) - (net p : ℝ)| ≤ δ_u := hdist_lt.le.trans hδnet_le
  have hu_close : ‖(u n t : B) - (u n (net p) : B)‖ ≤ η := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hMC_pos : 0 < (M : ℝ) * C := mul_pos hM_pos hC_pos
    have hstep1 : (M : ℝ) * |(t : ℝ) - (net p : ℝ)| ≤ 1 := by
      have h1 : |(t : ℝ) - (net p : ℝ)| ≤ 1 / (M : ℝ) := hdist_le_u.trans (min_le_left _ _)
      calc (M : ℝ) * |(t : ℝ) - (net p : ℝ)| ≤ (M : ℝ) * (1 / (M : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 hM_pos.le
        _ = 1 := mul_one_div_cancel hM_pos.ne'
    have hsmall : (M : ℝ) * |(t : ℝ) - (net p : ℝ)| * C ≤ Real.pi := by
      have h1 : |(t : ℝ) - (net p : ℝ)| ≤ Real.pi / ((M : ℝ) * C) :=
        hdist_le_u.trans ((min_le_right _ _).trans (min_le_left _ _))
      calc (M : ℝ) * |(t : ℝ) - (net p : ℝ)| * C
          = |(t : ℝ) - (net p : ℝ)| * ((M : ℝ) * C) := by ring
        _ ≤ (Real.pi / ((M : ℝ) * C)) * ((M : ℝ) * C) :=
            mul_le_mul_of_nonneg_right h1 hMC_pos.le
        _ = Real.pi := div_mul_cancel₀ Real.pi hMC_pos.ne'
    have hbound : (M : ℝ) * |(t : ℝ) - (net p : ℝ)| * C ≤ η := by
      have h1 : |(t : ℝ) - (net p : ℝ)| ≤ η / ((M : ℝ) * C) :=
        hdist_le_u.trans ((min_le_right _ _).trans (min_le_right _ _))
      calc (M : ℝ) * |(t : ℝ) - (net p : ℝ)| * C
          = |(t : ℝ) - (net p : ℝ)| * ((M : ℝ) * C) := by ring
        _ ≤ (η / ((M : ℝ) * C)) * ((M : ℝ) * C) :=
            mul_le_mul_of_nonneg_right h1 hMC_pos.le
        _ = η := div_mul_cancel₀ η hMC_pos.ne'
    exact (norm_piecewiseExpPath_sub_le hM (Ln n) (hLn_le n) hstep1 hsmall).trans hbound
  have hH_close : ‖H t a - H (net p) a‖ < η := hH_step a ha t (net p) hdist_lt
  have hconj_close : ‖(u n t : B) * H 0 a * star (u n t : B) -
      (u n (net p) : B) * H 0 a * star (u n (net p) : B)‖ ≤ 2 * η * K := by
    calc _ ≤ 2 * ‖H 0 a‖ * ‖(u n t : B) - (u n (net p) : B)‖ :=
          norm_unitary_conj_sub_le (u n t) (u n (net p)) (H 0 a)
      _ ≤ 2 * K * η :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hK_ge a ha) (by positivity))
            hu_close (norm_nonneg _) (by positivity)
      _ = 2 * η * K := by ring
  have hsplit : (u n t : B) * H 0 a * star (u n t : B) - H t a =
      ((u n t : B) * H 0 a * star (u n t : B) -
        (u n (net p) : B) * H 0 a * star (u n (net p) : B)) +
      ((u n (net p) : B) * H 0 a * star (u n (net p) : B) - H (net p) a) +
      (H (net p) a - H t a) := by abel
  rw [hsplit]
  have hH_close' : ‖H (net p) a - H t a‖ < η := by rwa [norm_sub_rev]
  have hbase := hn p a ha
  calc ‖((u n t : B) * H 0 a * star (u n t : B) -
          (u n (net p) : B) * H 0 a * star (u n (net p) : B)) +
        ((u n (net p) : B) * H 0 a * star (u n (net p) : B) - H (net p) a) +
        (H (net p) a - H t a)‖
      ≤ ‖((u n t : B) * H 0 a * star (u n t : B) -
            (u n (net p) : B) * H 0 a * star (u n (net p) : B)) +
          ((u n (net p) : B) * H 0 a * star (u n (net p) : B) - H (net p) a)‖ +
        ‖H (net p) a - H t a‖ := norm_add_le _ _
    _ ≤ ‖(u n t : B) * H 0 a * star (u n t : B) -
            (u n (net p) : B) * H 0 a * star (u n (net p) : B)‖ +
        ‖(u n (net p) : B) * H 0 a * star (u n (net p) : B) - H (net p) a‖ +
        ‖H (net p) a - H t a‖ := add_le_add (norm_add_le _ _) le_rfl
    _ < 2 * η * K + (δ + 4 * η * K + η) + η :=
        add_lt_add (add_lt_add_of_le_of_lt hconj_close hbase) hH_close'
    _ ≤ δ + 12 * η * K := by nlinarith
    _ ≤ δ + ε := add_le_add le_rfl hη_bound

/-- Wrapper around `exists_unitaryPath_lift_of_seqPath_end` omitting the endpoint clause. -/
theorem exists_unitaryPath_lift_of_seqPath {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (H : I → (A →⋆ₐ[ℂ] B)) (hH : ∀ a : A, Continuous fun t ↦ H t a)
    (F : Finset A) {δ ε : ℝ} (hε : 0 < ε)
    (Z : I → unitary (CStarSequenceAlgebra B)) (hZ_cont : Continuous Z) (hZ0 : Z 0 = 1)
    (hZ_track : ∀ t : I, ∀ a ∈ F,
      ‖(Z t : CStarSequenceAlgebra B) * seqIota B (H 0 a) *
          star (Z t : CStarSequenceAlgebra B) - seqIota B (H t a)‖ < δ) :
    ∃ u : I → unitary B, Continuous u ∧ u 0 = 1 ∧
      ∀ t : I, ∀ a ∈ F, ‖(u t : B) * H 0 a * star (u t : B) - H t a‖ < δ + ε := by
  obtain ⟨u, hc, h0, _, htr⟩ :=
    exists_unitaryPath_lift_of_seqPath_end H hH F hε Z hZ_cont hZ0 hZ_track
  exact ⟨u, hc, h0, htr⟩

end ContinuousPathLift

section Diagonalization

/-- Norm of an isometry in any C*-algebra is `≤ 1`. -/
lemma norm_le_one_of_isometry {E : Type*} [CStarAlgebra E] {s : E} (hs : star s * s = 1) :
    ‖s‖ ≤ 1 := by
  have h1 : ‖(1 : E)‖ ≤ 1 := by
    by_cases h : ‖(1 : E)‖ = 0
    · linarith
    · have hsq : ‖(1 : E)‖ * ‖(1 : E)‖ = ‖(1 : E)‖ := by
        simpa using (CStarRing.norm_star_mul_self (x := (1 : E))).symm
      exact le_of_eq (mul_right_cancel₀ h (by simpa using hsq))
  have hsq : ‖s‖ ^ 2 ≤ 1 ^ 2 := by
    rw [sq, ← CStarRing.norm_star_mul_self, hs, one_pow]
    exact h1
  exact le_of_sq_le_sq hsq zero_le_one

/-- **Countable Central Diagonalization in `CStarSequenceAlgebra B`**:
If `B` admits approximately central pairs of orthogonal isometries on every finite subset,
then for any countable family `D : ℕ → CStarSequenceAlgebra B`, there exist exact orthogonal
isometries `S₀, S₁ ∈ CStarSequenceAlgebra B` commuting with every `D k` (and `star (D k)`). -/
theorem exists_ortho_isometries_comm_countable {B : Type*} [CStarAlgebra B]
    (hcent : ∀ (E : Finset B) (ε : ℝ), 0 < ε →
      ∃ s₀ s₁ : B, star s₀ * s₀ = 1 ∧ star s₁ * s₁ = 1 ∧ star s₀ * s₁ = 0 ∧
        ∀ b ∈ E, ‖s₀ * b - b * s₀‖ < ε ∧ ‖s₁ * b - b * s₁‖ < ε)
    (D : ℕ → CStarSequenceAlgebra B) :
    ∃ S₀ S₁ : CStarSequenceAlgebra B,
      star S₀ * S₀ = 1 ∧ star S₁ * S₁ = 1 ∧ star S₀ * S₁ = 0 ∧
      ∀ k : ℕ, Commute S₀ (D k) ∧ Commute S₀ (star (D k)) ∧
        Commute S₁ (D k) ∧ Commute S₁ (star (D k)) := by
  classical
  have hlift : ∀ k : ℕ, ∃ d : ℕ →ᵇ B, seqQuot B d = D k := fun k ↦
    seqQuot_surjective B (D k)
  choose d hd using hlift
  have hstep : ∀ n : ℕ, ∃ s₀ s₁ : B,
      star s₀ * s₀ = 1 ∧ star s₁ * s₁ = 1 ∧ star s₀ * s₁ = 0 ∧
      ∀ k ≤ n, ‖s₀ * d k n - d k n * s₀‖ < 1 / ((n : ℝ) + 1) ∧
        ‖s₀ * star (d k n) - star (d k n) * s₀‖ < 1 / ((n : ℝ) + 1) ∧
        ‖s₁ * d k n - d k n * s₁‖ < 1 / ((n : ℝ) + 1) ∧
        ‖s₁ * star (d k n) - star (d k n) * s₁‖ < 1 / ((n : ℝ) + 1) := by
    intro n
    let E : Finset B :=
      (Finset.range (n + 1)).image (fun k ↦ d k n) ∪
      (Finset.range (n + 1)).image (fun k ↦ star (d k n))
    obtain ⟨s₀, s₁, hs₀, hs₁, horth, hE⟩ :=
      hcent E (1 / ((n : ℝ) + 1)) (by positivity)
    refine ⟨s₀, s₁, hs₀, hs₁, horth, fun k hk ↦ ?_⟩
    have hmem1 : d k n ∈ E := Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩)
    have hmem2 : star (d k n) ∈ E := Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩)
    exact ⟨(hE _ hmem1).1, (hE _ hmem2).1, (hE _ hmem1).2, (hE _ hmem2).2⟩
  choose s₀ s₁ hs₀ hs₁ horth hcomm using hstep
  let b₀ : ℕ →ᵇ B := seqOfFun s₀ 1 fun n ↦ norm_le_one_of_isometry (hs₀ n)
  let b₁ : ℕ →ᵇ B := seqOfFun s₁ 1 fun n ↦ norm_le_one_of_isometry (hs₁ n)
  let S₀ : CStarSequenceAlgebra B := seqQuot B b₀
  let S₁ : CStarSequenceAlgebra B := seqQuot B b₁
  have hS₀ : star S₀ * S₀ = 1 := by
    rw [← map_star, ← map_mul, ← map_one (seqQuot B)]
    congr 1; ext n; exact hs₀ n
  have hS₁ : star S₁ * S₁ = 1 := by
    rw [← map_star, ← map_mul, ← map_one (seqQuot B)]
    congr 1; ext n; exact hs₁ n
  have hS_orth : star S₀ * S₁ = 0 := by
    rw [← map_star, ← map_mul, ← map_zero (seqQuot B)]
    congr 1; ext n; exact horth n
  have hcomm_aux : ∀ (x y : ℕ →ᵇ B),
      (∀ᶠ n in atTop, ‖x n * y n - y n * x n‖ < 1 / ((n : ℝ) + 1)) →
      Commute (seqQuot B x) (seqQuot B y) := by
    intro x y hev
    rw [Commute, SemiconjBy, ← sub_eq_zero, ← map_mul, ← map_mul, ← map_sub,
      seqQuot_eq_zero_iff]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hev.mono fun _ h ↦ h.le) tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨S₀, S₁, hS₀, hS₁, hS_orth, fun k ↦ ?_⟩
  rw [← hd k, ← map_star]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hcomm_aux b₀ (d k)
      (eventually_atTop.mpr ⟨k, fun n hn ↦ (hcomm n k hn).1⟩)
  · exact hcomm_aux b₀ (star (d k))
      (eventually_atTop.mpr ⟨k, fun n hn ↦ (hcomm n k hn).2.1⟩)
  · exact hcomm_aux b₁ (d k)
      (eventually_atTop.mpr ⟨k, fun n hn ↦ (hcomm n k hn).2.2.1⟩)
  · exact hcomm_aux b₁ (star (d k))
      (eventually_atTop.mpr ⟨k, fun n hn ↦ (hcomm n k hn).2.2.2⟩)

end Diagonalization

section PolarLift

private lemma abs_sub_one_le_norm_of_mem_spectrum {E : Type*} [CStarAlgebra E]
    {s : E} (hs : IsSelfAdjoint s) {t : ℝ} (ht : t ∈ spectrum ℝ s) :
    |t - 1| ≤ ‖s - 1‖ := by
  have hsub : s - 1 = cfc (fun x : ℝ ↦ x - 1) s := by
    rw [cfc_sub (fun x : ℝ ↦ x) (fun _ : ℝ ↦ (1 : ℝ)) s
        continuousOn_id continuousOn_const,
      cfc_id' ℝ s hs, cfc_const_one ℝ s]
  rw [← Real.norm_eq_abs, hsub]
  exact norm_apply_le_norm_cfc (fun x : ℝ ↦ x - 1) s ht
    (continuousOn_id.sub continuousOn_const) hs

/-- Inverse square root `s^{-1/2}` via continuous functional calculus on `s`. -/
noncomputable def polarInvSqrt {E : Type*} [CStarAlgebra E] (s : E) : E :=
  cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹) s

lemma isSelfAdjoint_polarInvSqrt {E : Type*} [CStarAlgebra E] (s : E) :
    IsSelfAdjoint (polarInvSqrt s) :=
  IsSelfAdjoint.cfc

private lemma continuousOn_invSqrt_spectrum {E : Type*} [CStarAlgebra E]
    {s : E} (hs : IsSelfAdjoint s) (hs_near : ‖s - 1‖ < 1 / 2) :
    ContinuousOn (fun t : ℝ ↦ (Real.sqrt t)⁻¹) (spectrum ℝ s) :=
  Real.continuous_sqrt.continuousOn.inv₀ fun t ht ↦ by
    have h1 : |t - 1| ≤ ‖s - 1‖ := abs_sub_one_le_norm_of_mem_spectrum hs ht
    have ht_pos : 0 < t := by linarith [(abs_sub_le_iff.mp h1).2]
    exact (Real.sqrt_pos.mpr ht_pos).ne'

lemma polarInvSqrt_mul_self_mul {E : Type*} [CStarAlgebra E]
    {s : E} (hs : IsSelfAdjoint s) (hs_near : ‖s - 1‖ < 1 / 2) :
    polarInvSqrt s * s * polarInvSqrt s = 1 := by
  have hcont := continuousOn_invSqrt_spectrum hs hs_near
  unfold polarInvSqrt
  nth_rw 2 [← cfc_id' ℝ s hs]
  rw [← cfc_mul (fun t : ℝ ↦ (Real.sqrt t)⁻¹) (fun t : ℝ ↦ t) s hcont continuousOn_id,
    ← cfc_mul (fun x : ℝ ↦ (Real.sqrt x)⁻¹ * x) (fun t : ℝ ↦ (Real.sqrt t)⁻¹) s
      (hcont.mul continuousOn_id) hcont]
  have hEq : Set.EqOn (fun t : ℝ ↦ (Real.sqrt t)⁻¹ * t * (Real.sqrt t)⁻¹)
      (fun _ : ℝ ↦ (1 : ℝ)) (spectrum ℝ s) := fun t ht ↦ by
    have h1 : |t - 1| ≤ ‖s - 1‖ := abs_sub_one_le_norm_of_mem_spectrum hs ht
    have ht_pos : 0 < t := by linarith [(abs_sub_le_iff.mp h1).2]
    have hne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
    field_simp [hne]; exact (Real.sq_sqrt ht_pos.le).symm
  rw [cfc_congr hEq, cfc_const_one ℝ s]

lemma norm_polarInvSqrt_sub_one_le {E : Type*} [CStarAlgebra E]
    {s : E} (hs : IsSelfAdjoint s) (hs_near : ‖s - 1‖ < 1 / 2) :
    ‖polarInvSqrt s - 1‖ ≤ 2 * ‖s - 1‖ := by
  have hcont := continuousOn_invSqrt_spectrum hs hs_near
  unfold polarInvSqrt
  nth_rw 1 [← cfc_const_one ℝ s]
  rw [← cfc_sub (fun t : ℝ ↦ (Real.sqrt t)⁻¹) (fun _ : ℝ ↦ (1 : ℝ)) s
    hcont continuousOn_const]
  refine norm_cfc_le (by positivity) fun t ht ↦ ?_
  have h1 : |t - 1| ≤ ‖s - 1‖ := abs_sub_one_le_norm_of_mem_spectrum hs ht
  have ht_gt : 1 / 2 < t := by linarith [(abs_sub_le_iff.mp h1).2]
  have hsqrt_gt : 1 / 2 < Real.sqrt t := by
    have : (1 / 2 : ℝ) ^ 2 < t := by linarith
    have h2 : Real.sqrt ((1 / 2 : ℝ) ^ 2) < Real.sqrt t :=
      Real.sqrt_lt_sqrt (by positivity) this
    rwa [Real.sqrt_sq (by positivity)] at h2
  have hsqrt_pos : 0 < Real.sqrt t := by linarith
  have hden_gt : 1 / 2 < Real.sqrt t * (1 + Real.sqrt t) := by nlinarith
  have hden_pos : 0 < Real.sqrt t * (1 + Real.sqrt t) := by linarith
  have hid : (Real.sqrt t)⁻¹ - 1 = (1 - t) / (Real.sqrt t * (1 + Real.sqrt t)) := by
    have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt (by linarith)
    field_simp [hsqrt_pos.ne', (show (0 : ℝ) < 1 + Real.sqrt t by linarith).ne']
    linarith
  rw [Real.norm_eq_abs, hid, abs_div, abs_of_pos hden_pos, abs_sub_comm]
  rw [div_le_iff₀ hden_pos]
  nlinarith [abs_nonneg (t - 1)]

/-- Polar isometry `x * (x* x)^{-1/2}` of a near-isometry `x`. -/
noncomputable def polarIsometry {E : Type*} [CStarAlgebra E] (x : E) : E :=
  x * polarInvSqrt (star x * x)

lemma star_polarIsometry_mul_self {E : Type*} [CStarAlgebra E] {x : E}
    (hx : ‖star x * x - 1‖ < 1 / 2) :
    star (polarIsometry x) * polarIsometry x = 1 := by
  have hs : IsSelfAdjoint (star x * x) := by simp [IsSelfAdjoint]
  unfold polarIsometry
  rw [star_mul, (isSelfAdjoint_polarInvSqrt (star x * x)).star_eq]
  calc polarInvSqrt (star x * x) * star x * (x * polarInvSqrt (star x * x))
      = polarInvSqrt (star x * x) * (star x * x) * polarInvSqrt (star x * x) := by
          simp only [mul_assoc]
    _ = 1 := polarInvSqrt_mul_self_mul hs hx

lemma norm_polarIsometry_sub_le {E : Type*} [CStarAlgebra E] {x : E}
    (hx : ‖star x * x - 1‖ < 1 / 2) :
    ‖polarIsometry x - x‖ ≤ 2 * ‖x‖ * ‖star x * x - 1‖ := by
  have hs : IsSelfAdjoint (star x * x) := by simp [IsSelfAdjoint]
  have hrew : polarIsometry x - x = x * (polarInvSqrt (star x * x) - 1) := by
    unfold polarIsometry; rw [mul_sub, mul_one]
  rw [hrew]
  calc ‖x * (polarInvSqrt (star x * x) - 1)‖
      ≤ ‖x‖ * ‖polarInvSqrt (star x * x) - 1‖ := norm_mul_le _ _
    _ ≤ ‖x‖ * (2 * ‖star x * x - 1‖) :=
        mul_le_mul_of_nonneg_left (norm_polarInvSqrt_sub_one_le hs hx) (norm_nonneg _)
    _ = 2 * ‖x‖ * ‖star x * x - 1‖ := by ring

lemma polarIsometry_mem_unitary {E : Type*} [CStarAlgebra E] {x : E}
    (hx_left : ‖star x * x - 1‖ < 1 / 2) (hx_right : ‖x * star x - 1‖ < 1 / 2) :
    polarIsometry x ∈ unitary E := by
  have hs : IsSelfAdjoint (star x * x) := by simp [IsSelfAdjoint]
  have hr : IsSelfAdjoint (x * star x) := by simp [IsSelfAdjoint]
  have hcont_inv : ContinuousOn (fun t : ℝ ↦ t⁻¹) (spectrum ℝ (x * star x)) :=
    continuousOn_id.inv₀ fun t ht ↦ by
      have h1 : |t - 1| ≤ ‖x * star x - 1‖ := abs_sub_one_le_norm_of_mem_spectrum hr ht
      dsimp; linarith [(abs_sub_le_iff.mp h1).2]
  have hry : (x * star x) * cfc (fun t : ℝ ↦ t⁻¹) (x * star x) = 1 := by
    nth_rw 1 [← cfc_id' ℝ (x * star x) hr]
    rw [← cfc_mul (fun t : ℝ ↦ t) (fun t : ℝ ↦ t⁻¹) (x * star x)
      continuousOn_id hcont_inv]
    have hEq : Set.EqOn (fun t : ℝ ↦ t * t⁻¹) (fun _ : ℝ ↦ (1 : ℝ))
        (spectrum ℝ (x * star x)) :=
      fun t ht ↦ by
        have h1 : |t - 1| ≤ ‖x * star x - 1‖ := abs_sub_one_le_norm_of_mem_spectrum hr ht
        exact mul_inv_cancel₀ (by linarith [(abs_sub_le_iff.mp h1).2])
    rw [cfc_congr hEq, cfc_const_one ℝ (x * star x)]
  let y : E := cfc (fun t : ℝ ↦ t⁻¹) (x * star x)
  let s : E := star x * x
  let h : E := polarInvSqrt s
  let w : E := s * h * (star x * y)
  have hvw : polarIsometry x * w = 1 := by
    change (x * h) * (s * h * (star x * y)) = 1
    calc (x * h) * (s * h * (star x * y))
        = x * (h * s * h) * (star x * y) := by simp only [mul_assoc]
      _ = x * 1 * (star x * y) := by rw [polarInvSqrt_mul_self_mul hs hx_left]
      _ = (x * star x) * y := by simp only [mul_one, mul_assoc]
      _ = 1 := hry
  have hv_left : star (polarIsometry x) * polarIsometry x = 1 :=
    star_polarIsometry_mul_self hx_left
  have hv_right : polarIsometry x * star (polarIsometry x) = 1 := by
    calc polarIsometry x * star (polarIsometry x)
        = polarIsometry x * star (polarIsometry x) * 1 := (mul_one _).symm
      _ = polarIsometry x * star (polarIsometry x) * (polarIsometry x * w) := by rw [hvw]
      _ = polarIsometry x * (star (polarIsometry x) * polarIsometry x) * w := by
          simp only [mul_assoc]
      _ = polarIsometry x * w := by rw [hv_left, mul_one]
      _ = 1 := hvw
  exact Unitary.mem_iff.mpr ⟨hv_left, hv_right⟩

/-- **Single Unitary Polar Lifting from `CStarSequenceAlgebra B` to `B`**:
Any unitary `Z : unitary (CStarSequenceAlgebra B)` approximately conjugating `seqIota B ∘ H0`
to `seqIota B ∘ H1` within `δ` on a finite set `F` lifts via polar decomposition to a unitary
`u : unitary B` conjugating `H0` to `H1` within `δ + ε` on `F`. -/
theorem exists_unitary_lift_of_seqUnitary {A B : Type*} [CStarAlgebra B]
    (H0 H1 : A → B) (F : Finset A) {δ ε : ℝ} (hε : 0 < ε)
    (Z : unitary (CStarSequenceAlgebra B))
    (hZ : ∀ a ∈ F,
      ‖(Z : CStarSequenceAlgebra B) * seqIota B (H0 a) *
          star (Z : CStarSequenceAlgebra B) - seqIota B (H1 a)‖ < δ) :
    ∃ u : unitary B, ∀ a ∈ F, ‖(u : B) * H0 a * star (u : B) - H1 a‖ < δ + ε := by
  obtain ⟨x, hx⟩ := seqQuot_surjective B (Z : CStarSequenceAlgebra B)
  have hleft_zero : seqQuot B (star x * x - 1) = 0 := by
    rw [map_sub, map_mul, map_star, map_one, hx, Unitary.coe_star_mul_self, sub_self]
  have hright_zero : seqQuot B (x * star x - 1) = 0 := by
    rw [map_sub, map_mul, map_star, map_one, hx, Unitary.mul_star_self_of_mem Z.property, sub_self]
  have hleft_tend : Tendsto (fun n ↦ ‖star (x n) * x n - 1‖) atTop (𝓝 0) :=
    (seqQuot_eq_zero_iff (star x * x - 1)).mp hleft_zero
  have hright_tend : Tendsto (fun n ↦ ‖x n * star (x n) - 1‖) atTop (𝓝 0) :=
    (seqQuot_eq_zero_iff (x * star x - 1)).mp hright_zero
  let K : ℝ := 1 + ∑ a ∈ F, ‖H0 a‖
  have hK_pos : 0 < K := by
    have : 0 ≤ ∑ a ∈ F, ‖H0 a‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  have hK_ge : ∀ a ∈ F, ‖H0 a‖ ≤ K := fun a ha ↦ by
    have hle : ‖H0 a‖ ≤ ∑ y ∈ F, ‖H0 y‖ :=
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) ha
    linarith
  let M : ℝ := 1 + ‖x‖
  have hM_pos : 0 < M := by linarith [norm_nonneg x]
  let η : ℝ := min (1 / 2) (ε / (8 * M * M * K))
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hε (by positivity))
  have hev_left : ∀ᶠ n in atTop, ‖star (x n) * x n - 1‖ < η :=
    hleft_tend.eventually (gt_mem_nhds hη_pos)
  have hev_right : ∀ᶠ n in atTop, ‖x n * star (x n) - 1‖ < 1 / 2 :=
    hright_tend.eventually (gt_mem_nhds (by norm_num))
  have hev_F : ∀ᶠ n in atTop, ∀ a ∈ F,
      ‖x n * H0 a * star (x n) - H1 a‖ < δ + ε / 2 := by
    refine (Filter.eventually_all_finset F).mpr fun a ha ↦ ?_
    let ya : ℕ →ᵇ B := x * constSeqHom B (H0 a) * star x - constSeqHom B (H1 a)
    have hya_q : seqQuot B ya = (Z : CStarSequenceAlgebra B) * seqIota B (H0 a) *
        star (Z : CStarSequenceAlgebra B) - seqIota B (H1 a) := by
      simp [ya, map_star, hx, seqIota_apply]
    filter_upwards [eventually_norm_lt_norm_seqQuot_add ya (half_pos hε)] with n hn
    have hya_n : ya n = x n * H0 a * star (x n) - H1 a := rfl
    rw [← hya_n]
    have hq_lt : ‖seqQuot B ya‖ < δ := by rw [hya_q]; exact hZ a ha
    linarith
  obtain ⟨n, hnl, hnr, hnF⟩ := (hev_left.and (hev_right.and hev_F)).exists
  have hnl_half : ‖star (x n) * x n - 1‖ < 1 / 2 := lt_of_lt_of_le hnl (min_le_left _ _)
  let u : unitary B := ⟨polarIsometry (x n), polarIsometry_mem_unitary hnl_half hnr⟩
  have hxn_le : ‖x n‖ ≤ M := by
    have : ‖x n‖ ≤ ‖x‖ := BoundedContinuousFunction.norm_coe_le_norm x n
    linarith
  have hu_le : ‖(u : B)‖ ≤ 1 := norm_le_one_of_isometry (Unitary.coe_star_mul_self u)
  have hu_close : ‖(u : B) - x n‖ ≤ 2 * M * η := by
    calc ‖(u : B) - x n‖ ≤ 2 * ‖x n‖ * ‖star (x n) * x n - 1‖ :=
          norm_polarIsometry_sub_le hnl_half
      _ ≤ 2 * M * η := mul_le_mul (mul_le_mul_of_nonneg_left hxn_le (by positivity))
          hnl.le (norm_nonneg _) (by positivity)
  refine ⟨u, fun a ha ↦ ?_⟩
  have hconj_diff : ‖(u : B) * H0 a * star (u : B) - x n * H0 a * star (x n)‖ ≤
      (1 + M) * K * (2 * M * η) := by
    have hid : (u : B) * H0 a * star (u : B) - x n * H0 a * star (x n) =
        ((u : B) - x n) * H0 a * star (u : B) + x n * H0 a * (star (u : B) - star (x n)) := by
      noncomm_ring
    rw [hid]
    have h1 : ‖((u : B) - x n) * H0 a * star (u : B)‖ ≤ 1 * K * (2 * M * η) := by
      calc ‖((u : B) - x n) * H0 a * star (u : B)‖
          ≤ ‖(u : B) - x n‖ * ‖H0 a‖ * ‖star (u : B)‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ = ‖(u : B) - x n‖ * ‖H0 a‖ * ‖(u : B)‖ := by rw [norm_star]
        _ ≤ (2 * M * η) * K * 1 :=
            mul_le_mul (mul_le_mul hu_close (hK_ge a ha) (norm_nonneg _) (by positivity))
              hu_le (norm_nonneg _) (by positivity)
        _ = 1 * K * (2 * M * η) := by ring
    have h2 : ‖x n * H0 a * (star (u : B) - star (x n))‖ ≤ M * K * (2 * M * η) := by
      calc ‖x n * H0 a * (star (u : B) - star (x n))‖
          ≤ ‖x n‖ * ‖H0 a‖ * ‖star (u : B) - star (x n)‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ = ‖x n‖ * ‖H0 a‖ * ‖(u : B) - x n‖ := by rw [← star_sub, norm_star]
        _ ≤ M * K * (2 * M * η) :=
            mul_le_mul (mul_le_mul hxn_le (hK_ge a ha) (norm_nonneg _) (by positivity))
              hu_close (norm_nonneg _) (by positivity)
    calc ‖((u : B) - x n) * H0 a * star (u : B) + x n * H0 a * (star (u : B) - star (x n))‖
        ≤ _ := norm_add_le _ _
      _ ≤ 1 * K * (2 * M * η) + M * K * (2 * M * η) := add_le_add h1 h2
      _ = (1 + M) * K * (2 * M * η) := by ring
  have hterm_le : (1 + M) * K * (2 * M * η) ≤ ε / 2 := by
    have h1M : 1 + M ≤ 2 * M := by linarith [norm_nonneg x]
    have hη_le : η ≤ ε / (8 * M * M * K) := min_le_right _ _
    have hden : 0 < 8 * M * M * K := by positivity
    calc (1 + M) * K * (2 * M * η)
        ≤ (2 * M) * K * (2 * M * η) := by
          gcongr
      _ = 4 * M * M * K * η := by ring
      _ ≤ 4 * M * M * K * (ε / (8 * M * M * K)) := by gcongr
      _ = ε / 2 := by field_simp [hM_pos.ne', hK_pos.ne']; ring
  have hsplit : (u : B) * H0 a * star (u : B) - H1 a =
      ((u : B) * H0 a * star (u : B) - x n * H0 a * star (x n)) +
      (x n * H0 a * star (x n) - H1 a) := by abel
  rw [hsplit]
  calc ‖((u : B) * H0 a * star (u : B) - x n * H0 a * star (x n)) +
        (x n * H0 a * star (x n) - H1 a)‖
      ≤ _ := norm_add_le _ _
    _ < (1 + M) * K * (2 * M * η) + (δ + ε / 2) := add_lt_add_of_le_of_lt hconj_diff (hnF a ha)
    _ ≤ ε / 2 + (δ + ε / 2) := add_le_add hterm_le le_rfl
    _ = δ + ε := by ring

end PolarLift

end CStarAlgebra.Kirchberg
