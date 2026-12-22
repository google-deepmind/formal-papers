module

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import PaperLib.Analysis.Semigroups.Balakrishnan
public import PaperLib.Analysis.Semigroups.NonUniformStability

/-!
# Borichev–Tomilov Polynomial Stability Theorem

This module proves the **Borichev–Tomilov polynomial stability theorem** for uniformly bounded
complex-linear $C_0$-semigroups $(S(t))_{t \ge 0}$ on complex Hilbert spaces $H$ and every
order $\alpha > 0$:
$$S \text{ is polynomially stable of order } \alpha
  \iff i\mathbb{R} \subseteq \rho(A) \text{ and }
       \|R(i\omega, A)\| = O\bigl((1 + |\omega|)^{1/\alpha}\bigr) \quad (\omega \in \mathbb{R}).$$

The proof combines the Balakrishnan fractional inverse powers $(-A)^{-r}$ from
`PaperLib.Analysis.Semigroups.Balakrishnan` with the Hilbert-space Bochner–Plancherel theorem
from `PaperLib.Analysis.Fourier.BochnerPlancherel`:

1. Decomposing $\beta = \lfloor\beta\rfloor + \theta$ via `negPow` and combining iterated resolvent
   identities with `norm_resolvent_comp_negPow_le` yields a uniform operator-norm bound
   $\|R(i\omega, A) \circ (-A)^{-\beta}\| \le B$ across all $\omega \in \mathbb{R}$ whenever
   $\|R(i\omega, A)\| \le K (1 + |\omega|)^\beta$ (`norm_resolvent_imag_comp_negPow_le`).
2. For any $T > 0$ and $y \in D(A)$, integrating
   $\frac{\mathrm{d}}{\mathrm{d}t}\bigl(e^{-i\omega t} t(T - t) S(t) (-A)^{-1/\alpha} y\bigr)$ on
   $[0, T]$ and applying $R(i\omega, A)$ produces the pointwise Fourier identity
   $$\mathcal{F}_B\bigl(\mathbf{1}_{(0, T)}(t)\, t(T - t)\, S(t)(-A)^{-1/\alpha} y\bigr)(\omega)
     = \bigl(R(i\omega, A) \circ (-A)^{-1/\alpha}\bigr)
       \mathcal{F}_B\bigl(\mathbf{1}_{(0, T)}(t)\, (T - 2t)\, S(t) y\bigr)(\omega).$$
3. Applying the Bochner–Plancherel identity
   `MeasureTheory.Integrable.integral_norm_sq_bochnerFourier_eq` and restricting the left-hand
   integral to $(T / 4, 3 T / 4)$ yields the order-$1$ decay bound
   $\|S(s)(-A)^{-1/\alpha} y\| \le C_1 (1 + s)^{-1} \|y\|$, first on $D(A)$ and then on all $H$
   by density (`S.dense_domain`).
4. Iterating $m = \lfloor \alpha \rfloor + 1$ times via `negPow_pow` and `realOperator_negPow_comm`
   gives $\|S(s)(-A)^{-m/\alpha} y\| \le C_m (1 + s)^{-m} \|y\|$ with $r = m / \alpha \ge 1$, and
   the moment interpolation inequality `norm_resolvent_zero_apply_le_interp` applied to $S(s) y$
   concludes $\|S(s) R(0, A) y\| \le C_2 (1 + s)^{-\alpha} \|y\|$.

## Main declarations

* `TauCeti.Semigroups.StronglyContinuousSemigroup.norm_resolvent_imag_comp_negPow_le`:
  uniform imaginary-axis bound $\|R(i\omega, A) \circ (-A)^{-\beta}\| \le B$ from
  $\|R(i\omega, A)\| \le K (1 + |\omega|)^\beta$.
* `StronglyContinuousSemigroup.isPolynomiallyStableOfOrder_of_resolvent_poly_imag`:
  sufficiency direction of the Borichev–Tomilov theorem on complex Hilbert spaces for all
  $\alpha > 0$.
* `StronglyContinuousSemigroup.isPolynomiallyStableOfOrder_iff_resolvent_poly_imag`:
  Borichev–Tomilov equivalence in explicit resolvent-bound form.
* `StronglyContinuousSemigroup.isPolynomiallyStableOfOrder_iff_limsup_poly_resolvent_imag`:
  Borichev–Tomilov equivalence in `limsup` form.
* `TauCeti.Semigroups.borichevTomilov_complex_witness`:
  positive and negative nontrivial witnesses on $\mathbb{C}$.
-/

public section
noncomputable section

open MeasureTheory Complex Real Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace TauCeti.Semigroups

namespace StronglyContinuousSemigroup

/-! ### Section 1: Uniform imaginary-axis bound for `R(iω, A) ∘ (-A)^{-β}` -/

section ResolventNegPowImag

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

omit [CompleteSpace X] in
/-- Iterated resolvent Remainder bound on `{ω : ℝ | 1 ≤ |ω|}`:
`‖R(iω, A) ∘ R(0, A)^n - (-iω)⁻ⁿ • R(iω, A)‖ ≤ D_n`. -/
private lemma norm_resolvent_imag_comp_pow_sub_le {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) (h0 : (0 : ℂ) ∈ (S.complexGenerator hS).continuousResolventSet)
    (h_imag : ∀ ω : ℝ, (ω : ℂ) * I ∈ (S.complexGenerator hS).continuousResolventSet) (n : ℕ) :
    ∃ Dn > 0, ∀ {ω : ℝ}, 1 ≤ |ω| →
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I) ∘L
          (LinearPMap.resolvent (S.complexGenerator hS) 0 ^ n) -
        (((-(((ω : ℂ) * I)))⁻¹) ^ n) •
          LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖ ≤ Dn := by
  set A := S.complexGenerator hS
  set R0 := A.resolvent 0
  induction n with
  | zero =>
    refine ⟨1, zero_lt_one, fun {ω} _ ↦ ?_⟩
    simp [ContinuousLinearMap.one_def]
  | succ m ihm =>
    obtain ⟨Dm, hDm_pos, hDm⟩ := ihm
    refine ⟨‖R0 ^ (m + 1)‖ + Dm, by positivity, fun {ω} hω1 ↦ ?_⟩
    set z : ℂ := (ω : ℂ) * I
    have hω_pos : 0 < |ω| := lt_of_lt_of_le zero_lt_one hω1
    have hz_mem : z ∈ A.continuousResolventSet := h_imag ω
    have hz_norm : ‖z‖ = |ω| := by simp [z]
    have hz_ne : z ≠ 0 := fun h ↦ by rw [h, norm_zero] at hz_norm; linarith
    have hid := LinearPMap.resolvent_sub_resolvent hz_mem h0
    have hprod1 : A.resolvent z ∘L R0 = z⁻¹ • (R0 - A.resolvent z) := by
      have hsub : A.resolvent z - R0 = -z • (A.resolvent z ∘L R0) := by simpa [R0] using hid
      have h1 : z • (A.resolvent z ∘L R0) = R0 - A.resolvent z := by
        calc z • (A.resolvent z ∘L R0) = -(-z • (A.resolvent z ∘L R0)) := by rw [neg_smul, neg_neg]
          _ = -(A.resolvent z - R0) := by rw [hsub]
          _ = R0 - A.resolvent z := neg_sub _ _
      rw [← h1, smul_smul, inv_mul_cancel₀ hz_ne, one_smul]
    have hR_succ : R0 ^ (m + 1) = R0 ∘L (R0 ^ m) := by
      rw [pow_succ', ContinuousLinearMap.mul_def]
    have hdiff_eq : A.resolvent z ∘L (R0 ^ (m + 1)) - ((-z)⁻¹ ^ (m + 1)) • A.resolvent z =
        z⁻¹ • (R0 ^ (m + 1) - (A.resolvent z ∘L (R0 ^ m) - ((-z)⁻¹ ^ m) • A.resolvent z)) := by
      have hpow_neg : (-z)⁻¹ ^ (m + 1) = -(z⁻¹ * (-z)⁻¹ ^ m) := by
        rw [pow_succ', inv_neg, neg_mul]
      rw [hR_succ, ← ContinuousLinearMap.comp_assoc, hprod1,
        ContinuousLinearMap.smul_comp, ContinuousLinearMap.sub_comp, ← hR_succ,
        hpow_neg, neg_smul, sub_neg_eq_add]
      module
    rw [hdiff_eq, norm_smul, norm_inv, hz_norm]
    have hinv_le1 : |ω|⁻¹ ≤ 1 := (inv_le_one₀ hω_pos).mpr hω1
    calc |ω|⁻¹ * ‖R0 ^ (m + 1) - (A.resolvent z ∘L (R0 ^ m) - ((-z)⁻¹ ^ m) • A.resolvent z)‖
        ≤ 1 * (‖R0 ^ (m + 1)‖ + Dm) :=
          mul_le_mul hinv_le1 ((norm_sub_le _ _).trans (add_le_add le_rfl (hDm hω1)))
            (norm_nonneg _) zero_le_one
      _ = ‖R0 ^ (m + 1)‖ + Dm := one_mul _

/-- **Uniform imaginary-axis bound for `R(iω, A) ∘ (-A)^{-β}`**:
if `S` is a uniformly bounded complex-linear semigroup on a complex Banach space `X`,
`iℝ ⊆ ρ(A)`, and `‖R(iω, A)‖ ≤ K * (1 + |ω|) ^ β` (`β ≥ 0`), then there exists `B > 0`
such that `‖R(iω, A) ∘L S.negPow hS β‖ ≤ B` for every `ω ∈ ℝ`. -/
theorem norm_resolvent_imag_comp_negPow_le {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) {M K β : ℝ} (hb : S.HasGrowthBound 0 M) (hβ : 0 ≤ β)
    (h_imag : ∀ ω : ℝ, (ω : ℂ) * I ∈ (S.complexGenerator hS).continuousResolventSet)
    (hup : ∀ ω : ℝ,
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖ ≤ K * (1 + |ω|) ^ β) :
    ∃ B > 0, ∀ ω : ℝ,
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I) ∘L S.negPow hS β‖ ≤ B := by
  set A := S.complexGenerator hS
  have h0 : (0 : ℂ) ∈ A.continuousResolventSet := by simpa using h_imag 0
  set K₁ : ℝ := max K 1
  have hK₁_pos : 0 < K₁ := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
  have hup₁ : ∀ ω : ℝ, ‖A.resolvent ((ω : ℂ) * I)‖ ≤ K₁ * (1 + |ω|) ^ β := fun ω ↦
    (hup ω).trans (mul_le_mul_of_nonneg_right (le_max_left K 1) (by positivity))
  set n : ℕ := ⌊β⌋₊
  set θ : ℝ := β - (n : ℝ)
  have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le hβ)
  have hθ1 : θ ≤ 1 := (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one β)).le
  have hneg_decomp : S.negPow hS β = (A.resolvent 0 ^ n) ∘L S.negPow hS θ := by
    rw [show β = (n : ℝ) + θ by dsimp [θ]; ring,
      ← S.negPow_add hS hb h0 (Nat.cast_nonneg n) hθ0, S.negPow_natCast hS n]
  obtain ⟨Dn, hDn_pos, hDn⟩ := norm_resolvent_imag_comp_pow_sub_le hS h0 h_imag n
  obtain ⟨Cθ, hCθ_pos, hCθ⟩ := S.norm_resolvent_comp_negPow_le hS hb h0 hθ0 hθ1
  set B_small : ℝ := K₁ * (2 : ℝ) ^ β * ‖S.negPow hS β‖ + 1
  set B_big : ℝ := Dn * ‖S.negPow hS θ‖ + Cθ * (1 + K₁ * (2 : ℝ) ^ β)
  refine ⟨max B_small B_big, by positivity, fun ω ↦ ?_⟩
  set z : ℂ := (ω : ℂ) * I
  by_cases hω1 : |ω| < 1
  · have hpow_le : (1 + |ω|) ^ β ≤ (2 : ℝ) ^ β :=
      Real.rpow_le_rpow (by positivity) (by linarith) hβ
    have hRz_le : ‖A.resolvent z‖ ≤ K₁ * (2 : ℝ) ^ β :=
      (hup₁ ω).trans (mul_le_mul_of_nonneg_left hpow_le hK₁_pos.le)
    calc ‖A.resolvent z ∘L S.negPow hS β‖
        ≤ ‖A.resolvent z‖ * ‖S.negPow hS β‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (K₁ * (2 : ℝ) ^ β) * ‖S.negPow hS β‖ :=
          mul_le_mul_of_nonneg_right hRz_le (norm_nonneg _)
      _ ≤ B_small := by dsimp [B_small]; linarith
      _ ≤ max B_small B_big := le_max_left _ _
  · push Not at hω1
    have hω_pos : 0 < |ω| := lt_of_lt_of_le zero_lt_one hω1
    have hz_im : z.im = ω := by simp [z]
    have hz_im_ne : z.im ≠ 0 := by rw [hz_im]; exact fun h ↦ hω_pos.ne' (by simp [h])
    set Q := A.resolvent z ∘L (A.resolvent 0 ^ n) - ((-z)⁻¹ ^ n) • A.resolvent z
    have hdecomp_z : A.resolvent z ∘L S.negPow hS β =
        Q ∘L S.negPow hS θ + ((-z)⁻¹ ^ n) • (A.resolvent z ∘L S.negPow hS θ) := by
      rw [hneg_decomp, ← ContinuousLinearMap.comp_assoc]
      dsimp only [Q]
      rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.smul_comp, sub_add_cancel]
    rw [hdecomp_z]
    have h1 : ‖Q ∘L S.negPow hS θ‖ ≤ Dn * ‖S.negPow hS θ‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hDn hω1) (norm_nonneg _))
    have hzn_norm : ‖(-z)⁻¹ ^ n‖ = |ω| ^ (-(n : ℝ)) := by
      rw [norm_pow, norm_inv, norm_neg, show ‖z‖ = |ω| by simp [z],
        ← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul hω_pos.le, neg_one_mul]
    have hθ_bound := hCθ (h_imag ω) hz_im_ne
    rw [hz_im] at hθ_bound
    have hpow_prod : |ω| ^ (-(n : ℝ)) * |ω| ^ (-θ) = |ω| ^ (-β) := by
      rw [← Real.rpow_add hω_pos]; congr 1; dsimp [θ]; ring
    have h1ω_le : 1 + |ω| ≤ 2 * |ω| := by linarith
    have h1ω_pow : (1 + |ω|) ^ β ≤ (2 : ℝ) ^ β * |ω| ^ β := by
      rw [← Real.mul_rpow zero_le_two hω_pos.le]
      exact Real.rpow_le_rpow (by positivity) h1ω_le hβ
    have hω_negβ_le1 : |ω| ^ (-β) ≤ 1 := by
      rw [← Real.rpow_zero |ω|]
      exact Real.rpow_le_rpow_of_exponent_le hω1 (by linarith)
    have hω_cancel : |ω| ^ (-β) * |ω| ^ β = 1 := by
      rw [← Real.rpow_add hω_pos, neg_add_cancel, Real.rpow_zero]
    have h2 : ‖((-z)⁻¹ ^ n) • (A.resolvent z ∘L S.negPow hS θ)‖ ≤
        Cθ * (1 + K₁ * (2 : ℝ) ^ β) := by
      rw [norm_smul, hzn_norm]
      calc |ω| ^ (-(n : ℝ)) * ‖A.resolvent z ∘L S.negPow hS θ‖
          ≤ |ω| ^ (-(n : ℝ)) * (Cθ * |ω| ^ (-θ) * (1 + ‖A.resolvent z‖)) :=
            mul_le_mul_of_nonneg_left hθ_bound (by positivity)
        _ = Cθ * (|ω| ^ (-(n : ℝ)) * |ω| ^ (-θ)) * (1 + ‖A.resolvent z‖) := by ring
        _ = Cθ * |ω| ^ (-β) * (1 + ‖A.resolvent z‖) := by rw [hpow_prod]
        _ ≤ Cθ * |ω| ^ (-β) * (1 + K₁ * ((2 : ℝ) ^ β * |ω| ^ β)) := by
            gcongr
            exact (hup₁ ω).trans (mul_le_mul_of_nonneg_left h1ω_pow hK₁_pos.le)
        _ = Cθ * (|ω| ^ (-β) + K₁ * (2 : ℝ) ^ β * (|ω| ^ (-β) * |ω| ^ β)) := by ring
        _ = Cθ * (|ω| ^ (-β) + K₁ * (2 : ℝ) ^ β) := by rw [hω_cancel, mul_one]
        _ ≤ Cθ * (1 + K₁ * (2 : ℝ) ^ β) := by gcongr
    exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans (le_max_right B_small B_big)

end ResolventNegPowImag

/-! ### Section 2: Cutoff Fourier–Plancherel argument and Borichev–Tomilov theorem -/

section BorichevTomilov

/-- Cutoff integration-by-parts identity on `[0, T]` (`T > 0`) for any `x ∈ D(A)` and `ω : ℝ` with
`iω ∈ ρ(A)`:
`∫ t in 0..T, e^{-iω t} • ((t * (T - t)) • S(t) x) =
  R(iω, A) (∫ t in 0..T, e^{-iω t} • ((T - 2 * t) • S(t) x))`. -/
private lemma cutoff_bochner_resolvent_eq {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) {T : ℝ} (hT : 0 < T) {ω : ℝ}
    (hω : (ω : ℂ) * I ∈ (S.complexGenerator hS).continuousResolventSet)
    (x : (S.complexGenerator hS).domain) :
    ∫ t in (0 : ℝ)..T,
        Complex.exp (-((ω : ℂ) * I * (t : ℂ))) • ((t * (T - t)) • S.realOperator t (x : X)) =
      LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)
        (∫ t in (0 : ℝ)..T,
          Complex.exp (-((ω : ℂ) * I * (t : ℂ))) • ((T - 2 * t) • S.realOperator t (x : X))) := by
  let A := S.complexGenerator hS
  let z : ℂ := (ω : ℂ) * I
  let Ax : X := A x
  have hx_dom : (x : X) ∈ S.domain := by
    have hx' : (x : X) ∈ S.complexDomain hS := by
      rw [← S.complexGenerator_domain hS]; exact x.property
    exact (S.mem_complexDomain_iff hS _).mp hx'
  let f : ℝ → X := fun t ↦
    (Complex.exp (-(z * (t : ℂ))) * ((t * (T - t) : ℝ) : ℂ)) • S.realOperator t (x : X)
  let f' : ℝ → X := fun t ↦
    Complex.exp (-(z * (t : ℂ))) •
      (((T - 2 * t) • S.realOperator t (x : X)) +
        ((t * (T - t)) • S.realOperator t (Ax - z • (x : X))))
  have hf_cont : ContinuousOn f (Icc 0 T) :=
    (show Continuous fun t : ℝ ↦ Complex.exp (-(z * (t : ℂ))) * ((t * (T - t) : ℝ) : ℂ) by
      fun_prop).continuousOn.smul ((S.realOperator_continuousOn_Ici (x : X)).mono fun _ ht ↦ ht.1)
  have hf'_cont : ContinuousOn f' (Icc 0 T) := by
    refine (show Continuous fun t : ℝ ↦ Complex.exp (-(z * (t : ℂ))) by
      fun_prop).continuousOn.smul (ContinuousOn.add ?_ ?_)
    · exact (by fun_prop : Continuous fun t : ℝ ↦ T - 2 * t).continuousOn.smul
        ((S.realOperator_continuousOn_Ici (x : X)).mono fun _ ht ↦ ht.1)
    · exact (by fun_prop : Continuous fun t : ℝ ↦ t * (T - t)).continuousOn.smul
        ((S.realOperator_continuousOn_Ici _).mono fun _ ht ↦ ht.1)
  have hf'_int : IntervalIntegrable f' volume 0 T := by
    apply ContinuousOn.intervalIntegrable; rwa [uIcc_of_le hT.le]
  have hf_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt f (f' t) t := by
    intro t ht
    have hexp : HasDerivAt (fun u : ℝ ↦ Complex.exp (-(z * (u : ℂ))))
        (-z * Complex.exp (-(z * (t : ℂ)))) t := by
      have hlin : HasDerivAt (fun u : ℝ ↦ -(z * (u : ℂ))) (-z) t := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul z).fun_neg
      simpa [Function.comp_def, mul_comm] using
        (Complex.hasDerivAt_exp (-(z * (t : ℂ)))).comp t hlin
    have hpoly_real : HasDerivAt (fun u : ℝ ↦ u * (T - u)) (T - 2 * t) t := by
      refine ((hasDerivAt_id t).mul ((hasDerivAt_const t T).sub (hasDerivAt_id t))).congr_deriv ?_
      dsimp; ring
    have hpoly : HasDerivAt (fun u : ℝ ↦ ((u * (T - u) : ℝ) : ℂ)) ((T - 2 * t : ℝ) : ℂ) t := by
      simpa using HasDerivAt.ofReal_comp hpoly_real
    have hsc := hexp.mul hpoly
    have horbit : HasDerivAt (fun u : ℝ ↦ S.realOperator u (x : X)) (S.realOperator t Ax) t := by
      have h1 := (S.realOperator_hasDerivWithinAt_Ici ⟨(x : X), hx_dom⟩ ht.1.le).hasDerivAt
        (Ici_mem_nhds ht.1)
      have hgen : S.generator ⟨S.realOperator t (x : X), by
            rw [S.generator_domain]; exact S.realOperator_mem_domain hx_dom⟩ =
          S.realOperator t Ax := by
        rw [S.realOperator_generator_map ⟨(x : X), hx_dom⟩]
        exact congrArg (S.realOperator t) (S.complexGenerator_apply hS x).symm
      rwa [hgen] at h1
    refine (hsc.smul horbit).congr_deriv ?_
    dsimp only [f', Pi.mul_apply]
    rw [← Complex.coe_smul (T - 2 * t), ← Complex.coe_smul (t * (T - t)),
      map_sub, hS.realOperator_map_smul, smul_add, smul_sub]
    module
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hf_cont hf_deriv hf'_int
  have hf0 : f 0 = 0 := by simp [f]
  have hfT : f T = 0 := by simp [f]
  rw [hf0, hfT, sub_zero] at hftc
  have hi1 : IntervalIntegrable
      (fun t : ℝ ↦ Complex.exp (-(z * (t : ℂ))) • ((T - 2 * t) • S.realOperator t (x : X)))
      volume 0 T := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hT.le]
    exact (show Continuous fun t : ℝ ↦ Complex.exp (-(z * (t : ℂ))) by
      fun_prop).continuousOn.smul ((by fun_prop : Continuous fun t : ℝ ↦ T - 2 * t
        ).continuousOn.smul ((S.realOperator_continuousOn_Ici (x : X)).mono fun _ ht ↦ ht.1))
  have hi2 : IntervalIntegrable
      (fun t : ℝ ↦ Complex.exp (-(z * (t : ℂ))) •
        ((t * (T - t)) • S.realOperator t (Ax - z • (x : X))))
      volume 0 T := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hT.le]
    exact (show Continuous fun t : ℝ ↦ Complex.exp (-(z * (t : ℂ))) by
      fun_prop).continuousOn.smul ((by fun_prop : Continuous fun t : ℝ ↦ t * (T - t)
        ).continuousOn.smul ((S.realOperator_continuousOn_Ici _).mono fun _ ht ↦ ht.1))
  have hsplit : ∫ t in (0 : ℝ)..T, f' t =
      (∫ t in (0 : ℝ)..T,
        Complex.exp (-(z * (t : ℂ))) • ((T - 2 * t) • S.realOperator t (x : X))) +
      ∫ t in (0 : ℝ)..T,
        Complex.exp (-(z * (t : ℂ))) • ((t * (T - t)) • S.realOperator t (Ax - z • (x : X))) := by
    simp_rw [show ∀ t, f' t =
      Complex.exp (-(z * (t : ℂ))) • ((T - 2 * t) • S.realOperator t (x : X)) +
        Complex.exp (-(z * (t : ℂ))) • ((t * (T - t)) • S.realOperator t (Ax - z • (x : X)))
      from fun t ↦ smul_add _ _ _]
    exact intervalIntegral.integral_add hi1 hi2
  rw [hsplit] at hftc
  have heq_neg : (∫ t in (0 : ℝ)..T,
        Complex.exp (-(z * (t : ℂ))) • ((T - 2 * t) • S.realOperator t (x : X))) =
      -(∫ t in (0 : ℝ)..T,
        Complex.exp (-(z * (t : ℂ))) • ((t * (T - t)) • S.realOperator t (Ax - z • (x : X)))) :=
    eq_neg_of_add_eq_zero_left hftc
  rw [heq_neg, ← intervalIntegral.integral_neg]
  let RzR : X →L[ℝ] X := (A.resolvent z).restrictScalars ℝ
  have hcomm_int := RzR.intervalIntegral_comp_comm hi2.neg
  dsimp only [Pi.neg_apply] at hcomm_int
  change _ = RzR (∫ t in (0 : ℝ)..T,
    -(Complex.exp (-(z * (t : ℂ))) • ((t * (T - t)) • S.realOperator t (Ax - z • (x : X)))))
  rw [← hcomm_int]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  dsimp only [RzR, A, z, Ax]
  rw [ContinuousLinearMap.coe_restrictScalars', map_neg, map_smul,
    ← Complex.coe_smul (t * (T - t)), ← Complex.coe_smul (t * (T - t)),
    map_smul, ← S.realOperator_resolvent_comm hS hω t, ← smul_neg, ← smul_neg,
    ← map_neg (S.realOperator t), ← map_neg ((S.complexGenerator hS).resolvent _),
    neg_sub, LinearPMap.resolvent_smul_sub_apply hω x]

/-- Order-`1` Hilbert-space decay of `S(s) ((-A)^{-β} y)` when `‖R(iω, A) ∘ (-A)^{-β}‖ ≤ B`:
`‖S(s) (S.negPow hS β y)‖ ≤ C₁ * (1 + s) ^ (-1) * ‖y‖` for all `s ≥ 0` and all `y ∈ H`. -/
private lemma norm_realOperator_negPow_le_inv_time {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {S : StronglyContinuousSemigroup H}
    (hS : S.IsComplexLinear) {M B β : ℝ} (hb : S.HasGrowthBound 0 M) (hB : 0 < B)
    (h_imag : ∀ ω : ℝ, (ω : ℂ) * I ∈ (S.complexGenerator hS).continuousResolventSet)
    (hcomp_bound : ∀ ω : ℝ,
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I) ∘L S.negPow hS β‖ ≤ B) :
    ∃ C₁ > 0, ∀ {s : ℝ}, 0 ≤ s → ∀ y : H,
      ‖S.realOperator s (S.negPow hS β y)‖ ≤ C₁ * (1 + s) ^ (-(1 : ℝ)) * ‖y‖ := by
  set A := S.complexGenerator hS
  have h0 : (0 : ℂ) ∈ A.continuousResolventSet := by simpa using h_imag 0
  have hM1 : 1 ≤ M := hb.one_le
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  set J := S.negPow hS β
  -- First prove for `T > 0` and `y ∈ D(A)` that `‖S(3T/4) (J y)‖ ≤ (32 * M ^ 2 * B / T) * ‖y‖`.
  have hT_dom : ∀ {T : ℝ}, 0 < T → ∀ y : A.domain,
      ‖S.realOperator (3 * T / 4) (J (y : H))‖ ≤ (32 * M ^ 2 * B / T) * ‖(y : H)‖ := by
    intro T hT y
    -- Show `J y ∈ A.domain` using `y = R(0, A) (-A y)` and `resolvent_negPow_comm`!
    set w : H := -A y
    have hy_eq : A.resolvent 0 w = (y : H) := by
      simpa [A, w] using LinearPMap.resolvent_smul_sub_apply h0 y
    have hJy_eq : J (y : H) = A.resolvent 0 (J w) := by
      rw [← hy_eq]
      exact (congrArg (· w) (S.resolvent_negPow_comm hS hb h0 h0 β)).symm
    let xJ : A.domain := ⟨J (y : H), hJy_eq ▸ LinearPMap.resolvent_mem_domain h0 (J w)⟩
    -- Define compactly supported functions `F_ind` and `G_ind` on `ℝ` supported on `Ioo 0 T`.
    let F_raw : ℝ → H := fun t ↦ (t * (T - t)) • S.realOperator t (J (y : H))
    let G_raw : ℝ → H := fun t ↦ (T - 2 * t) • S.realOperator t (y : H)
    let F_ind : ℝ → H := Set.indicator (Ioo 0 T) F_raw
    let G_ind : ℝ → H := Set.indicator (Ioo 0 T) G_raw
    have hF_cont : ContinuousOn F_raw (Icc 0 T) :=
      (by fun_prop : Continuous fun t : ℝ ↦ t * (T - t)).continuousOn.smul
        ((S.realOperator_continuousOn_Ici _).mono fun _ ht ↦ ht.1)
    have hG_cont : ContinuousOn G_raw (Icc 0 T) :=
      (by fun_prop : Continuous fun t : ℝ ↦ T - 2 * t).continuousOn.smul
        ((S.realOperator_continuousOn_Ici _).mono fun _ ht ↦ ht.1)
    have hF_int_on : IntegrableOn F_raw (Ioo 0 T) :=
      (hF_cont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have hG_int_on : IntegrableOn G_raw (Ioo 0 T) :=
      (hG_cont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have hF_int : Integrable F_ind volume :=
      (integrable_indicator_iff measurableSet_Ioo).mpr hF_int_on
    have hG_int : Integrable G_ind volume :=
      (integrable_indicator_iff measurableSet_Ioo).mpr hG_int_on
    have hF_l2 : MemLp F_ind 2 volume := by
      have hmeas : AEStronglyMeasurable F_ind volume :=
        (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr hF_int_on.aestronglyMeasurable
      rw [memLp_two_iff_integrable_sq_norm hmeas]
      have hind_sq : (fun t : ℝ ↦ ‖F_ind t‖ ^ 2) =
          Set.indicator (Ioo 0 T) (fun t ↦ ‖F_raw t‖ ^ 2) := by
        ext t; by_cases ht : t ∈ Ioo 0 T <;> simp [F_ind, ht]
      rw [hind_sq, integrable_indicator_iff measurableSet_Ioo]
      exact ((continuous_norm.comp_continuousOn hF_cont).pow 2).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have hG_l2 : MemLp G_ind 2 volume := by
      have hmeas : AEStronglyMeasurable G_ind volume :=
        (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr hG_int_on.aestronglyMeasurable
      rw [memLp_two_iff_integrable_sq_norm hmeas]
      have hind_sq : (fun t : ℝ ↦ ‖G_ind t‖ ^ 2) =
          Set.indicator (Ioo 0 T) (fun t ↦ ‖G_raw t‖ ^ 2) := by
        ext t; by_cases ht : t ∈ Ioo 0 T <;> simp [G_ind, ht]
      rw [hind_sq, integrable_indicator_iff measurableSet_Ioo]
      exact ((continuous_norm.comp_continuousOn hG_cont).pow 2).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    -- Pointwise Fourier identity:
    -- `bochnerFourier F_ind ω = (R(iω, A) ∘L J) (bochnerFourier G_ind ω)`!
    have hbf_rel : ∀ ω : ℝ, bochnerFourier F_ind ω =
        (A.resolvent ((ω : ℂ) * I) ∘L J) (bochnerFourier G_ind ω) := by
      intro ω
      rw [bochnerFourier_def, bochnerFourier_def, Module.finrank_self, Nat.cast_one,
        ContinuousLinearMap.comp_apply, ← Complex.coe_smul, ← Complex.coe_smul,
        map_smul, map_smul]; congr 1
      have hF_ind_int : (∫ t : ℝ, Complex.exp (-(⟪t, ω⟫_ℝ : ℂ) * I) • F_ind t) =
          ∫ t in (0 : ℝ)..T, Complex.exp (-((ω : ℂ) * I * (t : ℂ))) • F_raw t := by
        have hind : (fun t : ℝ ↦ Complex.exp (-(⟪t, ω⟫_ℝ : ℂ) * I) • F_ind t) =
            Set.indicator (Ioo 0 T) (fun t ↦ Complex.exp (-((ω : ℂ) * I * (t : ℂ))) • F_raw t) := by
          ext t; by_cases ht : t ∈ Ioo 0 T
          · simp only [F_ind, Set.indicator_of_mem ht, RCLike.inner_apply, conj_trivial]
            congr 2; push_cast; ring
          · simp [F_ind, ht]
        rw [hind, integral_indicator measurableSet_Ioo, intervalIntegral.integral_of_le hT.le,
          integral_Ioc_eq_integral_Ioo]
      have hG_ind_int : (∫ t : ℝ, Complex.exp (-(⟪t, ω⟫_ℝ : ℂ) * I) • G_ind t) =
          ∫ t in (0 : ℝ)..T, Complex.exp (-((ω : ℂ) * I * (t : ℂ))) • G_raw t := by
        have hind : (fun t : ℝ ↦ Complex.exp (-(⟪t, ω⟫_ℝ : ℂ) * I) • G_ind t) =
            Set.indicator (Ioo 0 T) (fun t ↦ Complex.exp (-((ω : ℂ) * I * (t : ℂ))) • G_raw t) := by
          ext t; by_cases ht : t ∈ Ioo 0 T
          · simp only [G_ind, Set.indicator_of_mem ht, RCLike.inner_apply, conj_trivial]
            congr 2; push_cast; ring
          · simp [G_ind, ht]
        rw [hind, integral_indicator measurableSet_Ioo, intervalIntegral.integral_of_le hT.le,
          integral_Ioc_eq_integral_Ioo]
      rw [hF_ind_int, hG_ind_int]
      have hcut := cutoff_bochner_resolvent_eq hS hT (h_imag ω) xJ
      change ∫ t in (0 : ℝ)..T, Complex.exp (-((ω : ℂ) * I * (t : ℂ))) • F_raw t =
        A.resolvent ((ω : ℂ) * I)
          (J (∫ t in (0 : ℝ)..T, Complex.exp (-((ω : ℂ) * I * (t : ℂ))) • G_raw t))
      rw [hcut]; congr 1
      let JR : H →L[ℝ] H := J.restrictScalars ℝ
      have hGi : IntervalIntegrable
          (fun t : ℝ ↦ Complex.exp (-((ω : ℂ) * I * (t : ℂ))) • G_raw t) volume 0 T := by
        apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hT.le]
        exact (show Continuous fun t : ℝ ↦ Complex.exp (-((ω : ℂ) * I * (t : ℂ))) by
          fun_prop).continuousOn.smul hG_cont
      change _ = JR (∫ t in (0 : ℝ)..T, Complex.exp (-((ω : ℂ) * I * (t : ℂ))) • G_raw t)
      rw [← JR.intervalIntegral_comp_comm hGi]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp only [JR, G_raw, xJ, J]
      rw [ContinuousLinearMap.coe_restrictScalars',
        S.realOperator_negPow_comm hS hb h0 β t (y : H),
        ← Complex.coe_smul (T - 2 * t), smul_smul,
        ← ContinuousLinearMap.map_smul (S.negPow hS β)]
      congr 1
      rw [← Complex.coe_smul (T - 2 * t), smul_smul]
    -- Apply Bochner–Plancherel to `F_ind` and `G_ind`!
    have hplF := hF_int.integral_norm_sq_bochnerFourier_eq hF_l2
    have hplG := hG_int.integral_norm_sq_bochnerFourier_eq hG_l2
    have hF_le_G : ∫ t : ℝ, ‖F_ind t‖ ^ 2 ≤ B ^ 2 * ∫ t : ℝ, ‖G_ind t‖ ^ 2 := by
      rw [← hplF, ← hplG, ← integral_const_mul]
      have hbfF_l2 := hF_int.memLp_bochnerFourier_two hF_l2
      have hbfG_l2 := hG_int.memLp_bochnerFourier_two hG_l2
      refine integral_mono
        ((memLp_two_iff_integrable_sq_norm hbfF_l2.aestronglyMeasurable).mp hbfF_l2)
        (((memLp_two_iff_integrable_sq_norm hbfG_l2.aestronglyMeasurable).mp hbfG_l2).const_mul _)
        fun ω ↦ ?_
      rw [hbf_rel ω]
      have hle := (ContinuousLinearMap.le_opNorm _ (bochnerFourier G_ind ω)).trans
        (mul_le_mul_of_nonneg_right (hcomp_bound ω) (norm_nonneg _))
      exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq (mul_pow _ _ 2)
    -- Upper bound `∫ t : ℝ, ‖G_ind t‖ ^ 2 ≤ M ^ 2 * T ^ 3 * ‖y‖ ^ 2`:
    have hG_upper : ∫ t : ℝ, ‖G_ind t‖ ^ 2 ≤ M ^ 2 * T ^ 3 * ‖(y : H)‖ ^ 2 := by
      have hind_sq : (fun t : ℝ ↦ ‖G_ind t‖ ^ 2) =
          Set.indicator (Ioo 0 T) (fun t ↦ ‖G_raw t‖ ^ 2) := by
        ext t; by_cases ht : t ∈ Ioo 0 T <;> simp [G_ind, ht]
      rw [hind_sq, integral_indicator measurableSet_Ioo]
      have hdom_const : IntegrableOn (fun _ : ℝ ↦ T ^ 2 * M ^ 2 * ‖(y : H)‖ ^ 2) (Ioo 0 T) :=
        integrableOn_const (by simp)
      refine (setIntegral_mono_on
        (((continuous_norm.comp_continuousOn hG_cont).pow 2).integrableOn_Icc.mono_set
          Ioo_subset_Icc_self)
        hdom_const measurableSet_Ioo fun t ht ↦ ?_).trans ?_
      · dsimp only [G_raw, Pi.pow_apply, Function.comp_apply]
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        have hT2 : (T - 2 * t) ^ 2 ≤ T ^ 2 := by nlinarith [ht.1, ht.2]
        have hgb := hb.bound t ht.1.le
        rw [zero_mul, Real.exp_zero, mul_one] at hgb
        have hSy : ‖S.realOperator t (y : H)‖ ^ 2 ≤ M ^ 2 * ‖(y : H)‖ ^ 2 :=
          (pow_le_pow_left₀ (norm_nonneg _)
            ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right hgb (norm_nonneg _))) 2).trans_eq (mul_pow _ _ 2)
        exact (mul_le_mul hT2 hSy (sq_nonneg _) (sq_nonneg T)).trans_eq (by ring)
      · rw [setIntegral_const, Real.volume_real_Ioo, sub_zero, max_eq_left hT.le]
        exact le_of_eq (by ring)
    -- Lower bound `∫ t : ℝ, ‖F_ind t‖ ^ 2` by restricting to `Ioo (T / 4) (3 * T / 4)`:
    have hF_lower : (T ^ 5 / (512 * M ^ 2)) * ‖S.realOperator (3 * T / 4) (J (y : H))‖ ^ 2 ≤
        ∫ t : ℝ, ‖F_ind t‖ ^ 2 := by
      have hind_sq : (fun t : ℝ ↦ ‖F_ind t‖ ^ 2) =
          Set.indicator (Ioo 0 T) (fun t ↦ ‖F_raw t‖ ^ 2) := by
        ext t; by_cases ht : t ∈ Ioo 0 T <;> simp [F_ind, ht]
      rw [hind_sq, integral_indicator measurableSet_Ioo]
      have hsub_mid : Ioo (T / 4) (3 * T / 4) ⊆ Ioo 0 T := fun t ht ↦
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hint_F_sq : IntegrableOn (fun t : ℝ ↦ ‖F_raw t‖ ^ 2) (Ioo 0 T) :=
        ((continuous_norm.comp_continuousOn hF_cont).pow 2).integrableOn_Icc.mono_set
          Ioo_subset_Icc_self
      have hmono_set : ∫ t in Ioo (T / 4) (3 * T / 4), ‖F_raw t‖ ^ 2 ≤
          ∫ t in Ioo 0 T, ‖F_raw t‖ ^ 2 :=
        setIntegral_mono_set hint_F_sq
          (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall hsub_mid)
      refine le_trans ?_ hmono_set
      set c₀ : ℝ := (T ^ 4 / (256 * M ^ 2)) * ‖S.realOperator (3 * T / 4) (J (y : H))‖ ^ 2
      have hconst_int : IntegrableOn (fun _ : ℝ ↦ c₀) (Ioo (T / 4) (3 * T / 4)) :=
        integrableOn_const (by simp)
      refine le_trans ?_ (setIntegral_mono_on hconst_int (hint_F_sq.mono_set hsub_mid)
        measurableSet_Ioo fun t ht ↦ ?_)
      · rw [setIntegral_const, Real.volume_real_Ioo,
          show 3 * T / 4 - T / 4 = T / 2 by ring, max_eq_left (by positivity)]
        dsimp [c₀]; exact le_of_eq (by ring)
      · dsimp only [F_raw, c₀]
        have ht_pos : 0 ≤ t := by linarith [ht.1]
        have hrem_nn : 0 ≤ 3 * T / 4 - t := by linarith [ht.2]
        have hstep_S : S.realOperator (3 * T / 4) (J (y : H)) =
            S.realOperator (3 * T / 4 - t) (S.realOperator t (J (y : H))) := by
          rw [← ContinuousLinearMap.comp_apply, ← S.realOperator_add _ _ hrem_nn ht_pos,
            sub_add_cancel]
        have hgb_rem := hb.bound (3 * T / 4 - t) hrem_nn
        rw [zero_mul, Real.exp_zero, mul_one] at hgb_rem
        have hnorm_S : ‖S.realOperator (3 * T / 4) (J (y : H))‖ ≤
            M * ‖S.realOperator t (J (y : H))‖ := by
          rw [hstep_S]
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right hgb_rem (norm_nonneg _))
        have hsq_S : ‖S.realOperator (3 * T / 4) (J (y : H))‖ ^ 2 / M ^ 2 ≤
            ‖S.realOperator t (J (y : H))‖ ^ 2 := by
          rw [div_le_iff₀ (by positivity)]
          exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_S 2).trans_eq (by ring)
        have hφ_ge : T ^ 2 / 16 ≤ t * (T - t) := by nlinarith [ht.1, ht.2]
        have hφ_sq : T ^ 4 / 256 ≤ (t * (T - t)) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hφ_ge 2
          linarith [show (T ^ 2 / 16) ^ 2 = T ^ 4 / 256 by ring]
        rw [norm_smul, Real.norm_of_nonneg (by nlinarith [ht.1, ht.2]), mul_pow]
        calc (T ^ 4 / (256 * M ^ 2)) * ‖S.realOperator (3 * T / 4) (J (y : H))‖ ^ 2
            = (T ^ 4 / 256) * (‖S.realOperator (3 * T / 4) (J (y : H))‖ ^ 2 / M ^ 2) := by ring
          _ ≤ (t * (T - t)) ^ 2 * ‖S.realOperator t (J (y : H))‖ ^ 2 :=
              mul_le_mul hφ_sq hsq_S (by positivity) (sq_nonneg _)
    -- Combine `hF_lower`, `hF_le_G`, and `hG_upper`!
    have hcomb_sq : (T ^ 5 / (512 * M ^ 2)) * ‖S.realOperator (3 * T / 4) (J (y : H))‖ ^ 2 ≤
        B ^ 2 * (M ^ 2 * T ^ 3 * ‖(y : H)‖ ^ 2) :=
      hF_lower.trans (hF_le_G.trans (mul_le_mul_of_nonneg_left hG_upper (sq_nonneg B)))
    have hsq_final : ‖S.realOperator (3 * T / 4) (J (y : H))‖ ^ 2 ≤
        ((32 * M ^ 2 * B / T) * ‖(y : H)‖) ^ 2 := by
      have hpos_fac : 0 < (512 * M ^ 2) / T ^ 5 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hcomb_sq hpos_fac.le
      have hL_simp : ((512 * M ^ 2) / T ^ 5) *
          ((T ^ 5 / (512 * M ^ 2)) * ‖S.realOperator (3 * T / 4) (J (y : H))‖ ^ 2) =
          ‖S.realOperator (3 * T / 4) (J (y : H))‖ ^ 2 := by
        field_simp [hT.ne', hM_pos.ne']
      have hR_le : ((512 * M ^ 2) / T ^ 5) * (B ^ 2 * (M ^ 2 * T ^ 3 * ‖(y : H)‖ ^ 2)) ≤
          ((32 * M ^ 2 * B / T) * ‖(y : H)‖) ^ 2 := by
        have h512 : (512 : ℝ) ≤ 1024 := by norm_num
        have hEq1 : ((512 * M ^ 2) / T ^ 5) * (B ^ 2 * (M ^ 2 * T ^ 3 * ‖(y : H)‖ ^ 2)) =
            512 * (M ^ 4 * B ^ 2 / T ^ 2 * ‖(y : H)‖ ^ 2) := by
          field_simp [hT.ne']
        have hEq2 : ((32 * M ^ 2 * B / T) * ‖(y : H)‖) ^ 2 =
            1024 * (M ^ 4 * B ^ 2 / T ^ 2 * ‖(y : H)‖ ^ 2) := by
          field_simp [hT.ne']; ring
        rw [hEq1, hEq2]
        exact mul_le_mul_of_nonneg_right h512 (by positivity)
      exact (hL_simp ▸ hmul).trans hR_le
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq_final
  -- Extend from `D(A)` to all `y : H` by `S.dense_domain` and combine small/large `s`!
  set C₁ : ℝ := max (2 * M * (‖J‖ + 1)) (48 * M ^ 2 * B)
  refine ⟨C₁, by positivity, fun {s} hs y ↦ ?_⟩
  by_cases hs1 : s ≤ 1
  · have hgb := hb.bound s hs
    rw [zero_mul, Real.exp_zero, mul_one] at hgb
    have h1s : (2 : ℝ)⁻¹ ≤ (1 + s) ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg_one]; exact inv_anti₀ (by positivity) (by linarith)
    calc ‖S.realOperator s (J y)‖
        ≤ M * (‖J‖ * ‖y‖) :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            ((mul_le_mul_of_nonneg_right hgb (norm_nonneg _)).trans
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm J y) hM_pos.le))
      _ ≤ (2 * M * (‖J‖ + 1)) * (2 : ℝ)⁻¹ * ‖y‖ := by
          nlinarith [norm_nonneg J, norm_nonneg y, hM_pos]
      _ ≤ C₁ * (1 + s) ^ (-(1 : ℝ)) * ‖y‖ := by
          gcongr; exact le_max_left _ _
  · push Not at hs1
    set T : ℝ := 4 * s / 3
    have hT_pos : 0 < T := by positivity
    have hs_eq : 3 * T / 4 = s := by dsimp [T]; ring
    have hdom_s : ∀ z : A.domain,
        ‖S.realOperator s (J (z : H))‖ ≤ (24 * M ^ 2 * B / s) * ‖(z : H)‖ := by
      intro z
      have h := hT_dom hT_pos z
      rwa [hs_eq, show 32 * M ^ 2 * B / T = 24 * M ^ 2 * B / s by dsimp [T]; field_simp; ring] at h
    -- Extend `hdom_s` to all `y : H` by continuity and density of `S.domain`:
    have hall_s : ‖S.realOperator s (J y)‖ ≤ (24 * M ^ 2 * B / s) * ‖y‖ := by
      apply le_of_forall_pos_lt_add
      intro ε hε
      set K_op : ℝ := M * ‖J‖ + 24 * M ^ 2 * B / s + 1
      have hK_op_pos : 0 < K_op := by positivity
      obtain ⟨z, hz_ball, hz_dom⟩ :=
        Metric.dense_iff.mp S.dense_domain y (ε / K_op) (div_pos hε hK_op_pos)
      have hz_A : z ∈ A.domain := by
        rw [S.complexGenerator_domain hS, S.mem_complexDomain_iff hS]; exact hz_dom
      have hdist : ‖y - z‖ < ε / K_op := by
        simpa [Metric.mem_ball, dist_comm, dist_eq_norm] using hz_ball
      have hgb := hb.bound s hs
      rw [zero_mul, Real.exp_zero, mul_one] at hgb
      have hdiff1 : ‖S.realOperator s (J y) - S.realOperator s (J z)‖ ≤ M * ‖J‖ * ‖y - z‖ := by
        rw [← map_sub, ← map_sub]
        calc ‖S.realOperator s (J (y - z))‖
            ≤ M * ‖J (y - z)‖ := (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right hgb (norm_nonneg _))
          _ ≤ M * (‖J‖ * ‖y - z‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm J _) hM_pos.le
          _ = M * ‖J‖ * ‖y - z‖ := by ring
      have hnorm_z : ‖z‖ ≤ ‖y‖ + ‖y - z‖ := by
        calc ‖z‖ = ‖y - (y - z)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖y‖ + ‖y - z‖ := norm_sub_le _ _
      calc ‖S.realOperator s (J y)‖
          ≤ ‖S.realOperator s (J z)‖ + ‖S.realOperator s (J y) - S.realOperator s (J z)‖ := by
            have h := norm_add_le (S.realOperator s (J z))
              (S.realOperator s (J y) - S.realOperator s (J z))
            rwa [add_sub_cancel] at h
        _ ≤ (24 * M ^ 2 * B / s) * (‖y‖ + ‖y - z‖) + M * ‖J‖ * ‖y - z‖ :=
            add_le_add ((hdom_s ⟨z, hz_A⟩).trans
              (mul_le_mul_of_nonneg_left hnorm_z (by positivity))) hdiff1
        _ = (24 * M ^ 2 * B / s) * ‖y‖ + (M * ‖J‖ + 24 * M ^ 2 * B / s) * ‖y - z‖ := by ring
        _ < (24 * M ^ 2 * B / s) * ‖y‖ + K_op * (ε / K_op) := by
            refine add_lt_add_right ?_ _
            calc (M * ‖J‖ + 24 * M ^ 2 * B / s) * ‖y - z‖
                ≤ K_op * ‖y - z‖ := mul_le_mul_of_nonneg_right (by dsimp [K_op]; linarith)
                  (norm_nonneg _)
              _ < K_op * (ε / K_op) := mul_lt_mul_of_pos_left hdist hK_op_pos
        _ = (24 * M ^ 2 * B / s) * ‖y‖ + ε := by rw [mul_div_cancel₀ _ hK_op_pos.ne']
    have hs_inv : s⁻¹ ≤ 2 * (1 + s) ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv, le_div_iff₀ (by linarith),
        inv_mul_le_iff₀ (by linarith)]
      linarith
    calc ‖S.realOperator s (J y)‖
        ≤ (24 * M ^ 2 * B) * s⁻¹ * ‖y‖ := by rw [← div_eq_mul_inv]; exact hall_s
      _ ≤ (24 * M ^ 2 * B) * (2 * (1 + s) ^ (-(1 : ℝ))) * ‖y‖ := by gcongr
      _ = (48 * M ^ 2 * B) * (1 + s) ^ (-(1 : ℝ)) * ‖y‖ := by ring
      _ ≤ C₁ * (1 + s) ^ (-(1 : ℝ)) * ‖y‖ := by gcongr; exact le_max_right _ _

/-- **Borichev–Tomilov Theorem** (sufficiency direction, on any complex Hilbert space):
if `S` is a uniformly bounded complex-linear `C₀`-semigroup on a complex Hilbert space `H`
and `α > 0` is any positive order such that `iℝ ⊆ ρ(A)` and `‖R(iω, A)‖ ≤ K * (1 + |ω|) ^ (1 / α)`
for all `ω ∈ ℝ`, then `S` is polynomially stable of order `α`. -/
theorem isPolynomiallyStableOfOrder_of_resolvent_poly_imag {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {S : StronglyContinuousSemigroup H}
    (hS : S.IsComplexLinear) {M K α : ℝ} (hb : S.HasGrowthBound 0 M) (hα : 0 < α)
    (h_imag : ∀ ω : ℝ, (ω : ℂ) * I ∈ (S.complexGenerator hS).continuousResolventSet)
    (hup : ∀ ω : ℝ,
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖ ≤
        K * (1 + |ω|) ^ (1 / α)) :
    S.IsPolynomiallyStableOfOrder α := by
  set A := S.complexGenerator hS
  have h0 : (0 : ℂ) ∈ A.continuousResolventSet := by simpa using h_imag 0
  have hM_pos : 0 < M := zero_lt_one.trans_le hb.one_le
  rw [isPolynomiallyStableOfOrder_iff_resolvent_zero hS h0 α]
  refine ⟨⟨M, hb⟩, hα, ?_⟩
  -- Step 1: Uniform bound on `R(iω, A) ∘ (-A)^{-1/α}` and order-1 decay of `S(s) (-A)^{-1/α}`:
  obtain ⟨B, hB_pos, hB⟩ :=
    S.norm_resolvent_imag_comp_negPow_le hS hb (one_div_nonneg.mpr hα.le) h_imag hup
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := norm_realOperator_negPow_le_inv_time hS hb hB_pos h_imag hB
  -- Step 2: Iterate `m := ⌊α⌋₊ + 1 ≥ 1` times so `r := m / α ≥ 1`:
  set m : ℕ := ⌊α⌋₊ + 1
  have hm1 : 1 ≤ m := Nat.le_add_left 1 _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  set r : ℝ := (m : ℝ) * (1 / α)
  have hr1 : 1 ≤ r := by
    dsimp [r, m]; rw [mul_one_div, one_le_div hα]
    push_cast; exact (Nat.lt_floor_add_one α).le
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have hiter_pow : ∀ (k : ℕ) {s : ℝ}, 0 ≤ s → ∀ y : H,
      ‖S.realOperator ((k : ℝ) * s) ((S.negPow hS (1 / α) ^ k) y)‖ ≤
        (C₁ * (1 + s) ^ (-(1 : ℝ))) ^ k * ‖y‖ := by
    intro k
    induction k with
    | zero => intro s _ y; simp [ContinuousLinearMap.one_def]
    | succ k ih =>
      intro s hs y
      have hks : 0 ≤ (k : ℝ) * s := by positivity
      have heq_op : S.realOperator (((k + 1 : ℕ) : ℝ) * s)
            ((S.negPow hS (1 / α) ^ (k + 1)) y) =
          S.realOperator s (S.negPow hS (1 / α)
            (S.realOperator ((k : ℝ) * s) ((S.negPow hS (1 / α) ^ k) y))) := by
        rw [show ((k + 1 : ℕ) : ℝ) * s = s + (k : ℝ) * s by push_cast; ring,
          S.realOperator_add s ((k : ℝ) * s) hs hks, ContinuousLinearMap.comp_apply,
          pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          S.realOperator_negPow_comm hS hb h0 (1 / α) ((k : ℝ) * s)]
      rw [heq_op]
      calc ‖S.realOperator s (S.negPow hS (1 / α)
              (S.realOperator ((k : ℝ) * s) ((S.negPow hS (1 / α) ^ k) y)))‖
          ≤ C₁ * (1 + s) ^ (-(1 : ℝ)) *
              ‖S.realOperator ((k : ℝ) * s) ((S.negPow hS (1 / α) ^ k) y)‖ := hC₁ hs _
        _ ≤ C₁ * (1 + s) ^ (-(1 : ℝ)) * ((C₁ * (1 + s) ^ (-(1 : ℝ))) ^ k * ‖y‖) :=
            mul_le_mul_of_nonneg_left (ih hs y) (by positivity)
        _ = (C₁ * (1 + s) ^ (-(1 : ℝ))) ^ (k + 1) * ‖y‖ := by rw [pow_succ']; ring
  -- Specialize to `k = m` at `s = t / m` for `t ≥ 0`:
  have hneg_r : ∀ {t : ℝ}, 0 ≤ t → ∀ y : H,
      ‖S.negPow hS r (S.realOperator t y)‖ ≤
        (C₁ * m) ^ m * (1 + t) ^ (-(m : ℝ)) * ‖y‖ := by
    intro t ht y
    rw [← S.realOperator_negPow_comm hS hb h0 r t y]
    have hpow_eq : S.negPow hS r = S.negPow hS (1 / α) ^ m :=
      (S.negPow_pow hS hb h0 (one_div_nonneg.mpr hα.le) m).symm
    have ht_eq : t = (m : ℝ) * (t / (m : ℝ)) := by field_simp [hm_pos.ne']
    have hstep := hiter_pow m (div_nonneg ht hm_pos.le) y
    rw [← ht_eq, ← hpow_eq] at hstep
    have h1tm : (1 + t / (m : ℝ)) ^ (-(1 : ℝ)) ≤ (m : ℝ) * (1 + t) ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg_one, Real.rpow_neg_one, ← div_eq_mul_inv,
        inv_le_iff_one_le_mul₀' (by positivity)]
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have : ((m : ℝ) / (1 + t)) * (1 + t / (m : ℝ)) = ((m : ℝ) + t) / (1 + t) := by
        field_simp [hm_pos.ne', show (1 + t : ℝ) ≠ 0 by linarith]
      rw [mul_comm, this, one_le_div (by linarith)]
      linarith
    calc ‖S.realOperator t (S.negPow hS r y)‖
        ≤ (C₁ * (1 + t / (m : ℝ)) ^ (-(1 : ℝ))) ^ m * ‖y‖ := hstep
      _ ≤ (C₁ * ((m : ℝ) * (1 + t) ^ (-(1 : ℝ)))) ^ m * ‖y‖ :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_left h1tm hC₁_pos.le) m) (norm_nonneg y)
      _ = (C₁ * m) ^ m * (1 + t) ^ (-(m : ℝ)) * ‖y‖ := by
          rw [← mul_assoc C₁, mul_pow, ← Real.rpow_natCast ((1 + t) ^ (-(1 : ℝ))) m,
            ← Real.rpow_mul (by linarith), neg_one_mul]
  -- Step 3: Apply moment interpolation `norm_resolvent_zero_apply_le_interp` at `r ≥ 1`!
  obtain ⟨Ci, hCi_pos, hCi⟩ := S.norm_resolvent_zero_apply_le_interp hS hb h0 hr1
  set C_tot : ℝ := Ci * ((C₁ * m) ^ m) ^ (1 / r) * M ^ (1 - 1 / r)
  refine ⟨C_tot, fun t ht ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_⟩
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    S.realOperator_resolvent_comm hS h0 t y]
  have hint_y := hCi (S.realOperator t y)
  have hgb := hb.bound t ht
  rw [zero_mul, Real.exp_zero, mul_one] at hgb
  have hSy : ‖S.realOperator t y‖ ≤ M * ‖y‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hgb (norm_nonneg y))
  have h1_r_nn : 0 ≤ 1 - 1 / r := sub_nonneg.mpr ((div_le_one hr_pos).mpr hr1)
  have h1_pow : ‖S.negPow hS r (S.realOperator t y)‖ ^ (1 / r) ≤
      ((C₁ * m) ^ m) ^ (1 / r) * (1 + t) ^ (-α) * ‖y‖ ^ (1 / r) := by
    refine (Real.rpow_le_rpow (norm_nonneg _) (hneg_r ht y) (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (norm_nonneg y),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by linarith)]
    have hexp_α : -(m : ℝ) * (1 / r) = -α := by
      dsimp [r]; field_simp [hm_pos.ne', hα.ne']
    rw [hexp_α]
  have h2_pow : ‖S.realOperator t y‖ ^ (1 - 1 / r) ≤
      M ^ (1 - 1 / r) * ‖y‖ ^ (1 - 1 / r) :=
    (Real.rpow_le_rpow (norm_nonneg _) hSy h1_r_nn).trans_eq
      (Real.mul_rpow hM_pos.le (norm_nonneg y))
  by_cases hy0 : y = 0
  · subst hy0; simp
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  calc ‖A.resolvent 0 (S.realOperator t y)‖
      ≤ Ci * ‖S.negPow hS r (S.realOperator t y)‖ ^ (1 / r) *
          ‖S.realOperator t y‖ ^ (1 - 1 / r) := hint_y
    _ ≤ Ci * (((C₁ * m) ^ m) ^ (1 / r) * (1 + t) ^ (-α) * ‖y‖ ^ (1 / r)) *
          (M ^ (1 - 1 / r) * ‖y‖ ^ (1 - 1 / r)) := by gcongr
    _ = C_tot * (1 + t) ^ (-α) * (‖y‖ ^ (1 / r) * ‖y‖ ^ (1 - 1 / r)) := by dsimp [C_tot]; ring
    _ = C_tot * (1 + t) ^ (-α) * ‖y‖ := by
        rw [← Real.rpow_add hy_pos, add_sub_cancel, Real.rpow_one]

/-- **Borichev–Tomilov Theorem** (explicit resolvent-bound form):
for a uniformly bounded complex-linear `C₀`-semigroup `S` on a complex Hilbert space `H`
and every `α > 0`, `S` is polynomially stable of order `α` if and only if `iℝ ⊆ ρ(A)` and
there exists `K : ℝ` such that `‖R(iω, A)‖ ≤ K * (1 + |ω|) ^ (1 / α)` for all `ω ∈ ℝ`. -/
theorem isPolynomiallyStableOfOrder_iff_resolvent_poly_imag {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {S : StronglyContinuousSemigroup H}
    (hS : S.IsComplexLinear) {M α : ℝ} (hb : S.HasGrowthBound 0 M) (hα : 0 < α) :
    S.IsPolynomiallyStableOfOrder α ↔
      (∀ ω : ℝ, (ω : ℂ) * I ∈ (S.complexGenerator hS).continuousResolventSet) ∧
        ∃ K : ℝ, ∀ ω : ℝ,
          ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖ ≤
            K * (1 + |ω|) ^ (1 / α) :=
  ⟨fun h ↦ h.resolvent_poly_imag hS,
    fun ⟨h_imag, _, hup⟩ ↦ isPolynomiallyStableOfOrder_of_resolvent_poly_imag hS hb hα h_imag hup⟩

/-- **Borichev–Tomilov Theorem** (`limsup` form):
for a uniformly bounded complex-linear `C₀`-semigroup `S` on a complex Hilbert space `H`
and every `α > 0`, `S` is polynomially stable of order `α` if and only if `iℝ ⊆ ρ(A)` and
`limsup_{|ω| → ∞} |ω|^{-1/α} ‖R(iω, A)‖ < ∞` (valued in `ℝ≥0∞`). -/
theorem isPolynomiallyStableOfOrder_iff_limsup_poly_resolvent_imag {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : StronglyContinuousSemigroup H} (hS : S.IsComplexLinear) {M α : ℝ}
    (hb : S.HasGrowthBound 0 M) (hα : 0 < α) :
    S.IsPolynomiallyStableOfOrder α ↔
      (∀ ω : ℝ, (ω : ℂ) * I ∈ (S.complexGenerator hS).continuousResolventSet) ∧
        limsup (fun ω : ℝ ↦
          ENNReal.ofReal (|ω| ^ (-(1 / α)) *
            ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖))
          (cocompact ℝ) < ⊤ := by
  rw [isPolynomiallyStableOfOrder_iff_resolvent_poly_imag hS hb hα]
  refine and_congr_right fun h_imag ↦ ⟨?_, ?_⟩
  · rintro ⟨K, hup⟩
    set K₁ : ℝ := max K 1
    have hK₁_pos : 0 < K₁ := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
    have hle : limsup (fun ω : ℝ ↦
        ENNReal.ofReal (|ω| ^ (-(1 / α)) *
          ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖))
        (cocompact ℝ) ≤ ENNReal.ofReal (K₁ * (2 : ℝ) ^ (1 / α)) := by
      refine limsup_le_of_le (by isBoundedDefault) ?_
      have hev : ∀ᶠ ω : ℝ in cocompact ℝ, 1 ≤ |ω| := by
        rw [cocompact_eq_atBot_atTop, eventually_sup]
        exact ⟨(eventually_le_atBot (-1)).mono fun ω hω ↦ by linarith [neg_le_abs ω],
          (eventually_ge_atTop 1).mono fun ω hω ↦ hω.trans (le_abs_self ω)⟩
      filter_upwards [hev] with ω hω1
      have hω_pos : 0 < |ω| := lt_of_lt_of_le zero_lt_one hω1
      apply ENNReal.ofReal_le_ofReal
      have h1ω : (1 + |ω|) ^ (1 / α) ≤ (2 : ℝ) ^ (1 / α) * |ω| ^ (1 / α) := by
        rw [← Real.mul_rpow zero_le_two hω_pos.le]
        exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
      calc |ω| ^ (-(1 / α)) * ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖
          ≤ |ω| ^ (-(1 / α)) * (K₁ * ((2 : ℝ) ^ (1 / α) * |ω| ^ (1 / α))) :=
            mul_le_mul_of_nonneg_left
              ((hup ω).trans ((mul_le_mul_of_nonneg_right (le_max_left K 1) (by positivity)).trans
                (mul_le_mul_of_nonneg_left h1ω hK₁_pos.le)))
              (by positivity)
        _ = K₁ * (2 : ℝ) ^ (1 / α) * (|ω| ^ (-(1 / α)) * |ω| ^ (1 / α)) := by ring
        _ = K₁ * (2 : ℝ) ^ (1 / α) := by
            rw [← Real.rpow_add hω_pos, neg_add_cancel, Real.rpow_zero, mul_one]
    exact hle.trans_lt ENNReal.ofReal_lt_top
  · intro hlt
    set L := limsup (fun ω : ℝ ↦
      ENNReal.ofReal (|ω| ^ (-(1 / α)) *
        ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖))
      (cocompact ℝ)
    set B : ℝ := L.toReal + 1
    have hL_lt : L < ENNReal.ofReal B := by
      rw [← ENNReal.ofReal_toReal hlt.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_one _)
    have hev : ∀ᶠ ω : ℝ in cocompact ℝ,
        |ω| ^ (-(1 / α)) *
          ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖ ≤ B := by
      have hB_ev := eventually_lt_of_limsup_lt hL_lt
      filter_upwards [hB_ev] with ω hω
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hω.le
    rw [cocompact_eq_atBot_atTop, eventually_sup] at hev
    obtain ⟨a, ha⟩ := eventually_atBot.mp hev.1
    obtain ⟨b, hb'⟩ := eventually_atTop.mp hev.2
    set R : ℝ := max (max (-a) b) 1
    have hcont : Continuous (fun ω : ℝ ↦
        ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖) :=
      continuous_norm.comp <| continuous_iff_continuousAt.mpr fun ω ↦
        ContinuousAt.comp (f := fun t : ℝ ↦ (t : ℂ) * I)
          (LinearPMap.analyticOnNhd_resolvent _ _ (h_imag ω)).continuousAt
          ((by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ) * I).continuousAt)
    obtain ⟨K₀, hK₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-R) R)
      hcont.continuousOn
    refine ⟨max (max K₀ B) 1, fun ω ↦ ?_⟩
    by_cases hω : ω ∈ Icc (-R) R
    · have h1 := hK₀ ω hω
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
      have hpow1 : 1 ≤ (1 + |ω|) ^ (1 / α) :=
        Real.one_le_rpow (by linarith [abs_nonneg ω]) (by positivity)
      calc ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖
          ≤ K₀ * 1 := by linarith
        _ ≤ max (max K₀ B) 1 * (1 + |ω|) ^ (1 / α) :=
            mul_le_mul ((le_max_left K₀ B).trans (le_max_left _ _)) hpow1 zero_le_one
              (by positivity)
    · have hout : ω ≤ a ∨ b ≤ ω := by
        rw [mem_Icc] at hω; push Not at hω
        by_cases h1 : ω < -R
        · left; linarith [le_max_left (-a) b, le_max_left (max (-a) b) 1]
        · right; have := hω (not_lt.mp h1)
          linarith [le_max_right (-a) b, le_max_left (max (-a) b) 1]
      have hω1 : 1 < |ω| := by
        rw [mem_Icc] at hω; push Not at hω
        by_cases h1 : ω < -R
        · have : 1 ≤ R := le_max_right _ _
          have : R < -ω := by linarith
          linarith [neg_le_abs ω]
        · have := hω (not_lt.mp h1)
          have : 1 ≤ R := le_max_right _ _
          linarith [le_abs_self ω]
      have hω_pos : 0 < |ω| := lt_trans zero_lt_one hω1
      have hBω := hout.elim (ha ω) (hb' ω)
      have hmul := mul_le_mul_of_nonneg_right hBω (Real.rpow_nonneg hω_pos.le (1 / α))
      rw [mul_right_comm, ← Real.rpow_add hω_pos, neg_add_cancel, Real.rpow_zero, one_mul] at hmul
      calc ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖
          ≤ B * |ω| ^ (1 / α) := hmul
        _ ≤ max (max K₀ B) 1 * (1 + |ω|) ^ (1 / α) :=
            mul_le_mul ((le_max_right K₀ B).trans (le_max_left _ _))
              (Real.rpow_le_rpow hω_pos.le (by linarith) (by positivity))
              (by positivity) (by positivity)

end BorichevTomilov

end StronglyContinuousSemigroup

/-! ### Section 3: Positive and negative `[Nontrivial]` witnesses on `ℂ` -/

section Witnesses

/-- Positive and negative nontrivial witnesses for the Borichev–Tomilov characterization on `ℂ`:
`ofBounded ((-1 : ℝ) • id)` satisfies polynomial stability of every order `α > 0` (together with
its imaginary-axis resolvent criterion), whereas `id ℂ` is not polynomially stable of any order. -/
theorem borichevTomilov_complex_witness {α : ℝ} (hα : 0 < α) :
    (StronglyContinuousSemigroup.ofBounded ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℂ)
      ).IsPolynomiallyStableOfOrder α ∧
      ¬ (StronglyContinuousSemigroup.id ℂ).IsPolynomiallyStableOfOrder α :=
  ⟨(ofBounded_neg_one_id_complex_stabilities hα).2.1, (not_id_nonuniform_stabilities α).2.1⟩

end Witnesses

end TauCeti.Semigroups

end
