module

public import PaperLib.Analysis.HarmonicAnalysis.VladimirovTaibleson.Basic
public import TauCeti.NumberTheory.LocalField.Unramified.Basic

import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Vladimirov--Taibleson Fractional Calculus: Unramified Extension Intertwining

Isometric, measure-preserving intertwining of the $n$-dimensional Vladimirov--Taibleson
fractional differentiation operator $D^{\alpha, n}$ on $K^n$ with the one-dimensional operator
$D^{\alpha / n, 1}$ on an unramified extension $L/K$ of degree $n = [L : K] \ge 1$ via any
$\mathcal{O}_K$-basis $B = (b_1, \dots, b_n)$ of $\mathcal{O}_L$.

## Main declarations

* `VladimirovTaibleson.unramifiedIntegralBasisLinearEquiv`,
  `VladimirovTaibleson.unramifiedIntegralBasisHomeomorph`: the $K$-linear and topological
  coordinate isomorphism $\Phi_B : K^n \xrightarrow{\sim} L$, $x \mapsto \sum_{i = 1}^n x_i b_i$.
* `VladimirovTaibleson.normalizedAbsoluteValue_unramifiedIntegralBasisLinearEquiv`,
  `VladimirovTaibleson.unramifiedIntegralBasisLinearEquiv_preimage_valuationBall`,
  `VladimirovTaibleson.unramifiedIntegralBasisLinearEquiv_image_localClosedBall`,
  `VladimirovTaibleson.unramifiedIntegralBasisLinearEquiv_image_localSphere`: the norm power law
  $\lvert \Phi_B(x) \rvert_L = \lVert x \rVert_{K^n}^n$ and exact ball/sphere correspondences.
* `VladimirovTaibleson.natCard_residueField_eq_pow_of_isUnramified`,
  `VladimirovTaibleson.measurePreserving_unramifiedIntegralBasisHomeomorph`: residue cardinality
  $\lvert \kappa_L \rvert = q^n$ and Haar measure preservation $(\Phi_B)_* \mu_{K^n} = \mu_L$.
* `VladimirovTaibleson.vladimirovConst_one_div_eq_of_isUnramified`,
  `VladimirovTaibleson.integrable_vladimirovIntegrand_comp_unramified_iff`,
  `VladimirovTaibleson.vladimirovOp_comp_unramifiedIntegralBasisLinearEquiv`,
  `VladimirovTaibleson.vladimirovOpComplex_comp_unramifiedIntegralBasisLinearEquiv`: constant
  identity $c_{1, \alpha / n}^{(L)} = c_{n, \alpha}^{(K)}$, integrand $L^1$ equivalence, and
  pointwise intertwining $D_K^{\alpha, n}(u \circ \Phi_B)(x) = (D_L^{\alpha / n, 1} u)(\Phi_B(x))$.

## References

* Alexandra V. Antoniouk, Anatoly N. Kochubei, *Non-Archimedean Neumann problem: weak and strong
  solutions*, arXiv:2508.20548 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Measure Set TauCeti Topology ValuativeRel
open scoped ENNReal NNReal NNRat Pointwise

namespace VladimirovTaibleson

/-! ### Integral-Basis Coordinate Isomorphism -/

section LinearEquiv
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]

private lemma finrank_eq_of_basis {n : ℕ} (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) :
    Module.finrank K L = n :=
  ((finrank_integerRing K L).symm.trans (Module.finrank_eq_card_basis B)).trans
    (Fintype.card_fin n)

private lemma one_le_of_basis {n : ℕ} (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) : 1 ≤ n := by
  have : Module.Finite K L := finite_of_valuativeExtension K L
  rw [← finrank_eq_of_basis B]
  exact Module.finrank_pos

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] in
private lemma coe_smul_integerRing (a : 𝒪[K]) (b : 𝒪[L]) :
    ((a • b : 𝒪[L]) : L) = (a : K) • (b : L) := by
  calc ((a • b : 𝒪[L]) : L)
    _ = ((algebraMap 𝒪[K] 𝒪[L] a * b : 𝒪[L]) : L) := by rw [Algebra.smul_def]
    _ = algebraMap 𝒪[K] L a * (b : L) := rfl
    _ = algebraMap K L (a : K) * (b : L) := by rw [IsScalarTower.algebraMap_apply 𝒪[K] K L]; rfl
    _ = (a : K) • (b : L) := (Algebra.smul_def (a : K) (b : L)).symm

/-- The integral-basis coordinate isomorphism $\Phi_B : K^n \xrightarrow{\sim} L$ associated to an
$\mathcal{O}_K$-basis $B = (b_1, \dots, b_n)$ of $\mathcal{O}_L$, defined by
$\Phi_B(x) = \sum_{i = 1}^n x_i b_i$. -/
noncomputable def unramifiedIntegralBasisLinearEquiv {n : ℕ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) : (Fin n → K) ≃ₗ[K] L :=
  have hinj :
      Function.Injective (Fintype.linearCombination K fun i : Fin n ↦ ((B i : 𝒪[L]) : L)) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    rw [Fintype.linearCombination_apply] at hx
    obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := K) (.ofAdd 1)
    have hex_pow (i : Fin n) : ∃ k : ℕ, ((ϖ ^ (k : ℤ) : Kˣ) : K) * x i ∈ 𝒪[K] := by
      rcases eq_or_ne (x i) 0 with h0 | hxi
      · exact ⟨0, by simp [h0]⟩
      · set ki := (normalizedValuation K (Units.mk0 (x i) hxi)).toAdd.natAbs
        refine ⟨ki, ?_⟩
        have hunit : ((ϖ ^ (ki : ℤ) : Kˣ) : K) * x i =
            (((ϖ ^ (ki : ℤ)) * Units.mk0 (x i) hxi : Kˣ) : K) := by
          simp
        rw [hunit, mem_integer_iff_toAdd_normalizedValuation_nonneg, map_mul, toAdd_mul,
          normalizedValuation_zpow_of_eq_ofAdd_one hϖ, toAdd_ofAdd]
        omega
    choose k hk using hex_pow
    let M : ℕ := Finset.univ.sup k
    have hM (i : Fin n) : ((ϖ ^ (M : ℤ) : Kˣ) : K) * x i ∈ 𝒪[K] := by
      have hdiff : ((ϖ ^ (M : ℤ) : Kˣ) : K) * x i =
          ((ϖ ^ ((M - k i : ℕ) : ℤ) : Kˣ) : K) * (((ϖ ^ (k i : ℤ) : Kˣ) : K) * x i) := by
        rw [← mul_assoc, ← Units.val_mul, ← zpow_add, ← Nat.cast_add,
          Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ i))]
      rw [hdiff]
      refine Subring.mul_mem 𝒪[K] ?_ (hk i)
      rw [mem_integer_iff_toAdd_normalizedValuation_nonneg,
        normalizedValuation_zpow_of_eq_ofAdd_one hϖ, toAdd_ofAdd]
      exact Nat.cast_nonneg _
    let c : Fin n → 𝒪[K] := fun i ↦ ⟨((ϖ ^ (M : ℤ) : Kˣ) : K) * x i, hM i⟩
    have hsum_L : ((∑ i : Fin n, c i • B i : 𝒪[L]) : L) = 0 := by
      change Subring.subtype 𝒪[L] (∑ i : Fin n, c i • B i) = 0
      rw [_root_.map_sum]
      simp_rw [Subring.coe_subtype, coe_smul_integerRing, c, mul_smul, ← Finset.smul_sum, hx,
        smul_zero]
    have hsum_0 : ∑ i : Fin n, c i • B i = 0 := Subtype.val_injective hsum_L
    have hc0 : ∀ i : Fin n, c i = 0 :=
      Fintype.linearIndependent_iff.mp B.linearIndependent c hsum_0
    ext i
    have hmul0 : ((ϖ ^ (M : ℤ) : Kˣ) : K) * x i = 0 := congrArg Subtype.val (hc0 i)
    exact (mul_eq_zero.mp hmul0).resolve_left (ϖ ^ (M : ℤ)).ne_zero
  let _ : Module.Finite K L := finite_of_valuativeExtension K L
  LinearMap.linearEquivOfInjective
    (Fintype.linearCombination K fun i : Fin n ↦ ((B i : 𝒪[L]) : L))
    hinj
    (by simp [finrank_eq_of_basis B])

@[simp, grind =]
theorem unramifiedIntegralBasisLinearEquiv_apply {n : ℕ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (x : Fin n → K) :
    unramifiedIntegralBasisLinearEquiv B x = ∑ i : Fin n, x i • ((B i : 𝒪[L]) : L) := rfl

/-- Evaluation of `unramifiedIntegralBasisLinearEquiv` on a single-coordinate vector. -/
theorem unramifiedIntegralBasisLinearEquiv_single {n : ℕ} [DecidableEq (Fin n)]
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (i : Fin n) (a : K) :
    unramifiedIntegralBasisLinearEquiv B (Pi.single i a) = a • ((B i : 𝒪[L]) : L) := by
  rw [unramifiedIntegralBasisLinearEquiv_apply, Finset.sum_eq_single i]
  · simp [Pi.single_eq_same]
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

@[simp]
theorem unramifiedIntegralBasisLinearEquiv_symm_coe {n : ℕ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (z : 𝒪[L]) :
    (unramifiedIntegralBasisLinearEquiv B).symm (z : L) =
      fun i ↦ ((B.repr z i : 𝒪[K]) : K) := by
  apply (unramifiedIntegralBasisLinearEquiv B).injective
  rw [LinearEquiv.apply_symm_apply, unramifiedIntegralBasisLinearEquiv_apply]
  have hz : (∑ i : Fin n, B.repr z i • B i : 𝒪[L]) = z := B.sum_repr z
  calc (z : L)
    _ = Subring.subtype 𝒪[L] (∑ i : Fin n, B.repr z i • B i) := (congrArg Subtype.val hz).symm
    _ = ∑ i : Fin n, ((B.repr z i : 𝒪[K]) : K) • ((B i : 𝒪[L]) : L) := by
        rw [_root_.map_sum]
        simp_rw [Subring.coe_subtype, coe_smul_integerRing]

end LinearEquiv

/-! ### Residue Cardinality, Norm Power Law, Ball Correspondence, and Homeomorphism -/

section NormAndBalls
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [IsUnramified K L]

/-- **Residue field cardinality in an unramified extension:** if $[L : K] = n$, then
$\lvert \kappa_L \rvert = \lvert \kappa_K \rvert^n$. -/
theorem natCard_residueField_eq_pow_of_isUnramified {n : ℕ} (hfin : Module.finrank K L = n) :
    Nat.card 𝓀[L] = (Nat.card 𝓀[K]) ^ n := by
  rw [natCard_residueField K L, IsUnramified.inertiaDegree_eq_finrank, hfin]

/-- **Exact norm power law:** for an unramified extension $L/K$ of degree $n$ and any
$\mathcal{O}_K$-basis $B$ of $\mathcal{O}_L$,
$\lvert \Phi_B(x) \rvert_L = \lVert x \rVert_{K^n}^n$ for all $x \in K^n$. -/
theorem normalizedAbsoluteValue_unramifiedIntegralBasisLinearEquiv {n : ℕ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (x : Fin n → K) :
    (normalizedAbsoluteValue L (unramifiedIntegralBasisLinearEquiv B x) : ℝ) =
      (localSupNorm K n x) ^ n := by
  have hn1 : 1 ≤ n := one_le_of_basis B
  rcases eq_or_ne x 0 with rfl | hx
  · rw [map_zero, map_zero, NNRat.cast_zero, localSupNorm_zero, zero_pow (by omega)]
  · have hqK_pos : (0 : ℝ) < Nat.card 𝓀[K] := Nat.cast_pos.mpr Nat.card_pos
    have hqK_ne : (Nat.card 𝓀[K] : ℝ) ≠ 0 := hqK_pos.ne'
    obtain ⟨m, hm⟩ := exists_int_localSupNorm_eq_zpow hx
    obtain ⟨ϖ, hϖ⟩ := normalizedValuation_surjective (K := K) (.ofAdd 1)
    let y : Fin n → K := ((ϖ ^ m : Kˣ) : K) • x
    have hϖm_abs : (normalizedAbsoluteValue K ((ϖ ^ m : Kˣ) : K) : ℝ) =
        (Nat.card 𝓀[K] : ℝ) ^ (-m) := by
      rw [normalizedAbsoluteValue_coe, normalizedValuation_zpow_of_eq_ofAdd_one hϖ, toAdd_ofAdd,
        NNRat.cast_zpow, NNRat.cast_natCast]
    have hy_norm : localSupNorm K n y = 1 := by
      rw [localSupNorm_smul, hϖm_abs, hm, ← zpow_add₀ hqK_ne, neg_add_cancel, zpow_zero]
    have hy_int (i : Fin n) : y i ∈ 𝒪[K] := by
      rw [mem_integer_iff_normalizedAbsoluteValue_le_one]
      have hle : (normalizedAbsoluteValue K (y i) : ℝ) ≤ 1 :=
        (le_localSupNorm_apply y i).trans hy_norm.le
      exact_mod_cast hle
    let c : Fin n → 𝒪[K] := fun i ↦ ⟨y i, hy_int i⟩
    have hex_unit : ∃ i : Fin n, IsUnit (c i) := by
      by_contra hno
      push Not at hno
      have hlt : localSupNorm K n y < 1 := by
        rw [localSupNorm_lt_iff zero_lt_one]
        intro i
        have hle1 : normalizedAbsoluteValue K (y i) ≤ 1 :=
          (mem_integer_iff_normalizedAbsoluteValue_le_one (y i)).mp (hy_int i)
        have hne1 : normalizedAbsoluteValue K (y i) ≠ 1 := fun habs1 ↦
          hno i ((Valuation.Integers.isUnit_iff_valuation_eq_one
            (Valuation.integer.integers (valuation K))).mpr
              ((normalizedAbsoluteValue_eq_one_iff (y i)).mp habs1))
        exact_mod_cast lt_of_le_of_ne hle1 hne1
      linarith
    obtain ⟨i₀, hi₀⟩ := hex_unit
    let z₀ : 𝒪[L] := ∑ i : Fin n, c i • B i
    have hz₀_val : (z₀ : L) = unramifiedIntegralBasisLinearEquiv B y := by
      change Subring.subtype 𝒪[L] (∑ i : Fin n, c i • B i) = _
      rw [unramifiedIntegralBasisLinearEquiv_apply, _root_.map_sum]
      simp_rw [Subring.coe_subtype, coe_smul_integerRing]
      rfl
    have hz₀_unit : IsUnit z₀ := by
      rw [IsUnramified.isUnit_iff_exists_isUnit_repr B z₀]
      refine ⟨i₀, ?_⟩
      have hrepr : B.repr z₀ i₀ = c i₀ := by
        change B.repr (∑ i : Fin n, c i • B i) i₀ = c i₀
        rw [_root_.map_sum]
        simp [Module.Basis.repr_self, Finsupp.single_apply]
      rwa [hrepr]
    have hz₀_abs : normalizedAbsoluteValue L (z₀ : L) = 1 := by
      obtain ⟨u, hu⟩ := hz₀_unit
      rw [← hu, normalizedAbsoluteValue_coe_unit]
    have hx_eq : x = ((ϖ ^ (-m) : Kˣ) : K) • y := by
      simp [y, smul_smul, inv_mul_cancel₀ (zpow_ne_zero m ϖ.ne_zero)]
    have hΦx : unramifiedIntegralBasisLinearEquiv B x =
        algebraMap K L ((ϖ ^ (-m) : Kˣ) : K) * (z₀ : L) := by
      calc unramifiedIntegralBasisLinearEquiv B x
        _ = unramifiedIntegralBasisLinearEquiv B (((ϖ ^ (-m) : Kˣ) : K) • y) :=
            congrArg _ hx_eq
        _ = ((ϖ ^ (-m) : Kˣ) : K) • unramifiedIntegralBasisLinearEquiv B y :=
            map_smul _ _ _
        _ = algebraMap K L ((ϖ ^ (-m) : Kˣ) : K) * (z₀ : L) := by
            rw [hz₀_val, Algebra.smul_def]
    have hqL : (Nat.card 𝓀[L] : ℝ) = (Nat.card 𝓀[K] : ℝ) ^ n := by
      exact_mod_cast natCard_residueField_eq_pow_of_isUnramified (finrank_eq_of_basis B)
    have hϖ_neg_L : (normalizedAbsoluteValue L (algebraMap K L ((ϖ ^ (-m) : Kˣ) : K)) : ℝ) =
        (Nat.card 𝓀[L] : ℝ) ^ m := by
      have hunit : algebraMap K L ((ϖ ^ (-m) : Kˣ) : K) =
          ((Units.map (algebraMap K L : K →* L) (ϖ ^ (-m)) : Lˣ) : L) := rfl
      rw [hunit, normalizedAbsoluteValue_coe, IsUnramified.normalizedValuation_algebraMap,
        normalizedValuation_zpow_of_eq_ofAdd_one hϖ, toAdd_ofAdd, neg_neg,
        NNRat.cast_zpow, NNRat.cast_natCast]
    rw [hΦx, map_mul, hz₀_abs, mul_one, hϖ_neg_L, hqL, hm, ← zpow_natCast (Nat.card 𝓀[K] : ℝ) n,
      ← zpow_mul, mul_comm (n : ℤ) m, zpow_mul, zpow_natCast]

/-- Preimage of the valuation ball $B_L(-N)$ under $\Phi_B$ is $B_N(K^n)$. -/
theorem unramifiedIntegralBasisLinearEquiv_preimage_valuationBall
    {n : ℕ} (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (N : ℤ) :
    (unramifiedIntegralBasisLinearEquiv B) ⁻¹' (valuationBall L (-N) : Set L) =
      localClosedBall K n N := by
  have hn1 : 1 ≤ n := one_le_of_basis B
  have hqK_pos : (0 : ℝ) < Nat.card 𝓀[K] := Nat.cast_pos.mpr Nat.card_pos
  have hqL : (Nat.card 𝓀[L] : ℝ) = (Nat.card 𝓀[K] : ℝ) ^ n := by
    exact_mod_cast natCard_residueField_eq_pow_of_isUnramified (finrank_eq_of_basis B)
  ext x
  rw [Set.mem_preimage, mem_valuationBall_iff_normalizedAbsoluteValue_le, neg_neg,
    mem_localClosedBall_iff, ← NNRat.cast_le (K := ℝ), NNRat.cast_zpow, NNRat.cast_natCast,
    normalizedAbsoluteValue_unramifiedIntegralBasisLinearEquiv B x, hqL,
    ← zpow_natCast (Nat.card 𝓀[K] : ℝ) n, ← zpow_mul, mul_comm (n : ℤ) N, zpow_mul,
    zpow_natCast]
  exact pow_le_pow_iff_left₀ (localSupNorm_nonneg x) (by positivity) (by omega)

/-- **Ball correspondence:** $\Phi_B(B_N(K^n)) = B_L(-N)$ for every $N \in \mathbb{Z}$. -/
theorem unramifiedIntegralBasisLinearEquiv_image_localClosedBall
    {n : ℕ} (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (N : ℤ) :
    (unramifiedIntegralBasisLinearEquiv B) '' localClosedBall K n N =
      (valuationBall L (-N) : Set L) := by
  rw [← unramifiedIntegralBasisLinearEquiv_preimage_valuationBall B N,
    Set.image_preimage_eq _ (unramifiedIntegralBasisLinearEquiv B).surjective]

/-- Preimage of the valuation sphere $S_L(-N)$ under $\Phi_B$ is $S_N(K^n)$. -/
theorem unramifiedIntegralBasisLinearEquiv_preimage_valuationSphere
    {n : ℕ} (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (N : ℤ) :
    (unramifiedIntegralBasisLinearEquiv B) ⁻¹' (valuationSphere L (-N) : Set L) =
      localSphere K n N := by
  have hn1 : 1 ≤ n := one_le_of_basis B
  have hqK_pos : (0 : ℝ) < Nat.card 𝓀[K] := Nat.cast_pos.mpr Nat.card_pos
  have hqL : (Nat.card 𝓀[L] : ℝ) = (Nat.card 𝓀[K] : ℝ) ^ n := by
    exact_mod_cast natCard_residueField_eq_pow_of_isUnramified (finrank_eq_of_basis B)
  ext x
  rw [Set.mem_preimage, mem_valuationSphere_iff_normalizedAbsoluteValue_eq, neg_neg,
    mem_localSphere_iff, ← NNRat.cast_inj (α := ℝ), NNRat.cast_zpow, NNRat.cast_natCast,
    normalizedAbsoluteValue_unramifiedIntegralBasisLinearEquiv B x, hqL,
    ← zpow_natCast (Nat.card 𝓀[K] : ℝ) n, ← zpow_mul, mul_comm (n : ℤ) N, zpow_mul,
    zpow_natCast]
  exact pow_left_inj₀ (localSupNorm_nonneg x) (by positivity) (by omega)

/-- **Sphere correspondence:** $\Phi_B(S_N(K^n)) = S_L(-N)$ for every $N \in \mathbb{Z}$. -/
theorem unramifiedIntegralBasisLinearEquiv_image_localSphere
    {n : ℕ} (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (N : ℤ) :
    (unramifiedIntegralBasisLinearEquiv B) '' localSphere K n N =
      (valuationSphere L (-N) : Set L) := by
  rw [← unramifiedIntegralBasisLinearEquiv_preimage_valuationSphere B N,
    Set.image_preimage_eq _ (unramifiedIntegralBasisLinearEquiv B).surjective]

/-- The topological isomorphism (homeomorphism) $\Phi_B : K^n \simeq_t L$ induced by an
$\mathcal{O}_K$-basis $B$ of $\mathcal{O}_L$ in an unramified extension $L/K$. -/
noncomputable def unramifiedIntegralBasisHomeomorph
    {n : ℕ} (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) : (Fin n → K) ≃ₜ L where
  toEquiv := (unramifiedIntegralBasisLinearEquiv B).toEquiv
  continuous_toFun := by
    refine continuous_of_continuousAt_zero
      (unramifiedIntegralBasisLinearEquiv B).toAddMonoidHom ?_
    rw [ContinuousAt, map_zero, Filter.tendsto_def]
    intro U hU
    have hU1 : (fun w : Fin 1 → L ↦ w 0) ⁻¹' U ∈ 𝓝 (0 : Fin 1 → L) :=
      (continuous_apply 0).continuousAt.preimage_mem_nhds hU
    obtain ⟨m, hm⟩ := exists_localLatticeBox_subset_of_mem_nhds_zero hU1
    have hmL : valuationBall L m ⊆ U := fun z hz ↦
      hm (mem_localLatticeBox_iff.mpr fun _ ↦ hz)
    refine Filter.mem_of_superset ((isOpen_localClosedBall n (-m)).mem_nhds
      (zero_mem_localClosedBall n (-m))) ?_
    rw [← unramifiedIntegralBasisLinearEquiv_preimage_valuationBall B (-m), neg_neg]
    exact Set.preimage_mono hmL
  continuous_invFun := by
    refine continuous_of_continuousAt_zero
      (unramifiedIntegralBasisLinearEquiv B).symm.toAddMonoidHom ?_
    rw [ContinuousAt, map_zero, Filter.tendsto_def]
    intro U hU
    obtain ⟨m, hm⟩ := exists_localLatticeBox_subset_of_mem_nhds_zero hU
    have hopenL : IsOpen (valuationBall L m) := by
      have hpre1 : (fun z : L ↦ (fun _ : Fin 1 ↦ z)) ⁻¹' localClosedBall L 1 (-m) =
          valuationBall L m := by
        ext z
        simp [localClosedBall_fin_one_eq]
      rw [← hpre1]
      exact (isOpen_localClosedBall 1 (-m)).preimage (continuous_pi fun _ ↦ continuous_id)
    have hpre : (unramifiedIntegralBasisLinearEquiv B).symm ⁻¹' localClosedBall K n (-m) =
        valuationBall L m := by
      ext z
      simp only [Set.mem_preimage,
        ← unramifiedIntegralBasisLinearEquiv_preimage_valuationBall B (-m),
        neg_neg, LinearEquiv.apply_symm_apply]
    refine Filter.mem_of_superset (hopenL.mem_nhds (zero_mem_valuationBall m)) ?_
    rw [← hpre]
    refine Set.preimage_mono ?_
    rwa [localClosedBall_eq_localLatticeBox, neg_neg]

@[simp, grind =]
theorem coe_unramifiedIntegralBasisHomeomorph
    {n : ℕ} (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) :
    ⇑(unramifiedIntegralBasisHomeomorph B) = unramifiedIntegralBasisLinearEquiv B := rfl

@[simp, grind =]
theorem coe_unramifiedIntegralBasisHomeomorph_symm
    {n : ℕ} (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) :
    ⇑(unramifiedIntegralBasisHomeomorph B).symm =
      (unramifiedIntegralBasisLinearEquiv B).symm := rfl

@[simp, grind =]
theorem unramifiedIntegralBasisHomeomorph_apply
    {n : ℕ} (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (x : Fin n → K) :
    unramifiedIntegralBasisHomeomorph B x = unramifiedIntegralBasisLinearEquiv B x := rfl

end NormAndBalls

/-! ### Haar Measure Preservation -/

section HaarMeasurePreservation
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
  [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [MeasurableSpace L] [BorelSpace L]
  [Algebra K L] [ValuativeExtension K L] [IsUnramified K L]

/-- Pushforward of the normalized product Haar measure $\mu_{K^n}$ along $\Phi_B$ equals the
normalized additive Haar measure $\mu_L$. -/
theorem map_unramifiedIntegralBasisHomeomorph_localVecAddHaar {n : ℕ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) :
    Measure.map (unramifiedIntegralBasisHomeomorph B) (localVecAddHaar K n) = localAddHaar L := by
  let eCLE : (Fin n → K) ≃L[K] L :=
    { unramifiedIntegralBasisLinearEquiv B with
      continuous_toFun := (unramifiedIntegralBasisHomeomorph B).continuous
      continuous_invFun := (unramifiedIntegralBasisHomeomorph B).symm.continuous }
  have : IsAddHaarMeasure ((localVecAddHaar K n).map eCLE) :=
    eCLE.isAddHaarMeasure_map (localVecAddHaar K n)
  have hnorm : ((localVecAddHaar K n).map eCLE) (𝒪[L] : Set L) = 1 := by
    rw [Measure.map_apply eCLE.continuous.measurable (Valuation.isOpen_integer.measurableSet)]
    have hpre : eCLE ⁻¹' (𝒪[L] : Set L) = localClosedBall K n 0 := by
      have h0 : (𝒪[L] : Set L) = valuationBall L (-0) := by simp [valuationBall_zero]
      rw [h0]
      exact unramifiedIntegralBasisLinearEquiv_preimage_valuationBall B 0
    rw [hpre, localVecAddHaar_localClosedBall, zpow_zero, one_pow]
  exact eq_localAddHaar_of_measure_integer_eq_one L ((localVecAddHaar K n).map eCLE) hnorm

/-- **Haar measure preservation:** $\Phi_B : (K^n, \mu_{K^n}) \to (L, \mu_L)$ is
measure-preserving. -/
theorem measurePreserving_unramifiedIntegralBasisHomeomorph {n : ℕ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) :
    MeasurePreserving (unramifiedIntegralBasisHomeomorph B)
      (localVecAddHaar K n) (localAddHaar L) :=
  ⟨(unramifiedIntegralBasisHomeomorph B).measurable,
    map_unramifiedIntegralBasisHomeomorph_localVecAddHaar B⟩

/-- **Haar measure preservation** stated directly for `unramifiedIntegralBasisLinearEquiv`. -/
theorem measurePreserving_unramifiedIntegralBasisLinearEquiv {n : ℕ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) :
    MeasurePreserving (unramifiedIntegralBasisLinearEquiv B)
      (localVecAddHaar K n) (localAddHaar L) :=
  measurePreserving_unramifiedIntegralBasisHomeomorph B

end HaarMeasurePreservation

/-! ### Vladimirov--Taibleson Constant Identity and Operator Intertwining -/

section OperatorIntertwining
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [IsUnramified K L]

/-- **Constant identity:** for an unramified extension $L/K$ of degree $n$,
$c_{1, \alpha / n}^{(L)} = c_{n, \alpha}^{(K)}$. -/
theorem vladimirovConst_one_div_eq_of_isUnramified {n : ℕ} (hfin : Module.finrank K L = n)
    (α : ℝ) :
    vladimirovConst L 1 (α / (n : ℝ)) = vladimirovConst K n α := by
  have hn1 : 1 ≤ n :=
    hfin ▸ (IsUnramified.inertiaDegree_eq_finrank (K := K) (L := L) ▸ inertiaDegree_pos)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqK_nonneg : (0 : ℝ) ≤ Nat.card 𝓀[K] := Nat.cast_nonneg _
  have hqL : (Nat.card 𝓀[L] : ℝ) = (Nat.card 𝓀[K] : ℝ) ^ (n : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast natCard_residueField_eq_pow_of_isUnramified hfin
  rw [vladimirovConst_def, vladimirovConst_def, hqL, ← Real.rpow_mul hqK_nonneg,
    ← Real.rpow_mul hqK_nonneg, mul_div_cancel₀ _ hn_ne]
  congr 2
  push_cast
  field_simp [hn_ne]

private lemma unramified_kernel_rpow_eq {n : ℕ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (α : ℝ) (x y : Fin n → K) :
    ((normalizedAbsoluteValue L
        (unramifiedIntegralBasisLinearEquiv B x - unramifiedIntegralBasisLinearEquiv B y) : ℝ)) ^
        ((1 : ℝ) + α / (n : ℝ)) =
      (localSupNorm K n (x - y)) ^ ((n : ℝ) + α) := by
  have hn1 : 1 ≤ n := one_le_of_basis B
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← map_sub, normalizedAbsoluteValue_unramifiedIntegralBasisLinearEquiv B (x - y),
    ← Real.rpow_natCast, ← Real.rpow_mul (localSupNorm_nonneg (x - y))]
  congr 1
  field_simp [hn_ne]

section Integrals
variable [MeasurableSpace K] [BorelSpace K] [MeasurableSpace L] [BorelSpace L]

/-- **Pointwise real integrand $L^1$ equivalence** between $D_K^{\alpha, n}(u \circ \Phi_B)$ at
$x$ and $D_L^{\alpha / n, 1} u$ at $\Phi_B(x)$. -/
theorem integrable_vladimirovIntegrand_comp_unramified_iff {n : ℕ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (α : ℝ) (u : L → ℝ) (x : Fin n → K) :
    Integrable (fun y : Fin n → K ↦
        ((u ∘ unramifiedIntegralBasisLinearEquiv B) x -
          (u ∘ unramifiedIntegralBasisLinearEquiv B) y) /
          (localSupNorm K n (x - y)) ^ ((n : ℝ) + α))
      (localVecAddHaar K n) ↔
      Integrable (fun z : L ↦
        (u (unramifiedIntegralBasisLinearEquiv B x) - u z) /
          ((normalizedAbsoluteValue L (unramifiedIntegralBasisLinearEquiv B x - z) : ℝ)) ^
            ((1 : ℝ) + α / (n : ℝ)))
      (localAddHaar L) := by
  let e : (Fin n → K) ≃ᵐ L := (unramifiedIntegralBasisHomeomorph B).toMeasurableEquiv
  let g : L → ℝ := fun z ↦
    (u (unramifiedIntegralBasisLinearEquiv B x) - u z) /
      ((normalizedAbsoluteValue L (unramifiedIntegralBasisLinearEquiv B x - z) : ℝ)) ^
        ((1 : ℝ) + α / (n : ℝ))
  have hcongr : (fun y : Fin n → K ↦
      ((u ∘ unramifiedIntegralBasisLinearEquiv B) x -
        (u ∘ unramifiedIntegralBasisLinearEquiv B) y) /
        (localSupNorm K n (x - y)) ^ ((n : ℝ) + α)) = g ∘ e := by
    ext y
    dsimp only [Function.comp_apply, g, e]
    rw [Homeomorph.toMeasurableEquiv_coe, unramifiedIntegralBasisHomeomorph_apply,
      unramified_kernel_rpow_eq B α x y]
  rw [hcongr]
  exact (measurePreserving_unramifiedIntegralBasisHomeomorph B).integrable_comp_emb
    e.measurableEmbedding

/-- **Pointwise real integrand $L^1$ equivalence** between $D_K^{\alpha, n}(u \circ \Phi_B)$ at
$x$ and `vladimirovOp L 1 (α / n)` on `Fin 1 → L` at `fun _ ↦ Φ_B(x)`. -/
theorem integrable_vladimirovIntegrand_comp_unramified_fin_one_iff {n : ℕ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (α : ℝ) (u : L → ℝ) (x : Fin n → K) :
    Integrable (fun y : Fin n → K ↦
        ((u ∘ unramifiedIntegralBasisLinearEquiv B) x -
          (u ∘ unramifiedIntegralBasisLinearEquiv B) y) /
          (localSupNorm K n (x - y)) ^ ((n : ℝ) + α))
      (localVecAddHaar K n) ↔
      Integrable (fun w : Fin 1 → L ↦
        ((fun z : Fin 1 → L ↦ u (z 0)) (fun _ ↦ unramifiedIntegralBasisLinearEquiv B x) -
          (fun z : Fin 1 → L ↦ u (z 0)) w) /
          (localSupNorm L 1 ((fun _ ↦ unramifiedIntegralBasisLinearEquiv B x) - w)) ^
            (((1 : ℕ) : ℝ) + α / (n : ℝ)))
      (localVecAddHaar L 1) := by
  rw [integrable_vladimirovIntegrand_comp_unramified_iff B α u x]
  let e1 : (Fin 1 → L) ≃ᵐ L := MeasurableEquiv.funUnique (Fin 1) L
  let g : L → ℝ := fun z ↦
    (u (unramifiedIntegralBasisLinearEquiv B x) - u z) /
      ((normalizedAbsoluteValue L (unramifiedIntegralBasisLinearEquiv B x - z) : ℝ)) ^
        ((1 : ℝ) + α / (n : ℝ))
  have hcongr : (fun w : Fin 1 → L ↦
      ((fun z : Fin 1 → L ↦ u (z 0)) (fun _ ↦ unramifiedIntegralBasisLinearEquiv B x) -
        (fun z : Fin 1 → L ↦ u (z 0)) w) /
        (localSupNorm L 1 ((fun _ ↦ unramifiedIntegralBasisLinearEquiv B x) - w)) ^
          (((1 : ℕ) : ℝ) + α / (n : ℝ))) = g ∘ e1 := by
    ext w
    dsimp only [Function.comp_apply, g, e1]
    rw [localSupNorm_fin_one, MeasurableEquiv.funUnique_apply, Fin.default_eq_zero, Pi.sub_apply,
      Nat.cast_one]
  rw [hcongr]
  exact ((measurePreserving_funUnique_localVecAddHaar (K := L)).integrable_comp_emb
    e1.measurableEmbedding).symm

/-- **Pointwise complex integrand $L^1$ equivalence** between $D_K^{\alpha, n}(u \circ \Phi_B)$ at
$x$ and $D_L^{\alpha / n, 1} u$ at $\Phi_B(x)$. -/
theorem integrable_vladimirovIntegrandComplex_comp_unramified_iff {n : ℕ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (α : ℝ) (u : L → ℂ) (x : Fin n → K) :
    Integrable (fun y : Fin n → K ↦
        ((u ∘ unramifiedIntegralBasisLinearEquiv B) x -
          (u ∘ unramifiedIntegralBasisLinearEquiv B) y) /
          (((localSupNorm K n (x - y)) ^ ((n : ℝ) + α) : ℝ) : ℂ))
      (localVecAddHaar K n) ↔
      Integrable (fun z : L ↦
        (u (unramifiedIntegralBasisLinearEquiv B x) - u z) /
          ((((normalizedAbsoluteValue L (unramifiedIntegralBasisLinearEquiv B x - z) : ℝ)) ^
            ((1 : ℝ) + α / (n : ℝ)) : ℝ) : ℂ))
      (localAddHaar L) := by
  let e : (Fin n → K) ≃ᵐ L := (unramifiedIntegralBasisHomeomorph B).toMeasurableEquiv
  let g : L → ℂ := fun z ↦
    (u (unramifiedIntegralBasisLinearEquiv B x) - u z) /
      ((((normalizedAbsoluteValue L (unramifiedIntegralBasisLinearEquiv B x - z) : ℝ)) ^
        ((1 : ℝ) + α / (n : ℝ)) : ℝ) : ℂ)
  have hcongr : (fun y : Fin n → K ↦
      ((u ∘ unramifiedIntegralBasisLinearEquiv B) x -
        (u ∘ unramifiedIntegralBasisLinearEquiv B) y) /
        (((localSupNorm K n (x - y)) ^ ((n : ℝ) + α) : ℝ) : ℂ)) = g ∘ e := by
    ext y
    dsimp only [Function.comp_apply, g, e]
    rw [Homeomorph.toMeasurableEquiv_coe, unramifiedIntegralBasisHomeomorph_apply,
      unramified_kernel_rpow_eq B α x y]
  rw [hcongr]
  exact (measurePreserving_unramifiedIntegralBasisHomeomorph B).integrable_comp_emb
    e.measurableEmbedding

/-- **Pointwise complex integrand $L^1$ equivalence** between $D_K^{\alpha, n}(u \circ \Phi_B)$ at
$x$ and `vladimirovOpComplex L 1 (α / n)` on `Fin 1 → L` at `fun _ ↦ Φ_B(x)`. -/
theorem integrable_vladimirovIntegrandComplex_comp_unramified_fin_one_iff {n : ℕ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (α : ℝ) (u : L → ℂ) (x : Fin n → K) :
    Integrable (fun y : Fin n → K ↦
        ((u ∘ unramifiedIntegralBasisLinearEquiv B) x -
          (u ∘ unramifiedIntegralBasisLinearEquiv B) y) /
          (((localSupNorm K n (x - y)) ^ ((n : ℝ) + α) : ℝ) : ℂ))
      (localVecAddHaar K n) ↔
      Integrable (fun w : Fin 1 → L ↦
        ((fun z : Fin 1 → L ↦ u (z 0)) (fun _ ↦ unramifiedIntegralBasisLinearEquiv B x) -
          (fun z : Fin 1 → L ↦ u (z 0)) w) /
          (((localSupNorm L 1 ((fun _ ↦ unramifiedIntegralBasisLinearEquiv B x) - w)) ^
            (((1 : ℕ) : ℝ) + α / (n : ℝ)) : ℝ) : ℂ))
      (localVecAddHaar L 1) := by
  rw [integrable_vladimirovIntegrandComplex_comp_unramified_iff B α u x]
  let e1 : (Fin 1 → L) ≃ᵐ L := MeasurableEquiv.funUnique (Fin 1) L
  let g : L → ℂ := fun z ↦
    (u (unramifiedIntegralBasisLinearEquiv B x) - u z) /
      ((((normalizedAbsoluteValue L (unramifiedIntegralBasisLinearEquiv B x - z) : ℝ)) ^
        ((1 : ℝ) + α / (n : ℝ)) : ℝ) : ℂ)
  have hcongr : (fun w : Fin 1 → L ↦
      ((fun z : Fin 1 → L ↦ u (z 0)) (fun _ ↦ unramifiedIntegralBasisLinearEquiv B x) -
        (fun z : Fin 1 → L ↦ u (z 0)) w) /
        (((localSupNorm L 1 ((fun _ ↦ unramifiedIntegralBasisLinearEquiv B x) - w)) ^
          (((1 : ℕ) : ℝ) + α / (n : ℝ)) : ℝ) : ℂ)) = g ∘ e1 := by
    ext w
    dsimp only [Function.comp_apply, g, e1]
    rw [localSupNorm_fin_one, MeasurableEquiv.funUnique_apply, Fin.default_eq_zero,
      Pi.sub_apply, Nat.cast_one]
  rw [hcongr]
  exact ((measurePreserving_funUnique_localVecAddHaar (K := L)).integrable_comp_emb
    e1.measurableEmbedding).symm

/-- **Pointwise intertwining of real $D^{\alpha, n}$** expressed via the integral on
$(L, \mu_L)$. -/
theorem vladimirovOp_comp_unramifiedIntegralBasisLinearEquiv_eq_integral {n : ℕ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (α : ℝ) (u : L → ℝ) (x : Fin n → K) :
    vladimirovOp K n α (u ∘ unramifiedIntegralBasisLinearEquiv B) x =
      vladimirovConst L 1 (α / (n : ℝ)) *
        ∫ z, (u (unramifiedIntegralBasisLinearEquiv B x) - u z) /
          ((normalizedAbsoluteValue L (unramifiedIntegralBasisLinearEquiv B x - z) : ℝ)) ^
            ((1 : ℝ) + α / (n : ℝ)) ∂(localAddHaar L) := by
  let e : (Fin n → K) ≃ᵐ L := (unramifiedIntegralBasisHomeomorph B).toMeasurableEquiv
  let g : L → ℝ := fun z ↦
    (u (unramifiedIntegralBasisLinearEquiv B x) - u z) /
      ((normalizedAbsoluteValue L (unramifiedIntegralBasisLinearEquiv B x - z) : ℝ)) ^
        ((1 : ℝ) + α / (n : ℝ))
  have hcongr : (fun y : Fin n → K ↦
      ((u ∘ unramifiedIntegralBasisLinearEquiv B) x -
        (u ∘ unramifiedIntegralBasisLinearEquiv B) y) /
        (localSupNorm K n (x - y)) ^ ((n : ℝ) + α)) = fun y ↦ g (e y) := by
    ext y
    dsimp only [Function.comp_apply, g, e]
    rw [Homeomorph.toMeasurableEquiv_coe, unramifiedIntegralBasisHomeomorph_apply,
      unramified_kernel_rpow_eq B α x y]
  rw [vladimirovOp_def, hcongr,
    (measurePreserving_unramifiedIntegralBasisHomeomorph B).integral_comp' g,
    vladimirovConst_one_div_eq_of_isUnramified (finrank_eq_of_basis B) α]

/-- **Pointwise intertwining of real Vladimirov--Taibleson operators:**
$(D_K^{\alpha, n}(u \circ \Phi_B))(x) = (D_L^{\alpha / n, 1} u)(\Phi_B(x))$. -/
theorem vladimirovOp_comp_unramifiedIntegralBasisLinearEquiv {n : ℕ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (α : ℝ) (u : L → ℝ) (x : Fin n → K) :
    vladimirovOp K n α (u ∘ unramifiedIntegralBasisLinearEquiv B) x =
      vladimirovOp L 1 (α / (n : ℝ)) (fun z : Fin 1 → L ↦ u (z 0))
        (fun _ ↦ unramifiedIntegralBasisLinearEquiv B x) := by
  rw [vladimirovOp_comp_unramifiedIntegralBasisLinearEquiv_eq_integral B α u x,
    vladimirovOp_def]
  congr 1
  let e1 : (Fin 1 → L) ≃ᵐ L := MeasurableEquiv.funUnique (Fin 1) L
  let g : L → ℝ := fun z ↦
    (u (unramifiedIntegralBasisLinearEquiv B x) - u z) /
      ((normalizedAbsoluteValue L (unramifiedIntegralBasisLinearEquiv B x - z) : ℝ)) ^
        ((1 : ℝ) + α / (n : ℝ))
  have hcongr : (fun w : Fin 1 → L ↦
      ((fun z : Fin 1 → L ↦ u (z 0)) (fun _ ↦ unramifiedIntegralBasisLinearEquiv B x) -
        (fun z : Fin 1 → L ↦ u (z 0)) w) /
        (localSupNorm L 1 ((fun _ ↦ unramifiedIntegralBasisLinearEquiv B x) - w)) ^
          (((1 : ℕ) : ℝ) + α / (n : ℝ))) = fun w ↦ g (e1 w) := by
    ext w
    dsimp only [g, e1]
    rw [localSupNorm_fin_one, MeasurableEquiv.funUnique_apply, Fin.default_eq_zero, Pi.sub_apply,
      Nat.cast_one]
  rw [hcongr, (measurePreserving_funUnique_localVecAddHaar (K := L)).integral_comp' g]

/-- **Pointwise intertwining of complex $D^{\alpha, n}$** expressed via the integral on
$(L, \mu_L)$. -/
theorem vladimirovOpComplex_comp_unramifiedIntegralBasisLinearEquiv_eq_integral {n : ℕ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (α : ℝ) (u : L → ℂ) (x : Fin n → K) :
    vladimirovOpComplex K n α (u ∘ unramifiedIntegralBasisLinearEquiv B) x =
      (vladimirovConst L 1 (α / (n : ℝ)) : ℂ) *
        ∫ z, (u (unramifiedIntegralBasisLinearEquiv B x) - u z) /
          ((((normalizedAbsoluteValue L (unramifiedIntegralBasisLinearEquiv B x - z) : ℝ)) ^
            ((1 : ℝ) + α / (n : ℝ)) : ℝ) : ℂ) ∂(localAddHaar L) := by
  let e : (Fin n → K) ≃ᵐ L := (unramifiedIntegralBasisHomeomorph B).toMeasurableEquiv
  let g : L → ℂ := fun z ↦
    (u (unramifiedIntegralBasisLinearEquiv B x) - u z) /
      ((((normalizedAbsoluteValue L (unramifiedIntegralBasisLinearEquiv B x - z) : ℝ)) ^
        ((1 : ℝ) + α / (n : ℝ)) : ℝ) : ℂ)
  have hcongr : (fun y : Fin n → K ↦
      ((u ∘ unramifiedIntegralBasisLinearEquiv B) x -
        (u ∘ unramifiedIntegralBasisLinearEquiv B) y) /
        (((localSupNorm K n (x - y)) ^ ((n : ℝ) + α) : ℝ) : ℂ)) = fun y ↦ g (e y) := by
    ext y
    dsimp only [Function.comp_apply, g, e]
    rw [Homeomorph.toMeasurableEquiv_coe, unramifiedIntegralBasisHomeomorph_apply,
      unramified_kernel_rpow_eq B α x y]
  rw [vladimirovOpComplex_def, hcongr,
    (measurePreserving_unramifiedIntegralBasisHomeomorph B).integral_comp' g,
    vladimirovConst_one_div_eq_of_isUnramified (finrank_eq_of_basis B) α]

/-- **Pointwise intertwining of complex Vladimirov--Taibleson operators:**
$(D_K^{\alpha, n}(u \circ \Phi_B))(x) = (D_L^{\alpha / n, 1} u)(\Phi_B(x))$. -/
theorem vladimirovOpComplex_comp_unramifiedIntegralBasisLinearEquiv {n : ℕ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (α : ℝ) (u : L → ℂ) (x : Fin n → K) :
    vladimirovOpComplex K n α (u ∘ unramifiedIntegralBasisLinearEquiv B) x =
      vladimirovOpComplex L 1 (α / (n : ℝ)) (fun z : Fin 1 → L ↦ u (z 0))
        (fun _ ↦ unramifiedIntegralBasisLinearEquiv B x) := by
  rw [vladimirovOpComplex_comp_unramifiedIntegralBasisLinearEquiv_eq_integral B α u x,
    vladimirovOpComplex_def]
  congr 1
  let e1 : (Fin 1 → L) ≃ᵐ L := MeasurableEquiv.funUnique (Fin 1) L
  let g : L → ℂ := fun z ↦
    (u (unramifiedIntegralBasisLinearEquiv B x) - u z) /
      ((((normalizedAbsoluteValue L (unramifiedIntegralBasisLinearEquiv B x - z) : ℝ)) ^
        ((1 : ℝ) + α / (n : ℝ)) : ℝ) : ℂ)
  have hcongr : (fun w : Fin 1 → L ↦
      ((fun z : Fin 1 → L ↦ u (z 0)) (fun _ ↦ unramifiedIntegralBasisLinearEquiv B x) -
        (fun z : Fin 1 → L ↦ u (z 0)) w) /
        (((localSupNorm L 1 ((fun _ ↦ unramifiedIntegralBasisLinearEquiv B x) - w)) ^
          (((1 : ℕ) : ℝ) + α / (n : ℝ)) : ℝ) : ℂ)) = fun w ↦ g (e1 w) := by
    ext w
    dsimp only [g, e1]
    rw [localSupNorm_fin_one, MeasurableEquiv.funUnique_apply, Fin.default_eq_zero, Pi.sub_apply,
      Nat.cast_one]
  rw [hcongr, (measurePreserving_funUnique_localVecAddHaar (K := L)).integral_comp' g]

end Integrals
end OperatorIntertwining

end VladimirovTaibleson
