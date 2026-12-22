module

public import TauCeti.NumberTheory.LocalField.IntegerRing.Padic
public import TauCeti.NumberTheory.LocalField.Logarithm
public import TauCeti.NumberTheory.LocalField.Topology
public import TauCeti.NumberTheory.LocalField.UnitFiltration.ProP
public import TauCeti.NumberTheory.Padics.Module
public import TauCeti.RingTheory.RootsOfUnity.PPower
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicPow

import TauCeti.NumberTheory.LocalField.ExpLog
import TauCeti.NumberTheory.LocalField.RootsOfUnity.Basic
import TauCeti.NumberTheory.Padics.PadicVal.Nat
import TauCeti.RingTheory.PowerSeries.Log.Basic
import TauCeti.RingTheory.PowerSeries.Log.Eval
import TauCeti.RingTheory.PowerSeries.Log.PiTopology
import TauCeti.Topology.Algebra.ValuativeRel.ContinuousRingHom
import TauCeti.Topology.Algebra.ValuativeRel.HasSum

/-!
# The Principal-Unit Logarithm on All of `U(K, 1)`

Let `K` be a finite compatible extension of `ℚ_[p]` with absolute ramification index `e`, ring
of integers `𝒪[K]`, maximal ideal `𝓂[K]`, and principal unit group `U(K, 1) = unitFiltration K 1`.
While the exponential series converges only on deep ideals `𝓂[K] ^ i` with `(p - 1) * i > e`, the
logarithm series `NormedSpace.log (1 + x) = ∑ n ≥ 1, (-1) ^ (n + 1) * x ^ n / n` converges on
all of `U(K, 1)`.

Using polynomial truncations of `PowerSeries.log` and the formal multiplicative identity
`PowerSeries.logOf_mul`, we establish that `NormedSpace.log` is a continuous `ℤ_[p]`-linear
homomorphism on all of `U(K, 1)` whose kernel is precisely the `p`-power roots of unity
`pPowerRootsOfUnity p K`. When `e ≤ p - 1`, `NormedSpace.log` maps `U(K, 1)` into `𝓂[K]` as a
`ℤ_[p]`-linear map whose image has finite index in `𝓂[K]`.

## Main declarations

- `TauCeti.log_mul_of_mem_unitFiltration_one`, `TauCeti.log_pow_of_mem_unitFiltration_one`,
  `TauCeti.log_inv_of_mem_unitFiltration_one`, `TauCeti.log_zpow_of_mem_unitFiltration_one`,
  `TauCeti.log_div_of_mem_unitFiltration_one`: multiplicative homomorphism laws for
  `NormedSpace.log` on all of `unitFiltration K 1`.
- `TauCeti.pPowerRootsOfUnity_le_unitFiltration_one`,
  `TauCeti.log_eq_zero_of_mem_pPowerRootsOfUnity`,
  `TauCeti.log_eq_zero_iff_mem_pPowerRootsOfUnity`,
  `TauCeti.log_eq_log_iff_mul_inv_mem_pPowerRootsOfUnity`: torsion kernel characterization on
  `unitFiltration K 1`.
- `TauCeti.valuation_log_lt_one_of_mem_unitFiltration_one_of_le`,
  `TauCeti.exists_mem_maximalIdeal_eq_log_of_absoluteRamificationIndex_le`: maximal-ideal
  containment of `NormedSpace.log` on `unitFiltration K 1` under
  `absoluteRamificationIndex K p ≤ p - 1`.
- `TauCeti.localFieldPadicIntModule`, `TauCeti.padicInt_smul_localField`,
  `TauCeti.continuousSMul_localFieldPadicInt`: canonical topological `ℤ_[p]`-module structure on
  `K`.
- `TauCeti.unitFiltrationOneLogHom`, `TauCeti.continuous_unitFiltrationOneLogHom`,
  `TauCeti.ker_unitFiltrationOneLogHom`, `TauCeti.unitFiltrationOneLogLinearMap`,
  `TauCeti.isClosed_range_unitFiltrationOneLogHom`,
  `TauCeti.isCompact_range_unitFiltrationOneLogHom`: bundled additive and `ℤ_[p]`-linear principal
  logarithm homomorphisms on `Additive (unitFiltration K 1)`.
- `TauCeti.unitFiltrationOneLogMaximalIdealMap`,
  `TauCeti.finiteIndex_range_unitFiltrationOneLogMaximalIdealMap`: codomain-restricted linear map
  into `𝓂[K]` with finite-index range when `absoluteRamificationIndex K p ≤ p - 1`.
- `TauCeti.triadic_unitFiltrationOneLogMaximalIdealMap_bijective`,
  `TauCeti.dyadic_unitFiltrationOneLogMaximalIdealMap_witness`: concrete `[Nontrivial]` witnesses
  over `ℚ_[3]` and `ℚ_[2]`.

## References

* Mabud Ali Sarkar, *On the Image of the $p$-adic Logarithm on Annuli of Principal Units*,
  arXiv:2601.18187 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Polynomial Topology ValuativeRel IsLocalRing IsNonarchimedeanLocalField NormedSpace
open scoped PowerSeries

namespace TauCeti

/-! ### 1. Multiplicative homomorphism of `NormedSpace.log` on `unitFiltration K 1` -/

section Homomorphism

private lemma coeff_trunc_log_comp_eq_coeff_logOf {F : Type*} [Field F] [CharZero F]
    (N : ℕ) {Q : F[X]} (hQ : Q.coeff 0 = 0) {k : ℕ} (hk : k < N) :
    ((PowerSeries.trunc N (PowerSeries.log F)).comp Q).coeff k =
      PowerSeries.coeff k (PowerSeries.logOf (1 + (Q : F⟦X⟧))) := by
  have hconst : PowerSeries.constantCoeff (Q : F⟦X⟧) = 0 := by
    simpa [Polynomial.constantCoeff_coe] using hQ
  have hdvd : (PowerSeries.X : F⟦X⟧) ∣ (Q : F⟦X⟧) :=
    PowerSeries.X_dvd_iff.mpr (by simpa using hconst)
  have hvan : ∀ n : ℕ, k < n → PowerSeries.coeff k ((Q : F⟦X⟧) ^ n) = 0 := fun n hn ↦
    PowerSeries.X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd hdvd n) k hn
  have hlhs : ((PowerSeries.trunc N (PowerSeries.log F)).comp Q).coeff k =
      ∑ n ∈ Finset.range N, PowerSeries.coeff n (PowerSeries.log F) * (Q ^ n).coeff k := by
    rw [Polynomial.comp, PowerSeries.eval₂_trunc_eq_sum_range, Polynomial.finsetSum_coeff]
    simp [Polynomial.coeff_C_mul]
  rw [hlhs, PowerSeries.logOf_eq, add_sub_cancel_left,
    PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hconst),
    finsum_eq_sum_of_support_subset (s := Finset.range N)]
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [smul_eq_mul, ← Polynomial.coe_pow, Polynomial.coeff_coe]
  · intro n hn
    simp only [Function.mem_support, Finset.coe_range, Set.mem_Iio] at hn ⊢
    by_contra hle
    exact hn (by rw [hvan n (by omega), smul_zero])

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

private lemma exists_integer_mul_uniformizer_eq_sub_one {π : 𝒪[K]} (hπ : Irreducible π)
    {u : Kˣ} (hu : u ∈ unitFiltration K 1) :
    ∃ x : 𝒪[K], (u : K) - 1 = (π : K) * (x : K) := by
  obtain ⟨a, ha, hau⟩ := mem_unitFiltration_iff_exists.mp hu
  rw [pow_one, hπ.maximalIdeal_eq, Ideal.mem_span_singleton] at ha
  obtain ⟨x, hx⟩ := ha
  refine ⟨x, ?_⟩
  have hxK : ((a : 𝒪[K]) : K) - 1 = (π : K) * (x : K) := by
    simpa [Subring.coe_mul] using congrArg (fun z : 𝒪[K] ↦ (z : K)) hx
  rwa [hau] at hxK

private lemma valuation_trunc_log_comp_coeff_mul_pow_le (p : ℕ) [Fact p.Prime]
    [FinitePadicExtension K p] {π : 𝒪[K]} (hπ : Irreducible π) {C M N k : ℕ}
    (hC : ∀ n, 2 * absoluteRamificationIndex K p * padicValNat p n ≤ n + C)
    (hMN : C + 2 * M ≤ N) (hkN : N ≤ k) (Q₀ : 𝒪[K][X]) :
    let _ : CharZero K := FinitePadicExtension.charZero K p
    valuation K (((PowerSeries.trunc N (PowerSeries.log K)).comp
        (Q₀.map (Subring.subtype 𝒪[K]))).coeff k * (π : K) ^ k) ≤
      valuation K (π : K) ^ M := by
  intro _
  have hγ1 : valuation K (π : K) < 1 := Valuation.integer.v_irreducible_lt_one hπ
  have hγ0 : 0 < valuation K (π : K) := Valuation.integer.v_irreducible_pos hπ
  set Q : K[X] := Q₀.map (Subring.subtype 𝒪[K])
  rw [Polynomial.comp, PowerSeries.eval₂_trunc_eq_sum_range, Polynomial.finsetSum_coeff,
    Finset.sum_mul]
  refine (valuation K).map_sum_le fun n hn ↦ ?_
  rw [Finset.mem_range] at hn
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have hcoeffQ : valuation K ((Q ^ n).coeff k) ≤ 1 := by
    have hpow : Q ^ n = (Q₀ ^ n).map (Subring.subtype 𝒪[K]) := by
      simp [Q]
    rw [hpow, Polynomial.coeff_map, Subring.coe_subtype]
    exact (Valuation.mem_integer_iff (valuation K) _).mp ((Q₀ ^ n).coeff k).property
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  have hlog : PowerSeries.coeff n (PowerSeries.log K) = (-1 : K) ^ (n + 1) / (n : K) := by
    simp [PowerSeries.coeff_log, hn0]
  have hexp : absoluteRamificationIndex K p * padicValNat p n + M ≤ k := by
    have hCn := hC n
    rw [Nat.mul_assoc] at hCn
    omega
  rw [Polynomial.coeff_C_mul, mul_assoc, hlog, map_mul, map_div₀, map_pow,
    Valuation.map_neg, map_one, one_pow, one_div,
    valuation_natCast_eq_pow_mul_padicValNat p hπ hn0,
    ← mul_le_mul_iff_left₀ (pow_pos hγ0 (absoluteRamificationIndex K p * padicValNat p n))]
  calc (valuation K (π : K) ^ (absoluteRamificationIndex K p * padicValNat p n))⁻¹ *
        valuation K ((Q ^ n).coeff k * (π : K) ^ k) *
        valuation K (π : K) ^ (absoluteRamificationIndex K p * padicValNat p n)
      = valuation K ((Q ^ n).coeff k) * valuation K (π : K) ^ k := by
        rw [mul_right_comm, inv_mul_cancel₀ (pow_ne_zero _ hγ0.ne'), one_mul, map_mul, map_pow]
    _ ≤ 1 * valuation K (π : K) ^ (absoluteRamificationIndex K p * padicValNat p n + M) :=
        mul_le_mul' hcoeffQ (pow_le_pow_right_of_le_one hγ1.le hexp)
    _ = valuation K (π : K) ^ M *
        valuation K (π : K) ^ (absoluteRamificationIndex K p * padicValNat p n) := by
        rw [one_mul, pow_add, mul_comm]

private lemma tendsto_trunc_log_eval_sub_one (p : ℕ) [Fact p.Prime] [FinitePadicExtension K p]
    {u : Kˣ} (hu : u ∈ unitFiltration K 1) :
    let _ : CharZero K := FinitePadicExtension.charZero K p
    Tendsto (fun N : ℕ ↦ (PowerSeries.trunc N (PowerSeries.log K)).eval ((u : K) - 1))
      atTop (𝓝 (NormedSpace.log (u : K))) := by
  have := FinitePadicExtension.charZero K p
  refine (hasSum_log_of_mem_unitFiltration_one p hu).tendsto_sum_nat.congr fun N ↦ ?_
  simp only [Polynomial.eval, PowerSeries.eval₂_trunc_eq_sum_range, RingHom.id_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [hn]

/-- **Multiplicativity of the principal-unit logarithm on all of `U(K, 1)`.** For any finite
compatible extension `K` of `ℚ_[p]` and all `u, w ∈ unitFiltration K 1`,
`NormedSpace.log ((u : K) * w) = NormedSpace.log (u : K) + NormedSpace.log (w : K)`. -/
theorem log_mul_of_mem_unitFiltration_one (p : ℕ) [Fact p.Prime] [FinitePadicExtension K p]
    {u w : Kˣ} (hu : u ∈ unitFiltration K 1) (hw : w ∈ unitFiltration K 1) :
    NormedSpace.log ((u : K) * w) = NormedSpace.log (u : K) + NormedSpace.log (w : K) := by
  have := FinitePadicExtension.charZero K p
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  obtain ⟨x', hx'⟩ := exists_integer_mul_uniformizer_eq_sub_one hπ hu
  obtain ⟨y', hy'⟩ := exists_integer_mul_uniformizer_eq_sub_one hπ hw
  have hγ1 : valuation K (π : K) < 1 := Valuation.integer.v_irreducible_lt_one hπ
  let Qa₀ : 𝒪[K][X] := Polynomial.C x' * Polynomial.X
  let Qb₀ : 𝒪[K][X] := Polynomial.C y' * Polynomial.X
  let Qab₀ : 𝒪[K][X] :=
    Polynomial.C (x' + y') * Polynomial.X + Polynomial.C (x' * y') * Polynomial.X ^ 2
  let Qa : K[X] := Qa₀.map (Subring.subtype 𝒪[K])
  let Qb : K[X] := Qb₀.map (Subring.subtype 𝒪[K])
  let Qab : K[X] := Qab₀.map (Subring.subtype 𝒪[K])
  have hQa0 : Qa.coeff 0 = 0 := by simp [Qa, Qa₀]
  have hQb0 : Qb.coeff 0 = 0 := by simp [Qb, Qb₀]
  have hQab0 : Qab.coeff 0 = 0 := by simp [Qab, Qab₀]
  have hprod : (1 + (Qa : K⟦X⟧)) * (1 + (Qb : K⟦X⟧)) = 1 + (Qab : K⟦X⟧) := by
    simp only [Qa, Qb, Qab, Qa₀, Qb₀, Qab₀, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X, Polynomial.map_pow, Subring.coe_subtype,
      Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X,
      Polynomial.coe_pow, map_add, map_mul]
    ring
  have hQa_eval : Qa.eval (π : K) = (u : K) - 1 := by
    simp only [Qa, Qa₀, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Subring.coe_subtype, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [hx', mul_comm]
  have hQb_eval : Qb.eval (π : K) = (w : K) - 1 := by
    simp only [Qb, Qb₀, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Subring.coe_subtype, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [hy', mul_comm]
  have hQab_eval : Qab.eval (π : K) = (u : K) * w - 1 := by
    have hu' : (u : K) = 1 + (π : K) * (x' : K) := eq_add_of_sub_eq' hx'
    have hw' : (w : K) = 1 + (π : K) * (y' : K) := eq_add_of_sub_eq' hy'
    simp only [Qab, Qab₀, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, Polynomial.map_pow, Subring.coe_subtype, Subring.coe_add, Subring.coe_mul,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow]
    rw [hu', hw']
    ring
  let R : ℕ → K[X] := fun N ↦
    (PowerSeries.trunc N (PowerSeries.log K)).comp Qab -
      (PowerSeries.trunc N (PowerSeries.log K)).comp Qa -
      (PowerSeries.trunc N (PowerSeries.log K)).comp Qb
  have hR_zero : ∀ N k, k < N → (R N).coeff k = 0 := fun N k hk ↦ by
    simp only [R, Polynomial.coeff_sub,
      coeff_trunc_log_comp_eq_coeff_logOf N hQab0 hk,
      coeff_trunc_log_comp_eq_coeff_logOf N hQa0 hk,
      coeff_trunc_log_comp_eq_coeff_logOf N hQb0 hk, ← hprod,
      PowerSeries.logOf_mul (f := 1 + (Qa : K⟦X⟧)) (g := 1 + (Qb : K⟦X⟧))
        (by simp [Polynomial.constantCoeff_coe, hQa0])
        (by simp [Polynomial.constantCoeff_coe, hQb0]),
      map_add]
    ring
  obtain ⟨C, hC⟩ := exists_mul_padicValNat_le_add p (2 * absoluteRamificationIndex K p)
  have hlim0 : Tendsto (fun N ↦ (R N).eval (π : K)) atTop (𝓝 0) := by
    refine (IsValuativeTopology.hasBasis_nhds_zero' K).tendsto_right_iff.mpr fun δ hδ ↦ ?_
    obtain ⟨M, hM⟩ := exists_pow_lt₀ hγ1 (Units.mk0 δ hδ)
    refine eventually_atTop.mpr ⟨C + 2 * M, fun N hN ↦ ?_⟩
    refine lt_of_le_of_lt ?_ hM
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    refine (valuation K).map_sum_le fun k _ ↦ ?_
    rcases lt_or_ge k N with hkN | hkN
    · simp [hR_zero N k hkN]
    · simp only [R, Polynomial.coeff_sub, sub_mul]
      refine (valuation K).map_sub_le ((valuation K).map_sub_le ?_ ?_) ?_
      · exact valuation_trunc_log_comp_coeff_mul_pow_le p hπ hC hN hkN Qab₀
      · exact valuation_trunc_log_comp_coeff_mul_pow_le p hπ hC hN hkN Qa₀
      · exact valuation_trunc_log_comp_coeff_mul_pow_le p hπ hC hN hkN Qb₀
  have hlim_log : Tendsto (fun N ↦ (R N).eval (π : K)) atTop
      (𝓝 (NormedSpace.log ((u : K) * w) - NormedSpace.log (u : K) - NormedSpace.log (w : K))) := by
    have h1 := tendsto_trunc_log_eval_sub_one p (mul_mem hu hw)
    have h2 := tendsto_trunc_log_eval_sub_one p hu
    have h3 := tendsto_trunc_log_eval_sub_one p hw
    refine ((h1.sub h2).sub h3).congr fun N ↦ ?_
    simp [R, Polynomial.eval_sub, Polynomial.eval_comp, hQa_eval, hQb_eval, hQab_eval]
  have heq := tendsto_nhds_unique hlim_log hlim0
  linear_combination heq

/-- Natural-number powers pull out of `NormedSpace.log` on `unitFiltration K 1`. -/
theorem log_pow_of_mem_unitFiltration_one (p : ℕ) [Fact p.Prime] [FinitePadicExtension K p]
    {u : Kˣ} (hu : u ∈ unitFiltration K 1) (n : ℕ) :
    NormedSpace.log ((u : K) ^ n) = (n : K) * NormedSpace.log (u : K) := by
  induction n with
  | zero => simp [NormedSpace.log_one]
  | succ n ih =>
    rw [pow_succ, ← Units.val_pow_eq_pow_val,
      log_mul_of_mem_unitFiltration_one p (pow_mem hu n) hu, Units.val_pow_eq_pow_val, ih]
    push_cast
    ring

/-- Inversion negates `NormedSpace.log` on `unitFiltration K 1`. -/
theorem log_inv_of_mem_unitFiltration_one (p : ℕ) [Fact p.Prime] [FinitePadicExtension K p]
    {u : Kˣ} (hu : u ∈ unitFiltration K 1) :
    NormedSpace.log ((u : K)⁻¹) = -NormedSpace.log (u : K) := by
  have h := log_mul_of_mem_unitFiltration_one p (inv_mem hu) hu
  rw [Units.val_inv_eq_inv_val, inv_mul_cancel₀ u.ne_zero, NormedSpace.log_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- Integer powers pull out of `NormedSpace.log` on `unitFiltration K 1`. -/
theorem log_zpow_of_mem_unitFiltration_one (p : ℕ) [Fact p.Prime] [FinitePadicExtension K p]
    {u : Kˣ} (hu : u ∈ unitFiltration K 1) (n : ℤ) :
    NormedSpace.log ((u : K) ^ n) = (n : K) * NormedSpace.log (u : K) := by
  cases n with
  | ofNat n => simpa using log_pow_of_mem_unitFiltration_one p hu n
  | negSucc n =>
    rw [zpow_negSucc, ← Units.val_pow_eq_pow_val,
      log_inv_of_mem_unitFiltration_one p (pow_mem hu _), Units.val_pow_eq_pow_val,
      log_pow_of_mem_unitFiltration_one p hu]
    push_cast
    ring

/-- Division subtracts logarithms on `unitFiltration K 1`. -/
theorem log_div_of_mem_unitFiltration_one (p : ℕ) [Fact p.Prime] [FinitePadicExtension K p]
    {u w : Kˣ} (hu : u ∈ unitFiltration K 1) (hw : w ∈ unitFiltration K 1) :
    NormedSpace.log ((u : K) / w) = NormedSpace.log (u : K) - NormedSpace.log (w : K) := by
  rw [div_eq_mul_inv, ← Units.val_inv_eq_inv_val,
    log_mul_of_mem_unitFiltration_one p hu (inv_mem hw), Units.val_inv_eq_inv_val,
    log_inv_of_mem_unitFiltration_one p hw, sub_eq_add_neg]

end Homomorphism

/-! ### 2. Torsion kernel characterization -/

section TorsionKernel

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Every `p`-power root of unity in a nonarchimedean local field whose residue field has prime
characteristic `p` is a principal unit: `pPowerRootsOfUnity p K ≤ unitFiltration K 1`. -/
theorem pPowerRootsOfUnity_le_unitFiltration_one {p : ℕ} [Fact p.Prime] [CharP 𝓀[K] p] :
    pPowerRootsOfUnity p K ≤ unitFiltration K 1 := by
  intro x hx
  have hx0 : x ∈ unitFiltration K 0 :=
    pPowerRootsOfUnity_le_unitFiltration_zero (Fact.out : p.Prime).ne_zero hx
  obtain ⟨u, _, hux⟩ := mem_unitFiltration_iff_exists.mp hx0
  have hu_eq : Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) u = x := Units.ext hux
  obtain ⟨n, hn⟩ := (mem_pPowerRootsOfUnity_iff p K x).mp hx
  have hun : u ^ (p ^ n) = 1 := Units.map_injective Subtype.coe_injective (by
    rw [map_pow, hu_eq, hn, map_one])
  have hres_mem : Units.map (residue 𝒪[K] : 𝒪[K] →* 𝓀[K]) u ∈ pPowerRootsOfUnity p 𝓀[K] :=
    (mem_pPowerRootsOfUnity_iff p 𝓀[K] _).mpr ⟨n, by rw [← map_pow, hun, map_one]⟩
  have hexp : ExpChar 𝓀[K] p := .prime Fact.out
  rw [pPowerRootsOfUnity_eq_bot p 𝓀[K], Subgroup.mem_bot] at hres_mem
  have hres1 : residue 𝒪[K] (u : 𝒪[K]) = 1 := by
    simpa [Units.ext_iff] using hres_mem
  rw [← hu_eq]
  exact (mem_unitFiltration_one_iff_residue_eq_one u).mpr hres1

/-- Every `p`-power root of unity has zero logarithm. -/
theorem log_eq_zero_of_mem_pPowerRootsOfUnity {p : ℕ} [Fact p.Prime] [FinitePadicExtension K p]
    {u : Kˣ} (hu : u ∈ pPowerRootsOfUnity p K) :
    NormedSpace.log (u : K) = 0 := by
  have := FinitePadicExtension.charZero K p
  let _ : CharP 𝓀[K] p := charP_residueField K p
  have hu1 : u ∈ unitFiltration K 1 := pPowerRootsOfUnity_le_unitFiltration_one hu
  obtain ⟨n, hn⟩ := (mem_pPowerRootsOfUnity_iff p K u).mp hu
  have hpow : (p ^ n : K) * NormedSpace.log (u : K) = 0 := by
    have h := log_pow_of_mem_unitFiltration_one p hu1 (p ^ n)
    rw [← Units.val_pow_eq_pow_val, hn, Units.val_one, NormedSpace.log_one] at h
    simpa using h.symm
  exact (mul_eq_zero.mp hpow).resolve_left
    (pow_ne_zero n (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))

/-- A principal unit `u ∈ unitFiltration K 1` has zero logarithm if and only if it is a `p`-power
root of unity. -/
theorem log_eq_zero_iff_mem_pPowerRootsOfUnity {p : ℕ} [Fact p.Prime] [FinitePadicExtension K p]
    {u : Kˣ} (hu : u ∈ unitFiltration K 1) :
    NormedSpace.log (u : K) = 0 ↔ u ∈ pPowerRootsOfUnity p K := by
  refine ⟨fun hlog ↦ ?_, log_eq_zero_of_mem_pPowerRootsOfUnity⟩
  have := FinitePadicExtension.charZero K p
  let _ : CharP 𝓀[K] p := charP_residueField K p
  let _ := Fintype.ofFinite 𝓀[K]
  obtain ⟨d, -, hcard⟩ := FiniteField.card 𝓀[K] p
  set e := absoluteRamificationIndex K p
  have hi : e < (p - 1) * (e + 1) :=
    absoluteRamificationIndex_lt_sub_one_mul_of_lt (Nat.lt_succ_self e)
  have hrel : (unitFiltration K (e + 1)).relIndex (unitFiltration K 1) = p ^ ((d : ℕ) * e) := by
    simpa [Nat.add_comm 1 e, Nat.card_eq_fintype_card, hcard, pow_mul] using
      relIndex_unitFiltration_add_succ_succ (K := K) 0 e
  have hpow_mem : u ^ (p ^ ((d : ℕ) * e)) ∈ unitFiltration K (e + 1) := by
    rw [← hrel]
    exact Subgroup.pow_relIndex_mem _ hu
  have hpow_log : NormedSpace.log ((u ^ (p ^ ((d : ℕ) * e)) : Kˣ) : K) =
      NormedSpace.log ((1 : Kˣ) : K) := by
    rw [Units.val_pow_eq_pow_val, log_pow_of_mem_unitFiltration_one p hu, hlog, mul_zero,
      Units.val_one, NormedSpace.log_one]
  have h1 : (⟨u ^ (p ^ ((d : ℕ) * e)), hpow_mem⟩ : unitFiltration K (e + 1)) = 1 :=
    log_unitFiltration_injective hi hpow_log
  exact (mem_pPowerRootsOfUnity_iff p K u).mpr ⟨(d : ℕ) * e, congrArg Subtype.val h1⟩

/-- Two principal units have the same logarithm if and only if their ratio is a `p`-power root of
unity. -/
theorem log_eq_log_iff_mul_inv_mem_pPowerRootsOfUnity {p : ℕ} [Fact p.Prime]
    [FinitePadicExtension K p] {u w : Kˣ} (hu : u ∈ unitFiltration K 1)
    (hw : w ∈ unitFiltration K 1) :
    NormedSpace.log (u : K) = NormedSpace.log (w : K) ↔ u * w⁻¹ ∈ pPowerRootsOfUnity p K := by
  rw [← log_eq_zero_iff_mem_pPowerRootsOfUnity (mul_mem hu (inv_mem hw)),
    Units.val_mul, Units.val_inv_eq_inv_val, ← div_eq_mul_inv,
    log_div_of_mem_unitFiltration_one p hu hw, sub_eq_zero]

end TorsionKernel

/-! ### 3. Maximal-ideal containment under `e ≤ p - 1` -/

section MaximalIdeal

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

private lemma sub_one_mul_padicValNat_lt_self {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    (p - 1) * padicValNat p n < n := by
  rcases eq_or_ne (padicValNat p n) 0 with hk0 | hk0
  · rw [hk0, mul_zero]
    omega
  have hk_pos : 1 ≤ padicValNat p n := Nat.one_le_iff_ne_zero.mpr hk0
  have hdvd : p ^ padicValNat p n ≤ n :=
    Nat.le_of_dvd hn (by simpa only [Nat.padicValNat_def] using pow_multiplicity_dvd p n)
  suffices h : ∀ k : ℕ, 1 ≤ k → (p - 1) * k < p ^ k from
    (h (padicValNat p n) hk_pos).trans_le hdvd
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk'
    · have := hp.one_lt
      simp only [zero_add, mul_one, pow_one]
      omega
    · have ih' := ih (Nat.one_le_iff_ne_zero.mpr hk')
      have hp2 : 2 ≤ p := hp.two_le
      have hpk : p ≤ p ^ k := le_self_pow₀ hp.one_lt.le hk'
      calc (p - 1) * (k + 1) = (p - 1) * k + (p - 1) := by ring
        _ < p ^ k + p := by omega
        _ ≤ p ^ k + p ^ k := Nat.add_le_add_left hpk _
        _ = 2 * p ^ k := by ring
        _ ≤ p * p ^ k := Nat.mul_le_mul_right _ hp2
        _ = p ^ (k + 1) := (pow_succ' p k).symm

/-- When `absoluteRamificationIndex K p ≤ p - 1`, the logarithm of every principal unit
`u ∈ unitFiltration K 1` has valuation strictly less than `1`. -/
theorem valuation_log_lt_one_of_mem_unitFiltration_one_of_le {p : ℕ} [Fact p.Prime]
    [FinitePadicExtension K p] (he : absoluteRamificationIndex K p ≤ p - 1)
    {u : Kˣ} (hu : u ∈ unitFiltration K 1) :
    valuation K (NormedSpace.log (u : K)) < 1 := by
  have := FinitePadicExtension.charZero K p
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have hγ1 : valuation K (π : K) < 1 := Valuation.integer.v_irreducible_lt_one hπ
  have hγ0 : 0 < valuation K (π : K) := Valuation.integer.v_irreducible_pos hπ
  have huγ : valuation K ((u : K) - 1) ≤ valuation K (π : K) := by
    simpa using (mem_unitFiltration_iff_valuation_sub_one_le one_ne_zero hπ).mp hu
  refine valuation_lt_of_hasSum (hasSum_log_of_mem_unitFiltration_one p hu) 1 fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  have hlt : absoluteRamificationIndex K p * padicValNat p n < n :=
    (Nat.mul_le_mul_right _ he).trans_lt (sub_one_mul_padicValNat_lt_self Fact.out hn1)
  have hterm : valuation K ((-1 : K) ^ (n + 1) / (n : K) * ((u : K) - 1) ^ n) *
      valuation K (π : K) ^ (absoluteRamificationIndex K p * padicValNat p n) =
      valuation K (((u : K) - 1) ^ n) := by
    have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    have hcancel : (-1 : K) ^ (n + 1) / (n : K) * ((u : K) - 1) ^ n * (n : K) =
        (-1 : K) ^ (n + 1) * ((u : K) - 1) ^ n := by field_simp
    rw [← natCastValuation_eq_absoluteRamificationIndex_mul_padicValNat K p n hn0,
      ← valuation_natCast_eq_pow hπ, ← map_mul, hcancel]
    simp
  rw [Units.val_one, ← mul_lt_mul_iff_left₀
    (pow_pos hγ0 (absoluteRamificationIndex K p * padicValNat p n)), hterm, one_mul, map_pow]
  exact (pow_le_pow_left₀ zero_le huγ n).trans_lt (pow_lt_pow_right_of_lt_one₀ hγ0 hγ1 hlt)

/-- When `absoluteRamificationIndex K p ≤ p - 1`, the logarithm of every principal unit
`u ∈ unitFiltration K 1` lies in the maximal ideal `𝓂[K]`. -/
theorem exists_mem_maximalIdeal_eq_log_of_absoluteRamificationIndex_le {p : ℕ} [Fact p.Prime]
    [FinitePadicExtension K p] (he : absoluteRamificationIndex K p ≤ p - 1)
    {u : Kˣ} (hu : u ∈ unitFiltration K 1) :
    ∃ z ∈ 𝓂[K], (z : K) = NormedSpace.log (u : K) := by
  have hv := valuation_log_lt_one_of_mem_unitFiltration_one_of_le he hu
  have hint : NormedSpace.log (u : K) ∈ 𝒪[K] := (Valuation.mem_integer_iff _ _).mpr hv.le
  refine ⟨⟨NormedSpace.log (u : K), hint⟩, ?_, rfl⟩
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    Valuation.Integer.not_isUnit_iff_valuation_lt_one]
  exact hv

end MaximalIdeal

/-! ### 4. Bundled homomorphisms and `ℤ_[p]`-linearity -/

section BundledMaps

/-- Every step `unitFiltration K i` of the unit filtration of a nonarchimedean local field is a
compact topological group. -/
instance compactSpace_unitFiltration (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (i : ℕ) : CompactSpace (unitFiltration K i) :=
  isCompact_iff_compactSpace.mp (isCompact_unitFiltration i)

/-- The unit group `Kˣ` of a nonarchimedean local field is totally disconnected. -/
instance totallyDisconnectedSpace_units (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] : TotallyDisconnectedSpace Kˣ :=
  Units.isEmbedding_val₀.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (p : ℕ) [Fact p.Prime] [FinitePadicExtension K p]

/-- The canonical `ℤ_[p]`-module structure on a finite compatible extension `K` of `ℚ_[p]`,
defined by scalar restriction along `ℤ_[p] →+* ℚ_[p] →+* K`. Kept as a named `def` rather than
an instance so `K = ℚ_[p]` incurs no module-instance diamond. -/
@[instance_reducible]
noncomputable def localFieldPadicIntModule : Module ℤ_[p] K :=
  Module.compHom K ((algebraMap ℚ_[p] K).comp PadicInt.Coe.ringHom)

/-- Scalar multiplication by `c : ℤ_[p]` on `K` under `localFieldPadicIntModule K p` is
multiplication by `algebraMap ℚ_[p] K (c : ℚ_[p])`. -/
theorem padicInt_smul_localField (c : ℤ_[p]) (x : K) :
    let _ : Module ℤ_[p] K := localFieldPadicIntModule K p
    c • x = algebraMap ℚ_[p] K (c : ℚ_[p]) * x :=
  rfl

/-- The `ℤ_[p]`-module action `localFieldPadicIntModule K p` on `K` is jointly continuous. -/
theorem continuousSMul_localFieldPadicInt :
    let _ : Module ℤ_[p] K := localFieldPadicIntModule K p
    ContinuousSMul ℤ_[p] K := by
  let _ : Module ℤ_[p] K := localFieldPadicIntModule K p
  have _ : Nontrivial ℚ_[p] := DivisionRing.toNontrivial
  have _ : Algebra.IsAlgebraic ℚ_[p] K := Algebra.IsAlgebraic.of_finite ℚ_[p] K
  refine ⟨?_⟩
  change Continuous fun z : ℤ_[p] × K ↦ algebraMap ℚ_[p] K (z.1 : ℚ_[p]) * z.2
  exact ((continuous_algebraMap_of_valuativeExtension ℚ_[p] K).comp
    (continuous_subtypeVal.comp continuous_fst)).mul continuous_snd

/-- The principal-unit logarithm as an additive group homomorphism
`Additive (unitFiltration K 1) →+ K`. -/
noncomputable def unitFiltrationOneLogHom : Additive (unitFiltration K 1) →+ K where
  toFun u := NormedSpace.log ((u.toMul : Kˣ) : K)
  map_zero' := by simp [NormedSpace.log_one]
  map_add' u w := log_mul_of_mem_unitFiltration_one p u.toMul.property w.toMul.property

/-- Application formula for `unitFiltrationOneLogHom`. -/
@[simp, grind =]
theorem unitFiltrationOneLogHom_apply (u : Additive (unitFiltration K 1)) :
    unitFiltrationOneLogHom K p u = NormedSpace.log ((u.toMul : Kˣ) : K) :=
  rfl

/-- Continuity of `unitFiltrationOneLogHom K p`. -/
@[fun_prop]
theorem continuous_unitFiltrationOneLogHom : Continuous (unitFiltrationOneLogHom K p) :=
  (continuous_log_unitFiltration p (le_refl 1)).comp continuous_toMul

/-- The kernel of `unitFiltrationOneLogHom K p` is the subgroup of `p`-power roots of unity in
`unitFiltration K 1`. -/
theorem ker_unitFiltrationOneLogHom :
    (unitFiltrationOneLogHom K p).ker =
      Subgroup.toAddSubgroup ((pPowerRootsOfUnity p K).subgroupOf (unitFiltration K 1)) := by
  ext u
  rw [AddMonoidHom.mem_ker, unitFiltrationOneLogHom_apply,
    log_eq_zero_iff_mem_pPowerRootsOfUnity (p := p) u.toMul.property]
  rfl

/-- The principal-unit group `unitFiltration K 1` of a finite compatible extension `K` of `ℚ_[p]`
is a pro-`p` group. -/
theorem isProP_unitFiltration_one : IsProP p (unitFiltration K 1) :=
  let _ : CharP 𝓀[K] p := charP_residueField K p
  unitFiltration_one_isProP p (ringChar.eq 𝓀[K] p)

/-- The principal-unit logarithm as a `ℤ_[p]`-linear map
`Additive (unitFiltration K 1) →ₗ[ℤ_[p]] K` for the canonical pro-`p` module structure on
`unitFiltration K 1` and `localFieldPadicIntModule K p` on `K`. -/
noncomputable def unitFiltrationOneLogLinearMap :
    let _ : Module ℤ_[p] (Additive (unitFiltration K 1)) := (isProP_unitFiltration_one K p).module
    let _ : Module ℤ_[p] K := localFieldPadicIntModule K p
    Additive (unitFiltration K 1) →ₗ[ℤ_[p]] K :=
  let _ : Module ℤ_[p] (Additive (unitFiltration K 1)) := (isProP_unitFiltration_one K p).module
  let _ : Module ℤ_[p] K := localFieldPadicIntModule K p
  have _ : ContinuousSMul ℤ_[p] (Additive (unitFiltration K 1)) :=
    (isProP_unitFiltration_one K p).continuousSMul_module
  have _ : ContinuousSMul ℤ_[p] K := continuousSMul_localFieldPadicInt K p
  { toFun := unitFiltrationOneLogHom K p
    map_add' := map_add (unitFiltrationOneLogHom K p)
    map_smul' := fun c u ↦ TauCeti.map_padicInt_smul (unitFiltrationOneLogHom K p)
      (continuous_unitFiltrationOneLogHom K p) c u }

/-- Application formula for `unitFiltrationOneLogLinearMap`. -/
@[simp]
theorem unitFiltrationOneLogLinearMap_apply (u : Additive (unitFiltration K 1)) :
    let _ : Module ℤ_[p] (Additive (unitFiltration K 1)) := (isProP_unitFiltration_one K p).module
    let _ : Module ℤ_[p] K := localFieldPadicIntModule K p
    unitFiltrationOneLogLinearMap K p u = NormedSpace.log ((u.toMul : Kˣ) : K) :=
  rfl

/-- The image of `unitFiltrationOneLogHom K p` in `K` is compact. -/
theorem isCompact_range_unitFiltrationOneLogHom :
    IsCompact ((unitFiltrationOneLogHom K p).range : Set K) := by
  rw [AddMonoidHom.coe_range]
  exact isCompact_range (continuous_unitFiltrationOneLogHom K p)

/-- The image of `unitFiltrationOneLogHom K p` in `K` is closed. -/
theorem isClosed_range_unitFiltrationOneLogHom :
    IsClosed ((unitFiltrationOneLogHom K p).range : Set K) :=
  (isCompact_range_unitFiltrationOneLogHom K p).isClosed

/-- When `absoluteRamificationIndex K p ≤ p - 1`, the principal-unit logarithm restricts to a
`ℤ_[p]`-linear map `Additive (unitFiltration K 1) →ₗ[ℤ_[p]] (𝓂[K] : Ideal 𝒪[K])` with respect to
`integerIdealPadicIntModule K p 𝓂[K]`. -/
noncomputable def unitFiltrationOneLogMaximalIdealMap
    (he : absoluteRamificationIndex K p ≤ p - 1) :
    let _ : Module ℤ_[p] (Additive (unitFiltration K 1)) := (isProP_unitFiltration_one K p).module
    let _ : Module ℤ_[p] (𝓂[K] : Ideal 𝒪[K]) := integerIdealPadicIntModule K p 𝓂[K]
    Additive (unitFiltration K 1) →ₗ[ℤ_[p]] (𝓂[K] : Ideal 𝒪[K]) := by
  let _ : Module ℤ_[p] (Additive (unitFiltration K 1)) := (isProP_unitFiltration_one K p).module
  let _ : Module ℤ_[p] (𝓂[K] : Ideal 𝒪[K]) := integerIdealPadicIntModule K p 𝓂[K]
  let _ : Module ℤ_[p] K := localFieldPadicIntModule K p
  refine {
    toFun := fun u ↦ ⟨⟨NormedSpace.log ((u.toMul : Kˣ) : K),
      (Valuation.mem_integer_iff _ _).mpr
        (valuation_log_lt_one_of_mem_unitFiltration_one_of_le he u.toMul.property).le⟩, ?_⟩
    map_add' := fun u w ↦ Subtype.ext (Subtype.ext
      (log_mul_of_mem_unitFiltration_one p u.toMul.property w.toMul.property))
    map_smul' := fun c u ↦ Subtype.ext (Subtype.ext ?_) }
  · rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      Valuation.Integer.not_isUnit_iff_valuation_lt_one]
    exact valuation_log_lt_one_of_mem_unitFiltration_one_of_le he u.toMul.property
  · have hlin := (unitFiltrationOneLogLinearMap K p).map_smul c u
    rw [unitFiltrationOneLogLinearMap_apply, unitFiltrationOneLogLinearMap_apply,
      padicInt_smul_localField] at hlin
    rw [RingHom.id_apply, coe_padicInt_smul_integerIdeal]
    exact hlin

/-- Ambient-field coercion formula for `unitFiltrationOneLogMaximalIdealMap`. -/
@[simp]
theorem coe_unitFiltrationOneLogMaximalIdealMap_apply
    (he : absoluteRamificationIndex K p ≤ p - 1) (u : Additive (unitFiltration K 1)) :
    let _ : Module ℤ_[p] (Additive (unitFiltration K 1)) := (isProP_unitFiltration_one K p).module
    let _ : Module ℤ_[p] (𝓂[K] : Ideal 𝒪[K]) := integerIdealPadicIntModule K p 𝓂[K]
    (((unitFiltrationOneLogMaximalIdealMap K p he u : (𝓂[K] : Ideal 𝒪[K])) : 𝒪[K]) : K) =
      NormedSpace.log ((u.toMul : Kˣ) : K) :=
  rfl

/-- When `absoluteRamificationIndex K p ≤ p - 1`, the image of `unitFiltrationOneLogMaximalIdealMap`
has finite index in `(𝓂[K] : Ideal 𝒪[K])`. -/
theorem finiteIndex_range_unitFiltrationOneLogMaximalIdealMap
    (he : absoluteRamificationIndex K p ≤ p - 1) :
    let _ : Module ℤ_[p] (Additive (unitFiltration K 1)) := (isProP_unitFiltration_one K p).module
    let _ : Module ℤ_[p] (𝓂[K] : Ideal 𝒪[K]) := integerIdealPadicIntModule K p 𝓂[K]
    ((unitFiltrationOneLogMaximalIdealMap K p he).toAddMonoidHom).range.FiniteIndex := by
  let _ : Module ℤ_[p] (Additive (unitFiltration K 1)) := (isProP_unitFiltration_one K p).module
  let _ : Module ℤ_[p] (𝓂[K] : Ideal 𝒪[K]) := integerIdealPadicIntModule K p 𝓂[K]
  set i := absoluteRamificationIndex K p + 1
  have hi : absoluteRamificationIndex K p < (p - 1) * i :=
    absoluteRamificationIndex_lt_sub_one_mul_of_lt (Nat.lt_succ_self _)
  have hfin : Finite (𝒪[K] ⧸ (𝓂[K] ^ i : Ideal 𝒪[K]).toAddSubgroup) :=
    Ring.HasFiniteQuotients.finiteQuotient (pow_ne_zero i (IsDiscreteValuationRing.not_a_field _))
  have _ : (𝓂[K] ^ i : Ideal 𝒪[K]).toAddSubgroup.FiniteIndex :=
    AddSubgroup.finiteIndex_of_finite_quotient
  let H : AddSubgroup (𝓂[K] : Ideal 𝒪[K]) :=
    (𝓂[K] ^ i : Ideal 𝒪[K]).toAddSubgroup.comap (𝓂[K] : Ideal 𝒪[K]).subtype.toAddMonoidHom
  refine AddSubgroup.finiteIndex_of_le (H := H) fun x hx ↦ ?_
  have hx' : (x : 𝒪[K]) ∈ 𝓂[K] ^ i := hx
  obtain ⟨u, hu, hux⟩ := exists_mem_unitFiltration_eq_exp hi ⟨(x : 𝒪[K]), hx'⟩
  have hlog : NormedSpace.log (u : K) = ((x : 𝒪[K]) : K) := by
    rw [hux, log_exp_of_mem_maximalIdeal_pow hi ⟨(x : 𝒪[K]), hx'⟩]
  have hu1 : u ∈ unitFiltration K 1 := unitFiltration_antitone (by omega : 1 ≤ i) hu
  refine ⟨Additive.ofMul ⟨u, hu1⟩, Subtype.ext (Subtype.ext ?_)⟩
  change (((unitFiltrationOneLogMaximalIdealMap K p he (Additive.ofMul ⟨u, hu1⟩) :
    (𝓂[K] : Ideal 𝒪[K])) : 𝒪[K]) : K) = ((x : 𝒪[K]) : K)
  simp [hlog]

end BundledMaps

/-! ### 5. Concrete `[Nontrivial]` witnesses over `ℚ_[3]` and `ℚ_[2]` -/

section Witnesses

/-- **Witness 1 (triadic unramified principal logarithm).** On `ℚ_[3]`, `e = 1 ≤ 3 - 1`,
`Additive (unitFiltration ℚ_[3] 1)` and `(𝓂[ℚ_[3]] : Ideal 𝒪[ℚ_[3]])` are nontrivial, the
`3`-power roots of unity `pPowerRootsOfUnity 3 ℚ_[3]` are trivial, and
`unitFiltrationOneLogMaximalIdealMap ℚ_[3] 3` is a bijective `ℤ_[3]`-linear isomorphism with
kernel `⊥` and range `⊤`. -/
theorem triadic_unitFiltrationOneLogMaximalIdealMap_bijective :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let _ : FinitePadicExtension ℚ_[3] 3 := FinitePadicExtension.ofInstances ℚ_[3] 3
    let _ : Module ℤ_[3] (Additive (unitFiltration ℚ_[3] 1)) :=
      (isProP_unitFiltration_one ℚ_[3] 3).module
    let _ : Module ℤ_[3] (𝓂[ℚ_[3]] : Ideal 𝒪[ℚ_[3]]) :=
      integerIdealPadicIntModule ℚ_[3] 3 𝓂[ℚ_[3]]
    ∃ he : absoluteRamificationIndex ℚ_[3] 3 ≤ 3 - 1,
      Nontrivial (Additive (unitFiltration ℚ_[3] 1)) ∧
        Nontrivial (𝓂[ℚ_[3]] : Ideal 𝒪[ℚ_[3]]) ∧
        pPowerRootsOfUnity 3 ℚ_[3] = ⊥ ∧
        (unitFiltrationOneLogHom ℚ_[3] 3).ker = ⊥ ∧
        LinearMap.ker (unitFiltrationOneLogMaximalIdealMap ℚ_[3] 3 he) = ⊥ ∧
        ((unitFiltrationOneLogMaximalIdealMap ℚ_[3] 3 he).toAddMonoidHom).range = ⊤ ∧
        Function.Bijective (unitFiltrationOneLogMaximalIdealMap ℚ_[3] 3 he) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let _ : FinitePadicExtension ℚ_[3] 3 := FinitePadicExtension.ofInstances ℚ_[3] 3
  let _ : Module ℤ_[3] (Additive (unitFiltration ℚ_[3] 1)) :=
    (isProP_unitFiltration_one ℚ_[3] 3).module
  let _ : Module ℤ_[3] (𝓂[ℚ_[3]] : Ideal 𝒪[ℚ_[3]]) :=
    integerIdealPadicIntModule ℚ_[3] 3 𝓂[ℚ_[3]]
  have he : absoluteRamificationIndex ℚ_[3] 3 ≤ 3 - 1 := by
    rw [absoluteRamificationIndex_padic]
    norm_num
  have hi : absoluteRamificationIndex ℚ_[3] 3 < (3 - 1) * 1 := by
    rw [absoluteRamificationIndex_padic]
    norm_num
  have hntU : Nontrivial (Additive (unitFiltration ℚ_[3] 1)) := by
    have hlt : unitFiltration ℚ_[3] 2 < unitFiltration ℚ_[3] 1 :=
      unitFiltration_succ_lt one_ne_zero
    obtain ⟨u, hu1, hu2⟩ := exists_mem_notMem_of_lt hlt
    have hu_ne : (⟨u, hu1⟩ : unitFiltration ℚ_[3] 1) ≠ 1 := by
      intro h1
      have hmem : u ∈ unitFiltration ℚ_[3] 2 := by
        have h1' : u = 1 := Subtype.ext_iff.mp h1
        rw [h1']
        exact (unitFiltration ℚ_[3] 2).one_mem
      exact hu2 hmem
    exact ⟨⟨Additive.ofMul ⟨u, hu1⟩, 0, by simp [hu_ne]⟩⟩
  have hntM : Nontrivial (𝓂[ℚ_[3]] : Ideal 𝒪[ℚ_[3]]) := by
    refine ⟨⟨⟨(3 : 𝒪[ℚ_[3]]), residuePrime_mem_maximalIdeal ℚ_[3] 3⟩, 0, ?_⟩⟩
    intro h
    have h3 : (3 : ℚ_[3]) = 0 := by
      simpa using congrArg (fun z : (𝓂[ℚ_[3]] : Ideal 𝒪[ℚ_[3]]) ↦ ((z : 𝒪[ℚ_[3]]) : ℚ_[3])) h
    norm_num at h3
  have hdisj : Disjoint (pPowerRootsOfUnity 3 ℚ_[3]) (unitFiltration ℚ_[3] 1) :=
    disjoint_pPowerRootsOfUnity_unitFiltration (p := 3) (K := ℚ_[3]) (by norm_num) (by
      rw [Padic.natCastValuation_self]
      norm_num)
  have hroots : pPowerRootsOfUnity 3 ℚ_[3] = ⊥ := by
    let _ : CharP 𝓀[ℚ_[3]] 3 := charP_residueField ℚ_[3] 3
    exact eq_bot_iff.mpr fun x hx ↦
      Subgroup.disjoint_def.mp hdisj hx (pPowerRootsOfUnity_le_unitFiltration_one hx)
  have hkerHom : (unitFiltrationOneLogHom ℚ_[3] 3).ker = ⊥ := by
    rw [ker_unitFiltrationOneLogHom, hroots]
    ext u
    simp
  have hkerLin : LinearMap.ker (unitFiltrationOneLogMaximalIdealMap ℚ_[3] 3 he) = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro u w huw
    have h := congrArg (fun z : (𝓂[ℚ_[3]] : Ideal 𝒪[ℚ_[3]]) ↦ ((z : 𝒪[ℚ_[3]]) : ℚ_[3])) huw
    rw [coe_unitFiltrationOneLogMaximalIdealMap_apply,
      coe_unitFiltrationOneLogMaximalIdealMap_apply] at h
    have huw' : u - w ∈ (unitFiltrationOneLogHom ℚ_[3] 3).ker := by
      rw [AddMonoidHom.mem_ker, map_sub, unitFiltrationOneLogHom_apply,
        unitFiltrationOneLogHom_apply, h, sub_self]
    rw [hkerHom, AddSubgroup.mem_bot, sub_eq_zero] at huw'
    exact huw'
  have hsurj : Function.Surjective (unitFiltrationOneLogMaximalIdealMap ℚ_[3] 3 he) := by
    intro z
    have hz1 : (z : 𝒪[ℚ_[3]]) ∈ 𝓂[ℚ_[3]] ^ 1 := by simp [pow_one]
    obtain ⟨u, hu, hux⟩ := exists_mem_unitFiltration_eq_exp hi ⟨(z : 𝒪[ℚ_[3]]), hz1⟩
    refine ⟨Additive.ofMul ⟨u, hu⟩, Subtype.ext (Subtype.ext ?_)⟩
    change NormedSpace.log (u : ℚ_[3]) = ((z : 𝒪[ℚ_[3]]) : ℚ_[3])
    rw [hux, log_exp_of_mem_maximalIdeal_pow hi ⟨(z : 𝒪[ℚ_[3]]), hz1⟩]
  have hrange : ((unitFiltrationOneLogMaximalIdealMap ℚ_[3] 3 he).toAddMonoidHom).range = ⊤ :=
    AddMonoidHom.range_eq_top.mpr hsurj
  exact ⟨he, hntU, hntM, hroots, hkerHom, hkerLin, hrange,
    ⟨LinearMap.ker_eq_bot.mp hkerLin, hsurj⟩⟩

private lemma dyadic_neg_one_mem_unitFiltration_one :
    (-1 : ℚ_[2]ˣ) ∈ unitFiltration ℚ_[2] 1 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : FinitePadicExtension ℚ_[2] 2 := FinitePadicExtension.ofInstances ℚ_[2] 2
  let _ : CharP 𝓀[ℚ_[2]] 2 := charP_residueField ℚ_[2] 2
  exact pPowerRootsOfUnity_le_unitFiltration_one
    ((mem_pPowerRootsOfUnity_iff 2 ℚ_[2] (-1)).mpr ⟨1, by norm_num⟩)

private lemma dyadic_mem_unitFiltration_two_or_neg_mul {u : ℚ_[2]ˣ}
    (hu : u ∈ unitFiltration ℚ_[2] 1) :
    u ∈ unitFiltration ℚ_[2] 2 ∨ (-1 : ℚ_[2]ˣ) * u ∈ unitFiltration ℚ_[2] 2 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  classical
  have hneg := dyadic_neg_one_mem_unitFiltration_one
  have hneg_not_mem2 : (-1 : ℚ_[2]ˣ) ∉ unitFiltration ℚ_[2] 2 := by
    rw [mem_unitFiltration_iff_valuation_sub_one_le (by decide : (2 : ℕ) ≠ 0)
      (TauCeti.Padic.irreducible_natCast_self 2), Padic.valuation_le_valuation_natCast_pow_iff]
    have hnorm : ‖((-1 : ℚ_[2]ˣ) : ℚ_[2]) - 1‖ = (2 : ℝ) ^ (-1 : ℤ) := by
      rw [Units.val_neg, Units.val_one, show (-1 : ℚ_[2]) - 1 = -(2 : ℚ_[2]) by ring, norm_neg]
      simpa using (Padic.norm_p (p := 2))
    rw [hnorm]
    norm_num
  have hcard : Nat.card (UnitFiltrationGraded ℚ_[2] 1) = 2 := by
    rw [natCard_unitFiltrationGraded_succ, Padic.natCard_residueField]
  let _ := Fintype.ofFinite (UnitFiltrationGraded ℚ_[2] 1)
  have hcard' : Fintype.card (UnitFiltrationGraded ℚ_[2] 1) = 2 := by
    simpa [Nat.card_eq_fintype_card] using hcard
  let a : UnitFiltrationGraded ℚ_[2] 1 := QuotientGroup.mk ⟨(-1 : ℚ_[2]ˣ), hneg⟩
  have ha : a ≠ 1 := by
    intro h1
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at h1
    exact hneg_not_mem2 h1
  have huniv : ({1, a} : Finset (UnitFiltrationGraded ℚ_[2] 1)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_pair ha.symm, hcard'])
  have hb : QuotientGroup.mk (⟨u, hu⟩ : unitFiltration ℚ_[2] 1) ∈
      ({1, a} : Finset (UnitFiltrationGraded ℚ_[2] 1)) := huniv ▸ Finset.mem_univ _
  rcases Finset.mem_insert.mp hb with hb1 | hba
  · left
    rwa [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at hb1
  · right
    have hba' : QuotientGroup.mk (⟨u, hu⟩ : unitFiltration ℚ_[2] 1) = a :=
      Finset.mem_singleton.mp hba
    have hq : QuotientGroup.mk (⟨(-1 : ℚ_[2]ˣ), hneg⟩⁻¹ * ⟨u, hu⟩ :
        unitFiltration ℚ_[2] 1) = (1 : UnitFiltrationGraded ℚ_[2] 1) := by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      change a⁻¹ * QuotientGroup.mk (⟨u, hu⟩ : unitFiltration ℚ_[2] 1) = 1
      rw [hba', inv_mul_cancel]
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at hq
    simpa using hq

/-- **Witness 2 (dyadic principal logarithm kernel and index-2 image).** On `ℚ_[2]`, `-1` is a
nontrivial element of `unitFiltration ℚ_[2] 1` in `ker (unitFiltrationOneLogHom ℚ_[2] 2)` (with
`NormedSpace.log (-1 : ℚ_[2]) = 0`), while the range of
`unitFiltrationOneLogMaximalIdealMap ℚ_[2] 2` equals the `𝓂[ℚ_[2]] ^ 2` submodule inside
`𝓂[ℚ_[2]]` and has additive index `2` in `(𝓂[ℚ_[2]] : Ideal 𝒪[ℚ_[2]])`. -/
theorem dyadic_unitFiltrationOneLogMaximalIdealMap_witness :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ : FinitePadicExtension ℚ_[2] 2 := FinitePadicExtension.ofInstances ℚ_[2] 2
    let _ : Module ℤ_[2] (Additive (unitFiltration ℚ_[2] 1)) :=
      (isProP_unitFiltration_one ℚ_[2] 2).module
    let _ : Module ℤ_[2] (𝓂[ℚ_[2]] : Ideal 𝒪[ℚ_[2]]) :=
      integerIdealPadicIntModule ℚ_[2] 2 𝓂[ℚ_[2]]
    ∃ he : absoluteRamificationIndex ℚ_[2] 2 ≤ 2 - 1,
      ∃ hneg : (-1 : ℚ_[2]ˣ) ∈ unitFiltration ℚ_[2] 1,
        (-1 : ℚ_[2]ˣ) ≠ 1 ∧
        Additive.ofMul ⟨(-1 : ℚ_[2]ˣ), hneg⟩ ∈ (unitFiltrationOneLogHom ℚ_[2] 2).ker ∧
        NormedSpace.log (-1 : ℚ_[2]) = 0 ∧
        (unitFiltrationOneLogHom ℚ_[2] 2).ker ≠ ⊥ ∧
        (∀ x : (𝓂[ℚ_[2]] : Ideal 𝒪[ℚ_[2]]),
          x ∈ LinearMap.range (unitFiltrationOneLogMaximalIdealMap ℚ_[2] 2 he) ↔
            (x : 𝒪[ℚ_[2]]) ∈ 𝓂[ℚ_[2]] ^ 2) ∧
        (LinearMap.range (unitFiltrationOneLogMaximalIdealMap ℚ_[2] 2 he)).toAddSubgroup =
          (𝓂[ℚ_[2]] ^ 2 : Ideal 𝒪[ℚ_[2]]).toAddSubgroup.comap
            (𝓂[ℚ_[2]] : Ideal 𝒪[ℚ_[2]]).subtype.toAddMonoidHom ∧
        ((unitFiltrationOneLogMaximalIdealMap ℚ_[2] 2 he).toAddMonoidHom).range.index = 2 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : FinitePadicExtension ℚ_[2] 2 := FinitePadicExtension.ofInstances ℚ_[2] 2
  let _ : Module ℤ_[2] (Additive (unitFiltration ℚ_[2] 1)) :=
    (isProP_unitFiltration_one ℚ_[2] 2).module
  let _ : Module ℤ_[2] (𝓂[ℚ_[2]] : Ideal 𝒪[ℚ_[2]]) :=
    integerIdealPadicIntModule ℚ_[2] 2 𝓂[ℚ_[2]]
  have he : absoluteRamificationIndex ℚ_[2] 2 ≤ 2 - 1 := by rw [absoluteRamificationIndex_padic]
  have hi2 : absoluteRamificationIndex ℚ_[2] 2 < (2 - 1) * 2 := by
    rw [absoluteRamificationIndex_padic]
    norm_num
  have hneg := dyadic_neg_one_mem_unitFiltration_one
  have hneg_ne : (-1 : ℚ_[2]ˣ) ≠ 1 := fun h ↦ by
    have h' : (-1 : ℚ_[2]) = 1 := congrArg Units.val h
    norm_num at h'
  have hlog_neg : NormedSpace.log (-1 : ℚ_[2]) = 0 :=
    log_eq_zero_of_mem_pPowerRootsOfUnity
      ((mem_pPowerRootsOfUnity_iff 2 ℚ_[2] (-1)).mpr ⟨1, by norm_num⟩)
  have hneg_ker : Additive.ofMul ⟨(-1 : ℚ_[2]ˣ), hneg⟩ ∈ (unitFiltrationOneLogHom ℚ_[2] 2).ker :=
    by rw [AddMonoidHom.mem_ker, unitFiltrationOneLogHom_apply]; exact hlog_neg
  have hker_ne : (unitFiltrationOneLogHom ℚ_[2] 2).ker ≠ ⊥ := fun hbot ↦ by
    have h0 : Additive.ofMul (⟨(-1 : ℚ_[2]ˣ), hneg⟩ : unitFiltration ℚ_[2] 1) =
        (0 : Additive (unitFiltration ℚ_[2] 1)) := by
      rw [← AddSubgroup.mem_bot, ← hbot]
      exact hneg_ker
    exact hneg_ne (Subtype.ext_iff.mp (Additive.ofMul.injective h0))
  have hrange_iff : ∀ x : (𝓂[ℚ_[2]] : Ideal 𝒪[ℚ_[2]]),
      x ∈ LinearMap.range (unitFiltrationOneLogMaximalIdealMap ℚ_[2] 2 he) ↔
        (x : 𝒪[ℚ_[2]]) ∈ 𝓂[ℚ_[2]] ^ 2 := fun x ↦ by
    refine ⟨?_, fun hx2 ↦ ?_⟩
    · rintro ⟨u, rfl⟩
      suffices hlog_in : ∃ z ∈ 𝓂[ℚ_[2]] ^ 2,
          (z : ℚ_[2]) = NormedSpace.log ((u.toMul : ℚ_[2]ˣ) : ℚ_[2]) by
        obtain ⟨z, hz, hzu⟩ := hlog_in
        have heq : (unitFiltrationOneLogMaximalIdealMap ℚ_[2] 2 he u : 𝒪[ℚ_[2]]) = z :=
          Subtype.coe_injective (by
            change (((unitFiltrationOneLogMaximalIdealMap ℚ_[2] 2 he u :
              (𝓂[ℚ_[2]] : Ideal 𝒪[ℚ_[2]])) : 𝒪[ℚ_[2]]) : ℚ_[2]) = (z : ℚ_[2])
            rw [coe_unitFiltrationOneLogMaximalIdealMap_apply, hzu])
        exact heq ▸ hz
      rcases dyadic_mem_unitFiltration_two_or_neg_mul u.toMul.property with hu2 | hnu2
      · exact exists_mem_maximalIdeal_pow_eq_log hi2 hu2
      · obtain ⟨z, hz, hzu⟩ := exists_mem_maximalIdeal_pow_eq_log hi2 hnu2
        refine ⟨z, hz, hzu.trans ?_⟩
        rw [Units.val_mul, log_mul_of_mem_unitFiltration_one 2 hneg u.toMul.property, Units.val_neg,
          Units.val_one, hlog_neg, zero_add]
    · obtain ⟨u, hu2, hux⟩ := exists_mem_unitFiltration_eq_exp hi2 ⟨(x : 𝒪[ℚ_[2]]), hx2⟩
      refine ⟨Additive.ofMul ⟨u, unitFiltration_antitone (by omega : 1 ≤ 2) hu2⟩,
        Subtype.ext (Subtype.ext ?_)⟩
      change NormedSpace.log (u : ℚ_[2]) = ((x : 𝒪[ℚ_[2]]) : ℚ_[2])
      rw [hux, log_exp_of_mem_maximalIdeal_pow hi2 ⟨(x : 𝒪[ℚ_[2]]), hx2⟩]
  have hrange_eq :
      (LinearMap.range (unitFiltrationOneLogMaximalIdealMap ℚ_[2] 2 he)).toAddSubgroup =
        (𝓂[ℚ_[2]] ^ 2 : Ideal 𝒪[ℚ_[2]]).toAddSubgroup.comap
          (𝓂[ℚ_[2]] : Ideal 𝒪[ℚ_[2]]).subtype.toAddMonoidHom :=
    AddSubgroup.ext hrange_iff
  have hindex : ((unitFiltrationOneLogMaximalIdealMap ℚ_[2] 2 he).toAddMonoidHom).range.index =
      2 := by
    have hπ := TauCeti.Padic.irreducible_natCast_self 2
    have hm_eq : 𝓂[ℚ_[2]] = Ideal.span {(2 : 𝒪[ℚ_[2]])} := hπ.maximalIdeal_eq
    let φ : 𝒪[ℚ_[2]] →+ (𝓂[ℚ_[2]] : Ideal 𝒪[ℚ_[2]]) :=
      { toFun := fun a ↦ ⟨(2 : 𝒪[ℚ_[2]]) * a, hm_eq ▸ Ideal.mem_span_singleton.mpr ⟨a, rfl⟩⟩
        map_zero' := Subtype.ext (by simp)
        map_add' := fun a b ↦ Subtype.ext (by simp [mul_add]) }
    have hφ_surj : Function.Surjective φ := fun ⟨y, hy⟩ ↦ by
      rw [hm_eq, Ideal.mem_span_singleton] at hy
      obtain ⟨a, rfl⟩ := hy
      exact ⟨a, rfl⟩
    have hcomap : ((unitFiltrationOneLogMaximalIdealMap ℚ_[2] 2 he).toAddMonoidHom).range.comap φ =
        (𝓂[ℚ_[2]] : Ideal 𝒪[ℚ_[2]]).toAddSubgroup := by
      ext a
      change φ a ∈ LinearMap.range (unitFiltrationOneLogMaximalIdealMap ℚ_[2] 2 he) ↔ a ∈ 𝓂[ℚ_[2]]
      rw [hrange_iff]
      change ((2 : 𝒪[ℚ_[2]]) * a) ∈ 𝓂[ℚ_[2]] ^ 2 ↔ a ∈ 𝓂[ℚ_[2]]
      rw [hm_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
      exact ⟨fun ⟨b, hb⟩ ↦ ⟨b, mul_left_cancel₀ hπ.ne_zero (by linear_combination hb)⟩,
        fun ⟨b, hb⟩ ↦ ⟨b, by linear_combination 2 * hb⟩⟩
    rw [← AddSubgroup.index_comap_of_surjective _ hφ_surj, hcomap]
    exact Padic.natCard_residueField 2
  exact ⟨he, hneg, hneg_ne, hneg_ker, hlog_neg, hker_ne, hrange_iff, hrange_eq, hindex⟩

end Witnesses

end TauCeti
