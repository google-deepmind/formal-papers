module

public import PaperLib.GroupTheory.AsymptoticRigidity.Defs
public import PaperLib.GroupTheory.AsymptoticRigidity.LowerCentralRank

import PaperLib.GroupTheory.Growth.QuasiIsometry
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.GroupTheory.Schreier

/-!
# Polynomial Growth Degree Calculus, Limits, Gap, and Invariance

Under standard Lean axioms, development of `Group.polynomialGrowthDegree` calculus, logarithmic
growth limits, the
degree-`0` classification and unconditional `(0, 1)` growth-degree gap, growth-equivalence
transfer bounds, and finite-index and finite-kernel quotient invariance for `Group.cayleyGrowth`
and `Group.polynomialGrowthDegree`.

## Main declarations

* `Group.cayleyGrowth_le_natCard`, `Group.hasPolynomialGrowthSet_of_finite`,
  `Group.polynomialGrowthDegree_eq_zero_of_finite`, `Group.polynomialGrowthDegree_singleton_one`.
* `Group.rpow_exponent_le_of_mul_rpow_le`,
  `Group.natCast_le_polynomialGrowthDegree_of_cayleyGrowth_ge`,
  `Group.polynomialGrowthDegree_eq_natCast_of_cayleyGrowth_bounds`,
  `Group.tendsto_log_cayleyGrowth_div_log_of_cayleyGrowth_bounds`.
* `Group.add_one_le_cayleyGrowth_of_infinite`, `Group.one_le_polynomialGrowthDegree_of_infinite`,
  `Group.one_le_polynomialGrowthDegree_of_pos`, `Group.polynomialGrowthDegree_eq_zero_iff_finite`,
  `Group.polynomialGrowthDegree_toReal_eq_zero_iff_finite`,
  `Group.bassGuivarchStepSum_eq_zero_iff_finite`.
* `Group.growthEquiv_cayleyGrowth_of_finiteIndex`, `Group.exists_upper_bound_of_growthLe`,
  `Group.exists_lower_bound_of_growthLe`, `Group.polynomialGrowthDegree_eq_of_finiteIndex`,
  `Group.polynomialGrowthDegree_quotient_le`,
  `Group.growthEquiv_cayleyGrowth_of_surjective_of_finite_ker`,
  `Group.polynomialGrowthDegree_quotient_eq_of_finite_ker`.

## References

* Ryan Burkhart, Isaac Goldbring, *Subsets of Virtually Nilpotent Groups with the SBM Property*,
  arXiv:2206.10683 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped ENNReal NNReal Pointwise Topology

namespace Group

open PaperLib.Group

/-! ### Polynomial Growth Degree Calculus, Limits, Gap, and Invariance -/

section DegreeCalculus

/-- In a finite group `G`, every Cayley ball cardinality is bounded by `Nat.card G`. -/
theorem cayleyGrowth_le_natCard {G : Type*} [Group G] [Finite G] (S : Set G) (n : ℕ) :
    cayleyGrowth S n ≤ Nat.card G := by
  rw [cayleyGrowth_def, ← Set.ncard_univ]; exact Set.ncard_le_ncard (Set.subset_univ _)

/-- Every subset `S` of a finite group `G` has polynomial growth of degree `0`. -/
theorem hasPolynomialGrowthSet_of_finite {G : Type*} [Group G] [Finite G] (S : Set G) :
    HasPolynomialGrowthSet S :=
  ⟨Nat.card G, by exact_mod_cast Nat.card_pos (α := G), 0, le_rfl, fun n _ ↦ by
    rw [Real.rpow_zero, mul_one]; exact_mod_cast cayleyGrowth_le_natCard S n⟩

/-- Every subset `S` of a finite group `G` has polynomial growth degree `0`. -/
theorem polynomialGrowthDegree_eq_zero_of_finite {G : Type*} [Group G] [Finite G] (S : Set G) :
    polynomialGrowthDegree S = 0 :=
  nonpos_iff_eq_zero.mp <| polynomialGrowthDegree_le_of_bound (d := 0)
    (C := Nat.card G) (by exact_mod_cast Nat.card_pos (α := G)) fun n _ ↦ by
      rw [NNReal.coe_zero, Real.rpow_zero, mul_one]; exact_mod_cast cayleyGrowth_le_natCard S n

/-- In any group `G`, the singleton `{1}` has polynomial growth degree `0`. -/
theorem polynomialGrowthDegree_singleton_one (G : Type*) [Group G] :
    polynomialGrowthDegree ({1} : Set G) = 0 := by
  have hball (n : ℕ) : cayleyBall ({1} : Set G) n = {1} :=
    Nat.rec (cayleyBall_zero {1})
      (fun _ ih ↦ by rw [cayleyBall_succ, ih, Set.singleton_mul_singleton, mul_one]) n
  refine nonpos_iff_eq_zero.mp <| polynomialGrowthDegree_le_of_bound (d := 0)
    zero_lt_one fun n _ ↦ by
      rw [cayleyGrowth_def, ← cayleyBall_def, hball n, Set.ncard_singleton, NNReal.coe_zero,
        Real.rpow_zero, mul_one, Nat.cast_one]

/-- If $c_1 n^\alpha \le c_2 n^\beta$ for all $n \ge 1$ with $c_1 > 0$, then $\alpha \le \beta$. -/
theorem rpow_exponent_le_of_mul_rpow_le {c₁ c₂ α β : ℝ} (hc₁ : 0 < c₁)
    (hle : ∀ n : ℕ, 1 ≤ n → c₁ * (n : ℝ) ^ α ≤ c₂ * (n : ℝ) ^ β) : α ≤ β := by
  by_contra hgt; push Not at hgt
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (α - β)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hgt)).comp tendsto_natCast_atTop_atTop
  rcases ((Filter.tendsto_atTop.mp htend (c₂ / c₁ + 1)).and (eventually_ge_atTop 1)).exists with
    ⟨n, hn_gt, hn1⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hle_div : (n : ℝ) ^ (α - β) ≤ c₂ / c₁ := by
    rw [le_div_iff₀ hc₁, mul_comm]
    refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hn_pos β)
    rw [mul_assoc, ← Real.rpow_add hn_pos, sub_add_cancel]; exact hle n hn1
  linarith

/-- A polynomial lower bound $c_1 n^D \le \gamma_{G,S}(n)$ ($c_1 > 0$, $D \in \mathbb{N}$) for all
$n \ge 1$ implies `(D : ℝ≥0∞) ≤ Group.polynomialGrowthDegree S`. -/
theorem natCast_le_polynomialGrowthDegree_of_cayleyGrowth_ge {G : Type*} [Group G]
    {S : Set G} {D : ℕ} {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hlower : ∀ n : ℕ, 1 ≤ n → c₁ * (n : ℝ) ^ D ≤ (cayleyGrowth S n : ℝ)) :
    (D : ℝ≥0∞) ≤ polynomialGrowthDegree S := by
  refine le_sInf ?_; rintro _ ⟨d, ⟨_, _, hupper⟩, rfl⟩
  have hd : (D : ℝ) ≤ (d : ℝ) := rpow_exponent_le_of_mul_rpow_le hc₁ fun n hn ↦ by
    rw [Real.rpow_natCast]; exact (hlower n hn).trans (hupper n hn)
  exact ENNReal.coe_le_coe.mpr (by exact_mod_cast hd)

/-- Any two-sided polynomial bound $c_1 n^D \le \gamma_{G,S}(n) \le c_2 n^D$ ($c_1, c_2 > 0$,
$D \in \mathbb{N}$) pins down `Group.polynomialGrowthDegree S = D`. -/
theorem polynomialGrowthDegree_eq_natCast_of_cayleyGrowth_bounds {G : Type*} [Group G]
    {S : Set G} {D : ℕ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hbounds : ∀ n : ℕ, 1 ≤ n →
      c₁ * (n : ℝ) ^ D ≤ (cayleyGrowth S n : ℝ) ∧ (cayleyGrowth S n : ℝ) ≤ c₂ * (n : ℝ) ^ D) :
    polynomialGrowthDegree S = (D : ℝ≥0∞) :=
  le_antisymm
    (polynomialGrowthDegree_le_of_bound (d := D) hc₂ fun n hn ↦ by
      rw [NNReal.coe_natCast, Real.rpow_natCast]; exact (hbounds n hn).2)
    (natCast_le_polynomialGrowthDegree_of_cayleyGrowth_ge hc₁ fun n hn ↦ (hbounds n hn).1)

/-- Any two-sided polynomial bound $c_1 n^D \le \gamma_{G,S}(n) \le c_2 n^D$ ($c_1, c_2 > 0$,
$D \in \mathbb{N}$) implies $\lim_{n \to \infty} \log(\gamma_{G,S}(n)) / \log(n) = D$. -/
theorem tendsto_log_cayleyGrowth_div_log_of_cayleyGrowth_bounds {G : Type*} [Group G]
    {S : Set G} {D : ℕ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hbounds : ∀ n : ℕ, 1 ≤ n →
      c₁ * (n : ℝ) ^ D ≤ (cayleyGrowth S n : ℝ) ∧ (cayleyGrowth S n : ℝ) ≤ c₂ * (n : ℝ) ^ D) :
    Tendsto (fun n : ℕ ↦ Real.log (cayleyGrowth S n : ℝ) / Real.log (n : ℝ)) atTop
      (nhds (D : ℝ)) := by
  have hlim (c : ℝ) : Tendsto (fun n : ℕ ↦ (D : ℝ) + Real.log c / Real.log (n : ℝ)) atTop
      (nhds (D : ℝ)) := by
    simpa using tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  have hrew (c : ℝ) (hc : 0 < c) (n : ℕ) (hn : 2 ≤ n) :
      Real.log (c * (n : ℝ) ^ D) / Real.log (n : ℝ) = (D : ℝ) + Real.log c / Real.log (n : ℝ) := by
    have hlp : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    rw [Real.log_mul hc.ne' (by positivity), Real.log_pow, add_comm, add_div,
      mul_div_cancel_right₀ _ hlp.ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim c₁) (hlim c₂) ?_ ?_ <;>
    filter_upwards [eventually_ge_atTop 2] with n hn <;>
    have hlp : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  · rw [← hrew c₁ hc₁ n hn]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (mul_pos hc₁ (by positivity)) (hbounds n (by omega)).1) hlp.le
  · rw [← hrew c₂ hc₂ n hn]; have hb := hbounds n (by omega)
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (lt_of_lt_of_le (mul_pos hc₁ (by positivity)) hb.1) hb.2) hlp.le

/-- Unconditional linear lower bound: in any infinite group `G` with `IsFiniteSymmGenSet S`,
every Cayley ball satisfies `n + 1 ≤ cayleyGrowth S n`. -/
theorem add_one_le_cayleyGrowth_of_infinite {G : Type*} [Group G] [Infinite G] {S : Set G}
    (hS : IsFiniteSymmGenSet S) : ∀ n : ℕ, n + 1 ≤ cayleyGrowth S n
  | 0 => one_le_cayleyGrowth hS.finite hS.one_mem 0
  | n + 1 => by
    have ih := add_one_le_cayleyGrowth_of_infinite hS n
    have hne : cayleyBall S n ≠ cayleyBall S (n + 1) := fun heq ↦ by
      have hall (d : ℕ) : cayleyBall S (n + d) = cayleyBall S n :=
        Nat.rec (by rw [Nat.add_zero]) (fun _ ihd ↦ by
          rw [Nat.add_succ, cayleyBall_succ, ihd, ← cayleyBall_succ, heq.symm]) d
      have : Finite G := Set.finite_univ_iff.mp <| (finite_cayleyBall hS.finite n).subset fun g _ ↦
        let ⟨m, hm⟩ := hS.exists_mem_cayleyBall g
        hall m ▸ cayleyBall_mono hS.one_mem (Nat.le_add_left m n) hm
      exact _root_.not_finite G
    have := Set.ncard_lt_ncard (ssubset_of_subset_of_ne
      (cayleyBall_mono hS.one_mem (Nat.le_add_right n 1)) hne) (finite_cayleyBall hS.finite (n + 1))
    rw [cayleyBall_def, cayleyBall_def, ← cayleyGrowth_def, ← cayleyGrowth_def] at this; omega

/-- Unconditional linear-growth floor: every infinite group `G` with `IsFiniteSymmGenSet S`
satisfies `(1 : ℝ≥0∞) ≤ polynomialGrowthDegree S`. -/
theorem one_le_polynomialGrowthDegree_of_infinite {G : Type*} [Group G] [Infinite G] {S : Set G}
    (hS : IsFiniteSymmGenSet S) : (1 : ℝ≥0∞) ≤ polynomialGrowthDegree S := by
  simpa using natCast_le_polynomialGrowthDegree_of_cayleyGrowth_ge (D := 1) zero_lt_one fun n _ ↦ by
    rw [one_mul, pow_one]
    exact_mod_cast Nat.le_of_succ_le (add_one_le_cayleyGrowth_of_infinite hS n)

/-- Unconditional `(0, 1)` growth-degree gap: for `IsFiniteSymmGenSet S`,
`0 < polynomialGrowthDegree S` implies `1 ≤ polynomialGrowthDegree S`. -/
theorem one_le_polynomialGrowthDegree_of_pos {G : Type*} [Group G] {S : Set G}
    (hS : IsFiniteSymmGenSet S) (hpos : 0 < polynomialGrowthDegree S) :
    (1 : ℝ≥0∞) ≤ polynomialGrowthDegree S := by
  by_cases hfin : Finite G
  · rw [polynomialGrowthDegree_eq_zero_of_finite] at hpos; exact absurd hpos (lt_irrefl 0)
  · have := not_finite_iff_infinite.mp hfin; exact one_le_polynomialGrowthDegree_of_infinite hS

/-- **Degree-`0` characterization**: for `IsFiniteSymmGenSet S`,
`polynomialGrowthDegree S = 0 ↔ Finite G`. -/
theorem polynomialGrowthDegree_eq_zero_iff_finite {G : Type*} [Group G] {S : Set G}
    (hS : IsFiniteSymmGenSet S) : polynomialGrowthDegree S = 0 ↔ Finite G :=
  ⟨fun hdeg ↦ by
    by_contra hinf; have := not_finite_iff_infinite.mp hinf
    have h1 := one_le_polynomialGrowthDegree_of_infinite hS; rw [hdeg] at h1; simp at h1,
    fun _ ↦ polynomialGrowthDegree_eq_zero_of_finite S⟩

/-- **Real-valued degree-`0` characterization**: for `IsFiniteSymmGenSet S` of polynomial growth
(guarding against `⊤.toReal = 0`), `(polynomialGrowthDegree S).toReal = 0 ↔ Finite G`. -/
theorem polynomialGrowthDegree_toReal_eq_zero_iff_finite {G : Type*} [Group G] {S : Set G}
    (hS : IsFiniteSymmGenSet S) (hpoly : HasPolynomialGrowthSet S) :
    (polynomialGrowthDegree S).toReal = 0 ↔ Finite G := by
  rw [ENNReal.toReal_eq_zero_iff, or_iff_left (polynomialGrowthDegree_ne_top_iff.mpr hpoly)]
  exact polynomialGrowthDegree_eq_zero_iff_finite hS

/-- For any finitely generated group `G` and finite-index step-`s` nilpotent subgroup `Γ ≤ G`,
`bassGuivarchStepSum Γ s = 0 ↔ Finite G`. -/
theorem bassGuivarchStepSum_eq_zero_iff_finite {G : Type*} [Group G] [Group.FG G]
    {Γ : Subgroup G} [Γ.FiniteIndex] {s : ℕ} (hs : IsNilpotentOfStep Γ s) :
    bassGuivarchStepSum Γ s = 0 ↔ Finite G :=
  ⟨fun hzero ↦
    have : Group.FG Γ := inferInstance
    have : Finite Γ := finite_of_isNilpotentOfStep_of_bassGuivarchStepSum_eq_zero hs hzero
    Finite.of_subgroup_quotient Γ,
    fun _ ↦ bassGuivarchStepSum_eq_zero_of_finite Γ s⟩

private lemma cayleyGrowth_eq_wordGrowth_toFinset {G : Type*} [Group G] {S : Set G}
    (hS : IsFiniteSymmGenSet S) :
    ∃ F : Finset G, Subgroup.closure (F : Set G) = ⊤ ∧
      ∀ n : ℕ, cayleyGrowth S n = wordGrowth F n := by
  classical
  let F : Finset G := hS.finite.toFinset; have hF : (F : Set G) = S := hS.finite.coe_toFinset
  exact ⟨F, by rw [hF, hS.closure_eq_top], fun n ↦ by
    rw [← hF, cayleyGrowth_coe_eq F (hS.finite.mem_toFinset.mpr hS.one_mem)
      (by rw [hF, hS.inv_eq_self]) n]⟩

/-- Finite-index growth equivalence for `Group.cayleyGrowth`: if `H ≤ G` has finite index, then the
Cayley growth functions of any finite symmetric generating sets `T` of `H` and `S` of `G` are
growth-equivalent. -/
theorem growthEquiv_cayleyGrowth_of_finiteIndex {G : Type*} [Group G] {H : Subgroup G}
    [H.FiniteIndex] {S : Set G} {T : Set H} (hS : IsFiniteSymmGenSet S)
    (hT : IsFiniteSymmGenSet T) : GrowthEquiv (cayleyGrowth T) (cayleyGrowth S) := by
  obtain ⟨FS, hFS, hS_eq⟩ := cayleyGrowth_eq_wordGrowth_toFinset hS
  obtain ⟨FT, hFT, hT_eq⟩ := cayleyGrowth_eq_wordGrowth_toFinset hT
  have heq := growthEquiv_wordGrowth_of_finiteIndex hFS hFT
  rwa [show wordGrowth FT = cayleyGrowth T from funext fun n ↦ (hT_eq n).symm,
    show wordGrowth FS = cayleyGrowth S from funext fun n ↦ (hS_eq n).symm] at heq

private lemma polynomialGrowthDegree_le_of_growthLe {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {S₁ : Set G₁} {S₂ : Set G₂} (hle : GrowthLe (cayleyGrowth S₁) (cayleyGrowth S₂)) :
    polynomialGrowthDegree S₁ ≤ polynomialGrowthDegree S₂ := by
  obtain ⟨C, hC, hbd⟩ := growthLe_iff.mp hle; have hC_pos : (0 : ℝ) < C := by exact_mod_cast hC
  apply sInf_le_sInf; rintro _ ⟨d, ⟨K, hK, hupper⟩, rfl⟩
  refine ⟨d, ⟨(C : ℝ) * K * (C : ℝ) ^ (d : ℝ), by positivity, fun n hn ↦ ?_⟩, rfl⟩
  calc (cayleyGrowth S₁ n : ℝ) ≤ (C : ℝ) * (cayleyGrowth S₂ (C * n) : ℝ) := by
          exact_mod_cast hbd n hn
    _ ≤ (C : ℝ) * (K * ((C * n : ℕ) : ℝ) ^ (d : ℝ)) :=
          mul_le_mul_of_nonneg_left (hupper (C * n) (Nat.mul_le_mul hC hn)) hC_pos.le
    _ = (C : ℝ) * K * (C : ℝ) ^ (d : ℝ) * (n : ℝ) ^ (d : ℝ) := by
          rw [Nat.cast_mul, Real.mul_rpow hC_pos.le (Nat.cast_nonneg n)]; ring

/-- Transfer of a degree-`D` polynomial upper bound along `Group.GrowthLe`. -/
theorem exists_upper_bound_of_growthLe {f g : ℕ → ℕ} {D : ℕ}
    (hle : GrowthLe f g) {c₂ : ℝ} (hc₂ : 0 < c₂)
    (hupper : ∀ n : ℕ, 1 ≤ n → (g n : ℝ) ≤ c₂ * (n : ℝ) ^ D) :
    ∃ c₂' : ℝ, 0 < c₂' ∧ ∀ n : ℕ, 1 ≤ n → (f n : ℝ) ≤ c₂' * (n : ℝ) ^ D := by
  obtain ⟨C, hC, hbd⟩ := growthLe_iff.mp hle; have hC_pos : (0 : ℝ) < C := by exact_mod_cast hC
  refine ⟨(C : ℝ) * c₂ * (C : ℝ) ^ D, by positivity, fun n hn ↦ ?_⟩
  calc (f n : ℝ) ≤ (C : ℝ) * (g (C * n) : ℝ) := by exact_mod_cast hbd n hn
    _ ≤ (C : ℝ) * (c₂ * ((C * n : ℕ) : ℝ) ^ D) :=
          mul_le_mul_of_nonneg_left (hupper (C * n) (Nat.mul_le_mul hC hn)) hC_pos.le
    _ = (C : ℝ) * c₂ * (C : ℝ) ^ D * (n : ℝ) ^ D := by rw [Nat.cast_mul, mul_pow]; ring

/-- Transfer of a degree-`D` polynomial lower bound along `Group.GrowthLe` to a monotone positive
function. -/
theorem exists_lower_bound_of_growthLe {f g : ℕ → ℕ} {D : ℕ}
    (hle : GrowthLe f g) (hg_mono : Monotone g) (hg_one : ∀ n, 1 ≤ g n)
    {c₁ : ℝ} (hc₁ : 0 < c₁) (hlower : ∀ n : ℕ, 1 ≤ n → c₁ * (n : ℝ) ^ D ≤ (f n : ℝ)) :
    ∃ c₁' : ℝ, 0 < c₁' ∧ ∀ n : ℕ, 1 ≤ n → c₁' * (n : ℝ) ^ D ≤ (g n : ℝ) := by
  obtain ⟨C, hC, hbd⟩ := growthLe_iff.mp hle; have hC_pos : (0 : ℝ) < C := by exact_mod_cast hC
  refine ⟨min (c₁ / ((C : ℝ) * (2 * (C : ℝ)) ^ D)) (1 / (C : ℝ) ^ D),
    lt_min (by positivity) (by positivity), fun n hn ↦ ?_⟩
  rcases lt_or_ge n C with hnC | hCn
  · have hpow := pow_le_pow_left₀ (Nat.cast_nonneg n) (by exact_mod_cast hnC.le : (n : ℝ) ≤ C) D
    exact ((mul_le_mul (min_le_right _ _) hpow (by positivity) (by positivity)).trans_eq
      (one_div_mul_cancel (pow_ne_zero D hC_pos.ne'))).trans (by exact_mod_cast hg_one n)
  · let m : ℕ := n / C; have hm1 : 1 ≤ m := Nat.div_pos hCn hC
    have hn_le : n ≤ 2 * C * m := by
      have h1 : C * m + n % C = n := Nat.div_add_mod n C
      have h2 := Nat.mod_lt n hC; have h3 : C ≤ C * m := Nat.le_mul_of_pos_right C hm1
      have h4 : 2 * C * m = C * m + C * m := by ring
      omega
    have hpow : (n : ℝ) ^ D ≤ (2 * (C : ℝ)) ^ D * (m : ℝ) ^ D := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg n) (by exact_mod_cast hn_le) D
    have hfm : c₁ * (m : ℝ) ^ D ≤ (C : ℝ) * (g (C * m) : ℝ) :=
      (hlower m hm1).trans (by exact_mod_cast hbd m hm1)
    have hstep : (c₁ / ((C : ℝ) * (2 * (C : ℝ)) ^ D)) * (n : ℝ) ^ D ≤ (g (C * m) : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have h1 : c₁ * (n : ℝ) ^ D ≤ (2 * (C : ℝ)) ^ D * (c₁ * (m : ℝ) ^ D) := by
        rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hpow hc₁.le
      have := mul_le_mul_of_nonneg_left hfm (by positivity : (0 : ℝ) ≤ (2 * (C : ℝ)) ^ D); linarith
    exact ((mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans hstep).trans
      (by exact_mod_cast hg_mono (Nat.mul_div_le n C))

/-- **Finite-index invariance of `Group.polynomialGrowthDegree`**: if `H ≤ G` has finite index,
then `polynomialGrowthDegree T = polynomialGrowthDegree S` for any finite symmetric generating
sets `T` of `H` and `S` of `G`. -/
theorem polynomialGrowthDegree_eq_of_finiteIndex {G : Type*} [Group G] {H : Subgroup G}
    [H.FiniteIndex] {S : Set G} {T : Set H}
    (hS : IsFiniteSymmGenSet S) (hT : IsFiniteSymmGenSet T) :
    polynomialGrowthDegree T = polynomialGrowthDegree S :=
  let heq := growthEquiv_iff.mp (growthEquiv_cayleyGrowth_of_finiteIndex hS hT)
  le_antisymm (polynomialGrowthDegree_le_of_growthLe heq.1)
    (polynomialGrowthDegree_le_of_growthLe heq.2)

/-- **Quotient monotonicity of `Group.polynomialGrowthDegree`**: any surjective homomorphism
`f : G →* Q` satisfies `polynomialGrowthDegree T ≤ polynomialGrowthDegree S` for finite symmetric
generating sets `S` of `G` and `T` of `Q`. -/
theorem polynomialGrowthDegree_quotient_le {G Q : Type*} [Group G] [Group Q]
    (f : G →* Q) (hf : Function.Surjective f) {S : Set G} {T : Set Q}
    (hS : IsFiniteSymmGenSet S) (hT : IsFiniteSymmGenSet T) :
    polynomialGrowthDegree T ≤ polynomialGrowthDegree S := by
  classical
  obtain ⟨FS, hFS, hS_eq⟩ := cayleyGrowth_eq_wordGrowth_toFinset hS
  obtain ⟨FT, hFT, hT_eq⟩ := cayleyGrowth_eq_wordGrowth_toFinset hT
  have himg : Subgroup.closure ((FS.image f : Finset Q) : Set Q) = ⊤ := by
    rw [Finset.coe_image, ← MonoidHom.map_closure, hFS, Subgroup.map_top_of_surjective f hf]
  have hle := (growthEquiv_iff.mp (growthEquiv_wordGrowth_of_closure_eq_top hFT himg)).1.trans
    (growthLe_wordGrowth_image f FS)
  rw [show wordGrowth FT = cayleyGrowth T from funext fun n ↦ (hT_eq n).symm,
    show wordGrowth FS = cayleyGrowth S from funext fun n ↦ (hS_eq n).symm] at hle
  exact polynomialGrowthDegree_le_of_growthLe hle

/-- Finite-kernel quotient growth equivalence for `Group.cayleyGrowth`: if `f : G →* Q` is
surjective with finite kernel, then the Cayley growth functions of finite symmetric generating sets
`T` of `Q` and `S` of `G` are growth-equivalent. -/
theorem growthEquiv_cayleyGrowth_of_surjective_of_finite_ker {G Q : Type*}
    [Group G] [Group Q] (f : G →* Q) (hf : Function.Surjective f) [Finite f.ker]
    {S : Set G} {T : Set Q} (hS : IsFiniteSymmGenSet S) (hT : IsFiniteSymmGenSet T) :
    GrowthEquiv (cayleyGrowth T) (cayleyGrowth S) := by
  classical
  obtain ⟨FS, hFS, hS_eq⟩ := cayleyGrowth_eq_wordGrowth_toFinset hS
  obtain ⟨FT, hFT, hT_eq⟩ := cayleyGrowth_eq_wordGrowth_toFinset hT
  let e : (G ⧸ f.ker) ≃* Q := QuotientGroup.quotientKerEquivOfSurjective f hf
  have he_mk (g : G) : e (QuotientGroup.mk' f.ker g) = f g := rfl
  have hmap : (FS.image (QuotientGroup.mk' f.ker)).map (e : (G ⧸ f.ker) ≃ Q).toEmbedding =
      FS.image f := by
    ext q; simp only [Finset.mem_map, Finset.mem_image, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨_, ⟨g, hg, rfl⟩, h⟩ ↦ ⟨g, hg, (he_mk g).symm.trans h⟩,
      fun ⟨g, hg, h⟩ ↦ ⟨QuotientGroup.mk' f.ker g, ⟨g, hg, rfl⟩, (he_mk g).trans h⟩⟩
  have heq_img : wordGrowth (FS.image f) = wordGrowth (FS.image (QuotientGroup.mk' f.ker)) :=
    funext fun n ↦ by rw [← hmap, wordGrowth_map_mulEquiv]
  have himg : Subgroup.closure ((FS.image f : Finset Q) : Set Q) = ⊤ := by
    rw [Finset.coe_image, ← MonoidHom.map_closure, hFS, Subgroup.map_top_of_surjective f hf]
  have heq := (growthEquiv_wordGrowth_of_closure_eq_top hFT himg).trans
    (heq_img.symm ▸ (growthEquiv_wordGrowth_quotient_of_finite f.ker FS).symm)
  rwa [show wordGrowth FT = cayleyGrowth T from funext fun n ↦ (hT_eq n).symm,
    show wordGrowth FS = cayleyGrowth S from funext fun n ↦ (hS_eq n).symm] at heq

/-- **Finite-kernel invariance of `Group.polynomialGrowthDegree`**: if `f : G →* Q` is surjective
with finite kernel, then `polynomialGrowthDegree T = polynomialGrowthDegree S` for finite symmetric
generating sets `S` of `G` and `T` of `Q`. -/
theorem polynomialGrowthDegree_quotient_eq_of_finite_ker {G Q : Type*} [Group G] [Group Q]
    (f : G →* Q) (hf : Function.Surjective f) [Finite f.ker] {S : Set G} {T : Set Q}
    (hS : IsFiniteSymmGenSet S) (hT : IsFiniteSymmGenSet T) :
    polynomialGrowthDegree T = polynomialGrowthDegree S :=
  let heq := growthEquiv_iff.mp (growthEquiv_cayleyGrowth_of_surjective_of_finite_ker f hf hS hT)
  le_antisymm (polynomialGrowthDegree_le_of_growthLe heq.1)
    (polynomialGrowthDegree_le_of_growthLe heq.2)

end DegreeCalculus
end Group
