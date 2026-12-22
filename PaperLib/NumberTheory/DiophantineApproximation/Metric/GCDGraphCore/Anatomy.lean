module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.SumPrimeReciprocals
import PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore.DyadicCompression
import PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore.GraphIteration
import PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore.ResonantMeasure
import PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore.TreeCompression

/-!
# Anatomy Endgame and Overlap-Level Edge Mass Decay

This module combines the maximal barrier-quality subgraph (`GraphIteration`), prime-reciprocal
tail and doubly-bad bounds (`TreeCompression`), small-prime $\ell^{3/5}$ splitting, and
dyadic-box bilinear compression (`DyadicCompression`) with Mertens prime-reciprocal bounds
(`ResonantMeasure`) to prove the Koukoulopoulos–Maynard exponential overlap-level edge-mass
decay theorem `exists_gcdGraph_overlapLevel_edgeMass_le`.

## Main definitions

- `PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore`: extends the core GCD
  graph namespace with leaf dyadic-compression bounds and overlap-level edge-mass decay.

## Main results

- `GCDGraphCore.leaf_kept_edgeMass_le`
- `GCDGraphCore.exists_gcdGraph_overlapLevel_edgeMass_le`

## References

- D. Koukoulopoulos and J. Maynard, *On the Duffin–Schaeffer conjecture*, Annals of
  Mathematics 192 (2020), no. 1, 251–307, DOI: `10.4007/annals.2020.192.1.5`.
-/

public section

open scoped BigOperators

namespace PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore

/-! ### Section 1: Prime-Power Factorization Helpers -/

private lemma padicValNat_prod_prime_pow {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (e : ℕ → ℕ) {q : ℕ} (hq : q.Prime) :
    padicValNat q (∏ p ∈ P, p ^ e p) = if q ∈ P then e q else 0 := by
  have hfac : padicValNat q (∏ p ∈ P, p ^ e p) = (∏ p ∈ P, p ^ e p).factorization q := by
    rw [Nat.padicValNat_def, Nat.factorization_def _ hq]
  have hfac' : (∏ p ∈ P, p ^ e p).factorization q = ∑ p ∈ P, (p ^ e p).factorization q := by
    rw [Nat.factorization_prod fun p hp ↦ pow_ne_zero _ (hP p hp).ne_zero, sum_apply]
  rw [hfac, hfac']
  have hsum : (∑ p ∈ P, (p ^ e p).factorization q) = ∑ p ∈ P, (if p = q then e p else 0) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [(hP p hp).factorization_pow]
    simp [Finsupp.single_apply, eq_comm]
  rw [hsum, Finset.sum_ite_eq']

private lemma padicValNat_eq_factorization_anat {p n : ℕ} (hp : p.Prime) :
    padicValNat p n = n.factorization p := by
  rw [Nat.padicValNat_def, Nat.factorization_def n hp]

private lemma nat_eq_of_padicValNat_eq {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ q : ℕ, q.Prime → padicValNat q a = padicValNat q b) : a = b := by
  apply Nat.factorization_inj ha hb
  ext q
  by_cases hq : q.Prime
  · rw [← padicValNat_eq_factorization_anat hq, ← padicValNat_eq_factorization_anat hq]
    exact h q hq
  · have hzero (n : ℕ) : n.factorization q = 0 := by
      by_contra hne
      have hmem : q ∈ n.primeFactors := by
        rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
      exact hq (Nat.prime_of_mem_primeFactors hmem)
    rw [hzero a, hzero b]

private lemma padicValNat_mul_anat {p a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat p (a * b) = padicValNat p a + padicValNat p b := by
  simp [padicValNat_eq_factorization_anat hp, Nat.factorization_mul ha hb]

private lemma prime_pow_dvd_iff_anat {p k n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    p ^ k ∣ n ↔ k ≤ padicValNat p n := by
  rw [hp.pow_dvd_iff_le_factorization hn, padicValNat_eq_factorization_anat hp]

private lemma padicValNat_gcd_anat {p v w : ℕ} (hp : p.Prime) (hv : v ≠ 0) (hw : w ≠ 0) :
    padicValNat p (Nat.gcd v w) = min (padicValNat p v) (padicValNat p w) := by
  have hg : Nat.gcd v w ≠ 0 := Nat.gcd_ne_zero_left hv
  apply le_antisymm
  · rw [le_min_iff, ← prime_pow_dvd_iff_anat hp hv, ← prime_pow_dvd_iff_anat hp hw]
    have hpow := (prime_pow_dvd_iff_anat hp hg).mpr le_rfl
    exact ⟨hpow.trans (Nat.gcd_dvd_left v w), hpow.trans (Nat.gcd_dvd_right v w)⟩
  · rw [← prime_pow_dvd_iff_anat hp hg, Nat.dvd_gcd_iff,
      prime_pow_dvd_iff_anat hp hv, prime_pow_dvd_iff_anat hp hw]
    exact ⟨min_le_left _ _, min_le_right _ _⟩

private lemma rpow_neg_le_of_le_anat {a b s : ℝ} (ha : 0 < a) (hab : a ≤ b) (hs : 0 ≤ s) :
    b ^ (-s) ≤ a ^ (-s) := by
  rw [Real.rpow_neg (ha.trans_le hab).le, Real.rpow_neg ha.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos ha s) (Real.rpow_le_rpow ha.le hab hs)

private lemma nat_prod_dvd_of_pairwise_coprime_anat {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hcop : (s : Set ι).Pairwise fun i j ↦ Nat.Coprime (f i) (f j)) {n : ℕ}
    (hdvd : ∀ i ∈ s, f i ∣ n) : (∏ i ∈ s, f i) ∣ n := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop_a : Nat.Coprime (f a) (∏ i ∈ s, f i) :=
      Nat.Coprime.prod_right fun i hi ↦
        hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) (fun h ↦ ha (h ▸ hi))
    exact hcop_a.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih (hcop.mono (Finset.subset_insert a s)) fun i hi ↦ hdvd i (Finset.mem_insert_of_mem hi))

private lemma r_decomp_inj {U P_fixed R : Finset ℕ} (hU : ∀ u ∈ U, 1 ≤ u)
    (hR : ∀ p ∈ R, p.Prime) (hU_pf : ∀ u ∈ U, u.primeFactors ⊆ P_fixed ∪ R)
    {f : ℕ → ℕ} (hconst : ∀ q ∈ P_fixed, ∀ u ∈ U, padicValNat q u = f q) (r₀ : ℕ → ℕ) :
    ∀ u₁ ∈ U, ∀ u₂ ∈ U,
      (∏ p ∈ R, p ^ (padicValNat p u₁ - r₀ p)) = (∏ p ∈ R, p ^ (padicValNat p u₂ - r₀ p)) →
      (∏ p ∈ R, p ^ (r₀ p - padicValNat p u₁)) = (∏ p ∈ R, p ^ (r₀ p - padicValNat p u₂)) →
      u₁ = u₂ := by
  intro u₁ hu₁ u₂ hu₂ hp1 hp2
  refine nat_eq_of_padicValNat_eq (by have := hU u₁ hu₁; omega)
    (by have := hU u₂ hu₂; omega) fun q hq ↦ ?_
  by_cases hqPf : q ∈ P_fixed
  · rw [hconst q hqPf u₁ hu₁, hconst q hqPf u₂ hu₂]
  · by_cases hqR : q ∈ R
    · have hpos := congrArg (padicValNat q) hp1
      have hneg := congrArg (padicValNat q) hp2
      simp only [padicValNat_prod_prime_pow hR _ hq, hqR, ↓reduceIte] at hpos hneg
      omega
    · have hnp1 : q ∉ u₁.primeFactors := fun h ↦
        (Finset.mem_union.mp (hU_pf u₁ hu₁ h)).elim hqPf hqR
      have hnp2 : q ∉ u₂.primeFactors := fun h ↦
        (Finset.mem_union.mp (hU_pf u₂ hu₂ h)).elim hqPf hqR
      rw [padicValNat_eq_zero_of_not_mem_primeFactors hq (hU u₁ hu₁) hnp1,
        padicValNat_eq_zero_of_not_mem_primeFactors hq (hU u₂ hu₂) hnp2]

private lemma r_decomp_bd {U R : Finset ℕ} (hU : ∀ u ∈ U, 1 ≤ u)
    (hR : ∀ p ∈ R, p.Prime) (r₀ : ℕ → ℕ) : ∀ u ∈ U,
    1 ≤ (∏ p ∈ R, p ^ (padicValNat p u - r₀ p)) ∧
    1 ≤ (∏ p ∈ R, p ^ (r₀ p - padicValNat p u)) ∧
    (∏ p ∈ R, p ^ (r₀ p - padicValNat p u)) ∣ ∏ p ∈ R, p ^ r₀ p ∧
    ∀ p ∈ R, 1 ≤ r₀ p → p ∈ u.primeFactors ∪ (∏ p ∈ R, p ^ (r₀ p - padicValNat p u)).primeFactors :=
  fun u hu ↦ by
  refine ⟨Finset.prod_pos fun p hp ↦ pow_pos (hR p hp).pos _,
    Finset.prod_pos fun p hp ↦ pow_pos (hR p hp).pos _,
    Finset.prod_dvd_prod_of_dvd _ _ (fun p _ ↦ Nat.pow_dvd_pow p (Nat.sub_le _ _)), ?_⟩
  intro p hp hr0
  by_cases hup : padicValNat p u = 0
  · refine Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hR p hp, ?_, ?_⟩)
    · have hdvd := Finset.dvd_prod_of_mem (fun q ↦ q ^ (r₀ q - padicValNat q u)) hp
      rw [hup, Nat.sub_zero] at hdvd
      exact (dvd_pow_self p (by omega)).trans hdvd
    · exact (Finset.prod_pos fun q hq ↦ pow_pos (hR q hq).pos _).ne'
  · refine Finset.mem_union_left _
      (Nat.mem_primeFactors.mpr ⟨hR p hp, ?_, by have := hU u hu; omega⟩)
    exact Nat.dvd_of_factorization_pos (by
      rw [← padicValNat_eq_factorization_anat (hR p hp)]; omega)

private lemma div_gcd_eq_of_decomp {P_fixed R : Finset ℕ} (hPf : ∀ p ∈ P_fixed, p.Prime)
    (hRp : ∀ p ∈ R, p.Prime) (hDisj : Disjoint P_fixed R) {f₁ f₂ r₀ : ℕ → ℕ}
    {a m n u₁ u₂ : ℕ} (hu₁ : 1 ≤ u₁) (hu₂ : 1 ≤ u₂) (ha : 1 ≤ a) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (ha_eq : a = ∏ q ∈ P_fixed, q ^ (f₁ q - f₂ q))
    (hm_eq : m = ∏ p ∈ R, p ^ (padicValNat p u₁ - r₀ p))
    (hn_eq : n = ∏ p ∈ R, p ^ (r₀ p - padicValNat p u₂))
    (hu₁_pf : u₁.primeFactors ⊆ P_fixed ∪ R)
    (hc1 : ∀ q ∈ P_fixed, padicValNat q u₁ = f₁ q)
    (hc2 : ∀ q ∈ P_fixed, padicValNat q u₂ = f₂ q)
    (hnb : ∀ p ∈ R, ¬ (padicValNat p u₁ ≠ r₀ p ∧ padicValNat p u₂ ≠ r₀ p)) :
    a * m * n = u₁ / Nat.gcd u₁ u₂ := by
  have hg_pos : 0 < Nat.gcd u₁ u₂ := Nat.gcd_pos_of_pos_left u₂ hu₁
  have hq1_ne : u₁ / Nat.gcd u₁ u₂ ≠ 0 := (Nat.div_pos (Nat.gcd_le_left u₂ hu₁) hg_pos).ne'
  have hl_ne : a * m * n ≠ 0 := by positivity
  refine nat_eq_of_padicValNat_eq hl_ne hq1_ne fun q hq ↦ ?_
  have ha_ne : a ≠ 0 := Nat.ne_of_gt ha
  have hm_ne : m ≠ 0 := Nat.ne_of_gt hm
  have hn_ne : n ≠ 0 := Nat.ne_of_gt hn
  rw [padicValNat_mul_anat hq (mul_ne_zero ha_ne hm_ne) hn_ne,
    padicValNat_mul_anat hq ha_ne hm_ne, ha_eq, hm_eq, hn_eq]
  have hu₁_eq : u₁ = Nat.gcd u₁ u₂ * (u₁ / Nat.gcd u₁ u₂) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left u₁ u₂)).symm
  have hv_val : padicValNat q u₁ =
      padicValNat q (Nat.gcd u₁ u₂) + padicValNat q (u₁ / Nat.gcd u₁ u₂) := by
    conv_lhs => rw [hu₁_eq]
    exact padicValNat_mul_anat hq hg_pos.ne' hq1_ne
  have hg_val : padicValNat q (Nat.gcd u₁ u₂) = min (padicValNat q u₁) (padicValNat q u₂) :=
    padicValNat_gcd_anat hq (by omega) (by omega)
  rw [padicValNat_prod_prime_pow hPf _ hq, padicValNat_prod_prime_pow hRp _ hq,
    padicValNat_prod_prime_pow hRp _ hq]
  by_cases hqPf : q ∈ P_fixed
  · have hqR : q ∉ R := Finset.disjoint_left.mp hDisj hqPf
    simp only [hqPf, ↓reduceIte, hqR, add_zero]
    rw [hc1 q hqPf] at hv_val hg_val
    rw [hc2 q hqPf] at hg_val
    omega
  · by_cases hqR : q ∈ R
    · have hnb_q := hnb q hqR
      simp only [hqPf, ↓reduceIte, hqR, zero_add]; omega
    · have hnp1 : q ∉ u₁.primeFactors := fun h ↦
        (Finset.mem_union.mp (hu₁_pf h)).elim hqPf hqR
      have hv0 := padicValNat_eq_zero_of_not_mem_primeFactors hq hu₁ hnp1
      simp only [hqPf, ↓reduceIte, hqR]; omega

/-! ### Section 2: Kept-Edge Dyadic-Box Leaf Compression -/

/-- Kept-edge dyadic compression bound on a single leaf `(V_L, W_L)` where valuations on
`P_fixed` are constant (`f_L`, `f_R`) and primes in `R` satisfy concentration/no-doubly-bad
conditions. -/
theorem leaf_kept_edgeMass_le {V_L W_L : Finset ℕ} {E_L : Finset (ℕ × ℕ)}
    (hV : ∀ v ∈ V_L, 1 ≤ v) (hW : ∀ w ∈ W_L, 1 ≤ w) (hE : E_L ⊆ V_L ×ˢ W_L)
    {ψ : ℕ → ℝ} (hψV : ∀ v ∈ V_L, 0 ≤ ψ v) (hψW : ∀ w ∈ W_L, 0 ≤ ψ w)
    {P_fixed R : Finset ℕ} (hPf : ∀ p ∈ P_fixed, p.Prime)
    (hR : ∀ p ∈ R, p.Prime ∧ 10 ^ 200 ≤ p) (hDisj : Disjoint P_fixed R)
    (hV_pf : ∀ v ∈ V_L, v.primeFactors ⊆ P_fixed ∪ R)
    (hW_pf : ∀ w ∈ W_L, w.primeFactors ⊆ P_fixed ∪ R)
    (f_L f_R r₀ : ℕ → ℕ)
    (hconst : ∀ q ∈ P_fixed,
      (∀ v ∈ V_L, padicValNat q v = f_L q) ∧ (∀ w ∈ W_L, padicValNat q w = f_R q))
    {t : ℝ} (ht : 2 * (30 / Real.log 2 + 1 / 2 + 1) + 80 ≤ t)
    (hE_kept : ∀ e ∈ E_L,
      (∀ p ∈ R, ¬ (padicValNat p e.1 ≠ r₀ p ∧ padicValNat p e.2 ≠ r₀ p)) ∧
      t / 2 ≤ ∑ p ∈ P_fixed.filter (fun (p : ℕ) ↦ overlapCutoff ψ e.1 e.2 < (p : ℝ) ∧
        padicValNat p e.1 ≠ padicValNat p e.2), (1 : ℝ) / (p : ℝ)) :
    let a_L := ∏ q ∈ P_fixed, q ^ (f_L q - f_R q)
    let b_L := ∏ q ∈ P_fixed, q ^ (f_R q - f_L q)
    ∑ e ∈ E_L, duffinWeight ψ e.1 * duffinWeight ψ e.2 ≤
      20480 * Real.exp (-(Real.log 2 / 40) *
          Real.exp (t / 2 - (30 / Real.log 2 + 1 / 2 + 1))) *
        (∑ v ∈ V_L, duffinWeight ψ v) ^ (3 / 5 : ℝ) *
        (∑ w ∈ W_L, duffinWeight ψ w) ^ (3 / 5 : ℝ) *
        ((a_L : ℝ) * (b_L : ℝ)) ^ (-(7 / 20 : ℝ)) := by
  classical
  intro a_L b_L
  let μ : ℕ → ℝ := duffinWeight ψ
  have hμV : ∀ v ∈ V_L, 0 ≤ μ v := fun v hv ↦ duffinWeight_nonneg (hψV v hv)
  have hμW : ∀ w ∈ W_L, 0 ≤ μ w := fun w hw ↦ duffinWeight_nonneg (hψW w hw)
  have haL_pos : 1 ≤ a_L := Finset.prod_pos fun q hq ↦ pow_pos (hPf q hq).pos _
  have hbL_pos : 1 ≤ b_L := Finset.prod_pos fun q hq ↦ pow_pos (hPf q hq).pos _
  let mPos : ℕ → ℕ := fun v ↦ ∏ p ∈ R, p ^ (padicValNat p v - r₀ p)
  let mNeg : ℕ → ℕ := fun v ↦ ∏ p ∈ R, p ^ (r₀ p - padicValNat p v)
  let nPos : ℕ → ℕ := fun w ↦ ∏ p ∈ R, p ^ (padicValNat p w - r₀ p)
  let nNeg : ℕ → ℕ := fun w ↦ ∏ p ∈ R, p ^ (r₀ p - padicValNat p w)
  have hRp : ∀ p ∈ R, p.Prime := fun p hp ↦ (hR p hp).1
  have hm_inj : ∀ v₁ ∈ V_L, ∀ v₂ ∈ V_L, mPos v₁ = mPos v₂ → mNeg v₁ = mNeg v₂ → v₁ = v₂ :=
    r_decomp_inj hV hRp hV_pf (fun q hq v hv ↦ (hconst q hq).1 v hv) r₀
  have hn_inj : ∀ w₁ ∈ W_L, ∀ w₂ ∈ W_L, nPos w₁ = nPos w₂ → nNeg w₁ = nNeg w₂ → w₁ = w₂ :=
    r_decomp_inj hW hRp hW_pf (fun q hq w hw ↦ (hconst q hq).2 w hw) r₀
  have hm_bd := r_decomp_bd hV hRp r₀
  have hn_bd := r_decomp_bd hW hRp r₀
  have hdiv_eq : ∀ e ∈ E_L,
      a_L * mPos e.1 * nNeg e.2 = e.1 / Nat.gcd e.1 e.2 ∧
      b_L * mNeg e.1 * nPos e.2 = e.2 / Nat.gcd e.1 e.2 := by
    intro e he
    have heVW := Finset.mem_product.mp (hE he)
    have hno_both := (hE_kept e he).1
    refine ⟨div_gcd_eq_of_decomp hPf hRp hDisj (hV e.1 heVW.1) (hW e.2 heVW.2) haL_pos
        (hm_bd e.1 heVW.1).1 (hn_bd e.2 heVW.2).2.1 rfl rfl rfl (hV_pf e.1 heVW.1)
        (fun q hq ↦ (hconst q hq).1 e.1 heVW.1) (fun q hq ↦ (hconst q hq).2 e.2 heVW.2)
        hno_both, ?_⟩
    rw [Nat.gcd_comm e.1 e.2, mul_right_comm b_L (mNeg e.1) (nPos e.2)]
    exact div_gcd_eq_of_decomp hPf hRp hDisj (hW e.2 heVW.2) (hV e.1 heVW.1) hbL_pos
      (hn_bd e.2 heVW.2).1 (hm_bd e.1 heVW.1).2.1 rfl rfl rfl (hW_pf e.2 heVW.2)
      (fun q hq ↦ (hconst q hq).2 e.2 heVW.2) (fun q hq ↦ (hconst q hq).1 e.1 heVW.1)
      fun p hp h ↦ hno_both p hp ⟨h.2, h.1⟩
  have hE_box_gen : ∀ e ∈ E_L, ∀ {D : ℝ}, overlapCutoff ψ e.1 e.2 ≤ D →
      (a_L : ℝ) * (mPos e.1 : ℝ) * (((e.2 : ℝ) / (e.2.totient : ℝ) * μ e.2) *
        (nNeg e.2 : ℝ)) ≤ D ∧
      (b_L : ℝ) * (((e.1 : ℝ) / (e.1.totient : ℝ) * μ e.1) * (mNeg e.1 : ℝ)) *
        (nPos e.2 : ℝ) ≤ D := fun e he D hD ↦ by
    have heVW := Finset.mem_product.mp (hE he)
    have he1_pos : 1 ≤ e.1 := hV e.1 heVW.1
    have he2_pos : 1 ≤ e.2 := hW e.2 heVW.2
    have h1_ne : (e.1 : ℝ) ≠ 0 := by exact_mod_cast (by omega : e.1 ≠ 0)
    have h2_ne : (e.2 : ℝ) ≠ 0 := by exact_mod_cast (by omega : e.2 ≠ 0)
    have ht1_ne : (e.1.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr he1_pos).ne'
    have ht2_ne : (e.2.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr he2_pos).ne'
    have hμ1_eq : (e.1 : ℝ) / (e.1.totient : ℝ) * μ e.1 = ψ e.1 := by
      dsimp only [μ]
      rw [duffinWeight_eq]
      field_simp [h1_ne, ht1_ne]
    have hμ2_eq : (e.2 : ℝ) / (e.2.totient : ℝ) * μ e.2 = ψ e.2 := by
      dsimp only [μ]
      rw [duffinWeight_eq]
      field_simp [h2_ne, ht2_ne]
    have hg_ne : (Nat.gcd e.1 e.2 : ℝ) ≠ 0 :=
      by exact_mod_cast (Nat.gcd_pos_of_pos_left e.2 he1_pos).ne'
    have hdiv1 : ((e.1 / Nat.gcd e.1 e.2 : ℕ) : ℝ) = (e.1 : ℝ) / (Nat.gcd e.1 e.2 : ℝ) := by
      rw [Nat.cast_div (Nat.gcd_dvd_left e.1 e.2) hg_ne]
    have hdiv2 : ((e.2 / Nat.gcd e.1 e.2 : ℕ) : ℝ) = (e.2 : ℝ) / (Nat.gcd e.1 e.2 : ℝ) := by
      rw [Nat.cast_div (Nat.gcd_dvd_right e.1 e.2) hg_ne]
    obtain ⟨hd1, hd2⟩ := hdiv_eq e he
    have hd1R : (a_L : ℝ) * (mPos e.1 : ℝ) * (nNeg e.2 : ℝ) =
        (e.1 : ℝ) / (Nat.gcd e.1 e.2 : ℝ) := by
      have := congrArg ((↑) : ℕ → ℝ) hd1
      push_cast at this
      exact this.trans hdiv1
    have hd2R : (b_L : ℝ) * (mNeg e.1 : ℝ) * (nPos e.2 : ℝ) =
        (e.2 : ℝ) / (Nat.gcd e.1 e.2 : ℝ) := by
      have := congrArg ((↑) : ℕ → ℝ) hd2
      push_cast at this
      exact this.trans hdiv2
    constructor
    · calc (a_L : ℝ) * (mPos e.1 : ℝ) * (((e.2 : ℝ) / (e.2.totient : ℝ) * μ e.2) *
              (nNeg e.2 : ℝ))
          = ((a_L : ℝ) * (mPos e.1 : ℝ) * (nNeg e.2 : ℝ)) * ψ e.2 := by rw [hμ2_eq]; ring
        _ = (e.1 : ℝ) * ψ e.2 / (Nat.gcd e.1 e.2 : ℝ) := by rw [hd1R]; ring
        _ ≤ overlapCutoff ψ e.1 e.2 := by
            rw [overlapCutoff_eq]
            exact div_le_div_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
        _ ≤ D := hD
    · calc (b_L : ℝ) * (((e.1 : ℝ) / (e.1.totient : ℝ) * μ e.1) * (mNeg e.1 : ℝ)) *
              (nPos e.2 : ℝ)
          = ((b_L : ℝ) * (mNeg e.1 : ℝ) * (nPos e.2 : ℝ)) * ψ e.1 := by rw [hμ1_eq]; ring
        _ = (e.2 : ℝ) * ψ e.1 / (Nat.gcd e.1 e.2 : ℝ) := by rw [hd2R]; ring
        _ ≤ overlapCutoff ψ e.1 e.2 := by
            rw [overlapCutoff_eq]
            exact div_le_div_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)
        _ ≤ D := hD
  let M_c : ℝ := 30 / Real.log 2 + 1 / 2 + 1
  let expTerm : ℝ := Real.exp (-(Real.log 2 / 40) * Real.exp (t / 2 - M_c))
  have hab_core : ∀ {D_hi D_lo : ℝ}, 1 / 2 ≤ D_hi → (D_hi = 1 / 2 ∨ D_hi / 2 ≤ D_lo) →
      (∃ e ∈ E_L, D_lo ≤ overlapCutoff ψ e.1 e.2 ∧ overlapCutoff ψ e.1 e.2 ≤ D_hi) →
      ((a_L : ℝ) * (b_L : ℝ)) ^ (-(1 / 20 : ℝ)) ≤
        (2 / D_hi) * (2 : ℝ) ^ (1 / 40 : ℝ) * expTerm :=
      fun {D_hi D_lo} hDhi hDlo ⟨e₀, he₀, hlo, hhi⟩ ↦ by
    let F := P_fixed.filter (fun (p : ℕ) ↦ overlapCutoff ψ e₀.1 e₀.2 < (p : ℝ) ∧
      padicValNat p e₀.1 ≠ padicValNat p e₀.2)
    have hF_sum : t / 2 ≤ ∑ p ∈ F, (1 : ℝ) / (p : ℝ) := (hE_kept e₀ he₀).2
    have hF_pr : ∀ p ∈ F, p.Prime := fun p hp ↦ hPf p (Finset.mem_filter.mp hp).1
    have hF_dvd : ∏ p ∈ F, p ∣ a_L * b_L := by
      refine nat_prod_dvd_of_pairwise_coprime_anat F id ?_ fun p hp ↦ ?_
      · intro p₁ hp₁ p₂ hp₂ hne
        exact (Nat.coprime_primes (hF_pr p₁ hp₁) (hF_pr p₂ hp₂)).mpr hne
      · have hpPf := (Finset.mem_filter.mp hp).1
        have hne := (Finset.mem_filter.mp hp).2.2
        have heVW := Finset.mem_product.mp (hE he₀)
        rw [(hconst p hpPf).1 e₀.1 heVW.1, (hconst p hpPf).2 e₀.2 heVW.2] at hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hp_dvd : p ∣ b_L :=
            (dvd_pow_self p (by omega : f_R p - f_L p ≠ 0)).trans (Finset.dvd_prod_of_mem _ hpPf)
          exact dvd_mul_of_dvd_right hp_dvd a_L
        · have hp_dvd : p ∣ a_L :=
            (dvd_pow_self p (by omega : f_L p - f_R p ≠ 0)).trans (Finset.dvd_prod_of_mem _ hpPf)
          exact dvd_mul_of_dvd_left hp_dvd b_L
    have hab_ge_prod : (∏ p ∈ F, (p : ℝ)) ≤ (a_L : ℝ) * (b_L : ℝ) := by
      rw [← Nat.cast_prod, ← Nat.cast_mul]
      exact Nat.cast_le.mpr (Nat.le_of_dvd (mul_pos haL_pos hbL_pos) hF_dvd)
    have hF_card : 40 ≤ F.card := by
      have hhalf : ∑ p ∈ F, (1 : ℝ) / (p : ℝ) ≤ (F.card : ℝ) / 2 := by
        calc ∑ p ∈ F, (1 : ℝ) / (p : ℝ)
            ≤ ∑ _p ∈ F, (1 / 2 : ℝ) := Finset.sum_le_sum fun p hp ↦
              one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (hF_pr p hp).two_le)
          _ = (F.card : ℝ) / 2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      have hcardR : (40 : ℝ) ≤ (F.card : ℝ) := by
        have h30 : (0 : ℝ) < 30 / Real.log 2 + 1 / 2 + 1 := by positivity
        linarith
      exact_mod_cast hcardR
    have hD_pow : (D_hi / 2) ^ (40 : ℕ) ≤ (a_L : ℝ) * (b_L : ℝ) := by
      have hterm : ∀ p ∈ F, max (1 : ℝ) (D_hi / 2) ≤ (p : ℝ) := fun p hp ↦ by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hF_pr p hp).two_le
        have hp_gt := (Finset.mem_filter.mp hp).2.1
        rcases hDlo with rfl | hDlo'
        · exact max_le (by linarith) (by linarith)
        · exact max_le (by linarith) (by linarith)
      have hprod_ge : (max (1 : ℝ) (D_hi / 2)) ^ F.card ≤ ∏ p ∈ F, (p : ℝ) := by
        calc (max (1 : ℝ) (D_hi / 2)) ^ F.card
            = ∏ _p ∈ F, max (1 : ℝ) (D_hi / 2) := (Finset.prod_const _).symm
          _ ≤ ∏ p ∈ F, (p : ℝ) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hterm
      have h40 : (D_hi / 2) ^ (40 : ℕ) ≤ (max (1 : ℝ) (D_hi / 2)) ^ F.card :=
        (pow_le_pow_left₀ (by positivity) (le_max_right _ _) 40).trans
          (pow_le_pow_right₀ (le_max_left _ _) hF_card)
      exact h40.trans (hprod_ge.trans hab_ge_prod)
    have hF_ne : F.Nonempty := Finset.card_pos.mp (by omega)
    let p_max : ℕ := F.sup id
    have hp_max_mem : p_max ∈ F := by
      obtain ⟨q, hq, hq_eq⟩ := F.exists_mem_eq_sup hF_ne id
      change p_max = q at hq_eq
      rwa [hq_eq]
    have hp_max_ge2 : 2 ≤ p_max := (hF_pr p_max hp_max_mem).two_le
    have hMert := sum_primes_lt_one_div_le hF_pr (w := 2) (z := (p_max : ℝ) + 1)
      (by norm_num) (by linarith [show (2 : ℝ) ≤ (p_max : ℝ) from by exact_mod_cast hp_max_ge2])
      fun p hp ↦ ⟨by exact_mod_cast (hF_pr p hp).two_le,
        by exact_mod_cast Nat.lt_succ_of_le (Finset.le_sup (f := id) hp)⟩
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hp_max_le : (p_max : ℝ) ≤ (a_L : ℝ) * (b_L : ℝ) := by
      have hp_dvd : p_max ∣ a_L * b_L := (Finset.dvd_prod_of_mem _ hp_max_mem).trans hF_dvd
      exact_mod_cast Nat.le_of_dvd (mul_pos haL_pos hbL_pos) hp_dvd
    have hz_ge : Real.exp (Real.log 2 * Real.exp (t / 2 - M_c)) ≤ (p_max : ℝ) + 1 := by
      have hlog_le : t / 2 - M_c ≤ Real.log (Real.log ((p_max : ℝ) + 1) / Real.log 2) := by
        dsimp only [M_c]; linarith
      have h1 := Real.exp_le_exp.mpr hlog_le
      have hlogz_pos : 0 < Real.log ((p_max : ℝ) + 1) :=
        Real.log_pos (by linarith [show (2 : ℝ) ≤ (p_max : ℝ) from by exact_mod_cast hp_max_ge2])
      rw [Real.exp_log (div_pos hlogz_pos hlog2_pos)] at h1
      have h2 := (le_div_iff₀ hlog2_pos).mp h1
      have h3 := Real.exp_le_exp.mpr h2
      have hp1 : 0 < (p_max : ℝ) + 1 := by positivity
      rwa [Real.exp_log hp1, mul_comm] at h3
    have hab_exp : Real.exp (Real.log 2 * Real.exp (t / 2 - M_c)) / 2 ≤ (a_L : ℝ) * (b_L : ℝ) := by
      have hp2R : (2 : ℝ) ≤ (p_max : ℝ) := by exact_mod_cast hp_max_ge2
      linarith
    have hsq_ge : (D_hi / 2) ^ (40 : ℕ) *
        (Real.exp (Real.log 2 * Real.exp (t / 2 - M_c)) / 2) ≤ ((a_L : ℝ) * (b_L : ℝ)) ^ 2 := by
      rw [sq]; exact mul_le_mul hD_pow hab_exp (by positivity) (by positivity)
    have hrpow40 :=
      rpow_neg_le_of_le_anat (by positivity) hsq_ge (by norm_num : (0 : ℝ) ≤ 1 / 40)
    have hab_pos : 0 < (a_L : ℝ) * (b_L : ℝ) := by positivity
    have hLHS_eq : (((a_L : ℝ) * (b_L : ℝ)) ^ (2 : ℕ)) ^ (-(1 / 40 : ℝ)) =
        ((a_L : ℝ) * (b_L : ℝ)) ^ (-(1 / 20 : ℝ)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hab_pos.le]; norm_num
    have hD_inv : ((D_hi / 2) ^ (40 : ℕ)) ^ (-(1 / 40 : ℝ)) = 2 / D_hi := by
      rw [← Real.rpow_natCast (D_hi / 2) 40, ← Real.rpow_mul (by positivity)]
      push_cast
      rw [show (40 : ℝ) * -(1 / 40 : ℝ) = -1 by norm_num, Real.rpow_neg_one, inv_div]
    have hexp_half : (Real.exp (Real.log 2 * Real.exp (t / 2 - M_c)) / 2) ^ (-(1 / 40 : ℝ)) =
        (2 : ℝ) ^ (1 / 40 : ℝ) * expTerm := by
      rw [div_eq_mul_inv, Real.mul_rpow (Real.exp_pos _).le (by norm_num),
        ← Real.exp_mul, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
      have hexp_eq : Real.exp (Real.log 2 * Real.exp (t / 2 - M_c) * -(1 / 40 : ℝ)) = expTerm := by
        dsimp only [expTerm]; congr 1; ring
      rw [hexp_eq, mul_comm]
    rw [hLHS_eq] at hrpow40
    conv_rhs at hrpow40 => rw [Real.mul_rpow (by positivity) (by positivity), hD_inv, hexp_half]
    exact hrpow40.trans_eq (by ring)
  by_cases hE_empty : E_L = ∅
  · rw [hE_empty, Finset.sum_empty]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (Real.rpow_nonneg (Finset.sum_nonneg hμV) _))
      (Real.rpow_nonneg (Finset.sum_nonneg hμW) _))
      (Real.rpow_nonneg (by positivity) _)
  · have hE_ne : E_L.Nonempty := Finset.ne_empty_iff_nonempty.mp hE_empty
    let D_max : ℝ := E_L.sup' hE_ne (fun e ↦ overlapCutoff ψ e.1 e.2)
    let K_max : ℕ := Nat.ceil (max 1 (2 * D_max))
    let D_of : ℕ → ℝ := fun k ↦ if k = 0 then 1 / 2 else (2 : ℝ) ^ (k - 1)
    let E_bin : ℕ → Finset (ℕ × ℕ) := fun k ↦
      if k = 0 then E_L.filter (fun e ↦ overlapCutoff ψ e.1 e.2 ≤ 1 / 2)
      else E_L.filter (fun e ↦ (2 : ℝ) ^ (k - 1) / 2 < overlapCutoff ψ e.1 e.2 ∧
        overlapCutoff ψ e.1 e.2 ≤ (2 : ℝ) ^ (k - 1))
    have hK_cov : E_L ⊆ (Finset.range (K_max + 2)).biUnion E_bin := by
      intro e he
      have heVW := Finset.mem_product.mp (hE he)
      have hDe_nn : 0 ≤ overlapCutoff ψ e.1 e.2 :=
        overlapCutoff_nonneg (Or.inr (hψW e.2 heVW.2))
      rcases le_or_gt (overlapCutoff ψ e.1 e.2) (1 / 2 : ℝ) with h0 | hgt
      · refine Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
        simpa [E_bin, he] using h0
      · have hle_max : overlapCutoff ψ e.1 e.2 ≤ D_max :=
          Finset.le_sup' (fun x ↦ overlapCutoff ψ x.1 x.2) he
        let m : ℕ := Int.toNat ⌈Real.logb 2 (overlapCutoff ψ e.1 e.2)⌉
        have hm_cast : (m : ℝ) = ⌈Real.logb 2 (overlapCutoff ψ e.1 e.2)⌉ := by
          have hlog_gt : (-1 : ℝ) < Real.logb 2 (overlapCutoff ψ e.1 e.2) := by
            have := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num) hgt
            rwa [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
              Real.logb_rpow (by norm_num) (by norm_num)] at this
          have hceil_nn : (0 : ℤ) ≤ ⌈Real.logb 2 (overlapCutoff ψ e.1 e.2)⌉ := by
            by_contra hneg
            have hle_m1 : ⌈Real.logb 2 (overlapCutoff ψ e.1 e.2)⌉ ≤ -1 := by omega
            have h1 : Real.logb 2 (overlapCutoff ψ e.1 e.2) ≤ -1 :=
              (Int.le_ceil _).trans (by exact_mod_cast hle_m1)
            linarith
          dsimp only [m]
          exact_mod_cast Int.toNat_of_nonneg hceil_nn
        have hhi2 : overlapCutoff ψ e.1 e.2 ≤ (2 : ℝ) ^ m := by
          have h1 := Int.le_ceil (Real.logb 2 (overlapCutoff ψ e.1 e.2))
          rw [← hm_cast] at h1
          have h2 := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by linarith)).mp h1
          simpa [Real.rpow_natCast] using h2
        have hlo2 : (2 : ℝ) ^ m / 2 < overlapCutoff ψ e.1 e.2 := by
          by_cases hm0 : m = 0
          · rw [hm0, pow_zero]; linarith
          · have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
            have h1 : (m : ℝ) - 1 < Real.logb 2 (overlapCutoff ψ e.1 e.2) := by
              have := Int.ceil_lt_add_one (Real.logb 2 (overlapCutoff ψ e.1 e.2))
              rw [← hm_cast] at this; linarith
            have h2 := (Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) (by linarith)).mp h1
            have hsub : ((m : ℝ) - 1) = ((m - 1 : ℕ) : ℝ) := by
              rw [Nat.cast_sub hm_pos, Nat.cast_one]
            rw [hsub, Real.rpow_natCast] at h2
            have hpow : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
              conv_lhs => rw [show m = m - 1 + 1 by omega, pow_succ']
            linarith
        have hm_lt : m + 1 < K_max + 2 := by
          have h2m_lt : (2 : ℝ) ^ m < 2 * D_max := by linarith
          have hm_le_2m : (m : ℝ) ≤ (2 : ℝ) ^ m := by
            exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 2)).le
          have hK : max 1 (2 * D_max) ≤ (K_max : ℝ) := Nat.le_ceil _
          have hm_ltR : (m : ℝ) < (K_max : ℝ) := hm_le_2m.trans_lt (h2m_lt.trans_le
            ((le_max_right (1 : ℝ) (2 * D_max)).trans hK))
          exact_mod_cast (by linarith : (m : ℝ) + 1 < (K_max : ℝ) + 2)
        refine Finset.mem_biUnion.mpr ⟨m + 1, Finset.mem_range.mpr hm_lt, ?_⟩
        simp only [E_bin, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, Finset.mem_filter]
        exact ⟨he, hlo2, hhi2⟩
    have hbin_bd : ∀ k ∈ Finset.range (K_max + 2),
        ∑ e ∈ E_bin k, μ e.1 * μ e.2 ≤
          1280 * expTerm * (D_of k) ^ (-(1 / 5 : ℝ)) *
            (∑ v ∈ V_L, μ v) ^ (3 / 5 : ℝ) * (∑ w ∈ W_L, μ w) ^ (3 / 5 : ℝ) *
            ((a_L : ℝ) * (b_L : ℝ)) ^ (-(7 / 20 : ℝ)) := fun k _ ↦ by
      by_cases hbk : (E_bin k).Nonempty
      · have hE_bin_sub : E_bin k ⊆ E_L := by
          dsimp only [E_bin]
          split_ifs <;> exact Finset.filter_subset _ _
        have hDof_ge : 1 / 2 ≤ D_of k := by
          dsimp only [D_of]
          split_ifs with hk0
          · exact le_rfl
          · exact le_trans (by norm_num) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
        have hE_bin_box := dyadicBox_bilinear_bound hV hW (hE_bin_sub.trans hE) hμV hμW hR r₀
          hm_inj hn_inj hm_bd hn_bd haL_pos hbL_pos hDof_ge (fun e he ↦ by
            apply hE_box_gen e (hE_bin_sub he)
            dsimp only [E_bin, D_of] at he ⊢
            split_ifs at he ⊢ with hk0
            · exact (Finset.mem_filter.mp he).2
            · exact (Finset.mem_filter.mp he).2.2)
        have hcore := hab_core (D_hi := D_of k) (D_lo := if k = 0 then 0 else D_of k / 2)
          hDof_ge (by
            by_cases hk0 : k = 0
            · left; simp [D_of, hk0]
            · right; simp [hk0]) (by
            obtain ⟨e₀, he₀⟩ := hbk
            have he₀L : e₀ ∈ E_L := hE_bin_sub he₀
            refine ⟨e₀, he₀L, ?_, ?_⟩
            · dsimp only [E_bin, D_of] at he₀ ⊢
              split_ifs at he₀ ⊢ with hk0
              · have heVW := Finset.mem_product.mp (hE he₀L)
                exact overlapCutoff_nonneg (Or.inr (hψW e₀.2 heVW.2))
              · exact (Finset.mem_filter.mp he₀).2.1.le
            · dsimp only [E_bin, D_of] at he₀ ⊢
              split_ifs at he₀ ⊢ with hk0
              · exact (Finset.mem_filter.mp he₀).2
              · exact (Finset.mem_filter.mp he₀).2.2)
        have h240 : (2 : ℝ) ^ (1 / 40 : ℝ) ≤ 2 := by
          calc (2 : ℝ) ^ (1 / 40 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
        have hab_split : ((a_L : ℝ) * (b_L : ℝ)) ^ (-(2 / 5 : ℝ)) =
            ((a_L : ℝ) * (b_L : ℝ)) ^ (-(1 / 20 : ℝ)) *
              ((a_L : ℝ) * (b_L : ℝ)) ^ (-(7 / 20 : ℝ)) := by
          rw [← Real.rpow_add (by positivity)]; congr 1; norm_num
        have hD_prod : (D_of k) ^ (4 / 5 : ℝ) * (2 / D_of k) = 2 * (D_of k) ^ (-(1 / 5 : ℝ)) := by
          have hD_pos : 0 < D_of k := by linarith
          calc (D_of k) ^ (4 / 5 : ℝ) * (2 / D_of k)
              = 2 * ((D_of k) ^ (4 / 5 : ℝ) * (D_of k) ^ (-1 : ℝ)) := by
                rw [Real.rpow_neg_one]; ring
            _ = 2 * (D_of k) ^ (-(1 / 5 : ℝ)) := by
                rw [← Real.rpow_add hD_pos]; congr 2; norm_num
        have hle : ((a_L : ℝ) * (b_L : ℝ)) ^ (-(1 / 20 : ℝ)) ≤ (2 / D_of k) * 2 * expTerm :=
          hcore.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h240 (by positivity)) (Real.exp_pos _).le)
        calc ∑ e ∈ E_bin k, μ e.1 * μ e.2
            ≤ 320 * (D_of k) ^ (4 / 5 : ℝ) * (∑ v ∈ V_L, μ v) ^ (3 / 5 : ℝ) *
                (∑ w ∈ W_L, μ w) ^ (3 / 5 : ℝ) * ((a_L : ℝ) * (b_L : ℝ)) ^ (-(2 / 5 : ℝ)) :=
              hE_bin_box
          _ = 320 * (D_of k) ^ (4 / 5 : ℝ) * ((a_L : ℝ) * (b_L : ℝ)) ^ (-(1 / 20 : ℝ)) *
                ((∑ v ∈ V_L, μ v) ^ (3 / 5 : ℝ) * (∑ w ∈ W_L, μ w) ^ (3 / 5 : ℝ) *
                  ((a_L : ℝ) * (b_L : ℝ)) ^ (-(7 / 20 : ℝ))) := by
              rw [hab_split]; ring
          _ ≤ 320 * (D_of k) ^ (4 / 5 : ℝ) * ((2 / D_of k) * 2 * expTerm) *
                ((∑ v ∈ V_L, μ v) ^ (3 / 5 : ℝ) * (∑ w ∈ W_L, μ w) ^ (3 / 5 : ℝ) *
                  ((a_L : ℝ) * (b_L : ℝ)) ^ (-(7 / 20 : ℝ))) := by
              have hV_nn := Real.rpow_nonneg (Finset.sum_nonneg hμV) (3 / 5 : ℝ)
              have hW_nn := Real.rpow_nonneg (Finset.sum_nonneg hμW) (3 / 5 : ℝ)
              gcongr
          _ = 1280 * expTerm * (D_of k) ^ (-(1 / 5 : ℝ)) *
                (∑ v ∈ V_L, μ v) ^ (3 / 5 : ℝ) * (∑ w ∈ W_L, μ w) ^ (3 / 5 : ℝ) *
                ((a_L : ℝ) * (b_L : ℝ)) ^ (-(7 / 20 : ℝ)) := by
              rw [show 320 * (D_of k) ^ (4 / 5 : ℝ) * ((2 / D_of k) * 2 * expTerm) =
                640 * expTerm * ((D_of k) ^ (4 / 5 : ℝ) * (2 / D_of k)) by ring, hD_prod]; ring
      · rw [Finset.not_nonempty_iff_eq_empty.mp hbk, Finset.sum_empty]
        have hDof_nn : 0 ≤ D_of k := by dsimp only [D_of]; split_ifs <;> positivity
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
          (Real.rpow_nonneg hDof_nn _)) (Real.rpow_nonneg (Finset.sum_nonneg hμV) _))
          (Real.rpow_nonneg (Finset.sum_nonneg hμW) _)) (Real.rpow_nonneg (by positivity) _)
    have hD_sum : ∑ k ∈ Finset.range (K_max + 2), (D_of k) ^ (-(1 / 5 : ℝ)) ≤ 16 := by
      have hsplit : ∑ k ∈ Finset.range (K_max + 2), (D_of k) ^ (-(1 / 5 : ℝ)) =
          (D_of 0) ^ (-(1 / 5 : ℝ)) +
          ∑ j ∈ Finset.range (K_max + 1), ((2 : ℝ) ^ (-(1 / 5 : ℝ))) ^ j := by
        rw [Finset.sum_range_succ']
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [D_of, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 5 : ℝ))) j, ← Real.rpow_mul (by norm_num)]
        ring_nf
      have h0 : (D_of 0) ^ (-(1 / 5 : ℝ)) ≤ 2 := by
        have heq0 : (D_of 0) ^ (-(1 / 5 : ℝ)) = (2 : ℝ) ^ (1 / 5 : ℝ) := by
          dsimp only [D_of]
          rw [show (if (0 : ℕ) = 0 then (1 / 2 : ℝ) else 2 ^ (0 - 1)) = 1 / 2 from rfl,
            one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
        rw [heq0]
        exact (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by norm_num : (1 / 5 : ℝ) ≤ 1)).trans_eq (Real.rpow_one 2)
      have hr_lt : (2 : ℝ) ^ (-(1 / 5 : ℝ)) < 7 / 8 := by
        have hpow := Real.rpow_lt_rpow (by positivity) (by norm_num : ((8 / 7 : ℝ) ^ (5 : ℕ)) < 2)
          (by norm_num : (0 : ℝ) < 1 / 5)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at hpow
        norm_num at hpow; rw [Real.rpow_neg (by norm_num)]
        exact inv_lt_of_inv_lt₀ (by norm_num : (0 : ℝ) < 7 / 8) (by linarith)
      let r : ℝ := (2 : ℝ) ^ (-(1 / 5 : ℝ))
      have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
      have hgeom : ∑ j ∈ Finset.range (K_max + 1), r ^ j ≤ 8 := by
        rw [geom_sum_eq (by linarith : r ≠ 1),
          show (r ^ (K_max + 1) - 1) / (r - 1) = (1 - r ^ (K_max + 1)) / (1 - r) by
            rw [← neg_div_neg_eq, neg_sub, neg_sub]]
        have hnum : 1 - r ^ (K_max + 1) ≤ 1 := by linarith [pow_nonneg hr_pos.le (K_max + 1)]
        exact (div_le_div_of_nonneg_right hnum (by linarith)).trans
          ((div_le_div_of_nonneg_left zero_le_one (by norm_num : (0 : ℝ) < 1 - 7 / 8)
            (by linarith)).trans_eq (by norm_num))
      linarith
    have hUnion_sub : (Finset.range (K_max + 2)).biUnion E_bin ⊆ E_L :=
      Finset.biUnion_subset.mpr fun k _ ↦ by
        dsimp only [E_bin]; split_ifs <;> exact Finset.filter_subset _ _
    have hbiUnion_le : ∀ s : Finset ℕ,
        ∑ e ∈ s.biUnion E_bin, μ e.1 * μ e.2 ≤ ∑ k ∈ s, ∑ e ∈ E_bin k, μ e.1 * μ e.2 := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have h_ui := Finset.sum_union_inter (s₁ := E_bin a) (s₂ := s.biUnion E_bin)
          (f := fun e ↦ μ e.1 * μ e.2)
        have h_inn : 0 ≤ ∑ e ∈ E_bin a ∩ s.biUnion E_bin, μ e.1 * μ e.2 :=
          Finset.sum_nonneg fun e he ↦ by
            have heL : e ∈ E_L := by
              have h1 := (Finset.mem_inter.mp he).1
              dsimp only [E_bin] at h1
              split_ifs at h1 <;> exact Finset.filter_subset _ _ h1
            exact mul_nonneg (hμV e.1 (Finset.mem_product.mp (hE heL)).1)
              (hμW e.2 (Finset.mem_product.mp (hE heL)).2)
        linarith
    have hfac_nn : 0 ≤ 1280 * expTerm * (∑ v ∈ V_L, μ v) ^ (3 / 5 : ℝ) *
        (∑ w ∈ W_L, μ w) ^ (3 / 5 : ℝ) * ((a_L : ℝ) * (b_L : ℝ)) ^ (-(7 / 20 : ℝ)) := by
      have := Finset.sum_nonneg hμV; have := Finset.sum_nonneg hμW; positivity
    calc ∑ e ∈ E_L, μ e.1 * μ e.2
        ≤ ∑ e ∈ (Finset.range (K_max + 2)).biUnion E_bin, μ e.1 * μ e.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hK_cov fun e he _ ↦
            mul_nonneg (hμV e.1 (Finset.mem_product.mp (hE (hUnion_sub he))).1)
              (hμW e.2 (Finset.mem_product.mp (hE (hUnion_sub he))).2)
      _ ≤ ∑ k ∈ Finset.range (K_max + 2), ∑ e ∈ E_bin k, μ e.1 * μ e.2 :=
          hbiUnion_le _
      _ ≤ ∑ k ∈ Finset.range (K_max + 2),
            1280 * expTerm * (D_of k) ^ (-(1 / 5 : ℝ)) *
              (∑ v ∈ V_L, μ v) ^ (3 / 5 : ℝ) * (∑ w ∈ W_L, μ w) ^ (3 / 5 : ℝ) *
              ((a_L : ℝ) * (b_L : ℝ)) ^ (-(7 / 20 : ℝ)) := Finset.sum_le_sum hbin_bd
      _ = 1280 * expTerm *
            (∑ v ∈ V_L, μ v) ^ (3 / 5 : ℝ) * (∑ w ∈ W_L, μ w) ^ (3 / 5 : ℝ) *
            ((a_L : ℝ) * (b_L : ℝ)) ^ (-(7 / 20 : ℝ)) *
            ∑ k ∈ Finset.range (K_max + 2), (D_of k) ^ (-(1 / 5 : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ 1280 * expTerm *
            (∑ v ∈ V_L, μ v) ^ (3 / 5 : ℝ) * (∑ w ∈ W_L, μ w) ^ (3 / 5 : ℝ) *
            ((a_L : ℝ) * (b_L : ℝ)) ^ (-(7 / 20 : ℝ)) * 16 :=
          mul_le_mul_of_nonneg_left hD_sum hfac_nn
      _ = 20480 * expTerm *
            (∑ v ∈ V_L, μ v) ^ (3 / 5 : ℝ) * (∑ w ∈ W_L, μ w) ^ (3 / 5 : ℝ) *
            ((a_L : ℝ) * (b_L : ℝ)) ^ (-(7 / 20 : ℝ)) := by ring

/-! ### Section 3: Main Overlap-Level Edge Mass Decay Theorem -/

private noncomputable def tinyPrimeProd : ℝ :=
  ∏ p ∈ (Finset.range (10 ^ 200)).filter Nat.Prime, (1 + 10 * (p : ℝ) ^ (-(7 / 20 : ℝ)))

private lemma prod_one_add_rpow_ge_one (s : Finset ℕ) :
    1 ≤ ∏ p ∈ s, (1 + 10 * (p : ℝ) ^ (-(7 / 20 : ℝ))) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : 1 ≤ 1 + 10 * (a : ℝ) ^ (-(7 / 20 : ℝ)) := by
      linarith [show (0 : ℝ) ≤ 10 * (a : ℝ) ^ (-(7 / 20 : ℝ)) by positivity]
    exact one_le_mul_of_one_le_of_one_le h1 ih

private lemma tinyPrimeProd_spec :
    ∃ C_tiny : ℝ, 1 ≤ C_tiny ∧
      ∀ {s : Finset ℕ}, s ⊆ (Finset.range (10 ^ 200)).filter Nat.Prime →
        ∏ p ∈ s, (1 + 10 * (p : ℝ) ^ (-(7 / 20 : ℝ))) ≤ C_tiny := by
  refine ⟨tinyPrimeProd, prod_one_add_rpow_ge_one _, fun hs ↦ ?_⟩
  classical
  let t := (Finset.range (10 ^ 200)).filter Nat.Prime
  rw [show tinyPrimeProd = ∏ p ∈ t, (1 + 10 * (p : ℝ) ^ (-(7 / 20 : ℝ))) from rfl,
    ← Finset.prod_sdiff hs]
  exact le_mul_of_one_le_left (Finset.prod_nonneg fun p _ ↦ by positivity)
    (prod_one_add_rpow_ge_one _)

private lemma sum_union_le_of_nonneg {ι : Type*} [DecidableEq ι] (s t : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s ∩ t, 0 ≤ f i) : ∑ i ∈ s ∪ t, f i ≤ ∑ i ∈ s, f i + ∑ i ∈ t, f i := by
  linarith [Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f), Finset.sum_nonneg hf]

private lemma finset_prod_rpow_eq (s : Finset ℕ) (g : ℕ → ℝ) (y : ℝ)
    (hg : ∀ q ∈ s, 0 ≤ g q) : (∏ q ∈ s, g q) ^ y = ∏ q ∈ s, (g q) ^ y := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hg a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun q hq ↦ hg q (Finset.mem_insert_of_mem hq)),
      ih fun q hq ↦ hg q (Finset.mem_insert_of_mem hq)]

private lemma list_single_le_sum (l : List ℝ) (x : ℝ) (hx : x ∈ l)
    (hl : ∀ y ∈ l, 0 ≤ y) : x ≤ l.sum := by
  induction l with
  | nil => simp at hx
  | cons a tl ih =>
    rcases List.mem_cons.mp hx with rfl | htl
    · exact le_add_of_nonneg_right (List.sum_nonneg fun y hy ↦ hl y (List.mem_cons_of_mem _ hy))
    · exact le_add_of_nonneg_of_le (hl a List.mem_cons_self)
        (ih htl fun y hy ↦ hl y (List.mem_cons_of_mem _ hy))

private lemma list_sum_map_le {α : Type*} (ls : List α) (f g : α → ℝ)
    (hfg : ∀ x ∈ ls, f x ≤ g x) : (ls.map f).sum ≤ (ls.map g).sum := by
  induction ls with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (hfg hd List.mem_cons_self)
      (ih fun x hx ↦ hfg x (List.mem_cons_of_mem hd hx))

private lemma list_sum_map_mul {α : Type*} (c : ℝ) (ls : List α) (f : α → ℝ) :
    (ls.map fun x ↦ c * f x).sum = c * (ls.map f).sum := by
  induction ls with | nil => simp | cons _ _ ih => simp [ih, mul_add]

private lemma anatomy_overlap_contradiction
    {M_c T K_exp C_tail C_kept Z expMain δ M₀
      leftMass rightMass edgeMass edgeDensity valDiffPenalty : ℝ}
    (hM_c_pos : 0 < M_c)
    (hT_16Mc : 16 * M_c + 128 ≤ T)
    (hT_K : 8000 * (K_exp + 20) / Real.log 2 + 16 * M_c ≤ T)
    (hK_ge_100 : 100 ≤ K_exp)
    (hC_tail_pos : 0 < C_tail) (hC_kept_pos : 0 < C_kept)
    (hlog_tail : Real.log (4 * C_tail) ≤ K_exp)
    (hlog_kept : Real.log (20 * C_kept) ≤ K_exp)
    (hZ_eq : Z = Real.exp (Real.log 2 * Real.exp (T / 8 - M_c)))
    (hexpMain_eq : expMain = Real.exp (-(Real.log 2 / 40) * Real.exp (T / 2 - M_c)))
    (hδ_gt_exp : Real.exp (-2 * T) < δ) (hδ_pos : 0 < δ) (hM₀_ge1 : 1 ≤ M₀)
    (hG_L_le : leftMass ≤ M₀) (hG_R_le : rightMass ≤ M₀)
    (hLM_pos : 0 < leftMass) (hRM_pos : 0 < rightMass) (hV_pos : 0 < valDiffPenalty)
    (hδ_gt : δ / 2 < edgeDensity) (hed_le1 : edgeDensity ≤ 1)
    (hed_mul : edgeDensity * (leftMass * rightMass) = edgeMass)
    (hbq_ge : (δ / 2) ^ 4 * M₀ ^ 2 ≤
      max 0 (edgeDensity - δ / 2) ^ 4 * leftMass * rightMass * valDiffPenalty)
    (hG_em_bd : (9 / 10 : ℝ) * edgeMass ≤
      C_tail * Z ^ (-(3 / 4 : ℝ)) * (leftMass * rightMass) +
      C_kept * expMain * (leftMass * rightMass) ^ (3 / 5 : ℝ) *
        valDiffPenalty ^ (-(7 / 15 : ℝ))) : False := by
  have hT_ge_1 : 1 ≤ T := by linarith only [hT_16Mc, hM_c_pos]
  have hexpMain_pos : 0 < expMain := hexpMain_eq ▸ Real.exp_pos _
  have hx1_val : 1000 * (K_exp + 20) / Real.log 2 ≤ T / 8 - M_c := by
    have h8k : 8 * (1000 * (K_exp + 20) / Real.log 2) = 8000 * (K_exp + 20) / Real.log 2 := by ring
    linarith only [hT_K, hM_c_pos, h8k]
  have hx_nn : 0 ≤ T / 8 - M_c := by linarith only [hT_16Mc, hM_c_pos]
  have hsq_half : ∀ y : ℝ, 0 ≤ y → y ^ 2 / 2 ≤ Real.exp y := fun y hy ↦ by
    have hsum := Real.sum_le_exp_of_nonneg hy 3
    norm_num [Finset.sum_range_succ] at hsum; linarith only [hsum, hy]
  have htail_bd : C_tail * Z ^ (-(3 / 4 : ℝ)) ≤ (1 / 4 : ℝ) * Real.exp (-2 * T) := by
    have hprod :
        (1000 * (K_exp + 20) / Real.log 2) * (T / 16) / 2 ≤ Real.exp (T / 8 - M_c) := by
      refine le_trans (div_le_div_of_nonneg_right ?_ zero_le_two) (hsq_half _ hx_nn)
      rw [sq]
      exact mul_le_mul hx1_val (by linarith only [hT_16Mc])
        (by linarith only [hT_ge_1]) (by positivity)
    have hcalc : (3 / 4 : ℝ) * Real.log 2 *
        ((1000 * (K_exp + 20) / Real.log 2) * (T / 16) / 2) =
        (750 / 32 : ℝ) * (K_exp + 20) * T := by
      field_simp; ring
    have hbd1 : 2 * T + K_exp ≤ (750 / 32 : ℝ) * (K_exp + 20) * T := by
      nlinarith [hT_ge_1, hK_ge_100]
    have hbd2 := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ (3 / 4 : ℝ) * Real.log 2)
    have hexp_Z_bd :
        2 * T + Real.log (4 * C_tail) ≤ (3 / 4 : ℝ) * Real.log 2 * Real.exp (T / 8 - M_c) := by
      linarith only [hbd1, hbd2, hcalc, hlog_tail]
    have h1 : Z ^ (-(3 / 4 : ℝ)) ≤ Real.exp (-2 * T) / (4 * C_tail) := by
      rw [hZ_eq, ← Real.exp_mul, show -2 * T = -(2 * T) by ring,
        ← Real.exp_log (by positivity : 0 < 4 * C_tail), ← Real.exp_sub]
      exact Real.exp_le_exp.mpr (by linarith only [hexp_Z_bd])
    exact (mul_le_mul_of_nonneg_left h1 hC_tail_pos.le).trans_eq (by field_simp [hC_tail_pos.ne'])
  have hmain_exp_le : 20 * C_kept * Real.exp (4 * T) * expMain ≤ Real.exp (-2 * T) := by
    have hprod :
        (1000 * (K_exp + 20) / Real.log 2) * (T / 4) / 2 ≤ Real.exp (T / 2 - M_c) := by
      refine le_trans (div_le_div_of_nonneg_right ?_ zero_le_two)
        (hsq_half _ (by linarith only [hT_16Mc, hM_c_pos]))
      rw [sq]
      exact mul_le_mul (by linarith only [hx1_val, hT_ge_1])
        (by linarith only [hT_16Mc, hT_ge_1]) (by linarith only [hT_ge_1])
        (by linarith only [hT_16Mc, hM_c_pos])
    have hcalc : (Real.log 2 / 40) * ((1000 * (K_exp + 20) / Real.log 2) * (T / 4) / 2) =
        (1000 / 320 : ℝ) * (K_exp + 20) * T := by field_simp; ring
    have hbd1 : 6 * T + K_exp ≤ (1000 / 320 : ℝ) * (K_exp + 20) * T := by
      nlinarith [hT_ge_1, hK_ge_100]
    have hbd2 := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ Real.log 2 / 40)
    have hexp_main_bd : 6 * T + Real.log (20 * C_kept) ≤
        (Real.log 2 / 40) * Real.exp (T / 2 - M_c) := by
      linarith only [hbd1, hbd2, hcalc, hlog_kept]
    have h1 : expMain ≤ Real.exp (-6 * T) / (20 * C_kept) := by
      rw [hexpMain_eq, ← Real.exp_log (by positivity : 0 < 20 * C_kept), ← Real.exp_sub]
      exact Real.exp_le_exp.mpr (by linarith only [hexp_main_bd])
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq
      (by field_simp [hC_kept_pos.ne']; rw [← Real.exp_add]; congr 1; ring)
  have hLR_le_M0 : leftMass * rightMass ≤ M₀ ^ 2 := by
    rw [sq]; exact mul_le_mul hG_L_le hG_R_le hRM_pos.le (by linarith only [hM₀_ge1])
  have hbq_lb : (δ / 2) ^ 4 * M₀ ^ 2 ≤ leftMass * rightMass * valDiffPenalty := by
    have h2 : max 0 (edgeDensity - δ / 2) ^ 4 ≤ 1 := pow_le_one₀ (le_max_left _ _)
      (max_le zero_le_one (by linarith only [hed_le1, hδ_pos]))
    have h3 : max 0 (edgeDensity - δ / 2) ^ 4 * leftMass * rightMass * valDiffPenalty ≤
        leftMass * rightMass * valDiffPenalty :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2
        hLM_pos.le) hRM_pos.le) hV_pos.le).trans_eq (by ring)
    linarith only [hbq_ge, h3]
  have hLR_pos : 0 < leftMass * rightMass := mul_pos hLM_pos hRM_pos
  have hM0_pos : 0 < M₀ := by linarith only [hM₀_ge1]
  have hδ2_pos : 0 < δ / 2 := by positivity
  have hLRV_rpow : (leftMass * rightMass) ^ (3 / 5 : ℝ) * valDiffPenalty ^ (-(7 / 15 : ℝ)) ≤
      (leftMass * rightMass) * (δ / 2) ^ (-(28 / 15 : ℝ)) := by
    have h1 : (leftMass * rightMass) ^ (3 / 5 : ℝ) = (leftMass * rightMass) *
        ((leftMass * rightMass) ^ (1 / 15 : ℝ) * (leftMass * rightMass) ^ (-(7 / 15 : ℝ))) := by
      rw [← Real.rpow_add hLR_pos, show (3 / 5 : ℝ) = 1 + (1 / 15 + -(7 / 15)) by norm_num,
        Real.rpow_add hLR_pos, Real.rpow_one]
    have hLR_15 : (leftMass * rightMass) ^ (1 / 15 : ℝ) ≤ M₀ ^ (2 / 15 : ℝ) :=
      (Real.rpow_le_rpow hLR_pos.le hLR_le_M0 (by norm_num)).trans_eq
        (by rw [← Real.rpow_natCast M₀ 2, ← Real.rpow_mul hM0_pos.le]; norm_num)
    have hbq_rpow : (leftMass * rightMass * valDiffPenalty) ^ (-(7 / 15 : ℝ)) ≤
        (δ / 2) ^ (-(28 / 15 : ℝ)) * M₀ ^ (-(14 / 15 : ℝ)) :=
      (rpow_neg_le_of_le_anat (by positivity) hbq_lb (by norm_num)).trans_eq
        (by rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (δ / 2) 4,
          ← Real.rpow_mul hδ2_pos.le, ← Real.rpow_natCast M₀ 2, ← Real.rpow_mul hM0_pos.le]
            norm_num)
    have hM0_neg : M₀ ^ (2 / 15 : ℝ) * M₀ ^ (-(14 / 15 : ℝ)) ≤ 1 := by
      rw [← Real.rpow_add hM0_pos]
      exact (Real.rpow_le_rpow_of_exponent_le hM₀_ge1 (by norm_num)).trans_eq (Real.rpow_zero M₀)
    have hmul := mul_le_mul hLR_15 hbq_rpow (by positivity) (by positivity)
    have hbd1 : M₀ ^ (2 / 15 : ℝ) * ((δ / 2) ^ (-(28 / 15 : ℝ)) * M₀ ^ (-(14 / 15 : ℝ))) ≤
        (δ / 2) ^ (-(28 / 15 : ℝ)) := by
      rw [mul_comm ((δ / 2) ^ _), ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hM0_neg (by positivity)).trans_eq (one_mul _)
    calc (leftMass * rightMass) ^ (3 / 5 : ℝ) * valDiffPenalty ^ (-(7 / 15 : ℝ))
        = (leftMass * rightMass) * ((leftMass * rightMass) ^ (1 / 15 : ℝ) *
            (leftMass * rightMass * valDiffPenalty) ^ (-(7 / 15 : ℝ))) := by
          rw [h1, Real.mul_rpow hLR_pos.le hV_pos.le]; ring
      _ ≤ (leftMass * rightMass) * (δ / 2) ^ (-(28 / 15 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hmul.trans hbd1) hLR_pos.le
  have hLHS_lb : (9 / 10 : ℝ) * (δ / 2) * (leftMass * rightMass) ≤ (9 / 10 : ℝ) * edgeMass := by
    rw [← hed_mul, mul_assoc]; gcongr
  have hRHS_ub : C_tail * Z ^ (-(3 / 4 : ℝ)) * (leftMass * rightMass) +
      C_kept * expMain * (leftMass * rightMass) ^ (3 / 5 : ℝ) * valDiffPenalty ^ (-(7 / 15 : ℝ)) ≤
      ((1 / 4 : ℝ) * δ + C_kept * expMain * (δ / 2) ^ (-(28 / 15 : ℝ))) *
        (leftMass * rightMass) := by
    have h1 := mul_le_mul_of_nonneg_right
      (htail_bd.trans (mul_le_mul_of_nonneg_left hδ_gt_exp.le (by norm_num))) hLR_pos.le
    have h2 := mul_le_mul_of_nonneg_left hLRV_rpow (mul_nonneg hC_kept_pos.le hexpMain_pos.le)
    linarith only [h1, h2]
  have hdiv_LR :
      (9 / 10 : ℝ) * (δ / 2) ≤ (1 / 4 : ℝ) * δ + C_kept * expMain * (δ / 2) ^ (-(28 / 15 : ℝ)) :=
    le_of_mul_le_mul_right (by linarith only [hLHS_lb, hG_em_bd, hRHS_ub]) hLR_pos
  have hδ_pow_bd : (δ / 2) ^ (-(28 / 15 : ℝ)) ≤ 4 * Real.exp (4 * T) := by
    calc (δ / 2) ^ (-(28 / 15 : ℝ))
        ≤ (Real.exp (-2 * T) / 2) ^ (-(28 / 15 : ℝ)) :=
          rpow_neg_le_of_le_anat (by positivity) (by linarith only [hδ_gt_exp]) (by norm_num)
      _ = (2 : ℝ) ^ (28 / 15 : ℝ) * Real.exp ((56 / 15 : ℝ) * T) := by
          rw [div_eq_mul_inv, Real.mul_rpow (Real.exp_pos _).le (by positivity), ← Real.exp_mul,
            Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv, mul_comm]
          congr 2; ring
      _ ≤ 4 * Real.exp (4 * T) := mul_le_mul
          ((Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (by norm_num : (28 / 15 : ℝ) ≤ 2)).trans_eq (by norm_num))
          (Real.exp_le_exp.mpr (by linarith only [hT_ge_1])) (Real.exp_pos _).le (by positivity)
  have hδ_final : δ ≤ 20 * C_kept * Real.exp (4 * T) * expMain := by
    have := mul_le_mul_of_nonneg_left hδ_pow_bd (mul_nonneg hC_kept_pos.le hexpMain_pos.le)
    linarith only [hdiv_LR, this]
  linarith only [hδ_final, hmain_exp_le, hδ_gt_exp]

/-- **Koukoulopoulos–Maynard overlap-level edge-mass decay**: for any `T ≥ 1`, any `ψ ≥ 0` on
`S ⊆ ℕ_{≥ 1}` with `1 ≤ ∑ q ∈ S, duffinWeight ψ q`, the total Duffin–Schaeffer edge mass of
pairs `(v, w) ∈ S × S` having `T ≤ overlapPrimeSum v w (overlapCutoff ψ v w)` is bounded by
`C * exp(-2 * T) * (∑ q ∈ S, duffinWeight ψ q) ^ 2` for an absolute constant `C > 0`. -/
theorem exists_gcdGraph_overlapLevel_edgeMass_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ), 1 ≤ T →
      ∀ (ψ : ℕ → ℝ) (S : Finset ℕ)
        [DecidablePred (fun e : ℕ × ℕ ↦
          T ≤ overlapPrimeSum e.1 e.2 (overlapCutoff ψ e.1 e.2))],
        (∀ q ∈ S, 1 ≤ q) → (∀ q ∈ S, 0 ≤ ψ q) →
        1 ≤ ∑ q ∈ S, duffinWeight ψ q →
        let E := (S ×ˢ S).filter
          (fun e ↦ T ≤ overlapPrimeSum e.1 e.2 (overlapCutoff ψ e.1 e.2))
        ∑ e ∈ E, duffinWeight ψ e.1 * duffinWeight ψ e.2 ≤
          C * Real.exp (-2 * T) * (∑ q ∈ S, duffinWeight ψ q) ^ 2 := by
  classical
  obtain ⟨C_tiny, hC_tiny_ge1, hC_tiny_spec⟩ := tinyPrimeProd_spec
  let M_c : ℝ := 30 / Real.log 2 + 1 / 2 + 1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hM_c_pos : 0 < M_c := by positivity
  let T_0 : ℝ := 2 * M_c + 80
  let C_kept : ℝ := 20480 * C_tiny
  let C_tail : ℝ := 2 * 2097152
  let K_exp : ℝ := Real.log (max 1 (max (4 * C_tail) (20 * C_kept))) + 100
  let T_1 : ℝ := max T_0 (max (16 * M_c + 128) (8000 * (K_exp + 20) / Real.log 2 + 16 * M_c))
  refine ⟨Real.exp (2 * T_1), Real.exp_pos _, ?_⟩
  intro T hT ψ S _ hS hψ hM₀ E
  let μ : ℕ → ℝ := duffinWeight ψ
  let M₀ : ℝ := ∑ q ∈ S, μ q
  have hμ_nn : ∀ q ∈ S, 0 ≤ μ q := fun q hq ↦ duffinWeight_nonneg (hψ q hq)
  have hM₀_ge1 : 1 ≤ M₀ := hM₀
  have hE_triv : ∑ e ∈ E, μ e.1 * μ e.2 ≤ M₀ ^ 2 := by
    calc ∑ e ∈ E, μ e.1 * μ e.2
        ≤ ∑ e ∈ S ×ˢ S, μ e.1 * μ e.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun e he _ ↦
            mul_nonneg (hμ_nn e.1 (Finset.mem_product.mp he).1)
              (hμ_nn e.2 (Finset.mem_product.mp he).2)
      _ = M₀ ^ 2 := by rw [Finset.sum_product, ← Finset.sum_mul_sum, sq]
  by_cases hT_lt : T < T_1
  · have h1 : (1 : ℝ) ≤ Real.exp (2 * T_1) * Real.exp (-2 * T) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    calc ∑ e ∈ E, μ e.1 * μ e.2
        ≤ 1 * M₀ ^ 2 := by simpa using hE_triv
      _ ≤ Real.exp (2 * T_1) * Real.exp (-2 * T) * M₀ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg M₀)
  have hT_ge : T_1 ≤ T := not_lt.mp hT_lt
  have hT_ge_T0 : T_0 ≤ T := (le_max_left _ _).trans hT_ge
  let δ : ℝ := (∑ e ∈ E, μ e.1 * μ e.2) / M₀ ^ 2
  rcases eq_or_lt_of_le (div_nonneg (Finset.sum_nonneg fun e (he : e ∈ E) ↦ by
      have heS := Finset.mem_product.mp (Finset.filter_subset _ _ he)
      exact mul_nonneg (hμ_nn e.1 heS.1) (hμ_nn e.2 heS.2)) (sq_nonneg M₀)) with
      hδ0 | hδ_pos
  · have hE0 : ∑ e ∈ E, μ e.1 * μ e.2 = 0 :=
      (div_eq_zero_iff.mp hδ0.symm).resolve_right (by positivity)
    rw [hE0]; positivity
  let μ₀ : ℕ → ℝ := fun q ↦ if q ∈ S then μ q else 0
  have hμ₀_nn : ∀ q, 0 ≤ μ₀ q := fun q ↦ by
    dsimp only [μ₀]; split_ifs with h <;> [exact hμ_nn q h; exact le_rfl]
  let G₀ : BipartiteGCDGraph :=
    mkGCDGraph μ₀ hμ₀_nn S S hS hS E fun e he ↦ Finset.mem_product.mp (Finset.filter_subset _ _ he)
  have hG₀_L : G₀.leftMass = M₀ := by
    rw [BipartiteGCDGraph.leftMass_eq, mkGCDGraph_leftVerts, mkGCDGraph_weight]
    exact Finset.sum_congr rfl fun v hv ↦ by simp only [μ₀, hv, ↓reduceIte]
  have hG₀_R : G₀.rightMass = M₀ := by
    rw [BipartiteGCDGraph.rightMass_eq, mkGCDGraph_rightVerts, mkGCDGraph_weight]
    exact Finset.sum_congr rfl fun w hw ↦ by simp only [μ₀, hw, ↓reduceIte]
  have hG₀_E : G₀.edgeMass = δ * M₀ ^ 2 := by
    rw [BipartiteGCDGraph.edgeMass_eq, mkGCDGraph_edges, mkGCDGraph_weight]
    have heq : ∑ e ∈ E, μ₀ e.1 * μ₀ e.2 = ∑ e ∈ E, μ e.1 * μ e.2 := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have heS := Finset.mem_product.mp (Finset.filter_subset _ _ he)
      simp only [μ₀, heS.1, heS.2, ↓reduceIte]
    rw [heq]
    dsimp only [δ]
    exact (div_mul_cancel₀ _ (by positivity)).symm
  have hG₀_ed : G₀.edgeDensity = δ := by
    rw [BipartiteGCDGraph.edgeDensity_eq, hG₀_L, hG₀_R, hG₀_E]
    field_simp [show M₀ ≠ 0 by positivity]
  have hG₀_bq : G₀.barrierQuality δ = (δ / 2) ^ 4 * M₀ ^ 2 := by
    rw [BipartiteGCDGraph.barrierQuality_eq, hG₀_ed, hG₀_L, hG₀_R, valDiffPenalty_mkGCDGraph]
    have : δ - δ / 2 = δ / 2 := by ring
    rw [this, max_eq_right (by positivity)]
    ring
  have hG₀_pos : 0 < G₀.barrierQuality δ := by rw [hG₀_bq]; positivity
  obtain ⟨G, hG_sub, _, hG_bq_ge, hG_pos, hmax⟩ :=
    exists_maximal_barrierQuality_subgraph G₀ δ hG₀_pos
  have hG_w : G.weight = μ₀ := hG_sub.1
  have hG_V_sub : G.leftVerts ⊆ S := hG_sub.2.1
  have hG_W_sub : G.rightVerts ⊆ S := hG_sub.2.2.1
  have hG_E_sub : G.edges ⊆ E := hG_sub.2.2.2.1
  have hG_w_eq_L : ∀ v ∈ G.leftVerts, G.weight v = μ v := fun v hv ↦ by
    rw [hG_w]; simp only [μ₀, hG_V_sub hv, ↓reduceIte]
  have hG_w_eq_R : ∀ w ∈ G.rightVerts, G.weight w = μ w := fun w hw ↦ by
    rw [hG_w]; simp only [μ₀, hG_W_sub hw, ↓reduceIte]
  obtain ⟨hδ_gt, hLM_pos, hRM_pos⟩ := (G.barrierQuality_pos_iff δ).mp hG_pos
  let R : Finset ℕ := (G.primePool \ G.primes).filter (fun p ↦ 10 ^ 200 ≤ p)
  let P_small : Finset ℕ := (G.primePool \ G.primes).filter (fun p ↦ p < 10 ^ 200)
  have hk₀_ex : ∀ p : ℕ, ∃ k : ℕ,
      (p ∈ R →
        1 - (∑ v ∈ G.leftVerts with padicValNat p v = k, G.weight v) / G.leftMass ≤
          (32768 : ℝ) * (p : ℝ) ^ (-(3 / 4 : ℝ)) ∧
        1 - (∑ w ∈ G.rightVerts with padicValNat p w = k, G.weight w) / G.rightMass ≤
          (32768 : ℝ) * (p : ℝ) ^ (-(3 / 4 : ℝ))) := fun p ↦ by
    by_cases hp : p ∈ R
    · have hp_sd := (Finset.mem_filter.mp hp).1
      have hp_10 := (Finset.mem_filter.mp hp).2
      have hp_pr := G.prime_of_mem_primePool (Finset.mem_sdiff.mp hp_sd).1
      have hp_not := (Finset.mem_sdiff.mp hp_sd).2
      have hp_32 : 2 ^ 32 < p := (by norm_num : 2 ^ 32 < 10 ^ 200).trans_le hp_10
      obtain ⟨k, hk1, hk2⟩ :=
        prime_concentration_of_maximal_barrierQuality G δ hG_pos hmax hp_pr hp_not hp_32
      exact ⟨k, fun _ ↦ ⟨hk1, hk2⟩⟩
    · exact ⟨0, fun h ↦ absurd h hp⟩
  let k₀ : ℕ → ℕ := fun p ↦ Classical.choose (hk₀_ex p)
  have hk₀ : ∀ p ∈ R,
      1 - (∑ v ∈ G.leftVerts with padicValNat p v = k₀ p, G.weight v) / G.leftMass ≤
        (32768 : ℝ) * (p : ℝ) ^ (-(3 / 4 : ℝ)) ∧
      1 - (∑ w ∈ G.rightVerts with padicValNat p w = k₀ p, G.weight w) / G.rightMass ≤
        (32768 : ℝ) * (p : ℝ) ^ (-(3 / 4 : ℝ)) :=
    fun p hp ↦ (Classical.choose_spec (hk₀_ex p)) hp
  -- Step 1: Bad-both bound (`badBoth ≤ (1/10) * G.edgeMass`)
  let E_both := G.edges.filter (fun e ↦ ∃ p ∈ R,
    padicValNat p e.1 ≠ k₀ p ∧ padicValNat p e.2 ≠ k₀ p)
  have hbadBoth : ∑ e ∈ E_both, G.weight e.1 * G.weight e.2 ≤ (1 / 10 : ℝ) * G.edgeMass :=
    badBoth_edgeMass_le G δ (by positivity) hG_pos hmax k₀ hk₀
  -- Step 2: Tail-score bounds (`badA` and `badB`)
  let Z : ℝ := Real.exp (Real.log 2 * Real.exp (T / 8 - M_c))
  have hT_8 : T / 8 - M_c ≥ 1 := by
    have : 16 * M_c + 128 ≤ T := (le_max_left _ _).trans ((le_max_right _ _).trans hT_ge)
    linarith
  have hZ_ge2 : 2 ≤ Z := by
    have hexp1 : (1 : ℝ) ≤ Real.exp (T / 8 - M_c) := Real.one_le_exp (by linarith)
    calc (2 : ℝ) = Real.exp (Real.log 2 * 1) := by rw [mul_one, Real.exp_log (by norm_num)]
      _ ≤ Z := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hexp1 hlog2_pos.le)
  have hR_pr : ∀ p ∈ R, p.Prime ∧ 10 ^ 200 ≤ p := fun p hp ↦
    ⟨G.prime_of_mem_primePool (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1,
      (Finset.mem_filter.mp hp).2⟩
  have hZ_sum : ∑ p ∈ R.filter (fun (p : ℕ) ↦ (p : ℝ) < Z), (1 : ℝ) / (p : ℝ) ≤ T / 8 := by
    have hM := sum_primes_lt_one_div_le (fun p hp ↦ (hR_pr p (Finset.mem_filter.mp hp).1).1)
      (w := 2) (z := Z) (by norm_num) hZ_ge2
      (fun p hp ↦ ⟨by exact_mod_cast (hR_pr p (Finset.mem_filter.mp hp).1).1.two_le,
        (Finset.mem_filter.mp hp).2⟩)
    have hlogZ : Real.log Z = Real.log 2 * Real.exp (T / 8 - M_c) := Real.log_exp _
    have hlog_div : Real.log (Real.log Z / Real.log 2) = T / 8 - M_c := by
      rw [hlogZ, mul_div_cancel_left₀ _ hlog2_pos.ne', Real.log_exp]
    rw [hlog_div] at hM
    dsimp only [M_c] at hM
    linarith
  have hconc_ne : ∀ (U : Finset ℕ) (M : ℝ), 0 < M → M = ∑ u ∈ U, G.weight u →
      ∀ (p k : ℕ) (c : ℝ), 1 - (∑ u ∈ U with padicValNat p u = k, G.weight u) / M ≤ c →
      ∑ u ∈ U with padicValNat p u ≠ k, G.weight u ≤ c * M := by
    intro U M hM_pos hM_eq p k c hc
    have hpart := Finset.sum_filter_add_sum_filter_not U (fun u ↦ padicValNat p u = k) G.weight
    have h2 := mul_le_mul_of_nonneg_right hc hM_pos.le
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hM_pos.ne'] at h2
    linarith
  have hconc_L : ∀ p ∈ R, ∑ v ∈ G.leftVerts with padicValNat p v ≠ k₀ p, G.weight v ≤
      (32768 : ℝ) * (p : ℝ) ^ (-(3 / 4 : ℝ)) * G.leftMass := fun p hp ↦
    hconc_ne G.leftVerts G.leftMass hLM_pos G.leftMass_eq p (k₀ p) _ (hk₀ p hp).1
  have hconc_R : ∀ p ∈ R, ∑ w ∈ G.rightVerts with padicValNat p w ≠ k₀ p, G.weight w ≤
      (32768 : ℝ) * (p : ℝ) ^ (-(3 / 4 : ℝ)) * G.rightMass := fun p hp ↦
    hconc_ne G.rightVerts G.rightMass hRM_pos G.rightMass_eq p (k₀ p) _ (hk₀ p hp).2
  have hbadA_V : ∑ v ∈ G.leftVerts with T / 4 < kmTailScore R k₀ v, G.weight v ≤
      (2097152 / T) * Z ^ (-(3 / 4 : ℝ)) * G.leftMass := by
    rw [BipartiteGCDGraph.leftMass_eq] at hconc_L ⊢
    exact badTailVerts_mass_le G.leftVerts (fun v _ ↦ G.weight_nonneg v) R hR_pr k₀ hconc_L
      (by linarith) hZ_ge2 hZ_sum
  have hbadB_W : ∑ w ∈ G.rightVerts with T / 4 < kmTailScore R k₀ w, G.weight w ≤
      (2097152 / T) * Z ^ (-(3 / 4 : ℝ)) * G.rightMass := by
    rw [BipartiteGCDGraph.rightMass_eq] at hconc_R ⊢
    exact badTailVerts_mass_le G.rightVerts (fun w _ ↦ G.weight_nonneg w) R hR_pr k₀ hconc_R
      (by linarith) hZ_ge2 hZ_sum
  let E_A := G.edges.filter (fun e ↦ T / 4 < kmTailScore R k₀ e.1)
  let E_B := G.edges.filter (fun e ↦ T / 4 < kmTailScore R k₀ e.2)
  have hbadA_E : ∑ e ∈ E_A, G.weight e.1 * G.weight e.2 ≤
      2097152 * Z ^ (-(3 / 4 : ℝ)) * (G.leftMass * G.rightMass) := by
    have hsub : E_A ⊆ (G.leftVerts.filter (fun v ↦ T / 4 < kmTailScore R k₀ v)) ×ˢ G.rightVerts :=
      fun e he ↦ Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨(G.edges_mem e (Finset.mem_filter.mp he).1).1, (Finset.mem_filter.mp he).2⟩,
        (G.edges_mem e (Finset.mem_filter.mp he).1).2⟩
    have h209 : 2097152 / T ≤ 2097152 := div_le_self (by norm_num) hT
    calc ∑ e ∈ E_A, G.weight e.1 * G.weight e.2
        ≤ ∑ e ∈ (G.leftVerts.filter (fun v ↦ T / 4 < kmTailScore R k₀ v)) ×ˢ G.rightVerts,
            G.weight e.1 * G.weight e.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
            mul_nonneg (G.weight_nonneg _) (G.weight_nonneg _)
      _ = (∑ v ∈ G.leftVerts with T / 4 < kmTailScore R k₀ v, G.weight v) * G.rightMass := by
          rw [Finset.sum_product, BipartiteGCDGraph.rightMass_eq, ← Finset.sum_mul_sum]
      _ ≤ ((2097152 / T) * Z ^ (-(3 / 4 : ℝ)) * G.leftMass) * G.rightMass :=
          mul_le_mul_of_nonneg_right hbadA_V G.rightMass_nonneg
      _ ≤ 2097152 * Z ^ (-(3 / 4 : ℝ)) * (G.leftMass * G.rightMass) := by
          calc _ = (2097152 / T) * (Z ^ (-(3 / 4 : ℝ)) * (G.leftMass * G.rightMass)) := by ring
            _ ≤ 2097152 * (Z ^ (-(3 / 4 : ℝ)) * (G.leftMass * G.rightMass)) := by gcongr
            _ = _ := by ring
  have hbadB_E : ∑ e ∈ E_B, G.weight e.1 * G.weight e.2 ≤
      2097152 * Z ^ (-(3 / 4 : ℝ)) * (G.leftMass * G.rightMass) := by
    have hsub : E_B ⊆ G.leftVerts ×ˢ (G.rightVerts.filter (fun w ↦ T / 4 < kmTailScore R k₀ w)) :=
      fun e he ↦ Finset.mem_product.mpr ⟨(G.edges_mem e (Finset.mem_filter.mp he).1).1,
        Finset.mem_filter.mpr
          ⟨(G.edges_mem e (Finset.mem_filter.mp he).1).2, (Finset.mem_filter.mp he).2⟩⟩
    have h209 : 2097152 / T ≤ 2097152 := div_le_self (by norm_num) hT
    calc ∑ e ∈ E_B, G.weight e.1 * G.weight e.2
        ≤ ∑ e ∈ G.leftVerts ×ˢ (G.rightVerts.filter (fun w ↦ T / 4 < kmTailScore R k₀ w)),
            G.weight e.1 * G.weight e.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
            mul_nonneg (G.weight_nonneg _) (G.weight_nonneg _)
      _ = G.leftMass * (∑ w ∈ G.rightVerts with T / 4 < kmTailScore R k₀ w, G.weight w) := by
          rw [Finset.sum_product, BipartiteGCDGraph.leftMass_eq, ← Finset.sum_mul_sum]
      _ ≤ G.leftMass * ((2097152 / T) * Z ^ (-(3 / 4 : ℝ)) * G.rightMass) :=
          mul_le_mul_of_nonneg_left hbadB_W G.leftMass_nonneg
      _ ≤ 2097152 * Z ^ (-(3 / 4 : ℝ)) * (G.leftMass * G.rightMass) := by
          calc _ = (2097152 / T) * (Z ^ (-(3 / 4 : ℝ)) * (G.leftMass * G.rightMass)) := by ring
            _ ≤ 2097152 * (Z ^ (-(3 / 4 : ℝ)) * (G.leftMass * G.rightMass)) := by gcongr
            _ = _ := by ring
  -- Step 3: Kept edges via `tinyLeaves` + `leaf_kept_edgeMass_le`
  let E_kept := G.edges.filter (fun e ↦
    (∀ p ∈ R, ¬ (padicValNat p e.1 ≠ k₀ p ∧ padicValNat p e.2 ≠ k₀ p)) ∧
    kmTailScore R k₀ e.1 ≤ T / 4 ∧ kmTailScore R k₀ e.2 ≤ T / 4)
  let P_fixed := G.primes ∪ P_small
  let leaves := tinyLeaves G.leftVerts G.rightVerts P_small.toList
  have hP_small_pr : ∀ p ∈ P_small.toList, p.Prime := fun p hp ↦
    G.prime_of_mem_primePool (Finset.mem_sdiff.mp
      (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).1).1
  have hPf_pr : ∀ p ∈ P_fixed, p.Prime := fun p hp ↦ by
    rcases Finset.mem_union.mp hp with hpG | hpS
    · exact G.primes_prime p hpG
    · exact hP_small_pr p (Finset.mem_toList.mpr hpS)
  have hDisj_Pf_R : Disjoint P_fixed R := by
    rw [Finset.disjoint_left]
    intro p hpPf hpR
    have hp_10 := (Finset.mem_filter.mp hpR).2
    have hp_notG := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hpR).1).2
    rcases Finset.mem_union.mp hpPf with hpG | hpS
    · exact hp_notG hpG
    · have := (Finset.mem_filter.mp hpS).2; omega
  have hUnion_pool : P_fixed ∪ R = G.primePool := by
    ext p
    simp only [P_fixed, P_small, R, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ((h | ⟨h, _⟩) | ⟨⟨h, _⟩, _⟩)
      · exact G.primes_subset_primePool h
      · exact h.1
      · exact h
    · intro h
      by_cases hG' : p ∈ G.primes
      · exact Or.inl (Or.inl hG')
      · by_cases hlt : p < 10 ^ 200
        · exact Or.inl (Or.inr ⟨⟨h, hG'⟩, hlt⟩)
        · exact Or.inr ⟨⟨h, hG'⟩, not_lt.mp hlt⟩
  have hV_pf : ∀ v ∈ G.leftVerts, v.primeFactors ⊆ P_fixed ∪ R := fun v hv p hp ↦ by
    rw [hUnion_pool, BipartiteGCDGraph.primePool_eq]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, hv, hp⟩))
  have hW_pf : ∀ w ∈ G.rightVerts, w.primeFactors ⊆ P_fixed ∪ R := fun w hw p hp ↦ by
    rw [hUnion_pool, BipartiteGCDGraph.primePool_eq]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, hw, hp⟩)
  let expMain : ℝ := Real.exp (-(Real.log 2 / 40) * Real.exp (T / 2 - M_c))
  have hleaf_bd : ∀ L ∈ leaves,
      ∑ e ∈ E_kept ∩ (L.1 ×ˢ L.2.1), μ e.1 * μ e.2 ≤
        20480 * expMain *
          (∑ v ∈ L.1, μ v) ^ (3 / 5 : ℝ) * (∑ w ∈ L.2.1, μ w) ^ (3 / 5 : ℝ) *
          (G.valDiffPenalty) ^ (-(7 / 15 : ℝ)) *
          ∏ p ∈ P_small.toList.toFinset,
            (p : ℝ) ^ (-(7 / 20 : ℝ) * |((L.2.2.1 p : ℝ) - (L.2.2.2 p : ℝ))|) := fun L hL ↦ by
    obtain ⟨hL1, hL2⟩ := tinyLeaves_subset hL
    let f_L : ℕ → ℕ := fun q ↦ if q ∈ G.primes then G.leftVal q else L.2.2.1 q
    let f_R : ℕ → ℕ := fun q ↦ if q ∈ G.primes then G.rightVal q else L.2.2.2 q
    have hconst_L : ∀ q ∈ P_fixed,
        (∀ v ∈ L.1, padicValNat q v = f_L q) ∧ (∀ w ∈ L.2.1, padicValNat q w = f_R q) := by
      intro q hq
      rcases Finset.mem_union.mp hq with hqG | hqS
      · simp only [f_L, f_R, hqG, ↓reduceIte]
        exact ⟨fun v hv ↦ G.left_padicVal q hqG v (hL1 hv),
          fun w hw ↦ G.right_padicVal q hqG w (hL2 hw)⟩
      · have hq_notG : q ∉ G.primes := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hqS).1).2
        simp only [f_L, f_R, hq_notG, ↓reduceIte]
        exact (tinyLeaves_val_const hL).1 q (Finset.mem_toList.mpr hqS)
    have hkept_cond : ∀ e ∈ E_kept ∩ (L.1 ×ˢ L.2.1),
        (∀ p ∈ R, ¬ (padicValNat p e.1 ≠ k₀ p ∧ padicValNat p e.2 ≠ k₀ p)) ∧
        T / 2 ≤ ∑ p ∈ P_fixed.filter (fun (p : ℕ) ↦ overlapCutoff ψ e.1 e.2 < (p : ℝ) ∧
          padicValNat p e.1 ≠ padicValNat p e.2), (1 : ℝ) / (p : ℝ) := by
      intro e he
      have heK := (Finset.mem_inter.mp he).1
      have heG := (Finset.mem_filter.mp heK).1
      have ⟨hno, hsc1, hsc2⟩ := (Finset.mem_filter.mp heK).2
      refine ⟨hno, ?_⟩
      have heE := hG_E_sub heG
      have hT_sum : T ≤ overlapPrimeSum e.1 e.2 (overlapCutoff ψ e.1 e.2) :=
        (Finset.mem_filter.mp heE).2
      let D := overlapCutoff ψ e.1 e.2
      let F_all := ((e.1 / Nat.gcd e.1 e.2) * (e.2 / Nat.gcd e.1 e.2)).primeFactors.filter
        (fun p : ℕ ↦ D < (p : ℝ))
      have heVW := G.edges_mem e heG
      have h1_pos := G.left_pos e.1 heVW.1
      have h2_pos := G.right_pos e.2 heVW.2
      have hg_pos := Nat.gcd_pos_of_pos_left e.2 h1_pos
      have hq1_ne : e.1 / Nat.gcd e.1 e.2 ≠ 0 :=
        (Nat.div_pos (Nat.gcd_le_left e.2 h1_pos) hg_pos).ne'
      have hq2_ne : e.2 / Nat.gcd e.1 e.2 ≠ 0 :=
        (Nat.div_pos (Nat.gcd_le_right e.1 h2_pos) hg_pos).ne'
      have hF_sub : F_all ⊆ (P_fixed.filter (fun (p : ℕ) ↦ D < (p : ℝ) ∧
            padicValNat p e.1 ≠ padicValNat p e.2)) ∪
          (R.filter (fun (p : ℕ) ↦ padicValNat p e.1 ≠ k₀ p)) ∪
          (R.filter (fun (p : ℕ) ↦ padicValNat p e.2 ≠ k₀ p)) := by
        intro p hp
        have hp_pf := (Finset.mem_filter.mp hp).1
        have hpD := (Finset.mem_filter.mp hp).2
        have hp_pr := Nat.prime_of_mem_primeFactors hp_pf
        have hp_dvd := Nat.dvd_of_mem_primeFactors hp_pf
        have hne : padicValNat p e.1 ≠ padicValNat p e.2 := by
          intro heq
          have he1_val : padicValNat p (e.1 / Nat.gcd e.1 e.2) = 0 := by
            have hv := congrArg (padicValNat p)
              (Nat.mul_div_cancel' (Nat.gcd_dvd_left e.1 e.2)).symm
            rw [padicValNat_mul_anat hp_pr hg_pos.ne' hq1_ne,
              padicValNat_gcd_anat hp_pr (by omega) (by omega), heq, min_self] at hv; omega
          have he2_val : padicValNat p (e.2 / Nat.gcd e.1 e.2) = 0 := by
            have hw := congrArg (padicValNat p)
              (Nat.mul_div_cancel' (Nat.gcd_dvd_right e.1 e.2)).symm
            rw [padicValNat_mul_anat hp_pr hg_pos.ne' hq2_ne,
              padicValNat_gcd_anat hp_pr (by omega) (by omega), heq, min_self] at hw; omega
          have hprod0 : padicValNat p ((e.1 / Nat.gcd e.1 e.2) * (e.2 / Nat.gcd e.1 e.2)) = 0 := by
            rw [padicValNat_mul_anat hp_pr hq1_ne hq2_ne, he1_val, he2_val]
          have hdvd_p : 1 ≤ padicValNat p ((e.1 / Nat.gcd e.1 e.2) * (e.2 / Nat.gcd e.1 e.2)) :=
            (prime_pow_dvd_iff_anat hp_pr (mul_ne_zero hq1_ne hq2_ne)).mp (by simpa using hp_dvd)
          omega
        have hp_in_pool : p ∈ P_fixed ∪ R := by
          rcases hp_pr.dvd_mul.mp hp_dvd with h1 | h2
          · exact hV_pf e.1 heVW.1 (Nat.mem_primeFactors.mpr
              ⟨hp_pr, h1.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left e.1 e.2)), by omega⟩)
          · exact hW_pf e.2 heVW.2 (Nat.mem_primeFactors.mpr
              ⟨hp_pr, h2.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right e.1 e.2)), by omega⟩)
        rcases Finset.mem_union.mp hp_in_pool with hpPf | hpR
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hpPf, hpD, hne⟩))
        · by_cases h1 : padicValNat p e.1 ≠ k₀ p
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hpR, h1⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpR, by omega⟩)
      have hsum_split : T ≤ (∑ p ∈ P_fixed.filter (fun (p : ℕ) ↦ D < (p : ℝ) ∧
            padicValNat p e.1 ≠ padicValNat p e.2), (1 : ℝ) / (p : ℝ)) +
          kmTailScore R k₀ e.1 + kmTailScore R k₀ e.2 := by
        rw [overlapPrimeSum_eq] at hT_sum
        have hun : ∀ A B : Finset ℕ, ∑ p ∈ A ∪ B, (1 : ℝ) / (p : ℝ) ≤
            (∑ p ∈ A, (1 : ℝ) / (p : ℝ)) + ∑ p ∈ B, (1 : ℝ) / (p : ℝ) := fun A B ↦
          sum_union_le_of_nonneg A B _ fun p _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg p)
        calc T ≤ ∑ p ∈ F_all, (1 : ℝ) / (p : ℝ) := hT_sum
          _ ≤ ∑ p ∈ (P_fixed.filter (fun (p : ℕ) ↦ D < (p : ℝ) ∧
                  padicValNat p e.1 ≠ padicValNat p e.2)) ∪
                (R.filter (fun (p : ℕ) ↦ padicValNat p e.1 ≠ k₀ p)) ∪
                (R.filter (fun (p : ℕ) ↦ padicValNat p e.2 ≠ k₀ p)), (1 : ℝ) / (p : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hF_sub fun _ _ _ ↦ by positivity
          _ ≤ (∑ p ∈ P_fixed.filter (fun (p : ℕ) ↦ D < (p : ℝ) ∧
                  padicValNat p e.1 ≠ padicValNat p e.2), (1 : ℝ) / (p : ℝ)) +
              kmTailScore R k₀ e.1 + kmTailScore R k₀ e.2 := by
              rw [kmTailScore_eq, kmTailScore_eq]
              exact (hun _ _).trans (add_le_add (hun _ _) le_rfl)
      linarith only [hsum_split, hsc1, hsc2]
    have hkept_bd := leaf_kept_edgeMass_le (fun v hv ↦ G.left_pos v (hL1 hv))
      (fun w hw ↦ G.right_pos w (hL2 hw)) Finset.inter_subset_right
      (fun v hv ↦ hψ v (hG_V_sub (hL1 hv))) (fun w hw ↦ hψ w (hG_W_sub (hL2 hw)))
      hPf_pr hR_pr hDisj_Pf_R (fun v hv ↦ hV_pf v (hL1 hv)) (fun w hw ↦ hW_pf w (hL2 hw))
      f_L f_R k₀ hconst_L hT_ge_T0 hkept_cond
    dsimp only at hkept_bd
    have hpen_eq :
        ((∏ q ∈ P_fixed, q ^ (f_L q - f_R q) : ℕ) : ℝ) *
          ((∏ q ∈ P_fixed, q ^ (f_R q - f_L q) : ℕ) : ℝ) =
        ∏ q ∈ P_fixed, (q : ℝ) ^ |((f_L q : ℝ) - (f_R q : ℝ))| := by
      rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun q hq ↦ ?_
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (hPf_pr q hq).pos
      rw [Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast (q : ℝ), ← Real.rpow_natCast (q : ℝ),
        ← Real.rpow_add hq_pos]
      congr 1
      rcases le_or_gt (f_L q) (f_R q) with hle | hlt
      · rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero, zero_add, Nat.cast_sub hle,
          abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hle))]
        ring
      · rw [Nat.sub_eq_zero_of_le hlt.le, Nat.cast_zero, add_zero, Nat.cast_sub hlt.le,
          abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hlt))]
    have hDisj_GP : Disjoint G.primes P_small := Finset.disjoint_left.mpr fun q hqG hqS ↦
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hqS).1).2 hqG
    have hpen_rpow :
        (((∏ q ∈ P_fixed, q ^ (f_L q - f_R q) : ℕ) : ℝ) *
            ((∏ q ∈ P_fixed, q ^ (f_R q - f_L q) : ℕ) : ℝ)) ^ (-(7 / 20 : ℝ)) =
          G.valDiffPenalty ^ (-(7 / 15 : ℝ)) *
            ∏ p ∈ P_small.toList.toFinset,
              (p : ℝ) ^ (-(7 / 20 : ℝ) * |((L.2.2.1 p : ℝ) - (L.2.2.2 p : ℝ))|) := by
      rw [hpen_eq, finset_prod_rpow_eq P_fixed _ _ fun q _ ↦
        Real.rpow_nonneg (Nat.cast_nonneg q) _]
      change (∏ q ∈ G.primes ∪ P_small, _) = _
      rw [Finset.prod_union hDisj_GP]
      congr 1
      · rw [G.valDiffPenalty_eq, finset_prod_rpow_eq G.primes _ _ fun q _ ↦
          Real.rpow_nonneg (Nat.cast_nonneg q) _]
        refine Finset.prod_congr rfl fun q hq ↦ ?_
        rw [← Real.rpow_mul (Nat.cast_nonneg q), ← Real.rpow_mul (Nat.cast_nonneg q)]
        simp only [f_L, f_R, hq, ↓reduceIte]; congr 1; ring
      · rw [show P_small.toList.toFinset = P_small by ext; simp]
        refine Finset.prod_congr rfl fun q hq ↦ ?_
        have hq_notG : q ∉ G.primes := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).2
        rw [← Real.rpow_mul (Nat.cast_nonneg q)]
        simp only [f_L, f_R, hq_notG, ↓reduceIte]; rw [mul_comm]
    rw [hpen_rpow] at hkept_bd
    exact hkept_bd.trans_eq (by ring)
  have hkept_cov : ∑ e ∈ E_kept, μ e.1 * μ e.2 ≤
      (leaves.map fun L ↦ ∑ e ∈ E_kept ∩ (L.1 ×ˢ L.2.1), μ e.1 * μ e.2).sum := by
    have hpt : ∀ e ∈ E_kept, μ e.1 * μ e.2 ≤
        (leaves.map fun L ↦ if e ∈ L.1 ×ˢ L.2.1 then μ e.1 * μ e.2 else 0).sum := by
      intro e he
      have heVW := G.edges_mem e (Finset.mem_filter.mp he).1
      obtain ⟨L, hL, hvL, hwL⟩ := tinyLeaves_mem_exists (ps := P_small.toList) heVW.1 heVW.2
      have hmem : e ∈ L.1 ×ˢ L.2.1 := Finset.mem_product.mpr ⟨hvL, hwL⟩
      calc μ e.1 * μ e.2
          = if e ∈ L.1 ×ˢ L.2.1 then μ e.1 * μ e.2 else 0 := by simp only [hmem, ↓reduceIte]
        _ ≤ (leaves.map fun L' ↦ if e ∈ L'.1 ×ˢ L'.2.1 then μ e.1 * μ e.2 else 0).sum :=
            list_single_le_sum _ _ (List.mem_map.mpr ⟨L, hL, rfl⟩) fun x hx ↦ by
              obtain ⟨L', _, rfl⟩ := List.mem_map.mp hx
              split_ifs
              · exact mul_nonneg (hμ_nn _ (hG_V_sub heVW.1)) (hμ_nn _ (hG_W_sub heVW.2))
              · exact le_rfl
    have hswap : ∀ ls : List (Finset ℕ × Finset ℕ × (ℕ → ℕ) × (ℕ → ℕ)),
        (∑ e ∈ E_kept, (ls.map fun L ↦ if e ∈ L.1 ×ˢ L.2.1 then μ e.1 * μ e.2 else 0).sum) =
          (ls.map fun L ↦ ∑ e ∈ E_kept ∩ (L.1 ×ˢ L.2.1), μ e.1 * μ e.2).sum := by
      intro ls; induction ls with
      | nil => simp
      | cons L ls ih =>
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih, ← Finset.sum_filter,
          Finset.filter_mem_eq_inter, Finset.inter_comm]
    exact (Finset.sum_le_sum hpt).trans (hswap leaves).le
  have htiny_sum := tinyLeaves_rpow_sum_le G.leftVerts G.rightVerts P_small.toList
    (Finset.nodup_toList P_small) (fun p hp ↦ (hP_small_pr p hp).two_le)
    (fun v hv ↦ hμ_nn v (hG_V_sub hv)) (fun w hw ↦ hμ_nn w (hG_W_sub hw))
  have hC_small_le :
      ∏ p ∈ P_small.toList.toFinset, (1 + 10 * (p : ℝ) ^ (-(7 / 20 : ℝ))) ≤ C_tiny :=
    hC_tiny_spec fun p hp ↦
      have hpS : p ∈ P_small := by simpa using hp
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Finset.mem_filter.mp hpS).2,
        hP_small_pr p (Finset.mem_toList.mpr hpS)⟩
  have hV_mass : ∑ v ∈ G.leftVerts, μ v = G.leftMass :=
    (Finset.sum_congr rfl fun v hv ↦ (hG_w_eq_L v hv).symm).trans G.leftMass_eq.symm
  have hW_mass : ∑ w ∈ G.rightVerts, μ w = G.rightMass :=
    (Finset.sum_congr rfl fun w hw ↦ (hG_w_eq_R w hw).symm).trans G.rightMass_eq.symm
  have hE_kept_bd : ∑ e ∈ E_kept, μ e.1 * μ e.2 ≤
      C_kept * expMain * (G.leftMass * G.rightMass) ^ (3 / 5 : ℝ) *
        G.valDiffPenalty ^ (-(7 / 15 : ℝ)) := by
    let fac : ℝ := 20480 * expMain * G.valDiffPenalty ^ (-(7 / 15 : ℝ))
    have hfac_nn : 0 ≤ fac :=
      mul_nonneg (by positivity) (Real.rpow_nonneg G.valDiffPenalty_pos.le _)
    have hLR_mul_nn : 0 ≤ G.leftMass ^ (3 / 5 : ℝ) * G.rightMass ^ (3 / 5 : ℝ) :=
      mul_nonneg (Real.rpow_nonneg G.leftMass_nonneg _) (Real.rpow_nonneg G.rightMass_nonneg _)
    calc ∑ e ∈ E_kept, μ e.1 * μ e.2
        ≤ (leaves.map fun L ↦ ∑ e ∈ E_kept ∩ (L.1 ×ˢ L.2.1), μ e.1 * μ e.2).sum := hkept_cov
      _ ≤ (leaves.map fun L ↦ fac *
            ((∑ v ∈ L.1, μ v) ^ (3 / 5 : ℝ) * (∑ w ∈ L.2.1, μ w) ^ (3 / 5 : ℝ) *
              ∏ p ∈ P_small.toList.toFinset,
                (p : ℝ) ^ (-(7 / 20 : ℝ) * |((L.2.2.1 p : ℝ) - (L.2.2.2 p : ℝ))|))).sum :=
          list_sum_map_le leaves _ _ fun L hL ↦ (hleaf_bd L hL).trans_eq (by dsimp only [fac]; ring)
      _ = fac * (leaves.map fun L ↦
            (∑ v ∈ L.1, μ v) ^ (3 / 5 : ℝ) * (∑ w ∈ L.2.1, μ w) ^ (3 / 5 : ℝ) *
              ∏ p ∈ P_small.toList.toFinset,
                (p : ℝ) ^ (-(7 / 20 : ℝ) * |((L.2.2.1 p : ℝ) - (L.2.2.2 p : ℝ))|)).sum :=
          list_sum_map_mul fac leaves _
      _ ≤ fac * ((∏ p ∈ P_small.toList.toFinset, (1 + 10 * (p : ℝ) ^ (-(7 / 20 : ℝ)))) *
            ((∑ v ∈ G.leftVerts, μ v) ^ (3 / 5 : ℝ) * (∑ w ∈ G.rightVerts, μ w) ^ (3 / 5 : ℝ))) :=
          mul_le_mul_of_nonneg_left htiny_sum hfac_nn
      _ ≤ fac * (C_tiny * (G.leftMass * G.rightMass) ^ (3 / 5 : ℝ)) := by
          rw [hV_mass, hW_mass, Real.mul_rpow G.leftMass_nonneg G.rightMass_nonneg]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hC_small_le hLR_mul_nn) hfac_nn
      _ = C_kept * expMain * (G.leftMass * G.rightMass) ^ (3 / 5 : ℝ) *
            G.valDiffPenalty ^ (-(7 / 15 : ℝ)) := by dsimp only [fac, C_kept]; ring
  have hG_edges_cov : G.edges ⊆ E_both ∪ E_A ∪ E_B ∪ E_kept := fun e he ↦ by
    simp only [Finset.mem_union, Finset.mem_filter, E_both, E_A, E_B, E_kept]
    by_cases h1 : ∃ p ∈ R, padicValNat p e.1 ≠ k₀ p ∧ padicValNat p e.2 ≠ k₀ p
    · exact Or.inl (Or.inl (Or.inl ⟨he, h1⟩))
    · by_cases h2 : T / 4 < kmTailScore R k₀ e.1
      · exact Or.inl (Or.inl (Or.inr ⟨he, h2⟩))
      · by_cases h3 : T / 4 < kmTailScore R k₀ e.2
        · exact Or.inl (Or.inr ⟨he, h3⟩)
        · exact Or.inr ⟨he, fun p hp h ↦ h1 ⟨p, hp, h⟩, not_lt.mp h2, not_lt.mp h3⟩
  have hE_kept_w : ∑ e ∈ E_kept, G.weight e.1 * G.weight e.2 = ∑ e ∈ E_kept, μ e.1 * μ e.2 :=
    Finset.sum_congr rfl fun e he ↦ by
      have heVW := G.edges_mem e (Finset.mem_filter.mp he).1
      rw [hG_w_eq_L e.1 heVW.1, hG_w_eq_R e.2 heVW.2]
  have hG_em_bd : (9 / 10 : ℝ) * G.edgeMass ≤
      C_tail * Z ^ (-(3 / 4 : ℝ)) * (G.leftMass * G.rightMass) +
      C_kept * expMain * (G.leftMass * G.rightMass) ^ (3 / 5 : ℝ) *
        G.valDiffPenalty ^ (-(7 / 15 : ℝ)) := by
    let wt : ℕ × ℕ → ℝ := fun e ↦ G.weight e.1 * G.weight e.2
    have hwt_nn : ∀ e, 0 ≤ wt e := fun _ ↦ mul_nonneg (G.weight_nonneg _) (G.weight_nonneg _)
    have hsum4 : G.edgeMass ≤ (1 / 10 : ℝ) * G.edgeMass +
        C_tail * Z ^ (-(3 / 4 : ℝ)) * (G.leftMass * G.rightMass) +
        C_kept * expMain * (G.leftMass * G.rightMass) ^ (3 / 5 : ℝ) *
          G.valDiffPenalty ^ (-(7 / 15 : ℝ)) := by
      calc G.edgeMass ≤ ∑ e ∈ E_both ∪ E_A ∪ E_B ∪ E_kept, wt e := G.edgeMass_eq.symm ▸
          Finset.sum_le_sum_of_subset_of_nonneg hG_edges_cov fun e _ _ ↦ hwt_nn e
        _ ≤ (∑ e ∈ E_both, wt e) + (∑ e ∈ E_A, wt e) +
              (∑ e ∈ E_B, wt e) + (∑ e ∈ E_kept, wt e) :=
            (sum_union_le_of_nonneg _ _ wt fun e _ ↦ hwt_nn e).trans
              (add_le_add ((sum_union_le_of_nonneg _ _ wt fun e _ ↦ hwt_nn e).trans
                (add_le_add (sum_union_le_of_nonneg _ _ wt fun e _ ↦ hwt_nn e) le_rfl)) le_rfl)
        _ = (∑ e ∈ E_both, wt e) + (∑ e ∈ E_A, wt e) +
              (∑ e ∈ E_B, wt e) + (∑ e ∈ E_kept, μ e.1 * μ e.2) := by rw [hE_kept_w]
        _ ≤ (1 / 10 : ℝ) * G.edgeMass +
              2097152 * Z ^ (-(3 / 4 : ℝ)) * (G.leftMass * G.rightMass) +
              2097152 * Z ^ (-(3 / 4 : ℝ)) * (G.leftMass * G.rightMass) +
              C_kept * expMain * (G.leftMass * G.rightMass) ^ (3 / 5 : ℝ) *
                G.valDiffPenalty ^ (-(7 / 15 : ℝ)) :=
            add_le_add (add_le_add (add_le_add hbadBoth hbadA_E) hbadB_E) hE_kept_bd
        _ = _ := by dsimp only [C_tail]; ring
    linarith only [hsum4]
  by_cases hδ_small : δ ≤ Real.exp (-2 * T)
  · have h1 : (1 : ℝ) ≤ Real.exp (2 * T_1) := Real.one_le_exp (by positivity)
    calc ∑ e ∈ E, μ e.1 * μ e.2
        = δ * M₀ ^ 2 := by dsimp only [δ]; exact (div_mul_cancel₀ _ (by positivity)).symm
      _ ≤ Real.exp (-2 * T) * M₀ ^ 2 := mul_le_mul_of_nonneg_right hδ_small (sq_nonneg M₀)
      _ ≤ Real.exp (2 * T_1) * Real.exp (-2 * T) * M₀ ^ 2 := by
          have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-2 * T)).le
          nlinarith [sq_nonneg M₀]
  · exfalso
    have hK_ge_100 : 100 ≤ K_exp := by
      linarith [Real.log_nonneg (le_max_left (1 : ℝ) (max (4 * C_tail) (20 * C_kept)))]
    have hlog_tail : Real.log (4 * C_tail) ≤ K_exp := by
      linarith [Real.log_le_log (by positivity : 0 < 4 * C_tail)
        ((le_max_left (4 * C_tail) (20 * C_kept)).trans (le_max_right 1 _))]
    have hlog_kept : Real.log (20 * C_kept) ≤ K_exp := by
      linarith [Real.log_le_log (by positivity : 0 < 20 * C_kept)
        ((le_max_right (4 * C_tail) (20 * C_kept)).trans (le_max_right 1 _))]
    exact anatomy_overlap_contradiction hM_c_pos
      ((le_max_left _ _).trans ((le_max_right _ _).trans hT_ge))
      ((le_max_right _ _).trans ((le_max_right _ _).trans hT_ge))
      hK_ge_100 (by dsimp only [C_tail]; positivity) (by dsimp only [C_kept]; positivity)
      hlog_tail hlog_kept rfl rfl (lt_of_not_ge hδ_small) hδ_pos hM₀_ge1
      ((BipartiteGCDGraph.leftMass_eq _).symm ▸ (Finset.sum_congr rfl hG_w_eq_L).symm ▸
        Finset.sum_le_sum_of_subset_of_nonneg hG_V_sub fun v hv _ ↦ hμ_nn v hv)
      ((BipartiteGCDGraph.rightMass_eq _).symm ▸ (Finset.sum_congr rfl hG_w_eq_R).symm ▸
        Finset.sum_le_sum_of_subset_of_nonneg hG_W_sub fun w hw _ ↦ hμ_nn w hw)
      hLM_pos hRM_pos G.valDiffPenalty_pos hδ_gt G.edgeDensity_le_one
      (G.edgeDensity_mul_mass hLM_pos hRM_pos)
      (by rw [← BipartiteGCDGraph.barrierQuality_eq, ← hG₀_bq]; exact hG_bq_ge) hG_em_bd

/-! ### Section 4: Non-Degenerate Witness -/

section Witnesses

example : ∃ C : ℝ, 0 < C ∧
    ∑ e ∈ (({2, 3} : Finset ℕ) ×ˢ ({2, 3} : Finset ℕ)).filter
        (fun e ↦ 1 ≤ overlapPrimeSum e.1 e.2 (overlapCutoff (fun q ↦ (q : ℝ)) e.1 e.2)),
      duffinWeight (fun q ↦ (q : ℝ)) e.1 * duffinWeight (fun q ↦ (q : ℝ)) e.2 ≤
      C * Real.exp (-2) * (∑ q ∈ ({2, 3} : Finset ℕ), duffinWeight (fun q ↦ (q : ℝ)) q) ^ 2 := by
  classical
  obtain ⟨C, hC, hbd⟩ := exists_gcdGraph_overlapLevel_edgeMass_le
  refine ⟨C, hC, ?_⟩
  simpa using hbd 1 le_rfl (fun q ↦ (q : ℝ)) {2, 3} (by decide) (fun _ _ ↦ by positivity) (by
    rw [Finset.sum_pair (by norm_num), duffinWeight_eq, duffinWeight_eq]
    norm_num [Nat.totient_two, Nat.totient_prime Nat.prime_three])

example : ∃ (V_L W_L : Finset ℕ) (E_L : Finset (ℕ × ℕ)) (ψ : ℕ → ℝ)
    (P_fixed : Finset ℕ) (f_L f_R : ℕ → ℕ),
    E_L.Nonempty ∧ (∀ e ∈ E_L, 0 < duffinWeight ψ e.1 * duffinWeight ψ e.2) ∧
    let a_L := ∏ q ∈ P_fixed, q ^ (f_L q - f_R q)
    let b_L := ∏ q ∈ P_fixed, q ^ (f_R q - f_L q)
    ∑ e ∈ E_L, duffinWeight ψ e.1 * duffinWeight ψ e.2 ≤
      20480 * Real.exp (-(Real.log 2 / 40) *
          Real.exp (250 / 2 - (30 / Real.log 2 + 1 / 2 + 1))) *
        (∑ v ∈ V_L, duffinWeight ψ v) ^ (3 / 5 : ℝ) *
        (∑ w ∈ W_L, duffinWeight ψ w) ^ (3 / 5 : ℝ) *
        ((a_L : ℝ) * (b_L : ℝ)) ^ (-(7 / 20 : ℝ)) := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : Finset Nat.Primes, (125 : ℝ) ≤ ∑ p ∈ s, (1 : ℝ) / (p : ℝ) := by
    by_contra h; push Not at h
    exact Nat.Primes.not_summable_one_div
      (summable_of_sum_le (fun _ ↦ by positivity) fun u ↦ (h u).le)
  let P_fixed := s.image (fun p : Nat.Primes ↦ (p : ℕ))
  have hPf : ∀ p ∈ P_fixed, p.Prime := fun _ hp ↦
    let ⟨q, _, hq⟩ := Finset.mem_image.mp hp; hq ▸ q.property
  let v₀ := ∏ p ∈ P_fixed, p
  have hv₀_pos : 1 ≤ v₀ := Finset.prod_pos fun p hp ↦ (hPf p hp).pos
  let ψ : ℕ → ℝ := fun _ ↦ (v₀ : ℝ)⁻¹
  have hvp : ∀ p ∈ P_fixed, padicValNat p v₀ = 1 := fun p hp ↦ by
    simpa [v₀, hp] using padicValNat_prod_prime_pow hPf (fun _ ↦ 1) (hPf p hp)
  have hcut : overlapCutoff ψ v₀ 1 = 1 := by
    have hinv : (v₀ : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hv₀_pos)
    rw [overlapCutoff_eq, Nat.gcd_one_right]
    simp [ψ, mul_inv_cancel₀ (by positivity : (v₀ : ℝ) ≠ 0), hinv]
  have hdiv : 30 / Real.log 2 ≤ 60 := by
    have hlog2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at hlog2; exact (div_le_iff₀ (by linarith)).mpr (by linarith)
  refine ⟨{v₀}, {1}, {(v₀, 1)}, ψ, P_fixed, fun _ ↦ 1, fun _ ↦ 0,
    ⟨(v₀, 1), Finset.mem_singleton_self _⟩, fun e he ↦ ?_, ?_⟩
  · rw [Finset.mem_singleton.mp he, duffinWeight_eq, duffinWeight_eq]
    have : (0 : ℝ) < v₀.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hv₀_pos); positivity
  · refine leaf_kept_edgeMass_le (fun v hv ↦ by rwa [Finset.mem_singleton.mp hv])
      (fun w hw ↦ by rw [Finset.mem_singleton.mp hw]) (by simp) (fun _ _ ↦ by positivity)
      (fun _ _ ↦ by positivity) hPf (fun _ hp ↦ (Finset.notMem_empty _ hp).elim)
      (Finset.disjoint_empty_right _)
      (fun v hv ↦ (Finset.mem_singleton.mp hv).symm ▸ (Nat.primeFactors_prod hPf).symm ▸
        Finset.subset_union_left)
      (fun w hw ↦ by rw [Finset.mem_singleton.mp hw]; simp) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun q hq ↦ ⟨fun v hv ↦ by rw [Finset.mem_singleton.mp hv]; exact hvp q hq,
        fun w hw ↦ by rw [Finset.mem_singleton.mp hw,
          padicValNat_eq_factorization_anat (hPf q hq), Nat.factorization_one]; rfl⟩)
      (by linarith) fun e he ↦ ?_
    rw [Finset.mem_singleton.mp he]
    refine ⟨fun _ hp ↦ (Finset.notMem_empty _ hp).elim, ?_⟩
    have hfilt : P_fixed.filter (fun p : ℕ ↦ overlapCutoff ψ v₀ 1 < (p : ℝ) ∧
        padicValNat p v₀ ≠ padicValNat p 1) = P_fixed :=
      Finset.filter_true_of_mem fun p hp ↦ ⟨by rw [hcut]; exact_mod_cast (hPf p hp).one_lt,
        by rw [hvp p hp, padicValNat_eq_factorization_anat (hPf p hp), Nat.factorization_one]
           simp⟩
    rw [hfilt, show ∑ p ∈ P_fixed, (1 : ℝ) / (p : ℝ) = ∑ p ∈ s, (1 : ℝ) / (p : ℝ) from
      Finset.sum_image (f := fun p : ℕ ↦ (1 : ℝ) / (p : ℝ)) (g := fun p : Nat.Primes ↦ (p : ℕ))
        fun _ _ _ _ h ↦ Subtype.ext h]
    linarith

end Witnesses

end PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore

end
