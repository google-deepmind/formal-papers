module

public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.RankOneLattice

import Mathlib.Data.ZMod.Units

/-!
# Component-by-Component Korobov Rank-1 Lattice Bounds

This module constructs a component-by-component (CBC) generating vector
`QMC.cbcKorobovGenVec` in `({1, ..., n - 1} ∩ ℤ_n^×)^d` for weighted Korobov spaces of smoothness
`α > 1 / 2` and general subset weights `γ : Finset (Fin d) → ℝ`, and establishes simultaneous
lower and upper bounds on the lattice aliasing sum `QMC.latticeAliasingSum` for every composite or
prime lattice size `n ≥ 2` and every decay exponent `λ ∈ (1 / (2α), 1]`.

## Main declarations

- `QMC.totientFinset`, `QMC.card_totientFinset`, `QMC.totientFinset_nonempty`: finite reduced
  residue set `{z ∈ {1, ..., n - 1} | gcd(z, n) = 1}` of cardinality `φ(n)`.
- `QMC.cbcKorobovGenVec`, `QMC.cbcKorobovGenVec_zero`, `QMC.cbcKorobovGenVec_mem_totientFinset`:
  constructive CBC generating vector with `z_0 = 1` and `z_s ∈ totientFinset n`.
- `QMC.korobov_cbc_lower_bound`: universal lower bound
  `2 ζ(2α) γ_{0} / n^(2α) ≤ 𝒮_n(z)` for any generating vector `z`.
- `QMC.korobov_cbc_upper_bound`: constructive CBC upper bound
  `𝒮_n(z) ≤ (τ_λ C_{d, α, γ, λ}^2 / φ(n))^(1 / λ)` simultaneous in `λ ∈ (1 / (2α), 1]`.
- `QMC.korobov_cbc_bounds`: simultaneous two-sided Korobov CBC aliasing bounds.
- `QMC.korobov_cbc_witness_dimTwo_nFive`: concrete `d = 2, n = 5` witness exercising the CBC
  construction, reduced-residue cardinality, strict positivity, and two-sided aliasing bounds.

## References

* Felix Bartel, Alexander D. Gilbert, Frances Y. Kuo, Ian H. Sloan, *Minimal Subsampled Rank-1
  Lattices for Multivariate Approximation with Optimal Convergence Rate*, arXiv:2506.07729
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators ENNReal
open Finset

namespace QMC

/-! ### Reduced residue set `totientFinset` and internal Tonelli helpers -/

/-- The finite set `{z ∈ {1, ..., n - 1} | gcd(z, n) = 1}` of reduced residues modulo `n`. -/
def totientFinset (n : ℕ) : Finset ℕ := (Ico 1 n).filter fun z ↦ Nat.Coprime z n

lemma totientFinset_def (n : ℕ) :
    totientFinset n = (Ico 1 n).filter fun z ↦ Nat.Coprime z n := rfl

@[simp, grind =] lemma mem_totientFinset {n z : ℕ} :
    z ∈ totientFinset n ↔ 1 ≤ z ∧ z < n ∧ Nat.Coprime z n := by simp [totientFinset, and_assoc]

lemma card_totientFinset {n : ℕ} (hn : 2 ≤ n) : (totientFinset n).card = Nat.totient n := by
  rw [Nat.totient_eq_card_coprime]; congr 1; ext z
  simp only [mem_totientFinset, mem_filter, mem_range]
  refine ⟨fun ⟨_, hlt, hcop⟩ ↦ ⟨hlt, hcop.symm⟩, fun ⟨hlt, hcop⟩ ↦ ?_⟩
  have hz : z ≠ 0 := by rintro rfl; rw [Nat.coprime_zero_right] at hcop; omega
  exact ⟨Nat.pos_of_ne_zero hz, hlt, hcop.symm⟩

lemma totientFinset_nonempty {n : ℕ} (hn : 2 ≤ n) : (totientFinset n).Nonempty :=
  ⟨1, mem_totientFinset.2 ⟨le_rfl, by omega, Nat.coprime_one_left n⟩⟩

private lemma summable_ite_zero_cbc {α : Type*} (P : α → Prop) [DecidablePred P] {f : α → ℝ}
    (hf0 : ∀ a, 0 ≤ f a) (hf : Summable f) : Summable fun a ↦ if P a then f a else 0 :=
  Summable.of_nonneg_of_le (fun a ↦ by by_cases h : P a <;> simp [h, hf0 a])
    (fun a ↦ by by_cases h : P a <;> simp [h, hf0 a]) hf

private lemma summable_prod_mul_cbc {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf : Summable f) (hg : Summable g) (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b) :
    Summable fun p : α × β ↦ f p.1 * g p.2 :=
  (summable_prod_of_nonneg fun p ↦ mul_nonneg (hf0 p.1) (hg0 p.2)).2
    ⟨fun a ↦ hg.mul_left (f a), by simpa only [tsum_mul_left] using hf.mul_right (∑' b, g b)⟩

private lemma ennreal_tsum_fin_pi_prod_cbc : ∀ {d : ℕ} (f : Fin d → ℤ → ℝ≥0∞),
    (∑' h : Fin d → ℤ, ∏ j : Fin d, f j (h j)) = ∏ j : Fin d, ∑' x : ℤ, f j x
  | 0, _ => by simp
  | d + 1, f => by
    let e := Fin.consEquiv (fun _ : Fin (d + 1) ↦ ℤ); rw [← e.tsum_eq]
    rw [show (fun p : ℤ × (Fin d → ℤ) ↦ ∏ j : Fin (d + 1), f j (e p j)) =
      fun p : ℤ × (Fin d → ℤ) ↦ f 0 p.1 * ∏ j : Fin d, f j.succ (p.2 j) by
      ext ⟨x, h⟩; simp [e, Fin.prod_univ_succ], tsum_prod']
    simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ennreal_tsum_fin_pi_prod_cbc,
      Fin.prod_univ_succ]

private lemma ennreal_tsum_pi_prod_cbc {ι : Type*} [Fintype ι] (f : ι → ℤ → ℝ≥0∞) :
    (∑' h : ι → ℤ, ∏ j : ι, f j (h j)) = ∏ j : ι, ∑' x : ℤ, f j x := by
  let e := Fintype.equivFin ι
  let ePi : (Fin (Fintype.card ι) → ℤ) ≃ (ι → ℤ) := Equiv.piCongrLeft' (fun _ ↦ ℤ) e.symm
  rw [← ePi.tsum_eq, show (fun h : Fin (Fintype.card ι) → ℤ ↦ ∏ j : ι, f j (ePi h j)) =
    fun h ↦ ∏ k : Fin (Fintype.card ι), f (e.symm k) (h k) by
    ext h; rw [← e.symm.prod_comp]; exact prod_congr rfl fun k _ ↦ by simp [ePi],
    ennreal_tsum_fin_pi_prod_cbc, e.symm.prod_comp (fun j ↦ ∑' x : ℤ, f j x)]

private lemma ennreal_rpow_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) {lam : ℝ}
    (h0 : 0 < lam) (h1 : lam ≤ 1) : (∑ i ∈ s, f i) ^ lam ≤ ∑ i ∈ s, (f i) ^ lam := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos h0]
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact le_trans (ENNReal.rpow_add_le_add_rpow _ _ h0.le h1) (by gcongr)

private lemma ennreal_rpow_tsum_le {ι : Type*} (f : ι → ℝ≥0∞) {lam : ℝ}
    (h0 : 0 < lam) (h1 : lam ≤ 1) : (∑' i, f i) ^ lam ≤ ∑' i, (f i) ^ lam := by
  have hle : ∑' i, f i ≤ (∑' i, (f i) ^ lam) ^ lam⁻¹ := by
    rw [tsum_eq_iSup_sum]; refine iSup_le fun s ↦ ?_
    have h2 := ENNReal.rpow_le_rpow
      (le_trans (ennreal_rpow_finset_sum_le s f h0 h1) (sum_le_tsum s)) (inv_nonneg.2 h0.le)
    rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ h0.ne', ENNReal.rpow_one] at h2
  have h3 := ENNReal.rpow_le_rpow hle h0.le
  rwa [← ENNReal.rpow_mul, inv_mul_cancel₀ h0.ne', ENNReal.rpow_one] at h3

/-! ### Arithmetic averaging and 1D convolution bounds over `totientFinset n` -/

private lemma isCoprime_int_of_natAbs {a : ℤ} {n : ℕ} (h : Nat.Coprime a.natAbs n) :
    IsCoprime a (n : ℤ) := by
  have h1 : IsCoprime (a.natAbs : ℤ) (n : ℤ) := Nat.isCoprime_iff_coprime.2 h
  rcases Int.natAbs_eq a with ha | ha
  · rwa [← ha] at h1
  · rw [ha]; exact h1.neg_left

private lemma totient_mul_le_mul_totient (g n' : ℕ) : (g * n').totient ≤ g * n'.totient := by
  induction g using Nat.strong_induction_on with
  | ind g ih =>
    rcases eq_or_ne g 0 with rfl | hg0
    · simp
    rcases eq_or_ne g 1 with rfl | hg1
    · simp
    obtain ⟨p, hp, g', rfl⟩ := Nat.exists_prime_and_dvd hg1
    have hrec := ih g' (lt_mul_of_one_lt_left (Nat.pos_of_ne_zero fun h ↦ hg0 (by simp [h]))
      hp.one_lt)
    rw [mul_assoc, mul_assoc]; by_cases hdvd : p ∣ g' * n'
    · rw [Nat.totient_mul_of_dvd hdvd]; exact Nat.mul_le_mul_left p hrec
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp hdvd]
      exact le_trans (Nat.mul_le_mul_right _ (Nat.sub_le p 1)) (Nat.mul_le_mul_left p hrec)

private lemma card_totientFinset_zmod_fiber {n n' : ℕ} (hn : 2 ≤ n) (hdvd : n' ∣ n)
    (r₀ : ZMod n') :
    ((totientFinset n).filter fun c : ℕ ↦ (c : ZMod n') = r₀).card * n'.totient ≤ n.totient := by
  have hn0 : n ≠ 0 := by omega
  have : NeZero n := ⟨hn0⟩; have : NeZero n' := ⟨fun h ↦ hn0 (zero_dvd_iff.1 (h ▸ hdvd))⟩
  set S : Finset ℕ := (totientFinset n).filter fun c : ℕ ↦ (c : ZMod n') = r₀
  rcases S.eq_empty_or_nonempty with hS | ⟨c₀, hc₀⟩
  · simp [hS]
  let φ : {c : ℕ // c ∈ S} → (ZMod n)ˣ := fun c ↦
    ZMod.unitOfCoprime c.val (mem_totientFinset.1 (mem_filter.1 c.property).1).2.2
  have hφ_inj : Function.Injective φ := fun a b hab ↦ Subtype.ext (by
    have hcast : (a.val : ZMod n) = (b.val : ZMod n) := by simpa [φ] using congr_arg Units.val hab
    rwa [ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt (mem_totientFinset.1 (mem_filter.1 a.property).1).2.1,
      Nat.mod_eq_of_lt (mem_totientFinset.1 (mem_filter.1 b.property).1).2.1] at hcast)
  let u₀ := φ ⟨c₀, hc₀⟩; let y₀ := ZMod.unitsMap hdvd u₀
  have hmap_eq : ∀ c : {c : ℕ // c ∈ S}, ZMod.unitsMap hdvd (φ c) = y₀ := fun c ↦ Units.ext (by
    have hc1 : (c.val : ZMod n') = r₀ := (mem_filter.1 c.property).2
    have hc0 : (c₀ : ZMod n') = r₀ := (mem_filter.1 hc₀).2
    simp only [y₀, u₀, φ, ZMod.unitsMap_val, ZMod.coe_unitOfCoprime, ZMod.cast_natCast hdvd,
      hc1, hc0])
  let lift : (ZMod n')ˣ → (ZMod n)ˣ := fun y ↦ Classical.choose (ZMod.unitsMap_surjective hdvd y)
  have hlift : ∀ y, ZMod.unitsMap hdvd (lift y) = y := fun y ↦
    Classical.choose_spec (ZMod.unitsMap_surjective hdvd y)
  have hΨ_inj : Function.Injective fun p : {c : ℕ // c ∈ S} × (ZMod n')ˣ ↦
      lift p.2 * u₀⁻¹ * φ p.1 := fun ⟨c₁, y₁⟩ ⟨c₂, y₂⟩ heq ↦ by
    have hmap := congr_arg (ZMod.unitsMap hdvd) heq
    simp only [map_mul, map_inv, hlift, hmap_eq] at hmap
    have hy : y₁ = y₂ := by simpa [y₀] using hmap
    subst hy; exact Prod.ext (hφ_inj (mul_left_cancel heq)) rfl
  simpa [Fintype.card_prod, Fintype.card_coe, ZMod.card_units_eq_totient] using
    Fintype.card_le_of_injective _ hΨ_inj

private lemma ennreal_avg_1d_inv_rpow_le {n : ℕ} {β : ℝ} (hn : 2 ≤ n) (hβ : 1 < β) (b : ℤ) :
    ENNReal.ofReal (Nat.totient n : ℝ)⁻¹ * ∑ c ∈ totientFinset n,
      ∑' m : ℤ, (if m ≠ 0 ∧ (n : ℤ) ∣ b + m * (c : ℤ)
        then ENNReal.ofReal (|(m : ℝ)| ^ β)⁻¹ else 0) ≤
    ENNReal.ofReal (2 * realZeta β / (Nat.totient n : ℝ)) := by
  have hn_pos : 0 < n := by omega
  let g := Nat.gcd b.natAbs n; let n' := n / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hn_pos
  have hg_dvd_n : g ∣ n := Nat.gcd_dvd_right b.natAbs n
  have hgn' : g * n' = n := Nat.mul_div_cancel' hg_dvd_n
  have hn'_pos : 0 < n' := Nat.pos_of_ne_zero fun h ↦ hn_pos.ne' (by rw [← hgn', h, mul_zero])
  obtain ⟨b', hb'⟩ : (g : ℤ) ∣ b := Int.natCast_dvd.2 (Nat.gcd_dvd_left b.natAbs n)
  have hb'_cop : Nat.Coprime b'.natAbs n' := Nat.eq_of_mul_eq_mul_left hg_pos (by
    have hba : g * b'.natAbs = b.natAbs := by
      simpa [Int.natAbs_mul] using (congr_arg Int.natAbs hb').symm
    rw [← Nat.gcd_mul_left, hba, hgn', mul_one])
  let w : ℤ → ℝ≥0∞ := fun q ↦ if q = 0 then 0 else ENNReal.ofReal (|(q : ℝ)| ^ β)⁻¹
  let hit : ℤ → Finset ℕ := fun q ↦ (totientFinset n).filter fun c : ℕ ↦ (n' : ℤ) ∣ b' + q * (c : ℤ)
  have hinner_eq : ∀ c ∈ totientFinset n, (∑' m : ℤ, if m ≠ 0 ∧ (n : ℤ) ∣ b + m * (c : ℤ)
        then ENNReal.ofReal (|(m : ℝ)| ^ β)⁻¹ else 0) = ENNReal.ofReal ((g : ℝ) ^ β)⁻¹ *
        ∑' q : ℤ, if (n' : ℤ) ∣ b' + q * (c : ℤ) then w q else 0 := fun c hc ↦ by
    have hc_cop_g : IsCoprime (g : ℤ) (c : ℤ) :=
      Nat.isCoprime_iff_coprime.2 ((mem_totientFinset.1 hc).2.2.coprime_dvd_right hg_dvd_n).symm
    have hgZ_ne : (g : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hg_pos.ne'
    have hsupp : Function.support (fun m : ℤ ↦ if m ≠ 0 ∧ (n : ℤ) ∣ b + m * (c : ℤ)
        then ENNReal.ofReal (|(m : ℝ)| ^ β)⁻¹ else 0) ⊆ Set.range (fun q : ℤ ↦ (g : ℤ) * q) := by
      intro m hm
      have hcond : m ≠ 0 ∧ (n : ℤ) ∣ b + m * (c : ℤ) := by by_contra hc'; exact hm (by simp [hc'])
      have hgm : (g : ℤ) ∣ m * (c : ℤ) := by
        simpa [add_sub_cancel_left] using
          dvd_sub (dvd_trans (Int.natCast_dvd_natCast.2 hg_dvd_n) hcond.2) ⟨b', hb'⟩
      rcases hc_cop_g.dvd_of_dvd_mul_right hgm with ⟨q, rfl⟩; exact ⟨q, rfl⟩
    rw [← (mul_right_injective₀ hgZ_ne).tsum_eq hsupp, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun q ↦ ?_
    have hcond : ((g : ℤ) * q ≠ 0 ∧ (n : ℤ) ∣ b + ((g : ℤ) * q) * (c : ℤ)) ↔
        (q ≠ 0 ∧ (n' : ℤ) ∣ b' + q * (c : ℤ)) := by
      rw [show (n : ℤ) = (g : ℤ) * (n' : ℤ) by exact_mod_cast hgn'.symm, hb', mul_assoc, ← mul_add,
        mul_dvd_mul_iff_left hgZ_ne, mul_ne_zero_iff, and_iff_right hgZ_ne]
    simp only [hcond, w]; by_cases hq : q = 0
    · simp [hq]
    · by_cases hd : (n' : ℤ) ∣ b' + q * (c : ℤ)
      · simp only [hq, hd, ne_eq, not_false_eq_true, and_self, ↓reduceIte]; push_cast
        rw [abs_mul, Nat.abs_cast, Real.mul_rpow (Nat.cast_nonneg g) (abs_nonneg _),
          mul_inv, ENNReal.ofReal_mul (by positivity)]
      · simp [hq, hd]
  have hfiber_q : ∀ q : ℤ, ((hit q).card : ℝ) ≤ (Nat.totient n : ℝ) / (Nat.totient n' : ℝ) := by
    intro q; rcases (hit q).eq_empty_or_nonempty with hFq | ⟨c₀, hc₀⟩
    · simp only [hFq, card_empty, Nat.cast_zero]; positivity
    have hsub : hit q ⊆ (totientFinset n).filter fun c : ℕ ↦ (c : ZMod n') = (c₀ : ZMod n') := by
      intro c hc; refine mem_filter.2 ⟨(mem_filter.1 hc).1, ?_⟩
      rcases isCoprime_int_of_natAbs hb'_cop with ⟨x, _, hxy⟩
      have hxb : (x : ZMod n') * (b' : ZMod n') = 1 := by
        simpa [ZMod.natCast_self] using congr_arg (Int.cast (R := ZMod n')) hxy
      have hrel : ∀ a : ℕ, (n' : ℤ) ∣ b' + q * (a : ℤ) →
          (q : ZMod n') * (a : ZMod n') = -(b' : ZMod n') := fun a ha ↦ by
        have h0 : ((b' + q * (a : ℤ) : ℤ) : ZMod n') = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 ha
        push_cast at h0; exact eq_neg_of_add_eq_zero_right h0
      have hqc := hrel c (mem_filter.1 hc).2; have hqc0 := hrel c₀ (mem_filter.1 hc₀).2
      linear_combination (c : ZMod n') * hxb.symm + (x : ZMod n') * (c : ZMod n') * hqc0 -
        (x : ZMod n') * (c₀ : ZMod n') * hqc + (c₀ : ZMod n') * hxb
    rw [le_div_iff₀ (Nat.cast_pos.2 (Nat.totient_pos.2 hn'_pos))]
    exact_mod_cast le_trans (Nat.mul_le_mul_right _ (card_le_card hsub))
      (card_totientFinset_zmod_fiber hn ⟨g, by rw [mul_comm, hgn']⟩ (c₀ : ZMod n'))
  have hswap : (∑ c ∈ totientFinset n, ∑' q : ℤ, if (n' : ℤ) ∣ b' + q * (c : ℤ) then w q else 0) =
      ∑' q : ℤ, w q * ENNReal.ofReal ((hit q).card : ℝ) := by
    rw [← Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
    exact tsum_congr fun q ↦ by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm, ENNReal.ofReal_natCast]
  have hφn_pos : (0 : ℝ) < (Nat.totient n : ℝ) := Nat.cast_pos.2 (Nat.totient_pos.2 hn_pos)
  have hφn'_pos : (0 : ℝ) < (Nat.totient n' : ℝ) := Nat.cast_pos.2 (Nat.totient_pos.2 hn'_pos)
  have hφ_ineq : (Nat.totient n : ℝ) ≤ (g : ℝ) ^ β * (Nat.totient n' : ℝ) := by
    have h1 : (Nat.totient n : ℝ) ≤ (g : ℝ) * (Nat.totient n' : ℝ) := by
      have := totient_mul_le_mul_totient g n'; rw [hgn'] at this; exact_mod_cast this
    have hg_rpow : (g : ℝ) ≤ (g : ℝ) ^ β := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hg_pos : (1 : ℝ) ≤ g) hβ.le
    exact le_trans h1 (mul_le_mul_of_nonneg_right hg_rpow hφn'_pos.le)
  calc
    _ = ENNReal.ofReal (Nat.totient n : ℝ)⁻¹ * ENNReal.ofReal ((g : ℝ) ^ β)⁻¹ *
          ∑' q : ℤ, w q * ENNReal.ofReal ((hit q).card : ℝ) := by
          rw [sum_congr rfl hinner_eq, ← mul_sum, ← mul_assoc, hswap]
    _ ≤ ENNReal.ofReal (Nat.totient n : ℝ)⁻¹ * ENNReal.ofReal ((g : ℝ) ^ β)⁻¹ *
          ∑' q : ℤ, w q * ENNReal.ofReal ((Nat.totient n : ℝ) / (Nat.totient n' : ℝ)) := by
          gcongr with q; exact hfiber_q q
    _ = ENNReal.ofReal (((g : ℝ) ^ β * (Nat.totient n' : ℝ))⁻¹ * (2 * realZeta β)) := by
          rw [ENNReal.tsum_mul_right, ennreal_tsum_int_nonzero_abs_rpow_neg hβ,
            ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by linarith [realZeta_pos hβ]),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp [hφn_pos.ne', hφn'_pos.ne',
            (Real.rpow_pos_of_pos (Nat.cast_pos.2 hg_pos : (0 : ℝ) < g) β).ne']
    _ ≤ ENNReal.ofReal (2 * realZeta β / (Nat.totient n : ℝ)) := ENNReal.ofReal_le_ofReal (by
          rw [div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_right (inv_anti₀ hφn_pos hφ_ineq)
            (by linarith [realZeta_pos hβ]))

private lemma ennreal_tsum_1d_conv_le {β : ℝ} (hβ : 1 < β) {m : ℤ} (hm : m ≠ 0) :
    (∑' h : ℤ, if h ≠ 0 ∧ h + m ≠ 0 then
        ENNReal.ofReal (|(h : ℝ)| ^ β)⁻¹ * ENNReal.ofReal (|((h + m : ℤ) : ℝ)| ^ β)⁻¹ else 0) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (β + 1) * (2 * realZeta β)) *
        ENNReal.ofReal (|(m : ℝ)| ^ β)⁻¹ := by
  have hm_pos : (0 : ℝ) < |(m : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hm)
  have hβ_pos : 0 < β := lt_trans zero_lt_one hβ
  let w : ℤ → ℝ≥0∞ := fun k ↦ if k = 0 then 0 else ENNReal.ofReal (|(k : ℝ)| ^ β)⁻¹
  have hhalf_le : ∀ x : ℝ, |(m : ℝ)| / 2 ≤ |x| → (|x| ^ β)⁻¹ ≤ (2 : ℝ) ^ β * (|(m : ℝ)| ^ β)⁻¹ :=
    fun x hx ↦ by
      rw [← show ((|(m : ℝ)| / 2) ^ β)⁻¹ = (2 : ℝ) ^ β * (|(m : ℝ)| ^ β)⁻¹ by
        rw [Real.div_rpow hm_pos.le (by positivity), inv_div, div_eq_mul_inv]]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) β)
        (Real.rpow_le_rpow (by positivity) hx hβ_pos.le)
  have hpt : ∀ h : ℤ, (if h ≠ 0 ∧ h + m ≠ 0 then ENNReal.ofReal (|(h : ℝ)| ^ β)⁻¹ *
      ENNReal.ofReal (|((h + m : ℤ) : ℝ)| ^ β)⁻¹ else 0) ≤
      ENNReal.ofReal ((2 : ℝ) ^ β * (|(m : ℝ)| ^ β)⁻¹) * (w (h + m) + w h) := fun h ↦ by
    by_cases hhm : h ≠ 0 ∧ h + m ≠ 0
    · rcases hhm with ⟨hh0, hhm0⟩
      simp only [w, hh0, hhm0, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
        (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have htri : |(m : ℝ)| ≤ |(h : ℝ)| + |((h + m : ℤ) : ℝ)| := by
        rw [show (m : ℝ) = ((h + m : ℤ) : ℝ) - (h : ℝ) by push_cast; ring]
        linarith [abs_sub ((h + m : ℤ) : ℝ) (h : ℝ)]
      have hhalf : |(m : ℝ)| / 2 ≤ |(h : ℝ)| ∨ |(m : ℝ)| / 2 ≤ |((h + m : ℤ) : ℝ)| := by
        by_contra hlt; push Not at hlt; linarith
      rcases hhalf with h1 | h2
      · exact le_trans (mul_le_mul_of_nonneg_right (hhalf_le _ h1) (by positivity))
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))
      · have h3 := mul_le_mul_of_nonneg_left (hhalf_le _ h2)
          (inv_nonneg.2 (Real.rpow_nonneg (abs_nonneg (h : ℝ)) β))
        have h4 : (2 : ℝ) ^ β * (|(m : ℝ)| ^ β)⁻¹ * (|(h : ℝ)| ^ β)⁻¹ ≤
            (2 : ℝ) ^ β * (|(m : ℝ)| ^ β)⁻¹ * ((|((h + m : ℤ) : ℝ)| ^ β)⁻¹ + (|(h : ℝ)| ^ β)⁻¹) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
        linarith
    · simp only [hhm, ↓reduceIte]; exact bot_le
  have hshift : (∑' h : ℤ, w (h + m)) = ENNReal.ofReal (2 * realZeta β) := by
    rw [← ennreal_tsum_int_nonzero_abs_rpow_neg hβ]; exact (Equiv.addRight m).tsum_eq w
  calc
    _ ≤ _ := tsum_le_tsum hpt
    _ = ENNReal.ofReal ((2 : ℝ) ^ β * (|(m : ℝ)| ^ β)⁻¹) *
          (ENNReal.ofReal (2 * realZeta β) + ENNReal.ofReal (2 * realZeta β)) := by
          rw [ENNReal.tsum_mul_left, CompleteLattice.summable.tsum_add CompleteLattice.summable,
            hshift, ennreal_tsum_int_nonzero_abs_rpow_neg hβ]
    _ = ENNReal.ofReal ((2 : ℝ) ^ (β + 1) * (2 * realZeta β)) *
          ENNReal.ofReal (|(m : ℝ)| ^ β)⁻¹ := by
          rw [← ENNReal.ofReal_add (by linarith [realZeta_pos hβ]) (by linarith [realZeta_pos hβ]),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul
              (mul_nonneg (by positivity) (by linarith [realZeta_pos hβ]))]
          congr 1; rw [Real.rpow_add zero_lt_two, Real.rpow_one]; ring

/-! ### Per-coordinate slice decomposition and CBC averaging -/

section CBCSlice
variable {d : ℕ}

private lemma ennreal_avg_1d_coordFactor_le {n : ℕ} {α lam : ℝ} (hn : 2 ≤ n)
    (hβ : 1 < 2 * α * lam) (u v : Finset (Fin d)) (s : Fin d) (hs : s ∈ u ∪ v) (b : ℤ) :
    ENNReal.ofReal (Nat.totient n : ℝ)⁻¹ * ∑ c ∈ totientFinset n,
      ∑' xy : ℤ × ℤ, (if xy.2 ≠ xy.1 ∧ (n : ℤ) ∣ b + (xy.2 - xy.1) * (c : ℤ)
        then korobovCoordFactor (2 * α * lam) u s xy.1 *
          korobovCoordFactor (2 * α * lam) v s xy.2 else 0) ≤
    ENNReal.ofReal ((korobovTau α lam / (Nat.totient n : ℝ)) *
      (2 * realZeta (2 * α * lam)) ^ ((if s ∈ u then 1 else 0) + (if s ∈ v then 1 else 0))) := by
  set β : ℝ := 2 * α * lam
  have hτ1 : (1 : ℝ) ≤ korobovTau α lam := by
    rw [korobovTau_def]; linarith [Real.rpow_pos_of_pos zero_lt_two (4 * α * lam + 1)]
  have hτ2 : (2 : ℝ) ^ (β + 1) ≤ korobovTau α lam := by
    rw [korobovTau_def]
    linarith [Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by linarith : β + 1 ≤ 4 * α * lam + 1)]
  by_cases hsu : s ∈ u <;> by_cases hsv : s ∈ v
  · simp only [hsu, hsv, ↓reduceIte]
    let e : ℤ × ℤ ≃ ℤ × ℤ :=
      { toFun := fun p ↦ (p.2, p.1 + p.2), invFun := fun p ↦ (p.2 - p.1, p.1)
        left_inv := fun ⟨_, _⟩ ↦ by ext <;> dsimp; ring
        right_inv := fun ⟨_, _⟩ ↦ by ext <;> dsimp; ring }
    let f1d : ℕ → ℝ≥0∞ := fun c ↦
      ∑' m : ℤ, if m ≠ 0 ∧ (n : ℤ) ∣ b + m * (c : ℤ) then ENNReal.ofReal (|(m : ℝ)| ^ β)⁻¹ else 0
    have hconv_c : ∀ c : ℕ, (∑' xy : ℤ × ℤ, if xy.2 ≠ xy.1 ∧ (n : ℤ) ∣ b + (xy.2 - xy.1) * (c : ℤ)
        then korobovCoordFactor β u s xy.1 * korobovCoordFactor β v s xy.2 else 0) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (β + 1) * (2 * realZeta β)) * f1d c := fun c ↦ by
      rw [← e.tsum_eq, tsum_prod', ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun m ↦ ?_; by_cases hmc : m ≠ 0 ∧ (n : ℤ) ∣ b + m * (c : ℤ)
      · rw [ite_eq_left_iff.2 fun h ↦ absurd hmc h]
        have hpt : (∑' h : ℤ, if (e (m, h)).2 ≠ (e (m, h)).1 ∧
            (n : ℤ) ∣ b + ((e (m, h)).2 - (e (m, h)).1) * (c : ℤ)
            then korobovCoordFactor β u s (e (m, h)).1 *
              korobovCoordFactor β v s (e (m, h)).2 else 0) =
            ∑' h : ℤ, if h ≠ 0 ∧ h + m ≠ 0 then ENNReal.ofReal (|(h : ℝ)| ^ β)⁻¹ *
              ENNReal.ofReal (|((h + m : ℤ) : ℝ)| ^ β)⁻¹ else 0 := tsum_congr fun h ↦ by
          change (if m + h ≠ h ∧ (n : ℤ) ∣ b + (m + h - h) * (c : ℤ)
            then korobovCoordFactor β u s h * korobovCoordFactor β v s (m + h) else 0) = _
          have hcond : m + h ≠ h ∧ (n : ℤ) ∣ b + (m + h - h) * (c : ℤ) := by
            rw [add_sub_cancel_right]; exact ⟨by simp [hmc.1], hmc.2⟩
          rw [ite_eq_left hcond, korobovCoordFactor_of_mem hsu, korobovCoordFactor_of_mem hsv,
            add_comm m h]
          by_cases hh : h = 0 <;> by_cases hhm : h + m = 0 <;> simp [hh, hhm]
        rw [hpt]; exact ennreal_tsum_1d_conv_le hβ hmc.1
      · have hz : ∀ h : ℤ, (if (e (m, h)).2 ≠ (e (m, h)).1 ∧
            (n : ℤ) ∣ b + ((e (m, h)).2 - (e (m, h)).1) * (c : ℤ)
            then korobovCoordFactor β u s (e (m, h)).1 *
              korobovCoordFactor β v s (e (m, h)).2 else 0) = 0 := fun h ↦ by simp [e, hmc]
        simp [hz, hmc]
    calc
      _ ≤ ENNReal.ofReal (Nat.totient n : ℝ)⁻¹ * ∑ c ∈ totientFinset n,
            ENNReal.ofReal ((2 : ℝ) ^ (β + 1) * (2 * realZeta β)) * f1d c := by
            gcongr with c _; exact hconv_c c
      _ = ENNReal.ofReal ((2 : ℝ) ^ (β + 1) * (2 * realZeta β)) *
            (ENNReal.ofReal (Nat.totient n : ℝ)⁻¹ * ∑ c ∈ totientFinset n, f1d c) := by
            rw [← mul_sum]; ring
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (β + 1) * (2 * realZeta β)) *
            ENNReal.ofReal (2 * realZeta β / (Nat.totient n : ℝ)) := by
            gcongr; exact ennreal_avg_1d_inv_rpow_le hn hβ b
      _ ≤ _ := by
            rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity) (by linarith [realZeta_pos hβ]))]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [show (2 : ℝ) ^ (β + 1) * (2 * realZeta β) *
                (2 * realZeta β / (Nat.totient n : ℝ)) =
                (2 : ℝ) ^ (β + 1) * (2 * realZeta β) ^ 2 / (Nat.totient n : ℝ) by ring,
              div_mul_eq_mul_div]
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hτ2 (by positivity)) (Nat.cast_nonneg _)
  · simp only [hsu, hsv, ↓reduceIte, add_zero, pow_one]
    have hrew : ∀ c : ℕ, (∑' xy : ℤ × ℤ, if xy.2 ≠ xy.1 ∧ (n : ℤ) ∣ b + (xy.2 - xy.1) * (c : ℤ)
        then korobovCoordFactor β u s xy.1 * korobovCoordFactor β v s xy.2 else 0) = ∑' x : ℤ,
          if x ≠ 0 ∧ (n : ℤ) ∣ (-b) + x * (c : ℤ) then ENNReal.ofReal (|(x : ℝ)| ^ β)⁻¹ else 0 :=
      fun c ↦ by
        rw [tsum_prod']; refine tsum_congr fun x ↦ ?_
        rw [tsum_eq_single (0 : ℤ) (fun y hy ↦ by simp [hsv, hy])]
        simp only [korobovCoordFactor_of_mem hsu, korobovCoordFactor_of_notMem hsv, ↓reduceIte,
          mul_one, zero_sub, neg_mul]
        have hdvd : (n : ℤ) ∣ b + -(x * (c : ℤ)) ↔ (n : ℤ) ∣ (-b) + x * (c : ℤ) := by
          rw [← dvd_neg]; exact iff_of_eq (congr_arg _ (by ring))
        by_cases hx : x = 0 <;> simp [hx, Ne.symm, hdvd]
    simp_rw [hrew]
    refine le_trans (ennreal_avg_1d_inv_rpow_le hn hβ (-b)) (ENNReal.ofReal_le_ofReal ?_)
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith [realZeta_pos hβ]) (Nat.cast_nonneg _)
  · simp only [hsu, hsv, ↓reduceIte, zero_add, pow_one]
    have hrew : ∀ c : ℕ, (∑' xy : ℤ × ℤ, if xy.2 ≠ xy.1 ∧ (n : ℤ) ∣ b + (xy.2 - xy.1) * (c : ℤ)
        then korobovCoordFactor β u s xy.1 * korobovCoordFactor β v s xy.2 else 0) = ∑' y : ℤ,
          if y ≠ 0 ∧ (n : ℤ) ∣ b + y * (c : ℤ) then ENNReal.ofReal (|(y : ℝ)| ^ β)⁻¹ else 0 :=
      fun c ↦ by
        rw [tsum_prod', tsum_eq_single (0 : ℤ) (fun x hx ↦ by simp [hsu, hx])]
        refine tsum_congr fun y ↦ ?_
        simp only [korobovCoordFactor_of_notMem hsu, korobovCoordFactor_of_mem hsv, ↓reduceIte,
          one_mul, sub_zero]
        by_cases hy : y = 0 <;> simp [hy]
    simp_rw [hrew]
    refine le_trans (ennreal_avg_1d_inv_rpow_le hn hβ b) (ENNReal.ofReal_le_ofReal ?_)
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith [realZeta_pos hβ]) (Nat.cast_nonneg _)
  · exact absurd hs (by simp [hsu, hsv])

private def activeMaxDiff (s : Fin d) (u v : Finset (Fin d)) : Prop :=
  s ∈ u ∪ v ∧ ∀ j : Fin d, s < j → (j ∈ u ↔ j ∈ v)

private instance (s : Fin d) (u v : Finset (Fin d)) : Decidable (activeMaxDiff s u v) := by
  unfold activeMaxDiff; infer_instance

private lemma card_activeMaxDiff_le (u v : Finset (Fin d)) :
    (univ.filter fun s : Fin d ↦ activeMaxDiff s u v).card ≤ max 1 u.card * max 1 v.card := by
  set M := univ.filter fun s : Fin d ↦ activeMaxDiff s u v
  have hmax : M.card ≤ max u.card v.card := by
    rcases M.eq_empty_or_nonempty with hM | hM
    · simp [hM]
    let s₀ := M.min' hM; have hs₀M : activeMaxDiff s₀ u v := (mem_filter.1 (M.min'_mem hM)).2
    rcases mem_union.1 hs₀M.1 with hs₀u | hs₀v
    · refine le_trans (card_le_card fun s hs ↦ ?_) (le_max_left _ _)
      rcases eq_or_lt_of_le (M.min'_le s hs) with h | hlt
      · exact h ▸ hs₀u
      · rcases mem_union.1 (mem_filter.1 hs).2.1 with hsu | hsv
        · exact hsu
        · exact (hs₀M.2 s hlt).2 hsv
    · refine le_trans (card_le_card fun s hs ↦ ?_) (le_max_right _ _)
      rcases eq_or_lt_of_le (M.min'_le s hs) with h | hlt
      · exact h ▸ hs₀v
      · rcases mem_union.1 (mem_filter.1 hs).2.1 with hsu | hsv
        · exact (hs₀M.2 s hlt).1 hsu
        · exact hsv
  refine le_trans hmax (max_le ?_ ?_)
  · have h1 := Nat.mul_le_mul_left (max 1 u.card) (le_max_left 1 v.card)
    rw [mul_one] at h1; exact le_trans (le_max_right 1 u.card) h1
  · have h2 := Nat.mul_le_mul_right (max 1 v.card) (le_max_left 1 u.card)
    rw [one_mul] at h2; exact le_trans (le_max_right 1 v.card) h2

private def intDotPrefix (s : Fin d) (l z : Fin d → ℤ) : ℤ := ∑ j ∈ Iic s, l j * z j

private def sliceCond (n : ℕ) (s : Fin d) (z : Fin d → ℤ) (p : (Fin d → ℤ) × (Fin d → ℤ)) : Prop :=
  (p.2 s ≠ p.1 s ∧ ∀ j : Fin d, s < j → p.2 j = p.1 j) ∧ (n : ℤ) ∣ intDotPrefix s (p.2 - p.1) z

private instance (n : ℕ) (s : Fin d) (z : Fin d → ℤ) : DecidablePred (sliceCond n s z) :=
  fun _ ↦ by unfold sliceCond; infer_instance

private noncomputable def cbcSlice (n : ℕ) (r : (Fin d → ℤ) → ℝ) (s : Fin d) (z : Fin d → ℤ) : ℝ :=
  ∑' p : (Fin d → ℤ) × (Fin d → ℤ), if sliceCond n s z p then (r p.1)⁻¹ * (r p.2)⁻¹ else 0

private lemma cbcSlice_nonneg (n : ℕ) {r : (Fin d → ℤ) → ℝ} (hr : ∀ h, 0 ≤ r h)
    (s : Fin d) (z : Fin d → ℤ) : 0 ≤ cbcSlice n r s z :=
  tsum_nonneg fun p ↦ by
    split_ifs
    · exact mul_nonneg (inv_nonneg.2 (hr p.1)) (inv_nonneg.2 (hr p.2))
    · exact le_rfl

private lemma cbcSlice_congr_prefix (n : ℕ) (r : (Fin d → ℤ) → ℝ) (s : Fin d)
    {z₁ z₂ : Fin d → ℤ} (h : ∀ j : Fin d, j ≤ s → z₁ j = z₂ j) :
    cbcSlice n r s z₁ = cbcSlice n r s z₂ :=
  tsum_congr fun p ↦ by
    have hdot : intDotPrefix s (p.2 - p.1) z₁ = intDotPrefix s (p.2 - p.1) z₂ :=
      sum_congr rfl fun j hj ↦ by rw [h j (mem_Iic.1 hj)]
    simp only [sliceCond, hdot]

private lemma cbcSlice_zero_const {n : ℕ} (hd : 0 < d) (r : (Fin d → ℤ) → ℝ)
    (z : Fin d → ℤ) {c : ℕ} (hc : Nat.Coprime c n) :
    cbcSlice n r ⟨0, hd⟩ (Function.update z ⟨0, hd⟩ 1) =
      cbcSlice n r ⟨0, hd⟩ (Function.update z ⟨0, hd⟩ (c : ℤ)) :=
  tsum_congr fun p ↦ by
    have hIic : Iic (⟨0, hd⟩ : Fin d) = {⟨0, hd⟩} := by
      ext j; simp only [mem_Iic, mem_singleton, Fin.ext_iff, Fin.le_iff_val_le_val]; omega
    have h1 : intDotPrefix ⟨0, hd⟩ (p.2 - p.1) (Function.update z ⟨0, hd⟩ 1) =
        p.2 ⟨0, hd⟩ - p.1 ⟨0, hd⟩ := by simp [intDotPrefix, hIic]
    have h2 : intDotPrefix ⟨0, hd⟩ (p.2 - p.1) (Function.update z ⟨0, hd⟩ (c : ℤ)) =
        (p.2 ⟨0, hd⟩ - p.1 ⟨0, hd⟩) * (c : ℤ) := by simp [intDotPrefix, hIic]
    have hdvd : (n : ℤ) ∣ p.2 ⟨0, hd⟩ - p.1 ⟨0, hd⟩ ↔
        (n : ℤ) ∣ (p.2 ⟨0, hd⟩ - p.1 ⟨0, hd⟩) * (c : ℤ) :=
      ⟨fun h ↦ dvd_mul_of_dvd_left h _,
       fun h ↦ (Nat.isCoprime_iff_coprime.2 hc.symm).dvd_of_dvd_mul_right h⟩
    simp only [sliceCond, h1, h2, hdvd]

private lemma latticeAliasingSum_eq_sum_cbcSlice (n : ℕ) {r : (Fin d → ℤ) → ℝ}
    (z : Fin d → ℤ) (hr : ∀ h, 0 ≤ r h) (hsum : Summable fun h ↦ (r h)⁻¹) :
    latticeAliasingSum n r z = ∑ s : Fin d, cbcSlice n r s z := by
  rw [latticeAliasingSum_eq_tsum_prod n z hr hsum]
  have hprod_all := summable_prod_mul_cbc hsum hsum (fun h ↦ inv_nonneg.2 (hr h))
    (fun k ↦ inv_nonneg.2 (hr k))
  simp only [cbcSlice]
  rw [← Summable.tsum_finsetSum fun s _ ↦ summable_ite_zero_cbc (sliceCond n s z)
    (fun p ↦ mul_nonneg (inv_nonneg.2 (hr p.1)) (inv_nonneg.2 (hr p.2))) hprod_all]
  refine tsum_congr fun p ↦ ?_; by_cases hne : p.2 ≠ p.1
  · let D := univ.filter fun j : Fin d ↦ p.2 j ≠ p.1 j
    have hD : D.Nonempty := by
      rcases Function.ne_iff.1 hne with ⟨j, hj⟩; exact ⟨j, mem_filter.2 ⟨mem_univ j, hj⟩⟩
    let s₀ := D.max' hD
    have hs₀_ne : p.2 s₀ ≠ p.1 s₀ := (mem_filter.1 (D.max'_mem hD)).2
    have hs₀_gt : ∀ j : Fin d, s₀ < j → p.2 j = p.1 j := fun j hj ↦ by
      by_contra hjp; exact not_lt_of_ge (D.le_max' j (mem_filter.2 ⟨mem_univ j, hjp⟩)) hj
    have hdot_eq : intDot (p.2 - p.1) z = intDotPrefix s₀ (p.2 - p.1) z := by
      rw [intDot_def, intDotPrefix, ← sum_subset (subset_univ (Iic s₀))]
      intro j _ hj; simp [hs₀_gt j (lt_of_not_ge (by simpa using hj))]
    have huniq : ∀ s : Fin d, (p.2 s ≠ p.1 s ∧ ∀ j : Fin d, s < j → p.2 j = p.1 j) ↔ s = s₀ := by
      intro s; refine ⟨fun ⟨hs1, hs2⟩ ↦ ?_, fun h ↦ h ▸ ⟨hs₀_ne, hs₀_gt⟩⟩
      rcases lt_trichotomy s s₀ with hlt | rfl | hgt
      · exact absurd (hs2 s₀ hlt) hs₀_ne
      · rfl
      · exact absurd (hs₀_gt s hgt) hs1
    simp_rw [sliceCond, huniq]
    rw [sum_eq_single s₀ (fun s _ hs ↦ by simp [hs]) (fun h ↦ absurd (mem_univ s₀) h)]
    simp [hne, hdot_eq]
  · simp [sliceCond, not_not.1 hne]

private noncomputable def cbcKorobovPrefix (n : ℕ) (hn : 2 ≤ n) (d : ℕ) (α : ℝ)
    (γ : Finset (Fin d) → ℝ) : ℕ → (Fin d → ℤ)
  | 0 => fun _ ↦ 0
  | m + 1 =>
    let zPrev := cbcKorobovPrefix n hn d α γ m
    if hm : m < d then
      if m = 0 then Function.update zPrev ⟨m, hm⟩ 1
      else
        let cStar := Classical.choose ((totientFinset n).exists_min_image
          (fun c ↦ cbcSlice n (korobovWeight α γ) ⟨m, hm⟩ (Function.update zPrev ⟨m, hm⟩ (c : ℤ)))
          (totientFinset_nonempty hn))
        Function.update zPrev ⟨m, hm⟩ (cStar : ℤ)
    else zPrev

private noncomputable def uvTerm (α lam : ℝ) (γ : Finset (Fin d) → ℝ)
    (u v : Finset (Fin d)) (p : (Fin d → ℤ) × (Fin d → ℤ)) : ℝ≥0∞ :=
  ENNReal.ofReal ((γ u) ^ lam) * ENNReal.ofReal ((γ v) ^ lam) *
    ((∏ j : Fin d, korobovCoordFactor (2 * α * lam) u j (p.1 j)) *
     (∏ j : Fin d, korobovCoordFactor (2 * α * lam) v j (p.2 j)))

private noncomputable def uvBound (α lam : ℝ) (γ : Finset (Fin d) → ℝ)
    (u v : Finset (Fin d)) : ℝ :=
  ((γ u) ^ lam * (2 * realZeta (2 * α * lam)) ^ u.card) *
  ((γ v) ^ lam * (2 * realZeta (2 * α * lam)) ^ v.card)

private lemma ennreal_avg_cbcSlice_uv_le {n : ℕ} {α lam : ℝ} {γ : Finset (Fin d) → ℝ}
    (hn : 2 ≤ n) (hγ : ∀ u, 0 < γ u) (hβ : 1 < 2 * α * lam)
    (s : Fin d) (z : Fin d → ℤ) (u v : Finset (Fin d)) :
    ENNReal.ofReal (Nat.totient n : ℝ)⁻¹ * ∑ c ∈ totientFinset n,
      ∑' p : (Fin d → ℤ) × (Fin d → ℤ),
        (if sliceCond n s (Function.update z s (c : ℤ)) p then uvTerm α lam γ u v p else 0) ≤
    if activeMaxDiff s u v then
      ENNReal.ofReal ((korobovTau α lam / (Nat.totient n : ℝ)) * uvBound α lam γ u v) else 0 := by
  set β : ℝ := 2 * α * lam; by_cases hcompat : activeMaxDiff s u v
  · rw [ite_eq_left_iff.2 fun h ↦ absurd hcompat h]
    let es := Equiv.funSplitAt s ℤ
    let eProd : (({j : Fin d // j ≠ s} → ℤ) × ({j : Fin d // j ≠ s} → ℤ)) × (ℤ × ℤ) ≃
        (Fin d → ℤ) × (Fin d → ℤ) :=
      { toFun := fun q ↦ (es.symm (q.2.1, q.1.1), es.symm (q.2.2, q.1.2))
        invFun := fun p ↦ (((es p.1).2, (es p.2).2), ((es p.1).1, (es p.2).1))
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ by simp [es]
        right_inv := fun ⟨h, k⟩ ↦ Prod.ext (es.symm_apply_apply h) (es.symm_apply_apply k) }
    let bOf : ({j : Fin d // j ≠ s} → ℤ) × ({j : Fin d // j ≠ s} → ℤ) → ℤ := fun hk' ↦
      ∑ j : {j : Fin d // j ≠ s}, if j.val < s then (hk'.2 j - hk'.1 j) * z j.val else 0
    have hdot_split : ∀ hk' (x y : ℤ) (c : ℕ),
        intDotPrefix s ((eProd (hk', (x, y))).2 - (eProd (hk', (x, y))).1)
          (Function.update z s (c : ℤ)) = bOf hk' + (y - x) * (c : ℤ) := fun ⟨h', k'⟩ x y c ↦ by
      rw [intDotPrefix, show Iic s = insert s (Iio s) by ext j; simp [le_iff_eq_or_lt],
        sum_insert notMem_Iio_self, add_comm]; congr 1
      · dsimp only [bOf]; rw [← sum_filter]
        exact sum_bij (fun j hj ↦ ⟨j, (mem_Iio.1 hj).ne⟩)
          (fun j hj ↦ mem_filter.2 ⟨mem_univ _, mem_Iio.1 hj⟩)
          (fun _ _ _ _ h ↦ congr_arg Subtype.val h)
          (fun j hj ↦ ⟨j.val, mem_Iio.2 (mem_filter.1 hj).2, rfl⟩)
          (fun j hj ↦ by simp [eProd, es, (mem_Iio.1 hj).ne])
      · simp [eProd, es]
    have hprod_split : ∀ (w : Finset (Fin d)) (x : ℤ) (f' : {j : Fin d // j ≠ s} → ℤ),
        (∏ j : Fin d, korobovCoordFactor β w j (es.symm (x, f') j)) =
        korobovCoordFactor β w s x *
          ∏ j : {j : Fin d // j ≠ s}, korobovCoordFactor β w j.val (f' j) := fun w x f' ↦ by
      rw [← mul_prod_erase univ _ (mem_univ s)]; congr 1
      · simp [es]
      · exact prod_bij (fun j hj ↦ ⟨j, (mem_erase.1 hj).1⟩) (fun _ _ ↦ mem_univ _)
          (fun _ _ _ _ h ↦ congr_arg Subtype.val h)
          (fun j _ ↦ ⟨j.val, mem_erase.2 ⟨j.property, mem_univ _⟩, rfl⟩)
          (fun j hj ↦ by simp [es, (mem_erase.1 hj).1])
    let outW : ({j : Fin d // j ≠ s} → ℤ) × ({j : Fin d // j ≠ s} → ℤ) → ℝ≥0∞ := fun hk' ↦
      (∏ j : {j : Fin d // j ≠ s}, korobovCoordFactor β u j.val (hk'.1 j)) *
      (∏ j : {j : Fin d // j ≠ s}, korobovCoordFactor β v j.val (hk'.2 j))
    let inner : ℕ → (({j : Fin d // j ≠ s} → ℤ) × ({j : Fin d // j ≠ s} → ℤ)) → ℝ≥0∞ :=
      fun c hk' ↦ ∑' xy : ℤ × ℤ, if xy.2 ≠ xy.1 ∧ (n : ℤ) ∣ bOf hk' + (xy.2 - xy.1) * (c : ℤ)
        then korobovCoordFactor β u s xy.1 * korobovCoordFactor β v s xy.2 else 0
    have htsum_outW : ∑' hk', outW hk' = ENNReal.ofReal ((2 * realZeta β) ^ (u.erase s).card *
        (2 * realZeta β) ^ (v.erase s).card) := by
      dsimp only [outW]; rw [tsum_prod']
      simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ennreal_tsum_pi_prod_cbc]
      have hpe : ∀ w : Finset (Fin d),
          (∏ j : {j : Fin d // j ≠ s}, ∑' x : ℤ, korobovCoordFactor β w j.val x) =
            ENNReal.ofReal ((2 * realZeta β) ^ (w.erase s).card) := fun w ↦ by
        simp_rw [tsum_korobovCoordFactor hβ w, prod_ite, prod_const, one_pow, mul_one,
          ENNReal.ofReal_pow (by linarith [realZeta_pos hβ] : 0 ≤ 2 * realZeta β)]
        congr 1; exact card_bij (fun j _ ↦ j.val)
          (fun j hj ↦ mem_erase.2 ⟨j.property, (mem_filter.1 hj).2⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun j hj ↦ ⟨⟨j, (mem_erase.1 hj).1⟩, mem_filter.2 ⟨mem_univ _, (mem_erase.1 hj).2⟩, rfl⟩)
      rw [hpe u, hpe v, ← ENNReal.ofReal_mul (pow_nonneg (by linarith [realZeta_pos hβ]) _)]
    have hdrop_c : ∀ c : ℕ, (∑' p : (Fin d → ℤ) × (Fin d → ℤ),
          if sliceCond n s (Function.update z s (c : ℤ)) p then uvTerm α lam γ u v p else 0) ≤
        ENNReal.ofReal ((γ u) ^ lam) * ENNReal.ofReal ((γ v) ^ lam) *
          ∑' hk', outW hk' * inner c hk' := fun c ↦ by
      rw [← eProd.tsum_eq, ← ENNReal.tsum_mul_left, tsum_prod']
      refine tsum_le_tsum fun hk' ↦ ?_; rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun ⟨x, y⟩ ↦ ?_
      have hdot := hdot_split hk' x y c
      have hps1 : (eProd (hk', (x, y))).1 s = x := by simp [eProd, es]
      have hps2 : (eProd (hk', (x, y))).2 s = y := by simp [eProd, es]
      simp only [sliceCond, hdot, hps1, hps2]; split_ifs with h1 h2
      · change ENNReal.ofReal ((γ u) ^ lam) * ENNReal.ofReal ((γ v) ^ lam) *
            ((∏ j, korobovCoordFactor β u j (es.symm (x, hk'.1) j)) *
             (∏ j, korobovCoordFactor β v j (es.symm (y, hk'.2) j))) ≤ _
        rw [hprod_split u x hk'.1, hprod_split v y hk'.2]
        dsimp only [outW]; exact le_of_eq (by ring)
      · exact absurd ⟨h1.1.1, h1.2⟩ h2
      · exact bot_le
      · simp
    have hcard_split : ∀ w : Finset (Fin d),
        w.card = (w.erase s).card + (if s ∈ w then 1 else 0) := fun w ↦ by
      by_cases hsw : s ∈ w
      · simp only [hsw, ↓reduceIte]; exact (card_erase_add_one hsw).symm
      · simp [hsw]
    calc
      _ ≤ ENNReal.ofReal (Nat.totient n : ℝ)⁻¹ * ∑ c ∈ totientFinset n,
            ENNReal.ofReal ((γ u) ^ lam) * ENNReal.ofReal ((γ v) ^ lam) *
              ∑' hk', outW hk' * inner c hk' := by gcongr with c _; exact hdrop_c c
      _ = ENNReal.ofReal ((γ u) ^ lam) * ENNReal.ofReal ((γ v) ^ lam) *
            ∑' hk', outW hk' * (ENNReal.ofReal (Nat.totient n : ℝ)⁻¹ *
              ∑ c ∈ totientFinset n, inner c hk') := by
            rw [← mul_sum, ← Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable,
              mul_left_comm, ← ENNReal.tsum_mul_left]
            congr 1; refine tsum_congr fun hk' ↦ ?_; rw [← mul_sum]; ring
      _ ≤ ENNReal.ofReal ((γ u) ^ lam) * ENNReal.ofReal ((γ v) ^ lam) *
            ∑' hk', outW hk' * ENNReal.ofReal ((korobovTau α lam / (Nat.totient n : ℝ)) *
              (2 * realZeta β) ^ ((if s ∈ u then 1 else 0) + (if s ∈ v then 1 else 0))) := by
            gcongr with hk'; exact ennreal_avg_1d_coordFactor_le hn hβ u v s hcompat.1 (bOf hk')
      _ = _ := by
            rw [ENNReal.tsum_mul_right, htsum_outW,
              ← ENNReal.ofReal_mul (Real.rpow_nonneg (hγ u).le lam),
              ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg (by linarith [realZeta_pos hβ]) _)
                (pow_nonneg (by linarith [realZeta_pos hβ]) _)),
              ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (hγ u).le lam)
                (Real.rpow_nonneg (hγ v).le lam))]
            congr 1; dsimp only [uvBound]
            rw [hcard_split u, hcard_split v, pow_add, pow_add, pow_add]; ring
  · rw [ite_eq_right_iff.2 fun h ↦ absurd h hcompat]
    have hzero : ∀ (c : ℕ) (p : (Fin d → ℤ) × (Fin d → ℤ)),
        (if sliceCond n s (Function.update z s (c : ℤ)) p
          then uvTerm α lam γ u v p else 0) = 0 := fun c ⟨h, k⟩ ↦ by
      split_ifs with hcond
      · dsimp only [sliceCond, uvTerm] at hcond ⊢; by_contra hne
        have hu_eq := korobovCoordFactor_prod_ne_zero_iff (β := 2 * α * lam) (u := u) (h := h)
          (fun hp ↦ hne (by simp [hp]))
        have hv_eq := korobovCoordFactor_prod_ne_zero_iff (β := 2 * α * lam) (u := v) (h := k)
          (fun hp ↦ hne (by simp [hp]))
        apply hcompat; refine ⟨?_, fun j hj ↦ by rw [hu_eq, hv_eq, hcond.1.2 j hj]⟩
        rw [mem_union, hu_eq, hv_eq]
        by_contra h0; push Not at h0; exact hcond.1.1 (by rw [h0.1, h0.2])
      · rfl
    simp [hzero]

private lemma ennreal_avg_cbcSlice_rpow_le {n : ℕ} {α lam : ℝ} {γ : Finset (Fin d) → ℝ}
    (hn : 2 ≤ n) (hα : 1 / 2 < α) (hγ : ∀ u, 0 < γ u) (hlam : lam ∈ Set.Ioc (1 / (2 * α)) 1)
    (s : Fin d) (z : Fin d → ℤ) :
    ENNReal.ofReal (Nat.totient n : ℝ)⁻¹ * ∑ c ∈ totientFinset n,
      ENNReal.ofReal (cbcSlice n (korobovWeight α γ) s (Function.update z s (c : ℤ))) ^ lam ≤
    ∑ u : Finset (Fin d), ∑ v : Finset (Fin d),
      if activeMaxDiff s u v then
        ENNReal.ofReal ((korobovTau α lam / (Nat.totient n : ℝ)) * uvBound α lam γ u v) else 0 := by
  have hlam0 : 0 < lam := lt_trans (by positivity) hlam.1
  have hβ : 1 < 2 * α * lam := by
    have h1 := (div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * α)).1 hlam.1; linarith
  have hr0 : ∀ h, 0 ≤ korobovWeight α γ h := fun h ↦ (korobovWeight_pos hγ h).le
  have hprod_r := summable_prod_mul_cbc (summable_korobovWeight_inv hα hγ)
    (summable_korobovWeight_inv hα hγ) (fun h ↦ inv_nonneg.2 (hr0 h)) (fun k ↦ inv_nonneg.2 (hr0 k))
  have hof_slice : ∀ c : ℕ,
      ENNReal.ofReal (cbcSlice n (korobovWeight α γ) s (Function.update z s (c : ℤ))) ^ lam ≤
      ∑ u : Finset (Fin d), ∑ v : Finset (Fin d), ∑' p : (Fin d → ℤ) × (Fin d → ℤ),
        if sliceCond n s (Function.update z s (c : ℤ)) p
          then uvTerm α lam γ u v p else 0 := fun c ↦ by
    rw [cbcSlice, ENNReal.ofReal_tsum_of_nonneg (fun p ↦ by
        split_ifs
        · exact mul_nonneg (inv_nonneg.2 (hr0 p.1)) (inv_nonneg.2 (hr0 p.2))
        · exact le_rfl) (summable_ite_zero_cbc (sliceCond n s (Function.update z s (c : ℤ)))
        (fun p ↦ mul_nonneg (inv_nonneg.2 (hr0 p.1)) (inv_nonneg.2 (hr0 p.2))) hprod_r)]
    refine le_trans (ennreal_rpow_tsum_le _ hlam0 hlam.2) (le_of_eq ?_)
    have hpt : ∀ p : (Fin d → ℤ) × (Fin d → ℤ),
        (ENNReal.ofReal (if sliceCond n s (Function.update z s (c : ℤ)) p
          then (korobovWeight α γ p.1)⁻¹ * (korobovWeight α γ p.2)⁻¹ else 0)) ^ lam =
        ∑ u : Finset (Fin d), ∑ v : Finset (Fin d),
          if sliceCond n s (Function.update z s (c : ℤ)) p then uvTerm α lam γ u v p else 0 := by
      intro p; split_ifs
      · rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (inv_nonneg.2 (hr0 p.1))
            (inv_nonneg.2 (hr0 p.2))) hlam0.le,
          Real.mul_rpow (inv_nonneg.2 (hr0 p.1)) (inv_nonneg.2 (hr0 p.2)),
          ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.2 (hr0 p.1)) lam),
          ennreal_korobovWeight_inv_rpow_eq_sum hγ p.1,
          ennreal_korobovWeight_inv_rpow_eq_sum hγ p.2, sum_mul]
        refine sum_congr rfl fun u _ ↦ ?_; rw [mul_sum]
        exact sum_congr rfl fun v _ ↦ by dsimp only [uvTerm]; ring
      · simp [ENNReal.zero_rpow_of_pos hlam0]
    simp_rw [hpt]; rw [Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
    exact sum_congr rfl fun _ _ ↦ Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable
  calc
    _ ≤ ENNReal.ofReal (Nat.totient n : ℝ)⁻¹ * ∑ c ∈ totientFinset n,
          ∑ u : Finset (Fin d), ∑ v : Finset (Fin d), ∑' p : (Fin d → ℤ) × (Fin d → ℤ),
            if sliceCond n s (Function.update z s (c : ℤ)) p then uvTerm α lam γ u v p else 0 := by
          gcongr with c _; exact hof_slice c
    _ = ∑ u : Finset (Fin d), ∑ v : Finset (Fin d), ENNReal.ofReal (Nat.totient n : ℝ)⁻¹ *
          ∑ c ∈ totientFinset n, ∑' p : (Fin d → ℤ) × (Fin d → ℤ),
            if sliceCond n s (Function.update z s (c : ℤ)) p then uvTerm α lam γ u v p else 0 := by
          rw [sum_comm]; simp_rw [sum_comm (s := totientFinset n), mul_sum]
    _ ≤ _ := sum_le_sum fun u _ ↦ sum_le_sum fun v _ ↦
          ennreal_avg_cbcSlice_uv_le hn hγ hβ s z u v

end CBCSlice

end QMC

end

public section

open scoped BigOperators ENNReal
open Finset

namespace QMC

/-! ### Constructive CBC generating vector and simultaneous Korobov bounds -/

/-- Constructive component-by-component (CBC) generating vector `z ∈ ({1, ..., n-1} ∩ ℤ_n^×)^d`
for weighted Korobov spaces, setting `z_0 = 1` and sequentially choosing `z_s` to minimize the
`s`-th aliasing slice over `totientFinset n`. -/
noncomputable def cbcKorobovGenVec (n : ℕ) (hn : 2 ≤ n) (d : ℕ) (α : ℝ)
    (γ : Finset (Fin d) → ℝ) : Fin d → ℤ :=
  cbcKorobovPrefix n hn d α γ d

private lemma cbcKorobovPrefix_stable {n : ℕ} (hn : 2 ≤ n) {d : ℕ} (α : ℝ)
    (γ : Finset (Fin d) → ℝ) :
    ∀ {m k : ℕ} (_hmk : m ≤ k) (j : Fin d), j.val < m →
      cbcKorobovPrefix n hn d α γ k j = cbcKorobovPrefix n hn d α γ m j := by
  intro m k hmk; induction hmk with
  | refl => intro _ _; rfl
  | @step k hmk ih =>
    intro j hj; have hj_ne : j.val ≠ k := ne_of_lt (lt_of_lt_of_le hj hmk)
    rw [cbcKorobovPrefix]; dsimp only; split_ifs
    · rw [Function.update_of_ne (fun h ↦ hj_ne (congr_arg Fin.val h))]; exact ih j hj
    · rw [Function.update_of_ne (fun h ↦ hj_ne (congr_arg Fin.val h))]; exact ih j hj
    · exact ih j hj

lemma cbcKorobovGenVec_zero {n d : ℕ} (hn : 2 ≤ n) (hd : 0 < d) (α : ℝ)
    (γ : Finset (Fin d) → ℝ) : cbcKorobovGenVec n hn d α γ ⟨0, hd⟩ = 1 := by
  rw [cbcKorobovGenVec,
    cbcKorobovPrefix_stable hn α γ (Nat.succ_le_of_lt hd) ⟨0, hd⟩ Nat.zero_lt_one]
  simp [cbcKorobovPrefix, hd]

lemma cbcKorobovGenVec_mem_totientFinset {n d : ℕ} (hn : 2 ≤ n) (α : ℝ)
    (γ : Finset (Fin d) → ℝ) (s : Fin d) :
    ∃ c ∈ totientFinset n, cbcKorobovGenVec n hn d α γ s = (c : ℤ) := by
  rw [cbcKorobovGenVec,
    cbcKorobovPrefix_stable hn α γ (Nat.succ_le_of_lt s.isLt) s (Nat.lt_succ_self s.val),
    cbcKorobovPrefix]
  dsimp only; simp only [s.isLt, ↓reduceDIte]; split_ifs
  · exact ⟨1, mem_totientFinset.2 ⟨le_rfl, by omega, Nat.coprime_one_left n⟩, by simp⟩
  · let hspec := Classical.choose_spec ((totientFinset n).exists_min_image
      (fun c ↦ cbcSlice n (korobovWeight α γ) ⟨s.val, s.isLt⟩
        (Function.update (cbcKorobovPrefix n hn d α γ s.val) ⟨s.val, s.isLt⟩ (c : ℤ)))
      (totientFinset_nonempty hn))
    exact ⟨Classical.choose _, hspec.1, by simp⟩

private lemma cbcSlice_cbcKorobovGenVec_le {n d : ℕ} (hn : 2 ≤ n) {α : ℝ}
    {γ : Finset (Fin d) → ℝ} (s : Fin d) {c : ℕ} (hc : c ∈ totientFinset n) :
    cbcSlice n (korobovWeight α γ) s (cbcKorobovGenVec n hn d α γ) ≤
      cbcSlice n (korobovWeight α γ) s
        (Function.update (cbcKorobovGenVec n hn d α γ) s (c : ℤ)) := by
  set z := cbcKorobovGenVec n hn d α γ; set zPrev := cbcKorobovPrefix n hn d α γ s.val
  have hupd : ∀ a : ℤ, cbcSlice n (korobovWeight α γ) s (Function.update z s a) =
      cbcSlice n (korobovWeight α γ) s (Function.update zPrev s a) := fun a ↦
    cbcSlice_congr_prefix n _ s fun j hj ↦ by
      rcases eq_or_lt_of_le hj with rfl | hlt
      · simp
      · rw [Function.update_of_ne hlt.ne, Function.update_of_ne hlt.ne]
        exact cbcKorobovPrefix_stable hn α γ (le_of_lt s.isLt) j hlt
  have hz : cbcSlice n (korobovWeight α γ) s z =
      cbcSlice n (korobovWeight α γ) s (cbcKorobovPrefix n hn d α γ (s.val + 1)) :=
    cbcSlice_congr_prefix n _ s fun j hj ↦
      cbcKorobovPrefix_stable hn α γ (Nat.succ_le_of_lt s.isLt) j (Nat.lt_succ_of_le hj)
  rw [hz, hupd (c : ℤ), cbcKorobovPrefix]; dsimp only; simp only [s.isLt, ↓reduceDIte]
  split_ifs with hs0
  · rcases s with ⟨sv, hsv⟩; dsimp only at hs0; subst hs0
    exact le_of_eq (cbcSlice_zero_const hsv _ zPrev (mem_totientFinset.1 hc).2.2)
  · exact (Classical.choose_spec ((totientFinset n).exists_min_image
      (fun c' ↦ cbcSlice n (korobovWeight α γ) ⟨s.val, s.isLt⟩
        (Function.update zPrev ⟨s.val, s.isLt⟩ (c' : ℤ)))
      (totientFinset_nonempty hn))).2 c hc

/-- Lower bound on the Korobov lattice aliasing sum `𝒮_n(z)` for any generating vector `z`,
obtained from the `h = 0` and single-coordinate multiples `l = (m * n, 0, ..., 0)`. -/
theorem korobov_cbc_lower_bound {d n : ℕ} {α : ℝ} {γ : Finset (Fin d) → ℝ}
    (hd : 0 < d) (hn : 0 < n) (hα : 1 / 2 < α) (hγ0 : γ ∅ = 1) (hγ : ∀ u, 0 < γ u)
    (z : Fin d → ℤ) :
    2 * realZeta (2 * α) * γ {⟨0, hd⟩} / (n : ℝ) ^ (2 * α) ≤
      latticeAliasingSum n (korobovWeight α γ) z := by
  have hr0 : ∀ h, 0 ≤ korobovWeight α γ h := fun h ↦ (korobovWeight_pos hγ h).le
  have hsum_r := summable_korobovWeight_inv hα hγ
  have hle0 := (summable_latticeAliasingSum_outer n z hr0 hsum_r).le_tsum (0 : Fin d → ℤ)
    fun h _ ↦ mul_nonneg (inv_nonneg.2 (hr0 h)) (tsum_nonneg fun l ↦ by
      by_cases hc : l ≠ 0 ∧ (n : ℤ) ∣ intDot l z <;> simp [hc, inv_nonneg.2 (hr0 _)])
  simp only [korobovWeight_zero, hγ0, inv_one, one_mul, zero_add] at hle0
  refine le_trans ?_ hle0
  let i₀ : Fin d := ⟨0, hd⟩; let emb : ℤ → (Fin d → ℤ) := fun m ↦ Pi.single i₀ (m * (n : ℤ))
  have hemb_inj : Function.Injective emb := fun _ _ heq ↦
    mul_right_cancel₀ (Nat.cast_ne_zero.2 hn.ne') (by simpa [emb] using congr_fun heq i₀)
  refine (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun l ↦ by
    by_cases hc : l ≠ 0 ∧ (n : ℤ) ∣ intDot l z <;> simp [hc, inv_nonneg.2 (hr0 _)])).1 ?_
  rw [ENNReal.ofReal_tsum_of_nonneg (fun l ↦ by
    by_cases hc : l ≠ 0 ∧ (n : ℤ) ∣ intDot l z <;> simp [hc, inv_nonneg.2 (hr0 _)])
    (by simpa using summable_latticeAliasingSum_inner n z hr0 hsum_r 0)]
  let c0 : ℝ := γ {i₀} / (n : ℝ) ^ (2 * α)
  have hL : ENNReal.ofReal (2 * realZeta (2 * α) * γ {i₀} / (n : ℝ) ^ (2 * α)) =
      ∑' m : ℤ, if m = 0 then (0 : ℝ≥0∞) else ENNReal.ofReal (c0 * (|(m : ℝ)| ^ (2 * α))⁻¹) := by
    rw [show 2 * realZeta (2 * α) * γ {i₀} / (n : ℝ) ^ (2 * α) = c0 * (2 * realZeta (2 * α)) by
      dsimp [c0]; ring, ENNReal.ofReal_mul (div_nonneg (hγ _).le (by positivity)),
      ← ennreal_tsum_int_nonzero_abs_rpow_neg (by linarith), ← ENNReal.tsum_mul_left]
    exact tsum_congr fun m ↦ by
      split_ifs
      · simp
      · rw [← ENNReal.ofReal_mul (div_nonneg (hγ _).le (by positivity))]
  rw [hL]
  let g : (Fin d → ℤ) → ℝ≥0∞ := fun l ↦
    ENNReal.ofReal (if l ≠ 0 ∧ (n : ℤ) ∣ intDot l z then (korobovWeight α γ l)⁻¹ else 0)
  calc
    _ ≤ ∑' m : ℤ, g (emb m) := tsum_le_tsum fun m ↦ by
          by_cases hm : m = 0
          · simp [hm]
          · have hmn_ne : m * (n : ℤ) ≠ 0 := mul_ne_zero hm (Nat.cast_ne_zero.2 hn.ne')
            have hemb_ne : emb m ≠ 0 := fun h0 ↦ hmn_ne (by simpa [emb] using congr_fun h0 i₀)
            have hdvd : (n : ℤ) ∣ intDot (emb m) z := by
              simp only [emb, intDot_single_left]; exact ⟨m * z i₀, by ring⟩
            simp only [g, hm, ↓reduceIte, hemb_ne, hdvd, and_self, ne_eq, not_false_eq_true]
            refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
            rw [korobovWeight_def, intVecSupport_single i₀ hmn_ne, prod_singleton, mul_inv, inv_inv]
            simp only [c0, emb, Pi.single_eq_same, Int.cast_mul, Int.cast_natCast, abs_mul,
              Nat.abs_cast]
            rw [Real.mul_rpow (abs_nonneg _) (Nat.cast_nonneg n), mul_inv, div_eq_mul_inv]; ring
    _ ≤ ∑' l : Fin d → ℤ, g l := tsum_comp_le_tsum_of_injective hemb_inj g

/-- Constructive CBC upper bound on `𝒮_n(z)` for weighted Korobov spaces, holding simultaneously
for all decay parameters `lam ∈ (1 / (2α), 1]` and every composite or prime lattice size `n ≥ 2`. -/
theorem korobov_cbc_upper_bound {d n : ℕ} {α lam : ℝ} {γ : Finset (Fin d) → ℝ}
    (hn : 2 ≤ n) (hα : 1 / 2 < α) (hγ : ∀ u, 0 < γ u) (hlam : lam ∈ Set.Ioc (1 / (2 * α)) 1) :
    latticeAliasingSum n (korobovWeight α γ) (cbcKorobovGenVec n hn d α γ) ≤
      (korobovTau α lam * (korobovC α γ lam) ^ 2 / (Nat.totient n : ℝ)) ^ (1 / lam) := by
  have hlam0 : 0 < lam := lt_trans (by positivity) hlam.1
  have hβ : 1 < 2 * α * lam := by
    have h1 := (div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * α)).1 hlam.1; linarith
  have hr0 : ∀ h, 0 ≤ korobovWeight α γ h := fun h ↦ (korobovWeight_pos hγ h).le
  set z := cbcKorobovGenVec n hn d α γ
  have hφ_pos : (0 : ℝ) < (Nat.totient n : ℝ) := Nat.cast_pos.2 (Nat.totient_pos.2 (by omega))
  have hz0 : 0 ≤ 2 * realZeta (2 * α * lam) := by linarith [realZeta_pos hβ]
  let Cterm : Finset (Fin d) → ℝ := fun u ↦
    (max 1 u.card : ℝ) * (γ u) ^ lam * (2 * realZeta (2 * α * lam)) ^ u.card
  have hCterm0 : ∀ u, 0 ≤ Cterm u := fun u ↦
    mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (hγ u).le lam)) (pow_nonneg hz0 _)
  have hslice_le : ∀ s : Fin d, ENNReal.ofReal (cbcSlice n (korobovWeight α γ) s z) ^ lam ≤
      ENNReal.ofReal (Nat.totient n : ℝ)⁻¹ * ∑ c ∈ totientFinset n,
        ENNReal.ofReal (cbcSlice n (korobovWeight α γ) s (Function.update z s (c : ℤ))) ^ lam := by
    intro s
    have hcard : ENNReal.ofReal (Nat.totient n : ℝ)⁻¹ * ((totientFinset n).card : ℝ≥0∞) = 1 := by
      rw [card_totientFinset hn, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
        inv_mul_cancel₀ hφ_pos.ne', ENNReal.ofReal_one]
    calc
      _ = ENNReal.ofReal (Nat.totient n : ℝ)⁻¹ * ∑ _c ∈ totientFinset n,
            ENNReal.ofReal (cbcSlice n (korobovWeight α γ) s z) ^ lam := by
          rw [sum_const, nsmul_eq_mul, ← mul_assoc, hcard, one_mul]
      _ ≤ _ := by gcongr with c hc; exact cbcSlice_cbcKorobovGenVec_le hn s hc
  have hpow_enn : ENNReal.ofReal ((latticeAliasingSum n (korobovWeight α γ) z) ^ lam) ≤
      ENNReal.ofReal (korobovTau α lam * (korobovC α γ lam) ^ 2 / (Nat.totient n : ℝ)) := by
    calc
      ENNReal.ofReal ((latticeAliasingSum n (korobovWeight α γ) z) ^ lam)
          = (∑ s : Fin d, ENNReal.ofReal (cbcSlice n (korobovWeight α γ) s z)) ^ lam := by
            rw [← ENNReal.ofReal_rpow_of_nonneg (latticeAliasingSum_nonneg n z hr0) hlam0.le,
              latticeAliasingSum_eq_sum_cbcSlice n z hr0 (summable_korobovWeight_inv hα hγ),
              ENNReal.ofReal_sum_of_nonneg fun s _ ↦ cbcSlice_nonneg n hr0 s z]
      _ ≤ ∑ s : Fin d, ENNReal.ofReal (cbcSlice n (korobovWeight α γ) s z) ^ lam :=
            ennreal_rpow_finset_sum_le univ _ hlam0 hlam.2
      _ ≤ ∑ s : Fin d, ∑ u : Finset (Fin d), ∑ v : Finset (Fin d),
            if activeMaxDiff s u v then
              ENNReal.ofReal ((korobovTau α lam / (Nat.totient n : ℝ)) * uvBound α lam γ u v)
            else 0 := sum_le_sum fun s _ ↦
              le_trans (hslice_le s) (ennreal_avg_cbcSlice_rpow_le hn hα hγ hlam s z)
      _ = ∑ u : Finset (Fin d), ∑ v : Finset (Fin d),
            ENNReal.ofReal (((univ.filter fun s : Fin d ↦ activeMaxDiff s u v).card : ℝ) *
              ((korobovTau α lam / (Nat.totient n : ℝ)) * uvBound α lam γ u v)) := by
            rw [sum_comm]; refine sum_congr rfl fun u _ ↦ ?_; rw [sum_comm]
            refine sum_congr rfl fun v _ ↦ ?_
            rw [← sum_filter, sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ∑ u : Finset (Fin d), ∑ v : Finset (Fin d),
            ENNReal.ofReal ((korobovTau α lam / (Nat.totient n : ℝ)) * (Cterm u * Cterm v)) := by
            refine sum_le_sum fun u _ ↦ sum_le_sum fun v _ ↦ ENNReal.ofReal_le_ofReal ?_
            have hcard_le : ((univ.filter fun s : Fin d ↦ activeMaxDiff s u v).card : ℝ) ≤
                (max 1 u.card : ℝ) * (max 1 v.card : ℝ) := by
              have hR : ((univ.filter fun s : Fin d ↦ activeMaxDiff s u v).card : ℝ) ≤
                  ((max 1 u.card * max 1 v.card : ℕ) : ℝ) := by
                exact_mod_cast card_activeMaxDiff_le u v
              simpa [Nat.cast_mul, Nat.cast_max] using hR
            have hpos := mul_nonneg (div_nonneg (korobovTau_pos α lam).le hφ_pos.le)
              (mul_nonneg (mul_nonneg (Real.rpow_nonneg (hγ u).le lam) (pow_nonneg hz0 u.card))
                (mul_nonneg (Real.rpow_nonneg (hγ v).le lam) (pow_nonneg hz0 v.card)))
            have hmul := mul_le_mul_of_nonneg_right hcard_le hpos
            dsimp only [uvBound, Cterm]; linarith
      _ = ENNReal.ofReal (korobovTau α lam * (korobovC α γ lam) ^ 2 / (Nat.totient n : ℝ)) := by
            have hnn : ∀ u v, 0 ≤ (korobovTau α lam / (Nat.totient n : ℝ)) * (Cterm u * Cterm v) :=
              fun u v ↦ mul_nonneg (div_nonneg (korobovTau_pos α lam).le hφ_pos.le)
                (mul_nonneg (hCterm0 u) (hCterm0 v))
            simp_rw [← ENNReal.ofReal_sum_of_nonneg fun v _ ↦ hnn _ v]
            rw [← ENNReal.ofReal_sum_of_nonneg fun u _ ↦ sum_nonneg fun v _ ↦ hnn u v]
            congr 1; simp_rw [← mul_sum, ← sum_mul, Cterm, ← korobovC_def]; ring
  have hpow_le := (ENNReal.ofReal_le_ofReal_iff (div_nonneg (mul_nonneg (korobovTau_pos α lam).le
    (sq_nonneg _)) hφ_pos.le)).1 hpow_enn
  have hS0 := latticeAliasingSum_nonneg n z hr0
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hS0 lam) hpow_le (by positivity : 0 ≤ 1 / lam)
  rwa [← Real.rpow_mul hS0, mul_one_div_cancel hlam0.ne', Real.rpow_one] at h1

/-- Simultaneous lower and upper bounds on the Korobov aliasing sum `𝒮_n(z)` for the CBC
generating vector `cbcKorobovGenVec n hn d α γ`. -/
theorem korobov_cbc_bounds {d n : ℕ} {α lam : ℝ} {γ : Finset (Fin d) → ℝ}
    (hd : 0 < d) (hn : 2 ≤ n) (hα : 1 / 2 < α) (hγ0 : γ ∅ = 1) (hγ : ∀ u, 0 < γ u)
    (hlam : lam ∈ Set.Ioc (1 / (2 * α)) 1) :
    2 * realZeta (2 * α) * γ {⟨0, hd⟩} / (n : ℝ) ^ (2 * α) ≤
        latticeAliasingSum n (korobovWeight α γ) (cbcKorobovGenVec n hn d α γ) ∧
      latticeAliasingSum n (korobovWeight α γ) (cbcKorobovGenVec n hn d α γ) ≤
        (korobovTau α lam * (korobovC α γ lam) ^ 2 / (Nat.totient n : ℝ)) ^ (1 / lam) :=
  ⟨korobov_cbc_lower_bound hd (by omega) hα hγ0 hγ _, korobov_cbc_upper_bound hn hα hγ hlam⟩

/-! ### Concrete nontrivial witness (`d = 2`, `n = 5`) -/

/-- Concrete nontrivial witness of `korobov_cbc_bounds`, `cbcKorobovGenVec_zero`, and strict
positivity of `latticeAliasingSum` on `d = 2`, `n = 5`, `α = 1`, unit weights `γ = 1`, and
`λ = 3 / 4`. -/
theorem korobov_cbc_witness_dimTwo_nFive :
    let γ : Finset (Fin 2) → ℝ := fun _ ↦ 1
    let z := cbcKorobovGenVec 5 (by omega) 2 1 γ
    (totientFinset 5).card = 4 ∧
      z ⟨0, by omega⟩ = 1 ∧
      0 < latticeAliasingSum 5 (korobovWeight 1 γ) z ∧
      2 * realZeta 2 / (5 : ℝ) ^ (2 : ℝ) ≤ latticeAliasingSum 5 (korobovWeight 1 γ) z ∧
      latticeAliasingSum 5 (korobovWeight 1 γ) z ≤
        (korobovTau 1 (3 / 4) * (korobovC 1 γ (3 / 4)) ^ 2 / (Nat.totient 5 : ℝ)) ^
          (1 / (3 / 4 : ℝ)) := by
  intro γ z
  have hcard : (totientFinset 5).card = 4 := by decide
  have hz0 : z ⟨0, by omega⟩ = 1 := cbcKorobovGenVec_zero (by omega) (by omega) 1 γ
  have hpos : 0 < latticeAliasingSum 5 (korobovWeight 1 γ) z :=
    latticeAliasingSum_pos z (by omega) (by omega) (korobovWeight_pos fun _ ↦ zero_lt_one)
      (summable_korobovWeight_inv (by norm_num) fun _ ↦ zero_lt_one)
  have hbounds := korobov_cbc_bounds (d := 2) (n := 5) (α := 1) (lam := 3 / 4) (γ := γ)
    (by omega) (by omega) (by norm_num) rfl (fun _ ↦ zero_lt_one) ⟨by norm_num, by norm_num⟩
  exact ⟨hcard, hz0, hpos, by simpa [γ] using hbounds.1, hbounds.2⟩

end QMC

end
