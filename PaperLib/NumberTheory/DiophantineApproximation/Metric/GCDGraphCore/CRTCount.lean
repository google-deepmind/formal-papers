module

public import PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore.ResonantMeasure

import Mathlib.Data.Int.ModEq

/-!
# Prime-Power CRT Counting for Coprime Rational Pairs

This module establishes local and global Chinese Remainder Theorem (CRT) upper bounds
(`card_crt_global_le`) on the number of reduced residue pairs $(a, b) \bmod (v, w)$ satisfying
$a w' - b v' = M$ where $v' = v / \gcd(v, w)$ and $w' = w / \gcd(v, w)$, together with the
divisor-swap bound `sum_Icc_prod_one_sub_inv_le`.

## Main definitions

- `PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore`: extends the core GCD
  graph namespace with CRT residue-pair counting bounds.

## Main results

- `GCDGraphCore.card_crt_global_le`
- `GCDGraphCore.sum_Icc_prod_one_sub_inv_le`

## References

- D. Koukoulopoulos and J. Maynard, *On the Duffin–Schaeffer conjecture*, Annals of
  Mathematics 192 (2020), no. 1, 251–307, DOI: `10.4007/annals.2020.192.1.5`.
- A. D. Pollington and R. C. Vaughan, *The $k$-dimensional Duffin and Schaeffer conjecture*,
  Mathematika 37 (1990), no. 2, 190–200, DOI: `10.1112/S0025579300013012`.
-/

public section

open scoped BigOperators

namespace PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore

private lemma prime_pow_dvd_iff_le_padicValNat {p k n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    p ^ k ∣ n ↔ k ≤ padicValNat p n := by
  rw [hp.pow_dvd_iff_le_factorization hn, Nat.factorization_def n hp, Nat.padicValNat_def]

private lemma padicValNat_gcd_eq {p v w : ℕ} (hp : p.Prime) (hv : v ≠ 0) (hw : w ≠ 0) :
    padicValNat p (Nat.gcd v w) = min (padicValNat p v) (padicValNat p w) := by
  have hg : Nat.gcd v w ≠ 0 := Nat.gcd_ne_zero_left hv
  apply le_antisymm
  · rw [le_min_iff, ← prime_pow_dvd_iff_le_padicValNat hp hv,
      ← prime_pow_dvd_iff_le_padicValNat hp hw]
    have hpow : p ^ padicValNat p (Nat.gcd v w) ∣ Nat.gcd v w :=
      (prime_pow_dvd_iff_le_padicValNat hp hg).mpr le_rfl
    exact ⟨hpow.trans (Nat.gcd_dvd_left v w), hpow.trans (Nat.gcd_dvd_right v w)⟩
  · rw [← prime_pow_dvd_iff_le_padicValNat hp hg, Nat.dvd_gcd_iff,
      prime_pow_dvd_iff_le_padicValNat hp hv, prime_pow_dvd_iff_le_padicValNat hp hw]
    exact ⟨min_le_left _ _, min_le_right _ _⟩

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hf0 := hf a (Finset.mem_insert_self a s)
    have hle := hfg a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfgs : ∀ i ∈ s, f i ≤ g i := fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hle (ih hfs hfgs) (Finset.prod_nonneg hfs) (hf0.trans hle)

private lemma totient_finset_prod_of_pairwise_coprime {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hs : (s : Set ι).Pairwise (fun i j ↦ Nat.Coprime (f i) (f j))) :
    (∏ i ∈ s, f i).totient = ∏ i ∈ s, (f i).totient := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hcop : Nat.Coprime (f a) (∏ i ∈ s, f i) :=
      Nat.Coprime.prod_right fun i hi ↦
        hs (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) (fun h ↦ ha (h ▸ hi))
    rw [Nat.totient_mul hcop, ih (hs.mono (Finset.subset_insert a s))]

private lemma coprime_mod_left_of_coprime {a m : ℕ} (h : Nat.Coprime a m) :
    Nat.Coprime (a % m) m := by
  rw [Nat.Coprime, ← Nat.gcd_rec m a]
  exact h.symm

private lemma padicValNat_eq_factorization {p n : ℕ} (hp : p.Prime) :
    padicValNat p n = n.factorization p := by
  rw [Nat.padicValNat_def, Nat.factorization_def n hp]

private lemma padicValNat_mul_eq {p a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat p (a * b) = padicValNat p a + padicValNat p b := by
  simp [padicValNat_eq_factorization hp, Nat.factorization_mul ha hb]

private lemma nat_prod_dvd_of_pairwise_coprime {ι : Type*} (s : Finset ι) (f : ι → ℕ) {n : ℕ}
    (hs : (s : Set ι).Pairwise (fun i j ↦ Nat.Coprime (f i) (f j)))
    (hd : ∀ i ∈ s, f i ∣ n) : (∏ i ∈ s, f i) ∣ n := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop : Nat.Coprime (f a) (∏ i ∈ s, f i) :=
      Nat.Coprime.prod_right fun i hi ↦
        hs (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) (fun h ↦ ha (h ▸ hi))
    exact hcop.mul_dvd_of_dvd_of_dvd (hd a (Finset.mem_insert_self a s))
      (ih (hs.mono (Finset.subset_insert a s)) fun i hi ↦ hd i (Finset.mem_insert_of_mem hi))

/-- Local CRT count for a single prime `p` with exponents `e, f` and coprime cofactors
`v', w'` satisfying `v_p(v') = e - min e f` and `v_p(w') = f - min e f`. -/
private lemma card_crt_local_le {p e f v' w' : ℕ} (hp : p.Prime) (M : ℤ)
    (hv' : padicValNat p v' = e - min e f) (hw' : padicValNat p w' = f - min e f)
    (hv'_ne : v' ≠ 0) (hw'_ne : w' ≠ 0) :
    (((Finset.range (p ^ e) ×ˢ Finset.range (p ^ f)).filter (fun ab ↦
      (1 ≤ e → ¬ p ∣ ab.1) ∧ (1 ≤ f → ¬ p ∣ ab.2) ∧
        ((p ^ max e f : ℕ) : ℤ) ∣ (ab.1 : ℤ) * (w' : ℤ) - (ab.2 : ℤ) * (v' : ℤ) - M)).card : ℝ) ≤
      if e = f then
        if 1 ≤ e then
          if (p : ℤ) ∣ M then ((p ^ e).totient : ℝ) else ((p - 2 : ℕ) : ℝ) * (p : ℝ) ^ (e - 1)
        else 1
      else
        if (p : ℤ) ∣ M then 0 else ((p ^ min e f).totient : ℝ) := by
  classical
  have hp_pos : 0 < p := hp.pos
  have hp_two : 2 ≤ p := hp.two_le
  set S := (Finset.range (p ^ e) ×ˢ Finset.range (p ^ f)).filter (fun ab ↦
      (1 ≤ e → ¬ p ∣ ab.1) ∧ (1 ≤ f → ¬ p ∣ ab.2) ∧
        ((p ^ max e f : ℕ) : ℤ) ∣ (ab.1 : ℤ) * (w' : ℤ) - (ab.2 : ℤ) * (v' : ℤ) - M)
  have hmod_inj : ∀ {k : ℕ} {c : ℕ} (_hc : ¬ p ∣ c) (K : ℤ),
      ∀ a₁ ∈ Finset.range (p ^ k), ∀ a₂ ∈ Finset.range (p ^ k),
        ((p ^ k : ℕ) : ℤ) ∣ (a₁ : ℤ) * (c : ℤ) - K →
        ((p ^ k : ℕ) : ℤ) ∣ (a₂ : ℤ) * (c : ℤ) - K → a₁ = a₂ := by
    intro k c hc K a₁ ha₁ a₂ ha₂ h1 h2
    have hsub : ((p ^ k : ℕ) : ℤ) ∣ ((a₁ : ℤ) - (a₂ : ℤ)) * (c : ℤ) := by
      have heq : ((a₁ : ℤ) - (a₂ : ℤ)) * (c : ℤ) =
          ((a₁ : ℤ) * (c : ℤ) - K) - ((a₂ : ℤ) * (c : ℤ) - K) := by ring
      rw [heq]
      exact dvd_sub h1 h2
    have hcop : IsCoprime ((p ^ k : ℕ) : ℤ) (c : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
      exact (hp.coprime_iff_not_dvd.mpr hc).pow_left k
    have hdvd : ((p ^ k : ℕ) : ℤ) ∣ (a₁ : ℤ) - (a₂ : ℤ) :=
      hcop.dvd_of_dvd_mul_right hsub
    rw [Finset.mem_range] at ha₁ ha₂
    have hdvd_nat : p ^ k ∣ Int.natAbs ((a₁ : ℤ) - (a₂ : ℤ)) := Int.natCast_dvd.mp hdvd
    have hlt_nat : Int.natAbs ((a₁ : ℤ) - (a₂ : ℤ)) < p ^ k := by omega
    have h0 : Int.natAbs ((a₁ : ℤ) - (a₂ : ℤ)) = 0 :=
      Nat.eq_zero_of_dvd_of_lt hdvd_nat hlt_nat
    omega
  by_cases hef : e = f
  · subst hef
    simp only [↓reduceIte]
    rw [min_self] at hv' hw'
    have hS_eq : S = (Finset.range (p ^ e) ×ˢ Finset.range (p ^ e)).filter (fun ab ↦
        (1 ≤ e → ¬ p ∣ ab.1) ∧ (1 ≤ e → ¬ p ∣ ab.2) ∧
          ((p ^ e : ℕ) : ℤ) ∣ (ab.1 : ℤ) * (w' : ℤ) - (ab.2 : ℤ) * (v' : ℤ) - M) := by
      simp [S]
    by_cases he : 1 ≤ e
    · simp only [he, ↓reduceIte]
      have hp_n_v' : ¬ p ∣ v' := by
        intro hd
        have : 1 ≤ padicValNat p v' := by
          rw [← pow_one p] at hd
          exact (prime_pow_dvd_iff_le_padicValNat hp hv'_ne).mp hd
        rw [hv', Nat.sub_self] at this; omega
      have hp_n_w' : ¬ p ∣ w' := by
        intro hd
        have : 1 ≤ padicValNat p w' := by
          rw [← pow_one p] at hd
          exact (prime_pow_dvd_iff_le_padicValNat hp hw'_ne).mp hd
        rw [hw', Nat.sub_self] at this; omega
      have hinj : ∀ ab₁ ∈ S, ∀ ab₂ ∈ S, ab₁.1 = ab₂.1 → ab₁ = ab₂ := by
        intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 ha
        dsimp only at ha; subst ha
        rw [hS_eq] at h1 h2
        obtain ⟨hb₁, _, _, hd₁⟩ := Finset.mem_filter.mp h1
        obtain ⟨hb₂, _, _, hd₂⟩ := Finset.mem_filter.mp h2
        rw [Finset.mem_product] at hb₁ hb₂
        have hb₁' : ((p ^ e : ℕ) : ℤ) ∣ (b₁ : ℤ) * (v' : ℤ) - ((a₁ : ℤ) * (w' : ℤ) - M) := by
          have : (b₁ : ℤ) * (v' : ℤ) - ((a₁ : ℤ) * (w' : ℤ) - M) =
              -((a₁ : ℤ) * (w' : ℤ) - (b₁ : ℤ) * (v' : ℤ) - M) := by ring
          rw [this]; exact dvd_neg.mpr hd₁
        have hb₂' : ((p ^ e : ℕ) : ℤ) ∣ (b₂ : ℤ) * (v' : ℤ) - ((a₁ : ℤ) * (w' : ℤ) - M) := by
          have : (b₂ : ℤ) * (v' : ℤ) - ((a₁ : ℤ) * (w' : ℤ) - M) =
              -((a₁ : ℤ) * (w' : ℤ) - (b₂ : ℤ) * (v' : ℤ) - M) := by ring
          rw [this]; exact dvd_neg.mpr hd₂
        have hbeq : b₁ = b₂ := hmod_inj hp_n_v' ((a₁ : ℤ) * (w' : ℤ) - M) b₁ hb₁.2 b₂ hb₂.2
          (by simpa using hb₁') (by simpa using hb₂')
        exact Prod.ext rfl hbeq
      have hcard_fst : S.card ≤ (S.image Prod.fst).card :=
        Finset.card_le_card_of_injOn Prod.fst (fun _ h ↦ Finset.mem_image_of_mem _ h) hinj
      by_cases hM : (p : ℤ) ∣ M
      · simp only [hM, ↓reduceIte]
        have hsub : S.image Prod.fst ⊆
            (Finset.range (p ^ e)).filter (fun a ↦ Nat.Coprime (p ^ e) a) := by
          intro a ha
          obtain ⟨⟨a', b'⟩, hab, rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨hmem, ha_ndvd, _, _⟩ := Finset.mem_filter.mp hab
          refine Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hmem).1, ?_⟩
          exact (hp.coprime_iff_not_dvd.mpr (ha_ndvd he)).pow_left e
        have hle := hcard_fst.trans (Finset.card_le_card hsub)
        rw [← Nat.totient_eq_card_coprime] at hle
        exact_mod_cast hle
      · simp only [hM, ↓reduceIte]
        have hsub : S.image Prod.fst ⊆ (Finset.range (p ^ e)).filter
            (fun a ↦ ¬ p ∣ a ∧ ¬ (p : ℤ) ∣ ((a : ℤ) * (w' : ℤ) - M)) := by
          intro a ha
          obtain ⟨⟨a', b'⟩, hab, rfl⟩ := Finset.mem_image.mp ha
          rw [hS_eq] at hab
          obtain ⟨hmem, ha_ndvd, hb_ndvd, hd⟩ := Finset.mem_filter.mp hab
          refine Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hmem).1, ha_ndvd he, ?_⟩
          intro hd_p
          have hpe : (p : ℤ) ∣ ((p ^ e : ℕ) : ℤ) := by
            exact_mod_cast dvd_pow_self p (by omega : e ≠ 0)
          have hd2 := hpe.trans hd
          have hbv : (p : ℤ) ∣ (b' : ℤ) * (v' : ℤ) := by
            have : (b' : ℤ) * (v' : ℤ) =
                ((a' : ℤ) * (w' : ℤ) - M) - ((a' : ℤ) * (w' : ℤ) - (b' : ℤ) * (v' : ℤ) - M) := by
              ring
            rw [this]; exact dvd_sub hd_p hd2
          rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hbv with hb_p | hv_p
          · exact hb_ndvd he (Int.natCast_dvd_natCast.mp hb_p)
          · exact hp_n_v' (Int.natCast_dvd_natCast.mp hv_p)
        let R_bad := (Finset.range p).filter
          (fun r : ℕ ↦ r ≠ 0 ∧ ¬ (p : ℤ) ∣ ((r : ℤ) * (w' : ℤ) - M))
        have hR_bad_card : R_bad.card ≤ p - 2 := by
          have hex_r0 : ∃ r₀ ∈ Finset.range p, r₀ ≠ 0 ∧ (p : ℤ) ∣ ((r₀ : ℤ) * (w' : ℤ) - M) := by
            let r₀ : ℤ := (M * Int.gcdA (w' : ℤ) (p : ℤ)) % (p : ℤ)
            have hpZ : (0 : ℤ) < p := by exact_mod_cast hp_pos
            have hgcd : Int.gcd (w' : ℤ) (p : ℤ) = 1 := by
              rw [Int.gcd_comm]
              exact_mod_cast hp.coprime_iff_not_dvd.mpr hp_n_w'
            have hbez : (w' : ℤ) * Int.gcdA (w' : ℤ) (p : ℤ) +
                (p : ℤ) * Int.gcdB (w' : ℤ) (p : ℤ) = 1 := by
              have := Int.gcd_eq_gcd_ab (w' : ℤ) (p : ℤ)
              rw [hgcd] at this
              exact_mod_cast this.symm
            have hdiv_r0 : (p : ℤ) ∣ r₀ * (w' : ℤ) - M := by
              have hmod : r₀ ≡ M * Int.gcdA (w' : ℤ) (p : ℤ) [ZMOD p] := Int.mod_modEq _ _
              have h1 : (p : ℤ) ∣ r₀ * (w' : ℤ) - M * Int.gcdA (w' : ℤ) (p : ℤ) * (w' : ℤ) := by
                have := (hmod.mul_right (w' : ℤ)).symm.dvd
                simpa [sub_eq_add_neg, mul_assoc] using this
              have h2 : (p : ℤ) ∣ M * Int.gcdA (w' : ℤ) (p : ℤ) * (w' : ℤ) - M := by
                have hsub1 : (w' : ℤ) * Int.gcdA (w' : ℤ) (p : ℤ) - 1 =
                    -((p : ℤ) * Int.gcdB (w' : ℤ) (p : ℤ)) := by linarith [hbez]
                have heq : M * Int.gcdA (w' : ℤ) (p : ℤ) * (w' : ℤ) - M =
                    -(M * (p : ℤ) * Int.gcdB (w' : ℤ) (p : ℤ)) := by
                  calc M * Int.gcdA (w' : ℤ) (p : ℤ) * (w' : ℤ) - M
                      = M * ((w' : ℤ) * Int.gcdA (w' : ℤ) (p : ℤ) - 1) := by ring
                    _ = M * -((p : ℤ) * Int.gcdB (w' : ℤ) (p : ℤ)) := by rw [hsub1]
                    _ = -(M * (p : ℤ) * Int.gcdB (w' : ℤ) (p : ℤ)) := by ring
                rw [heq]
                exact dvd_neg.mpr (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
              have heq3 : r₀ * (w' : ℤ) - M =
                  (r₀ * (w' : ℤ) - M * Int.gcdA (w' : ℤ) (p : ℤ) * (w' : ℤ)) +
                    (M * Int.gcdA (w' : ℤ) (p : ℤ) * (w' : ℤ) - M) := by ring
              rw [heq3]; exact dvd_add h1 h2
            refine ⟨r₀.toNat, Finset.mem_range.mpr ?_, ?_, ?_⟩
            · have := Int.emod_lt_of_pos (M * Int.gcdA (w' : ℤ) (p : ℤ)) hpZ
              have := Int.emod_nonneg (M * Int.gcdA (w' : ℤ) (p : ℤ)) hpZ.ne'
              omega
            · intro h0
              have hr0Z : (r₀.toNat : ℤ) = r₀ :=
                Int.toNat_of_nonneg (Int.emod_nonneg _ hpZ.ne')
              rw [h0, Nat.cast_zero] at hr0Z
              rw [← hr0Z, zero_mul, zero_sub] at hdiv_r0
              exact hM (dvd_neg.mp hdiv_r0)
            · have hr0Z : (r₀.toNat : ℤ) = r₀ :=
                Int.toNat_of_nonneg (Int.emod_nonneg _ hpZ.ne')
              rwa [hr0Z]
          obtain ⟨r₀, hr₀_mem, hr₀_ne, hr₀_dvd⟩ := hex_r0
          have hr₀_nmem : r₀ ∉ R_bad := by simp [R_bad, hr₀_dvd]
          have hsub_erase : R_bad ⊆ ((Finset.range p).erase 0).erase r₀ := by
            intro r hr
            obtain ⟨hr_mem, hr_ne, _⟩ := Finset.mem_filter.mp hr
            refine Finset.mem_erase.mpr ⟨fun h ↦ hr₀_nmem (h ▸ hr),
              Finset.mem_erase.mpr ⟨hr_ne, hr_mem⟩⟩
          calc R_bad.card ≤ (((Finset.range p).erase 0).erase r₀).card :=
                Finset.card_le_card hsub_erase
            _ = p - 2 := by
                rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hr₀_ne, hr₀_mem⟩),
                  Finset.card_erase_of_mem (Finset.mem_range.mpr hp_pos), Finset.card_range]
                omega
        have hlift : ((Finset.range (p ^ e)).filter
            (fun a ↦ ¬ p ∣ a ∧ ¬ (p : ℤ) ∣ ((a : ℤ) * (w' : ℤ) - M))).card ≤
              R_bad.card * p ^ (e - 1) := by
          have hsub_fib : (Finset.range (p ^ e)).filter
              (fun a ↦ ¬ p ∣ a ∧ ¬ (p : ℤ) ∣ ((a : ℤ) * (w' : ℤ) - M)) ⊆
                (R_bad ×ˢ Finset.range (p ^ (e - 1))).image (fun rq ↦ rq.1 + p * rq.2) := by
            intro a ha
            obtain ⟨ha_lt, ha_ndvd, ha_w⟩ := Finset.mem_filter.mp ha
            rw [Finset.mem_range] at ha_lt
            have hpe_eq : p ^ e = p * p ^ (e - 1) := by
              conv_lhs => rw [show e = 1 + (e - 1) by omega, pow_add, pow_one]
            refine Finset.mem_image.mpr ⟨(a % p, a / p), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
            · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt a hp_pos), ?_, ?_⟩
              · exact fun h0 ↦ ha_ndvd (Nat.dvd_of_mod_eq_zero h0)
              · intro hd_r
                apply ha_w
                have ha_eq : (a : ℤ) = (a % p : ℕ) + (p : ℤ) * (a / p : ℕ) := by
                  exact_mod_cast (Nat.mod_add_div a p).symm
                rw [ha_eq]
                have heq : ((a % p : ℕ) + (p : ℤ) * (a / p : ℕ)) * (w' : ℤ) - M =
                    ((a % p : ℕ) * (w' : ℤ) - M) + (p : ℤ) * ((a / p : ℕ) * (w' : ℤ)) := by ring
                rw [heq]
                exact dvd_add hd_r (dvd_mul_right _ _)
            · rw [Finset.mem_range]
              exact Nat.div_lt_of_lt_mul (by rw [← hpe_eq]; exact ha_lt)
            · exact Nat.mod_add_div a p
          calc ((Finset.range (p ^ e)).filter _).card
              ≤ ((R_bad ×ˢ Finset.range (p ^ (e - 1))).image (fun rq ↦ rq.1 + p * rq.2)).card :=
                Finset.card_le_card hsub_fib
            _ ≤ (R_bad ×ˢ Finset.range (p ^ (e - 1))).card := Finset.card_image_le
            _ = R_bad.card * p ^ (e - 1) := by rw [Finset.card_product, Finset.card_range]
        have htot : S.card ≤ (p - 2) * p ^ (e - 1) :=
          hcard_fst.trans ((Finset.card_le_card hsub).trans
            (hlift.trans (Nat.mul_le_mul_right _ hR_bad_card)))
        exact_mod_cast htot
    · have he0 : e = 0 := by omega
      subst he0
      simp only [he, ↓reduceIte]
      have hle : S.card ≤ (Finset.range 1 ×ˢ Finset.range 1).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      simp only [Finset.card_product, Finset.card_range, mul_one] at hle
      exact_mod_cast hle
  · simp only [hef, ↓reduceIte]
    rcases lt_or_gt_of_ne hef with hlt | hgt
    · have hmax : max e f = f := max_eq_right hlt.le
      have hmin : min e f = e := min_eq_left hlt.le
      rw [hmin]
      have hS_eq : S = (Finset.range (p ^ e) ×ˢ Finset.range (p ^ f)).filter (fun ab ↦
          (1 ≤ e → ¬ p ∣ ab.1) ∧ (1 ≤ f → ¬ p ∣ ab.2) ∧
            ((p ^ f : ℕ) : ℤ) ∣ (ab.1 : ℤ) * (w' : ℤ) - (ab.2 : ℤ) * (v' : ℤ) - M) := by
        simp [S, hmax]
      have hp_dvd_w' : p ∣ w' := by
        rw [← pow_one p, prime_pow_dvd_iff_le_padicValNat hp hw'_ne, hw', hmin]; omega
      have hp_n_v' : ¬ p ∣ v' := by
        intro hd
        have : 1 ≤ padicValNat p v' := by
          rw [← pow_one p] at hd
          exact (prime_pow_dvd_iff_le_padicValNat hp hv'_ne).mp hd
        rw [hv', hmin, Nat.sub_self] at this; omega
      have hf1 : 1 ≤ f := by omega
      by_cases hM : (p : ℤ) ∣ M
      · simp only [hM, ↓reduceIte]
        have hS_empty : S = ∅ := by
          rw [hS_eq, Finset.eq_empty_iff_forall_notMem]
          rintro ⟨a, b⟩ hab
          obtain ⟨_, _, hb_ndvd, hd⟩ := Finset.mem_filter.mp hab
          have hpf : (p : ℤ) ∣ ((p ^ f : ℕ) : ℤ) := by
            exact_mod_cast dvd_pow_self p (by omega : f ≠ 0)
          have h1 : (p : ℤ) ∣ (a : ℤ) * (w' : ℤ) - (b : ℤ) * (v' : ℤ) - M := hpf.trans hd
          have h2 : (p : ℤ) ∣ (b : ℤ) * (v' : ℤ) := by
            have heq : (b : ℤ) * (v' : ℤ) =
                (a : ℤ) * (w' : ℤ) - M - ((a : ℤ) * (w' : ℤ) - (b : ℤ) * (v' : ℤ) - M) := by ring
            rw [heq]
            exact dvd_sub
              (dvd_sub (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hp_dvd_w') _) hM) h1
          rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h2 with hb | hv
          · exact hb_ndvd hf1 (Int.natCast_dvd_natCast.mp hb)
          · exact hp_n_v' (Int.natCast_dvd_natCast.mp hv)
        simp [hS_empty]
      · simp only [hM, ↓reduceIte]
        have hinj : ∀ ab₁ ∈ S, ∀ ab₂ ∈ S, ab₁.1 = ab₂.1 → ab₁ = ab₂ := by
          intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 ha
          dsimp only at ha; subst ha
          rw [hS_eq] at h1 h2
          obtain ⟨hb₁, _, _, hd₁⟩ := Finset.mem_filter.mp h1
          obtain ⟨hb₂, _, _, hd₂⟩ := Finset.mem_filter.mp h2
          rw [Finset.mem_product] at hb₁ hb₂
          have hb₁' : ((p ^ f : ℕ) : ℤ) ∣ (b₁ : ℤ) * (v' : ℤ) - ((a₁ : ℤ) * (w' : ℤ) - M) := by
            have heq : (b₁ : ℤ) * (v' : ℤ) - ((a₁ : ℤ) * (w' : ℤ) - M) =
                -((a₁ : ℤ) * (w' : ℤ) - (b₁ : ℤ) * (v' : ℤ) - M) := by ring
            rw [heq]; exact dvd_neg.mpr hd₁
          have hb₂' : ((p ^ f : ℕ) : ℤ) ∣ (b₂ : ℤ) * (v' : ℤ) - ((a₁ : ℤ) * (w' : ℤ) - M) := by
            have heq : (b₂ : ℤ) * (v' : ℤ) - ((a₁ : ℤ) * (w' : ℤ) - M) =
                -((a₁ : ℤ) * (w' : ℤ) - (b₂ : ℤ) * (v' : ℤ) - M) := by ring
            rw [heq]; exact dvd_neg.mpr hd₂
          exact Prod.ext rfl (hmod_inj hp_n_v' ((a₁ : ℤ) * (w' : ℤ) - M) b₁ hb₁.2 b₂ hb₂.2
            (by simpa using hb₁') (by simpa using hb₂'))
        have hcard_fst : S.card ≤ (S.image Prod.fst).card :=
          Finset.card_le_card_of_injOn Prod.fst (fun _ h ↦ Finset.mem_image_of_mem _ h) hinj
        have hsub : S.image Prod.fst ⊆
            (Finset.range (p ^ e)).filter (fun a ↦ Nat.Coprime (p ^ e) a) := by
          intro a ha
          obtain ⟨⟨a', b'⟩, hab, rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨hmem, ha_ndvd, _, _⟩ := Finset.mem_filter.mp hab
          refine Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hmem).1, ?_⟩
          rcases e.eq_zero_or_pos with rfl | he1
          · simp
          · exact (hp.coprime_iff_not_dvd.mpr (ha_ndvd he1)).pow_left e
        have hle := hcard_fst.trans (Finset.card_le_card hsub)
        rw [← Nat.totient_eq_card_coprime] at hle
        exact_mod_cast hle
    · have hmax : max e f = e := max_eq_left hgt.le
      have hmin : min e f = f := min_eq_right hgt.le
      rw [hmin]
      have hS_eq : S = (Finset.range (p ^ e) ×ˢ Finset.range (p ^ f)).filter (fun ab ↦
          (1 ≤ e → ¬ p ∣ ab.1) ∧ (1 ≤ f → ¬ p ∣ ab.2) ∧
            ((p ^ e : ℕ) : ℤ) ∣ (ab.1 : ℤ) * (w' : ℤ) - (ab.2 : ℤ) * (v' : ℤ) - M) := by
        simp [S, hmax]
      have hp_dvd_v' : p ∣ v' := by
        rw [← pow_one p, prime_pow_dvd_iff_le_padicValNat hp hv'_ne, hv', hmin]; omega
      have hp_n_w' : ¬ p ∣ w' := by
        intro hd
        have : 1 ≤ padicValNat p w' := by
          rw [← pow_one p] at hd
          exact (prime_pow_dvd_iff_le_padicValNat hp hw'_ne).mp hd
        rw [hw', hmin, Nat.sub_self] at this; omega
      have he1 : 1 ≤ e := by omega
      by_cases hM : (p : ℤ) ∣ M
      · simp only [hM, ↓reduceIte]
        have hS_empty : S = ∅ := by
          rw [hS_eq, Finset.eq_empty_iff_forall_notMem]
          rintro ⟨a, b⟩ hab
          obtain ⟨_, ha_ndvd, _, hd⟩ := Finset.mem_filter.mp hab
          have hpe : (p : ℤ) ∣ ((p ^ e : ℕ) : ℤ) := by
            exact_mod_cast dvd_pow_self p (by omega : e ≠ 0)
          have h1 : (p : ℤ) ∣ (a : ℤ) * (w' : ℤ) - (b : ℤ) * (v' : ℤ) - M := hpe.trans hd
          have h2 : (p : ℤ) ∣ (a : ℤ) * (w' : ℤ) := by
            have heq : (a : ℤ) * (w' : ℤ) =
                ((a : ℤ) * (w' : ℤ) - (b : ℤ) * (v' : ℤ) - M) + (b : ℤ) * (v' : ℤ) + M := by ring
            rw [heq]
            exact dvd_add
              (dvd_add h1 (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hp_dvd_v') _)) hM
          rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h2 with ha | hw
          · exact ha_ndvd he1 (Int.natCast_dvd_natCast.mp ha)
          · exact hp_n_w' (Int.natCast_dvd_natCast.mp hw)
        simp [hS_empty]
      · simp only [hM, ↓reduceIte]
        have hinj : ∀ ab₁ ∈ S, ∀ ab₂ ∈ S, ab₁.2 = ab₂.2 → ab₁ = ab₂ := by
          intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 hb
          dsimp only at hb; subst hb
          rw [hS_eq] at h1 h2
          obtain ⟨hb₁, _, _, hd₁⟩ := Finset.mem_filter.mp h1
          obtain ⟨hb₂, _, _, hd₂⟩ := Finset.mem_filter.mp h2
          rw [Finset.mem_product] at hb₁ hb₂
          have ha₁' : ((p ^ e : ℕ) : ℤ) ∣ (a₁ : ℤ) * (w' : ℤ) - ((b₁ : ℤ) * (v' : ℤ) + M) := by
            have heq : (a₁ : ℤ) * (w' : ℤ) - ((b₁ : ℤ) * (v' : ℤ) + M) =
                (a₁ : ℤ) * (w' : ℤ) - (b₁ : ℤ) * (v' : ℤ) - M := by ring
            rw [heq]; exact hd₁
          have ha₂' : ((p ^ e : ℕ) : ℤ) ∣ (a₂ : ℤ) * (w' : ℤ) - ((b₁ : ℤ) * (v' : ℤ) + M) := by
            have heq : (a₂ : ℤ) * (w' : ℤ) - ((b₁ : ℤ) * (v' : ℤ) + M) =
                (a₂ : ℤ) * (w' : ℤ) - (b₁ : ℤ) * (v' : ℤ) - M := by ring
            rw [heq]; exact hd₂
          exact Prod.ext (hmod_inj hp_n_w' ((b₁ : ℤ) * (v' : ℤ) + M) a₁ hb₁.1 a₂ hb₂.1
            (by simpa using ha₁') (by simpa using ha₂')) rfl
        have hcard_snd : S.card ≤ (S.image Prod.snd).card :=
          Finset.card_le_card_of_injOn Prod.snd (fun _ h ↦ Finset.mem_image_of_mem _ h) hinj
        have hsub : S.image Prod.snd ⊆
            (Finset.range (p ^ f)).filter (fun b ↦ Nat.Coprime (p ^ f) b) := by
          intro b hb
          obtain ⟨⟨a', b'⟩, hab, rfl⟩ := Finset.mem_image.mp hb
          obtain ⟨hmem, _, hb_ndvd, _⟩ := Finset.mem_filter.mp hab
          refine Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hmem).2, ?_⟩
          rcases f.eq_zero_or_pos with rfl | hf1
          · simp
          · exact (hp.coprime_iff_not_dvd.mpr (hb_ndvd hf1)).pow_left f
        have hle := hcard_snd.trans (Finset.card_le_card hsub)
        rw [← Nat.totient_eq_card_coprime] at hle
        exact_mod_cast hle

/-- Global CRT upper bound over `(v * w).primeFactors` for solutions `(a, b) ∈ range v ×ˢ range w`
to `a * w' - b * v' = M` with `Coprime a v` and `Coprime b w`. -/
theorem card_crt_global_le {v w : ℕ} (hv : 1 ≤ v) (hw : 1 ≤ w) (M : ℤ) :
    let g := Nat.gcd v w
    let v' := v / g
    let w' := w / g
    let dstar := v' * w'
    (((Finset.range v ×ˢ Finset.range w).filter (fun ab ↦
      Nat.Coprime ab.1 v ∧ Nat.Coprime ab.2 w ∧
        (ab.1 : ℤ) * (w' : ℤ) - (ab.2 : ℤ) * (v' : ℤ) = M)).card : ℝ) ≤
      if IsCoprime M (dstar : ℤ) then
        ((v.totient : ℝ) / (v : ℝ)) * ((w.totient : ℝ) / (w : ℝ)) * (g : ℝ) *
          (∏ p ∈ dstar.primeFactors, (1 - (1 : ℝ) / (p : ℝ))⁻¹) *
          (∏ p ∈ (g.primeFactors \ dstar.primeFactors).filter (fun p : ℕ ↦ (p : ℤ) ∣ M),
            (p : ℝ) / ((p : ℝ) - 1))
      else 0 := by
  classical
  intro g v' w' dstar
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left w hv
  have hv'_ne : v' ≠ 0 := (Nat.div_pos (Nat.gcd_le_left w hv) hg_pos).ne'
  have hw'_ne : w' ≠ 0 := (Nat.div_pos (Nat.gcd_le_right v hw) hg_pos).ne'
  have hv_ne : v ≠ 0 := by omega
  have hw_ne : w ≠ 0 := by omega
  have hvw_ne : v * w ≠ 0 := mul_ne_zero hv_ne hw_ne
  let P_all := (v * w).primeFactors
  have hP_primes : ∀ p ∈ P_all, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors hp
  have h_ind : ∀ T : Finset ℕ, T ⊆ P_all →
      let V_T := ∏ p ∈ T, p ^ padicValNat p v
      let W_T := ∏ p ∈ T, p ^ padicValNat p w
      let L_T := ∏ p ∈ T, p ^ max (padicValNat p v) (padicValNat p w)
      (((Finset.range V_T ×ˢ Finset.range W_T).filter (fun ab ↦
        Nat.Coprime ab.1 V_T ∧ Nat.Coprime ab.2 W_T ∧
          ((L_T : ℕ) : ℤ) ∣ (ab.1 : ℤ) * (w' : ℤ) - (ab.2 : ℤ) * (v' : ℤ) - M)).card : ℝ) ≤
        ∏ p ∈ T,
          let e := padicValNat p v
          let f := padicValNat p w
          if e = f then
            if 1 ≤ e then
              if (p : ℤ) ∣ M then ((p ^ e).totient : ℝ)
              else ((p - 2 : ℕ) : ℝ) * (p : ℝ) ^ (e - 1)
            else 1
          else
            if (p : ℤ) ∣ M then 0 else ((p ^ min e f).totient : ℝ) := by
    intro T hT
    induction T using Finset.induction with
    | empty =>
      simp only [Finset.prod_empty, Finset.range_one, Nat.cast_one]
      have hle : ((({0} : Finset ℕ) ×ˢ ({0} : Finset ℕ)).filter (fun ab ↦
          Nat.Coprime ab.1 1 ∧ Nat.Coprime ab.2 1 ∧
            (1 : ℤ) ∣ (ab.1 : ℤ) * (w' : ℤ) - (ab.2 : ℤ) * (v' : ℤ) - M)).card ≤ 1 := by
        calc _ ≤ (({0} : Finset ℕ) ×ˢ ({0} : Finset ℕ)).card := Finset.card_filter_le _ _
          _ = 1 := by decide
      exact_mod_cast hle
    | @insert p T hpT ih =>
      intro V_T W_T L_T
      have hp_prime : p.Prime := hP_primes p (hT (Finset.mem_insert_self p T))
      have hT_sub : T ⊆ P_all := Finset.Subset.trans (Finset.subset_insert p T) hT
      have hT_primes : ∀ q ∈ T, q.Prime := fun q hq ↦ hP_primes q (hT_sub hq)
      set e := padicValNat p v
      set f := padicValNat p w
      set V' := ∏ q ∈ T, q ^ padicValNat q v
      set W' := ∏ q ∈ T, q ^ padicValNat q w
      set L' := ∏ q ∈ T, q ^ max (padicValNat q v) (padicValNat q w)
      have hV_eq : V_T = p ^ e * V' := Finset.prod_insert hpT
      have hW_eq : W_T = p ^ f * W' := Finset.prod_insert hpT
      have hL_eq : L_T = p ^ max e f * L' := Finset.prod_insert hpT
      have hcopV : Nat.Coprime (p ^ e) V' :=
        Nat.Coprime.prod_right fun q hq ↦
          ((Nat.coprime_primes hp_prime (hT_primes q hq)).mpr (fun h ↦ hpT (h ▸ hq))).pow _ _
      have hcopW : Nat.Coprime (p ^ f) W' :=
        Nat.Coprime.prod_right fun q hq ↦
          ((Nat.coprime_primes hp_prime (hT_primes q hq)).mpr (fun h ↦ hpT (h ▸ hq))).pow _ _
      let proj : ℕ × ℕ → (ℕ × ℕ) × (ℕ × ℕ) :=
        fun ab ↦ ((ab.1 % p ^ e, ab.2 % p ^ f), (ab.1 % V', ab.2 % W'))
      let A_p := (Finset.range (p ^ e) ×ˢ Finset.range (p ^ f)).filter (fun ab ↦
        (1 ≤ e → ¬ p ∣ ab.1) ∧ (1 ≤ f → ¬ p ∣ ab.2) ∧
          ((p ^ max e f : ℕ) : ℤ) ∣ (ab.1 : ℤ) * (w' : ℤ) - (ab.2 : ℤ) * (v' : ℤ) - M)
      let B_T := (Finset.range V' ×ˢ Finset.range W').filter (fun ab ↦
        Nat.Coprime ab.1 V' ∧ Nat.Coprime ab.2 W' ∧
          ((L' : ℕ) : ℤ) ∣ (ab.1 : ℤ) * (w' : ℤ) - (ab.2 : ℤ) * (v' : ℤ) - M)
      let S_cur := (Finset.range V_T ×ˢ Finset.range W_T).filter (fun ab ↦
        Nat.Coprime ab.1 V_T ∧ Nat.Coprime ab.2 W_T ∧
          ((L_T : ℕ) : ℤ) ∣ (ab.1 : ℤ) * (w' : ℤ) - (ab.2 : ℤ) * (v' : ℤ) - M)
      have hv'_val : padicValNat p v' = e - min e f := by
        have hveq : v = g * v' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left v w)).symm
        have hvp : padicValNat p v = padicValNat p g + padicValNat p v' := by
          rw [hveq, padicValNat_mul_eq hp_prime hg_pos.ne' hv'_ne]
        have hgp : padicValNat p g = min e f := padicValNat_gcd_eq hp_prime hv_ne hw_ne
        omega
      have hw'_val : padicValNat p w' = f - min e f := by
        have hweq : w = g * w' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right v w)).symm
        have hwp : padicValNat p w = padicValNat p g + padicValNat p w' := by
          rw [hweq, padicValNat_mul_eq hp_prime hg_pos.ne' hw'_ne]
        have hgp : padicValNat p g = min e f := padicValNat_gcd_eq hp_prime hv_ne hw_ne
        omega
      have hp_dvd_pew' : ((p ^ max e f : ℕ) : ℤ) ∣ ((p ^ e : ℕ) : ℤ) * (w' : ℤ) := by
        exact_mod_cast (by
          have hpow : p ^ (f - min e f) ∣ w' := by
            rw [prime_pow_dvd_iff_le_padicValNat hp_prime hw'_ne, hw'_val]
          have hsum : e + (f - min e f) = max e f := by omega
          calc p ^ max e f = p ^ e * p ^ (f - min e f) := by rw [← pow_add, hsum]
            _ ∣ p ^ e * w' := Nat.mul_dvd_mul_left _ hpow)
      have hp_dvd_pfv' : ((p ^ max e f : ℕ) : ℤ) ∣ ((p ^ f : ℕ) : ℤ) * (v' : ℤ) := by
        exact_mod_cast (by
          have hpow : p ^ (e - min e f) ∣ v' := by
            rw [prime_pow_dvd_iff_le_padicValNat hp_prime hv'_ne, hv'_val]
          have hsum : f + (e - min e f) = max e f := by omega
          calc p ^ max e f = p ^ f * p ^ (e - min e f) := by rw [← pow_add, hsum]
            _ ∣ p ^ f * v' := Nat.mul_dvd_mul_left _ hpow)
      have hV'_ne : V' ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun r hr ↦ pow_ne_zero _ (hT_primes r hr).ne_zero
      have hW'_ne : W' ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun r hr ↦ pow_ne_zero _ (hT_primes r hr).ne_zero
      have hL'_dvd_Vw : ((L' : ℕ) : ℤ) ∣ ((V' : ℕ) : ℤ) * (w' : ℤ) := by
        exact_mod_cast (by
          have hq_dvd : ∀ q ∈ T, q ^ max (padicValNat q v) (padicValNat q w) ∣ V' * w' := by
            intro q hq
            have hq_pr := hT_primes q hq
            rw [prime_pow_dvd_iff_le_padicValNat hq_pr (mul_ne_zero hV'_ne hw'_ne)]
            have hVq : q ^ padicValNat q v ∣ V' := Finset.dvd_prod_of_mem _ hq
            have hq_val_V : padicValNat q v ≤ padicValNat q V' :=
              (prime_pow_dvd_iff_le_padicValNat hq_pr hV'_ne).mp hVq
            have hq_val_w' : padicValNat q w' =
                padicValNat q w - min (padicValNat q v) (padicValNat q w) := by
              have hweq : w = g * w' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right v w)).symm
              have := congrArg (padicValNat q) hweq
              rw [padicValNat_mul_eq hq_pr hg_pos.ne' hw'_ne,
                padicValNat_gcd_eq hq_pr hv_ne hw_ne] at this
              omega
            rw [padicValNat_mul_eq hq_pr hV'_ne hw'_ne, hq_val_w']
            omega
          exact nat_prod_dvd_of_pairwise_coprime T _ (fun q₁ hq₁ q₂ hq₂ hne ↦
            ((Nat.coprime_primes (hT_primes q₁ hq₁) (hT_primes q₂ hq₂)).mpr hne).pow _ _) hq_dvd)
      have hL'_dvd_Wv : ((L' : ℕ) : ℤ) ∣ ((W' : ℕ) : ℤ) * (v' : ℤ) := by
        exact_mod_cast (by
          have hq_dvd : ∀ q ∈ T, q ^ max (padicValNat q v) (padicValNat q w) ∣ W' * v' := by
            intro q hq
            have hq_pr := hT_primes q hq
            rw [prime_pow_dvd_iff_le_padicValNat hq_pr (mul_ne_zero hW'_ne hv'_ne)]
            have hWq : q ^ padicValNat q w ∣ W' := Finset.dvd_prod_of_mem _ hq
            have hq_val_W : padicValNat q w ≤ padicValNat q W' :=
              (prime_pow_dvd_iff_le_padicValNat hq_pr hW'_ne).mp hWq
            have hq_val_v' : padicValNat q v' =
                padicValNat q v - min (padicValNat q v) (padicValNat q w) := by
              have hveq : v = g * v' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left v w)).symm
              have := congrArg (padicValNat q) hveq
              rw [padicValNat_mul_eq hq_pr hg_pos.ne' hv'_ne,
                padicValNat_gcd_eq hq_pr hv_ne hw_ne] at this
              omega
            rw [padicValNat_mul_eq hq_pr hW'_ne hv'_ne, hq_val_v']
            omega
          exact nat_prod_dvd_of_pairwise_coprime T _ (fun q₁ hq₁ q₂ hq₂ hne ↦
            ((Nat.coprime_primes (hT_primes q₁ hq₁) (hT_primes q₂ hq₂)).mpr hne).pow _ _) hq_dvd)
      have hproj_inj : Set.InjOn proj (Finset.range V_T ×ˢ Finset.range W_T : Finset (ℕ × ℕ)) := by
        rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h1 h2
        simp only [proj, Prod.mk.injEq] at heq
        have ha : a₁ = a₂ := by
          have hmod : a₁ ≡ a₂ [MOD V_T] :=
            hV_eq ▸ (Nat.modEq_and_modEq_iff_modEq_mul hcopV).mp ⟨heq.1.1, heq.2.1⟩
          exact Nat.ModEq.eq_of_lt_of_lt hmod h1.1 h2.1
        have hb : b₁ = b₂ := by
          have hmod : b₁ ≡ b₂ [MOD W_T] :=
            hW_eq ▸ (Nat.modEq_and_modEq_iff_modEq_mul hcopW).mp ⟨heq.1.2, heq.2.2⟩
          exact Nat.ModEq.eq_of_lt_of_lt hmod h1.2 h2.2
        exact Prod.ext ha hb
      have himg_sub : S_cur.image proj ⊆ A_p ×ˢ B_T := by
        intro xy hxy
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hxy
        obtain ⟨_, hca, hcb, hdvd⟩ := Finset.mem_filter.mp hab
        have ha_mod_pe : (a : ℤ) = (a % p ^ e : ℕ) + ((p ^ e : ℕ) : ℤ) * (a / p ^ e : ℕ) := by
          exact_mod_cast (Nat.mod_add_div a (p ^ e)).symm
        have hb_mod_pf : (b : ℤ) = (b % p ^ f : ℕ) + ((p ^ f : ℕ) : ℤ) * (b / p ^ f : ℕ) := by
          exact_mod_cast (Nat.mod_add_div b (p ^ f)).symm
        have ha_mod_V' : (a : ℤ) = (a % V' : ℕ) + ((V' : ℕ) : ℤ) * (a / V' : ℕ) := by
          exact_mod_cast (Nat.mod_add_div a V').symm
        have hb_mod_W' : (b : ℤ) = (b % W' : ℕ) + ((W' : ℕ) : ℤ) * (b / W' : ℕ) := by
          exact_mod_cast (Nat.mod_add_div b W').symm
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (Nat.mod_lt _ (pow_pos hp_prime.pos _)),
              Finset.mem_range.mpr (Nat.mod_lt _ (pow_pos hp_prime.pos _))⟩, ?_, ?_, ?_⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_ne_zero hV'_ne)),
              Finset.mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_ne_zero hW'_ne))⟩, ?_, ?_, ?_⟩⟩
        · intro he1 hpa
          have hdvd_a : p ∣ a := (Nat.dvd_mod_iff (dvd_pow_self p (by omega))).mp hpa
          have hdvd_V : p ∣ V_T := hV_eq ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
          exact hp_prime.not_dvd_one (hca.symm ▸ Nat.dvd_gcd hdvd_V hdvd_a)
        · intro hf1 hpb
          have hdvd_b : p ∣ b := (Nat.dvd_mod_iff (dvd_pow_self p (by omega))).mp hpb
          have hdvd_W : p ∣ W_T := hW_eq ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
          exact hp_prime.not_dvd_one (hcb.symm ▸ Nat.dvd_gcd hdvd_W hdvd_b)
        · have hpe_L : ((p ^ max e f : ℕ) : ℤ) ∣ (L_T : ℤ) := by
            exact_mod_cast (hL_eq ▸ dvd_mul_right (p ^ max e f) L')
          have h1 : ((p ^ max e f : ℕ) : ℤ) ∣ (a : ℤ) * (w' : ℤ) - (b : ℤ) * (v' : ℤ) - M :=
            hpe_L.trans hdvd
          have hdiff : ((a % p ^ e : ℕ) : ℤ) * (w' : ℤ) - ((b % p ^ f : ℕ) : ℤ) * (v' : ℤ) - M =
              ((a : ℤ) * (w' : ℤ) - (b : ℤ) * (v' : ℤ) - M) -
                (((p ^ e : ℕ) : ℤ) * (w' : ℤ)) * (a / p ^ e : ℕ) +
                (((p ^ f : ℕ) : ℤ) * (v' : ℤ)) * (b / p ^ f : ℕ) := by
            rw [ha_mod_pe, hb_mod_pf]; ring
          rw [hdiff]
          exact dvd_add (dvd_sub h1 (dvd_mul_of_dvd_left hp_dvd_pew' _))
            (dvd_mul_of_dvd_left hp_dvd_pfv' _)
        · exact coprime_mod_left_of_coprime (hca.coprime_dvd_right (hV_eq ▸ dvd_mul_left _ _))
        · exact coprime_mod_left_of_coprime (hcb.coprime_dvd_right (hW_eq ▸ dvd_mul_left _ _))
        · have hL'_L : ((L' : ℕ) : ℤ) ∣ (L_T : ℤ) := by
            exact_mod_cast (hL_eq ▸ dvd_mul_left L' (p ^ max e f))
          have h1 : ((L' : ℕ) : ℤ) ∣ (a : ℤ) * (w' : ℤ) - (b : ℤ) * (v' : ℤ) - M :=
            hL'_L.trans hdvd
          have hdiff : ((a % V' : ℕ) : ℤ) * (w' : ℤ) - ((b % W' : ℕ) : ℤ) * (v' : ℤ) - M =
              ((a : ℤ) * (w' : ℤ) - (b : ℤ) * (v' : ℤ) - M) -
                (((V' : ℕ) : ℤ) * (w' : ℤ)) * (a / V' : ℕ) +
                (((W' : ℕ) : ℤ) * (v' : ℤ)) * (b / W' : ℕ) := by
            rw [ha_mod_V', hb_mod_W']; ring
          rw [hdiff]
          exact dvd_add (dvd_sub h1 (dvd_mul_of_dvd_left hL'_dvd_Vw _))
            (dvd_mul_of_dvd_left hL'_dvd_Wv _)
      have hcard_le : S_cur.card ≤ A_p.card * B_T.card := by
        have h1 : S_cur.card = (S_cur.image proj).card :=
          (Finset.card_image_of_injOn
            (hproj_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))).symm
        rw [h1]
        exact (Finset.card_le_card himg_sub).trans (Finset.card_product A_p B_T).le
      have hcard_real : (S_cur.card : ℝ) ≤ (A_p.card : ℝ) * (B_T.card : ℝ) := by
        exact_mod_cast hcard_le
      have hA_le := card_crt_local_le hp_prime M hv'_val hw'_val hv'_ne hw'_ne
      have hB_le := ih hT_sub
      rw [Finset.prod_insert hpT]
      exact hcard_real.trans (mul_le_mul hA_le hB_le (Nat.cast_nonneg _)
        (by split_ifs <;> positivity))
  have hprod_factor : ∀ {n : ℕ} (_hn : n ≠ 0) (_hsub : n.primeFactors ⊆ P_all),
      ∏ p ∈ P_all, p ^ padicValNat p n = n := by
    intro n hn hsub
    have hprod_ne : (∏ p ∈ P_all, p ^ padicValNat p n) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp ↦ pow_ne_zero _ (hP_primes p hp).ne_zero
    apply Nat.factorization_inj hprod_ne hn
    ext q
    rw [Nat.factorization_prod fun p hp ↦ pow_ne_zero _ (hP_primes p hp).ne_zero,
      sum_apply]
    have hsum : (∑ p ∈ P_all, (p ^ padicValNat p n).factorization q) =
        ∑ p ∈ P_all, (if p = q then padicValNat p n else 0) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [(hP_primes p hp).factorization_pow]
      simp [Finsupp.single_apply, eq_comm]
    rw [hsum, Finset.sum_ite_eq']
    split_ifs with hqP
    · exact padicValNat_eq_factorization (hP_primes q hqP)
    · by_contra hne
      have hq_fac : n.factorization q ≠ 0 := fun h ↦ hne (by simp [h])
      have hq_mem : q ∈ n.primeFactors := by
        rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
      exact hqP (hsub hq_mem)
  have hV_all : ∏ p ∈ P_all, p ^ padicValNat p v = v :=
    hprod_factor hv_ne fun p hp ↦
      Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
        dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hp) w, hvw_ne⟩
  have hW_all : ∏ p ∈ P_all, p ^ padicValNat p w = w :=
    hprod_factor hw_ne fun p hp ↦
      Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
        dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) v, hvw_ne⟩
  have hG_all : ∏ p ∈ P_all, p ^ min (padicValNat p v) (padicValNat p w) = g := by
    have h_eq : ∀ p ∈ P_all,
        p ^ min (padicValNat p v) (padicValNat p w) = p ^ padicValNat p g := fun p hp ↦ by
      rw [padicValNat_gcd_eq (hP_primes p hp) hv_ne hw_ne]
    rw [Finset.prod_congr rfl h_eq]
    exact hprod_factor hg_pos.ne' fun p hp ↦
      Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
        dvd_mul_of_dvd_left ((Nat.dvd_of_mem_primeFactors hp).trans (Nat.gcd_dvd_left v w)) w,
        hvw_ne⟩
  have hcard_P := h_ind P_all Finset.Subset.rfl
  dsimp only at hcard_P
  rw [hV_all, hW_all] at hcard_P
  have hsub_eq :
      (Finset.range v ×ˢ Finset.range w).filter (fun ab ↦
        Nat.Coprime ab.1 v ∧ Nat.Coprime ab.2 w ∧
          (ab.1 : ℤ) * (w' : ℤ) - (ab.2 : ℤ) * (v' : ℤ) = M) ⊆
      (Finset.range v ×ˢ Finset.range w).filter (fun ab ↦
        Nat.Coprime ab.1 v ∧ Nat.Coprime ab.2 w ∧
          ((∏ p ∈ P_all, p ^ max (padicValNat p v) (padicValNat p w) : ℕ) : ℤ) ∣
            (ab.1 : ℤ) * (w' : ℤ) - (ab.2 : ℤ) * (v' : ℤ) - M) := by
    intro ab hab
    obtain ⟨hmem, h1, h2, h3⟩ := Finset.mem_filter.mp hab
    refine Finset.mem_filter.mpr ⟨hmem, h1, h2, ?_⟩
    rw [sub_eq_zero.mpr h3]
    exact dvd_zero _
  have hle_prod :
      (((Finset.range v ×ˢ Finset.range w).filter (fun ab ↦
        Nat.Coprime ab.1 v ∧ Nat.Coprime ab.2 w ∧
          (ab.1 : ℤ) * (w' : ℤ) - (ab.2 : ℤ) * (v' : ℤ) = M)).card : ℝ) ≤
        ∏ p ∈ P_all,
          let e := padicValNat p v
          let f := padicValNat p w
          if e = f then
            if 1 ≤ e then
              if (p : ℤ) ∣ M then ((p ^ e).totient : ℝ)
              else ((p - 2 : ℕ) : ℝ) * (p : ℝ) ^ (e - 1)
            else 1
          else
            if (p : ℤ) ∣ M then 0 else ((p ^ min e f).totient : ℝ) :=
    (by exact_mod_cast Finset.card_le_card hsub_eq : _ ≤ _).trans hcard_P
  refine hle_prod.trans ?_
  by_cases hcop : IsCoprime M (dstar : ℤ)
  · simp only [hcop, ↓reduceIte]
    have htot_prod : ∀ {n : ℕ} (_hn : n ≠ 0) (_hsub : n.primeFactors ⊆ P_all),
        (n.totient : ℝ) = ∏ p ∈ P_all, ((p ^ padicValNat p n).totient : ℝ) := by
      intro n hn hsub
      have hprod_nat : n.totient = ∏ p ∈ P_all, (p ^ padicValNat p n).totient := by
        conv_lhs => rw [← hprod_factor hn hsub]
        have hcop_pair : (P_all : Set ℕ).Pairwise
            (fun p q ↦ Nat.Coprime (p ^ padicValNat p n) (q ^ padicValNat q n)) :=
          fun p hp q hq hne ↦
            ((Nat.coprime_primes (hP_primes p hp) (hP_primes q hq)).mpr hne).pow _ _
        exact totient_finset_prod_of_pairwise_coprime P_all _ hcop_pair
      rw [hprod_nat]
      push_cast
      rfl
    have hv_tot : (v.totient : ℝ) / (v : ℝ) =
        ∏ p ∈ P_all, ((p ^ padicValNat p v).totient : ℝ) / ((p ^ padicValNat p v : ℕ) : ℝ) := by
      rw [Finset.prod_div_distrib, ← htot_prod hv_ne fun p hp ↦
        Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
          dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hp) w, hvw_ne⟩]
      congr 1
      norm_cast
      exact hV_all.symm
    have hw_tot : (w.totient : ℝ) / (w : ℝ) =
        ∏ p ∈ P_all, ((p ^ padicValNat p w).totient : ℝ) / ((p ^ padicValNat p w : ℕ) : ℝ) := by
      rw [Finset.prod_div_distrib, ← htot_prod hw_ne fun p hp ↦
        Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
          dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) v, hvw_ne⟩]
      congr 1
      norm_cast
      exact hW_all.symm
    have hg_prod : (g : ℝ) =
        ∏ p ∈ P_all, ((p ^ min (padicValNat p v) (padicValNat p w) : ℕ) : ℝ) := by
      conv_lhs => rw [← hG_all]
      push_cast
      rfl
    have hdstar_sub : dstar.primeFactors ⊆ P_all := by
      intro p hp
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      have hp_dvd : p ∣ v' * w' := Nat.dvd_of_mem_primeFactors hp
      have hp_vw : p ∣ v * w := by
        rcases hp_pr.dvd_mul.mp hp_dvd with hv'd | hw'd
        · exact dvd_mul_of_dvd_left (hv'd.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left v w))) w
        · exact dvd_mul_of_dvd_right (hw'd.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right v w))) v
      exact Nat.mem_primeFactors.mpr ⟨hp_pr, hp_vw, hvw_ne⟩
    have hg_sub : g.primeFactors ⊆ P_all := by
      intro p hp
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
        dvd_mul_of_dvd_left ((Nat.dvd_of_mem_primeFactors hp).trans (Nat.gcd_dvd_left v w)) w,
        hvw_ne⟩
    have hdstar_prod : (∏ p ∈ dstar.primeFactors, (1 - (1 : ℝ) / (p : ℝ))⁻¹) =
        ∏ p ∈ P_all, (if p ∈ dstar.primeFactors then (1 - (1 : ℝ) / (p : ℝ))⁻¹ else 1) := by
      rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hdstar_sub]
    have hgm_prod :
        (∏ p ∈ (g.primeFactors \ dstar.primeFactors).filter (fun p : ℕ ↦ (p : ℤ) ∣ M),
          (p : ℝ) / ((p : ℝ) - 1)) =
          ∏ p ∈ P_all, (if p ∈ g.primeFactors \ dstar.primeFactors ∧ (p : ℤ) ∣ M
            then (p : ℝ) / ((p : ℝ) - 1) else 1) := by
      rw [← Finset.prod_filter]
      refine Finset.prod_congr ?_ (fun _ _ ↦ rfl)
      ext p
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      exact ⟨fun h ↦ ⟨hg_sub h.1.1, h⟩, fun h ↦ h.2⟩
    rw [hv_tot, hw_tot, hg_prod, hdstar_prod, hgm_prod,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine prod_le_prod_of_nonneg P_all (fun _ _ ↦ by split_ifs <;> positivity) fun p hp ↦ ?_
    have hp_pr := hP_primes p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
    set e := padicValNat p v
    set f := padicValNat p w
    have hef_ge1 : 1 ≤ e ∨ 1 ≤ f := by
      have hp_dvd_vw : p ∣ v * w := Nat.dvd_of_mem_primeFactors hp
      rcases hp_pr.dvd_mul.mp hp_dvd_vw with hdv | hdw
      · exact Or.inl ((prime_pow_dvd_iff_le_padicValNat hp_pr hv_ne).mp (by simpa using hdv))
      · exact Or.inr ((prime_pow_dvd_iff_le_padicValNat hp_pr hw_ne).mp (by simpa using hdw))
    have hdvd_dstar : p ∈ dstar.primeFactors ↔ e ≠ f := by
      rw [Nat.mem_primeFactors]
      constructor
      · rintro ⟨_, hpd, _⟩ hef
        rcases hp_pr.dvd_mul.mp hpd with hdv' | hdw'
        · have : 1 ≤ padicValNat p v' :=
            (prime_pow_dvd_iff_le_padicValNat hp_pr hv'_ne).mp (by simpa using hdv')
          have hveq : v = g * v' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left v w)).symm
          have := congrArg (padicValNat p) hveq
          rw [padicValNat_mul_eq hp_pr hg_pos.ne' hv'_ne,
            padicValNat_gcd_eq hp_pr hv_ne hw_ne] at this
          omega
        · have : 1 ≤ padicValNat p w' :=
            (prime_pow_dvd_iff_le_padicValNat hp_pr hw'_ne).mp (by simpa using hdw')
          have hweq : w = g * w' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right v w)).symm
          have := congrArg (padicValNat p) hweq
          rw [padicValNat_mul_eq hp_pr hg_pos.ne' hw'_ne,
            padicValNat_gcd_eq hp_pr hv_ne hw_ne] at this
          omega
      · intro hne
        refine ⟨hp_pr, ?_, mul_ne_zero hv'_ne hw'_ne⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hweq : w = g * w' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right v w)).symm
          have := congrArg (padicValNat p) hweq
          rw [padicValNat_mul_eq hp_pr hg_pos.ne' hw'_ne,
            padicValNat_gcd_eq hp_pr hv_ne hw_ne] at this
          have hw'1 : 1 ≤ padicValNat p w' := by omega
          exact dvd_mul_of_dvd_right
            (by simpa using (prime_pow_dvd_iff_le_padicValNat hp_pr hw'_ne).mpr hw'1) v'
        · have hveq : v = g * v' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left v w)).symm
          have := congrArg (padicValNat p) hveq
          rw [padicValNat_mul_eq hp_pr hg_pos.ne' hv'_ne,
            padicValNat_gcd_eq hp_pr hv_ne hw_ne] at this
          have hv'1 : 1 ≤ padicValNat p v' := by omega
          exact dvd_mul_of_dvd_left
            (by simpa using (prime_pow_dvd_iff_le_padicValNat hp_pr hv'_ne).mpr hv'1) w'
    have hdvd_g : p ∈ g.primeFactors ↔ 1 ≤ min e f := by
      rw [Nat.mem_primeFactors]
      constructor
      · rintro ⟨_, hpg, _⟩
        rw [← padicValNat_gcd_eq hp_pr hv_ne hw_ne]
        exact (prime_pow_dvd_iff_le_padicValNat hp_pr hg_pos.ne').mp (by simpa using hpg)
      · intro hmin
        refine ⟨hp_pr, ?_, hg_pos.ne'⟩
        simpa using (prime_pow_dvd_iff_le_padicValNat hp_pr hg_pos.ne' (k := 1)).mpr
          (hmin.trans_eq (padicValNat_gcd_eq hp_pr hv_ne hw_ne).symm)
    have hratio : ∀ k : ℕ, 1 ≤ k →
        ((p ^ k).totient : ℝ) / ((p ^ k : ℕ) : ℝ) = ((p : ℝ) - 1) / (p : ℝ) := by
      intro k hk
      rw [Nat.totient_prime_pow hp_pr hk]
      have hpow_eq : p ^ k = p * p ^ (k - 1) := by
        conv_lhs => rw [show k = 1 + (k - 1) by omega, pow_add, pow_one]
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      have hpk : (p : ℝ) ^ (k - 1) ≠ 0 := by positivity
      have hpowR : ((p ^ k : ℕ) : ℝ) = (p : ℝ) * (p : ℝ) ^ (k - 1) := by exact_mod_cast hpow_eq
      rw [Nat.cast_mul, Nat.cast_sub hp_pr.one_lt.le, Nat.cast_one, Nat.cast_pow, hpowR]
      field_simp
    by_cases hef : e = f
    · have he1 : 1 ≤ e := by omega
      have hnd : p ∉ dstar.primeFactors := by rw [hdvd_dstar]; exact not_not.mpr hef
      have hmem_g : p ∈ g.primeFactors := by rw [hdvd_g]; omega
      simp only [eq_true hef, eq_true he1, eq_false hnd, eq_true hmem_g, ite_true, ite_false,
        Finset.mem_sdiff, not_false_eq_true, and_self, true_and]
      have hrat_f : ((p ^ f).totient : ℝ) / ((p ^ f : ℕ) : ℝ) = ((p : ℝ) - 1) / (p : ℝ) :=
        hratio f (by omega)
      rw [← hef] at hrat_f ⊢
      rw [hrat_f, min_self]
      have htot_e : ((p ^ e).totient : ℝ) = ((p : ℝ) - 1) * (p : ℝ) ^ (e - 1) := by
        rw [Nat.totient_prime_pow hp_pr he1, Nat.cast_mul, Nat.cast_sub hp_pr.one_lt.le,
          Nat.cast_one, Nat.cast_pow]
        ring
      have hpe : (p : ℝ) ^ e = (p : ℝ) * (p : ℝ) ^ (e - 1) := by
        exact_mod_cast (by conv_lhs => rw [show e = 1 + (e - 1) by omega, pow_add, pow_one] :
          p ^ e = p * p ^ (e - 1))
      by_cases hM : (p : ℤ) ∣ M
      · simp only [eq_true hM, ite_true]
        have hp0 : (p : ℝ) ≠ 0 := by linarith
        have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
        rw [htot_e, Nat.cast_pow, hpe]
        exact le_of_eq (by field_simp)
      · simp only [eq_false hM, ite_false]
        have hp0 : (p : ℝ) ≠ 0 := by linarith
        have hcast : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := by
          rw [Nat.cast_sub hp_pr.two_le]; norm_num
        rw [hcast, Nat.cast_pow, hpe]
        have hsq : (p : ℝ) * ((p : ℝ) - 2) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
        calc ((p : ℝ) - 2) * (p : ℝ) ^ (e - 1)
            = ((p : ℝ) * ((p : ℝ) - 2)) * (p : ℝ) ^ (e - 1) / (p : ℝ) := by field_simp
          _ ≤ ((p : ℝ) - 1) ^ 2 * (p : ℝ) ^ (e - 1) / (p : ℝ) := by
              gcongr
          _ = (((p : ℝ) - 1) / (p : ℝ)) * (((p : ℝ) - 1) / (p : ℝ)) *
                ((p : ℝ) * (p : ℝ) ^ (e - 1)) * 1 * 1 := by field_simp
    · have hmem_d : p ∈ dstar.primeFactors := hdvd_dstar.mpr hef
      have hn_sdiff : ¬ (p ∈ g.primeFactors \ dstar.primeFactors ∧ (p : ℤ) ∣ M) := by
        simp [hmem_d]
      have hinv : (1 - (1 : ℝ) / (p : ℝ))⁻¹ = (p : ℝ) / ((p : ℝ) - 1) := by
        have hp0 : (p : ℝ) ≠ 0 := by linarith
        have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp
      simp only [eq_false hef, eq_true hmem_d, eq_false hn_sdiff, ite_true, ite_false]
      rw [hinv]
      have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      by_cases hM : (p : ℤ) ∣ M
      · simp only [eq_true hM, ite_true]
        positivity
      · simp only [eq_false hM, ite_false]
        rcases eq_or_lt_of_le (Nat.zero_le (min e f)) with hmin0 | hmin_pos
        · have hmin_eq : min e f = 0 := hmin0.symm
          rw [hmin_eq, pow_zero, Nat.totient_one, Nat.cast_one, mul_one, mul_one]
          have hmin_cases : e = 0 ∨ f = 0 := by omega
          rcases hmin_cases with he0 | hf0
          · have hf1 : 1 ≤ f := by omega
            simp only [he0, pow_zero, Nat.totient_one, Nat.cast_one, div_one, one_mul]
            rw [hratio f hf1]
            have hp0 : (p : ℝ) ≠ 0 := by linarith
            have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
            exact le_of_eq (by field_simp)
          · have he1 : 1 ≤ e := by omega
            simp only [hf0, pow_zero, Nat.totient_one, Nat.cast_one, div_one, mul_one]
            rw [hratio e he1]
            have hp0 : (p : ℝ) ≠ 0 := by linarith
            have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
            exact le_of_eq (by field_simp)
        · have he1 : 1 ≤ e := hmin_pos.trans_le (min_le_left e f)
          have hf1 : 1 ≤ f := hmin_pos.trans_le (min_le_right e f)
          rw [hratio e he1, hratio f hf1, Nat.totient_prime_pow hp_pr hmin_pos]
          have hpm : (p : ℝ) ^ min e f = (p : ℝ) * (p : ℝ) ^ (min e f - 1) := by
            exact_mod_cast (by conv_lhs => rw [show min e f = 1 + (min e f - 1) by omega,
              pow_add, pow_one] : p ^ min e f = p * p ^ (min e f - 1))
          have hp0 : (p : ℝ) ≠ 0 := by linarith
          have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
          push_cast
          rw [Nat.cast_sub hp_pr.one_lt.le, Nat.cast_one, hpm]
          exact le_of_eq (by field_simp)
  · simp only [hcop, ↓reduceIte]
    have hgcd_ne : Int.gcd M (dstar : ℤ) ≠ 1 := by
      intro h1
      exact hcop (Int.isCoprime_iff_gcd_eq_one.mpr h1)
    let q := (Int.gcd M (dstar : ℤ)).minFac
    have hq_pr : q.Prime := Nat.minFac_prime hgcd_ne
    have hq_dvd_gcd : q ∣ Int.gcd M (dstar : ℤ) := Nat.minFac_dvd _
    have hq_dvd_M : (q : ℤ) ∣ M := (Int.natCast_dvd.mpr hq_dvd_gcd).trans (Int.gcd_dvd_left _ _)
    have hq_dvd_dstar : q ∣ dstar := by
      have : (q : ℤ) ∣ (dstar : ℤ) :=
        (Int.natCast_dvd.mpr hq_dvd_gcd).trans (Int.gcd_dvd_right _ _)
      exact Int.natCast_dvd_natCast.mp this
    have hq_P : q ∈ P_all := by
      have hq_vw : q ∣ v * w := by
        rcases hq_pr.dvd_mul.mp hq_dvd_dstar with hqv' | hqw'
        · exact dvd_mul_of_dvd_left (hqv'.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left v w))) w
        · exact dvd_mul_of_dvd_right (hqw'.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right v w))) v
      exact Nat.mem_primeFactors.mpr ⟨hq_pr, hq_vw, hvw_ne⟩
    have hq_ne : padicValNat q v ≠ padicValNat q w := by
      intro heq
      rcases hq_pr.dvd_mul.mp hq_dvd_dstar with hqv' | hqw'
      · have h1 : 1 ≤ padicValNat q v' :=
          (prime_pow_dvd_iff_le_padicValNat hq_pr hv'_ne).mp (by simpa using hqv')
        have hveq : v = g * v' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left v w)).symm
        have := congrArg (padicValNat q) hveq
        rw [padicValNat_mul_eq hq_pr hg_pos.ne' hv'_ne,
          padicValNat_gcd_eq hq_pr hv_ne hw_ne] at this
        omega
      · have h1 : 1 ≤ padicValNat q w' :=
          (prime_pow_dvd_iff_le_padicValNat hq_pr hw'_ne).mp (by simpa using hqw')
        have hweq : w = g * w' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right v w)).symm
        have := congrArg (padicValNat q) hweq
        rw [padicValNat_mul_eq hq_pr hg_pos.ne' hw'_ne,
          padicValNat_gcd_eq hq_pr hv_ne hw_ne] at this
        omega
    rw [Finset.prod_eq_zero hq_P]
    simp [hq_ne, hq_dvd_M]

/-- Divisor-swap bound for `∏_{p ∣ gcd(M, q)} p / (p - 1)` summed over `1 ≤ M ≤ N`. -/
theorem sum_Icc_prod_one_sub_inv_le (q N : ℕ) (hq : 1 ≤ q) :
    ∑ M ∈ Finset.Icc 1 N, ∏ p ∈ (Nat.gcd M q).primeFactors, (p : ℝ) / ((p : ℝ) - 1) ≤
      Real.exp 1 * (N : ℝ) := by
  classical
  let S := q.primeFactors
  have hS : ∀ p ∈ S, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors hp
  have hprod_eq : ∀ M ∈ Finset.Icc 1 N,
      (∏ p ∈ (Nat.gcd M q).primeFactors, (p : ℝ) / ((p : ℝ) - 1)) =
        ∑ d ∈ S.powerset,
          if (∏ p ∈ d, p) ∣ M then
            (1 : ℝ) / ((∏ p ∈ d, p : ℕ).totient : ℝ)
          else 0 := fun M _hM ↦ by
    let S_M := (Nat.gcd M q).primeFactors
    have hSM_sub : S_M ⊆ S := fun p hp ↦
      Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
        (Nat.dvd_of_mem_primeFactors hp).trans (Nat.gcd_dvd_right M q), by omega⟩
    have hterm : ∀ p ∈ S_M,
        (p : ℝ) / ((p : ℝ) - 1) = 1 + (1 : ℝ) / ((p : ℝ) - 1) := fun p hp ↦ by
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
      have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp
      ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_one_add]
    have hpow_sub : S_M.powerset ⊆ S.powerset := Finset.powerset_mono.mpr hSM_sub
    have hzero :
        ∑ d ∈ S.powerset \ S_M.powerset,
          (if (∏ p ∈ d, p) ∣ M then (1 : ℝ) / ((∏ p ∈ d, p : ℕ).totient : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      rw [Finset.mem_sdiff, Finset.mem_powerset, Finset.mem_powerset] at hd
      have hndvd : ¬ (∏ p ∈ d, p) ∣ M := by
        intro hdm
        apply hd.2
        intro p hp
        have hp_pr := hS p (hd.1 hp)
        have hpd : p ∣ ∏ r ∈ d, r := Finset.dvd_prod_of_mem _ hp
        have hpM : p ∣ M := hpd.trans hdm
        have hpq : p ∣ q := Nat.dvd_of_mem_primeFactors (hd.1 hp)
        exact Nat.mem_primeFactors.mpr
          ⟨hp_pr, Nat.dvd_gcd hpM hpq, Nat.gcd_ne_zero_right (by omega)⟩
      simp [hndvd]
    have hSM_eq :
        ∑ d ∈ S_M.powerset,
          (if (∏ p ∈ d, p) ∣ M then (1 : ℝ) / ((∏ p ∈ d, p : ℕ).totient : ℝ) else 0) =
          ∑ d ∈ S_M.powerset, ∏ p ∈ d, (1 : ℝ) / ((p : ℝ) - 1) := by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd_sub : d ⊆ S_M := Finset.mem_powerset.mp hd
      have hd_dvd : (∏ p ∈ d, p) ∣ M := by
        refine nat_prod_dvd_of_pairwise_coprime d id ?_ fun p hp ↦ ?_
        · intro p₁ hp₁ p₂ hp₂ hne
          exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors (hd_sub hp₁))
            (Nat.prime_of_mem_primeFactors (hd_sub hp₂))).mpr hne
        · exact (Nat.dvd_of_mem_primeFactors (hd_sub hp)).trans (Nat.gcd_dvd_left M q)
      simp only [eq_true hd_dvd, ite_true]
      have htot : (∏ p ∈ d, p).totient = ∏ p ∈ d, (p - 1) := by
        have hcop_pair : (d : Set ℕ).Pairwise (fun p₁ p₂ ↦ Nat.Coprime p₁ p₂) :=
          fun p₁ hp₁ p₂ hp₂ hne ↦
            (Nat.coprime_primes (Nat.prime_of_mem_primeFactors (hd_sub hp₁))
              (Nat.prime_of_mem_primeFactors (hd_sub hp₂))).mpr hne
        have h := totient_finset_prod_of_pairwise_coprime d (fun p ↦ p) hcop_pair
        rw [h]
        refine Finset.prod_congr rfl fun p hp ↦
          Nat.totient_prime (Nat.prime_of_mem_primeFactors (hd_sub hp))
      rw [htot]
      push_cast
      rw [one_div, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors (hd_sub hp)).one_lt.le
      rw [one_div, Nat.cast_sub hp1, Nat.cast_one]
    rw [← Finset.sum_sdiff hpow_sub, hzero, zero_add, hSM_eq]
  rw [Finset.sum_congr rfl hprod_eq, Finset.sum_comm]
  calc ∑ d ∈ S.powerset, ∑ M ∈ Finset.Icc 1 N,
        (if (∏ p ∈ d, p) ∣ M then (1 : ℝ) / ((∏ p ∈ d, p : ℕ).totient : ℝ) else 0)
      = ∑ d ∈ S.powerset,
          (((Finset.Icc 1 N).filter (fun M ↦ (∏ p ∈ d, p) ∣ M)).card : ℝ) *
            ((1 : ℝ) / ((∏ p ∈ d, p : ℕ).totient : ℝ)) := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ d ∈ S.powerset,
          ((N : ℝ) / ((∏ p ∈ d, p : ℕ) : ℝ)) *
            ((1 : ℝ) / ((∏ p ∈ d, p : ℕ).totient : ℝ)) := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        have hd_sub : d ⊆ S := Finset.mem_powerset.mp hd
        let D : ℕ := ∏ p ∈ d, p
        have hD_pos : 0 < D :=
          Finset.prod_pos fun p hp ↦ (hS p (hd_sub hp)).pos
        have hcard : ((Finset.Icc 1 N).filter (fun M ↦ D ∣ M)).card ≤ N / D := by
          have hsub : (Finset.Icc 1 N).filter (fun M ↦ D ∣ M) ⊆
              (Finset.Icc 1 (N / D)).image (fun k ↦ D * k) := by
            intro M hM
            obtain ⟨hMI, ⟨k, hk⟩⟩ := Finset.mem_filter.mp hM
            obtain ⟨h1M, hMN⟩ := Finset.mem_Icc.mp hMI
            have hk1 : 1 ≤ k := by
              by_contra h0
              have : k = 0 := by omega
              subst this; omega
            have hkN : k ≤ N / D := (Nat.le_div_iff_mul_le hD_pos).mpr (by rw [mul_comm]; omega)
            exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkN⟩, hk.symm⟩
          calc ((Finset.Icc 1 N).filter (fun M ↦ D ∣ M)).card
              ≤ ((Finset.Icc 1 (N / D)).image (fun k ↦ D * k)).card := Finset.card_le_card hsub
            _ ≤ (Finset.Icc 1 (N / D)).card := Finset.card_image_le
            _ = N / D := by simp
        have hcardR : (((Finset.Icc 1 N).filter (fun M ↦ D ∣ M)).card : ℝ) ≤ (N : ℝ) / (D : ℝ) :=
          (by exact_mod_cast hcard : _ ≤ ((N / D : ℕ) : ℝ)).trans (Nat.cast_div_le)
        exact mul_le_mul_of_nonneg_right hcardR (by positivity)
    _ = (N : ℝ) * ∑ d ∈ S.powerset,
          (1 : ℝ) / ((∏ p ∈ d, p : ℕ) * ((∏ p ∈ d, p : ℕ).totient : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        ring
    _ ≤ (N : ℝ) * Real.exp 1 :=
        mul_le_mul_of_nonneg_left (sum_one_div_totient_div_le hS) (Nat.cast_nonneg N)
    _ = Real.exp 1 * (N : ℝ) := mul_comm _ _

end PaperLib.NumberTheory.DiophantineApproximation.Metric.GCDGraphCore

end
