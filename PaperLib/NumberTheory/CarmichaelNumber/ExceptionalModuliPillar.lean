module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.CarmichaelNumber.Progression

/-!
# The Alford--Granville--Pomerance Exceptional-Modulus Prime Theorem and Corollaries

This module formalizes:

1. **Unconditional combinatorial and CRT gluing infrastructure (under standard Lean axioms)**:
   - `Nat.exists_sdiff_card_le_and_forall_not_dvd_mul`: coprime-modulus prime-puncture avoidance,
     removing at most $|\mathcal{D}|$ primes from $\mathcal{Q}_0$ so the remaining product $L$
     satisfies $m \nmid M L$ for every $m \in \mathcal{D}$ with $m > M$.
   - `Nat.gluedQuadraticResidues`, `Nat.two_pow_card_primeFactors_dvd_totient`,
     `Nat.card_gluedQuadraticResidues`, `Nat.modEq_and_isSquare_of_mem_gluedQuadraticResidues`:
     exact cardinality $\varphi(L') / 2^{\omega(L')}$ and quadratic-residue transfer for coprime
     CRT residue classes $c \bmod M (d L')$ with $c \equiv a \pmod M$, $c \equiv 1 \pmod d$, and
     $c$ a quadratic residue modulo every prime $q \mid L'$.
   - `Nat.gluedQRPrimes`, `Nat.exists_two_mul_div_three_log_lt_primeCounting`,
     `Nat.exists_primesMod_gt_div_three_log_of_hasExceptionalModulusPrimes`,
     `Nat.exists_gluedQuadraticResidue_primes_of_hasExceptionalModulusPrimes`: logarithmic lower
     bounds and glued quadratic-residue prime counts conditional on
     `Nat.HasExceptionalModulusPrimes B`.
2. **Canonical megatheorem pillar**:
   - `Nat.alfordGranvillePomerance_primesMod`: for every $0 < B < 5 / 12$,
     `Nat.HasExceptionalModulusPrimes B` holds (Alford, Granville, and Pomerance 1994).
3. **Unconditional `@[megatheorem_corollary]` consequences**:
   - `Nat.exists_agp_primesMod_gt_div_three_log`: explicit
     $\pi(z; n, b) > z / (3 \varphi(n) \log z)$ lower bound for $0 < B < 5 / 12$.
   - `Nat.exists_agp_gluedQuadraticResidue_primes`: prime-puncturing and glued quadratic-residue
     lower bounds $> 2^{\omega(d)} \pi(\lfloor z \rfloor_+) / (2^{\omega(L) + 1} \varphi(M d))$
     and $> z \, 2^{\omega(d)} / (3 \cdot 2^{\omega(L)} \varphi(M d) \log z)$ for $0 < B < 5 / 12$.

## Main declarations

- `Nat.exists_sdiff_card_le_and_forall_not_dvd_mul`.
- `Nat.gluedQuadraticResidues`, `Nat.gluedQuadraticResidues_def`,
  `Nat.mem_gluedQuadraticResidues_iff`, `Nat.two_pow_card_primeFactors_dvd_totient`,
  `Nat.card_gluedQuadraticResidues`, `Nat.modEq_and_isSquare_of_mem_gluedQuadraticResidues`.
- `Nat.gluedQRPrimes`, `Nat.gluedQRPrimes_def`, `Nat.mem_gluedQRPrimes_iff`,
  `Nat.exists_two_mul_div_three_log_lt_primeCounting`,
  `Nat.exists_primesMod_gt_div_three_log_of_hasExceptionalModulusPrimes`,
  `Nat.exists_gluedQuadraticResidue_primes_of_hasExceptionalModulusPrimes`.
- `Nat.alfordGranvillePomerance_primesMod`.
- `Nat.exists_agp_primesMod_gt_div_three_log`, `Nat.exists_agp_gluedQuadraticResidue_primes`.

## References

* Carl Pomerance, *A note on Carmichael numbers in residue classes*, arXiv:2101.09906 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Finset PaperLib.Nat

namespace Nat

/-! ### 1. Prime-puncture avoidance and coprime quadratic-residue CRT gluing (standard axioms) -/

private lemma exists_mem_dvd_of_prime_dvd_finset_prod {S : Finset ℕ} {f : ℕ → ℕ} {p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ ∏ x ∈ S, f x) : ∃ x ∈ S, p ∣ f x := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [prod_empty] at hdvd; exact absurd hdvd hp.not_dvd_one
  | insert a s ha ih =>
    rw [prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpa | hps
    · exact ⟨a, mem_insert_self a s, hpa⟩
    · obtain ⟨x, hxs, hpx⟩ := ih hps; exact ⟨x, mem_insert_of_mem hxs, hpx⟩

private lemma squarefree_prod_of_forall_prime {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) :
    Squarefree (∏ q ∈ S, q) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [prod_empty]; exact squarefree_one
  | insert a s ha ih =>
    have ha_pr : a.Prime := hS a (mem_insert_self a s)
    have hs_pr : ∀ q ∈ s, q.Prime := fun q hq ↦ hS q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime a (∏ q ∈ s, q) := Nat.Coprime.prod_right fun q hq ↦
      (Nat.coprime_primes ha_pr (hs_pr q hq)).mpr fun heq ↦ ha (heq ▸ hq)
    rw [prod_insert ha]
    exact (Nat.squarefree_mul hcop).mpr ⟨ha_pr.squarefree, ih hs_pr⟩

private lemma odd_prod_of_forall_odd {S : Finset ℕ} (hS : ∀ q ∈ S, Odd q) :
    Odd (∏ q ∈ S, q) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha]
    exact (hS a (mem_insert_self a s)).mul (ih fun q hq ↦ hS q (mem_insert_of_mem hq))

private lemma coprime_iff_of_modEq {x y m : ℕ} (h : x ≡ y [MOD m]) :
    x.Coprime m ↔ y.Coprime m := by
  have heq : x % m = y % m := h
  rw [Nat.Coprime, Nat.Coprime, Nat.gcd_comm x m, Nat.gcd_comm y m, Nat.gcd_rec m x,
    Nat.gcd_rec m y, heq]

/-- Coprime-modulus prime-puncture avoidance (under standard Lean axioms): given $M \ge 1$, a
finite set $\mathcal{D}$ of integers strictly exceeding $M$, and a finite set $\mathcal{Q}_0$ of
primes not dividing $M$, removing at most $|\mathcal{D}|$ primes from $\mathcal{Q}_0$ yields a
subset $\mathcal{Q} \subseteq \mathcal{Q}_0$ whose product $L = \prod_{q \in \mathcal{Q}} q$ is
squarefree, coprime to $M$, and satisfies $m \nmid M L$ for every $m \in \mathcal{D}$. -/
theorem exists_sdiff_card_le_and_forall_not_dvd_mul {M : ℕ} (hM : 1 ≤ M) (calD calQ₀ : Finset ℕ)
    (hD : ∀ m ∈ calD, M < m) (hQ₀ : ∀ q ∈ calQ₀, q.Prime ∧ ¬ q ∣ M) :
    ∃ calQ ⊆ calQ₀, (calQ₀ \ calQ).card ≤ calD.card ∧ (∏ q ∈ calQ, q).Coprime M ∧
      Squarefree (∏ q ∈ calQ, q) ∧ ∀ m ∈ calD, ¬ m ∣ M * ∏ q ∈ calQ, q := by
  let L₀ := ∏ q ∈ calQ₀, q
  let badD := calD.filter fun m ↦ m ∣ M * L₀
  let pick : ℕ → ℕ := fun m ↦ (m / Nat.gcd m M).minFac
  let calQ := calQ₀ \ badD.image pick
  have hsub : calQ ⊆ calQ₀ := sdiff_subset
  refine ⟨calQ, hsub, ?_, ?_, squarefree_prod_of_forall_prime fun q hq ↦ (hQ₀ q (hsub hq)).1, ?_⟩
  · have hsub_rem : calQ₀ \ calQ ⊆ badD.image pick := fun q hq ↦ by
      rcases mem_sdiff.mp hq with ⟨hq0, hnot⟩
      by_contra hni
      exact hnot (mem_sdiff.mpr ⟨hq0, hni⟩)
    exact (Finset.card_le_card hsub_rem).trans
      (Finset.card_image_le.trans (Finset.card_filter_le _ _))
  · exact Nat.Coprime.prod_left fun q hq ↦
      (hQ₀ q (hsub hq)).1.coprime_iff_not_dvd.mpr (hQ₀ q (hsub hq)).2
  · intro m hm hdiv
    have hL_dvd : (∏ q ∈ calQ, q) ∣ L₀ := prod_dvd_prod_of_subset _ _ _ hsub
    have hm_bad : m ∈ badD :=
      mem_filter.mpr ⟨hm, hdiv.trans (Nat.mul_dvd_mul_left M hL_dvd)⟩
    let g := Nat.gcd m M
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right m hM
    have hgm : g * (m / g) = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m M)
    have hgM : g * (M / g) = M := Nat.mul_div_cancel' (Nat.gcd_dvd_right m M)
    have hmg_gt1 : 1 < m / g := by
      have hg_le_M : g ≤ M := Nat.le_of_dvd hM (Nat.gcd_dvd_right m M)
      have hm_gt : M < m := hD m hm
      nlinarith
    have hqm_pr : (pick m).Prime := Nat.minFac_prime (ne_of_gt hmg_gt1)
    have hqm_dvd_mg : pick m ∣ m / g := Nat.minFac_dvd (m / g)
    have hmg_dvd_L₀ : m / g ∣ L₀ := by
      have h1 : g * (m / g) ∣ g * ((M / g) * L₀) := by
        rw [hgm, ← mul_assoc, hgM]; exact (mem_filter.mp hm_bad).2
      have h2 : m / g ∣ (M / g) * L₀ := (mul_dvd_mul_iff_left hg_pos.ne').mp h1
      exact (Nat.coprime_div_gcd_div_gcd hg_pos).dvd_of_dvd_mul_left h2
    obtain ⟨q₀, hq₀_mem, hqm_q₀⟩ :=
      exists_mem_dvd_of_prime_dvd_finset_prod hqm_pr (hqm_dvd_mg.trans hmg_dvd_L₀)
    have hqm_eq : pick m = q₀ := (Nat.prime_dvd_prime_iff_eq hqm_pr (hQ₀ q₀ hq₀_mem).1).mp hqm_q₀
    have hqm_in_Q₀ : pick m ∈ calQ₀ := hqm_eq ▸ hq₀_mem
    have hqm_ndvd_M : ¬ pick m ∣ M := (hQ₀ (pick m) hqm_in_Q₀).2
    have hqm_dvd_m : pick m ∣ m :=
      hqm_dvd_mg.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left m M))
    have hqm_dvd_prod : pick m ∣ ∏ q ∈ calQ, q :=
      (hqm_pr.dvd_mul.mp (hqm_dvd_m.trans hdiv)).resolve_left hqm_ndvd_M
    obtain ⟨q₁, hq₁_mem, hqm_q₁⟩ :=
      exists_mem_dvd_of_prime_dvd_finset_prod hqm_pr hqm_dvd_prod
    have hqm_in_Q : pick m ∈ calQ :=
      ((Nat.prime_dvd_prime_iff_eq hqm_pr (hQ₀ q₁ (hsub hq₁_mem)).1).mp hqm_q₁) ▸ hq₁_mem
    exact (mem_sdiff.mp hqm_in_Q).2 (mem_image_of_mem pick hm_bad)

/-- Finite set of coprime CRT residues $c < M (d L')$ satisfying $c \equiv a \pmod M$,
$c \equiv 1 \pmod d$, and $c$ a quadratic residue modulo every prime divisor $q \mid L'$. -/
noncomputable def gluedQuadraticResidues (M d L' a : ℕ) : Finset ℕ :=
  @Finset.filter ℕ
    (fun c ↦ c.Coprime (M * (d * L')) ∧ c ≡ a [MOD M] ∧ c ≡ 1 [MOD d] ∧
      ∀ q ∈ L'.primeFactors, IsSquare (c : ZMod q))
    (Classical.decPred _) (Finset.range (M * (d * L')))

/-- Definitional equation for `Nat.gluedQuadraticResidues`. -/
theorem gluedQuadraticResidues_def (M d L' a : ℕ) :
    gluedQuadraticResidues M d L' a =
      @Finset.filter ℕ
        (fun c ↦ c.Coprime (M * (d * L')) ∧ c ≡ a [MOD M] ∧ c ≡ 1 [MOD d] ∧
          ∀ q ∈ L'.primeFactors, IsSquare (c : ZMod q))
        (Classical.decPred _) (Finset.range (M * (d * L'))) := by rfl

/-- Membership characterization of `Nat.gluedQuadraticResidues`. -/
@[simp, grind =]
theorem mem_gluedQuadraticResidues_iff {M d L' a c : ℕ} :
    c ∈ gluedQuadraticResidues M d L' a ↔
      c < M * (d * L') ∧ c.Coprime (M * (d * L')) ∧ c ≡ a [MOD M] ∧ c ≡ 1 [MOD d] ∧
        ∀ q ∈ L'.primeFactors, IsSquare (c : ZMod q) := by
  rw [gluedQuadraticResidues_def, @Finset.mem_filter _ _ (Classical.decPred _), mem_range]

private lemma totient_eq_prod_primeFactors_sub_one_of_squarefree {n : ℕ} (hsq : Squarefree n) :
    n.totient = ∏ q ∈ n.primeFactors, (q - 1) := by
  have hprod : ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime) →
      (∏ q ∈ S, q).totient = ∏ q ∈ S, (q - 1) := by
    intro S hS; classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have ha_pr : a.Prime := hS a (mem_insert_self a s)
      have hs_pr : ∀ q ∈ s, q.Prime := fun q hq ↦ hS q (mem_insert_of_mem hq)
      have hcop : Nat.Coprime a (∏ q ∈ s, q) := Nat.Coprime.prod_right fun q hq ↦
        (Nat.coprime_primes ha_pr (hs_pr q hq)).mpr fun heq ↦ ha (heq ▸ hq)
      rw [prod_insert ha, prod_insert ha, Nat.totient_mul hcop, Nat.totient_prime ha_pr, ih hs_pr]
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
  exact hprod n.primeFactors fun q hq ↦ Nat.prime_of_mem_primeFactors hq

/-- For every odd squarefree integer $L'$, $2^{\omega(L')} \mid \varphi(L')$. -/
theorem two_pow_card_primeFactors_dvd_totient {L' : ℕ} (hsq : Squarefree L') (hodd : Odd L') :
    2 ^ L'.primeFactors.card ∣ L'.totient := by
  rw [totient_eq_prod_primeFactors_sub_one_of_squarefree hsq,
    show 2 ^ L'.primeFactors.card = ∏ _q ∈ L'.primeFactors, 2 by simp]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun q hq ↦ ?_
  have hq_odd : Odd q := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq)
  rcases hq_odd with ⟨k, rfl⟩
  exact ⟨k, by omega⟩

private lemma two_mul_card_nonzero_squares_zmod_prime {q : ℕ} (hq : q.Prime) (hq_odd : Odd q) :
    2 * (@Finset.filter ℕ (fun r ↦ IsSquare (r : ZMod q))
      (Classical.decPred _) (Icc 1 (q - 1))).card = q - 1 := by
  have hq3 : 3 ≤ q := by
    rcases eq_or_lt_of_le hq.two_le with rfl | hgt
    · exact absurd hq_odd (by decide)
    · omega
  let _ : NeZero q := ⟨hq.ne_zero⟩
  let U := Icc 1 (q - 1)
  let sqMod : ℕ → ℕ := fun x ↦ (x * x) % q
  let Q := @Finset.filter ℕ (fun r ↦ IsSquare (r : ZMod q)) (Classical.decPred _) U
  have hQ_eq : Q = U.image sqMod := by
    ext r
    rw [@Finset.mem_filter _ _ (Classical.decPred _), mem_image, mem_Icc]
    refine ⟨fun ⟨⟨hr1, hrq⟩, ⟨y, hy⟩⟩ ↦ ?_, fun ⟨x, hxU, hxr⟩ ↦ ?_⟩
    · have hy0 : y.val ≠ 0 := by
        intro h0
        have hr0 : (r : ZMod q) = 0 := by
          rw [hy, ← ZMod.natCast_zmod_val y, h0, Nat.cast_zero, mul_zero]
        have hqd : q ∣ r := (ZMod.natCast_eq_zero_iff r q).mp hr0
        have := Nat.le_of_dvd (by omega) hqd
        omega
      refine ⟨y.val, mem_Icc.mpr ⟨by omega, by have := y.val_lt; omega⟩, ?_⟩
      have heqZ : ((y.val * y.val : ℕ) : ZMod q) = (r : ZMod q) := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← hy]
      have hmod : y.val * y.val ≡ r [MOD q] := (ZMod.natCast_eq_natCast_iff _ _ q).mp heqZ
      dsimp [sqMod]
      rw [hmod, Nat.mod_eq_of_lt (by omega)]
    · subst hxr
      have hx1 : 1 ≤ x ∧ x ≤ q - 1 := mem_Icc.mp hxU
      have hlt : sqMod x < q := Nat.mod_lt _ hq.pos
      have hne0 : sqMod x ≠ 0 := by
        intro h0
        rcases hq.dvd_mul.mp (Nat.dvd_of_mod_eq_zero h0) with hqx | hqx <;>
          { have := Nat.le_of_dvd (by omega) hqx; omega }
      refine ⟨⟨by omega, by omega⟩, ⟨(x : ZMod q), ?_⟩⟩
      dsimp [sqMod]
      rw [ZMod.natCast_mod, Nat.cast_mul]
  have hfib : ∀ r ∈ U.image sqMod, (U.filter fun z ↦ sqMod z = r).card = 2 := by
    intro r hr
    obtain ⟨x, hxU, rfl⟩ := mem_image.mp hr
    have hx_bd : 1 ≤ x ∧ x ≤ q - 1 := mem_Icc.mp hxU
    have hx_ne : x ≠ q - x := by
      intro heq
      rcases hq_odd with ⟨k, hk⟩; omega
    have hset : U.filter (fun z ↦ sqMod z = sqMod x) = {x, q - x} := by
      ext z
      simp only [mem_filter, mem_insert, mem_singleton]
      refine ⟨fun ⟨hzU, hsq⟩ ↦ ?_, fun hzx ↦ ?_⟩
      · have hz_bd : 1 ≤ z ∧ z ≤ q - 1 := mem_Icc.mp hzU
        have hmod : z * z ≡ x * x [MOD q] := hsq
        have hdvdZ : (q : ℤ) ∣ ((z : ℤ) - x) * ((z : ℤ) + x) := by
          have hZ := (Int.natCast_modEq_iff.mpr hmod).symm.dvd
          convert hZ using 1; push_cast; ring
        have hqZ : _root_.Prime (q : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hq)
        rcases hqZ.dvd_or_dvd hdvdZ with hsub | hadd
        · obtain ⟨c, hc⟩ := hsub
          have hc0 : c = 0 := by
            by_contra hne
            have : (1 : ℤ) ≤ |c| := Int.one_le_abs hne
            have hlt : |(z : ℤ) - x| < q := by rw [abs_lt]; omega
            have hge : (q : ℤ) ≤ |(z : ℤ) - x| := by
              rw [hc, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < q)]; nlinarith
            omega
          rw [hc0, mul_zero] at hc; left; omega
        · obtain ⟨c, hc⟩ := hadd
          have hc1 : c = 1 := by
            have hlo : (0 : ℤ) < (z : ℤ) + x := by omega
            have hhi : (z : ℤ) + x < 2 * q := by omega
            nlinarith
          rw [hc1, mul_one] at hc; right; omega
      · rcases hzx with rfl | rfl
        · exact ⟨hxU, rfl⟩
        · refine ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
          dsimp [sqMod]
          apply (Int.natCast_modEq_iff (a := (q - x) * (q - x)) (b := x * x) (n := q)).mp
          rw [Int.modEq_iff_dvd]
          refine ⟨(2 : ℤ) * x - q, ?_⟩
          have hqx : x ≤ q := by omega
          push_cast [hqx]; ring
    rw [hset, card_pair hx_ne]
  have hcardU : U.card = q - 1 := by simp [U]
  have hsum := Finset.card_eq_sum_card_image sqMod U
  rw [hcardU, Finset.sum_congr rfl hfib, sum_const, smul_eq_mul, mul_comm] at hsum
  change 2 * Q.card = q - 1
  rw [hQ_eq]; exact hsum.symm

private lemma primeFactors_mul_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : a.Coprime b) :
    (a * b).primeFactors = a.primeFactors ∪ b.primeFactors ∧
      Disjoint a.primeFactors b.primeFactors := by
  refine ⟨?_, disjoint_left.mpr fun p hpa hpb ↦ (Nat.prime_of_mem_primeFactors hpa).not_dvd_one
    (hcop ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa) (Nat.dvd_of_mem_primeFactors hpb))⟩
  ext p
  simp only [mem_union, Nat.mem_primeFactors]
  exact ⟨fun ⟨hp, h, _⟩ ↦ (hp.dvd_mul.mp h).imp (⟨hp, ·, ha⟩) (⟨hp, ·, hb⟩),
    fun h ↦ h.elim (fun ⟨hp, hd, _⟩ ↦ ⟨hp, dvd_mul_of_dvd_left hd b, mul_ne_zero ha hb⟩)
      (fun ⟨hp, hd, _⟩ ↦ ⟨hp, dvd_mul_of_dvd_right hd a, mul_ne_zero ha hb⟩)⟩

private lemma two_pow_mul_card_glued_aux (M d : ℕ) (hM : 1 ≤ M) (hd : 1 ≤ d)
    (hdM : d.Coprime M) {a : ℕ} (ha : a.Coprime M) :
    ∀ k L' : ℕ, L'.primeFactors.card = k → Squarefree L' → Odd L' → L'.Coprime (M * d) →
      2 ^ L'.primeFactors.card * (gluedQuadraticResidues M d L' a).card = L'.totient := by
  intro k
  induction k with
  | zero =>
    intro L' hk0 hsqL' hoddL' _
    have hL'1 : L' = 1 := by
      have hemp : L'.primeFactors = ∅ := Finset.card_eq_zero.mp hk0
      simpa [hemp] using (Nat.prod_primeFactors_of_squarefree hsqL').symm
    subst hL'1
    simp only [Nat.primeFactors_one, card_empty, pow_zero, one_mul, Nat.totient_one]
    let c₀ := (Nat.chineseRemainder hdM.symm a 1).val % (M * d)
    have hMd_pos : 0 < M * d := Nat.mul_pos hM hd
    have hc₀_lt : c₀ < M * d := Nat.mod_lt _ hMd_pos
    have hc₀_M : c₀ ≡ a [MOD M] :=
      (Nat.mod_modEq _ (M * d)).of_dvd (dvd_mul_right M d) |>.trans
        (Nat.chineseRemainder hdM.symm a 1).property.1
    have hc₀_d : c₀ ≡ 1 [MOD d] :=
      (Nat.mod_modEq _ (M * d)).of_dvd (dvd_mul_left d M) |>.trans
        (Nat.chineseRemainder hdM.symm a 1).property.2
    have hc₀_cop : c₀.Coprime (M * d) := Nat.Coprime.mul_right
      ((coprime_iff_of_modEq hc₀_M).mpr ha)
      ((coprime_iff_of_modEq hc₀_d).mpr (Nat.coprime_one_left d))
    have hset : gluedQuadraticResidues M d 1 a = {c₀} := by
      ext c
      rw [mem_gluedQuadraticResidues_iff, mem_singleton]
      simp only [mul_one, Nat.primeFactors_one, notMem_empty, IsEmpty.forall_iff, implies_true,
        and_true]
      refine ⟨fun ⟨hlt, _, hcM, hcd⟩ ↦ ?_, fun h ↦ h ▸ ⟨hc₀_lt, hc₀_cop, hc₀_M, hc₀_d⟩⟩
      have hmod : c ≡ c₀ [MOD M * d] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hdM.symm).mp ⟨hcM.trans hc₀_M.symm, hcd.trans hc₀_d.symm⟩
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hc₀_lt] at hmod
    rw [hset, card_singleton]
  | succ k ih =>
    intro L' hk hsqL' hoddL' hcopL'
    have hL'1 : 1 < L' := by
      by_contra hle1
      rcases (by omega : L' = 0 ∨ L' = 1) with rfl | rfl
      · exact absurd hoddL' (by decide)
      · simp at hk
    let q := L'.minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hq_dvd : q ∣ L' := Nat.minFac_dvd L'
    let L₁ := L' / q
    have hL'_eq : L₁ * q = L' := Nat.div_mul_cancel hq_dvd
    have hsq_pair : L₁.Coprime q ∧ Squarefree L₁ := by
      rw [← hL'_eq] at hsqL'
      have := Nat.squarefree_mul_iff.mp hsqL'
      exact ⟨this.1, this.2.1⟩
    have hodd_q : Odd q := hoddL'.of_dvd_nat hq_dvd
    have hodd_L₁ : Odd L₁ := hoddL'.of_dvd_nat ⟨q, hL'_eq.symm⟩
    have hL₁_pos : 0 < L₁ := by rcases hodd_L₁ with ⟨m, hm⟩; omega
    have hcop_split : L₁.Coprime (M * d) ∧ q.Coprime (M * d) :=
      Nat.coprime_mul_iff_left.mp (hL'_eq ▸ hcopL')
    have hpf_union := primeFactors_mul_coprime hL₁_pos.ne' hq.ne_zero hsq_pair.1
    rw [hL'_eq, Nat.Prime.primeFactors hq] at hpf_union
    have hk_L₁ : L₁.primeFactors.card = k := by
      have hcard := congr_arg Finset.card hpf_union.1
      rw [card_union_of_disjoint hpf_union.2, card_singleton, hk] at hcard; omega
    let W₁ := M * (d * L₁)
    have hW₁_pos : 0 < W₁ := Nat.mul_pos hM (Nat.mul_pos hd hL₁_pos)
    have hW_eq : M * (d * L') = W₁ * q := by dsimp [W₁]; rw [← hL'_eq]; ring
    have hW₁_cop_q : W₁.Coprime q := by
      have h1 : (M * d).Coprime q := hcop_split.2.symm
      simpa [W₁, mul_assoc] using h1.mul_left hsq_pair.1
    let Q := @Finset.filter ℕ (fun r ↦ IsSquare (r : ZMod q)) (Classical.decPred _) (Icc 1 (q - 1))
    let S₁ := gluedQuadraticResidues M d L₁ a
    let S := gluedQuadraticResidues M d L' a
    have hbij : S.card = (S₁ ×ˢ Q).card := by
      refine Finset.card_bij (fun c _ ↦ (c % W₁, c % q)) (fun c hc ↦ ?_) (fun c₁ hc₁ c₂ hc₂ h ↦ ?_)
        (fun p hp ↦ ?_)
      · rcases mem_gluedQuadraticResidues_iff.mp hc with ⟨hlt, hcopc, hcM, hcd, hsq_pf⟩
        rw [hW_eq] at hlt hcopc
        rcases Nat.coprime_mul_iff_right.mp hcopc with ⟨hcopW₁, hcopq⟩
        rw [mem_product, mem_gluedQuadraticResidues_iff,
          @Finset.mem_filter _ _ (Classical.decPred _), mem_Icc]
        have hcW₁_mod : c % W₁ ≡ c [MOD W₁] := Nat.mod_modEq c W₁
        have hM_dvd_W₁ : M ∣ W₁ := dvd_mul_right M (d * L₁)
        have hd_dvd_W₁ : d ∣ W₁ := dvd_mul_of_dvd_right (dvd_mul_right d L₁) M
        have hcq_ne0 : c % q ≠ 0 := fun h0 ↦
          hq.not_dvd_one (hcopq ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (dvd_refl q))
        refine ⟨⟨Nat.mod_lt c hW₁_pos, ?_,
          (hcW₁_mod.of_dvd hM_dvd_W₁).trans hcM, (hcW₁_mod.of_dvd hd_dvd_W₁).trans hcd, ?_⟩,
          ⟨⟨by omega, by have := Nat.mod_lt c hq.pos; omega⟩, ?_⟩⟩
        · exact (coprime_iff_of_modEq hcW₁_mod).mpr hcopW₁
        · intro r hr
          have hr_dvd_W₁ : r ∣ W₁ :=
            dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hr) d) M
          have hrmod : c % W₁ ≡ c [MOD r] := hcW₁_mod.of_dvd hr_dvd_W₁
          have hr_in_L' : r ∈ L'.primeFactors := by
            rw [hpf_union.1]; exact mem_union_left _ hr
          have hZ : ((c % W₁ : ℕ) : ZMod r) = (c : ZMod r) :=
            (ZMod.natCast_eq_natCast_iff _ _ r).mpr hrmod
          rw [hZ]; exact hsq_pf r hr_in_L'
        · rw [ZMod.natCast_mod]
          exact hsq_pf q (by rw [hpf_union.1]; exact mem_union_right _ (mem_singleton_self q))
      · rcases Prod.mk.inj h with ⟨h1, h2⟩
        have hlt₁ : c₁ < W₁ * q := hW_eq ▸ (mem_gluedQuadraticResidues_iff.mp hc₁).1
        have hlt₂ : c₂ < W₁ * q := hW_eq ▸ (mem_gluedQuadraticResidues_iff.mp hc₂).1
        have hmod : c₁ ≡ c₂ [MOD W₁ * q] :=
          (Nat.modEq_and_modEq_iff_modEq_mul hW₁_cop_q).mp ⟨h1, h2⟩
        rwa [Nat.ModEq, Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hmod
      · rcases mem_product.mp hp with ⟨hp₁, hp₂⟩
        rcases mem_gluedQuadraticResidues_iff.mp hp₁ with ⟨hlt₁, hcop₁, hmM₁, hmd₁, hsq₁⟩
        rw [@Finset.mem_filter _ _ (Classical.decPred _), mem_Icc] at hp₂
        rcases hp₂ with ⟨⟨hr1, hrq⟩, hsqr⟩
        let x := (Nat.chineseRemainder hW₁_cop_q p.1 p.2).val % (W₁ * q)
        have hx_lt : x < W₁ * q := Nat.mod_lt _ (Nat.mul_pos hW₁_pos hq.pos)
        have hx_W₁ : x % W₁ = p.1 := by
          have hm : x ≡ p.1 [MOD W₁] :=
            (Nat.mod_modEq _ (W₁ * q)).of_dvd (dvd_mul_right W₁ q) |>.trans
              (Nat.chineseRemainder hW₁_cop_q p.1 p.2).property.1
          rw [Nat.ModEq, Nat.mod_eq_of_lt hlt₁] at hm; exact hm
        have hx_q : x % q = p.2 := by
          have hm : x ≡ p.2 [MOD q] :=
            (Nat.mod_modEq _ (W₁ * q)).of_dvd (dvd_mul_left q W₁) |>.trans
              (Nat.chineseRemainder hW₁_cop_q p.1 p.2).property.2
          rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : p.2 < q)] at hm; exact hm
        have hx_mod_W₁ : x ≡ p.1 [MOD W₁] := by
          have h1 : x ≡ x % W₁ [MOD W₁] := (Nat.mod_modEq x W₁).symm
          rwa [hx_W₁] at h1
        refine ⟨x, mem_gluedQuadraticResidues_iff.mpr ⟨hW_eq.symm ▸ hx_lt, ?_, ?_, ?_, ?_⟩,
          Prod.ext hx_W₁ hx_q⟩
        · rw [hW_eq]
          refine Nat.Coprime.mul_right ((coprime_iff_of_modEq hx_mod_W₁).mpr hcop₁) ?_
          refine (hq.coprime_iff_not_dvd.mpr fun hqx ↦ ?_).symm
          have : x % q = 0 := Nat.mod_eq_zero_of_dvd hqx
          omega
        · exact (hx_mod_W₁.of_dvd (dvd_mul_right M (d * L₁))).trans hmM₁
        · exact (hx_mod_W₁.of_dvd (dvd_mul_of_dvd_right (dvd_mul_right d L₁) M)).trans hmd₁
        · intro r hr
          rw [hpf_union.1, mem_union, mem_singleton] at hr
          rcases hr with hrL₁ | rfl
          · have hr_W₁ : r ∣ W₁ :=
              dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hrL₁) d) M
            rw [(ZMod.natCast_eq_natCast_iff _ _ r).mpr (hx_mod_W₁.of_dvd hr_W₁)]
            exact hsq₁ r hrL₁
          · rw [← ZMod.natCast_mod, hx_q]; exact hsqr
    have hih := ih L₁ hk_L₁ hsq_pair.2 hodd_L₁ hcop_split.1
    have hQ := two_mul_card_nonzero_squares_zmod_prime hq hodd_q
    rw [hk, pow_succ, show S.card = S₁.card * Q.card by rw [hbij, card_product], ← hL'_eq,
      Nat.totient_mul hsq_pair.1, Nat.totient_prime hq, ← hk_L₁]
    calc 2 ^ L₁.primeFactors.card * 2 * (S₁.card * Q.card)
        = (2 ^ L₁.primeFactors.card * S₁.card) * (2 * Q.card) := by ring
      _ = L₁.totient * (q - 1) := by rw [hih, hQ]

/-- Exact cardinality of `Nat.gluedQuadraticResidues`: for $M \ge 1$, $d L'$ odd, squarefree, and
coprime to $M$, and $\gcd(a, M) = 1$, there are $\varphi(L') / 2^{\omega(L')}$ glued quadratic
residue classes modulo $M (d L')$ (with $2^{\omega(L')} \mid \varphi(L')$). -/
theorem card_gluedQuadraticResidues {M d L' a : ℕ} (hM : 1 ≤ M) (hsq : Squarefree (d * L'))
    (hodd : Odd (d * L')) (hcopM : (d * L').Coprime M) (ha : a.Coprime M) :
    (gluedQuadraticResidues M d L' a).card = L'.totient / 2 ^ L'.primeFactors.card ∧
      2 ^ L'.primeFactors.card ∣ L'.totient := by
  have hd_odd : Odd d := hodd.of_dvd_nat (dvd_mul_right d L')
  have hL'_odd : Odd L' := hodd.of_dvd_nat (dvd_mul_left L' d)
  have hd1 : 1 ≤ d := by rcases hd_odd with ⟨k, rfl⟩; omega
  rcases Nat.squarefree_mul_iff.mp hsq with ⟨hdL', _, hsqL'⟩
  rcases Nat.coprime_mul_iff_left.mp hcopM with ⟨hdM, hL'M⟩
  have hmul := two_pow_mul_card_glued_aux M d hM hd1 hdM ha L'.primeFactors.card L' rfl hsqL'
    hL'_odd (Nat.Coprime.mul_right hL'M hdL'.symm)
  exact ⟨(Nat.div_eq_of_eq_mul_right (by positivity) hmul.symm).symm,
    ⟨(gluedQuadraticResidues M d L' a).card, hmul.symm⟩⟩

/-- Residue and quadratic-character transfer from `Nat.gluedQuadraticResidues`: if
$c \in \mathrm{gluedQuadraticResidues}(M, d, L', a)$ and $p \equiv c \pmod{M (d L')}$, then
$p \equiv a \pmod M$, $p \equiv 1 \pmod d$, $\gcd(p, L') = 1$, and $p$ is a square in
$\mathbb{Z}/q\mathbb{Z}$ for every prime $q \mid d L'$. -/
theorem modEq_and_isSquare_of_mem_gluedQuadraticResidues {M d L' a c p : ℕ}
    (hc : c ∈ gluedQuadraticResidues M d L' a)
    (hp : (p : ℤ) ≡ (c : ℤ) [ZMOD ((M * (d * L') : ℕ) : ℤ)]) :
    p ≡ a [MOD M] ∧ p ≡ 1 [MOD d] ∧ p.Coprime L' ∧
      ∀ q ∈ (d * L').primeFactors, IsSquare (p : ZMod q) := by
  rcases mem_gluedQuadraticResidues_iff.mp hc with ⟨_, hcop, hcM, hcd, hsq⟩
  have hp_mod : p ≡ c [MOD M * (d * L')] := Int.natCast_modEq_iff.mp hp
  have hpM : p ≡ a [MOD M] := (hp_mod.of_dvd (dvd_mul_right M (d * L'))).trans hcM
  have hpd : p ≡ 1 [MOD d] :=
    (hp_mod.of_dvd (dvd_mul_of_dvd_right (dvd_mul_right d L') M)).trans hcd
  have hcL' : c.Coprime L' :=
    (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_right.mp hcop).2).2
  have hpL' : p.Coprime L' :=
    (coprime_iff_of_modEq (hp_mod.of_dvd (dvd_mul_of_dvd_right (dvd_mul_left L' d) M))).mpr hcL'
  refine ⟨hpM, hpd, hpL', fun q hq ↦ ?_⟩
  rcases Nat.mem_primeFactors.mp hq with ⟨hq_pr, hq_dvd, hne0⟩
  rcases hq_pr.dvd_mul.mp hq_dvd with hqd | hqL'
  · have hp1q : p ≡ 1 [MOD q] := hpd.of_dvd hqd
    rw [(ZMod.natCast_eq_natCast_iff p 1 q).mpr hp1q]
    exact ⟨1, by simp⟩
  · have hL'0 : L' ≠ 0 := right_ne_zero_of_mul hne0
    have hpcq : p ≡ c [MOD q] :=
      hp_mod.of_dvd (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hqL' d) M)
    rw [(ZMod.natCast_eq_natCast_iff p c q).mpr hpcq]
    exact hsq q (Nat.mem_primeFactors.mpr ⟨hq_pr, hqL', hL'0⟩)

/-- Finite set of primes $p \le \lfloor z \rfloor_+$ satisfying $p \equiv a \pmod M$,
$p \equiv 1 \pmod d$, $\gcd(p, L / d) = 1$, and $p$ a quadratic residue modulo every prime
divisor of $L$. -/
noncomputable def gluedQRPrimes (M d L a : ℕ) (z : ℝ) : Finset ℕ :=
  @Finset.filter ℕ
    (fun p ↦ p ≡ a [MOD M] ∧ p ≡ 1 [MOD d] ∧ p.Coprime (L / d) ∧
      ∀ q ∈ L.primeFactors, IsSquare (p : ZMod q))
    (Classical.decPred _) (Nat.primesLE ⌊z⌋₊)

/-- Definitional equation for `Nat.gluedQRPrimes`. -/
theorem gluedQRPrimes_def (M d L a : ℕ) (z : ℝ) :
    gluedQRPrimes M d L a z =
      @Finset.filter ℕ
        (fun p ↦ p ≡ a [MOD M] ∧ p ≡ 1 [MOD d] ∧ p.Coprime (L / d) ∧
          ∀ q ∈ L.primeFactors, IsSquare (p : ZMod q))
        (Classical.decPred _) (Nat.primesLE ⌊z⌋₊) := by rfl

/-- Real-threshold membership characterization of `Nat.gluedQRPrimes`. -/
@[simp, grind =]
theorem mem_gluedQRPrimes_iff {M d L a : ℕ} {z : ℝ} {p : ℕ} :
    p ∈ gluedQRPrimes M d L a z ↔
      p.Prime ∧ (p : ℝ) ≤ z ∧ p ≡ a [MOD M] ∧ p ≡ 1 [MOD d] ∧ p.Coprime (L / d) ∧
        ∀ q ∈ L.primeFactors, IsSquare (p : ZMod q) := by
  rw [gluedQRPrimes_def, @Finset.mem_filter _ _ (Classical.decPred _), Nat.mem_primesLE]
  refine ⟨fun ⟨⟨hle, hp⟩, hrest⟩ ↦ ⟨hp, ?_, hrest⟩, fun ⟨hp, hle, hrest⟩ ↦ ⟨⟨?_, hp⟩, hrest⟩⟩
  · by_cases hz : 0 ≤ z
    · exact (Nat.le_floor_iff hz).mp hle
    · rw [Nat.floor_of_nonpos (not_le.mp hz).le] at hle
      exact absurd hle (by have := hp.two_le; omega)
  · exact Nat.le_floor hle

/-- Unconditional lower bound $\pi(\lfloor z \rfloor_+) > 2 z / (3 \log z)$ for all sufficiently
large $z$ via `Chebyshev.exists_siegel_walfisz_thetaIntMod`. -/
theorem exists_two_mul_div_three_log_lt_primeCounting :
    ∃ Z₀ : ℝ, Real.exp 2 ≤ Z₀ ∧
      ∀ z : ℝ, Z₀ ≤ z → 2 * z / (3 * Real.log z) < (Nat.primeCounting ⌊z⌋₊ : ℝ) := by
  obtain ⟨C₀, hC₀, hSW₀⟩ := Chebyshev.exists_siegel_walfisz_thetaIntMod 1 1 zero_lt_one
  let U : ℝ := max 3 (4 * C₀)
  refine ⟨Real.exp U, Real.exp_le_exp.mpr ((by norm_num : (2 : ℝ) ≤ 3).trans (le_max_left _ _)),
    fun z hz ↦ ?_⟩
  have hU3 : 3 ≤ U := le_max_left _ _
  have hUC₀ : 4 * C₀ ≤ U := le_max_right _ _
  have hz_pos : 0 < z := lt_of_lt_of_le (Real.exp_pos U) hz
  have hz3 : 3 ≤ z := ((by linarith [Real.add_one_le_exp U] : (3 : ℝ) ≤ Real.exp U)).trans hz
  have hlogz_ge : U ≤ Real.log z := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos U) hz
  have hlogz_pos : 0 < Real.log z := by linarith
  have hsw := hSW₀ z hz3 1 le_rfl
    (by rw [Real.rpow_one, Nat.cast_one]; linarith) 0 (isCoprime_zero_left.mpr isUnit_one)
  rw [Nat.totient_one, Nat.cast_one, div_one, Real.rpow_one] at hsw
  have hθ_lo : (3 / 4 : ℝ) * z ≤ Chebyshev.thetaIntMod z 1 0 := by
    have herr : C₀ * z / Real.log z ≤ (1 / 4 : ℝ) * z := by
      rw [div_le_iff₀ hlogz_pos]; nlinarith
    linarith [(abs_le.mp hsw).1]
  have hθ_up : Chebyshev.thetaIntMod z 1 0 ≤ (Nat.primeCounting ⌊z⌋₊ : ℝ) * Real.log z := by
    rw [Chebyshev.thetaIntMod_def, ← Nat.primesLE_card_eq_primeCounting]
    have hset : (Ioc 0 ⌊z⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ 0 [ZMOD ((1 : ℕ) : ℤ)]) =
        Nat.primesLE ⌊z⌋₊ := by
      ext p; rw [mem_filter, mem_Ioc, Nat.mem_primesLE]
      exact ⟨fun ⟨⟨_, hle⟩, hp, _⟩ ↦ ⟨hle, hp⟩,
        fun ⟨hle, hp⟩ ↦ ⟨⟨hp.pos, hle⟩, hp, Int.modEq_one⟩⟩
    rw [hset]
    calc (∑ p ∈ Nat.primesLE ⌊z⌋₊, Real.log (p : ℝ))
        ≤ ∑ _p ∈ Nat.primesLE ⌊z⌋₊, Real.log z := Finset.sum_le_sum fun p hp ↦
          Real.log_le_log (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos)
            ((by exact_mod_cast (Nat.mem_primesLE.mp hp).1 : (p : ℝ) ≤ ⌊z⌋₊).trans
              (Nat.floor_le hz_pos.le))
      _ = ((Nat.primesLE ⌊z⌋₊).card : ℝ) * Real.log z := by simp
  have hpi_ge : 3 * z / (4 * Real.log z) ≤ (Nat.primeCounting ⌊z⌋₊ : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have := hθ_lo.trans hθ_up
    linarith
  have hlt : 2 * z / (3 * Real.log z) < 3 * z / (4 * Real.log z) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have : 0 < z * Real.log z := mul_pos hz_pos hlogz_pos
    nlinarith
  exact hlt.trans_le hpi_ge

/-- Conditional explicit logarithmic lower bound under `Nat.HasExceptionalModulusPrimes B`
($B < 1$, standard Lean axioms): $\pi(z; n, b) > \pi(\lfloor z \rfloor_+) / (2 \varphi(n))$
and $\pi(z; n, b) > z / (3 \varphi(n) \log z)$. -/
theorem exists_primesMod_gt_div_three_log_of_hasExceptionalModulusPrimes {B : ℝ} (hB1 : B < 1)
    (hAGP : HasExceptionalModulusPrimes B) :
    ∃ D : ℕ, ∃ x₁ : ℝ, Real.exp 2 ≤ x₁ ∧ ∀ x : ℝ, x₁ ≤ x →
      ∃ calD : Finset ℕ, calD.card ≤ D ∧ (∀ d ∈ calD, Real.log x < (d : ℝ)) ∧
        ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ B → (∀ d ∈ calD, ¬ d ∣ n) →
          ∀ b : ℤ, Int.gcd b n = 1 → ∀ z : ℝ, (n : ℝ) * x ^ (1 - B) ≤ z →
            (Nat.primeCounting ⌊z⌋₊ : ℝ) / (2 * (n.totient : ℝ)) <
              ((Nat.primesMod n b z).card : ℝ) ∧
            z / (3 * (n.totient : ℝ) * Real.log z) < ((Nat.primesMod n b z).card : ℝ) := by
  rcases hasExceptionalModulusPrimes_iff.mp hAGP with ⟨D, x₀, hx₀, hmain⟩
  obtain ⟨Z₀, hZ₀, hpi⟩ := exists_two_mul_div_three_log_lt_primeCounting
  have hc : 0 < 1 - B := sub_pos.mpr hB1
  let x₁ : ℝ := max x₀ (Real.exp (Real.log Z₀ / (1 - B)))
  refine ⟨D, x₁, hx₀.trans (le_max_left _ _), fun x hx ↦ ?_⟩
  obtain ⟨calD, hcard, hdlog, hmod⟩ := hmain x ((le_max_left _ _).trans hx)
  refine ⟨calD, hcard, hdlog, fun n hn1 hnB hnd b hgcd z hz ↦ ?_⟩
  have h1 := hmod n hn1 hnB hnd b hgcd z hz
  refine ⟨h1, ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) ((hx₀.trans (le_max_left _ _)).trans hx)
  have hZ₀_pos : 0 < Z₀ := lt_of_lt_of_le (Real.exp_pos 2) hZ₀
  have hlogx : Real.log Z₀ / (1 - B) ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hx)
    rwa [Real.log_exp] at this
  have hZ₀_le_xpow : Z₀ ≤ x ^ (1 - B) := by
    rw [← Real.exp_log hZ₀_pos, Real.rpow_def_of_pos hx_pos]
    exact Real.exp_le_exp.mpr ((div_le_iff₀ hc).mp hlogx)
  have hZ₀_le_z : Z₀ ≤ z :=
    (hZ₀_le_xpow.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hn1))).trans hz
  have htp : (0 : ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr hn1
  have hlogz_pos : 0 < Real.log z :=
    Real.log_pos (lt_of_lt_of_le (by linarith [Real.add_one_le_exp (2 : ℝ)])
      (hZ₀.trans hZ₀_le_z))
  have hdiv : (2 * z / (3 * Real.log z)) / (2 * (n.totient : ℝ)) <
      (Nat.primeCounting ⌊z⌋₊ : ℝ) / (2 * (n.totient : ℝ)) :=
    div_lt_div_of_pos_right (hpi z hZ₀_le_z) (by positivity)
  have hrew : z / (3 * (n.totient : ℝ) * Real.log z) =
      (2 * z / (3 * Real.log z)) / (2 * (n.totient : ℝ)) := by
    field_simp [htp.ne', hlogz_pos.ne']
  exact (hrew.trans_lt hdiv).trans h1

/-- Conditional prime-puncture and glued quadratic-residue prime lower bound under
`Nat.HasExceptionalModulusPrimes B` ($B < 1$, standard Lean axioms). -/
theorem exists_gluedQuadraticResidue_primes_of_hasExceptionalModulusPrimes {B : ℝ}
    (hB1 : B < 1) (hAGP : HasExceptionalModulusPrimes B) :
    ∃ D : ℕ, ∃ x₁ : ℝ, Real.exp 2 ≤ x₁ ∧ ∀ x : ℝ, x₁ ≤ x →
      ∀ M : ℕ, 1 ≤ M → (M : ℝ) ≤ Real.log x →
        ∀ calQ₀ : Finset ℕ, (∀ q ∈ calQ₀, q.Prime ∧ Odd q ∧ ¬ q ∣ M) →
          ((M * ∏ q ∈ calQ₀, q : ℕ) : ℝ) ≤ x ^ B →
            ∃ calQ ⊆ calQ₀, (calQ₀ \ calQ).card ≤ D ∧
              let L := ∏ q ∈ calQ, q
              Squarefree L ∧ Odd L ∧ L.Coprime M ∧ ((M * L : ℕ) : ℝ) ≤ x ^ B ∧
                ∀ a : ℕ, a.Coprime M → ∀ d : ℕ, d ∣ L →
                  ∀ z : ℝ, ((M * L : ℕ) : ℝ) * x ^ (1 - B) ≤ z →
                    (2 : ℝ) ^ d.primeFactors.card * (Nat.primeCounting ⌊z⌋₊ : ℝ) /
                      ((2 : ℝ) ^ (L.primeFactors.card + 1) * ((M * d).totient : ℝ)) <
                        ((gluedQRPrimes M d L a z).card : ℝ) ∧
                    z * (2 : ℝ) ^ d.primeFactors.card /
                      (3 * (2 : ℝ) ^ L.primeFactors.card * ((M * d).totient : ℝ) * Real.log z) <
                        ((gluedQRPrimes M d L a z).card : ℝ) := by
  obtain ⟨D, x₁, hx₁, hlog_bd⟩ :=
    exists_primesMod_gt_div_three_log_of_hasExceptionalModulusPrimes hB1 hAGP
  refine ⟨D, x₁, hx₁, fun x hx M hM hMlog calQ₀ hQ₀ hML₀ ↦ ?_⟩
  obtain ⟨calD, hDcard, hDlog, hmod⟩ := hlog_bd x hx
  have hDM : ∀ m ∈ calD, M < m := fun m hm ↦ by exact_mod_cast hMlog.trans_lt (hDlog m hm)
  obtain ⟨calQ, hsub, hsdiff, hcopM, hsqL, hnodvd⟩ :=
    exists_sdiff_card_le_and_forall_not_dvd_mul hM calD calQ₀ hDM
      (fun q hq ↦ ⟨(hQ₀ q hq).1, (hQ₀ q hq).2.2⟩)
  let L := ∏ q ∈ calQ, q
  have hoddL : Odd L := odd_prod_of_forall_odd fun q hq ↦ (hQ₀ q (hsub hq)).2.1
  have hL_pos : 1 ≤ L := by rcases hoddL with ⟨k, hk⟩; omega
  have hL_le_L₀ : L ≤ ∏ q ∈ calQ₀, q :=
    Finset.prod_le_prod_of_subset_of_one_le hsub fun q hq _ ↦ (hQ₀ q hq).1.one_le
  have hML_le : ((M * L : ℕ) : ℝ) ≤ x ^ B :=
    (by exact_mod_cast Nat.mul_le_mul_left M hL_le_L₀ : ((M * L : ℕ) : ℝ) ≤
      ((M * ∏ q ∈ calQ₀, q : ℕ) : ℝ)).trans hML₀
  refine ⟨calQ, hsub, hsdiff.trans hDcard, hsqL, hoddL, hcopM, hML_le,
    fun a ha d hdL z hz ↦ ?_⟩
  let L' := L / d
  have hdL'_eq : d * L' = L := Nat.mul_div_cancel' hdL
  have hW_eq : M * (d * L') = M * L := by rw [hdL'_eq]
  have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdL hL_pos
  have hL'_pos : 1 ≤ L' := by
    by_contra h0; simp only [not_le, lt_one_iff] at h0
    rw [h0, mul_zero] at hdL'_eq; omega
  have hsq_dL' : Squarefree (d * L') := by change Squarefree L at hsqL; rwa [hdL'_eq]
  have hodd_dL' : Odd (d * L') := by rwa [hdL'_eq]
  have hcop_dL'M : (d * L').Coprime M := by change L.Coprime M at hcopM; rwa [hdL'_eq]
  rcases Nat.squarefree_mul_iff.mp hsq_dL' with ⟨hdL'_cop, _, _⟩
  rcases Nat.coprime_mul_iff_left.mp hcop_dL'M with ⟨_, hL'M_cop⟩
  have hMd_cop_L' : (M * d).Coprime L' := Nat.Coprime.mul_left hL'M_cop.symm hdL'_cop
  have htot_ML : (M * L).totient = (M * d).totient * L'.totient := by
    rw [← hdL'_eq, ← mul_assoc, Nat.totient_mul hMd_cop_L']
  have hpf_L : L.primeFactors.card = d.primeFactors.card + L'.primeFactors.card := by
    have hp := primeFactors_mul_coprime (by omega : d ≠ 0) (by omega : L' ≠ 0) hdL'_cop
    rw [← hdL'_eq, hp.1, card_union_of_disjoint hp.2]
  let R := gluedQuadraticResidues M d L' a
  obtain ⟨hR_card, h2_dvd⟩ := card_gluedQuadraticResidues hM hsq_dL' hodd_dL' hcop_dL'M ha
  have htot_L'_pos : 0 < L'.totient := Nat.totient_pos.mpr hL'_pos
  have hR_pos : 0 < R.card := by
    rw [hR_card]
    exact Nat.div_pos (Nat.le_of_dvd htot_L'_pos h2_dvd) (by positivity)
  have hR_ne : R.Nonempty := Finset.card_pos.mp hR_pos
  have hR_real : (R.card : ℝ) = (L'.totient : ℝ) / (2 : ℝ) ^ L'.primeFactors.card := by
    obtain ⟨m, hm⟩ := h2_dvd
    have hm_eq : R.card = m := by
      rw [hR_card, hm, Nat.mul_div_cancel_left m (by positivity)]
    rw [hm_eq, hm, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp [pow_ne_zero L'.primeFactors.card (two_ne_zero' ℝ)]
  have hdisj : (R : Set ℕ).PairwiseDisjoint (fun c ↦ Nat.primesMod (M * L) (c : ℤ) z) := by
    intro c₁ hc₁ c₂ hc₂ hne
    dsimp [Function.onFun]
    rw [disjoint_left]
    intro p hp₁ hp₂
    have hlt₁ : c₁ < M * L := hW_eq ▸ (mem_gluedQuadraticResidues_iff.mp hc₁).1
    have hlt₂ : c₂ < M * L := hW_eq ▸ (mem_gluedQuadraticResidues_iff.mp hc₂).1
    have hmZ : (c₁ : ℤ) ≡ (c₂ : ℤ) [ZMOD ((M * L : ℕ) : ℤ)] :=
      (Nat.mem_primesMod_iff.mp hp₁).2.2.symm.trans (Nat.mem_primesMod_iff.mp hp₂).2.2
    have hmN : c₁ ≡ c₂ [MOD M * L] := Int.natCast_modEq_iff.mp hmZ
    rw [Nat.ModEq, Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hmN
    exact hne hmN
  have hcov : R.biUnion (fun c ↦ Nat.primesMod (M * L) (c : ℤ) z) ⊆ gluedQRPrimes M d L a z := by
    intro p hp
    rcases mem_biUnion.mp hp with ⟨c, hcR, hp_mod⟩
    rcases Nat.mem_primesMod_iff.mp hp_mod with ⟨hpr, hpz, hpcZ⟩
    rw [← hW_eq] at hpcZ
    obtain ⟨hpM, hpd, hpL', hsq_pf⟩ := modEq_and_isSquare_of_mem_gluedQuadraticResidues hcR hpcZ
    rw [hdL'_eq] at hsq_pf
    exact mem_gluedQRPrimes_iff.mpr ⟨hpr, hpz, hpM, hpd, hpL', hsq_pf⟩
  have hsum_le_card : (∑ c ∈ R, ((Nat.primesMod (M * L) (c : ℤ) z).card : ℝ)) ≤
      ((gluedQRPrimes M d L a z).card : ℝ) := by
    have h1 : (R.biUnion fun c ↦ Nat.primesMod (M * L) (c : ℤ) z).card ≤
        (gluedQRPrimes M d L a z).card := card_le_card hcov
    rw [card_biUnion hdisj] at h1
    exact_mod_cast h1
  have hpt : ∀ c ∈ R,
      (Nat.primeCounting ⌊z⌋₊ : ℝ) / (2 * ((M * L).totient : ℝ)) <
        ((Nat.primesMod (M * L) (c : ℤ) z).card : ℝ) ∧
      z / (3 * ((M * L).totient : ℝ) * Real.log z) <
        ((Nat.primesMod (M * L) (c : ℤ) z).card : ℝ) := fun c hcR ↦ by
    have hcopc : Int.gcd (c : ℤ) ((M * L : ℕ) : ℤ) = 1 := by
      have hcN : c.Coprime (M * L) := hW_eq ▸ (mem_gluedQuadraticResidues_iff.mp hcR).2.1
      rwa [Int.gcd_natCast_natCast]
    exact hmod (M * L) (Nat.mul_pos hM hL_pos) hML_le hnodvd (c : ℤ) hcopc z hz
  have htot_Md_pos : (0 : ℝ) < (M * d).totient :=
    by exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hM hd_pos)
  have htot_L'_posR : (0 : ℝ) < L'.totient := by exact_mod_cast htot_L'_pos
  have hx_ge_e2 : Real.exp 2 ≤ x := hx₁.trans hx
  have hz_gt1 : 1 < z := by
    have hx_gt1 : 1 < x := lt_of_lt_of_le (by linarith [Real.add_one_le_exp (2 : ℝ)]) hx_ge_e2
    have hxpow_gt1 : 1 < x ^ (1 - B) := Real.one_lt_rpow hx_gt1 (sub_pos.mpr hB1)
    exact lt_of_lt_of_le
      (lt_of_lt_of_le hxpow_gt1 (le_mul_of_one_le_left (by positivity)
        (by exact_mod_cast Nat.mul_pos hM hL_pos))) hz
  have hlogz_pos : 0 < Real.log z := Real.log_pos hz_gt1
  refine ⟨?_, ?_⟩
  · have hlt_sum := Finset.sum_lt_sum_of_nonempty hR_ne fun c hc ↦ (hpt c hc).1
    rw [sum_const, nsmul_eq_mul] at hlt_sum
    have halg : (R.card : ℝ) * ((Nat.primeCounting ⌊z⌋₊ : ℝ) / (2 * ((M * L).totient : ℝ))) =
        (2 : ℝ) ^ d.primeFactors.card * (Nat.primeCounting ⌊z⌋₊ : ℝ) /
          ((2 : ℝ) ^ (L.primeFactors.card + 1) * ((M * d).totient : ℝ)) := by
      rw [hR_real, htot_ML, Nat.cast_mul, hpf_L, pow_add, pow_add, pow_one]
      field_simp [htot_Md_pos.ne', htot_L'_posR.ne',
        pow_ne_zero d.primeFactors.card (two_ne_zero' ℝ),
        pow_ne_zero L'.primeFactors.card (two_ne_zero' ℝ)]
    exact (halg.symm.trans_lt hlt_sum).trans_le hsum_le_card
  · have hlt_sum := Finset.sum_lt_sum_of_nonempty hR_ne fun c hc ↦ (hpt c hc).2
    rw [sum_const, nsmul_eq_mul] at hlt_sum
    have halg : (R.card : ℝ) * (z / (3 * ((M * L).totient : ℝ) * Real.log z)) =
        z * (2 : ℝ) ^ d.primeFactors.card /
          (3 * (2 : ℝ) ^ L.primeFactors.card * ((M * d).totient : ℝ) * Real.log z) := by
      rw [hR_real, htot_ML, Nat.cast_mul, hpf_L, pow_add]
      field_simp [htot_Md_pos.ne', htot_L'_posR.ne', hlogz_pos.ne',
        pow_ne_zero d.primeFactors.card (two_ne_zero' ℝ),
        pow_ne_zero L'.primeFactors.card (two_ne_zero' ℝ)]
    exact (halg.symm.trans_lt hlt_sum).trans_le hsum_le_card

/-! ### 2. Canonical Megatheorem Pillar -/

/-- **Alford--Granville--Pomerance Exceptional-Modulus Prime Theorem**
(W. R. Alford, A. Granville, and C. Pomerance, *There are infinitely many Carmichael numbers*,
Ann. of Math. (2) **139** (1994), no. 3, 703--722, Theorem 2.1 and (0.3)): for every real
exponent $0 < B < 5 / 12$, `Nat.HasExceptionalModulusPrimes B` holds. -/
megatheorem alfordGranvillePomerance_primesMod {B : ℝ} (hB_pos : 0 < B)
    (hB_lt : B < 5 / 12) : HasExceptionalModulusPrimes B

/-! ### 3. `@[megatheorem_corollary]` Consequences -/

/-- Unconditional Alford--Granville--Pomerance logarithmic prime lower bound for $0 < B < 5 / 12$:
outside at most $D$ exceptional divisors exceeding $\log x$, every coprime progression modulo
$1 \le n \le x^B$ satisfies $\pi(z; n, b) > \pi(\lfloor z \rfloor_+) / (2 \varphi(n))$ and
$\pi(z; n, b) > z / (3 \varphi(n) \log z)$ for all $z \ge n x^{1 - B}$. -/
@[megatheorem_corollary]
theorem exists_agp_primesMod_gt_div_three_log {B : ℝ} (hB_pos : 0 < B) (hB_lt : B < 5 / 12) :
    ∃ D : ℕ, ∃ x₁ : ℝ, Real.exp 2 ≤ x₁ ∧ ∀ x : ℝ, x₁ ≤ x →
      ∃ calD : Finset ℕ, calD.card ≤ D ∧ (∀ d ∈ calD, Real.log x < (d : ℝ)) ∧
        ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ B → (∀ d ∈ calD, ¬ d ∣ n) →
          ∀ b : ℤ, Int.gcd b n = 1 → ∀ z : ℝ, (n : ℝ) * x ^ (1 - B) ≤ z →
            (Nat.primeCounting ⌊z⌋₊ : ℝ) / (2 * (n.totient : ℝ)) <
              ((Nat.primesMod n b z).card : ℝ) ∧
            z / (3 * (n.totient : ℝ) * Real.log z) < ((Nat.primesMod n b z).card : ℝ) :=
  exists_primesMod_gt_div_three_log_of_hasExceptionalModulusPrimes
    (hB_lt.trans (by norm_num)) (alfordGranvillePomerance_primesMod hB_pos hB_lt)

/-- Unconditional Alford--Granville--Pomerance prime-puncture and glued quadratic-residue prime
lower bound for $0 < B < 5 / 12$. -/
@[megatheorem_corollary]
theorem exists_agp_gluedQuadraticResidue_primes {B : ℝ} (hB_pos : 0 < B) (hB_lt : B < 5 / 12) :
    ∃ D : ℕ, ∃ x₁ : ℝ, Real.exp 2 ≤ x₁ ∧ ∀ x : ℝ, x₁ ≤ x →
      ∀ M : ℕ, 1 ≤ M → (M : ℝ) ≤ Real.log x →
        ∀ calQ₀ : Finset ℕ, (∀ q ∈ calQ₀, q.Prime ∧ Odd q ∧ ¬ q ∣ M) →
          ((M * ∏ q ∈ calQ₀, q : ℕ) : ℝ) ≤ x ^ B →
            ∃ calQ ⊆ calQ₀, (calQ₀ \ calQ).card ≤ D ∧
              let L := ∏ q ∈ calQ, q
              Squarefree L ∧ Odd L ∧ L.Coprime M ∧ ((M * L : ℕ) : ℝ) ≤ x ^ B ∧
                ∀ a : ℕ, a.Coprime M → ∀ d : ℕ, d ∣ L →
                  ∀ z : ℝ, ((M * L : ℕ) : ℝ) * x ^ (1 - B) ≤ z →
                    (2 : ℝ) ^ d.primeFactors.card * (Nat.primeCounting ⌊z⌋₊ : ℝ) /
                      ((2 : ℝ) ^ (L.primeFactors.card + 1) * ((M * d).totient : ℝ)) <
                        ((gluedQRPrimes M d L a z).card : ℝ) ∧
                    z * (2 : ℝ) ^ d.primeFactors.card /
                      (3 * (2 : ℝ) ^ L.primeFactors.card * ((M * d).totient : ℝ) * Real.log z) <
                        ((gluedQRPrimes M d L a z).card : ℝ) :=
  exists_gluedQuadraticResidue_primes_of_hasExceptionalModulusPrimes
    (hB_lt.trans (by norm_num)) (alfordGranvillePomerance_primesMod hB_pos hB_lt)

end Nat
