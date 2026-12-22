module

public import PaperLib.Combinatorics.IntegerTiling.ScaleFiber

import PaperLib.Combinatorics.IntegerTiling.ArrayCoord

/-!
# Periodic Integer Tilings: Two-Prime Cyclotomic Decomposition and Three-Prime Fibering

Cyclotomic fiber decomposition for one- and two-prime moduli (de Bruijn–Lam–Leung),
two-valued grid fibering and scale-$N$ lifts, flat-cuboid parallel-plane transfer for
three-prime moduli, odd-prime missing-top-difference fibering, and concrete witnesses on
`ZMod 6` and `ZMod 30` under standard Lean axioms.

## Main declarations

* `ZMod.cyclotomic_dvd_maskPoly_iff_nonneg_fiber_decomp_prime_pow`,
  `ZMod.cyclotomic_dvd_maskPoly_iff_nonneg_fiber_decomp`: nonnegative fiber decompositions for
  one- and two-prime moduli.
* `ZMod.isTopFibered_or_of_cyclotomic_dvd_two_primes`,
  `ZMod.isNFiberedWithMult_or_of_cyclotomic_dvd_two_primes`,
  `ZMod.isTopFibered_or_of_cyclotomic_dvd_two_primes_set`: two-prime $\{0, c_0\}$-grid fibering
  and scale-$N$ lifts.
* `ZMod.isTopFibered_or_of_partition_two_directions_plane_inter_grid`,
  `ZMod.exists_isTopFibered_plane_inter_grid_of_parallel`,
  `ZMod.exists_isTopFibered_plane_inter_grid_of_parallel_of_partition`: three-prime parallel-plane
  flat-cuboid transfer.
* `ZMod.isTopFibered_or_of_missing_top_diff_weight`,
  `ZMod.isNFiberedWithMult_or_of_missing_top_diff`,
  `ZMod.isTopFibered_or_of_missing_top_diff`,
  `ZMod.isNFiberedWithMult_of_two_missing_top_diffs`,
  `ZMod.isTopFibered_of_two_missing_top_diffs`: missing-top-difference fibering.
* `ZMod.nonneg_fiber_decomp_witness_zmod_six`,
  `ZMod.parallel_plane_direction_switch_zmod_thirty`,
  `ZMod.missing_even_top_diff_not_fibered_zmod_thirty`: concrete non-vacuity and sharpness
  witnesses.

## References

* Izabella Laba, Itay Londner, *The Coven–Meyerowitz tiling conditions for 3 odd prime factors*,
  arXiv:2106.14044 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Pointwise

namespace ZMod

/-! ### Shared Elementary and Coordinate Helpers -/

section Helpers

private lemma rect_eq_of_unit_rect (f : ℕ → ℕ → ℤ)
    (h : ∀ r c, f r c - f (r + 1) c - f r (c + 1) + f (r + 1) (c + 1) = 0)
    (r₁ r₂ c₁ c₂ : ℕ) : f r₁ c₁ + f r₂ c₂ = f r₁ c₂ + f r₂ c₁ := by
  have h1 : ∀ r c, f r (c + 1) - f r c = f 0 (c + 1) - f 0 c := by
    intro r; induction r with
    | zero => intro _; rfl
    | succ r ih => intro c; have := h r c; have := ih c; omega
  have h2 : ∀ r c, f r c - f r 0 = f 0 c - f 0 0 := by
    intro r c; induction c with
    | zero => omega
    | succ c ih => have := h1 r c; omega
  have := h2 r₁ c₁; have := h2 r₁ c₂; have := h2 r₂ c₁; have := h2 r₂ c₂; omega

private lemma const_left_or_const_right_of_two_val {α β : Type*} (f : α → β → ℤ) {c₀ : ℤ}
    (hc₀ : 0 < c₀) (hvals : ∀ a b, f a b = 0 ∨ f a b = c₀)
    (hrect : ∀ a₁ a₂ b₁ b₂, f a₁ b₁ + f a₂ b₂ = f a₁ b₂ + f a₂ b₁) :
    (∀ a₁ a₂ b, f a₁ b = f a₂ b) ∨ (∀ a b₁ b₂, f a b₁ = f a b₂) := by
  by_contra h; push Not at h
  rcases h with ⟨⟨a₁, a₂, b₀, ha⟩, ⟨a₀, b₁, b₂, hb⟩⟩
  have hstep : ∀ u v : α, f u b₀ = c₀ → f v b₀ = 0 → False := fun u v hu hv ↦ by
    have hconst : ∀ b : β, f u b = c₀ := fun b ↦ by
      have := hrect u v b b₀
      rcases hvals u b with h1 | h1 <;> rcases hvals v b with h2 | h2 <;> omega
    have := hrect a₀ u b₁ b₂; have := hconst b₁; have := hconst b₂; omega
  rcases hvals a₁ b₀ with h1 | h1 <;> rcases hvals a₂ b₀ with h2 | h2
  · exact ha (h1.trans h2.symm)
  · exact hstep a₂ a₁ h2 h1
  · exact hstep a₁ a₂ h1 h2
  · exact ha (h1.trans h2.symm)

private lemma inducedWeight_self_eq {N : ℕ} [NeZero N] (w : ZMod N → ℤ) :
    inducedWeight N w = w := funext (inducedWeight_self w)

private lemma mul_div_prime_mod_eq {N p : ℕ} (hpN : p ∣ N) (m : ℕ) :
    (((m % p) * (N / p) : ℕ) : ZMod N) = ((m * (N / p) : ℕ) : ZMod N) := by
  conv_rhs =>
    rw [← Nat.div_add_mod m p, add_mul, mul_comm p (m / p), mul_assoc, Nat.mul_div_cancel' hpN]
  push_cast; simp

private lemma add_sub_mul_div_prime {N p : ℕ} (hpN : p ∣ N) {a b : ℕ} (ha : a < p) :
    ((a * (N / p) : ℕ) : ZMod N) + (((b + p - a) * (N / p) : ℕ) : ZMod N) =
      ((b * (N / p) : ℕ) : ZMod N) := by
  rw [← Nat.cast_add, ← add_mul, Nat.add_sub_of_le (by omega), add_mul,
    Nat.mul_div_cancel' hpN, Nat.cast_add, ZMod.natCast_self, add_zero]

private lemma prod_primeFactors_dvd (N : ℕ) : (∏ r ∈ N.primeFactors, r) ∣ N :=
  prod_dvd_of_pairwise_coprime
    (fun _ hq _ hr hqr ↦ (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hq)
      (Nat.prime_of_mem_primeFactors hr)).mpr hqr)
    fun _ hq ↦ Nat.dvd_of_mem_primeFactors hq

private lemma card_grid_topGridStep {N : ℕ} [NeZero N] (x₀ : ZMod N) :
    (grid x₀ (topGridStep N)).card = ∏ r ∈ N.primeFactors, r := by
  have hD_pos : 0 < topGridStep N := Nat.pos_of_dvd_of_pos (topGridStep_dvd N) (NeZero.pos N)
  rw [card_grid x₀ (topGridStep_dvd N)]
  exact Nat.div_eq_of_eq_mul_right hD_pos (Nat.div_mul_cancel (prod_primeFactors_dvd N)).symm

private lemma topGridStep_dvd_div_of_mem_primeFactors {N p : ℕ} (hp : p ∈ N.primeFactors) :
    topGridStep N ∣ N / p := by
  have hP_eq : p * ∏ r ∈ N.primeFactors.erase p, r = ∏ r ∈ N.primeFactors, r :=
    Finset.mul_prod_erase N.primeFactors id hp
  refine ⟨∏ r ∈ N.primeFactors.erase p, r,
    Nat.eq_of_mul_eq_mul_left (Nat.prime_of_mem_primeFactors hp).pos ?_⟩
  calc p * (N / p) = N := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
    _ = topGridStep N * ∏ r ∈ N.primeFactors, r :=
        (Nat.div_mul_cancel (prod_primeFactors_dvd N)).symm
    _ = topGridStep N * (p * ∏ r ∈ N.primeFactors.erase p, r) := by rw [← hP_eq]
    _ = p * (topGridStep N * ∏ r ∈ N.primeFactors.erase p, r) := by ring

private lemma grid_subset_grid_of_dvd {M D₁ D₂ : ℕ} [NeZero M] (hD : D₁ ∣ D₂) (x : ZMod M) :
    grid x D₂ ⊆ grid x D₁ := fun _ hy ↦ by
  rcases mem_grid_iff.mp hy with ⟨t, rfl⟩; rcases hD with ⟨k, rfl⟩
  exact mem_grid_iff.mpr ⟨(k : ZMod M) * t, by push_cast; ring⟩

private lemma grid_div_subset_topGridStep {N p : ℕ} [NeZero N] (hp : p ∈ N.primeFactors)
    {x₀ x : ZMod N} (hx : x ∈ grid x₀ (topGridStep N)) :
    grid x (N / p) ⊆ grid x₀ (topGridStep N) := by
  rw [← grid_eq_of_mem (topGridStep_dvd N) hx]
  exact grid_subset_grid_of_dvd (topGridStep_dvd_div_of_mem_primeFactors hp) x

private lemma pow_fac_dvd_div_prime_of_ne {N p q : ℕ} (hp : p ∈ N.primeFactors)
    (hq : q ∈ N.primeFactors) (hpq : p ≠ q) : p ^ N.factorization p ∣ N / q :=
  (((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
    (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow_left _).dvd_of_dvd_mul_left
    (by rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hq)]; exact Nat.ordProj_dvd N p)

private lemma pow_fac_dvd_mul_div_prime_iff {N p : ℕ} [NeZero N] (hp : p ∈ N.primeFactors)
    (d : ℕ) : p ^ N.factorization p ∣ d * (N / p) ↔ p ∣ d := by
  have hpi : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpN : p ∣ N := Nat.dvd_of_mem_primeFactors hp
  set α := N.factorization p
  have hα : 1 ≤ α := Nat.Prime.factorization_pos_of_dvd hpi (NeZero.ne N) hpN
  have hN_div : N / p = p ^ (α - 1) * primeCofactor N p :=
    Nat.eq_of_mul_eq_mul_left hpi.pos <| by
      rw [Nat.mul_div_cancel' hpN, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hα,
        pow_factorization_mul_primeCofactor]
  rw [hN_div, show p ^ α = p ^ (α - 1) * p by rw [← pow_succ, Nat.sub_add_cancel hα],
    show d * (p ^ (α - 1) * primeCofactor N p) = p ^ (α - 1) * (d * primeCofactor N p) by ring,
    mul_dvd_mul_iff_left (pow_ne_zero _ hpi.ne_zero),
    (coprime_primeCofactor_prime hpi).symm.dvd_mul_right]

private lemma eq_of_sum_mul_div_prime_eq {N : ℕ} [NeZero N] {J : Finset ℕ}
    (hJ : J ⊆ N.primeFactors) {c₁ c₂ : ℕ → ℕ}
    (h₁ : ∀ p ∈ J, c₁ p < p) (h₂ : ∀ p ∈ J, c₂ p < p)
    (heq : (∑ p ∈ J, ((c₁ p * (N / p) : ℕ) : ZMod N)) =
      ∑ p ∈ J, ((c₂ p * (N / p) : ℕ) : ZMod N)) : ∀ p ∈ J, c₁ p = c₂ p := by
  intro p hpJ
  have hp : p ∈ N.primeFactors := hJ hpJ
  have hcast := congrArg (ZMod.castHom (Nat.ordProj_dvd N p) (ZMod (p ^ N.factorization p))) heq
  simp only [map_sum, map_natCast] at hcast
  have hcol : ∀ c : ℕ → ℕ, (∑ q ∈ J, ((c q * (N / q) : ℕ) : ZMod (p ^ N.factorization p))) =
      ((c p * (N / p) : ℕ) : ZMod (p ^ N.factorization p)) := fun c ↦
    Finset.sum_eq_single p
      (fun q hqJ hqp ↦ (ZMod.natCast_eq_zero_iff _ _).mpr
        ((pow_fac_dvd_div_prime_of_ne hp (hJ hqJ) hqp.symm).mul_left (c q)))
      (fun h ↦ absurd hpJ h)
  rw [hcol c₁, hcol c₂] at hcast
  have hstep : ∀ u v : ℕ, u < p → v ≤ u →
      ((u * (N / p) : ℕ) : ZMod (p ^ N.factorization p)) =
        ((v * (N / p) : ℕ) : ZMod (p ^ N.factorization p)) → u = v := fun u v hu hvu hmod ↦ by
    have h0 : (((u - v) * (N / p) : ℕ) : ZMod (p ^ N.factorization p)) = 0 := by
      rw [Nat.sub_mul, Nat.cast_sub (Nat.mul_le_mul_right _ hvu), hmod, sub_self]
    have hd : p ∣ u - v :=
      (pow_fac_dvd_mul_div_prime_iff hp (u - v)).mp ((ZMod.natCast_eq_zero_iff _ _).mp h0)
    have : u - v = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
    omega
  rcases le_total (c₂ p) (c₁ p) with hle | hle
  · exact hstep _ _ (h₁ p hpJ) hle hcast
  · exact (hstep _ _ (h₂ p hpJ) hle hcast.symm).symm

private lemma cuboidEval_singleton_zero_empty {N : ℕ} [NeZero N] (w : ZMod N → ℤ)
    (c : ZMod N) (d : ℕ → ZMod N) :
    cuboidEval N (setWeight ({0} : Finset (ZMod N))) w (cuboidWeight ∅ c d) = w c := by
  rw [cuboidWeight_empty, cuboidEval_setWeight_singleton_zero, Finset.sum_eq_single c]
  · rw [inducedWeight_self, setWeight_apply]; simp
  · intro z _ hzc; simp [setWeight_apply, hzc]
  · exact fun h ↦ absurd (Finset.mem_univ c) h

private lemma cuboidEval_singleton_zero_singleton {N : ℕ} [NeZero N] (w : ZMod N → ℤ)
    (p : ℕ) (c : ZMod N) (d : ℕ → ZMod N) :
    cuboidEval N (setWeight ({0} : Finset (ZMod N))) w (cuboidWeight {p} c d) =
      w c - w (c + d p) := by
  change cuboidEval N (setWeight ({0} : Finset (ZMod N))) w (cuboidWeight (insert p ∅) c d) = _
  rw [cuboidWeight_insert_eq_sub_add (Finset.notMem_empty p), cuboidEval_sub_right,
    cuboidEval_singleton_zero_empty, cuboidEval_singleton_zero_empty]

private lemma cuboidEval_singleton_zero_pair {N : ℕ} [NeZero N] (w : ZMod N → ℤ)
    {p q : ℕ} (hpq : p ≠ q) (c : ZMod N) (d : ℕ → ZMod N) :
    cuboidEval N (setWeight ({0} : Finset (ZMod N))) w (cuboidWeight {p, q} c d) =
      (w c - w (c + d q)) - (w (c + d p) - w (c + d p + d q)) := by
  rw [cuboidWeight_insert_eq_sub_add (by simp [hpq] : p ∉ ({q} : Finset ℕ)), cuboidEval_sub_right,
    cuboidEval_singleton_zero_singleton, cuboidEval_singleton_zero_singleton]

private lemma cuboidEval_singleton_zero_triple {N : ℕ} [NeZero N] (w : ZMod N → ℤ)
    {p_i p_j p_k : ℕ} (hij : p_i ≠ p_j) (hik : p_i ≠ p_k) (hjk : p_j ≠ p_k)
    (c : ZMod N) (d : ℕ → ZMod N) :
    cuboidEval N (setWeight ({0} : Finset (ZMod N))) w (cuboidWeight {p_i, p_j, p_k} c d) =
      ((w c - w (c + d p_k)) - (w (c + d p_j) - w (c + d p_j + d p_k))) -
        ((w (c + d p_i) - w (c + d p_i + d p_k)) -
          (w (c + d p_i + d p_j) - w (c + d p_i + d p_j + d p_k))) := by
  rw [cuboidWeight_insert_eq_sub_add (by simp [hij, hik] : p_i ∉ ({p_j, p_k} : Finset ℕ)),
    cuboidEval_sub_right, cuboidEval_singleton_zero_pair w hjk,
    cuboidEval_singleton_zero_pair w hjk]

private lemma inducedWeight_inter_grid_topGridStep {M N : ℕ} [NeZero M] [NeZero N] (hNM : N ∣ M)
    (A : Finset (ZMod M)) (x₀ : ZMod M) (y : ZMod N) :
    inducedWeight N (setWeight (A ∩ grid x₀ (topGridStep N))) y =
      if y ∈ grid (x₀.val : ZMod N) (topGridStep N) then
        inducedWeight N (setWeight A) y
      else 0 := by
  set D := topGridStep N
  have hDN : D ∣ N := topGridStep_dvd N
  have hcast_eq : ∀ x : ZMod M, (x.val : ZMod N) = y →
      (x ∈ grid x₀ D ↔ y ∈ grid (x₀.val : ZMod N) D) := fun x hxy ↦ by
    rw [mem_grid_iff_mod_eq (hDN.trans hNM), mem_grid_iff_mod_eq hDN, ← hxy, ZMod.val_natCast,
      ZMod.val_natCast, Nat.mod_mod_of_dvd _ hDN, Nat.mod_mod_of_dvd _ hDN]
  rw [inducedWeight_apply, inducedWeight_apply]
  by_cases hy : y ∈ grid (x₀.val : ZMod N) D
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxg := (hcast_eq x (Finset.mem_filter.mp hx).2).mpr hy
    by_cases hxA : x ∈ A <;> simp [setWeight_apply, hxA, hxg]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hxng : x ∉ grid x₀ D := fun hxg ↦ hy ((hcast_eq x (Finset.mem_filter.mp hx).2).mp hxg)
    simp [setWeight_apply, hxng]

private lemma gcd_val_sub_eq_of_castHom {M N : ℕ} [NeZero M] (hNM : N ∣ M)
    (a₁ a₂ : ZMod M) :
    Nat.gcd ((a₁.val : ZMod N) - (a₂.val : ZMod N)).val N = Nat.gcd (a₁ - a₂).val N := by
  have hsub : ((a₁ - a₂).val : ZMod N) = (a₁.val : ZMod N) - (a₂.val : ZMod N) := by
    rw [natCast_val_eq_castHom hNM, natCast_val_eq_castHom hNM, natCast_val_eq_castHom hNM, map_sub]
  rw [← hsub, ZMod.val_natCast, ← Nat.gcd_rec, Nat.gcd_comm]

private lemma exists_mem_of_inducedWeight_ne_zero {M N : ℕ} [NeZero M] (A : Finset (ZMod M))
    {y : ZMod N} (hy : inducedWeight N (setWeight A) y ≠ 0) :
    ∃ a ∈ A, (a.val : ZMod N) = y := by
  by_contra h; push Not at h; apply hy; rw [inducedWeight_apply]
  exact Finset.sum_eq_zero fun x hx ↦ by
    simp [setWeight_apply, show x ∉ A from fun ha ↦ h x ha (Finset.mem_filter.mp hx).2]

private lemma mem_divSetAt_of_nonempty_isNFiberedWithMult {M N p c : ℕ} [NeZero M] [NeZero N]
    (hNM : N ∣ M) (hp : p.Prime) (hpN : p ∣ N) {A : Finset (ZMod M)} (hA : A.Nonempty)
    (hfib : IsNFiberedWithMult N p c A) : N / p ∈ divSetAt N A := by
  rcases hfib with ⟨Fs, _, hFs, hA_eq⟩; rcases hA with ⟨x, hxA⟩
  rcases Finset.mem_biUnion.mp (hA_eq ▸ hxA) with ⟨F, hF_mem, _⟩
  have hF_sub : F ⊆ A := hA_eq ▸ Finset.subset_biUnion_of_mem id hF_mem
  rcases hFs F hF_mem with ⟨a, hc_pos, hF_wt⟩
  have hmem : ∀ k < p, (a.val : ZMod N) + ((k * (N / p) : ℕ) : ZMod N) ∈
      (a.val : ZMod N) +ᵥ stdFiber (M := N) p := fun k hk ↦
    Finset.mem_vadd_finset.mpr ⟨_, mem_stdFiber_iff.mpr ⟨k, hk, rfl⟩, by rw [vadd_eq_add]⟩
  have hwt : ∀ k < p, inducedWeight N (setWeight F)
      ((a.val : ZMod N) + ((k * (N / p) : ℕ) : ZMod N)) ≠ 0 := fun k hk ↦ by
    have := congrFun hF_wt ((a.val : ZMod N) + ((k * (N / p) : ℕ) : ZMod N))
    simp only [Pi.smul_apply, smul_eq_mul, setWeight_apply, hmem k hk, ↓reduceIte, mul_one] at this
    omega
  obtain ⟨a₁, ha₁F, ha₁⟩ := exists_mem_of_inducedWeight_ne_zero F (hwt 0 hp.pos)
  obtain ⟨a₂, ha₂F, ha₂⟩ := exists_mem_of_inducedWeight_ne_zero F (hwt 1 hp.one_lt)
  refine mem_divSetAt_iff.mpr ⟨a₂, hF_sub ha₂F, a₁, hF_sub ha₁F, ?_⟩
  rw [← gcd_val_sub_eq_of_castHom hNM, ha₂, ha₁]
  simp only [Nat.zero_mul, Nat.cast_zero, add_zero, one_mul, add_sub_cancel_left]
  rw [ZMod.val_natCast_of_lt (Nat.div_lt_self (NeZero.pos N) hp.one_lt),
    Nat.gcd_eq_left (Nat.div_dvd_of_dvd hpN)]

private lemma mem_span_stdFiber_of_nonneg_sum {N : ℕ} [NeZero N] {p : ℕ}
    (hp : p ∈ N.primeFactors) (c : ZMod N → ℕ) :
    (∑ a : ZMod N, (c a : ℤ) • setWeight (a +ᵥ stdFiber (M := N) p)) ∈
      Submodule.span ℤ
        {f : ZMod N → ℤ | ∃ r ∈ N.primeFactors, ∃ x : ZMod N, f = setWeight (x +ᵥ stdFiber r)} :=
  Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, hp, a, rfl⟩)

private lemma isNFiberedWithMult_of_topFibered_support {M N p c₀ : ℕ} [NeZero M] [NeZero N]
    (hNM : N ∣ M) (hp : p.Prime) (hpN : p ∣ N) (hc₀ : 0 < c₀) (A : Finset (ZMod M))
    (x₀ : ZMod M)
    (hvals : ∀ y ∈ grid (x₀.val : ZMod N) (topGridStep N),
      inducedWeight N (setWeight A) y = 0 ∨ inducedWeight N (setWeight A) y = (c₀ : ℤ))
    (htop : IsTopFibered p ((grid (x₀.val : ZMod N) (topGridStep N)).filter fun y ↦
      inducedWeight N (setWeight (A ∩ grid x₀ (topGridStep N))) y ≠ 0)) :
    IsNFiberedWithMult N p c₀ (A ∩ grid x₀ (topGridStep N)) := by
  have hvals' : ∀ y : ZMod N,
      inducedWeight N (setWeight (A ∩ grid x₀ (topGridStep N))) y = 0 ∨
        inducedWeight N (setWeight (A ∩ grid x₀ (topGridStep N))) y = (c₀ : ℤ) := fun y ↦ by
    rw [inducedWeight_inter_grid_topGridStep hNM]
    by_cases hy : y ∈ grid (x₀.val : ZMod N) (topGridStep N)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h]; exact hvals y hy
    · exact Or.inl (ite_eq_right_iff.mpr fun h ↦ absurd h hy)
  refine isNFiberedWithMult_of_forall_inducedWeight_mem_zero_or hNM hp hpN hc₀ _ hvals'
    fun y hy z hz ↦ ?_
  have hy_ne : inducedWeight N (setWeight (A ∩ grid x₀ (topGridStep N))) y ≠ 0 := by omega
  have hy_mem : y ∈ grid (x₀.val : ZMod N) (topGridStep N) := by
    by_contra hny
    exact hy_ne (by rw [inducedWeight_inter_grid_topGridStep hNM,
      ite_eq_right_iff.mpr fun h ↦ absurd h hny])
  have hz_mem := (isTopFibered_iff.mp htop) y (Finset.mem_filter.mpr ⟨hy_mem, hy_ne⟩)
    (by rwa [← vadd_stdFiber_eq_grid hp hpN])
  exact (hvals' z).resolve_left (Finset.mem_filter.mp hz_mem).2

end Helpers

/-! ### Part A: One- and Two-Prime Cyclotomic Fiber Decomposition -/

section TwoPrimeDecomp

/-- **One-Prime Nonnegative Fiber Decomposition**: if $N$ is a prime power with sole prime factor
$p$ and $w \colon \mathbb{Z}/N\mathbb{Z} \to \mathbb{Z}$ is nonnegative, then $\Phi_N(X) \mid W(X)$
if and only if $w$ is a nonnegative integer combination of standard $p$-fiber weights. -/
theorem cyclotomic_dvd_maskPoly_iff_nonneg_fiber_decomp_prime_pow {N p : ℕ} [NeZero N]
    (hN : N.primeFactors = {p}) (w : ZMod N → ℤ) (hw : ∀ x : ZMod N, 0 ≤ w x) :
    Polynomial.cyclotomic N ℤ ∣ maskPoly w ↔
      ∃ c_p : ZMod N → ℕ, w = ∑ a : ZMod N, (c_p a : ℤ) • setWeight (a +ᵥ stdFiber (M := N) p) := by
  have hp_mem : p ∈ N.primeFactors := by rw [hN]; exact Finset.mem_singleton_self p
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hpN : p ∣ N := Nat.dvd_of_mem_primeFactors hp_mem
  have hdiv : N / p ∣ N := Nat.div_dvd_of_dvd hpN
  have hdiv_pos : 0 < N / p := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hpN) hp.pos
  refine ⟨fun hcyc ↦ ?_, fun ⟨c_p, hw_eq⟩ ↦ ?_⟩
  · have hnull := (cyclotomic_dvd_maskPoly_iff_isCuboidNull dvd_rfl w).mp hcyc
    have hstep : ∀ x : ZMod N, w x = w (x + ((N / p : ℕ) : ZMod N)) := fun x ↦ by
      have h0 := (isCuboidNull_iff_forall_canonicalStep w).mp hnull x
      rw [hN, cuboidEval_singleton_zero_singleton] at h0; omega
    have hconst : ∀ (x : ZMod N) (k : ℕ), w (x + ((k * (N / p) : ℕ) : ZMod N)) = w x := by
      intro x k; induction k with
      | zero => simp
      | succ k ih => rw [Nat.succ_mul, Nat.cast_add, ← add_assoc, ← hstep, ih]
    refine ⟨fun a ↦ if a.val < N / p then (w a).toNat else 0, ?_⟩
    ext x; rw [Finset.sum_apply]
    set a₀ : ZMod N := ((x.val % (N / p) : ℕ) : ZMod N)
    have ha₀_val : a₀.val = x.val % (N / p) :=
      ZMod.val_natCast_of_lt ((Nat.mod_lt _ hdiv_pos).trans_le (Nat.div_le_self N p))
    have ha₀_lt : a₀.val < N / p := ha₀_val ▸ Nat.mod_lt _ hdiv_pos
    have hx_mem : x ∈ a₀ +ᵥ stdFiber (M := N) p := by
      rw [vadd_stdFiber_eq_grid hp hpN, mem_grid_iff_mod_eq hdiv, ha₀_val,
        Nat.mod_eq_of_lt (Nat.mod_lt _ hdiv_pos)]
    rw [Finset.sum_eq_single a₀]
    · simp only [Pi.smul_apply, smul_eq_mul, ha₀_lt, ↓reduceIte, setWeight_apply, hx_mem, mul_one,
        Int.toNat_of_nonneg (hw a₀)]
      rcases Finset.mem_vadd_finset.mp hx_mem with ⟨_, hz, hzx⟩
      rcases mem_stdFiber_iff.mp hz with ⟨k, _, rfl⟩
      rw [← hzx, vadd_eq_add, hconst a₀ k]
    · intro a _ ha_ne; simp only [Pi.smul_apply, smul_eq_mul, setWeight_apply]
      by_cases halt : a.val < N / p
      · have hx_not : x ∉ a +ᵥ stdFiber (M := N) p := fun hmem ↦ by
          rw [vadd_stdFiber_eq_grid hp hpN, mem_grid_iff_mod_eq hdiv,
            Nat.mod_eq_of_lt halt] at hmem
          exact ha_ne (ZMod.val_injective N (by rw [ha₀_val, hmem]))
        simp [halt, hx_not]
      · simp [halt]
    · exact fun h ↦ absurd (Finset.mem_univ a₀) h
  · rw [cyclotomic_dvd_maskPoly_iff_mem_span_stdFiber dvd_rfl, inducedWeight_self_eq, hw_eq]
    exact mem_span_stdFiber_of_nonneg_sum hp_mem c_p

private def twoPrimeCoord {N : ℕ} (p q : ℕ) (x₀ : ZMod N) (r : Fin p) (c : Fin q) : ZMod N :=
  x₀ + ((r.val * (N / p) + c.val * (N / q) : ℕ) : ZMod N)

private lemma twoPrimeCoord_mem_grid {N p q : ℕ} [NeZero N]
    (hN : N.primeFactors = {p, q}) (x₀ : ZMod N) (r : Fin p) (c : Fin q) :
    twoPrimeCoord p q x₀ r c ∈ grid x₀ (topGridStep N) := by
  rcases topGridStep_dvd_div_of_mem_primeFactors (by rw [hN]; simp : p ∈ N.primeFactors)
    with ⟨kp, hkp⟩
  rcases topGridStep_dvd_div_of_mem_primeFactors (by rw [hN]; simp : q ∈ N.primeFactors)
    with ⟨kq, hkq⟩
  refine mem_grid_iff.mpr ⟨((r.val * kp + c.val * kq : ℕ) : ZMod N), ?_⟩
  simp only [twoPrimeCoord, hkp, hkq]; push_cast; ring

private lemma twoPrimeCoord_injective {N p q : ℕ} [NeZero N] (hpq : p ≠ q)
    (hN : N.primeFactors = {p, q}) (x₀ : ZMod N) :
    Function.Injective (fun rc : Fin p × Fin q ↦ twoPrimeCoord p q x₀ rc.1 rc.2) := by
  classical
  intro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ heq; simp only [twoPrimeCoord, add_right_inj] at heq
  let f₁ (s : ℕ) : ℕ := if s = p then r₁.val else c₁.val
  let f₂ (s : ℕ) : ℕ := if s = p then r₂.val else c₂.val
  have hsum : (∑ s ∈ ({p, q} : Finset ℕ), ((f₁ s * (N / s) : ℕ) : ZMod N)) =
      ∑ s ∈ ({p, q} : Finset ℕ), ((f₂ s * (N / s) : ℕ) : ZMod N) := by
    rw [Finset.sum_pair hpq, Finset.sum_pair hpq]; simp only [f₁, f₂, ↓reduceIte, hpq.symm]
    simpa [Nat.cast_add] using heq
  have hfeq := eq_of_sum_mul_div_prime_eq (hN ▸ Finset.Subset.rfl)
    (fun s hs ↦ by rcases Finset.mem_insert.mp hs with rfl | hs'
                   · simp [f₁, r₁.isLt]
                   · rw [Finset.mem_singleton.mp hs']; simp [f₁, hpq.symm, c₁.isLt])
    (fun s hs ↦ by rcases Finset.mem_insert.mp hs with rfl | hs'
                   · simp [f₂, r₂.isLt]
                   · rw [Finset.mem_singleton.mp hs']; simp [f₂, hpq.symm, c₂.isLt]) hsum
  exact Prod.ext (Fin.ext (by simpa [f₁, f₂] using hfeq p (by simp)))
    (Fin.ext (by simpa [f₁, f₂, hpq.symm] using hfeq q (by simp)))

private lemma twoPrimeCoord_surjective {N p q : ℕ} [NeZero N] (hpq : p ≠ q)
    (hN : N.primeFactors = {p, q}) (x₀ : ZMod N) :
    ∀ x ∈ grid x₀ (topGridStep N), ∃ r : Fin p, ∃ c : Fin q, twoPrimeCoord p q x₀ r c = x := by
  classical
  set img := (Finset.univ : Finset (Fin p × Fin q)).image fun rc ↦ twoPrimeCoord p q x₀ rc.1 rc.2
  have heq : img = grid x₀ (topGridStep N) := Finset.eq_of_subset_of_card_le
    (fun _ hx ↦ let ⟨⟨r, c⟩, _, h⟩ := Finset.mem_image.mp hx; h ▸ twoPrimeCoord_mem_grid hN x₀ r c)
    (by rw [Finset.card_image_of_injective _ (twoPrimeCoord_injective hpq hN x₀), Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, card_grid_topGridStep, hN,
      Finset.prod_pair hpq])
  intro x hx; rcases Finset.mem_image.mp (heq.symm ▸ hx) with ⟨⟨r, c⟩, _, h⟩; exact ⟨r, c, h⟩

private lemma twoPrimeCoord_mem_grid_div_left_iff {N p q : ℕ} [NeZero N] (hpq : p ≠ q)
    (hN : N.primeFactors = {p, q}) (x₀ : ZMod N) (r r' : Fin p) (c c' : Fin q) :
    twoPrimeCoord p q x₀ r' c' ∈ grid (twoPrimeCoord p q x₀ r c) (N / p) ↔ c' = c := by
  have hp : p.Prime := Nat.prime_of_mem_primeFactors (by rw [hN]; simp)
  have hpN : p ∣ N := Nat.dvd_of_mem_primeFactors (by rw [hN]; simp)
  rw [← vadd_stdFiber_eq_grid hp hpN]
  refine ⟨fun hmem ↦ ?_, fun hc ↦ ?_⟩
  · rcases Finset.mem_vadd_finset.mp hmem with ⟨_, hz, hsum⟩
    rcases mem_stdFiber_iff.mp hz with ⟨k, _, rfl⟩
    have h1 : (fun rc : Fin p × Fin q ↦ twoPrimeCoord p q x₀ rc.1 rc.2)
        (⟨(r.val + k) % p, Nat.mod_lt _ hp.pos⟩, c) =
        (fun rc : Fin p × Fin q ↦ twoPrimeCoord p q x₀ rc.1 rc.2) (r', c') := by
      dsimp only; rw [← hsum, vadd_eq_add]
      simp only [twoPrimeCoord, Nat.cast_add, mul_div_prime_mod_eq hpN]; push_cast; ring
    exact (congrArg Prod.snd (twoPrimeCoord_injective hpq hN x₀ h1)).symm
  · subst hc; set k := (r'.val + p - r.val) % p
    refine Finset.mem_vadd_finset.mpr ⟨_, mem_stdFiber_iff.mpr ⟨k, Nat.mod_lt _ hp.pos, rfl⟩, ?_⟩
    rw [vadd_eq_add, mul_div_prime_mod_eq hpN]
    have hadd := add_sub_mul_div_prime hpN (b := r'.val) r.isLt
    calc twoPrimeCoord p q x₀ r c' + (((r'.val + p - r.val) * (N / p) : ℕ) : ZMod N)
        = x₀ + (((r.val * (N / p) : ℕ) : ZMod N) + (((r'.val + p - r.val) * (N / p) : ℕ) : ZMod N))
            + ((c'.val * (N / q) : ℕ) : ZMod N) := by simp only [twoPrimeCoord, Nat.cast_add]; ring
      _ = twoPrimeCoord p q x₀ r' c' := by rw [hadd]; simp only [twoPrimeCoord, Nat.cast_add]; ring

private lemma twoPrimeCoord_mem_grid_div_right_iff {N p q : ℕ} [NeZero N] (hpq : p ≠ q)
    (hN : N.primeFactors = {p, q}) (x₀ : ZMod N) (r r' : Fin p) (c c' : Fin q) :
    twoPrimeCoord p q x₀ r' c' ∈ grid (twoPrimeCoord p q x₀ r c) (N / q) ↔ r' = r := by
  have hswap : ∀ (a : Fin p) (b : Fin q),
      twoPrimeCoord p q x₀ a b = twoPrimeCoord q p x₀ b a := fun a b ↦ by
    simp only [twoPrimeCoord, add_comm (a.val * (N / p))]
  rw [hswap r' c', hswap r c]
  exact twoPrimeCoord_mem_grid_div_left_iff hpq.symm (by rw [hN, Finset.pair_comm]) x₀ c c' r r'

private lemma twoPrime_rect_eq {N p q : ℕ} [NeZero N] (hpq : p ≠ q)
    (hN : N.primeFactors = {p, q}) {w : ZMod N → ℤ} (hnull : IsCuboidNull N w)
    (x₀ : ZMod N) (r₁ r₂ : Fin p) (c₁ c₂ : Fin q) :
    w (twoPrimeCoord p q x₀ r₁ c₁) + w (twoPrimeCoord p q x₀ r₂ c₂) =
      w (twoPrimeCoord p q x₀ r₁ c₂) + w (twoPrimeCoord p q x₀ r₂ c₁) := by
  set ep : ZMod N := ((N / p : ℕ) : ZMod N); set eq_ : ZMod N := ((N / q : ℕ) : ZMod N)
  let g (r c : ℕ) : ℤ := w (x₀ + (r : ZMod N) * ep + (c : ZMod N) * eq_)
  have hunit : ∀ r c : ℕ, g r c - g (r + 1) c - g r (c + 1) + g (r + 1) (c + 1) = 0 := fun r c ↦ by
    set z : ZMod N := x₀ + (r : ZMod N) * ep + (c : ZMod N) * eq_
    have h0 := (isCuboidNull_iff_forall_canonicalStep w).mp hnull z
    rw [hN, cuboidEval_singleton_zero_pair w hpq] at h0
    have hpt : ∀ dr dc : ℕ, z + (dr : ZMod N) * ep + (dc : ZMod N) * eq_ =
        x₀ + ((r + dr : ℕ) : ZMod N) * ep + ((c + dc : ℕ) : ZMod N) * eq_ := fun _ _ ↦ by
      simp only [z]; push_cast; ring
    have h1 := hpt 0 0; have h2 := hpt 1 0; have h3 := hpt 0 1; have h4 := hpt 1 1
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul] at h1 h2 h3 h4
    dsimp only [g]; rw [← h1, ← h2, ← h3, ← h4]; dsimp only [ep, eq_]; omega
  have hcoord : ∀ (r : Fin p) (c : Fin q), g r.val c.val = w (twoPrimeCoord p q x₀ r c) :=
    fun r c ↦ by dsimp only [g, ep, eq_, twoPrimeCoord]; congr 1; push_cast; ring
  simpa only [hcoord] using rect_eq_of_unit_rect g hunit r₁.val r₂.val c₁.val c₂.val

/-- **Two-Prime Nonnegative Fiber Decomposition (de Bruijn–Lam–Leung)**: if $N$ has exactly two
distinct prime factors $p \ne q$ and $w \colon \mathbb{Z}/N\mathbb{Z} \to \mathbb{Z}$ is
nonnegative, then $\Phi_N(X) \mid W(X)$ if and only if $w$ is a nonnegative integer linear
combination of standard $p$-fiber and $q$-fiber indicator weights. -/
theorem cyclotomic_dvd_maskPoly_iff_nonneg_fiber_decomp {N p q : ℕ} [NeZero N] (hpq : p ≠ q)
    (hN : N.primeFactors = {p, q}) (w : ZMod N → ℤ) (hw : ∀ x : ZMod N, 0 ≤ w x) :
    Polynomial.cyclotomic N ℤ ∣ maskPoly w ↔
      ∃ c_p c_q : ZMod N → ℕ,
        w = (∑ a : ZMod N, (c_p a : ℤ) • setWeight (a +ᵥ stdFiber (M := N) p)) +
          (∑ b : ZMod N, (c_q b : ℤ) • setWeight (b +ᵥ stdFiber (M := N) q)) := by
  classical
  have hp_mem : p ∈ N.primeFactors := by rw [hN]; simp
  have hq_mem : q ∈ N.primeFactors := by rw [hN]; simp
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hpN : p ∣ N := Nat.dvd_of_mem_primeFactors hp_mem
  have hqN : q ∣ N := Nat.dvd_of_mem_primeFactors hq_mem
  refine ⟨fun hcyc ↦ ?_, fun ⟨c_p, c_q, hw_eq⟩ ↦ ?_⟩
  · have hnull := (cyclotomic_dvd_maskPoly_iff_isCuboidNull dvd_rfl w).mp hcyc
    have hgrid : ∀ x₀ : ZMod N, ∃ cp cq : ZMod N → ℕ, ∀ x : ZMod N,
        (if x ∈ grid x₀ (topGridStep N) then w x else 0) =
          (∑ a : ZMod N, (cp a : ℤ) * setWeight (a +ᵥ stdFiber (M := N) p) x) +
            (∑ b : ZMod N, (cq b : ℤ) * setWeight (b +ᵥ stdFiber (M := N) q) x) := by
      intro x₀
      let r₀ : Fin p := ⟨0, hp.pos⟩
      have : Nonempty (Fin q) := ⟨⟨0, hq.pos⟩⟩
      obtain ⟨c₀, _, hc₀_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin q))
        (fun c ↦ w (twoPrimeCoord p q x₀ r₀ c)) Finset.univ_nonempty
      let up (c : Fin q) : ℕ :=
        (w (twoPrimeCoord p q x₀ r₀ c) - w (twoPrimeCoord p q x₀ r₀ c₀)).toNat
      let uq (r : Fin p) : ℕ := (w (twoPrimeCoord p q x₀ r c₀)).toNat
      refine ⟨fun a ↦ ∑ c : Fin q, if a = twoPrimeCoord p q x₀ r₀ c then up c else 0,
        fun b ↦ ∑ r : Fin p, if b = twoPrimeCoord p q x₀ r c₀ then uq r else 0, fun x ↦ ?_⟩
      have hsp : (∑ a : ZMod N,
          ((∑ c : Fin q, if a = twoPrimeCoord p q x₀ r₀ c then up c else 0 : ℕ) : ℤ) *
            setWeight (a +ᵥ stdFiber (M := N) p) x) =
          ∑ c : Fin q,
            (up c : ℤ) * setWeight (twoPrimeCoord p q x₀ r₀ c +ᵥ stdFiber (M := N) p) x := by
        simp only [Nat.cast_sum, Finset.sum_mul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_
        simp only [apply_ite (Nat.cast (R := ℤ)), Nat.cast_zero, ite_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hsq : (∑ b : ZMod N,
          ((∑ r : Fin p, if b = twoPrimeCoord p q x₀ r c₀ then uq r else 0 : ℕ) : ℤ) *
            setWeight (b +ᵥ stdFiber (M := N) q) x) =
          ∑ r : Fin p,
            (uq r : ℤ) * setWeight (twoPrimeCoord p q x₀ r c₀ +ᵥ stdFiber (M := N) q) x := by
        simp only [Nat.cast_sum, Finset.sum_mul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [apply_ite (Nat.cast (R := ℤ)), Nat.cast_zero, ite_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsp, hsq]
      by_cases hx : x ∈ grid x₀ (topGridStep N)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h]
        obtain ⟨r, c, rfl⟩ := twoPrimeCoord_surjective hpq hN x₀ x hx
        have h1 : (∑ c' : Fin q, (up c' : ℤ) *
            setWeight (twoPrimeCoord p q x₀ r₀ c' +ᵥ stdFiber (M := N) p)
              (twoPrimeCoord p q x₀ r c)) =
            w (twoPrimeCoord p q x₀ r₀ c) - w (twoPrimeCoord p q x₀ r₀ c₀) := by
          rw [Finset.sum_eq_single c]
          · have hm : twoPrimeCoord p q x₀ r c ∈
                twoPrimeCoord p q x₀ r₀ c +ᵥ stdFiber (M := N) p := by
              rw [vadd_stdFiber_eq_grid hp hpN]
              exact (twoPrimeCoord_mem_grid_div_left_iff hpq hN x₀ r₀ r c c).mpr rfl
            have hle := hc₀_min c (Finset.mem_univ c)
            simp only [up, setWeight_apply, hm, ↓reduceIte, mul_one]
            exact Int.toNat_of_nonneg (by omega)
          · intro c' _ hc'
            have hnot : twoPrimeCoord p q x₀ r c ∉
                twoPrimeCoord p q x₀ r₀ c' +ᵥ stdFiber (M := N) p := by
              rw [vadd_stdFiber_eq_grid hp hpN,
                twoPrimeCoord_mem_grid_div_left_iff hpq hN x₀ r₀ r c' c]; exact hc'.symm
            simp [setWeight_apply, hnot]
          · exact fun h ↦ absurd (Finset.mem_univ c) h
        have h2 : (∑ r' : Fin p, (uq r' : ℤ) *
            setWeight (twoPrimeCoord p q x₀ r' c₀ +ᵥ stdFiber (M := N) q)
              (twoPrimeCoord p q x₀ r c)) =
            w (twoPrimeCoord p q x₀ r c₀) := by
          rw [Finset.sum_eq_single r]
          · have hm : twoPrimeCoord p q x₀ r c ∈
                twoPrimeCoord p q x₀ r c₀ +ᵥ stdFiber (M := N) q := by
              rw [vadd_stdFiber_eq_grid hq hqN]
              exact (twoPrimeCoord_mem_grid_div_right_iff hpq hN x₀ r r c₀ c).mpr rfl
            simp only [uq, setWeight_apply, hm, ↓reduceIte, mul_one]
            exact Int.toNat_of_nonneg (hw _)
          · intro r' _ hr'
            have hnot : twoPrimeCoord p q x₀ r c ∉
                twoPrimeCoord p q x₀ r' c₀ +ᵥ stdFiber (M := N) q := by
              rw [vadd_stdFiber_eq_grid hq hqN,
                twoPrimeCoord_mem_grid_div_right_iff hpq hN x₀ r' r c₀ c]; exact hr'.symm
            simp [setWeight_apply, hnot]
          · exact fun h ↦ absurd (Finset.mem_univ r) h
        rw [h1, h2]; have := twoPrime_rect_eq hpq hN hnull x₀ r r₀ c c₀; omega
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx]
        have h1 : (∑ c : Fin q, (up c : ℤ) *
            setWeight (twoPrimeCoord p q x₀ r₀ c +ᵥ stdFiber (M := N) p) x) = 0 :=
          Finset.sum_eq_zero fun c _ ↦ by
            have hnot : x ∉ twoPrimeCoord p q x₀ r₀ c +ᵥ stdFiber (M := N) p := fun hmem ↦ hx <|
              grid_div_subset_topGridStep hp_mem (twoPrimeCoord_mem_grid hN x₀ r₀ c)
                (vadd_stdFiber_eq_grid hp hpN _ ▸ hmem)
            simp [setWeight_apply, hnot]
        have h2 : (∑ r : Fin p, (uq r : ℤ) *
            setWeight (twoPrimeCoord p q x₀ r c₀ +ᵥ stdFiber (M := N) q) x) = 0 :=
          Finset.sum_eq_zero fun r _ ↦ by
            have hnot : x ∉ twoPrimeCoord p q x₀ r c₀ +ᵥ stdFiber (M := N) q := fun hmem ↦ hx <|
              grid_div_subset_topGridStep hq_mem (twoPrimeCoord_mem_grid hN x₀ r c₀)
                (vadd_stdFiber_eq_grid hq hqN _ ▸ hmem)
            simp [setWeight_apply, hnot]
        rw [h1, h2, add_zero]
    choose cp_t cq_t hcpq using fun t : ℕ ↦ hgrid (t : ZMod N)
    set D := topGridStep N
    have hDN : D ∣ N := topGridStep_dvd N
    have hD_pos : 0 < D := Nat.pos_of_dvd_of_pos hDN (NeZero.pos N)
    have hD_le : D ≤ N := Nat.le_of_dvd (NeZero.pos N) hDN
    refine ⟨fun a ↦ ∑ t ∈ Finset.range D, cp_t t a, fun b ↦ ∑ t ∈ Finset.range D, cq_t t b, ?_⟩
    ext x
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.range D),
      ← Finset.sum_add_distrib, Finset.sum_congr rfl fun t _ ↦ (hcpq t x).symm,
      Finset.sum_eq_single (x.val % D)]
    · have hm : x ∈ grid ((x.val % D : ℕ) : ZMod N) D := by
        rw [mem_grid_iff_mod_eq hDN, ZMod.val_natCast_of_lt ((Nat.mod_lt _ hD_pos).trans_le hD_le),
          Nat.mod_eq_of_lt (Nat.mod_lt _ hD_pos)]
      simp [hm]
    · intro t ht hne
      have hnot : x ∉ grid (t : ZMod N) D := by
        have hlt := Finset.mem_range.mp ht
        rw [mem_grid_iff_mod_eq hDN, ZMod.val_natCast_of_lt (hlt.trans_le hD_le),
          Nat.mod_eq_of_lt hlt]; exact hne.symm
      simp [hnot]
    · exact fun h ↦ absurd (Finset.mem_range.mpr (Nat.mod_lt _ hD_pos)) h
  · rw [cyclotomic_dvd_maskPoly_iff_mem_span_stdFiber dvd_rfl, inducedWeight_self_eq, hw_eq]
    exact Submodule.add_mem _ (mem_span_stdFiber_of_nonneg_sum hp_mem c_p)
      (mem_span_stdFiber_of_nonneg_sum hq_mem c_q)

/-- **Two-Prime $\{0, c_0\}$-Grid Fibering**: if $N$ has exactly two prime factors $p \ne q$,
$\Phi_N(X) \mid W(X)$, and $w$ takes values in $\{0, c_0\}$ ($c_0 > 0$) on a $D(N)$-grid
$\Lambda(x_0, D(N))$, then the support of $w$ on that grid is top-fibered in direction $p$ or
direction $q$. -/
theorem isTopFibered_or_of_cyclotomic_dvd_two_primes {N p q c₀ : ℕ} [NeZero N] (hpq : p ≠ q)
    (hN : N.primeFactors = {p, q}) (hc₀ : 0 < c₀) (w : ZMod N → ℤ) (x₀ : ZMod N)
    (hw : Polynomial.cyclotomic N ℤ ∣ maskPoly w)
    (hvals : ∀ x ∈ grid x₀ (topGridStep N), w x = 0 ∨ w x = (c₀ : ℤ)) :
    IsTopFibered p ((grid x₀ (topGridStep N)).filter fun x ↦ w x ≠ 0) ∨
      IsTopFibered q ((grid x₀ (topGridStep N)).filter fun x ↦ w x ≠ 0) := by
  have hp_mem : p ∈ N.primeFactors := by rw [hN]; simp
  have hq_mem : q ∈ N.primeFactors := by rw [hN]; simp
  have hnull := (cyclotomic_dvd_maskPoly_iff_isCuboidNull dvd_rfl w).mp hw
  rcases const_left_or_const_right_of_two_val
      (fun (r : Fin p) (c : Fin q) ↦ w (twoPrimeCoord p q x₀ r c)) (Int.natCast_pos.mpr hc₀)
      (fun r c ↦ hvals _ (twoPrimeCoord_mem_grid hN x₀ r c))
      (fun r₁ r₂ c₁ c₂ ↦ twoPrime_rect_eq hpq hN hnull x₀ r₁ r₂ c₁ c₂) with hcp | hcq
  · left; refine isTopFibered_iff.mpr fun x hx y hy ↦ ?_
    rcases Finset.mem_filter.mp hx with ⟨hxg, hxw⟩
    have hyg := grid_div_subset_topGridStep hp_mem hxg hy
    obtain ⟨r, c, rfl⟩ := twoPrimeCoord_surjective hpq hN x₀ x hxg
    obtain ⟨r', c', rfl⟩ := twoPrimeCoord_surjective hpq hN x₀ y hyg
    have hc_eq := (twoPrimeCoord_mem_grid_div_left_iff hpq hN x₀ r r' c c').mp hy
    subst hc_eq; exact Finset.mem_filter.mpr ⟨hyg, by rwa [hcp r' r c']⟩
  · right; refine isTopFibered_iff.mpr fun x hx y hy ↦ ?_
    rcases Finset.mem_filter.mp hx with ⟨hxg, hxw⟩
    have hyg := grid_div_subset_topGridStep hq_mem hxg hy
    obtain ⟨r, c, rfl⟩ := twoPrimeCoord_surjective hpq hN x₀ x hxg
    obtain ⟨r', c', rfl⟩ := twoPrimeCoord_surjective hpq hN x₀ y hyg
    have hr_eq := (twoPrimeCoord_mem_grid_div_right_iff hpq hN x₀ r r' c c').mp hy
    subst hr_eq; exact Finset.mem_filter.mpr ⟨hyg, by rwa [hcq r' c' c]⟩

/-- **Scale-$N$ Two-Prime Grid Fibering**: let $N \mid M$ have exactly two distinct prime factors
$p \ne q$, and let $A \subseteq \mathbb{Z}/M\mathbb{Z}$ satisfy $\Phi_N(X) \mid A(X)$. If the
induced weight $A^N$ takes values in $\{0, c_0\}$ ($c_0 > 0$) on the projected grid
$\Lambda(x_0 \bmod N, D(N))$, then $A \cap \Lambda(x_0, D(N))$ is $N$-fibered of multiplicity $c_0$
in direction $p$ or direction $q$. -/
theorem isNFiberedWithMult_or_of_cyclotomic_dvd_two_primes {M N p q c₀ : ℕ} [NeZero M] [NeZero N]
    (hNM : N ∣ M) (hpq : p ≠ q) (hN : N.primeFactors = {p, q}) (hc₀ : 0 < c₀)
    (A : Finset (ZMod M)) (x₀ : ZMod M) (hA : Polynomial.cyclotomic N ℤ ∣ setMaskPoly A)
    (hvals : ∀ y ∈ grid (x₀.val : ZMod N) (topGridStep N),
      inducedWeight N (setWeight A) y = 0 ∨ inducedWeight N (setWeight A) y = (c₀ : ℤ)) :
    IsNFiberedWithMult N p c₀ (A ∩ grid x₀ (topGridStep N)) ∨
      IsNFiberedWithMult N q c₀ (A ∩ grid x₀ (topGridStep N)) := by
  have hp : p.Prime := Nat.prime_of_mem_primeFactors (by rw [hN]; simp)
  have hq : q.Prime := Nat.prime_of_mem_primeFactors (by rw [hN]; simp)
  have hpN : p ∣ N := Nat.dvd_of_mem_primeFactors (by rw [hN]; simp)
  have hqN : q ∣ N := Nat.dvd_of_mem_primeFactors (by rw [hN]; simp)
  have hcyc : Polynomial.cyclotomic N ℤ ∣
      maskPoly (inducedWeight N (setWeight (A ∩ grid x₀ (topGridStep N)))) := by
    rw [cyclotomic_dvd_maskPoly_inducedWeight_iff hNM dvd_rfl, ← setMaskPoly_eq_maskPoly]
    exact (cyclotomic_dvd_setMaskPoly_iff_forall_grid_topGridStep hNM A).mp hA x₀
  have hvals' : ∀ y ∈ grid (x₀.val : ZMod N) (topGridStep N),
      inducedWeight N (setWeight (A ∩ grid x₀ (topGridStep N))) y = 0 ∨
        inducedWeight N (setWeight (A ∩ grid x₀ (topGridStep N))) y = (c₀ : ℤ) := fun y hy ↦ by
    rw [inducedWeight_inter_grid_topGridStep hNM, ite_eq_left_iff.mpr fun h ↦ absurd hy h]
    exact hvals y hy
  rcases isTopFibered_or_of_cyclotomic_dvd_two_primes hpq hN hc₀ _ (x₀.val : ZMod N) hcyc hvals'
    with htop_p | htop_q
  · exact Or.inl (isNFiberedWithMult_of_topFibered_support hNM hp hpN hc₀ A x₀ hvals htop_p)
  · exact Or.inr (isNFiberedWithMult_of_topFibered_support hNM hq hqN hc₀ A x₀ hvals htop_q)

/-- **Top-Scale Two-Prime Set Fibering**: if $M$ has exactly two distinct prime factors $p \ne q$
and $A \subseteq \mathbb{Z}/M\mathbb{Z}$ satisfies $\Phi_M(X) \mid A(X)$, then on every
$D(M)$-grid, $A \cap \Lambda(x_0, D(M))$ is top-fibered in direction $p$ or direction $q$. -/
theorem isTopFibered_or_of_cyclotomic_dvd_two_primes_set {M p q : ℕ} [NeZero M] (hpq : p ≠ q)
    (hM : M.primeFactors = {p, q}) (A : Finset (ZMod M)) (x₀ : ZMod M)
    (hA : Polynomial.cyclotomic M ℤ ∣ setMaskPoly A) :
    IsTopFibered p (A ∩ grid x₀ (topGridStep M)) ∨
      IsTopFibered q (A ∩ grid x₀ (topGridStep M)) := by
  have hp : p.Prime := Nat.prime_of_mem_primeFactors (by rw [hM]; simp)
  have hq : q.Prime := Nat.prime_of_mem_primeFactors (by rw [hM]; simp)
  have hpM : p ∣ M := Nat.dvd_of_mem_primeFactors (by rw [hM]; simp)
  have hqM : q ∣ M := Nat.dvd_of_mem_primeFactors (by rw [hM]; simp)
  rcases isNFiberedWithMult_or_of_cyclotomic_dvd_two_primes dvd_rfl hpq hM Nat.one_pos A x₀ hA
      (fun y _ ↦ by rw [inducedWeight_self, setWeight_apply]; by_cases h : y ∈ A <;> simp [h])
    with hp_fib | hq_fib
  · exact Or.inl ((isNFiberedWithMult_self_one_iff_isTopFibered hp hpM _).mp hp_fib)
  · exact Or.inr ((isNFiberedWithMult_self_one_iff_isTopFibered hq hqM _).mp hq_fib)

end TwoPrimeDecomp

/-! ### Three-Prime Box Coordinates and 3D Cuboid Identity -/

section ThreePrimeCoord

private def threePrimeCoord {N : ℕ} (p_i p_j p_k : ℕ) (x₀ : ZMod N)
    (a : Fin p_i) (b : Fin p_j) (c : Fin p_k) : ZMod N :=
  x₀ + ((a.val * (N / p_i) + b.val * (N / p_j) + c.val * (N / p_k) : ℕ) : ZMod N)

private lemma threePrimeCoord_mem_grid {N p_i p_j p_k : ℕ} [NeZero N]
    (hN : N.primeFactors = {p_i, p_j, p_k}) (x₀ : ZMod N)
    (a : Fin p_i) (b : Fin p_j) (c : Fin p_k) :
    threePrimeCoord p_i p_j p_k x₀ a b c ∈ grid x₀ (topGridStep N) := by
  rcases topGridStep_dvd_div_of_mem_primeFactors (by rw [hN]; simp : p_i ∈ N.primeFactors)
    with ⟨ki, hki⟩
  rcases topGridStep_dvd_div_of_mem_primeFactors (by rw [hN]; simp : p_j ∈ N.primeFactors)
    with ⟨kj, hkj⟩
  rcases topGridStep_dvd_div_of_mem_primeFactors (by rw [hN]; simp : p_k ∈ N.primeFactors)
    with ⟨kk, hkk⟩
  refine mem_grid_iff.mpr ⟨((a.val * ki + b.val * kj + c.val * kk : ℕ) : ZMod N), ?_⟩
  simp only [threePrimeCoord, hki, hkj, hkk]; push_cast; ring

private lemma threePrimeCoord_injective {N p_i p_j p_k : ℕ} [NeZero N]
    (hij : p_i ≠ p_j) (hik : p_i ≠ p_k) (hjk : p_j ≠ p_k)
    (hN : N.primeFactors = {p_i, p_j, p_k}) (x₀ : ZMod N) :
    Function.Injective (fun t : Fin p_i × Fin p_j × Fin p_k ↦
      threePrimeCoord p_i p_j p_k x₀ t.1 t.2.1 t.2.2) := by
  classical
  intro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ heq; simp only [threePrimeCoord, add_right_inj] at heq
  let f₁ (s : ℕ) : ℕ := if s = p_i then a₁.val else if s = p_j then b₁.val else c₁.val
  let f₂ (s : ℕ) : ℕ := if s = p_i then a₂.val else if s = p_j then b₂.val else c₂.val
  have hi_not : p_i ∉ ({p_j, p_k} : Finset ℕ) := by simp [hij, hik]
  have hsum : (∑ s ∈ ({p_i, p_j, p_k} : Finset ℕ), ((f₁ s * (N / s) : ℕ) : ZMod N)) =
      ∑ s ∈ ({p_i, p_j, p_k} : Finset ℕ), ((f₂ s * (N / s) : ℕ) : ZMod N) := by
    rw [Finset.sum_insert hi_not, Finset.sum_pair hjk,
      Finset.sum_insert hi_not, Finset.sum_pair hjk]
    simp only [f₁, f₂, ↓reduceIte, hij.symm, hik.symm, hjk.symm]
    simpa [Nat.cast_add, add_assoc] using heq
  have hlt : ∀ (a : Fin p_i) (b : Fin p_j) (c : Fin p_k),
      ∀ s ∈ ({p_i, p_j, p_k} : Finset ℕ),
        (if s = p_i then a.val else if s = p_j then b.val else c.val) < s := fun a b c s hs ↦ by
    rcases Finset.mem_insert.mp hs with rfl | hs'
    · simp [a.isLt]
    · rcases Finset.mem_insert.mp hs' with rfl | hs''
      · simp [hij.symm, b.isLt]
      · rw [Finset.mem_singleton.mp hs'']; simp [hik.symm, hjk.symm, c.isLt]
  have hfeq := eq_of_sum_mul_div_prime_eq (hN ▸ Finset.Subset.rfl)
    (hlt a₁ b₁ c₁) (hlt a₂ b₂ c₂) hsum
  exact Prod.ext (Fin.ext (by simpa [f₁, f₂] using hfeq p_i (by simp)))
    (Prod.ext (Fin.ext (by simpa [f₁, f₂, hij.symm] using hfeq p_j (by simp)))
      (Fin.ext (by simpa [f₁, f₂, hik.symm, hjk.symm] using hfeq p_k (by simp))))

private lemma threePrimeCoord_surjective {N p_i p_j p_k : ℕ} [NeZero N]
    (hij : p_i ≠ p_j) (hik : p_i ≠ p_k) (hjk : p_j ≠ p_k)
    (hN : N.primeFactors = {p_i, p_j, p_k}) (x₀ : ZMod N) :
    ∀ x ∈ grid x₀ (topGridStep N),
      ∃ a : Fin p_i, ∃ b : Fin p_j, ∃ c : Fin p_k, threePrimeCoord p_i p_j p_k x₀ a b c = x := by
  classical
  have hi_not : p_i ∉ ({p_j, p_k} : Finset ℕ) := by simp [hij, hik]
  set img := (Finset.univ : Finset (Fin p_i × Fin p_j × Fin p_k)).image
    fun t ↦ threePrimeCoord p_i p_j p_k x₀ t.1 t.2.1 t.2.2
  have heq : img = grid x₀ (topGridStep N) := Finset.eq_of_subset_of_card_le
    (fun _ hx ↦ let ⟨⟨a, b, c⟩, _, h⟩ := Finset.mem_image.mp hx
      h ▸ threePrimeCoord_mem_grid hN x₀ a b c)
    (by rw [Finset.card_image_of_injective _ (threePrimeCoord_injective hij hik hjk hN x₀),
      Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin, card_grid_topGridStep, hN, Finset.prod_insert hi_not, Finset.prod_pair hjk])
  intro x hx; rcases Finset.mem_image.mp (heq.symm ▸ hx) with ⟨⟨a, b, c⟩, _, h⟩; exact ⟨a, b, c, h⟩

private lemma threePrimeCoord_mem_grid_div_j_iff {N p_i p_j p_k : ℕ} [NeZero N]
    (hij : p_i ≠ p_j) (hik : p_i ≠ p_k) (hjk : p_j ≠ p_k)
    (hN : N.primeFactors = {p_i, p_j, p_k}) (x₀ : ZMod N)
    (a a' : Fin p_i) (b b' : Fin p_j) (c c' : Fin p_k) :
    threePrimeCoord p_i p_j p_k x₀ a' b' c' ∈
        grid (threePrimeCoord p_i p_j p_k x₀ a b c) (N / p_j) ↔ a' = a ∧ c' = c := by
  have hpj : p_j.Prime := Nat.prime_of_mem_primeFactors (by rw [hN]; simp)
  have hjN : p_j ∣ N := Nat.dvd_of_mem_primeFactors (by rw [hN]; simp)
  rw [← vadd_stdFiber_eq_grid hpj hjN]
  refine ⟨fun hmem ↦ ?_, fun ⟨ha, hc⟩ ↦ ?_⟩
  · rcases Finset.mem_vadd_finset.mp hmem with ⟨_, hz, hsum⟩
    rcases mem_stdFiber_iff.mp hz with ⟨m, _, rfl⟩
    have h1 : (fun t : Fin p_i × Fin p_j × Fin p_k ↦
          threePrimeCoord p_i p_j p_k x₀ t.1 t.2.1 t.2.2)
        (a, ⟨(b.val + m) % p_j, Nat.mod_lt _ hpj.pos⟩, c) =
        (fun t : Fin p_i × Fin p_j × Fin p_k ↦
          threePrimeCoord p_i p_j p_k x₀ t.1 t.2.1 t.2.2) (a', b', c') := by
      dsimp only; rw [← hsum, vadd_eq_add]
      simp only [threePrimeCoord, Nat.cast_add, mul_div_prime_mod_eq hjN]; push_cast; ring
    have hinj := threePrimeCoord_injective hij hik hjk hN x₀ h1
    exact ⟨(congrArg Prod.fst hinj).symm, (congrArg (fun t ↦ t.2.2) hinj).symm⟩
  · subst ha; subst hc; set m := (b'.val + p_j - b.val) % p_j
    refine Finset.mem_vadd_finset.mpr ⟨_, mem_stdFiber_iff.mpr ⟨m, Nat.mod_lt _ hpj.pos, rfl⟩, ?_⟩
    rw [vadd_eq_add, mul_div_prime_mod_eq hjN]
    have hadd := add_sub_mul_div_prime hjN (b := b'.val) b.isLt
    calc threePrimeCoord p_i p_j p_k x₀ a' b c' +
            (((b'.val + p_j - b.val) * (N / p_j) : ℕ) : ZMod N)
        = x₀ + ((a'.val * (N / p_i) : ℕ) : ZMod N) + (((b.val * (N / p_j) : ℕ) : ZMod N) +
            (((b'.val + p_j - b.val) * (N / p_j) : ℕ) : ZMod N)) +
            ((c'.val * (N / p_k) : ℕ) : ZMod N) := by
          simp only [threePrimeCoord, Nat.cast_add]; ring
      _ = threePrimeCoord p_i p_j p_k x₀ a' b' c' := by
          rw [hadd]; simp only [threePrimeCoord, Nat.cast_add]; ring

private lemma threePrimeCoord_mem_grid_div_k_iff {N p_i p_j p_k : ℕ} [NeZero N]
    (hij : p_i ≠ p_j) (hik : p_i ≠ p_k) (hjk : p_j ≠ p_k)
    (hN : N.primeFactors = {p_i, p_j, p_k}) (x₀ : ZMod N)
    (a a' : Fin p_i) (b b' : Fin p_j) (c c' : Fin p_k) :
    threePrimeCoord p_i p_j p_k x₀ a' b' c' ∈
        grid (threePrimeCoord p_i p_j p_k x₀ a b c) (N / p_k) ↔ a' = a ∧ b' = b := by
  have hswap : ∀ (u : Fin p_i) (v : Fin p_j) (w : Fin p_k),
      threePrimeCoord p_i p_j p_k x₀ u v w = threePrimeCoord p_i p_k p_j x₀ u w v := fun u v w ↦ by
    simp only [threePrimeCoord, add_right_comm (u.val * (N / p_i))]
  rw [hswap a' b' c', hswap a b c]
  exact threePrimeCoord_mem_grid_div_j_iff hik hij hjk.symm
    (by rw [hN]; ext s; simp [or_comm]) x₀ a a' c c' b b'

private lemma threePrimeCoord_mem_plane_i_iff {N p_i p_j p_k : ℕ} [NeZero N]
    (hij : p_i ≠ p_j) (hik : p_i ≠ p_k)
    (hN : N.primeFactors = {p_i, p_j, p_k}) (x₀ : ZMod N)
    (a : Fin p_i) (b : Fin p_j) (c : Fin p_k) :
    threePrimeCoord p_i p_j p_k x₀ a b c ∈ plane p_i (N.factorization p_i) x₀ ↔ a.val = 0 := by
  have hpi_mem : p_i ∈ N.primeFactors := by rw [hN]; simp
  set α := N.factorization p_i
  rw [plane_def, grid_eq_filter_castHom x₀ (Nat.ordProj_dvd N p_i)]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, threePrimeCoord, map_add,
    add_eq_left, map_natCast]
  have hj0 : ((N / p_j : ℕ) : ZMod (p_i ^ α)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr
    (pow_fac_dvd_div_prime_of_ne hpi_mem (by rw [hN]; simp) hij)
  have hk0 : ((N / p_k : ℕ) : ZMod (p_i ^ α)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr
    (pow_fac_dvd_div_prime_of_ne hpi_mem (by rw [hN]; simp) hik)
  rw [show ((a.val * (N / p_i) + b.val * (N / p_j) + c.val * (N / p_k) : ℕ) : ZMod (p_i ^ α)) =
      ((a.val * (N / p_i) : ℕ) : ZMod (p_i ^ α)) by push_cast; rw [hj0, hk0]; ring,
    ZMod.natCast_eq_zero_iff, pow_fac_dvd_mul_div_prime_iff hpi_mem]
  exact ⟨fun hd ↦ Nat.eq_zero_of_dvd_of_lt hd a.isLt, fun h0 ↦ by rw [h0]; exact dvd_zero _⟩

private lemma threePrimeCoord_gcd_i {N p_i p_j p_k : ℕ} [NeZero N]
    (hN : N.primeFactors = {p_i, p_j, p_k}) (x₀ : ZMod N)
    {a₁ a₂ : Fin p_i} (ha : a₁ ≠ a₂) (b : Fin p_j) (c : Fin p_k) :
    Nat.gcd (threePrimeCoord p_i p_j p_k x₀ a₁ b c -
      threePrimeCoord p_i p_j p_k x₀ a₂ b c).val N = N / p_i := by
  have hpi : p_i.Prime := Nat.prime_of_mem_primeFactors (by rw [hN]; simp)
  have hiN : p_i ∣ N := Nat.dvd_of_mem_primeFactors (by rw [hN]; simp)
  have hgt : ∀ {u v : Fin p_i}, v.val < u.val → Nat.gcd (threePrimeCoord p_i p_j p_k x₀ u b c -
      threePrimeCoord p_i p_j p_k x₀ v b c).val N = N / p_i := fun {u v} hlt ↦ by
    set d := u.val - v.val
    have hdiff : threePrimeCoord p_i p_j p_k x₀ u b c -
        threePrimeCoord p_i p_j p_k x₀ v b c = ((d * (N / p_i) : ℕ) : ZMod N) :=
      sub_eq_of_eq_add <| by
        have hu : d * (N / p_i) + v.val * (N / p_i) = u.val * (N / p_i) := by
          rw [← add_mul, Nat.sub_add_cancel hlt.le]
        simp only [threePrimeCoord, ← hu]; push_cast; ring
    have hmul_lt : d * (N / p_i) < N :=
      (Nat.mul_lt_mul_of_pos_right (by omega : d < p_i)
        (Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hiN) hpi.pos)).trans_eq (Nat.mul_div_cancel' hiN)
    rw [hdiff, ZMod.val_natCast_of_lt hmul_lt]
    have hcop : Nat.Coprime d p_i :=
      (hpi.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
    calc Nat.gcd (d * (N / p_i)) N = Nat.gcd (d * (N / p_i)) (p_i * (N / p_i)) := by
          rw [Nat.mul_div_cancel' hiN]
      _ = Nat.gcd d p_i * (N / p_i) := Nat.gcd_mul_right d (N / p_i) p_i
      _ = N / p_i := by rw [hcop.gcd_eq_one, one_mul]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne ha) with hlt | hgt'
  · rw [gcd_val_sub_comm dvd_rfl]; exact hgt hlt
  · exact hgt hgt'

private lemma threePrime_slice_rect_eq {N p_i p_j p_k : ℕ} [NeZero N]
    (hij : p_i ≠ p_j) (hik : p_i ≠ p_k) (hjk : p_j ≠ p_k)
    (hN : N.primeFactors = {p_i, p_j, p_k}) {w : ZMod N → ℤ} (hnull : IsCuboidNull N w)
    (x₀ : ZMod N) (a₁ a₂ : Fin p_i) (b₁ b₂ : Fin p_j) (c₁ c₂ : Fin p_k) :
    w (threePrimeCoord p_i p_j p_k x₀ a₁ b₁ c₁) - w (threePrimeCoord p_i p_j p_k x₀ a₁ b₁ c₂) -
        w (threePrimeCoord p_i p_j p_k x₀ a₁ b₂ c₁) + w (threePrimeCoord p_i p_j p_k x₀ a₁ b₂ c₂) =
      w (threePrimeCoord p_i p_j p_k x₀ a₂ b₁ c₁) - w (threePrimeCoord p_i p_j p_k x₀ a₂ b₁ c₂) -
        w (threePrimeCoord p_i p_j p_k x₀ a₂ b₂ c₁) +
          w (threePrimeCoord p_i p_j p_k x₀ a₂ b₂ c₂) := by
  set ei : ZMod N := ((N / p_i : ℕ) : ZMod N)
  set ej : ZMod N := ((N / p_j : ℕ) : ZMod N)
  set ek : ZMod N := ((N / p_k : ℕ) : ZMod N)
  let g (a b c : ℕ) : ℤ :=
    w (x₀ + (a : ZMod N) * ei + (b : ZMod N) * ej + (c : ZMod N) * ek)
  let d2 (a b c : ℕ) : ℤ := g a b c - g a (b + 1) c - g a b (c + 1) + g a (b + 1) (c + 1)
  have hd2_step : ∀ a b c : ℕ, d2 a b c = d2 (a + 1) b c := fun a b c ↦ by
    set z : ZMod N := x₀ + (a : ZMod N) * ei + (b : ZMod N) * ej + (c : ZMod N) * ek
    have h0 := (isCuboidNull_iff_forall_canonicalStep w).mp hnull z
    rw [hN, cuboidEval_singleton_zero_triple w hij hik hjk] at h0
    have hpt : ∀ da db dc : ℕ,
        z + (da : ZMod N) * ei + (db : ZMod N) * ej + (dc : ZMod N) * ek =
          x₀ + ((a + da : ℕ) : ZMod N) * ei + ((b + db : ℕ) : ZMod N) * ej +
            ((c + dc : ℕ) : ZMod N) * ek := fun _ _ _ ↦ by simp only [z]; push_cast; ring
    have e0 := hpt 0 0 0; have ea := hpt 1 0 0; have eb := hpt 0 1 0; have ec := hpt 0 0 1
    have eab := hpt 1 1 0; have eac := hpt 1 0 1; have ebc := hpt 0 1 1; have eabc := hpt 1 1 1
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul]
      at e0 ea eb ec eab eac ebc eabc
    dsimp only [d2, g]; rw [← e0, ← ea, ← eb, ← ec, ← eab, ← eac, ← ebc, ← eabc]
    dsimp only [ei, ej, ek]; omega
  have hd2_const : ∀ a b c : ℕ, d2 a b c = d2 0 b c := fun a ↦ by
    induction a with
    | zero => intro _ _; rfl
    | succ a ih => intro b c; rw [← hd2_step, ih]
  have hrect := rect_eq_of_unit_rect (fun b c ↦ g a₁.val b c - g a₂.val b c)
    (fun b c ↦ by have h1 := hd2_const a₁.val b c; have h2 := hd2_const a₂.val b c
                  dsimp only [d2] at h1 h2; omega)
    b₁.val b₂.val c₁.val c₂.val
  have hcoord : ∀ (a : Fin p_i) (b : Fin p_j) (c : Fin p_k),
      g a.val b.val c.val = w (threePrimeCoord p_i p_j p_k x₀ a b c) := fun a b c ↦ by
    dsimp only [g, ei, ej, ek, threePrimeCoord]; congr 1; push_cast; ring
  simp only [hcoord] at hrect; omega

end ThreePrimeCoord

/-! ### Part B: Flat Cuboids and Parallel-Plane Transfer (Three Primes) -/

section ParallelPlaneTransfer

/-- On a fixed $p_i$-plane $P = \Pi(z, p_i^{v_{p_i}(M)})$ of a three-prime modulus $M$
($\mathrm{primeFactors}(M) = \{p_i, p_j, p_k\}$), if $A \cap P$ partitions into pairwise disjoint
$M$-fibers in directions $p_j$ and $p_k$, then on every $D(M)$-grid meeting $P$,
$A \cap P \cap \Lambda(x, D(M))$ is top-fibered in direction $p_j$ or direction $p_k$. -/
theorem isTopFibered_or_of_partition_two_directions_plane_inter_grid
    {M p_i p_j p_k : ℕ} [NeZero M] (hij : p_i ≠ p_j) (hik : p_i ≠ p_k) (hjk : p_j ≠ p_k)
    (hM : M.primeFactors = {p_i, p_j, p_k}) (A : Finset (ZMod M)) (z : ZMod M)
    (Fs : Finset (Finset (ZMod M)))
    (hdisj : (Fs : Set (Finset (ZMod M))).PairwiseDisjoint id)
    (hfib : ∀ F ∈ Fs, ∃ a : ZMod M,
      F = a +ᵥ stdFiber (M := M) p_j ∨ F = a +ᵥ stdFiber (M := M) p_k)
    (hpart : A ∩ plane p_i (M.factorization p_i) z = Fs.biUnion id) :
    ∀ x ∈ plane p_i (M.factorization p_i) z,
      IsTopFibered p_j (A ∩ plane p_i (M.factorization p_i) z ∩ grid x (topGridStep M)) ∨
        IsTopFibered p_k (A ∩ plane p_i (M.factorization p_i) z ∩ grid x (topGridStep M)) := by
  have hpj_mem : p_j ∈ M.primeFactors := by rw [hM]; simp
  have hpk_mem : p_k ∈ M.primeFactors := by rw [hM]; simp
  have hpj : p_j.Prime := Nat.prime_of_mem_primeFactors hpj_mem
  have hpk : p_k.Prime := Nat.prime_of_mem_primeFactors hpk_mem
  have hjM : p_j ∣ M := Nat.dvd_of_mem_primeFactors hpj_mem
  have hkM : p_k ∣ M := Nat.dvd_of_mem_primeFactors hpk_mem
  intro x hxP
  set P := plane p_i (M.factorization p_i) z; set S := A ∩ P ∩ grid x (topGridStep M)
  have hP_eq : P = plane p_i (M.factorization p_i) x := by
    simp only [P, plane_def]; exact (grid_eq_of_mem (Nat.ordProj_dvd M p_i) hxP).symm
  have hF_sub : ∀ {F : Finset (ZMod M)} {s : ZMod M}, F ∈ Fs → s ∈ F → s ∈ S → F ⊆ S :=
    fun {F s} hF hsF hsS y hyF ↦ by
      refine Finset.mem_inter.mpr ⟨(hpart ▸ Finset.subset_biUnion_of_mem id hF) hyF, ?_⟩
      rcases hfib F hF with ⟨a, rfl | rfl⟩
      · rw [vadd_stdFiber_eq_grid hpj hjM] at hsF hyF
        exact grid_div_subset_topGridStep hpj_mem (Finset.mem_inter.mp hsS).2
          (grid_eq_of_mem (Nat.div_dvd_of_dvd hjM) hsF ▸ hyF)
      · rw [vadd_stdFiber_eq_grid hpk hkM] at hsF hyF
        exact grid_div_subset_topGridStep hpk_mem (Finset.mem_inter.mp hsS).2
          (grid_eq_of_mem (Nat.div_dvd_of_dvd hkM) hsF ▸ hyF)
  by_contra hnot; push Not at hnot; rcases hnot with ⟨hnj, hnk⟩
  rw [isTopFibered_iff] at hnj hnk; push Not at hnj hnk
  rcases hnj with ⟨s₁, hs₁S, hs₁_not⟩
  rcases Finset.mem_biUnion.mp (hpart ▸ (Finset.mem_inter.mp hs₁S).1) with ⟨F₁, hF₁, hs₁F₁⟩
  rcases hfib F₁ hF₁ with ⟨a₁, hF₁_eq | hF₁_eq⟩
  · exact hs₁_not (by
      have hsub := hF_sub hF₁ hs₁F₁ hs₁S
      rw [hF₁_eq, vadd_stdFiber_eq_grid hpj hjM] at hs₁F₁ hsub
      rwa [grid_eq_of_mem (Nat.div_dvd_of_dvd hjM) hs₁F₁])
  · rcases hnk with ⟨s₂, hs₂S, hs₂_not⟩
    rcases Finset.mem_biUnion.mp (hpart ▸ (Finset.mem_inter.mp hs₂S).1) with ⟨F₂, hF₂, hs₂F₂⟩
    rcases hfib F₂ hF₂ with ⟨a₂, hF₂_eq | hF₂_eq⟩
    · obtain ⟨u₁, b₁, c₁, hs₁_eq⟩ :=
        threePrimeCoord_surjective hij hik hjk hM x s₁ (Finset.mem_inter.mp hs₁S).2
      obtain ⟨u₂, b₂, c₂, hs₂_eq⟩ :=
        threePrimeCoord_surjective hij hik hjk hM x s₂ (Finset.mem_inter.mp hs₂S).2
      have hu₁ := (threePrimeCoord_mem_plane_i_iff hij hik hM x u₁ b₁ c₁).mp
        (hP_eq ▸ hs₁_eq ▸ (Finset.mem_inter.mp (Finset.mem_inter.mp hs₁S).1).2)
      have hu₂ := (threePrimeCoord_mem_plane_i_iff hij hik hM x u₂ b₂ c₂).mp
        (hP_eq ▸ hs₂_eq ▸ (Finset.mem_inter.mp (Finset.mem_inter.mp hs₂S).1).2)
      have hu_eq : u₁ = u₂ := Fin.ext (hu₁.trans hu₂.symm)
      set y := threePrimeCoord p_i p_j p_k x u₁ b₁ c₂
      have hyF₁ : y ∈ F₁ := by
        rw [hF₁_eq, vadd_stdFiber_eq_grid hpk hkM] at hs₁F₁ ⊢
        rw [← grid_eq_of_mem (Nat.div_dvd_of_dvd hkM) hs₁F₁, ← hs₁_eq]
        exact (threePrimeCoord_mem_grid_div_k_iff hij hik hjk hM x u₁ u₁ b₁ b₁ c₁ c₂).mpr ⟨rfl, rfl⟩
      have hyF₂ : y ∈ F₂ := by
        rw [hF₂_eq, vadd_stdFiber_eq_grid hpj hjM] at hs₂F₂ ⊢
        rw [← grid_eq_of_mem (Nat.div_dvd_of_dvd hjM) hs₂F₂, ← hs₂_eq, ← hu_eq]
        exact (threePrimeCoord_mem_grid_div_j_iff hij hik hjk hM x u₁ u₁ b₂ b₁ c₂ c₂).mpr ⟨rfl, rfl⟩
      have hF_eq : F₁ = F₂ := by
        by_contra hne; exact Finset.disjoint_left.mp (hdisj hF₁ hF₂ hne) hyF₁ hyF₂
      have hcard := congrArg Finset.card hF_eq
      rw [hF₁_eq, hF₂_eq, Finset.card_vadd_finset, Finset.card_vadd_finset,
        card_stdFiber hpk hkM, card_stdFiber hpj hjM] at hcard
      exact hjk hcard.symm
    · exact hs₂_not (by
        have hsub := hF_sub hF₂ hs₂F₂ hs₂S
        rw [hF₂_eq, vadd_stdFiber_eq_grid hpk hkM] at hs₂F₂ hsub
        rwa [grid_eq_of_mem (Nat.div_dvd_of_dvd hkM) hs₂F₂])

private lemma isTopFibered_j_plane_inter_grid_of_const_b
    {M p_i p_j p_k : ℕ} [NeZero M] (hij : p_i ≠ p_j) (hik : p_i ≠ p_k) (hjk : p_j ≠ p_k)
    (hM : M.primeFactors = {p_i, p_j, p_k}) (A : Finset (ZMod M)) {z' x' : ZMod M}
    (hx'P' : x' ∈ plane p_i (M.factorization p_i) z')
    (hconst : ∀ b₁ b₂ c,
      setWeight A (threePrimeCoord p_i p_j p_k x'
        ⟨0, (Nat.prime_of_mem_primeFactors (by rw [hM]; simp)).pos⟩ b₁ c) =
      setWeight A (threePrimeCoord p_i p_j p_k x'
        ⟨0, (Nat.prime_of_mem_primeFactors (by rw [hM]; simp)).pos⟩ b₂ c)) :
    IsTopFibered p_j (A ∩ plane p_i (M.factorization p_i) z' ∩ grid x' (topGridStep M)) := by
  have hpj_mem : p_j ∈ M.primeFactors := by rw [hM]; simp
  let a₀ : Fin p_i := ⟨0, (Nat.prime_of_mem_primeFactors (by rw [hM]; simp)).pos⟩
  have hP'_eq : plane p_i (M.factorization p_i) z' = plane p_i (M.factorization p_i) x' := by
    simp only [plane_def]; exact (grid_eq_of_mem (Nat.ordProj_dvd M p_i) hx'P').symm
  refine isTopFibered_iff.mpr fun u hu v hv ↦ ?_
  rcases Finset.mem_inter.mp hu with ⟨huAP', hug⟩
  rcases Finset.mem_inter.mp huAP' with ⟨huA, huP'⟩
  have hvg := grid_div_subset_topGridStep hpj_mem hug hv
  obtain ⟨au, bu, cu, rfl⟩ := threePrimeCoord_surjective hij hik hjk hM x' u hug
  obtain ⟨av, bv, cv, rfl⟩ := threePrimeCoord_surjective hij hik hjk hM x' v hvg
  have hau : au = a₀ :=
    Fin.ext ((threePrimeCoord_mem_plane_i_iff hij hik hM x' au bu cu).mp (hP'_eq ▸ huP'))
  subst hau
  obtain ⟨hav, hcv⟩ :=
    (threePrimeCoord_mem_grid_div_j_iff hij hik hjk hM x' a₀ av bu bv cu cv).mp hv
  subst hav; subst hcv
  have hvP' : threePrimeCoord p_i p_j p_k x' a₀ bv cv ∈ plane p_i (M.factorization p_i) z' :=
    hP'_eq.symm ▸ (threePrimeCoord_mem_plane_i_iff hij hik hM x' a₀ bv cv).mpr rfl
  have hvA : threePrimeCoord p_i p_j p_k x' a₀ bv cv ∈ A := by
    have heq := hconst bu bv cv
    by_cases hvA : threePrimeCoord p_i p_j p_k x' a₀ bv cv ∈ A
    · exact hvA
    · dsimp only [a₀] at huA hvA
      simp [setWeight_apply, huA, hvA] at heq
  exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hvA, hvP'⟩, hvg⟩

/-- **Flat-Cuboid Parallel-Plane Transfer (Three Primes)**: let $M$ have three pairwise distinct
prime factors $p_i, p_j, p_k$, let $A \subseteq \mathbb{Z}/M\mathbb{Z}$ satisfy
$\Phi_M(X) \mid A(X)$, and let $z, z' \in \mathbb{Z}/M\mathbb{Z}$ satisfy
$\gcd(\mathrm{val}(z - z'), M) = M / p_i$. If on $P = \Pi(z, p_i^{v_{p_i}(M)})$ every slice
$A \cap P \cap \Lambda(x, D(M))$ is top-fibered in direction $p_j$ or $p_k$, then the same holds
on every slice $A \cap P' \cap \Lambda(x', D(M))$ of the parallel plane
$P' = \Pi(z', p_i^{v_{p_i}(M)})$. -/
theorem exists_isTopFibered_plane_inter_grid_of_parallel
    {M p_i p_j p_k : ℕ} [NeZero M] (hij : p_i ≠ p_j) (hik : p_i ≠ p_k) (hjk : p_j ≠ p_k)
    (hM : M.primeFactors = {p_i, p_j, p_k}) (A : Finset (ZMod M))
    (hA : Polynomial.cyclotomic M ℤ ∣ setMaskPoly A) (z z' : ZMod M)
    (hgcd : Nat.gcd (z - z').val M = M / p_i)
    (hP : ∀ x ∈ plane p_i (M.factorization p_i) z,
      IsTopFibered p_j (A ∩ plane p_i (M.factorization p_i) z ∩ grid x (topGridStep M)) ∨
        IsTopFibered p_k (A ∩ plane p_i (M.factorization p_i) z ∩ grid x (topGridStep M))) :
    ∀ x' ∈ plane p_i (M.factorization p_i) z',
      IsTopFibered p_j (A ∩ plane p_i (M.factorization p_i) z' ∩ grid x' (topGridStep M)) ∨
        IsTopFibered p_k (A ∩ plane p_i (M.factorization p_i) z' ∩ grid x' (topGridStep M)) := by
  have hpi_mem : p_i ∈ M.primeFactors := by rw [hM]; simp
  have hpi : p_i.Prime := Nat.prime_of_mem_primeFactors hpi_mem
  have hiM : p_i ∣ M := Nat.dvd_of_mem_primeFactors hpi_mem
  have hnull := (cyclotomic_dvd_setMaskPoly_iff_isCuboidNull dvd_rfl A).mp hA
  have hz_mem : z ∈ z' +ᵥ stdFiber (M := M) p_i := by
    rw [vadd_stdFiber_eq_grid hpi hiM, mem_grid_iff_dvd_val_sub (Nat.div_dvd_of_dvd hiM),
      ← hgcd, gcd_val_sub_comm dvd_rfl z z']; exact Nat.gcd_dvd_left _ _
  rcases Finset.mem_vadd_finset.mp hz_mem with ⟨_, ht_fib, htz⟩
  rcases mem_stdFiber_iff.mp ht_fib with ⟨k, hk_lt, rfl⟩; rw [vadd_eq_add] at htz
  let a₀ : Fin p_i := ⟨0, hpi.pos⟩; let a₁ : Fin p_i := ⟨k, hk_lt⟩
  intro x' hx'P'
  set x := x' + ((k * (M / p_i) : ℕ) : ZMod M)
  have hxP : x ∈ plane p_i (M.factorization p_i) z := by
    rw [plane_def, mem_grid_iff_dvd_val_sub (Nat.ordProj_dvd M p_i)] at hx'P' ⊢
    rwa [show z - x = z' - x' by rw [← htz]; dsimp only [x]; ring]
  have hP_eq : plane p_i (M.factorization p_i) z = plane p_i (M.factorization p_i) x := by
    simp only [plane_def]; exact (grid_eq_of_mem (Nat.ordProj_dvd M p_i) hxP).symm
  have hgrid_eq : grid x (topGridStep M) = grid x' (topGridStep M) :=
    grid_eq_of_mem (topGridStep_dvd M) <|
      grid_div_subset_topGridStep hpi_mem (self_mem_grid x' _)
        (by rw [← vadd_stdFiber_eq_grid hpi hiM]
            exact Finset.mem_vadd_finset.mpr ⟨_, mem_stdFiber_iff.mpr ⟨k, hk_lt, rfl⟩,
              by rw [vadd_eq_add]⟩)
  let ψ (a : Fin p_i) (b : Fin p_j) (c : Fin p_k) : ZMod M :=
    threePrimeCoord p_i p_j p_k x' a b c
  have hmem_S : ∀ b c, ψ a₁ b c ∈ A ∩ plane p_i (M.factorization p_i) z ∩ grid x (topGridStep M) ↔
      ψ a₁ b c ∈ A := fun b c ↦ by
    have hp : ψ a₁ b c ∈ plane p_i (M.factorization p_i) z := by
      rw [hP_eq, show ψ a₁ b c = threePrimeCoord p_i p_j p_k x a₀ b c by
        simp only [ψ, threePrimeCoord, x, a₀, a₁, Nat.zero_mul, zero_add]; push_cast; ring]
      exact (threePrimeCoord_mem_plane_i_iff hij hik hM x a₀ b c).mpr rfl
    have hg : ψ a₁ b c ∈ grid x (topGridStep M) :=
      hgrid_eq.symm ▸ threePrimeCoord_mem_grid hM x' a₁ b c
    simp [hp, hg]
  have hslice_a0_rect : ∀ b₁ b₂ c₁ c₂,
      setWeight A (ψ a₀ b₁ c₁) + setWeight A (ψ a₀ b₂ c₂) =
        setWeight A (ψ a₀ b₁ c₂) + setWeight A (ψ a₀ b₂ c₁) := fun b₁ b₂ c₁ c₂ ↦ by
    have htr := threePrime_slice_rect_eq hij hik hjk hM hnull x' a₀ a₁ b₁ b₂ c₁ c₂
    have ha1 : setWeight A (ψ a₁ b₁ c₁) - setWeight A (ψ a₁ b₁ c₂) -
        setWeight A (ψ a₁ b₂ c₁) + setWeight A (ψ a₁ b₂ c₂) = 0 := by
      rcases hP x hxP with hfj | hfk
      · have hcj : ∀ b b' c, setWeight A (ψ a₁ b c) = setWeight A (ψ a₁ b' c) := fun b b' c ↦ by
          have hiff : ψ a₁ b c ∈ A ↔ ψ a₁ b' c ∈ A :=
            ⟨fun h ↦ (hmem_S b' c).mp ((isTopFibered_iff.mp hfj) _ ((hmem_S b c).mpr h)
              ((threePrimeCoord_mem_grid_div_j_iff hij hik hjk hM x' a₁ a₁ b b' c c).mpr
                ⟨rfl, rfl⟩)),
             fun h ↦ (hmem_S b c).mp ((isTopFibered_iff.mp hfj) _ ((hmem_S b' c).mpr h)
              ((threePrimeCoord_mem_grid_div_j_iff hij hik hjk hM x' a₁ a₁ b' b c c).mpr
                ⟨rfl, rfl⟩))⟩
          simp only [setWeight_apply, hiff]
        rw [hcj b₁ b₂ c₁, hcj b₁ b₂ c₂]; ring
      · have hck : ∀ b c c', setWeight A (ψ a₁ b c) = setWeight A (ψ a₁ b c') := fun b c c' ↦ by
          have hiff : ψ a₁ b c ∈ A ↔ ψ a₁ b c' ∈ A :=
            ⟨fun h ↦ (hmem_S b c').mp ((isTopFibered_iff.mp hfk) _ ((hmem_S b c).mpr h)
              ((threePrimeCoord_mem_grid_div_k_iff hij hik hjk hM x' a₁ a₁ b b c c').mpr
                ⟨rfl, rfl⟩)),
             fun h ↦ (hmem_S b c).mp ((isTopFibered_iff.mp hfk) _ ((hmem_S b c').mpr h)
              ((threePrimeCoord_mem_grid_div_k_iff hij hik hjk hM x' a₁ a₁ b b c' c).mpr
                ⟨rfl, rfl⟩))⟩
          simp only [setWeight_apply, hiff]
        rw [hck b₁ c₁ c₂, hck b₂ c₁ c₂]; ring
    dsimp only [ψ] at ha1 ⊢; omega
  rcases const_left_or_const_right_of_two_val
      (fun (b : Fin p_j) (c : Fin p_k) ↦ setWeight A (ψ a₀ b c)) (by decide : (0 : ℤ) < 1)
      (fun b c ↦ by by_cases h : ψ a₀ b c ∈ A <;> simp [setWeight_apply, h]) hslice_a0_rect
    with hcj | hck
  · exact Or.inl (isTopFibered_j_plane_inter_grid_of_const_b hij hik hjk hM A hx'P' hcj)
  · refine Or.inr (isTopFibered_j_plane_inter_grid_of_const_b hik hij hjk.symm
      (by rw [hM]; ext s; simp [or_comm]) A hx'P' fun c₁ c₂ b ↦ ?_)
    have hsw : ∀ c, threePrimeCoord p_i p_k p_j x' a₀ c b = ψ a₀ b c := fun c ↦ by
      simp only [ψ, threePrimeCoord, add_right_comm (a₀.val * (M / p_i))]
    rw [hsw c₁, hsw c₂]; exact hck b c₁ c₂

/-- **Parallel-Plane Transfer from a Disjoint Two-Direction Fiber Partition**: if
$A \cap \Pi(z, p_i^{v_{p_i}(M)})$ partitions into pairwise disjoint $M$-fibers in directions
$p_j$ and $p_k$, then every $D(M)$-grid slice of $A \cap \Pi(z', p_i^{v_{p_i}(M)})$ on a
parallel plane with $\gcd(\mathrm{val}(z - z'), M) = M / p_i$ is top-fibered in direction
$p_j$ or direction $p_k$. -/
theorem exists_isTopFibered_plane_inter_grid_of_parallel_of_partition
    {M p_i p_j p_k : ℕ} [NeZero M] (hij : p_i ≠ p_j) (hik : p_i ≠ p_k) (hjk : p_j ≠ p_k)
    (hM : M.primeFactors = {p_i, p_j, p_k}) (A : Finset (ZMod M))
    (hA : Polynomial.cyclotomic M ℤ ∣ setMaskPoly A) (z z' : ZMod M)
    (hgcd : Nat.gcd (z - z').val M = M / p_i)
    (Fs : Finset (Finset (ZMod M)))
    (hdisj : (Fs : Set (Finset (ZMod M))).PairwiseDisjoint id)
    (hfib : ∀ F ∈ Fs, ∃ a : ZMod M,
      F = a +ᵥ stdFiber (M := M) p_j ∨ F = a +ᵥ stdFiber (M := M) p_k)
    (hpart : A ∩ plane p_i (M.factorization p_i) z = Fs.biUnion id) :
    ∀ x' ∈ plane p_i (M.factorization p_i) z',
      IsTopFibered p_j (A ∩ plane p_i (M.factorization p_i) z' ∩ grid x' (topGridStep M)) ∨
        IsTopFibered p_k (A ∩ plane p_i (M.factorization p_i) z' ∩ grid x' (topGridStep M)) :=
  exists_isTopFibered_plane_inter_grid_of_parallel hij hik hjk hM A hA z z' hgcd
    (isTopFibered_or_of_partition_two_directions_plane_inter_grid hij hik hjk hM A z Fs
      hdisj hfib hpart)

end ParallelPlaneTransfer

/-! ### Part C: Missing Top Difference Implies Fibering (Odd Prime) -/

section MissingTopDiff

/-- **Odd-Prime Missing-Top-Difference Fibering (Weights)**: let $N$ have three pairwise distinct
prime factors $p_i, p_j, p_k$ with $p_i \ne 2$, and let
$w \colon \mathbb{Z}/N\mathbb{Z} \to \mathbb{Z}$ satisfy $\Phi_N(X) \mid W(X)$ and
$w(x) \in \{0, c_0\}$ ($c_0 > 0$) on a grid $\Lambda = \Lambda(x_0, D(N))$. If
$N / p_i \notin \mathrm{Div}(S)$ for $S = \{x \in \Lambda : w(x) \ne 0\}$, then $S$ is top-fibered
in direction $p_j$ or direction $p_k$. -/
theorem isTopFibered_or_of_missing_top_diff_weight
    {N p_i p_j p_k c₀ : ℕ} [NeZero N] (hij : p_i ≠ p_j) (hik : p_i ≠ p_k) (hjk : p_j ≠ p_k)
    (hN : N.primeFactors = {p_i, p_j, p_k}) (hi2 : p_i ≠ 2) (hc₀ : 0 < c₀)
    (w : ZMod N → ℤ) (x₀ : ZMod N) (hw : Polynomial.cyclotomic N ℤ ∣ maskPoly w)
    (hvals : ∀ x ∈ grid x₀ (topGridStep N), w x = 0 ∨ w x = (c₀ : ℤ))
    (hmiss : N / p_i ∉ divSet ((grid x₀ (topGridStep N)).filter fun x ↦ w x ≠ 0)) :
    IsTopFibered p_j ((grid x₀ (topGridStep N)).filter fun x ↦ w x ≠ 0) ∨
      IsTopFibered p_k ((grid x₀ (topGridStep N)).filter fun x ↦ w x ≠ 0) := by
  classical
  have hpi : p_i.Prime := Nat.prime_of_mem_primeFactors (by rw [hN]; simp)
  have hpj_mem : p_j ∈ N.primeFactors := by rw [hN]; simp
  have hpk_mem : p_k ∈ N.primeFactors := by rw [hN]; simp
  have h3 : 3 ≤ p_i := by have := hpi.two_le; omega
  have hc₀_pos : (0 : ℤ) < (c₀ : ℤ) := Int.natCast_pos.mpr hc₀
  have hnull := (cyclotomic_dvd_maskPoly_iff_isCuboidNull dvd_rfl w).mp hw
  set Λ := grid x₀ (topGridStep N)
  let ψ (a : Fin p_i) (b : Fin p_j) (c : Fin p_k) : ZMod N :=
    threePrimeCoord p_i p_j p_k x₀ a b c
  have hval_ψ : ∀ a b c, w (ψ a b c) = 0 ∨ w (ψ a b c) = (c₀ : ℤ) :=
    fun a b c ↦ hvals _ (threePrimeCoord_mem_grid hN x₀ a b c)
  have hnn : ∀ a b c, 0 ≤ w (ψ a b c) := fun a b c ↦ by rcases hval_ψ a b c with h | h <;> omega
  have hat_most_one : ∀ b c (a₁ a₂ : Fin p_i),
      w (ψ a₁ b c) = (c₀ : ℤ) → w (ψ a₂ b c) = (c₀ : ℤ) → a₁ = a₂ := fun b c a₁ a₂ h1 h2 ↦ by
    by_contra hne
    exact hmiss (mem_divSet_iff.mpr ⟨ψ a₁ b c,
      Finset.mem_filter.mpr ⟨threePrimeCoord_mem_grid hN x₀ a₁ b c, by omega⟩, ψ a₂ b c,
      Finset.mem_filter.mpr ⟨threePrimeCoord_mem_grid hN x₀ a₂ b c, by omega⟩,
      threePrimeCoord_gcd_i hN x₀ hne b c⟩)
  have hex_both_zero : ∀ b₁ c₁ b₂ c₂,
      ∃ u : Fin p_i, w (ψ u b₁ c₁) = 0 ∧ w (ψ u b₂ c₂) = 0 := fun b₁ c₁ b₂ c₂ ↦ by
    let P₁ := Finset.univ.filter fun u : Fin p_i ↦ w (ψ u b₁ c₁) = (c₀ : ℤ)
    let P₂ := Finset.univ.filter fun u : Fin p_i ↦ w (ψ u b₂ c₂) = (c₀ : ℤ)
    have h1 : P₁.card ≤ 1 := Finset.card_le_one.mpr fun u hu v hv ↦
      hat_most_one b₁ c₁ u v (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
    have h2 : P₂.card ≤ 1 := Finset.card_le_one.mpr fun u hu v hv ↦
      hat_most_one b₂ c₂ u v (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
    have hlt : (P₁ ∪ P₂).card < (Finset.univ : Finset (Fin p_i)).card := by
      have := Finset.card_union_le P₁ P₂; rw [Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨u, _, hu_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨u,
      (hval_ψ u b₁ c₁).resolve_right fun hc ↦
        hu_not (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hc⟩)),
      (hval_ψ u b₂ c₂).resolve_right fun hc ↦
        hu_not (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hc⟩))⟩
  have hslice_rect : ∀ (a : Fin p_i) (b₁ b₂ : Fin p_j) (c₁ c₂ : Fin p_k),
      w (ψ a b₁ c₁) + w (ψ a b₂ c₂) = w (ψ a b₁ c₂) + w (ψ a b₂ c₁) := fun a b₁ b₂ c₁ c₂ ↦ by
    obtain ⟨u, hu1, hu2⟩ := hex_both_zero b₁ c₁ b₂ c₂
    obtain ⟨v, hv1, hv2⟩ := hex_both_zero b₁ c₂ b₂ c₁
    have hQu := threePrime_slice_rect_eq hij hik hjk hN hnull x₀ a u b₁ b₂ c₁ c₂
    have hQv := threePrime_slice_rect_eq hij hik hjk hN hnull x₀ a v b₁ b₂ c₁ c₂
    have h1 := hnn u b₁ c₂; have h2 := hnn u b₂ c₁
    have h3 := hnn v b₁ c₁; have h4 := hnn v b₂ c₂
    dsimp only [ψ] at hu1 hu2 hv1 hv2 h1 h2 h3 h4 ⊢; omega
  by_contra hnot; push Not at hnot; rcases hnot with ⟨hnj, hnk⟩
  rw [isTopFibered_iff] at hnj hnk; push Not at hnj hnk
  rcases hnj with ⟨x₁, hx₁S, hx₁_not⟩
  rcases Finset.not_subset.mp hx₁_not with ⟨x₁', hx₁'_g, hx₁'_notS⟩
  have hx₁g := (Finset.mem_filter.mp hx₁S).1
  have hx₁w : w x₁ = (c₀ : ℤ) := (hvals x₁ hx₁g).resolve_left (Finset.mem_filter.mp hx₁S).2
  have hx₁'g := grid_div_subset_topGridStep hpj_mem hx₁g hx₁'_g
  have hx₁'w : w x₁' = 0 := by by_contra hne; exact hx₁'_notS (Finset.mem_filter.mpr ⟨hx₁'g, hne⟩)
  obtain ⟨a₁, b₁, c₁, rfl⟩ := threePrimeCoord_surjective hij hik hjk hN x₀ x₁ hx₁g
  obtain ⟨a₁', b₂, c₁', rfl⟩ := threePrimeCoord_surjective hij hik hjk hN x₀ x₁' hx₁'g
  obtain ⟨ha₁_eq, hc₁_eq⟩ :=
    (threePrimeCoord_mem_grid_div_j_iff hij hik hjk hN x₀ a₁ a₁' b₁ b₂ c₁ c₁').mp hx₁'_g
  subst ha₁_eq; subst hc₁_eq
  have hconst_a1 : ∀ b c c', w (ψ a₁' b c) = w (ψ a₁' b c') := by
    rcases const_left_or_const_right_of_two_val (fun b c ↦ w (ψ a₁' b c)) hc₀_pos
        (hval_ψ a₁') (hslice_rect a₁') with hcj | hck
    · exfalso; have := hcj b₁ b₂ c₁'; dsimp only [ψ] at this; omega
    · exact hck
  rcases hnk with ⟨x₂, hx₂S, hx₂_not⟩
  rcases Finset.not_subset.mp hx₂_not with ⟨x₂', hx₂'_g, hx₂'_notS⟩
  have hx₂g := (Finset.mem_filter.mp hx₂S).1
  have hx₂w : w x₂ = (c₀ : ℤ) := (hvals x₂ hx₂g).resolve_left (Finset.mem_filter.mp hx₂S).2
  have hx₂'g := grid_div_subset_topGridStep hpk_mem hx₂g hx₂'_g
  have hx₂'w : w x₂' = 0 := by by_contra hne; exact hx₂'_notS (Finset.mem_filter.mpr ⟨hx₂'g, hne⟩)
  obtain ⟨a₂, b₃, c₂, rfl⟩ := threePrimeCoord_surjective hij hik hjk hN x₀ x₂ hx₂g
  obtain ⟨a₂', b₃', c₃, rfl⟩ := threePrimeCoord_surjective hij hik hjk hN x₀ x₂' hx₂'g
  obtain ⟨ha₂_eq, hb₃_eq⟩ :=
    (threePrimeCoord_mem_grid_div_k_iff hij hik hjk hN x₀ a₂ a₂' b₃ b₃' c₂ c₃).mp hx₂'_g
  subst ha₂_eq; subst hb₃_eq
  have hconst_a2 : ∀ b b' c, w (ψ a₂' b c) = w (ψ a₂' b' c) := by
    rcases const_left_or_const_right_of_two_val (fun b c ↦ w (ψ a₂' b c)) hc₀_pos
        (hval_ψ a₂') (hslice_rect a₂') with hcj | hck
    · exact hcj
    · exfalso; have := hck b₃' c₂ c₃; dsimp only [ψ] at this; omega
  have ha_ne : a₁' ≠ a₂' := fun heq ↦ by
    have := hconst_a1 b₃' c₂ c₃; rw [heq] at this; dsimp only [ψ] at this; omega
  exact ha_ne (hat_most_one b₁ c₂ a₁' a₂' ((hconst_a1 b₁ c₂ c₁').trans hx₁w)
    ((hconst_a2 b₁ b₃' c₂).trans hx₂w))

/-- **Scale-$N$ Odd-Prime Missing-Top-Difference Fibering**: let $N \mid M$ have three pairwise
distinct prime factors $p_i, p_j, p_k$ with $p_i \ne 2$, and let
$A \subseteq \mathbb{Z}/M\mathbb{Z}$ satisfy $\Phi_N(X) \mid A(X)$. If the induced weight $A^N$
takes values in $\{0, c_0\}$ ($c_0 > 0$) on $\Lambda(x_0 \bmod N, D(N))$ and
$N / p_i \notin \mathrm{Div}_N(A \cap \Lambda(x_0, D(N)))$, then $A \cap \Lambda(x_0, D(N))$ is
$N$-fibered of multiplicity $c_0$ in direction $p_j$ or direction $p_k$. -/
theorem isNFiberedWithMult_or_of_missing_top_diff
    {M N p_i p_j p_k c₀ : ℕ} [NeZero M] [NeZero N] (hNM : N ∣ M)
    (hij : p_i ≠ p_j) (hik : p_i ≠ p_k) (hjk : p_j ≠ p_k)
    (hN : N.primeFactors = {p_i, p_j, p_k}) (hi2 : p_i ≠ 2) (hc₀ : 0 < c₀)
    (A : Finset (ZMod M)) (x₀ : ZMod M) (hA : Polynomial.cyclotomic N ℤ ∣ setMaskPoly A)
    (hvals : ∀ y ∈ grid (x₀.val : ZMod N) (topGridStep N),
      inducedWeight N (setWeight A) y = 0 ∨ inducedWeight N (setWeight A) y = (c₀ : ℤ))
    (hmiss : N / p_i ∉ divSetAt N (A ∩ grid x₀ (topGridStep N))) :
    IsNFiberedWithMult N p_j c₀ (A ∩ grid x₀ (topGridStep N)) ∨
      IsNFiberedWithMult N p_k c₀ (A ∩ grid x₀ (topGridStep N)) := by
  have hpj : p_j.Prime := Nat.prime_of_mem_primeFactors (by rw [hN]; simp)
  have hpk : p_k.Prime := Nat.prime_of_mem_primeFactors (by rw [hN]; simp)
  have hjN : p_j ∣ N := Nat.dvd_of_mem_primeFactors (by rw [hN]; simp)
  have hkN : p_k ∣ N := Nat.dvd_of_mem_primeFactors (by rw [hN]; simp)
  have hw_cyc : Polynomial.cyclotomic N ℤ ∣
      maskPoly (inducedWeight N (setWeight (A ∩ grid x₀ (topGridStep N)))) := by
    rw [cyclotomic_dvd_maskPoly_inducedWeight_iff hNM dvd_rfl, ← setMaskPoly_eq_maskPoly]
    exact (cyclotomic_dvd_setMaskPoly_iff_forall_grid_topGridStep hNM A).mp hA x₀
  have hvals' : ∀ y ∈ grid (x₀.val : ZMod N) (topGridStep N),
      inducedWeight N (setWeight (A ∩ grid x₀ (topGridStep N))) y = 0 ∨
        inducedWeight N (setWeight (A ∩ grid x₀ (topGridStep N))) y = (c₀ : ℤ) := fun y hy ↦ by
    rw [inducedWeight_inter_grid_topGridStep hNM, ite_eq_left_iff.mpr fun h ↦ absurd hy h]
    exact hvals y hy
  have hmiss_N : N / p_i ∉ divSet ((grid (x₀.val : ZMod N) (topGridStep N)).filter fun y ↦
      inducedWeight N (setWeight (A ∩ grid x₀ (topGridStep N))) y ≠ 0) := fun hmem ↦ by
    rcases mem_divSet_iff.mp hmem with ⟨y₁, hy₁, y₂, hy₂, hgcd⟩
    obtain ⟨a₁, ha₁A', ha₁⟩ := exists_mem_of_inducedWeight_ne_zero _ (Finset.mem_filter.mp hy₁).2
    obtain ⟨a₂, ha₂A', ha₂⟩ := exists_mem_of_inducedWeight_ne_zero _ (Finset.mem_filter.mp hy₂).2
    exact hmiss (mem_divSetAt_iff.mpr ⟨a₁, ha₁A', a₂, ha₂A', by
      rw [← gcd_val_sub_eq_of_castHom hNM, ha₁, ha₂, hgcd]⟩)
  rcases isTopFibered_or_of_missing_top_diff_weight hij hik hjk hN hi2 hc₀ _ (x₀.val : ZMod N)
      hw_cyc hvals' hmiss_N with htop_j | htop_k
  · exact Or.inl (isNFiberedWithMult_of_topFibered_support hNM hpj hjN hc₀ A x₀ hvals htop_j)
  · exact Or.inr (isNFiberedWithMult_of_topFibered_support hNM hpk hkN hc₀ A x₀ hvals htop_k)

/-- **Top-Scale Odd-Prime Missing-Top-Difference Fibering**: specialization of
`ZMod.isNFiberedWithMult_or_of_missing_top_diff` to $N = M$ and $c_0 = 1$. -/
theorem isTopFibered_or_of_missing_top_diff
    {M p_i p_j p_k : ℕ} [NeZero M] (hij : p_i ≠ p_j) (hik : p_i ≠ p_k) (hjk : p_j ≠ p_k)
    (hM : M.primeFactors = {p_i, p_j, p_k}) (hi2 : p_i ≠ 2)
    (A : Finset (ZMod M)) (x₀ : ZMod M) (hA : Polynomial.cyclotomic M ℤ ∣ setMaskPoly A)
    (hmiss : M / p_i ∉ divSet (A ∩ grid x₀ (topGridStep M))) :
    IsTopFibered p_j (A ∩ grid x₀ (topGridStep M)) ∨
      IsTopFibered p_k (A ∩ grid x₀ (topGridStep M)) := by
  have hpj : p_j.Prime := Nat.prime_of_mem_primeFactors (by rw [hM]; simp)
  have hpk : p_k.Prime := Nat.prime_of_mem_primeFactors (by rw [hM]; simp)
  have hjM : p_j ∣ M := Nat.dvd_of_mem_primeFactors (by rw [hM]; simp)
  have hkM : p_k ∣ M := Nat.dvd_of_mem_primeFactors (by rw [hM]; simp)
  rcases isNFiberedWithMult_or_of_missing_top_diff dvd_rfl hij hik hjk hM hi2 Nat.one_pos A x₀ hA
      (fun y _ ↦ by rw [inducedWeight_self, setWeight_apply]; by_cases h : y ∈ A <;> simp [h])
      (divSet_def _ ▸ hmiss) with hj | hk
  · exact Or.inl ((isNFiberedWithMult_self_one_iff_isTopFibered hpj hjM _).mp hj)
  · exact Or.inr ((isNFiberedWithMult_self_one_iff_isTopFibered hpk hkM _).mp hk)

/-- **Two Missing Top Differences Force Global Scale-$N$ Fibering**: let $N \mid M$ have three
pairwise distinct prime factors $p_i, p_j, p_k$, and let $A \subseteq \mathbb{Z}/M\mathbb{Z}$
satisfy $\Phi_N(X) \mid A(X)$ and $A^N(y) \in \{0, c_0\}$ ($c_0 > 0$) for all
$y \in \mathbb{Z}/N\mathbb{Z}$. If both $N / p_i \notin \mathrm{Div}_N(A)$ and
$N / p_j \notin \mathrm{Div}_N(A)$, then $A$ is globally $N$-fibered of multiplicity $c_0$ in
direction $p_k$. (Since $p_i \ne p_j$ are distinct primes, at least one is odd.) -/
theorem isNFiberedWithMult_of_two_missing_top_diffs
    {M N p_i p_j p_k c₀ : ℕ} [NeZero M] [NeZero N] (hNM : N ∣ M)
    (hij : p_i ≠ p_j) (hik : p_i ≠ p_k) (hjk : p_j ≠ p_k)
    (hN : N.primeFactors = {p_i, p_j, p_k}) (hc₀ : 0 < c₀)
    (A : Finset (ZMod M)) (hA : Polynomial.cyclotomic N ℤ ∣ setMaskPoly A)
    (hvals : ∀ y : ZMod N,
      inducedWeight N (setWeight A) y = 0 ∨ inducedWeight N (setWeight A) y = (c₀ : ℤ))
    (hmiss_i : N / p_i ∉ divSetAt N A) (hmiss_j : N / p_j ∉ divSetAt N A) :
    IsNFiberedWithMult N p_k c₀ A := by
  have hpi : p_i.Prime := Nat.prime_of_mem_primeFactors (by rw [hN]; simp)
  have hpj : p_j.Prime := Nat.prime_of_mem_primeFactors (by rw [hN]; simp)
  have hpk : p_k.Prime := Nat.prime_of_mem_primeFactors (by rw [hN]; simp)
  have hiN : p_i ∣ N := Nat.dvd_of_mem_primeFactors (by rw [hN]; simp)
  have hjN : p_j ∣ N := Nat.dvd_of_mem_primeFactors (by rw [hN]; simp)
  have hkN : p_k ∣ N := Nat.dvd_of_mem_primeFactors (by rw [hN]; simp)
  refine (isNFibered_iff_forall_grid_topGridStep hNM hpk hkN A).mpr fun x₀ ↦ ?_
  set A' := A ∩ grid x₀ (topGridStep N)
  have hsub : divSetAt N A' ⊆ divSetAt N A := fun _ hd ↦
    let ⟨a₁, ha₁, a₂, ha₂, h⟩ := mem_divSetAt_iff.mp hd
    mem_divSetAt_iff.mpr ⟨a₁, (Finset.mem_inter.mp ha₁).1, a₂, (Finset.mem_inter.mp ha₂).1, h⟩
  by_cases h0 : A' = ∅
  · rw [h0]; exact isNFiberedWithMult_empty N p_k c₀
  · have hne : A'.Nonempty := Finset.ne_empty_iff_nonempty.mp h0
    by_cases hi2 : p_i = 2
    · have hj2 : p_j ≠ 2 := fun hj ↦ hij (hi2.trans hj.symm)
      rcases isNFiberedWithMult_or_of_missing_top_diff hNM hij.symm hjk hik
          (by rw [hN]; ext s; simp [or_left_comm]) hj2 hc₀ A x₀ hA
          (fun y _ ↦ hvals y) (fun h ↦ hmiss_j (hsub h)) with hi | hk
      · exact absurd (hsub (mem_divSetAt_of_nonempty_isNFiberedWithMult hNM hpi hiN hne hi)) hmiss_i
      · exact hk
    · rcases isNFiberedWithMult_or_of_missing_top_diff hNM hij hik hjk hN hi2 hc₀ A x₀ hA
          (fun y _ ↦ hvals y) (fun h ↦ hmiss_i (hsub h)) with hj | hk
      · exact absurd (hsub (mem_divSetAt_of_nonempty_isNFiberedWithMult hNM hpj hjN hne hj)) hmiss_j
      · exact hk

/-- **Top-Scale Two Missing Top Differences**: specialization of
`ZMod.isNFiberedWithMult_of_two_missing_top_diffs` to $N = M$ and $c_0 = 1$. -/
theorem isTopFibered_of_two_missing_top_diffs
    {M p_i p_j p_k : ℕ} [NeZero M] (hij : p_i ≠ p_j) (hik : p_i ≠ p_k) (hjk : p_j ≠ p_k)
    (hM : M.primeFactors = {p_i, p_j, p_k}) (A : Finset (ZMod M))
    (hA : Polynomial.cyclotomic M ℤ ∣ setMaskPoly A)
    (hmiss_i : M / p_i ∉ divSet A) (hmiss_j : M / p_j ∉ divSet A) :
    IsTopFibered p_k A := by
  have hpk : p_k.Prime := Nat.prime_of_mem_primeFactors (by rw [hM]; simp)
  have hkM : p_k ∣ M := Nat.dvd_of_mem_primeFactors (by rw [hM]; simp)
  exact (isNFiberedWithMult_self_one_iff_isTopFibered hpk hkM A).mp
    (isNFiberedWithMult_of_two_missing_top_diffs dvd_rfl hij hik hjk hM Nat.one_pos A hA
      (fun y ↦ by rw [inducedWeight_self, setWeight_apply]; by_cases h : y ∈ A <;> simp [h])
      (divSet_def A ▸ hmiss_i) (divSet_def A ▸ hmiss_j))

end MissingTopDiff

/-! ### Part D: Concrete Non-Vacuity and Sharpness Witnesses -/

section ConcreteWitnesses

private lemma cyclotomic_dvd_setMaskPoly_vadd_stdFiber {N p : ℕ} [NeZero N]
    (hp : p ∈ N.primeFactors) (a : ZMod N) :
    Polynomial.cyclotomic N ℤ ∣ setMaskPoly (a +ᵥ stdFiber (M := N) p) := by
  rw [setMaskPoly_eq_maskPoly, cyclotomic_dvd_maskPoly_iff_mem_span_stdFiber dvd_rfl,
    inducedWeight_self_eq]
  exact Submodule.subset_span ⟨p, hp, a, rfl⟩

/-- Concrete non-vacuity and sharpness witnesses on $\mathbb{Z}/6\mathbb{Z}$ for the two-prime
cyclotomic decomposition: $w = \mathbf{1}_{0 + F_2} + \mathbf{1}_{1 + F_3}$ is nonnegative with
$\Phi_6(X) \mid W(X)$ and $w(3) = 2$; $\{0, 3\}$ is $2$-fibered (not $3$-fibered) with
$\Phi_6(X) \mid \{0, 3\}(X)$; and $\{0, 1\}$ fails $\Phi_6(X) \mid \{0, 1\}(X)$. -/
theorem nonneg_fiber_decomp_witness_zmod_six :
    let w : ZMod 6 → ℤ :=
      setWeight ((0 : ZMod 6) +ᵥ stdFiber (M := 6) 2) +
        setWeight ((1 : ZMod 6) +ᵥ stdFiber (M := 6) 3)
    (∀ x : ZMod 6, 0 ≤ w x) ∧ Polynomial.cyclotomic 6 ℤ ∣ maskPoly w ∧ w 3 = 2 ∧
      (Polynomial.cyclotomic 6 ℤ ∣ setMaskPoly ({0, 3} : Finset (ZMod 6)) ∧
        IsTopFibered 2 ({0, 3} : Finset (ZMod 6)) ∧
        ¬ IsTopFibered 3 ({0, 3} : Finset (ZMod 6))) ∧
      ¬ Polynomial.cyclotomic 6 ℤ ∣ setMaskPoly ({0, 1} : Finset (ZMod 6)) := by
  have h2 : 2 ∈ (6 : ℕ).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by decide, by decide⟩
  have h3 : 3 ∈ (6 : ℕ).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, by decide, by decide⟩
  have hF2 : (0 : ZMod 6) +ᵥ stdFiber (M := 6) 2 = {0, 3} := by decide
  have hF3 : (1 : ZMod 6) +ᵥ stdFiber (M := 6) 3 = {1, 3, 5} := by decide
  refine ⟨fun x ↦ by simp only [Pi.add_apply, setWeight_apply]; split_ifs <;> omega, ?_, ?_,
    ⟨?_, by rw [isTopFibered_iff]; decide, by rw [isTopFibered_iff]; decide⟩, ?_⟩
  · rw [maskPoly_add, ← setMaskPoly_eq_maskPoly, ← setMaskPoly_eq_maskPoly]
    exact dvd_add (cyclotomic_dvd_setMaskPoly_vadd_stdFiber h2 0)
      (cyclotomic_dvd_setMaskPoly_vadd_stdFiber h3 1)
  · simp only [Pi.add_apply, hF2, hF3, setWeight_apply]; decide
  · rw [← hF2]; exact cyclotomic_dvd_setMaskPoly_vadd_stdFiber h2 0
  · intro hcyc
    have h0 := (isCuboidNull_iff_forall_canonicalStep _).mp
      ((cyclotomic_dvd_setMaskPoly_iff_isCuboidNull dvd_rfl ({0, 1} : Finset (ZMod 6))).mp hcyc) 0
    have hpf : (6 : ℕ).primeFactors = {2, 3} := by
      rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.primeFactors_mul (by decide) (by decide),
        Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]; decide
    rw [hpf, cuboidEval_singleton_zero_pair _ (by decide : (2 : ℕ) ≠ 3)] at h0; revert h0; decide

/-- Concrete witness on $\mathbb{Z}/30\mathbb{Z}$ for parallel-plane transfer showing that the
fibering direction can switch across parallel planes:
$A = \{0, 5, 6, 12, 15, 18, 24, 25\} = (0 + F_5) \cup (5 + F_3)$ satisfies $\Phi_{30}(X) \mid A(X)$
and $\gcd(\mathrm{val}(0 - 15), 30) = 30 / 2$; on $\Pi(0, 2)$ it is $5$-fibered (not $3$-fibered),
whereas on $\Pi(15, 2)$ it is $3$-fibered (not $5$-fibered). -/
theorem parallel_plane_direction_switch_zmod_thirty :
    let A : Finset (ZMod 30) := {0, 5, 6, 12, 15, 18, 24, 25}
    Polynomial.cyclotomic 30 ℤ ∣ setMaskPoly A ∧
      Nat.gcd ((0 : ZMod 30) - 15).val 30 = 30 / 2 ∧
      (IsTopFibered 5 (A ∩ plane 2 ((30 : ℕ).factorization 2) 0) ∧
        ¬ IsTopFibered 3 (A ∩ plane 2 ((30 : ℕ).factorization 2) 0)) ∧
      (IsTopFibered 3 (A ∩ plane 2 ((30 : ℕ).factorization 2) 15) ∧
        ¬ IsTopFibered 5 (A ∩ plane 2 ((30 : ℕ).factorization 2) 15)) := by
  have h3 : 3 ∈ (30 : ℕ).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, by decide, by decide⟩
  have h5 : 5 ∈ (30 : ℕ).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_five, by decide, by decide⟩
  have hA_eq : ({0, 5, 6, 12, 15, 18, 24, 25} : Finset (ZMod 30)) =
      ((0 : ZMod 30) +ᵥ stdFiber (M := 30) 5) ∪ ((5 : ZMod 30) +ᵥ stdFiber (M := 30) 3) := by decide
  have hfac : (30 : ℕ).factorization 2 = 1 := by
    rw [show (30 : ℕ) = 2 ^ 1 * 15 by norm_num, Nat.factorization_mul (by decide) (by decide),
      add_apply, Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by decide)]
  refine ⟨?_, by decide,
    ⟨by rw [hfac, isTopFibered_iff]; decide, by rw [hfac, isTopFibered_iff]; decide⟩,
    ⟨by rw [hfac, isTopFibered_iff]; decide, by rw [hfac, isTopFibered_iff]; decide⟩⟩
  rw [hA_eq, setMaskPoly_disjoint_union (by decide)]
  exact dvd_add (cyclotomic_dvd_setMaskPoly_vadd_stdFiber h5 0)
    (cyclotomic_dvd_setMaskPoly_vadd_stdFiber h3 5)

/-- Concrete sharpness counterexample on $\mathbb{Z}/30\mathbb{Z}$ demonstrating that the odd-prime
assumption $p_i \ne 2$ in `ZMod.isTopFibered_or_of_missing_top_diff_weight` is sharp:
$A = \{0, 1, 11, 12, 18, 24\} \subseteq \mathbb{Z}/30\mathbb{Z}$ satisfies
$\mathbf{1}_A = \mathbf{1}_{0 + F_5} + \mathbf{1}_{1 + F_3} - \mathbf{1}_{6 + F_2}$ so
$\Phi_{30}(X) \mid A(X)$, and $30 / 2 = 15 \notin \mathrm{Div}(A)$, yet $A$ is not top-fibered in
any prime direction $p \in \{2, 3, 5\}$. -/
theorem missing_even_top_diff_not_fibered_zmod_thirty :
    let A : Finset (ZMod 30) := {0, 1, 11, 12, 18, 24}
    Polynomial.cyclotomic 30 ℤ ∣ setMaskPoly A ∧ 30 / 2 ∉ divSet A ∧
      ¬ IsTopFibered 2 A ∧ ¬ IsTopFibered 3 A ∧ ¬ IsTopFibered 5 A := by
  have h2 : 2 ∈ (30 : ℕ).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by decide, by decide⟩
  have h3 : 3 ∈ (30 : ℕ).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, by decide, by decide⟩
  have h5 : 5 ∈ (30 : ℕ).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_five, by decide, by decide⟩
  have hwt : setWeight ({0, 1, 11, 12, 18, 24} : Finset (ZMod 30)) =
      setWeight ((0 : ZMod 30) +ᵥ stdFiber (M := 30) 5) +
        setWeight ((1 : ZMod 30) +ᵥ stdFiber (M := 30) 3) -
        setWeight ((6 : ZMod 30) +ᵥ stdFiber (M := 30) 2) := by
    have hF5 : (0 : ZMod 30) +ᵥ stdFiber (M := 30) 5 = {0, 6, 12, 18, 24} := by decide
    have hF3 : (1 : ZMod 30) +ᵥ stdFiber (M := 30) 3 = {1, 11, 21} := by decide
    have hF2 : (6 : ZMod 30) +ᵥ stdFiber (M := 30) 2 = {6, 21} := by decide
    ext x; simp only [Pi.sub_apply, Pi.add_apply, hF5, hF3, hF2, setWeight_apply]; revert x; decide
  refine ⟨?_, by rw [divSet_def, divSetAt_def]; decide, by rw [isTopFibered_iff]; decide,
    by rw [isTopFibered_iff]; decide, by rw [isTopFibered_iff]; decide⟩
  rw [setMaskPoly_eq_maskPoly, hwt, maskPoly_sub, maskPoly_add,
    ← setMaskPoly_eq_maskPoly, ← setMaskPoly_eq_maskPoly, ← setMaskPoly_eq_maskPoly]
  exact dvd_sub (dvd_add (cyclotomic_dvd_setMaskPoly_vadd_stdFiber h5 0)
    (cyclotomic_dvd_setMaskPoly_vadd_stdFiber h3 1)) (cyclotomic_dvd_setMaskPoly_vadd_stdFiber h2 6)

end ConcreteWitnesses

end ZMod
