module

public import PaperLib.NumberTheory.Analytic.HarperSplitting
public import PaperLib.NumberTheory.ZetaMoments.CosineDiagonal

/-!
# Multi-Block Harper Truncated-Exponential $L^2$ Moment Bounds

Develops the multi-block `truncExp` $L^2$ moment inequality on `[T, 2T]` via Montgomery–Vaughan
coupling Harper prime blocks `B i`, prime-square factors `P_sq` with frequency `2 * t * log p`,
and an unsmoothed prime Dirichlet polynomial `B_next`.

## Main declarations

- `AnalyticNumberTheory.integral_prod_truncExp_cosPrimeSum_mul_sq_mul_markov_le`,
  `AnalyticNumberTheory.integral_prod_truncExp_cosPrimeSum_mul_markov_le`,
  `AnalyticNumberTheory.integral_prod_truncExp_cosPrimeSum_mul_sq_le`,
  `AnalyticNumberTheory.integral_prod_truncExp_cosPrimeSum_le`:
  multi-block truncated-exponential $L^2$ moment bounds on `[T, 2T]`.
- `AnalyticNumberTheory.integral_prod_truncExp_cosPrimeSum_witness`:
  concrete non-vacuity witness on `{2, 3}`.

## References

* Tingyu Tao, *Optimization of the Implicit Constant for Upper Bounds for Moments of the Riemann
  zeta Function*, arXiv:2407.20023 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace AnalyticNumberTheory

/-! ### Multi-Block Truncated Exponential $L^2$ Moment Bounds -/

section MultiBlockMoments

private def pairSimplex [DecidableEq (ℕ → ℕ)] (S : Finset ℕ) (r : ℕ) :
    Finset ((ℕ → ℕ) × (ℕ → ℕ)) :=
  (Finset.range (r + 1)).biUnion fun m ↦
    (Finset.range (m + 1)).biUnion fun u ↦
      compositionSimplex S u ×ˢ compositionSimplex S (m - u)

private lemma mem_pairSimplex [DecidableEq (ℕ → ℕ)] {S : Finset ℕ} {r : ℕ}
    {ab : (ℕ → ℕ) × (ℕ → ℕ)} :
    ab ∈ pairSimplex S r ↔
      (∀ p, ab.1 p ≠ 0 → p ∈ S) ∧ (∀ p, ab.2 p ≠ 0 → p ∈ S) ∧
        (∑ p ∈ S, ab.1 p) + (∑ p ∈ S, ab.2 p) ≤ r := by
  simp only [pairSimplex, Finset.mem_biUnion, Finset.mem_range, Nat.lt_succ_iff,
    Finset.mem_product, mem_compositionSimplex]
  constructor
  · rintro ⟨m, hm, u, hu, ⟨hu_sum, hu_supp⟩, ⟨hv_sum, hv_supp⟩⟩
    exact ⟨hu_supp, hv_supp, by omega⟩
  · rintro ⟨hu_supp, hv_supp, hsum⟩
    refine ⟨(∑ p ∈ S, ab.1 p) + (∑ p ∈ S, ab.2 p), hsum, ∑ p ∈ S, ab.1 p,
      Nat.le_add_right _ _, ⟨rfl, hu_supp⟩, ⟨(Nat.add_sub_cancel_left _ _).symm, hv_supp⟩⟩

private def pairToInt (ab : (ℕ → ℕ) × (ℕ → ℕ)) : ℕ → ℤ :=
  fun p ↦ (ab.1 p : ℤ) - (ab.2 p : ℤ)

private def cosSignedSupport [DecidableEq (ℕ → ℕ)] [DecidableEq (ℕ → ℤ)]
    (S : Finset ℕ) (r : ℕ) : Finset (ℕ → ℤ) :=
  (pairSimplex S r).image pairToInt

private noncomputable def cosBlockCoeff [DecidableEq (ℕ → ℕ)] [DecidableEq (ℕ → ℤ)]
    (S : Finset ℕ) (r : ℕ) (w : ℕ → ℝ) (ℓ : ℕ → ℤ) : ℝ :=
  ∑ ab ∈ (pairSimplex S r).filter (fun ab ↦ pairToInt ab = ℓ),
    ∏ p ∈ S, (w p / 2) ^ (ab.1 p + ab.2 p) /
      ((ab.1 p).factorial * (ab.2 p).factorial : ℝ)

private lemma cosBlockCoeff_nonneg [DecidableEq (ℕ → ℕ)] [DecidableEq (ℕ → ℤ)]
    (S : Finset ℕ) (r : ℕ) {w : ℕ → ℝ} (hw : ∀ p ∈ S, 0 ≤ w p) (ℓ : ℕ → ℤ) :
    0 ≤ cosBlockCoeff S r w ℓ :=
  Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun p hp ↦ by
    have hwp := hw p hp; positivity

private lemma cosBlockCoeff_le_prod_cosCoeff [DecidableEq (ℕ → ℕ)] [DecidableEq (ℕ → ℤ)]
    (S : Finset ℕ) (r : ℕ) {w : ℕ → ℝ} (hw : ∀ p ∈ S, 0 ≤ w p) (ℓ : ℕ → ℤ) :
    cosBlockCoeff S r w ℓ ≤ ∏ p ∈ S, cosCoeff r (w p) (ℓ p) := by
  let t : ℕ → Finset (ℕ × ℕ) := fun p ↦
    (Finset.range (r + 1) ×ˢ Finset.range (r + 1)).filter (fun q ↦ (q.1 : ℤ) - (q.2 : ℤ) = ℓ p)
  let g : ℕ → ℕ × ℕ → ℝ := fun p q ↦
    (w p / 2) ^ (q.1 + q.2) / ((q.1.factorial : ℝ) * (q.2.factorial : ℝ))
  let K : ((p : ℕ) → p ∈ S → ℕ × ℕ) → ℝ := fun f ↦
    ∏ x ∈ S.attach, g x.val (f x.val x.property)
  have hprod_eq : ∏ p ∈ S, cosCoeff r (w p) (ℓ p) = ∑ f ∈ S.pi t, K f := by
    simp only [cosCoeff_def]; exact Finset.prod_sum S t g
  let φ : ((ℕ → ℕ) × (ℕ → ℕ)) → (p : ℕ) → p ∈ S → ℕ × ℕ := fun ab p _ ↦ (ab.1 p, ab.2 p)
  let F := (pairSimplex S r).filter (fun ab ↦ pairToInt ab = ℓ)
  have hmaps : ∀ ab ∈ F, φ ab ∈ S.pi t := fun ab hab ↦ by
    rcases Finset.mem_filter.mp hab with ⟨hab_mem, hab_eq⟩
    obtain ⟨_, _, hsum⟩ := mem_pairSimplex.mp hab_mem
    have hsum₁ : ∑ p ∈ S, ab.1 p ≤ r := by omega
    have hsum₂ : ∑ p ∈ S, ab.2 p ≤ r := by omega
    refine Finset.mem_pi.mpr fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [Finset.mem_range, Nat.lt_succ_iff]
      exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hp).trans hsum₁
    · rw [Finset.mem_range, Nat.lt_succ_iff]
      exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hp).trans hsum₂
    · exact congr_fun hab_eq p
  have hinj : Set.InjOn φ F := fun ab₁ hab₁ ab₂ hab₂ heq ↦ by
    obtain ⟨h1_supp, h2_supp, _⟩ := mem_pairSimplex.mp (Finset.mem_filter.mp hab₁).1
    obtain ⟨h1_supp', h2_supp', _⟩ := mem_pairSimplex.mp (Finset.mem_filter.mp hab₂).1
    have hfun : ∀ p ∈ S, ab₁.1 p = ab₂.1 p ∧ ab₁.2 p = ab₂.2 p := fun p hp ↦ by
      have h := Prod.ext_iff.mp (congr_fun (congr_fun heq p) hp)
      exact ⟨h.1, h.2⟩
    ext p
    · by_cases hp : p ∈ S
      · exact (hfun p hp).1
      · rw [not_imp_comm.mp (h1_supp p) hp, not_imp_comm.mp (h1_supp' p) hp]
    · by_cases hp : p ∈ S
      · exact (hfun p hp).2
      · rw [not_imp_comm.mp (h2_supp p) hp, not_imp_comm.mp (h2_supp' p) hp]
  have hterm_eq : ∀ ab ∈ F,
      (∏ p ∈ S, (w p / 2) ^ (ab.1 p + ab.2 p) / ((ab.1 p).factorial * (ab.2 p).factorial : ℝ)) =
        K (φ ab) := fun ab _ ↦ by
    dsimp [K, g, φ]; exact (Finset.prod_attach S fun p ↦ _).symm
  rw [hprod_eq, cosBlockCoeff, Finset.sum_congr rfl hterm_eq, ← Finset.sum_image hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) fun f _ _ ↦ ?_
  exact Finset.prod_nonneg fun x _ ↦ by have hx := hw x.val x.property; dsimp [g]; positivity

private lemma mem_cosSignedSupport_spec [DecidableEq (ℕ → ℕ)] [DecidableEq (ℕ → ℤ)]
    {S : Finset ℕ} {r : ℕ} {ℓ : ℕ → ℤ} (hℓ : ℓ ∈ cosSignedSupport S r) :
    (∀ p, ℓ p ≠ 0 → p ∈ S) ∧ (∀ p ∈ S, ℓ p ∈ Finset.Icc (-(r : ℤ)) r) ∧
      ∑ p ∈ S, (ℓ p).natAbs ≤ r := by
  rw [cosSignedSupport] at hℓ
  rcases Finset.mem_image.mp hℓ with ⟨ab, hab, rfl⟩
  obtain ⟨h1, h2, hsum⟩ := mem_pairSimplex.mp hab
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
  · by_contra hnot
    have ha0 := not_imp_comm.mp (h1 p) hnot
    have hb0 := not_imp_comm.mp (h2 p) hnot
    exact hp (by simp [pairToInt, ha0, hb0])
  · have hb_le : ab.2 p ≤ r :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hp).trans (by omega)
    dsimp [pairToInt]; omega
  · have ha_le : ab.1 p ≤ r :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hp).trans (by omega)
    dsimp [pairToInt]; omega
  · calc ∑ p ∈ S, (pairToInt ab p).natAbs
        ≤ ∑ p ∈ S, (ab.1 p + ab.2 p) := Finset.sum_le_sum fun p _ ↦ by
          dsimp [pairToInt]; omega
      _ = (∑ p ∈ S, ab.1 p) + ∑ p ∈ S, ab.2 p := Finset.sum_add_distrib
      _ ≤ r := hsum

private lemma prod_prime_pow_natAbs_le_of_mem_cosSignedSupport
    [DecidableEq (ℕ → ℕ)] [DecidableEq (ℕ → ℤ)] {S : Finset ℕ} {r : ℕ} {ℓ : ℕ → ℤ}
    (hℓ : ℓ ∈ cosSignedSupport S r) :
    ∏ p ∈ S, p ^ (ℓ p).natAbs ≤ (max 1 (S.sup id)) ^ r := by
  have hsum := (mem_cosSignedSupport_spec hℓ).2.2
  by_cases hS : S.Nonempty
  · have hmax : 1 ≤ max 1 (S.sup id) := le_max_left 1 _
    calc ∏ p ∈ S, p ^ (ℓ p).natAbs
        ≤ ∏ p ∈ S, (max 1 (S.sup id)) ^ (ℓ p).natAbs :=
          Finset.prod_le_prod fun p hp ↦
            Nat.pow_le_pow_left ((Finset.le_sup (f := id) hp).trans (le_max_right 1 _)) _
      _ = (max 1 (S.sup id)) ^ ∑ p ∈ S, (ℓ p).natAbs := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ (max 1 (S.sup id)) ^ r := Nat.pow_le_pow_right hmax hsum
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]; simp

private lemma sum_div_factorial_eq_sum_compositionSimplex (S : Finset ℕ) (f : ℕ → ℂ) (k : ℕ) :
    (∑ p ∈ S, f p) ^ k / (k.factorial : ℂ) =
      ∑ u ∈ compositionSimplex S k, ∏ p ∈ S, (f p ^ u p / ((u p).factorial : ℂ)) := by
  rw [sum_multinomialCoeff_mul_prod, Finset.sum_div]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have husum : ∑ p ∈ S, u p = k := (mem_compositionSimplex.mp hu).1
  have hspec : (∏ p ∈ S, ((u p).factorial : ℂ)) * (multinomialCoeff S u : ℂ) =
      (k.factorial : ℂ) := by
    exact_mod_cast (by
      rw [multinomialCoeff_def, Nat.multinomial_spec, husum] :
      (∏ p ∈ S, (u p).factorial) * multinomialCoeff S u = k.factorial)
  have hprod_ne : (∏ p ∈ S, ((u p).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hm_ne : (multinomialCoeff S u : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (multinomialCoeff_pos S u).ne'
  rw [Finset.prod_div_distrib, ← hspec]
  field_simp [hprod_ne, hk_ne, hm_ne]

private lemma truncExp_sum_cos_eq [DecidableEq (ℕ → ℕ)] [DecidableEq (ℕ → ℤ)]
    (S : Finset ℕ) (r κ : ℕ) (w : ℕ → ℝ) (t : ℝ) :
    truncExp r (∑ p ∈ S, (w p : ℂ) * (Real.cos ((κ : ℝ) * t * Real.log (p : ℝ)) : ℂ)) =
      ∑ ℓ ∈ cosSignedSupport S r,
        (cosBlockCoeff S r w ℓ : ℂ) *
          Complex.exp (Complex.I * (t : ℂ) *
            (((κ : ℝ) * ∑ p ∈ S, (ℓ p : ℝ) * Real.log (p : ℝ) : ℝ) : ℂ)) := by
  let Eplus : ℕ → ℂ := fun p ↦
    Complex.exp (Complex.I * (t : ℂ) * (((κ : ℝ) * Real.log (p : ℝ) : ℝ) : ℂ))
  let Eminus : ℕ → ℂ := fun p ↦
    Complex.exp (Complex.I * (t : ℂ) * ((-((κ : ℝ) * Real.log (p : ℝ)) : ℝ) : ℂ))
  let X : ℂ := ∑ p ∈ S, ((w p / 2 : ℝ) : ℂ) * Eplus p
  let Y : ℂ := ∑ p ∈ S, ((w p / 2 : ℝ) : ℂ) * Eminus p
  have hcos_split :
      (∑ p ∈ S, (w p : ℂ) * (Real.cos ((κ : ℝ) * t * Real.log (p : ℝ)) : ℂ)) = X + Y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Complex.ofReal_cos, Complex.cos]
    have hE1 : Complex.exp ((((κ : ℝ) * t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I) =
        Eplus p := by
      dsimp [Eplus]; congr 1; push_cast; ring
    have hE2 : Complex.exp (-((((κ : ℝ) * t * Real.log (p : ℝ) : ℝ) : ℂ)) * Complex.I) =
        Eminus p := by
      dsimp [Eminus]; congr 1; push_cast; ring
    rw [hE1, hE2]; push_cast; ring
  have hXY_pow : ∀ m : ℕ,
      (X + Y) ^ m / (m.factorial : ℂ) =
        ∑ k ∈ Finset.range (m + 1),
          (X ^ k / (k.factorial : ℂ)) * (Y ^ (m - k) / ((m - k).factorial : ℂ)) := fun m ↦ by
    rw [add_pow, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hfac : ((k.factorial : ℂ) * ((m - k).factorial : ℂ)) * (m.choose k : ℂ) =
        (m.factorial : ℂ) := by
      exact_mod_cast (by
        rw [Nat.mul_comm, ← Nat.mul_assoc, Nat.choose_mul_factorial_mul_factorial hkm] :
        k.factorial * (m - k).factorial * m.choose k = m.factorial)
    have hne1 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne2 : ((m - k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne3 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hch : (m.choose k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkm).ne'
    rw [← hfac]; field_simp [hne1, hne2, hne3, hch]
  have hterm_prod : ∀ u v : ℕ → ℕ,
      (∏ p ∈ S, (((w p / 2 : ℝ) : ℂ) * Eplus p) ^ u p / ((u p).factorial : ℂ)) *
          (∏ p ∈ S, (((w p / 2 : ℝ) : ℂ) * Eminus p) ^ v p / ((v p).factorial : ℂ)) =
        (∏ p ∈ S,
            (((w p / 2) ^ (u p + v p) / ((u p).factorial * (v p).factorial : ℝ) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (t : ℂ) *
            (((κ : ℝ) * ∑ p ∈ S, ((pairToInt (u, v) p : ℤ) : ℝ) *
              Real.log (p : ℝ) : ℝ) : ℂ)) := fun u v ↦ by
    have h1 : (∏ p ∈ S, (((w p / 2 : ℝ) : ℂ) * Eplus p) ^ u p / ((u p).factorial : ℂ)) =
        (∏ p ∈ S, (((w p / 2) ^ (u p) / ((u p).factorial : ℝ) : ℝ) : ℂ)) *
          ∏ p ∈ S, Eplus p ^ u p := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun p _ ↦ by push_cast; rw [mul_pow]; ring
    have h2 : (∏ p ∈ S, (((w p / 2 : ℝ) : ℂ) * Eminus p) ^ v p / ((v p).factorial : ℂ)) =
        (∏ p ∈ S, (((w p / 2) ^ (v p) / ((v p).factorial : ℝ) : ℝ) : ℂ)) *
          ∏ p ∈ S, Eminus p ^ v p := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun p _ ↦ by push_cast; rw [mul_pow]; ring
    have hcoef :
        (∏ p ∈ S, (((w p / 2) ^ (u p) / ((u p).factorial : ℝ) : ℝ) : ℂ)) *
            (∏ p ∈ S, (((w p / 2) ^ (v p) / ((v p).factorial : ℝ) : ℝ) : ℂ)) =
          ∏ p ∈ S,
            (((w p / 2) ^ (u p + v p) / ((u p).factorial * (v p).factorial : ℝ) : ℝ) : ℂ) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      push_cast; rw [pow_add]; ring
    have hlin : (κ : ℝ) * ∑ p ∈ S, ((pairToInt (u, v) p : ℤ) : ℝ) * Real.log (p : ℝ) =
        (∑ p ∈ S, (u p : ℝ) * ((κ : ℝ) * Real.log (p : ℝ))) +
          ∑ p ∈ S, (v p : ℝ) * (-((κ : ℝ) * Real.log (p : ℝ))) := by
      simp only [pairToInt, Int.cast_sub, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib,
        mul_neg, Finset.sum_neg_distrib, ← sub_eq_add_neg]
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun p _ ↦ by ring
    have hexp : (∏ p ∈ S, Eplus p ^ u p) * (∏ p ∈ S, Eminus p ^ v p) =
        Complex.exp (Complex.I * (t : ℂ) *
          (((κ : ℝ) * ∑ p ∈ S, ((pairToInt (u, v) p : ℤ) : ℝ) *
            Real.log (p : ℝ) : ℝ) : ℂ)) := by
      simp_rw [Eplus, Eminus, ← Complex.exp_natCast_mul]
      rw [← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add, hlin]
      congr 1; push_cast; simp only [mul_add, Finset.mul_sum]
      refine congr_arg₂ (· + ·) (Finset.sum_congr rfl fun p _ ↦ by ring)
        (Finset.sum_congr rfl fun p _ ↦ by ring)
    rw [h1, h2, mul_mul_mul_comm, hcoef, hexp]
  let G : (ℕ → ℕ) × (ℕ → ℕ) → ℂ := fun ab ↦
    (∏ p ∈ S,
        (((w p / 2) ^ (ab.1 p + ab.2 p) / ((ab.1 p).factorial * (ab.2 p).factorial : ℝ) : ℝ) :
          ℂ)) *
      Complex.exp (Complex.I * (t : ℂ) *
        (((κ : ℝ) * ∑ p ∈ S, ((pairToInt ab p : ℤ) : ℝ) * Real.log (p : ℝ) : ℝ) : ℂ))
  have hsum_pair :
      truncExp r (∑ p ∈ S, (w p : ℂ) * (Real.cos ((κ : ℝ) * t * Real.log (p : ℝ)) : ℂ)) =
        ∑ ab ∈ pairSimplex S r, G ab := by
    rw [truncExp_def, hcos_split]
    simp_rw [hXY_pow]
    dsimp only [X, Y]
    simp_rw [sum_div_factorial_eq_sum_compositionSimplex]
    have hdisj_m : Set.Pairwise (Finset.range (r + 1) : Set ℕ) fun m₁ m₂ ↦
        Disjoint ((Finset.range (m₁ + 1)).biUnion fun u ↦
            compositionSimplex S u ×ˢ compositionSimplex S (m₁ - u))
          ((Finset.range (m₂ + 1)).biUnion fun u ↦
            compositionSimplex S u ×ˢ compositionSimplex S (m₂ - u)) := by
      intro m₁ _ m₂ _ hne
      rw [Finset.disjoint_left]
      rintro ab hab1 hab2
      rcases Finset.mem_biUnion.mp hab1 with ⟨u₁, hu₁, hab1'⟩
      rcases Finset.mem_biUnion.mp hab2 with ⟨u₂, hu₂, hab2'⟩
      rcases Finset.mem_product.mp hab1' with ⟨ha1, hb1⟩
      rcases Finset.mem_product.mp hab2' with ⟨ha2, hb2⟩
      have h1 := (mem_compositionSimplex.mp ha1).1
      have h2 := (mem_compositionSimplex.mp hb1).1
      have h3 := (mem_compositionSimplex.mp ha2).1
      have h4 := (mem_compositionSimplex.mp hb2).1
      rw [Finset.mem_range, Nat.lt_succ_iff] at hu₁ hu₂
      exact hne (by omega)
    have hdisj_u : ∀ m : ℕ, Set.Pairwise (Finset.range (m + 1) : Set ℕ) fun u₁ u₂ ↦
        Disjoint (compositionSimplex S u₁ ×ˢ compositionSimplex S (m - u₁))
          (compositionSimplex S u₂ ×ˢ compositionSimplex S (m - u₂)) := fun m u₁ _ u₂ _ hne ↦ by
      dsimp only
      rw [Finset.disjoint_left]
      rintro ab hab1 hab2
      have h1 := (mem_compositionSimplex.mp (Finset.mem_product.mp hab1).1).1
      have h2 := (mem_compositionSimplex.mp (Finset.mem_product.mp hab2).1).1
      exact hne (h1.symm.trans h2)
    rw [pairSimplex, Finset.sum_biUnion hdisj_m]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_biUnion (hdisj_u m)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ hterm_prod u v
  rw [hsum_pair, ← Finset.sum_fiberwise_of_maps_to
    (fun ab hab ↦ Finset.mem_image_of_mem pairToInt hab) G, ← cosSignedSupport]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hfib : ∀ ab ∈ (pairSimplex S r).filter (fun ab ↦ pairToInt ab = ℓ), G ab =
      (∏ p ∈ S,
          (((w p / 2) ^ (ab.1 p + ab.2 p) /
            ((ab.1 p).factorial * (ab.2 p).factorial : ℝ) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (t : ℂ) *
          (((κ : ℝ) * ∑ p ∈ S, (ℓ p : ℝ) * Real.log (p : ℝ) : ℝ) : ℂ)) :=
    fun ab hab ↦ by
      have heq := (Finset.mem_filter.mp hab).2
      dsimp [G]; rw [heq]
  rw [Finset.sum_congr rfl hfib, ← Finset.sum_mul]
  congr 1
  simp only [cosBlockCoeff, Complex.ofReal_sum, Complex.ofReal_prod]

private def multiBlockSupport [DecidableEq (ℕ → ℕ)] [DecidableEq (ℕ → ℤ)]
    (J : ℕ) (B : ℕ → Finset ℕ) (r : ℕ → ℕ) : Finset (ℕ → ℤ) :=
  ((Finset.range (J + 1)).pi (fun i ↦ cosSignedSupport (B i) (r i))).image
    fun f p ↦ ∑ x ∈ (Finset.range (J + 1)).attach, f x.val x.property p

private noncomputable def multiBlockCoeff [DecidableEq (ℕ → ℕ)] [DecidableEq (ℕ → ℤ)]
    (J : ℕ) (B : ℕ → Finset ℕ) (r : ℕ → ℕ) (a : ℕ → ℝ) (L : ℕ → ℤ) : ℝ :=
  ∏ i ∈ Finset.range (J + 1), cosBlockCoeff (B i) (r i) a (fun p ↦ if p ∈ B i then L p else 0)

private def rBlock (J : ℕ) (B : ℕ → Finset ℕ) (r : ℕ → ℕ) (p : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (J + 1), if p ∈ B i then r i else 0

private lemma rBlock_eq_of_mem {J : ℕ} {B : ℕ → Finset ℕ}
    (hB_disj : ∀ i ≤ J, ∀ j ≤ J, i ≠ j → Disjoint (B i) (B j))
    (r : ℕ → ℕ) {i : ℕ} (hi : i ≤ J) {p : ℕ} (hp : p ∈ B i) :
    rBlock J B r p = r i := by
  rw [rBlock, Finset.sum_eq_single i]
  · simp [hp]
  · intro j hj hji
    have hj_le : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hnot : p ∉ B j := (Finset.disjoint_left.mp (hB_disj i hi j hj_le hji.symm)) hp
    simp [hnot]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hnot

private lemma rBlock_eq_zero_of_notMem {J : ℕ} {B : ℕ → Finset ℕ} (r : ℕ → ℕ) {p : ℕ}
    (hp : p ∉ (Finset.range (J + 1)).biUnion B) : rBlock J B r p = 0 := by
  rw [rBlock]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hnot : p ∉ B i := fun hpi ↦ hp (Finset.mem_biUnion.mpr ⟨i, hi, hpi⟩)
  simp [hnot]

private lemma multiBlock_expansion [DecidableEq (ℕ → ℕ)] [DecidableEq (ℕ → ℤ)]
    {J : ℕ} {B : ℕ → Finset ℕ}
    (hB_disj : ∀ i ≤ J, ∀ j ≤ J, i ≠ j → Disjoint (B i) (B j))
    (r : ℕ → ℕ) {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p) {M : ℕ}
    (hM : ∏ i ∈ Finset.range (J + 1), (max 1 ((B i).sup id)) ^ (r i) ≤ M) :
    (∀ t : ℝ, ∏ i ∈ Finset.range (J + 1), truncExp (r i) (cosPrimeSum (B i) a t : ℂ) =
        ∑ L ∈ multiBlockSupport J B r, (multiBlockCoeff J B r a L : ℂ) *
          Complex.exp (Complex.I * (t : ℂ) *
            (∑ p ∈ (Finset.range (J + 1)).biUnion B, (L p : ℝ) * Real.log (p : ℝ) : ℂ))) ∧
      (∀ L ∈ multiBlockSupport J B r,
        0 ≤ multiBlockCoeff J B r a L ∧
          multiBlockCoeff J B r a L ≤
            ∏ p ∈ (Finset.range (J + 1)).biUnion B, cosCoeff (rBlock J B r p) (a p) (L p) ∧
          (∀ p, L p ≠ 0 → p ∈ (Finset.range (J + 1)).biUnion B) ∧
          (∀ p ∈ (Finset.range (J + 1)).biUnion B,
            L p ∈ Finset.Icc (-(rBlock J B r p : ℤ)) (rBlock J B r p)) ∧
          ∏ p ∈ (Finset.range (J + 1)).biUnion B, p ^ (L p).natAbs ≤ M) := by
  let R := Finset.range (J + 1)
  let U := R.biUnion B
  let piS := R.pi fun i ↦ cosSignedSupport (B i) (r i)
  let toSum : ((i : ℕ) → i ∈ R → ℕ → ℤ) → (ℕ → ℤ) := fun f p ↦
    ∑ x ∈ R.attach, f x.val x.property p
  have hdisj_R : Set.Pairwise (R : Set ℕ) fun i j ↦ Disjoint (B i) (B j) :=
    fun i hi j hj hij ↦
      hB_disj i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
        j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hij
  have hpi_eval : ∀ f ∈ piS, ∀ i, ∀ hi : i ∈ R, ∀ p ∈ B i, toSum f p = f i hi p :=
    fun f hf i hi p hp ↦ by
      dsimp [toSum]
      rw [Finset.sum_eq_single ⟨i, hi⟩]
      · intro x _ hxi
        have hne : x.val ≠ i := fun h ↦ hxi (Subtype.ext h)
        have hnot : p ∉ B x.val :=
          Finset.disjoint_left.mp (hdisj_R hi x.property hne.symm) hp
        by_contra hnz
        exact hnot ((mem_cosSignedSupport_spec (Finset.mem_pi.mp hf x.val x.property)).1 p hnz)
      · intro hnot; exact absurd (Finset.mem_attach _ _) hnot
  have hpi_restr : ∀ f ∈ piS, ∀ i, ∀ hi : i ∈ R,
      (fun p ↦ if p ∈ B i then toSum f p else 0) = f i hi := fun f hf i hi ↦ by
    ext p; split_ifs with hp
    · exact hpi_eval f hf i hi p hp
    · by_contra hnz
      exact hp ((mem_cosSignedSupport_spec (Finset.mem_pi.mp hf i hi)).1 p (Ne.symm hnz))
  have hinj : Set.InjOn toSum piS := fun f₁ hf₁ f₂ hf₂ heq ↦ by
    ext i hi p
    rw [← hpi_restr f₁ hf₁ i hi, ← hpi_restr f₂ hf₂ i hi, heq]
  refine ⟨fun t ↦ ?_, fun L hL ↦ ?_⟩
  · have hprod1 :
        ∏ i ∈ R, truncExp (r i) (cosPrimeSum (B i) a t : ℂ) =
          ∏ i ∈ R, ∑ ℓ ∈ cosSignedSupport (B i) (r i),
            (cosBlockCoeff (B i) (r i) a ℓ : ℂ) *
              Complex.exp (Complex.I * (t : ℂ) *
                (∑ p ∈ B i, (ℓ p : ℝ) * Real.log (p : ℝ) : ℂ)) :=
      Finset.prod_congr rfl fun i _ ↦ by
        have hc : (cosPrimeSum (B i) a t : ℂ) =
            ∑ p ∈ B i, (a p : ℂ) * (Real.cos (((1 : ℕ) : ℝ) * t * Real.log (p : ℝ)) : ℂ) := by
          rw [cosPrimeSum_def, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun p _ ↦ by push_cast; simp
        rw [hc, truncExp_sum_cos_eq (B i) (r i) 1 a t]
        refine Finset.sum_congr rfl fun ℓ _ ↦ by simp
    rw [hprod1, Finset.prod_sum R (fun i ↦ cosSignedSupport (B i) (r i))]
    have hprod2 : ∀ f ∈ piS,
        (∏ x ∈ R.attach, (cosBlockCoeff (B x.val) (r x.val) a (f x.val x.property) : ℂ) *
            Complex.exp (Complex.I * (t : ℂ) *
              (∑ p ∈ B x.val, ((f x.val x.property p : ℤ) : ℝ) * Real.log (p : ℝ) : ℂ))) =
          (multiBlockCoeff J B r a (toSum f) : ℂ) *
            Complex.exp (Complex.I * (t : ℂ) *
              (∑ p ∈ U, (toSum f p : ℝ) * Real.log (p : ℝ) : ℂ)) := fun f hf ↦ by
      rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
      congr 1
      · rw [multiBlockCoeff, Complex.ofReal_prod, ← Finset.prod_attach R]
        exact Finset.prod_congr rfl fun x _ ↦ by rw [hpi_restr f hf x.val x.property]
      · congr 1
        rw [← Finset.mul_sum]; congr 1
        rw [Finset.sum_biUnion hdisj_R, ← Finset.sum_attach R]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun p hp ↦ ?_
        rw [hpi_eval f hf x.val x.property p hp]
    rw [Finset.sum_congr rfl hprod2, multiBlockSupport, Finset.sum_image hinj]
  · rcases Finset.mem_image.mp hL with ⟨f, hf, rfl⟩
    have hnn : 0 ≤ multiBlockCoeff J B r a (toSum f) :=
      Finset.prod_nonneg fun i _ ↦ cosBlockCoeff_nonneg (B i) (r i) (fun p _ ↦ ha p) _
    have hle : multiBlockCoeff J B r a (toSum f) ≤
        ∏ p ∈ U, cosCoeff (rBlock J B r p) (a p) (toSum f p) := by
      calc multiBlockCoeff J B r a (toSum f)
          ≤ ∏ i ∈ R, ∏ p ∈ B i, cosCoeff (r i) (a p)
              (if p ∈ B i then toSum f p else 0) :=
            Finset.prod_le_prod₀ (fun i _ ↦ cosBlockCoeff_nonneg _ _ (fun _ _ ↦ ha _) _)
              fun i _ ↦ cosBlockCoeff_le_prod_cosCoeff (B i) (r i) (fun _ _ ↦ ha _) _
        _ = ∏ i ∈ R, ∏ p ∈ B i, cosCoeff (rBlock J B r p) (a p) (toSum f p) := by
            refine Finset.prod_congr rfl fun i hi ↦ Finset.prod_congr rfl fun p hp ↦ ?_
            have hi_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [rBlock_eq_of_mem hB_disj r hi_le hp, ite_eq_left hp]
        _ = ∏ p ∈ U, cosCoeff (rBlock J B r p) (a p) (toSum f p) :=
            (Finset.prod_biUnion hdisj_R).symm
    have hsupp : ∀ p, toSum f p ≠ 0 → p ∈ U := fun p hp ↦ by
      by_contra hnot
      apply hp; dsimp [toSum]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_contra hnz
      exact hnot (Finset.mem_biUnion.mpr ⟨x.val, x.property,
        (mem_cosSignedSupport_spec (Finset.mem_pi.mp hf x.val x.property)).1 p hnz⟩)
    have hicc : ∀ p ∈ U,
        toSum f p ∈ Finset.Icc (-(rBlock J B r p : ℤ)) (rBlock J B r p) := fun p hp ↦ by
      rcases Finset.mem_biUnion.mp hp with ⟨i, hi, hpi⟩
      have hi_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [hpi_eval f hf i hi p hpi, rBlock_eq_of_mem hB_disj r hi_le hpi]
      exact (mem_cosSignedSupport_spec (Finset.mem_pi.mp hf i hi)).2.1 p hpi
    have hprod_le : ∏ p ∈ U, p ^ (toSum f p).natAbs ≤ M := by
      calc ∏ p ∈ U, p ^ (toSum f p).natAbs
          = ∏ i ∈ R, ∏ p ∈ B i, p ^ (toSum f p).natAbs := Finset.prod_biUnion hdisj_R
        _ = ∏ x ∈ R.attach, ∏ p ∈ B x.val, p ^ (toSum f p).natAbs :=
            (Finset.prod_attach R (fun i ↦ ∏ p ∈ B i, p ^ (toSum f p).natAbs)).symm
        _ = ∏ x ∈ R.attach, ∏ p ∈ B x.val, p ^ (f x.val x.property p).natAbs := by
            refine Finset.prod_congr rfl fun x _ ↦ Finset.prod_congr rfl fun p hp ↦ ?_
            rw [hpi_eval f hf x.val x.property p hp]
        _ ≤ ∏ x ∈ R.attach, (max 1 ((B x.val).sup id)) ^ r x.val :=
            Finset.prod_le_prod fun x _ ↦
              prod_prime_pow_natAbs_le_of_mem_cosSignedSupport
                (Finset.mem_pi.mp hf x.val x.property)
        _ = ∏ i ∈ R, (max 1 ((B i).sup id)) ^ r i :=
            Finset.prod_attach R (fun i ↦ (max 1 ((B i).sup id)) ^ r i)
        _ ≤ M := hM
    exact ⟨hnn, hle, hsupp, hicc, hprod_le⟩

private lemma factorization_prod_prime_pow {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (e : ℕ → ℕ) (q : ℕ) :
    (∏ p ∈ S, p ^ e p).factorization q = if q ∈ S then e q else 0 := by
  rw [Nat.factorization_prod fun p hp ↦ pow_ne_zero _ (hS p hp).ne_zero,
    sum_apply]
  have hterm : ∑ p ∈ S, (p ^ e p).factorization q =
      ∑ p ∈ S, if q = p then e p else 0 := Finset.sum_congr rfl fun p hp ↦ by
    rw [Nat.factorization_pow, smul_apply, smul_eq_mul, (hS p hp).factorization,
      Finsupp.single_apply]
    split_ifs <;> simp
  rw [hterm, Finset.sum_ite_eq S q]

private def posPart (W : Finset ℕ) (n : ℕ → ℤ) : ℕ :=
  ∏ p ∈ W, p ^ (if 0 ≤ n p then (n p).natAbs else 0)

private def negPart (W : Finset ℕ) (n : ℕ → ℤ) : ℕ :=
  ∏ p ∈ W, p ^ (if n p < 0 then (n p).natAbs else 0)

private lemma posPart_pos {W : Finset ℕ} (hW : ∀ p ∈ W, p.Prime) (n : ℕ → ℤ) :
    0 < posPart W n :=
  Finset.prod_pos fun p hp ↦ pow_pos (hW p hp).pos _

private lemma negPart_pos {W : Finset ℕ} (hW : ∀ p ∈ W, p.Prime) (n : ℕ → ℤ) :
    0 < negPart W n :=
  Finset.prod_pos fun p hp ↦ pow_pos (hW p hp).pos _

private lemma log_posPart_sub_log_negPart {W : Finset ℕ} (hW : ∀ p ∈ W, p.Prime)
    (n : ℕ → ℤ) :
    Real.log (posPart W n : ℝ) - Real.log (negPart W n : ℝ) =
      ∑ p ∈ W, (n p : ℝ) * Real.log (p : ℝ) := by
  have hpos_ne : ∀ p ∈ W, ((p ^ (if 0 ≤ n p then (n p).natAbs else 0) : ℕ) : ℝ) ≠ 0 :=
    fun p hp ↦ Nat.cast_ne_zero.mpr (pow_ne_zero _ (hW p hp).ne_zero)
  have hneg_ne : ∀ p ∈ W, ((p ^ (if n p < 0 then (n p).natAbs else 0) : ℕ) : ℝ) ≠ 0 :=
    fun p hp ↦ Nat.cast_ne_zero.mpr (pow_ne_zero _ (hW p hp).ne_zero)
  rw [posPart, negPart, Nat.cast_prod, Nat.cast_prod, Real.log_prod hpos_ne,
    Real.log_prod hneg_ne, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow, ← sub_mul]
  congr 1
  by_cases h : 0 ≤ n p
  · have hnot : ¬ (n p < 0) := by omega
    simp [h, hnot]
  · have hlt : n p < 0 := by omega
    simp only [h, hlt, ↓reduceIte, Nat.cast_zero, zero_sub]
    exact_mod_cast (by omega : -((n p).natAbs : ℤ) = n p)

private lemma posPart_mul_negPart_eq (W : Finset ℕ) (n : ℕ → ℤ) :
    posPart W n * negPart W n = ∏ p ∈ W, p ^ (n p).natAbs := by
  rw [posPart, negPart, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [← pow_add]
  by_cases h : 0 ≤ n p
  · have hnot : ¬ (n p < 0) := by omega
    simp [h, hnot]
  · have hlt : n p < 0 := by omega
    simp [h, hlt]

private def toGH (Lm : (ℕ → ℤ) × (ℕ → ℤ)) : ℕ → ℤ := fun p ↦ Lm.1 p + 2 * Lm.2 p

private def coupledSupport [DecidableEq (ℕ → ℕ)] [DecidableEq (ℕ → ℤ)]
    (J : ℕ) (B : ℕ → Finset ℕ) (r : ℕ → ℕ) (P_sq : Finset ℕ) (R₀ : ℕ) : Finset (ℕ → ℤ) :=
  ((multiBlockSupport J B r) ×ˢ (cosSignedSupport P_sq R₀)).image toGH

private noncomputable def coupledCoeff [DecidableEq (ℕ → ℕ)] [DecidableEq (ℕ → ℤ)]
    (J : ℕ) (B : ℕ → Finset ℕ) (r : ℕ → ℕ) (a : ℕ → ℝ) (P_sq : Finset ℕ) (R₀ : ℕ)
    (b : ℕ → ℝ) (n : ℕ → ℤ) : ℝ :=
  ∑ Lm ∈ ((multiBlockSupport J B r) ×ˢ (cosSignedSupport P_sq R₀)).filter
      (fun Lm ↦ toGH Lm = n),
    multiBlockCoeff J B r a Lm.1 * cosBlockCoeff P_sq R₀ b Lm.2

private lemma coupledGH_expansion [DecidableEq (ℕ → ℕ)] [DecidableEq (ℕ → ℤ)]
    {J : ℕ} {B : ℕ → Finset ℕ} (hB_prime : ∀ i ≤ J, ∀ p ∈ B i, p.Prime)
    (hB_disj : ∀ i ≤ J, ∀ j ≤ J, i ≠ j → Disjoint (B i) (B j))
    (r : ℕ → ℕ) {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p) {M : ℕ}
    (hM : ∏ i ∈ Finset.range (J + 1), (max 1 ((B i).sup id)) ^ (r i) ≤ M)
    {P_sq : Finset ℕ} (hP_prime : ∀ p ∈ P_sq, p.Prime) (R₀ : ℕ) {b : ℕ → ℝ}
    (hb : ∀ p, 0 ≤ b p) {M_sq : ℕ} (hM_sq_pos : 0 < M_sq)
    (hM_sq : (P_sq.sup id) ^ (2 * R₀) ≤ M_sq) :
    let U := (Finset.range (J + 1)).biUnion B
    let W := U ∪ P_sq
    let S_GH := coupledSupport J B r P_sq R₀
    let c_GH := coupledCoeff J B r a P_sq R₀ b
    (∀ t : ℝ,
        (∏ i ∈ Finset.range (J + 1), truncExp (r i) (cosPrimeSum (B i) a t : ℂ)) *
            truncExp R₀ (∑ p ∈ P_sq, (b p : ℂ) * (Real.cos (2 * t * Real.log (p : ℝ)) : ℂ)) =
          ∑ n ∈ S_GH, (c_GH n : ℂ) *
            Complex.exp (Complex.I * (t : ℂ) *
              (Real.log (posPart W n : ℝ) - Real.log (negPart W n : ℝ) : ℂ))) ∧
      (∀ n ∈ S_GH, (∀ p, n p ≠ 0 → p ∈ W) ∧
        posPart W n * negPart W n ≤ M * M_sq) ∧
      (∑ n ∈ S_GH, c_GH n ^ 2 ≤
        Real.exp (∑ i ∈ Finset.range (J + 1), ∑ p ∈ B i, a p ^ 2) *
          Real.exp (∑ p ∈ P_sq, ((if p ∈ U then a p ^ 2 else 0) * b p + b p ^ 2))) := by
  intro U W S_GH c_GH
  have hU_prime : ∀ p ∈ U, p.Prime := fun p hp ↦ by
    rcases Finset.mem_biUnion.mp hp with ⟨i, hi, hpi⟩
    exact hB_prime i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) p hpi
  have hW_prime : ∀ p ∈ W, p.Prime := fun p hp ↦ by
    rcases Finset.mem_union.mp hp with hpU | hpP
    · exact hU_prime p hpU
    · exact hP_prime p hpP
  obtain ⟨hG_t, hG_prop⟩ := multiBlock_expansion hB_disj r ha hM
  let aBlock : ℕ → ℝ := fun p ↦ if p ∈ U then a p else 0
  let RBlock : ℕ → ℕ := fun p ↦ if p ∈ P_sq then R₀ else 0
  let bBlock : ℕ → ℝ := fun p ↦ if p ∈ P_sq then b p else 0
  refine ⟨fun t ↦ ?_, fun n hn ↦ ?_, ?_⟩
  · have hH_t :
        truncExp R₀ (∑ p ∈ P_sq, (b p : ℂ) * (Real.cos (2 * t * Real.log (p : ℝ)) : ℂ)) =
          ∑ m ∈ cosSignedSupport P_sq R₀, (cosBlockCoeff P_sq R₀ b m : ℂ) *
            Complex.exp (Complex.I * (t : ℂ) *
              ((2 : ℝ) * ∑ p ∈ P_sq, (m p : ℝ) * Real.log (p : ℝ) : ℂ)) := by
      have h2 : (∑ p ∈ P_sq, (b p : ℂ) * (Real.cos (2 * t * Real.log (p : ℝ)) : ℂ)) =
          ∑ p ∈ P_sq, (b p : ℂ) * (Real.cos (((2 : ℕ) : ℝ) * t * Real.log (p : ℝ)) : ℂ) := by
        refine Finset.sum_congr rfl fun p _ ↦ by simp
      rw [h2, truncExp_sum_cos_eq P_sq R₀ 2 b t]
      refine Finset.sum_congr rfl fun m _ ↦ by simp
    rw [hG_t t, hH_t, Finset.sum_mul_sum, ← Finset.sum_product']
    have hprod_term : ∀ Lm ∈ (multiBlockSupport J B r) ×ˢ (cosSignedSupport P_sq R₀),
        ((multiBlockCoeff J B r a Lm.1 : ℂ) *
            Complex.exp (Complex.I * (t : ℂ) *
              (∑ p ∈ U, (Lm.1 p : ℝ) * Real.log (p : ℝ) : ℂ))) *
          ((cosBlockCoeff P_sq R₀ b Lm.2 : ℂ) *
            Complex.exp (Complex.I * (t : ℂ) *
              ((2 : ℝ) * ∑ p ∈ P_sq, (Lm.2 p : ℝ) * Real.log (p : ℝ) : ℂ))) =
          ((multiBlockCoeff J B r a Lm.1 * cosBlockCoeff P_sq R₀ b Lm.2 : ℝ) : ℂ) *
            Complex.exp (Complex.I * (t : ℂ) *
              (Real.log (posPart W (toGH Lm) : ℝ) -
                Real.log (negPart W (toGH Lm) : ℝ) : ℂ)) := by
      intro Lm hLm
      rcases Finset.mem_product.mp hLm with ⟨hL, hm⟩
      have hL_supp := (hG_prop Lm.1 hL).2.2.1
      have hm_supp := (mem_cosSignedSupport_spec hm).1
      have hsum1 : ∑ p ∈ U, (Lm.1 p : ℝ) * Real.log (p : ℝ) =
          ∑ p ∈ W, (Lm.1 p : ℝ) * Real.log (p : ℝ) :=
        Finset.sum_subset Finset.subset_union_left fun p _ hpU ↦ by
          have hp0 : Lm.1 p = 0 := by by_contra hnz; exact hpU (hL_supp p hnz)
          simp [hp0]
      have hsum2 : ∑ p ∈ P_sq, (Lm.2 p : ℝ) * Real.log (p : ℝ) =
          ∑ p ∈ W, (Lm.2 p : ℝ) * Real.log (p : ℝ) :=
        Finset.sum_subset Finset.subset_union_right fun p _ hpP ↦ by
          have hp0 : Lm.2 p = 0 := by by_contra hnz; exact hpP (hm_supp p hnz)
          simp [hp0]
      have hexp :
          Complex.exp (Complex.I * (t : ℂ) * (∑ p ∈ U, (Lm.1 p : ℝ) * Real.log (p : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (t : ℂ) *
                ((2 : ℝ) * ∑ p ∈ P_sq, (Lm.2 p : ℝ) * Real.log (p : ℝ) : ℂ)) =
            Complex.exp (Complex.I * (t : ℂ) *
              (Real.log (posPart W (toGH Lm) : ℝ) -
                Real.log (negPart W (toGH Lm) : ℝ) : ℂ)) := by
        have hlin : (∑ p ∈ U, (Lm.1 p : ℝ) * Real.log (p : ℝ)) +
              (2 : ℝ) * ∑ p ∈ P_sq, (Lm.2 p : ℝ) * Real.log (p : ℝ) =
            Real.log (posPart W (toGH Lm) : ℝ) - Real.log (negPart W (toGH Lm) : ℝ) := by
          rw [log_posPart_sub_log_negPart hW_prime, hsum1, hsum2, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          simp only [toGH, Int.cast_add, Int.cast_mul, Int.cast_ofNat]; ring
        rw [← Complex.exp_add]
        congr 1
        have hlin_c := congrArg (fun x : ℝ ↦ (x : ℂ)) hlin
        push_cast at hlin_c ⊢
        rw [← mul_add, hlin_c]
      rw [mul_mul_mul_comm, ← Complex.ofReal_mul, hexp]
    rw [Finset.sum_congr rfl hprod_term, ← Finset.sum_fiberwise_of_maps_to
      (fun Lm hLm ↦ Finset.mem_image_of_mem toGH hLm),
      ← show coupledSupport J B r P_sq R₀ = S_GH from rfl]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hfib : ∀ Lm ∈ ((multiBlockSupport J B r) ×ˢ (cosSignedSupport P_sq R₀)).filter
          (fun Lm ↦ toGH Lm = n),
        ((multiBlockCoeff J B r a Lm.1 * cosBlockCoeff P_sq R₀ b Lm.2 : ℝ) : ℂ) *
            Complex.exp (Complex.I * (t : ℂ) *
              (Real.log (posPart W (toGH Lm) : ℝ) -
                Real.log (negPart W (toGH Lm) : ℝ) : ℂ)) =
          ((multiBlockCoeff J B r a Lm.1 * cosBlockCoeff P_sq R₀ b Lm.2 : ℝ) : ℂ) *
            Complex.exp (Complex.I * (t : ℂ) *
              (Real.log (posPart W n : ℝ) - Real.log (negPart W n : ℝ) : ℂ)) :=
      fun Lm hLm ↦ by rw [(Finset.mem_filter.mp hLm).2]
    rw [Finset.sum_congr rfl hfib, ← Finset.sum_mul, ← Complex.ofReal_sum]; rfl
  · rcases Finset.mem_image.mp hn with ⟨⟨L, m⟩, hLm, rfl⟩
    rcases Finset.mem_product.mp hLm with ⟨hL, hm⟩
    have hL_prop := hG_prop L hL
    have hm_spec := mem_cosSignedSupport_spec hm
    have hsupp : ∀ p, toGH (L, m) p ≠ 0 → p ∈ W := fun p hp ↦ by
      by_contra hnot; apply hp; dsimp [toGH]
      have hL0 : L p = 0 := by
        by_contra hnz; exact hnot (Finset.mem_union_left P_sq (hL_prop.2.2.1 p hnz))
      have hm0 : m p = 0 := by
        by_contra hnz; exact hnot (Finset.mem_union_right U (hm_spec.1 p hnz))
      simp [hL0, hm0]
    have hprod_L : ∏ p ∈ W, p ^ (L p).natAbs ≤ M := by
      have heq : ∏ p ∈ U, p ^ (L p).natAbs = ∏ p ∈ W, p ^ (L p).natAbs :=
        Finset.prod_subset Finset.subset_union_left fun p _ hpU ↦ by
          have hp0 : L p = 0 := by by_contra hnz; exact hpU (hL_prop.2.2.1 p hnz)
          simp [hp0]
      rw [← heq]; exact hL_prop.2.2.2.2
    have hprod_m : ∏ p ∈ W, p ^ (2 * (m p).natAbs) ≤ M_sq := by
      have heq : ∏ p ∈ W, p ^ (2 * (m p).natAbs) = (∏ p ∈ P_sq, p ^ (m p).natAbs) ^ 2 := by
        have hsub : ∏ p ∈ P_sq, p ^ (2 * (m p).natAbs) = ∏ p ∈ W, p ^ (2 * (m p).natAbs) :=
          Finset.prod_subset Finset.subset_union_right fun p _ hpP ↦ by
            have hp0 : m p = 0 := by by_contra hnz; exact hpP (hm_spec.1 p hnz)
            simp [hp0]
        calc ∏ p ∈ W, p ^ (2 * (m p).natAbs)
            = ∏ p ∈ P_sq, p ^ (2 * (m p).natAbs) := hsub.symm
          _ = ∏ p ∈ P_sq, (p ^ (m p).natAbs) ^ 2 :=
              Finset.prod_congr rfl fun p _ ↦ by rw [mul_comm, pow_mul]
          _ = (∏ p ∈ P_sq, p ^ (m p).natAbs) ^ 2 := Finset.prod_pow _ _ _
      rw [heq]
      by_cases hP_ne : P_sq.Nonempty
      · have h1 : 1 ≤ P_sq.sup id := by
          obtain ⟨p₀, hp₀⟩ := hP_ne
          exact le_trans (hP_prime p₀ hp₀).one_lt.le (Finset.le_sup (f := id) hp₀)
        have hm_pow := prod_prime_pow_natAbs_le_of_mem_cosSignedSupport hm
        rw [max_eq_right h1] at hm_pow
        calc (∏ p ∈ P_sq, p ^ (m p).natAbs) ^ 2
            ≤ ((P_sq.sup id) ^ R₀) ^ 2 := Nat.pow_le_pow_left hm_pow 2
          _ = (P_sq.sup id) ^ (2 * R₀) := by rw [← pow_mul, mul_comm]
          _ ≤ M_sq := hM_sq
      · rw [Finset.not_nonempty_iff_eq_empty.mp hP_ne, Finset.prod_empty, one_pow]
        exact hM_sq_pos
    have hprod_W : posPart W (toGH (L, m)) * negPart W (toGH (L, m)) ≤ M * M_sq := by
      rw [posPart_mul_negPart_eq]
      calc ∏ p ∈ W, p ^ (toGH (L, m) p).natAbs
          ≤ ∏ p ∈ W, p ^ ((L p).natAbs + 2 * (m p).natAbs) :=
            Finset.prod_le_prod fun p hp ↦
              Nat.pow_le_pow_right (hW_prime p hp).pos (by dsimp [toGH]; omega)
        _ = (∏ p ∈ W, p ^ (L p).natAbs) * ∏ p ∈ W, p ^ (2 * (m p).natAbs) := by
            simp_rw [pow_add]; exact Finset.prod_mul_distrib
        _ ≤ M * M_sq := Nat.mul_le_mul hprod_L hprod_m
    exact ⟨hsupp, hprod_W⟩
  · have hc_le : ∀ n ∈ S_GH, 0 ≤ c_GH n ∧
        c_GH n ≤
          ∏ p ∈ W, coupledCosCoeff (rBlock J B r p) (RBlock p) (aBlock p) (bBlock p) (n p) := by
      intro n _
      have hc_nn : 0 ≤ c_GH n := Finset.sum_nonneg fun Lm hLm ↦ by
        rcases Finset.mem_product.mp (Finset.mem_filter.mp hLm).1 with ⟨hL, _⟩
        exact mul_nonneg (hG_prop Lm.1 hL).1 (cosBlockCoeff_nonneg P_sq R₀ (fun p _ ↦ hb p) Lm.2)
      refine ⟨hc_nn, ?_⟩
      let t : ℕ → Finset (ℤ × ℤ) := fun p ↦
        (Finset.Icc (-(rBlock J B r p : ℤ)) (rBlock J B r p) ×ˢ
          Finset.Icc (-(RBlock p : ℤ)) (RBlock p)).filter (fun km ↦ km.1 + 2 * km.2 = n p)
      let g : ℕ → ℤ × ℤ → ℝ := fun p km ↦
        cosCoeff (rBlock J B r p) (aBlock p) km.1 * cosCoeff (RBlock p) (bBlock p) km.2
      let K : ((p : ℕ) → p ∈ W → ℤ × ℤ) → ℝ := fun f ↦
        ∏ x ∈ W.attach, g x.val (f x.val x.property)
      have hprod_eq :
          ∏ p ∈ W, coupledCosCoeff (rBlock J B r p) (RBlock p) (aBlock p) (bBlock p) (n p) =
            ∑ f ∈ W.pi t, K f := by
        have hcoup : ∀ p ∈ W,
            coupledCosCoeff (rBlock J B r p) (RBlock p) (aBlock p) (bBlock p) (n p) =
              ∑ km ∈ t p, g p km := fun p _ ↦ by
          rw [coupledCosCoeff_def, Finset.sum_filter, Finset.sum_product]
        rw [Finset.prod_congr rfl hcoup]; exact Finset.prod_sum W t g
      let F := ((multiBlockSupport J B r) ×ˢ (cosSignedSupport P_sq R₀)).filter
        (fun Lm ↦ toGH Lm = n)
      let φ : ((ℕ → ℤ) × (ℕ → ℤ)) → (p : ℕ) → p ∈ W → ℤ × ℤ := fun Lm p _ ↦ (Lm.1 p, Lm.2 p)
      have hmaps : ∀ Lm ∈ F, φ Lm ∈ W.pi t := fun Lm hLm ↦ by
        rcases Finset.mem_filter.mp hLm with ⟨hLm_mem, hLm_eq⟩
        rcases Finset.mem_product.mp hLm_mem with ⟨hL, hm⟩
        have hL_prop := hG_prop Lm.1 hL
        have hm_spec := mem_cosSignedSupport_spec hm
        refine Finset.mem_pi.mpr fun p _ ↦
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
        · by_cases hpU : p ∈ U
          · exact hL_prop.2.2.2.1 p hpU
          · have hp0 : Lm.1 p = 0 := by by_contra hnz; exact hpU (hL_prop.2.2.1 p hnz)
            dsimp [φ]; rw [hp0, rBlock_eq_zero_of_notMem r hpU]; simp
        · by_cases hpP : p ∈ P_sq
          · dsimp [φ, RBlock]; rw [ite_eq_left hpP]; exact hm_spec.2.1 p hpP
          · have hp0 : Lm.2 p = 0 := by by_contra hnz; exact hpP (hm_spec.1 p hnz)
            dsimp [φ, RBlock]; rw [hp0, ite_eq_right hpP]; simp
        · exact congr_fun hLm_eq p
      have hinj : Set.InjOn φ F := fun Lm₁ hLm₁ Lm₂ hLm₂ heq ↦ by
        rcases Finset.mem_product.mp (Finset.mem_filter.mp hLm₁).1 with ⟨hL₁, hm₁⟩
        rcases Finset.mem_product.mp (Finset.mem_filter.mp hLm₂).1 with ⟨hL₂, hm₂⟩
        have hL₁_s := (hG_prop Lm₁.1 hL₁).2.2.1
        have hL₂_s := (hG_prop Lm₂.1 hL₂).2.2.1
        have hm₁_s := (mem_cosSignedSupport_spec hm₁).1
        have hm₂_s := (mem_cosSignedSupport_spec hm₂).1
        have hfun : ∀ p ∈ W, Lm₁.1 p = Lm₂.1 p ∧ Lm₁.2 p = Lm₂.2 p := fun p hp ↦
          Prod.ext_iff.mp (congr_fun (congr_fun heq p) hp)
        ext p
        · by_cases hp : p ∈ W
          · exact (hfun p hp).1
          · have h1 : Lm₁.1 p = 0 := by
              by_contra hnz; exact hp (Finset.mem_union_left P_sq (hL₁_s p hnz))
            have h2 : Lm₂.1 p = 0 := by
              by_contra hnz; exact hp (Finset.mem_union_left P_sq (hL₂_s p hnz))
            rw [h1, h2]
        · by_cases hp : p ∈ W
          · exact (hfun p hp).2
          · have h1 : Lm₁.2 p = 0 := by
              by_contra hnz; exact hp (Finset.mem_union_right U (hm₁_s p hnz))
            have h2 : Lm₂.2 p = 0 := by
              by_contra hnz; exact hp (Finset.mem_union_right U (hm₂_s p hnz))
            rw [h1, h2]
      have hterm_le : ∀ Lm ∈ F,
          multiBlockCoeff J B r a Lm.1 * cosBlockCoeff P_sq R₀ b Lm.2 ≤ K (φ Lm) := by
        intro Lm hLm
        rcases Finset.mem_product.mp (Finset.mem_filter.mp hLm).1 with ⟨hL, hm⟩
        have hL_prop := hG_prop Lm.1 hL
        have hm_spec := mem_cosSignedSupport_spec hm
        have h1 : multiBlockCoeff J B r a Lm.1 ≤
            ∏ p ∈ W, cosCoeff (rBlock J B r p) (aBlock p) (Lm.1 p) := by
          refine hL_prop.2.1.trans_eq ?_
          have hcongr_U :
              ∏ p ∈ U, cosCoeff (rBlock J B r p) (a p) (Lm.1 p) =
                ∏ p ∈ U, cosCoeff (rBlock J B r p) (aBlock p) (Lm.1 p) :=
            Finset.prod_congr rfl fun p hp ↦ by dsimp [aBlock]; rw [ite_eq_left hp]
          rw [hcongr_U]
          exact Finset.prod_subset Finset.subset_union_left fun p _ hpU ↦ by
            have hp0 : Lm.1 p = 0 := by by_contra hnz; exact hpU (hL_prop.2.2.1 p hnz)
            dsimp [aBlock]
            rw [hp0, rBlock_eq_zero_of_notMem r hpU, ite_eq_right hpU, cosCoeff_zero_left]
            simp
        have h2 : cosBlockCoeff P_sq R₀ b Lm.2 ≤
            ∏ p ∈ W, cosCoeff (RBlock p) (bBlock p) (Lm.2 p) := by
          refine (cosBlockCoeff_le_prod_cosCoeff P_sq R₀ (fun p _ ↦ hb p) Lm.2).trans_eq ?_
          have hcongr_P :
              ∏ p ∈ P_sq, cosCoeff R₀ (b p) (Lm.2 p) =
                ∏ p ∈ P_sq, cosCoeff (RBlock p) (bBlock p) (Lm.2 p) :=
            Finset.prod_congr rfl fun p hp ↦ by
              dsimp [RBlock, bBlock]; rw [ite_eq_left hp, ite_eq_left hp]
          rw [hcongr_P]
          exact Finset.prod_subset Finset.subset_union_right fun p _ hpP ↦ by
            have hp0 : Lm.2 p = 0 := by by_contra hnz; exact hpP (hm_spec.1 p hnz)
            dsimp [RBlock, bBlock]
            rw [hp0, ite_eq_right hpP, ite_eq_right hpP, cosCoeff_zero_left]
            simp
        have h2_nn : 0 ≤ cosBlockCoeff P_sq R₀ b Lm.2 :=
          cosBlockCoeff_nonneg P_sq R₀ (fun p _ ↦ hb p) Lm.2
        calc multiBlockCoeff J B r a Lm.1 * cosBlockCoeff P_sq R₀ b Lm.2
            ≤ (∏ p ∈ W, cosCoeff (rBlock J B r p) (aBlock p) (Lm.1 p)) *
                (∏ p ∈ W, cosCoeff (RBlock p) (bBlock p) (Lm.2 p)) :=
              mul_le_mul h1 h2 h2_nn (Finset.prod_nonneg fun p _ ↦ cosCoeff_nonneg _
                (by dsimp [aBlock]; split_ifs <;> [exact ha p; exact le_rfl]) _)
          _ = ∏ p ∈ W, g p (Lm.1 p, Lm.2 p) := (Finset.prod_mul_distrib).symm
          _ = K (φ Lm) := (Finset.prod_attach W fun p ↦ g p (Lm.1 p, Lm.2 p)).symm
      rw [hprod_eq]
      calc c_GH n
          = ∑ Lm ∈ F, multiBlockCoeff J B r a Lm.1 * cosBlockCoeff P_sq R₀ b Lm.2 := rfl
        _ ≤ ∑ Lm ∈ F, K (φ Lm) := Finset.sum_le_sum hterm_le
        _ = ∑ y ∈ F.image φ, K y := (Finset.sum_image hinj).symm
        _ ≤ ∑ f ∈ W.pi t, K f :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) fun f _ _ ↦
              Finset.prod_nonneg fun x _ ↦ mul_nonneg
                (cosCoeff_nonneg _
                  (by dsimp [aBlock]; split_ifs <;> [exact ha x.val; exact le_rfl]) _)
                (cosCoeff_nonneg _
                  (by dsimp [bBlock]; split_ifs <;> [exact hb x.val; exact le_rfl]) _)
    let IrW : ℕ → Finset ℤ := fun p ↦
      Finset.Icc (-((rBlock J B r p + 2 * RBlock p : ℕ) : ℤ)) (rBlock J B r p + 2 * RBlock p)
    let KW : ((p : ℕ) → p ∈ W → ℤ) → ℝ := fun f ↦
      ∏ x ∈ W.attach, (coupledCosCoeff (rBlock J B r x.val) (RBlock x.val)
        (aBlock x.val) (bBlock x.val) (f x.val x.property)) ^ 2
    let ψ : (ℕ → ℤ) → (p : ℕ) → p ∈ W → ℤ := fun n p _ ↦ n p
    have hmaps_n : ∀ n ∈ S_GH, ψ n ∈ W.pi IrW := fun n hn ↦ by
      rcases Finset.mem_image.mp hn with ⟨⟨L, m⟩, hLm, rfl⟩
      rcases Finset.mem_product.mp hLm with ⟨hL, hm⟩
      have hL_prop := hG_prop L hL
      have hm_spec := mem_cosSignedSupport_spec hm
      refine Finset.mem_pi.mpr fun p _ ↦ Finset.mem_Icc.mpr ?_
      have hL_bd : -(rBlock J B r p : ℤ) ≤ L p ∧ L p ≤ rBlock J B r p := by
        by_cases hpU : p ∈ U
        · exact Finset.mem_Icc.mp (hL_prop.2.2.2.1 p hpU)
        · have hp0 : L p = 0 := by by_contra hnz; exact hpU (hL_prop.2.2.1 p hnz)
          rw [hp0, rBlock_eq_zero_of_notMem r hpU]; simp
      have hm_bd : -(RBlock p : ℤ) ≤ m p ∧ m p ≤ RBlock p := by
        by_cases hpP : p ∈ P_sq
        · dsimp [RBlock]; rw [ite_eq_left hpP]; exact Finset.mem_Icc.mp (hm_spec.2.1 p hpP)
        · have hp0 : m p = 0 := by by_contra hnz; exact hpP (hm_spec.1 p hnz)
          dsimp [RBlock]; rw [hp0, ite_eq_right hpP]; simp
      dsimp [ψ, toGH]; omega
    have hinj_n : Set.InjOn ψ S_GH := fun n₁ hn₁ n₂ hn₂ heq ↦ by
      rcases Finset.mem_image.mp hn₁ with ⟨⟨L₁, m₁⟩, hLm₁, rfl⟩
      rcases Finset.mem_image.mp hn₂ with ⟨⟨L₂, m₂⟩, hLm₂, rfl⟩
      rcases Finset.mem_product.mp hLm₁ with ⟨hL₁, hm₁⟩
      rcases Finset.mem_product.mp hLm₂ with ⟨hL₂, hm₂⟩
      ext p
      by_cases hp : p ∈ W
      · exact congr_fun (congr_fun heq p) hp
      · have hL1 : L₁ p = 0 := by
          by_contra hnz; exact hp (Finset.mem_union_left P_sq ((hG_prop L₁ hL₁).2.2.1 p hnz))
        have hL2 : L₂ p = 0 := by
          by_contra hnz; exact hp (Finset.mem_union_left P_sq ((hG_prop L₂ hL₂).2.2.1 p hnz))
        have hm1 : m₁ p = 0 := by
          by_contra hnz
          exact hp (Finset.mem_union_right U ((mem_cosSignedSupport_spec hm₁).1 p hnz))
        have hm2 : m₂ p = 0 := by
          by_contra hnz
          exact hp (Finset.mem_union_right U ((mem_cosSignedSupport_spec hm₂).1 p hnz))
        simp [toGH, hL1, hL2, hm1, hm2]
    have hsq_le : ∀ n ∈ S_GH, c_GH n ^ 2 ≤ KW (ψ n) := fun n hn ↦ by
      obtain ⟨hnn, hle⟩ := hc_le n hn
      have hsq := pow_le_pow_left₀ hnn hle 2
      refine hsq.trans_eq ?_
      rw [← Finset.prod_pow]
      exact (Finset.prod_attach W
        (fun p ↦ coupledCosCoeff (rBlock J B r p) (RBlock p) (aBlock p) (bBlock p) (n p) ^ 2)).symm
    have hsum_pi : ∑ f ∈ W.pi IrW, KW f =
        ∏ p ∈ W, ∑ z ∈ IrW p,
          (coupledCosCoeff (rBlock J B r p) (RBlock p) (aBlock p) (bBlock p) z) ^ 2 :=
      (Finset.prod_sum W IrW fun p z ↦
        (coupledCosCoeff (rBlock J B r p) (RBlock p) (aBlock p) (bBlock p) z) ^ 2).symm
    have hexp_prod :
        ∏ p ∈ W, ∑ z ∈ IrW p,
            (coupledCosCoeff (rBlock J B r p) (RBlock p) (aBlock p) (bBlock p) z) ^ 2 ≤
          ∏ p ∈ W, Real.exp (aBlock p ^ 2 + aBlock p ^ 2 * bBlock p + bBlock p ^ 2) := by
      refine Finset.prod_le_prod₀ (fun p _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        fun p _ ↦ ?_
      have ha_nn : 0 ≤ aBlock p := by dsimp [aBlock]; split_ifs <;> [exact ha p; exact le_rfl]
      have hb_nn : 0 ≤ bBlock p := by dsimp [bBlock]; split_ifs <;> [exact hb p; exact le_rfl]
      exact sum_coupledCosCoeff_sq_le (rBlock J B r p) (RBlock p) ha_nn hb_nn
    have hdisj_R : Set.Pairwise (Finset.range (J + 1) : Set ℕ) fun i j ↦ Disjoint (B i) (B j) :=
      fun i hi j hj hij ↦
        hB_disj i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
          j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hij
    have hexp_eq :
        (∏ p ∈ W, Real.exp (aBlock p ^ 2 + aBlock p ^ 2 * bBlock p + bBlock p ^ 2)) =
          Real.exp (∑ i ∈ Finset.range (J + 1), ∑ p ∈ B i, a p ^ 2) *
            Real.exp (∑ p ∈ P_sq, ((if p ∈ U then a p ^ 2 else 0) * b p + b p ^ 2)) := by
      rw [← Real.exp_sum, ← Real.exp_add]
      congr 1
      have hU_sum : ∑ p ∈ W, aBlock p ^ 2 = ∑ i ∈ Finset.range (J + 1), ∑ p ∈ B i, a p ^ 2 := by
        rw [← Finset.sum_biUnion hdisj_R]
        refine (Finset.sum_subset Finset.subset_union_left fun p _ hpU ↦ by
          dsimp [aBlock]; rw [ite_eq_right hpU, sq, mul_zero]).symm.trans ?_
        exact Finset.sum_congr rfl fun p hpU ↦ by dsimp [aBlock]; rw [ite_eq_left hpU]
      have hP_sum : ∑ p ∈ W, (aBlock p ^ 2 * bBlock p + bBlock p ^ 2) =
          ∑ p ∈ P_sq, ((if p ∈ U then a p ^ 2 else 0) * b p + b p ^ 2) := by
        refine (Finset.sum_subset Finset.subset_union_right fun p _ hpP ↦ by
          dsimp [bBlock]; rw [ite_eq_right hpP]; ring).symm.trans ?_
        refine Finset.sum_congr rfl fun p hpP ↦ ?_
        dsimp [aBlock, bBlock]; rw [ite_eq_left hpP]
        by_cases hpU : p ∈ U <;> simp [hpU]
      have hsplit_sum :
          ∑ p ∈ W, (aBlock p ^ 2 + aBlock p ^ 2 * bBlock p + bBlock p ^ 2) =
            (∑ p ∈ W, aBlock p ^ 2) + ∑ p ∈ W, (aBlock p ^ 2 * bBlock p + bBlock p ^ 2) := by
        simp_rw [add_assoc, Finset.sum_add_distrib]
      rw [hsplit_sum, hU_sum, hP_sum]
    calc ∑ n ∈ S_GH, c_GH n ^ 2
        ≤ ∑ n ∈ S_GH, KW (ψ n) := Finset.sum_le_sum hsq_le
      _ = ∑ y ∈ S_GH.image ψ, KW y := (Finset.sum_image hinj_n).symm
      _ ≤ ∑ f ∈ W.pi IrW, KW f :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps_n)
            fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
      _ = ∏ p ∈ W, ∑ z ∈ IrW p,
            (coupledCosCoeff (rBlock J B r p) (RBlock p) (aBlock p) (bBlock p) z) ^ 2 := hsum_pi
      _ ≤ ∏ p ∈ W, Real.exp (aBlock p ^ 2 + aBlock p ^ 2 * bBlock p + bBlock p ^ 2) := hexp_prod
      _ = _ := hexp_eq

private lemma one_div_le_abs_log_sub {a b D : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (haD : a ≤ D) (hbD : b ≤ D) (hD : 0 < D) :
    (1 : ℝ) / (D : ℝ) ≤ |Real.log (a : ℝ) - Real.log (b : ℝ)| := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have step : ∀ {x y : ℕ}, 0 < x → x < y → y ≤ D →
      (1 : ℝ) / (D : ℝ) ≤ Real.log (y : ℝ) - Real.log (x : ℝ) := fun {x y} hx hxy hyD ↦ by
    have hx_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr hx
    have hy_pos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr (lt_trans hx hxy)
    have hdiff : (1 : ℝ) ≤ (y : ℝ) - (x : ℝ) := by
      have : (x : ℝ) + 1 ≤ (y : ℝ) := by exact_mod_cast (hxy : x + 1 ≤ y)
      linarith
    have hsub : 1 - ((y : ℝ) / (x : ℝ))⁻¹ = ((y : ℝ) - (x : ℝ)) / (y : ℝ) := by
      field_simp [hy_pos.ne', hx_pos.ne']
    calc (1 : ℝ) / (D : ℝ) ≤ (1 : ℝ) / (y : ℝ) := by
          rw [div_le_div_iff₀ hD_pos hy_pos]; have : (y : ℝ) ≤ (D : ℝ) := by exact_mod_cast hyD
          linarith
      _ ≤ ((y : ℝ) - (x : ℝ)) / (y : ℝ) := div_le_div_of_nonneg_right hdiff hy_pos.le
      _ = 1 - ((y : ℝ) / (x : ℝ))⁻¹ := hsub.symm
      _ ≤ Real.log ((y : ℝ) / (x : ℝ)) := Real.one_sub_inv_le_log_of_pos (div_pos hy_pos hx_pos)
      _ = Real.log (y : ℝ) - Real.log (x : ℝ) := Real.log_div hy_pos.ne' hx_pos.ne'
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (Real.log_lt_log ha_pos (Nat.cast_lt.mpr hlt)))]
    exact step ha hlt hbD
  · rw [abs_of_pos (sub_pos.mpr (Real.log_lt_log hb_pos (Nat.cast_lt.mpr hgt)))]
    exact step hb hgt haD

end MultiBlockMoments

/-- **Multi-block `truncExp` $L^2$ moment inequality with coupled `cos(2 t log p)` factor and
Markov prime Dirichlet polynomial factor** on `[T, 2T]`. Uses `max 1 ((B i).sup id)` to guard
the empty-block totalization `Finset.sup ∅ id = 0`. -/
theorem integral_prod_truncExp_cosPrimeSum_mul_sq_mul_markov_le
    {J : ℕ} {B : ℕ → Finset ℕ} (hB_prime : ∀ i ≤ J, ∀ p ∈ B i, p.Prime)
    (hB_disj : ∀ i ≤ J, ∀ j ≤ J, i ≠ j → Disjoint (B i) (B j))
    (r : ℕ → ℕ) {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p) {M : ℕ} (hM_pos : 0 < M)
    (hM : ∏ i ∈ Finset.range (J + 1), (max 1 ((B i).sup id)) ^ (r i) ≤ M)
    {P_sq : Finset ℕ} (hP_prime : ∀ p ∈ P_sq, p.Prime) (R₀ : ℕ) {b : ℕ → ℝ} (hb : ∀ p, 0 ≤ b p)
    {M_sq : ℕ} (hM_sq_pos : 0 < M_sq) (hM_sq : (P_sq.sup id) ^ (2 * R₀) ≤ M_sq)
    {B_next : Finset ℕ} (hB_next_prime : ∀ p ∈ B_next, p.Prime)
    (hB_next_disj : Disjoint B_next (((Finset.range (J + 1)).biUnion B) ∪ P_sq))
    (c : ℕ → ℂ) (q : ℕ) {M_next : ℕ} (hM_next_pos : 0 < M_next)
    (hM_next : (B_next.sup id) ^ q ≤ M_next) {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in T..(2 * T),
        (∏ i ∈ Finset.range (J + 1),
            ‖truncExp (r i) (cosPrimeSum (B i) a t : ℂ)‖ ^ 2) *
          ‖truncExp R₀ (∑ p ∈ P_sq, (b p : ℂ) * Real.cos (2 * t * Real.log (p : ℝ)))‖ ^ 2 *
          ‖∑ p ∈ B_next, c p / (p : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ (2 * q) ≤
      (T + 2 * Real.pi * ((M : ℝ) ^ 2 * (M_sq : ℝ) ^ 2 * (M_next : ℝ))) *
        Real.exp (∑ i ∈ Finset.range (J + 1), ∑ p ∈ B i, a p ^ 2) *
        Real.exp (∑ p ∈ P_sq,
          ((if p ∈ (Finset.range (J + 1)).biUnion B then a p ^ 2 else 0) * b p + b p ^ 2)) *
        (q.factorial : ℝ) * (∑ p ∈ B_next, ‖c p‖ ^ 2) ^ q := by
  classical
  let U := (Finset.range (J + 1)).biUnion B
  let W := U ∪ P_sq
  have hU_prime : ∀ p ∈ U, p.Prime := fun p hp ↦ by
    rcases Finset.mem_biUnion.mp hp with ⟨i, hi, hpi⟩
    exact hB_prime i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) p hpi
  have hW_prime : ∀ p ∈ W, p.Prime := fun p hp ↦ by
    rcases Finset.mem_union.mp hp with hpU | hpP
    · exact hU_prime p hpU
    · exact hP_prime p hpP
  obtain ⟨hGH_t, hGH_prop, hGH_l2⟩ :=
    coupledGH_expansion hB_prime hB_disj r ha hM hP_prime R₀ hb hM_sq_pos hM_sq
  let S_GH := coupledSupport J B r P_sq R₀
  let c_GH := coupledCoeff J B r a P_sq R₀ b
  let A : (ℕ → ℕ) → ℂ := fun k ↦ (multinomialCoeff B_next k : ℂ) * ∏ p ∈ B_next, c p ^ k p
  let K : (ℕ → ℕ) → ℕ := fun k ↦ ∏ p ∈ B_next, p ^ k p
  have hK_pos : ∀ k : ℕ → ℕ, 0 < K k := fun k ↦
    Finset.prod_pos fun p hp ↦ pow_pos (hB_next_prime p hp).pos _
  have hK_le : ∀ k ∈ compositionSimplex B_next q, K k ≤ M_next := fun k hk ↦ by
    by_cases hBn : B_next.Nonempty
    · calc K k ≤ ∏ p ∈ B_next, (B_next.sup id) ^ k p :=
            Finset.prod_le_prod fun p hp ↦
              Nat.pow_le_pow_left (Finset.le_sup (f := id) hp) _
        _ = (B_next.sup id) ^ ∑ p ∈ B_next, k p := Finset.prod_pow_eq_pow_sum _ _ _
        _ = (B_next.sup id) ^ q := by rw [(mem_compositionSimplex.mp hk).1]
        _ ≤ M_next := hM_next
    · dsimp [K]
      rw [Finset.not_nonempty_iff_eq_empty.mp hBn, Finset.prod_empty]
      exact hM_next_pos
  let S_all := S_GH ×ˢ compositionSimplex B_next q
  let coeff_all : (ℕ → ℤ) × (ℕ → ℕ) → ℂ := fun nk ↦ (c_GH nk.1 : ℂ) * A nk.2
  let freq_all : (ℕ → ℤ) × (ℕ → ℕ) → ℝ := fun nk ↦
    Real.log (posPart W nk.1 : ℝ) - Real.log ((negPart W nk.1 * K nk.2 : ℕ) : ℝ)
  have hD_eq : ∀ t : ℝ,
      (∑ p ∈ B_next, c p / (p : ℂ) ^ ((t : ℂ) * Complex.I)) ^ q =
        ∑ k ∈ compositionSimplex B_next q, A k *
          Complex.exp (Complex.I * (t : ℂ) * (-Real.log (K k : ℝ) : ℂ)) := fun t ↦ by
    have hsum : (∑ p ∈ B_next, c p / (p : ℂ) ^ ((t : ℂ) * Complex.I)) =
        expPoly B_next c (fun p : ℕ ↦ -Real.log (p : ℝ)) t := by
      rw [expPoly_def]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hB_next_prime p hp).ne_zero
      rw [div_eq_mul_inv, ← Complex.cpow_neg, Complex.cpow_def_of_ne_zero hp_ne,
        ← Complex.natCast_log]
      congr 2; push_cast; ring
    rw [hsum, expPoly_pow_eq_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hlin : linearCombo B_next (fun p : ℕ ↦ -Real.log (p : ℝ)) k = -Real.log (K k : ℝ) := by
      have hp_ne : ∀ p ∈ B_next, ((p ^ k p : ℕ) : ℝ) ≠ 0 :=
        fun p hp ↦ Nat.cast_ne_zero.mpr (pow_ne_zero _ (hB_next_prime p hp).ne_zero)
      dsimp [K]
      rw [Nat.cast_prod, Real.log_prod hp_ne, linearCombo_def, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [Nat.cast_pow, Real.log_pow]; ring
    rw [hlin, Complex.ofReal_neg]
  have hexp_eq : ∀ t : ℝ,
      expPoly S_all coeff_all freq_all t =
        (∏ i ∈ Finset.range (J + 1), truncExp (r i) (cosPrimeSum (B i) a t : ℂ)) *
          truncExp R₀ (∑ p ∈ P_sq, (b p : ℂ) * Real.cos (2 * t * Real.log (p : ℝ))) *
          (∑ p ∈ B_next, c p / (p : ℂ) ^ ((t : ℂ) * Complex.I)) ^ q := fun t ↦ by
    rw [hGH_t t, hD_eq t, Finset.sum_mul_sum, ← Finset.sum_product', expPoly_def]
    refine Finset.sum_congr rfl fun nk _ ↦ ?_
    have hneg_pos : (0 : ℝ) < (negPart W nk.1 : ℝ) :=
      Nat.cast_pos.mpr (negPart_pos hW_prime nk.1)
    have hK_rpos : (0 : ℝ) < (K nk.2 : ℝ) := Nat.cast_pos.mpr (hK_pos nk.2)
    have hexp_mul :
        Complex.exp (Complex.I * (t : ℂ) * (freq_all nk : ℂ)) =
          Complex.exp (Complex.I * (t : ℂ) *
              (Real.log (posPart W nk.1 : ℝ) - Real.log (negPart W nk.1 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (t : ℂ) * (-Real.log (K nk.2 : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      dsimp [freq_all]
      rw [Nat.cast_mul, Real.log_mul hneg_pos.ne' hK_rpos.ne']
      push_cast; ring
    rw [hexp_mul]
    dsimp [coeff_all, c_GH, W]
    ring
  have hint_eq :
      (∫ t in T..(2 * T),
          (∏ i ∈ Finset.range (J + 1),
              ‖truncExp (r i) (cosPrimeSum (B i) a t : ℂ)‖ ^ 2) *
            ‖truncExp R₀ (∑ p ∈ P_sq, (b p : ℂ) * Real.cos (2 * t * Real.log (p : ℝ)))‖ ^ 2 *
            ‖∑ p ∈ B_next, c p / (p : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ (2 * q)) =
        ∫ t in T..(2 * T), ‖expPoly S_all coeff_all freq_all t‖ ^ (2 * 1) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [hexp_eq t, mul_one, norm_mul, norm_mul, mul_pow, mul_pow, norm_prod, Finset.prod_pow,
      norm_pow, ← pow_mul, mul_comm q 2]
  let D : ℕ := M ^ 2 * M_sq ^ 2 * M_next
  have hD_pos : 0 < D := by positivity
  have hsep : ∀ u ∈ compositionSimplex S_all 1, ∀ v ∈ compositionSimplex S_all 1, u ≠ v →
      (1 : ℝ) / (D : ℝ) ≤ |linearCombo S_all freq_all u - linearCombo S_all freq_all v| := by
    intro u hu v hv huv
    rcases mem_compositionSimplex_one.mp hu with ⟨nk₁, hnk₁, rfl⟩
    rcases mem_compositionSimplex_one.mp hv with ⟨nk₂, hnk₂, rfl⟩
    have hne : nk₁ ≠ nk₂ := fun heq ↦ huv (by rw [heq])
    rw [linearCombo_single hnk₁, linearCombo_single hnk₂, Nat.cast_one, one_mul, one_mul]
    rcases Finset.mem_product.mp hnk₁ with ⟨hn₁, hk₁⟩
    rcases Finset.mem_product.mp hnk₂ with ⟨hn₂, hk₂⟩
    let X₁ : ℕ := posPart W nk₁.1 * (negPart W nk₂.1 * K nk₂.2)
    let X₂ : ℕ := posPart W nk₂.1 * (negPart W nk₁.1 * K nk₁.2)
    have hX₁_pos : 0 < X₁ :=
      Nat.mul_pos (posPart_pos hW_prime _) (Nat.mul_pos (negPart_pos hW_prime _) (hK_pos _))
    have hX₂_pos : 0 < X₂ :=
      Nat.mul_pos (posPart_pos hW_prime _) (Nat.mul_pos (negPart_pos hW_prime _) (hK_pos _))
    have hlog_eq : freq_all nk₁ - freq_all nk₂ = Real.log (X₁ : ℝ) - Real.log (X₂ : ℝ) := by
      have hp1 : (0 : ℝ) < posPart W nk₁.1 := Nat.cast_pos.mpr (posPart_pos hW_prime _)
      have hp2 : (0 : ℝ) < posPart W nk₂.1 := Nat.cast_pos.mpr (posPart_pos hW_prime _)
      have hn1 : (0 : ℝ) < negPart W nk₁.1 := Nat.cast_pos.mpr (negPart_pos hW_prime _)
      have hn2 : (0 : ℝ) < negPart W nk₂.1 := Nat.cast_pos.mpr (negPart_pos hW_prime _)
      have hk1 : (0 : ℝ) < K nk₁.2 := Nat.cast_pos.mpr (hK_pos _)
      have hk2 : (0 : ℝ) < K nk₂.2 := Nat.cast_pos.mpr (hK_pos _)
      dsimp [freq_all, X₁, X₂]
      simp only [Nat.cast_mul]
      rw [Real.log_mul hp1.ne' (mul_pos hn2 hk2).ne',
        Real.log_mul hp2.ne' (mul_pos hn1 hk1).ne',
        Real.log_mul hn1.ne' hk1.ne',
        Real.log_mul hn2.ne' hk2.ne']
      ring
    have hX_ne : X₁ ≠ X₂ := fun heq ↦ hne <| Prod.ext
      (by
        ext p
        by_cases hpW : p ∈ W
        · have hpBn : p ∉ B_next := Finset.disjoint_right.mp hB_next_disj hpW
          have hfac := congrArg (fun m ↦ m.factorization p) heq
          dsimp [X₁, X₂] at hfac
          rw [Nat.factorization_mul (posPart_pos hW_prime _).ne'
                (Nat.mul_pos (negPart_pos hW_prime _) (hK_pos _)).ne',
              Nat.factorization_mul (negPart_pos hW_prime _).ne' (hK_pos _).ne',
              Nat.factorization_mul (posPart_pos hW_prime _).ne'
                (Nat.mul_pos (negPart_pos hW_prime _) (hK_pos _)).ne',
              Nat.factorization_mul (negPart_pos hW_prime _).ne' (hK_pos _).ne'] at hfac
          simp only [add_apply, posPart, negPart, K,
            factorization_prod_prime_pow hW_prime, factorization_prod_prime_pow hB_next_prime,
            ite_eq_left hpW, ite_eq_right hpBn, add_zero] at hfac
          split_ifs at hfac <;> omega
        · have h1 := (hGH_prop nk₁.1 hn₁).1 p
          have h2 := (hGH_prop nk₂.1 hn₂).1 p
          have hz1 : nk₁.1 p = 0 := by by_contra hnz; exact hpW (h1 hnz)
          have hz2 : nk₂.1 p = 0 := by by_contra hnz; exact hpW (h2 hnz)
          rw [hz1, hz2])
      (by
        ext p
        by_cases hpBn : p ∈ B_next
        · have hpW : p ∉ W := Finset.disjoint_left.mp hB_next_disj hpBn
          have hfac := congrArg (fun m ↦ m.factorization p) heq
          dsimp [X₁, X₂] at hfac
          rw [Nat.factorization_mul (posPart_pos hW_prime _).ne'
                (Nat.mul_pos (negPart_pos hW_prime _) (hK_pos _)).ne',
              Nat.factorization_mul (negPart_pos hW_prime _).ne' (hK_pos _).ne',
              Nat.factorization_mul (posPart_pos hW_prime _).ne'
                (Nat.mul_pos (negPart_pos hW_prime _) (hK_pos _)).ne',
              Nat.factorization_mul (negPart_pos hW_prime _).ne' (hK_pos _).ne'] at hfac
          simp only [add_apply, posPart, negPart, K,
            factorization_prod_prime_pow hW_prime, factorization_prod_prime_pow hB_next_prime,
            ite_eq_right hpW, ite_eq_left hpBn, zero_add] at hfac
          exact hfac.symm
        · rw [not_imp_comm.mp ((mem_compositionSimplex.mp hk₁).2 p) hpBn,
            not_imp_comm.mp ((mem_compositionSimplex.mp hk₂).2 p) hpBn])
    have hbd1 : posPart W nk₁.1 * negPart W nk₁.1 ≤ M * M_sq := (hGH_prop nk₁.1 hn₁).2
    have hbd2 : posPart W nk₂.1 * negPart W nk₂.1 ≤ M * M_sq := (hGH_prop nk₂.1 hn₂).2
    have hX₁_le : X₁ ≤ D := by
      have hp1_le : posPart W nk₁.1 ≤ M * M_sq :=
        (Nat.le_mul_of_pos_right _ (negPart_pos hW_prime _)).trans hbd1
      have hn2_le : negPart W nk₂.1 ≤ M * M_sq :=
        (Nat.le_mul_of_pos_left _ (posPart_pos hW_prime _)).trans hbd2
      calc X₁ = posPart W nk₁.1 * negPart W nk₂.1 * K nk₂.2 := by dsimp [X₁]; ring
        _ ≤ (M * M_sq) * (M * M_sq) * M_next :=
            Nat.mul_le_mul (Nat.mul_le_mul hp1_le hn2_le) (hK_le nk₂.2 hk₂)
        _ = D := by dsimp [D]; ring
    have hX₂_le : X₂ ≤ D := by
      have hp2_le : posPart W nk₂.1 ≤ M * M_sq :=
        (Nat.le_mul_of_pos_right _ (negPart_pos hW_prime _)).trans hbd2
      have hn1_le : negPart W nk₁.1 ≤ M * M_sq :=
        (Nat.le_mul_of_pos_left _ (posPart_pos hW_prime _)).trans hbd1
      calc X₂ = posPart W nk₂.1 * negPart W nk₁.1 * K nk₁.2 := by dsimp [X₂]; ring
        _ ≤ (M * M_sq) * (M * M_sq) * M_next :=
            Nat.mul_le_mul (Nat.mul_le_mul hp2_le hn1_le) (hK_le nk₁.2 hk₁)
        _ = D := by dsimp [D]; ring
    rw [hlog_eq]
    exact one_div_le_abs_log_sub hX₁_pos hX₂_pos hX_ne hX₁_le hX₂_le hD_pos
  have hδ_pos : (0 : ℝ) < (1 : ℝ) / (D : ℝ) := by positivity
  have hmom := intervalIntegral_norm_expPoly_pow_two_mul_le (c := coeff_all)
    (by linarith : T ≤ 2 * T) hδ_pos hsep
  have hsum_all :
      ∑ nk ∈ S_all, ‖coeff_all nk‖ ^ 2 =
        (∑ n ∈ S_GH, c_GH n ^ 2) * ∑ k ∈ compositionSimplex B_next q, ‖A k‖ ^ 2 := by
    rw [Finset.sum_product]
    have hterm : ∀ n ∈ S_GH, ∑ k ∈ compositionSimplex B_next q, ‖coeff_all (n, k)‖ ^ 2 =
        c_GH n ^ 2 * ∑ k ∈ compositionSimplex B_next q, ‖A k‖ ^ 2 := fun n _ ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [coeff_all]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  have hA_le : ∑ k ∈ compositionSimplex B_next q, ‖A k‖ ^ 2 ≤
      (q.factorial : ℝ) * (∑ p ∈ B_next, ‖c p‖ ^ 2) ^ q := by
    have hterm : ∀ k : ℕ → ℕ,
        ‖A k‖ ^ 2 = ((multinomialCoeff B_next k : ℝ) * ‖∏ p ∈ B_next, c p ^ k p‖) ^ 2 :=
      fun k ↦ by dsimp [A]; rw [norm_mul, Complex.norm_natCast]
    simp_rw [hterm]; exact sum_sq_norm_multinomial_prod_le B_next q c
  have hfac_eq :
      (2 * T - T + 2 * Real.pi / ((1 : ℝ) / (D : ℝ))) * ((1 : ℕ).factorial : ℝ) =
        T + 2 * Real.pi * ((M : ℝ) ^ 2 * (M_sq : ℝ) ^ 2 * (M_next : ℝ)) := by
    simp only [Nat.factorial_one, Nat.cast_one, mul_one, div_div_eq_mul_div, div_one]
    dsimp [D]; push_cast; ring
  rw [hint_eq]
  refine hmom.trans ?_
  rw [pow_one, hfac_eq, hsum_all]
  have hprod_le :
      (∑ n ∈ S_GH, c_GH n ^ 2) * ∑ k ∈ compositionSimplex B_next q, ‖A k‖ ^ 2 ≤
        (Real.exp (∑ i ∈ Finset.range (J + 1), ∑ p ∈ B i, a p ^ 2) *
          Real.exp (∑ p ∈ P_sq, ((if p ∈ U then a p ^ 2 else 0) * b p + b p ^ 2))) *
          ((q.factorial : ℝ) * (∑ p ∈ B_next, ‖c p‖ ^ 2) ^ q) :=
    mul_le_mul hGH_l2 hA_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
  calc (T + 2 * Real.pi * ((M : ℝ) ^ 2 * (M_sq : ℝ) ^ 2 * (M_next : ℝ))) *
          ((∑ n ∈ S_GH, c_GH n ^ 2) * ∑ k ∈ compositionSimplex B_next q, ‖A k‖ ^ 2)
      ≤ (T + 2 * Real.pi * ((M : ℝ) ^ 2 * (M_sq : ℝ) ^ 2 * (M_next : ℝ))) *
          ((Real.exp (∑ i ∈ Finset.range (J + 1), ∑ p ∈ B i, a p ^ 2) *
            Real.exp (∑ p ∈ P_sq, ((if p ∈ U then a p ^ 2 else 0) * b p + b p ^ 2))) *
            ((q.factorial : ℝ) * (∑ p ∈ B_next, ‖c p‖ ^ 2) ^ q)) :=
          mul_le_mul_of_nonneg_left hprod_le (by positivity)
    _ = _ := by ring

/-- Multi-block `truncExp` $L^2$ moment inequality with a Markov prime Dirichlet polynomial
factor on `[T, 2T]` (the `R₀ = 0, P_sq = ∅` specialization). -/
theorem integral_prod_truncExp_cosPrimeSum_mul_markov_le
    {J : ℕ} {B : ℕ → Finset ℕ} (hB_prime : ∀ i ≤ J, ∀ p ∈ B i, p.Prime)
    (hB_disj : ∀ i ≤ J, ∀ j ≤ J, i ≠ j → Disjoint (B i) (B j))
    (r : ℕ → ℕ) {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p) {M : ℕ} (hM_pos : 0 < M)
    (hM : ∏ i ∈ Finset.range (J + 1), (max 1 ((B i).sup id)) ^ (r i) ≤ M)
    {B_next : Finset ℕ} (hB_next_prime : ∀ p ∈ B_next, p.Prime)
    (hB_next_disj : Disjoint B_next ((Finset.range (J + 1)).biUnion B))
    (c : ℕ → ℂ) (q : ℕ) {M_next : ℕ} (hM_next_pos : 0 < M_next)
    (hM_next : (B_next.sup id) ^ q ≤ M_next) {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in T..(2 * T),
        (∏ i ∈ Finset.range (J + 1),
            ‖truncExp (r i) (cosPrimeSum (B i) a t : ℂ)‖ ^ 2) *
          ‖∑ p ∈ B_next, c p / (p : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ (2 * q) ≤
      (T + 2 * Real.pi * ((M : ℝ) ^ 2 * (M_next : ℝ))) *
        Real.exp (∑ i ∈ Finset.range (J + 1), ∑ p ∈ B i, a p ^ 2) *
        (q.factorial : ℝ) * (∑ p ∈ B_next, ‖c p‖ ^ 2) ^ q := by
  have h := integral_prod_truncExp_cosPrimeSum_mul_sq_mul_markov_le
    hB_prime hB_disj r ha hM_pos hM (P_sq := ∅) (fun _ h ↦ absurd h (Finset.notMem_empty _))
    0 (fun _ ↦ le_rfl) (M_sq := 1) one_pos (by simp)
    hB_next_prime (by simpa using hB_next_disj) c q hM_next_pos hM_next hT
  simpa using h

/-- Multi-block `truncExp` $L^2$ moment inequality with a coupled `cos(2 t log p)` factor on
`[T, 2T]`. -/
theorem integral_prod_truncExp_cosPrimeSum_mul_sq_le
    {J : ℕ} {B : ℕ → Finset ℕ} (hB_prime : ∀ i ≤ J, ∀ p ∈ B i, p.Prime)
    (hB_disj : ∀ i ≤ J, ∀ j ≤ J, i ≠ j → Disjoint (B i) (B j))
    (r : ℕ → ℕ) {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p) {M : ℕ} (hM_pos : 0 < M)
    (hM : ∏ i ∈ Finset.range (J + 1), (max 1 ((B i).sup id)) ^ (r i) ≤ M)
    {P_sq : Finset ℕ} (hP_prime : ∀ p ∈ P_sq, p.Prime) (R₀ : ℕ) {b : ℕ → ℝ} (hb : ∀ p, 0 ≤ b p)
    {M_sq : ℕ} (hM_sq_pos : 0 < M_sq) (hM_sq : (P_sq.sup id) ^ (2 * R₀) ≤ M_sq)
    {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in T..(2 * T),
        (∏ i ∈ Finset.range (J + 1),
            ‖truncExp (r i) (cosPrimeSum (B i) a t : ℂ)‖ ^ 2) *
          ‖truncExp R₀ (∑ p ∈ P_sq, (b p : ℂ) * Real.cos (2 * t * Real.log (p : ℝ)))‖ ^ 2 ≤
      (T + 2 * Real.pi * ((M : ℝ) ^ 2 * (M_sq : ℝ) ^ 2)) *
        Real.exp (∑ i ∈ Finset.range (J + 1), ∑ p ∈ B i, a p ^ 2) *
        Real.exp (∑ p ∈ P_sq,
          ((if p ∈ (Finset.range (J + 1)).biUnion B then a p ^ 2 else 0) * b p + b p ^ 2)) := by
  have h := integral_prod_truncExp_cosPrimeSum_mul_sq_mul_markov_le
    hB_prime hB_disj r ha hM_pos hM hP_prime R₀ hb hM_sq_pos hM_sq
    (B_next := ∅) (fun _ h ↦ absurd h (Finset.notMem_empty _))
    (Finset.disjoint_empty_left _) (fun _ ↦ 0) 0 one_pos (by simp) hT
  simpa using h

/-- Multi-block `truncExp` $L^2$ moment inequality on `[T, 2T]`. Uses `max 1 ((B i).sup id)` to
guard the empty-block totalization `Finset.sup ∅ id = 0`. -/
theorem integral_prod_truncExp_cosPrimeSum_le
    {J : ℕ} {B : ℕ → Finset ℕ} (hB_prime : ∀ i ≤ J, ∀ p ∈ B i, p.Prime)
    (hB_disj : ∀ i ≤ J, ∀ j ≤ J, i ≠ j → Disjoint (B i) (B j))
    (r : ℕ → ℕ) {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p) {M : ℕ} (hM_pos : 0 < M)
    (hM : ∏ i ∈ Finset.range (J + 1), (max 1 ((B i).sup id)) ^ (r i) ≤ M)
    {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in T..(2 * T),
        ∏ i ∈ Finset.range (J + 1),
          ‖truncExp (r i) (cosPrimeSum (B i) a t : ℂ)‖ ^ 2 ≤
      (T + 2 * Real.pi * (M : ℝ) ^ 2) *
        Real.exp (∑ i ∈ Finset.range (J + 1), ∑ p ∈ B i, a p ^ 2) := by
  have h := integral_prod_truncExp_cosPrimeSum_mul_sq_le
    hB_prime hB_disj r ha hM_pos hM (P_sq := ∅) (fun _ h ↦ absurd h (Finset.notMem_empty _))
    0 (fun _ ↦ le_rfl) (M_sq := 1) one_pos (by simp) hT
  simpa using h

/-! ### Concrete Non-Vacuity Witness -/

section NonVacuityWitnesses

/-- Non-vacuity witness for `integral_prod_truncExp_cosPrimeSum_le` on `{2, 3}`. -/
theorem integral_prod_truncExp_cosPrimeSum_witness :
    ∫ t in (1 : ℝ)..2,
        ‖truncExp 1 (cosPrimeSum ({2, 3} : Finset ℕ) (fun _ ↦ 1) t : ℂ)‖ ^ 2 ≤
      (1 + 2 * Real.pi * (3 : ℝ) ^ 2) * Real.exp 2 := by
  have h := integral_prod_truncExp_cosPrimeSum_le (J := 0) (B := fun _ ↦ ({2, 3} : Finset ℕ))
    (fun _ _ p hp ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> decide)
    (fun i hi j hj hij ↦ by omega) (fun _ ↦ 1) (fun _ ↦ zero_le_one) (M := 3)
    (by norm_num) (by decide) (T := 1) zero_le_one
  simpa [Finset.prod_range_one, Finset.sum_range_one, Finset.sum_pair (by decide : (2 : ℕ) ≠ 3),
    show (1 : ℝ) + 1 = 2 by norm_num] using h

end NonVacuityWitnesses

end AnalyticNumberTheory
