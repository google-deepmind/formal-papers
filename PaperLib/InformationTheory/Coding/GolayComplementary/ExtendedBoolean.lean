module

public import PaperLib.InformationTheory.Coding.GolayComplementary.Basic
public import PaperLib.InformationTheory.Coding.GolayComplementary.Radix

/-!
# Extended Boolean Functions, Phase Sequences, and Character Orthogonality

This module develops extended Boolean functions (EBFs) $f \colon (\mathbb{Z}/p\mathbb{Z})^m \to
\mathbb{Z}/q\mathbb{Z}$, their monomial building blocks
`PaperLib.InformationTheory.GolayComplementary.ebfMonomial`, their truncated
$\mathbb{Z}/q\mathbb{Z}$-valued and complex $q$-ary phase sequences
`PaperLib.InformationTheory.GolayComplementary.ebfZModSeq` and
`PaperLib.InformationTheory.GolayComplementary.ebfComplexSeq`, aperiodic autocorrelation identities
under truncation and constant phase shifts, and $p$-ary character orthogonality inside
$\mathbb{Z}/q\mathbb{Z}$ when $p \mid q$.

## Main declarations

* `PaperLib.InformationTheory.GolayComplementary.ebfMonomial`: extended Boolean monomial
  $\prod_{\alpha=0}^{m-1} \tilde{x}_\alpha^{j_\alpha} \bmod q$ on `Fin m → ZMod p` for exponent
  multi-index `j : Fin m → Fin p`, with `ebfMonomial_def`, `ebfMonomial_apply`, and
  `ebfMonomial_zero`.
* `PaperLib.InformationTheory.GolayComplementary.ebfZModSeq`,
  `PaperLib.InformationTheory.GolayComplementary.ebfComplexSeq`: length-`L` truncated
  $\mathbb{Z}/q\mathbb{Z}$-valued sequence `i ↦ f (pAryDigits p m i.1)` and complex phase
  sequence `i ↦ phaseRoot q (ebfZModSeq p q m L f i)`, with `_def`, `_apply`,
  `isQarySequence_ebfComplexSeq`, `isConstantUnitNorm_ebfComplexSeq`,
  `ebfComplexSeq_mul_star`, `aperiodicAutoCorr_ebfComplexSeq_eq`, `ebfComplexSeq_add_const`, and
  `aperiodicAutoCorr_ebfComplexSeq_add_const`.
* `PaperLib.InformationTheory.GolayComplementary.div_mul_intCast_zmod_eq`,
  `PaperLib.InformationTheory.GolayComplementary.div_mul_sub_zmod_eq`,
  `PaperLib.InformationTheory.GolayComplementary.sum_phaseRoot_div_mul_eq_zero`,
  `PaperLib.InformationTheory.GolayComplementary.sum_pi_phaseRoot_div_mul_eq_zero`,
  `PaperLib.InformationTheory.GolayComplementary.sum_pi_phaseRoot_div_mul_zero_eq_zero`: modular
  reduction identities for `(q / p)` when `p ∣ q` and $p$-ary character orthogonality over `ZMod p`
  and `Fin k → ZMod p` inside `ZMod q`.
* `PaperLib.InformationTheory.GolayComplementary.quaternaryGolayEBF`,
  `PaperLib.InformationTheory.GolayComplementary.quaternaryGolayEBFCompanion`,
  `PaperLib.InformationTheory.GolayComplementary.ebfZModSeq_quaternaryGolayEBF`,
  `PaperLib.InformationTheory.GolayComplementary.isGolayComplementaryPair_quaternaryGolayEBF`,
  `PaperLib.InformationTheory.GolayComplementary.isQaryGolayComplementarySet_quaternaryGolayEBF`,
  `PaperLib.InformationTheory.GolayComplementary.pmepr_quaternaryGolayEBF_le`,
  `PaperLib.InformationTheory.GolayComplementary.aperiodicAutoCorr_quaternaryGolayEBF_add_const`,
  `PaperLib.InformationTheory.GolayComplementary.sum_phaseRoot_div_mul_self_eq`: concrete
  quaternary (`p = 2, q = 4`) GBF/EBF Golay complementary pair, PMEPR bound, constant-shift
  invariance, and non-binary (`p = 3, q = 6`) character-sum evaluation.

## References

* J. A. Davis and J. Jedwab, *Peak-to-mean power control in OFDM, Golay complementary sequences,
  and Reed–Muller codes*, IEEE Trans. Inform. Theory **45** (1999), no. 7, 2397–2417,
  doi:10.1109/18.796380.
* R. Appuswamy and A. K. Chaturvedi, *Complete Mutually Orthogonal Golay Complementary Sets From
  Reed–Muller Codes*, IEEE Trans. Inform. Theory (2008), doi:10.1109/TIT.2007.915980.
* C.-C. Tseng and C. L. Liu, *Complementary sets of sequences*, IEEE Trans. Inform. Theory **18**
  (1972), no. 5, 644–652, doi:10.1109/TIT.1972.1054860.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland,
  Amsterdam, 1977, ISBN 0-444-85193-3.
* Abhishek Roy, Sudhan Majhi, Subhabrata Paul, *Systematic Construction of Golay Complementary
  Sets of Arbitrary Lengths and Alphabet Sizes*, arXiv:2405.01421 (2024) (source licensed under
  CC BY 4.0).
-/

public section

namespace PaperLib.InformationTheory.GolayComplementary

open scoped BigOperators

/-! ### Extended Boolean Monomials -/

section Monomials

/-- Extended Boolean function monomial
$\mathbf{x}^{\mathbf{j}} = \prod_{\alpha=0}^{m-1} \tilde{x}_\alpha^{j_\alpha} \bmod q$
associated with exponent multi-index `j : Fin m → Fin p` and input vector `x : Fin m → ZMod p`,
where `(x α).val : ℕ` is the canonical representative of `x α` in `{0, …, p - 1}`. -/
@[expose]
def ebfMonomial (p q m : ℕ) (j : Fin m → Fin p) (x : Fin m → ZMod p) : ZMod q :=
  ∏ α : Fin m, ((x α).val : ZMod q) ^ (j α).val

/-- Definitional equation for `PaperLib.InformationTheory.GolayComplementary.ebfMonomial`. -/
theorem ebfMonomial_def (p q m : ℕ) (j : Fin m → Fin p) :
    ebfMonomial p q m j =
      fun x : Fin m → ZMod p ↦ ∏ α : Fin m, ((x α).val : ZMod q) ^ (j α).val :=
  rfl

/-- Pointwise evaluation formula for `PaperLib.InformationTheory.GolayComplementary.ebfMonomial`. -/
@[simp, grind =]
theorem ebfMonomial_apply (p q m : ℕ) (j : Fin m → Fin p) (x : Fin m → ZMod p) :
    ebfMonomial p q m j x = ∏ α : Fin m, ((x α).val : ZMod q) ^ (j α).val :=
  rfl

/-- At the zero exponent multi-index `0 : Fin m → Fin p`, `ebfMonomial p q m 0` is the constant
function `1`. -/
@[simp]
theorem ebfMonomial_zero (p q m : ℕ) [NeZero p] :
    ebfMonomial p q m 0 = 1 := by
  ext x
  simp

end Monomials

/-! ### Truncated EBF Phase Sequences and Aperiodic Autocorrelation -/

section Sequences

/-- Truncated $\mathbb{Z}/q\mathbb{Z}$-valued sequence $\phi_L(f)$ of length `L` associated
with an extended Boolean function `f : (Fin m → ZMod p) → ZMod q`, sending `i : Fin L` to
`f (pAryDigits p m i.1)`. -/
@[expose]
def ebfZModSeq (p q m L : ℕ) (f : (Fin m → ZMod p) → ZMod q) : Fin L → ZMod q :=
  fun i ↦ f (pAryDigits p m i.val)

/-- Definitional equation for `PaperLib.InformationTheory.GolayComplementary.ebfZModSeq`. -/
theorem ebfZModSeq_def (p q m L : ℕ) (f : (Fin m → ZMod p) → ZMod q) :
    ebfZModSeq p q m L f = fun i : Fin L ↦ f (pAryDigits p m i.val) :=
  rfl

/-- Pointwise evaluation formula for `PaperLib.InformationTheory.GolayComplementary.ebfZModSeq`. -/
@[simp, grind =]
theorem ebfZModSeq_apply (p q m L : ℕ) (f : (Fin m → ZMod p) → ZMod q) (i : Fin L) :
    ebfZModSeq p q m L f i = f (pAryDigits p m i.val) :=
  rfl

/-- Truncated complex $q$-ary phase sequence $\psi_L(f)$ of length `L` associated with an
extended Boolean function `f : (Fin m → ZMod p) → ZMod q`, sending `i : Fin L` to
`phaseRoot q (ebfZModSeq p q m L f i)`. -/
noncomputable def ebfComplexSeq (p q m L : ℕ) (f : (Fin m → ZMod p) → ZMod q) : Fin L → ℂ :=
  fun i ↦ phaseRoot q (ebfZModSeq p q m L f i)

/-- Definitional equation for `PaperLib.InformationTheory.GolayComplementary.ebfComplexSeq`. -/
theorem ebfComplexSeq_def (p q m L : ℕ) (f : (Fin m → ZMod p) → ZMod q) :
    ebfComplexSeq p q m L f = fun i : Fin L ↦ phaseRoot q (ebfZModSeq p q m L f i) := by
  rfl

/-- Pointwise evaluation formula for
`PaperLib.InformationTheory.GolayComplementary.ebfComplexSeq`. -/
@[simp, grind =]
theorem ebfComplexSeq_apply (p q m L : ℕ) (f : (Fin m → ZMod p) → ZMod q) (i : Fin L) :
    ebfComplexSeq p q m L f i = phaseRoot q (ebfZModSeq p q m L f i) := by
  rfl

/-- Every complex sequence `ebfComplexSeq p q m L f` associated with an extended Boolean
function `f` is a `q`-ary phase sequence of length `L`. -/
@[simp]
theorem isQarySequence_ebfComplexSeq (p q m L : ℕ) (f : (Fin m → ZMod p) → ZMod q) :
    IsQarySequence q L (ebfComplexSeq p q m L f) := by
  rw [isQarySequence_iff]
  intro i
  exact ⟨ebfZModSeq p q m L f i, ebfComplexSeq_apply p q m L f i⟩

/-- Every complex sequence `ebfComplexSeq p q m L f` associated with an extended Boolean
function `f` has constant unit norm. -/
@[simp]
theorem isConstantUnitNorm_ebfComplexSeq (p q m L : ℕ) (f : (Fin m → ZMod p) → ZMod q) :
    IsConstantUnitNorm (ebfComplexSeq p q m L f) :=
  (isQarySequence_ebfComplexSeq p q m L f).isConstantUnitNorm

/-- Conjugate product `ebfComplexSeq p q m L f i * star (ebfComplexSeq p q m L f j)` in terms of
the difference `ebfZModSeq p q m L f i - ebfZModSeq p q m L f j` when `[NeZero q]`. -/
theorem ebfComplexSeq_mul_star {p q m L : ℕ} [NeZero q] (f : (Fin m → ZMod p) → ZMod q)
    (i j : Fin L) :
    ebfComplexSeq p q m L f i * star (ebfComplexSeq p q m L f j) =
      phaseRoot q (ebfZModSeq p q m L f i - ebfZModSeq p q m L f j) := by
  rw [ebfComplexSeq_apply, ebfComplexSeq_apply, phaseRoot_mul_star]

/-- Aperiodic autocorrelation of `ebfComplexSeq p q m L f` at non-negative lag `τ < L` expressed
via `p`-ary digit vectors `pAryDigits p m i.1` and `pAryDigits p m (i.1 + τ)`. -/
theorem aperiodicAutoCorr_ebfComplexSeq_eq {p q m L : ℕ} [NeZero q]
    (f : (Fin m → ZMod p) → ZMod q) {τ : ℕ} (hτ : τ < L) :
    aperiodicAutoCorr (ebfComplexSeq p q m L f) (τ : ℤ) =
      ∑ i : Fin (L - τ),
        phaseRoot q (f (pAryDigits p m i.val) - f (pAryDigits p m (i.val + τ))) := by
  rw [aperiodicAutoCorr_apply,
    aperiodicCrossCorr_of_nonneg _ _ (Int.natCast_nonneg τ) (Int.ofNat_lt.mpr hτ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ebfComplexSeq_mul_star, ebfZModSeq_apply, ebfZModSeq_apply]
  rfl

/-- Adding a constant `c : ZMod q` to an extended Boolean function `f` scales `ebfComplexSeq`
pointwise by `phaseRoot q c` when `[NeZero q]`. -/
theorem ebfComplexSeq_add_const {p q m L : ℕ} [NeZero q]
    (f : (Fin m → ZMod p) → ZMod q) (c : ZMod q) :
    ebfComplexSeq p q m L (fun x ↦ f x + c) =
      fun i ↦ phaseRoot q c * ebfComplexSeq p q m L f i := by
  ext i
  simp only [ebfComplexSeq_apply, ebfZModSeq_apply, phaseRoot_add, mul_comm]

/-- Aperiodic autocorrelation of `ebfComplexSeq p q m L f` is invariant under adding a constant
`c : ZMod q` to `f` at every integer shift `τ : ℤ` when `[NeZero q]`. -/
theorem aperiodicAutoCorr_ebfComplexSeq_add_const {p q m L : ℕ} [NeZero q]
    (f : (Fin m → ZMod p) → ZMod q) (c : ZMod q) (τ : ℤ) :
    aperiodicAutoCorr (ebfComplexSeq p q m L (fun x ↦ f x + c)) τ =
      aperiodicAutoCorr (ebfComplexSeq p q m L f) τ := by
  rw [aperiodicAutoCorr_apply, aperiodicCrossCorr_eq_sum_ite,
    aperiodicAutoCorr_apply, aperiodicCrossCorr_eq_sum_ite, ebfComplexSeq_add_const]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs with h
  · have hmul :
        (phaseRoot q c * ebfComplexSeq p q m L f u) *
          star (phaseRoot q c * ebfComplexSeq p q m L f v) =
          ebfComplexSeq p q m L f u * star (ebfComplexSeq p q m L f v) := by
      calc
        (phaseRoot q c * ebfComplexSeq p q m L f u) *
            star (phaseRoot q c * ebfComplexSeq p q m L f v)
          = (phaseRoot q c * star (phaseRoot q c)) *
              (ebfComplexSeq p q m L f u * star (ebfComplexSeq p q m L f v)) := by
            rw [star_mul]
            ring
        _ = 1 * (ebfComplexSeq p q m L f u * star (ebfComplexSeq p q m L f v)) := by
            rw [phaseRoot_mul_star, sub_self, phaseRoot_apply, ZMod.val_zero, Nat.cast_zero,
              mul_zero, zero_div, Complex.exp_zero]
        _ = ebfComplexSeq p q m L f u * star (ebfComplexSeq p q m L f v) := one_mul _
    rw [hmul]
  · rfl

end Sequences

/-! ### Modular Div-Cast Identities and `p`-ary Character Orthogonality -/

section CharacterOrthogonality

/-- When `0 < p` and `p ∣ q`, multiplication by `((q / p : ℕ) : ZMod q)` in `ZMod q` respects
replacing an integer `z : ℤ` by its canonical representative `(z : ZMod p).val`. -/
theorem div_mul_intCast_zmod_eq {p q : ℕ} (hp : 0 < p) (hpq : p ∣ q) (z : ℤ) :
    ((q / p : ℕ) : ZMod q) * (((z : ZMod p).val : ℕ) : ZMod q) =
      ((q / p : ℕ) : ZMod q) * (z : ZMod q) := by
  have : NeZero p := ⟨hp.ne'⟩
  have hdvd_p : (p : ℤ) ∣ z - ((z : ZMod p).val : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, sub_self]
  rcases hdvd_p with ⟨k, hk⟩
  have hdvd_q :
      (q : ℤ) ∣ ((q / p : ℕ) : ℤ) * z - ((q / p : ℕ) : ℤ) * ((z : ZMod p).val : ℤ) := by
    refine ⟨k, ?_⟩
    calc
      ((q / p : ℕ) : ℤ) * z - ((q / p : ℕ) : ℤ) * ((z : ZMod p).val : ℤ)
        = ((q / p : ℕ) : ℤ) * (z - ((z : ZMod p).val : ℤ)) := by ring
      _ = ((q / p : ℕ) : ℤ) * ((p : ℤ) * k) := by rw [hk]
      _ = (((q / p) * p : ℕ) : ℤ) * k := by push_cast; ring
      _ = (q : ℤ) * k := by rw [Nat.div_mul_cancel hpq]
  have hint :
      ((((q / p : ℕ) : ℤ) * ((z : ZMod p).val : ℤ) : ℤ) : ZMod q) =
        ((((q / p : ℕ) : ℤ) * z : ℤ) : ZMod q) :=
    (ZMod.intCast_eq_intCast_iff _ _ q).mpr (Int.modEq_iff_dvd.mpr hdvd_q)
  simpa only [Int.cast_mul, Int.cast_natCast] using hint

/-- When `0 < p` and `p ∣ q`, multiplication by `((q / p : ℕ) : ZMod q)` in `ZMod q` converts
`((x - y : ZMod p).val : ZMod q)` into `(x.val : ZMod q) - (y.val : ZMod q)`. -/
theorem div_mul_sub_zmod_eq {p q : ℕ} (hp : 0 < p) (hpq : p ∣ q) (x y : ZMod p) :
    ((q / p : ℕ) : ZMod q) * (((x - y : ZMod p).val : ℕ) : ZMod q) =
      ((q / p : ℕ) : ZMod q) * ((x.val : ZMod q) - (y.val : ZMod q)) := by
  have : NeZero p := ⟨hp.ne'⟩
  have hxy : (((x.val : ℤ) - (y.val : ℤ) : ℤ) : ZMod p) = x - y := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have h := div_mul_intCast_zmod_eq hp hpq ((x.val : ℤ) - (y.val : ℤ))
  rw [hxy] at h
  push_cast at h
  exact h

/-- Single-coordinate `p`-ary character orthogonality inside `ZMod q`: for `0 < p`, `p ∣ q`,
`[NeZero q]`, and `u ≠ v` in `ZMod p`, the `p`-th root-of-unity sum
`∑ γ : ZMod p, phaseRoot q ((q / p) * γ.val * (u.val - v.val))` vanishes. -/
theorem sum_phaseRoot_div_mul_eq_zero {p q : ℕ} (hp : 0 < p) [NeZero p] (hpq : p ∣ q) [NeZero q]
    {u v : ZMod p} (huv : u ≠ v) :
    ∑ γ : ZMod p,
      phaseRoot q (((q / p : ℕ) : ZMod q) * (γ.val : ZMod q) *
        ((u.val : ZMod q) - (v.val : ZMod q))) = 0 := by
  let r : ZMod q := ((q / p : ℕ) : ZMod q)
  let δ : ZMod q := (u.val : ZMod q) - (v.val : ZMod q)
  let f : ZMod p → ℂ := fun γ ↦ phaseRoot q (r * (γ.val : ZMod q) * δ)
  change ∑ γ : ZMod p, f γ = 0
  have hstep : ∀ γ : ZMod p, phaseRoot q (r * δ) * f γ = f (γ + 1) := by
    intro γ
    simp only [f]
    rw [← phaseRoot_add]
    congr 1
    have h1 : r * (((γ + 1 : ZMod p).val : ℕ) : ZMod q) = r * ((γ.val : ZMod q) + 1) := by
      have hcast := div_mul_intCast_zmod_eq hp hpq ((γ.val : ℤ) + 1)
      have hg1 : (((γ.val : ℤ) + 1 : ℤ) : ZMod p) = γ + 1 := by
        push_cast
        rw [ZMod.natCast_zmod_val]
      rw [hg1] at hcast
      push_cast at hcast
      exact hcast
    calc
      r * δ + r * (γ.val : ZMod q) * δ
        = r * ((γ.val : ZMod q) + 1) * δ := by ring
      _ = r * (((γ + 1 : ZMod p).val : ℕ) : ZMod q) * δ := by rw [h1]
  have hsum_eq : phaseRoot q (r * δ) * ∑ γ : ZMod p, f γ = ∑ γ : ZMod p, f γ := by
    rw [Finset.mul_sum]
    calc
      ∑ γ : ZMod p, phaseRoot q (r * δ) * f γ
        = ∑ γ : ZMod p, f (γ + 1) := Finset.sum_congr rfl fun γ _ ↦ hstep γ
      _ = ∑ γ : ZMod p, f γ := Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) f
  have hrδ : r * δ = (((q / p) * (u - v).val : ℕ) : ZMod q) := by
    have hsub := div_mul_sub_zmod_eq hp hpq u v
    simpa [r, δ, Nat.cast_mul] using hsub.symm
  have hne_one : phaseRoot q (r * δ) ≠ 1 := by
    rw [hrδ]
    let m : ℕ := (q / p) * (u - v).val
    have hq_pos : 0 < q := NeZero.pos q
    have hdiv_pos : 0 < q / p := Nat.div_pos (Nat.le_of_dvd hq_pos hpq) hp
    have huv_ne : u - v ≠ 0 := sub_ne_zero.mpr huv
    have hval_pos : 0 < (u - v).val := Nat.pos_of_ne_zero fun h0 ↦ huv_ne (by
      rw [← ZMod.natCast_zmod_val (u - v), h0, Nat.cast_zero])
    have hm_pos : 0 < m := Nat.mul_pos hdiv_pos hval_pos
    have hm_lt : m < q := by
      calc
        m = (q / p) * (u - v).val := rfl
        _ < (q / p) * p := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt (u - v)) hdiv_pos
        _ = q := Nat.div_mul_cancel hpq
    have hm_val : (m : ZMod q).val = m := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hm_lt]
    intro heq
    rw [phaseRoot_apply, hm_val] at heq
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp heq
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
    have hmq : (m : ℂ) = (k : ℂ) * (q : ℂ) := by
      have hk' : (2 * Real.pi * Complex.I) * ((m : ℂ) / (q : ℂ)) =
          (2 * Real.pi * Complex.I) * (k : ℂ) := by
        calc
          (2 * Real.pi * Complex.I) * ((m : ℂ) / (q : ℂ))
            = 2 * Real.pi * Complex.I * (m : ℂ) / (q : ℂ) := by ring
          _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
          _ = (2 * Real.pi * Complex.I) * (k : ℂ) := by ring
      have hdiv : (m : ℂ) / (q : ℂ) = (k : ℂ) := mul_left_cancel₀ hpi hk'
      exact (div_eq_iff hq_ne).mp hdiv
    have hmq_int : (m : ℤ) = k * (q : ℤ) := by exact_mod_cast hmq
    have hk_pos : 0 < k := by
      have : 0 < k * (q : ℤ) := by omega
      exact Int.pos_of_mul_pos_left this (by omega)
    have hqm : (q : ℤ) ≤ k * (q : ℤ) := le_mul_of_one_le_left (by omega) hk_pos
    omega
  have hmul0 : (phaseRoot q (r * δ) - 1) * ∑ γ : ZMod p, f γ = 0 := by
    calc
      (phaseRoot q (r * δ) - 1) * ∑ γ : ZMod p, f γ
        = phaseRoot q (r * δ) * ∑ γ : ZMod p, f γ - ∑ γ : ZMod p, f γ := by ring
      _ = 0 := sub_eq_zero.mpr hsum_eq
  exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hne_one)

/-- Multi-coordinate `p`-ary character orthogonality inside `ZMod q`: for `0 < p`, `p ∣ q`,
`[NeZero q]`, any phase offset `c : ZMod q`, and `u v : Fin k → ZMod p` differing in at least
one coordinate `α : Fin k`, the multi-sum over `γ : Fin k → ZMod p` vanishes. -/
theorem sum_pi_phaseRoot_div_mul_eq_zero {p q k : ℕ} (hp : 0 < p) [NeZero p] (hpq : p ∣ q)
    [NeZero q] (c : ZMod q) {u v : Fin k → ZMod p} (huv : ∃ α : Fin k, u α ≠ v α) :
    ∑ γ : Fin k → ZMod p,
      phaseRoot q (c + ∑ α : Fin k, ((q / p : ℕ) : ZMod q) * ((γ α).val : ZMod q) *
        (((u α).val : ZMod q) - ((v α).val : ZMod q))) = 0 := by
  have hprod_sum : ∀ (s : Finset (Fin k)) (g : Fin k → ZMod q),
      phaseRoot q (∑ α ∈ s, g α) = ∏ α ∈ s, phaseRoot q (g α) := by
    intro s g
    classical
    induction s using Finset.induction with
    | empty =>
      simp [phaseRoot_apply]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, phaseRoot_add, ih]
  let g : Fin k → ZMod p → ℂ := fun α x ↦
    phaseRoot q (((q / p : ℕ) : ZMod q) * (x.val : ZMod q) *
      (((u α).val : ZMod q) - ((v α).val : ZMod q)))
  have hfactor :
      (∑ γ : Fin k → ZMod p,
        phaseRoot q (c + ∑ α : Fin k, ((q / p : ℕ) : ZMod q) * ((γ α).val : ZMod q) *
          (((u α).val : ZMod q) - ((v α).val : ZMod q)))) =
        phaseRoot q c * ∏ α : Fin k, ∑ x : ZMod p, g α x := by
    calc
      (∑ γ : Fin k → ZMod p,
        phaseRoot q (c + ∑ α : Fin k, ((q / p : ℕ) : ZMod q) * ((γ α).val : ZMod q) *
          (((u α).val : ZMod q) - ((v α).val : ZMod q))))
        = ∑ γ : Fin k → ZMod p, phaseRoot q c * ∏ α : Fin k, g α (γ α) := by
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [phaseRoot_add, hprod_sum]
      _ = phaseRoot q c * ∑ γ : Fin k → ZMod p, ∏ α : Fin k, g α (γ α) :=
          (Finset.mul_sum _ _ _).symm
      _ = phaseRoot q c * ∏ α : Fin k, ∑ x : ZMod p, g α x := by
          rw [Fintype.prod_sum g]
  obtain ⟨α₀, hα₀⟩ := huv
  have hzero_factor : (∑ x : ZMod p, g α₀ x) = 0 :=
    sum_phaseRoot_div_mul_eq_zero hp hpq hα₀
  rw [hfactor, Finset.prod_eq_zero (Finset.mem_univ α₀) hzero_factor, mul_zero]

/-- Unshifted multi-coordinate `p`-ary character orthogonality inside `ZMod q`: for `0 < p`,
`p ∣ q`, `[NeZero q]`, and `u v : Fin k → ZMod p` differing in at least one coordinate
`α : Fin k`, the multi-sum over `γ : Fin k → ZMod p` with zero phase offset vanishes. -/
theorem sum_pi_phaseRoot_div_mul_zero_eq_zero {p q k : ℕ} (hp : 0 < p) [NeZero p] (hpq : p ∣ q)
    [NeZero q] {u v : Fin k → ZMod p} (huv : ∃ α : Fin k, u α ≠ v α) :
    ∑ γ : Fin k → ZMod p,
      phaseRoot q (∑ α : Fin k, ((q / p : ℕ) : ZMod q) * ((γ α).val : ZMod q) *
        (((u α).val : ZMod q) - ((v α).val : ZMod q))) = 0 := by
  simpa using sum_pi_phaseRoot_div_mul_eq_zero hp hpq 0 huv

end CharacterOrthogonality

/-! ### Concrete Benchmark Witnesses -/

section Witnesses

/-- Quaternary (`p = 2, q = 4`, `m = 2`) Davis--Jedwab generalized Boolean function
$f(x_0, x_1) = 2 x_0 x_1 + x_0 \bmod 4$. -/
@[expose]
def quaternaryGolayEBF (x : Fin 2 → ZMod 2) : ZMod 4 :=
  2 * ebfMonomial 2 4 2 ![1, 1] x + ebfMonomial 2 4 2 ![1, 0] x

/-- Definitional equation for
`PaperLib.InformationTheory.GolayComplementary.quaternaryGolayEBF`. -/
theorem quaternaryGolayEBF_def :
    quaternaryGolayEBF =
      fun x : Fin 2 → ZMod 2 ↦ 2 * ebfMonomial 2 4 2 ![1, 1] x + ebfMonomial 2 4 2 ![1, 0] x :=
  rfl

/-- Pointwise evaluation formula for
`PaperLib.InformationTheory.GolayComplementary.quaternaryGolayEBF`. -/
@[simp, grind =]
theorem quaternaryGolayEBF_apply (x : Fin 2 → ZMod 2) :
    quaternaryGolayEBF x = 2 * ebfMonomial 2 4 2 ![1, 1] x + ebfMonomial 2 4 2 ![1, 0] x :=
  rfl

/-- Companion quaternary (`p = 2, q = 4`, `m = 2`) generalized Boolean function
$g(x_0, x_1) = f(x_0, x_1) + 2 x_0 \bmod 4$. -/
@[expose]
def quaternaryGolayEBFCompanion (x : Fin 2 → ZMod 2) : ZMod 4 :=
  quaternaryGolayEBF x + 2 * ebfMonomial 2 4 2 ![1, 0] x

/-- Definitional equation for
`PaperLib.InformationTheory.GolayComplementary.quaternaryGolayEBFCompanion`. -/
theorem quaternaryGolayEBFCompanion_def :
    quaternaryGolayEBFCompanion =
      fun x : Fin 2 → ZMod 2 ↦ quaternaryGolayEBF x + 2 * ebfMonomial 2 4 2 ![1, 0] x :=
  rfl

/-- Pointwise evaluation formula for
`PaperLib.InformationTheory.GolayComplementary.quaternaryGolayEBFCompanion`. -/
@[simp, grind =]
theorem quaternaryGolayEBFCompanion_apply (x : Fin 2 → ZMod 2) :
    quaternaryGolayEBFCompanion x = quaternaryGolayEBF x + 2 * ebfMonomial 2 4 2 ![1, 0] x :=
  rfl

/-- The length-`4` quaternary sequence `ebfZModSeq 2 4 2 4 quaternaryGolayEBF` evaluates to
`![0, 1, 0, 3]`. -/
theorem ebfZModSeq_quaternaryGolayEBF :
    ebfZModSeq 2 4 2 4 quaternaryGolayEBF = ![0, 1, 0, 3] := by
  decide

private lemma phaseRoot_four_zero : phaseRoot 4 0 = 1 := by
  rw [phaseRoot_apply]
  simp

private lemma phaseRoot_four_one : phaseRoot 4 1 = Complex.I := by
  have hval : (1 : ZMod 4).val = 1 := by decide
  rw [phaseRoot_apply, hval]
  have hexp : 2 * Real.pi * Complex.I * ((1 : ℕ) : ℂ) / ((4 : ℕ) : ℂ) =
      Real.pi / 2 * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.exp_pi_div_two_mul_I]

private lemma phaseRoot_four_three : phaseRoot 4 3 = -Complex.I := by
  have hval : (3 : ZMod 4).val = 3 := by decide
  rw [phaseRoot_apply, hval]
  have hexp : 2 * Real.pi * Complex.I * ((3 : ℕ) : ℂ) / ((4 : ℕ) : ℂ) =
      Real.pi * Complex.I + Real.pi / 2 * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I, neg_one_mul]

private lemma ebfComplexSeq_quaternaryGolayEBF_eq :
    ebfComplexSeq 2 4 2 4 quaternaryGolayEBF = ![1, Complex.I, 1, -Complex.I] := by
  ext i
  rw [ebfComplexSeq_apply, ebfZModSeq_quaternaryGolayEBF]
  fin_cases i
  · exact phaseRoot_four_zero
  · exact phaseRoot_four_one
  · exact phaseRoot_four_zero
  · exact phaseRoot_four_three

private lemma ebfZModSeq_quaternaryGolayEBFCompanion :
    ebfZModSeq 2 4 2 4 quaternaryGolayEBFCompanion = ![0, 3, 0, 1] := by
  decide

private lemma ebfComplexSeq_quaternaryGolayEBFCompanion_eq :
    ebfComplexSeq 2 4 2 4 quaternaryGolayEBFCompanion = ![1, -Complex.I, 1, Complex.I] := by
  ext i
  rw [ebfComplexSeq_apply, ebfZModSeq_quaternaryGolayEBFCompanion]
  fin_cases i
  · exact phaseRoot_four_zero
  · exact phaseRoot_four_three
  · exact phaseRoot_four_zero
  · exact phaseRoot_four_one

/-- The quaternary (`p = 2, q = 4`) length-`4` complex EBF sequences
`ebfComplexSeq 2 4 2 4 quaternaryGolayEBF` and `ebfComplexSeq 2 4 2 4 quaternaryGolayEBFCompanion`
form a Golay complementary pair. -/
theorem isGolayComplementaryPair_quaternaryGolayEBF :
    IsGolayComplementaryPair
      (ebfComplexSeq 2 4 2 4 quaternaryGolayEBF)
      (ebfComplexSeq 2 4 2 4 quaternaryGolayEBFCompanion) := by
  rw [ebfComplexSeq_quaternaryGolayEBF_eq, ebfComplexSeq_quaternaryGolayEBFCompanion_eq,
    isGolayComplementaryPair_iff_pos]
  intro τ _ hτ4
  interval_cases τ
  · have hA : aperiodicAutoCorr ![1, Complex.I, 1, -Complex.I] (1 : ℕ) = Complex.I := by
      rw [aperiodicAutoCorr_apply, aperiodicCrossCorr_of_nonneg _ _ (by omega) (by omega)]
      simp [Fin.sum_univ_three]
    have hB : aperiodicAutoCorr ![1, -Complex.I, 1, Complex.I] (1 : ℕ) = -Complex.I := by
      rw [aperiodicAutoCorr_apply, aperiodicCrossCorr_of_nonneg _ _ (by omega) (by omega)]
      simp [Fin.sum_univ_three]
    rw [hA, hB, add_neg_cancel]
  · have hA : aperiodicAutoCorr ![1, Complex.I, 1, -Complex.I] (2 : ℕ) = 0 := by
      rw [aperiodicAutoCorr_apply, aperiodicCrossCorr_of_nonneg _ _ (by omega) (by omega)]
      simp [Fin.sum_univ_two]
    have hB : aperiodicAutoCorr ![1, -Complex.I, 1, Complex.I] (2 : ℕ) = 0 := by
      rw [aperiodicAutoCorr_apply, aperiodicCrossCorr_of_nonneg _ _ (by omega) (by omega)]
      simp [Fin.sum_univ_two]
    rw [hA, hB, add_zero]
  · have hA : aperiodicAutoCorr ![1, Complex.I, 1, -Complex.I] (3 : ℕ) = Complex.I := by
      rw [aperiodicAutoCorr_apply, aperiodicCrossCorr_of_nonneg _ _ (by omega) (by omega)]
      simp
    have hB : aperiodicAutoCorr ![1, -Complex.I, 1, Complex.I] (3 : ℕ) = -Complex.I := by
      rw [aperiodicAutoCorr_apply, aperiodicCrossCorr_of_nonneg _ _ (by omega) (by omega)]
      simp
    rw [hA, hB, add_neg_cancel]

private lemma quaternaryGolayEBF_seq_ne :
    ebfComplexSeq 2 4 2 4 quaternaryGolayEBF ≠
      ebfComplexSeq 2 4 2 4 quaternaryGolayEBFCompanion := by
  intro h
  have h1 := congr_fun h 1
  rw [ebfComplexSeq_quaternaryGolayEBF_eq, ebfComplexSeq_quaternaryGolayEBFCompanion_eq] at h1
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
  have h2 : (2 : ℂ) * Complex.I = 0 := by
    calc
      (2 : ℂ) * Complex.I = Complex.I - (-Complex.I) := by ring
      _ = 0 := sub_eq_zero.mpr h1
  simp [Complex.I_ne_zero] at h2

/-- `{ebfComplexSeq 2 4 2 4 quaternaryGolayEBF, ebfComplexSeq 2 4 2 4 quaternaryGolayEBFCompanion}`
is a `(4, 2, 4)`-Golay complementary set. -/
theorem isQaryGolayComplementarySet_quaternaryGolayEBF :
    IsQaryGolayComplementarySet 4 2 4
      {ebfComplexSeq 2 4 2 4 quaternaryGolayEBF,
        ebfComplexSeq 2 4 2 4 quaternaryGolayEBFCompanion} := by
  rw [isQaryGolayComplementarySet_iff]
  refine ⟨Finset.card_pair quaternaryGolayEBF_seq_ne, ?_,
    isGolayComplementaryPair_quaternaryGolayEBF.isGolayComplementarySet
      quaternaryGolayEBF_seq_ne⟩
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl | ha'
  · exact isQarySequence_ebfComplexSeq 2 4 2 4 quaternaryGolayEBF
  · rw [Finset.mem_singleton.mp ha']
    exact isQarySequence_ebfComplexSeq 2 4 2 4 quaternaryGolayEBFCompanion

/-- The quaternary length-`4` Golay EBF sequence `ebfComplexSeq 2 4 2 4 quaternaryGolayEBF`
has PMEPR at most `2` for every carrier frequency `f₀` and subcarrier spacing `df`. -/
theorem pmepr_quaternaryGolayEBF_le (f₀ df : ℝ) :
    pmepr f₀ df (ebfComplexSeq 2 4 2 4 quaternaryGolayEBF) ≤ 2 := by
  have h := pmepr_le_of_isQaryGolayComplementarySet (by decide : 0 < 4)
    isQaryGolayComplementarySet_quaternaryGolayEBF f₀ df (Finset.mem_insert_self _ _)
  simpa using h

/-- Adding a constant `c : ZMod 4` to `quaternaryGolayEBF` leaves the aperiodic autocorrelation
of its length-`4` quaternary complex sequence invariant at every integer shift `τ : ℤ`. -/
theorem aperiodicAutoCorr_quaternaryGolayEBF_add_const (c : ZMod 4) (τ : ℤ) :
    aperiodicAutoCorr (ebfComplexSeq 2 4 2 4 (fun x ↦ quaternaryGolayEBF x + c)) τ =
      aperiodicAutoCorr (ebfComplexSeq 2 4 2 4 quaternaryGolayEBF) τ :=
  aperiodicAutoCorr_ebfComplexSeq_add_const quaternaryGolayEBF c τ

/-- Concrete non-binary (`p = 3, q = 6, k = 2`) character-sum cancellation witness for
`sum_pi_phaseRoot_div_mul_eq_zero` at distinct vectors `![1, 0]` and `![1, 2]` in
`Fin 2 → ZMod 3`. -/
private theorem sum_pi_phaseRoot_div_mul_witness :
    ∑ γ : Fin 2 → ZMod 3,
      phaseRoot 6 ((5 : ZMod 6) + ∑ α : Fin 2, ((6 / 3 : ℕ) : ZMod 6) *
        ((γ α).val : ZMod 6) *
        ((((![1, 0] : Fin 2 → ZMod 3) α).val : ZMod 6) -
          (((![1, 2] : Fin 2 → ZMod 3) α).val : ZMod 6))) = 0 :=
  sum_pi_phaseRoot_div_mul_eq_zero (by decide) (by decide) 5 ⟨1, by decide⟩

/-- Sharpness witness for `sum_phaseRoot_div_mul_eq_zero`: when `u = v` (here `u = v = 1` in
`ZMod 3` with `q = 6`), the character sum equals `3 ≠ 0`. -/
theorem sum_phaseRoot_div_mul_self_eq :
    ∑ γ : ZMod 3,
      phaseRoot 6 (((6 / 3 : ℕ) : ZMod 6) * (γ.val : ZMod 6) *
        (((1 : ZMod 3).val : ZMod 6) - ((1 : ZMod 3).val : ZMod 6))) = 3 := by
  simp [sub_self, phaseRoot_apply]

end Witnesses

end PaperLib.InformationTheory.GolayComplementary
