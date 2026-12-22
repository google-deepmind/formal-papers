module

public import PaperLib.Analysis.FiniteFieldRestriction.Bilinear

import PaperLib.FieldTheory.Finite.QuadraticInvolution
import Mathlib.Tactic.Positivity

/-!
# High-Dimensional Paraboloid Additive Energy and Horizontal Slice Bounds

Additive energy and horizontal-slice $L^4$ bounds for the paraboloid
$P_{m + 1} = \{(\xi, \xi \cdot \xi) : \xi \in F^m\} \subset F^m \times F$ over finite fields
$F$ of odd characteristic in arbitrary dimension:

* **2D exact fourth-moment energy bound (`m = 1`, `d = 2`)**: direct evaluation of
  `ffLpNorm 4 (paraboloidExt e f)` showing $\| (f\,d\sigma)^\vee \|_{L^4} \le 2^{1/4} \|f\|_{L^2}$
  via character orthogonality and additive energy $E(P_2, P_2) \le 2 |F|^2$.
* **General `m`-dimensional hyperplane variance and non-isotropic triples** (`1 ≤ m`): variance
  bound for affine hyperplanes in $F^m$ and the Cauchy--Schwarz upper bound on non-isotropic
  orthogonal triples in $A^3$.
* **Isotropic cone Fourier decay and zero-distance pairs** (`1 ≤ m`): exact evaluation and uniform
  Fourier bound on the isotropic cone $C_0 = \{w \in F^m : w \cdot w = 0\}$ for both odd $m$ and
  elliptic even $m \equiv 2 \pmod{4}$ with $-1$ non-square in $F$, yielding the uniform upper
  bound $|F|^{-1} |A|^2 + |F|^{(m - 1)/2} |A|$ on isotropic pairs in $A \times A$.
* **Unified paraboloid additive energy** (`addEnergy_paraboloid_le`): for $1 \le m$ and either
  $m$ odd or $m \equiv 2 \pmod{4}$ with $-1 \notin (F^\times)^2$,
  $E[E, E] \le 2 (|F|^{-1} |E|^3 + |F|^{(m - 1)/2} |E|^2)$ for every $E \subseteq P_{m + 1}$.
* **Horizontal slice $L^4$ and restricted-type $L^2(P_{m + 1})$ restriction bounds**: slice-level
  $L^4$ kernel convolution estimate and the resulting restricted-type restriction estimate
  `paraboloidLpNorm_two_ffFourier_le_slice_energy`, together with nontrivial `ZMod 3` witnesses.

## Main declarations

* `FiniteFieldRestriction.ffLpNorm_four_paraboloidExt_dim_two_le`: sharp $L^2 \to L^4$ paraboloid
  extension bound in dimension $2$ ($m = 1$) with constant $2^{1/4}$.
* `FiniteFieldRestriction.hyperplane_variance_le`,
  `FiniteFieldRestriction.nonisotropic_triples_le`: hyperplane incidence variance and non-isotropic
  orthogonal triple count bound for $1 \le m$.
* `FiniteFieldRestriction.isotropic_pairs_le`: isotropic pair count bound for $1 \le m$ when $m$
  is odd or $m \equiv 2 \pmod{4}$ with $-1$ non-square.
* `FiniteFieldRestriction.addEnergy_paraboloid_le`: unified paraboloid additive energy bound
  for $E \subseteq P_{m + 1}$.
* `FiniteFieldRestriction.ffLpNorm_four_sliceConv_le`,
  `FiniteFieldRestriction.paraboloidLpNorm_two_ffFourier_le_slice_energy`: slice $L^4$ convolution
  bound and restricted-type $L^2(P_{m + 1}, d\sigma)$ Fourier restriction bound for $2 \le m$.

## Source correspondence

* Literature: G. Mockenhaupt and T. Tao (2004), *Duke Math. J.* 121(1), 35--74; A. Iosevich,
  D. Koh, and M. Lewko (2020), *J. Funct. Anal.* 278(11), 108450; D. Koh, T. Pham, and L. A.
  Vinh (2021), *J. Funct. Anal.* 281(8), 109137.

## References

* Doowon Koh, *Restriction estimates for the flat disks over finite fields*, arXiv:2208.07784
  (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace FiniteFieldRestriction

private lemma ofReal_norm_sq'' (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private lemma le_of_pow_four_le' {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 4 ≤ b ^ 4) : a ≤ b := by
  have hsq : a ^ 2 ≤ b ^ 2 := by nlinarith [sq_nonneg a, sq_nonneg b]
  nlinarith [hb]

private lemma rpow_half_add_le' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ (1 / 2 : ℝ) ≤ a ^ (1 / 2 : ℝ) + b ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  have hsq : Real.sqrt (a + b) ^ 2 ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
    rw [Real.sq_sqrt (add_nonneg ha hb), add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    linarith [mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg a)) (Real.sqrt_nonneg b)]
  nlinarith [Real.sqrt_nonneg (a + b), Real.sqrt_nonneg a, Real.sqrt_nonneg b]

private lemma rpow_one_fourth_add_le' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ (1 / 4 : ℝ) ≤ a ^ (1 / 4 : ℝ) + b ^ (1 / 4 : ℝ) := by
  have h14 : (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ) := by norm_num
  rw [h14, Real.rpow_mul (add_nonneg ha hb), Real.rpow_mul ha, Real.rpow_mul hb]
  exact (Real.rpow_le_rpow (by positivity) (rpow_half_add_le' ha hb) (by positivity)).trans
    (rpow_half_add_le' (by positivity) (by positivity))

private lemma exists_primitive_addChar_complex' (F : Type*) [Field F] [Finite F] :
    ∃ e : AddChar F ℂ, e.IsPrimitive := by
  let p := ringChar F
  have hp : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have hne : NeZero p := ⟨hp.out.ne_zero⟩
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  let ψ : AddChar F ℂ :=
    (ZMod.stdAddChar (N := p)).compAddMonoidHom (Algebra.trace (ZMod p) F).toAddMonoidHom
  have hψ_ne : ψ ≠ 1 := by
    obtain ⟨a, ha⟩ := FiniteField.trace_to_zmod_nondegenerate F one_ne_zero
    rw [one_mul] at ha
    exact AddChar.ne_one_iff.mpr ⟨a, fun h ↦
      ha (((ZMod.isPrimitive_stdAddChar p).zmod_char_eq_one_iff p _).mp h)⟩
  exact ⟨ψ, AddChar.IsPrimitive.of_ne_one hψ_ne⟩

private lemma card_orthog_hyperplane_gen {m : ℕ} (hm : 1 ≤ m) {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (w : Fin m → F) :
    (Finset.univ.filter (fun n : Fin m → F ↦ dotProd n w = 0)).card =
      if w = 0 then Fintype.card F ^ m else Fintype.card F ^ (m - 1) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm)
  subst hk
  obtain ⟨e, he⟩ := exists_primitive_addChar_complex' F
  set qC : ℂ := (Fintype.card F : ℂ)
  have hqC : qC ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hlhs : ∑ n : Fin (k + 1) → F, ∑ t : F, e (t * dotProd n w) =
      qC * ((Finset.univ.filter (fun n : Fin (k + 1) → F ↦ dotProd n w = 0)).card : ℂ) := by
    have h1 : ∀ n : Fin (k + 1) → F,
        ∑ t : F, e (t * dotProd n w) = if dotProd n w = 0 then qC else 0 := fun n ↦ by
      simpa [qC, Nat.cast_ite] using AddChar.sum_mulShift (dotProd n w) he
    simp_rw [h1, Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const, add_zero, nsmul_eq_mul,
      mul_comm]
  have hrhs : ∑ n : Fin (k + 1) → F, ∑ t : F, e (t * dotProd n w) =
      if w = 0 then qC * qC ^ (k + 1) else qC * qC ^ k := by
    rw [Finset.sum_comm]
    have h1 : ∀ t : F, ∑ n : Fin (k + 1) → F, e (t * dotProd n w) =
        if t • w = 0 then qC ^ (k + 1) else 0 := fun t ↦ by
      simp_rw [← dotProd_smul_right]; exact sum_addChar_dotProd_eq_ite he (t • w)
    simp_rw [h1]
    by_cases hw : w = 0
    · subst hw; simp [qC, nsmul_eq_mul]
    · simp_rw [smul_eq_zero, or_iff_left hw, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        ite_eq_right_iff.mpr fun h ↦ absurd h hw, pow_succ']
  have heq : ((Finset.univ.filter (fun n : Fin (k + 1) → F ↦ dotProd n w = 0)).card : ℂ) =
      if w = 0 then qC ^ (k + 1) else qC ^ k := by
    apply mul_left_cancel₀ hqC; rw [← hlhs, hrhs]; split_ifs <;> rfl
  dsimp only [qC] at heq
  rw [Nat.succ_sub_one]
  split_ifs at heq ⊢ <;> exact_mod_cast heq

/-! ### 1. Exact Fourth-Moment Bound in Dimension 2 (`m = 1`, `d = 2`) -/

section DimTwoFourthMoment

/-- Exact $L^2 \to L^4$ Fourier extension inequality on the 2-dimensional paraboloid
$P_2 = \{((u, u^2)) : u \in F\} \subset F^1 \times F$ over any finite field of odd
characteristic: $\|(f\,d\sigma)^\vee\|_{L^4(F^1 \times F)} \le 2^{1/4}\,\|f\|_{L^2(P_2, d\sigma)}$.
-/
theorem ffLpNorm_four_paraboloidExt_dim_two_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive)
    (f : (Fin 1 → F) × F → ℂ) :
    ffLpNorm 4 (paraboloidExt e f) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * paraboloidLpNorm 2 f := by
  have hcard_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  refine le_of_pow_four_le'
    (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (paraboloidLpNorm_nonneg 2 f)) ?_
  rw [ffLpNorm_four_pow_four, mul_pow]
  have h2pow : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hf_pow : paraboloidLpNorm 2 f ^ 4 =
      (Fintype.card F : ℝ) ^ (-2 : ℤ) *
        (∑ u : F, ‖f (paraboloidLift (fun _ : Fin 1 ↦ u))‖ ^ 2) ^ 2 := by
    have h2sq : paraboloidLpNorm 2 f ^ 2 =
        (Fintype.card F : ℝ)⁻¹ * ∑ u : F, ‖f (paraboloidLift (fun _ : Fin 1 ↦ u))‖ ^ 2 := by
      rw [paraboloidLpNorm_two_sq, sum_paraboloid, show (-(1 : ℕ) : ℝ) = -1 by norm_num,
        Real.rpow_neg_one]
      congr 1
      exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) F) _ _ fun u ↦ by
        have hu : (fun _ : Fin 1 ↦ (Equiv.funUnique (Fin 1) F) u) = u := by
          ext i; fin_cases i; rfl
        rw [hu]
    rw [show paraboloidLpNorm 2 f ^ 4 = (paraboloidLpNorm 2 f ^ 2) ^ 2 by ring, h2sq, mul_pow,
      inv_pow, zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
  rw [h2pow, hf_pow]
  let φ : F → ℂ := fun u ↦ f (paraboloidLift (fun _ : Fin 1 ↦ u))
  let S : (Fin 1 → F) × F → ℂ :=
    fun x ↦ ∑ u : F, φ u * e (dotProdExt x (paraboloidLift (fun _ ↦ u)))
  have hnorm_ext : ∀ x : (Fin 1 → F) × F,
      ‖paraboloidExt e f x‖ ^ 4 = (Fintype.card F : ℝ) ^ (-4 : ℤ) * ‖S x‖ ^ 4 := fun x ↦ by
    rw [paraboloidExt_eq_sum_univ]
    have hsum_eq : ∑ u : Fin 1 → F, f (paraboloidLift u) * e (dotProdExt x (paraboloidLift u)) =
        S x :=
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) F) _ _ fun u ↦ by
        simp only [φ, Equiv.funUnique_apply]
        have hu : (fun _ : Fin 1 ↦ u default) = u := by ext i; fin_cases i; rfl
        rw [hu]
    rw [hsum_eq, norm_mul, norm_zpow, Complex.norm_natCast, mul_pow, ← zpow_natCast _ 4,
      ← zpow_mul]
    simp only [Int.reduceNeg, neg_mul]; rfl
  simp_rw [hnorm_ext, ← Finset.mul_sum]
  have h4C : ((∑ x : (Fin 1 → F) × F, ‖S x‖ ^ 4 : ℝ) : ℂ) =
      (Fintype.card F : ℂ) ^ 2 *
        ∑ q ∈ (Finset.univ ×ˢ Finset.univ) ×ˢ (Finset.univ ×ˢ Finset.univ : Finset (F × F)),
          if paraboloidLift (fun _ : Fin 1 ↦ q.1.1) + paraboloidLift (fun _ : Fin 1 ↦ q.1.2) =
              paraboloidLift (fun _ : Fin 1 ↦ q.2.1) + paraboloidLift (fun _ : Fin 1 ↦ q.2.2) then
            φ q.1.1 * φ q.1.2 * star (φ q.2.1) * star (φ q.2.2)
          else 0 := by
    have hnorm4 : ∀ z : ℂ, ((‖z‖ ^ 4 : ℝ) : ℂ) = z * z * star z * star z := fun z ↦ by
      calc ((‖z‖ ^ 4 : ℝ) : ℂ) = ((‖z‖ ^ 2 : ℝ) : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul]; congr 1; ring
        _ = (z * star z) * (z * star z) := by rw [ofReal_norm_sq'']
        _ = z * z * star z * star z := by ring
    have hexp2 : ∀ u v : F → ℂ, (∑ a : F, u a) * (∑ b : F, v b) =
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (F × F)), u p.1 * v p.2 := fun u v ↦ by
      rw [Finset.sum_product, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum _ _ _
    have hexpand : ∀ x : (Fin 1 → F) × F,
        S x * S x * star (S x) * star (S x) =
          ∑ q ∈ (Finset.univ ×ˢ Finset.univ) ×ˢ (Finset.univ ×ˢ Finset.univ : Finset (F × F)),
            (φ q.1.1 * φ q.1.2 * star (φ q.2.1) * star (φ q.2.2)) *
              e (dotProdExt x ((paraboloidLift (fun _ : Fin 1 ↦ q.1.1) +
                paraboloidLift (fun _ : Fin 1 ↦ q.1.2)) -
                (paraboloidLift (fun _ : Fin 1 ↦ q.2.1) +
                paraboloidLift (fun _ : Fin 1 ↦ q.2.2)))) := fun x ↦ by
      rw [mul_assoc (S x * S x)]
      simp only [S, star_sum, star_mul', star_addChar_eq_neg]
      rw [hexp2, hexp2]
      conv_rhs => rw [Finset.sum_product]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have harg : dotProdExt x ((paraboloidLift (fun _ : Fin 1 ↦ p.1) +
            paraboloidLift (fun _ : Fin 1 ↦ p.2)) -
            (paraboloidLift (fun _ : Fin 1 ↦ r.1) + paraboloidLift (fun _ : Fin 1 ↦ r.2))) =
          dotProdExt x (paraboloidLift (fun _ : Fin 1 ↦ p.1)) +
            dotProdExt x (paraboloidLift (fun _ : Fin 1 ↦ p.2)) +
            (-(dotProdExt x (paraboloidLift (fun _ : Fin 1 ↦ r.1))) +
              -(dotProdExt x (paraboloidLift (fun _ : Fin 1 ↦ r.2)))) := by
        simp only [dotProdExt_sub_right, dotProdExt_add_right]; ring
      rw [harg, e.map_add_eq_mul, e.map_add_eq_mul, e.map_add_eq_mul]; ring
    rw [Complex.ofReal_sum]
    simp_rw [hnorm4, hexpand]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Finset.mul_sum, sum_addChar_dotProdExt_eq_ite he]
    by_cases hq : paraboloidLift (fun _ : Fin 1 ↦ q.1.1) +
        paraboloidLift (fun _ : Fin 1 ↦ q.1.2) =
        paraboloidLift (fun _ : Fin 1 ↦ q.2.1) + paraboloidLift (fun _ : Fin 1 ↦ q.2.2)
    · simp [hq, mul_comm]
    · simp [hq, sub_ne_zero.mpr hq]
  have hcond_iff : ∀ u₁ u₂ u₃ u₄ : F,
      (paraboloidLift (fun _ : Fin 1 ↦ u₁) + paraboloidLift (fun _ : Fin 1 ↦ u₂) =
        paraboloidLift (fun _ : Fin 1 ↦ u₃) + paraboloidLift (fun _ : Fin 1 ↦ u₄)) ↔
        (u₁ = u₃ ∧ u₂ = u₄) ∨ (u₁ = u₄ ∧ u₂ = u₃) := fun u₁ u₂ u₃ u₄ ↦ by
    constructor
    · intro heq
      have hfst : u₁ + u₂ = u₃ + u₄ := congrFun (congrArg Prod.fst heq) 0
      have hsnd : u₁ * u₁ + u₂ * u₂ = u₃ * u₃ + u₄ * u₄ := by
        simpa [paraboloidLift_def, dotProd_def] using congrArg Prod.snd heq
      have hu₄ : u₄ = u₁ + u₂ - u₃ := eq_sub_of_add_eq' hfst.symm
      rw [hu₄] at hsnd
      have hmul : (-(2 : F)) * ((u₁ - u₃) * (u₂ - u₃)) = 0 := by
        calc (-(2 : F)) * ((u₁ - u₃) * (u₂ - u₃))
            = (u₁ * u₁ + u₂ * u₂) - (u₃ * u₃ + (u₁ + u₂ - u₃) * (u₁ + u₂ - u₃)) := by ring
          _ = 0 := by rw [hsnd, sub_self]
      have hfac : u₁ - u₃ = 0 ∨ u₂ - u₃ = 0 :=
        mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr (Ring.two_ne_zero hF)))
      rcases hfac with h1 | h2
      · have h1' : u₁ = u₃ := sub_eq_zero.mp h1
        exact Or.inl ⟨h1', by rw [hu₄, h1']; ring⟩
      · have h2' : u₂ = u₃ := sub_eq_zero.mp h2
        exact Or.inr ⟨by rw [hu₄, h2']; ring, h2'⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · rw [add_comm]
  have hS_bound : ∑ x : (Fin 1 → F) × F, ‖S x‖ ^ 4 ≤
      (Fintype.card F : ℝ) ^ 2 * (2 * (∑ u : F, ‖φ u‖ ^ 2) ^ 2) := by
    have hnorm_eq : ∑ x : (Fin 1 → F) × F, ‖S x‖ ^ 4 =
        ‖((∑ x : (Fin 1 → F) × F, ‖S x‖ ^ 4 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg
        (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) 4)]
    rw [hnorm_eq, h4C, norm_mul, norm_pow, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hcard_pos.le 2)
    let Q4 : Finset ((F × F) × (F × F)) :=
      (Finset.univ ×ˢ Finset.univ) ×ˢ (Finset.univ ×ˢ Finset.univ)
    have hle_sum : ‖∑ q ∈ Q4,
          if paraboloidLift (fun _ : Fin 1 ↦ q.1.1) + paraboloidLift (fun _ : Fin 1 ↦ q.1.2) =
              paraboloidLift (fun _ : Fin 1 ↦ q.2.1) + paraboloidLift (fun _ : Fin 1 ↦ q.2.2) then
            φ q.1.1 * φ q.1.2 * star (φ q.2.1) * star (φ q.2.2) else 0‖ ≤
        ∑ q ∈ Q4,
          ((if q.1.1 = q.2.1 ∧ q.1.2 = q.2.2 then
            ‖φ q.1.1‖ * ‖φ q.1.2‖ * ‖φ q.2.1‖ * ‖φ q.2.2‖ else 0) +
          (if q.1.1 = q.2.2 ∧ q.1.2 = q.2.1 then
            ‖φ q.1.1‖ * ‖φ q.1.2‖ * ‖φ q.2.1‖ * ‖φ q.2.2‖ else 0)) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
      simp only [hcond_iff]
      have hX : ‖φ q.1.1 * φ q.1.2 * star (φ q.2.1) * star (φ q.2.2)‖ =
          ‖φ q.1.1‖ * ‖φ q.1.2‖ * ‖φ q.2.1‖ * ‖φ q.2.2‖ := by
        simp only [norm_mul, norm_star]
      have hY : 0 ≤ ‖φ q.1.1‖ * ‖φ q.1.2‖ * ‖φ q.2.1‖ * ‖φ q.2.2‖ := by positivity
      by_cases h1 : q.1.1 = q.2.1 ∧ q.1.2 = q.2.2 <;>
        by_cases h2 : q.1.1 = q.2.2 ∧ q.1.2 = q.2.1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl h1) h,
          ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
          ite_eq_left_iff.mpr fun h ↦ absurd h2 h, hX]
        linarith
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl h1) h,
          ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
          ite_eq_right_iff.mpr fun h ↦ absurd h h2, hX, add_zero]
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr h2) h,
          ite_eq_right_iff.mpr fun h ↦ absurd h h1,
          ite_eq_left_iff.mpr fun h ↦ absurd h2 h, hX, zero_add]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨h1, h2⟩),
          ite_eq_right_iff.mpr fun h ↦ absurd h h1,
          ite_eq_right_iff.mpr fun h ↦ absurd h h2, norm_zero, add_zero]
    have hsplit_sum : ∑ q ∈ Q4,
          ((if q.1.1 = q.2.1 ∧ q.1.2 = q.2.2 then
            ‖φ q.1.1‖ * ‖φ q.1.2‖ * ‖φ q.2.1‖ * ‖φ q.2.2‖ else 0) +
          (if q.1.1 = q.2.2 ∧ q.1.2 = q.2.1 then
            ‖φ q.1.1‖ * ‖φ q.1.2‖ * ‖φ q.2.1‖ * ‖φ q.2.2‖ else 0)) =
        2 * (∑ u : F, ‖φ u‖ ^ 2) ^ 2 := by
      rw [Finset.sum_add_distrib]
      have hs1 : ∑ q ∈ Q4,
            (if q.1.1 = q.2.1 ∧ q.1.2 = q.2.2 then
              ‖φ q.1.1‖ * ‖φ q.1.2‖ * ‖φ q.2.1‖ * ‖φ q.2.2‖ else 0) =
          (∑ u : F, ‖φ u‖ ^ 2) ^ 2 := by
        simp only [Q4]
        rw [Finset.sum_product, Finset.sum_product]
        simp_rw [Finset.sum_product]
        have hstep : ∀ u₁ u₂ : F,
            ∑ u₃ : F, ∑ u₄ : F, (if u₁ = u₃ ∧ u₂ = u₄ then
              ‖φ u₁‖ * ‖φ u₂‖ * ‖φ u₃‖ * ‖φ u₄‖ else 0) = ‖φ u₁‖ ^ 2 * ‖φ u₂‖ ^ 2 := by
          intro u₁ u₂
          rw [Finset.sum_eq_single u₁
            (fun u₃ _ h3 ↦ Finset.sum_eq_zero fun u₄ _ ↦ by simp [Ne.symm h3])
            (fun h ↦ absurd (Finset.mem_univ u₁) h),
            Finset.sum_eq_single u₂
              (fun u₄ _ h4 ↦ by simp [Ne.symm h4])
              (fun h ↦ absurd (Finset.mem_univ u₂) h)]
          simp only [true_and, ↓reduceIte]; ring
        simp_rw [hstep, ← Finset.mul_sum, ← Finset.sum_mul, sq]
      have hs2 : ∑ q ∈ Q4,
            (if q.1.1 = q.2.2 ∧ q.1.2 = q.2.1 then
              ‖φ q.1.1‖ * ‖φ q.1.2‖ * ‖φ q.2.1‖ * ‖φ q.2.2‖ else 0) =
          (∑ u : F, ‖φ u‖ ^ 2) ^ 2 := by
        simp only [Q4]
        rw [Finset.sum_product, Finset.sum_product]
        simp_rw [Finset.sum_product]
        have hstep : ∀ u₁ u₂ : F,
            ∑ u₃ : F, ∑ u₄ : F, (if u₁ = u₄ ∧ u₂ = u₃ then
              ‖φ u₁‖ * ‖φ u₂‖ * ‖φ u₃‖ * ‖φ u₄‖ else 0) = ‖φ u₁‖ ^ 2 * ‖φ u₂‖ ^ 2 := by
          intro u₁ u₂
          rw [Finset.sum_eq_single u₂
            (fun u₃ _ h3 ↦ Finset.sum_eq_zero fun u₄ _ ↦ by simp [Ne.symm h3])
            (fun h ↦ absurd (Finset.mem_univ u₂) h),
            Finset.sum_eq_single u₁
              (fun u₄ _ h4 ↦ by simp [Ne.symm h4])
              (fun h ↦ absurd (Finset.mem_univ u₁) h)]
          simp only [and_self, ↓reduceIte]; ring
        simp_rw [hstep, ← Finset.mul_sum, ← Finset.sum_mul, sq]
      rw [hs1, hs2]; ring
    exact hle_sum.trans_eq hsplit_sum
  calc (Fintype.card F : ℝ) ^ (-4 : ℤ) * ∑ x : (Fin 1 → F) × F, ‖S x‖ ^ 4
      ≤ (Fintype.card F : ℝ) ^ (-4 : ℤ) *
          ((Fintype.card F : ℝ) ^ 2 * (2 * (∑ u : F, ‖φ u‖ ^ 2) ^ 2)) :=
        mul_le_mul_of_nonneg_left hS_bound (zpow_nonneg hcard_pos.le _)
    _ = 2 * ((Fintype.card F : ℝ) ^ (-2 : ℤ) * (∑ u : F, ‖φ u‖ ^ 2) ^ 2) := by
        have hq2 : (Fintype.card F : ℝ) ^ (-4 : ℤ) * (Fintype.card F : ℝ) ^ 2 =
            (Fintype.card F : ℝ) ^ (-2 : ℤ) := by
          rw [← zpow_natCast (Fintype.card F : ℝ) 2, ← zpow_add₀ hcard_pos.ne']; norm_num
        rw [← mul_assoc, hq2]; ring

end DimTwoFourthMoment

/-! ### 2. General `m`-Dimensional Hyperplane Variance and Non-Isotropic Triples -/

section HighDimEnergy

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Hyperplane incidence variance bound in $F^m$ for $m \ge 1$:
$$\sum_{n \in F^m \setminus \{0\}} \sum_{\beta \in F}
\bigl(|A \cap H_{n, \beta}| - |F|^{-1} |A|\bigr)^2
\le (|F| - 1)\,|F|^{m - 1}\,|A|.$$ -/
theorem hyperplane_variance_le {m : ℕ} (hm : 1 ≤ m) (A : Finset (Fin m → F)) :
    ∑ n ∈ Finset.univ.erase (0 : Fin m → F), ∑ β : F,
        (((A.filter (fun w ↦ dotProd n w = β)).card : ℝ) -
          (Fintype.card F : ℝ)⁻¹ * (A.card : ℝ)) ^ 2 ≤
      ((Fintype.card F : ℝ) - 1) * (Fintype.card F : ℝ) ^ (m - 1) * (A.card : ℝ) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hq_ge : 1 ≤ q := Nat.one_le_cast.mpr Fintype.card_pos
  have hvar_n : ∀ n : Fin m → F,
      ∑ β : F, (((A.filter (fun w ↦ dotProd n w = β)).card : ℝ) - q⁻¹ * (A.card : ℝ)) ^ 2 =
        (∑ β : F, ((A.filter (fun w ↦ dotProd n w = β)).card : ℝ) ^ 2) -
          q⁻¹ * (A.card : ℝ) ^ 2 := fun n ↦ by
    have hsum_I : ∑ β : F, ((A.filter (fun w ↦ dotProd n w = β)).card : ℝ) = (A.card : ℝ) := by
      have hnat : ∑ β : F, (A.filter (fun w ↦ dotProd n w = β)).card = A.card := by
        simpa using Finset.sum_card_fiberwise_eq_card_filter A (Finset.univ : Finset F)
          (fun w ↦ dotProd n w)
      exact_mod_cast hnat
    have hexp : ∀ β : F,
        (((A.filter (fun w ↦ dotProd n w = β)).card : ℝ) - q⁻¹ * (A.card : ℝ)) ^ 2 =
          ((A.filter (fun w ↦ dotProd n w = β)).card : ℝ) ^ 2 -
            2 * (q⁻¹ * (A.card : ℝ)) * ((A.filter (fun w ↦ dotProd n w = β)).card : ℝ) +
            (q⁻¹ * (A.card : ℝ)) ^ 2 := fun _ ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_I,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hq_pos.ne']; ring
  simp_rw [hvar_n, Finset.sum_sub_distrib]
  have hnat_n : ∀ n : Fin m → F, ∑ β : F, (A.filter (fun w ↦ dotProd n w = β)).card ^ 2 =
      ((A ×ˢ A).filter (fun p ↦ dotProd n (p.1 - p.2) = 0)).card := fun n ↦ by
    simp_rw [sq, ← Finset.card_product, ← Finset.filter_product]
    rw [← Finset.card_biUnion]
    · congr 1; ext p
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and,
        dotProd_sub_right, sub_eq_zero]
      exact ⟨fun ⟨_, hp, h1, h2⟩ ↦ ⟨hp, h1.trans h2.symm⟩, fun ⟨hp, h12⟩ ↦ ⟨_, hp, h12, rfl⟩⟩
    · intro β₁ _ β₂ _ hne
      exact Finset.disjoint_left.mpr fun p hp1 hp2 ↦
        hne ((Finset.mem_filter.mp hp1).2.1.symm.trans (Finset.mem_filter.mp hp2).2.1)
  have hnat_total : ∑ n ∈ Finset.univ.erase (0 : Fin m → F),
        ∑ β : F, (A.filter (fun w ↦ dotProd n w = β)).card ^ 2 =
      ∑ p ∈ A ×ˢ A, if p.1 = p.2 then Fintype.card F ^ m - 1 else Fintype.card F ^ (m - 1) - 1 := by
    simp_rw [hnat_n, Finset.card_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.card_filter,
      show (Finset.univ.erase (0 : Fin m → F)).filter (fun n ↦ dotProd n (p.1 - p.2) = 0) =
        (Finset.univ.filter (fun n : Fin m → F ↦ dotProd n (p.1 - p.2) = 0)).erase 0 by
        ext n; simp [and_comm],
      Finset.card_erase_of_mem (by simp), card_orthog_hyperplane_gen hm (p.1 - p.2)]
    by_cases hp : p.1 = p.2 <;> simp [hp, sub_eq_zero]
  have hsum_sq : ∑ n ∈ Finset.univ.erase (0 : Fin m → F),
        ∑ β : F, ((A.filter (fun w ↦ dotProd n w = β)).card : ℝ) ^ 2 =
      (q ^ (m - 1) - 1) * (A.card : ℝ) ^ 2 + (q ^ m - q ^ (m - 1)) * (A.card : ℝ) := by
    have hcast : ∑ n ∈ Finset.univ.erase (0 : Fin m → F),
          ∑ β : F, ((A.filter (fun w ↦ dotProd n w = β)).card : ℝ) ^ 2 =
        ∑ p ∈ A ×ˢ A, if p.1 = p.2 then q ^ m - 1 else q ^ (m - 1) - 1 := by
      have hc : ((∑ n ∈ Finset.univ.erase (0 : Fin m → F),
            ∑ β : F, (A.filter (fun w ↦ dotProd n w = β)).card ^ 2 : ℕ) : ℝ) =
          ((∑ p ∈ A ×ˢ A,
            (if p.1 = p.2 then Fintype.card F ^ m - 1
              else Fintype.card F ^ (m - 1) - 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat_total
      push_cast at hc; rw [hc]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      split_ifs <;> (rw [Nat.cast_sub (one_le_pow₀ Fintype.card_pos)]; push_cast; rfl)
    rw [hcast]
    have hsplit : ∀ p : (Fin m → F) × (Fin m → F),
        (if p.1 = p.2 then q ^ m - 1 else q ^ (m - 1) - 1) =
          (q ^ (m - 1) - 1) + if p.1 = p.2 then q ^ m - q ^ (m - 1) else 0 := fun p ↦ by
      split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_product, nsmul_eq_mul]
    have hdiag : ∑ p ∈ A ×ˢ A, (if p.1 = p.2 then q ^ m - q ^ (m - 1) else 0) =
        (q ^ m - q ^ (m - 1)) * (A.card : ℝ) := by
      rw [Finset.sum_product]
      have hrow : ∀ a ∈ A, ∑ b ∈ A, (if a = b then q ^ m - q ^ (m - 1) else 0) =
          q ^ m - q ^ (m - 1) := fun a ha ↦ by simp [ha]
      rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hdiag]; push_cast; ring
  rw [hsum_sq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (one_le_pow₀ Fintype.card_pos)]
  push_cast
  have hnonneg : 0 ≤ (1 - q⁻¹) * (A.card : ℝ) ^ 2 :=
    mul_nonneg (by linarith [inv_le_one_of_one_le₀ hq_ge]) (sq_nonneg _)
  have hqm : q ^ m = q * q ^ (m - 1) := by
    have hm' : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
    conv_lhs => rw [hm', pow_succ']
  have halg : (q ^ (m - 1) - 1) * (A.card : ℝ) ^ 2 + (q ^ m - q ^ (m - 1)) * (A.card : ℝ) -
      (q ^ m - 1) * (q⁻¹ * (A.card : ℝ) ^ 2) =
      (q - 1) * q ^ (m - 1) * (A.card : ℝ) - (1 - q⁻¹) * (A.card : ℝ) ^ 2 := by
    rw [hqm]; field_simp [hq_pos.ne']; ring
  linarith

/-- Non-isotropic orthogonal triple bound in $F^m$ ($1 \le m$):
$$\#\bigl\{(a, b, c) \in A^3 : (a - c) \cdot (b - c) = 0,\; (a - c) \cdot (a - c) \ne 0\bigr\}
\le |F|^{-1} |A|^3 + |F|^{(m - 1)/2} |A|^2.$$ -/
theorem nonisotropic_triples_le {m : ℕ} (hm : 1 ≤ m) (A : Finset (Fin m → F)) :
    (((A ×ˢ A ×ˢ A).filter (fun t ↦
        dotProd (t.1 - t.2.2) (t.2.1 - t.2.2) = 0 ∧
          dotProd (t.1 - t.2.2) (t.1 - t.2.2) ≠ 0)).card : ℝ) ≤
      (Fintype.card F : ℝ)⁻¹ * (A.card : ℝ) ^ 3 +
        (Fintype.card F : ℝ) ^ (((m - 1 : ℕ) : ℝ) / 2) * (A.card : ℝ) ^ 2 := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hqm1_pos : 0 < q - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr (Fintype.one_lt_card (α := F)))
  let T₃ := (A ×ˢ A ×ˢ A).filter (fun t ↦
    dotProd (t.1 - t.2.2) (t.2.1 - t.2.2) = 0 ∧ dotProd (t.1 - t.2.2) (t.1 - t.2.2) ≠ 0)
  let S := Finset.univ.filter (fun p : (Fin m → F) × F ↦ dotProd p.1 p.1 ≠ 0)
  let M : ((Fin m → F) × F) → Finset ((Fin m → F) × (Fin m → F)) := fun p ↦
    (A ×ˢ A).filter (fun q ↦ (∃ r : F, r ≠ 0 ∧ q.1 - q.2 = r • p.1) ∧ dotProd p.1 q.2 = p.2)
  let I : ((Fin m → F) × F) → Finset (Fin m → F) := fun p ↦ A.filter (fun b ↦ dotProd p.1 b = p.2)
  have hT3_mul : (Fintype.card F - 1) * T₃.card ≤ ∑ p ∈ S, (M p).card * (I p).card := by
    rw [show Fintype.card F - 1 = (Finset.univ.erase (0 : F)).card by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ],
      ← Finset.card_product, show ∑ p ∈ S, (M p).card * (I p).card =
        (S.sigma (fun p ↦ M p ×ˢ I p)).card by
      rw [Finset.card_sigma]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.card_product _ _).symm]
    let f : (F × ((Fin m → F) × (Fin m → F) × (Fin m → F))) →
        Σ _ : (Fin m → F) × F, ((Fin m → F) × (Fin m → F)) × (Fin m → F) :=
      fun x ↦ ⟨(x.1 • (x.2.1 - x.2.2.2), dotProd (x.1 • (x.2.1 - x.2.2.2)) x.2.2.2),
        ((x.2.1, x.2.2.2), x.2.2.1)⟩
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_erase, Finset.mem_univ,
        and_true, T₃, Finset.mem_filter] at hx
      rcases hx with ⟨hμ, ⟨ha, hb, hc⟩, horth, hnoniso⟩
      simp only [Finset.mem_coe, Finset.mem_sigma, S, M, I, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_product, f]
      refine ⟨?_, ⟨⟨⟨ha, hc⟩, ⟨x.1⁻¹, inv_ne_zero hμ, ?_⟩, trivial⟩, ⟨hb, ?_⟩⟩⟩
      · rw [dotProd_smul_left, dotProd_smul_right, ← mul_assoc]
        exact mul_ne_zero (mul_ne_zero hμ hμ) hnoniso
      · rw [smul_smul, inv_mul_cancel₀ hμ, one_smul]
      · rw [dotProd_smul_left, dotProd_smul_left]
        exact congrArg (x.1 * ·) (sub_eq_zero.mp (by rw [← dotProd_sub_right]; exact horth))
    · intro x₁ hx₁ x₂ hx₂ hf
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_erase, Finset.mem_univ,
        and_true, T₃, Finset.mem_filter] at hx₁ hx₂
      have hsnd := eq_of_heq (Sigma.ext_iff.mp hf).2
      have hfst := (Sigma.ext_iff.mp hf).1
      dsimp only [f] at hfst hsnd
      have habc : x₁.2 = x₂.2 := Prod.ext (congrArg (fun z ↦ z.1.1) hsnd)
        (Prod.ext (congrArg (fun z ↦ z.2) hsnd) (congrArg (fun z ↦ z.1.2) hsnd))
      have hn : x₁.1 • (x₁.2.1 - x₁.2.2.2) = x₂.1 • (x₁.2.1 - x₁.2.2.2) := by
        simpa [habc] using congrArg Prod.fst hfst
      have hdiff_ne : x₁.2.1 - x₁.2.2.2 ≠ 0 := fun h0 ↦ hx₁.2.2.2 (by rw [h0, dotProd_zero_left])
      have hμ : x₁.1 = x₂.1 := sub_eq_zero.mp <|
        (smul_eq_zero.mp (by rw [sub_smul, hn, sub_self])).resolve_right hdiff_ne
      exact Prod.ext hμ habc
  have hM_le : ∀ p ∈ S, (M p).card ≤ A.card := fun p hp ↦ by
    have hnn : dotProd p.1 p.1 ≠ 0 := (Finset.mem_filter.mp hp).2
    refine Finset.card_le_card_of_injOn Prod.fst
      (fun q hq ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1) fun q₁ hq₁ q₂ hq₂ hfst ↦ ?_
    simp only [Finset.mem_coe, M, Finset.mem_filter, Finset.mem_product] at hq₁ hq₂
    rcases hq₁ with ⟨_, ⟨r₁, _, hr₁⟩, hβ₁⟩; rcases hq₂ with ⟨_, ⟨r₂, _, hr₂⟩, hβ₂⟩
    have hr : r₁ = r₂ := mul_right_cancel₀ hnn <| by
      rw [← dotProd_smul_right, ← dotProd_smul_right, ← hr₁, ← hr₂, dotProd_sub_right,
        dotProd_sub_right, hfst, hβ₁, hβ₂]
    exact Prod.ext hfst (sub_right_inj.mp (show q₁.1 - q₁.2 = q₁.1 - q₂.2 by
      rw [hr₁, hr, ← hr₂, hfst]))
  have hM_sum : ∑ p ∈ S, (M p).card ≤ (Fintype.card F - 1) * A.card ^ 2 := by
    rw [← Finset.card_sigma, show (Fintype.card F - 1) * A.card ^ 2 =
        ((A ×ˢ A) ×ˢ (Finset.univ.erase (0 : F))).card by
      rw [Finset.card_product, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, sq, mul_comm]]
    let g : (((Fin m → F) × (Fin m → F)) × F) →
        Σ _ : (Fin m → F) × F, (Fin m → F) × (Fin m → F) :=
      fun x ↦ ⟨(x.2⁻¹ • (x.1.1 - x.1.2), dotProd (x.2⁻¹ • (x.1.1 - x.1.2)) x.1.2), x.1⟩
    refine le_trans ?_ (Finset.card_image_le (f := g))
    refine Finset.card_le_card fun z hz ↦ ?_
    simp only [Finset.mem_sigma, S, M, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    rcases hz with ⟨_, hqA, ⟨r, hr, hdiff⟩, hβ⟩
    refine Finset.mem_image.mpr ⟨(z.2, r), Finset.mem_product.mpr ⟨hqA,
      Finset.mem_erase.mpr ⟨hr, Finset.mem_univ _⟩⟩, ?_⟩
    have hn : r⁻¹ • (z.2.1 - z.2.2) = z.1.1 := by
      rw [hdiff, smul_smul, inv_mul_cancel₀ hr, one_smul]
    exact Sigma.ext (Prod.ext hn (by dsimp [g]; rw [hn, hβ])) HEq.rfl
  have hS_var : ∑ p ∈ S, (((I p).card : ℝ) - q⁻¹ * (A.card : ℝ)) ^ 2 ≤
      (q - 1) * q ^ (m - 1) * (A.card : ℝ) := by
    have hsub : S ⊆ (Finset.univ.erase (0 : Fin m → F)) ×ˢ (Finset.univ : Finset F) := fun p hp ↦
      Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨fun h0 ↦
        (Finset.mem_filter.mp hp).2 (by rw [h0, dotProd_zero_left]), Finset.mem_univ _⟩,
        Finset.mem_univ _⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _).trans
      (by rw [Finset.sum_product]; exact hyperplane_variance_le hm A)
  have hM_sum_R : ∑ p ∈ S, ((M p).card : ℝ) ≤ (q - 1) * (A.card : ℝ) ^ 2 := by
    have hc : ((∑ p ∈ S, (M p).card : ℕ) : ℝ) ≤ (((Fintype.card F - 1) * A.card ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hM_sum
    rw [Nat.cast_mul, Nat.cast_sub Fintype.card_pos] at hc; simpa [q] using hc
  have hM_sq_R : ∑ p ∈ S, ((M p).card : ℝ) ^ 2 ≤ (q - 1) * (A.card : ℝ) ^ 3 := by
    calc
      _ ≤ ∑ p ∈ S, (A.card : ℝ) * ((M p).card : ℝ) := Finset.sum_le_sum fun p hp ↦ by
          rw [sq]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hM_le p hp) (Nat.cast_nonneg _)
      _ = (A.card : ℝ) * ∑ p ∈ S, ((M p).card : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (A.card : ℝ) * ((q - 1) * (A.card : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hM_sum_R (Nat.cast_nonneg _)
      _ = (q - 1) * (A.card : ℝ) ^ 3 := by ring
  have hCS : ∑ p ∈ S, ((M p).card : ℝ) * (((I p).card : ℝ) - q⁻¹ * (A.card : ℝ)) ≤
      (q - 1) * q ^ (((m - 1 : ℕ) : ℝ) / 2) * (A.card : ℝ) ^ 2 := by
    have hq_sq : (q ^ (((m - 1 : ℕ) : ℝ) / 2)) ^ 2 = q ^ (m - 1) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hq_pos.le,
        show (((m - 1 : ℕ) : ℝ) / 2) * 2 = ((m - 1 : ℕ) : ℝ) by ring, Real.rpow_natCast]
    have hsq : (∑ p ∈ S, ((M p).card : ℝ) * (((I p).card : ℝ) - q⁻¹ * (A.card : ℝ))) ^ 2 ≤
        ((q - 1) * q ^ (((m - 1 : ℕ) : ℝ) / 2) * (A.card : ℝ) ^ 2) ^ 2 := by
      calc
        _ ≤ (∑ p ∈ S, ((M p).card : ℝ) ^ 2) *
              (∑ p ∈ S, (((I p).card : ℝ) - q⁻¹ * (A.card : ℝ)) ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq S _ _
        _ ≤ ((q - 1) * (A.card : ℝ) ^ 3) * ((q - 1) * q ^ (m - 1) * (A.card : ℝ)) :=
            mul_le_mul hM_sq_R hS_var (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
        _ = ((q - 1) * q ^ (((m - 1 : ℕ) : ℝ) / 2) * (A.card : ℝ) ^ 2) ^ 2 := by
            rw [mul_pow, mul_pow, hq_sq]; ring
    nlinarith [show 0 ≤ (q - 1) * q ^ (((m - 1 : ℕ) : ℝ) / 2) * (A.card : ℝ) ^ 2 by positivity]
  have hT3_R : (q - 1) * (T₃.card : ℝ) ≤
      (q - 1) * (q⁻¹ * (A.card : ℝ) ^ 3 + q ^ (((m - 1 : ℕ) : ℝ) / 2) * (A.card : ℝ) ^ 2) := by
    have hcast : (q - 1) * (T₃.card : ℝ) ≤ ∑ p ∈ S, ((M p).card : ℝ) * ((I p).card : ℝ) := by
      have h := (Nat.cast_le (α := ℝ)).mpr hT3_mul
      rw [Nat.cast_mul, Nat.cast_sub Fintype.card_pos] at h; simpa [q] using h
    have hdecomp : ∑ p ∈ S, ((M p).card : ℝ) * ((I p).card : ℝ) =
        (q⁻¹ * (A.card : ℝ)) * (∑ p ∈ S, ((M p).card : ℝ)) +
          ∑ p ∈ S, ((M p).card : ℝ) * (((I p).card : ℝ) - q⁻¹ * (A.card : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hmain : (q⁻¹ * (A.card : ℝ)) * (∑ p ∈ S, ((M p).card : ℝ)) ≤
        (q - 1) * (q⁻¹ * (A.card : ℝ) ^ 3) := by
      calc
        _ ≤ (q⁻¹ * (A.card : ℝ)) * ((q - 1) * (A.card : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hM_sum_R (by positivity)
        _ = _ := by ring
    linarith
  exact le_of_mul_le_mul_left hT3_R hqm1_pos

/-! ### 3. Isotropic Cone Fourier Bound and Zero-Distance Pairs (`1 ≤ m`) -/

private lemma isotropic_cone_odd_fourier_eval {m : ℕ} (hm_odd : Odd m) (hF : ringChar F ≠ 2)
    {e : AddChar F ℂ} (he : e.IsPrimitive) :
    let C₀ := Finset.univ.filter (fun w : Fin m → F ↦ dotProd w w = 0)
    (C₀.card : ℂ) = (Fintype.card F : ℂ) ^ (m - 1) ∧
      ∀ ξ : Fin m → F, ξ ≠ 0 →
        ‖∑ w ∈ C₀, e (-(dotProd w ξ))‖ ≤ (Fintype.card F : ℝ) ^ (((m - 1 : ℕ) : ℝ) / 2) := by
  intro C₀
  have hm : 1 ≤ m := hm_odd.pos
  set q : ℝ := (Fintype.card F : ℝ)
  set qC : ℂ := (Fintype.card F : ℂ)
  have hqC : qC ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨k, hk_eq⟩ := hm_odd
  have hchim : ∀ t : F, t ≠ 0 →
      quadGaussSum e t ^ m = (quadraticChar F t : ℂ) * quadGaussSum e 1 ^ m := fun t ht ↦ by
    rw [quadGaussSum_eq_quadraticChar_mul hF he ht, mul_pow]
    have hsq : ((quadraticChar F t : ℂ)) ^ 2 = 1 := by exact_mod_cast quadraticChar_sq_one ht
    rw [hk_eq, pow_add, pow_mul, hsq, one_pow, one_mul, pow_one, mul_comm]
  have hsum_chi : ∑ t : F, (quadraticChar F t : ℂ) = 0 := by
    exact_mod_cast quadraticChar_sum_zero hF
  have hfour_id : ∀ ξ : Fin m → F,
      qC * ∑ w ∈ C₀, e (-(dotProd w ξ)) =
        ∑ t : F, ∑ w : Fin m → F, e (dotProd (-ξ) w + t * dotProd w w) := fun ξ ↦ by
    rw [Finset.sum_comm]
    have h1 : ∀ w : Fin m → F, ∑ t : F, e (dotProd (-ξ) w + t * dotProd w w) =
        if dotProd w w = 0 then qC * e (-(dotProd w ξ)) else 0 := fun w ↦ by
      have harg : ∀ t : F,
          e (dotProd (-ξ) w + t * dotProd w w) = e (-(dotProd w ξ)) * e (t * dotProd w w) :=
        fun t ↦ by rw [e.map_add_eq_mul, dotProd_neg_left, dotProd_comm ξ w]
      simp_rw [harg, ← Finset.mul_sum, AddChar.sum_mulShift (dotProd w w) he, Nat.cast_ite,
        Nat.cast_zero]
      split_ifs <;> ring
    simp_rw [h1, Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.mul_sum]; rfl
  have hsum_quad : ∀ (u : Fin m → F) (t : F), t ≠ 0 →
      ∑ w : Fin m → F, e (dotProd u w + t * dotProd w w) =
        quadGaussSum e t ^ m * e (-(dotProd u u) / (4 * t)) := fun u t ht ↦ by
    have hK := paraboloidKernel_of_snd_ne_zero hF e u ht
    rw [paraboloidKernel_of_ne_zero e (fun h ↦ ht (congrArg Prod.snd h)),
      paraboloidExt_eq_sum_univ] at hK
    apply mul_left_cancel₀ (zpow_ne_zero (-((m : ℕ) : ℤ)) hqC)
    rw [← mul_assoc, ← hK]
    exact congrArg _ <| Finset.sum_congr rfl fun w _ ↦ by
      rw [Pi.one_apply, one_mul, paraboloidLift_def, dotProdExt_mk]
  constructor
  · have h0 := hfour_id 0
    simp only [dotProd_zero_right, neg_zero, AddChar.map_zero_eq_one, Finset.sum_const,
      nsmul_eq_mul, mul_one, dotProd_zero_left, zero_add] at h0
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))] at h0
    have ht0 : ∑ w : Fin m → F, e (0 * dotProd w w) = qC ^ m := by simp [qC]
    have htne : ∑ t ∈ Finset.univ.erase (0 : F), ∑ w : Fin m → F, e (t * dotProd w w) = 0 := by
      have hterm : ∀ t ∈ Finset.univ.erase (0 : F),
          ∑ w : Fin m → F, e (t * dotProd w w) =
            (quadraticChar F t : ℂ) * quadGaussSum e 1 ^ m := fun t ht ↦ by
        have ht' := (Finset.mem_erase.mp ht).1
        simpa [hchim t ht'] using hsum_quad 0 t ht'
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul,
        show ∑ t ∈ Finset.univ.erase (0 : F), (quadraticChar F t : ℂ) = 0 by
          rw [← hsum_chi, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]; simp, zero_mul]
    apply mul_left_cancel₀ hqC
    rw [h0, ht0, htne, add_zero, ← pow_succ', Nat.sub_add_cancel hm]
  · intro ξ hξ
    have hxi := hfour_id ξ
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))] at hxi
    have ht0 : ∑ w : Fin m → F, e (dotProd (-ξ) w + 0 * dotProd w w) = 0 := by
      simp_rw [zero_mul, add_zero, dotProd_comm (-ξ), sum_addChar_dotProd_eq_ite he (-ξ)]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (neg_ne_zero.mpr hξ)
    rw [ht0, zero_add] at hxi
    let c : F := -(dotProd ξ ξ) / 4
    have hterm : ∀ t ∈ Finset.univ.erase (0 : F),
        ∑ w : Fin m → F, e (dotProd (-ξ) w + t * dotProd w w) =
          quadGaussSum e 1 ^ m * ((quadraticChar F t : ℂ) * e (c * t⁻¹)) := fun t ht ↦ by
      have ht' := (Finset.mem_erase.mp ht).1
      rw [hsum_quad (-ξ) t ht', hchim t ht',
        show -(dotProd (-ξ) (-ξ)) / (4 * t) = c * t⁻¹ by
          simp only [c, dotProd_neg_left, dotProd_neg_right, neg_neg, div_eq_mul_inv, mul_inv,
            mul_assoc]]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at hxi
    have hinv_sum : ∑ t ∈ Finset.univ.erase (0 : F), (quadraticChar F t : ℂ) * e (c * t⁻¹) =
        ∑ u : F, (quadraticChar F u : ℂ) * e (c * u) := by
      have hbij : ∑ t ∈ Finset.univ.erase (0 : F), (quadraticChar F t : ℂ) * e (c * t⁻¹) =
          ∑ u ∈ Finset.univ.erase (0 : F), (quadraticChar F u : ℂ) * e (c * u) := by
        refine Finset.sum_bij (fun t _ ↦ t⁻¹)
          (fun t ht ↦ Finset.mem_erase.mpr
            ⟨inv_ne_zero (Finset.mem_erase.mp ht).1, Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ inv_injective h)
          (fun u hu ↦ ⟨u⁻¹, Finset.mem_erase.mpr
            ⟨inv_ne_zero (Finset.mem_erase.mp hu).1, Finset.mem_univ _⟩, inv_inv u⟩)
          fun t ht ↦ ?_
        have ht' := (Finset.mem_erase.mp ht).1
        have hmul : quadraticChar F t * quadraticChar F t⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ ht', map_one]
        have hchi_inv : quadraticChar F t⁻¹ = quadraticChar F t := by
          rcases quadraticChar_dichotomy ht' with h1 | h1
          · rw [h1, one_mul] at hmul; rw [hmul, h1]
          · rw [h1, neg_one_mul] at hmul; linarith
        rw [hchi_inv]
      rw [hbij, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]; simp
    rw [hinv_sum] at hxi
    have hinner : ‖∑ u : F, (quadraticChar F u : ℂ) * e (c * u)‖ ≤ Real.sqrt q := by
      by_cases hc : c = 0
      · rw [hc]; simp only [zero_mul, AddChar.map_zero_eq_one, mul_one, hsum_chi, norm_zero]
        exact Real.sqrt_nonneg _
      · have heq : ∑ u : F, (quadraticChar F u : ℂ) * e (c * u) = quadGaussSum e c := by
          rw [quadGaussSum_eq_gaussSum hF he hc, gaussSum]
          exact Finset.sum_congr rfl fun u _ ↦ by
            rw [MulChar.ringHomComp_apply, eq_intCast, AddChar.mulShift_apply, mul_comm]
        rw [heq, norm_quadGaussSum_eq_sqrt_card hF he hc]
    have hmul : q * ‖∑ w ∈ C₀, e (-(dotProd w ξ))‖ ≤ q * q ^ (((m - 1 : ℕ) : ℝ) / 2) := by
      have hnorm := congrArg norm hxi
      rw [norm_mul, Complex.norm_natCast, norm_mul, norm_pow,
        norm_quadGaussSum_eq_sqrt_card hF he one_ne_zero] at hnorm
      rw [hnorm]
      have hpow_eq : Real.sqrt q ^ m * Real.sqrt q = q * q ^ (((m - 1 : ℕ) : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le,
          ← Real.rpow_add hq_pos, ← Real.rpow_one_add' hq_pos.le (by positivity)]
        congr 1; rw [Nat.cast_sub hm, Nat.cast_one]; ring
      calc Real.sqrt q ^ m * ‖∑ u : F, (quadraticChar F u : ℂ) * e (c * u)‖
          ≤ Real.sqrt q ^ m * Real.sqrt q :=
            mul_le_mul_of_nonneg_left hinner (pow_nonneg (Real.sqrt_nonneg _) m)
        _ = q * q ^ (((m - 1 : ℕ) : ℝ) / 2) := hpow_eq
    exact le_of_mul_le_mul_left hmul hq_pos

private lemma isotropic_cone_elliptic_fourier_re_le {m : ℕ} (hm_mod : m % 4 = 2)
    (hF : ringChar F ≠ 2) (hns : ¬ IsSquare (-1 : F)) {e : AddChar F ℂ} (he : e.IsPrimitive) :
    let C₀ := Finset.univ.filter (fun w : Fin m → F ↦ dotProd w w = 0)
    (∑ w ∈ C₀, e (-(dotProd w 0))).re ≤ (Fintype.card F : ℝ) ^ (m - 1) ∧
      ∀ ξ : Fin m → F, ξ ≠ 0 →
        (∑ w ∈ C₀, e (-(dotProd w ξ))).re ≤ (Fintype.card F : ℝ) ^ (((m - 1 : ℕ) : ℝ) / 2) := by
  intro C₀
  have hm : 2 ≤ m := by omega
  have hm_even : Even m := Nat.even_iff.mpr (by omega)
  have hm2_odd : Odd (m / 2) := Nat.odd_iff.mpr (by omega)
  set q : ℝ := (Fintype.card F : ℝ)
  set qC : ℂ := (Fintype.card F : ℂ)
  have hqC : qC ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hq_ge1 : 1 ≤ q := Nat.one_le_cast.mpr Fintype.card_pos
  have hchi_neg1 : quadraticChar F (-1) = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr hns
  have hGm : ∀ t : F, t ≠ 0 → quadGaussSum e t ^ m = -(qC ^ (m / 2)) := fun t ht ↦ by
    have h2 : quadGaussSum e t ^ 2 = -qC := by
      rw [quadGaussSum_sq hF he ht, hchi_neg1]; simp [qC]
    conv_lhs => rw [show m = 2 * (m / 2) by omega]
    rw [pow_mul, h2, hm2_odd.neg_pow]
  have hfour_id : ∀ ξ : Fin m → F,
      qC * ∑ w ∈ C₀, e (-(dotProd w ξ)) =
        ∑ t : F, ∑ w : Fin m → F, e (dotProd (-ξ) w + t * dotProd w w) := fun ξ ↦ by
    rw [Finset.sum_comm]
    have h1 : ∀ w : Fin m → F, ∑ t : F, e (dotProd (-ξ) w + t * dotProd w w) =
        if dotProd w w = 0 then qC * e (-(dotProd w ξ)) else 0 := fun w ↦ by
      have harg : ∀ t : F,
          e (dotProd (-ξ) w + t * dotProd w w) = e (-(dotProd w ξ)) * e (t * dotProd w w) :=
        fun t ↦ by rw [e.map_add_eq_mul, dotProd_neg_left, dotProd_comm ξ w]
      simp_rw [harg, ← Finset.mul_sum, AddChar.sum_mulShift (dotProd w w) he, Nat.cast_ite,
        Nat.cast_zero]
      split_ifs <;> ring
    simp_rw [h1, Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.mul_sum]; rfl
  have hsum_quad : ∀ (u : Fin m → F) (t : F), t ≠ 0 →
      ∑ w : Fin m → F, e (dotProd u w + t * dotProd w w) =
        quadGaussSum e t ^ m * e (-(dotProd u u) / (4 * t)) := fun u t ht ↦ by
    have hK := paraboloidKernel_of_snd_ne_zero hF e u ht
    rw [paraboloidKernel_of_ne_zero e (fun h ↦ ht (congrArg Prod.snd h)),
      paraboloidExt_eq_sum_univ] at hK
    apply mul_left_cancel₀ (zpow_ne_zero (-((m : ℕ) : ℤ)) hqC)
    rw [← mul_assoc, ← hK]
    exact congrArg _ <| Finset.sum_congr rfl fun w _ ↦ by
      rw [Pi.one_apply, one_mul, paraboloidLift_def, dotProdExt_mk]
  constructor
  · have h0 := hfour_id 0
    simp only [dotProd_zero_right, neg_zero, AddChar.map_zero_eq_one, Finset.sum_const,
      nsmul_eq_mul, mul_one, dotProd_zero_left, zero_add] at h0
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))] at h0
    have ht0 : ∑ w : Fin m → F, e (0 * dotProd w w) = qC ^ m := by simp [qC]
    have htne : ∑ t ∈ Finset.univ.erase (0 : F), ∑ w : Fin m → F, e (t * dotProd w w) =
        -((qC - 1) * qC ^ (m / 2)) := by
      have hterm : ∀ t ∈ Finset.univ.erase (0 : F),
          ∑ w : Fin m → F, e (t * dotProd w w) = -(qC ^ (m / 2)) := fun t ht ↦ by
        have ht' := (Finset.mem_erase.mp ht).1
        simpa [hGm t ht'] using hsum_quad 0 t ht'
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, nsmul_eq_mul,
        Nat.cast_sub Fintype.card_pos, Nat.cast_one]
      dsimp only [qC]; ring
    rw [ht0, htne] at h0
    have hre0 := congrArg Complex.re h0
    have hlhs_re : (qC * (C₀.card : ℂ)).re = q * (C₀.card : ℝ) := by
      dsimp only [q, qC]; norm_cast
    have hrhs_re : (qC ^ m + -((qC - 1) * qC ^ (m / 2))).re =
        q ^ m - (q - 1) * q ^ (m / 2) := by
      dsimp only [q, qC]; norm_cast
    have hC0_re : (∑ w ∈ C₀, e (-(dotProd w 0))).re = (C₀.card : ℝ) := by
      simp
    rw [hC0_re]
    have hle : q * (C₀.card : ℝ) ≤ q * q ^ (m - 1) := by
      rw [← hlhs_re, hre0, hrhs_re, ← pow_succ' q (m - 1), Nat.sub_add_cancel (by omega : 1 ≤ m)]
      have hnn : 0 ≤ (q - 1) * q ^ (m / 2) := mul_nonneg (by linarith) (pow_nonneg hq_pos.le _)
      linarith
    exact le_of_mul_le_mul_left hle hq_pos
  · intro ξ hξ
    have hxi := hfour_id ξ
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))] at hxi
    have ht0 : ∑ w : Fin m → F, e (dotProd (-ξ) w + 0 * dotProd w w) = 0 := by
      simp_rw [zero_mul, add_zero, dotProd_comm (-ξ), sum_addChar_dotProd_eq_ite he (-ξ)]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (neg_ne_zero.mpr hξ)
    rw [ht0, zero_add] at hxi
    let c : F := -(dotProd ξ ξ) / 4
    have hterm : ∀ t ∈ Finset.univ.erase (0 : F),
        ∑ w : Fin m → F, e (dotProd (-ξ) w + t * dotProd w w) =
          -(qC ^ (m / 2)) * e (c * t⁻¹) := fun t ht ↦ by
      have ht' := (Finset.mem_erase.mp ht).1
      rw [hsum_quad (-ξ) t ht', hGm t ht',
        show -(dotProd (-ξ) (-ξ)) / (4 * t) = c * t⁻¹ by
          simp only [c, dotProd_neg_left, dotProd_neg_right, neg_neg, div_eq_mul_inv, mul_inv,
            mul_assoc]]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at hxi
    have hinv_sum : ∑ t ∈ Finset.univ.erase (0 : F), e (c * t⁻¹) =
        ∑ u ∈ Finset.univ.erase (0 : F), e (u * c) := by
      refine Finset.sum_bij (fun t _ ↦ t⁻¹)
        (fun t ht ↦ Finset.mem_erase.mpr
          ⟨inv_ne_zero (Finset.mem_erase.mp ht).1, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ inv_injective h)
        (fun u hu ↦ ⟨u⁻¹, Finset.mem_erase.mpr
          ⟨inv_ne_zero (Finset.mem_erase.mp hu).1, Finset.mem_univ _⟩, inv_inv u⟩)
        fun t _ ↦ by rw [mul_comm]
    rw [hinv_sum] at hxi
    by_cases hc : c = 0
    · have hsum_c0 : ∑ u ∈ Finset.univ.erase (0 : F), e (u * c) = qC - 1 := by
        rw [hc]
        simp [Finset.card_erase_of_mem (Finset.mem_univ (0 : F)),
          Nat.cast_sub Fintype.card_pos, qC]
      rw [hsum_c0] at hxi
      have hre := congrArg Complex.re hxi
      have hlhs_re : (qC * ∑ w ∈ C₀, e (-(dotProd w ξ))).re =
          q * (∑ w ∈ C₀, e (-(dotProd w ξ))).re := by
        dsimp only [q, qC]; rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]
      have hrhs_re : (-(qC ^ (m / 2)) * (qC - 1)).re = -((q ^ (m / 2)) * (q - 1)) := by
        have hcast : -(qC ^ (m / 2)) * (qC - 1) =
            ((-((q ^ (m / 2)) * (q - 1)) : ℝ) : ℂ) := by
          dsimp only [q, qC]; push_cast; ring
        rw [hcast, Complex.ofReal_re]
      rw [hlhs_re, hrhs_re] at hre
      have hnonpos : q * (∑ w ∈ C₀, e (-(dotProd w ξ))).re ≤ 0 := by
        rw [hre]; nlinarith [pow_nonneg hq_pos.le (m / 2)]
      have hre_nonpos : (∑ w ∈ C₀, e (-(dotProd w ξ))).re ≤ 0 := by
        by_contra! h; nlinarith
      exact hre_nonpos.trans (Real.rpow_nonneg hq_pos.le _)
    · have hsum_cnz : ∑ u ∈ Finset.univ.erase (0 : F), e (u * c) = -1 :=
        AddChar.sum_mulShift_erase_zero_of_ne_zero he hc
      rw [hsum_cnz, mul_neg_one, neg_neg] at hxi
      have hre := congrArg Complex.re hxi
      have hlhs_re : (qC * ∑ w ∈ C₀, e (-(dotProd w ξ))).re =
          q * (∑ w ∈ C₀, e (-(dotProd w ξ))).re := by
        dsimp only [q, qC]; rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]
      have hrhs_re : (qC ^ (m / 2)).re = q ^ (m / 2) := by
        dsimp only [q, qC]
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [hlhs_re, hrhs_re] at hre
      have hpow_le : q ^ (m / 2) ≤ q * q ^ (((m - 1 : ℕ) : ℝ) / 2) := by
        rw [← Real.rpow_natCast q (m / 2), ← Real.rpow_one_add' hq_pos.le (by positivity)]
        refine Real.rpow_le_rpow_of_exponent_le hq_ge1 ?_
        have h1 : (m / 2 : ℕ) * 2 = m := by omega
        have h1r : ((m / 2 : ℕ) : ℝ) = (m : ℝ) / 2 := by
          have : (((m / 2 : ℕ) : ℝ) * 2) = (m : ℝ) := by exact_mod_cast h1
          linarith
        rw [h1r, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; linarith
      exact le_of_mul_le_mul_left (hre.symm ▸ hpow_le) hq_pos

/-- Isotropic zero-distance pair bound in $F^m$: for $m \ge 1$ such that either $m$ is odd or
$m \equiv 2 \pmod{4}$ and $-1$ is not a square in $F$,
$$\#\bigl\{(a, b) \in A \times A : (a - b) \cdot (a - b) = 0\bigr\}
\le |F|^{-1} |A|^2 + |F|^{(m - 1)/2} |A|.$$ -/
theorem isotropic_pairs_le {m : ℕ} (hm : 1 ≤ m) (hF : ringChar F ≠ 2)
    (hcond : Odd m ∨ (m % 4 = 2 ∧ ¬ IsSquare (-1 : F))) (A : Finset (Fin m → F)) :
    (((A ×ˢ A).filter (fun p ↦ dotProd (p.1 - p.2) (p.1 - p.2) = 0)).card : ℝ) ≤
      (Fintype.card F : ℝ)⁻¹ * (A.card : ℝ) ^ 2 +
        (Fintype.card F : ℝ) ^ (((m - 1 : ℕ) : ℝ) / 2) * (A.card : ℝ) := by
  obtain ⟨e, he⟩ := exists_primitive_addChar_complex' F
  set q : ℝ := (Fintype.card F : ℝ)
  set qC : ℂ := (Fintype.card F : ℂ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  let C₀ := Finset.univ.filter (fun w : Fin m → F ↦ dotProd w w = 0)
  let hatA : (Fin m → F) → ℂ := fun ξ ↦ ∑ a ∈ A, e (-(dotProd a ξ))
  let hatC : (Fin m → F) → ℂ := fun ξ ↦ ∑ w ∈ C₀, e (-(dotProd w ξ))
  have hC0_re : (hatC 0).re ≤ q ^ (m - 1) ∧
      ∀ ξ : Fin m → F, ξ ≠ 0 → (hatC ξ).re ≤ q ^ (((m - 1 : ℕ) : ℝ) / 2) := by
    rcases hcond with hm_odd | ⟨hm_mod, hns⟩
    · obtain ⟨hcard, hhat⟩ := isotropic_cone_odd_fourier_eval hm_odd hF he
      refine ⟨?_, fun ξ hξ ↦ (Complex.re_le_norm _).trans (hhat ξ hξ)⟩
      have h0 : hatC 0 = qC ^ (m - 1) := by simpa [hatC, qC] using hcard
      rw [h0]
      have hre : (qC ^ (m - 1)).re = q ^ (m - 1) := by dsimp only [q, qC]; norm_cast
      exact hre.le
    · exact isotropic_cone_elliptic_fourier_re_le hm_mod hF hns he
  have hplanch : ∑ ξ : Fin m → F, ‖hatA ξ‖ ^ 2 = q ^ m * (A.card : ℝ) := by
    have hC : ∑ ξ : Fin m → F, hatA ξ * star (hatA ξ) = qC ^ m * (A.card : ℂ) := by
      have hexp : ∀ ξ : Fin m → F,
          hatA ξ * star (hatA ξ) = ∑ a ∈ A, ∑ c ∈ A, e (dotProd ξ (c - a)) := fun ξ ↦ by
        simp only [hatA, star_sum, star_addChar_eq_neg, neg_neg]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [dotProd_sub_right, sub_eq_add_neg, dotProd_comm ξ c, dotProd_comm ξ a, e.map_add_eq_mul,
          mul_comm]
      simp_rw [hexp]; rw [Finset.sum_comm]
      have hswap : ∀ a ∈ A, ∑ ξ : Fin m → F, ∑ c ∈ A, e (dotProd ξ (c - a)) = qC ^ m :=
        fun a ha ↦ by
          rw [Finset.sum_comm]
          have h1 : ∀ c ∈ A, ∑ ξ : Fin m → F, e (dotProd ξ (c - a)) =
              if c = a then qC ^ m else 0 := fun c _ ↦ by
            rw [sum_addChar_dotProd_eq_ite he (c - a)]
            by_cases hca : c = a <;> simp [qC, hca, sub_eq_zero]
          rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd ha h]
      rw [Finset.sum_congr rfl hswap, Finset.sum_const, nsmul_eq_mul, mul_comm]
    simp_rw [← ofReal_norm_sq''] at hC; dsimp only [q, qC] at hC ⊢; exact_mod_cast hC
  have hcount : qC ^ m *
      (((A ×ˢ A).filter (fun p ↦ dotProd (p.1 - p.2) (p.1 - p.2) = 0)).card : ℂ) =
      ∑ ξ : Fin m → F, hatC ξ * ((‖hatA ξ‖ ^ 2 : ℝ) : ℂ) := by
    have hterm : ∀ ξ : Fin m → F, hatC ξ * ((‖hatA ξ‖ ^ 2 : ℝ) : ℂ) =
        ∑ w ∈ C₀, ∑ p ∈ A ×ˢ A, e (dotProd ξ ((p.2 - p.1) - w)) := fun ξ ↦ by
      rw [ofReal_norm_sq'']
      simp only [hatC, hatA, star_sum, star_addChar_eq_neg, neg_neg]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Finset.sum_product, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [show dotProd ξ ((c - a) - w) = -(dotProd w ξ) + (-(dotProd a ξ) + dotProd c ξ) by
        rw [dotProd_sub_right, dotProd_sub_right, dotProd_comm ξ c, dotProd_comm ξ a,
          dotProd_comm ξ w]; ring, e.map_add_eq_mul, e.map_add_eq_mul]
    simp_rw [hterm]; rw [Finset.sum_comm]
    have h1 : ∀ w ∈ C₀, ∑ ξ : Fin m → F, ∑ p ∈ A ×ˢ A, e (dotProd ξ ((p.2 - p.1) - w)) =
        ∑ p ∈ A ×ˢ A, if p.2 - p.1 = w then qC ^ m else 0 := fun w _ ↦ by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [sum_addChar_dotProd_eq_ite he ((p.2 - p.1) - w)]
      by_cases hpw : p.2 - p.1 = w <;> simp [qC, hpw, sub_eq_zero]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ p ∈ A ×ˢ A, ∑ w ∈ C₀, (if p.2 - p.1 = w then qC ^ m else 0) =
        if dotProd (p.1 - p.2) (p.1 - p.2) = 0 then qC ^ m else 0 := fun p _ ↦ by
      rw [Finset.sum_ite_eq]
      have hmem : p.2 - p.1 ∈ C₀ ↔ dotProd (p.1 - p.2) (p.1 - p.2) = 0 := by
        simp only [C₀, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [show p.2 - p.1 = -(p.1 - p.2) by abel, dotProd_neg_left, dotProd_neg_right, neg_neg]
      simp [hmem]
    rw [Finset.sum_congr rfl h2, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero,
      add_zero, nsmul_eq_mul, mul_comm]
  have hre := congrArg Complex.re hcount
  have hlhs_re : (qC ^ m *
      (((A ×ˢ A).filter (fun p ↦ dotProd (p.1 - p.2) (p.1 - p.2) = 0)).card : ℂ)).re =
      q ^ m * (((A ×ˢ A).filter (fun p ↦ dotProd (p.1 - p.2) (p.1 - p.2) = 0)).card : ℝ) := by
    dsimp only [q, qC]; norm_cast
  rw [hlhs_re, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin m → F)), Complex.add_re] at hre
  have h0 : (hatC 0 * ((‖hatA 0‖ ^ 2 : ℝ) : ℂ)).re ≤ q ^ (m - 1) * (A.card : ℝ) ^ 2 := by
    have hA0 : ‖hatA 0‖ = (A.card : ℝ) := by simp [hatA]
    rw [Complex.re_mul_ofReal, hA0]
    exact mul_le_mul_of_nonneg_right hC0_re.1 (sq_nonneg _)
  have hnz : (∑ ξ ∈ Finset.univ.erase (0 : Fin m → F), hatC ξ * ((‖hatA ξ‖ ^ 2 : ℝ) : ℂ)).re ≤
      q ^ (((m - 1 : ℕ) : ℝ) / 2) * (q ^ m * (A.card : ℝ)) := by
    rw [Complex.re_sum]
    calc
      ∑ ξ ∈ Finset.univ.erase (0 : Fin m → F), (hatC ξ * ((‖hatA ξ‖ ^ 2 : ℝ) : ℂ)).re
        = ∑ ξ ∈ Finset.univ.erase (0 : Fin m → F), (hatC ξ).re * ‖hatA ξ‖ ^ 2 := by
          refine Finset.sum_congr rfl fun ξ _ ↦ ?_; rw [Complex.re_mul_ofReal]
      _ ≤ ∑ ξ ∈ Finset.univ.erase (0 : Fin m → F), q ^ (((m - 1 : ℕ) : ℝ) / 2) * ‖hatA ξ‖ ^ 2 :=
          Finset.sum_le_sum fun ξ hξ ↦ mul_le_mul_of_nonneg_right
            (hC0_re.2 ξ (Finset.mem_erase.mp hξ).1) (sq_nonneg _)
      _ ≤ q ^ (((m - 1 : ℕ) : ℝ) / 2) * ∑ ξ : Fin m → F, ‖hatA ξ‖ ^ 2 := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              fun _ _ _ ↦ sq_nonneg _) (Real.rpow_nonneg hq_pos.le _)
      _ = q ^ (((m - 1 : ℕ) : ℝ) / 2) * (q ^ m * (A.card : ℝ)) := by rw [hplanch]
  have hmul : q ^ m * (((A ×ˢ A).filter (fun p ↦ dotProd (p.1 - p.2) (p.1 - p.2) = 0)).card : ℝ) ≤
      q ^ m * (q⁻¹ * (A.card : ℝ) ^ 2 + q ^ (((m - 1 : ℕ) : ℝ) / 2) * (A.card : ℝ)) := by
    have hqm : q ^ m * q⁻¹ = q ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
      field_simp [hq_pos.ne']
    linarith [show q ^ m * (q⁻¹ * (A.card : ℝ) ^ 2 + q ^ (((m - 1 : ℕ) : ℝ) / 2) * (A.card : ℝ)) =
      q ^ (m - 1) * (A.card : ℝ) ^ 2 + q ^ (((m - 1 : ℕ) : ℝ) / 2) * (q ^ m * (A.card : ℝ)) by
      rw [mul_add, ← mul_assoc, hqm]; ring]
  exact le_of_mul_le_mul_left hmul (pow_pos hq_pos m)

/-! ### 4. Unified Paraboloid Additive Energy Theorem -/

/-- Unified additive energy bound on the $(m + 1)$-dimensional paraboloid
$P_{m + 1} \subset F^m \times F$ over a finite field $F$ of odd characteristic: whenever $m \ge 1$
satisfies either $m$ odd or $m \equiv 2 \pmod{4}$ with $-1$ non-square in $F$, every subset
$E \subseteq P_{m + 1}$ satisfies
$$E[E, E] \le 2\,\bigl(|F|^{-1} |E|^3 + |F|^{(m - 1)/2} |E|^2\bigr).$$ -/
theorem addEnergy_paraboloid_le {m : ℕ} (hm : 1 ≤ m) (hF : ringChar F ≠ 2)
    (hcond : Odd m ∨ (m % 4 = 2 ∧ ¬ IsSquare (-1 : F))) {E : Finset ((Fin m → F) × F)}
    (hE : E ⊆ paraboloid F m) :
    (Finset.addEnergy E E : ℝ) ≤
      2 * ((Fintype.card F : ℝ)⁻¹ * (E.card : ℝ) ^ 3 +
        (Fintype.card F : ℝ) ^ (((m - 1 : ℕ) : ℝ) / 2) * (E.card : ℝ) ^ 2) := by
  let A : Finset (Fin m → F) := E.image Prod.fst
  have hlift : ∀ x ∈ E, ∀ y ∈ E, x.1 = y.1 → x = y := fun x hx y hy hxy ↦
    Prod.ext hxy ((mem_paraboloid_iff.mp (hE hx)).trans
      (by rw [hxy, ← mem_paraboloid_iff.mp (hE hy)]))
  have hA_card : A.card = E.card :=
    Finset.card_image_of_injOn fun x hx y hy hxy ↦ hlift x hx y hy hxy
  let T := (A ×ˢ A ×ˢ A).filter (fun t ↦ dotProd (t.1 - t.2.2) (t.2.1 - t.2.2) = 0)
  have hE_le_T : Finset.addEnergy E E ≤ T.card := by
    rw [Finset.addEnergy_eq_card_filter]
    refine Finset.card_le_card_of_injOn (fun q ↦ (q.1.1.1, q.1.2.1, q.2.1.1)) ?_ ?_
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hq
      rcases hq with ⟨⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩, heq⟩
      have hd1 : q.2.2.1 = q.1.1.1 + q.1.2.1 - q.2.1.1 :=
        eq_sub_of_add_eq' (congrArg Prod.fst heq).symm
      have hsnd : q.1.1.2 + q.1.2.2 = q.2.1.2 + q.2.2.2 := congrArg Prod.snd heq
      rw [mem_paraboloid_iff.mp (hE ha), mem_paraboloid_iff.mp (hE hb),
        mem_paraboloid_iff.mp (hE hc), mem_paraboloid_iff.mp (hE hd), hd1] at hsnd
      have horth2 : -(2 : F) * dotProd (q.1.1.1 - q.2.1.1) (q.1.2.1 - q.2.1.1) = 0 := by
        have hcalc : dotProd q.1.1.1 q.1.1.1 + dotProd q.1.2.1 q.1.2.1 -
            (dotProd q.2.1.1 q.2.1.1 +
              dotProd (q.1.1.1 + q.1.2.1 - q.2.1.1) (q.1.1.1 + q.1.2.1 - q.2.1.1)) =
            -(2 : F) * dotProd (q.1.1.1 - q.2.1.1) (q.1.2.1 - q.2.1.1) := by
          simp only [dotProd_add_left, dotProd_add_right, dotProd_sub_left, dotProd_sub_right]
          rw [dotProd_comm q.1.2.1 q.1.1.1, dotProd_comm q.2.1.1 q.1.1.1,
            dotProd_comm q.2.1.1 q.1.2.1]; ring
        rw [← hcalc, hsnd, sub_self]
      have horth : dotProd (q.1.1.1 - q.2.1.1) (q.1.2.1 - q.2.1.1) = 0 :=
        (mul_eq_zero.mp horth2).resolve_left (neg_ne_zero.mpr (Ring.two_ne_zero hF))
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ha,
        Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hb, Finset.mem_image_of_mem _ hc⟩⟩, horth⟩
    · intro q₁ hq₁ q₂ hq₂ hmap
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hq₁ hq₂
      have ha : q₁.1.1 = q₂.1.1 := hlift _ hq₁.1.1.1 _ hq₂.1.1.1 (congrArg (fun z ↦ z.1) hmap)
      have hb : q₁.1.2 = q₂.1.2 := hlift _ hq₁.1.1.2 _ hq₂.1.1.2 (congrArg (fun z ↦ z.2.1) hmap)
      have hc : q₁.2.1 = q₂.2.1 := hlift _ hq₁.1.2.1 _ hq₂.1.2.1 (congrArg (fun z ↦ z.2.2) hmap)
      have hd : q₁.2.2 = q₂.2.2 := add_left_cancel (show q₁.2.1 + q₁.2.2 = q₁.2.1 + q₂.2.2 by
        rw [← hq₁.2, ha, hb, hq₂.2, hc])
      exact Prod.ext (Prod.ext ha hb) (Prod.ext hc hd)
  let Tiso := (A ×ˢ A ×ˢ A).filter (fun t ↦ dotProd (t.1 - t.2.2) (t.1 - t.2.2) = 0)
  let Tnoniso := (A ×ˢ A ×ˢ A).filter (fun t ↦
    dotProd (t.1 - t.2.2) (t.2.1 - t.2.2) = 0 ∧ dotProd (t.1 - t.2.2) (t.1 - t.2.2) ≠ 0)
  have hT_sub : T ⊆ Tiso ∪ Tnoniso := fun t ht ↦ by
    simp only [T, Finset.mem_filter] at ht
    simp only [Finset.mem_union, Tiso, Tnoniso, Finset.mem_filter]
    by_cases hiso : dotProd (t.1 - t.2.2) (t.1 - t.2.2) = 0
    · exact Or.inl ⟨ht.1, hiso⟩
    · exact Or.inr ⟨ht.1, ht.2, hiso⟩
  have hTiso_card : Tiso.card =
      A.card * ((A ×ˢ A).filter (fun p ↦ dotProd (p.1 - p.2) (p.1 - p.2) = 0)).card := by
    rw [← Finset.card_product]
    refine Finset.card_bij (fun t _ ↦ (t.2.1, (t.1, t.2.2)))
      (fun t ht ↦ by
        simp only [Tiso, Finset.mem_filter, Finset.mem_product] at ht
        exact Finset.mem_product.mpr ⟨ht.1.2.1,
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ht.1.1, ht.1.2.2⟩, ht.2⟩⟩)
      (fun t₁ _ t₂ _ h ↦ Prod.ext (congrArg (fun z ↦ z.2.1) h)
        (Prod.ext (congrArg (fun z ↦ z.1) h) (congrArg (fun z ↦ z.2.2) h)))
      (fun x hx ↦ by
        simp only [Finset.mem_product, Finset.mem_filter] at hx
        exact ⟨(x.2.1, x.1, x.2.2), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx.2.1.1,
          Finset.mem_product.mpr ⟨hx.1, hx.2.1.2⟩⟩, hx.2.2⟩, rfl⟩)
  have hTiso_le : (Tiso.card : ℝ) ≤
      (Fintype.card F : ℝ)⁻¹ * (A.card : ℝ) ^ 3 +
        (Fintype.card F : ℝ) ^ (((m - 1 : ℕ) : ℝ) / 2) * (A.card : ℝ) ^ 2 := by
    rw [hTiso_card, Nat.cast_mul]
    calc
      _ ≤ (A.card : ℝ) * ((Fintype.card F : ℝ)⁻¹ * (A.card : ℝ) ^ 2 +
            (Fintype.card F : ℝ) ^ (((m - 1 : ℕ) : ℝ) / 2) * (A.card : ℝ)) :=
          mul_le_mul_of_nonneg_left (isotropic_pairs_le hm hF hcond A) (Nat.cast_nonneg _)
      _ = _ := by ring
  have hTnoniso_le := nonisotropic_triples_le hm A
  have hsum_le : (Finset.addEnergy E E : ℝ) ≤ (Tiso.card : ℝ) + (Tnoniso.card : ℝ) := by
    exact_mod_cast hE_le_T.trans ((Finset.card_le_card hT_sub).trans (Finset.card_union_le _ _))
  rw [hA_card] at hTiso_le hTnoniso_le
  linarith

/-! ### 5. Horizontal-Slice `L^4` and Restricted-Type Restriction Bounds -/

omit [Field F] in
private lemma sum_rpow_card_sliceSupport_le {m : ℕ} {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (G : Finset ((Fin m → F) × F)) :
    ∑ z : F, ((sliceSupport G z).card : ℝ) ^ r ≤
      (Fintype.card F : ℝ) ^ (1 - r) * (G.card : ℝ) ^ r := by
  have h1mr : 0 < 1 - r := sub_pos.mpr hr₁
  have hpq : ((1 - r)⁻¹).HolderConjugate r⁻¹ := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_inv₀ h1mr).mpr (by linarith), ?_⟩
    rw [inv_inv, inv_inv, sub_add_cancel]
  have hcs := Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.univ : Finset F) hpq
    (f := fun _ ↦ (1 : ℝ)) (g := fun z ↦ ((sliceSupport G z).card : ℝ) ^ r)
    (fun _ _ ↦ zero_le_one) (fun z _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) r)
  have hterm : ∀ z : F, (((sliceSupport G z).card : ℝ) ^ r) ^ r⁻¹ =
      ((sliceSupport G z).card : ℝ) := fun z ↦ by
    rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_inv_cancel₀ hr₀.ne', Real.rpow_one]
  simp only [one_mul, Real.one_rpow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    one_div, inv_inv, hterm, ← Nat.cast_sum, sum_card_sliceSupport] at hcs
  exact hcs

/-- Horizontal-slice $L^4$ kernel convolution bound for $m \ge 1$: when $m$ is odd or
$m \equiv 2 \pmod{4}$ with $-1$ non-square, every function $g$ bounded by $M$ on $G$ satisfies
$$\|(g_z \otimes \delta_z) * K\|_{L^4} \le 2^{1/4} M \bigl(|F|^{-m/4} |G_z|^{3/4} +
|F|^{-(m - 1)/8} |G_z|^{1/2}\bigr).$$ -/
theorem ffLpNorm_four_sliceConv_le {m : ℕ} (hm : 1 ≤ m) (hF : ringChar F ≠ 2)
    (hcond : Odd m ∨ (m % 4 = 2 ∧ ¬ IsSquare (-1 : F))) {e : AddChar F ℂ} (he : e.IsPrimitive)
    {G : Finset ((Fin m → F) × F)} {M : ℝ} (hM : 0 ≤ M) {g : (Fin m → F) × F → ℂ}
    (hg : ∀ x, ‖g x‖ ≤ if x ∈ G then M else 0) (z : F) :
    ffLpNorm 4 (sliceConv e g z) ≤
      (2 : ℝ) ^ (1 / 4 : ℝ) * M *
        ((Fintype.card F : ℝ) ^ (-(m : ℝ) / 4) * ((sliceSupport G z).card : ℝ) ^ (3 / 4 : ℝ) +
          (Fintype.card F : ℝ) ^ (-((m - 1 : ℕ) : ℝ) / 8) *
            ((sliceSupport G z).card : ℝ) ^ (1 / 2 : ℝ)) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  rcases eq_or_lt_of_le hM with rfl | hM_pos
  · have hg0 : sliceConv e g z = 0 := by
      have hgz0 : sliceAt z g = 0 := by
        ext u
        have h := hg (u, z)
        split_ifs at h <;> exact norm_le_zero_iff.mp h
      rw [sliceConv_def, hgz0]
      ext x; simp [ffConv_def]
    rw [hg0, ffLpNorm_zero (by norm_num)]
    simp only [mul_zero, zero_mul, le_refl]
  let h : (Fin m → F) → ℂ := fun u ↦ (M⁻¹ : ℂ) * sliceAt z g u
  let E : Finset ((Fin m → F) × F) := (sliceSupport G z).image paraboloidLift
  have hE_sub : E ⊆ paraboloid F m := fun ξ hξ ↦ by
    rcases Finset.mem_image.mp hξ with ⟨u, _, rfl⟩
    exact paraboloidLift_mem_paraboloid u
  have hE_card : (E.card : ℝ) = ((sliceSupport G z).card : ℝ) := by
    exact_mod_cast card_image_paraboloidLift_sliceSupport G z
  let ϕ : (Fin m → F) × F → ℂ := fun ξ ↦ if ξ ∈ E then paraboloidSliceLift h ξ else 0
  have hϕ_bound : ∀ ξ, ‖ϕ ξ‖ ≤ if ξ ∈ E then 1 else 0 := fun ξ ↦ by
    by_cases hξ : ξ ∈ E
    · rcases Finset.mem_image.mp hξ with ⟨u, hu, rfl⟩
      simp only [ϕ, hξ, ↓reduceIte, paraboloidSliceLift_paraboloidLift, h]
      have hgu : ‖sliceAt z g u‖ ≤ M := by
        simpa [mem_sliceSupport_iff.mp hu] using hg (u, z)
      calc ‖(M⁻¹ : ℂ) * sliceAt z g u‖ = M⁻¹ * ‖sliceAt z g u‖ := by
            rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hM]
        _ ≤ M⁻¹ * M := mul_le_mul_of_nonneg_left hgu (inv_nonneg.mpr hM)
        _ = 1 := inv_mul_cancel₀ hM_pos.ne'
    · simp [ϕ, hξ]
  have hext_eq : paraboloidExt e (paraboloidSliceLift (sliceAt z g)) =
      (M : ℂ) • paraboloidExt e ϕ := by
    ext x
    rw [Pi.smul_apply, smul_eq_mul, ← paraboloidExt_smul]
    refine paraboloidExt_congr_on_paraboloid e (fun ξ hξ ↦ ?_) x
    rw [mem_paraboloid_iff] at hξ
    have hlift : ξ = paraboloidLift ξ.1 := Prod.ext rfl hξ
    by_cases hξE : ξ ∈ E
    · simp only [ϕ, hξE, ↓reduceIte, Pi.smul_apply, smul_eq_mul, paraboloidSliceLift_apply, h]
      rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hM_pos.ne'), one_mul]
    · have hnotin : ξ.1 ∉ sliceSupport G z := fun hu ↦
        hξE (Finset.mem_image.mpr ⟨ξ.1, hu, hlift.symm⟩)
      have h0 : sliceAt z g ξ.1 = 0 := norm_eq_zero.mp (le_antisymm
        (by simpa [mem_sliceSupport_iff.not.mp hnotin] using hg (ξ.1, z)) (norm_nonneg _))
      simp only [ϕ, hξE, ↓reduceIte, Pi.smul_apply, paraboloidSliceLift_apply, h0, smul_zero]
  have hslice_norm : ffLpNorm 4 (sliceConv e g z) ≤
      M * q ^ ((m : ℝ) / 2) * ffLpNorm 4 (paraboloidExt e ϕ) := by
    rw [sliceConv_def]
    calc ffLpNorm 4 (ffConv (sliceEmbed z (sliceAt z g)) (paraboloidKernel e))
        ≤ q ^ ((m : ℝ) / 2) * ffLpNorm 4 (paraboloidExt e (paraboloidSliceLift (sliceAt z g))) :=
          ffLpNorm_four_ffConv_sliceEmbed_le hF he z (sliceAt z g)
      _ = M * q ^ ((m : ℝ) / 2) * ffLpNorm 4 (paraboloidExt e ϕ) := by
          rw [hext_eq, ffLpNorm_smul (by norm_num), Complex.norm_real,
            Real.norm_of_nonneg hM]; ring
  have h4th := ffLpNorm_four_paraboloidExt_le_addEnergy he hE_sub hϕ_bound
  have henergy := addEnergy_paraboloid_le hm hF hcond hE_sub
  have henergy_rpow : (Finset.addEnergy E E : ℝ) ^ (1 / 4 : ℝ) ≤
      (2 : ℝ) ^ (1 / 4 : ℝ) * (q ^ (-1 / 4 : ℝ) * (E.card : ℝ) ^ (3 / 4 : ℝ) +
        q ^ (((m - 1 : ℕ) : ℝ) / 8) * (E.card : ℝ) ^ (1 / 2 : ℝ)) := by
    calc (Finset.addEnergy E E : ℝ) ^ (1 / 4 : ℝ)
        ≤ (2 * (q⁻¹ * (E.card : ℝ) ^ 3 +
            q ^ (((m - 1 : ℕ) : ℝ) / 2) * (E.card : ℝ) ^ 2)) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) henergy (by positivity)
      _ = (2 : ℝ) ^ (1 / 4 : ℝ) * (q⁻¹ * (E.card : ℝ) ^ 3 +
            q ^ (((m - 1 : ℕ) : ℝ) / 2) * (E.card : ℝ) ^ 2) ^ (1 / 4 : ℝ) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * ((q⁻¹ * (E.card : ℝ) ^ 3) ^ (1 / 4 : ℝ) +
            (q ^ (((m - 1 : ℕ) : ℝ) / 2) * (E.card : ℝ) ^ 2) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left (rpow_one_fourth_add_le' (by positivity) (by positivity))
            (by positivity)
      _ = (2 : ℝ) ^ (1 / 4 : ℝ) * (q ^ (-1 / 4 : ℝ) * (E.card : ℝ) ^ (3 / 4 : ℝ) +
            q ^ (((m - 1 : ℕ) : ℝ) / 8) * (E.card : ℝ) ^ (1 / 2 : ℝ)) := by
          congr 1
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_neg_one q, ← Real.rpow_mul hq_pos.le,
            ← Real.rpow_natCast (E.card : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg _),
            ← Real.rpow_mul hq_pos.le, ← Real.rpow_natCast (E.card : ℝ) 2,
            ← Real.rpow_mul (Nat.cast_nonneg _)]
          congr 1
          · norm_num
          · rw [show ((m - 1 : ℕ) : ℝ) / 2 * (1 / 4 : ℝ) = ((m - 1 : ℕ) : ℝ) / 8 by ring,
              show ((2 : ℕ) : ℝ) * (1 / 4 : ℝ) = (1 / 2 : ℝ) by norm_num]
  have hq_exp1 : q ^ ((m : ℝ) / 2) * q ^ (-((3 * (m : ℤ) - 1 : ℤ) : ℝ) / 4) * q ^ (-1 / 4 : ℝ) =
      q ^ (-(m : ℝ) / 4) := by
    rw [← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
    congr 1; push_cast; ring
  have hq_exp2 : q ^ ((m : ℝ) / 2) * q ^ (-((3 * (m : ℤ) - 1 : ℤ) : ℝ) / 4) *
      q ^ (((m - 1 : ℕ) : ℝ) / 8) = q ^ (-((m - 1 : ℕ) : ℝ) / 8) := by
    rw [← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
    congr 1; rw [Nat.cast_sub hm]; push_cast; ring
  calc ffLpNorm 4 (sliceConv e g z)
      ≤ M * q ^ ((m : ℝ) / 2) * ffLpNorm 4 (paraboloidExt e ϕ) := hslice_norm
    _ ≤ M * q ^ ((m : ℝ) / 2) * (q ^ (-((3 * (m : ℤ) - 1 : ℤ) : ℝ) / 4) *
          (Finset.addEnergy E E : ℝ) ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left h4th (by positivity)
    _ ≤ M * q ^ ((m : ℝ) / 2) * (q ^ (-((3 * (m : ℤ) - 1 : ℤ) : ℝ) / 4) *
          ((2 : ℝ) ^ (1 / 4 : ℝ) * (q ^ (-1 / 4 : ℝ) * (E.card : ℝ) ^ (3 / 4 : ℝ) +
            q ^ (((m - 1 : ℕ) : ℝ) / 8) * (E.card : ℝ) ^ (1 / 2 : ℝ)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left henergy_rpow (by positivity)) (by positivity)
    _ = (2 : ℝ) ^ (1 / 4 : ℝ) * M *
          ((q ^ ((m : ℝ) / 2) * q ^ (-((3 * (m : ℤ) - 1 : ℤ) : ℝ) / 4) * q ^ (-1 / 4 : ℝ)) *
              (E.card : ℝ) ^ (3 / 4 : ℝ) +
            (q ^ ((m : ℝ) / 2) * q ^ (-((3 * (m : ℤ) - 1 : ℤ) : ℝ) / 4) *
                q ^ (((m - 1 : ℕ) : ℝ) / 8)) *
              (E.card : ℝ) ^ (1 / 2 : ℝ)) := by ring
    _ = (2 : ℝ) ^ (1 / 4 : ℝ) * M *
          (q ^ (-(m : ℝ) / 4) * ((sliceSupport G z).card : ℝ) ^ (3 / 4 : ℝ) +
            q ^ (-((m - 1 : ℕ) : ℝ) / 8) * ((sliceSupport G z).card : ℝ) ^ (1 / 2 : ℝ)) := by
        rw [hq_exp1, hq_exp2, hE_card]

/-- Restricted-type $L^2(P_{m + 1}, d\sigma)$ restriction estimate for $m \ge 1$ when $m$ is odd
or $m \equiv 2 \pmod{4}$ with $-1$ non-square: for any $g$ bounded by $M$ on $G$,
$$\|\widehat{g}\|_{L^2(P_{m + 1}, d\sigma)} \le M |G|^{1 / 2} + 2^{1 / 8} M
\bigl(|F|^{-(m - 1) / 8} |G|^{3 / 4} + |F|^{(5 - m) / 16} |G|^{5 / 8}\bigr).$$ -/
theorem paraboloidLpNorm_two_ffFourier_le_slice_energy {m : ℕ} (hm : 1 ≤ m) (hF : ringChar F ≠ 2)
    (hcond : Odd m ∨ (m % 4 = 2 ∧ ¬ IsSquare (-1 : F))) {e : AddChar F ℂ} (he : e.IsPrimitive)
    {G : Finset ((Fin m → F) × F)} {M : ℝ} (hM : 0 ≤ M) {g : (Fin m → F) × F → ℂ}
    (hg : ∀ x, ‖g x‖ ≤ if x ∈ G then M else 0) :
    paraboloidLpNorm 2 (ffFourier e g) ≤
      M * (G.card : ℝ) ^ (1 / 2 : ℝ) +
        (2 : ℝ) ^ (1 / 8 : ℝ) * M *
          ((Fintype.card F : ℝ) ^ (-((m - 1 : ℕ) : ℝ) / 8) * (G.card : ℝ) ^ (3 / 4 : ℝ) +
            (Fintype.card F : ℝ) ^ ((5 - (m : ℝ)) / 16) * (G.card : ℝ) ^ (5 / 8 : ℝ)) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have h43 : ((4 / 3 : ℝ)).HolderConjugate 4 := by
    rw [Real.holderConjugate_iff]; constructor <;> norm_num
  have hg2 : ffLpNorm 2 g ≤ M * (G.card : ℝ) ^ (1 / 2 : ℝ) :=
    ffLpNorm_le_of_support_bound (by norm_num) hM hg
  have hg43 : ffLpNorm (4 / 3) g ≤ M * (G.card : ℝ) ^ (3 / 4 : ℝ) := by
    simpa [show (1 : ℝ) / (4 / 3 : ℝ) = 3 / 4 by norm_num] using
      ffLpNorm_le_of_support_bound (r := 4 / 3) (by norm_num) hM hg
  have h34 := sum_rpow_card_sliceSupport_le (r := 3 / 4) (by norm_num) (by norm_num) G
  have h12 := sum_rpow_card_sliceSupport_le (r := 1 / 2) (by norm_num) (by norm_num) G
  have hconv4 : ffLpNorm 4 (ffConv g (paraboloidKernel e)) ≤
      (2 : ℝ) ^ (1 / 4 : ℝ) * M *
        (q ^ (-(m - 1 : ℕ) / 4 : ℝ) * (G.card : ℝ) ^ (3 / 4 : ℝ) +
          q ^ ((5 - (m : ℝ)) / 8) * (G.card : ℝ) ^ (1 / 2 : ℝ)) := by
    calc ffLpNorm 4 (ffConv g (paraboloidKernel e))
        = ffLpNorm 4 (∑ z : F, sliceConv e g z) := by rw [sum_sliceConv_eq_ffConv]
      _ ≤ ∑ z : F, ffLpNorm 4 (sliceConv e g z) := ffLpNorm_sum_le (by norm_num) _ _
      _ ≤ ∑ z : F, (2 : ℝ) ^ (1 / 4 : ℝ) * M *
            (q ^ (-(m : ℝ) / 4) * ((sliceSupport G z).card : ℝ) ^ (3 / 4 : ℝ) +
              q ^ (-((m - 1 : ℕ) : ℝ) / 8) * ((sliceSupport G z).card : ℝ) ^ (1 / 2 : ℝ)) :=
          Finset.sum_le_sum fun z _ ↦ ffLpNorm_four_sliceConv_le hm hF hcond he hM hg z
      _ = (2 : ℝ) ^ (1 / 4 : ℝ) * M *
            (q ^ (-(m : ℝ) / 4) * (∑ z : F, ((sliceSupport G z).card : ℝ) ^ (3 / 4 : ℝ)) +
              q ^ (-((m - 1 : ℕ) : ℝ) / 8) *
                (∑ z : F, ((sliceSupport G z).card : ℝ) ^ (1 / 2 : ℝ))) := by
          simp_rw [← Finset.mul_sum]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * M *
            (q ^ (-(m : ℝ) / 4) * (q ^ (1 - 3 / 4 : ℝ) * (G.card : ℝ) ^ (3 / 4 : ℝ)) +
              q ^ (-((m - 1 : ℕ) : ℝ) / 8) * (q ^ (1 - 1 / 2 : ℝ) * (G.card : ℝ) ^ (1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left h34 (by positivity))
              (mul_le_mul_of_nonneg_left h12 (by positivity))) (by positivity)
      _ = (2 : ℝ) ^ (1 / 4 : ℝ) * M *
            (q ^ (-((m - 1 : ℕ) : ℝ) / 4) * (G.card : ℝ) ^ (3 / 4 : ℝ) +
              q ^ ((5 - (m : ℝ)) / 8) * (G.card : ℝ) ^ (1 / 2 : ℝ)) := by
          have he1 : q ^ (-(m : ℝ) / 4) * q ^ (1 - 3 / 4 : ℝ) =
              q ^ (-((m - 1 : ℕ) : ℝ) / 4) := by
            rw [← Real.rpow_add hq_pos]; congr 1; rw [Nat.cast_sub hm]; push_cast; ring
          have he2 : q ^ (-((m - 1 : ℕ) : ℝ) / 8) * q ^ (1 - 1 / 2 : ℝ) =
              q ^ ((5 - (m : ℝ)) / 8) := by
            rw [← Real.rpow_add hq_pos]; congr 1; rw [Nat.cast_sub hm]; push_cast; ring
          rw [← mul_assoc (q ^ (-(m : ℝ) / 4)), he1,
            ← mul_assoc (q ^ (-((m - 1 : ℕ) : ℝ) / 8)), he2]
  have hoff : (∑ x : (Fin m → F) × F, g x * star (ffConv g (paraboloidKernel e) x)).re ≤
      ((2 : ℝ) ^ (1 / 8 : ℝ) * M *
        (q ^ (-((m - 1 : ℕ) : ℝ) / 8) * (G.card : ℝ) ^ (3 / 4 : ℝ) +
          q ^ ((5 - (m : ℝ)) / 16) * (G.card : ℝ) ^ (5 / 8 : ℝ))) ^ 2 := by
    have hprod_sqrt : (M * (G.card : ℝ) ^ (3 / 4 : ℝ) * ((2 : ℝ) ^ (1 / 4 : ℝ) * M *
          (q ^ (-((m - 1 : ℕ) : ℝ) / 4) * (G.card : ℝ) ^ (3 / 4 : ℝ) +
            q ^ ((5 - (m : ℝ)) / 8) * (G.card : ℝ) ^ (1 / 2 : ℝ)))) ^ (1 / 2 : ℝ) ≤
        (2 : ℝ) ^ (1 / 8 : ℝ) * M *
          (q ^ (-((m - 1 : ℕ) : ℝ) / 8) * (G.card : ℝ) ^ (3 / 4 : ℝ) +
            q ^ ((5 - (m : ℝ)) / 16) * (G.card : ℝ) ^ (5 / 8 : ℝ)) := by
      have hid : M * (G.card : ℝ) ^ (3 / 4 : ℝ) * ((2 : ℝ) ^ (1 / 4 : ℝ) * M *
            (q ^ (-((m - 1 : ℕ) : ℝ) / 4) * (G.card : ℝ) ^ (3 / 4 : ℝ) +
              q ^ ((5 - (m : ℝ)) / 8) * (G.card : ℝ) ^ (1 / 2 : ℝ))) =
          (2 : ℝ) ^ (1 / 4 : ℝ) * M ^ 2 *
            (q ^ (-((m - 1 : ℕ) : ℝ) / 4) * (G.card : ℝ) ^ (3 / 2 : ℝ) +
              q ^ ((5 - (m : ℝ)) / 8) * (G.card : ℝ) ^ (5 / 4 : ℝ)) := by
        have hg1 : (G.card : ℝ) ^ (3 / 4 : ℝ) * (G.card : ℝ) ^ (3 / 4 : ℝ) =
            (G.card : ℝ) ^ (3 / 2 : ℝ) := by
          rw [← Real.rpow_add' (Nat.cast_nonneg _) (by norm_num)]; norm_num
        have hg2' : (G.card : ℝ) ^ (3 / 4 : ℝ) * (G.card : ℝ) ^ (1 / 2 : ℝ) =
            (G.card : ℝ) ^ (5 / 4 : ℝ) := by
          rw [← Real.rpow_add' (Nat.cast_nonneg _) (by norm_num)]; norm_num
        calc _ = (2 : ℝ) ^ (1 / 4 : ℝ) * M ^ 2 *
              (q ^ (-((m - 1 : ℕ) : ℝ) / 4) * ((G.card : ℝ) ^ (3 / 4 : ℝ) *
                  (G.card : ℝ) ^ (3 / 4 : ℝ)) +
                q ^ ((5 - (m : ℝ)) / 8) * ((G.card : ℝ) ^ (3 / 4 : ℝ) *
                  (G.card : ℝ) ^ (1 / 2 : ℝ))) := by ring
          _ = _ := by rw [hg1, hg2']
      rw [hid, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast M 2, ← Real.rpow_mul hM]
      norm_num
      refine mul_le_mul_of_nonneg_left
        ((rpow_half_add_le' (by positivity) (by positivity)).trans_eq ?_) (by positivity)
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hq_pos.le, ← Real.rpow_mul hq_pos.le,
        ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul (Nat.cast_nonneg _)]
      congr 1
      · congr 1
        · congr 1; ring
        · norm_num
      · congr 1
        · congr 1; ring
        · norm_num
    have hre1 : (∑ x : (Fin m → F) × F, g x * star (ffConv g (paraboloidKernel e) x)).re ≤
        M * (G.card : ℝ) ^ (3 / 4 : ℝ) * ((2 : ℝ) ^ (1 / 4 : ℝ) * M *
          (q ^ (-((m - 1 : ℕ) : ℝ) / 4) * (G.card : ℝ) ^ (3 / 4 : ℝ) +
            q ^ ((5 - (m : ℝ)) / 8) * (G.card : ℝ) ^ (1 / 2 : ℝ))) :=
      (Complex.re_le_norm _).trans <| (norm_sum_mul_star_le_ffLpNorm h43 g _).trans <|
        mul_le_mul hg43 hconv4 (ffLpNorm_nonneg 4 _) (by positivity)
    calc (∑ x : (Fin m → F) × F, g x * star (ffConv g (paraboloidKernel e) x)).re
        ≤ _ := hre1
      _ = ((M * (G.card : ℝ) ^ (3 / 4 : ℝ) * ((2 : ℝ) ^ (1 / 4 : ℝ) * M *
            (q ^ (-((m - 1 : ℕ) : ℝ) / 4) * (G.card : ℝ) ^ (3 / 4 : ℝ) +
              q ^ ((5 - (m : ℝ)) / 8) * (G.card : ℝ) ^ (1 / 2 : ℝ)))) ^ (1 / 2 : ℝ)) ^ 2 := by
          rw [← Real.rpow_two, ← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hprod_sqrt 2
  have hsq : paraboloidLpNorm 2 (ffFourier e g) ^ 2 ≤
      (M * (G.card : ℝ) ^ (1 / 2 : ℝ) +
        (2 : ℝ) ^ (1 / 8 : ℝ) * M *
          (q ^ (-((m - 1 : ℕ) : ℝ) / 8) * (G.card : ℝ) ^ (3 / 4 : ℝ) +
            q ^ ((5 - (m : ℝ)) / 16) * (G.card : ℝ) ^ (5 / 8 : ℝ))) ^ 2 := by
    rw [paraboloidLpNorm_two_sq_eq_add_conv_paraboloidKernel, ← ffLpNorm_two_sq]
    have h1 := pow_le_pow_left₀ (ffLpNorm_nonneg 2 g) hg2 2
    nlinarith [show 0 ≤ M * (G.card : ℝ) ^ (1 / 2 : ℝ) by positivity,
      show 0 ≤ (2 : ℝ) ^ (1 / 8 : ℝ) * M *
        (q ^ (-((m - 1 : ℕ) : ℝ) / 8) * (G.card : ℝ) ^ (3 / 4 : ℝ) +
          q ^ ((5 - (m : ℝ)) / 16) * (G.card : ℝ) ^ (5 / 8 : ℝ)) by positivity]
  nlinarith [paraboloidLpNorm_nonneg 2 (ffFourier e g),
    show 0 ≤ M * (G.card : ℝ) ^ (1 / 2 : ℝ) + (2 : ℝ) ^ (1 / 8 : ℝ) * M *
      (q ^ (-((m - 1 : ℕ) : ℝ) / 8) * (G.card : ℝ) ^ (3 / 4 : ℝ) +
        q ^ ((5 - (m : ℝ)) / 16) * (G.card : ℝ) ^ (5 / 8 : ℝ)) by positivity]

end HighDimEnergy

/-! ### 6. Nontrivial Witnesses over `ZMod 3` -/

section Witnesses

private lemma zmod3_ringChar_ne_two : ringChar (ZMod 3) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]; decide

private lemma zmod3_not_isSquare_neg_one : ¬ IsSquare (-1 : ZMod 3) := by
  rintro ⟨x, hx⟩
  revert hx; fin_cases x <;> decide

/-- Active elliptic-case witness instantiating `addEnergy_paraboloid_le` at $m = 2$ ($d = 3$,
$m \equiv 2 \pmod{4}$) on the full paraboloid $P_3$ over $\mathbb{F}_3$. -/
theorem addEnergy_paraboloid_dim3_zmod3_le :
    (Finset.addEnergy (paraboloid (ZMod 3) 2) (paraboloid (ZMod 3) 2) : ℝ) ≤
      2 * ((3 : ℝ)⁻¹ * (9 : ℝ) ^ 3 + (3 : ℝ) ^ (1 / 2 : ℝ) * (9 : ℝ) ^ 2) := by
  have h := addEnergy_paraboloid_le (m := 2) (by norm_num) zmod3_ringChar_ne_two
    (Or.inr ⟨rfl, zmod3_not_isSquare_neg_one⟩) (Finset.Subset.refl (paraboloid (ZMod 3) 2))
  rw [card_paraboloid, ZMod.card] at h
  refine h.trans_eq ?_
  norm_num

/-- Active odd-dimension witness instantiating `addEnergy_paraboloid_le` at $m = 3$ ($d = 4$) on the
full paraboloid $P_4$ over $\mathbb{F}_3$. -/
theorem addEnergy_paraboloid_dim4_zmod3_le :
    (Finset.addEnergy (paraboloid (ZMod 3) 3) (paraboloid (ZMod 3) 3) : ℝ) ≤
      2 * ((3 : ℝ)⁻¹ * (27 : ℝ) ^ 3 + (3 : ℝ) * (27 : ℝ) ^ 2) := by
  have h := addEnergy_paraboloid_le (m := 3) (by norm_num) zmod3_ringChar_ne_two
    (Or.inl (by decide)) (Finset.Subset.refl (paraboloid (ZMod 3) 3))
  rw [card_paraboloid, ZMod.card] at h
  refine h.trans_eq ?_
  norm_num

/-- Active witness instantiating `paraboloidLpNorm_two_ffFourier_le_slice_energy` at $m = 3$
($d = 4$) on a two-point support in $\mathbb{F}_3^3 \times \mathbb{F}_3$. -/
theorem paraboloidLpNorm_two_ffFourier_zmod3_dim4_slice :
    let G : Finset ((Fin 3 → ZMod 3) × ZMod 3) := {(0, 0), (fun _ ↦ 1, 1)}
    let g : (Fin 3 → ZMod 3) × ZMod 3 → ℂ := fun x ↦ if x ∈ G then 1 else 0
    paraboloidLpNorm 2 (ffFourier (ZMod.stdAddChar (N := 3)) g) ≤
      (2 : ℝ) ^ (1 / 2 : ℝ) + (2 : ℝ) ^ (1 / 8 : ℝ) *
        ((3 : ℝ) ^ (-1 / 4 : ℝ) * (2 : ℝ) ^ (3 / 4 : ℝ) +
          (3 : ℝ) ^ (1 / 8 : ℝ) * (2 : ℝ) ^ (5 / 8 : ℝ)) := by
  intro G g
  have hcard : G.card = 2 := by
    refine Finset.card_pair fun h ↦ ?_
    have h0 := congrArg Prod.snd h
    simp at h0
  have hg : ∀ x, ‖g x‖ ≤ if x ∈ G then (1 : ℝ) else 0 := fun x ↦ by
    dsimp only [g]; split_ifs <;> simp
  have hb := paraboloidLpNorm_two_ffFourier_le_slice_energy (m := 3) (by norm_num)
    zmod3_ringChar_ne_two (Or.inl (by decide)) (ZMod.isPrimitive_stdAddChar 3) zero_le_one hg
  rw [hcard, ZMod.card] at hb
  refine hb.trans_eq ?_
  norm_num

end Witnesses

end FiniteFieldRestriction
