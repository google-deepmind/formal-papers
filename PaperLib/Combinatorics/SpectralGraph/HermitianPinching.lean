module

public import PaperLib.Analysis.Matrix.HermitianSpectralCount
public import PaperLib.Combinatorics.SimpleGraph.DistancePower
public import PaperLib.Combinatorics.SimpleGraph.Spectrum

import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Hermitian Matrix Pinching and Second Inertia-Type Chromatic Bounds for Graph Powers

This module proves the Elphick–Wocjan (2019) Hermitian pinching inequality for partitioned
Hermitian matrices with vanishing diagonal blocks and deduces the Abiad–Coutinho–Fiol–Nogueira–
Srinivasan (2020) second inertia-type lower bound on the chromatic number of graph distance powers
$G^{(k)}$.

1. **Hermitian matrix pinching (Elphick–Wocjan 2019)**: for a finite Hermitian matrix
   $B \in M_V(\mathbb{k})$ ($\mathbb{k}$ an `RCLike` field, in particular $\mathbb{R}$ or
   $\mathbb{C}$) and a partition $\mathrm{col} : V \to \mathrm{Fin}\;m$ ($m \ge 1$) such that
   $B_{uv} = 0$ whenever $\mathrm{col}(u) = \mathrm{col}(v)$, the positive and negative eigenvalue
   counts satisfy
   $$n^+(B) \le (m - 1) n^-(B), \qquad n^-(B) \le (m - 1) n^+(B).$$
   The complex proof averages $B$ against diagonal unitary root-of-unity matrices
   $U_s = \mathrm{diag}(\omega^{s \cdot \mathrm{col}(v)})$ ($\omega = e^{2\pi i / m}$) to obtain
   $\sum_{s=0}^{m-1} U_s B U_s^* = 0$, splits $B = B_+ - B_-$ spectrally so that
   $M - B \succeq 0$ with $M = \sum_{s=1}^{m-1} U_s B_- U_s^*$, and restricts $M$ to the positive
   eigenspace $W_+$ of $B$ to compare $\dim W_+ \le \mathrm{rank}(M) \le (m - 1) n^-(B)$.
2. **Graph-power polynomial chromatic bound (ACFNS 2020)**: for any finite simple graph $G$ and
   polynomial $p \in \mathbb{R}[X]$ of degree at most $k$ with $p(A_G)_{uu} = 0$ for all $u \in V$,
   a proper coloring of $G^{(k)}$ forces $p(A_G)_{uv} = 0$ on monochromatic pairs, yielding both the
   integer bounds $n_{\mathrm{pos}} \le (c - 1) n_{\mathrm{neg}}$,
   $n_{\mathrm{neg}} \le (c - 1) n_{\mathrm{pos}}$ and the real lower bound
   $$1 + \max\!\left(\frac{n_{\mathrm{neg}}}{n_{\mathrm{pos}}},
     \frac{n_{\mathrm{pos}}}{n_{\mathrm{neg}}}\right) \le \chi(G^{(k)}),$$
   together with specializations to constant-diagonal trace-zero polynomials ($k$-partially
   walk-regular graphs) and the $k = 1$, $p = X$ Elphick–Wocjan bound on $\chi(G)$.
3. **Sharp `[Nontrivial]` witnesses**: $K_3$ ($k = 1$, $p = X$, achieving $3 = \chi(K_3^{(1)})$)
   and $C_4$ ($k = 2$, $p = X^2 + 2X - 2$, achieving $4 = \chi(C_4^{(2)})$).

## Main declarations

* `Matrix.IsHermitian.card_eigenvalues_pos_le_sub_one_mul_neg_of_eq_zero`,
  `Matrix.IsHermitian.card_eigenvalues_neg_le_sub_one_mul_pos_of_eq_zero`,
  `Matrix.IsHermitian.posInertia_le_sub_one_mul_negInertia_of_eq_zero`,
  `Matrix.IsHermitian.negInertia_le_sub_one_mul_posInertia_of_eq_zero`:
  Elphick–Wocjan Hermitian pinching inequalities.
* `SimpleGraph.card_adjEigenvalues_eval_pos_le_sub_one_mul_neg_of_colorable`,
  `SimpleGraph.card_adjEigenvalues_eval_neg_le_sub_one_mul_pos_of_colorable`,
  `SimpleGraph.card_adjEigenvalues_eval_pos_le_sub_one_mul_neg_of_diag_zero`,
  `SimpleGraph.card_adjEigenvalues_eval_neg_le_sub_one_mul_pos_of_diag_zero`,
  `SimpleGraph.le_toNat_chromaticNumber_graphPower_of_diag_zero`,
  `SimpleGraph.le_toNat_chromaticNumber_graphPower_of_const_diag`,
  `SimpleGraph.le_toNat_chromaticNumber_of_adjEigenvalues`,
  `SimpleGraph.le_toNat_chromaticNumber_of_exists_adj`:
  ACFNS second inertia-type lower bounds for $\chi(G^{(k)})$ and $\chi(G)$.
* `SimpleGraph.completeGraph_fin_three_second_inertia_bound`,
  `SimpleGraph.cycleGraph_four_second_inertia_bound`:
  sharpness witnesses on $K_3$ ($k = 1$) and $C_4$ ($k = 2$).

## References

* Aida Abiad, Stan van Hoesel, Valentin Michaux, *Optimization and complexity of inertia-type
  bounds on the independence and chromatic numbers of graph powers*, arXiv:2605.00524 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ComplexOrder Finset InnerProductSpace Matrix Polynomial

namespace Matrix

/-! ### 1. Hermitian Matrix Pinching (Elphick–Wocjan 2019) -/

section ComplexPinching

private lemma rootOfUnity_sum_mul_star_eq_zero {m : ℕ} (hm : 2 ≤ m) {r t : Fin m} (hrt : r ≠ t) :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
    ∑ s : Fin m, ω ^ (s.val * r.val) * star (ω ^ (s.val * t.val)) = 0 := by
  intro ω
  have hm0 : m ≠ 0 := by omega
  have hω : IsPrimitiveRoot ω m := Complex.isPrimitiveRoot_exp m hm0
  have hnorm : ‖ω‖ = 1 := hω.norm'_eq_one hm0
  have hω_mul_star : ω * star ω = 1 := by
    change ω * (starRingEnd ℂ) ω = 1
    rw [Complex.mul_conj', hnorm]
    simp
  have hstar_mul_ω : star ω * ω = 1 := mul_comm ω (star ω) ▸ hω_mul_star
  let ζ : ℂ := ω ^ r.val * (star ω) ^ t.val
  have hterm (s : Fin m) : ω ^ (s.val * r.val) * star (ω ^ (s.val * t.val)) = ζ ^ s.val := by
    rw [star_pow, mul_comm s.val r.val, mul_comm s.val t.val, pow_mul, pow_mul, ← mul_pow]
  have hζ_pow : ζ ^ m = 1 := by
    rw [mul_pow, ← pow_mul, mul_comm r.val m, pow_mul, hω.pow_eq_one, one_pow, one_mul,
      ← pow_mul, mul_comm t.val m, pow_mul, ← star_pow, hω.pow_eq_one, star_one, one_pow]
  have hζ_ne : ζ ≠ 1 := by
    intro hζ
    have hpow_eq : ω ^ r.val = ω ^ t.val := by
      calc ω ^ r.val = ω ^ r.val * (star ω * ω) ^ t.val := by rw [hstar_mul_ω, one_pow, mul_one]
        _ = (ω ^ r.val * (star ω) ^ t.val) * ω ^ t.val := by rw [mul_pow, mul_assoc]
        _ = 1 * ω ^ t.val := by rw [show ω ^ r.val * (star ω) ^ t.val = ζ from rfl, hζ]
        _ = ω ^ t.val := one_mul _
    rcases lt_trichotomy r.val t.val with hlt | heq | hgt
    · have hdvd : m ∣ t.val - r.val := by
        refine (hω.pow_eq_one_iff_dvd (t.val - r.val)).mp ?_
        have hsum : t.val - r.val + r.val = t.val := Nat.sub_add_cancel hlt.le
        calc ω ^ (t.val - r.val) = ω ^ (t.val - r.val) * (ω ^ r.val * (star ω) ^ r.val) := by
              rw [← mul_pow, hω_mul_star, one_pow, mul_one]
          _ = (ω ^ (t.val - r.val) * ω ^ r.val) * (star ω) ^ r.val := by ring
          _ = ω ^ t.val * (star ω) ^ r.val := by rw [← pow_add, hsum]
          _ = ω ^ r.val * (star ω) ^ r.val := by rw [hpow_eq]
          _ = 1 := by rw [← mul_pow, hω_mul_star, one_pow]
      have hle := Nat.le_of_dvd (by omega) hdvd
      have ht := t.isLt
      omega
    · exact hrt (Fin.ext heq)
    · have hdvd : m ∣ r.val - t.val := by
        refine (hω.pow_eq_one_iff_dvd (r.val - t.val)).mp ?_
        have hsum : r.val - t.val + t.val = r.val := Nat.sub_add_cancel hgt.le
        calc ω ^ (r.val - t.val) = ω ^ (r.val - t.val) * (ω ^ t.val * (star ω) ^ t.val) := by
              rw [← mul_pow, hω_mul_star, one_pow, mul_one]
          _ = (ω ^ (r.val - t.val) * ω ^ t.val) * (star ω) ^ t.val := by ring
          _ = ω ^ r.val * (star ω) ^ t.val := by rw [← pow_add, hsum]
          _ = ω ^ t.val * (star ω) ^ t.val := by rw [hpow_eq]
          _ = 1 := by rw [← mul_pow, hω_mul_star, one_pow]
      have hle := Nat.le_of_dvd (by omega) hdvd
      have hr := r.isLt
      omega
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ ζ ^ k), geom_sum_eq hζ_ne, hζ_pow, sub_self, zero_div]

private lemma rank_sum_le {ι V K : Type*} [Finite V] [Field K]
    (s : Finset ι) (f : ι → Matrix V V K) :
    (∑ i ∈ s, f i).rank ≤ ∑ i ∈ s, (f i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.rank_add_le _ _).trans (Nat.add_le_add_left ih _)

private lemma card_eigenvalues_pos_le_sub_one_mul_neg_complex
    {V : Type*} [Fintype V] [DecidableEq V]
    {B : Matrix V V ℂ} (hB : B.IsHermitian) {m : ℕ} (hm : 1 ≤ m) (col : V → Fin m)
    (hzero : ∀ u v, col u = col v → B u v = 0) :
    #{i : V | 0 < hB.eigenvalues i} ≤ (m - 1) * #{i : V | hB.eigenvalues i < 0} := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have hB0 : B = 0 := by
      ext u v
      exact hzero u v (Subsingleton.elim (col u) (col v))
    have heig0 : hB.eigenvalues = 0 := hB.eigenvalues_eq_zero_iff.mpr hB0
    have hcard0 : #{i : V | 0 < hB.eigenvalues i} = 0 := by
      rw [heig0]
      simp
    omega
  · let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
    have hm0 : m ≠ 0 := by omega
    have hneZero : NeZero m := ⟨hm0⟩
    let U : Fin m → Matrix V V ℂ := fun s ↦ Matrix.diagonal fun v ↦ ω ^ (s.val * (col v).val)
    have hU0 : U 0 = 1 := by
      rw [← Matrix.diagonal_one]
      ext u v
      by_cases huv : u = v <;> simp [U, huv]
    have hsum_pinch : ∑ s : Fin m, U s * B * (U s)ᴴ = 0 := by
      ext u v
      rw [Matrix.sum_apply, Matrix.zero_apply]
      have hentry (s : Fin m) :
          (U s * B * (U s)ᴴ) u v =
            (ω ^ (s.val * (col u).val) * star (ω ^ (s.val * (col v).val))) * B u v := by
        simp only [U, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
          ite_mul, zero_mul, Finset.mem_univ, ↓reduceIte, apply_ite star, star_zero, mul_ite,
          mul_zero, Finset.sum_ite_eq]
        ring
      simp_rw [hentry]
      by_cases hcol : col u = col v
      · simp [hzero u v hcol]
      · rw [← Finset.sum_mul, rootOfUnity_sum_mul_star_eq_zero hm2 hcol, zero_mul]
    let Q : Matrix V V ℂ := (hB.eigenvectorUnitary : Matrix V V ℂ)
    let dPos : V → ℝ := fun i ↦ max (hB.eigenvalues i) 0
    let dNeg : V → ℝ := fun i ↦ max (-hB.eigenvalues i) 0
    let BPos : Matrix V V ℂ := Q * Matrix.diagonal (fun i ↦ (dPos i : ℂ)) * Qᴴ
    let BNeg : Matrix V V ℂ := Q * Matrix.diagonal (fun i ↦ (dNeg i : ℂ)) * Qᴴ
    have hB_split : B = BPos - BNeg := by
      have hdiag :
          Matrix.diagonal (fun i ↦ (dPos i : ℂ)) - Matrix.diagonal (fun i ↦ (dNeg i : ℂ)) =
            Matrix.diagonal (RCLike.ofReal ∘ hB.eigenvalues) := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Function.comp_apply,
            RCLike.ofReal_eq_complex_ofReal, dPos, dNeg]
          norm_cast
          rcases le_total (hB.eigenvalues i) 0 with hi | hi <;> simp [hi]
        · simp [hij]
      have hspec : B = Q * Matrix.diagonal (RCLike.ofReal ∘ hB.eigenvalues) * Qᴴ := by
        simpa [Q, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
          hB.spectral_theorem
      rw [hspec, ← hdiag, Matrix.mul_sub, Matrix.sub_mul]
    have hBPos_psd : BPos.PosSemidef := by
      have hd : (Matrix.diagonal fun i ↦ (dPos i : ℂ)).PosSemidef :=
        Matrix.PosSemidef.diagonal fun i ↦ RCLike.ofReal_nonneg.mpr (le_max_right _ _)
      exact hd.mul_mul_conjTranspose_same Q
    have hBNeg_rank : BNeg.rank = #{i : V | hB.eigenvalues i < 0} := by
      have hQunit : IsUnit Q.det := by
        rw [← Matrix.isUnit_iff_isUnit_det]
        exact Unitary.isUnit_coe
      have hQHunit : IsUnit Qᴴ.det := by
        rw [Matrix.det_conjTranspose]
        exact hQunit.star
      rw [show BNeg = Q * Matrix.diagonal (fun i ↦ (dNeg i : ℂ)) * Qᴴ from rfl,
        Matrix.rank_mul_eq_left_of_isUnit_det _ _ hQHunit,
        Matrix.rank_mul_eq_right_of_isUnit_det _ _ hQunit,
        Matrix.rank_diagonal, Fintype.card_subtype]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Complex.ofReal_eq_zero,
        dNeg]
      constructor
      · intro hne
        by_contra hge
        push Not at hge
        exact hne (max_eq_right (neg_nonpos.mpr hge))
      · intro hlt
        exact (lt_max_of_lt_left (neg_pos.mpr hlt)).ne'
    let S : Finset (Fin m) := Finset.univ.erase (0 : Fin m)
    let M : Matrix V V ℂ := ∑ s ∈ S, U s * BNeg * (U s)ᴴ
    let P : Matrix V V ℂ := ∑ s ∈ S, U s * BPos * (U s)ᴴ
    have hM_sub_B : M - B = P := by
      have hsplit0 : ∑ s : Fin m, U s * B * (U s)ᴴ =
          U 0 * B * (U 0)ᴴ + ∑ s ∈ S, U s * B * (U s)ᴴ :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin m))).symm
      rw [hsum_pinch, hU0, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one] at hsplit0
      have hsum_split : ∑ s ∈ S, U s * B * (U s)ᴴ = P - M := by
        have hterm (s : Fin m) :
            U s * B * (U s)ᴴ = U s * BPos * (U s)ᴴ - U s * BNeg * (U s)ᴴ := by
          rw [hB_split, Matrix.mul_sub, Matrix.sub_mul]
        simp_rw [hterm, Finset.sum_sub_distrib]
        rfl
      rw [hsum_split] at hsplit0
      ext u v
      have hij := congrFun (congrFun hsplit0 u) v
      simp only [Matrix.zero_apply, Matrix.add_apply, Matrix.sub_apply] at hij ⊢
      linear_combination hij
    have hM_sub_B_psd : (M - B).PosSemidef := by
      rw [hM_sub_B]
      exact Matrix.posSemidef_sum S fun s _ ↦ hBPos_psd.mul_mul_conjTranspose_same (U s)
    let SPos : Finset V := Finset.univ.filter fun i ↦ 0 < hB.eigenvalues i
    let bPos : SPos → EuclideanSpace ℂ V := fun i ↦ hB.eigenvectorBasis i.val
    let WPos : Submodule ℂ (EuclideanSpace ℂ V) := Submodule.span ℂ (Set.range bPos)
    have hWPos_dim : Module.finrank ℂ WPos = #{i : V | 0 < hB.eigenvalues i} := by
      have hli : LinearIndependent ℂ bPos :=
        hB.eigenvectorBasis.orthonormal.linearIndependent.comp Subtype.val Subtype.val_injective
      rw [finrank_span_eq_card hli, Fintype.card_coe]
    have hM_mulVec_ne : ∀ x ∈ WPos, x ≠ 0 → M *ᵥ x.ofLp ≠ 0 := by
      intro x hx hx0 hMx
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx
      have hne_c : ∃ i₀ : SPos, c i₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hx0
        rw [← hc]
        exact Finset.sum_eq_zero fun i _ ↦ by simp [hall i]
      obtain ⟨i₀, hi₀⟩ := hne_c
      have hBx : B *ᵥ x.ofLp =
          ∑ i : SPos, (c i * (hB.eigenvalues i.val : ℂ)) • ⇑(hB.eigenvectorBasis i.val) := by
        let eLp := WithLp.linearEquiv 2 ℂ (V → ℂ)
        have hx_ofLp : x.ofLp = ∑ i : SPos, c i • ⇑(hB.eigenvectorBasis i.val) := by
          change eLp x = ∑ i : SPos, c i • eLp (bPos i)
          rw [← hc, map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul]
        rw [hx_ofLp, Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.mulVec_smul, hB.mulVec_eigenvectorBasis i.val,
          RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
        rfl
      have hinner_eq : star x.ofLp ⬝ᵥ (B *ᵥ x.ofLp) =
          ∑ i : SPos, RCLike.ofReal (K := ℂ) (hB.eigenvalues i.val * ‖c i‖ ^ 2) := by
        have hdot : star x.ofLp ⬝ᵥ (B *ᵥ x.ofLp) =
            ⟪x, WithLp.toLp 2 (B *ᵥ x.ofLp)⟫_ℂ := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
        have htoLp : WithLp.toLp 2 (B *ᵥ x.ofLp) =
            ∑ j : SPos, (c j * (hB.eigenvalues j.val : ℂ)) • hB.eigenvectorBasis j.val := by
          let eLp := WithLp.linearEquiv 2 ℂ (V → ℂ)
          apply eLp.injective
          change B *ᵥ x.ofLp = eLp (∑ j : SPos, (c j * (hB.eigenvalues j.val : ℂ)) •
            hB.eigenvectorBasis j.val)
          rw [hBx, map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul]
          rfl
        rw [hdot, htoLp]
        conv_lhs => rw [← hc]
        rw [sum_inner]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_sum]
        have horth := orthonormal_iff_ite.mp hB.eigenvectorBasis.orthonormal
        rw [Finset.sum_eq_single i
          (fun j _ hji ↦ by
            simp only [bPos, inner_smul_left, inner_smul_right, horth i.val j.val]
            simp [hji.symm])
          (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
        simp only [bPos, inner_smul_left, inner_smul_right, horth i.val i.val, ↓reduceIte, mul_one]
        calc c i * (hB.eigenvalues i.val : ℂ) * (starRingEnd ℂ) (c i)
            = (hB.eigenvalues i.val : ℂ) * ((starRingEnd ℂ) (c i) * c i) := by ring
          _ = RCLike.ofReal (K := ℂ) (hB.eigenvalues i.val * ‖c i‖ ^ 2) := by
            rw [RCLike.conj_mul, RCLike.ofReal_eq_complex_ofReal]
            norm_cast
      have hB_pos : 0 < RCLike.re (star x.ofLp ⬝ᵥ (B *ᵥ x.ofLp)) := by
        rw [hinner_eq, map_sum]
        simp only [RCLike.ofReal_re]
        refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
        · have hi_eig : 0 < hB.eigenvalues i.val := (Finset.mem_filter.mp i.property).2
          exact mul_nonneg hi_eig.le (sq_nonneg _)
        · have hi0_eig : 0 < hB.eigenvalues i₀.val := (Finset.mem_filter.mp i₀.property).2
          exact mul_pos hi0_eig (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hi₀))
      have hpsd_re := hM_sub_B_psd.re_dotProduct_nonneg x.ofLp
      rw [Matrix.sub_mulVec, dotProduct_sub, map_sub, sub_nonneg, hMx, dotProduct_zero,
        map_zero] at hpsd_re
      exact hB_pos.not_ge hpsd_re
    let T : WPos →ₗ[ℂ] (V → ℂ) :=
      M.mulVecLin.comp ((WithLp.linearEquiv 2 ℂ (V → ℂ)).toLinearMap.comp WPos.subtype)
    have hT_inj : Function.Injective T := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      have hMx : M *ᵥ (x : EuclideanSpace ℂ V).ofLp = 0 := by simpa [T] using hx
      by_contra hx0
      exact hM_mulVec_ne x.val x.property (fun h ↦ hx0 (Subtype.ext h)) hMx
    have hWPos_le_M : Module.finrank ℂ WPos ≤ M.rank := by
      rw [← LinearMap.finrank_range_of_inj hT_inj, ← Matrix.finrank_span_range_col M,
        ← Matrix.range_mulVecLin]
      exact Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
    have hM_le : M.rank ≤ (m - 1) * BNeg.rank := by
      refine (rank_sum_le S fun s ↦ U s * BNeg * (U s)ᴴ).trans ?_
      have hterm_le : ∀ s ∈ S, (U s * BNeg * (U s)ᴴ).rank ≤ BNeg.rank := fun s _ ↦
        (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
      refine (Finset.sum_le_sum hterm_le).trans ?_
      rw [Finset.sum_const, smul_eq_mul,
        Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin m)), Finset.card_fin]
    rw [hBNeg_rank] at hM_le
    exact hWPos_dim.symm.trans_le (hWPos_le_M.trans hM_le)

end ComplexPinching

section GeneralPinching

variable {𝕜 V : Type*} [RCLike 𝕜] [Fintype V] [DecidableEq V]

private lemma card_eigenvalues_eq_of_ringHom_real_or_complex
    {B : Matrix V V 𝕜} (hB : B.IsHermitian) {L : Type*} [RCLike L]
    (φ : 𝕜 →+* L) (hφ_star : ∀ x : 𝕜, φ (star x) = star (φ x))
    (hφ_real : ∀ r : ℝ, φ (r : 𝕜) = (r : L)) :
    ∃ hBφ : (B.map φ).IsHermitian, hBφ.eigenvalues = hB.eigenvalues := by
  have hBφ : (B.map φ).IsHermitian := by
    ext i j
    rw [Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.map_apply, ← hφ_star]
    exact congrArg φ (congrFun (congrFun hB.eq i) j)
  refine ⟨hBφ, ?_⟩
  have hchar : (B.map φ).charpoly =
      ∏ i : V, (Polynomial.X - Polynomial.C (hB.eigenvalues i : L)) := by
    rw [Matrix.charpoly_map, hB.charpoly_eq, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [hφ_real]
  have hroots : (B.map φ).charpoly.roots =
      Multiset.map (RCLike.ofReal ∘ hB.eigenvalues) Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hsort : List.ofFn hBφ.eigenvalues₀ = List.ofFn hB.eigenvalues₀ := by
    rw [← hBφ.sort_roots_charpoly_eq_eigenvalues₀, ← hB.sort_roots_charpoly_eq_eigenvalues₀,
      hroots, hB.roots_charpoly_eq_eigenvalues]
    simp [Multiset.map_map]
  have h0 : hBφ.eigenvalues₀ = hB.eigenvalues₀ := List.ofFn_injective hsort
  ext i
  exact congrFun h0 _

/-- **Elphick–Wocjan Hermitian pinching inequality (positive inertia bound)**:
for a Hermitian matrix `B : Matrix V V 𝕜` over an `RCLike` scalar field `𝕜` and a partition
`col : V → Fin m` (`1 ≤ m`) such that `B u v = 0` whenever `col u = col v`, the number of
strictly positive eigenvalues of `B` is at most `(m - 1)` times the number of strictly negative
eigenvalues of `B`. -/
theorem IsHermitian.card_eigenvalues_pos_le_sub_one_mul_neg_of_eq_zero
    {B : Matrix V V 𝕜} (hB : B.IsHermitian) {m : ℕ} (hm : 1 ≤ m) (col : V → Fin m)
    (hzero : ∀ u v, col u = col v → B u v = 0) :
    #{i : V | 0 < hB.eigenvalues i} ≤ (m - 1) * #{i : V | hB.eigenvalues i < 0} := by
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI | hI
  · have hre : ∀ x : 𝕜, (RCLike.re x : 𝕜) = x := fun x ↦
      RCLike.ext (by simp) (by simp [RCLike.im_eq_zero hI])
    let Bℝ : Matrix V V ℝ := B.map RCLike.re
    have hBℝ : Bℝ.IsHermitian := by
      ext i j
      change RCLike.re (B j i) = RCLike.re (B i j)
      have hij := congrArg RCLike.re (hB.apply i j)
      rwa [RCLike.star_def, RCLike.conj_re] at hij
    have hB_eq : Bℝ.map (algebraMap ℝ 𝕜) = B := by
      ext i j
      simp [Bℝ, RCLike.algebraMap_eq_ofReal, hre]
    have heig : hBℝ.eigenvalues = hB.eigenvalues := by
      have h1 := hBℝ.eigenvalues_map_algebraMap_real (𝕜 := 𝕜)
      have h2 : (hBℝ.map_algebraMap_real (𝕜 := 𝕜)).eigenvalues = hB.eigenvalues := by
        congr! 2
      exact h1.symm.trans h2
    let Bℂ : Matrix V V ℂ := Bℝ.map (algebraMap ℝ ℂ)
    have hBℂ : Bℂ.IsHermitian := hBℝ.map_algebraMap_real
    have heigℂ : hBℂ.eigenvalues = hB.eigenvalues :=
      (hBℝ.eigenvalues_map_algebraMap_real (𝕜 := ℂ)).trans heig
    have hzeroℂ : ∀ u v, col u = col v → Bℂ u v = 0 := fun u v huv ↦ by
      simp [Bℂ, Bℝ, hzero u v huv]
    have hres := card_eigenvalues_pos_le_sub_one_mul_neg_complex hBℂ hm col hzeroℂ
    rwa [heigℂ] at hres
  · let φ : 𝕜 →+* ℂ :=
      { toFun := fun x ↦ ⟨RCLike.re x, RCLike.im x⟩
        map_one' := Complex.ext (by simp) (by simp)
        map_mul' := fun x y ↦ Complex.ext (by simp [RCLike.mul_re]) (by simp [RCLike.mul_im])
        map_zero' := Complex.ext (by simp) (by simp)
        map_add' := fun x y ↦ Complex.ext (by simp) (by simp) }
    have hφ_star : ∀ x : 𝕜, φ (star x) = star (φ x) := fun x ↦ by
      apply Complex.ext <;> simp [φ, RCLike.star_def]
    have hφ_real : ∀ r : ℝ, φ (r : 𝕜) = (r : ℂ) := fun r ↦ by
      apply Complex.ext <;> simp [φ]
    obtain ⟨hBφ, heigφ⟩ := card_eigenvalues_eq_of_ringHom_real_or_complex hB φ hφ_star hφ_real
    have hzeroφ : ∀ u v, col u = col v → (B.map φ) u v = 0 := fun u v huv ↦ by
      simp [hzero u v huv]
    have hres := card_eigenvalues_pos_le_sub_one_mul_neg_complex hBφ hm col hzeroφ
    rwa [heigφ] at hres

/-- **Elphick–Wocjan Hermitian pinching inequality (negative inertia bound)**:
for a Hermitian matrix `B : Matrix V V 𝕜` over an `RCLike` scalar field `𝕜` and a partition
`col : V → Fin m` (`1 ≤ m`) such that `B u v = 0` whenever `col u = col v`, the number of
strictly negative eigenvalues of `B` is at most `(m - 1)` times the number of strictly positive
eigenvalues of `B`. -/
theorem IsHermitian.card_eigenvalues_neg_le_sub_one_mul_pos_of_eq_zero
    {B : Matrix V V 𝕜} (hB : B.IsHermitian) {m : ℕ} (hm : 1 ≤ m) (col : V → Fin m)
    (hzero : ∀ u v, col u = col v → B u v = 0) :
    #{i : V | hB.eigenvalues i < 0} ≤ (m - 1) * #{i : V | 0 < hB.eigenvalues i} := by
  have hneg := hB.neg.card_eigenvalues_pos_le_sub_one_mul_neg_of_eq_zero hm col fun u v huv ↦ by
    simp [hzero u v huv]
  have h1 : #{i : V | 0 < hB.neg.eigenvalues i} = #{i : V | hB.eigenvalues i < 0} := by
    rw [← hB.neg.posInertia_def, hB.posInertia_neg, hB.negInertia_def]
  have h2 : #{i : V | hB.neg.eigenvalues i < 0} = #{i : V | 0 < hB.eigenvalues i} := by
    rw [← hB.neg.negInertia_def, hB.negInertia_neg, hB.posInertia_def]
  rwa [h1, h2] at hneg

end GeneralPinching

section InertiaPinching

variable {𝕜 V : Type*} [RCLike 𝕜] [Fintype V]

/-- Inertia-index form of the Elphick–Wocjan Hermitian pinching bound: `hB.posInertia ≤ (m - 1) *
hB.negInertia`. -/
theorem IsHermitian.posInertia_le_sub_one_mul_negInertia_of_eq_zero
    {B : Matrix V V 𝕜} (hB : B.IsHermitian) {m : ℕ} (hm : 1 ≤ m) (col : V → Fin m)
    (hzero : ∀ u v, col u = col v → B u v = 0) :
    hB.posInertia ≤ (m - 1) * hB.negInertia := by
  classical
  rw [hB.posInertia_def, hB.negInertia_def]
  exact hB.card_eigenvalues_pos_le_sub_one_mul_neg_of_eq_zero hm col hzero

/-- Inertia-index form of the Elphick–Wocjan Hermitian pinching bound: `hB.negInertia ≤ (m - 1) *
hB.posInertia`. -/
theorem IsHermitian.negInertia_le_sub_one_mul_posInertia_of_eq_zero
    {B : Matrix V V 𝕜} (hB : B.IsHermitian) {m : ℕ} (hm : 1 ≤ m) (col : V → Fin m)
    (hzero : ∀ u v, col u = col v → B u v = 0) :
    hB.negInertia ≤ (m - 1) * hB.posInertia := by
  classical
  rw [hB.posInertia_def, hB.negInertia_def]
  exact hB.card_eigenvalues_neg_le_sub_one_mul_pos_of_eq_zero hm col hzero

end InertiaPinching

end Matrix

/-! ### 2. Second Inertia-Type Bound for Distance-Power Chromatic Numbers -/

namespace SimpleGraph

section ChromaticBound

private lemma card_adjEigenvalues_eval_eq_card_aeval
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ[X])
    (P : ℝ → Prop) [DecidablePred P] :
    #{i : Fin (Fintype.card V) | P (p.eval (G.adjEigenvalues i))} =
      #{i : V | P ((G.isHermitian_adjMatrix_real.aeval p).eigenvalues i)} := by
  rw [G.adjEigenvalues_def,
    ← G.isHermitian_adjMatrix_real.card_eigenvalues_eq_card_eigenvalues₀ (fun x ↦ P (p.eval x)),
    Fintype.card_subtype,
    ← G.isHermitian_adjMatrix_real.card_eigenvalues_aeval p P]

private lemma aeval_adjMatrix_apply_eq_zero_of_coloring
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k m : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ k)
    (hdiag : ∀ u : V, (Polynomial.aeval (G.adjMatrix ℝ) p) u u = 0)
    (C : (G.graphPower k).Coloring (Fin m)) {u v : V} (huv : C u = C v) :
    (Polynomial.aeval (G.adjMatrix ℝ) p) u v = 0 := by
  by_cases heq : u = v
  · subst heq
    exact hdiag u
  · have hnadj : ¬ (G.graphPower k).Adj u v := fun hadj ↦ C.valid hadj huv
    rw [graphPower_adj, not_and, not_le] at hnadj
    exact G.aeval_adjMatrix_apply_eq_zero_of_lt_edist hp (hnadj heq)

/-- Integer positive-dominance inequality for an `m`-colorable distance power `G.graphPower k`:
if `p.natDegree ≤ k` and `p(A_G)` has zero diagonal, then
`#{i | 0 < p(λᵢ)} ≤ (m - 1) * #{i | p(λᵢ) < 0}`. -/
theorem card_adjEigenvalues_eval_pos_le_sub_one_mul_neg_of_colorable
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k m : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ k)
    (hdiag : ∀ u : V, (Polynomial.aeval (G.adjMatrix ℝ) p) u u = 0)
    (hc : (G.graphPower k).Colorable m) :
    #{i : Fin (Fintype.card V) | 0 < p.eval (G.adjEigenvalues i)} ≤
      (m - 1) * #{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) < 0} := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · obtain ⟨C⟩ := hc
    have hm : 1 ≤ m := Nat.succ_le_of_lt (Fin.pos (C (Classical.arbitrary V)))
    rw [card_adjEigenvalues_eval_eq_card_aeval G p (fun x ↦ 0 < x),
      card_adjEigenvalues_eval_eq_card_aeval G p (fun x ↦ x < 0)]
    exact (G.isHermitian_adjMatrix_real.aeval p).card_eigenvalues_pos_le_sub_one_mul_neg_of_eq_zero
      hm C fun u v huv ↦ aeval_adjMatrix_apply_eq_zero_of_coloring G hp hdiag C huv

/-- Integer negative-dominance inequality for an `m`-colorable distance power `G.graphPower k`:
if `p.natDegree ≤ k` and `p(A_G)` has zero diagonal, then
`#{i | p(λᵢ) < 0} ≤ (m - 1) * #{i | 0 < p(λᵢ)}`. -/
theorem card_adjEigenvalues_eval_neg_le_sub_one_mul_pos_of_colorable
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k m : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ k)
    (hdiag : ∀ u : V, (Polynomial.aeval (G.adjMatrix ℝ) p) u u = 0)
    (hc : (G.graphPower k).Colorable m) :
    #{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) < 0} ≤
      (m - 1) * #{i : Fin (Fintype.card V) | 0 < p.eval (G.adjEigenvalues i)} := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · obtain ⟨C⟩ := hc
    have hm : 1 ≤ m := Nat.succ_le_of_lt (Fin.pos (C (Classical.arbitrary V)))
    rw [card_adjEigenvalues_eval_eq_card_aeval G p (fun x ↦ x < 0),
      card_adjEigenvalues_eval_eq_card_aeval G p (fun x ↦ 0 < x)]
    exact (G.isHermitian_adjMatrix_real.aeval p).card_eigenvalues_neg_le_sub_one_mul_pos_of_eq_zero
      hm C fun u v huv ↦ aeval_adjMatrix_apply_eq_zero_of_coloring G hp hdiag C huv

/-- Integer positive-dominance inequality for `χ(G^(k))`:
`#{i | 0 < p(λᵢ)} ≤ (χ(G^(k)).toNat - 1) * #{i | p(λᵢ) < 0}`. -/
theorem card_adjEigenvalues_eval_pos_le_sub_one_mul_neg_of_diag_zero
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ k)
    (hdiag : ∀ u : V, (Polynomial.aeval (G.adjMatrix ℝ) p) u u = 0) :
    #{i : Fin (Fintype.card V) | 0 < p.eval (G.adjEigenvalues i)} ≤
      ((G.graphPower k).chromaticNumber.toNat - 1) *
        #{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) < 0} :=
  card_adjEigenvalues_eval_pos_le_sub_one_mul_neg_of_colorable G hp hdiag
    (G.graphPower k).colorable_chromaticNumber_of_fintype

/-- Integer negative-dominance inequality for `χ(G^(k))`:
`#{i | p(λᵢ) < 0} ≤ (χ(G^(k)).toNat - 1) * #{i | 0 < p(λᵢ)}`. -/
theorem card_adjEigenvalues_eval_neg_le_sub_one_mul_pos_of_diag_zero
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ k)
    (hdiag : ∀ u : V, (Polynomial.aeval (G.adjMatrix ℝ) p) u u = 0) :
    #{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) < 0} ≤
      ((G.graphPower k).chromaticNumber.toNat - 1) *
        #{i : Fin (Fintype.card V) | 0 < p.eval (G.adjEigenvalues i)} :=
  card_adjEigenvalues_eval_neg_le_sub_one_mul_pos_of_colorable G hp hdiag
    (G.graphPower k).colorable_chromaticNumber_of_fintype

/-- **Abiad–Coutinho–Fiol–Nogueira–Srinivasan (2020) second inertia-type lower bound**:
for a finite nonempty simple graph `G` and real polynomial `p` of degree at most `k` with
`(p(A_G)) u u = 0` for all `u : V`, if `n_pos = #{i | 0 < p(λᵢ)} > 0` and
`n_neg = #{i | p(λᵢ) < 0} > 0`, then
`1 + max (n_neg / n_pos) (n_pos / n_neg) ≤ (G.graphPower k).chromaticNumber.toNat`. -/
theorem le_toNat_chromaticNumber_graphPower_of_diag_zero
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ k)
    (hdiag : ∀ u : V, (Polynomial.aeval (G.adjMatrix ℝ) p) u u = 0)
    (hpos : 0 < #{i : Fin (Fintype.card V) | 0 < p.eval (G.adjEigenvalues i)})
    (hneg : 0 < #{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) < 0}) :
    1 + max
      ((#{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) < 0} : ℝ) /
        (#{i : Fin (Fintype.card V) | 0 < p.eval (G.adjEigenvalues i)} : ℝ))
      ((#{i : Fin (Fintype.card V) | 0 < p.eval (G.adjEigenvalues i)} : ℝ) /
        (#{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) < 0} : ℝ)) ≤
      ((G.graphPower k).chromaticNumber.toNat : ℝ) := by
  obtain ⟨C⟩ := (G.graphPower k).colorable_chromaticNumber_of_fintype
  have hc_pos : 1 ≤ (G.graphPower k).chromaticNumber.toNat :=
    Nat.succ_le_of_lt (Fin.pos (C (Classical.arbitrary V)))
  have h1 := card_adjEigenvalues_eval_pos_le_sub_one_mul_neg_of_diag_zero G hp hdiag
  have h2 := card_adjEigenvalues_eval_neg_le_sub_one_mul_pos_of_diag_zero G hp hdiag
  have h1r : (#{i : Fin (Fintype.card V) | 0 < p.eval (G.adjEigenvalues i)} : ℝ) ≤
      (((G.graphPower k).chromaticNumber.toNat : ℝ) - 1) *
        (#{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) < 0} : ℝ) := by
    exact_mod_cast (by simpa [Nat.cast_sub hc_pos] using h1)
  have h2r : (#{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) < 0} : ℝ) ≤
      (((G.graphPower k).chromaticNumber.toNat : ℝ) - 1) *
        (#{i : Fin (Fintype.card V) | 0 < p.eval (G.adjEigenvalues i)} : ℝ) := by
    exact_mod_cast (by simpa [Nat.cast_sub hc_pos] using h2)
  have hpos_r : (0 : ℝ) < #{i : Fin (Fintype.card V) | 0 < p.eval (G.adjEigenvalues i)} :=
    Nat.cast_pos.mpr hpos
  have hneg_r : (0 : ℝ) < #{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) < 0} :=
    Nat.cast_pos.mpr hneg
  have hd1 : (#{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) < 0} : ℝ) /
      (#{i : Fin (Fintype.card V) | 0 < p.eval (G.adjEigenvalues i)} : ℝ) ≤
      ((G.graphPower k).chromaticNumber.toNat : ℝ) - 1 :=
    (div_le_iff₀ hpos_r).mpr h2r
  have hd2 : (#{i : Fin (Fintype.card V) | 0 < p.eval (G.adjEigenvalues i)} : ℝ) /
      (#{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) < 0} : ℝ) ≤
      ((G.graphPower k).chromaticNumber.toNat : ℝ) - 1 :=
    (div_le_iff₀ hneg_r).mpr h1r
  linarith [max_le hd1 hd2]

/-- Constant-diagonal specialization (covering $k$-partially walk-regular graphs): if `p(A_G)` has
constant diagonal and `∑ i, p(λᵢ) = 0`, then the second inertia-type lower bound on
`(G.graphPower k).chromaticNumber.toNat` holds. -/
theorem le_toNat_chromaticNumber_graphPower_of_const_diag
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ k)
    (hconst : ∀ u v : V,
      (Polynomial.aeval (G.adjMatrix ℝ) p) u u = (Polynomial.aeval (G.adjMatrix ℝ) p) v v)
    (hsum : ∑ i : Fin (Fintype.card V), p.eval (G.adjEigenvalues i) = 0)
    (hpos : 0 < #{i : Fin (Fintype.card V) | 0 < p.eval (G.adjEigenvalues i)})
    (hneg : 0 < #{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) < 0}) :
    1 + max
      ((#{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) < 0} : ℝ) /
        (#{i : Fin (Fintype.card V) | 0 < p.eval (G.adjEigenvalues i)} : ℝ))
      ((#{i : Fin (Fintype.card V) | 0 < p.eval (G.adjEigenvalues i)} : ℝ) /
        (#{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) < 0} : ℝ)) ≤
      ((G.graphPower k).chromaticNumber.toNat : ℝ) := by
  have hdiag : ∀ u : V, (Polynomial.aeval (G.adjMatrix ℝ) p) u u = 0 := by
    intro u
    let B := Polynomial.aeval (G.adjMatrix ℝ) p
    let hB := G.isHermitian_adjMatrix_real.aeval p
    have htr_eval : B.trace = ∑ i : Fin (Fintype.card V), p.eval (G.adjEigenvalues i) := by
      have hspec := G.isHermitian_adjMatrix_real.aeval_eq_conj_diagonal p
      have htr1 : B.trace = ∑ i : V, p.eval (G.isHermitian_adjMatrix_real.eigenvalues i) := by
        change (Polynomial.aeval (G.adjMatrix ℝ) p).trace = _
        rw [hspec, Matrix.trace_mul_cycle]
        have hunit : (G.isHermitian_adjMatrix_real.eigenvectorUnitary : Matrix V V ℝ)ᴴ *
            (G.isHermitian_adjMatrix_real.eigenvectorUnitary : Matrix V V ℝ) = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using
            Unitary.coe_star_mul_self G.isHermitian_adjMatrix_real.eigenvectorUnitary
        rw [hunit, Matrix.one_mul, Matrix.trace_diagonal]
        simp only [RCLike.ofReal_real_eq_id, id_eq]
      rw [htr1, G.adjEigenvalues_def]
      let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
      exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
    have htr_diag : B.trace = (Fintype.card V : ℝ) * B u u := by
      rw [Matrix.trace]
      have hdiag_eq : ∑ i : V, B.diag i = ∑ _i : V, B u u := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact hconst i u
      rw [hdiag_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hmul0 : (Fintype.card V : ℝ) * B u u = 0 := by rw [← htr_diag, htr_eval, hsum]
    have hcard0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact (mul_eq_zero.mp hmul0).resolve_left hcard0
  exact le_toNat_chromaticNumber_graphPower_of_diag_zero G hp hdiag hpos hneg

/-- **Elphick–Wocjan (2019) inertial lower bound on `G.chromaticNumber.toNat`** (`k = 1`,
`p = X`): if `G` has both strictly positive and strictly negative adjacency eigenvalues, then
`1 + max (n_neg / n_pos) (n_pos / n_neg) ≤ G.chromaticNumber.toNat`. -/
theorem le_toNat_chromaticNumber_of_adjEigenvalues
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hpos : 0 < #{i : Fin (Fintype.card V) | 0 < G.adjEigenvalues i})
    (hneg : 0 < #{i : Fin (Fintype.card V) | G.adjEigenvalues i < 0}) :
    1 + max
      ((#{i : Fin (Fintype.card V) | G.adjEigenvalues i < 0} : ℝ) /
        (#{i : Fin (Fintype.card V) | 0 < G.adjEigenvalues i} : ℝ))
      ((#{i : Fin (Fintype.card V) | 0 < G.adjEigenvalues i} : ℝ) /
        (#{i : Fin (Fintype.card V) | G.adjEigenvalues i < 0} : ℝ)) ≤
      (G.chromaticNumber.toNat : ℝ) := by
  have h1 := le_toNat_chromaticNumber_graphPower_of_diag_zero G (k := 1)
    (p := Polynomial.X) (by simp)
    (fun u ↦ by simp [adjMatrix_apply]) (by simpa using hpos) (by simpa using hneg)
  simpa [graphPower_one] using h1

private lemma card_adjEigenvalues_pos_and_neg_of_exists_adj
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hadj : ∃ u v : V, G.Adj u v) :
    0 < #{i : Fin (Fintype.card V) | 0 < G.adjEigenvalues i} ∧
      0 < #{i : Fin (Fintype.card V) | G.adjEigenvalues i < 0} := by
  let p : ℝ[X] := Polynomial.X ^ 2
  have htr2_pos : 0 < ∑ i : Fin (Fintype.card V), p.eval (G.adjEigenvalues i) := by
    let B := Polynomial.aeval (G.adjMatrix ℝ) p
    have htr_eval : B.trace = ∑ i : Fin (Fintype.card V), p.eval (G.adjEigenvalues i) := by
      have hspec := G.isHermitian_adjMatrix_real.aeval_eq_conj_diagonal p
      have htr1 : B.trace = ∑ i : V, p.eval (G.isHermitian_adjMatrix_real.eigenvalues i) := by
        change (Polynomial.aeval (G.adjMatrix ℝ) p).trace = _
        rw [hspec, Matrix.trace_mul_cycle]
        have hunit : (G.isHermitian_adjMatrix_real.eigenvectorUnitary : Matrix V V ℝ)ᴴ *
            (G.isHermitian_adjMatrix_real.eigenvectorUnitary : Matrix V V ℝ) = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using
            Unitary.coe_star_mul_self G.isHermitian_adjMatrix_real.eigenvectorUnitary
        rw [hunit, Matrix.one_mul, Matrix.trace_diagonal]
        simp only [RCLike.ofReal_real_eq_id, id_eq]
      rw [htr1, G.adjEigenvalues_def]
      let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
      exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
    rw [← htr_eval, Matrix.trace]
    have hB_eq : B = (G.adjMatrix ℝ) * (G.adjMatrix ℝ) := by simp [B, p, sq]
    rcases hadj with ⟨u, v, huv⟩
    have hdiag_nonneg : ∀ w : V, 0 ≤ B.diag w := fun w ↦ by
      rw [Matrix.diag_apply, hB_eq, Matrix.mul_apply]
      exact Finset.sum_nonneg fun z _ ↦ by simp only [adjMatrix_apply]; split_ifs <;> norm_num
    have hu_pos : 0 < B.diag u := by
      rw [Matrix.diag_apply, hB_eq, Matrix.mul_apply]
      have huv_symm : G.Adj v u := huv.symm
      have hv_term : (0 : ℝ) < (G.adjMatrix ℝ) u v * (G.adjMatrix ℝ) v u := by
        simp [adjMatrix_apply, huv, huv_symm]
      exact lt_of_lt_of_le hv_term (Finset.single_le_sum
        (f := fun z ↦ (G.adjMatrix ℝ) u z * (G.adjMatrix ℝ) z u)
        (fun z _ ↦ by simp only [adjMatrix_apply]; split_ifs <;> norm_num) (Finset.mem_univ v))
    exact lt_of_lt_of_le hu_pos
      (Finset.single_le_sum (fun w _ ↦ hdiag_nonneg w) (Finset.mem_univ u))
  have hex_ne : ∃ i : Fin (Fintype.card V), G.adjEigenvalues i ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : ∑ i : Fin (Fintype.card V), p.eval (G.adjEigenvalues i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [p, hall i]
    linarith
  obtain ⟨i₀, hi₀_ne⟩ := hex_ne
  have hpos : 0 < #{i : Fin (Fintype.card V) | 0 < G.adjEigenvalues i} := by
    by_contra hzero
    rw [Nat.not_lt, Nat.le_zero, Finset.card_eq_zero] at hzero
    have hle0 : ∀ i, G.adjEigenvalues i ≤ 0 := fun i ↦ by
      by_contra hlt; push Not at hlt
      exact Finset.notMem_empty i (hzero ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
    have hall0 : G.adjEigenvalues i₀ = 0 := neg_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ neg_nonneg.mpr (hle0 j)).mp
        (by rw [Finset.sum_neg_distrib, G.sum_adjEigenvalues_eq_zero, neg_zero])
        i₀ (Finset.mem_univ i₀))
    exact hi₀_ne hall0
  have hneg : 0 < #{i : Fin (Fintype.card V) | G.adjEigenvalues i < 0} := by
    by_contra hzero
    rw [Nat.not_lt, Nat.le_zero, Finset.card_eq_zero] at hzero
    have hge0 : ∀ i, 0 ≤ G.adjEigenvalues i := fun i ↦ by
      by_contra hlt; push Not at hlt
      exact Finset.notMem_empty i (hzero ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
    have hall0 : G.adjEigenvalues i₀ = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hge0 j).mp
        G.sum_adjEigenvalues_eq_zero i₀ (Finset.mem_univ i₀)
    exact hi₀_ne hall0
  exact ⟨hpos, hneg⟩

/-- **Elphick–Wocjan (2019) inertial lower bound on `G.chromaticNumber.toNat`** (`k = 1`,
`p = X`) for any finite graph `G` with at least one edge: both positive and negative adjacency
eigenvalue counts are strictly positive, and
`1 + max (n_neg / n_pos) (n_pos / n_neg) ≤ G.chromaticNumber.toNat`. -/
theorem le_toNat_chromaticNumber_of_exists_adj
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hadj : ∃ u v : V, G.Adj u v) :
    1 + max
      ((#{i : Fin (Fintype.card V) | G.adjEigenvalues i < 0} : ℝ) /
        (#{i : Fin (Fintype.card V) | 0 < G.adjEigenvalues i} : ℝ))
      ((#{i : Fin (Fintype.card V) | 0 < G.adjEigenvalues i} : ℝ) /
        (#{i : Fin (Fintype.card V) | G.adjEigenvalues i < 0} : ℝ)) ≤
      (G.chromaticNumber.toNat : ℝ) := by
  have : Nonempty V := let ⟨u, _, _⟩ := hadj; ⟨u⟩
  obtain ⟨hpos, hneg⟩ := card_adjEigenvalues_pos_and_neg_of_exists_adj G hadj
  exact le_toNat_chromaticNumber_of_adjEigenvalues G hpos hneg

end ChromaticBound

/-! ### 3. Concrete Sharpness Witnesses (`K₃` for `k = 1`, `C₄` for `k = 2`) -/

section Witnesses

private lemma card_adjEigenvalues_filter_eq_of_roots
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : Multiset ℝ}
    (hr : ((G.adjMatrix ℝ).charpoly).roots = r)
    (P : ℝ → Prop) [DecidablePred P] :
    #{i : Fin (Fintype.card V) | P (G.adjEigenvalues i)} = (Multiset.filter P r).card := by
  rw [← hr, G.roots_charpoly_adjMatrix_real, Multiset.filter_map, Multiset.card_map,
    Finset.card_def, Finset.filter_val]
  rfl

private lemma cycleGraph_four_adj_iff (i j : Fin 4) :
    (cycleGraph 4).Adj i j ↔ (i.val + j.val) % 2 = 1 := by
  fin_cases i <;> fin_cases j <;> decide

private lemma cycleGraph_four_adjMatrix_apply (i j : Fin 4) :
    (cycleGraph 4).adjMatrix ℝ i j = if (i.val + j.val) % 2 = 1 then 1 else 0 := by
  by_cases h1 : (cycleGraph 4).Adj i j
  · have h2 := (cycleGraph_four_adj_iff i j).mp h1
    simp [adjMatrix_apply, h1, h2]
  · have h2 : (i.val + j.val) % 2 ≠ 1 := fun h ↦ h1 ((cycleGraph_four_adj_iff i j).mpr h)
    simp [adjMatrix_apply, h1, h2]

/-- Concrete `[Nontrivial]` sharpness witness for `k = 1` on
$K_3 = \mathrm{completeGraph}\;(\mathrm{Fin}\;3)$: taking $p(X) = X$ gives $n_{\mathrm{pos}} = 1$,
$n_{\mathrm{neg}} = 2$, and the Elphick–Wocjan bound equals the exact chromatic number
$1 + \max(2/1, 1/2) = 3 = \chi(K_3^{(1)})$. -/
theorem completeGraph_fin_three_second_inertia_bound :
    let G := completeGraph (Fin 3)
    let p : ℝ[X] := Polynomial.X
    p.natDegree ≤ 1 ∧
      (∀ u : Fin 3, (Polynomial.aeval (G.adjMatrix ℝ) p) u u = 0) ∧
      #{i : Fin (Fintype.card (Fin 3)) | 0 < p.eval (G.adjEigenvalues i)} = 1 ∧
      #{i : Fin (Fintype.card (Fin 3)) | p.eval (G.adjEigenvalues i) < 0} = 2 ∧
      (G.graphPower 1).chromaticNumber.toNat = 3 ∧
      1 + max
        ((#{i : Fin (Fintype.card (Fin 3)) | p.eval (G.adjEigenvalues i) < 0} : ℝ) /
          (#{i : Fin (Fintype.card (Fin 3)) | 0 < p.eval (G.adjEigenvalues i)} : ℝ))
        ((#{i : Fin (Fintype.card (Fin 3)) | 0 < p.eval (G.adjEigenvalues i)} : ℝ) /
          (#{i : Fin (Fintype.card (Fin 3)) | p.eval (G.adjEigenvalues i) < 0} : ℝ)) =
        (((G.graphPower 1).chromaticNumber.toNat : ℕ) : ℝ) := by
  dsimp only
  have hchar : ((completeGraph (Fin 3)).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C (-1)) ^ 2 := by
    have hsig : (completeGraph (Fin 3)).signedAdjCharpoly ℝ =
        -Polynomial.X ^ 3 + 3 * Polynomial.X + 2 := by
      have hmap := (completeGraph (Fin 3)).signedAdjCharpoly_map (Int.castRingHom ℝ)
      rw [signedAdjCharpoly_completeGraph_fin_three] at hmap
      simpa using hmap.symm
    rw [(completeGraph (Fin 3)).charpoly_adjMatrix_eq_neg_one_pow_mul_signedAdjCharpoly ℝ, hsig,
      Fintype.card_fin]
    simp only [map_ofNat, map_neg, map_one]
    ring
  have hroots : ((completeGraph (Fin 3)).adjMatrix ℝ).charpoly.roots =
      ({2, -1, -1} : Multiset ℝ) := by
    rw [hchar, Polynomial.roots_mul, Polynomial.roots_X_sub_C, Polynomial.roots_pow,
      Polynomial.roots_X_sub_C]
    · simp only [Multiset.insert_eq_cons, two_nsmul, Multiset.singleton_add]
    · exact mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero _))
  have hpos : #{i : Fin (Fintype.card (Fin 3)) |
      0 < Polynomial.X.eval ((completeGraph (Fin 3)).adjEigenvalues i)} = 1 := by
    rw [card_adjEigenvalues_filter_eq_of_roots (completeGraph (Fin 3)) hroots
      (fun x ↦ 0 < Polynomial.eval x Polynomial.X)]
    have hlt2 : (0 : ℝ) < 2 := by norm_num
    have hlt1 : ¬ (0 : ℝ) < -1 := by norm_num
    simp [Multiset.insert_eq_cons, Multiset.filter_singleton, hlt2, hlt1]
  have hneg : #{i : Fin (Fintype.card (Fin 3)) |
      Polynomial.X.eval ((completeGraph (Fin 3)).adjEigenvalues i) < 0} = 2 := by
    rw [card_adjEigenvalues_filter_eq_of_roots (completeGraph (Fin 3)) hroots
      (fun x ↦ Polynomial.eval x Polynomial.X < 0)]
    have hgt2 : ¬ (2 : ℝ) < 0 := by norm_num
    have hlt1 : (-1 : ℝ) < 0 := by norm_num
    simp [Multiset.insert_eq_cons, Multiset.filter_singleton, hgt2, hlt1]
  have hchi : ((completeGraph (Fin 3)).graphPower 1).chromaticNumber.toNat = 3 := by
    rw [graphPower_one]
    change (⊤ : SimpleGraph (Fin 3)).chromaticNumber.toNat = 3
    rw [chromaticNumber_top, Fintype.card_fin]
    simp
  refine ⟨by simp, fun u ↦ by simp, hpos, hneg, hchi, ?_⟩
  rw [hpos, hneg, hchi]
  norm_num

/-- Concrete `[Nontrivial]` sharpness witness for `k = 2` on $C_4 = \mathrm{cycleGraph}\;4$:
with $p(X) = X^2 + 2X - 2$, we have $\deg p \le 2$, $(p(A_{C_4}))_{uu} = 0$,
$n_{\mathrm{pos}} = 1$, $n_{\mathrm{neg}} = 3$, and the Abiad–Coutinho–Fiol–Nogueira–Srinivasan
second inertia-type bound achieves exact equality
$1 + \max(3/1, 1/3) = 4 = \chi(C_4^{(2)})$. -/
theorem cycleGraph_four_second_inertia_bound :
    let G := cycleGraph 4
    let p : ℝ[X] := Polynomial.X ^ 2 + 2 * Polynomial.X - 2
    p.natDegree ≤ 2 ∧
      (∀ u : Fin 4, (Polynomial.aeval (G.adjMatrix ℝ) p) u u = 0) ∧
      #{i : Fin (Fintype.card (Fin 4)) | 0 < p.eval (G.adjEigenvalues i)} = 1 ∧
      #{i : Fin (Fintype.card (Fin 4)) | p.eval (G.adjEigenvalues i) < 0} = 3 ∧
      (G.graphPower 2).chromaticNumber.toNat = 4 ∧
      1 + max
        ((#{i : Fin (Fintype.card (Fin 4)) | p.eval (G.adjEigenvalues i) < 0} : ℝ) /
          (#{i : Fin (Fintype.card (Fin 4)) | 0 < p.eval (G.adjEigenvalues i)} : ℝ))
        ((#{i : Fin (Fintype.card (Fin 4)) | 0 < p.eval (G.adjEigenvalues i)} : ℝ) /
          (#{i : Fin (Fintype.card (Fin 4)) | p.eval (G.adjEigenvalues i) < 0} : ℝ)) =
        (((G.graphPower 2).chromaticNumber.toNat : ℕ) : ℝ) := by
  dsimp only
  let G := cycleGraph 4
  let p : ℝ[X] := Polynomial.X ^ 2 + 2 * Polynomial.X - 2
  have hdeg : p.natDegree ≤ 2 := by
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    exact max_le ((Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
      ((Polynomial.natDegree_mul_le).trans (by simp)))) (by simp)
  have hdiag : ∀ u : Fin 4, (Polynomial.aeval (G.adjMatrix ℝ) p) u u = 0 := by
    intro u
    have h2 : (2 : Matrix (Fin 4) (Fin 4) ℝ) = (2 : ℝ) • 1 := by
      rw [← one_add_one_eq_two, two_smul]
    have haeval : Polynomial.aeval (G.adjMatrix ℝ) p =
        (G.adjMatrix ℝ) ^ 2 + (2 : ℝ) • G.adjMatrix ℝ - (2 : ℝ) • 1 := by
      simp only [p, map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X, map_ofNat, h2,
        smul_mul_assoc, one_mul]
    rw [haeval]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      ↓reduceIte, smul_eq_mul, mul_one, sq, Matrix.mul_apply, Fin.sum_univ_four,
      G, cycleGraph_four_adjMatrix_apply]
    fin_cases u <;> norm_num
  have hchar : (G.adjMatrix ℝ).charpoly =
      Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C (-2)) := by
    have hM (i j : Fin 4) : (G.adjMatrix ℝ).charmatrix i j =
        if i = j then Polynomial.X else if (i.val + j.val) % 2 = 1 then -1 else 0 := by
      by_cases hij : i = j
      · subst hij; simp [Matrix.charmatrix_apply_eq]
      · simp only [Matrix.charmatrix_apply_ne _ _ _ hij]
        change -Polynomial.C ((cycleGraph 4).adjMatrix ℝ i j) = _
        rw [cycleGraph_four_adjMatrix_apply]
        split_ifs <;> norm_num
    rw [Matrix.charpoly, Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Matrix.submatrix_apply, Matrix.det_fin_three, hM, Fin.ext_iff,
      Fin.succAbove, Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
    norm_num
    simp only [map_ofNat]
    ring
  have hroots : (G.adjMatrix ℝ).charpoly.roots = ({0, 0, 2, -2} : Multiset ℝ) := by
    rw [hchar, Polynomial.roots_mul, Polynomial.roots_mul, Polynomial.roots_pow,
      Polynomial.roots_X, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    · simp only [Multiset.insert_eq_cons, two_nsmul, Multiset.singleton_add]
      rfl
    · exact mul_ne_zero (pow_ne_zero 2 Polynomial.X_ne_zero) (Polynomial.X_sub_C_ne_zero _)
    · exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 Polynomial.X_ne_zero)
        (Polynomial.X_sub_C_ne_zero _)) (Polynomial.X_sub_C_ne_zero _)
  have hpos : #{i : Fin (Fintype.card (Fin 4)) | 0 < p.eval (G.adjEigenvalues i)} = 1 := by
    rw [card_adjEigenvalues_filter_eq_of_roots G hroots (fun x ↦ 0 < p.eval x)]
    have h0 : ¬ (0 : ℝ) < p.eval 0 := by norm_num [p]
    have h2 : (0 : ℝ) < p.eval 2 := by norm_num [p]
    have hn2 : ¬ (0 : ℝ) < p.eval (-2) := by norm_num [p]
    simp [Multiset.insert_eq_cons, Multiset.filter_singleton, h0, h2, hn2]
  have hneg : #{i : Fin (Fintype.card (Fin 4)) | p.eval (G.adjEigenvalues i) < 0} = 3 := by
    rw [card_adjEigenvalues_filter_eq_of_roots G hroots (fun x ↦ p.eval x < 0)]
    have h0 : p.eval 0 < 0 := by norm_num [p]
    have h2 : ¬ p.eval 2 < 0 := by norm_num [p]
    have hn2 : p.eval (-2) < 0 := by norm_num [p]
    simp [Multiset.insert_eq_cons, Multiset.filter_singleton, h0, h2, hn2]
  have htop : G.graphPower 2 = ⊤ := by
    ext u v
    rw [graphPower_adj, top_adj, and_iff_left_iff_imp]
    intro _
    have hadj_succ : ∀ w : Fin 4, G.Adj w (w + 1) := fun w ↦ by
      rw [cycleGraph_adj]
      right
      exact add_sub_cancel_left w 1
    have hdiff : ∃ d : Fin 4, v = u + d := ⟨v - u, (add_sub_cancel u v).symm⟩
    obtain ⟨d, rfl⟩ := hdiff
    fin_cases d
    · simp
    · exact (edist_eq_one_iff_adj.mpr (hadj_succ u)).le.trans (by norm_num)
    · calc G.edist u (u + 2)
          ≤ G.edist u (u + 1) + G.edist (u + 1) (u + 2) := G.edist_triangle
        _ = 1 + 1 := by
          have h1 : G.Adj u (u + 1) := hadj_succ u
          have h2 : G.Adj (u + 1) (u + 2) := by
            rw [show (u + 2 : Fin 4) = u + 1 + 1 from (add_assoc u 1 1).symm]
            exact hadj_succ (u + 1)
          rw [edist_eq_one_iff_adj.mpr h1, edist_eq_one_iff_adj.mpr h2]
        _ = 2 := one_add_one_eq_two
    · have hadj3 : G.Adj u (u + 3) := by
        rw [cycleGraph_adj]
        left
        rw [show u - (u + 3) = -3 by rw [sub_add_eq_sub_sub, sub_self, zero_sub]]
        decide
      exact (edist_eq_one_iff_adj.mpr hadj3).le.trans (by norm_num)
  have hchi : (G.graphPower 2).chromaticNumber.toNat = 4 := by
    rw [htop, chromaticNumber_top, Fintype.card_fin]
    simp
  refine ⟨hdeg, hdiag, hpos, hneg, hchi, ?_⟩
  rw [hpos, hneg, hchi]
  norm_num

end Witnesses

end SimpleGraph
