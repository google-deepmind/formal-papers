module

public import PaperLib.Analysis.Convex.Majorization
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.Charpoly.Quotient
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Quadratic Hermitian Pencil Root Majorization and Exponential-Sum Positivity

This module develops multiplicative root majorization for quadratic Hermitian matrix pencils
whose constant term is an isometric compression of a diagonal real matrix squared, and applies
it to derive Kristiansen's power-sum and exponential-sum nonnegativity inequalities for rational
Stieltjes-type polynomials of degree two in the denominator.

## Main Definitions and Results

- `Matrix.rationalStieltjesTwoPoly`: numerator polynomial of
  $\sum_{k} p_k / (z - q_k)^2$.
- `Matrix.eq_zero_of_conjTranspose_mul_eq_mul_of_upperTriangular`: uniqueness of the trivial
  solution to $T^* M = M T$ when $T$ is upper triangular with strictly positive imaginary diagonal.
- `Matrix.exists_basis_toMatrix_upperTriangular`: upper-triangularization of an endomorphism
  over $\mathbb{C}$ whose characteristic polynomial splits with prescribed root ordering.
- `Matrix.sum_pow_le_of_prod_le`: Weyl-type power-sum inequality from prefix-product domination.
- `Matrix.prod_norm_roots_quadraticPencil_le`: multiplicative majorization of upper-half-plane
  pencil roots by the decreasing rearrangement of $|q|$.
- `Matrix.exists_isometry_charpoly_eq_rationalStieltjesTwoPoly`: realization of
  `Matrix.rationalStieltjesTwoPoly` as the characteristic polynomial of a companion pencil.
- `Matrix.exists_upperHalfPlane_roots_rationalStieltjesTwoPoly`: conjugate-pair factorization of
  `Matrix.rationalStieltjesTwoPoly` with roots in the open upper half-plane.
- `Matrix.two_mul_sum_pow_sub_sum_roots_pow_nonneg`: nonnegativity of the power-sum difference.
- `Matrix.two_mul_sum_exp_neg_sub_sum_exp_roots_nonneg`: Kristiansen exponential-sum inequality.

All results are proved under standard Lean axioms.

## References

* Christian Berg, *A complete Bernstein function related to the fractal dimension of Pascal's
  pyramid modulo a prime*, arXiv:2402.08378 (2024) (source licensed under CC BY 4.0).
-/

open scoped Matrix ComplexOrder

namespace Matrix

public section

/-- The numerator polynomial of the second-order Stieltjes rational function
$\sum_{k} p_k / (z - q_k)^2$, namely
$\sum_{k} p_k \prod_{j \neq k} (X - q_j)^2 \in \mathbb{C}[X]$. -/
noncomputable def rationalStieltjesTwoPoly {n : ℕ} (q p : Fin n → ℝ) : Polynomial ℂ :=
  ∑ k : Fin n, Polynomial.C (p k : ℂ) *
    ∏ j ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (q j : ℂ)) ^ 2

/-- Definitional expansion of `Matrix.rationalStieltjesTwoPoly`. -/
theorem rationalStieltjesTwoPoly_def {n : ℕ} (q p : Fin n → ℝ) :
    rationalStieltjesTwoPoly q p =
      ∑ k : Fin n, Polynomial.C (p k : ℂ) *
        ∏ j ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (q j : ℂ)) ^ 2 := by
  rfl

/-- Pointwise evaluation of `Matrix.rationalStieltjesTwoPoly`. -/
@[simp]
theorem rationalStieltjesTwoPoly_eval {n : ℕ} (q p : Fin n → ℝ) (z : ℂ) :
    (rationalStieltjesTwoPoly q p).eval z =
      ∑ k : Fin n, (p k : ℂ) *
        ∏ j ∈ Finset.univ.erase k, (z - (q j : ℂ)) ^ 2 := by
  rw [rationalStieltjesTwoPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Polynomial.eval_prod]

/-- If `T` is upper triangular with strictly positive imaginary parts on its diagonal and
`Tᴴ * M = M * T`, then `M = 0`. -/
theorem eq_zero_of_conjTranspose_mul_eq_mul_of_upperTriangular {r : ℕ}
    {T M : Matrix (Fin r) (Fin r) ℂ}
    (hT : ∀ i j : Fin r, j < i → T i j = 0)
    (him : ∀ i : Fin r, 0 < (T i i).im) (h : Tᴴ * M = M * T) : M = 0 := by
  have haux : ∀ s : ℕ, ∀ i j : Fin r, i.val + j.val = s → M i j = 0 := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro i j hij
      have hentry : (Tᴴ * M) i j = (M * T) i j := congrFun (congrFun h i) j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hentry
      have hlhs : ∑ k : Fin r, star (T k i) * M k j = star (T i i) * M i j := by
        refine Finset.sum_eq_single i (fun k _ hki ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)
        rcases lt_or_gt_of_ne hki with hlt | hgt
        · rw [ih (k.val + j.val) (by omega) k j rfl, mul_zero]
        · rw [hT k i hgt, star_zero, zero_mul]
      have hrhs : ∑ l : Fin r, M i l * T l j = M i j * T j j := by
        refine Finset.sum_eq_single j (fun l _ hlj ↦ ?_) (fun hj ↦ absurd (Finset.mem_univ j) hj)
        rcases lt_or_gt_of_ne hlj with hlt | hgt
        · rw [ih (i.val + l.val) (by omega) i l rfl, zero_mul]
        · rw [hT l j hgt, mul_zero]
      rw [hlhs, hrhs] at hentry
      have hmul : (star (T i i) - T j j) * M i j = 0 := by
        rw [sub_mul, hentry, mul_comm, sub_self]
      have hne : star (T i i) - T j j ≠ 0 := by
        intro h0
        have him0 := congrArg Complex.im h0
        simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.zero_im] at him0
        linarith [him i, him j]
      exact (mul_eq_zero.mp hmul).resolve_left hne
  ext i j
  exact haux (i.val + j.val) i j rfl

/-- Any complex linear endomorphism whose characteristic polynomial splits as
$\prod_{j} (X - w_j)$ admits a basis in which its matrix is upper triangular with diagonal
entries `w`. -/
theorem exists_basis_toMatrix_upperTriangular {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {r : ℕ} (f : V →ₗ[ℂ] V) (w : Fin r → ℂ)
    (hchar : f.charpoly = ∏ j : Fin r, (Polynomial.X - Polynomial.C (w j))) :
    ∃ b : Module.Basis (Fin r) ℂ V,
      (∀ i j : Fin r, j < i → LinearMap.toMatrix b b f i j = 0) ∧
      (∀ i : Fin r, LinearMap.toMatrix b b f i i = w i) := by
  induction r generalizing V with
  | zero =>
    have hdeg : Module.finrank ℂ V = 0 := by
      have h1 := f.charpoly_natDegree
      rw [hchar] at h1
      simpa using h1.symm
    have : Subsingleton V := Module.finrank_zero_iff.mp hdeg
    exact ⟨Module.Basis.empty V, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ r ih =>
    have hfinrank : Module.finrank ℂ V = r + 1 := by
      have h1 := f.charpoly_natDegree
      rw [hchar, Polynomial.natDegree_prod_of_monic _ _ (fun j _ ↦ Polynomial.monic_X_sub_C (w j))]
        at h1
      simpa [Polynomial.natDegree_X_sub_C] using h1.symm
    have hroot : f.charpoly.IsRoot (w 0) := by
      rw [Polynomial.IsRoot, hchar, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ 0) (by simp)
    obtain ⟨e₀, he₀⟩ :=
      ((Module.End.hasEigenvalue_iff_isRoot_charpoly f (w 0)).mpr hroot).exists_hasEigenvector
    have he₀_ne : e₀ ≠ 0 := he₀.2
    have hfe₀ : f e₀ = w 0 • e₀ := he₀.apply_eq_smul
    let W : Submodule ℂ V := Submodule.span ℂ {e₀}
    have hW : W ≤ W.comap f := by
      intro x hx
      rw [Submodule.mem_comap]
      rw [Submodule.mem_span_singleton] at hx ⊢
      obtain ⟨c, rfl⟩ := hx
      exact ⟨c * w 0, by rw [map_smul, hfe₀, smul_smul]⟩
    have hsplit := LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ (W := W) (f := f) hW
    have hW_char : (f.restrict hW).charpoly = Polynomial.X - Polynomial.C (w 0) := by
      have hli : LinearIndependent ℂ (fun _ : Fin 1 ↦ (⟨e₀, Submodule.subset_span rfl⟩ : W)) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg i
        rw [Fin.sum_univ_one] at hg
        have h0 : g 0 = 0 := (smul_eq_zero.mp (congrArg Subtype.val hg)).resolve_right he₀_ne
        simpa [Fin.eq_zero i] using h0
      have hspan : ⊤ ≤ Submodule.span ℂ (Set.range (fun _ : Fin 1 ↦
          (⟨e₀, Submodule.subset_span rfl⟩ : W))) := by
        intro x _
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp x.property
        rw [Submodule.mem_span_range_iff_exists_fun]
        exact ⟨fun _ ↦ c, Subtype.ext (by simpa using hc)⟩
      let bW : Module.Basis (Fin 1) ℂ W := Module.Basis.mk hli hspan
      rw [← LinearMap.charpoly_toMatrix (f.restrict hW) bW]
      have hmat : LinearMap.toMatrix bW bW (f.restrict hW) = Matrix.of (fun _ _ ↦ w 0) := by
        ext i j
        rw [Fin.eq_zero i, Fin.eq_zero j, LinearMap.toMatrix_apply]
        have hbW0 : (bW 0).val = e₀ := by simp [bW]
        have hact : (f.restrict hW) (bW 0) = w 0 • bW 0 := by
          apply Subtype.ext
          change f (bW 0).val = w 0 • (bW 0).val
          rw [hbW0, hfe₀]
        rw [hact, map_smul, bW.repr_self]
        simp
      rw [hmat, Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_one]
      simp [Matrix.scalar_apply]
    have hq_char : (W.mapQ W f hW).charpoly =
        ∏ j : Fin r, (Polynomial.X - Polynomial.C (w j.succ)) := by
      rw [hchar, Fin.prod_univ_succ, hW_char] at hsplit
      exact mul_left_cancel₀ (Polynomial.monic_X_sub_C (w 0)).ne_zero hsplit.symm
    obtain ⟨b', hb'_tri, hb'_diag⟩ := ih (W.mapQ W f hW) (fun j ↦ w j.succ) hq_char
    choose u hu using fun j : Fin r ↦ Submodule.Quotient.mk_surjective W (b' j)
    have hmkQ_e0 : W.mkQ e₀ = 0 :=
      LinearMap.mem_ker.mp (by rw [Submodule.ker_mkQ]; exact Submodule.subset_span rfl)
    have hmkQ_u : ∀ j : Fin r, W.mkQ (u j) = b' j := fun j ↦ hu j
    let v : Fin (r + 1) → V := Fin.cons e₀ u
    have hv_li : LinearIndependent ℂ v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hq0 : ∑ j : Fin r, c j.succ • b' j = 0 := by
        have hmq := congrArg W.mkQ hc
        rw [map_sum, map_zero, Fin.sum_univ_succ] at hmq
        have he₀_q : W.mkQ (c 0 • v 0) = 0 := by
          rw [map_smul, show v 0 = e₀ from rfl, hmkQ_e0, smul_zero]
        rw [he₀_q, zero_add] at hmq
        simpa [v, map_smul, hmkQ_u] using hmq
      have hc_succ : ∀ j : Fin r, c j.succ = 0 :=
        Fintype.linearIndependent_iff.mp b'.linearIndependent _ hq0
      have hc0 : c 0 = 0 := by
        rw [Fin.sum_univ_succ] at hc
        have htail : ∑ j : Fin r, c j.succ • v j.succ = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by rw [hc_succ j, zero_smul]
        rw [htail, add_zero] at hc
        exact (smul_eq_zero.mp hc).resolve_right he₀_ne
      exact Fin.cases hc0 hc_succ
    let b : Module.Basis (Fin (r + 1)) ℂ V :=
      basisOfLinearIndependentOfCardEqFinrank hv_li (by simp [hfinrank])
    have hb_eq : ∀ i, b i = v i := fun i ↦ by simp [b]
    have hmat_col0 : ∀ i : Fin (r + 1),
        LinearMap.toMatrix b b f i 0 = if i = 0 then w 0 else 0 := fun i ↦ by
      rw [LinearMap.toMatrix_apply, hb_eq 0]
      change b.repr (f e₀) i = _
      rw [hfe₀, show e₀ = b 0 from (hb_eq 0).symm, map_smul, b.repr_self]
      simp [Finsupp.single_apply]
    have hmat_succ : ∀ k j : Fin r,
        LinearMap.toMatrix b b f k.succ j.succ =
          LinearMap.toMatrix b' b' (W.mapQ W f hW) k j := fun k j ↦ by
      have hdecomp : f (b j.succ) = ∑ i : Fin (r + 1), LinearMap.toMatrix b b f i j.succ • b i := by
        conv_lhs => rw [← b.sum_repr (f (b j.succ))]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [LinearMap.toMatrix_apply]
      have hq_eq : (W.mapQ W f hW) (b' j) =
          ∑ i : Fin r, LinearMap.toMatrix b b f i.succ j.succ • b' i := by
        have h1 : W.mkQ (f (b j.succ)) = (W.mapQ W f hW) (b' j) := by
          rw [hb_eq j.succ]; change W.mkQ (f (u j)) = (W.mapQ W f hW) (b' j)
          rw [← hu j, Submodule.mapQ_apply]; rfl
        rw [← h1, hdecomp, map_sum, Fin.sum_univ_succ]
        have h0 : W.mkQ (LinearMap.toMatrix b b f 0 j.succ • b 0) = 0 := by
          rw [map_smul, hb_eq 0]; change _ • W.mkQ e₀ = 0; rw [hmkQ_e0, smul_zero]
        rw [h0, zero_add]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, hb_eq i.succ]; change _ • W.mkQ (u i) = _; rw [hmkQ_u i]
      symm
      rw [LinearMap.toMatrix_apply, hq_eq, map_sum]
      simp [map_smul, Finsupp.single_apply]
    refine ⟨b, fun i j ↦ ?_, fun i ↦ ?_⟩
    · refine Fin.cases (fun hji ↦ ?_) (fun j' ↦ ?_) j
      · rw [hmat_col0 i, ite_eq_right_iff.mpr (fun h ↦ absurd h (ne_of_gt hji))]
      · refine Fin.cases (fun hji ↦ absurd hji (Fin.not_lt_zero _)) (fun i' hji ↦ ?_) i
        rw [hmat_succ i' j']
        exact hb'_tri i' j' (Fin.succ_lt_succ_iff.mp hji)
    · exact Fin.cases (by simp [hmat_col0]) (fun i' ↦ by rw [hmat_succ i' i']; exact hb'_diag i') i

/-- Power-sum domination from prefix-product domination of positive antitone tuples. -/
theorem sum_pow_le_of_prod_le {r : ℕ} {a b : Fin r → ℝ} (ha_anti : Antitone a)
    (hb_anti : Antitone b) (ha_pos : ∀ i, 0 < a i) (hb_pos : ∀ i, 0 < b i)
    (hprod : ∀ k : ℕ, ∏ i ∈ Finset.univ.filter (fun j : Fin r ↦ j.val < k), a i ≤
      ∏ i ∈ Finset.univ.filter (fun j : Fin r ↦ j.val < k), b i)
    {N : ℕ} (hN : 1 ≤ N) :
    ∑ i : Fin r, a i ^ N ≤ ∑ i : Fin r, b i ^ N := by
  let x : Fin r → ℝ := fun i ↦ Real.log (a i)
  let y : Fin r → ℝ := fun i ↦ Real.log (b i)
  have hx_anti : Antitone x := fun _ j hij ↦ Real.log_le_log (ha_pos j) (ha_anti hij)
  have hy_anti : Antitone y := fun _ j hij ↦ Real.log_le_log (hb_pos j) (hb_anti hij)
  have hwsm : TauCeti.WeaklySubmajorizedBy x y := by
    rw [TauCeti.weaklySubmajorizedBy_iff, TauCeti.decSort_eq_self_of_antitone hx_anti,
      TauCeti.decSort_eq_self_of_antitone hy_anti]
    intro k
    rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def,
      ← Real.log_prod (fun i _ ↦ (ha_pos i).ne'), ← Real.log_prod (fun i _ ↦ (hb_pos i).ne')]
    exact Real.log_le_log (Finset.prod_pos fun i _ ↦ ha_pos i) (hprod k)
  let f : ℝ → ℝ := fun t ↦ Real.exp ((N : ℝ) * t)
  have hf_conv : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, fun u _ v _ s t hs ht hst ↦ ?_⟩
    have hlin : (N : ℝ) * (s * u + t * v) = s * ((N : ℝ) * u) + t * ((N : ℝ) * v) := by ring
    simpa [f, smul_eq_mul, hlin] using convexOn_exp.2 (Set.mem_univ ((N : ℝ) * u))
      (Set.mem_univ ((N : ℝ) * v)) hs ht hst
  have hf_mono : MonotoneOn f Set.univ := fun _ _ _ _ huv ↦
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left huv (Nat.cast_pos.mpr hN).le)
  have hsum := (hwsm.comp_convexOn_mono hf_conv hf_mono (fun _ ↦ Set.mem_univ _)
    (fun _ ↦ Set.mem_univ _)).sum_le
  have hfx : ∀ i : Fin r, f (x i) = a i ^ N := fun i ↦ by
    dsimp [f, x]; rw [mul_comm, Real.exp_mul, Real.exp_log (ha_pos i), Real.rpow_natCast]
  have hfy : ∀ i : Fin r, f (y i) = b i ^ N := fun i ↦ by
    dsimp [f, y]; rw [mul_comm, Real.exp_mul, Real.exp_log (hb_pos i), Real.rpow_natCast]
  simpa [Function.comp_def, hfx, hfy] using hsum

private theorem prod_abs_submatrix_le_prod_decSort {n r : ℕ} (hrn : r ≤ n)
    (q : Fin n → ℝ) (e : Fin r ↪o Fin n) :
    ∏ i : Fin r, |q (e i)| ≤
      ∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.val < r),
        TauCeti.decSort (fun i : Fin n ↦ |q i|) k := by
  let x : Fin n → ℝ := fun i ↦ |q i|
  obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort x
  let g : Fin r → Fin n := fun i ↦ σ.symm (e i)
  have hg_inj : Function.Injective g := σ.symm.injective.comp e.injective
  let T : Finset (Fin n) := Finset.univ.image g
  have hT_card : T.card = r := by rw [Finset.card_image_of_injective _ hg_inj, Finset.card_fin]
  let f : Fin r ↪o Fin n := T.orderEmbOfFin hT_card
  have hprod_eq : ∏ i : Fin r, |q (e i)| = ∏ i : Fin r, TauCeti.decSort x (f i) := by
    have h1 : ∏ i : Fin r, |q (e i)| = ∏ i : Fin r, TauCeti.decSort x (g i) :=
      Finset.prod_congr rfl fun i _ ↦ by simpa [g, x] using (congrFun hσ (g i)).symm
    rw [h1, ← Finset.prod_image (fun _ _ _ _ hab ↦ hg_inj hab)]
    change ∏ t ∈ T, TauCeti.decSort x t = _
    rw [← Finset.prod_image (fun _ _ _ _ hab ↦ f.injective hab)]
    congr 1; ext t; simp [f]
  have hcast_eq : ∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.val < r), TauCeti.decSort x k =
      ∏ i : Fin r, TauCeti.decSort x (Fin.castLE hrn i) := by
    symm
    refine Finset.prod_bij (fun i _ ↦ Fin.castLE hrn i) (fun i _ ↦ by simp [i.isLt])
      (fun _ _ _ _ h ↦ Fin.castLE_injective hrn h)
      (fun k hk ↦ ⟨⟨k.val, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hprod_eq, hcast_eq]
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin r)), 0 ≤ TauCeti.decSort x (f i) := fun i _ ↦ by
    rw [congrFun hσ (f i)]; exact abs_nonneg _
  refine Finset.prod_le_prod₀ hnonneg fun i _ ↦ ?_
  apply TauCeti.decSort_antitone x
  have hmono : ∀ (k : ℕ) (hk : k < r), k ≤ (f ⟨k, hk⟩).val := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hlt : f ⟨k, Nat.lt_of_succ_lt hk⟩ < f ⟨k + 1, hk⟩ :=
        f.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hk)) hlt)
  exact hmono i.val i.isLt

private theorem isCoprime_linear_prod_conj {m : ℕ} {w : Fin m → ℂ} (hw_im : ∀ j, 0 < (w j).im) :
    IsCoprime (∏ j : Fin m, (Polynomial.X - Polynomial.C (w j)))
      (∏ j : Fin m, (Polynomial.X - Polynomial.C (starRingEnd ℂ (w j)))) := by
  refine IsCoprime.prod_left fun j _ ↦ IsCoprime.prod_right fun k _ ↦ ?_
  have hne : w j - starRingEnd ℂ (w k) ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at him
    linarith [hw_im j, hw_im k]
  refine ⟨-Polynomial.C (w j - starRingEnd ℂ (w k))⁻¹,
    Polynomial.C (w j - starRingEnd ℂ (w k))⁻¹, ?_⟩
  have hdiff : (Polynomial.X - Polynomial.C (starRingEnd ℂ (w k))) -
      (Polynomial.X - Polynomial.C (w j)) = Polynomial.C (w j - starRingEnd ℂ (w k)) := by
    rw [map_sub]; ring
  calc
    -Polynomial.C (w j - starRingEnd ℂ (w k))⁻¹ * (Polynomial.X - Polynomial.C (w j)) +
        Polynomial.C (w j - starRingEnd ℂ (w k))⁻¹ *
          (Polynomial.X - Polynomial.C (starRingEnd ℂ (w k)))
      = Polynomial.C (w j - starRingEnd ℂ (w k))⁻¹ *
          ((Polynomial.X - Polynomial.C (starRingEnd ℂ (w k))) -
            (Polynomial.X - Polynomial.C (w j))) := by ring
    _ = Polynomial.C ((w j - starRingEnd ℂ (w k))⁻¹ * (w j - starRingEnd ℂ (w k))) := by
          rw [hdiff, ← map_mul]
    _ = 1 := by rw [inv_mul_cancel₀ hne, map_one]

private theorem aeval_comm_apply {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f : V →ₗ[ℂ] V) (P : Polynomial ℂ) (x : V) :
    Polynomial.aeval (R := ℂ) f P (f x) = f (Polynomial.aeval (R := ℂ) f P x) := by
  have h : Polynomial.aeval (R := ℂ) f (P * Polynomial.X) =
      Polynomial.aeval (R := ℂ) f (Polynomial.X * P) := by rw [mul_comm]
  rw [map_mul, map_mul, Polynomial.aeval_X] at h
  exact congrArg (fun g : Module.End ℂ V ↦ g x) h

private theorem isCoprime_multiset_map_prod_left {R : Type*} [CommRing R] {s : Multiset ℂ}
    {f : ℂ → R} {q : R} (h : ∀ μ ∈ s, IsCoprime (f μ) q) :
    IsCoprime (s.map f).prod q := by
  induction s using Multiset.induction_on with
  | empty => simpa using isCoprime_one_left
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact (h a (Multiset.mem_cons_self a s)).mul_left
      (ih fun μ hμ ↦ h μ (Multiset.mem_cons_of_mem hμ))

private theorem charpoly_restrict_eq_of_isCoprime {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (f : V →ₗ[ℂ] V) {P Q : Polynomial ℂ}
    (hP : P.Monic) (hcop : IsCoprime P Q) (hchar : f.charpoly = P * Q) :
    let E : Submodule ℂ V := LinearMap.ker (Polynomial.aeval (R := ℂ) f P)
    have hE : E ≤ E.comap f := fun x hx ↦ by
      rw [Submodule.mem_comap, LinearMap.mem_ker, aeval_comm_apply, LinearMap.mem_ker.mp hx,
        map_zero]
    (f.restrict hE).charpoly = P := by
  intro E hE
  let E' : Submodule ℂ V := LinearMap.ker (Polynomial.aeval (R := ℂ) f Q)
  have hE' : E' ≤ E'.comap f := fun x hx ↦ by
    rw [Submodule.mem_comap, LinearMap.mem_ker, aeval_comm_apply, LinearMap.mem_ker.mp hx, map_zero]
  obtain ⟨u, v, huv⟩ := hcop
  have hbez : Polynomial.aeval (R := ℂ) f u * Polynomial.aeval (R := ℂ) f P +
      Polynomial.aeval (R := ℂ) f v * Polynomial.aeval (R := ℂ) f Q = 1 := by
    simpa [map_add, map_mul, map_one] using congrArg (Polynomial.aeval (R := ℂ) f) huv
  have hch : Polynomial.aeval (R := ℂ) f P * Polynomial.aeval (R := ℂ) f Q = 0 := by
    rw [← map_mul, ← hchar]; exact LinearMap.aeval_self_charpoly f
  have hdisj : Disjoint E E' := by
    rw [Submodule.disjoint_def]
    intro x hx hx'
    have h1 : (Polynomial.aeval (R := ℂ) f u) ((Polynomial.aeval (R := ℂ) f P) x) +
        (Polynomial.aeval (R := ℂ) f v) ((Polynomial.aeval (R := ℂ) f Q) x) = x :=
      congrArg (fun g : Module.End ℂ V ↦ g x) hbez
    rw [LinearMap.mem_ker.mp hx, LinearMap.mem_ker.mp hx', map_zero, map_zero, add_zero] at h1
    exact h1.symm
  have hcodisj : Codisjoint E E' := by
    rw [codisjoint_iff, eq_top_iff]
    intro x _
    rw [Submodule.mem_sup]
    refine ⟨Polynomial.aeval (R := ℂ) f v (Polynomial.aeval (R := ℂ) f Q x), ?_,
      Polynomial.aeval (R := ℂ) f u (Polynomial.aeval (R := ℂ) f P x), ?_, ?_⟩
    · rw [LinearMap.mem_ker]
      have hc : Polynomial.aeval (R := ℂ) f P *
          (Polynomial.aeval (R := ℂ) f v * Polynomial.aeval (R := ℂ) f Q) = 0 := by
        rw [← map_mul, ← map_mul, show P * (v * Q) = v * (P * Q) by ring, map_mul, map_mul, hch,
          mul_zero]
      exact congrArg (fun g : Module.End ℂ V ↦ g x) hc
    · rw [LinearMap.mem_ker]
      have hc : Polynomial.aeval (R := ℂ) f Q *
          (Polynomial.aeval (R := ℂ) f u * Polynomial.aeval (R := ℂ) f P) = 0 := by
        rw [← map_mul, ← map_mul, show Q * (u * P) = u * (P * Q) by ring, map_mul, map_mul, hch,
          mul_zero]
      exact congrArg (fun g : Module.End ℂ V ↦ g x) hc
    · have h1 : (Polynomial.aeval (R := ℂ) f u) ((Polynomial.aeval (R := ℂ) f P) x) +
          (Polynomial.aeval (R := ℂ) f v) ((Polynomial.aeval (R := ℂ) f Q) x) = x :=
        congrArg (fun g : Module.End ℂ V ↦ g x) hbez
      rw [add_comm]; exact h1
  let eQ : E' ≃ₗ[ℂ] V ⧸ E := (Submodule.quotientEquivOfIsCompl E E' ⟨hdisj, hcodisj⟩).symm
  have hconj : eQ.conj (f.restrict hE') = E.mapQ E f hE := by
    apply LinearMap.ext
    intro q
    obtain ⟨y, hy⟩ := eQ.surjective q
    rw [← hy, LinearEquiv.conj_apply]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, eQ.symm_apply_apply]
    exact (Submodule.mapQ_apply E E f y.val).symm
  have hprod : (f.restrict hE).charpoly * (f.restrict hE').charpoly = P * Q := by
    rw [← eQ.charpoly_conj (f.restrict hE'), hconj,
      ← LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ (W := E) (f := f) hE, hchar]
  have haeval_eig : ∀ {v₀ : V} {μ : ℂ}, f v₀ = μ • v₀ → ∀ R : Polynomial ℂ,
      Polynomial.aeval (R := ℂ) f R v₀ = R.eval μ • v₀ := by
    intro v₀ μ hv R
    induction R using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add, LinearMap.add_apply, Polynomial.eval_add, add_smul, hp, hq]
    | monomial k c =>
      have hpow : ∀ n : ℕ, (f ^ n) v₀ = μ ^ n • v₀ := by
        intro n; induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ']
          change f ((f ^ n) v₀) = _
          rw [ih, map_smul, hv, smul_smul, ← pow_succ]
      rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, LinearMap.smul_apply, hpow k, smul_smul]
  have hcop_E : IsCoprime (f.restrict hE).charpoly Q := by
    rw [(IsAlgClosed.splits (f.restrict hE).charpoly).eq_prod_roots_of_monic
      (LinearMap.charpoly_monic _)]
    refine isCoprime_multiset_map_prod_left fun μ hμ ↦ ?_
    have hroot := (Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero).mp hμ
    obtain ⟨v₀, hv₀⟩ :=
      ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ μ).mpr hroot).exists_hasEigenvector
    have hPμ : P.eval μ = 0 := by
      have h0 : Polynomial.aeval (R := ℂ) f P v₀.val = 0 := LinearMap.mem_ker.mp v₀.property
      have hv1 : f v₀.val = μ • v₀.val := congrArg Subtype.val hv₀.apply_eq_smul
      rw [haeval_eig hv1 P] at h0
      exact (smul_eq_zero.mp h0).resolve_right (fun h ↦ hv₀.2 (Subtype.ext h))
    have hQμ : Q.eval μ ≠ 0 := fun hQ0 ↦ by
      have h1 := congrArg (Polynomial.eval μ) huv; simp [hPμ, hQ0] at h1
    exact (Polynomial.irreducible_X_sub_C μ).coprime_iff_not_dvd.mpr
      (by rwa [Polynomial.dvd_iff_isRoot])
  have hcop_E' : IsCoprime P (f.restrict hE').charpoly := by
    rw [(IsAlgClosed.splits (f.restrict hE').charpoly).eq_prod_roots_of_monic
      (LinearMap.charpoly_monic _)]
    refine (isCoprime_multiset_map_prod_left fun μ hμ ↦ ?_).symm
    have hroot := (Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero).mp hμ
    obtain ⟨v₀, hv₀⟩ :=
      ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ μ).mpr hroot).exists_hasEigenvector
    have hQμ : Q.eval μ = 0 := by
      have h0 : Polynomial.aeval (R := ℂ) f Q v₀.val = 0 := LinearMap.mem_ker.mp v₀.property
      have hv1 : f v₀.val = μ • v₀.val := congrArg Subtype.val hv₀.apply_eq_smul
      rw [haeval_eig hv1 Q] at h0
      exact (smul_eq_zero.mp h0).resolve_right (fun h ↦ hv₀.2 (Subtype.ext h))
    have hPμ : P.eval μ ≠ 0 := fun hP0 ↦ by
      have h1 := congrArg (Polynomial.eval μ) huv; simp [hP0, hQμ] at h1
    exact (Polynomial.irreducible_X_sub_C μ).coprime_iff_not_dvd.mpr
      (by rwa [Polynomial.dvd_iff_isRoot])
  exact Polynomial.eq_of_monic_of_associated (LinearMap.charpoly_monic _) hP
    (associated_of_dvd_dvd
      (hcop_E.dvd_of_dvd_mul_right ⟨(f.restrict hE').charpoly, hprod.symm⟩)
      (hcop_E'.dvd_of_dvd_mul_right ⟨Q, hprod⟩))

private theorem det_mul_eq_sum_card_submatrix {r n : ℕ}
    (A : Matrix (Fin r) (Fin n) ℂ) (B : Matrix (Fin n) (Fin r) ℂ) :
    (A * B).det = ∑ S : {s : Finset (Fin n) // s.card = r},
      (A.submatrix id (S.val.orderEmbOfFin S.property)).det *
        (B.submatrix (S.val.orderEmbOfFin S.property) id).det := by
  have h1 : (A * B).det = ∑ f : Fin r → Fin n, (A.submatrix id f).det * ∏ i : Fin r, B (f i) i := by
    rw [Matrix.det_apply]
    have hprod : ∀ σ : Equiv.Perm (Fin r),
        ∏ i : Fin r, (A * B) (σ i) i =
          ∑ f : Fin r → Fin n, (∏ i : Fin r, A (σ i) (f i)) * ∏ i : Fin r, B (f i) i := fun σ ↦ by
      simp only [Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]
    simp_rw [hprod, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Matrix.det_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [Matrix.submatrix_apply, smul_mul_assoc]
  rw [h1]
  have hfilt : ∑ f : Fin r → Fin n, (A.submatrix id f).det * ∏ i : Fin r, B (f i) i =
      ∑ f ∈ Finset.univ.filter (Function.Injective : (Fin r → Fin n) → Prop),
        (A.submatrix id f).det * ∏ i : Fin r, B (f i) i := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun f _ hf ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    have hnot : ∃ i j : Fin r, i ≠ j ∧ f i = f j := by
      by_contra h; push Not at h
      exact hf fun i j hij ↦ by_contra fun hne ↦ h i j hne hij
    obtain ⟨i, j, hij, hfij⟩ := hnot
    rw [Matrix.det_zero_of_column_eq hij (fun k ↦ by simp [Matrix.submatrix_apply, hfij]), zero_mul]
  rw [hfilt]
  have hbij : ∑ f ∈ Finset.univ.filter (Function.Injective : (Fin r → Fin n) → Prop),
        (A.submatrix id f).det * ∏ i : Fin r, B (f i) i =
      ∑ p : {s : Finset (Fin n) // s.card = r} × Equiv.Perm (Fin r),
        (A.submatrix id (p.1.val.orderEmbOfFin p.1.property ∘ p.2)).det *
          ∏ i : Fin r, B (p.1.val.orderEmbOfFin p.1.property (p.2 i)) i := by
    symm
    refine Finset.sum_bij (fun p _ ↦ p.1.val.orderEmbOfFin p.1.property ∘ p.2) ?_ ?_ ?_ (fun _ _ ↦
      rfl)
    · intro p _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (p.1.val.orderEmbOfFin p.1.property).injective.comp p.2.injective
    · rintro ⟨S₁, τ₁⟩ _ ⟨S₂, τ₂⟩ _ hp
      have hset : S₁.val = S₂.val := by
        have hr1 : Set.range (S₁.val.orderEmbOfFin S₁.property ∘ τ₁) = (S₁.val : Set (Fin n)) := by
          rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, Finset.range_orderEmbOfFin]
        have hr2 : Set.range (S₂.val.orderEmbOfFin S₂.property ∘ τ₂) = (S₂.val : Set (Fin n)) := by
          rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, Finset.range_orderEmbOfFin]
        exact Finset.coe_injective (hr1.symm.trans (by rw [hp]; exact hr2))
      have hS : S₁ = S₂ := Subtype.ext hset
      subst hS
      exact Prod.ext rfl (Equiv.ext fun i ↦
        (S₁.val.orderEmbOfFin S₁.property).injective (congrFun hp i))
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      let S : {s : Finset (Fin n) // s.card = r} :=
        ⟨Finset.univ.image f, by rw [Finset.card_image_of_injective _ hf, Finset.card_fin]⟩
      let e := S.val.orderEmbOfFin S.property
      have hmem : ∀ i : Fin r, f i ∈ Set.range e := fun i ↦ by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem f (Finset.mem_univ i)
      choose g hg using hmem
      have hg_inj : Function.Injective g := fun i j hij ↦ hf (by rw [← hg i, ← hg j, hij])
      exact ⟨(S, Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)), Finset.mem_univ _,
        funext hg⟩
  rw [hbij, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  let e := S.val.orderEmbOfFin S.property
  have hterm : ∀ τ : Equiv.Perm (Fin r),
      (A.submatrix id (e ∘ τ)).det * ∏ i : Fin r, B (e (τ i)) i =
        (A.submatrix id e).det * (Equiv.Perm.sign τ • ∏ i : Fin r, B (e (τ i)) i) := fun τ ↦ by
    have hsub : (A.submatrix id (e ∘ τ))ᵀ = (A.submatrix id e)ᵀ.submatrix τ id := by ext i j; rfl
    rw [← Matrix.det_transpose (A.submatrix id (e ∘ τ)), hsub, Matrix.det_permute,
      Matrix.det_transpose]
    simp only [Units.smul_def, zsmul_eq_mul]
    ring
  change ∑ τ : Equiv.Perm (Fin r), (A.submatrix id (e ∘ τ)).det * ∏ i : Fin r, B (e (τ i)) i =
    (A.submatrix id e).det * (B.submatrix e id).det
  rw [Finset.sum_congr rfl (fun τ _ ↦ hterm τ), ← Finset.mul_sum]
  congr 1
  rw [Matrix.det_apply]
  rfl

private theorem qr_factor_of_injective {m r : ℕ} (X : Matrix (Fin m) (Fin r) ℂ)
    (hX : Function.Injective X.mulVecLin) :
    ∃ (Q : Matrix (Fin m) (Fin r) ℂ) (R : Matrix (Fin r) (Fin r) ℂ),
      Qᴴ * Q = 1 ∧ R.det ≠ 0 ∧ X = Q * R := by
  let φ : (Fin r → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin m) :=
    (EuclideanSpace.equiv (Fin m) ℂ).symm.toLinearMap.comp X.mulVecLin
  have hφ_inj : Function.Injective φ := (EuclideanSpace.equiv (Fin m) ℂ).symm.injective.comp hX
  let W : Submodule ℂ (EuclideanSpace ℂ (Fin m)) := LinearMap.range φ
  have hW_finrank : Module.finrank ℂ W = r := by
    rw [LinearMap.finrank_range_of_inj hφ_inj, Module.finrank_pi, Fintype.card_fin]
  let bW := (stdOrthonormalBasis ℂ W).reindex (finCongr hW_finrank)
  let Q : Matrix (Fin m) (Fin r) ℂ := fun i j ↦ (bW j).val.ofLp i
  have hQ_orth : Qᴴ * Q = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h1 : inner ℂ (bW j) (bW i) = if j = i then 1 else 0 :=
      orthonormal_iff_ite.mp bW.orthonormal j i
    have h2 : inner ℂ (bW j) (bW i) = ∑ k : Fin m, star (Q k j) * Q k i := by
      change inner ℂ (bW j).val (bW i).val = _
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Q, mul_comm]
    rw [h2] at h1
    by_cases hij : i = j
    · subst hij
      simpa only [Matrix.conjTranspose_apply, ↓reduceIte] using h1
    · have h0 : ∑ k : Fin m, star (Q k j) * Q k i = 0 := by simpa [Ne.symm hij] using h1
      simpa [Matrix.conjTranspose_apply, map_sum, mul_comm, hij] using congrArg star h0
  let R : Matrix (Fin r) (Fin r) ℂ := Qᴴ * X
  have hX_eq : X = Q * R := by
    ext i j
    let col : W := ⟨φ (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩
    have hcoord := congrArg (fun v : W ↦ v.val.ofLp i) (bW.sum_repr col)
    have hlhs : col.val.ofLp i = X i j := by simp [col, φ, Matrix.mulVec_single]
    rw [← hlhs, ← hcoord, Submodule.coe_sum, WithLp.ofLp_sum, Finset.sum_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hrepr_k : bW.repr col k = R k j := by
      rw [bW.repr_apply_apply]
      change inner ℂ (bW k).val col.val = _
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, R, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hcol_l : col.val.ofLp l = X l j := by simp [col, φ, Matrix.mulVec_single]
      rw [hcol_l, mul_comm, Matrix.conjTranspose_apply]; rfl
    simp only [Submodule.coe_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [hrepr_k, mul_comm]
  have hR_det : R.det ≠ 0 := fun hdet0 ↦ by
    obtain ⟨c, hc_ne, hRc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hXrc : X.mulVecLin c = X.mulVecLin 0 := by
      change X *ᵥ c = X *ᵥ 0
      rw [hX_eq, ← Matrix.mulVec_mulVec, hRc, Matrix.mulVec_zero, Matrix.mulVec_zero]
    exact hc_ne (hX hXrc)
  exact ⟨Q, R, hQ_orth, hR_det, hX_eq⟩

private theorem companion_block_gram_and_inj {m r : ℕ}
    {A B : Matrix (Fin m) (Fin m) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {Tr : Matrix (Fin r) (Fin r) ℂ}
    (hTr_tri : ∀ i j : Fin r, j < i → Tr i j = 0)
    (hTr_im : ∀ i : Fin r, 0 < (Tr i i).im)
    {Xr Yr : Matrix (Fin m) (Fin r) ℂ}
    (hYr : Yr = Xr * Tr)
    (hbot : (-B) * Xr + (2 • A) * Yr = Yr * Tr)
    (hXY_inj : ∀ c : Fin r → ℂ, Xr *ᵥ c = 0 → Yr *ᵥ c = 0 → c = 0) :
    Xrᴴ * B * Xr = Trᴴ * (Xrᴴ * Xr) * Tr ∧ Function.Injective Xr.mulVecLin := by
  have hquad : Xr * Tr * Tr - 2 • (A * Xr * Tr) + B * Xr = 0 := by
    rw [hYr] at hbot
    rw [← hbot]
    simp only [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_assoc]
    abel
  let G : Matrix (Fin r) (Fin r) ℂ := Xrᴴ * Xr
  let HA : Matrix (Fin r) (Fin r) ℂ := Xrᴴ * A * Xr
  let HB : Matrix (Fin r) (Fin r) ℂ := Xrᴴ * B * Xr
  have hG_herm : Gᴴ = G := by
    simp only [G, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hHA_herm : HAᴴ = HA := by
    simp only [HA, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      hA.eq]
  have hHB_herm : HBᴴ = HB := by
    simp only [HB, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      hB.eq]
  have hHB_eq1 : HB = 2 • (HA * Tr) - G * Tr * Tr := by
    have h0 : Xrᴴ * (Xr * Tr * Tr - 2 • (A * Xr * Tr) + B * Xr) = 0 := by
      rw [hquad, Matrix.mul_zero]
    have h1 : G * Tr * Tr - 2 • (HA * Tr) + HB = 0 := by
      simpa only [G, HA, HB, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_assoc] using h0
    have h2 : HB = -(G * Tr * Tr - 2 • (HA * Tr)) := eq_neg_of_add_eq_zero_right h1
    simpa only [neg_sub] using h2
  have hHB_eq2 : HB = 2 • (Trᴴ * HA) - Trᴴ * Trᴴ * G := by
    have h0 := congrArg Matrix.conjTranspose hHB_eq1
    rw [hHB_herm] at h0
    simpa only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, star_trivial,
      Matrix.conjTranspose_mul, hHA_herm, hG_herm, Matrix.mul_assoc] using h0
  have hM0 : Trᴴ * G + G * Tr - 2 • HA = 0 := by
    apply eq_zero_of_conjTranspose_mul_eq_mul_of_upperTriangular hTr_tri hTr_im
    have h1 : Trᴴ * (Trᴴ * G + G * Tr - 2 • HA) =
        Trᴴ * G * Tr + (Trᴴ * Trᴴ * G - 2 • (Trᴴ * HA)) := by
      simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_assoc]; abel
    have h2 : (Trᴴ * G + G * Tr - 2 • HA) * Tr =
        Trᴴ * G * Tr + (G * Tr * Tr - 2 • (HA * Tr)) := by
      simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc]; abel
    have hsub : Trᴴ * Trᴴ * G - 2 • (Trᴴ * HA) = G * Tr * Tr - 2 • (HA * Tr) := by
      have h := congrArg Neg.neg (hHB_eq2.symm.trans hHB_eq1)
      simpa only [neg_sub] using h
    rw [h1, h2, hsub]
  have hHB_gram : HB = Trᴴ * G * Tr := by
    have h2HA : 2 • HA = Trᴴ * G + G * Tr := (sub_eq_zero.mp hM0).symm
    rw [hHB_eq1, ← Matrix.smul_mul, h2HA, Matrix.add_mul]; abel
  refine ⟨hHB_gram, ?_⟩
  rw [injective_iff_map_eq_zero]
  intro c hXrc
  have hXrc' : Xr *ᵥ c = 0 := hXrc
  have hHBc : (Trᴴ * G * Tr) *ᵥ c = 0 := by
    rw [← hHB_gram]; simp only [HB, ← Matrix.mulVec_mulVec, hXrc', Matrix.mulVec_zero]
  have hnorm0 : dotProduct (star (Xr *ᵥ (Tr *ᵥ c))) (Xr *ᵥ (Tr *ᵥ c)) = 0 := by
    have h1 : dotProduct (star c) ((Trᴴ * G * Tr) *ᵥ c) = 0 := by rw [hHBc, dotProduct_zero]
    have h2 : dotProduct (star c) ((Trᴴ * G * Tr) *ᵥ c) =
        dotProduct (star (Xr *ᵥ (Tr *ᵥ c))) (Xr *ᵥ (Tr *ᵥ c)) := by
      have hsm : ∀ {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℂ) (v : Fin q → ℂ),
          star v ᵥ* Mᴴ = star (M *ᵥ v) := fun M v ↦ by
        ext k
        simp only [Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, Pi.star_apply,
          Matrix.mulVec, star_sum, star_mul', mul_comm]
      calc
        dotProduct (star c) ((Trᴴ * G * Tr) *ᵥ c)
          = dotProduct (star c) (Trᴴ *ᵥ (Xrᴴ *ᵥ (Xr *ᵥ (Tr *ᵥ c)))) := by
              simp only [G, Matrix.mul_assoc, Matrix.mulVec_mulVec]
        _ = dotProduct (star c ᵥ* Trᴴ) (Xrᴴ *ᵥ (Xr *ᵥ (Tr *ᵥ c))) := by
              rw [Matrix.dotProduct_mulVec]
        _ = dotProduct (star (Tr *ᵥ c)) (Xrᴴ *ᵥ (Xr *ᵥ (Tr *ᵥ c))) := by
              rw [hsm Tr c]
        _ = dotProduct (star (Tr *ᵥ c) ᵥ* Xrᴴ) (Xr *ᵥ (Tr *ᵥ c)) := by
              rw [Matrix.dotProduct_mulVec]
        _ = dotProduct (star (Xr *ᵥ (Tr *ᵥ c))) (Xr *ᵥ (Tr *ᵥ c)) := by
              rw [hsm Xr (Tr *ᵥ c)]
    rw [← h2, h1]
  have hYrc : Yr *ᵥ c = 0 := by
    rw [hYr, ← Matrix.mulVec_mulVec]
    ext i
    have hre := congrArg Complex.re hnorm0
    simp only [dotProduct, Complex.re_sum, Complex.zero_re] at hre
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ by
      simp only [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        neg_mul, sub_neg_eq_add]
      exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)).mp hre i (Finset.mem_univ i)
    simp only [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      neg_mul, sub_neg_eq_add] at hi0
    apply Complex.ext
    · simp only [Pi.zero_apply, Complex.zero_re]; nlinarith
    · simp only [Pi.zero_apply, Complex.zero_im]; nlinarith
  exact hXY_inj c hXrc' hYrc

private theorem cauchyBinet_diag_isometry_le {n r : ℕ} (hrn : r ≤ n) (q : Fin n → ℝ)
    (Vr : Matrix (Fin n) (Fin r) ℂ) (hVr : Vrᴴ * Vr = 1) :
    ((Vrᴴ * Matrix.diagonal (fun k ↦ ((q k : ℂ) ^ 2)) * Vr).det).re ≤
      (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.val < r),
        TauCeti.decSort (fun i : Fin n ↦ |q i|) k) ^ 2 := by
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun k ↦ (q k : ℂ))
  have hfact : Vrᴴ * Matrix.diagonal (fun k ↦ ((q k : ℂ) ^ 2)) * Vr = (D * Vr)ᴴ * (D * Vr) := by
    have hD_herm : Dᴴ = D := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [D]
      · simp [D, Matrix.conjTranspose_apply, hij, Ne.symm hij]
    have hD_sq : D * D = Matrix.diagonal (fun k ↦ ((q k : ℂ) ^ 2)) := by
      rw [Matrix.diagonal_mul_diagonal]; congr 1; ext k; ring
    simp only [Matrix.conjTranspose_mul, hD_herm, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D D Vr, hD_sq]
  have hCB_B : ((D * Vr)ᴴ * (D * Vr)).det =
      ((∑ S : {s : Finset (Fin n) // s.card = r},
        (∏ i : Fin r, |q (S.val.orderEmbOfFin S.property i)| ^ 2) *
          ‖(Vr.submatrix (S.val.orderEmbOfFin S.property) id).det‖ ^ 2 : ℝ) : ℂ) := by
    rw [det_mul_eq_sum_card_submatrix, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    let e := S.val.orderEmbOfFin S.property
    have hsub : (D * Vr).submatrix e id =
        Matrix.diagonal (fun i : Fin r ↦ (q (e i) : ℂ)) * Vr.submatrix e id := by
      ext i j; simp [D, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.diagonal_apply]
    have hsubH : ((D * Vr)ᴴ).submatrix id e = ((D * Vr).submatrix e id)ᴴ := by ext i j; rfl
    rw [hsubH, Matrix.det_conjTranspose, hsub, Matrix.det_mul, Matrix.det_diagonal]
    have hq_sq : star (∏ i : Fin r, (q (e i) : ℂ)) * (∏ i : Fin r, (q (e i) : ℂ)) =
        ((∏ i : Fin r, |q (e i)| ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, map_prod, ← Finset.prod_mul_distrib, Complex.ofReal_prod]
      exact Finset.prod_congr rfl fun i _ ↦ by simp [sq]
    have hv_sq : star (Vr.submatrix e id).det * (Vr.submatrix e id).det =
        ((‖(Vr.submatrix e id).det‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc
      star ((∏ i : Fin r, (q (e i) : ℂ)) * (Vr.submatrix e id).det) *
          ((∏ i : Fin r, (q (e i) : ℂ)) * (Vr.submatrix e id).det)
        = (star (∏ i : Fin r, (q (e i) : ℂ)) * (∏ i : Fin r, (q (e i) : ℂ))) *
            (star (Vr.submatrix e id).det * (Vr.submatrix e id).det) := by rw [star_mul']; ring
      _ = (((∏ i : Fin r, |q (e i)| ^ 2) * ‖(Vr.submatrix e id).det‖ ^ 2 : ℝ) : ℂ) := by
            rw [hq_sq, hv_sq, Complex.ofReal_mul]
  have hCB_one : ∑ S : {s : Finset (Fin n) // s.card = r},
      ‖(Vr.submatrix (S.val.orderEmbOfFin S.property) id).det‖ ^ 2 = 1 := by
    have h1 : (Vrᴴ * Vr).det = 1 := by rw [hVr, Matrix.det_one]
    rw [det_mul_eq_sum_card_submatrix] at h1
    have h2 : ∑ S : {s : Finset (Fin n) // s.card = r},
        ((‖(Vr.submatrix (S.val.orderEmbOfFin S.property) id).det‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← h1]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      let e := S.val.orderEmbOfFin S.property
      have hsubH : Vrᴴ.submatrix id e = (Vr.submatrix e id)ᴴ := by ext i j; rfl
      change ((‖(Vr.submatrix e id).det‖ ^ 2 : ℝ) : ℂ) =
        (Vrᴴ.submatrix id e).det * (Vr.submatrix e id).det
      rw [hsubH, Matrix.det_conjTranspose, mul_comm, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
    have hre := congrArg Complex.re h2
    simpa only [Complex.re_sum, Complex.ofReal_re, Complex.one_re] using hre
  rw [hfact, hCB_B, Complex.ofReal_re]
  calc
    ∑ S : {s : Finset (Fin n) // s.card = r},
        (∏ i : Fin r, |q (S.val.orderEmbOfFin S.property i)| ^ 2) *
          ‖(Vr.submatrix (S.val.orderEmbOfFin S.property) id).det‖ ^ 2
      ≤ ∑ S : {s : Finset (Fin n) // s.card = r},
          ((∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.val < r),
            TauCeti.decSort (fun i : Fin n ↦ |q i|) k) ^ 2) *
            ‖(Vr.submatrix (S.val.orderEmbOfFin S.property) id).det‖ ^ 2 :=
        Finset.sum_le_sum fun S _ ↦ mul_le_mul_of_nonneg_right
          (by conv_lhs => rw [Finset.prod_pow]
              exact pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
                (prod_abs_submatrix_le_prod_decSort hrn q _) 2) (sq_nonneg _)
    _ = (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.val < r),
          TauCeti.decSort (fun i : Fin n ↦ |q i|) k) ^ 2 := by
        rw [← Finset.mul_sum, hCB_one, mul_one]

/-- Multiplicative majorization of the upper-half-plane roots of a quadratic Hermitian pencil
whose constant term is `Uᴴ * diag(q^2) * U` with `Uᴴ * U = 1`. -/
theorem prod_norm_roots_quadraticPencil_le {m n : ℕ} (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin m) ℂ) (hA : A.IsHermitian)
    (U : Matrix (Fin n) (Fin m) ℂ) (hU : Uᴴ * U = 1)
    (w : Fin m → ℂ) (hw_im : ∀ j, 0 < (w j).im)
    (hw_anti : Antitone (fun j ↦ ‖w j‖))
    (hdet : (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) 1
        (-(Uᴴ * Matrix.diagonal (fun k ↦ ((q k : ℂ) ^ 2)) * U)) (2 • A)).charpoly =
      ∏ j : Fin m, ((Polynomial.X - Polynomial.C (w j)) *
        (Polynomial.X - Polynomial.C (starRingEnd ℂ (w j)))))
    (r : ℕ) (hr : r ≤ m) :
    ∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < r), ‖w j‖ ≤
      ∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.val < r),
        TauCeti.decSort (fun i : Fin n ↦ |q i|) k := by
  have hm_le_n : m ≤ n := by
    have hinj : Function.Injective U.mulVecLin := fun x y hxy ↦ by
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hU] using congrArg Uᴴ.mulVecLin hxy
    simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hinj
  have hrn : r ≤ n := hr.trans hm_le_n
  let B : Matrix (Fin m) (Fin m) ℂ := Uᴴ * Matrix.diagonal (fun k ↦ ((q k : ℂ) ^ 2)) * U
  have hB_herm : B.IsHermitian := by
    change Bᴴ = B
    have hdiag : (Matrix.diagonal (fun k : Fin n ↦ ((q k : ℂ) ^ 2)))ᴴ =
        Matrix.diagonal (fun k : Fin n ↦ ((q k : ℂ) ^ 2)) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.conjTranspose_apply, hij, Ne.symm hij]
    simp only [B, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hdiag,
      Matrix.mul_assoc]
  let L : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ := Matrix.fromBlocks 0 1 (-B) (2 • A)
  let Ppos : Polynomial ℂ := ∏ j : Fin m, (Polynomial.X - Polynomial.C (w j))
  let Pneg : Polynomial ℂ := ∏ j : Fin m, (Polynomial.X - Polynomial.C (starRingEnd ℂ (w j)))
  have hL_char : L.mulVecLin.charpoly = Ppos * Pneg := by
    rw [Matrix.charpoly_mulVecLin, hdet, Finset.prod_mul_distrib]
  let E : Submodule ℂ (Fin m ⊕ Fin m → ℂ) := LinearMap.ker (Polynomial.aeval (R :=
    ℂ) L.mulVecLin Ppos)
  have hE : E ≤ E.comap L.mulVecLin := fun x hx ↦ by
    rw [Submodule.mem_comap, LinearMap.mem_ker, aeval_comm_apply, LinearMap.mem_ker.mp hx, map_zero]
  have hE_char : (L.mulVecLin.restrict hE).charpoly = Ppos :=
    charpoly_restrict_eq_of_isCoprime L.mulVecLin
      (Polynomial.monic_prod_of_monic _ _ (fun j _ ↦ Polynomial.monic_X_sub_C (w j)))
      (isCoprime_linear_prod_conj hw_im) hL_char
  obtain ⟨b, hb_tri, hb_diag⟩ :=
    exists_basis_toMatrix_upperTriangular (L.mulVecLin.restrict hE) w hE_char
  let T : Matrix (Fin m) (Fin m) ℂ := LinearMap.toMatrix b b (L.mulVecLin.restrict hE)
  let Tr : Matrix (Fin r) (Fin r) ℂ := T.submatrix (Fin.castLE hr) (Fin.castLE hr)
  let Xr : Matrix (Fin m) (Fin r) ℂ := fun i j ↦ (b (Fin.castLE hr j)).val (Sum.inl i)
  let Yr : Matrix (Fin m) (Fin r) ℂ := fun i j ↦ (b (Fin.castLE hr j)).val (Sum.inr i)
  have hTr_tri : ∀ i j : Fin r, j < i → Tr i j = 0 := fun i j hji ↦
    hb_tri (Fin.castLE hr i) (Fin.castLE hr j) hji
  have hTr_diag : ∀ i : Fin r, Tr i i = w (Fin.castLE hr i) := fun i ↦ hb_diag (Fin.castLE hr i)
  have hL_act : ∀ j : Fin r, L *ᵥ (b (Fin.castLE hr j)).val =
      ∑ k : Fin r, Tr k j • (b (Fin.castLE hr k)).val := fun j ↦ by
    have h1 : (L.mulVecLin.restrict hE) (b (Fin.castLE hr j)) =
        ∑ k : Fin m, T k (Fin.castLE hr j) • b k := by
      conv_lhs => rw [← b.sum_repr ((L.mulVecLin.restrict hE) (b (Fin.castLE hr j)))]
      exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [T]; rw [LinearMap.toMatrix_apply]
    have h2 : L *ᵥ (b (Fin.castLE hr j)).val = ∑ k : Fin m, T k (Fin.castLE hr j) • (b k).val := by
      simpa [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val h1
    rw [h2]
    have hsum_eq : ∑ k : Fin m, T k (Fin.castLE hr j) • (b k).val =
        ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.val < r),
          T k (Fin.castLE hr j) • (b k).val := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
      have hlt : Fin.castLE hr j < k := Fin.mk_lt_mk.mpr (lt_of_lt_of_le j.isLt hk)
      dsimp only [T]; rw [hb_tri k (Fin.castLE hr j) hlt, zero_smul]
    rw [hsum_eq]; symm
    refine Finset.sum_bij (fun k _ ↦ Fin.castLE hr k) (fun k _ ↦ by simp [k.isLt])
      (fun _ _ _ _ h ↦ Fin.castLE_injective hr h)
      (fun k hk ↦ ⟨⟨k.val, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  have hYr : Yr = Xr * Tr := by
    ext i j
    have htop := congrFun (hL_act j) (Sum.inl i)
    have hlhs : (L *ᵥ (b (Fin.castLE hr j)).val) (Sum.inl i) = Yr i j := by
      simp only [L, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add,
        Matrix.one_apply, ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Yr]
    rw [hlhs, Finset.sum_apply] at htop
    rw [htop, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_comm]
  have hbot : (-B) * Xr + (2 • A) * Yr = Yr * Tr := by
    ext i j
    have hbotj := congrFun (hL_act j) (Sum.inr i)
    have hlhs : (L *ᵥ (b (Fin.castLE hr j)).val) (Sum.inr i) =
        ((-B) * Xr) i j + (((2 : ℕ) • A) * Yr) i j := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      simp only [L, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Xr, Yr]
    rw [hlhs, Finset.sum_apply] at hbotj
    rw [Matrix.add_apply, hbotj, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_comm]
  have hXY_inj : ∀ c : Fin r → ℂ, Xr *ᵥ c = 0 → Yr *ᵥ c = 0 → c = 0 := fun c hXrc hYrc ↦ by
    have hcomb : ∑ j : Fin r, c j • b (Fin.castLE hr j) = 0 := by
      apply Subtype.ext; ext x
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply]
      cases x with
      | inl i =>
        have h := congrFun hXrc i
        rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at h
        rw [← h]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm]
      | inr i =>
        have h := congrFun hYrc i
        rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at h
        rw [← h]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm]
    exact funext (Fintype.linearIndependent_iff.mp
      (b.linearIndependent.comp (Fin.castLE hr) (Fin.castLE_injective hr)) c hcomb)
  obtain ⟨hHB_gram, hXr_inj⟩ := companion_block_gram_and_inj hA hB_herm hTr_tri
    (fun i ↦ by rw [hTr_diag i]; exact hw_im _) hYr hbot hXY_inj
  obtain ⟨Qr, Rr, hQr_orth, hRr_det_ne, hXr_eq⟩ := qr_factor_of_injective Xr hXr_inj
  have hdet_eq : (Qrᴴ * B * Qr).det = star Tr.det * Tr.det := by
    have h1 : Rrᴴ * (Qrᴴ * B * Qr) * Rr = Trᴴ * (Rrᴴ * Rr) * Tr := by
      have hG_eq : Xrᴴ * Xr = Rrᴴ * Rr := by
        rw [hXr_eq, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qrᴴ Qr Rr,
          hQr_orth, Matrix.one_mul]
      have hHB_eq : Xrᴴ * B * Xr = Rrᴴ * (Qrᴴ * B * Qr) * Rr := by
        rw [hXr_eq, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      rw [← hHB_eq, hHB_gram, hG_eq]
    have h2 := congrArg Matrix.det h1
    simp only [Matrix.det_mul, Matrix.det_conjTranspose] at h2
    apply mul_left_cancel₀ (mul_ne_zero (star_ne_zero.mpr hRr_det_ne) hRr_det_ne)
    linear_combination h2
  have hTr_det : star Tr.det * Tr.det =
      ((∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < r), ‖w j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.det_of_isUpperTriangular (fun i j hji ↦ hTr_tri i j hji), Complex.star_def,
      map_prod, ← Finset.prod_mul_distrib]
    have hprod_fin : ∏ j : Fin r, ((starRingEnd ℂ) (Tr j j) * Tr j j) =
        ((∏ j : Fin r, ‖w (Fin.castLE hr j)‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [hTr_diag j, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hprod_fin]; congr 1
    refine Finset.prod_bij (fun j _ ↦ Fin.castLE hr j) (fun j _ ↦ by simp [j.isLt])
      (fun _ _ _ _ h ↦ Fin.castLE_injective hr h)
      (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  let Vr : Matrix (Fin n) (Fin r) ℂ := U * Qr
  have hVr_orth : Vrᴴ * Vr = 1 := by
    dsimp [Vr]; rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U Qr, hU,
      Matrix.one_mul, hQr_orth]
  have hsq_le : (∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < r), ‖w j‖) ^ 2 ≤
      (∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.val < r),
        TauCeti.decSort (fun i : Fin n ↦ |q i|) k) ^ 2 := by
    rw [← Finset.prod_pow]
    have hre : (∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < r), ‖w j‖ ^ 2) =
        ((Vrᴴ * Matrix.diagonal (fun k ↦ ((q k : ℂ) ^ 2)) * Vr).det).re := by
      have hVeq : Vrᴴ * Matrix.diagonal (fun k ↦ ((q k : ℂ) ^ 2)) * Vr = Qrᴴ * B * Qr := by
        simp only [Vr, B, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hVeq, hdet_eq, hTr_det, Complex.ofReal_re]
    rw [hre]
    exact cauchyBinet_diag_isometry_le hrn q Vr hVr_orth
  have hrhs_nonneg : 0 ≤ ∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.val < r),
      TauCeti.decSort (fun i : Fin n ↦ |q i|) k :=
    Finset.prod_nonneg fun k _ ↦ by
      obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort (fun i : Fin n ↦ |q i|)
      rw [congrFun hσ k]; exact abs_nonneg _
  have hlhs_nonneg : 0 ≤ ∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < r), ‖w j‖ := by
    refine Finset.prod_nonneg fun j hj ↦ ?_
    have hj_lt : j.val < r := (Finset.mem_filter.mp hj).2
    have hlast_lt : r - 1 < m := by omega
    have hj_le : j ≤ ⟨r - 1, hlast_lt⟩ := Fin.mk_le_mk.mpr (by omega)
    exact le_trans (le_trans (hw_im ⟨r - 1, hlast_lt⟩).le (Complex.im_le_norm _)) (hw_anti hj_le)
  exact (sq_le_sq₀ hlhs_nonneg hrhs_nonneg).mp hsq_le

private theorem det_companion_sub {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) (z : ℂ) :
    (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) 1 (-B) (2 • A)).charpoly.eval z =
      (z ^ 2 • (1 : Matrix (Fin m) (Fin m) ℂ) - (2 * z) • A + B).det := by
  rw [Matrix.eval_charpoly]
  have hsub : Matrix.scalar (Fin m ⊕ Fin m) z - Matrix.fromBlocks 0 1 (-B) (2 • A) =
      Matrix.fromBlocks (z • (1 : Matrix (Fin m) (Fin m) ℂ)) (-1) B (z • 1 - 2 • A) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.fromBlocks, Matrix.one_apply,
        Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.zero_apply]
  rw [hsub]
  let P₁ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ := Matrix.fromBlocks 1 0 (z • 1) 1
  let P₂ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ := Matrix.fromBlocks 0 1 (-1) 0
  have hP₁ : P₁.det = 1 := by simp [P₁]
  have hP₂ : P₂.det = 1 := by
    have hfac : P₂ = Matrix.fromBlocks 1 0 (-1) 1 *
        Matrix.fromBlocks 1 1 0 1 * Matrix.fromBlocks 1 0 (-1) 1 := by
      simp [P₂, Matrix.fromBlocks_multiply]
    rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_fromBlocks_zero₂₁]; simp
  have hmul : Matrix.fromBlocks (z • (1 : Matrix (Fin m) (Fin m) ℂ)) (-1) B (z • 1 - 2 • A) *
      P₁ * P₂ = Matrix.fromBlocks 1 0 (-(z • 1 - 2 • A))
        (z ^ 2 • (1 : Matrix (Fin m) (Fin m) ℂ) - (2 * z) • A + B) := by
    simp only [P₁, P₂, Matrix.fromBlocks_multiply, Matrix.mul_zero,
      Matrix.mul_one, Matrix.one_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg, add_zero,
      zero_add, add_neg_cancel]
    congr 1
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_one, smul_smul, ← sq, show (2 : ℕ) • (z • A) = (2 * z) • A by
        rw [two_smul, two_mul, add_smul]]
    abel
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_mul, hP₁, hP₂, mul_one, mul_one,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul] at hdet
  exact hdet

/-- For any positive probability vector `p` and real nodes `q`, there is an isometry `U` such
that the characteristic polynomial of the companion quadratic pencil with `A = Uᴴ D U` and
`B = Uᴴ D² U` equals `Matrix.rationalStieltjesTwoPoly q p`. -/
theorem exists_isometry_charpoly_eq_rationalStieltjesTwoPoly {m : ℕ}
    (q p : Fin (m + 1) → ℝ) (hp_pos : ∀ k, 0 < p k) (hp_sum : ∑ k, p k = 1) :
    ∃ U : Matrix (Fin (m + 1)) (Fin m) ℂ,
      Uᴴ * U = 1 ∧
      let D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Matrix.diagonal (fun k ↦ (q k : ℂ))
      let A : Matrix (Fin m) (Fin m) ℂ := Uᴴ * D * U
      A.IsHermitian ∧
      (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) 1 (-(Uᴴ * (D * D) * U)) (2 • A)).charpoly =
        rationalStieltjesTwoPoly q p := by
  let v : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 (fun k ↦ Real.sqrt (p k))
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ k : Fin (m + 1), ‖v.ofLp k‖ ^ 2 = p k := fun k ↦ by
        rw [Real.norm_eq_abs, sq_abs]; exact Real.sq_sqrt (hp_pos k).le
      simp_rw [hterm]
      exact hp_sum
    nlinarith [norm_nonneg v]
  have horth_v : Orthonormal ℝ (({0} : Set (Fin (m + 1))).domRestrict (fun _ ↦ v)) :=
    ⟨fun _ ↦ hv_norm, fun i j hij ↦ absurd (Subtype.ext (i.property.trans j.property.symm)) hij⟩
  obtain ⟨e, he0⟩ := horth_v.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have he_zero : e 0 = v := he0 0 rfl
  let Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := fun i j ↦ ((e j).ofLp i : ℂ)
  have hQ_orth : Qᴴ * Q = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hreal : ∑ k : Fin (m + 1), (e i).ofLp k * (e j).ofLp k = if i = j then 1 else 0 := by
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using
        orthonormal_iff_ite.mp e.orthonormal i j
    have hcast := congrArg Complex.ofReal hreal
    simp only [Complex.ofReal_sum, Complex.ofReal_mul] at hcast
    convert hcast using 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      change star (Q k i) * Q k j = ((e i).ofLp k : ℂ) * ((e j).ofLp k : ℂ)
      simp only [Q, Complex.star_def, Complex.conj_ofReal]
    · split_ifs <;> simp
  have hQ_orth' : Q * Qᴴ = 1 := mul_eq_one_comm.mp hQ_orth
  let U : Matrix (Fin (m + 1)) (Fin m) ℂ := fun i j ↦ Q i j.succ
  have hU : Uᴴ * U = 1 := by
    ext i j
    have h := congrFun (congrFun hQ_orth i.succ) j.succ
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.succ_inj] at h
    change (∑ k : Fin (m + 1), star (Q k i.succ) * Q k j.succ) = if i = j then 1 else 0
    exact h
  let D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Matrix.diagonal (fun k ↦ (q k : ℂ))
  let A : Matrix (Fin m) (Fin m) ℂ := Uᴴ * D * U
  have hD_herm : Dᴴ = D := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [D]
    · simp [D, Matrix.conjTranspose_apply, hij, Ne.symm hij]
  have hA : A.IsHermitian := by
    change Aᴴ = A; simp [A, Matrix.conjTranspose_mul, Matrix.mul_assoc, hD_herm]
  refine ⟨U, hU, hA, ?_⟩
  let P₁ : Polynomial ℂ :=
    (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) 1 (-(Uᴴ * (D * D) * U)) (2 • A)).charpoly
  let P₂ : Polynomial ℂ := rationalStieltjesTwoPoly q p
  have heval_eq : ∀ z : ℂ, (∀ k : Fin (m + 1), z ≠ (q k : ℂ)) → P₁.eval z = P₂.eval z := by
    intro z hz
    rw [show P₁.eval z = (z ^ 2 • (1 : Matrix (Fin m) (Fin m) ℂ) - (2 * z) • A +
        Uᴴ * (D * D) * U).det from det_companion_sub A (Uᴴ * (D * D) * U) z]
    let Wz : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Matrix.diagonal (fun k ↦ (z - (q k : ℂ)) ^ 2)
    let WzInv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
      Matrix.diagonal (fun k ↦ ((z - (q k : ℂ)) ^ 2)⁻¹)
    have hWz_inv : Wz * WzInv = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      have : (fun k ↦ (z - (q k : ℂ)) ^ 2 * ((z - (q k : ℂ)) ^ 2)⁻¹) = fun _ ↦ 1 :=
        funext fun k ↦ mul_inv_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr (hz k)))
      rw [this, Matrix.diagonal_one]
    have hUWU : z ^ 2 • (1 : Matrix (Fin m) (Fin m) ℂ) - (2 * z) • A + Uᴴ * (D * D) * U =
        Uᴴ * Wz * U := by
      have hWz_eq : Wz = z ^ 2 • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) -
          (2 * z) • D + D * D := by
        ext i j; by_cases hij : i = j
        · subst hij; simp [Wz, D]; ring
        · simp [Wz, D, hij]
      rw [hWz_eq]
      simp only [A, Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU]
    rw [hUWU]
    let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Qᴴ * Wz * Q
    let MInv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Qᴴ * WzInv * Q
    have hM_inv : M * MInv = 1 := by
      calc
        Qᴴ * Wz * Q * (Qᴴ * WzInv * Q)
          = Qᴴ * Wz * (Q * Qᴴ) * WzInv * Q := by simp only [Matrix.mul_assoc]
        _ = Qᴴ * (Wz * WzInv) * Q := by rw [hQ_orth', Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hWz_inv, Matrix.mul_one, hQ_orth]
    have hadj : M.adjugate = M.det • MInv := by
      calc
        M.adjugate = (M.adjugate * M) * MInv := by rw [Matrix.mul_assoc, hM_inv, Matrix.mul_one]
        _ = M.det • MInv := by rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
    have hadj00 : M.adjugate 0 0 = (Uᴴ * Wz * U).det := by
      rw [Matrix.adjugate_apply, Matrix.det_succ_row_zero]
      have hterm0 : ∑ i : Fin (m + 1), (-1 : ℂ) ^ (i : ℕ) *
          (M.updateRow 0 (Pi.single 0 1)) 0 i *
          ((M.updateRow 0 (Pi.single 0 1)).submatrix Fin.succ i.succAbove).det =
          ((M.updateRow 0 (Pi.single 0 1)).submatrix Fin.succ (0 : Fin (m + 1)).succAbove).det := by
        rw [Finset.sum_eq_single (0 : Fin (m + 1))
          (fun i _ hi ↦ by simp [Matrix.updateRow_self, Pi.single_eq_of_ne hi])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp [Matrix.updateRow_self]
      have hsubm : (M.updateRow 0 (Pi.single 0 1)).submatrix Fin.succ
          (0 : Fin (m + 1)).succAbove = Uᴴ * Wz * U := by
        ext i j
        rw [Matrix.submatrix_apply, Matrix.updateRow_ne (Fin.succ_ne_zero i), Fin.succAbove_zero]
        simp only [M, Matrix.mul_apply, Matrix.conjTranspose_apply]
        rfl
      rw [hterm0, hsubm]
    have hM_det : M.det = ∏ k : Fin (m + 1), (z - (q k : ℂ)) ^ 2 := by
      dsimp [M]; rw [Matrix.det_mul, Matrix.det_mul, mul_comm Qᴴ.det, mul_assoc, ← Matrix.det_mul,
        hQ_orth, Matrix.det_one, mul_one, Matrix.det_diagonal]
    have hMInv00 : MInv 0 0 = ∑ k : Fin (m + 1), (p k : ℂ) * ((z - (q k : ℂ)) ^ 2)⁻¹ := by
      simp only [MInv, Matrix.mul_apply, Matrix.conjTranspose_apply, WzInv, Matrix.diagonal_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hQk0 : Q k 0 = (Real.sqrt (p k) : ℂ) := by simp [Q, he_zero, v]
      rw [hQk0]
      simp only [Complex.star_def, Complex.conj_ofReal]
      have hsq : (Real.sqrt (p k) : ℂ) * (Real.sqrt (p k) : ℂ) = (p k : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp_pos k).le]
      linear_combination ((z - (q k : ℂ)) ^ 2)⁻¹ * hsq
    rw [← hadj00, congrFun (congrFun hadj 0) 0, Matrix.smul_apply, smul_eq_mul, hM_det, hMInv00,
      Finset.mul_sum, show P₂.eval z = ∑ k : Fin (m + 1), (p k : ℂ) *
        ∏ j ∈ Finset.univ.erase k, (z - (q j : ℂ)) ^ 2 from rationalStieltjesTwoPoly_eval q p z]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    have hne1 : z - (q k : ℂ) ≠ 0 := sub_ne_zero.mpr (hz k)
    have hne : (z - (q k : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 hne1
    field_simp [hne, hne1]
  by_contra hne
  have hsub_ne : P₁ - P₂ ≠ 0 := sub_ne_zero.mpr hne
  have hinf : (Set.range (fun k : Fin (m + 1) ↦ (q k : ℂ)))ᶜ.Infinite :=
    (Set.finite_range _).infinite_compl
  have hroots : (Set.range (fun k : Fin (m + 1) ↦ (q k : ℂ)))ᶜ ⊆ (P₁ - P₂).roots.toFinset := by
    intro z hz
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot,
      Polynomial.eval_sub, heval_eq z (fun k hk ↦ hz ⟨k, hk.symm⟩), sub_self]
  exact hinf ((P₁ - P₂).roots.toFinset.finite_toSet.subset hroots)

private theorem exists_uhp_roots_of_monic_real_no_real_roots :
    ∀ (m : ℕ) (P : Polynomial ℝ), P.Monic → P.natDegree = 2 * m →
      (∀ x : ℝ, P.eval x ≠ 0) →
      ∃ w : Fin m → ℂ, (∀ j, 0 < (w j).im) ∧
        P.map (algebraMap ℝ ℂ) =
          ∏ j : Fin m, ((Polynomial.X - Polynomial.C (w j)) *
            (Polynomial.X - Polynomial.C (starRingEnd ℂ (w j))))
  | 0, P, hP_monic, hP_deg, _ => by
    have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP_monic (by simpa using hP_deg)
    exact ⟨Fin.elim0, fun j ↦ Fin.elim0 j, by simp [hP1]⟩
  | m + 1, P, hP_monic, hP_deg, hP_no => by
    let Pℂ : Polynomial ℂ := P.map (algebraMap ℝ ℂ)
    have hPℂ_deg : Pℂ.degree ≠ 0 := by
      rw [Polynomial.degree_map_eq_of_injective Complex.ofReal_injective,
        Polynomial.degree_eq_natDegree hP_monic.ne_zero, hP_deg]
      exact ne_of_gt (by exact_mod_cast (by omega : 0 < 2 * (m + 1)))
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root Pℂ hPℂ_deg
    have hz_im_ne : z.im ≠ 0 := fun him ↦ by
      have hz_real : z = algebraMap ℝ ℂ z.re := Complex.ext rfl (by simp [him])
      have h0 : algebraMap ℝ ℂ (P.eval z.re) = 0 := by
        have h1 : Pℂ.eval (algebraMap ℝ ℂ z.re) = 0 := by rw [← hz_real]; exact hz
        simpa only [Pℂ, Polynomial.eval_map, Polynomial.eval₂_at_apply] using h1
      exact hP_no z.re (Complex.ofReal_eq_zero.mp h0)
    let w₀ : ℂ := if 0 < z.im then z else starRingEnd ℂ z
    have hw₀_im : 0 < w₀.im := by
      dsimp [w₀]; split_ifs with h
      · exact h
      · simp only [Complex.conj_im]; linarith [lt_of_le_of_ne (not_lt.mp h) hz_im_ne]
    have hw₀_root : Pℂ.eval w₀ = 0 := by
      dsimp [w₀]; split_ifs with h
      · exact hz
      · have hconj : Pℂ.eval (starRingEnd ℂ z) = starRingEnd ℂ (Pℂ.eval z) := by
          rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, map_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [Pℂ, Polynomial.coeff_map, map_mul, map_pow]
          have hc : (starRingEnd ℂ) ((algebraMap ℝ ℂ) (P.coeff k)) =
              (algebraMap ℝ ℂ) (P.coeff k) := Complex.conj_ofReal _
          rw [hc]
        rw [hconj, hz, map_zero]
    let Q : Polynomial ℝ :=
      Polynomial.X ^ 2 - Polynomial.C (2 * w₀.re) * Polynomial.X +
        Polynomial.C (w₀.re ^ 2 + w₀.im ^ 2)
    have hQ_map : Q.map (algebraMap ℝ ℂ) =
        (Polynomial.X - Polynomial.C w₀) * (Polynomial.X - Polynomial.C (starRingEnd ℂ w₀)) := by
      apply Polynomial.funext; intro ζ
      simp only [Q, Polynomial.eval_map, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval₂_add, Polynomial.eval₂_sub,
        Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
      have hsum : w₀ + starRingEnd ℂ w₀ = (2 * w₀.re : ℂ) := by
        apply Complex.ext <;> simp; ring
      have hprod : w₀ * starRingEnd ℂ w₀ = ((w₀.re ^ 2 + w₀.im ^ 2 : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [sq]; ring
      calc
        ζ ^ 2 - ((2 * w₀.re : ℝ) : ℂ) * ζ + ((w₀.re ^ 2 + w₀.im ^ 2 : ℝ) : ℂ)
          = ζ ^ 2 - (w₀ + starRingEnd ℂ w₀) * ζ + w₀ * starRingEnd ℂ w₀ := by
              rw [hsum, hprod]; simp
        _ = (ζ - w₀) * (ζ - starRingEnd ℂ w₀) := by ring
    have h_inj : Function.Injective (algebraMap ℝ ℂ) := Complex.ofReal_injective
    have hQ_monic : Q.Monic := by
      have hm : (Q.map (algebraMap ℝ ℂ)).Monic := by
        rw [hQ_map]; exact (Polynomial.monic_X_sub_C _).mul (Polynomial.monic_X_sub_C _)
      exact h_inj (by
        rw [← Polynomial.leadingCoeff_map_of_injective h_inj]
        exact hm.leadingCoeff.trans (map_one _).symm)
    have hQ_deg : Q.natDegree = 2 := by
      rw [← Polynomial.natDegree_map_eq_of_injective h_inj, hQ_map,
        Polynomial.natDegree_mul (Polynomial.monic_X_sub_C w₀).ne_zero
          (Polynomial.monic_X_sub_C _).ne_zero, Polynomial.natDegree_X_sub_C,
        Polynomial.natDegree_X_sub_C]
    have hQ_dvd : Q ∣ P := by
      let R := P /ₘ Q; let S := P %ₘ Q
      have hdiv : S + Q * R = P := Polynomial.modByMonic_add_div P Q
      have hS_deg : S.degree < Q.degree := Polynomial.degree_modByMonic_lt P hQ_monic
      rw [Polynomial.degree_eq_natDegree hQ_monic.ne_zero, hQ_deg] at hS_deg
      have hS_eq : S = Polynomial.C (S.coeff 1) * Polynomial.X + Polynomial.C (S.coeff 0) := by
        ext k; rcases k with _ | _ | k
        · simp
        · simp
        · have : S.coeff (k + 2) = 0 := Polynomial.coeff_eq_zero_of_degree_lt
            (lt_of_lt_of_le hS_deg (by exact_mod_cast Nat.le_add_left 2 k))
          simp [this]
      have hS_eval : (S.map (algebraMap ℝ ℂ)).eval w₀ = 0 := by
        have h1 := congrArg (fun f : Polynomial ℝ ↦ (f.map (algebraMap ℝ ℂ)).eval w₀) hdiv
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul,
          hQ_map, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul,
          add_zero] at h1
        exact h1.trans hw₀_root
      have hS_val : (S.coeff 1 : ℂ) * w₀ + (S.coeff 0 : ℂ) = 0 := by
        rw [hS_eq] at hS_eval; simpa [Polynomial.eval_map] using hS_eval
      have hc1 : S.coeff 1 = 0 := by
        have him := congrArg Complex.im hS_val
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero, Complex.zero_im] at him
        exact (mul_eq_zero.mp him).resolve_right hw₀_im.ne'
      have hc0 : S.coeff 0 = 0 := by
        have hre := congrArg Complex.re hS_val
        simp only [hc1, Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_re,
          Complex.zero_re] at hre
        exact hre
      have hS0 : S = 0 := by rw [hS_eq, hc1, hc0]; simp
      rw [hS0, zero_add] at hdiv; exact ⟨R, hdiv.symm⟩
    obtain ⟨R, hPR⟩ := hQ_dvd
    have hR_ne : R ≠ 0 := fun h0 ↦ hP_monic.ne_zero (by rw [hPR, h0, mul_zero])
    have hR_monic : R.Monic := by
      have h1 := congrArg Polynomial.leadingCoeff hPR
      rw [Polynomial.leadingCoeff_mul, hP_monic.leadingCoeff, hQ_monic.leadingCoeff, one_mul] at h1
      exact h1.symm
    have hR_deg : R.natDegree = 2 * m := by
      have h1 := congrArg Polynomial.natDegree hPR
      rw [Polynomial.natDegree_mul hQ_monic.ne_zero hR_ne, hP_deg, hQ_deg] at h1; omega
    have hR_no : ∀ x : ℝ, R.eval x ≠ 0 := fun x hx ↦
      hP_no x (by rw [hPR, Polynomial.eval_mul, hx, mul_zero])
    obtain ⟨w', hw'_im, hw'_fac⟩ :=
      exists_uhp_roots_of_monic_real_no_real_roots m R hR_monic hR_deg hR_no
    refine ⟨Fin.cons w₀ w', Fin.cases hw₀_im hw'_im, ?_⟩
    rw [hPR, Polynomial.map_mul, hQ_map, hw'_fac, Fin.prod_univ_succ]; rfl

/-- When the nodes `q` are pairwise distinct and `p` is a positive probability vector,
`Matrix.rationalStieltjesTwoPoly q p` factors into `m` conjugate pairs of linear factors with
roots in the open upper half-plane. -/
theorem exists_upperHalfPlane_roots_rationalStieltjesTwoPoly {m : ℕ}
    (q p : Fin (m + 1) → ℝ) (hq_inj : Function.Injective q)
    (hp_pos : ∀ k, 0 < p k) (hp_sum : ∑ k, p k = 1) :
    ∃ w : Fin m → ℂ, (∀ j, 0 < (w j).im) ∧
      rationalStieltjesTwoPoly q p =
        ∏ j : Fin m, ((Polynomial.X - Polynomial.C (w j)) *
          (Polynomial.X - Polynomial.C (starRingEnd ℂ (w j)))) := by
  let P : Polynomial ℝ :=
    ∑ k : Fin (m + 1), Polynomial.C (p k) *
      ∏ j ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (q j)) ^ 2
  have hP_map : P.map (algebraMap ℝ ℂ) = rationalStieltjesTwoPoly q p := by
    rw [rationalStieltjesTwoPoly_def, Polynomial.map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod]
    exact congrArg _ (Finset.prod_congr rfl fun j _ ↦ by simp)
  let S : Fin (m + 1) → Polynomial ℝ := fun k ↦
    ∏ j ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (q j)) ^ 2
  have hS_monic : ∀ k, (S k).Monic := fun k ↦
    Polynomial.monic_prod_of_monic _ _ fun j _ ↦ (Polynomial.monic_X_sub_C (q j)).pow 2
  have hS_deg : ∀ k, (S k).natDegree = 2 * m := fun k ↦ by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ ↦ (Polynomial.monic_X_sub_C (q j)).pow 2)]
    simp [Polynomial.natDegree_pow, mul_comm]
  have hP_coeff_top : P.coeff (2 * m) = 1 := by
    rw [show P.coeff (2 * m) = ∑ k, (Polynomial.C (p k) * S k).coeff (2 * m) from
      map_sum (Polynomial.lcoeff ℝ (2 * m)) _ _]
    have h1 : ∀ k, (Polynomial.C (p k) * S k).coeff (2 * m) = p k := fun k ↦ by
      rw [Polynomial.coeff_C_mul, ← hS_deg k, (hS_monic k).coeff_natDegree, mul_one]
    simp [h1, hp_sum]
  have hP_coeff_gt : ∀ d, 2 * m < d → P.coeff d = 0 := fun d hd ↦ by
    rw [show P.coeff d = ∑ k, (Polynomial.C (p k) * S k).coeff d from
      map_sum (Polynomial.lcoeff ℝ d) _ _]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Polynomial.coeff_C_mul,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hS_deg k]; exact hd), mul_zero]
  have hP_deg : P.natDegree = 2 * m :=
    le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hP_coeff_gt)
      (Polynomial.le_natDegree_of_ne_zero (by rw [hP_coeff_top]; exact one_ne_zero))
  have hP_monic : P.Monic := by rw [Polynomial.Monic, Polynomial.leadingCoeff, hP_deg, hP_coeff_top]
  have hP_pos : ∀ x : ℝ, 0 < P.eval x := fun x ↦ by
    rw [show P.eval x = ∑ k, (Polynomial.C (p k) * S k).eval x from
      map_sum (Polynomial.evalRingHom x) _ _]
    have hnonneg : ∀ k, 0 ≤ (Polynomial.C (p k) * S k).eval x := fun k ↦ by
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      exact mul_nonneg (hp_pos k).le (Finset.prod_nonneg fun _ _ ↦ by simp [sq_nonneg])
    by_cases hx : ∃ k : Fin (m + 1), x = q k
    · obtain ⟨k, rfl⟩ := hx
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun i _ ↦ hnonneg i) (Finset.mem_univ k))
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      refine mul_pos (hp_pos k) (Finset.prod_pos fun j hj ↦ ?_)
      have hne : q k - q j ≠ 0 :=
        sub_ne_zero.mpr (fun h ↦ (Finset.mem_erase.mp hj).1 (hq_inj h).symm)
      simpa using sq_pos_of_ne_zero hne
    · push Not at hx
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun i _ ↦ hnonneg i) (Finset.mem_univ 0))
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      exact mul_pos (hp_pos 0)
        (Finset.prod_pos fun j _ ↦ by simpa using sq_pos_of_ne_zero (sub_ne_zero.mpr (hx j)))
  rw [← hP_map]
  exact exists_uhp_roots_of_monic_real_no_real_roots m P hP_monic hP_deg (fun x ↦ (hP_pos x).ne')

/-- Kristiansen power-sum nonnegativity inequality for the upper-half-plane roots of
`Matrix.rationalStieltjesTwoPoly q p` with positive nodes `q`. -/
theorem two_mul_sum_pow_sub_sum_roots_pow_nonneg {m : ℕ}
    {q p : Fin (m + 1) → ℝ} (hq_pos : ∀ k, 0 < q k)
    (hp_pos : ∀ k, 0 < p k) (hp_sum : ∑ k, p k = 1)
    {w : Fin m → ℂ} (hw_im : ∀ j, 0 < (w j).im)
    (hfac : rationalStieltjesTwoPoly q p =
      ∏ j : Fin m, ((Polynomial.X - Polynomial.C (w j)) *
        (Polynomial.X - Polynomial.C (starRingEnd ℂ (w j)))))
    {N : ℕ} (hN : 1 ≤ N) :
    0 ≤ 2 * ∑ k : Fin (m + 1), q k ^ N - 2 * ∑ j : Fin m, (w j ^ N).re := by
  obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort (fun j : Fin m ↦ ‖w j‖)
  let w' : Fin m → ℂ := w ∘ σ
  have hw'_im : ∀ j, 0 < (w' j).im := fun j ↦ hw_im (σ j)
  have hw'_anti : Antitone (fun j ↦ ‖w' j‖) := by
    rw [show (fun j ↦ ‖w' j‖) = TauCeti.decSort (fun j : Fin m ↦ ‖w j‖) from hσ.symm]
    exact TauCeti.decSort_antitone _
  have hfac' : rationalStieltjesTwoPoly q p =
      ∏ j : Fin m, ((Polynomial.X - Polynomial.C (w' j)) *
        (Polynomial.X - Polynomial.C (starRingEnd ℂ (w' j)))) := by
    rw [hfac]; exact (Equiv.prod_comp σ _).symm
  obtain ⟨U, hU, hA, hchar⟩ :=
    exists_isometry_charpoly_eq_rationalStieltjesTwoPoly q p hp_pos hp_sum
  have hD_sq : Matrix.diagonal (fun k : Fin (m + 1) ↦ (q k : ℂ)) *
      Matrix.diagonal (fun k : Fin (m + 1) ↦ (q k : ℂ)) =
      Matrix.diagonal (fun k : Fin (m + 1) ↦ ((q k : ℂ) ^ 2)) := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext k; ring
  rw [hD_sq, hfac'] at hchar
  let a : Fin m → ℝ := fun j ↦ ‖w' j‖
  let b : Fin m → ℝ := fun j ↦ TauCeti.decSort (fun k : Fin (m + 1) ↦ |q k|) j.castSucc
  have ha_pos : ∀ j, 0 < a j := fun j ↦ lt_of_lt_of_le (hw'_im j) (Complex.im_le_norm (w' j))
  have hb_pos : ∀ j, 0 < b j := fun j ↦ by
    obtain ⟨τ, hτ⟩ := TauCeti.exists_perm_decSort (fun k : Fin (m + 1) ↦ |q k|)
    dsimp [b]; rw [congrFun hτ j.castSucc]; exact abs_pos.mpr (hq_pos _).ne'
  have hb_anti : Antitone b := fun _ _ hij ↦
    TauCeti.decSort_antitone (fun k : Fin (m + 1) ↦ |q k|) (Fin.castSucc_le_castSucc_iff.mpr hij)
  have hprod : ∀ k : ℕ, ∏ i ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < k), a i ≤
      ∏ i ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < k), b i := fun k ↦ by
    have haux : ∀ r ≤ m, ∏ i ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < r), a i ≤
        ∏ i ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < r), b i := fun r hr ↦ by
      have hmaj := prod_norm_roots_quadraticPencil_le q _ hA U hU w' hw'_im hw'_anti hchar r hr
      refine hmaj.trans_eq ?_; symm
      refine Finset.prod_bij (fun j _ ↦ j.castSucc)
        (fun j hj ↦ by simpa using hj) (fun _ _ _ _ h ↦ Fin.castSucc_injective m h)
        (fun j hj ↦ ⟨⟨j.val, lt_of_lt_of_le (Finset.mem_filter.mp hj).2 hr⟩,
          by simp [(Finset.mem_filter.mp hj).2], rfl⟩)
        (fun _ _ ↦ rfl)
    by_cases hk : k ≤ m
    · exact haux k hk
    · have hf_eq : Finset.univ.filter (fun j : Fin m ↦ j.val < k) =
          Finset.univ.filter (fun j : Fin m ↦ j.val < m) := by
        ext j; simp [lt_of_lt_of_le j.isLt (le_of_not_ge hk)]
      rw [hf_eq]; exact haux m le_rfl
  have hpow := sum_pow_le_of_prod_le hw'_anti hb_anti ha_pos hb_pos hprod hN
  have hsum_b : ∑ j : Fin m, b j ^ N ≤ ∑ k : Fin (m + 1), q k ^ N := by
    obtain ⟨τ, hτ⟩ := TauCeti.exists_perm_decSort (fun i : Fin (m + 1) ↦ |q i|)
    have h1 : ∑ j : Fin m, b j ^ N ≤
        ∑ k : Fin (m + 1), (TauCeti.decSort (fun i : Fin (m + 1) ↦ |q i|) k) ^ N := by
      rw [Fin.sum_univ_castSucc]
      have hlast : 0 ≤ (TauCeti.decSort (fun i : Fin (m + 1) ↦ |q i|) (Fin.last m)) ^ N := by
        rw [congrFun hτ (Fin.last m)]; exact pow_nonneg (abs_nonneg _) N
      linarith
    have h2 : ∑ k : Fin (m + 1), (TauCeti.decSort (fun i : Fin (m + 1) ↦ |q i|) k) ^ N =
        ∑ k : Fin (m + 1), q k ^ N := by
      have h3 : ∑ k : Fin (m + 1), (TauCeti.decSort (fun i : Fin (m + 1) ↦ |q i|) k) ^ N =
          ∑ k : Fin (m + 1), |q (τ k)| ^ N :=
        Finset.sum_congr rfl fun k _ ↦ by rw [congrFun hτ k]; rfl
      rw [h3, Equiv.sum_comp τ (fun k : Fin (m + 1) ↦ |q k| ^ N)]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [abs_of_pos (hq_pos k)]
    exact h1.trans_eq h2
  have hre : ∑ j : Fin m, (w j ^ N).re ≤ ∑ j : Fin m, a j ^ N := by
    rw [← Equiv.sum_comp σ (fun j : Fin m ↦ (w j ^ N).re)]
    exact Finset.sum_le_sum fun j _ ↦
      (Complex.re_le_norm (w' j ^ N)).trans_eq (by simp [a])
  linarith

private theorem tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (l i))) :
    Filter.Tendsto (fun N ↦ ∑ i ∈ s, f i N) Filter.atTop (nhds (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.sum_insert ha] using h1.add h2

/-- Kristiansen exponential-sum nonnegativity inequality for the upper-half-plane roots of
`Matrix.rationalStieltjesTwoPoly (-a) p` with positive decay rates `a`. -/
theorem two_mul_sum_exp_neg_sub_sum_exp_roots_nonneg {m : ℕ}
    {a p : Fin (m + 1) → ℝ} (ha_pos : ∀ k, 0 < a k)
    (hp_pos : ∀ k, 0 < p k) (hp_sum : ∑ k, p k = 1)
    {z : Fin m → ℂ} (hz_im : ∀ j, 0 < (z j).im)
    (hfac : rationalStieltjesTwoPoly (-a) p =
      ∏ j : Fin m, ((Polynomial.X - Polynomial.C (z j)) *
        (Polynomial.X - Polynomial.C (starRingEnd ℂ (z j)))))
    {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 2 * ∑ k : Fin (m + 1), Real.exp (-a k * t) -
      2 * ∑ j : Fin m, (Complex.exp (z j * (t : ℂ))).re := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · have hlim_lhs : Filter.Tendsto
        (fun N : ℕ ↦ 2 * ∑ k : Fin (m + 1), (1 + (-a k * t) / (N : ℝ)) ^ N -
          2 * ∑ j : Fin m, ((1 + (z j * (t : ℂ)) / (N : ℂ)) ^ N).re) Filter.atTop
        (nhds (2 * ∑ k : Fin (m + 1), Real.exp (-a k * t) -
          2 * ∑ j : Fin m, (Complex.exp (z j * (t : ℂ))).re)) :=
      (Filter.Tendsto.const_mul 2 (tendsto_finset_sum_real _ fun k _ ↦
        Real.tendsto_one_add_div_pow_exp (-a k * t))).sub
        (Filter.Tendsto.const_mul 2 (tendsto_finset_sum_real _ fun j _ ↦
          (Complex.continuous_re.tendsto _).comp
            (Complex.tendsto_one_add_div_pow_exp (z j * (t : ℂ)))))
    have hev : ∀ᶠ N : ℕ in Filter.atTop,
        0 ≤ 2 * ∑ k : Fin (m + 1), (1 + (-a k * t) / (N : ℝ)) ^ N -
          2 * ∑ j : Fin m, ((1 + (z j * (t : ℂ)) / (N : ℂ)) ^ N).re := by
      have hbound : ∀ k : Fin (m + 1), ∀ᶠ N : ℕ in Filter.atTop,
          0 < 1 + (-a k * t) / (N : ℝ) := fun k ↦ by
        filter_upwards [Filter.eventually_gt_atTop ⌈a k * t⌉₊] with N hN
        have hN_gt : a k * t < (N : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) (Nat.cast_lt.mpr hN)
        have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans (mul_pos (ha_pos k) ht_pos) hN_gt
        rw [neg_mul, neg_div, ← sub_eq_add_neg, sub_pos, div_lt_one hN_pos]
        exact hN_gt
      have hall : ∀ᶠ N : ℕ in Filter.atTop,
          1 ≤ N ∧ ∀ k : Fin (m + 1), 0 < 1 + (-a k * t) / (N : ℝ) :=
        (Filter.eventually_ge_atTop 1).and (Filter.eventually_all.mpr hbound)
      filter_upwards [hall] with N ⟨hN, hq_pos⟩
      let c : ℝ := t / (N : ℝ)
      have hc_pos : 0 < c := div_pos ht_pos (Nat.cast_pos.mpr hN)
      let qN : Fin (m + 1) → ℝ := fun k ↦ 1 + (-a k * t) / (N : ℝ)
      let wN : Fin m → ℂ := fun j ↦ 1 + (z j * (t : ℂ)) / (N : ℂ)
      have hwN_eq : ∀ j : Fin m, wN j = 1 + (c : ℂ) * z j := fun j ↦ by
        simp only [wN, c, Complex.ofReal_div, Complex.ofReal_natCast]; ring
      have hwN_im : ∀ j : Fin m, 0 < (wN j).im := fun j ↦ by
        rw [hwN_eq j]
        simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, zero_add]
        exact mul_pos hc_pos (hz_im j)
      have hfacN : rationalStieltjesTwoPoly qN p =
          ∏ j : Fin m, ((Polynomial.X - Polynomial.C (wN j)) *
            (Polynomial.X - Polynomial.C (starRingEnd ℂ (wN j)))) := by
        apply Polynomial.funext; intro ζ
        have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
        let ξ : ℂ := (ζ - 1) / (c : ℂ)
        have hζ : ζ = 1 + (c : ℂ) * ξ := by dsimp [ξ]; field_simp [hc_ne]; ring
        have hqN_eq : ∀ k : Fin (m + 1), (qN k : ℂ) = 1 + (c : ℂ) * ((-a k : ℝ) : ℂ) := fun k ↦ by
          simp only [qN, c, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_div,
            Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_natCast]; ring
        rw [rationalStieltjesTwoPoly_eval, Polynomial.eval_prod]
        have hlhs : ∑ k : Fin (m + 1), (p k : ℂ) *
              ∏ j ∈ Finset.univ.erase k, (ζ - (qN j : ℂ)) ^ 2 =
            ((c : ℂ) ^ 2) ^ m * (rationalStieltjesTwoPoly (-a) p).eval ξ := by
          rw [rationalStieltjesTwoPoly_eval, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hterm : ∀ j : Fin (m + 1), (ζ - (qN j : ℂ)) ^ 2 =
              (c : ℂ) ^ 2 * (ξ - ((-a j : ℝ) : ℂ)) ^ 2 := fun j ↦ by rw [hζ, hqN_eq j]; ring
          rw [Finset.prod_congr rfl (fun j _ ↦ hterm j), Finset.prod_mul_distrib,
            Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin,
            Nat.add_sub_cancel]
          simp only [Pi.neg_apply, Complex.ofReal_neg]; ring
        have hrhs : ∏ j : Fin m, ((Polynomial.X - Polynomial.C (wN j)) *
              (Polynomial.X - Polynomial.C (starRingEnd ℂ (wN j)))).eval ζ =
            ((c : ℂ) ^ 2) ^ m * (∏ j : Fin m, ((Polynomial.X - Polynomial.C (z j)) *
              (Polynomial.X - Polynomial.C (starRingEnd ℂ (z j))))).eval ξ := by
          rw [Polynomial.eval_prod]
          have hterm : ∀ j : Fin m, ((Polynomial.X - Polynomial.C (wN j)) *
                (Polynomial.X - Polynomial.C (starRingEnd ℂ (wN j)))).eval ζ = (c : ℂ) ^ 2 *
                ((Polynomial.X - Polynomial.C (z j)) *
                  (Polynomial.X - Polynomial.C (starRingEnd ℂ (z j)))).eval ξ := fun j ↦ by
            simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
              Polynomial.eval_C]
            rw [hζ, hwN_eq j]; simp only [map_add, map_one, map_mul, Complex.conj_ofReal]; ring
          rw [Finset.prod_congr rfl (fun j _ ↦ hterm j), Finset.prod_mul_distrib,
            Finset.prod_const, Finset.card_fin]
        rw [hlhs, hrhs, hfac]
      exact two_mul_sum_pow_sub_sum_roots_pow_nonneg hq_pos hp_pos hp_sum hwN_im hfacN hN
    exact ge_of_tendsto hlim_lhs hev

end

end Matrix
