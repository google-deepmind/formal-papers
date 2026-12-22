module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AffineHypersurface
public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ProgressionFourier

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.PlaneCurveBridge
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.PlaneIntersection
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ProjectiveHypersurface.SchwartzZippel
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Bombieri--Chalk--Smith Exponential Sum Bound on Affine Plane Curves

This module proves the Bombieri--Chalk--Smith linear-phase exponential sum bound
`MvPolynomial.norm_sum_stdAddChar_affineHypersurface_le` for arbitrary bivariate polynomials
$f \in (\mathbb{Z}/p\mathbb{Z})[X_0, X_1]$ with $\deg(f) \ge 1$ and $(b_1, b_2) \ne (0, 0)$ such
that no linear polynomial $b_1 X_0 + b_2 X_1 + c$ ($c \in \overline{\mathbb{F}_p}$) divides
$f_{\overline{\mathbb{F}_p}}$.

## Proof architecture

1. **Elementary reductions**: Schwartz--Zippel handles the small-prime regime $p \le 4 d^2$;
   an invertible $2 \times 2$ linear coordinate change reduces $(b_1, b_2) \ne (0, 0)$ to $(1, 0)$;
   and degree-one polynomials with no vertical factor give exact vanishing via character
   orthogonality.
2. **Non-geometrically-irreducible factors**: Over $\overline{\mathbb{F}_p}$, every irreducible
   factor $h$ of $f$ is coprime to its Frobenius conjugate $\Phi(h)$, so Bézout bounds the
   $\mathbb{F}_p$-rational zeros of $f$ by $d^2$.
3. **General polynomials**: Factor $f$ into pairwise relatively prime irreducibles in
   $(\mathbb{Z}/p\mathbb{Z})[X_0, X_1]$, apply `norm_sum_stdAddChar_le_of_isAbsolutelyIrreducible`
   on geometrically irreducible components and inclusion--exclusion with pairwise Bézout
   intersection bounds across components.

## Main declarations

* `MvPolynomial.norm_sum_stdAddChar_affineHypersurface_le`: the full Bombieri--Chalk--Smith bound
  $\bigl\|\sum_{x \in V_{\mathbb{F}_p}(f)} \psi_p(b_1 x_0 + b_2 x_1)\bigr\| \le 2 d^2 \sqrt{p}$.
-/

open Matrix

namespace MvPolynomial

private lemma fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨_ | _ | n, hn⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

/-! ### 1. Elementary reductions: small-prime regime, degree 1, and linear coordinate change -/

section ElementaryReductions

private lemma norm_sum_stdAddChar_le_card {p : ℕ} [Fact p.Prime]
    (T : Finset (Fin 2 → ZMod p)) (b₁ b₂ : ZMod p) :
    ‖∑ x ∈ T, (ZMod.stdAddChar (b₁ * x 0 + b₂ * x 1) : ℂ)‖ ≤ (T.card : ℝ) := by
  calc ‖∑ x ∈ T, (ZMod.stdAddChar (b₁ * x 0 + b₂ * x 1) : ℂ)‖
      ≤ ∑ x ∈ T, ‖(ZMod.stdAddChar (b₁ * x 0 + b₂ * x 1) : ℂ)‖ := norm_sum_le _ _
    _ = ∑ _x ∈ T, (1 : ℝ) := Finset.sum_congr rfl fun _ _ ↦ Circle.norm_coe _
    _ = (T.card : ℝ) := by simp

/-- In the small-prime regime `p ≤ 4 * d^2`, the affine Schwartz--Zippel bound directly gives
`‖∑_{f(x) = 0} ψ_p(b₁ x₀ + b₂ x₁)‖ ≤ d * p ≤ 2 * d^2 * √p`. -/
private lemma norm_sum_stdAddChar_le_of_le_four_mul_sq {p : ℕ} [Fact p.Prime]
    {f : MvPolynomial (Fin 2) (ZMod p)} (hf : f ≠ 0) (b₁ b₂ : ZMod p)
    (hp : p ≤ 4 * f.totalDegree ^ 2) :
    ‖∑ x ∈ affineHypersurfaceZeroFinset (ZMod p) f,
        (ZMod.stdAddChar (b₁ * x 0 + b₂ * x 1) : ℂ)‖ ≤
      2 * (f.totalDegree : ℝ) ^ 2 * Real.sqrt p := by
  have hsz : (affineHypersurfaceZeroFinset (ZMod p) f).card ≤ f.totalDegree * p := by
    rw [card_affineHypersurfaceZeroFinset, affineHypersurfaceCard_eq_natCard]
    have h := natCard_affineZero_le_totalDegree_mul_pow (L := ZMod p) hf
    simpa [Nat.card_zmod, Nat.card_eq_fintype_card] using h
  have hsqrt : Real.sqrt p ≤ 2 * (f.totalDegree : ℝ) := by
    have hp_real : (p : ℝ) ≤ (2 * (f.totalDegree : ℝ)) ^ 2 := by
      have : (p : ℝ) ≤ 4 * (f.totalDegree : ℝ) ^ 2 := by exact_mod_cast hp
      linarith
    exact (Real.sqrt_le_sqrt hp_real).trans (Real.sqrt_sq (by positivity)).le
  have hmul : (f.totalDegree : ℝ) * (p : ℝ) ≤ 2 * (f.totalDegree : ℝ) ^ 2 * Real.sqrt p := by
    have hsq : (p : ℝ) = Real.sqrt p * Real.sqrt p :=
      (Real.mul_self_sqrt (Nat.cast_nonneg p)).symm
    calc (f.totalDegree : ℝ) * (p : ℝ)
        = (f.totalDegree : ℝ) * Real.sqrt p * Real.sqrt p := by rw [mul_assoc, ← hsq]
      _ ≤ (f.totalDegree : ℝ) * Real.sqrt p * (2 * (f.totalDegree : ℝ)) :=
          mul_le_mul_of_nonneg_left hsqrt (by positivity)
      _ = 2 * (f.totalDegree : ℝ) ^ 2 * Real.sqrt p := by ring
  exact (norm_sum_stdAddChar_le_card _ b₁ b₂).trans
    ((Nat.cast_le (α := ℝ).mpr hsz).trans (by simpa [Nat.cast_mul] using hmul))

/-- Exact vanishing for a degree-1 polynomial not divisible by `X 0 + C c`. -/
private lemma sum_stdAddChar_zero_of_totalDegree_eq_one {p : ℕ} [Fact p.Prime]
    {f : MvPolynomial (Fin 2) (ZMod p)} (hf : f.totalDegree = 1)
    (hndvd : ∀ c : AlgebraicClosure (ZMod p),
      ¬ (X 0 + C c ∣ MvPolynomial.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) f)) :
    ∑ x ∈ affineHypersurfaceZeroFinset (ZMod p) f, (ZMod.stdAddChar (x 0) : ℂ) = 0 := by
  set a₀ : ZMod p := f.coeff 0
  set a₁ : ZMod p := f.coeff (Finsupp.single 0 1)
  set a₂ : ZMod p := f.coeff (Finsupp.single 1 1)
  have hf_eq : f = C a₀ + C a₁ * X 0 + C a₂ * X 1 := by
    conv_lhs => rw [eq_C_add_sum_C_mul_X_of_totalDegree_le_one hf.le]
    rw [Fin.sum_univ_two]; ring
  have ha₂ : a₂ ≠ 0 := by
    intro h0
    have ha₁ : a₁ ≠ 0 := by
      obtain ⟨i, hi⟩ := exists_coeff_single_one_ne_zero_of_totalDegree_eq_one hf
      rcases fin2_eq_zero_or_one i with rfl | rfl
      · exact hi
      · exact (hi h0).elim
    refine hndvd (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (a₁⁻¹ * a₀))
      ⟨C (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a₁), ?_⟩
    have hf' : f = C a₁ * (X 0 + C (a₁⁻¹ * a₀)) := by
      rw [hf_eq, h0, map_zero, zero_mul, add_zero, mul_add, ← C_mul,
        mul_inv_cancel_left₀ ha₁, add_comm]
    rw [hf', map_mul, map_add, map_C, map_X, map_C, mul_comm]
  have heval : ∀ x : Fin 2 → ZMod p, eval x f = a₀ + a₁ * x 0 + a₂ * x 1 := fun x ↦ by
    rw [hf_eq, map_add, map_add, map_mul, map_mul, eval_C, eval_C, eval_C, eval_X, eval_X]
  let g : ZMod p → (Fin 2 → ZMod p) := fun t ↦ ![t, -(a₀ + a₁ * t) * a₂⁻¹]
  have hbij : ∑ x ∈ affineHypersurfaceZeroFinset (ZMod p) f, (ZMod.stdAddChar (x 0) : ℂ) =
      ∑ t : ZMod p, (ZMod.stdAddChar t : ℂ) := by
    refine Finset.sum_nbij' (fun x ↦ x 0) g (fun _ _ ↦ Finset.mem_univ _) (fun t _ ↦ ?_)
      (fun x hx ↦ ?_) (fun t _ ↦ rfl) (fun _ _ ↦ rfl)
    · rw [mem_affineHypersurfaceZeroFinset_iff, heval]
      simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hmul : a₂ * (-(a₀ + a₁ * t) * a₂⁻¹) = -(a₀ + a₁ * t) := by
        rw [mul_comm a₂, mul_assoc, inv_mul_cancel₀ ha₂, mul_one]
      rw [hmul, add_neg_cancel]
    · rw [mem_affineHypersurfaceZeroFinset_iff, heval] at hx
      ext i; rcases fin2_eq_zero_or_one i with rfl | rfl
      · rfl
      · simp only [g, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        apply mul_left_cancel₀ ha₂
        have hmul : a₂ * (-(a₀ + a₁ * x 0) * a₂⁻¹) = -(a₀ + a₁ * x 0) := by
          rw [mul_comm a₂, mul_assoc, inv_mul_cancel₀ ha₂, mul_one]
        rw [hmul]
        linear_combination -hx
  rw [hbij]
  have h0 := ZMod.sum_stdAddChar_mul (N := p) (1 : ZMod p)
  simp only [one_mul, one_ne_zero, ↓reduceIte] at h0
  exact h0

/-- Invertible linear coordinate change reduces any nonzero frequency `(b₁, b₂)` to `(1, 0)`. -/
private lemma exists_linearSubst_phase_one_zero {p : ℕ} [Fact p.Prime]
    (f : MvPolynomial (Fin 2) (ZMod p)) {b₁ b₂ : ZMod p} (hb : (b₁, b₂) ≠ (0, 0))
    (hndvd : ∀ c : AlgebraicClosure (ZMod p),
      ¬ (C (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b₁) * X 0 +
          C (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b₂) * X 1 + C c ∣
        MvPolynomial.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) f)) :
    ∃ f' : MvPolynomial (Fin 2) (ZMod p),
      f'.totalDegree = f.totalDegree ∧
      (∀ c : AlgebraicClosure (ZMod p),
        ¬ (X 0 + C c ∣ MvPolynomial.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) f')) ∧
      ∑ x ∈ affineHypersurfaceZeroFinset (ZMod p) f,
          (ZMod.stdAddChar (b₁ * x 0 + b₂ * x 1) : ℂ) =
        ∑ y ∈ affineHypersurfaceZeroFinset (ZMod p) f', (ZMod.stdAddChar (y 0) : ℂ) := by
  have hdet : ∃ c₁ c₂ : ZMod p, b₁ * c₂ - b₂ * c₁ = 1 := by
    by_cases hb₁ : b₁ = 0
    · have hb₂ : b₂ ≠ 0 := fun h ↦ hb (Prod.ext hb₁ h)
      exact ⟨-b₂⁻¹, 0, by simp [hb₁, mul_inv_cancel₀ hb₂]⟩
    · exact ⟨0, b₁⁻¹, by simp [mul_inv_cancel₀ hb₁]⟩
  obtain ⟨c₁, c₂, hΔ⟩ := hdet
  let M : Matrix (Fin 2) (Fin 2) (ZMod p) := !![b₁, b₂; c₁, c₂]
  let N : Matrix (Fin 2) (Fin 2) (ZMod p) := !![c₂, -b₂; -c₁, b₁]
  have hMN : M * N = 1 := by
    ext i j
    rcases fin2_eq_zero_or_one i with rfl | rfl <;>
      rcases fin2_eq_zero_or_one j with rfl | rfl <;>
      simp [M, N, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hΔ
    · ring
    · ring
    · linear_combination hΔ
  have hNM : N * M = 1 := by
    ext i j
    rcases fin2_eq_zero_or_one i with rfl | rfl <;>
      rcases fin2_eq_zero_or_one j with rfl | rfl <;>
      simp [M, N, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hΔ
    · ring
    · ring
    · linear_combination hΔ
  let f' : MvPolynomial (Fin 2) (ZMod p) := linearSubst N f
  refine ⟨f', ?_, ?_, ?_⟩
  · refine le_antisymm (totalDegree_linearSubst_le N f) ?_
    have hback : linearSubst M f' = f := by
      dsimp only [f']
      rw [← linearSubst_mul_apply, hNM, linearSubst_one, AlgHom.id_apply]
    simpa only [hback] using totalDegree_linearSubst_le M f'
  · intro c ⟨q, hq⟩
    let ι : ZMod p →+* AlgebraicClosure (ZMod p) := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
    have hmap_f' : MvPolynomial.map ι f' = linearSubst (N.map ι) (MvPolynomial.map ι f) := by
      dsimp only [f']
      rw [map_linearSubst]
    have hNM_map : (N.map ι) * (M.map ι) = 1 := by
      rw [← Matrix.map_mul, hNM, Matrix.map_one ι (map_zero ι) (map_one ι)]
    have hback_map : linearSubst (M.map ι) (MvPolynomial.map ι f') = MvPolynomial.map ι f := by
      rw [hmap_f', ← linearSubst_mul_apply, hNM_map, linearSubst_one, AlgHom.id_apply]
    have hlin_map : linearSubst (M.map ι) (X 0 + C c) =
        C (ι b₁) * X 0 + C (ι b₂) * X 1 + C c := by
      have hC : linearSubst (M.map ι) (C c) = C c := AlgHom.commutes (linearSubst (M.map ι)) c
      rw [map_add, linearSubst_X, hC, Fin.sum_univ_two]
      simp [M]
    refine hndvd c ⟨linearSubst (M.map ι) q, ?_⟩
    rw [← hback_map, hq, map_mul, hlin_map]
  · refine Finset.sum_nbij' (fun x ↦ M *ᵥ x) (fun y ↦ N *ᵥ y) (fun x hx ↦ ?_) (fun y hy ↦ ?_)
      (fun x _ ↦ by rw [mulVec_mulVec, hNM, one_mulVec])
      (fun y _ ↦ by rw [mulVec_mulVec, hMN, one_mulVec]) (fun x _ ↦ ?_)
    · rw [mem_affineHypersurfaceZeroFinset_iff] at hx ⊢
      dsimp only [f']
      rw [eval_linearSubst, mulVec_mulVec, hNM, one_mulVec, hx]
    · rw [mem_affineHypersurfaceZeroFinset_iff] at hy ⊢
      dsimp only [f'] at hy
      rwa [eval_linearSubst] at hy
    · congr 1
      simp [M, mulVec, dotProduct, Fin.sum_univ_two]

end ElementaryReductions

/-! ### 2. Irreducible factorization and non-geometrically-irreducible Frobenius Bézout bound -/

section NonGeometricallyIrreducible

private lemma isUnit_mvPoly_iff_exists_C {L : Type*} [Field L] {σ : Type*}
    (u : MvPolynomial σ L) : IsUnit u ↔ ∃ c : L, c ≠ 0 ∧ u = C c := by
  constructor
  · intro hu
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    have hu0 : u ≠ 0 := hu.ne_zero
    have hv0 : v ≠ 0 := right_ne_zero_of_mul (by rw [hv]; exact one_ne_zero)
    have hdeg := congrArg totalDegree hv
    rw [totalDegree_mul_of_isDomain hu0 hv0, totalDegree_one] at hdeg
    have hu_deg : u.totalDegree = 0 := by omega
    have huC : u = C (u.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hu_deg
    refine ⟨u.coeff 0, fun hc0 ↦ hu0 (by rw [huC, hc0, map_zero]), huC⟩
  · rintro ⟨c, hc, rfl⟩
    exact hc.isUnit.map C

/-- Every nonzero bivariate polynomial over a field decomposes into a finite set of pairwise
relatively prime irreducible factors whose degree sum is at most `f.totalDegree` and whose union of
zero sets equals the zero set of `f`. -/
private lemma exists_finset_irreducible_factors {k : Type*} [Field k]
    (f : MvPolynomial (Fin 2) k) (hf : f ≠ 0) :
    ∃ G : Finset (MvPolynomial (Fin 2) k),
      (∀ g ∈ G, Irreducible g ∧ g ∣ f) ∧
      (∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ → _root_.IsRelPrime g₁ g₂) ∧
      (∑ g ∈ G, g.totalDegree ≤ f.totalDegree) ∧
      (∀ x : Fin 2 → k, eval x f = 0 ↔ ∃ g ∈ G, eval x g = 0) := by
  classical
  induction hn : f.totalDegree using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hfC : f = C (f.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hn
      have hc0 : f.coeff 0 ≠ 0 := fun hc ↦ hf (by rw [hfC, hc, map_zero])
      refine ⟨∅, by simp, by simp, by simp, fun x ↦ ?_⟩
      rw [hfC, eval_C]
      simp [hc0]
    · have hf_not_unit : ¬ IsUnit f := by
        intro hu
        obtain ⟨c, -, hfC⟩ := (isUnit_mvPoly_iff_exists_C f).mp hu
        rw [hfC, totalDegree_C] at hn
        omega
      obtain ⟨g, hg_irr, hg_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hf_not_unit hf
      obtain ⟨q, hq⟩ := hg_dvd
      have hg_ne : g ≠ 0 := hg_irr.ne_zero
      have hq_ne : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hf)
      have hg_pos : 1 ≤ g.totalDegree := by
        by_contra hlt
        have hg0 : g.totalDegree = 0 := by omega
        have hgC : g = C (g.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hg0
        have hc0 : g.coeff 0 ≠ 0 := fun hc ↦ hg_ne (by rw [hgC, hc, map_zero])
        exact hg_irr.not_isUnit (hgC ▸ hc0.isUnit.map C)
      have hdeg_add : f.totalDegree = g.totalDegree + q.totalDegree := by
        rw [hq, totalDegree_mul_of_isDomain hg_ne hq_ne]
      have hq_lt : q.totalDegree < n := by omega
      obtain ⟨G', hG'_irr, hG'_rel, hG'_deg, hG'_ev⟩ := ih q.totalDegree hq_lt q hq_ne rfl
      by_cases hassoc : ∃ h ∈ G', Associated g h
      · obtain ⟨h, hhG', ⟨u, hu⟩⟩ := hassoc
        refine ⟨G', fun k' hk' ↦
          ⟨(hG'_irr k' hk').1, (hG'_irr k' hk').2.trans ⟨g, by rw [hq, mul_comm]⟩⟩,
          hG'_rel, hG'_deg.trans (by omega), fun x ↦ ?_⟩
        constructor
        · intro hfx
          rw [hq, map_mul, mul_eq_zero] at hfx
          rcases hfx with hgx | hqx
          · refine ⟨h, hhG', ?_⟩
            rw [← hu, map_mul, hgx, zero_mul]
          · exact (hG'_ev x).mp hqx
        · rintro ⟨k', hk', hk'x⟩
          rw [hq, map_mul, (hG'_ev x).mpr ⟨k', hk', hk'x⟩, mul_zero]
      · push Not at hassoc
        have hg_not_mem : g ∉ G' := fun hg' ↦ hassoc g hg' (Associated.refl g)
        refine ⟨insert g G', ?_, ?_, ?_, ?_⟩
        · intro k' hk'
          rcases Finset.mem_insert.mp hk' with rfl | hk'G'
          · exact ⟨hg_irr, ⟨q, hq⟩⟩
          · exact ⟨(hG'_irr k' hk'G').1, (hG'_irr k' hk'G').2.trans ⟨g, by rw [hq, mul_comm]⟩⟩
        · intro g₁ hg₁ g₂ hg₂ hne
          rcases Finset.mem_insert.mp hg₁ with rfl | hg₁' <;>
            rcases Finset.mem_insert.mp hg₂ with rfl | hg₂'
          · exact (hne rfl).elim
          · refine hg_irr.dvd_or_isRelPrime.resolve_left fun hdvd ↦ hassoc g₂ hg₂' ?_
            exact associated_of_dvd_dvd hdvd (hg_irr.dvd_symm (hG'_irr g₂ hg₂').1 hdvd)
          · refine (hg_irr.dvd_or_isRelPrime.resolve_left fun hdvd ↦ hassoc g₁ hg₁' ?_).symm
            exact associated_of_dvd_dvd hdvd (hg_irr.dvd_symm (hG'_irr g₁ hg₁').1 hdvd)
          · exact hG'_rel g₁ hg₁' g₂ hg₂' hne
        · rw [Finset.sum_insert hg_not_mem]
          omega
        · intro x
          rw [hq, map_mul, mul_eq_zero, hG'_ev x]
          constructor
          · rintro (hgx | ⟨h, hh, hhx⟩)
            · exact ⟨g, Finset.mem_insert_self _ _, hgx⟩
            · exact ⟨h, Finset.mem_insert_of_mem hh, hhx⟩
          · rintro ⟨h, hh, hhx⟩
            rcases Finset.mem_insert.mp hh with rfl | hh'
            · exact Or.inl hhx
            · exact Or.inr ⟨h, hh', hhx⟩

/-- If `g ∈ (ZMod p)[X₀, X₁]` is irreducible over `ZMod p` but NOT geometrically irreducible, then
`g` has at most `g.totalDegree^2` rational zeros over `ZMod p` (each geometric factor is coprime
to its Frobenius conjugate). -/
private lemma affineHypersurfaceCard_le_sq_of_not_isAbsolutelyIrreducible {p : ℕ} [Fact p.Prime]
    {g : MvPolynomial (Fin 2) (ZMod p)} (hg_irr : Irreducible g)
    (hnot : ¬ g.IsAbsolutelyIrreducible) :
    affineHypersurfaceCard (ZMod p) g ≤ g.totalDegree ^ 2 := by
  classical
  let L := AlgebraicClosure (ZMod p)
  let ι : ZMod p →+* L := algebraMap (ZMod p) L
  have _ : CharP L p := charP_of_injective_algebraMap ι.injective p
  have _ : ExpChar L p := ExpChar.prime (Fact.out : p.Prime)
  let φ : L →+* L := frobenius L p
  have hφ_apply : ∀ x : L, φ x = x ^ p := fun _ ↦ rfl
  have hφ_surj : Function.Surjective φ := fun b ↦ by
    let P : Polynomial L := Polynomial.X ^ p - Polynomial.C b
    have hp_pos : 0 < p := (Fact.out : p.Prime).pos
    have hP_deg : P.degree ≠ 0 := by
      have hnat : P.natDegree = p := by
        dsimp only [P]
        rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow]
      intro h0
      have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
      omega
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root P hP_deg
    refine ⟨a, ?_⟩
    rw [hφ_apply]
    have hev : a ^ p - b = 0 := by simpa [P] using ha
    exact sub_eq_zero.mp hev
  let φEquiv : L ≃+* L := RingEquiv.ofBijective φ ⟨φ.injective, hφ_surj⟩
  have hφ_fix_iff : ∀ x : L, φ x = x ↔ x ∈ Set.range ι := fun x ↦ by
    rw [hφ_apply, ← Subfield.mem_bot_iff_pow_eq_self L p, ← ZMod.fieldRange_castHom_eq_bot p]
    have hcast : ∀ a : ZMod p, ZMod.castHom (dvd_refl p) L a = ι a := fun a ↦
      DFunLike.congr_fun (Subsingleton.elim (ZMod.castHom (dvd_refl p) L) ι) a
    simp only [RingHom.mem_fieldRange, Set.mem_range]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, (hcast a).symm.trans ha⟩, fun ⟨a, ha⟩ ↦ ⟨a, (hcast a).trans ha⟩⟩
  let Φ : MvPolynomial (Fin 2) L ≃+* MvPolynomial (Fin 2) L := mapEquiv (Fin 2) φEquiv
  have hΦ_eq : ∀ h : MvPolynomial (Fin 2) L, Φ h = MvPolynomial.map φ h := fun _ ↦ rfl
  have hΦ_descend : ∀ h : MvPolynomial (Fin 2) L, Φ h = h →
      ∃ h₀ : MvPolynomial (Fin 2) (ZMod p), MvPolynomial.map ι h₀ = h := fun h hfix ↦ by
    have hcoeff : ∀ s, ∃ c : ZMod p, ι c = h.coeff s := fun s ↦ by
      refine (hφ_fix_iff (h.coeff s)).mp ?_
      have hc := congrArg (fun P ↦ P.coeff s) hfix
      simpa only [hΦ_eq, coeff_map] using hc
    refine ⟨∑ s ∈ h.support, monomial s (hcoeff s).choose, ?_⟩
    rw [map_sum]
    conv_rhs => rw [h.as_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_monomial, (hcoeff s).choose_spec]
  let gL : MvPolynomial (Fin 2) L := MvPolynomial.map ι g
  have hgL_ne : gL ≠ 0 :=
    fun h0 ↦ hg_irr.ne_zero (map_injective ι ι.injective (h0.trans (map_zero _).symm))
  have hgL_fix : Φ gL = gL := by
    rw [hΦ_eq]
    dsimp only [gL]
    rw [map_map]
    have hcomp : φ.comp ι = ι := RingHom.ext fun a ↦ by
      change (ι a) ^ p = ι a
      rw [← map_pow, ZMod.pow_card]
    rw [hcomp]
  have hnot_irr : ¬ Irreducible gL :=
    mt (isAbsolutelyIrreducible_iff_of_isAlgClosed L).mpr hnot
  -- Factor `gL` into a finite set of irreducible factors over `L`.
  obtain ⟨G, hG_irr_dvd, -, hG_deg, hG_ev⟩ := exists_finset_irreducible_factors gL hgL_ne
  -- Each factor `h ∈ G` has at most `h.totalDegree^2` rational zeros over `ZMod p`.
  have hfac_bound : ∀ h ∈ G,
      Nat.card {x : Fin 2 → ZMod p // eval (ι ∘ x) h = 0} ≤ h.totalDegree ^ 2 := fun h hh ↦ by
    obtain ⟨hh_irr, hh_dvd⟩ := hG_irr_dvd h hh
    obtain ⟨s₀, hs₀⟩ := support_nonempty.mpr hh_irr.ne_zero
    have hs₀_ne : h.coeff s₀ ≠ 0 := mem_support_iff.mp hs₀
    let h' : MvPolynomial (Fin 2) L := C (h.coeff s₀)⁻¹ * h
    have hh'_assoc : Associated h h' :=
      ⟨((inv_ne_zero hs₀_ne).isUnit.map C).unit, by simp [h', mul_comm]⟩
    have hh'_irr : Irreducible h' := hh'_assoc.irreducible hh_irr
    have hh'_dvd : h' ∣ gL := hh'_assoc.symm.dvd.trans hh_dvd
    have hh'_deg : h'.totalDegree = h.totalDegree := by
      dsimp only [h']
      have hc_ne : (C (h.coeff s₀)⁻¹ : MvPolynomial (Fin 2) L) ≠ 0 := by simp [hs₀_ne]
      rw [totalDegree_mul_of_isDomain hc_ne hh_irr.ne_zero, totalDegree_C, zero_add]
    have hh'_coeff : h'.coeff s₀ = 1 := by
      dsimp only [h']; rw [coeff_C_mul, inv_mul_cancel₀ hs₀_ne]
    -- `h'` is not associated to `Φ h'` (otherwise `h'` and its cofactor descend to `ZMod p`).
    have hnot_assoc : ¬ Associated h' (Φ h') := by
      rintro ⟨u, hu⟩
      obtain ⟨c, hc0, huC⟩ := (isUnit_mvPoly_iff_exists_C (u : MvPolynomial (Fin 2) L)).mp u.isUnit
      have hc1 : c = 1 := by
        have hcs := congrArg (fun P ↦ P.coeff s₀) hu
        rw [huC, mul_comm, coeff_C_mul, hh'_coeff, mul_one, hΦ_eq, coeff_map, hh'_coeff,
          map_one] at hcs
        exact hcs
      have hfix_h' : Φ h' = h' := by
        rw [← hu, huC, hc1, map_one, mul_one]
      obtain ⟨q, hq⟩ := hh'_dvd
      have hfix_q : Φ q = q := by
        have h1 : h' * Φ q = h' * q := by
          calc h' * Φ q = Φ h' * Φ q := by rw [hfix_h']
            _ = Φ (h' * q) := (map_mul Φ h' q).symm
            _ = Φ gL := by rw [← hq]
            _ = gL := hgL_fix
            _ = h' * q := hq
        exact mul_left_cancel₀ hh'_irr.ne_zero h1
      obtain ⟨h₀, hh₀⟩ := hΦ_descend h' hfix_h'
      obtain ⟨q₀, hq₀⟩ := hΦ_descend q hfix_q
      have hg_fac : g = h₀ * q₀ := by
        apply map_injective ι ι.injective
        rw [map_mul, hh₀, hq₀, ← hq]
      rcases hg_irr.isUnit_or_isUnit hg_fac with hu_h₀ | hu_q₀
      · exact hh'_irr.not_isUnit (hh₀ ▸ hu_h₀.map (MvPolynomial.map ι))
      · have hu_q : IsUnit q := hq₀ ▸ hu_q₀.map (MvPolynomial.map ι)
        have hassoc_gL : Associated h' gL := ⟨hu_q.unit, by simp [hq]⟩
        exact hnot_irr (hassoc_gL.irreducible hh'_irr)
    have hΦh'_irr : Irreducible (Φ h') :=
      (MulEquiv.irreducible_iff Φ.toMulEquiv).mpr hh'_irr
    have hrel : _root_.IsRelPrime h' (Φ h') := by
      refine hh'_irr.dvd_or_isRelPrime.resolve_left fun hdvd ↦ hnot_assoc ?_
      exact associated_of_dvd_dvd hdvd (hh'_irr.dvd_symm hΦh'_irr hdvd)
    have hΦ_deg : (Φ h').totalDegree = h'.totalDegree :=
      totalDegree_map_ringEquiv φEquiv h'
    have hbez := IsRelPrime.natCard_commonAffineZeros_le L hrel
    rw [hΦ_deg, hh'_deg, ← sq] at hbez
    have hfin : Finite {y : Fin 2 → L // aeval y h' = 0 ∧ aeval y (Φ h') = 0} :=
      (IsRelPrime.finite_commonAffineZeros L hrel).to_subtype
    let incl : {x : Fin 2 → ZMod p // eval (ι ∘ x) h = 0} →
        {y : Fin 2 → L // aeval y h' = 0 ∧ aeval y (Φ h') = 0} := fun x ↦
      ⟨ι ∘ x.val, by
        have hx' : eval (ι ∘ x.val) h' = 0 := by
          dsimp only [h']; rw [map_mul, x.property, mul_zero]
        refine ⟨by simpa [aeval_eq_eval] using hx', ?_⟩
        rw [aeval_eq_eval, hΦ_eq, eval_map]
        have hcomp : φ ∘ (ι ∘ x.val) = ι ∘ x.val := funext fun i ↦ by
          change (ι (x.val i)) ^ p = ι (x.val i)
          rw [← map_pow, ZMod.pow_card]
        rw [← hcomp]
        have hhom : eval₂ φ (φ ∘ (ι ∘ x.val)) h' = φ (eval (ι ∘ x.val) h') := by
          rw [← eval₂_id]
          have h := (h'.hom_eval₂ (RingHom.id L) φ (ι ∘ x.val)).symm
          rw [RingHom.comp_id] at h
          exact h
        rw [hhom, hx', map_zero]⟩
    have hincl : Function.Injective incl := fun x₁ x₂ heq ↦ Subtype.ext <| funext fun i ↦
      ι.injective (congrFun (congrArg Subtype.val heq) i)
    exact (Nat.card_le_card_of_injective incl hincl).trans hbez
  -- Union bound over all factors in `G`.
  have hsum_deg : ∑ h ∈ G, h.totalDegree ≤ g.totalDegree := by
    have hgL_deg : gL.totalDegree = g.totalDegree := by
      dsimp only [gL, ι]; exact totalDegree_map_algebraMap g
    exact hG_deg.trans hgL_deg.le
  have hsum_sq : ∑ h ∈ G, h.totalDegree ^ 2 ≤ (∑ h ∈ G, h.totalDegree) ^ 2 := by
    have hgen : ∀ s : Finset (MvPolynomial (Fin 2) L),
        ∑ h ∈ s, h.totalDegree ^ 2 ≤ (∑ h ∈ s, h.totalDegree) ^ 2 := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s has ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        nlinarith [Nat.zero_le (a.totalDegree * ∑ h ∈ s, h.totalDegree)]
    exact hgen G
  have hcover : affineHypersurfaceZeroFinset (ZMod p) g ⊆
      G.biUnion fun h ↦ Finset.univ.filter fun x : Fin 2 → ZMod p ↦ eval (ι ∘ x) h = 0 := by
    intro x hx
    rw [mem_affineHypersurfaceZeroFinset_iff] at hx
    have hgL_x : eval (ι ∘ x) gL = 0 := by
      dsimp only [gL]
      rw [eval_map]
      have hhom : eval₂ ι (ι ∘ x) g = ι (eval x g) := by
        rw [← eval₂_id]
        have h := (g.hom_eval₂ (RingHom.id (ZMod p)) ι x).symm
        rw [RingHom.comp_id] at h
        exact h
      rw [hhom, hx, map_zero]
    obtain ⟨h, hh, hhx⟩ := (hG_ev (ι ∘ x)).mp hgL_x
    exact Finset.mem_biUnion.mpr ⟨h, hh, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhx⟩⟩
  rw [affineHypersurfaceCard_eq_card_zeroFinset]
  calc (affineHypersurfaceZeroFinset (ZMod p) g).card
      ≤ (G.biUnion fun h ↦
          Finset.univ.filter fun x : Fin 2 → ZMod p ↦ eval (ι ∘ x) h = 0).card :=
        Finset.card_le_card hcover
    _ ≤ ∑ h ∈ G,
          (Finset.univ.filter fun x : Fin 2 → ZMod p ↦ eval (ι ∘ x) h = 0).card :=
        Finset.card_biUnion_le
    _ = ∑ h ∈ G, Nat.card {x : Fin 2 → ZMod p // eval (ι ∘ x) h = 0} :=
        Finset.sum_congr rfl fun h _ ↦ by
          rw [← Fintype.card_subtype, Fintype.card_eq_nat_card]
    _ ≤ ∑ h ∈ G, h.totalDegree ^ 2 :=
        Finset.sum_le_sum fun h hh ↦ hfac_bound h hh
    _ ≤ (∑ h ∈ G, h.totalDegree) ^ 2 := hsum_sq
    _ ≤ g.totalDegree ^ 2 := Nat.pow_le_pow_left hsum_deg 2

end NonGeometricallyIrreducible

/-! ### 3. General Bombieri--Chalk--Smith bound via factorization and inclusion--exclusion -/

section GeneralBound

/-- Pairwise inclusion--exclusion norm bound for sums over a finite union of finsets. -/
private lemma two_mul_norm_sum_biUnion_sub_le {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (G : Finset ι) (V : ι → Finset α) (w : α → ℂ) (hw : ∀ x, ‖w x‖ = 1) :
    2 * ‖∑ x ∈ G.biUnion V, w x - ∑ g ∈ G, ∑ x ∈ V g, w x‖ ≤
      (∑ g₁ ∈ G, ∑ g₂ ∈ G.erase g₁, (V g₁ ∩ V g₂).card : ℕ) := by
  let mult : α → ℕ := fun x ↦ (G.filter fun g ↦ x ∈ V g).card
  have hsum_G : ∑ g ∈ G, ∑ x ∈ V g, w x =
      ∑ x ∈ G.biUnion V, (mult x : ℂ) * w x := by
    have h1 : ∀ g ∈ G, ∑ x ∈ V g, w x =
        ∑ x ∈ G.biUnion V, if x ∈ V g then w x else 0 := fun g hg ↦ by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (Finset.subset_biUnion_of_mem V hg)]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hdiff : ∑ x ∈ G.biUnion V, w x - ∑ g ∈ G, ∑ x ∈ V g, w x =
      ∑ x ∈ G.biUnion V, (1 - (mult x : ℂ)) * w x := by
    rw [hsum_G, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  have hnorm_le : ‖∑ x ∈ G.biUnion V, w x - ∑ g ∈ G, ∑ x ∈ V g, w x‖ ≤
      ((∑ x ∈ G.biUnion V, (mult x - 1) : ℕ) : ℝ) := by
    rw [hdiff]
    refine (norm_sum_le _ _).trans ?_
    rw [Nat.cast_sum]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    obtain ⟨g, hg, hxg⟩ := Finset.mem_biUnion.mp hx
    have hpos : 1 ≤ mult x := Finset.card_pos.mpr ⟨g, Finset.mem_filter.mpr ⟨hg, hxg⟩⟩
    rw [norm_mul, hw x, mul_one]
    have hsub : (1 : ℂ) - (mult x : ℂ) = -(((mult x - 1 : ℕ) : ℂ)) := by
      have h1 : ((mult x : ℕ) : ℂ) = ((mult x - 1 : ℕ) : ℂ) + 1 := by
        exact_mod_cast (Nat.sub_add_cancel hpos).symm
      rw [h1]; ring
    rw [hsub, norm_neg, Complex.norm_natCast]
  have hpairs : ∑ g₁ ∈ G, ∑ g₂ ∈ G.erase g₁, (V g₁ ∩ V g₂).card =
      ∑ x ∈ G.biUnion V, mult x * (mult x - 1) := by
    have h1 : ∀ g₁ ∈ G, ∀ g₂ ∈ G.erase g₁,
        (V g₁ ∩ V g₂).card = ∑ x ∈ G.biUnion V, if x ∈ V g₁ ∧ x ∈ V g₂ then 1 else 0 :=
      fun g₁ hg₁ g₂ hg₂ ↦ by
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1; ext x
        simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_biUnion]
        exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨⟨g₁, hg₁, h₁⟩, h₁, h₂⟩, fun ⟨_, h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩
    calc ∑ g₁ ∈ G, ∑ g₂ ∈ G.erase g₁, (V g₁ ∩ V g₂).card
        = ∑ g₁ ∈ G, ∑ g₂ ∈ G.erase g₁,
            ∑ x ∈ G.biUnion V, if x ∈ V g₁ ∧ x ∈ V g₂ then 1 else 0 :=
          Finset.sum_congr rfl fun g₁ hg₁ ↦
            Finset.sum_congr rfl fun g₂ hg₂ ↦ h1 g₁ hg₁ g₂ hg₂
      _ = ∑ g₁ ∈ G, ∑ x ∈ G.biUnion V,
            ∑ g₂ ∈ G.erase g₁, if x ∈ V g₁ ∧ x ∈ V g₂ then 1 else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ x ∈ G.biUnion V, ∑ g₁ ∈ G,
            ∑ g₂ ∈ G.erase g₁, if x ∈ V g₁ ∧ x ∈ V g₂ then 1 else 0 := Finset.sum_comm
      _ = ∑ x ∈ G.biUnion V, mult x * (mult x - 1) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          let Sx := G.filter fun g ↦ x ∈ V g
          have hinner : ∀ g₁ ∈ G,
              (∑ g₂ ∈ G.erase g₁, if x ∈ V g₁ ∧ x ∈ V g₂ then 1 else 0) =
                if g₁ ∈ Sx then mult x - 1 else 0 := fun g₁ hg₁ ↦ by
            by_cases hx1 : x ∈ V g₁
            · have hg1S : g₁ ∈ Sx := Finset.mem_filter.mpr ⟨hg₁, hx1⟩
              simp only [hg1S, ↓reduceIte, hx1, true_and, Finset.sum_boole, Nat.cast_id]
              have heq : (G.erase g₁).filter (fun g₂ ↦ x ∈ V g₂) = Sx.erase g₁ := by
                ext g₂; simp [Sx, Finset.mem_erase, and_assoc]
              rw [heq, Finset.card_erase_of_mem hg1S]
            · have hg1S : g₁ ∉ Sx := fun h ↦ hx1 (Finset.mem_filter.mp h).2
              simp [hg1S, hx1]
          rw [Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero,
            Finset.sum_const, smul_eq_mul]
          have hfilt : G.filter (· ∈ Sx) = Sx := by
            ext g; simp [Sx]
          rw [hfilt]
  have h2le : 2 * ∑ x ∈ G.biUnion V, (mult x - 1) ≤
      ∑ x ∈ G.biUnion V, mult x * (mult x - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rcases mult x with _ | _ | k <;> simp
  have hreal : 2 * ((∑ x ∈ G.biUnion V, (mult x - 1) : ℕ) : ℝ) ≤
      ((∑ g₁ ∈ G, ∑ g₂ ∈ G.erase g₁, (V g₁ ∩ V g₂).card : ℕ) : ℝ) := by
    rw [hpairs]
    exact_mod_cast h2le
  linarith

/-- **Bombieri--Chalk--Smith Plane Curve Exponential Sum Bound**: for every prime `p`, every
`f ∈ (ZMod p)[X₀, X₁]` with `1 ≤ f.totalDegree`, and every `(b₁, b₂) ≠ (0, 0)` such that no linear
polynomial `b₁ X₀ + b₂ X₁ + c` (`c ∈ AlgebraicClosure (ZMod p)`) divides `f` over
`AlgebraicClosure (ZMod p)`,
`‖∑_{x ∈ V_{ZMod p}(f)} ψ_p(b₁ x₀ + b₂ x₁)‖ ≤ 2 * f.totalDegree^2 * √p`. -/
public theorem norm_sum_stdAddChar_affineHypersurface_le {p : ℕ} [Fact p.Prime]
    {f : MvPolynomial (Fin 2) (ZMod p)} (hf : 1 ≤ f.totalDegree)
    {b₁ b₂ : ZMod p} (hb : (b₁, b₂) ≠ (0, 0))
    (hndvd : ∀ c : AlgebraicClosure (ZMod p),
      ¬ (C (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b₁) * X 0 +
          C (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) b₂) * X 1 + C c ∣
        MvPolynomial.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) f)) :
    ‖∑ x ∈ affineHypersurfaceZeroFinset (ZMod p) f,
        (ZMod.stdAddChar (b₁ * x 0 + b₂ * x 1) : ℂ)‖ ≤
      2 * (f.totalDegree : ℝ) ^ 2 * Real.sqrt p := by
  classical
  have hf_ne : f ≠ 0 := fun h0 ↦ by rw [h0, totalDegree_zero] at hf; omega
  -- Small-prime regime `p ≤ 4 * d^2`: Schwartz--Zippel suffices directly.
  by_cases hp_small : p ≤ 4 * f.totalDegree ^ 2
  · exact norm_sum_stdAddChar_le_of_le_four_mul_sq hf_ne b₁ b₂ hp_small
  push Not at hp_small
  -- Linear coordinate change reduces `(b₁, b₂)` to `(1, 0)`.
  obtain ⟨f', hf'_deg, hndvd', hsum_eq⟩ := exists_linearSubst_phase_one_zero f hb hndvd
  rw [hsum_eq, ← hf'_deg]
  have hf'_pos : 1 ≤ f'.totalDegree := hf'_deg ▸ hf
  have hf'_ne : f' ≠ 0 := fun h0 ↦ by rw [h0, totalDegree_zero] at hf'_pos; omega
  have hp_big : 4 * f'.totalDegree ^ 2 < p := hf'_deg ▸ hp_small
  -- Factor `f'` into pairwise relatively prime irreducible factors in `(ZMod p)[X₀, X₁]`.
  obtain ⟨G, hG_irr_dvd, hG_rel, hsum_deg, hG_ev⟩ := exists_finset_irreducible_factors f' hf'_ne
  -- `V(f') = ⋃_{g ∈ G} V(g)`.
  have hV_eq : affineHypersurfaceZeroFinset (ZMod p) f' =
      G.biUnion (fun g ↦ affineHypersurfaceZeroFinset (ZMod p) g) := by
    ext x
    simp only [mem_affineHypersurfaceZeroFinset_iff, Finset.mem_biUnion]
    exact hG_ev x
  -- Bound each irreducible component `g ∈ G` by `(3 / 2) * g.totalDegree^2 * √p`.
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt p := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt p := Real.sqrt_le_sqrt (by linarith)
  have hcomp : ∀ g ∈ G,
      ‖∑ x ∈ affineHypersurfaceZeroFinset (ZMod p) g, (ZMod.stdAddChar (x 0) : ℂ)‖ ≤
        (3 / 2 : ℝ) * (g.totalDegree : ℝ) ^ 2 * Real.sqrt p := fun g hg ↦ by
    obtain ⟨hgirr, hgdvd⟩ := hG_irr_dvd g hg
    have hg_pos : 1 ≤ g.totalDegree := by
      by_contra hlt
      have hg0 : g.totalDegree = 0 := by omega
      have hgC : g = C (g.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hg0
      have hc0 : g.coeff 0 ≠ 0 := fun hc ↦ hgirr.ne_zero (by rw [hgC, hc, map_zero])
      exact hgirr.not_isUnit (hgC ▸ hc0.isUnit.map C)
    rcases eq_or_lt_of_le hg_pos with hg1 | hg2
    · have hndvd_g : ∀ c : AlgebraicClosure (ZMod p),
          ¬ (X 0 + C c ∣ MvPolynomial.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) g) :=
        fun c hc ↦ hndvd' c (hc.trans (map_dvd (MvPolynomial.map _) hgdvd))
      rw [sum_stdAddChar_zero_of_totalDegree_eq_one hg1.symm hndvd_g, norm_zero]
      positivity
    · by_cases habs : g.IsAbsolutelyIrreducible
      · have hg_le : g.totalDegree ≤ f'.totalDegree :=
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hg).trans hsum_deg
        have hpg : 4 * g.totalDegree ^ 2 < p :=
          lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hg_le 2)) hp_big
        exact norm_sum_stdAddChar_le_of_isAbsolutelyIrreducible habs hg2 hpg
      · have hcard := affineHypersurfaceCard_le_sq_of_not_isAbsolutelyIrreducible hgirr habs
        rw [affineHypersurfaceCard_eq_card_zeroFinset] at hcard
        have h1 : ‖∑ x ∈ affineHypersurfaceZeroFinset (ZMod p) g, (ZMod.stdAddChar (x 0) : ℂ)‖ ≤
            ((affineHypersurfaceZeroFinset (ZMod p) g).card : ℝ) := by
          calc ‖∑ x ∈ affineHypersurfaceZeroFinset (ZMod p) g, (ZMod.stdAddChar (x 0) : ℂ)‖
              ≤ ∑ x ∈ affineHypersurfaceZeroFinset (ZMod p) g,
                  ‖(ZMod.stdAddChar (x 0) : ℂ)‖ := norm_sum_le _ _
            _ = ∑ _x ∈ affineHypersurfaceZeroFinset (ZMod p) g, (1 : ℝ) :=
                  Finset.sum_congr rfl fun _ _ ↦ Circle.norm_coe _
            _ = ((affineHypersurfaceZeroFinset (ZMod p) g).card : ℝ) := by simp
        have h2 : ((affineHypersurfaceZeroFinset (ZMod p) g).card : ℝ) ≤
            (g.totalDegree : ℝ) ^ 2 := by exact_mod_cast hcard
        nlinarith [sq_nonneg (g.totalDegree : ℝ)]
  -- Bound pairwise intersections of distinct irreducible factors by Bézout.
  have hinter : ∀ g₁ ∈ G, ∀ g₂ ∈ G.erase g₁,
      (affineHypersurfaceZeroFinset (ZMod p) g₁ ∩ affineHypersurfaceZeroFinset (ZMod p) g₂).card ≤
        g₁.totalDegree * g₂.totalDegree := fun g₁ hg₁ g₂ hg₂ ↦ by
    obtain ⟨hne, hg₂'⟩ := Finset.mem_erase.mp hg₂
    have hrel : _root_.IsRelPrime g₁ g₂ := hG_rel g₁ hg₁ g₂ hg₂' hne.symm
    have hbez := IsRelPrime.natCard_commonAffineZeros_le (ZMod p) hrel
    have hcard_eq : (affineHypersurfaceZeroFinset (ZMod p) g₁ ∩
          affineHypersurfaceZeroFinset (ZMod p) g₂).card =
        Nat.card {x : Fin 2 → ZMod p // aeval x g₁ = 0 ∧ aeval x g₂ = 0} := by
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      refine Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
      simp [aeval_eq_eval]
    rw [hcard_eq]; exact hbez
  -- Apply inclusion--exclusion and aggregate across components.
  have hincl := two_mul_norm_sum_biUnion_sub_le G (fun g ↦ affineHypersurfaceZeroFinset (ZMod p) g)
    (fun x ↦ (ZMod.stdAddChar (x 0) : ℂ)) (fun _ ↦ Circle.norm_coe _)
  have hinter_sum : (∑ g₁ ∈ G, ∑ g₂ ∈ G.erase g₁,
        (affineHypersurfaceZeroFinset (ZMod p) g₁ ∩
          affineHypersurfaceZeroFinset (ZMod p) g₂).card : ℕ) ≤
      ∑ g₁ ∈ G, ∑ g₂ ∈ G.erase g₁, g₁.totalDegree * g₂.totalDegree :=
    Finset.sum_le_sum fun g₁ hg₁ ↦ Finset.sum_le_sum fun g₂ hg₂ ↦ hinter g₁ hg₁ g₂ hg₂
  have hsq_expand : (∑ g ∈ G, (g.totalDegree : ℝ)) ^ 2 =
      ∑ g ∈ G, (g.totalDegree : ℝ) ^ 2 +
      ∑ g₁ ∈ G, ∑ g₂ ∈ G.erase g₁, (g₁.totalDegree : ℝ) * (g₂.totalDegree : ℝ) := by
    rw [sq, Finset.sum_mul]
    have h1 : ∀ g₁ ∈ G, (g₁.totalDegree : ℝ) * ∑ g₂ ∈ G, (g₂.totalDegree : ℝ) =
        (g₁.totalDegree : ℝ) ^ 2 +
        ∑ g₂ ∈ G.erase g₁, (g₁.totalDegree : ℝ) * (g₂.totalDegree : ℝ) := fun g₁ hg₁ ↦ by
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ hg₁, sq]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
  have htri : ‖∑ x ∈ G.biUnion (fun g ↦ affineHypersurfaceZeroFinset (ZMod p) g),
        (ZMod.stdAddChar (x 0) : ℂ)‖ ≤
      ‖∑ g ∈ G, ∑ x ∈ affineHypersurfaceZeroFinset (ZMod p) g, (ZMod.stdAddChar (x 0) : ℂ)‖ +
      ‖∑ x ∈ G.biUnion (fun g ↦ affineHypersurfaceZeroFinset (ZMod p) g),
          (ZMod.stdAddChar (x 0) : ℂ) -
        ∑ g ∈ G, ∑ x ∈ affineHypersurfaceZeroFinset (ZMod p) g, (ZMod.stdAddChar (x 0) : ℂ)‖ := by
    simpa [add_sub_cancel] using norm_add_le
      (∑ g ∈ G, ∑ x ∈ affineHypersurfaceZeroFinset (ZMod p) g, (ZMod.stdAddChar (x 0) : ℂ))
      (∑ x ∈ G.biUnion (fun g ↦ affineHypersurfaceZeroFinset (ZMod p) g),
          (ZMod.stdAddChar (x 0) : ℂ) -
        ∑ g ∈ G, ∑ x ∈ affineHypersurfaceZeroFinset (ZMod p) g, (ZMod.stdAddChar (x 0) : ℂ))
  have hsum_comp : ‖∑ g ∈ G, ∑ x ∈ affineHypersurfaceZeroFinset (ZMod p) g,
        (ZMod.stdAddChar (x 0) : ℂ)‖ ≤
      (3 / 2 : ℝ) * (∑ g ∈ G, (g.totalDegree : ℝ) ^ 2) * Real.sqrt p := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun g hg ↦ by
      simpa only [mul_assoc] using hcomp g hg
  have hinter_real :
      ‖∑ x ∈ G.biUnion (fun g ↦ affineHypersurfaceZeroFinset (ZMod p) g),
          (ZMod.stdAddChar (x 0) : ℂ) -
        ∑ g ∈ G, ∑ x ∈ affineHypersurfaceZeroFinset (ZMod p) g, (ZMod.stdAddChar (x 0) : ℂ)‖ ≤
      (3 / 2 : ℝ) * (∑ g₁ ∈ G, ∑ g₂ ∈ G.erase g₁,
        (g₁.totalDegree : ℝ) * (g₂.totalDegree : ℝ)) * Real.sqrt p := by
    have hcast : ((∑ g₁ ∈ G, ∑ g₂ ∈ G.erase g₁,
          (affineHypersurfaceZeroFinset (ZMod p) g₁ ∩
            affineHypersurfaceZeroFinset (ZMod p) g₂).card : ℕ) : ℝ) ≤
        ∑ g₁ ∈ G, ∑ g₂ ∈ G.erase g₁, (g₁.totalDegree : ℝ) * (g₂.totalDegree : ℝ) := by
      have h := Nat.cast_le (α := ℝ).mpr hinter_sum
      simpa [Nat.cast_sum, Nat.cast_mul] using h
    have hnn : 0 ≤ ∑ g₁ ∈ G, ∑ g₂ ∈ G.erase g₁, (g₁.totalDegree : ℝ) * (g₂.totalDegree : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    nlinarith
  have hdeg_real : (∑ g ∈ G, (g.totalDegree : ℝ)) ^ 2 ≤ (f'.totalDegree : ℝ) ^ 2 := by
    have h : ∑ g ∈ G, (g.totalDegree : ℝ) ≤ (f'.totalDegree : ℝ) := by
      simpa [Nat.cast_sum] using Nat.cast_le (α := ℝ).mpr hsum_deg
    have hnn : 0 ≤ ∑ g ∈ G, (g.totalDegree : ℝ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    nlinarith
  rw [hV_eq]
  have hcomb : ‖∑ x ∈ G.biUnion (fun g ↦ affineHypersurfaceZeroFinset (ZMod p) g),
        (ZMod.stdAddChar (x 0) : ℂ)‖ ≤
      (3 / 2 : ℝ) * (∑ g ∈ G, (g.totalDegree : ℝ)) ^ 2 * Real.sqrt p := by
    rw [hsq_expand]
    linarith [htri, hsum_comp, hinter_real]
  nlinarith [Real.sqrt_nonneg p]

end GeneralBound

end MvPolynomial
