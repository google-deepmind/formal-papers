module

public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.EntireFactor
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Riesz Multiplicity and Intertwining Eigenvectors for Nuclear Operators

This module proves the exact algebraic-multiplicity theorem for `p`-adic nuclear operators on
`WeightedC0 p I w` (without compactness of `ℂ_[p]`), together with the intertwining eigenvector
theorem needed for the global Dwork annulus Frobenius.
-/

@[expose] public section

open Filter Topology

namespace Dwork

variable {p : ℕ} [Fact p.Prime]

section FiniteRankProjection

/-- Any `d` linearly independent functions `I → K` over a field `K` admit `d` evaluation
coordinates whose `d × d` evaluation matrix is invertible. -/
lemma exists_eval_det_ne_zero {K : Type*} [Field K] {I : Type*} :
    ∀ (d : ℕ) (v : Fin d → I → K), LinearIndependent K v →
      ∃ idx : Fin d → I, (Matrix.of fun r c : Fin d => v c (idx r)).det ≠ 0
  | 0, _, _ => ⟨Fin.elim0, by simp⟩
  | d + 1, v, hv => by
    have hv' : LinearIndependent K (fun c : Fin d => v c.castSucc) :=
      hv.comp Fin.castSucc (Fin.castSucc_injective d)
    obtain ⟨idx', hdet'⟩ := exists_eval_det_ne_zero d (fun c => v c.castSucc) hv'
    let M' : Matrix (Fin d) (Fin d) K := Matrix.of fun r c => v c.castSucc (idx' r)
    have hunit : IsUnit M'.det := isUnit_iff_ne_zero.mpr hdet'
    let α : Fin d → K := M'⁻¹.mulVec (fun r => v (Fin.last d) (idx' r))
    have hM'α : M'.mulVec α = fun r => v (Fin.last d) (idx' r) := by
      simp only [α, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M' hunit, Matrix.one_mulVec]
    let w : I → K := v (Fin.last d) - ∑ c : Fin d, α c • v c.castSucc
    have hw_ne : w ≠ 0 := by
      intro hw0
      have hlin : v (Fin.last d) = ∑ c : Fin d, α c • v c.castSucc := sub_eq_zero.mp hw0
      let g : Fin (d + 1) → K := Fin.snoc (fun c => -α c) 1
      have hcomb : ∑ i ∈ (Finset.univ : Finset (Fin (d + 1))), g i • v i = 0 := by
        rw [Fin.sum_univ_castSucc]
        simp only [g, Fin.snoc_castSucc, Fin.snoc_last, one_smul, neg_smul,
          Finset.sum_neg_distrib, hlin, neg_add_cancel]
      have hlast : g (Fin.last d) = 0 :=
        linearIndependent_iff'.mp hv Finset.univ g hcomb (Fin.last d) (Finset.mem_univ _)
      simp only [g, Fin.snoc_last] at hlast
      exact one_ne_zero hlast
    have hex : ∃ i₀ : I, w i₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hw_ne (funext h)
    obtain ⟨i₀, hi₀⟩ := hex
    let idx : Fin (d + 1) → I := Fin.snoc idx' i₀
    refine ⟨idx, ?_⟩
    let M : Matrix (Fin (d + 1)) (Fin (d + 1)) K := Matrix.of fun r c => v c (idx r)
    let U : Matrix (Fin (d + 1)) (Fin (d + 1)) K :=
      Matrix.of fun r c =>
        if r = c then 1
        else if c = Fin.last d then
          Fin.lastCases 0 (fun r' => -α r') r
        else 0
    have hU_upper : U.BlockTriangular id := by
      intro r c hrc
      change r > c at hrc
      have hne : r ≠ c := ne_of_gt hrc
      have hc_ne : c ≠ Fin.last d := by
        intro hc
        rw [hc] at hrc
        exact not_lt_of_ge (Fin.le_last r) hrc
      simp [U, hne, hc_ne]
    have hU_det : U.det = 1 := by
      rw [Matrix.det_of_isUpperTriangular hU_upper]
      exact Finset.prod_eq_one fun r _ => by simp [U]
    let MU : Matrix (Fin (d + 1)) (Fin (d + 1)) K := M * U
    have hMU_cast : ∀ (r c : Fin d), MU r.castSucc c.castSucc = M' r c := by
      intro r c
      change (M * U) r.castSucc c.castSucc = M' r c
      rw [Matrix.mul_apply, Finset.sum_eq_single c.castSucc]
      · simp [M, U, M', idx]
      · intro k _ hkc
        have hc_ne : c.castSucc ≠ Fin.last d := Fin.castSucc_ne_last c
        simp [U, hkc, hc_ne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hMU_last_cast : ∀ r : Fin d, MU r.castSucc (Fin.last d) = 0 := by
      intro r
      change (M * U) r.castSucc (Fin.last d) = 0
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      have hsum : (∑ k : Fin d, M r.castSucc k.castSucc * U k.castSucc (Fin.last d)) =
          -(M'.mulVec α r) := by
        rw [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hne : k.castSucc ≠ Fin.last d := Fin.castSucc_ne_last k
        simp only [M, M', U, Matrix.of_apply, idx, Fin.snoc_castSucc, hne, ↓reduceIte,
          Fin.lastCases_castSucc]
        ring
      have hlast : M r.castSucc (Fin.last d) * U (Fin.last d) (Fin.last d) =
          v (Fin.last d) (idx' r) := by
        simp [M, U, idx]
      rw [hsum, hlast, hM'α]
      ring
    have hMU_last_last : MU (Fin.last d) (Fin.last d) = w i₀ := by
      change (M * U) (Fin.last d) (Fin.last d) = w i₀
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      have hsum : (∑ k : Fin d, M (Fin.last d) k.castSucc * U k.castSucc (Fin.last d)) =
          -∑ k : Fin d, α k * v k.castSucc i₀ := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hne : k.castSucc ≠ Fin.last d := Fin.castSucc_ne_last k
        simp only [M, U, Matrix.of_apply, idx, Fin.snoc_last, hne, ↓reduceIte,
          Fin.lastCases_castSucc]
        ring
      have hlast : M (Fin.last d) (Fin.last d) * U (Fin.last d) (Fin.last d) =
          v (Fin.last d) i₀ := by
        simp [M, U, idx]
      rw [hsum, hlast]
      simp only [w, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hMU_det : MU.det = M'.det * w i₀ := by
      rw [Matrix.det_succ_column MU (Fin.last d)]
      rw [Finset.sum_eq_single (Fin.last d)]
      · simp only [Fin.val_last, hMU_last_last]
        have hsign : (-1 : K) ^ (d + d) = 1 := by
          rw [← two_mul, pow_mul, neg_one_sq, one_pow]
        have hsub : MU.submatrix (Fin.last d).succAbove (Fin.last d).succAbove = M' := by
          ext r c
          simp only [Matrix.submatrix_apply, Fin.succAbove_last]
          exact hMU_cast r c
        rw [hsign, hsub]
        ring
      · intro r _ hr
        obtain ⟨r', rfl⟩ := Fin.exists_castSucc_eq.mpr hr
        rw [hMU_last_cast r', mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hdet_eq : M.det = MU.det := by
      simp only [MU, Matrix.det_mul, hU_det, mul_one]
    rw [hdet_eq, hMU_det]
    exact mul_ne_zero hdet' hi₀

/-- Construction of a nuclear continuous linear projection `P = ι ∘ π` onto any
finite-dimensional subspace `E ⊆ WeightedC0 p I w`, with `π ∘ ι = id`. -/
theorem exists_nuclear_proj {I : Type*} {w : I → PosReal}
    (E : Submodule ℂ_[p] (WeightedC0 p I w)) [FiniteDimensional ℂ_[p] E] :
    ∃ (P : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w)
      (ι : WeightedC0 p (Fin (Module.finrank ℂ_[p] E)) (fun _ => PosReal.one) →L[ℂ_[p]]
        WeightedC0 p I w)
      (π : WeightedC0 p I w →L[ℂ_[p]]
        WeightedC0 p (Fin (Module.finrank ℂ_[p] E)) (fun _ => PosReal.one)),
      IsNuclear P ∧ P.comp P = P ∧ ι.comp π = P ∧
        π.comp ι = ContinuousLinearMap.id ℂ_[p]
          (WeightedC0 p (Fin (Module.finrank ℂ_[p] E)) (fun _ => PosReal.one)) ∧
        (∀ x, P x ∈ E) ∧ (∀ x ∈ E, P x = x) := by
  let d := Module.finrank ℂ_[p] E
  let b : Module.Basis (Fin d) ℂ_[p] E := Module.finBasis ℂ_[p] E
  have hv_lin :
      LinearIndependent ℂ_[p] (fun c : Fin d => fun i : I => (b c : WeightedC0 p I w) i) := by
    rw [linearIndependent_iff']
    intro s g hg c hc
    have hvec : ∑ k ∈ s, g k • b k = 0 := by
      apply Subtype.ext
      ext i
      have h1 := congrFun hg i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
      rw [Submodule.coe_sum, ZeroMemClass.coe_zero, WeightedC0.zero_apply]
      have hsum := map_sum (WeightedC0.coordCLM (w := w) i)
        (fun k => ((g k • b k : E) : WeightedC0 p I w)) s
      simpa only [WeightedC0.coordCLM_apply, SetLike.val_smul, WeightedC0.smul_apply] using
        hsum.trans h1
    exact linearIndependent_iff'.mp b.linearIndependent s g hvec c hc
  obtain ⟨idx, hdet⟩ := exists_eval_det_ne_zero d _ hv_lin
  let M : Matrix (Fin d) (Fin d) ℂ_[p] := Matrix.of fun r c => (b c : WeightedC0 p I w) (idx r)
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  let Cι : ℝ := ∑ c : Fin d, ‖(b c : WeightedC0 p I w)‖
  let ι : WeightedC0 p (Fin d) (fun _ => PosReal.one) →L[ℂ_[p]] WeightedC0 p I w :=
    WeightedC0.mkCLM (fun c => (b c : WeightedC0 p I w)) Cι
      (Finset.sum_nonneg fun c _ => norm_nonneg _)
      (fun c => by
        change ‖(b c : WeightedC0 p I w)‖ ≤ Cι * 1; rw [mul_one]
        exact Finset.single_le_sum (f := fun k => ‖(b k : WeightedC0 p I w)‖)
          (fun k _ => norm_nonneg _) (Finset.mem_univ c))
  have hι_apply : ∀ a : WeightedC0 p (Fin d) (fun _ => PosReal.one),
      ι a = ∑ c : Fin d, a c • (b c : WeightedC0 p I w) := by
    intro a
    change (∑' c : Fin d, a c • (b c : WeightedC0 p I w)) = _
    exact tsum_fintype _
  let Cπ : ℝ := ∑ c : Fin d, ∑ r : Fin d, ‖M⁻¹ c r‖ * (w (idx r)).val⁻¹
  have hCπ_nn : 0 ≤ Cπ :=
    Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun r _ =>
      mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (w (idx r)).property.le)
  let πLin : WeightedC0 p I w →ₗ[ℂ_[p]] WeightedC0 p (Fin d) (fun _ => PosReal.one) :=
    { toFun := fun x =>
        ⟨fun c => ∑ r : Fin d, M⁻¹ c r * x (idx r), by
          rw [Filter.cofinite_eq_bot_iff.mpr inferInstance]
          exact tendsto_bot⟩
      map_add' := fun x y => by
        ext c
        change (∑ r : Fin d, M⁻¹ c r * (x (idx r) + y (idx r))) =
          (∑ r : Fin d, M⁻¹ c r * x (idx r)) + ∑ r : Fin d, M⁻¹ c r * y (idx r)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => by ring
      map_smul' := fun a x => by
        ext c
        change (∑ r : Fin d, M⁻¹ c r * (a * x (idx r))) =
          a * ∑ r : Fin d, M⁻¹ c r * x (idx r)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring }
  let π : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p (Fin d) (fun _ => PosReal.one) :=
    πLin.mkContinuous Cπ fun x => by
      refine (WeightedC0.norm_le_iff (mul_nonneg hCπ_nn (norm_nonneg x))).mpr fun c => ?_
      change ‖∑ r : Fin d, M⁻¹ c r * x (idx r)‖ * 1 ≤ Cπ * ‖x‖; rw [mul_one]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
        (mul_nonneg hCπ_nn (norm_nonneg x)) fun r _ => ?_
      rw [norm_mul]
      have hx : ‖x (idx r)‖ ≤ (w (idx r)).val⁻¹ * ‖x‖ := by
        rw [inv_mul_eq_div, le_div_iff₀ (w (idx r)).property]
        exact WeightedC0.term_le_norm x (idx r)
      have hterm : ‖M⁻¹ c r‖ * (w (idx r)).val⁻¹ ≤ Cπ :=
        le_trans
          (Finset.single_le_sum (fun k _ => mul_nonneg (norm_nonneg _)
            (inv_nonneg.mpr (w (idx k)).property.le)) (Finset.mem_univ r))
          (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun j _ =>
            mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (w (idx j)).property.le))
                (Finset.mem_univ c))
      calc
        ‖M⁻¹ c r‖ * ‖x (idx r)‖ ≤ ‖M⁻¹ c r‖ * ((w (idx r)).val⁻¹ * ‖x‖) :=
          mul_le_mul_of_nonneg_left hx (norm_nonneg _)
        _ = (‖M⁻¹ c r‖ * (w (idx r)).val⁻¹) * ‖x‖ := by ring
        _ ≤ Cπ * ‖x‖ := mul_le_mul_of_nonneg_right hterm (norm_nonneg x)
  have hπι : π.comp ι = ContinuousLinearMap.id ℂ_[p]
      (WeightedC0 p (Fin d) (fun _ => PosReal.one)) := by
    ext a c
    change (∑ r : Fin d, M⁻¹ c r * (ι a) (idx r)) = a c
    rw [hι_apply]
    have hcoord : ∀ r : Fin d, (∑ k : Fin d, a k • (b k : WeightedC0 p I w)) (idx r) =
        ∑ k : Fin d, a k * M r k := fun r => by
      have h := map_sum (WeightedC0.coordCLM (w := w) (idx r))
        (fun k : Fin d => a k • (b k : WeightedC0 p I w)) Finset.univ
      simpa only [WeightedC0.coordCLM_apply, WeightedC0.smul_apply, M, Matrix.of_apply] using h
    have hsum : ∀ r : Fin d, (∑ k : Fin d, a k • (b k : WeightedC0 p I w)) (idx r) =
        ∑ k : Fin d, M r k * a k := fun r => by
      rw [hcoord r]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    simp_rw [hsum, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ k : Fin d, (∑ r : Fin d, M⁻¹ c r * (M r k * a k)) =
        (if c = k then (1 : ℂ_[p]) else 0) * a k := by
      intro k
      have hmul : (∑ r : Fin d, M⁻¹ c r * M r k) = if c = k then 1 else 0 := by
        have h := congrFun (congrFun (Matrix.nonsing_inv_mul M hunit) c) k
        simpa only [Matrix.mul_apply, Matrix.one_apply] using h
      rw [← hmul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ => by ring
    simp only [hinner, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  let P : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w := ι.comp π
  have hP_nuc : IsNuclear P := (IsNuclear.of_finite π).comp_left ι
  have hP_idem : P.comp P = P := by
    calc
      P.comp P = ι.comp ((π.comp ι).comp π) := rfl
      _ = ι.comp ((ContinuousLinearMap.id ℂ_[p]
            (WeightedC0 p (Fin d) (fun _ => PosReal.one))).comp π) := by rw [hπι]
      _ = P := rfl
  have hP_mem : ∀ x, P x ∈ E := by
    intro x
    change ι (π x) ∈ E
    rw [hι_apply]
    exact Submodule.sum_mem E fun c _ => Submodule.smul_mem E _ (b c).property
  have hP_fix : ∀ x ∈ E, P x = x := by
    intro x hx
    let xe : E := ⟨x, hx⟩
    let a : WeightedC0 p (Fin d) (fun _ => PosReal.one) :=
      ⟨fun c => b.repr xe c, by
        rw [Filter.cofinite_eq_bot_iff.mpr inferInstance]
        exact tendsto_bot⟩
    have hιa : ι a = x := by
      rw [hι_apply]
      have hsum := b.sum_repr xe
      have hval := congrArg Subtype.val hsum
      change ∑ c : Fin d, b.repr xe c • (b c : WeightedC0 p I w) = x
      simpa only [Submodule.coe_sum, SetLike.val_smul] using hval
    calc
      P x = ι (π (ι a)) := by rw [hιa]; rfl
      _ = ι ((π.comp ι) a) := rfl
      _ = ι a := by rw [hπι]; rfl
      _ = x := hιa
  exact ⟨P, ι, π, hP_nuc, hP_idem, rfl, hπι, hP_mem, hP_fix⟩

end FiniteRankProjection

section BlockFactorization

private lemma block_upper_pow_split {A : Type*} [Ring A] {P Q u : A}
    (hPP : P * P = P) (hQQ : Q * Q = Q) (hPQ : P * Q = 0) (hQP : Q * P = 0)
    (hsplit : u = P * (u * P) + P * (u * Q) + Q * (u * Q)) :
    ∀ k : ℕ, 1 ≤ k → ∃ R : A,
      u ^ k = (P * (u * P)) ^ k + R + (Q * (u * Q)) ^ k ∧ P * R = R ∧ R * Q = R := by
  let u₁ : A := P * (u * P)
  let u₁₂ : A := P * (u * Q)
  let u₂ : A := Q * (u * Q)
  have hPu1 : P * u₁ = u₁ := by simp only [u₁, ← mul_assoc, hPP]
  have hPu12 : P * u₁₂ = u₁₂ := by simp only [u₁₂, ← mul_assoc, hPP]
  have hQu2 : Q * u₂ = u₂ := by simp only [u₂, ← mul_assoc, hQQ]
  have hu2Q : u₂ * Q = u₂ := by simp only [u₂, mul_assoc, hQQ]
  have hPu1_pow : ∀ n : ℕ, 1 ≤ n → P * u₁ ^ n = u₁ ^ n := by
    intro n hn
    cases n with
    | zero => omega
    | succ m => rw [pow_succ', ← mul_assoc, hPu1]
  have hQu2_pow : ∀ n : ℕ, 1 ≤ n → Q * u₂ ^ n = u₂ ^ n := by
    intro n hn
    cases n with
    | zero => omega
    | succ m => rw [pow_succ', ← mul_assoc, hQu2]
  have hu2_powQ : ∀ n : ℕ, 1 ≤ n → u₂ ^ n * Q = u₂ ^ n := by
    intro n hn
    cases n with
    | zero => omega
    | succ m => rw [pow_succ, mul_assoc, hu2Q]
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      refine ⟨u₁₂, by simpa only [zero_add, pow_one] using hsplit, hPu12, ?_⟩
      simp only [u₁₂, mul_assoc, hQQ]
    | succ m =>
      obtain ⟨R, hR_eq, hPR, hRQ⟩ := ih (Nat.succ_le_succ (Nat.zero_le m))
      have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
      have ha : u₁ * u₂ ^ (m + 1) = 0 := by
        rw [← hQu2_pow (m + 1) hm1]
        calc
          P * (u * P) * (Q * u₂ ^ (m + 1)) = P * u * (P * Q) * u₂ ^ (m + 1) := by
            simp only [mul_assoc]
          _ = 0 := by rw [hPQ, mul_zero, zero_mul]
      have hb : u₁₂ * u₁ ^ (m + 1) = 0 := by
        rw [← hPu1_pow (m + 1) hm1]
        calc
          P * (u * Q) * (P * u₁ ^ (m + 1)) = P * u * (Q * P) * u₁ ^ (m + 1) := by
            simp only [mul_assoc]
          _ = 0 := by rw [hQP, mul_zero, zero_mul]
      have hc : u₁₂ * R = 0 := by
        rw [← hPR]
        calc
          P * (u * Q) * (P * R) = P * u * (Q * P) * R := by simp only [mul_assoc]
          _ = 0 := by rw [hQP, mul_zero, zero_mul]
      have hd : u₂ * u₁ ^ (m + 1) = 0 := by
        rw [← hPu1_pow (m + 1) hm1]
        calc
          Q * (u * Q) * (P * u₁ ^ (m + 1)) = Q * u * (Q * P) * u₁ ^ (m + 1) := by
            simp only [mul_assoc]
          _ = 0 := by rw [hQP, mul_zero, zero_mul]
      have he : u₂ * R = 0 := by
        rw [← hPR]
        calc
          Q * (u * Q) * (P * R) = Q * u * (Q * P) * R := by simp only [mul_assoc]
          _ = 0 := by rw [hQP, mul_zero, zero_mul]
      refine ⟨u₁ * R + u₁₂ * u₂ ^ (m + 1), ?_, ?_, ?_⟩
      · calc
          u ^ (m + 2) = u * u ^ (m + 1) := pow_succ' u (m + 1)
          _ = (u₁ + u₁₂ + u₂) * (u₁ ^ (m + 1) + R + u₂ ^ (m + 1)) := by
            rw [hR_eq]
            conv_lhs => arg 1; rw [hsplit]
          _ = u₁ * u₁ ^ (m + 1) + (u₁ * R + u₁₂ * u₂ ^ (m + 1)) + u₂ * u₂ ^ (m + 1) := by
            rw [add_mul, add_mul, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add,
              ha, hb, hc, hd, he]
            abel
          _ = u₁ ^ (m + 2) + (u₁ * R + u₁₂ * u₂ ^ (m + 1)) + u₂ ^ (m + 2) := by
            rw [← pow_succ' u₁ (m + 1), ← pow_succ' u₂ (m + 1)]
      · rw [mul_add, ← mul_assoc, hPu1, ← mul_assoc, hPu12]
      · rw [add_mul, mul_assoc u₁ R Q, hRQ, mul_assoc u₁₂ (u₂ ^ (m + 1)) Q, hu2_powQ (m + 1) hm1]

private lemma add_pow_of_orth {A : Type*} [Ring A] {a b : A}
    (hab : a * b = 0) (hba : b * a = 0) :
    ∀ k : ℕ, 1 ≤ k → (a + b) ^ k = a ^ k + b ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [pow_succ', ih (Nat.succ_le_succ (Nat.zero_le m)), add_mul, mul_add, mul_add]
      have ha : a * b ^ (m + 1) = 0 := by rw [pow_succ', ← mul_assoc, hab, zero_mul]
      have hb : b * a ^ (m + 1) = 0 := by rw [pow_succ', ← mul_assoc, hba, zero_mul]
      rw [ha, hb, add_zero, zero_add, ← pow_succ', ← pow_succ']

lemma det_one_sub_X_smul_of_nilpotent {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ_[p])
    {z : ℂ_[p]} (hz : z ≠ 0) {r : ℕ} (hnilp : (1 - z • A) ^ r = 0) :
    ((1 : Matrix (Fin d) (Fin d) (PowerSeries ℂ_[p])) -
      (PowerSeries.X : PowerSeries ℂ_[p]) • A.map PowerSeries.C).det =
      oneSubInvX z ^ d := by
  let N : Matrix (Fin d) (Fin d) ℂ_[p] := 1 - z • A
  have hA : A = z⁻¹ • (1 - N) := by
    simp only [N, sub_sub_cancel, smul_smul, inv_mul_cancel₀ hz, one_smul]
  have htr_pow : ∀ k : ℕ, 1 ≤ k → Matrix.trace (A ^ k) = (d : ℂ_[p]) * z⁻¹ ^ k := by
    intro k _
    rw [hA, smul_pow, Matrix.trace_smul, smul_eq_mul]
    have hcomm : Commute (-N) (1 : Matrix (Fin d) (Fin d) ℂ_[p]) := Commute.one_right (-N)
    have htr_one_sub : Matrix.trace ((1 - N) ^ k) = (d : ℂ_[p]) := by
      have h1N : (1 : Matrix (Fin d) (Fin d) ℂ_[p]) - N = -N + 1 := by abel
      rw [h1N, hcomm.add_pow, Matrix.trace_sum, Finset.sum_eq_single 0]
      · simp [Matrix.trace_one]
      · intro j _ hj0
        have hjpos : 1 ≤ j := Nat.pos_of_ne_zero hj0
        have hNj : IsNilpotent ((-N) ^ j) := by
          refine ⟨r, ?_⟩
          rw [← pow_mul, mul_comm, pow_mul]
          have hneg : (-N) ^ r = (-1 : ℂ_[p]) ^ r • N ^ r := by
            rw [← neg_one_smul ℂ_[p] N, smul_pow]
          rw [hneg, hnilp, smul_zero, zero_pow (Nat.ne_of_gt hjpos)]
        rw [one_pow, mul_one, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℂ_[p], Matrix.trace_smul,
          (Matrix.isNilpotent_trace_of_isNilpotent hNj).eq_zero, smul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ k)) h
    rw [htr_one_sub, mul_comm]
  let S : PowerSeries ℂ_[p] :=
    PowerSeries.mk fun k => if k = 0 then 0 else (d : ℂ_[p]) * z⁻¹ ^ k
  have hS_eq : (PowerSeries.mk fun k => if k = 0 then 0 else Matrix.trace (A ^ k)) = S := by
    ext k
    simp only [S, PowerSeries.coeff_mk]
    split_ifs with hk
    · rfl
    · exact htr_pow k (Nat.pos_of_ne_zero hk)
  have hode1 : PowerSeries.X * PowerSeries.derivative
      ((1 : Matrix (Fin d) (Fin d) (PowerSeries ℂ_[p])) -
        (PowerSeries.X : PowerSeries ℂ_[p]) • A.map PowerSeries.C).det =
      -S * ((1 : Matrix (Fin d) (Fin d) (PowerSeries ℂ_[p])) -
        (PowerSeries.X : PowerSeries ℂ_[p]) • A.map PowerSeries.C).det := by
    rw [← hS_eq]
    exact X_mul_derivative_det_one_sub_X_smul A
  have hode2 : PowerSeries.X * PowerSeries.derivative (oneSubInvX z ^ d) =
      -S * oneSubInvX z ^ d := by
    have hderiv_lin : PowerSeries.derivative (oneSubInvX z) = -PowerSeries.C z⁻¹ :=
      derivative_oneSubInvX z
    have hderiv_pow : PowerSeries.derivative (oneSubInvX z ^ d) =
        (d : PowerSeries ℂ_[p]) * oneSubInvX z ^ (d - 1) *
          PowerSeries.derivative (oneSubInvX z) := by
      cases d with
      | zero => simp
      | succ d' =>
        rw [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
        ring
    have hgeo : oneSubInvX z * S = PowerSeries.C ((d : ℂ_[p]) * z⁻¹) * PowerSeries.X := by
      ext n
      cases n with
      | zero =>
        rw [coeff_oneSubInvX_mul_zero, PowerSeries.coeff_mk, ite_eq_left rfl]
        simp [PowerSeries.coeff_zero_eq_constantCoeff]
      | succ m =>
        rw [coeff_oneSubInvX_mul_succ, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
        cases m with
        | zero =>
          simp [S, PowerSeries.coeff_mk]
        | succ k =>
          simp only [S, PowerSeries.coeff_mk, Nat.succ_ne_zero, ↓reduceIte, pow_succ']
          simp
          ring
    cases d with
    | zero =>
      simp only [pow_zero, PowerSeries.derivative_one, mul_zero]
      have hS0 : S = 0 := by
        ext k; simp [S, PowerSeries.coeff_mk]
      rw [hS0, neg_zero, zero_mul]
    | succ d' =>
      rw [hderiv_pow, hderiv_lin, Nat.add_sub_cancel]
      have hcast : ((d' + 1 : ℕ) : PowerSeries ℂ_[p]) * (-PowerSeries.C z⁻¹) =
          -PowerSeries.C (((d' + 1 : ℕ) : ℂ_[p]) * z⁻¹) := by
        rw [map_mul, map_natCast]; ring
      calc
        PowerSeries.X * (((d' + 1 : ℕ) : PowerSeries ℂ_[p]) * oneSubInvX z ^ d' *
            (-PowerSeries.C z⁻¹))
            = -(PowerSeries.C (((d' + 1 : ℕ) : ℂ_[p]) * z⁻¹) * PowerSeries.X) *
                oneSubInvX z ^ d' := by
              rw [mul_right_comm ((d' + 1 : ℕ) : PowerSeries ℂ_[p]), hcast]; ring
        _ = -(oneSubInvX z * S) * oneSubInvX z ^ d' := by rw [← hgeo]
        _ = -S * oneSubInvX z ^ (d' + 1) := by rw [pow_succ']; ring
  have hc1 : PowerSeries.constantCoeff
      ((1 : Matrix (Fin d) (Fin d) (PowerSeries ℂ_[p])) -
        (PowerSeries.X : PowerSeries ℂ_[p]) • A.map PowerSeries.C).det = 1 := by
    rw [RingHom.map_det (PowerSeries.constantCoeff (R := ℂ_[p]))]
    have hm : PowerSeries.constantCoeff.mapMatrix
        ((1 : Matrix (Fin d) (Fin d) (PowerSeries ℂ_[p])) -
          (PowerSeries.X : PowerSeries ℂ_[p]) • A.map PowerSeries.C) = 1 := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply,
        Matrix.smul_apply, smul_eq_mul, map_sub, map_mul, PowerSeries.constantCoeff_X, zero_mul,
        sub_zero]
      split_ifs <;> simp
    rw [hm, Matrix.det_one]
  have hc2 : PowerSeries.constantCoeff (oneSubInvX z ^ d) = 1 := by
    rw [map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff, coeff_oneSubInvX_zero, one_pow]
  exact fredholm_eq_of_X_mul_derivative_eq hc1 hc2 hode1 hode2

private lemma fredholmDet_proj_conj_eq {I : Type*} [DecidableEq I] {w : I → PosReal} {d : ℕ}
    {u P : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w}
    {ι : WeightedC0 p (Fin d) (fun _ => PosReal.one) →L[ℂ_[p]] WeightedC0 p I w}
    {π : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p (Fin d) (fun _ => PosReal.one)}
    (E : Submodule ℂ_[p] (WeightedC0 p I w))
    (hιπ : ι.comp π = P)
    (hπι : π.comp ι = ContinuousLinearMap.id ℂ_[p]
      (WeightedC0 p (Fin d) (fun _ => PosReal.one)))
    (hP_mem : ∀ x, P x ∈ E) (hP_fix : ∀ x ∈ E, P x = x)
    (hinv : ∀ x ∈ E, u x ∈ E) {z : ℂ_[p]} (hz : z ≠ 0) {r : ℕ}
    (hnilp : ∀ x ∈ E,
      ((ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w) - z • u) ^ r) x = 0) :
    fredholmDet (P.comp (u.comp P)) = oneSubInvX z ^ d := by
  let v : WeightedC0 p (Fin d) (fun _ => PosReal.one) →L[ℂ_[p]]
      WeightedC0 p (Fin d) (fun _ => PosReal.one) := π.comp (u.comp ι)
  have hu₁_conj : P.comp (u.comp P) = ι.comp (v.comp π) := by
    calc
      P.comp (u.comp P) = (ι.comp π).comp (u.comp (ι.comp π)) := by rw [hιπ]
      _ = ι.comp ((π.comp (u.comp ι)).comp π) := rfl
  have hdet_u₁_v : fredholmDet (P.comp (u.comp P)) = fredholmDet v := by
    rw [hu₁_conj]
    have hvπ_nuc : IsNuclear (v.comp π) := IsNuclear.of_finite (v.comp π)
    calc
      fredholmDet (ι.comp (v.comp π)) = fredholmDet ((v.comp π).comp ι) :=
        (fredholmDet_comp_comm hvπ_nuc ι).symm
      _ = fredholmDet (v.comp (π.comp ι)) := rfl
      _ = fredholmDet v := by rw [hπι, ContinuousLinearMap.comp_id]
  have hv_trunc : (truncProj (Finset.univ : Finset (Fin d))).comp v = v := by
    ext a c
    change (truncProj Finset.univ (v a)) c = (v a) c
    rw [truncProj_apply, ite_eq_left (Finset.mem_univ c)]
  let A : Matrix (Fin d) (Fin d) ℂ_[p] := fun i j => matrixEntry v i j
  have hdet_v_A : fredholmDet v =
      ((1 : Matrix (Fin d) (Fin d) (PowerSeries ℂ_[p])) -
        (PowerSeries.X : PowerSeries ℂ_[p]) • A.map PowerSeries.C).det := by
    rw [← hv_trunc, fredholmDet_truncProj_comp Finset.univ v]
    let e : (Finset.univ : Finset (Fin d)) ≃ Fin d := Equiv.subtypeUnivEquiv Finset.mem_univ
    have hsub : ((1 : Matrix (Finset.univ : Finset (Fin d)) (Finset.univ : Finset (Fin d))
          (PowerSeries ℂ_[p])) -
        (PowerSeries.X : PowerSeries ℂ_[p]) •
          (principalMatrix v Finset.univ).map PowerSeries.C) =
        ((1 : Matrix (Fin d) (Fin d) (PowerSeries ℂ_[p])) -
          (PowerSeries.X : PowerSeries ℂ_[p]) • A.map PowerSeries.C).submatrix e e := by
      ext i j
      rw [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.one_apply,
        Matrix.one_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
        Matrix.map_apply, Matrix.map_apply, principalMatrix_apply]
      simp only [A, e, Equiv.subtypeUnivEquiv_apply, Subtype.ext_iff]
    rw [hsub, Matrix.det_submatrix_equiv_self]
  have hι_mem : ∀ a, ι a ∈ E := fun a => by
    have : ι a = P (ι a) := by
      rw [← hιπ]
      change ι a = ι ((π.comp ι) a)
      rw [hπι]; rfl
    rw [this]
    exact hP_mem (ι a)
  let idW := ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w)
  let idV := ContinuousLinearMap.id ℂ_[p] (WeightedC0 p (Fin d) (fun _ => PosReal.one))
  have hι_inter : ∀ m : ℕ, ∀ a,
      ι (((idV - z • v) ^ m) a) = ((idW - z • u) ^ m) (ι a) := by
    intro m
    induction m with
    | zero => intro a; rfl
    | succ m ih =>
      intro a
      rw [pow_succ', pow_succ']
      change ι ((idV - z • v) (((idV - z • v) ^ m) a)) = _
      rw [sub_apply, ContinuousLinearMap.id_apply, smul_apply, map_sub, map_smul, ih]
      have hιv : ∀ y, ι (v y) = P (u (ι y)) := fun y => by
        rw [← hιπ]; rfl
      rw [hιv, ih]
      have hmem : ((idW - z • u) ^ m) (ι a) ∈ E := by
        clear ih
        induction m with
        | zero => exact hι_mem a
        | succ k ihk =>
          rw [pow_succ']
          change (idW - z • u) (((idW - z • u) ^ k) (ι a)) ∈ E
          exact Submodule.sub_mem E ihk (Submodule.smul_mem E z (hinv _ ihk))
      rw [hP_fix _ (hinv _ hmem)]
      rfl
  have hv_nilp : (idV - z • v) ^ r = 0 := by
    ext a c
    have h1 := hnilp (ι a) (hι_mem a)
    rw [← hι_inter r a] at h1
    have h2 := congrArg π h1
    rw [map_zero] at h2
    have h3 : (π.comp ι) (((idV - z • v) ^ r) a) = 0 := h2
    rw [hπι, ContinuousLinearMap.id_apply] at h3
    rw [h3]; rfl
  have hA_nilp : (1 - z • A) ^ r = 0 := by
    have hmat_pow : ∀ k : ℕ, ∀ i j : Fin d,
        (((1 - z • A) ^ k) i j) = matrixEntry ((idV - z • v) ^ k) i j := by
      intro k
      induction k with
      | zero =>
        intro i j
        rw [pow_zero, pow_zero, Matrix.one_apply, matrixEntry_def]
        change (if i = j then (1 : ℂ_[p]) else 0) =
          (WeightedC0.single (w := fun _ => PosReal.one) j 1) i
        rw [WeightedC0.single_apply, eq_comm]
      | succ k ih =>
        intro i j
        rw [pow_succ', pow_succ', Matrix.mul_apply]
        change _ = matrixEntry ((idV - z • v).comp ((idV - z • v) ^ k)) i j
        rw [matrixEntry_comp, tsum_fintype]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [ih t j]
        congr 1
        rw [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
        simp only [A, matrixEntry_def, sub_apply, idV, ContinuousLinearMap.id_apply, smul_apply,
          WeightedC0.sub_apply, WeightedC0.smul_apply, WeightedC0.single_apply]
    ext i j
    rw [hmat_pow r i j, hv_nilp, matrixEntry_def]
    simp
  rw [hdet_u₁_v, hdet_v_A, det_one_sub_X_smul_of_nilpotent A hz hA_nilp]

private lemma fredholmDet_block_split {I : Type*} [DecidableEq I] {w : I → PosReal}
    {u P : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w}
    (hu : IsNuclear u) (hP_nuc : IsNuclear P) (hP_idem : P.comp P = P)
    (hPuP : ∀ x, P (u (P x)) = u (P x)) :
    let Q := ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w) - P
    IsNuclear (Q.comp (u.comp Q)) ∧
      fredholmDet u = fredholmDet (P.comp (u.comp P)) * fredholmDet (Q.comp (u.comp Q)) := by
  let Q : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w :=
    ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w) - P
  have hPQ : P.comp Q = 0 := by
    ext x i
    simp only [Q, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.id_apply, zero_apply, map_sub]
    have hPP := congrArg (fun T => T x) hP_idem
    simp only [ContinuousLinearMap.comp_apply] at hPP
    rw [hPP, sub_self]
  have hQP : Q.comp P = 0 := by
    ext x i
    simp only [Q, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.id_apply, zero_apply]
    have hPP := congrArg (fun T => T x) hP_idem
    simp only [ContinuousLinearMap.comp_apply] at hPP
    rw [hPP, sub_self]
  have hQQ : Q.comp Q = Q := by
    ext x i
    have h1 := congrArg (fun T => T x) hQP
    simp only [Q, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.id_apply, zero_apply] at h1 ⊢
    rw [map_sub, h1, sub_zero]
  let u₁ : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w := P.comp (u.comp P)
  let u₂ : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w := Q.comp (u.comp Q)
  let u₁₂ : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w := P.comp (u.comp Q)
  have hu_split : u = u₁ + u₁₂ + u₂ := by
    ext x i
    have hx : x = P x + Q x := by
      change x = P x + (x - P x)
      abel
    have hux : u x = u (P x) + u (Q x) := by conv_lhs => rw [hx]; rw [map_add]
    have hPux : u (P x) = P (u (P x)) := (hPuP x).symm
    have hQux : u (Q x) = P (u (Q x)) + Q (u (Q x)) := by
      change u (Q x) = P (u (Q x)) + (u (Q x) - P (u (Q x)))
      abel
    have hval : u x = (u₁ + u₁₂ + u₂) x := by
      change u x = P (u (P x)) + P (u (Q x)) + Q (u (Q x))
      conv_lhs => rw [hux, hPux, hQux]
      abel
    exact congrArg (fun y : WeightedC0 p I w => y i) hval
  have hu₁_nuc : IsNuclear u₁ := (hu.comp_left P).comp_right P
  have hu₂_nuc : IsNuclear u₂ := (hu.comp_left Q).comp_right Q
  have h12_orth : u₁.comp u₂ = 0 := by
    calc
      u₁.comp u₂ = P.comp (u.comp ((P.comp Q).comp (u.comp Q))) := rfl
      _ = 0 := by rw [hPQ, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero,
            ContinuousLinearMap.comp_zero]
  have h21_orth : u₂.comp u₁ = 0 := by
    calc
      u₂.comp u₁ = Q.comp (u.comp ((Q.comp P).comp (u.comp P))) := rfl
      _ = 0 := by rw [hQP, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero,
            ContinuousLinearMap.comp_zero]
  have hpow_split : ∀ k : ℕ, 1 ≤ k →
      ∃ R : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w,
        u ^ k = u₁ ^ k + R + u₂ ^ k ∧ P.comp R = R ∧ R.comp Q = R :=
    block_upper_pow_split (A := WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w)
      hP_idem hQQ hPQ hQP hu_split
  have htr_eq : ∀ k : ℕ, 1 ≤ k →
      nuclearTrace (u ^ k) = nuclearTrace ((u₁ + u₂) ^ k) := by
    intro k hk
    obtain ⟨R, hR_eq, hPR, hRQ⟩ := hpow_split k hk
    have hR_nuc : IsNuclear R := by
      have : R = P.comp R := hPR.symm
      rw [this]
      exact hP_nuc.comp_right R
    have htrR : nuclearTrace R = 0 := by
      have hfac : R = P.comp (R.comp Q) := by rw [hRQ, hPR]
      rw [hfac, nuclearTrace_comp_comm hP_nuc (R.comp Q)]
      have hzero : (R.comp Q).comp P = 0 := by
        calc
          (R.comp Q).comp P = R.comp (Q.comp P) := rfl
          _ = 0 := by rw [hQP, ContinuousLinearMap.comp_zero]
      rw [hzero, nuclearTrace_zero]
    have hpow_sum : (u₁ + u₂) ^ k = u₁ ^ k + u₂ ^ k :=
      add_pow_of_orth (A := WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) h12_orth h21_orth k hk
    rw [hR_eq, hpow_sum, nuclearTrace_add ((hu₁_nuc.pow hk).add hR_nuc) (hu₂_nuc.pow hk),
      nuclearTrace_add (hu₁_nuc.pow hk) hR_nuc, htrR, add_zero,
      nuclearTrace_add (hu₁_nuc.pow hk) (hu₂_nuc.pow hk)]
  refine ⟨hu₂_nuc, ?_⟩
  rw [fredholmDet_eq_of_trace_pow_eq hu (hu₁_nuc.add hu₂_nuc) htr_eq,
    fredholmDet_add_of_mul_zero hu₁_nuc hu₂_nuc h12_orth h21_orth]

/-- Block upper-triangular Fredholm factorization: if `E` is a finite-dimensional `u`-invariant
subspace annihilated by `(1 - z • u)^r` (`z ≠ 0`), then there exist a projection `P` onto `E`
and complementary nuclear operator `u₂ = (1 - P) ∘ u ∘ (1 - P)` with
`fredholmDet u = (1 - z⁻¹ X)^(finrank E) * fredholmDet u₂`. -/
theorem exists_fredholmDet_factor_of_invariant {I : Type*} [DecidableEq I] {w : I → PosReal}
    {u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w} (hu : IsNuclear u)
    (E : Submodule ℂ_[p] (WeightedC0 p I w)) [FiniteDimensional ℂ_[p] E]
    (hinv : ∀ x ∈ E, u x ∈ E) {z : ℂ_[p]} (hz : z ≠ 0) {r : ℕ}
    (hnilp : ∀ x ∈ E,
      ((ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w) - z • u) ^ r) x = 0) :
    ∃ (P : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w),
      P.comp P = P ∧ (∀ x, P x ∈ E) ∧ (∀ x ∈ E, P x = x) ∧
      IsNuclear ((ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w) - P).comp
        (u.comp (ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w) - P))) ∧
      fredholmDet u = oneSubInvX z ^ (Module.finrank ℂ_[p] E) *
        fredholmDet ((ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w) - P).comp
          (u.comp (ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w) - P))) := by
  obtain ⟨P, ι, π, hP_nuc, hP_idem, hιπ, hπι, hP_mem, hP_fix⟩ := exists_nuclear_proj E
  have hPuP : ∀ x, P (u (P x)) = u (P x) := fun x => hP_fix _ (hinv _ (hP_mem x))
  obtain ⟨hu₂_nuc, hdet_split⟩ := fredholmDet_block_split hu hP_nuc hP_idem hPuP
  have hdet_u₁ : fredholmDet (P.comp (u.comp P)) = oneSubInvX z ^ (Module.finrank ℂ_[p] E) :=
    fredholmDet_proj_conj_eq E hιπ hπι hP_mem hP_fix hinv hz hnilp
  refine ⟨P, hP_idem, hP_mem, hP_fix, hu₂_nuc, ?_⟩
  rw [hdet_split, hdet_u₁]

end BlockFactorization

section RieszAndIntertwining

/-- The `r`-th generalized eigenspace `ker((1 - z • u)^r)` of `u` for eigenvalue `z⁻¹`. -/
noncomputable def genEigenspace {I : Type*} {w : I → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) (z : ℂ_[p]) (r : ℕ) :
    Submodule ℂ_[p] (WeightedC0 p I w) :=
  LinearMap.ker (((ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w) - z • u) ^ r).toLinearMap)

@[simp]
lemma mem_genEigenspace {I : Type*} {w : I → PosReal}
    {u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w} {z : ℂ_[p]} {r : ℕ}
    {x : WeightedC0 p I w} :
    x ∈ genEigenspace u z r ↔
      ((ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w) - z • u) ^ r) x = 0 :=
  Iff.rfl

@[simp]
lemma genEigenspace_zero {I : Type*} {w : I → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) (z : ℂ_[p]) :
    genEigenspace u z 0 = ⊥ := by
  ext x
  simp [mem_genEigenspace]

lemma genEigenspace_mono {I : Type*} {w : I → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) (z : ℂ_[p])
    {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    genEigenspace u z r₁ ≤ genEigenspace u z r₂ := by
  intro x hx
  rw [mem_genEigenspace] at hx ⊢
  have hsplit : (ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w) - z • u) ^ r₂ =
      ((ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w) - z • u) ^ (r₂ - r₁)).comp
        ((ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w) - z • u) ^ r₁) := by
    let T : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w :=
      ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w) - z • u
    change T ^ r₂ = T ^ (r₂ - r₁) * T ^ r₁
    rw [← pow_add, Nat.sub_add_cancel h]
  rw [hsplit, ContinuousLinearMap.comp_apply, hx, map_zero]

lemma u_mem_genEigenspace {I : Type*} {w : I → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) (z : ℂ_[p]) (r : ℕ)
    {x : WeightedC0 p I w} (hx : x ∈ genEigenspace u z r) :
    u x ∈ genEigenspace u z r := by
  rw [mem_genEigenspace] at hx ⊢
  have hcomm : Commute (ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w) - z • u) u := by
    change (1 - z • u) * u = u * (1 - z • u)
    rw [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
  have hcomm_pow := hcomm.pow_left r
  have happ := congrArg (fun T => T x) hcomm_pow
  change ((ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w) - z • u) ^ r) (u x) =
    u (((ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w) - z • u) ^ r) x) at happ
  rw [happ, hx, map_zero]

lemma genEigenspace_stabilize {I : Type*} {w : I → PosReal}
    (u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) (z : ℂ_[p]) {R : ℕ}
    (hstab : genEigenspace u z R = genEigenspace u z (R + 1)) :
    ∀ k : ℕ, R ≤ k → genEigenspace u z k = genEigenspace u z R := by
  intro k hk
  induction k with
  | zero =>
    have hR0 : R = 0 := by omega
    rw [hR0]
  | succ k ih =>
    by_cases hRk : R ≤ k
    · refine le_antisymm ?_ (genEigenspace_mono u z hk)
      intro x hx
      rw [mem_genEigenspace] at hx
      let T := ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w) - z • u
      have hTx : T x ∈ genEigenspace u z k := by
        rw [mem_genEigenspace]
        change (T ^ k) (T x) = 0
        have : (T ^ k) (T x) = (T ^ (k + 1)) x := by rw [pow_succ]; rfl
        rw [this]; exact hx
      rw [ih hRk, mem_genEigenspace] at hTx
      have hxR1 : x ∈ genEigenspace u z (R + 1) := by
        rw [mem_genEigenspace]
        change (T ^ (R + 1)) x = 0
        have : (T ^ (R + 1)) x = (T ^ R) (T x) := by rw [pow_succ]; rfl
        rw [this]; exact hTx
      rwa [← hstab] at hxR1
    · have hEq : k + 1 = R := by omega
      rw [hEq]

lemma finrank_le_vanishingOrder_of_invariant {I : Type*} [DecidableEq I] {w : I → PosReal}
    {u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w} (hu : IsNuclear u)
    {z : ℂ_[p]} (hz : z ≠ 0) {m : ℕ} {h : ℕ → ℂ_[p]}
    (_hh : IsPadicEntire p h) (hne : evalEntire h z ≠ 0)
    (hdet : fredholmDet u = oneSubInvX z ^ m * PowerSeries.mk h)
    (E : Submodule ℂ_[p] (WeightedC0 p I w)) [FiniteDimensional ℂ_[p] E]
    (hinv : ∀ x ∈ E, u x ∈ E) {r : ℕ} (hsub : E ≤ genEigenspace u z r) :
    Module.finrank ℂ_[p] E ≤ m := by
  obtain ⟨P, _, _, _, hu₂_nuc, hfac⟩ :=
    exists_fredholmDet_factor_of_invariant hu E hinv hz fun x hx => hsub hx
  by_contra hgt
  push Not at hgt
  let d := Module.finrank ℂ_[p] E
  let u₂ := (ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w) - P).comp
    (u.comp (ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w) - P))
  have heq : oneSubInvX z ^ m * PowerSeries.mk h =
      oneSubInvX z ^ d * fredholmDet u₂ :=
    hdet.symm.trans hfac
  have hpow : oneSubInvX z ^ d = oneSubInvX z ^ m * oneSubInvX z ^ (d - m) := by
    rw [← pow_add, Nat.add_sub_of_le hgt.le]
  rw [hpow, mul_assoc] at heq
  have hcancel := mul_left_cancel₀ (pow_ne_zero m (oneSubInvX_ne_zero z)) heq
  have hpos : ∃ k : ℕ, d - m = k + 1 := ⟨d - m - 1, by omega⟩
  obtain ⟨k, hk⟩ := hpos
  rw [hk] at hcancel
  have hmk : PowerSeries.mk (fun j => PowerSeries.coeff j (oneSubInvX z ^ (k + 1))) =
      oneSubInvX z ^ (k + 1) := by ext j; rw [PowerSeries.coeff_mk]
  have hmk2 : PowerSeries.mk (fredholmCoeff u₂) = fredholmDet u₂ := by
    ext j; rw [PowerSeries.coeff_mk, coeff_fredholmDet]
  have hh_eq : h = fun n => PowerSeries.coeff n
      (PowerSeries.mk (fun j => PowerSeries.coeff j (oneSubInvX z ^ (k + 1))) *
        PowerSeries.mk (fredholmCoeff u₂)) := by
    ext n
    rw [hmk, hmk2, ← hcancel, PowerSeries.coeff_mk]
  apply hne
  rw [hh_eq, evalEntire_mul (isPadicEntire_coeff_oneSubInvX_pow z (k + 1))
    hu₂_nuc.isPadicEntire_fredholmCoeff z, evalEntire_coeff_oneSubInvX_pow_succ hz k, zero_mul]

/-- Every generalized eigenspace `genEigenspace u z r` (`z ≠ 0`) of a nuclear operator is
finite-dimensional, with dimension at most the vanishing order `m` of `fredholmDet u` at `z`. -/
lemma finiteDimensional_genEigenspace_and_finrank_le {I : Type*} [DecidableEq I] {w : I → PosReal}
    {u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w} (hu : IsNuclear u)
    {z : ℂ_[p]} (hz : z ≠ 0) {m : ℕ} {h : ℕ → ℂ_[p]}
    (hh : IsPadicEntire p h) (hne : evalEntire h z ≠ 0)
    (hdet : fredholmDet u = oneSubInvX z ^ m * PowerSeries.mk h) (r : ℕ) :
    FiniteDimensional ℂ_[p] (genEigenspace u z r) ∧
      Module.finrank ℂ_[p] (genEigenspace u z r) ≤ m := by
  classical
  have hbound_lin :
      ∀ (v : Fin (m + 1) → genEigenspace u z r), ¬ LinearIndependent ℂ_[p] v := by
    intro v hv
    let S : Finset (WeightedC0 p I w) :=
      (Finset.univ : Finset (Fin (m + 1))).biUnion fun a =>
        (Finset.range r).image fun j => (u ^ j) (v a).val
    let E : Submodule ℂ_[p] (WeightedC0 p I w) :=
      Submodule.span ℂ_[p] (S : Set (WeightedC0 p I w))
    have hE_fd : FiniteDimensional ℂ_[p] E :=
      FiniteDimensional.span_of_finite ℂ_[p] S.finite_toSet
    have hE_sub : E ≤ genEigenspace u z r := by
      rw [Submodule.span_le]
      intro x hx
      simp only [Finset.mem_coe, S, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_image, Finset.mem_range] at hx
      obtain ⟨a, j, hj, rfl⟩ := hx
      clear hE_fd hj
      induction j with
      | zero => rw [pow_zero]; exact (v a).property
      | succ j ihj =>
        rw [pow_succ']
        exact u_mem_genEigenspace u z r ihj
    have hE_inv : ∀ x ∈ E, u x ∈ E := by
      intro x hx
      have hgen : ∀ y ∈ (S : Set (WeightedC0 p I w)), u y ∈ E := by
        intro y hy
        simp only [Finset.mem_coe, S, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_image, Finset.mem_range] at hy
        obtain ⟨a, j, hj, rfl⟩ := hy
        have hstep : u ((u ^ j) (v a).val) = (u ^ (j + 1)) (v a).val := by rw [pow_succ']; rfl
        rw [hstep]
        by_cases hj1 : j + 1 < r
        · refine Submodule.subset_span ?_
          simp only [Finset.mem_coe, S, Finset.mem_biUnion, Finset.mem_univ, true_and,
            Finset.mem_image, Finset.mem_range]
          exact ⟨a, j + 1, hj1, rfl⟩
        · have hjeq : j + 1 = r := by omega
          rw [hjeq]
          have hnil :
              ((ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w) - z • u) ^ r) (v a).val = 0 :=
            (v a).property
          let T0 : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w := -(z • u)
          have hcomm : Commute T0 (1 : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) :=
            Commute.one_right _
          have hbin : (ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w) - z • u) ^ r =
              ∑ k ∈ Finset.range (r + 1),
                ((r.choose k : ℂ_[p]) * (-z) ^ k) • (u ^ k) := by
            have hsub : ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w) - z • u = T0 + 1 := by
              change (1 : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) - z • u = -(z • u) + 1
              abel
            rw [hsub, hcomm.add_pow]
            refine Finset.sum_congr rfl fun k _ => ?_
            have hpow : T0 ^ k = (-z) ^ k • u ^ k := by
              change (-(z • u)) ^ k = _
              rw [← neg_smul, smul_pow]
            rw [one_pow, mul_one, hpow, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℂ_[p],
              smul_smul]
          rw [hbin, Finset.sum_range_succ] at hnil
          simp only [Nat.choose_self, Nat.cast_one, one_mul, add_apply,
            sum_apply, smul_apply] at hnil
          have hpow_eq : (u ^ r) (v a).val =
              -((-z) ^ r)⁻¹ • ∑ k ∈ Finset.range r,
                ((r.choose k : ℂ_[p]) * (-z) ^ k) • (u ^ k) (v a).val := by
            have hnz : (-z) ^ r ≠ 0 := pow_ne_zero r (neg_ne_zero.mpr hz)
            have h1 : (-z) ^ r • (u ^ r) (v a).val =
                -∑ k ∈ Finset.range r,
                  ((r.choose k : ℂ_[p]) * (-z) ^ k) • (u ^ k) (v a).val :=
              eq_neg_of_add_eq_zero_right hnil
            calc
              (u ^ r) (v a).val = ((-z) ^ r)⁻¹ • ((-z) ^ r • (u ^ r) (v a).val) := by
                rw [smul_smul, inv_mul_cancel₀ hnz, one_smul]
              _ = -((-z) ^ r)⁻¹ • ∑ k ∈ Finset.range r,
                    ((r.choose k : ℂ_[p]) * (-z) ^ k) • (u ^ k) (v a).val := by
                rw [h1, smul_neg, neg_smul]
          rw [hpow_eq]
          refine Submodule.smul_mem E _ (Submodule.sum_mem E fun k hk =>
            Submodule.smul_mem E _ (Submodule.subset_span ?_))
          simp only [Finset.mem_coe, S, Finset.mem_biUnion, Finset.mem_univ, true_and,
            Finset.mem_image, Finset.mem_range]
          exact ⟨a, k, Finset.mem_range.mp hk, rfl⟩
      have hle : E ≤ Submodule.comap u.toLinearMap E := by
        rw [Submodule.span_le]
        exact hgen
      exact hle hx
    have hmem_v : ∀ a : Fin (m + 1), (v a).val ∈ E := by
      intro a
      cases r with
      | zero =>
        have h0 : (v a).val = 0 := (v a).property
        rw [h0]; exact E.zero_mem
      | succ r' =>
        refine Submodule.subset_span ?_
        simp only [Finset.mem_coe, S, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_image, Finset.mem_range]
        exact ⟨a, 0, Nat.zero_lt_succ r', rfl⟩
    let wv : Fin (m + 1) → E := fun a => ⟨(v a).val, hmem_v a⟩
    have hwv_lin : LinearIndependent ℂ_[p] wv := by
      rw [linearIndependent_iff'] at hv ⊢
      intro s g hg a ha
      apply hv s g _ a ha
      apply Subtype.ext
      simpa only [wv, Submodule.coe_sum, SetLike.val_smul,
        ZeroMemClass.coe_zero] using congrArg Subtype.val hg
    have hcard_le : m + 1 ≤ Module.finrank ℂ_[p] E := by
      have := hwv_lin.fintype_card_le_finrank
      simpa only [Fintype.card_fin] using this
    have hle_m := finrank_le_vanishingOrder_of_invariant hu hz hh hne hdet E hE_inv hE_sub
    omega
  have hfd : FiniteDimensional ℂ_[p] (genEigenspace u z r) := by
    by_contra hnot
    have hinf : Cardinal.aleph0 ≤ Module.rank ℂ_[p] (genEigenspace u z r) := by
      rw [← not_lt, Module.rank_lt_aleph0_iff]
      exact hnot
    have hcard : ((m + 1 : ℕ) : Cardinal) ≤ Module.rank ℂ_[p] (genEigenspace u z r) :=
      le_trans (Cardinal.natCast_lt_aleph0 (n := m + 1)).le hinf
    obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank hcard
    exact hbound_lin v hv
  refine ⟨hfd, ?_⟩
  exact finrank_le_vanishingOrder_of_invariant hu hz hh hne hdet (genEigenspace u z r)
    (fun _ hx => u_mem_genEigenspace u z r hx) le_rfl

/-- Exact Riesz multiplicity theorem: for any nuclear operator `u` and `z ≠ 0`, if `m` is the
vanishing order of `fredholmDet u` at `z`, then the generalized eigenspace chain stabilizes at
`m` and `Module.finrank ℂ_[p] (genEigenspace u z m) = m`. -/
theorem finrank_genEigenspace_eq_vanishingOrder {I : Type*} [DecidableEq I] {w : I → PosReal}
    {u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w} (hu : IsNuclear u)
    {z : ℂ_[p]} (hz : z ≠ 0) {m : ℕ} {h : ℕ → ℂ_[p]}
    (hh : IsPadicEntire p h) (hne : evalEntire h z ≠ 0)
    (hdet : fredholmDet u = oneSubInvX z ^ m * PowerSeries.mk h) :
    FiniteDimensional ℂ_[p] (genEigenspace u z m) ∧
      Module.finrank ℂ_[p] (genEigenspace u z m) = m ∧
      ∀ k : ℕ, m ≤ k → genEigenspace u z k = genEigenspace u z m := by
  have hfd_all : ∀ r : ℕ, FiniteDimensional ℂ_[p] (genEigenspace u z r) ∧
      Module.finrank ℂ_[p] (genEigenspace u z r) ≤ m :=
    fun r => finiteDimensional_genEigenspace_and_finrank_le hu hz hh hne hdet r
  have hex_stab : ∃ R ≤ m, genEigenspace u z R = genEigenspace u z (R + 1) := by
    by_contra hno
    push Not at hno
    have hstrict : ∀ k : ℕ, k ≤ m + 1 →
        k ≤ Module.finrank ℂ_[p] (genEigenspace u z k) := by
      intro k hk
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hlt : genEigenspace u z k < genEigenspace u z (k + 1) :=
          lt_of_le_of_ne (genEigenspace_mono u z (Nat.le_succ k)) (hno k (by omega))
        have hfd1 := (hfd_all (k + 1)).1
        have hdim_lt : Module.finrank ℂ_[p] (genEigenspace u z k) <
            Module.finrank ℂ_[p] (genEigenspace u z (k + 1)) :=
          Submodule.finrank_lt_finrank_of_lt hlt
        have := ih (by omega)
        omega
    have hm1 := hstrict (m + 1) le_rfl
    have hle := (hfd_all (m + 1)).2
    omega
  obtain ⟨R, hRm, hRstab⟩ := hex_stab
  have hstab_all : ∀ k : ℕ, m ≤ k → genEigenspace u z k = genEigenspace u z m := by
    intro k hk
    rw [genEigenspace_stabilize u z hRstab k (hRm.trans hk),
      genEigenspace_stabilize u z hRstab m hRm]
  have hfd_m : FiniteDimensional ℂ_[p] (genEigenspace u z m) := (hfd_all m).1
  have hle_m : Module.finrank ℂ_[p] (genEigenspace u z m) ≤ m := (hfd_all m).2
  refine ⟨hfd_m, ?_, hstab_all⟩
  by_contra hne_d
  have hlt_m : Module.finrank ℂ_[p] (genEigenspace u z m) < m := lt_of_le_of_ne hle_m hne_d
  obtain ⟨P, _, hP_mem, hP_fix, hu₂_nuc, hfac⟩ :=
    exists_fredholmDet_factor_of_invariant hu (genEigenspace u z m)
      (fun _ hx => u_mem_genEigenspace u z m hx) hz (fun _ hx => hx)
  let d := Module.finrank ℂ_[p] (genEigenspace u z m)
  let Q := ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w) - P
  let u₂ := Q.comp (u.comp Q)
  have heq : oneSubInvX z ^ d * fredholmDet u₂ = oneSubInvX z ^ m * PowerSeries.mk h :=
    hfac.symm.trans hdet
  have hpow : oneSubInvX z ^ m = oneSubInvX z ^ d * oneSubInvX z ^ (m - d) := by
    rw [← pow_add, Nat.add_sub_of_le hlt_m.le]
  rw [hpow, mul_assoc] at heq
  have hcancel := mul_left_cancel₀ (pow_ne_zero d (oneSubInvX_ne_zero z)) heq
  have hpos : ∃ k : ℕ, m - d = k + 1 := ⟨m - d - 1, by omega⟩
  obtain ⟨k, hk⟩ := hpos
  rw [hk] at hcancel
  have hu₂_zero : evalEntire (fredholmCoeff u₂) (z⁻¹)⁻¹ = 0 := by
    rw [inv_inv]
    have hmk : PowerSeries.mk (fun j => PowerSeries.coeff j (oneSubInvX z ^ (k + 1))) =
        oneSubInvX z ^ (k + 1) := by ext j; rw [PowerSeries.coeff_mk]
    have hcoeff : fredholmCoeff u₂ = fun n => PowerSeries.coeff n
        (PowerSeries.mk (fun j => PowerSeries.coeff j (oneSubInvX z ^ (k + 1))) *
          PowerSeries.mk h) := by
      ext n
      rw [hmk, ← hcancel, coeff_fredholmDet]
    rw [hcoeff, evalEntire_mul (isPadicEntire_coeff_oneSubInvX_pow z (k + 1)) hh z,
      evalEntire_coeff_oneSubInvX_pow_succ hz k, zero_mul]
  obtain ⟨y, hy_ne, hy_eig⟩ :=
    exists_eigenvector_of_evalEntire_fredholmDet_eq_zero hu₂_nuc (inv_ne_zero hz) hu₂_zero
  have hzy : z • u₂ y = y := by
    rw [hy_eig, smul_smul, mul_inv_cancel₀ hz, one_smul]
  have hPy : P y = 0 := by
    have hPQ : P (Q (u (Q y))) = 0 := by
      change P (u (Q y) - P (u (Q y))) = 0
      rw [map_sub, hP_fix (P (u (Q y))) (hP_mem _), sub_self]
    rw [← hzy, map_smul]
    change z • P (Q (u (Q y))) = 0
    rw [hPQ, smul_zero]
  have hQy : Q y = y := by
    simp only [Q, sub_apply, ContinuousLinearMap.id_apply, hPy, sub_zero]
  let T := ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w) - z • u
  have hQ_step : Q (T y) = 0 := by
    simp only [T, sub_apply, ContinuousLinearMap.id_apply, smul_apply, map_sub, map_smul, hQy]
    have : Q (u y) = u₂ y := by
      change Q (u y) = Q (u (Q y))
      rw [hQy]
    rw [this, hzy, sub_self]
  have hstep_mem : T y ∈ genEigenspace u z m := by
    have hP_eq : T y = P (T y) := by
      have hq : T y - P (T y) = 0 := hQ_step
      exact sub_eq_zero.mp hq
    rw [hP_eq]
    exact hP_mem _
  have hy_mem1 : y ∈ genEigenspace u z (m + 1) := by
    rw [mem_genEigenspace]
    have hstep : (T ^ (m + 1)) y = (T ^ m) (T y) := by
      rw [pow_succ]; rfl
    change (T ^ (m + 1)) y = 0
    rw [hstep]
    exact hstep_mem
  rw [hstab_all (m + 1) (Nat.le_succ m)] at hy_mem1
  have hy0 : y = 0 := by rw [← hP_fix y hy_mem1, hPy]
  exact hy_ne hy0

/-- Intertwining eigenvector theorem: if `u` is nuclear, `L` is any `ℂ_[p]`-linear map satisfying
`u (L v) = q • L (u v)`, and
`P.toPowerSeries * fredholmDet (q • u) = Q.toPowerSeries * fredholmDet u` with
`Q.eval z₀ = 0`, `P.eval z₀ ≠ 0`, `q ≠ 0`, `z₀ ≠ 0`, then there exists a nonzero vector
`v ∈ ker L` which is an eigenvector of `u` with eigenvalue `(q * z₀)⁻¹`. -/
theorem exists_intertwining_eigenvector_of_poly_mul_fredholmDet_eq
    {I : Type*} [DecidableEq I] {w : I → PosReal}
    {u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w} (hu : IsNuclear u)
    (L : WeightedC0 p I w →ₗ[ℂ_[p]] WeightedC0 p I w)
    {q z₀ : ℂ_[p]} (hq : q ≠ 0) (hz₀ : z₀ ≠ 0)
    (hinter : ∀ v, u (L v) = q • L (u v))
    {P Q : Polynomial ℂ_[p]} (hP : P.eval z₀ ≠ 0) (hQ : Q.eval z₀ = 0)
    (hrel : P.toPowerSeries * fredholmDet (q • u) = Q.toPowerSeries * fredholmDet u) :
    ∃ v : WeightedC0 p I w, v ≠ 0 ∧ L v = 0 ∧ u v = (q * z₀)⁻¹ • v := by
  classical
  have hg_ent := hu.isPadicEntire_fredholmCoeff
  have hg0 : fredholmCoeff u 0 = 1 := fredholmCoeff_zero u
  obtain ⟨m₁, h₁, hh₁, _, hne₁, heq₁⟩ := exists_vanishingOrder hg_ent hg0 hz₀
  obtain ⟨m₂, h₂, hh₂, _, hne₂, heq₂⟩ :=
    exists_vanishingOrder hg_ent hg0 (mul_ne_zero hq hz₀)
  have hmk : PowerSeries.mk (fredholmCoeff u) = fredholmDet u := by
    ext n; rw [PowerSeries.coeff_mk, coeff_fredholmDet]
  have hrel' : P.toPowerSeries * PowerSeries.rescale q (PowerSeries.mk (fredholmCoeff u)) =
      Q.toPowerSeries * PowerSeries.mk (fredholmCoeff u) := by
    rw [hmk, ← fredholmDet_smul q u]
    exact hrel
  have hm_lt : m₁ < m₂ :=
    vanishingOrder_lt_of_poly_mul_eq hh₁ hh₂ hq hz₀ hne₁ hne₂ heq₁ heq₂ hP hQ hrel'
  have hdet₁ : fredholmDet u = oneSubInvX z₀ ^ m₁ * PowerSeries.mk h₁ := by
    rw [← hmk]; exact heq₁
  have hdet₂ : fredholmDet u = oneSubInvX (q * z₀) ^ m₂ * PowerSeries.mk h₂ := by
    rw [← hmk]; exact heq₂
  obtain ⟨hfd₁, hfin₁, hstab₁⟩ :=
    finrank_genEigenspace_eq_vanishingOrder hu hz₀ hh₁ hne₁ hdet₁
  obtain ⟨hfd₂, hfin₂, _⟩ :=
    finrank_genEigenspace_eq_vanishingOrder hu (mul_ne_zero hq hz₀) hh₂ hne₂ hdet₂
  let idW := ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w)
  have hL_pow : ∀ k : ℕ, ∀ v : WeightedC0 p I w,
      ((idW - z₀ • u) ^ k) (L v) = L (((idW - (q * z₀) • u) ^ k) v) := by
    intro k
    induction k with
    | zero => intro v; rfl
    | succ k ih =>
      intro v
      rw [pow_succ', pow_succ']
      change (idW - z₀ • u) (((idW - z₀ • u) ^ k) (L v)) =
        L ((idW - (q * z₀) • u) (((idW - (q * z₀) • u) ^ k) v))
      rw [ih]
      set x := ((idW - (q * z₀) • u) ^ k) v
      simp only [sub_apply, idW, ContinuousLinearMap.id_apply, smul_apply, map_sub, map_smul,
        hinter x, smul_smul]
      rw [mul_comm z₀ q]
  let Lres : genEigenspace u (q * z₀) m₂ →ₗ[ℂ_[p]] genEigenspace u z₀ m₁ :=
    { toFun := fun v =>
        ⟨L v.val, by
          rw [← hstab₁ m₂ hm_lt.le, mem_genEigenspace]
          refine (hL_pow m₂ v.val).trans ?_
          have hv2 :
              ((ContinuousLinearMap.id ℂ_[p] (WeightedC0 p I w) - (q * z₀) • u) ^ m₂) v.val = 0 :=
            mem_genEigenspace.mp v.property
          rw [hv2, map_zero]⟩
      map_add' := fun x y => Subtype.ext (map_add L x.val y.val)
      map_smul' := fun c x => Subtype.ext (map_smul L c x.val) }
  have hnot_inj : ¬ Function.Injective Lres := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [hfin₁, hfin₂] at hle
    omega
  have hker_ne : LinearMap.ker Lres ≠ ⊥ := by
    intro hbot
    exact hnot_inj (LinearMap.ker_eq_bot.mp hbot)
  obtain ⟨v₀, hv₀_ker, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hLv₀ : L v₀.val = 0 := congrArg Subtype.val hv₀_ker
  have hv₀_val_ne : v₀.val ≠ 0 := fun h => hv₀_ne (Subtype.ext h)
  let T : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w := idW - (q * z₀) • u
  have hTm₂ : (T ^ m₂) v₀.val = 0 := v₀.property
  let S : Finset ℕ := (Finset.range m₂).filter fun k => (T ^ k) v₀.val ≠ 0
  have h0S : 0 ∈ S := by
    rw [Finset.mem_filter, Finset.mem_range, pow_zero]
    exact ⟨by omega, hv₀_val_ne⟩
  let k : ℕ := S.max' ⟨0, h0S⟩
  have hkS : k ∈ S := Finset.max'_mem S ⟨0, h0S⟩
  have hk_lt : k < m₂ := Finset.mem_range.mp (Finset.mem_filter.mp hkS).1
  have hTk_ne : (T ^ k) v₀.val ≠ 0 := (Finset.mem_filter.mp hkS).2
  have hTk1_zero : (T ^ (k + 1)) v₀.val = 0 := by
    by_cases hkm : k + 1 < m₂
    · by_contra hne
      have hmem : k + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkm, hne⟩
      have hle := Finset.le_max' S (k + 1) hmem
      omega
    · have heq : k + 1 = m₂ := by omega
      rw [heq]; exact hTm₂
  let v : WeightedC0 p I w := (T ^ k) v₀.val
  refine ⟨v, hTk_ne, ?_, ?_⟩
  · have h1 := hL_pow k v₀.val
    rw [hLv₀, map_zero] at h1
    exact h1.symm
  · have hTv : T v = 0 := by
      have : T v = (T ^ (k + 1)) v₀.val := by rw [pow_succ']; rfl
      rw [this]; exact hTk1_zero
    have hsub : v - (q * z₀) • u v = 0 := hTv
    have heq : (q * z₀) • u v = v := (sub_eq_zero.mp hsub).symm
    calc
      u v = ((q * z₀)⁻¹ * (q * z₀)) • u v := by
        rw [inv_mul_cancel₀ (mul_ne_zero hq hz₀), one_smul]
      _ = (q * z₀)⁻¹ • ((q * z₀) • u v) := mul_smul _ _ _
      _ = (q * z₀)⁻¹ • v := by rw [heq]

end RieszAndIntertwining

end Dwork

end
