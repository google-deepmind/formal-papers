module

public import PaperLib.LinearAlgebra.NonnegativeTensor.Digraph

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Perron–Frobenius Theory for Weakly Irreducible Nonnegative Hypermatrices

Layer 3 spectral theory for general (possibly non-symmetric) weakly irreducible nonnegative
order-`r` hypermatrices (`Hypermatrix r V ℝ`) built on
`PaperLib.LinearAlgebra.NonnegativeTensor.Digraph` and `TauCeti`'s Brouwer fixed-point theorem:

1. **General Collatz–Wielandt spectral radius characterization**:
   without symmetry or weak irreducibility, any nonnegative hypermatrix `A` of order `1 ≤ r`
   entrywise bounded by `B` with strictly positive eigenpair `(μ, y)` satisfies
   `A.spectralRadius ≤ μ`
   (`Hypermatrix.spectralRadius_le_of_le_of_isEigenvector_of_mem_posOrthant`),
   and every strictly positive eigenpair `(μ, x)` of a nonnegative hypermatrix `A` (`1 ≤ r`)
   satisfies `μ = A.spectralRadius`
   (`Hypermatrix.eq_spectralRadius_of_isNonneg_of_isEigenvector_of_mem_posOrthant`).
2. **Positive hypermatrix Perron–Frobenius via Brouwer's fixed-point theorem**:
   applying `TauCeti.brouwerFixedPoint_compactConvex_continuousOn` to the normalized contraction
   map `T x i = g x i / ∑ v, g x v` with `g x i = (contract A x i) ^ (1 / (r - 1))` on the
   standard simplex `Δ` produces a strictly positive eigenpair `(μ, x)` with `0 < μ` and
   `∑ i, x i = 1` (`Hypermatrix.exists_isEigenvector_pos_of_pos`).
3. **Friedland–Gaubert–Han Perron–Frobenius theorem**:
   approximating a nonnegative weakly irreducible hypermatrix `A` (`2 ≤ r`) by
   `perturbAllOnes A ε_n` (`ε_n = 1 / (n + 1)`), extracting a convergent subsequence
   `(x_{φ k}, μ_{φ k}) → (x, μ)`, and
   propagating lower bounds along shortest directed paths in `A.digraph` via
   `isStronglyConnected_digraph_iff_isWeaklyIrreducible` proves existence, strict positivity,
   unit-sphere uniqueness, scaling uniqueness, and positivity of `A.spectralRadius` on nontrivial
   vertex types without any symmetry hypothesis.
4. **Non-vacuity and sharpness witnesses**:
   exact spectral radius `1` and `perronEigenvector = uniformVec 3 (Fin 3)` for the non-symmetric
   order-`3` weakly irreducible tensor `cyclicFinThree`, and a sharpness witness on
   `unitTensor 2 (Fin 2)` showing failure of positive eigenvector proportionality without weak
   irreducibility.

## Main declarations

* `Hypermatrix.spectralRadius_le_of_le_of_isEigenvector_of_mem_posOrthant`,
  `Hypermatrix.eq_spectralRadius_of_isNonneg_of_isEigenvector_of_mem_posOrthant`.
* `Hypermatrix.exists_isEigenvector_pos_of_pos`.
* `Hypermatrix.exists_isEigenvector_spectralRadius_mem_posOrthant`,
  `Hypermatrix.perronEigenvector`, `Hypermatrix.perronEigenvector_def`,
  `Hypermatrix.perronEigenvector_mem_unitSphereNonneg`,
  `Hypermatrix.perronEigenvector_mem_posOrthant`,
  `Hypermatrix.isEigenvector_perronEigenvector`,
  `Hypermatrix.isEigenvalue_spectralRadius_of_isWeaklyIrreducible`,
  `Hypermatrix.eq_perronEigenvector_of_isEigenvector_of_mem_unitSphereNonneg`,
  `Hypermatrix.existsUnique_isEigenvector_unitSphereNonneg_posOrthant_of_isWeaklyIrreducible`,
  `Hypermatrix.exists_pos_smul_perronEigenvector_of_isEigenvector_of_mem_posOrthant`,
  `Hypermatrix.IsWeaklyIrreducible.spectralRadius_pos`.
* `Hypermatrix.isEigenvector_cyclicFinThree_one`,
  `Hypermatrix.spectralRadius_cyclicFinThree`,
  `Hypermatrix.perronEigenvector_cyclicFinThree`,
  `Hypermatrix.exists_nonproportional_pos_eigenvectors_unitTensor_fin_two`.

## References

* Lizhu Sun, Baodong Zheng, Yimin Wei, Changjiang Bu, *Characterizations of the spectral radius
  of nonnegative weakly irreducible tensors via digraph*, arXiv:1507.07460 (2015) (source
  licensed under CC0 1.0).
-/

@[expose] public section

namespace Hypermatrix

private lemma prod_le_prod_of_nonneg_aux {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma normalize_mem_unitSphereNonneg_aux {r : ℕ} {V : Type*} [Fintype V] (hr : 1 ≤ r)
    {y : V → ℝ} (hy : y ∈ nonnegOrthant V) (hsum : 0 < ∑ i : V, y i ^ r) :
    ((∑ i : V, y i ^ r) ^ (-(1 : ℝ) / (r : ℝ))) • y ∈ unitSphereNonneg r V := by
  set S : ℝ := ∑ i : V, y i ^ r
  have hc : 0 < S ^ (-(1 : ℝ) / (r : ℝ)) := Real.rpow_pos_of_pos hsum _
  refine mem_unitSphereNonneg.mpr ⟨fun i ↦ mul_nonneg hc.le (hy i), ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hsum.le,
    div_mul_cancel₀ (-1) (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_neg_one,
    inv_mul_cancel₀ hsum.ne']

private lemma isCompact_simplex (V : Type*) [Fintype V] :
    IsCompact { x : V → ℝ | (∀ i : V, 0 ≤ x i) ∧ ∑ i : V, x i = 1 } := by
  let Δ : Set (V → ℝ) := { x : V → ℝ | (∀ i : V, 0 ≤ x i) ∧ ∑ i : V, x i = 1 }
  have hΔ_closed : IsClosed Δ := by
    have hset : Δ = (⋂ i : V, { x : V → ℝ | 0 ≤ x i }) ∩
        { x : V → ℝ | ∑ i : V, x i = 1 } := by
      ext x
      simp [Δ]
    rw [hset]
    exact IsClosed.inter
      (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i))
      (isClosed_eq (by fun_prop) continuous_const)
  have hΔ_sub : Δ ⊆ Set.pi Set.univ fun _ : V ↦ Set.Icc (0 : ℝ) 1 := fun x hx i _ ↦
    ⟨hx.1 i, (Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)).trans_eq hx.2⟩
  exact IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ : V ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1))
    hΔ_closed hΔ_sub

private lemma sum_pow_pos_of_mem_posOrthant {r : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    {x : V → ℝ} (hx_pos : x ∈ posOrthant V) : 0 < ∑ i : V, x i ^ r := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  exact lt_of_lt_of_le (pow_pos ((mem_posOrthant.mp hx_pos) v₀) r)
    (Finset.single_le_sum (fun j _ ↦ pow_nonneg ((mem_posOrthant.mp hx_pos) j).le r)
      (Finset.mem_univ v₀))

/-! ### Section 1: General Collatz–Wielandt spectral radius characterization -/

section CollatzWielandtGeneral
variable {r : ℕ} {V : Type*} [Fintype V]

private lemma norm_mul_pow_le_contract (hr : 1 ≤ r) {A : Hypermatrix r V ℝ} (hA : A.IsNonneg)
    {ν : ℂ} {z : V → ℂ} (hz : IsEigenvector (R := ℂ) (toComplex A) ν z) (i : V) :
    ‖ν‖ * ‖z i‖ ^ (r - 1) ≤ contract A (fun j ↦ ‖z j‖) i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have heq := congrFun ((isEigenvector_iff _ _ _).mp hz).2 i
  simp only [Nat.add_sub_cancel, contract_apply_succ, toComplex_apply, Pi.smul_apply,
    smul_eq_mul, powVec_apply] at heq ⊢
  rw [← norm_pow, ← norm_mul, ← heq]
  calc ‖∑ m : Fin k → V, (A (Fin.cons i m) : ℂ) * ∏ j : Fin k, z (m j)‖
      ≤ ∑ m : Fin k → V, ‖(A (Fin.cons i m) : ℂ) * ∏ j : Fin k, z (m j)‖ := norm_sum_le _ _
    _ = ∑ m : Fin k → V, A (Fin.cons i m) * ∏ j : Fin k, ‖z (m j)‖ :=
        Finset.sum_congr rfl fun m _ ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hA _), norm_prod]

/-- **General Collatz–Wielandt spectral radius upper bound**: for `1 ≤ r`, if `0 ≤ A ≤ B`
entrywise and `B` admits a strictly positive eigenvector `y ∈ posOrthant V` with eigenvalue `μ`,
then `A.spectralRadius ≤ μ` (without symmetry or weak irreducibility). -/
theorem spectralRadius_le_of_le_of_isEigenvector_of_mem_posOrthant (hr : 1 ≤ r)
    {A B : Hypermatrix r V ℝ} (hA : A.IsNonneg) (hAB : ∀ m, A m ≤ B m)
    {μ : ℝ} {y : V → ℝ} (hy_pos : y ∈ posOrthant V) (hy : B.IsEigenvector μ y) :
    A.spectralRadius ≤ μ := by
  have hB : B.IsNonneg := fun m ↦ (hA m).trans (hAB m)
  have hy_nonneg : y ∈ nonnegOrthant V := posOrthant_subset_nonnegOrthant V hy_pos
  have hy_ne : y ≠ 0 := ((isEigenvector_iff _ _ _).mp hy).1
  have hμ_nonneg : 0 ≤ μ := by
    by_contra hlt
    push Not at hlt
    have hex : ∃ i₀ : V, y i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hy_ne (funext hall)
    obtain ⟨i₀, -⟩ := hex
    have hi₀_pos : 0 < y i₀ := (mem_posOrthant.mp hy_pos) i₀
    have heq := congrFun ((isEigenvector_iff _ _ _).mp hy).2 i₀
    simp only [Pi.smul_apply, smul_eq_mul, powVec_apply] at heq
    have h0 : 0 ≤ contract B y i₀ := contract_nonneg hB hy_nonneg i₀
    have hneg : μ * y i₀ ^ (r - 1) < 0 := mul_neg_of_neg_of_pos hlt (pow_pos hi₀_pos _)
    linarith
  rw [spectralRadius_def]
  refine Real.sSup_le ?_ hμ_nonneg
  rintro _ ⟨ν, ⟨z, hz⟩, rfl⟩
  have hz_ne : z ≠ 0 := ((isEigenvector_iff _ _ _).mp hz).1
  have ha_ne : (fun j : V ↦ ‖z j‖) ≠ 0 := fun h0 ↦
    hz_ne (funext fun j ↦ norm_eq_zero.mp (congrFun h0 j))
  have ha_nonneg : (fun j : V ↦ ‖z j‖) ∈ nonnegOrthant V :=
    mem_nonnegOrthant.mpr fun j ↦ norm_nonneg (z j)
  refine ge_of_isEigenvector_of_le_contract_of_mem_posOrthant hr hB hy_pos hy
    ha_nonneg ha_ne fun i ↦ ?_
  exact (norm_mul_pow_le_contract hr hA hz i).trans
    (contract_mono hAB (fun j ↦ norm_nonneg (z j)) i)

/-- **General Collatz–Wielandt spectral radius equality**: every strictly positive eigenvector
`x ∈ posOrthant V` of an arbitrary entrywise nonnegative order-`r` (`1 ≤ r`) hypermatrix `A`
corresponds to the eigenvalue `A.spectralRadius` (without symmetry or weak irreducibility). -/
theorem eq_spectralRadius_of_isNonneg_of_isEigenvector_of_mem_posOrthant (hr : 1 ≤ r)
    {A : Hypermatrix r V ℝ} (hA : A.IsNonneg) {μ : ℝ} {x : V → ℝ}
    (hx_pos : x ∈ posOrthant V) (hx : A.IsEigenvector μ x) : μ = A.spectralRadius :=
  le_antisymm
    ((le_abs_self μ).trans (abs_le_spectralRadius hr hx.isEigenvalue))
    (spectralRadius_le_of_le_of_isEigenvector_of_mem_posOrthant hr hA
      (fun _ ↦ le_rfl) hx_pos hx)

end CollatzWielandtGeneral

/-! ### Section 2: Strictly positive hypermatrices via Brouwer's fixed-point theorem -/

section PositiveBrouwer
variable {r : ℕ} {V : Type*} [Fintype V]

private lemma continuous_contract (A : Hypermatrix r V ℝ) (i : V) :
    Continuous (fun x : V → ℝ ↦ contract A x i) := by
  cases r with
  | zero =>
    simp only [contract_zero_order, Pi.zero_apply]
    exact continuous_const
  | succ k =>
    simp_rw [contract_apply_succ]
    fun_prop

/-- **Brouwer Perron–Frobenius theorem for entrywise strictly positive hypermatrices**: for `2 ≤ r`
and `[Nonempty V]`, every entrywise strictly positive order-`r` hypermatrix admits a strictly
positive `ℓ_1`-normalized eigenvector `x ∈ posOrthant V` (`∑ i, x i = 1`) with strictly positive
eigenvalue `μ > 0`. -/
theorem exists_isEigenvector_pos_of_pos [Nonempty V] (hr : 2 ≤ r)
    {A : Hypermatrix r V ℝ} (hpos : ∀ m : Fin r → V, 0 < A m) :
    ∃ μ : ℝ, 0 < μ ∧ ∃ x ∈ posOrthant V, (∑ i : V, x i = 1) ∧ A.IsEigenvector μ x := by
  let Δ : Set (V → ℝ) := { x : V → ℝ | (∀ i : V, 0 ≤ x i) ∧ ∑ i : V, x i = 1 }
  have hΔ_compact : IsCompact Δ := isCompact_simplex V
  have hΔ_convex : Convex ℝ Δ := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2, hy.2, mul_one]
    exact hab
  have hΔ_nonempty : Δ.Nonempty := by
    have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    refine ⟨fun _ ↦ (Fintype.card V : ℝ)⁻¹, fun _ ↦ inv_nonneg.mpr hcard.le, ?_⟩
    simp [Finset.sum_const, nsmul_eq_mul]
  have hΔ_fd : FiniteDimensional ℝ (Submodule.span ℝ Δ) := inferInstance
  have hk_pos : 0 < r - 1 := by omega
  let p : ℝ := (1 : ℝ) / ((r - 1 : ℕ) : ℝ)
  have hp_pos : 0 < p := one_div_pos.mpr (Nat.cast_pos.mpr hk_pos)
  let g : (V → ℝ) → (V → ℝ) := fun x i ↦ (contract A x i) ^ p
  let T : (V → ℝ) → (V → ℝ) := fun x i ↦ g x i / ∑ v : V, g x v
  have hc_pos : ∀ x ∈ Δ, ∀ i : V, 0 < contract A x i := by
    intro x hx i
    have hx_ne : x ≠ 0 := fun h0 ↦ by
      have hsum := hx.2
      rw [h0] at hsum
      simp at hsum
    have hex : ∃ j₀ : V, x j₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx_ne (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    have hj₀_pos : 0 < x j₀ := lt_of_le_of_ne (hx.1 j₀) hj₀.symm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ r)
    rw [contract_apply_succ]
    let m₀ : Fin k → V := fun _ ↦ j₀
    have hterm : 0 < A (Fin.cons i m₀) * ∏ j : Fin k, x (m₀ j) :=
      mul_pos (hpos _) (Finset.prod_pos fun _ _ ↦ hj₀_pos)
    have hle : A (Fin.cons i m₀) * ∏ j : Fin k, x (m₀ j) ≤
        ∑ m : Fin k → V, A (Fin.cons i m) * ∏ j : Fin k, x (m j) :=
      Finset.single_le_sum (fun m _ ↦ mul_nonneg (hpos _).le
        (Finset.prod_nonneg fun j _ ↦ hx.1 (m j))) (Finset.mem_univ m₀)
    exact lt_of_lt_of_le hterm hle
  have hg_pos : ∀ x ∈ Δ, ∀ i : V, 0 < g x i := fun x hx i ↦
    Real.rpow_pos_of_pos (hc_pos x hx i) p
  have hsum_pos : ∀ x ∈ Δ, 0 < ∑ v : V, g x v := fun x hx ↦ by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    exact lt_of_lt_of_le (hg_pos x hx v₀)
      (Finset.single_le_sum (fun v _ ↦ (hg_pos x hx v).le) (Finset.mem_univ v₀))
  have hT_pos : ∀ x ∈ Δ, ∀ i : V, 0 < T x i := fun x hx i ↦
    div_pos (hg_pos x hx i) (hsum_pos x hx)
  have hT_maps : Set.MapsTo T Δ Δ := fun x hx ↦ ⟨fun i ↦ (hT_pos x hx i).le, by
    simp only [T, ← Finset.sum_div]
    exact div_self (hsum_pos x hx).ne'⟩
  have hg_cont : Continuous g := continuous_pi fun i ↦
    (continuous_contract A i).rpow_const fun _ ↦ Or.inr hp_pos.le
  have hsum_cont : Continuous (fun x : V → ℝ ↦ ∑ v : V, g x v) := by fun_prop
  have hT_cont : ContinuousOn T Δ := continuousOn_pi.mpr fun i ↦
    ((continuous_apply i).comp hg_cont).continuousOn.div hsum_cont.continuousOn
      fun x hx ↦ (hsum_pos x hx).ne'
  obtain ⟨x, hxΔ, hfix⟩ :=
    TauCeti.brouwerFixedPoint_compactConvex_continuousOn hΔ_compact hΔ_convex hΔ_nonempty
      hT_cont hT_maps
  have hx_pos : x ∈ posOrthant V := mem_posOrthant.mpr fun i ↦ by
    rw [← hfix]
    exact hT_pos x hxΔ i
  have hx_ne : x ≠ 0 := fun h0 ↦ by
    have hsum := hxΔ.2
    rw [h0] at hsum
    simp at hsum
  let S : ℝ := ∑ v : V, g x v
  have hS_pos : 0 < S := hsum_pos x hxΔ
  refine ⟨S ^ (r - 1), pow_pos hS_pos _, x, hx_pos, hxΔ.2,
    (isEigenvector_iff _ _ _).mpr ⟨hx_ne, funext fun i ↦ ?_⟩⟩
  simp only [Pi.smul_apply, smul_eq_mul, powVec_apply]
  have hgi : g x i = S * x i := by
    have hTi : T x i = x i := congrFun hfix i
    exact (div_eq_iff hS_pos.ne').mp hTi |>.trans (mul_comm _ S)
  have hpow : (g x i) ^ (r - 1) = contract A x i := by
    dsimp only [g]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hc_pos x hxΔ i).le]
    rw [show p * ((r - 1 : ℕ) : ℝ) = 1 from
      one_div_mul_cancel (Nat.cast_ne_zero.mpr hk_pos.ne')]
    exact Real.rpow_one _
  calc contract A x i = (g x i) ^ (r - 1) := hpow.symm
    _ = (S * x i) ^ (r - 1) := by rw [hgi]
    _ = S ^ (r - 1) * x i ^ (r - 1) := mul_pow _ _ _

end PositiveBrouwer

/-! ### Section 3: Friedland–Gaubert–Han Perron–Frobenius theorem -/

section DigraphHelpers
variable {V : Type*}

private lemma arrowWalk_exists_head_adj {D : Digraph V} {u b : V}
    (p : TauCeti.ArrowWalk D.AdjHom u b) (hp : 0 < p.length) :
    ∃ w : V, D.Adj u w ∧ ∃ q : TauCeti.ArrowWalk D.AdjHom w b, q.length + 1 = p.length := by
  induction p with
  | nil => simp at hp
  | @cons x _ q e ih =>
    by_cases hq : TauCeti.ArrowWalk.length q = 0
    · have hux : u = x := @Quiver.Path.eq_of_length_zero V ⟨D.AdjHom⟩ u x q hq
      refine ⟨_, hux ▸ e.down, TauCeti.ArrowWalk.nil _, ?_⟩
      change 0 + 1 = TauCeti.ArrowWalk.length q + 1
      rw [hq]
    · obtain ⟨w, hadj, q', hlen⟩ := ih (Nat.pos_of_ne_zero hq)
      refine ⟨w, hadj, q'.cons e, ?_⟩
      change q'.length + 1 + 1 = TauCeti.ArrowWalk.length q + 1
      omega

private lemma exists_adj_edist_le_of_edist_eq_succ {D : Digraph V} {u b : V} {d : ℕ}
    (h : D.edist u b = ((d + 1 : ℕ) : ℕ∞)) :
    ∃ w : V, D.Adj u w ∧ D.edist w b ≤ (d : ℕ∞) := by
  obtain ⟨p, _, hp⟩ := Digraph.exists_isPath_length_eq_of_edist_eq_coe h
  obtain ⟨w, hadj, q, hq⟩ := arrowWalk_exists_head_adj p (by omega)
  refine ⟨w, hadj, (Digraph.edist_le_length q).trans ?_⟩
  exact_mod_cast (by omega : q.length ≤ d)

end DigraphHelpers

section WeaklyIrreduciblePF
variable {r : ℕ} {V : Type*} [Fintype V]

private lemma coord_lower_step_of_adj [Nonempty V] (hr : 2 ≤ r) {A : Hypermatrix r V ℝ}
    (hA : A.IsNonneg) {M : ℝ} (hM_pos : 0 < M) {v w : V} (hadj : A.digraph.Adj v w) :
    ∃ a : ℝ, 0 < a ∧ ∀ (y : V → ℝ), (∀ u, 0 < y u) →
      (contract A y v ≤ M * y v ^ (r - 1)) →
      let m := Finset.univ.inf' Finset.univ_nonempty y
      a * y w ^ ((1 : ℝ) / ((r - 1 : ℕ) : ℝ)) * m ^ (1 - (1 : ℝ) / ((r - 1 : ℕ) : ℝ)) ≤ y v := by
  obtain ⟨m₀, hm₀_pos, ⟨h0, hm₀0⟩, ⟨s, hs1, hms⟩⟩ :=
    (digraph_adj_iff_pos hA v w).mp hadj
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ r)
  have hk_pos : 0 < k := by omega
  have hp_pos : (0 : ℝ) < (1 : ℝ) / (k : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hk_pos)
  let a : ℝ := (A m₀ / M) ^ ((1 : ℝ) / (k : ℝ))
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (div_pos hm₀_pos hM_pos) _
  refine ⟨a, ha_pos, fun y hy_pos hcon ↦ ?_⟩
  dsimp only
  set m : ℝ := Finset.univ.inf' Finset.univ_nonempty y
  have hm_pos : 0 < m := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun u _ ↦ hy_pos u
  have hm_le : ∀ u : V, m ≤ y u := fun u ↦ Finset.inf'_le y (Finset.mem_univ u)
  subst hk
  simp only [Nat.add_sub_cancel] at hcon ⊢
  let s₀ : Fin k := ⟨s.val - 1, by omega⟩
  let t₀ : Fin k → V := Fin.tail m₀
  have hm₀_eq : Fin.cons v t₀ = m₀ := by
    have hv : m₀ 0 = v := hm₀0
    exact hv ▸ Fin.cons_self_tail m₀
  have ht₀s₀ : t₀ s₀ = w := by
    have hs_eq : s₀.succ = s := Fin.ext (by simp [s₀]; omega)
    simpa [t₀, Fin.tail, hs_eq] using hms
  have hprod_ge : y w * m ^ (k - 1) ≤ ∏ j : Fin k, y (t₀ j) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀), ht₀s₀]
    refine mul_le_mul_of_nonneg_left ?_ (hy_pos w).le
    have hcard : (Finset.univ.erase s₀ : Finset (Fin k)).card = k - 1 := by
      simp [Finset.card_erase_of_mem]
    calc m ^ (k - 1) = ∏ _j ∈ Finset.univ.erase s₀, m := by
          rw [Finset.prod_const, hcard]
      _ ≤ ∏ j ∈ Finset.univ.erase s₀, y (t₀ j) :=
          prod_le_prod_of_nonneg_aux (fun _ _ ↦ hm_pos.le) fun j _ ↦ hm_le (t₀ j)
  have hsingle : A m₀ * (y w * m ^ (k - 1)) ≤ contract A y v := by
    rw [contract_apply_succ]
    calc A m₀ * (y w * m ^ (k - 1)) ≤ A (Fin.cons v t₀) * ∏ j : Fin k, y (t₀ j) := by
          rw [hm₀_eq]
          exact mul_le_mul_of_nonneg_left hprod_ge hm₀_pos.le
      _ ≤ ∑ t : Fin k → V, A (Fin.cons v t) * ∏ j : Fin k, y (t j) :=
          Finset.single_le_sum (fun t _ ↦ mul_nonneg (hA _)
            (Finset.prod_nonneg fun j _ ↦ (hy_pos (t j)).le)) (Finset.mem_univ t₀)
  have hdiv : (A m₀ / M) * (y w * m ^ (k - 1)) ≤ y v ^ k := by
    have hleM : A m₀ * (y w * m ^ (k - 1)) ≤ M * y v ^ k := hsingle.trans hcon
    rw [div_mul_eq_mul_div, div_le_iff₀ hM_pos]
    linarith
  have hrpow := Real.rpow_le_rpow (mul_nonneg (div_pos hm₀_pos hM_pos).le
    (mul_nonneg (hy_pos w).le (pow_nonneg hm_pos.le _))) hdiv hp_pos.le
  have hyvk : (y v ^ k) ^ ((1 : ℝ) / (k : ℝ)) = y v := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hy_pos v).le,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr hk_pos.ne'), Real.rpow_one]
  have hmlhs : ((A m₀ / M) * (y w * m ^ (k - 1))) ^ ((1 : ℝ) / (k : ℝ)) =
      a * y w ^ ((1 : ℝ) / (k : ℝ)) * m ^ (1 - (1 : ℝ) / (k : ℝ)) := by
    rw [Real.mul_rpow (div_pos hm₀_pos hM_pos).le
        (mul_nonneg (hy_pos w).le (pow_nonneg hm_pos.le _)),
      Real.mul_rpow (hy_pos w).le (pow_nonneg hm_pos.le _),
      ← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
    have hexp : ((k - 1 : ℕ) : ℝ) * ((1 : ℝ) / (k : ℝ)) = 1 - (1 : ℝ) / (k : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
      field_simp
    rw [hexp, mul_assoc]
  rw [hyvk, hmlhs] at hrpow
  exact hrpow

private lemma coord_lower_bound_edist_le [Nonempty V] (hr : 2 ≤ r) {A : Hypermatrix r V ℝ}
    (hA : A.IsNonneg) {N₀ : ℕ} {x : ℕ → V → ℝ} {M c₀ : ℝ} (hM_pos : 0 < M) (hc₀_pos : 0 < c₀)
    (hx_pos : ∀ t v, 0 < x t v) (hx_le_one : ∀ t v, x t v ≤ 1)
    (hcon : ∀ t i, contract A (x t) i ≤ M * x t i ^ (r - 1))
    {j₀ : V} (hj₀ : ∀ t ≥ N₀, c₀ ≤ x t j₀) :
    ∀ (d : ℕ) (v : V), A.digraph.edist v j₀ ≤ (d : ℕ∞) →
      ∃ K : ℝ, 0 < K ∧ ∀ t ≥ N₀,
        K * (Finset.univ.inf' Finset.univ_nonempty (x t)) ^
          (1 - ((1 : ℝ) / ((r - 1 : ℕ) : ℝ)) ^ d) ≤ x t v := by
  let p : ℝ := (1 : ℝ) / ((r - 1 : ℕ) : ℝ)
  have hk_pos : 0 < r - 1 := by omega
  have hp_pos : 0 < p := one_div_pos.mpr (Nat.cast_pos.mpr hk_pos)
  have hp_le_one : p ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ r - 1)) (Nat.cast_nonneg _)
  intro d
  induction d with
  | zero =>
    intro v hv
    have hv0 : A.digraph.edist v j₀ = 0 := le_antisymm hv bot_le
    rw [Digraph.edist_eq_zero_iff] at hv0
    subst hv0
    refine ⟨c₀, hc₀_pos, fun t ht ↦ ?_⟩
    simpa [p] using hj₀ t ht
  | succ d ih =>
    intro v hv
    rcases lt_or_eq_of_le hv with hlt | heq
    · have hle : A.digraph.edist v j₀ ≤ (d : ℕ∞) := Order.le_of_lt_add_one hlt
      obtain ⟨K, hK_pos, hK⟩ := ih v hle
      refine ⟨K, hK_pos, fun t ht ↦ ?_⟩
      set m : ℝ := Finset.univ.inf' Finset.univ_nonempty (x t)
      have hm_pos : 0 < m := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun u _ ↦ hx_pos t u
      have hm_le_one : m ≤ 1 :=
        (Finset.inf'_le (x t) (Finset.mem_univ j₀)).trans (hx_le_one t j₀)
      have hexp : 1 - p ^ d ≤ 1 - p ^ (d + 1) := by
        have hpow : p ^ (d + 1) ≤ p ^ d := pow_le_pow_of_le_one hp_pos.le hp_le_one (Nat.le_succ d)
        linarith
      have hm_pow : m ^ (1 - p ^ (d + 1)) ≤ m ^ (1 - p ^ d) :=
        Real.rpow_le_rpow_of_exponent_ge hm_pos hm_le_one hexp
      exact (mul_le_mul_of_nonneg_left hm_pow hK_pos.le).trans (hK t ht)
    · obtain ⟨w, hadj, hw⟩ := exists_adj_edist_le_of_edist_eq_succ heq
      obtain ⟨Kw, hKw_pos, hKw⟩ := ih w hw
      obtain ⟨a, ha_pos, ha⟩ := coord_lower_step_of_adj hr hA hM_pos hadj
      refine ⟨a * Kw ^ p, mul_pos ha_pos (Real.rpow_pos_of_pos hKw_pos p), fun t ht ↦ ?_⟩
      set m : ℝ := Finset.univ.inf' Finset.univ_nonempty (x t)
      have hm_pos : 0 < m := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun u _ ↦ hx_pos t u
      have hstep := ha (x t) (hx_pos t) (hcon t v)
      dsimp only at hstep
      have h1 : (Kw * m ^ (1 - p ^ d)) ^ p ≤ (x t w) ^ p :=
        Real.rpow_le_rpow (mul_nonneg hKw_pos.le (Real.rpow_nonneg hm_pos.le _)) (hKw t ht)
          hp_pos.le
      have h2 : a * (Kw * m ^ (1 - p ^ d)) ^ p * m ^ (1 - p) ≤
          a * (x t w) ^ p * m ^ (1 - p) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 ha_pos.le)
          (Real.rpow_nonneg hm_pos.le _)
      have hcalc : a * (Kw * m ^ (1 - p ^ d)) ^ p * m ^ (1 - p) =
          a * Kw ^ p * m ^ (1 - p ^ (d + 1)) := by
        rw [Real.mul_rpow hKw_pos.le (Real.rpow_nonneg hm_pos.le _),
          ← Real.rpow_mul hm_pos.le]
        calc a * (Kw ^ p * m ^ ((1 - p ^ d) * p)) * m ^ (1 - p)
            = a * Kw ^ p * (m ^ ((1 - p ^ d) * p) * m ^ (1 - p)) := by ring
          _ = a * Kw ^ p * m ^ ((1 - p ^ d) * p + (1 - p)) := by rw [← Real.rpow_add hm_pos]
          _ = a * Kw ^ p * m ^ (1 - p ^ (d + 1)) := by
              congr 2; rw [pow_succ]; ring
      exact hcalc ▸ h2.trans hstep

private lemma uniform_lower_bound_of_isWeaklyIrreducible [Nonempty V] (hr : 2 ≤ r)
    {A : Hypermatrix r V ℝ} (hA : A.IsNonneg) (hIrr : A.IsWeaklyIrreducible)
    {N₀ : ℕ} {x : ℕ → V → ℝ} {M c₀ : ℝ} (hM_pos : 0 < M) (hc₀_pos : 0 < c₀)
    (hx_pos : ∀ t v, 0 < x t v) (hx_le_one : ∀ t v, x t v ≤ 1)
    (hcon : ∀ t i, contract A (x t) i ≤ M * x t i ^ (r - 1))
    {j₀ : V} (hj₀ : ∀ t ≥ N₀, c₀ ≤ x t j₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ≥ N₀, ∀ v : V, δ ≤ x t v := by
  let D : ℕ := Finset.univ.sup (fun v : V ↦ (A.digraph.edist v j₀).toNat)
  have hD : ∀ v : V, A.digraph.edist v j₀ ≤ (D : ℕ∞) := fun v ↦ by
    have hne : A.digraph.edist v j₀ ≠ ⊤ := hIrr.edist_digraph_ne_top hr hA v j₀
    rw [← ENat.natCast_toNat hne]
    exact_mod_cast Finset.le_sup (f := fun u : V ↦ (A.digraph.edist u j₀).toNat)
      (Finset.mem_univ v)
  have hexK : ∀ v : V, ∃ Kv : ℝ, 0 < Kv ∧ ∀ t ≥ N₀,
      Kv * (Finset.univ.inf' Finset.univ_nonempty (x t)) ^
        (1 - ((1 : ℝ) / ((r - 1 : ℕ) : ℝ)) ^ D) ≤ x t v := fun v ↦
    coord_lower_bound_edist_le hr hA hM_pos hc₀_pos hx_pos hx_le_one hcon hj₀ D v (hD v)
  let Kv : V → ℝ := fun v ↦ (hexK v).choose
  let K : ℝ := Finset.univ.inf' Finset.univ_nonempty Kv
  have hK_pos : 0 < K :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun v _ ↦ (hexK v).choose_spec.1
  refine ⟨K ^ ((r - 1) ^ D), pow_pos hK_pos _, fun t ht v ↦ ?_⟩
  set m : ℝ := Finset.univ.inf' Finset.univ_nonempty (x t)
  have hm_pos : 0 < m := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun u _ ↦ hx_pos t u
  obtain ⟨vt, -, hvt⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (x t)
  have hle_vt : K * m ^ (1 - ((1 : ℝ) / ((r - 1 : ℕ) : ℝ)) ^ D) ≤ m := by
    have hK_le : K ≤ Kv vt := Finset.inf'_le Kv (Finset.mem_univ vt)
    calc K * m ^ (1 - ((1 : ℝ) / ((r - 1 : ℕ) : ℝ)) ^ D)
        ≤ Kv vt * m ^ (1 - ((1 : ℝ) / ((r - 1 : ℕ) : ℝ)) ^ D) :=
          mul_le_mul_of_nonneg_right hK_le (Real.rpow_nonneg hm_pos.le _)
      _ ≤ x t vt := (hexK vt).choose_spec.2 t ht
      _ = m := hvt.symm
  let q : ℝ := ((1 : ℝ) / ((r - 1 : ℕ) : ℝ)) ^ D
  have hm_split : m = m ^ q * m ^ (1 - q) := by
    rw [← Real.rpow_add hm_pos, add_sub_cancel, Real.rpow_one]
  have hK_le_mq : K ≤ m ^ q := by
    have h1 : K * m ^ (1 - q) ≤ m ^ q * m ^ (1 - q) := hm_split ▸ hle_vt
    exact le_of_mul_le_mul_right h1 (Real.rpow_pos_of_pos hm_pos (1 - q))
  have hpow := pow_le_pow_left₀ hK_pos.le hK_le_mq ((r - 1) ^ D)
  have hmq_pow : (m ^ q) ^ ((r - 1) ^ D) = m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
    have hk0 : ((r - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hq1 : q * (((r - 1) ^ D : ℕ) : ℝ) = 1 := by
      simp only [q, Nat.cast_pow]
      rw [← mul_pow, one_div_mul_cancel hk0, one_pow]
    rw [hq1, Real.rpow_one]
  rw [hmq_pow] at hpow
  exact hpow.trans (Finset.inf'_le (x t) (Finset.mem_univ v))

/-- **Friedland–Gaubert–Han Perron–Frobenius existence theorem**: every entrywise nonnegative
weakly irreducible order-`r` (`2 ≤ r`) hypermatrix `A` on a nonempty finite index type admits a
strictly positive eigenvector `x ∈ posOrthant V` corresponding to `A.spectralRadius` (without any
symmetry assumption). -/
theorem exists_isEigenvector_spectralRadius_mem_posOrthant [Nonempty V] (hr : 2 ≤ r)
    {A : Hypermatrix r V ℝ} (hA : A.IsNonneg) (hIrr : A.IsWeaklyIrreducible) :
    ∃ x ∈ posOrthant V, A.IsEigenvector A.spectralRadius x := by
  by_cases hsub : Subsingleton V
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    let x : V → ℝ := uniformVec r V
    have hx_pos : x ∈ posOrthant V := uniformVec_mem_posOrthant
    have hx_ne : x ≠ 0 := ne_zero_of_mem_unitSphereNonneg (by omega)
      (uniformVec_mem_unitSphereNonneg (by omega))
    let μ : ℝ := A (fun _ ↦ v₀)
    have hx_eig : A.IsEigenvector μ x := by
      refine (isEigenvector_iff _ _ _).mpr ⟨hx_ne, funext fun i ↦ ?_⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ r)
      simp only [Nat.add_sub_cancel, contract_apply_succ, Pi.smul_apply, smul_eq_mul, powVec_apply]
      rw [Finset.sum_eq_single (fun _ ↦ v₀)]
      · have hconst : (Fin.cons i (fun _ : Fin k ↦ v₀) : Fin (k + 1) → V) = fun _ ↦ v₀ :=
          funext fun _ ↦ Subsingleton.elim _ _
        have hiv : x v₀ = x i := congrArg x (Subsingleton.elim v₀ i)
        simp [μ, hconst, hiv]
      · intro m _ hm
        exact absurd (funext fun _ ↦ Subsingleton.elim _ _) hm
      · intro hm
        exact absurd (Finset.mem_univ _) hm
    have hμ_eq : μ = A.spectralRadius :=
      eq_spectralRadius_of_isNonneg_of_isEigenvector_of_mem_posOrthant (by omega) hA hx_pos hx_eig
    exact ⟨x, hx_pos, hμ_eq ▸ hx_eig⟩
  · let ε : ℕ → ℝ := fun n ↦ 1 / (n + 1 : ℝ)
    have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ by positivity
    have hε_le_one : ∀ n : ℕ, ε n ≤ 1 := fun n ↦ by
      rw [div_le_one (by positivity)]
      linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
    have happrox : ∀ n : ℕ, ∃ μ : ℝ, 0 < μ ∧ ∃ x ∈ posOrthant V,
        (∑ i : V, x i = 1) ∧ (perturbAllOnes A (ε n)).IsEigenvector μ x := fun n ↦
      exists_isEigenvector_pos_of_pos hr (perturbAllOnes_pos hA (hε_pos n))
    let μ : ℕ → ℝ := fun n ↦ (happrox n).choose
    let x : ℕ → V → ℝ := fun n ↦ (happrox n).choose_spec.2.choose
    have hμ_pos : ∀ n, 0 < μ n := fun n ↦ (happrox n).choose_spec.1
    have hx_pos : ∀ n, x n ∈ posOrthant V := fun n ↦ (happrox n).choose_spec.2.choose_spec.1
    have hx_sum : ∀ n, ∑ i : V, x n i = 1 := fun n ↦ (happrox n).choose_spec.2.choose_spec.2.1
    have hx_eig : ∀ n, (perturbAllOnes A (ε n)).IsEigenvector (μ n) (x n) :=
      fun n ↦ (happrox n).choose_spec.2.choose_spec.2.2
    have hρ_le_μ : ∀ n, A.spectralRadius ≤ μ n := fun n ↦
      spectralRadius_le_of_le_of_isEigenvector_of_mem_posOrthant (by omega) hA
        (fun m ↦ by rw [perturbAllOnes_apply]; linarith [hε_pos n]) (hx_pos n) (hx_eig n)
    let M : ℝ := ∑ i : V, (perturbAllOnes A 1).sliceSum i
    have hμ_le_M : ∀ n, μ n ≤ M := fun n ↦ by
      obtain ⟨im, -, him⟩ :=
        Finset.exists_max_image Finset.univ (x n) Finset.univ_nonempty
      have him_pos : 0 < x n im := (mem_posOrthant.mp (hx_pos n)) im
      have hAn_nonneg : (perturbAllOnes A (ε n)).IsNonneg := hA.perturbAllOnes (hε_pos n).le
      have hle_slice : (perturbAllOnes A (ε n)).sliceSum im ≤ M := by
        have hs1 : (perturbAllOnes A (ε n)).sliceSum im ≤ (perturbAllOnes A 1).sliceSum im := by
          rw [sliceSum_apply, sliceSum_apply]
          exact contract_mono (fun m ↦ by
            simp only [perturbAllOnes_apply]; linarith [hε_le_one n])
            (fun _ ↦ zero_le_one) im
        have hs2 : (perturbAllOnes A 1).sliceSum im ≤ M :=
          Finset.single_le_sum
            (fun j _ ↦ sliceSum_nonneg (hA.perturbAllOnes zero_le_one) j)
            (Finset.mem_univ im)
        exact hs1.trans hs2
      have heq_im := congrFun ((isEigenvector_iff _ _ _).mp (hx_eig n)).2 im
      simp only [Pi.smul_apply, smul_eq_mul, powVec_apply] at heq_im
      have hcon_le : contract (perturbAllOnes A (ε n)) (x n) im ≤
          (perturbAllOnes A (ε n)).sliceSum im * (x n im) ^ (r - 1) :=
        contract_le_sliceSum_mul_pow (by omega) hAn_nonneg
          (fun j ↦ ((mem_posOrthant.mp (hx_pos n)) j).le)
          fun w _ ↦ him w (Finset.mem_univ w)
      have hpow_pos : 0 < (x n im) ^ (r - 1) := pow_pos him_pos _
      have hμ_slice : μ n ≤ (perturbAllOnes A (ε n)).sliceSum im := by
        refine le_of_mul_le_mul_right ?_ hpow_pos
        rw [← heq_im]
        exact hcon_le
      exact hμ_slice.trans hle_slice
    have hM_pos : 0 < M := lt_of_lt_of_le (hμ_pos 0) (hμ_le_M 0)
    let Δ : Set (V → ℝ) := { y : V → ℝ | (∀ i : V, 0 ≤ y i) ∧ ∑ i : V, y i = 1 }
    have hΔ_compact : IsCompact Δ := isCompact_simplex V
    let Kset : Set ((V → ℝ) × ℝ) := Δ ×ˢ Set.Icc A.spectralRadius M
    have hK_compact : IsCompact Kset := hΔ_compact.prod isCompact_Icc
    have hmemK : ∀ n : ℕ, (x n, μ n) ∈ Kset := fun n ↦
      ⟨⟨fun i ↦ ((mem_posOrthant.mp (hx_pos n)) i).le, hx_sum n⟩, hρ_le_μ n, hμ_le_M n⟩
    obtain ⟨⟨xLim, μLim⟩, hxμ_mem, φ, hφ_mono, hφ_lim⟩ := hK_compact.tendsto_subseq hmemK
    have hx_lim : Filter.Tendsto (fun t ↦ x (φ t)) Filter.atTop (nhds xLim) :=
      continuous_fst.continuousAt.tendsto.comp hφ_lim
    have hμ_lim : Filter.Tendsto (fun t ↦ μ (φ t)) Filter.atTop (nhds μLim) :=
      continuous_snd.continuousAt.tendsto.comp hφ_lim
    have hxLim_mem : xLim ∈ Δ := hxμ_mem.1
    have hxLim_ne : xLim ≠ 0 := fun h0 ↦ by
      have hsum := hxLim_mem.2
      rw [h0] at hsum
      simp at hsum
    have hex_j₀ : ∃ j₀ : V, 0 < xLim j₀ := by
      have : ∃ j₀ : V, xLim j₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hxLim_ne (funext hall)
      obtain ⟨j₀, hj₀⟩ := this
      exact ⟨j₀, lt_of_le_of_ne (hxLim_mem.1 j₀) hj₀.symm⟩
    obtain ⟨j₀, hj₀_pos⟩ := hex_j₀
    have hj₀_tend : Filter.Tendsto (fun t ↦ x (φ t) j₀) Filter.atTop (nhds (xLim j₀)) :=
      (continuous_apply j₀).continuousAt.tendsto.comp hx_lim
    have hev_j₀ : ∀ᶠ t in Filter.atTop, xLim j₀ / 2 ≤ x (φ t) j₀ :=
      hj₀_tend.eventually (Ici_mem_nhds (by linarith))
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev_j₀
    have hxφ_pos : ∀ t v, 0 < x (φ t) v := fun t v ↦ (mem_posOrthant.mp (hx_pos (φ t))) v
    have hxφ_le_one : ∀ t v, x (φ t) v ≤ 1 := fun t v ↦
      (Finset.single_le_sum (fun u _ ↦ (hxφ_pos t u).le) (Finset.mem_univ v)).trans_eq
        (hx_sum (φ t))
    have hcon_φ : ∀ t i, contract A (x (φ t)) i ≤ M * x (φ t) i ^ (r - 1) := fun t i ↦ by
      have h1 : contract A (x (φ t)) i ≤ contract (perturbAllOnes A (ε (φ t))) (x (φ t)) i :=
        contract_mono (fun m ↦ by rw [perturbAllOnes_apply]; linarith [hε_pos (φ t)])
          (fun u ↦ (hxφ_pos t u).le) i
      have heq := congrFun ((isEigenvector_iff _ _ _).mp (hx_eig (φ t))).2 i
      simp only [Pi.smul_apply, smul_eq_mul, powVec_apply] at heq
      have h2 : μ (φ t) * x (φ t) i ^ (r - 1) ≤ M * x (φ t) i ^ (r - 1) :=
        mul_le_mul_of_nonneg_right (hμ_le_M (φ t)) (pow_nonneg (hxφ_pos t i).le _)
      calc contract A (x (φ t)) i
          ≤ contract (perturbAllOnes A (ε (φ t))) (x (φ t)) i := h1
        _ = μ (φ t) * x (φ t) i ^ (r - 1) := heq
        _ ≤ M * x (φ t) i ^ (r - 1) := h2
    obtain ⟨δ, hδ_pos, hδ⟩ := uniform_lower_bound_of_isWeaklyIrreducible hr hA hIrr hM_pos
      (half_pos hj₀_pos) hxφ_pos hxφ_le_one hcon_φ hN₀
    have hxLim_pos : xLim ∈ posOrthant V := mem_posOrthant.mpr fun v ↦ by
      have hv_tend : Filter.Tendsto (fun t ↦ x (φ t) v) Filter.atTop (nhds (xLim v)) :=
        (continuous_apply v).continuousAt.tendsto.comp hx_lim
      have hv_ge : δ ≤ xLim v :=
        ge_of_tendsto hv_tend (Filter.eventually_atTop.mpr ⟨N₀, fun t ht ↦ hδ t ht v⟩)
      exact lt_of_lt_of_le hδ_pos hv_ge
    have hxLim_eig : A.IsEigenvector μLim xLim := by
      refine (isEigenvector_iff _ _ _).mpr ⟨hxLim_ne, funext fun i ↦ ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, powVec_apply]
      have hε_tend : Filter.Tendsto (fun t ↦ ε (φ t)) Filter.atTop (nhds 0) := by
        have hnat : Filter.Tendsto (fun t : ℕ ↦ (φ t : ℝ) + 1) Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_add_const_right _ _
            (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)
        simpa [ε] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hnat
      have hlhs_eq : ∀ t : ℕ, contract (perturbAllOnes A (ε (φ t))) (x (φ t)) i =
          contract A (x (φ t)) i + ε (φ t) := fun t ↦ by
        rw [perturbAllOnes_def, contract_add, contract_smul_left, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, contract_allOnesTensor_apply (by omega), hx_sum (φ t), one_pow, mul_one]
      have h_lhs_tend : Filter.Tendsto
          (fun t ↦ contract (perturbAllOnes A (ε (φ t))) (x (φ t)) i)
          Filter.atTop (nhds (contract A xLim i)) := by
        simp_rw [hlhs_eq]
        simpa using ((continuous_contract A i).continuousAt.tendsto.comp hx_lim).add hε_tend
      have h_rhs_tend : Filter.Tendsto
          (fun t ↦ μ (φ t) * x (φ t) i ^ (r - 1))
          Filter.atTop (nhds (μLim * xLim i ^ (r - 1))) :=
        hμ_lim.mul (((continuous_apply i).continuousAt.tendsto.comp hx_lim).pow (r - 1))
      have heq_t : (fun t ↦ contract (perturbAllOnes A (ε (φ t))) (x (φ t)) i) =
          (fun t ↦ μ (φ t) * x (φ t) i ^ (r - 1)) := funext fun t ↦ by
        have hcon := congrFun ((isEigenvector_iff _ _ _).mp (hx_eig (φ t))).2 i
        simpa only [Pi.smul_apply, smul_eq_mul, powVec_apply] using hcon
      rw [heq_t] at h_lhs_tend
      exact tendsto_nhds_unique h_lhs_tend h_rhs_tend
    have hμLim_eq : μLim = A.spectralRadius :=
      eq_spectralRadius_of_isNonneg_of_isEigenvector_of_mem_posOrthant (by omega) hA hxLim_pos
        hxLim_eig
    exact ⟨xLim, hxLim_pos, hμLim_eq ▸ hxLim_eig⟩

/-- Canonical `ℓ_r`-unit-sphere Perron eigenvector of a hypermatrix `A` (`2 ≤ r`, `[Nonempty V]`),
chosen from `exists_isEigenvector_spectralRadius_mem_posOrthant` and normalized onto
`unitSphereNonneg r V` when `A` is nonnegative and weakly irreducible (and `uniformVec r V`
otherwise). -/
noncomputable def perronEigenvector [Nonempty V] (hr : 2 ≤ r) (A : Hypermatrix r V ℝ) :
    V → ℝ := by
  classical
  exact if h : A.IsNonneg ∧ A.IsWeaklyIrreducible then
    let x := (exists_isEigenvector_spectralRadius_mem_posOrthant hr h.1 h.2).choose
    ((∑ i : V, x i ^ r) ^ (-(1 : ℝ) / (r : ℝ))) • x
  else uniformVec r V

/-- Definitional unfolding of `Hypermatrix.perronEigenvector`. -/
theorem perronEigenvector_def [Nonempty V] (hr : 2 ≤ r) (A : Hypermatrix r V ℝ) :
    perronEigenvector hr A =
      by classical
        exact if h : A.IsNonneg ∧ A.IsWeaklyIrreducible then
          let x := (exists_isEigenvector_spectralRadius_mem_posOrthant hr h.1 h.2).choose
          ((∑ i : V, x i ^ r) ^ (-(1 : ℝ) / (r : ℝ))) • x
        else uniformVec r V := rfl

/-- `perronEigenvector hr A` always lies on the nonnegative `ℓ_r` unit sphere
`unitSphereNonneg r V`. -/
theorem perronEigenvector_mem_unitSphereNonneg [Nonempty V] (hr : 2 ≤ r)
    (A : Hypermatrix r V ℝ) : perronEigenvector hr A ∈ unitSphereNonneg r V := by
  classical
  rw [perronEigenvector_def]
  split_ifs with h
  · let x := (exists_isEigenvector_spectralRadius_mem_posOrthant hr h.1 h.2).choose
    have hx_pos : x ∈ posOrthant V :=
      (exists_isEigenvector_spectralRadius_mem_posOrthant hr h.1 h.2).choose_spec.1
    exact normalize_mem_unitSphereNonneg_aux (by omega)
      (posOrthant_subset_nonnegOrthant V hx_pos) (sum_pow_pos_of_mem_posOrthant hx_pos)
  · exact uniformVec_mem_unitSphereNonneg (by omega)

/-- `perronEigenvector hr A` always lies in the strictly positive orthant `posOrthant V`. -/
theorem perronEigenvector_mem_posOrthant [Nonempty V] (hr : 2 ≤ r)
    (A : Hypermatrix r V ℝ) : perronEigenvector hr A ∈ posOrthant V := by
  classical
  rw [perronEigenvector_def]
  split_ifs with h
  · let x := (exists_isEigenvector_spectralRadius_mem_posOrthant hr h.1 h.2).choose
    have hx_pos : x ∈ posOrthant V :=
      (exists_isEigenvector_spectralRadius_mem_posOrthant hr h.1 h.2).choose_spec.1
    have hc_pos : 0 < (∑ i : V, x i ^ r) ^ (-(1 : ℝ) / (r : ℝ)) :=
      Real.rpow_pos_of_pos (sum_pow_pos_of_mem_posOrthant hx_pos) _
    exact mem_posOrthant.mpr fun i ↦ mul_pos hc_pos ((mem_posOrthant.mp hx_pos) i)
  · exact uniformVec_mem_posOrthant

/-- For any nonnegative weakly irreducible order-`r` (`2 ≤ r`) hypermatrix `A` on `[Nonempty V]`,
`perronEigenvector hr A` is an eigenvector of `A` corresponding to `A.spectralRadius`. -/
theorem isEigenvector_perronEigenvector [Nonempty V] (hr : 2 ≤ r) {A : Hypermatrix r V ℝ}
    (hA : A.IsNonneg) (hIrr : A.IsWeaklyIrreducible) :
    A.IsEigenvector A.spectralRadius (perronEigenvector hr A) := by
  classical
  rw [perronEigenvector_def]
  split_ifs with h
  · let x := (exists_isEigenvector_spectralRadius_mem_posOrthant hr h.1 h.2).choose
    have hx_pos : x ∈ posOrthant V :=
      (exists_isEigenvector_spectralRadius_mem_posOrthant hr h.1 h.2).choose_spec.1
    have hx_eig : A.IsEigenvector A.spectralRadius x :=
      (exists_isEigenvector_spectralRadius_mem_posOrthant hr h.1 h.2).choose_spec.2
    have hc_pos : 0 < (∑ i : V, x i ^ r) ^ (-(1 : ℝ) / (r : ℝ)) :=
      Real.rpow_pos_of_pos (sum_pow_pos_of_mem_posOrthant hx_pos) _
    exact hx_eig.smul (by omega) hc_pos.ne'
  · exact absurd ⟨hA, hIrr⟩ h

/-- For nonnegative weakly irreducible `A` (`2 ≤ r`, `[Nonempty V]`), `A.spectralRadius` is a real
eigenvalue of `A`. -/
theorem isEigenvalue_spectralRadius_of_isWeaklyIrreducible [Nonempty V] (hr : 2 ≤ r)
    {A : Hypermatrix r V ℝ} (hA : A.IsNonneg) (hIrr : A.IsWeaklyIrreducible) :
    A.IsEigenvalue A.spectralRadius :=
  (isEigenvector_perronEigenvector hr hA hIrr).isEigenvalue

/-- **Perron–Frobenius unit-sphere uniqueness without symmetry**: for a nonnegative weakly
irreducible order-`r` (`2 ≤ r`) hypermatrix `A`, `perronEigenvector hr A` is the unique vector in
`unitSphereNonneg r V` that is an eigenvector of `A` corresponding to `A.spectralRadius`. -/
theorem eq_perronEigenvector_of_isEigenvector_of_mem_unitSphereNonneg [Nonempty V] (hr : 2 ≤ r)
    {A : Hypermatrix r V ℝ} (hA : A.IsNonneg) (hIrr : A.IsWeaklyIrreducible)
    {x : V → ℝ} (hx_sph : x ∈ unitSphereNonneg r V)
    (hx : A.IsEigenvector A.spectralRadius x) : x = perronEigenvector hr A := by
  let u : V → ℝ := perronEigenvector hr A
  have hu_sph : u ∈ unitSphereNonneg r V := perronEigenvector_mem_unitSphereNonneg hr A
  have hu_pos : u ∈ posOrthant V := perronEigenvector_mem_posOrthant hr A
  have hu_eig : A.IsEigenvector A.spectralRadius u := isEigenvector_perronEigenvector hr hA hIrr
  have hx_nonneg : x ∈ nonnegOrthant V := (mem_unitSphereNonneg.mp hx_sph).1
  have hx_ne : x ≠ 0 := ne_zero_of_mem_unitSphereNonneg (by omega) hx_sph
  have hex : ∃ i₁ : V, x i₁ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx_ne (funext hall)
  obtain ⟨i₁, hi₁⟩ := hex
  obtain ⟨i₀, -, hmax⟩ :=
    Finset.exists_max_image Finset.univ (fun i ↦ x i / u i) Finset.univ_nonempty
  set c : ℝ := x i₀ / u i₀
  have hc_pos : 0 < c :=
    lt_of_lt_of_le
      (div_pos (lt_of_le_of_ne (hx_nonneg i₁) hi₁.symm) ((mem_posOrthant.mp hu_pos) i₁))
      (hmax i₁ (Finset.mem_univ i₁))
  have hci₀ : x i₀ = c * u i₀ := (div_mul_cancel₀ (x i₀) ((mem_posOrthant.mp hu_pos) i₀).ne').symm
  have hle : ∀ i : V, x i ≤ c * u i := fun i ↦
    (div_le_iff₀ ((mem_posOrthant.mp hu_pos) i)).mp (hmax i (Finset.mem_univ i))
  have hx_eq_cu : x = c • u := by
    refine funext fun i ↦ ?_
    by_contra hne
    let J : Set V := { j : V | x j = c * u j }
    have hJ_univ : J ≠ Set.univ := fun h ↦
      hne (by have hiJ : i ∈ J := h ▸ Set.mem_univ i; exact hiJ)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ r)
    obtain ⟨m₀, hm₀_pos, hm₀_head, ⟨k₀, hk₀⟩⟩ :=
      (isWeaklyIrreducible_iff_of_pos (Nat.succ_pos k) A).mp hIrr J ⟨i₀, hci₀⟩ hJ_univ
    have hm₀0 : m₀ 0 ∈ J := hm₀_head
    have hk₀_ne0 : k₀ ≠ 0 := fun h ↦ hk₀ (h ▸ hm₀0)
    let j₀ : Fin k := k₀.pred hk₀_ne0
    let i' : V := m₀ 0
    let t₀ : Fin k → V := Fin.tail m₀
    have ht₀_j₀ : t₀ j₀ = m₀ k₀ := by simp only [t₀, Fin.tail, j₀, Fin.succ_pred]
    have hlt_j₀ : x (t₀ j₀) < (c • u) (t₀ j₀) := by
      rw [Pi.smul_apply, smul_eq_mul]
      exact lt_of_le_of_ne (hle (t₀ j₀)) (fun heq ↦ hk₀ (ht₀_j₀ ▸ heq))
    have hprod_lt : ∏ j : Fin k, x (t₀ j) < ∏ j : Fin k, (c • u) (t₀ j) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
      have hcu_pos : ∀ j : Fin k, 0 < (c • u) (t₀ j) := fun j ↦
        mul_pos hc_pos ((mem_posOrthant.mp hu_pos) (t₀ j))
      exact lt_of_le_of_lt
        (mul_le_mul_of_nonneg_left
          (prod_le_prod_of_nonneg_aux (fun j _ ↦ hx_nonneg (t₀ j)) fun j _ ↦ hle (t₀ j))
          (hx_nonneg (t₀ j₀)))
        (mul_lt_mul_of_pos_right hlt_j₀ (Finset.prod_pos fun j _ ↦ hcu_pos j))
    have hlt_contract : contract A x i' < contract A (c • u) i' := by
      simp only [contract_apply_succ]
      refine Finset.sum_lt_sum (fun t _ ↦ ?_) ⟨t₀, Finset.mem_univ t₀, ?_⟩
      · exact mul_le_mul_of_nonneg_left
          (prod_le_prod_of_nonneg_aux (fun j _ ↦ hx_nonneg (t j)) fun j _ ↦ hle (t j))
          (hA _)
      · rw [Fin.cons_self_tail m₀]
        exact mul_lt_mul_of_pos_left hprod_lt hm₀_pos
    have heq_contract : contract A x i' = contract A (c • u) i' := by
      rw [contract_smul_right (Nat.succ_pos k), Pi.smul_apply, smul_eq_mul,
        congrFun ((isEigenvector_iff _ _ _).mp hx).2 i',
        congrFun ((isEigenvector_iff _ _ _).mp hu_eig).2 i']
      simp only [Nat.succ_sub_one, Pi.smul_apply, smul_eq_mul, powVec_apply]
      have hi' : x i' = c * u i' := hm₀0
      rw [hi', mul_pow]
      ring
    exact hlt_contract.ne heq_contract
  have hcr : c ^ r = 1 := by
    have hsum := (mem_unitSphereNonneg.mp hx_sph).2
    rw [hx_eq_cu] at hsum
    simpa only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum,
      (mem_unitSphereNonneg.mp hu_sph).2, mul_one] using hsum
  have hc1 : c = 1 :=
    (pow_left_inj₀ hc_pos.le zero_le_one (by omega : r ≠ 0)).mp (hcr.trans (one_pow r).symm)
  rw [hx_eq_cu, hc1, one_smul]

/-- **Friedland–Gaubert–Han Perron–Frobenius existence and uniqueness theorem**: for any
nonnegative weakly irreducible order-`r` (`2 ≤ r`) hypermatrix `A` on `[Nonempty V]`, there exists
a unique strictly positive `ℓ_r`-unit-sphere vector `x` that is an eigenvector of `A`, and its
eigenvalue is `A.spectralRadius`. -/
theorem existsUnique_isEigenvector_unitSphereNonneg_posOrthant_of_isWeaklyIrreducible
    [Nonempty V] (hr : 2 ≤ r) {A : Hypermatrix r V ℝ} (hA : A.IsNonneg)
    (hIrr : A.IsWeaklyIrreducible) :
    ∃! x : V → ℝ, x ∈ unitSphereNonneg r V ∧ x ∈ posOrthant V ∧ ∃ μ : ℝ, A.IsEigenvector μ x :=
  ⟨perronEigenvector hr A,
    ⟨perronEigenvector_mem_unitSphereNonneg hr A,
     perronEigenvector_mem_posOrthant hr A,
     A.spectralRadius, isEigenvector_perronEigenvector hr hA hIrr⟩,
    fun _ ⟨hx_sph, hx_pos, _, hx⟩ ↦
      eq_of_isEigenvector_of_mem_unitSphereNonneg_of_mem_posOrthant hr hA hIrr
        hx_sph (perronEigenvector_mem_unitSphereNonneg hr A)
        hx_pos (perronEigenvector_mem_posOrthant hr A)
        hx (isEigenvector_perronEigenvector hr hA hIrr)⟩

/-- Every strictly positive eigenvector of a nonnegative weakly irreducible order-`r` (`2 ≤ r`)
hypermatrix `A` on `[Nonempty V]` is a positive scalar multiple of `perronEigenvector hr A`. -/
theorem exists_pos_smul_perronEigenvector_of_isEigenvector_of_mem_posOrthant [Nonempty V]
    (hr : 2 ≤ r) {A : Hypermatrix r V ℝ} (hA : A.IsNonneg) (hIrr : A.IsWeaklyIrreducible)
    {μ : ℝ} {x : V → ℝ} (hx_pos : x ∈ posOrthant V) (hx : A.IsEigenvector μ x) :
    ∃ c : ℝ, 0 < c ∧ x = c • perronEigenvector hr A :=
  exists_pos_smul_eq_of_isEigenvector_of_mem_posOrthant hr hA hIrr hx_pos
    (perronEigenvector_mem_posOrthant hr A) hx (isEigenvector_perronEigenvector hr hA hIrr)

/-- For a nonnegative weakly irreducible order-`r` (`2 ≤ r`) hypermatrix `A` on a nontrivial
finite index set `V`, `0 < A.spectralRadius` (without symmetry). -/
theorem IsWeaklyIrreducible.spectralRadius_pos [Nontrivial V] (hr : 2 ≤ r)
    {A : Hypermatrix r V ℝ} (hA : A.IsNonneg) (hIrr : A.IsWeaklyIrreducible) :
    0 < A.spectralRadius := by
  have hAne : A ≠ 0 := hIrr.ne_zero hr
  have hex : ∃ m : Fin r → V, A m ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hAne (funext hall)
  obtain ⟨m₀, hm₀⟩ := hex
  have hm₀_pos : 0 < A m₀ := lt_of_le_of_ne (hA m₀) hm₀.symm
  let x : V → ℝ := perronEigenvector hr A
  have hx_pos : x ∈ posOrthant V := perronEigenvector_mem_posOrthant hr A
  have hx_eig : A.IsEigenvector A.spectralRadius x := isEigenvector_perronEigenvector hr hA hIrr
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ r)
  have heq := congrFun ((isEigenvector_iff _ _ _).mp hx_eig).2 (m₀ 0)
  simp only [Nat.add_sub_cancel, contract_apply_succ, Pi.smul_apply, smul_eq_mul,
    powVec_apply] at heq
  have hterm : 0 < A m₀ * ∏ j : Fin k, x (Fin.tail m₀ j) :=
    mul_pos hm₀_pos (Finset.prod_pos fun j _ ↦ (mem_posOrthant.mp hx_pos) _)
  have hle : A m₀ * ∏ j : Fin k, x (Fin.tail m₀ j) ≤
      ∑ t : Fin k → V, A (Fin.cons (m₀ 0) t) * ∏ j : Fin k, x (t j) := by
    have hm₀_cons : Fin.cons (m₀ 0) (Fin.tail m₀) = m₀ := Fin.cons_self_tail m₀
    calc A m₀ * ∏ j : Fin k, x (Fin.tail m₀ j)
        = A (Fin.cons (m₀ 0) (Fin.tail m₀)) * ∏ j : Fin k, x (Fin.tail m₀ j) := by
          rw [hm₀_cons]
      _ ≤ ∑ t : Fin k → V, A (Fin.cons (m₀ 0) t) * ∏ j : Fin k, x (t j) :=
          Finset.single_le_sum
            (f := fun t : Fin k → V ↦ A (Fin.cons (m₀ 0) t) * ∏ j : Fin k, x (t j))
            (fun t _ ↦ mul_nonneg (hA _)
              (Finset.prod_nonneg fun j _ ↦ ((mem_posOrthant.mp hx_pos) _).le))
            (Finset.mem_univ (Fin.tail m₀))
  have hmul_pos : 0 < A.spectralRadius * x (m₀ 0) ^ k := (hterm.trans_le hle).trans_eq heq
  exact pos_of_mul_pos_left hmul_pos (pow_nonneg ((mem_posOrthant.mp hx_pos) (m₀ 0)).le _)

end WeaklyIrreduciblePF

/-! ### Section 4: Concrete non-symmetric and sharpness witnesses -/

section Witnesses

/-- The all-ones vector `1 : Fin 3 → ℝ` is a strictly positive eigenvector of the non-symmetric
weakly irreducible cyclic tensor `cyclicFinThree` with eigenvalue `1`. -/
theorem isEigenvector_cyclicFinThree_one :
    cyclicFinThree.IsEigenvector 1 (1 : Fin 3 → ℝ) := by
  refine (isEigenvector_iff _ _ _).mpr ⟨fun h0 ↦ one_ne_zero (congrFun h0 0), funext fun i ↦ ?_⟩
  simpa [sliceSum_apply] using sliceSum_cyclicFinThree i

/-- Exact spectral radius of the non-symmetric weakly irreducible order-`3` tensor
`cyclicFinThree`: `cyclicFinThree.spectralRadius = 1`. -/
theorem spectralRadius_cyclicFinThree : cyclicFinThree.spectralRadius = 1 :=
  (eq_spectralRadius_of_isNonneg_of_isEigenvector_of_mem_posOrthant (by decide)
    isNonneg_cyclicFinThree (mem_posOrthant.mpr fun _ ↦ zero_lt_one)
    isEigenvector_cyclicFinThree_one).symm

/-- The canonical Perron eigenvector of `cyclicFinThree` is `uniformVec 3 (Fin 3)`. -/
theorem perronEigenvector_cyclicFinThree :
    perronEigenvector (by decide : 2 ≤ 3) cyclicFinThree = uniformVec 3 (Fin 3) := by
  have hc_pos : (0 : ℝ) < (3 : ℝ) ^ (-(1 : ℝ) / 3) := by positivity
  have hu : uniformVec 3 (Fin 3) = ((3 : ℝ) ^ (-(1 : ℝ) / 3)) • (1 : Fin 3 → ℝ) :=
    funext fun _ ↦ by simp [uniformVec_apply]
  have hu_eig : cyclicFinThree.IsEigenvector cyclicFinThree.spectralRadius
      (uniformVec 3 (Fin 3)) := by
    rw [spectralRadius_cyclicFinThree, hu]
    exact isEigenvector_cyclicFinThree_one.smul (by decide) hc_pos.ne'
  exact (eq_perronEigenvector_of_isEigenvector_of_mem_unitSphereNonneg (by decide)
    isNonneg_cyclicFinThree isWeaklyIrreducible_cyclicFinThree
    (uniformVec_mem_unitSphereNonneg (by decide)) hu_eig).symm

/-- Sharpness witness on `Fin 2`: without weak irreducibility, the reducible nonnegative tensor
`unitTensor 2 (Fin 2)` admits two non-proportional strictly positive eigenvectors `![1, 1]` and
`![1, 2]` for eigenvalue `1`. -/
theorem exists_nonproportional_pos_eigenvectors_unitTensor_fin_two :
    let A : Hypermatrix 2 (Fin 2) ℝ := unitTensor 2 (Fin 2)
    ¬ A.IsWeaklyIrreducible ∧
      ![(1 : ℝ), 1] ∈ posOrthant (Fin 2) ∧
      ![(1 : ℝ), 2] ∈ posOrthant (Fin 2) ∧
      A.IsEigenvector 1 ![1, 1] ∧
      A.IsEigenvector 1 ![1, 2] ∧
      ∀ c : ℝ, ![(1 : ℝ), 2] ≠ c • ![(1 : ℝ), 1] := by
  intro A
  refine ⟨not_isWeaklyIrreducible_unitTensor_fin_two,
    mem_posOrthant.mpr fun i ↦ by fin_cases i <;> norm_num,
    mem_posOrthant.mpr fun i ↦ by fin_cases i <;> norm_num,
    (isEigenvector_iff _ _ _).mpr ⟨fun h0 ↦ by simpa using congrFun h0 0, funext fun i ↦ by
      rw [contract_unitTensor_apply (by decide)]
      simp⟩,
    (isEigenvector_iff _ _ _).mpr ⟨fun h0 ↦ by simpa using congrFun h0 0, funext fun i ↦ by
      rw [contract_unitTensor_apply (by decide)]
      simp⟩,
    fun c heq ↦ by
      have h0 := congrFun heq 0
      have h1 := congrFun heq 1
      norm_num at h0 h1
      linarith⟩

end Witnesses

end Hypermatrix
