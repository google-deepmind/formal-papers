module

public import PaperLib.AlgebraicGeometry.PerverseSheaves.WeilPurity
public import PaperLib.NumberTheory.ArithmeticGeometry.HasseWeilZeta
public import Mathlib.LinearAlgebra.Trace

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.RingTheory.Algebraic.Cardinality

/-!
# Trace–Zeta Identities, Complex Embeddings, and $\ell$-adic Euler Characteristics

Under standard Lean axioms, algebraic and linear-algebraic infrastructure supporting
Dwork–Grothendieck rationality
and the Grothendieck–Lefschetz trace formula (`GrothendieckLefschetz.lean`):

1. **Trace–eigenvalue and Frobenius bounds**: expresses `Tr(f ^ m)` as the sum of `m`-th powers of
   roots of `f.charpoly` over an algebraically closed field (`trace_pow_eq_sum_roots_charpoly`) and
   deduces the punctual-purity trace bound `norm_map_trace_pow_le_of_isIotaPunctuallyPure`.
2. **Reversed characteristic polynomial and sequence zeta identity**: establishes constant-term,
   degree, and root-factorization properties of `f.charpoly.reverse`, culminating in
   `PowerSeries.seqZeta (fun m ↦ Tr(f ^ m)) * f.charpoly.reverse.toPowerSeries = 1`
   (`seqZeta_trace_pow_mul_charpoly_reverse`).
3. **Complex embedding and $\ell$-adic Euler characteristic**: proves existence of a field
   embedding $\overline{\mathbb{Q}}_\ell \hookrightarrow \mathbb{C}$
   (`nonempty_ringHom_algebraicClosure_padic_complex`) and defines the alternating Betti sum
   `Scheme.ellAdicEulerChar` together with its definitional expansion and dimension-`0` value.

## Main declarations

* `AlgebraicGeometry.trace_pow_eq_sum_roots_charpoly`,
  `AlgebraicGeometry.norm_map_trace_pow_le_of_isIotaPunctuallyPure`,
  `AlgebraicGeometry.charpoly_reverse_coeff_zero`,
  `AlgebraicGeometry.charpoly_reverse_natDegree_le`,
  `AlgebraicGeometry.charpoly_reverse_eq_prod_one_sub_C_mul_X`,
  `AlgebraicGeometry.seqZeta_trace_pow_mul_charpoly_reverse`,
  `AlgebraicGeometry.seqZeta_trace_pow_mul_charpoly_reverse_two_smul_id`,
  `AlgebraicGeometry.exists_poly_seqZeta_trace_pow_mul_eq_one`,
  `AlgebraicGeometry.nonempty_ringHom_algebraicClosure_padic_complex`,
  `AlgebraicGeometry.Scheme.ellAdicEulerChar`,
  `AlgebraicGeometry.Scheme.ellAdicEulerChar_def`,
  `AlgebraicGeometry.Scheme.ellAdicEulerChar_zero`

## References

* Antoine Chambert-Loir, *Les conjectures de Weil : origines, approches, g\'en\'eralisations*,
  arXiv:2211.14254 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Polynomial PowerSeries Cardinal

universe u

namespace AlgebraicGeometry

private lemma fromBlocks_zero₂₁_pow {K : Type*} [CommRing K] {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m K) (B : Matrix m n K) (D : Matrix n n K) (k : ℕ) :
    ∃ B' : Matrix m n K,
      (Matrix.fromBlocks A B 0 D) ^ k = Matrix.fromBlocks (A ^ k) B' 0 (D ^ k) := by
  induction k with
  | zero => exact ⟨0, by simp [Matrix.fromBlocks_one]⟩
  | succ k ih =>
    rcases ih with ⟨B', hB'⟩
    exact ⟨A ^ k * B + B' * D, by
      rw [pow_succ, hB', Matrix.fromBlocks_multiply]; simp [← pow_succ]⟩

/-- Over an algebraically closed field `K`, `Tr(f ^ m)` equals the sum of `m`-th powers of the
roots of `f.charpoly`. -/
theorem trace_pow_eq_sum_roots_charpoly {K V : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (f : Module.End K V) (m : ℕ) :
    LinearMap.trace K V (f ^ m) = (f.charpoly.roots.map fun α ↦ α ^ m).sum := by
  suffices h : ∀ (d : ℕ) (W : Type _) [AddCommGroup W] [Module K W] [FiniteDimensional K W]
      (g : Module.End K W), Module.finrank K W = d →
        LinearMap.trace K W (g ^ m) = (g.charpoly.roots.map fun α ↦ α ^ m).sum from
    h (Module.finrank K V) V f rfl
  intro d; induction d with
  | zero =>
    intro W _ _ _ g hd
    have : Subsingleton W := Module.finrank_zero_iff.mp hd
    have htr : LinearMap.trace K W (g ^ m) = 0 := by
      rw [show g ^ m = 0 from LinearMap.ext fun _ ↦ Subsingleton.elim _ _, map_zero]
    simp [htr, Polynomial.eq_one_of_monic_natDegree_zero g.charpoly_monic
      (by rw [g.charpoly_natDegree, hd])]
  | succ d ih =>
    intro W _ _ _ g hd
    have : Nontrivial W := (Module.finrank_pos_iff (R := K)).mp (by omega)
    obtain ⟨μ, hμ⟩ := g.exists_eigenvalue
    obtain ⟨v, hv_mem, hv_ne⟩ := (Submodule.ne_bot_iff _).mp (Module.End.hasEigenvalue_iff.mp hμ)
    rw [Module.End.mem_eigenspace_iff] at hv_mem
    let L : Submodule K W := Submodule.span K {v}
    obtain ⟨U, hU⟩ := Submodule.exists_isCompl L
    have hfinU : Module.finrank K U = d := by
      have hL : Module.finrank K L = 1 := finrank_span_singleton hv_ne
      have := Submodule.finrank_add_eq_of_isCompl hU; omega
    let bL : Module.Basis (Fin 1) K L := (Module.Basis.singleton (Fin 1) K).map
      (LinearEquiv.ofFinrankEq K L (by simp [L, finrank_span_singleton hv_ne]))
    have hgbL0 : g (bL 0 : W) = μ • (bL 0 : W) := by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (bL 0).property
      rw [← hc, map_smul, hv_mem, smul_comm]
    let bU : Module.Basis (Fin d) K U := Module.finBasisOfFinrankEq K U hfinU
    let b : Module.Basis (Fin 1 ⊕ Fin d) K W :=
      (bL.prod bU).map (Submodule.prodEquivOfIsCompl L U hU)
    let M : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) K := LinearMap.toMatrixAlgEquiv b g
    have hb0 : b (Sum.inl 0) = (bL 0 : W) := by
      rw [Module.Basis.map_apply, Module.Basis.prod_apply]; exact add_zero _
    have hM21 : M.toBlocks₂₁ = 0 := by
      ext j i; fin_cases i; dsimp only [Matrix.toBlocks₂₁, Matrix.zero_apply, M]
      rw [Matrix.of_apply, LinearMap.toMatrixAlgEquiv_apply]
      change (b.repr (g (b (Sum.inl 0)))) (Sum.inr j) = 0
      rw [hb0, hgbL0, map_smul, ← hb0, b.repr_self]; simp
    have hM11 : M.toBlocks₁₁ = Matrix.diagonal (fun _ : Fin 1 ↦ μ) := by
      ext i j; fin_cases i; fin_cases j; dsimp only [Matrix.toBlocks₁₁, M]
      rw [Matrix.of_apply, Matrix.diagonal_apply_eq, LinearMap.toMatrixAlgEquiv_apply]
      change (b.repr (g (b (Sum.inl 0)))) (Sum.inl 0) = μ
      rw [hb0, hgbL0, map_smul, ← hb0, b.repr_self]; simp
    have hM_blocks : M = Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ 0 M.toBlocks₂₂ := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks M, hM21]
    obtain ⟨B', hMpow⟩ := fromBlocks_zero₂₁_pow M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₂ m
    have htr_M : LinearMap.trace K W (g ^ m) =
        (M.toBlocks₁₁ ^ m).trace + (M.toBlocks₂₂ ^ m).trace := by
      rw [LinearMap.trace_eq_matrix_trace K b]
      change ((LinearMap.toMatrixAlgEquiv b) (g ^ m)).trace = _
      rw [map_pow]; change (M ^ m).trace = _
      rw [hM_blocks, hMpow]; simp [Matrix.trace, Matrix.diag]
    let gU : Module.End K U := (LinearMap.toMatrixAlgEquiv bU).symm M.toBlocks₂₂
    have htr_22 : (M.toBlocks₂₂ ^ m).trace = (gU.charpoly.roots.map fun α ↦ α ^ m).sum := by
      rw [show (M.toBlocks₂₂ ^ m).trace = LinearMap.trace K U (gU ^ m) by
        rw [LinearMap.trace_eq_matrix_trace K bU]
        change _ = ((LinearMap.toMatrixAlgEquiv bU) (gU ^ m)).trace
        rw [map_pow, AlgEquiv.apply_symm_apply]]
      exact ih U gU hfinU
    have hcp_M : g.charpoly = (Polynomial.X - Polynomial.C μ) * gU.charpoly := by
      rw [← LinearMap.charpoly_toMatrix g b]; change M.charpoly = _
      rw [hM_blocks, Matrix.charpoly_fromBlocks_zero₂₁, hM11, Matrix.charpoly_diagonal,
        Finset.univ_unique, Finset.prod_singleton, ← LinearMap.charpoly_toMatrix gU bU]
      change _ = _ * ((LinearMap.toMatrixAlgEquiv bU) gU).charpoly
      rw [AlgEquiv.apply_symm_apply]
    rw [htr_M, show (M.toBlocks₁₁ ^ m).trace = μ ^ m by
        rw [hM11, Matrix.diagonal_pow, Matrix.trace_diagonal, Finset.univ_unique,
          Finset.sum_singleton]; rfl,
      htr_22, hcp_M,
      Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero μ) gU.charpoly_monic.ne_zero),
      Polynomial.roots_X_sub_C, Multiset.map_add, Multiset.sum_add, Multiset.map_singleton,
      Multiset.sum_singleton]

private lemma norm_multiset_sum_le_general (s : Multiset ℂ) : ‖s.sum‖ ≤ (s.map norm).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.sum_cons, Multiset.map_cons]
    exact (norm_add_le a t.sum).trans (add_le_add le_rfl ih)

/-- **standard Lean axioms Frobenius trace bound**: if `f : Module.End K V` is `ι`-punctually
pure of weight
`w` at `(q, 1)`, then `‖ι (Tr(f ^ m))‖ ≤ (dim V) * q ^ (m * w / 2)` for every `m ≥ 1`. -/
theorem norm_map_trace_pow_le_of_isIotaPunctuallyPure {K V : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ι : K →+* ℂ) {q : ℕ} {w : ℤ} {f : Module.End K V}
    (hpure : Module.End.IsIotaPunctuallyPure ι q 1 w f) {m : ℕ} (hm : 1 ≤ m) :
    ‖ι (LinearMap.trace K V (f ^ m))‖ ≤
      (Module.finrank K V : ℝ) * (q : ℝ) ^ (((m : ℝ) * (w : ℝ)) / 2) := by
  have hpure_pow : Module.End.IsIotaPunctuallyPure ι q m w (f ^ m) := by
    simpa using (Module.End.isIotaPunctuallyPure_pow_iff (ι := ι) (q := q) (d := 1) hm w f).mpr
      hpure
  rw [Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits (f ^ m).charpoly),
    map_multiset_sum]
  have hle := norm_multiset_sum_le_general ((f ^ m).charpoly.roots.map ι)
  rw [Multiset.map_map] at hle
  have hrepl : ((f ^ m).charpoly.roots.map (norm ∘ ι)) =
      Multiset.replicate (Module.finrank K V) ((q : ℝ) ^ (((m : ℝ) * (w : ℝ)) / 2)) := by
    rw [Multiset.eq_replicate]
    refine ⟨by rw [Multiset.card_map,
      ← (IsAlgClosed.splits (f ^ m).charpoly).natDegree_eq_card_roots,
      LinearMap.charpoly_natDegree], fun r hr ↦ ?_⟩
    rcases Multiset.mem_map.mp hr with ⟨α, hα, rfl⟩
    exact hpure_pow α ((Module.End.hasEigenvalue_iff_isRoot_charpoly (f ^ m) α).mpr
      ((Polynomial.mem_roots (f ^ m).charpoly_monic.ne_zero).mp hα))
  rwa [hrepl, Multiset.sum_replicate, nsmul_eq_mul] at hle

/-- Constant term of the reversed characteristic polynomial is `1`. -/
theorem charpoly_reverse_coeff_zero {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : Module.End K V) : f.charpoly.reverse.coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_reverse, f.charpoly_monic.leadingCoeff]

/-- Degree of the reversed characteristic polynomial is bounded by `Module.finrank K V`. -/
theorem charpoly_reverse_natDegree_le {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : Module.End K V) :
    f.charpoly.reverse.natDegree ≤ Module.finrank K V := by
  rw [Polynomial.reverse_natDegree, ← f.charpoly_natDegree]; exact Nat.sub_le _ _

private lemma reverse_X_sub_C {K : Type*} [Field K] (α : K) :
    (Polynomial.X - Polynomial.C α).reverse = 1 - Polynomial.C α * Polynomial.X := by
  ext n; rw [Polynomial.coeff_reverse, Polynomial.natDegree_X_sub_C]
  rcases n with _ | _ | n
  · rw [Polynomial.revAt_le (by omega)]; simp
  · rw [Polynomial.revAt_le (by omega)]; simp [Polynomial.coeff_one, Polynomial.coeff_X]
  · rw [Polynomial.revAt_eq_self_of_lt (by omega)]; simp [Polynomial.coeff_one, Polynomial.coeff_X]

private lemma reverse_multiset_prod {K : Type*} [Field K] (s : Multiset K[X]) :
    s.prod.reverse = (s.map Polynomial.reverse).prod := by
  induction s using Multiset.induction with
  | empty => simpa using Polynomial.reverse_C (1 : K)
  | cons a t ih => rw [Multiset.prod_cons, Polynomial.reverse_mul_of_domain, ih]; simp

/-- Over an algebraically closed field `K`, `f.charpoly.reverse = ∏_{α ∈ roots} (1 - C α * X)`. -/
theorem charpoly_reverse_eq_prod_one_sub_C_mul_X {K V : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (f : Module.End K V) :
    f.charpoly.reverse = (f.charpoly.roots.map fun α ↦ 1 - Polynomial.C α * Polynomial.X).prod := by
  conv_lhs => rw [(IsAlgClosed.splits f.charpoly).eq_prod_roots_of_monic f.charpoly_monic,
    reverse_multiset_prod, Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun α _ ↦ reverse_X_sub_C α)

/-- **Under standard Lean axioms, trace/zeta polynomial identity**:
`PowerSeries.seqZeta (fun m ↦ Tr(f ^ m)) * f.charpoly.reverse.toPowerSeries = 1`. -/
theorem seqZeta_trace_pow_mul_charpoly_reverse {K V : Type*} [Field K] [IsAlgClosed K]
    [Algebra ℚ K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (f : Module.End K V) :
    PowerSeries.seqZeta (fun m ↦ LinearMap.trace K V (f ^ m)) *
      f.charpoly.reverse.toPowerSeries = 1 := by
  rw [PowerSeries.seqZeta_congr (fun m _ ↦ trace_pow_eq_sum_roots_charpoly f m),
    show f.charpoly.reverse.toPowerSeries =
      (f.charpoly.roots.map fun α ↦ (1 - PowerSeries.C α * PowerSeries.X : K⟦X⟧)).prod by
      change Polynomial.coeToPowerSeries.ringHom f.charpoly.reverse = _
      rw [charpoly_reverse_eq_prod_one_sub_C_mul_X, map_multiset_prod, Multiset.map_map]
      exact congrArg Multiset.prod (Multiset.map_congr rfl fun α _ ↦ by simp)]
  generalize f.charpoly.roots = s
  induction s using Multiset.induction with
  | empty => simp only [Multiset.map_zero, Multiset.sum_zero, Multiset.prod_zero, mul_one];
             exact PowerSeries.seqZeta_zero
  | cons α t ih =>
    rw [show (fun m ↦ ((α ::ₘ t).map fun β ↦ β ^ m).sum) =
        (fun m ↦ α ^ m + (t.map fun β ↦ β ^ m).sum) by ext m; simp,
      PowerSeries.seqZeta_add_apply, Multiset.map_cons, Multiset.prod_cons,
      mul_mul_mul_comm, PowerSeries.seqZeta_geom_mul_one_sub, ih, mul_one]

/-- Concrete nontrivial witness for `seqZeta_trace_pow_mul_charpoly_reverse` on multiplication by
`2` on `ℂ`: `seqZeta (fun m ↦ Tr((2 • id) ^ m)) * (1 - 2 X) = 1`. -/
theorem seqZeta_trace_pow_mul_charpoly_reverse_two_smul_id :
    PowerSeries.seqZeta (fun m ↦
        LinearMap.trace ℂ ℂ (((2 : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) ^ m)) *
      (1 - Polynomial.C (2 : ℂ) * Polynomial.X).toPowerSeries = 1 := by
  let f : Module.End ℂ ℂ := (2 : ℂ) • LinearMap.id
  obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp <| by
    rw [← (IsAlgClosed.splits f.charpoly).natDegree_eq_card_roots, f.charpoly_natDegree,
      Module.finrank_self]
  have htr : a = 2 := by simpa [f, ha] using (trace_pow_eq_sum_roots_charpoly f 1).symm
  simpa [f, charpoly_reverse_eq_prod_one_sub_C_mul_X, ha, htr] using
    seqZeta_trace_pow_mul_charpoly_reverse f

/-- Existential summary of `seqZeta_trace_pow_mul_charpoly_reverse`. -/
theorem exists_poly_seqZeta_trace_pow_mul_eq_one {K V : Type*} [Field K] [IsAlgClosed K]
    [Algebra ℚ K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (f : Module.End K V) :
    ∃ P : Polynomial K, P.coeff 0 = 1 ∧ P.natDegree ≤ Module.finrank K V ∧
      PowerSeries.seqZeta (fun m ↦ LinearMap.trace K V (f ^ m)) * P.toPowerSeries = 1 :=
  ⟨f.charpoly.reverse, charpoly_reverse_coeff_zero f, charpoly_reverse_natDegree_le f,
    seqZeta_trace_pow_mul_charpoly_reverse f⟩

/-- **Under standard Lean axioms, complex embedding $\overline{\mathbb{Q}}_\ell \hookrightarrow
\mathbb{C}$**. -/
theorem nonempty_ringHom_algebraicClosure_padic_complex (ℓ : ℕ) [Fact ℓ.Prime] :
    Nonempty (AlgebraicClosure ℚ_[ℓ] →+* ℂ) := by
  have hpad : #ℚ_[ℓ] ≤ 𝔠 :=
    (Cardinal.mk_le_of_surjective Quotient.mk''_surjective).trans <|
      (Cardinal.mk_le_of_injective (f := fun s : CauSeq ℚ (padicNorm ℓ) ↦ (s : ℕ → ℚ))
        fun _ _ h ↦ Subtype.ext h).trans <| by
        rw [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.mk_nat, ← Cardinal.aleph0_power_aleph0,
          Cardinal.lift_id, Cardinal.lift_id]
        exact Cardinal.power_le_power_right (Cardinal.mk_le_aleph0 (α := ℚ))
  have hle : #(AlgebraicClosure ℚ_[ℓ]) ≤ 𝔠 :=
    (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])).trans
      (max_le hpad Cardinal.aleph0_le_continuum)
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℤ (AlgebraicClosure ℚ_[ℓ])
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis ℤ ℂ
  have hs_le : #s ≤ #t := by
    rw [← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht
      (le_of_eq Cardinal.mk_int) (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum),
      Cardinal.mk_complex]
    exact (Cardinal.mk_le_of_injective Subtype.val_injective).trans hle
  obtain ⟨j⟩ : Nonempty (s ↪ t) := Cardinal.lift_mk_le.{0, 0, 0}.mp (by simpa using hs_le)
  let A := Algebra.adjoin ℤ (Set.range (Subtype.val : s → AlgebraicClosure ℚ_[ℓ]))
  let φ : A →+* ℂ :=
    ((Algebra.adjoin ℤ (Set.range (Subtype.val : t → ℂ))).val.toRingHom.comp
      ht.1.aevalEquiv.toRingEquiv.toRingHom).comp
      ((MvPolynomial.rename j).toRingHom.comp hs.1.aevalEquiv.symm.toRingEquiv.toRingHom)
  let : Algebra A ℂ := φ.toAlgebra
  have : FaithfulSMul A ℂ := (faithfulSMul_iff_algebraMap_injective A ℂ).mpr
    (((Subtype.val_injective.comp ht.1.aevalEquiv.injective).comp
      (MvPolynomial.rename_injective j j.injective)).comp hs.1.aevalEquiv.symm.injective)
  have : Algebra.IsAlgebraic A (AlgebraicClosure ℚ_[ℓ]) := hs.isAlgebraic
  exact ⟨(IsAlgClosed.lift (R := A) (S := AlgebraicClosure ℚ_[ℓ]) (M := ℂ)).toRingHom⟩

/-- The $\ell$-adic Euler characteristic
$\chi_\ell(X / k, d) = \sum_{i = 0}^{2 d} (-1)^i \dim_{\overline{\mathbb{Q}}_\ell}
H^i(X_{\bar{k}}, \overline{\mathbb{Q}}_\ell)$. -/
noncomputable def Scheme.ellAdicEulerChar {k : Type u} [Field k] {X : Scheme.{u}}
    (a : X ⟶ Spec (.of k)) (ℓ d : ℕ) [Fact ℓ.Prime] : ℤ :=
  ∑ i : Fin (2 * d + 1),
    (-1 : ℤ) ^ i.val *
      (Module.finrank (AlgebraicClosure ℚ_[ℓ])
        ((geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ i.val) : ℤ)

/-- Definitional expansion of `AlgebraicGeometry.Scheme.ellAdicEulerChar`. -/
theorem Scheme.ellAdicEulerChar_def {k : Type u} [Field k] {X : Scheme.{u}}
    (a : X ⟶ Spec (.of k)) (ℓ d : ℕ) [Fact ℓ.Prime] :
    Scheme.ellAdicEulerChar a ℓ d =
      ∑ i : Fin (2 * d + 1),
        (-1 : ℤ) ^ i.val *
          (Module.finrank (AlgebraicClosure ℚ_[ℓ])
            ((geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ i.val) : ℤ) := rfl

/-- In relative dimension `0`, `ellAdicEulerChar` equals the degree-`0` $\ell$-adic Betti number. -/
@[simp, grind =]
theorem Scheme.ellAdicEulerChar_zero {k : Type u} [Field k] {X : Scheme.{u}}
    (a : X ⟶ Spec (.of k)) (ℓ : ℕ) [Fact ℓ.Prime] :
    Scheme.ellAdicEulerChar a ℓ 0 =
      (Module.finrank (AlgebraicClosure ℚ_[ℓ])
        ((geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ 0) : ℤ) := by
  simp [Scheme.ellAdicEulerChar]

end AlgebraicGeometry
