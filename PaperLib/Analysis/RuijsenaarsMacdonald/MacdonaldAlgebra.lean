module

public import PaperLib.Analysis.MacdonaldPolynomialsAt.DifferenceOperator.Basic
public import PaperLib.Analysis.MacdonaldPolynomialsAt.Specialization

import TauCeti.Data.Fin.StrictAnti
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant

/-!
# Macdonald Algebra: Simultaneous Triangular Eigenbases and Higher-Order Macdonald Operators

This module develops the core operator-algebraic infrastructure for the trigonometric
Ruijsenaars--Macdonald commuting family:

1. **Simultaneous triangular eigenbases (`LinearMap.existsUnique_triangular_eigenvector`)**:
   given a basis `b : Module.Basis α K V` indexed by a finite partial order `α` and a family of
   pairwise commuting, upper-triangular linear endomorphisms `T r` whose joint eigenvalues `c r`
   separate `α`, there exists a unique simultaneous eigenbasis `P` unitriangularly expanding in `b`.
2. **Higher-order Macdonald $q$-difference operators**: coordinate-subset $q$-shifts
   `MvPolynomial.qShiftSubset`, cleared weights `RuijsenaarsMacdonald.clearedWeightR`,
   Vandermonde-cleared
   higher Macdonald operators `RuijsenaarsMacdonald.macdonaldClearedHigherOp`, antisymmetric
   Vandermonde
   division `RuijsenaarsMacdonald.exists_symmetric_mul_vandermondeProd_of_antisymmetric` over
   characteristic-zero
   fields, symmetric-polynomial restriction `RuijsenaarsMacdonald.macdonaldHigherSymmOp`, and higher
   Macdonald eigenvalues `RuijsenaarsMacdonald.macdonaldHigherEigenvalue`.

## Main declarations

* `LinearMap.existsUnique_triangular_eigenvector`: existence and uniqueness of a simultaneous
  unitriangular eigenbasis for commuting upper-triangular operators with separating eigenvalues.
* `MvPolynomial.qShiftSubset`: coordinate-subset $q$-shift $R$-algebra endomorphism on
  `MvPolynomial σ R`, with monomial, homogeneity, renaming, and evaluation APIs.
* `RuijsenaarsMacdonald.clearedWeightR`, `RuijsenaarsMacdonald.macdonaldClearedHigherOp`:
  Vandermonde-cleared weights and
  higher-order Macdonald $q$-difference operators
  (`RuijsenaarsMacdonald.macdonaldClearedHigherOp_zero`,
  `RuijsenaarsMacdonald.macdonaldClearedHigherOp_one`,
  `RuijsenaarsMacdonald.macdonaldClearedHigherOp_gt`).
* `RuijsenaarsMacdonald.betaWeight`, `RuijsenaarsMacdonald.antisymmetric_eq_sum_alternant`,
  `RuijsenaarsMacdonald.exists_symmetric_mul_vandermondeProd_of_antisymmetric`,
  `RuijsenaarsMacdonald.macdonaldHigherSymmOp`,
  `RuijsenaarsMacdonald.macdonaldHigherEigenvalue`: antisymmetric Vandermonde division over
  characteristic-zero
  fields, restricted higher Macdonald operators on `TauCeti.symmetricHomogeneousSubmodule`, and
  higher Macdonald eigenvalues.

## References

* Masatoshi Noumi, Ayako Sano, *An infinite family of higher-order difference operators that
  commute with Ruijsenaars operators of type A*, arXiv:2012.03135 (2021) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

/-! ### Simultaneous triangular eigenbasis theorem -/

namespace LinearMap

section TriangularEigenbasis

private theorem mem_span_lt_repr_eq_zero {α K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [PartialOrder α] (b : Module.Basis α K V) {μ η : α} {v : V}
    (hv : v ∈ Submodule.span K (b '' {ν : α | ν < μ})) (hη : ¬ η < μ) :
    b.repr v η = 0 := by
  classical
  induction hv using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨ν, hν, rfl⟩
    rw [Module.Basis.repr_self, Finsupp.single_apply, ite_eq_right]
    exact fun h ↦ hη (h ▸ hν)
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul a x _ hx => simp [hx]

private theorem mapsTo_span_lt {α K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [PartialOrder α] (b : Module.Basis α K V) (T : ι → V →ₗ[K] V) (c : ι → α → K)
    (htri : ∀ r μ, T r (b μ) - c r μ • b μ ∈ Submodule.span K (b '' {ν | ν < μ}))
    (r : ι) {μ : α} {v : V} (hv : v ∈ Submodule.span K (b '' {ν : α | ν < μ})) :
    T r v ∈ Submodule.span K (b '' {ν : α | ν < μ}) := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨ν, hν, rfl⟩
    have hsub : Submodule.span K (b '' {ζ : α | ζ < ν}) ≤
        Submodule.span K (b '' {ζ : α | ζ < μ}) :=
      Submodule.span_mono (Set.image_mono fun ζ hζ ↦ lt_trans hζ hν)
    have hdiff := hsub (htri r ν)
    have hmem : c r ν • b ν ∈ Submodule.span K (b '' {ζ : α | ζ < μ}) :=
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨ν, hν, rfl⟩)
    simpa using Submodule.add_mem _ hdiff hmem
  | zero => simp
  | add x y _ _ hx hy => simpa [map_add] using Submodule.add_mem _ hx hy
  | smul a x _ hx => simpa [map_smul] using Submodule.smul_mem _ a hx

/-- **Simultaneous triangular eigenbasis theorem**: given a basis `b` indexed by a finite partial
order `α` and a family of pairwise commuting upper-triangular endomorphisms `T r` whose joint
eigenvalue maps `c r` separate `α`, there is a unique unitriangular family `P : α → V` of
simultaneous eigenvectors with eigenvalues `c r μ`. -/
theorem existsUnique_triangular_eigenvector {α K V ι : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Finite α] [PartialOrder α] (b : Module.Basis α K V)
    (T : ι → V →ₗ[K] V) (c : ι → α → K)
    (hcomm : ∀ r s, T r ∘ₗ T s = T s ∘ₗ T r)
    (htri : ∀ r μ, T r (b μ) - c r μ • b μ ∈ Submodule.span K (b '' {ν | ν < μ}))
    (hsep : ∀ μ ν, (∀ r, c r μ = c r ν) → μ = ν) :
    ∃! P : α → V, ∀ μ : α,
      (P μ - b μ ∈ Submodule.span K (b '' {ν | ν < μ})) ∧ ∀ r, T r (P μ) = c r μ • P μ := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have huniq : ∀ μ : α, ∀ v ∈ Submodule.span K (b '' {ν : α | ν < μ}),
      (∀ r, T r v = c r μ • v) → v = 0 := by
    intro μ v hv heig
    by_contra hv0
    have hsupp : (b.repr v).support.Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty, ne_eq, Finsupp.support_eq_empty]
      exact fun h ↦ hv0 (b.repr.injective (h.trans (map_zero b.repr).symm))
    obtain ⟨ν₀, hν₀_mem, hν₀_max⟩ := (b.repr v).support.exists_max_image
      (fun ν : α ↦ (Finset.univ.filter (· < ν)).card) hsupp
    have hν₀_ne : b.repr v ν₀ ≠ 0 := Finsupp.mem_support_iff.mp hν₀_mem
    have hν₀_lt : ν₀ < μ := by
      by_contra hnot
      exact hν₀_ne (mem_span_lt_repr_eq_zero b hv hnot)
    have hmax : ∀ ν ∈ (b.repr v).support, ¬ ν₀ < ν := by
      intro ν hν hlt
      have hsub : Finset.univ.filter (· < ν₀) ⊂ Finset.univ.filter (· < ν) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨ν₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, by simp⟩
        · intro ζ hζ
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hζ).2 hlt⟩
      exact absurd (Finset.card_lt_card hsub) (not_lt.mpr (hν₀_max ν hν))
    have hc_eq : ∀ r, c r ν₀ = c r μ := by
      intro r
      have h1 : b.repr (T r v) ν₀ = c r μ * b.repr v ν₀ := by
        rw [heig r, map_smul, smul_apply, smul_eq_mul]
      have hv_sum : v = ∑ ν : α, b.repr v ν • b ν := (b.sum_repr v).symm
      have h2 : b.repr (T r v) ν₀ = b.repr v ν₀ * c r ν₀ := by
        conv_lhs => rw [hv_sum, map_sum, map_sum]
        rw [← FunLike.evalAddMonoidHom_apply, map_sum, Finset.sum_eq_single ν₀]
        · simp only [FunLike.evalAddMonoidHom_apply, map_smul, smul_apply, smul_eq_mul]
          have hrem : b.repr (T r (b ν₀)) ν₀ = c r ν₀ := by
            have hd := mem_span_lt_repr_eq_zero b (htri r ν₀) (lt_irrefl ν₀)
            rwa [map_sub, map_smul, sub_apply, smul_apply,
              Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one,
              sub_eq_zero] at hd
          rw [hrem]
        · intro ν _ hne
          simp only [FunLike.evalAddMonoidHom_apply, map_smul, smul_apply, smul_eq_mul]
          by_cases hmem : ν ∈ (b.repr v).support
          · have hd := mem_span_lt_repr_eq_zero b (htri r ν) (hmax ν hmem)
            rw [map_sub, map_smul, sub_apply, smul_apply,
              Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm hne), smul_zero, sub_zero]
              at hd
            rw [hd, mul_zero]
          · simp [Finsupp.notMem_support_iff.mp hmem]
        · exact fun hnot ↦ absurd (Finset.mem_univ ν₀) hnot
      exact mul_right_cancel₀ hν₀_ne (by rw [mul_comm, ← h2, h1])
    exact hν₀_lt.ne (hsep ν₀ μ hc_eq)
  have hex : ∀ μ : α, ∃ v : V,
      (v - b μ ∈ Submodule.span K (b '' {ν : α | ν < μ})) ∧ ∀ r, T r v = c r μ • v := by
    intro μ
    let W (η : α) : Submodule K V := Submodule.span K (b '' {ν : α | ν < η})
    let S (ν : α) : Module.End K V :=
      if h : ν < μ then
        let r := Classical.choose (not_forall.mp (mt (hsep ν μ) h.ne))
        (c r μ - c r ν)⁻¹ • (T r - c r ν • LinearMap.id)
      else LinearMap.id
    have hS_comm_T : ∀ ν r, Commute (S ν) (T r) := fun ν r ↦ by
      dsimp only [S]
      split_ifs with h
      · exact ((show Commute (T _) (T r) from hcomm _ r).sub_left
          ((Commute.one_left _).smul_left _)).smul_left _
      · exact Commute.one_left _
    have hS_comm : ∀ ν₁ ν₂, Commute (S ν₁) (S ν₂) := fun ν₁ ν₂ ↦ by
      change Commute (S ν₁) (if h : ν₂ < μ then _ else LinearMap.id)
      split_ifs with h₂
      · set r₂ := Classical.choose (not_forall.mp (mt (hsep ν₂ μ) h₂.ne))
        exact ((hS_comm_T ν₁ r₂).sub_right ((Commute.one_right _).smul_right _)).smul_right _
      · exact Commute.one_right _
    have hS_maps : ∀ ν η {v : V}, v ∈ W η → S ν v ∈ W η := fun ν η v hv ↦ by
      dsimp only [S]
      split_ifs with h
      · exact Submodule.smul_mem _ _
          (Submodule.sub_mem _ (mapsTo_span_lt b T c htri _ hv) (Submodule.smul_mem _ _ hv))
      · exact hv
    have hS_sub : ∀ ν, S ν (b μ) - b μ ∈ W μ := fun ν ↦ by
      dsimp only [S]
      split_ifs with h
      · set r := Classical.choose (not_forall.mp (mt (hsep ν μ) h.ne))
        have hne : c r μ - c r ν ≠ 0 :=
          sub_ne_zero.mpr (Ne.symm (Classical.choose_spec (not_forall.mp (mt (hsep ν μ) h.ne))))
        have heq : (c r μ - c r ν)⁻¹ • (T r (b μ) - c r ν • b μ) - b μ =
            (c r μ - c r ν)⁻¹ • (T r (b μ) - c r μ • b μ) := by
          rw [smul_sub, smul_sub, ← smul_assoc, ← smul_assoc, smul_eq_mul, smul_eq_mul]
          have h1 : (c r μ - c r ν)⁻¹ * c r μ = 1 + (c r μ - c r ν)⁻¹ * c r ν := by
            field_simp; ring
          rw [h1, add_smul, one_smul]; abel
        simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply]
        rw [heq]; exact Submodule.smul_mem _ _ (htri r μ)
      · simp
    have hS_kill : ∀ {ν : α}, ν < μ → S ν (b ν) ∈ W ν := fun {ν} hν ↦ by
      dsimp only [S]; split_ifs; exact Submodule.smul_mem _ _ (htri _ ν)
    let Q (F : Finset α) : Module.End K V :=
      F.noncommProd S fun x _ y _ _ ↦ hS_comm x y
    have hQ_sub : ∀ F : Finset α, Q F (b μ) - b μ ∈ W μ := fun F ↦ by
      induction F using Finset.induction_on with
      | empty =>
        have h1 : Q ∅ = 1 := Finset.noncommProd_empty S _
        rw [h1, one_apply_eq_self, sub_self]; exact (W μ).zero_mem
      | insert a F ha ih =>
        have hQ_ins : Q (insert a F) = S a * Q F :=
          Finset.noncommProd_insert_of_notMem F a S (fun x _ y _ _ ↦ hS_comm x y) ha
        rw [hQ_ins, mul_apply_eq_comp]
        have h1 : S a (Q F (b μ)) - S a (b μ) ∈ W μ := by rw [← map_sub]; exact hS_maps a μ ih
        simpa [sub_add_sub_cancel] using Submodule.add_mem _ h1 (hS_sub a)
    have hQ_comm : ∀ F : Finset α, ∀ r, Commute (Q F) (T r) := fun F r ↦
      (Finset.noncommProd_commute F S _ (T r) fun x _ ↦ (hS_comm_T x r).symm).symm
    have hQ_vanish : ∀ k : ℕ, ∀ ξ : α, (Finset.univ.filter (· < ξ)).card = k →
        ∀ F : Finset α, (∀ ζ ∈ F, ζ < μ) → ξ ∈ F → (∀ ζ : α, ζ < ξ → ζ ∈ F) →
        Q F (b ξ) = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro ξ hcard F hF_lt hξ hdown
        have hsplit : Q F = Q (F.erase ξ) * S ξ :=
          (Finset.noncommProd_erase_mul F hξ S (fun x _ y _ _ ↦ hS_comm x y)).symm
        rw [hsplit, mul_apply_eq_comp]
        refine Submodule.span_induction
          (p := fun x _ ↦ Q (F.erase ξ) x = 0)
          (fun x hx ↦ ?_) (by simp) (fun _ _ _ _ hx hy ↦ by simp [hx, hy])
          (fun _ _ _ hx ↦ by simp [hx]) (hS_kill (hF_lt ξ hξ))
        rcases hx with ⟨ζ, hζ, rfl⟩
        have hlt_card : (Finset.univ.filter (· < ζ)).card < k := by
          rw [← hcard]
          refine Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨fun η hη ↦ ?_, fun heq ↦ ?_⟩)
          · exact Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hη).2 hζ⟩
          · have hmem : ζ ∈ Finset.univ.filter (· < ζ) :=
              heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hζ⟩
            exact lt_irrefl ζ (Finset.mem_filter.mp hmem).2
        exact ih _ hlt_card ζ rfl (F.erase ξ)
          (fun η hη ↦ hF_lt η (Finset.mem_of_mem_erase hη))
          (Finset.mem_erase.mpr ⟨hζ.ne, hdown ζ hζ⟩)
          (fun η hη ↦ Finset.mem_erase.mpr ⟨(lt_trans hη hζ).ne, hdown η (lt_trans hη hζ)⟩)
    let A : Finset α := Finset.univ.filter (· < μ)
    refine ⟨Q A (b μ), hQ_sub A, fun r ↦ ?_⟩
    rw [← sub_eq_zero]
    have hdiff_eq : T r (Q A (b μ)) - c r μ • Q A (b μ) =
        Q A (T r (b μ) - c r μ • b μ) := by
      have hc := DFunLike.congr_fun (hQ_comm A r).eq (b μ)
      simp only [mul_apply_eq_comp, map_sub, map_smul] at hc ⊢
      rw [hc]
    rw [hdiff_eq]
    refine Submodule.span_induction (p := fun x _ ↦ Q A x = 0)
      (fun x hx ↦ ?_) (by simp) (fun _ _ _ _ hx hy ↦ by simp [hx, hy])
      (fun _ _ _ hx ↦ by simp [hx]) (htri r μ)
    rcases hx with ⟨ξ, hξ, rfl⟩
    exact hQ_vanish _ ξ rfl A (fun ζ hζ ↦ (Finset.mem_filter.mp hζ).2)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hξ⟩)
      (fun ζ hζ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans hζ hξ⟩)
  refine ⟨fun μ ↦ Classical.choose (hex μ), fun μ ↦ Classical.choose_spec (hex μ),
    fun P hP ↦ funext fun μ ↦ ?_⟩
  set Qμ := Classical.choose (hex μ)
  obtain ⟨hQ_tri, hQ_eig⟩ := Classical.choose_spec (hex μ)
  obtain ⟨hP_tri, hP_eig⟩ := hP μ
  rw [← sub_eq_zero]
  refine huniq μ (P μ - Qμ) ?_ fun r ↦ ?_
  · simpa only [sub_sub_sub_cancel_right] using Submodule.sub_mem _ hP_tri hQ_tri
  · rw [map_sub, hP_eig r, hQ_eig r, smul_sub]

end TriangularEigenbasis

end LinearMap

/-! ### Coordinate-subset q-shift endomorphisms -/

namespace MvPolynomial

section QShiftSubset

variable {σ τ R S : Type*} [CommSemiring R] [CommSemiring S]

/-- For a scalar $q \in R$ and a finite subset $I \subseteq \sigma$, `MvPolynomial.qShiftSubset q I`
is the $R$-algebra endomorphism on $R[X_\sigma]$ sending $X_i \mapsto q X_i$ for $i \in I$ and
fixing $X_j$ for $j \notin I$. -/
noncomputable def qShiftSubset (q : R) (I : Finset σ) :
    MvPolynomial σ R →ₐ[R] MvPolynomial σ R := by
  classical
  exact aeval (fun i ↦ if i ∈ I then C q * X i else X i)

/-- Explicit `MvPolynomial.aeval` definition of `MvPolynomial.qShiftSubset`. -/
theorem qShiftSubset_def [DecidableEq σ] (q : R) (I : Finset σ) :
    qShiftSubset q I = aeval (fun i ↦ if i ∈ I then C q * X i else X i) := by
  ext i
  classical
  simp only [qShiftSubset, aeval_X]
  split_ifs <;> rfl

/-- On a variable $X_i$ with $i \in I$, `MvPolynomial.qShiftSubset q I` scales $X_i$ by $q$. -/
@[simp, grind =]
theorem qShiftSubset_X_of_mem (q : R) {I : Finset σ} {i : σ} (hi : i ∈ I) :
    qShiftSubset q I (X i) = C q * X i := by
  classical
  simp [qShiftSubset, hi]

/-- On a variable $X_j$ with $j \notin I$, `MvPolynomial.qShiftSubset q I` fixes $X_j$. -/
@[simp, grind =]
theorem qShiftSubset_X_of_notMem (q : R) {I : Finset σ} {j : σ} (hj : j ∉ I) :
    qShiftSubset q I (X j) = X j := by
  classical
  simp [qShiftSubset, hj]

/-- Conditional variable evaluation formula for `MvPolynomial.qShiftSubset` under decidable
equality on $\sigma$. -/
theorem qShiftSubset_X [DecidableEq σ] (q : R) (I : Finset σ) (i : σ) :
    qShiftSubset q I (X i) = if i ∈ I then C q * X i else X i := by
  by_cases hi : i ∈ I <;> simp [hi]

/-- Coordinate-subset $q$-shift fixes constant polynomials `C r`. -/
@[grind =]
theorem qShiftSubset_C (q : R) (I : Finset σ) (r : R) :
    qShiftSubset q I (C r) = C r := by
  simp

/-- Shifting along the empty subset acts as the identity. -/
@[simp, grind =]
theorem qShiftSubset_empty (q : R) (f : MvPolynomial σ R) :
    qShiftSubset q (∅ : Finset σ) f = f := by
  have h : qShiftSubset q (∅ : Finset σ) = AlgHom.id R (MvPolynomial σ R) :=
    algHom_ext fun i ↦ by simp
  exact DFunLike.congr_fun h f

/-- Shifting along a singleton `{i}` agrees with `MvPolynomial.qShift q i`. -/
@[simp, grind =]
theorem qShiftSubset_singleton (q : R) (i : σ) (f : MvPolynomial σ R) :
    qShiftSubset q {i} f = qShift q i f := by
  classical
  have h : qShiftSubset q ({i} : Finset σ) = qShift q i :=
    algHom_ext fun j ↦ by
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
  exact DFunLike.congr_fun h f

/-- Inserting an element $i \notin I$ composes `qShift q i` with `qShiftSubset q I`. -/
theorem qShiftSubset_insert [DecidableEq σ] (q : R) {I : Finset σ} {i : σ} (hi : i ∉ I)
    (f : MvPolynomial σ R) :
    qShiftSubset q (insert i I) f = qShift q i (qShiftSubset q I f) := by
  have h : qShiftSubset q (insert i I) = (qShift q i).comp (qShiftSubset q I) :=
    algHom_ext fun j ↦ by
      by_cases hj : j = i
      · subst hj; simp [hi]
      · by_cases hjI : j ∈ I <;> simp [hj, hjI]
  exact DFunLike.congr_fun h f

/-- Coordinate-subset $1$-shift acts as the identity on every polynomial. -/
@[simp, grind =]
theorem qShiftSubset_one_left (I : Finset σ) (f : MvPolynomial σ R) :
    qShiftSubset (1 : R) I f = f := by
  have h : qShiftSubset (1 : R) I = AlgHom.id R (MvPolynomial σ R) :=
    algHom_ext fun j ↦ by
      classical
      by_cases hj : j ∈ I <;> simp [hj]
  exact DFunLike.congr_fun h f

/-- Coordinate-subset $q$-shifts on the same subset compose multiplicatively in $q$. -/
theorem qShiftSubset_mul_left (q₁ q₂ : R) (I : Finset σ) (f : MvPolynomial σ R) :
    qShiftSubset (q₁ * q₂) I f = qShiftSubset q₁ I (qShiftSubset q₂ I f) := by
  have h : qShiftSubset (q₁ * q₂) I = (qShiftSubset q₁ I).comp (qShiftSubset q₂ I) :=
    algHom_ext fun j ↦ by
      classical
      by_cases hj : j ∈ I
      · simp [hj, mul_assoc, mul_comm (C q₁) (C q₂)]
      · simp [hj]
  exact DFunLike.congr_fun h f

/-- Coordinate-subset $q$-shifts commute for arbitrary parameters and subsets. -/
theorem qShiftSubset_comm (q₁ q₂ : R) (I J : Finset σ) (f : MvPolynomial σ R) :
    qShiftSubset q₁ I (qShiftSubset q₂ J f) = qShiftSubset q₂ J (qShiftSubset q₁ I f) := by
  have h : (qShiftSubset q₁ I).comp (qShiftSubset q₂ J) =
      (qShiftSubset q₂ J).comp (qShiftSubset q₁ I) :=
    algHom_ext fun j ↦ by
      classical
      by_cases hjI : j ∈ I <;> by_cases hjJ : j ∈ J <;> simp [hjI, hjJ, mul_left_comm (C q₁)]
  exact DFunLike.congr_fun h f

/-- Applying `MvPolynomial.qShiftSubset q I` scales a monomial $c X^d$ by
$q^{\sum_{i \in I} d_i}$. -/
@[simp, grind =]
theorem qShiftSubset_monomial (q : R) (I : Finset σ) (d : σ →₀ ℕ) (c : R) :
    qShiftSubset q I (monomial d c) = monomial d (c * q ^ (∑ i ∈ I, d i)) := by
  classical
  rw [monomial_eq, map_mul, qShiftSubset_C, Finsupp.prod, map_prod]
  have hprod : ∏ x ∈ d.support, qShiftSubset q I (X x ^ d x) =
      C (q ^ (∑ i ∈ I, d i)) * ∏ x ∈ d.support, (X x : MvPolynomial σ R) ^ d x := by
    have hsum : ∑ i ∈ I, d i = ∑ x ∈ d.support.filter (· ∈ I), d x := by
      rw [← Finset.sum_filter_add_sum_filter_not I (· ∈ d.support),
        Finset.sum_eq_zero (fun x hx ↦
          Finsupp.notMem_support_iff.mp (Finset.mem_filter.mp hx).2), add_zero]
      exact Finset.sum_congr (by ext x; simp [Finset.mem_filter, and_comm]) fun _ _ ↦ rfl
    rw [hsum]
    have hfac : ∀ x ∈ d.support, qShiftSubset q I ((X x : MvPolynomial σ R) ^ d x) =
        (if x ∈ I then C (q ^ d x) else 1) * X x ^ d x := by
      intro x _
      by_cases hx : x ∈ I
      · rw [ite_eq_left hx, map_pow, qShiftSubset_X_of_mem q hx, mul_pow, map_pow]
      · rw [ite_eq_right hx, map_pow, qShiftSubset_X_of_notMem q hx, one_mul]
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib]
    congr 1
    rw [← Finset.prod_filter (p := (· ∈ I)), ← map_prod, Finset.prod_pow_eq_pow_sum]
  rw [hprod, ← mul_assoc, ← map_mul, ← Finsupp.prod, ← monomial_eq]

/-- The coefficient of $X^d$ in `MvPolynomial.qShiftSubset q I f` equals
`f.coeff d * q ^ ∑ i ∈ I, d i`. -/
@[simp, grind =]
theorem coeff_qShiftSubset (q : R) (I : Finset σ) (f : MvPolynomial σ R) (d : σ →₀ ℕ) :
    (qShiftSubset q I f).coeff d = f.coeff d * q ^ (∑ i ∈ I, d i) := by
  classical
  conv_lhs => rw [f.as_sum]
  rw [map_sum, coeff_sum]
  simp only [qShiftSubset_monomial, coeff_monomial]
  rw [Finset.sum_ite_eq]
  by_cases hd : d ∈ f.support
  · rw [ite_eq_left hd]
  · rw [ite_eq_right hd, Finsupp.notMem_support_iff.mp hd, zero_mul]

/-- Coordinate-subset $q$-shift preserves homogeneity of any degree $n$. -/
theorem IsHomogeneous.qShiftSubset {f : MvPolynomial σ R} {n : ℕ} (hf : f.IsHomogeneous n)
    (q : R) (I : Finset σ) : (MvPolynomial.qShiftSubset q I f).IsHomogeneous n :=
  fun _ hd ↦ hf fun h0 ↦ hd (by rw [coeff_qShiftSubset, h0, zero_mul])

/-- Mapping coefficients along a semiring homomorphism $\varphi : R \to+* S$ intertwines
`MvPolynomial.qShiftSubset q I` with `MvPolynomial.qShiftSubset (φ q) I`. -/
theorem map_qShiftSubset (φ : R →+* S) (q : R) (I : Finset σ) (f : MvPolynomial σ R) :
    map φ (qShiftSubset q I f) = qShiftSubset (φ q) I (map φ f) := by
  have h : (map φ).comp (qShiftSubset q I).toRingHom =
      (qShiftSubset (φ q) I).toRingHom.comp (map φ) :=
    ringHom_ext (fun _ ↦ by simp) fun j ↦ by
      classical
      by_cases hj : j ∈ I <;> simp [hj]
  exact DFunLike.congr_fun h f

/-- Variable renaming along an injective map $\pi : \sigma \to \tau$ intertwines
`MvPolynomial.qShiftSubset`:
$\mathrm{rename}\,\pi (T_{q, I} f) = T_{q, \pi(I)}(\mathrm{rename}\,\pi f)$. -/
theorem rename_qShiftSubset {π : σ → τ} (hπ : Function.Injective π) (q : R) (I : Finset σ)
    (f : MvPolynomial σ R) :
    rename π (qShiftSubset q I f) = qShiftSubset q (I.map ⟨π, hπ⟩) (rename π f) := by
  have h : (rename π).comp (qShiftSubset q I) =
      (qShiftSubset q (I.map ⟨π, hπ⟩)).comp (rename π) :=
    algHom_ext fun j ↦ by
      by_cases hj : j ∈ I <;> simp [hj]
  exact DFunLike.congr_fun h f

/-- Evaluating a subset-$q$-shifted polynomial in any commutative $R$-algebra $A$ scales the
coordinates in $I$ by $q$. -/
theorem aeval_qShiftSubset {A : Type*} [CommSemiring A] [Algebra R A] [DecidableEq σ]
    (x : σ → A) (q : R) (I : Finset σ) (f : MvPolynomial σ R) :
    aeval x (qShiftSubset q I f) = aeval (fun i ↦ if i ∈ I then q • x i else x i) f := by
  have h : (aeval x).comp (qShiftSubset q I) =
      aeval (fun i ↦ if i ∈ I then q • x i else x i) :=
    algHom_ext fun j ↦ by
      by_cases hj : j ∈ I <;> simp [hj, Algebra.smul_def]
  exact DFunLike.congr_fun h f

/-- Evaluating a subset-$q$-shifted polynomial at $x : \sigma \to R$ scales the coordinates in $I$
by $q$. -/
theorem eval_qShiftSubset [DecidableEq σ] (x : σ → R) (q : R) (I : Finset σ)
    (f : MvPolynomial σ R) :
    eval x (qShiftSubset q I f) = eval (fun i ↦ if i ∈ I then q * x i else x i) f :=
  aeval_qShiftSubset x q I f

end QShiftSubset

end MvPolynomial

/-! ### Higher-order Vandermonde-cleared Macdonald operators -/

namespace RuijsenaarsMacdonald
open TauCeti

open MvPolynomial Finset

section HigherClearedOp

/-- The Vandermonde-cleared weight polynomial `clearedWeightR n t I` for a subset
$I \subseteq \mathrm{Fin}\,n$, defined as $\prod_{k < l} w_{k,l}(I)$ where $w_{k,l}(I)$ is
$t X_k - X_l$ if $k \in I \land l \notin I$, $X_k - t X_l$ if $l \in I \land k \notin I$, and
$X_k - X_l$ otherwise. -/
noncomputable def clearedWeightR (n : ℕ) {R : Type*} [CommRing R] (t : R)
    (I : Finset (Fin n)) : MvPolynomial (Fin n) R :=
  ∏ k : Fin n, ∏ l ∈ Finset.Ioi k,
    if k ∈ I ∧ l ∉ I then MvPolynomial.C t * MvPolynomial.X k - MvPolynomial.X l
    else if l ∈ I ∧ k ∉ I then MvPolynomial.X k - MvPolynomial.C t * MvPolynomial.X l
    else MvPolynomial.X k - MvPolynomial.X l

/-- Defining double-product formula for `RuijsenaarsMacdonald.clearedWeightR`. -/
theorem clearedWeightR_def (n : ℕ) {R : Type*} [CommRing R] (t : R) (I : Finset (Fin n)) :
    clearedWeightR n t I =
      ∏ k : Fin n, ∏ l ∈ Finset.Ioi k,
        if k ∈ I ∧ l ∉ I then MvPolynomial.C t * MvPolynomial.X k - MvPolynomial.X l
        else if l ∈ I ∧ k ∉ I then MvPolynomial.X k - MvPolynomial.C t * MvPolynomial.X l
        else MvPolynomial.X k - MvPolynomial.X l :=
  rfl

/-- On the empty subset, `RuijsenaarsMacdonald.clearedWeightR` equals `TauCeti.vandermondeProd`. -/
@[simp, grind =]
theorem clearedWeightR_empty (n : ℕ) {R : Type*} [CommRing R] (t : R) :
    clearedWeightR n t ∅ = vandermondeProd n R := by
  simp [clearedWeightR_def, vandermondeProd_def]

/-- On the full subset `Finset.univ`, `RuijsenaarsMacdonald.clearedWeightR` equals
`TauCeti.vandermondeProd`. -/
@[simp, grind =]
theorem clearedWeightR_univ (n : ℕ) {R : Type*} [CommRing R] (t : R) :
    clearedWeightR n t Finset.univ = vandermondeProd n R := by
  simp [clearedWeightR_def, vandermondeProd_def]

/-- On a singleton `{i}`, `RuijsenaarsMacdonald.clearedWeightR n t {i}` matches the $i$-th
Vandermonde-cleared
weight of `TauCeti.macdonaldClearedOp`. -/
theorem clearedWeightR_singleton (n : ℕ) {R : Type*} [CommRing R] (t : R) (i : Fin n) :
    clearedWeightR n t {i} =
      (-1) ^ (i : ℕ) *
        (∏ k : Fin n, ∏ l ∈ (Finset.Ioi k).filter (fun l ↦ k ≠ i ∧ l ≠ i),
          (MvPolynomial.X k - MvPolynomial.X l)) *
        ∏ j ∈ Finset.univ.erase i, (MvPolynomial.C t * MvPolynomial.X i - MvPolynomial.X j) := by
  rw [clearedWeightR_def]
  have hsplit : ∀ k : Fin n,
      ∏ l ∈ Ioi k,
        (if k ∈ ({i} : Finset (Fin n)) ∧ l ∉ ({i} : Finset (Fin n)) then C t * X k - X l
          else if l ∈ ({i} : Finset (Fin n)) ∧ k ∉ ({i} : Finset (Fin n)) then X k - C t * X l
          else X k - X l) =
      (∏ l ∈ (Ioi k).filter (fun l ↦ k ≠ i ∧ l ≠ i), (X k - X l)) *
        ∏ l ∈ (Ioi k).filter (fun l ↦ ¬(k ≠ i ∧ l ≠ i)),
          (if k = i ∧ l ≠ i then C t * X k - X l
            else if l = i ∧ k ≠ i then X k - C t * X l
            else X k - X l) := by
    intro k
    rw [← prod_filter_mul_prod_filter_not (Ioi k) (fun l ↦ k ≠ i ∧ l ≠ i)]
    congr 1
    · refine prod_congr rfl fun l hl ↦ ?_
      obtain ⟨hki, hli⟩ := (mem_filter.mp hl).2
      simp [hki, hli]
    · refine prod_congr rfl fun l _ ↦ by simp [mem_singleton]
  simp_rw [hsplit, prod_mul_distrib]
  have hrem : (∏ k : Fin n, ∏ l ∈ (Ioi k).filter (fun l ↦ ¬(k ≠ i ∧ l ≠ i)),
        (if k = i ∧ l ≠ i then (C t * X k - X l : MvPolynomial (Fin n) R)
          else if l = i ∧ k ≠ i then X k - C t * X l
          else X k - X l)) =
      (-1) ^ (i : ℕ) * ∏ j ∈ univ.erase i, (C t * X i - X j) := by
    have hfac : ∀ k : Fin n,
        (∏ l ∈ (Ioi k).filter (fun l ↦ ¬(k ≠ i ∧ l ≠ i)),
          (if k = i ∧ l ≠ i then (C t * X k - X l : MvPolynomial (Fin n) R)
            else if l = i ∧ k ≠ i then X k - C t * X l
            else X k - X l)) =
          if k < i then (X k - C t * X i)
          else if k = i then ∏ l ∈ Ioi i, (C t * X i - X l)
          else 1 := by
      intro k
      rcases lt_trichotomy k i with hki | rfl | hik
      · rw [ite_eq_left hki]
        have hf : (Ioi k).filter (fun l ↦ ¬(k ≠ i ∧ l ≠ i)) = {i} := by
          ext l
          simp only [mem_filter, mem_Ioi, not_and_or, not_not, mem_singleton]
          exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun h' ↦ absurd h' hki.ne) id,
            fun h ↦ ⟨h ▸ hki, Or.inr h⟩⟩
        rw [hf, prod_singleton, ite_eq_right (by simp [hki.ne]), ite_eq_left ⟨rfl, hki.ne⟩]
      · simp only [lt_irrefl, ite_false, ite_true]
        have hf : (Ioi k).filter (fun l ↦ ¬(k ≠ k ∧ l ≠ k)) = Ioi k := by ext l; simp
        rw [hf]
        refine prod_congr rfl fun l hl ↦ ?_
        simp [(mem_Ioi.mp hl).ne']
      · rw [ite_eq_right hik.asymm, ite_eq_right hik.ne']
        have hf : (Ioi k).filter (fun l ↦ ¬(k ≠ i ∧ l ≠ i)) = ∅ := by
          ext l
          simp only [mem_filter, mem_Ioi, not_and_or, not_not]
          refine ⟨?_, fun h ↦ absurd h (notMem_empty l)⟩
          exact fun ⟨hkl, h⟩ ↦ False.elim (h.elim hik.ne' fun hli ↦ hik.asymm (hli ▸ hkl))
        rw [hf, prod_empty]
    simp_rw [hfac]
    rw [← prod_filter_mul_prod_filter_not univ (· < i)]
    have hlt : ∏ k ∈ univ.filter (· < i),
        (if k < i then (X k - C t * X i : MvPolynomial (Fin n) R)
          else if k = i then ∏ l ∈ Ioi i, (C t * X i - X l) else 1) =
        (-1) ^ (i : ℕ) * ∏ k ∈ Iio i, (C t * X i - X k) := by
      have hf1 : univ.filter (· < i) = Iio i := by ext k; simp
      rw [hf1]
      trans (∏ k ∈ Iio i, ((-1 : MvPolynomial (Fin n) R) * (C t * X i - X k)))
      · exact prod_congr rfl fun k hk ↦ by rw [ite_eq_left (mem_Iio.mp hk)]; ring
      · rw [prod_mul_distrib, prod_const, Fin.card_Iio]
    have hge : ∏ k ∈ univ.filter (fun k ↦ ¬k < i),
        (if k < i then (X k - C t * X i : MvPolynomial (Fin n) R)
          else if k = i then ∏ l ∈ Ioi i, (C t * X i - X l) else 1) =
        ∏ l ∈ Ioi i, (C t * X i - X l) := by
      rw [prod_eq_single i]
      · simp
      · intro k hk hki
        simp only [mem_filter, mem_univ, true_and] at hk
        rw [ite_eq_right hk, ite_eq_right hki]
      · exact fun hi ↦ absurd (mem_filter.mpr ⟨mem_univ i, lt_irrefl i⟩) hi
    have hunion : Iio i ∪ Ioi i = univ.erase i := by
      ext j
      simp only [mem_union, mem_Iio, mem_Ioi, mem_erase, mem_univ, and_true]
      exact ne_iff_lt_or_gt.symm
    have hdisj : Disjoint (Iio i) (Ioi i) :=
      disjoint_left.mpr fun _ hj1 hj2 ↦ (mem_Iio.mp hj1).asymm (mem_Ioi.mp hj2)
    rw [hlt, hge, mul_assoc, ← prod_union hdisj, hunion]
  rw [hrem]
  ring

/-- Mapping coefficients along a ring homomorphism intertwines
`RuijsenaarsMacdonald.clearedWeightR`. -/
theorem map_clearedWeightR {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (t : R) (I : Finset (Fin n)) :
    MvPolynomial.map φ (clearedWeightR n t I) = clearedWeightR n (φ t) I := by
  simp only [clearedWeightR_def, map_prod]
  refine prod_congr rfl fun k _ ↦ prod_congr rfl fun l _ ↦ ?_
  split_ifs <;> simp

private theorem card_Ioi_fin (n : ℕ) (k : Fin n) :
    (Finset.Ioi k : Finset (Fin n)).card = n - 1 - (k : ℕ) := by
  have heq : (Finset.Ioi k : Finset (Fin n)) =
      (Finset.Ico ((k : ℕ) + 1) n).attach.map
        ⟨fun m ↦ ⟨m.val, (Finset.mem_Ico.mp m.property).2⟩,
          fun a b h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
    ext l
    simp only [mem_Ioi, mem_map, mem_attach, true_and, Subtype.exists, mem_Ico]
    exact ⟨fun hl ↦ ⟨l.val, ⟨hl, l.isLt⟩, Fin.ext rfl⟩,
      fun ⟨m, hm, hm'⟩ ↦ by rw [← hm']; exact hm.1⟩
  rw [heq, card_map, card_attach, Nat.card_Ico]
  have hk := k.isLt; omega

private theorem sum_staircase_fin (n : ℕ) :
    ∑ k : Fin n, (n - 1 - (k : ℕ)) = n * (n - 1) / 2 := by
  calc ∑ k : Fin n, (n - 1 - (k : ℕ))
      = ∑ k : Fin n, (Fin.rev k : ℕ) :=
        sum_congr rfl fun k _ ↦ by rw [Fin.val_rev]; have := k.isLt; omega
    _ = ∑ k : Fin n, (k : ℕ) := Equiv.sum_comp Fin.revPerm (Fin.val : Fin n → ℕ)
    _ = ∑ k ∈ Finset.range n, k := Fin.sum_univ_eq_sum_range id n
    _ = n * (n - 1) / 2 := Finset.sum_range_id n

/-- `RuijsenaarsMacdonald.clearedWeightR n t I` is homogeneous of degree `n * (n - 1) / 2`. -/
theorem isHomogeneous_clearedWeightR (n : ℕ) {R : Type*} [CommRing R] (t : R)
    (I : Finset (Fin n)) :
    (clearedWeightR n t I).IsHomogeneous (n * (n - 1) / 2) := by
  rw [clearedWeightR_def, ← sum_staircase_fin n]
  refine IsHomogeneous.prod _ _ _ fun k _ ↦ ?_
  rw [← card_Ioi_fin n k]
  simpa using IsHomogeneous.prod (Finset.Ioi k)
    (fun l ↦ if k ∈ I ∧ l ∉ I then C t * X k - X l
      else if l ∈ I ∧ k ∉ I then X k - C t * X l else X k - X l)
    (fun _ ↦ 1) fun l _ ↦ by
      split_ifs
      · exact ((isHomogeneous_C (Fin n) t).mul (isHomogeneous_X R k)).sub (isHomogeneous_X R l)
      · exact (isHomogeneous_X R k).sub ((isHomogeneous_C (Fin n) t).mul (isHomogeneous_X R l))
      · exact (isHomogeneous_X R k).sub (isHomogeneous_X R l)

/-- Single-product formula over ordered pairs $p_1 < p_2$ for `RuijsenaarsMacdonald.clearedWeightR`.
-/
theorem clearedWeightR_eq_prod_pairs {n : ℕ} {R : Type*} [CommRing R] (t : R)
    (I : Finset (Fin n)) :
    clearedWeightR n t I =
      ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        (if p.1 ∈ I ∧ p.2 ∉ I then C t * X p.1 - X p.2
          else if p.2 ∈ I ∧ p.1 ∉ I then X p.1 - C t * X p.2 else X p.1 - X p.2) := by
  rw [clearedWeightR_def]
  conv_rhs => rw [Finset.prod_filter, ← Finset.univ_product_univ, Finset.prod_product]
  refine prod_congr rfl fun k _ ↦ ?_
  rw [← Finset.prod_filter]
  exact prod_congr (by ext l; simp) fun _ _ ↦ rfl

private theorem rename_swap_clearedWeightR {m : ℕ} {R : Type*} [CommRing R] (t : R)
    (I : Finset (Fin (m + 1))) (a : Fin m) :
    let τ := Equiv.swap a.castSucc a.succ
    MvPolynomial.rename τ (clearedWeightR (m + 1) t I) =
      (-1 : ℤ) • clearedWeightR (m + 1) t (I.map τ.toEmbedding) := by
  intro τ
  let w : Finset (Fin (m + 1)) → Fin (m + 1) → Fin (m + 1) → MvPolynomial (Fin (m + 1)) R :=
    fun J k l ↦ if k ∈ J ∧ l ∉ J then C t * X k - X l
      else if l ∈ J ∧ k ∉ J then X k - C t * X l else X k - X l
  let S : Finset (Fin (m + 1) × Fin (m + 1)) := Finset.univ.filter fun p ↦ p.1 < p.2
  have hmem_pair : (a.castSucc, a.succ) ∈ S := by simp [S]
  have hS_ne : ∀ p ∈ S.erase (a.castSucc, a.succ), τ p.1 < τ p.2 := by
    intro ⟨k, l⟩ hp
    rw [mem_erase, mem_filter] at hp
    rcases hp with ⟨hne, _, hkl⟩
    have hval : (a.succ : ℕ) = (a.castSucc : ℕ) + 1 := by simp
    dsimp only [τ]
    simp only [Equiv.swap_apply_def, Fin.lt_def] at hkl ⊢
    split_ifs <;> simp_all [Fin.ext_iff] <;> omega
  have hren_f : ∀ k l : Fin (m + 1),
      rename τ (w I k l) = w (I.map τ.toEmbedding) (τ k) (τ l) := fun k l ↦ by
    by_cases hk : k ∈ I <;> by_cases hl : l ∈ I <;> simp [w, hk, hl]
  have hflip : rename τ (w I a.castSucc a.succ) = -w (I.map τ.toEmbedding) a.castSucc a.succ := by
    rw [hren_f, Equiv.swap_apply_left, Equiv.swap_apply_right]
    by_cases ha0 : a.castSucc ∈ I <;> by_cases ha1 : a.succ ∈ I <;>
      simp [w, τ, ha0, ha1]
  rw [clearedWeightR_eq_prod_pairs, clearedWeightR_eq_prod_pairs]
  change rename τ (∏ p ∈ S, w I p.1 p.2) =
    (-1 : ℤ) • ∏ p ∈ S, w (I.map τ.toEmbedding) p.1 p.2
  rw [map_prod, ← Finset.mul_prod_erase S _ hmem_pair,
    ← Finset.mul_prod_erase S _ hmem_pair, hflip]
  have hrest : ∏ p ∈ S.erase (a.castSucc, a.succ), rename τ (w I p.1 p.2) =
      ∏ p ∈ S.erase (a.castSucc, a.succ), w (I.map τ.toEmbedding) p.1 p.2 := by
    refine Finset.prod_nbij' (fun p ↦ (τ p.1, τ p.2)) (fun p ↦ (τ p.1, τ p.2))
      (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun p _ ↦ Prod.ext (by simp [τ]) (by simp [τ]))
      (fun p _ ↦ Prod.ext (by simp [τ]) (by simp [τ])) (fun p _ ↦ hren_f p.1 p.2)
    · rw [mem_erase, mem_filter]
      refine ⟨fun h ↦ absurd (Fin.castSucc_lt_succ (i := a)) ?_, ⟨mem_univ _, hS_ne p hp⟩⟩
      have h1 : p.1 = a.succ := by simpa [τ] using congrArg (fun q ↦ τ q.1) h
      have h2 : p.2 = a.castSucc := by simpa [τ] using congrArg (fun q ↦ τ q.2) h
      have hlt : p.1 < p.2 := by simpa [S] using (mem_erase.mp hp).2
      rw [h1, h2] at hlt; exact hlt.not_gt
    · rw [mem_erase, mem_filter]
      refine ⟨fun h ↦ absurd (Fin.castSucc_lt_succ (i := a)) ?_, ⟨mem_univ _, hS_ne p hp⟩⟩
      have h1 : p.1 = a.succ := by simpa [τ] using congrArg (fun q ↦ τ q.1) h
      have h2 : p.2 = a.castSucc := by simpa [τ] using congrArg (fun q ↦ τ q.2) h
      have hlt : p.1 < p.2 := by simpa [S] using (mem_erase.mp hp).2
      rw [h1, h2] at hlt; exact hlt.not_gt
  rw [hrest, neg_mul, neg_smul, one_smul]

/-- Permuting variables along $\tau \in \mathrm{Perm}(\mathrm{Fin}\,n)$ transforms
`RuijsenaarsMacdonald.clearedWeightR n t I` by `Equiv.Perm.sign τ` while pushing $I$ forward along
$\tau$. -/
theorem rename_clearedWeightR {n : ℕ} {R : Type*} [CommRing R] (t : R) (I : Finset (Fin n))
    (τ : Equiv.Perm (Fin n)) :
    MvPolynomial.rename τ (clearedWeightR n t I) =
      Equiv.Perm.sign τ • clearedWeightR n t (I.map τ.toEmbedding) := by
  cases n with
  | zero =>
    rw [Subsingleton.elim τ 1]
    simp [Equiv.Perm.one_def]
  | succ m =>
    have hmem : τ ∈ Submonoid.closure
        (Set.range fun i : Fin m ↦ Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
    induction hmem using Submonoid.closure_induction generalizing I with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      have hsign : Equiv.Perm.sign (Equiv.swap a.castSucc a.succ) = -1 :=
        Equiv.Perm.sign_swap (Fin.castSucc_lt_succ (i := a)).ne
      rw [hsign, Units.smul_def]
      exact rename_swap_clearedWeightR t I a
    | one => simp [Equiv.Perm.one_def]
    | mul x y _ _ hx hy =>
      rw [Equiv.Perm.coe_mul, ← rename_rename, hy I, Units.smul_def, map_zsmul,
        hx (I.map y.toEmbedding), ← Units.smul_def, smul_smul, mul_comm (Equiv.Perm.sign y),
        ← Equiv.Perm.sign_mul]
      congr 2; ext z; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, rfl⟩
      · rintro ⟨u, hu, rfl⟩; exact ⟨y u, ⟨u, hu, rfl⟩, rfl⟩

/-- The **Vandermonde-cleared higher-order Macdonald $q$-difference operator**
$\widetilde{D}_n^r(q, t)$ on $R[X_0, \dots, X_{n-1}]$:
$$f \mapsto t^{\binom{r}{2}} \sum_{\lvert I \rvert = r} \mathrm{clearedWeightR}_n(t, I) \cdot
T_{q, I}(f).$$ -/
noncomputable def macdonaldClearedHigherOp (n r : ℕ) {R : Type*} [CommRing R] (q t : R) :
    MvPolynomial (Fin n) R →ₗ[R] MvPolynomial (Fin n) R where
  toFun f := MvPolynomial.C (t ^ r.choose 2) *
    ∑ I ∈ Finset.univ.powersetCard r, clearedWeightR n t I * MvPolynomial.qShiftSubset q I f
  map_add' f g := by simp only [map_add, mul_add, Finset.sum_add_distrib]
  map_smul' a f := by
    simp only [AlgHom.map_smul_of_tower, RingHom.id_apply, mul_smul_comm]
    rw [← Finset.smul_sum, mul_smul_comm]

/-- Explicit sum formula for `RuijsenaarsMacdonald.macdonaldClearedHigherOp`. -/
theorem macdonaldClearedHigherOp_apply (n r : ℕ) {R : Type*} [CommRing R] (q t : R)
    (f : MvPolynomial (Fin n) R) :
    macdonaldClearedHigherOp n r q t f =
      MvPolynomial.C (t ^ r.choose 2) *
        ∑ I ∈ Finset.univ.powersetCard r, clearedWeightR n t I * MvPolynomial.qShiftSubset q I f :=
  rfl

/-- At order $r = 0$, `RuijsenaarsMacdonald.macdonaldClearedHigherOp n 0 q t` multiplies by
`TauCeti.vandermondeProd n R`. -/
@[simp, grind =]
theorem macdonaldClearedHigherOp_zero (n : ℕ) {R : Type*} [CommRing R] (q t : R)
    (f : MvPolynomial (Fin n) R) :
    macdonaldClearedHigherOp n 0 q t f = vandermondeProd n R * f := by
  simp [macdonaldClearedHigherOp_apply]

/-- At order $r = 1$, `RuijsenaarsMacdonald.macdonaldClearedHigherOp n 1 q t` coincides with
`TauCeti.macdonaldClearedOp q t`. -/
@[simp, grind =]
theorem macdonaldClearedHigherOp_one (n : ℕ) {R : Type*} [CommRing R] (q t : R)
    (f : MvPolynomial (Fin n) R) :
    macdonaldClearedHigherOp n 1 q t f = macdonaldClearedOp q t f := by
  rw [macdonaldClearedHigherOp_apply, macdonaldClearedOp_apply,
    show Nat.choose 1 2 = 0 from rfl, pow_zero, map_one, one_mul]
  have h1 : (Finset.univ : Finset (Fin n)).powersetCard 1 =
      (Finset.univ : Finset (Fin n)).image (fun i ↦ ({i} : Finset (Fin n))) := by
    ext I
    simp only [mem_powersetCard_univ, mem_image, mem_univ, true_and, card_eq_one]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩⟩
  rw [h1, sum_image (fun i _ j _ hij ↦ singleton_injective hij)]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [clearedWeightR_singleton, qShiftSubset_singleton]

/-- Above the variable count ($n < r$), `RuijsenaarsMacdonald.macdonaldClearedHigherOp n r q t`
vanishes. -/
theorem macdonaldClearedHigherOp_gt {n r : ℕ} (hr : n < r) {R : Type*} [CommRing R] (q t : R)
    (f : MvPolynomial (Fin n) R) :
    macdonaldClearedHigherOp n r q t f = 0 := by
  rw [macdonaldClearedHigherOp_apply,
    Finset.powersetCard_eq_empty.mpr (by simpa using hr), sum_empty, mul_zero]

/-- Mapping coefficients along a ring homomorphism intertwines
`RuijsenaarsMacdonald.macdonaldClearedHigherOp`. -/
theorem map_macdonaldClearedHigherOp {n r : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (q t : R) (f : MvPolynomial (Fin n) R) :
    MvPolynomial.map φ (macdonaldClearedHigherOp n r q t f) =
      macdonaldClearedHigherOp n r (φ q) (φ t) (MvPolynomial.map φ f) := by
  simp only [macdonaldClearedHigherOp_apply, map_mul, map_C, map_pow, map_sum,
    map_clearedWeightR, map_qShiftSubset]

/-- `RuijsenaarsMacdonald.macdonaldClearedHigherOp n r q t` maps degree-$d$ homogeneous polynomials
to
degree-$(d + n (n - 1) / 2)$ homogeneous polynomials. -/
theorem isHomogeneous_macdonaldClearedHigherOp {n r d : ℕ} {R : Type*} [CommRing R] (q t : R)
    {f : MvPolynomial (Fin n) R} (hf : f.IsHomogeneous d) :
    (macdonaldClearedHigherOp n r q t f).IsHomogeneous (d + n * (n - 1) / 2) := by
  rw [macdonaldClearedHigherOp_apply]
  have hsum : (∑ I ∈ univ.powersetCard r, clearedWeightR n t I * qShiftSubset q I f).IsHomogeneous
      (d + n * (n - 1) / 2) := by
    refine IsHomogeneous.sum _ _ _ fun I _ ↦ ?_
    rw [add_comm]
    exact (isHomogeneous_clearedWeightR n t I).mul (hf.qShiftSubset q I)
  simpa using (isHomogeneous_C (Fin n) (t ^ r.choose 2)).mul hsum

/-- On any symmetric polynomial `f`, `RuijsenaarsMacdonald.macdonaldClearedHigherOp n r q t f` is
antisymmetric. -/
theorem rename_macdonaldClearedHigherOp_of_isSymmetric {n r : ℕ} {R : Type*} [CommRing R]
    (q t : R) {f : MvPolynomial (Fin n) R} (hf : f.IsSymmetric) (τ : Equiv.Perm (Fin n)) :
    MvPolynomial.rename τ (macdonaldClearedHigherOp n r q t f) =
      Equiv.Perm.sign τ • macdonaldClearedHigherOp n r q t f := by
  rw [macdonaldClearedHigherOp_apply, map_mul, rename_C, map_sum]
  have hsum : ∑ I ∈ univ.powersetCard r,
        rename τ (clearedWeightR n t I * qShiftSubset q I f) =
      Equiv.Perm.sign τ • ∑ I ∈ univ.powersetCard r,
        clearedWeightR n t I * qShiftSubset q I f := by
    calc ∑ I ∈ univ.powersetCard r, rename τ (clearedWeightR n t I * qShiftSubset q I f)
        = ∑ I ∈ univ.powersetCard r,
            Equiv.Perm.sign τ •
              (clearedWeightR n t (I.map τ.toEmbedding) *
                qShiftSubset q (I.map τ.toEmbedding) f) := by
          refine sum_congr rfl fun I _ ↦ ?_
          rw [map_mul, rename_clearedWeightR, rename_qShiftSubset τ.injective, hf τ, smul_mul_assoc]
      _ = Equiv.Perm.sign τ • ∑ I ∈ univ.powersetCard r,
            clearedWeightR n t (I.map τ.toEmbedding) *
              qShiftSubset q (I.map τ.toEmbedding) f := (smul_sum).symm
      _ = Equiv.Perm.sign τ • ∑ I ∈ univ.powersetCard r,
            clearedWeightR n t I * qShiftSubset q I f := by
          congr 1
          exact sum_equiv (Equiv.finsetCongr τ) (fun _ ↦ by simp) fun _ _ ↦ rfl
  rw [hsum, mul_smul_comm]

end HigherClearedOp

/-! ### Antisymmetric division, symmetric restriction, and eigenvalues -/

section AntisymmetricDivision

/-- The staircase-shifted Young-diagram weight exponent $\beta(\mu)_j = \mu_j + n - 1 - j$ in
`Fin n →₀ ℕ`. -/
noncomputable def betaWeight (n : ℕ) (μ : _root_.YoungDiagram) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j : Fin n ↦ μ.betaNumber n j)

/-- Pointwise evaluation of `RuijsenaarsMacdonald.betaWeight`. -/
@[simp, grind =]
theorem betaWeight_apply (n : ℕ) (μ : _root_.YoungDiagram) (j : Fin n) :
    betaWeight n μ j = μ.betaNumber n j := rfl

private theorem degree_betaWeight {n d : ℕ} (μ : d.Partition) (hμ : μ.parts.card ≤ n) :
    (betaWeight n (_root_.YoungDiagram.ofPartition μ)).degree = d + n * (n - 1) / 2 := by
  rw [Finsupp.degree_eq_sum]
  simp_rw [betaWeight_apply]
  have hcol : (_root_.YoungDiagram.ofPartition μ).colLen 0 ≤ n :=
    (_root_.YoungDiagram.colLen_zero_ofPartition μ).trans_le hμ
  rw [_root_.YoungDiagram.sum_betaNumber _ hcol, _root_.YoungDiagram.card_ofPartition,
    sum_staircase_fin]

private theorem coeff_eq_zero_of_not_injective_of_antisymmetric {n : ℕ} {K : Type*} [Field K]
    [CharZero K] {g : MvPolynomial (Fin n) K}
    (hanti : ∀ τ : Equiv.Perm (Fin n), MvPolynomial.rename τ g = Equiv.Perm.sign τ • g)
    {γ : Fin n →₀ ℕ} (hninj : ¬ Function.Injective (γ : Fin n → ℕ)) :
    g.coeff γ = 0 := by
  simp only [Function.Injective, not_forall] at hninj
  obtain ⟨i, j, hij_eq, hij_ne⟩ := hninj
  let τ : Equiv.Perm (Fin n) := Equiv.swap i j
  have hmap : Finsupp.mapDomain τ γ = γ := by
    ext k
    rw [← Finsupp.equivMapDomain_eq_mapDomain, Finsupp.equivMapDomain_apply]
    dsimp only [τ]
    rw [Equiv.symm_swap]
    by_cases hki : k = i
    · subst hki; rw [Equiv.swap_apply_left, hij_eq]
    · by_cases hkj : k = j
      · subst hkj; rw [Equiv.swap_apply_right, hij_eq]
      · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
  have hren := congrArg (fun p : MvPolynomial (Fin n) K ↦ p.coeff γ) (hanti τ)
  have hlhs : (rename τ g).coeff γ = g.coeff γ := by
    conv_lhs => rw [← hmap]
    exact coeff_rename_mapDomain _ τ.injective _ _
  have hrhs : (Equiv.Perm.sign τ • g).coeff γ = -g.coeff γ := by
    rw [Equiv.Perm.sign_swap hij_ne]; simp
  rw [hlhs, hrhs] at hren
  have h2 : (2 : K) * g.coeff γ = 0 := by linear_combination hren
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Any homogeneous antisymmetric polynomial of degree $d + n(n-1)/2$ over a characteristic-zero
field expands uniquely in the Young-diagram alternant basis `alternant (Fin n) K (β μ)`. -/
theorem antisymmetric_eq_sum_alternant {n d : ℕ} {K : Type*} [Field K] [CharZero K]
    {g : MvPolynomial (Fin n) K} (hdeg : g.IsHomogeneous (d + n * (n - 1) / 2))
    (hanti : ∀ τ : Equiv.Perm (Fin n), MvPolynomial.rename τ g = Equiv.Perm.sign τ • g) :
    g = ∑ μ : {μ : d.Partition // μ.parts.card ≤ n},
      g.coeff (betaWeight n (_root_.YoungDiagram.ofPartition μ.val)) •
        alternant (Fin n) K (fun j ↦ (_root_.YoungDiagram.ofPartition μ.val).betaNumber n j) := by
  ext γ
  rw [coeff_sum]
  by_cases hγdeg : γ.degree = d + n * (n - 1) / 2
  · by_cases hinj : Function.Injective (γ : Fin n → ℕ)
    · let σ : Equiv.Perm (Fin n) := Tuple.sortDesc (γ : Fin n → ℕ)
      have hstrict : StrictAnti ((γ : Fin n → ℕ) ∘ σ) := hinj.strictAnti_sortDesc
      obtain ⟨y, hy_col, hy_beta⟩ :=
        _root_.YoungDiagram.exists_eq_betaNumber_of_strictAnti hstrict
      have hy_card : y.card = d := by
        have hsum1 : ∑ j : Fin n, y.betaNumber n j = y.card + n * (n - 1) / 2 := by
          rw [_root_.YoungDiagram.sum_betaNumber y hy_col, sum_staircase_fin]
        have hsum2 : ∑ j : Fin n, y.betaNumber n j = d + n * (n - 1) / 2 := by
          have hb : ∑ j : Fin n, y.betaNumber n j = ∑ j : Fin n, γ (σ j) :=
            sum_congr rfl fun j _ ↦ hy_beta j
          rw [hb, Equiv.sum_comp (σ : Fin n ≃ Fin n) (fun j : Fin n ↦ γ j),
            ← Finsupp.degree_eq_sum, hγdeg]
        omega
      let μ₀ : d.Partition := y.toPartition hy_card
      have hy_of : _root_.YoungDiagram.ofPartition μ₀ = y :=
        _root_.YoungDiagram.ofPartition_toPartition hy_card
      have hμ₀_card : μ₀.parts.card ≤ n := by
        rwa [← _root_.YoungDiagram.colLen_zero_ofPartition, hy_of]
      let μ : {μ : d.Partition // μ.parts.card ≤ n} := ⟨μ₀, hμ₀_card⟩
      have hγ_map : Finsupp.mapDomain σ (betaWeight n y) = γ := by
        ext j
        rw [← Finsupp.equivMapDomain_eq_mapDomain, Finsupp.equivMapDomain_apply, betaWeight_apply,
          hy_beta]
        simp
      have hsign_inv : ((Equiv.Perm.sign σ⁻¹ : ℤ) : K) = ((Equiv.Perm.sign σ : ℤ) : K) := by
        rw [Equiv.Perm.sign_inv]
      have hg_coeff : g.coeff γ =
          ((Equiv.Perm.sign σ : ℤ) : K) * g.coeff (betaWeight n y) := by
        have hren := congrArg (fun p : MvPolynomial (Fin n) K ↦ p.coeff γ) (hanti σ)
        rw [← hγ_map, coeff_rename_mapDomain _ σ.injective, hγ_map, Units.smul_def, zsmul_eq_mul,
          ← map_intCast (C : K →+* MvPolynomial (Fin n) K), coeff_C_mul] at hren
        have hsq : ((Equiv.Perm.sign σ : ℤ) : K) * ((Equiv.Perm.sign σ : ℤ) : K) = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        calc g.coeff γ
            = (((Equiv.Perm.sign σ : ℤ) : K) * ((Equiv.Perm.sign σ : ℤ) : K)) * g.coeff γ := by
              rw [hsq, one_mul]
          _ = ((Equiv.Perm.sign σ : ℤ) : K) * (((Equiv.Perm.sign σ : ℤ) : K) * g.coeff γ) := by
              ring
          _ = ((Equiv.Perm.sign σ : ℤ) : K) * g.coeff (betaWeight n y) := by rw [← hren]
      rw [Finset.sum_eq_single μ]
      · rw [AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul, hy_of, hg_coeff]
        have halt := coeff_alternant_of_injective (R := K)
          (_root_.YoungDiagram.strictAnti_betaNumber y n).injective σ⁻¹
        have heq_f : Finsupp.equivFunOnFinite.symm ((fun j : Fin n ↦ y.betaNumber n j) ∘ ⇑σ⁻¹) =
            γ := by
          ext j; simp [hy_beta]
        rw [heq_f] at halt
        rw [halt, hsign_inv, mul_comm]
      · intro ν _ hνμ
        rw [AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul]
        suffices h0 : (alternant (Fin n) K
            (fun j ↦ (_root_.YoungDiagram.ofPartition ν.val).betaNumber n j)).coeff γ = 0 by
          rw [h0, mul_zero]
        rw [coeff_alternant]
        refine Finset.sum_eq_zero fun ρ hρ ↦ ?_
        have hρ' := (Finset.mem_filter.mp hρ).2
        have h1 : StrictAnti
            ((fun j : Fin n ↦ (_root_.YoungDiagram.ofPartition ν.val).betaNumber n j)
              ∘ ⇑(ρ⁻¹ * σ)) := by
          have heq : (fun j : Fin n ↦ (_root_.YoungDiagram.ofPartition ν.val).betaNumber n j)
              ∘ ⇑(ρ⁻¹ * σ) =
              fun j : Fin n ↦ (_root_.YoungDiagram.ofPartition μ.val).betaNumber n j := by
            ext j
            dsimp only [Function.comp_apply]
            have hρj : (_root_.YoungDiagram.ofPartition ν.val).betaNumber n ((ρ⁻¹ * σ) j) =
                γ (ρ (ρ⁻¹ (σ j))) := (congrFun hρ' (ρ⁻¹ (σ j))).symm
            have hid : ρ (ρ⁻¹ (σ j)) = σ j := Equiv.apply_symm_apply ρ (σ j)
            rw [hρj, hid]
            exact (hy_beta j).symm.trans (by rw [hy_of])
          rw [heq]
          exact _root_.YoungDiagram.strictAnti_betaNumber _ n
        have hperm := StrictAnti.perm_eq h1
          (show StrictAnti
            ((fun j : Fin n ↦ (_root_.YoungDiagram.ofPartition ν.val).betaNumber n j) ∘
              ⇑(1 : Equiv.Perm (Fin n))) from _root_.YoungDiagram.strictAnti_betaNumber _ n)
        have hρσ : ρ⁻¹ * σ = 1 := hperm
        have hρ_eq : ρ = σ := inv_mul_eq_one.mp hρσ
        have heq_beta : ∀ i : Fin n, (_root_.YoungDiagram.ofPartition ν.val).betaNumber n i =
            (_root_.YoungDiagram.ofPartition μ.val).betaNumber n i := fun i ↦ by
          have hi := congrFun hρ' i
          simp only [Function.comp_apply, hρ_eq] at hi
          rw [← hi, hy_of]
          exact (hy_beta i).symm
        exfalso
        exact hνμ (Subtype.ext (_root_.YoungDiagram.ofPartition_injective
          (_root_.YoungDiagram.eq_of_betaNumber_eq
            ((_root_.YoungDiagram.colLen_zero_ofPartition _).trans_le ν.property)
            ((_root_.YoungDiagram.colLen_zero_ofPartition _).trans_le μ.property) fun i hi ↦
              heq_beta ⟨i, hi⟩)))
      · exact fun hnot ↦ absurd (mem_univ μ) hnot
    · rw [coeff_eq_zero_of_not_injective_of_antisymmetric hanti hinj]
      symm
      refine Finset.sum_eq_zero fun μ _ ↦ ?_
      rw [AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul, coeff_alternant,
        Finset.sum_eq_zero, mul_zero]
      intro ρ hρ
      exfalso
      have hρ' := (Finset.mem_filter.mp hρ).2
      have hβ : Function.Injective
          (fun j : Fin n ↦ (_root_.YoungDiagram.ofPartition μ.val).betaNumber n j) :=
        (_root_.YoungDiagram.strictAnti_betaNumber _ n).injective
      have hγ_eq : (⇑γ : Fin n → ℕ) =
          (fun j : Fin n ↦ (_root_.YoungDiagram.ofPartition μ.val).betaNumber n j) ∘ ⇑ρ⁻¹ := by
        ext j
        have hj := congrFun hρ' (ρ⁻¹ j)
        simpa [Function.comp_apply, Equiv.Perm.coe_inv] using hj
      exact hinj (hγ_eq ▸ hβ.comp ρ⁻¹.injective)
  · rw [hdeg.coeff_eq_zero hγdeg]
    symm
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    rw [AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul]
    have halt_hom : (alternant (Fin n) K
        (fun j ↦ (_root_.YoungDiagram.ofPartition μ.val).betaNumber n j)).IsHomogeneous
        (d + n * (n - 1) / 2) := by
      have hs := isHomogeneous_alternant (σ := Fin n) (R := K)
        (fun j ↦ (_root_.YoungDiagram.ofPartition μ.val).betaNumber n j)
      have hsum : ∑ j : Fin n, (_root_.YoungDiagram.ofPartition μ.val).betaNumber n j =
          d + n * (n - 1) / 2 := by
        simpa [betaWeight_apply] using
          (Finsupp.degree_eq_sum _).symm.trans (degree_betaWeight μ.val μ.property)
      rwa [hsum] at hs
    rw [halt_hom.coeff_eq_zero hγdeg, mul_zero]

/-- **Antisymmetric Vandermonde division**: over a field of characteristic zero, every homogeneous
antisymmetric polynomial of degree `d + n * (n - 1) / 2` in `Fin n` variables equals
`P * vandermondeProd n K` for a unique `P ∈ symmetricHomogeneousSubmodule (Fin n) K d`. -/
theorem exists_symmetric_mul_vandermondeProd_of_antisymmetric
    {n d : ℕ} {K : Type*} [Field K] [CharZero K] {g : MvPolynomial (Fin n) K}
    (hdeg : g.IsHomogeneous (d + n * (n - 1) / 2))
    (hanti : ∀ τ : Equiv.Perm (Fin n), MvPolynomial.rename τ g = Equiv.Perm.sign τ • g) :
    ∃! P : MvPolynomial (Fin n) K,
      P ∈ symmetricHomogeneousSubmodule (Fin n) K d ∧ g = P * vandermondeProd n K := by
  let P : MvPolynomial (Fin n) K :=
    ∑ μ : {μ : d.Partition // μ.parts.card ≤ n},
      g.coeff (betaWeight n (_root_.YoungDiagram.ofPartition μ.val)) •
        diagramSchurPoly n K (_root_.YoungDiagram.ofPartition μ.val)
  have hP_mem : P ∈ symmetricHomogeneousSubmodule (Fin n) K d := by
    refine Submodule.sum_mem _ fun μ _ ↦ Submodule.smul_mem _ _ ?_
    exact mem_symmetricHomogeneousSubmodule.mpr
      ⟨isSymmetric_diagramSchurPoly n K _, by
        simpa [_root_.YoungDiagram.card_ofPartition] using
          isHomogeneous_diagramSchurPoly (N := n) (R := K)
            (μ := _root_.YoungDiagram.ofPartition μ.val)⟩
  have hP_eq : g = P * vandermondeProd n K := by
    rw [antisymmetric_eq_sum_alternant hdeg hanti, sum_mul]
    refine sum_congr rfl fun μ _ ↦ ?_
    rw [smul_mul_assoc, vandermondeProd_eq_alternant]
    congr 1
    exact (diagramSchurPoly_mul_alternant n (_root_.YoungDiagram.ofPartition μ.val)
      ((_root_.YoungDiagram.colLen_zero_ofPartition _).trans_le μ.property)).symm
  have hvan_ne : vandermondeProd n K ≠ 0 := by
    rw [vandermondeProd_eq_alternant]
    exact alternant_ne_zero_of_injective (injective_staircase n)
  refine ⟨P, ⟨hP_mem, hP_eq⟩, fun Q ⟨_, hQ⟩ ↦ ?_⟩
  exact mul_right_cancel₀ hvan_ne (hQ.symm.trans hP_eq)

/-- Canonical witness witnessing the unique Vandermonde quotient for
`RuijsenaarsMacdonald.macdonaldClearedHigherOp n r q t`. -/
noncomputable def macdonaldHigherSymmOpFun (n r d : ℕ) {K : Type*} [Field K] [CharZero K]
    (q t : K) (f : symmetricHomogeneousSubmodule (Fin n) K d) :
    symmetricHomogeneousSubmodule (Fin n) K d :=
  ⟨Classical.choose (exists_symmetric_mul_vandermondeProd_of_antisymmetric
      (isHomogeneous_macdonaldClearedHigherOp (r := r) q t
        (mem_symmetricHomogeneousSubmodule.mp f.property).2)
      (rename_macdonaldClearedHigherOp_of_isSymmetric (r := r) q t
        (mem_symmetricHomogeneousSubmodule.mp f.property).1)),
    (Classical.choose_spec (exists_symmetric_mul_vandermondeProd_of_antisymmetric
      (isHomogeneous_macdonaldClearedHigherOp (r := r) q t
        (mem_symmetricHomogeneousSubmodule.mp f.property).2)
      (rename_macdonaldClearedHigherOp_of_isSymmetric (r := r) q t
        (mem_symmetricHomogeneousSubmodule.mp f.property).1))).1.1⟩

private theorem macdonaldHigherSymmOpFun_mul_vandermondeProd {n r d : ℕ} {K : Type*}
    [Field K] [CharZero K] (q t : K) (f : symmetricHomogeneousSubmodule (Fin n) K d) :
    (macdonaldHigherSymmOpFun n r d q t f : MvPolynomial (Fin n) K) * vandermondeProd n K =
      macdonaldClearedHigherOp n r q t (f : MvPolynomial (Fin n) K) :=
  (Classical.choose_spec (exists_symmetric_mul_vandermondeProd_of_antisymmetric
    (isHomogeneous_macdonaldClearedHigherOp (r := r) q t
      (mem_symmetricHomogeneousSubmodule.mp f.property).2)
    (rename_macdonaldClearedHigherOp_of_isSymmetric (r := r) q t
      (mem_symmetricHomogeneousSubmodule.mp f.property).1))).1.2.symm

/-- Restriction of `RuijsenaarsMacdonald.macdonaldClearedHigherOp n r q t` to
`TauCeti.symmetricHomogeneousSubmodule (Fin n) K d`, obtained by dividing by `vandermondeProd n K`
over any field of characteristic zero. -/
noncomputable def macdonaldHigherSymmOp (n r d : ℕ) {K : Type*} [Field K] [CharZero K]
    (q t : K) :
    symmetricHomogeneousSubmodule (Fin n) K d →ₗ[K]
      symmetricHomogeneousSubmodule (Fin n) K d where
  toFun := macdonaldHigherSymmOpFun n r d q t
  map_add' f₁ f₂ := by
    have hvan_ne : vandermondeProd n K ≠ 0 := by
      rw [vandermondeProd_eq_alternant]
      exact alternant_ne_zero_of_injective (injective_staircase n)
    refine Subtype.ext (mul_right_cancel₀ hvan_ne ?_)
    rw [Submodule.coe_add, add_mul, macdonaldHigherSymmOpFun_mul_vandermondeProd,
      macdonaldHigherSymmOpFun_mul_vandermondeProd, macdonaldHigherSymmOpFun_mul_vandermondeProd]
    exact map_add (macdonaldClearedHigherOp n r q t) f₁.val f₂.val
  map_smul' a f := by
    have hvan_ne : vandermondeProd n K ≠ 0 := by
      rw [vandermondeProd_eq_alternant]
      exact alternant_ne_zero_of_injective (injective_staircase n)
    refine Subtype.ext (mul_right_cancel₀ hvan_ne ?_)
    rw [RingHom.id_apply, Submodule.coe_smul, smul_mul_assoc,
      macdonaldHigherSymmOpFun_mul_vandermondeProd, macdonaldHigherSymmOpFun_mul_vandermondeProd]
    exact map_smul (macdonaldClearedHigherOp n r q t) a f.val

/-- Multiplying `RuijsenaarsMacdonald.macdonaldHigherSymmOp n r d q t f` by
`TauCeti.vandermondeProd n K`
recovers `RuijsenaarsMacdonald.macdonaldClearedHigherOp n r q t f`. -/
@[simp, grind =]
theorem macdonaldHigherSymmOp_mul_vandermondeProd {n r d : ℕ} {K : Type*} [Field K] [CharZero K]
    (q t : K) (f : symmetricHomogeneousSubmodule (Fin n) K d) :
    (macdonaldHigherSymmOp n r d q t f : MvPolynomial (Fin n) K) * vandermondeProd n K =
      macdonaldClearedHigherOp n r q t (f : MvPolynomial (Fin n) K) :=
  macdonaldHigherSymmOpFun_mul_vandermondeProd q t f

/-- Uniqueness characterization of `RuijsenaarsMacdonald.macdonaldHigherSymmOp` via Vandermonde
multiplication. -/
theorem eq_macdonaldHigherSymmOp_of_mul_vandermondeProd {n r d : ℕ} {K : Type*} [Field K]
    [CharZero K] (q t : K) {f p : symmetricHomogeneousSubmodule (Fin n) K d}
    (hp : (p : MvPolynomial (Fin n) K) * vandermondeProd n K =
      macdonaldClearedHigherOp n r q t (f : MvPolynomial (Fin n) K)) :
    p = macdonaldHigherSymmOp n r d q t f := by
  have hvan_ne : vandermondeProd n K ≠ 0 := by
    rw [vandermondeProd_eq_alternant]
    exact alternant_ne_zero_of_injective (injective_staircase n)
  exact Subtype.ext (mul_right_cancel₀ hvan_ne
    (hp.trans (macdonaldHigherSymmOp_mul_vandermondeProd q t f).symm))

/-- At order $r = 0$, `RuijsenaarsMacdonald.macdonaldHigherSymmOp n 0 d q t` is the identity
operator. -/
@[simp, grind =]
theorem macdonaldHigherSymmOp_zero (n d : ℕ) {K : Type*} [Field K] [CharZero K] (q t : K) :
    macdonaldHigherSymmOp n 0 d q t = LinearMap.id := by
  refine LinearMap.ext fun f ↦ ?_
  exact (eq_macdonaldHigherSymmOp_of_mul_vandermondeProd q t (f := f) (p := f)
    (by rw [macdonaldClearedHigherOp_zero, mul_comm])).symm

/-- Above the variable count ($n < r$), `RuijsenaarsMacdonald.macdonaldHigherSymmOp n r d q t`
vanishes. -/
theorem macdonaldHigherSymmOp_gt {n r : ℕ} (hr : n < r) (d : ℕ) {K : Type*} [Field K]
    [CharZero K] (q t : K) :
    macdonaldHigherSymmOp n r d q t = 0 := by
  refine LinearMap.ext fun f ↦ ?_
  exact (eq_macdonaldHigherSymmOp_of_mul_vandermondeProd q t (f := f) (p := 0)
    (by rw [Submodule.coe_zero, zero_mul, macdonaldClearedHigherOp_gt hr])).symm

/-- At order $r = 1$, multiplying `RuijsenaarsMacdonald.macdonaldHigherSymmOp n 1 d q t f` by
`TauCeti.vandermondeProd n K` recovers `TauCeti.macdonaldClearedOp q t f`. -/
theorem macdonaldHigherSymmOp_one_mul_vandermondeProd {n d : ℕ} {K : Type*} [Field K]
    [CharZero K] (q t : K) (f : symmetricHomogeneousSubmodule (Fin n) K d) :
    (macdonaldHigherSymmOp n 1 d q t f : MvPolynomial (Fin n) K) * vandermondeProd n K =
      macdonaldClearedOp q t (f : MvPolynomial (Fin n) K) := by
  rw [macdonaldHigherSymmOp_mul_vandermondeProd, macdonaldClearedHigherOp_one]

/-- The **higher Macdonald eigenvalue**
$e_r(t^{n-1} q^{\mu_0}, t^{n-2} q^{\mu_1}, \dots, q^{\mu_{n-1}})$ associated to a Young diagram
$\mu$ and order $r$ in $n$ variables over a commutative semiring $R$. -/
noncomputable def macdonaldHigherEigenvalue (n r : ℕ) {R : Type*} [CommSemiring R] (q t : R)
    (μ : _root_.YoungDiagram) : R :=
  MvPolynomial.eval (fun i : Fin n ↦ t ^ (n - 1 - (i : ℕ)) * q ^ μ.rowLen i)
    (MvPolynomial.esymm (Fin n) R r)

/-- Explicit elementary-symmetric evaluation formula for
`RuijsenaarsMacdonald.macdonaldHigherEigenvalue`. -/
theorem macdonaldHigherEigenvalue_def (n r : ℕ) {R : Type*} [CommSemiring R] (q t : R)
    (μ : _root_.YoungDiagram) :
    macdonaldHigherEigenvalue n r q t μ =
      MvPolynomial.eval (fun i : Fin n ↦ t ^ (n - 1 - (i : ℕ)) * q ^ μ.rowLen i)
        (MvPolynomial.esymm (Fin n) R r) :=
  rfl

/-- At order $r = 0$, `RuijsenaarsMacdonald.macdonaldHigherEigenvalue` equals `1`. -/
@[simp, grind =]
theorem macdonaldHigherEigenvalue_zero (n : ℕ) {R : Type*} [CommSemiring R] (q t : R)
    (μ : _root_.YoungDiagram) :
    macdonaldHigherEigenvalue n 0 q t μ = 1 := by
  simp [macdonaldHigherEigenvalue_def]

/-- At order $r = 1$, `RuijsenaarsMacdonald.macdonaldHigherEigenvalue` agrees with
`TauCeti.macdonaldEigenvalue`. -/
@[simp, grind =]
theorem macdonaldHigherEigenvalue_one (n : ℕ) {R : Type*} [CommSemiring R] (q t : R)
    (μ : _root_.YoungDiagram) :
    macdonaldHigherEigenvalue n 1 q t μ = macdonaldEigenvalue n q t μ := by
  simp [macdonaldHigherEigenvalue_def, macdonaldEigenvalue_def, esymm_one, mul_comm]

/-- Above the variable count ($n < r$), `RuijsenaarsMacdonald.macdonaldHigherEigenvalue` vanishes.
-/
theorem macdonaldHigherEigenvalue_gt {n r : ℕ} (hr : n < r) {R : Type*} [CommSemiring R]
    (q t : R) (μ : _root_.YoungDiagram) :
    macdonaldHigherEigenvalue n r q t μ = 0 := by
  rw [macdonaldHigherEigenvalue_def]
  change MvPolynomial.aeval (fun i : Fin n ↦ t ^ (n - 1 - (i : ℕ)) * q ^ μ.rowLen i)
    (MvPolynomial.esymm (Fin n) R r) = 0
  rw [aeval_esymm_eq_multiset_esymm]
  exact Multiset.esymm_of_card_lt (by simpa using hr)

/-- Ring homomorphisms commute with `RuijsenaarsMacdonald.macdonaldHigherEigenvalue`. -/
theorem map_macdonaldHigherEigenvalue {n r : ℕ} {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (q t : R) (μ : _root_.YoungDiagram) :
    φ (macdonaldHigherEigenvalue n r q t μ) = macdonaldHigherEigenvalue n r (φ q) (φ t) μ := by
  simp only [macdonaldHigherEigenvalue_def, esymm, eval_X, map_sum, map_prod, map_mul, map_pow]

end AntisymmetricDivision

end RuijsenaarsMacdonald
