module

public import Mathlib.Algebra.Polynomial.Basic
public import TauCeti.RingTheory.FittingIdeal.Basic

import PaperLib.RingTheory.FittingIdeal.Basic
import Mathlib.Algebra.Polynomial.Div
import TauCeti.RingTheory.FittingIdeal.BaseChange
import TauCeti.RingTheory.FittingIdeal.Determinant

/-!
# Exact Sequences, Square Presentations, and Scalar Restriction for Fitting Ideals

This module develops the homological and scalar-restriction properties of submodule minor ideals
(`Submodule.minorsIdeal`) and module Fitting ideals (`TauCeti.fittingIdeal`) over arbitrary
commutative rings:

1. **Right-exact supermultiplicativity and exact multiplicativity for square presentations**:
   Along any right-exact sequence $M_1 \to M_2 \to M_3 \to 0$ of finite $R$-modules,
   $\mathrm{Fitt}_i(M_1) \cdot \mathrm{Fitt}_j(M_3) \le \mathrm{Fitt}_{i + j}(M_2)$
   (`TauCeti.fittingIdeal_mul_le_of_exact`), with equality in degree zero when the sequence is
   short exact and $M_3$ admits a square finite free presentation
   (`TauCeti.fittingIdeal_zero_eq_mul_of_exact_of_ker_eq_range`,
   `TauCeti.fittingIdeal_zero_eq_span_mul_of_exact_quotient_span_singleton`), alongside an explicit
   short exact sequence over $\mathbb{Z}[X]$ witnessing strict inequality when $M_3$ lacks a square
   presentation (`TauCeti.exists_shortExact_strict_fittingIdeal_zero_mul`).
2. **Surjective scalar restriction and semilinear transport**:
   Along any surjective algebra map $R \to S$, $\mathrm{Fitt}_k^S(M)$ is the ideal extension of
   $\mathrm{Fitt}_k^R(M)$ (`TauCeti.fittingIdeal_eq_map_of_surjective_algebraMap`,
   `TauCeti.comap_fittingIdeal_of_surjective_algebraMap`,
   `TauCeti.fittingIdeal_quotientRing_eq_map`, `TauCeti.comap_fittingIdeal_quotientRing`), and
   Fitting ideals commute with semilinear module equivalences (`LinearEquiv.fittingIdeal_eq_map`,
   `LinearEquiv.fittingIdeal_eq_comap`).

## Main declarations

- `TauCeti.fittingIdeal_mul_le_of_exact`,
  `TauCeti.fittingIdeal_zero_mul_le_of_exact`,
  `TauCeti.fittingIdeal_zero_eq_mul_of_exact_of_ker_eq_range`,
  `TauCeti.fittingIdeal_zero_eq_span_mul_of_exact_quotient_span_singleton`,
  `TauCeti.exists_shortExact_strict_fittingIdeal_zero_mul`
- `TauCeti.fittingIdeal_eq_map_of_surjective_algebraMap`,
  `TauCeti.comap_fittingIdeal_of_surjective_algebraMap`,
  `TauCeti.fittingIdeal_quotientRing_eq_map`, `TauCeti.comap_fittingIdeal_quotientRing`,
  `LinearEquiv.fittingIdeal_eq_map`, `LinearEquiv.fittingIdeal_eq_comap`

## References

* Ming-Lun Hsieh, Bharathwaj Palvannan, *On the congruence ideal associated to $p$-adic families
  of Yoshida lifts*, arXiv:2505.09975 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Function LinearMap Module
open scoped Polynomial

/-! ### Supermultiplicativity in right-exact sequences and square-presented quotients -/

namespace TauCeti

section ExactSequences

variable {R M₁ M₂ : Type*} [CommRing R]
  [AddCommGroup M₁] [Module R M₁] [Module.Finite R M₁]
  [AddCommGroup M₂] [Module R M₂] [Module.Finite R M₂]

section GeneralQuotient

variable {M₃ : Type*} [AddCommGroup M₃] [Module R M₃] [Module.Finite R M₃]

/-- **Supermultiplicativity of Fitting ideals in right-exact sequences**: if
$M_1 \xrightarrow{f} M_2 \xrightarrow{g} M_3 \to 0$ is right-exact (`Function.Exact f g` and
`Function.Surjective g`), then for all $i, j \in \mathbb{N}$,
$\mathrm{Fitt}_i(M_1) \cdot \mathrm{Fitt}_j(M_3) \le \mathrm{Fitt}_{i + j}(M_2)$. -/
theorem fittingIdeal_mul_le_of_exact {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃}
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (i j : ℕ) :
    TauCeti.fittingIdeal R M₁ i * TauCeti.fittingIdeal R M₃ j ≤
      TauCeti.fittingIdeal R M₂ (i + j) := by
  nontriviality R
  obtain ⟨m, φ₁, hφ₁⟩ := Module.Finite.exists_fin' R M₁
  obtain ⟨n, φ₃, hφ₃⟩ := Module.Finite.exists_fin' R M₃
  obtain ⟨ψ, hψ⟩ := Module.projective_lifting_property g φ₃ hg
  let Φ : (Fin m → R) × (Fin n → R) →ₗ[R] M₂ := (f ∘ₗ φ₁).coprod ψ
  have hΦ : Function.Surjective Φ := fun m₂ ↦ by
    obtain ⟨y, hy⟩ := hφ₃ (g m₂)
    have hker : m₂ - ψ y ∈ LinearMap.ker g := by
      rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, hψ, hy, sub_self]
    obtain ⟨m₁, hm₁⟩ := (hfg (m₂ - ψ y)).1 hker
    obtain ⟨x, rfl⟩ := hφ₁ m₁
    exact ⟨(x, y), by simp [Φ, hm₁]⟩
  have hinl : (LinearMap.ker φ₁).map (LinearMap.inl R (Fin m → R) (Fin n → R)) ≤
      LinearMap.ker Φ := by
    rintro _ ⟨x, hx, rfl⟩
    simp [Φ, LinearMap.mem_ker.1 hx]
  have hsnd : ∀ w ∈ LinearMap.ker φ₃, ∃ x : Fin m → R, (x, w) ∈ LinearMap.ker Φ := fun w hw ↦ by
    have hgψ : g (-ψ w) = 0 := by
      rw [map_neg, ← LinearMap.comp_apply, hψ, LinearMap.mem_ker.1 hw, neg_zero]
    obtain ⟨m₁, hm₁⟩ := (hfg (-ψ w)).1 hgψ
    obtain ⟨x, rfl⟩ := hφ₁ m₁
    exact ⟨x, by simp [Φ, hm₁]⟩
  rcases le_or_gt m i with hmi | him
  · rw [TauCeti.fittingIdeal_eq_top_of_surjective hφ₁ (by rwa [Module.finrank_fin_fun]),
      Ideal.top_mul, TauCeti.fittingIdeal_eq_minorsIdeal_ker hφ₃,
      TauCeti.fittingIdeal_eq_minorsIdeal_ker hΦ, Module.finrank_prod, Module.finrank_fin_fun,
      Module.finrank_fin_fun]
    have hker₃_le : (LinearMap.ker φ₃).minorsIdeal (n - j) ≤
        (LinearMap.ker Φ).minorsIdeal (n - j) := by
      refine Submodule.minorsIdeal_le_iff.2 fun β w hw ↦ ?_
      choose x hx using fun b ↦ hsnd (w b) (hw b)
      exact Submodule.det_mem_minorsIdeal
        (fun b ↦ β b ∘ₗ LinearMap.snd R (Fin m → R) (Fin n → R)) hx
    exact hker₃_le.trans ((LinearMap.ker Φ).minorsIdeal_antitone (by omega))
  · rcases le_or_gt n j with hnj | hjn
    · rw [TauCeti.fittingIdeal_eq_top_of_surjective hφ₃ (by rwa [Module.finrank_fin_fun]),
        Ideal.mul_top, TauCeti.fittingIdeal_eq_minorsIdeal_ker hφ₁,
        TauCeti.fittingIdeal_eq_minorsIdeal_ker hΦ, Module.finrank_prod, Module.finrank_fin_fun,
        Module.finrank_fin_fun]
      have hleft : Function.LeftInverse (LinearMap.fst R (Fin m → R) (Fin n → R))
          (LinearMap.inl R (Fin m → R) (Fin n → R)) := fun _ ↦ rfl
      calc (LinearMap.ker φ₁).minorsIdeal (m - i)
          = ((LinearMap.ker φ₁).map (LinearMap.inl R (Fin m → R) (Fin n → R))).minorsIdeal
              (m - i) := (Submodule.minorsIdeal_map_of_leftInverse hleft _ _).symm
        _ ≤ (LinearMap.ker Φ).minorsIdeal (m - i) := Submodule.minorsIdeal_mono hinl _
        _ ≤ (LinearMap.ker Φ).minorsIdeal (m + n - (i + j)) :=
            (LinearMap.ker Φ).minorsIdeal_antitone (by omega)
    · set p := m - i
      set q := n - j
      have hpq : m + n - (i + j) = p + q := by omega
      rw [TauCeti.fittingIdeal_eq_minorsIdeal_ker hφ₁,
        TauCeti.fittingIdeal_eq_minorsIdeal_ker hφ₃,
        TauCeti.fittingIdeal_eq_minorsIdeal_ker hΦ, Module.finrank_prod, Module.finrank_fin_fun,
        Module.finrank_fin_fun, hpq]
      refine Submodule.minorsIdeal_mul_le_iff.2 fun α v hv β w hw ↦ ?_
      choose x hx using fun b ↦ hsnd (w b) (hw b)
      let γ : Fin (p + q) → Dual R ((Fin m → R) × (Fin n → R)) := fun k ↦
        Sum.elim (fun a ↦ α a ∘ₗ LinearMap.fst R (Fin m → R) (Fin n → R))
          (fun b ↦ β b ∘ₗ LinearMap.snd R (Fin m → R) (Fin n → R)) (finSumFinEquiv.symm k)
      let u : Fin (p + q) → (Fin m → R) × (Fin n → R) := fun k ↦
        Sum.elim (fun a ↦ (v a, (0 : Fin n → R))) (fun b ↦ (x b, w b)) (finSumFinEquiv.symm k)
      have hu : ∀ k, u k ∈ LinearMap.ker Φ := fun k ↦ by
        dsimp only [u]
        rcases finSumFinEquiv.symm k with a | b
        · exact hinl ⟨v a, hv a, rfl⟩
        · exact hx b
      have hmem := Submodule.det_mem_minorsIdeal γ hu
      have hblocks :
          ((Matrix.of fun r c ↦ γ c (u r)).submatrix finSumFinEquiv finSumFinEquiv) =
            Matrix.fromBlocks (Matrix.of fun a₁ a₂ ↦ α a₂ (v a₁)) 0
              (Matrix.of fun b₁ a₂ ↦ α a₂ (x b₁)) (Matrix.of fun b₁ b₂ ↦ β b₂ (w b₁)) := by
        ext r c
        rw [Matrix.submatrix_apply, Matrix.of_apply]
        dsimp only [γ, u]
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        rcases r with r | r <;> rcases c with c | c <;> simp
      have hdet :
          (Matrix.of fun r c ↦ γ c (u r)).det =
            (Matrix.of fun a₁ a₂ ↦ α a₂ (v a₁)).det *
              (Matrix.of fun b₁ b₂ ↦ β b₂ (w b₁)).det := by
        rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv, hblocks,
          Matrix.det_fromBlocks_zero₁₂]
      rwa [hdet] at hmem

/-- Degree-zero supermultiplicativity in right-exact sequences: if
$M_1 \xrightarrow{f} M_2 \xrightarrow{g} M_3 \to 0$ is right-exact, then
$\mathrm{Fitt}_0(M_1) \cdot \mathrm{Fitt}_0(M_3) \le \mathrm{Fitt}_0(M_2)$. -/
theorem fittingIdeal_zero_mul_le_of_exact {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃}
    (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    TauCeti.fittingIdeal R M₁ 0 * TauCeti.fittingIdeal R M₃ 0 ≤ TauCeti.fittingIdeal R M₂ 0 :=
  fittingIdeal_mul_le_of_exact hfg hg 0 0

/-- **Exact multiplicativity of $\mathrm{Fitt}_0$ for square-presented quotients**: if
$0 \to M_1 \xrightarrow{f} M_2 \xrightarrow{g} M_3 \to 0$ is short exact and $M_3$ admits a square
finite free presentation $F \xrightarrow{\psi} F \xrightarrow{\pi_3} M_3 \to 0$
(`LinearMap.ker π₃ = LinearMap.range ψ`), then
$\mathrm{Fitt}_0(M_2) = \mathrm{Fitt}_0(M_1) \cdot \mathrm{Fitt}_0(M_3)$. -/
theorem fittingIdeal_zero_eq_mul_of_exact_of_ker_eq_range
    {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    {F : Type*} [AddCommGroup F] [Module R F] [Module.Free R F] [Module.Finite R F]
    (ψ : F →ₗ[R] F) {π₃ : F →ₗ[R] M₃} (hπ₃ : Function.Surjective π₃)
    (hker : LinearMap.ker π₃ = LinearMap.range ψ) :
    TauCeti.fittingIdeal R M₂ 0 =
      TauCeti.fittingIdeal R M₁ 0 * TauCeti.fittingIdeal R M₃ 0 := by
  nontriviality R
  obtain ⟨m, π₁, hπ₁⟩ := Module.Finite.exists_fin' R M₁
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property g π₃ hg
  have hrange_eq : LinearMap.range (f ∘ₗ π₁) = LinearMap.range f := by
    rw [LinearMap.range_comp, LinearMap.range_eq_top.2 hπ₁, Submodule.map_top]
  have hσψ : ∀ z : F, -(σ (ψ z)) ∈ LinearMap.range (f ∘ₗ π₁) := fun z ↦ by
    rw [hrange_eq, ← hfg.linearMap_ker_eq, LinearMap.mem_ker, map_neg, ← LinearMap.comp_apply,
      hσ, LinearMap.mem_ker.1 (hker.symm ▸ LinearMap.mem_range_self ψ z), neg_zero]
  obtain ⟨α, hα⟩ := Module.projective_lifting_property
    (f ∘ₗ π₁).rangeRestrict
    (LinearMap.codRestrict (LinearMap.range (f ∘ₗ π₁)) (-(σ ∘ₗ ψ)) hσψ)
    (f ∘ₗ π₁).surjective_rangeRestrict
  have hα_apply (z : F) : f (π₁ (α z)) = -(σ (ψ z)) := by
    simpa using congrArg Subtype.val (LinearMap.congr_fun hα z)
  let Φ : (Fin m → R) × F →ₗ[R] M₂ := (f ∘ₗ π₁).coprod σ
  have hΦ : Function.Surjective Φ := fun m₂ ↦ by
    obtain ⟨y, hy⟩ := hπ₃ (g m₂)
    have hgm : m₂ - σ y ∈ LinearMap.ker g := by
      rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, hσ, hy, sub_self]
    obtain ⟨m₁, hm₁⟩ := (hfg (m₂ - σ y)).1 hgm
    obtain ⟨x, rfl⟩ := hπ₁ m₁
    exact ⟨(x, y), by simp [Φ, hm₁]⟩
  let Ψ : (Fin m → R) × F →ₗ[R] (Fin m → R) × F :=
    (LinearMap.fst R (Fin m → R) F + α ∘ₗ LinearMap.snd R (Fin m → R) F).prod
      (ψ ∘ₗ LinearMap.snd R (Fin m → R) F)
  have hΨ_apply (x : Fin m → R) (z : F) : Ψ (x, z) = (x + α z, ψ z) := rfl
  have hkerΦ : LinearMap.ker Φ =
      ((LinearMap.ker π₁).prod (⊤ : Submodule R F)).map Ψ := by
    ext ⟨x, y⟩
    simp only [LinearMap.mem_ker, Submodule.mem_map, Submodule.mem_prod, Submodule.mem_top,
      and_true, Prod.exists]
    refine ⟨fun hxy ↦ ?_, ?_⟩
    · have hgy : π₃ y = 0 := by
        have hfx : f (π₁ x) + σ y = 0 := hxy
        have h1 : g (f (π₁ x)) + g (σ y) = 0 := by
          rw [← map_add, hfx, map_zero]
        rw [hfg.apply_apply_eq_zero, zero_add, ← LinearMap.comp_apply, hσ] at h1
        exact h1
      have hy_mem : y ∈ LinearMap.range ψ := hker ▸ LinearMap.mem_ker.2 hgy
      obtain ⟨z, rfl⟩ := hy_mem
      have hxα : x - α z ∈ LinearMap.ker π₁ := by
        rw [LinearMap.mem_ker]
        apply hf
        have hfx : f (π₁ x) + σ (ψ z) = 0 := hxy
        rw [map_sub, map_sub, hα_apply z, sub_neg_eq_add, hfx, map_zero]
      exact ⟨x - α z, z, hxα, by simp [hΨ_apply]⟩
    · rintro ⟨x₀, z, hx₀, hEq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq.symm
      simp [Φ, map_add, LinearMap.mem_ker.1 hx₀, hα_apply]
  have hdetΨ : Ψ.det = ψ.det := by
    let b₁ := Module.finBasis R (Fin m → R)
    let b₂ := Module.finBasis R F
    let B := b₁.prod b₂
    rw [← LinearMap.det_toMatrix B, ← LinearMap.det_toMatrix b₂]
    have hmat : LinearMap.toMatrix B B Ψ =
        Matrix.fromBlocks 1 (LinearMap.toMatrix b₂ b₁ α) 0 (LinearMap.toMatrix b₂ b₂ ψ) := by
      ext (i | i) (j | j)
      · simp [B, Ψ, LinearMap.toMatrix_apply, Matrix.one_apply, Finsupp.single_apply]
      · simp [B, Ψ, LinearMap.toMatrix_apply]
      · simp [B, Ψ, LinearMap.toMatrix_apply]
      · simp [B, Ψ, LinearMap.toMatrix_apply]
    rw [hmat, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  have hM₁ : (LinearMap.ker π₁).minorsIdeal (Module.finrank R (Fin m → R)) =
      TauCeti.fittingIdeal R M₁ 0 := by
    rw [TauCeti.fittingIdeal_eq_minorsIdeal_ker hπ₁, Nat.sub_zero]
  rw [TauCeti.fittingIdeal_eq_minorsIdeal_ker hΦ, Nat.sub_zero, hkerΦ,
    LinearMap.minorsIdeal_map_finrank, hdetΨ, Module.finrank_prod,
    Submodule.minorsIdeal_prod_top, hM₁,
    ← ψ.fittingIdeal_zero_eq_span_det_of_ker_eq_range hπ₃ hker, mul_comm]

end GeneralQuotient

/-- For any short exact sequence $0 \to M_1 \xrightarrow{f} M_2 \xrightarrow{g} R / (a) \to 0$ of
finitely generated $R$-modules (with $a \in R$ arbitrary, possibly zero or a zero divisor),
$\mathrm{Fitt}_0(M_2) = (a) \cdot \mathrm{Fitt}_0(M_1)$. -/
theorem fittingIdeal_zero_eq_span_mul_of_exact_quotient_span_singleton {a : R}
    {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] R ⧸ Ideal.span {a}}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    TauCeti.fittingIdeal R M₂ 0 = Ideal.span {a} * TauCeti.fittingIdeal R M₁ 0 := by
  have hker : LinearMap.ker (Ideal.span {a}).mkQ = LinearMap.range (LinearMap.mulLeft R a) := by
    ext r
    simp [Submodule.ker_mkQ, Ideal.mem_span_singleton, dvd_iff_exists_eq_mul_right, eq_comm]
  rw [fittingIdeal_zero_eq_mul_of_exact_of_ker_eq_range hf hfg hg (LinearMap.mulLeft R a)
      (Submodule.mkQ_surjective (Ideal.span {a})) hker,
    TauCeti.fittingIdeal_quotient_zero, mul_comm]

end ExactSequences

/-- Sharpness witness for `TauCeti.fittingIdeal_zero_mul_le_of_exact` and the square-presentation
hypothesis of `TauCeti.fittingIdeal_zero_eq_mul_of_exact_of_ker_eq_range`: on the short exact
sequence
$0 \to \mathbb{Z}[X]/(2) \xrightarrow{\cdot X} \mathbb{Z}[X]/(4, 2X) \to \mathbb{Z}[X]/(4, X) \to 0$
over $\mathbb{Z}[X]$, multiplication by $X$ and reduction modulo $X$ satisfy
$\mathrm{Fitt}_0(\mathbb{Z}[X]/(2)) \cdot \mathrm{Fitt}_0(\mathbb{Z}[X]/(4, X)) = (8, 2X) <
(4, 2X) = \mathrm{Fitt}_0(\mathbb{Z}[X]/(4, 2X))$. -/
theorem exists_shortExact_strict_fittingIdeal_zero_mul :
    let I₁ : Ideal ℤ[X] := Ideal.span {(2 : ℤ[X])}
    let I₂ : Ideal ℤ[X] := Ideal.span {(4 : ℤ[X]), 2 * Polynomial.X}
    let I₃ : Ideal ℤ[X] := Ideal.span {(4 : ℤ[X]), Polynomial.X}
    ∃ (f : (ℤ[X] ⧸ I₁) →ₗ[ℤ[X]] (ℤ[X] ⧸ I₂))
      (g : (ℤ[X] ⧸ I₂) →ₗ[ℤ[X]] (ℤ[X] ⧸ I₃)),
      (∀ p : ℤ[X], f (I₁.mkQ p) = I₂.mkQ (Polynomial.X * p)) ∧
      (∀ p : ℤ[X], g (I₂.mkQ p) = I₃.mkQ p) ∧
      Function.Injective f ∧ Function.Exact f g ∧ Function.Surjective g ∧
      TauCeti.fittingIdeal ℤ[X] (ℤ[X] ⧸ I₁) 0 *
        TauCeti.fittingIdeal ℤ[X] (ℤ[X] ⧸ I₃) 0 =
        Ideal.span {(8 : ℤ[X]), 2 * Polynomial.X} ∧
      TauCeti.fittingIdeal ℤ[X] (ℤ[X] ⧸ I₂) 0 = I₂ ∧
      TauCeti.fittingIdeal ℤ[X] (ℤ[X] ⧸ I₁) 0 *
        TauCeti.fittingIdeal ℤ[X] (ℤ[X] ⧸ I₃) 0 <
        TauCeti.fittingIdeal ℤ[X] (ℤ[X] ⧸ I₂) 0 := by
  dsimp only
  let I₁ : Ideal ℤ[X] := Ideal.span {(2 : ℤ[X])}
  let I₂ : Ideal ℤ[X] := Ideal.span {(4 : ℤ[X]), 2 * Polynomial.X}
  let I₃ : Ideal ℤ[X] := Ideal.span {(4 : ℤ[X]), Polynomial.X}
  have hI₁₂ : I₁ ≤ Submodule.comap (LinearMap.mulLeft ℤ[X] Polynomial.X) I₂ := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Submodule.mem_comap,
      LinearMap.mulLeft_apply, mul_comm]
    exact Ideal.subset_span (by simp)
  have hI₂₃ : I₂ ≤ I₃ := by
    rw [Ideal.span_le]
    rintro p (rfl | rfl)
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · exact I₃.mul_mem_left 2 (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  let f : (ℤ[X] ⧸ I₁) →ₗ[ℤ[X]] (ℤ[X] ⧸ I₂) :=
    I₁.mapQ I₂ (LinearMap.mulLeft ℤ[X] Polynomial.X) hI₁₂
  let g : (ℤ[X] ⧸ I₂) →ₗ[ℤ[X]] (ℤ[X] ⧸ I₃) := I₂.liftQ I₃.mkQ (by rwa [Submodule.ker_mkQ])
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro x hx
    obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective I₁ x
    rw [LinearMap.mem_ker] at hx
    have hXp_mem : Polynomial.X * p ∈ I₂ :=
      (Submodule.Quotient.mk_eq_zero I₂).1 hx
    obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 hXp_mem
    have hc0 : Polynomial.IsRoot c 0 := by
      change Polynomial.eval 0 c = 0
      have hev := congrArg (Polynomial.eval 0) hcd
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X, mul_zero, zero_mul, add_zero] at hev
      omega
    have hXdvd : Polynomial.X ∣ c := by
      simpa using Polynomial.dvd_iff_isRoot.2 hc0
    obtain ⟨c', rfl⟩ := hXdvd
    have hXp : Polynomial.X * (c' * 4 + d * 2) = Polynomial.X * p := by
      linear_combination hcd
    have hp : p = (c' * 2 + d) * 2 := by
      have hcancel := mul_left_cancel₀ (Polynomial.X_ne_zero (R := ℤ)) hXp
      linear_combination -hcancel
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
    exact ⟨c' * 2 + d, by linear_combination hp⟩
  have hg : Function.Surjective g := fun z ↦ by
    obtain ⟨q, rfl⟩ := Submodule.mkQ_surjective I₃ z
    exact ⟨I₂.mkQ q, rfl⟩
  have hfg : Function.Exact f g := fun y ↦ by
    obtain ⟨q, rfl⟩ := Submodule.mkQ_surjective I₂ y
    refine ⟨fun hqy ↦ ?_, ?_⟩
    · have hqI₃ : q ∈ I₃ := (Submodule.Quotient.mk_eq_zero I₃).1 hqy
      obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.1 hqI₃
      refine ⟨I₁.mkQ v, ?_⟩
      change Submodule.Quotient.mk (Polynomial.X * v) = Submodule.Quotient.mk q
      apply (Submodule.Quotient.eq I₂).2
      rw [← huv]
      have hu4 : u * (4 : ℤ[X]) ∈ I₂ :=
        I₂.mul_mem_left u (Ideal.subset_span (Set.mem_insert _ _))
      have hdiff : Polynomial.X * v - (u * 4 + v * Polynomial.X) = -(u * 4) := by ring
      rw [hdiff]
      exact neg_mem hu4
    · rintro ⟨x, hfx⟩
      rw [← hfx]
      obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective I₁ x
      have hXp : Polynomial.X * p ∈ I₃ :=
        mul_comm Polynomial.X p ▸
          I₃.mul_mem_left p (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      exact (Submodule.Quotient.mk_eq_zero I₃).2 hXp
  have hprod_eq :
      TauCeti.fittingIdeal ℤ[X] (ℤ[X] ⧸ I₁) 0 *
        TauCeti.fittingIdeal ℤ[X] (ℤ[X] ⧸ I₃) 0 =
        Ideal.span {(8 : ℤ[X]), 2 * Polynomial.X} := by
    rw [TauCeti.fittingIdeal_quotient_zero, TauCeti.fittingIdeal_quotient_zero]
    dsimp only [I₁, I₃]
    rw [Ideal.span_mul_span]
    refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      obtain rfl : a = 2 := Set.mem_singleton_iff.1 ha
      rcases hb with rfl | hb
      · change (2 : ℤ[X]) * 4 ∈ _
        have h8 : (2 : ℤ[X]) * 4 = 8 := by norm_num
        rw [h8]
        exact Ideal.subset_span (Set.mem_insert _ _)
      · obtain rfl : b = Polynomial.X := Set.mem_singleton_iff.1 hb
        change 2 * Polynomial.X ∈ _
        exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    · rintro p (rfl | hp)
      · have h8 : (8 : ℤ[X]) = 2 * 4 := by norm_num
        rw [h8]
        exact Ideal.subset_span (Set.mul_mem_mul (Set.mem_singleton _) (Set.mem_insert _ _))
      · obtain rfl : p = 2 * Polynomial.X := Set.mem_singleton_iff.1 hp
        exact Ideal.subset_span
          (Set.mul_mem_mul (Set.mem_singleton _) (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  refine ⟨f, g, fun _ ↦ rfl, fun _ ↦ rfl, hf, hfg, hg, hprod_eq,
    TauCeti.fittingIdeal_quotient_zero I₂,
    lt_of_le_of_ne (fittingIdeal_zero_mul_le_of_exact hfg hg) fun heq ↦ ?_⟩
  rw [TauCeti.fittingIdeal_quotient_zero, TauCeti.fittingIdeal_quotient_zero,
    TauCeti.fittingIdeal_quotient_zero] at heq
  let ev0 : ℤ[X] →+* ℤ := Polynomial.evalRingHom 0
  have hmap1 : Ideal.map ev0 I₁ ≤ Ideal.span {(2 : ℤ)} := by
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
      Ideal.mem_comap]
    simp [ev0]
  have hmap3 : Ideal.map ev0 I₃ ≤ Ideal.span {(4 : ℤ)} := by
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro p (rfl | rfl)
    · rw [SetLike.mem_coe, Ideal.mem_comap]
      simp [ev0]
    · rw [SetLike.mem_coe, Ideal.mem_comap]
      simp [ev0]
  have h4_mem : (4 : ℤ[X]) ∈ I₁ * I₃ :=
    heq ▸ Ideal.subset_span (Set.mem_insert (4 : ℤ[X]) _)
  have h4_ev : (4 : ℤ) ∈ Ideal.span {(8 : ℤ)} := by
    have hmem_map : ev0 4 ∈ Ideal.map ev0 (I₁ * I₃) := Ideal.mem_map_of_mem ev0 h4_mem
    rw [Ideal.map_mul] at hmem_map
    have hle : Ideal.map ev0 I₁ * Ideal.map ev0 I₃ ≤ Ideal.span {(8 : ℤ)} := by
      calc Ideal.map ev0 I₁ * Ideal.map ev0 I₃
          ≤ Ideal.span {(2 : ℤ)} * Ideal.span {(4 : ℤ)} := Ideal.mul_mono hmap1 hmap3
        _ = Ideal.span {(8 : ℤ)} := by
            rw [Ideal.span_singleton_mul_span_singleton]
            norm_num
    simpa [ev0] using hle hmem_map
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.1 h4_ev
  omega

end TauCeti

/-! ### Quotient-ring scalar restriction and semilinear transport -/

namespace TauCeti

section SurjectiveAlgebraMap

variable {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]

private theorem isBaseChange_id_of_surjective_algebraMap
    (hRS : Function.Surjective (algebraMap R S)) :
    IsBaseChange S (LinearMap.id : M →ₗ[R] M) := by
  refine IsBaseChange.of_lift_unique _ fun Q _ _ _ _ f ↦ ?_
  refine ⟨{ toFun := f
            map_add' := f.map_add
            map_smul' := fun s m ↦ ?_ }, rfl, fun g hg ↦ ?_⟩
  · obtain ⟨r, rfl⟩ := hRS s
    rw [algebraMap_smul, f.map_smul, RingHom.id_apply, algebraMap_smul]
  · ext m
    exact LinearMap.congr_fun hg m

variable [Module.Finite S M]

/-- **Quotient-ring scalar restriction of Fitting ideals**: if $\mathrm{algebraMap}\ R\ S : R \to S$
is surjective and $M$ is a finitely generated $S$-module, then for every $k \in \mathbb{N}$,
$\mathrm{Fitt}_k^S(M) = \mathrm{Fitt}_k^R(M) \cdot S$. -/
theorem fittingIdeal_eq_map_of_surjective_algebraMap
    (hRS : Function.Surjective (algebraMap R S)) (k : ℕ) :
    TauCeti.fittingIdeal S M k =
      (@TauCeti.fittingIdeal R M _ _ _
        ⟨(Module.Finite.fg_top (R := S) (M := M)).restrictScalars_of_surjective hRS⟩ k).map
        (algebraMap R S) := by
  have : Module.Finite R M :=
    ⟨(Module.Finite.fg_top (R := S) (M := M)).restrictScalars_of_surjective hRS⟩
  exact (isBaseChange_id_of_surjective_algebraMap hRS).fittingIdeal_eq_map k

/-- Along a surjective algebra map $R \to S$, the contraction to $R$ of $\mathrm{Fitt}_k^S(M)$
equals $\mathrm{Fitt}_k^R(M) \sqcup \ker(\mathrm{algebraMap}\ R\ S)$. -/
theorem comap_fittingIdeal_of_surjective_algebraMap
    (hRS : Function.Surjective (algebraMap R S)) (k : ℕ) :
    (TauCeti.fittingIdeal S M k).comap (algebraMap R S) =
      (@TauCeti.fittingIdeal R M _ _ _
        ⟨(Module.Finite.fg_top (R := S) (M := M)).restrictScalars_of_surjective hRS⟩ k) ⊔
        RingHom.ker (algebraMap R S) := by
  rw [fittingIdeal_eq_map_of_surjective_algebraMap hRS,
    Ideal.comap_map_of_surjective (algebraMap R S) hRS, ← RingHom.ker_eq_comap_bot]

end SurjectiveAlgebraMap

section QuotientRing

variable {R M : Type*} [CommRing R] (I : Ideal R)
  [AddCommGroup M] [Module R M] [Module (R ⧸ I) M] [IsScalarTower R (R ⧸ I) M]
  [Module.Finite (R ⧸ I) M]

/-- For a finitely generated $(R / I)$-module $M$, $\mathrm{Fitt}_k^{R / I}(M)$ is the image of
$\mathrm{Fitt}_k^R(M)$ under the quotient map $R \to R / I$. -/
theorem fittingIdeal_quotientRing_eq_map (k : ℕ) :
    TauCeti.fittingIdeal (R ⧸ I) M k =
      (@TauCeti.fittingIdeal R M _ _ _
        ⟨(Module.Finite.fg_top (R := R ⧸ I) (M := M)).restrictScalars_of_surjective
          Ideal.Quotient.mk_surjective⟩ k).map (Ideal.Quotient.mk I) :=
  fittingIdeal_eq_map_of_surjective_algebraMap (S := R ⧸ I) Ideal.Quotient.mk_surjective k

/-- For a finitely generated $(R / I)$-module $M$, the preimage in $R$ of
$\mathrm{Fitt}_k^{R / I}(M)$ equals $\mathrm{Fitt}_k^R(M) \sqcup I$. -/
theorem comap_fittingIdeal_quotientRing (k : ℕ) :
    (TauCeti.fittingIdeal (R ⧸ I) M k).comap (Ideal.Quotient.mk I) =
      (@TauCeti.fittingIdeal R M _ _ _
        ⟨(Module.Finite.fg_top (R := R ⧸ I) (M := M)).restrictScalars_of_surjective
          Ideal.Quotient.mk_surjective⟩ k) ⊔ I := by
  simpa only [Ideal.Quotient.algebraMap_eq, Ideal.mk_ker] using
    comap_fittingIdeal_of_surjective_algebraMap (S := R ⧸ I) Ideal.Quotient.mk_surjective k

end QuotientRing

end TauCeti

namespace LinearEquiv

section SemilinearTransport

variable {R S M N : Type*} [CommRing R] [CommRing S] {σ : R →+* S} {σ' : S →+* R}
  [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]

private theorem fittingIdeal_eq_map_aux [Module.Finite R M] [Module.Finite S N]
    (e : M ≃ₛₗ[σ] N) (k : ℕ) :
    TauCeti.fittingIdeal S N k = (TauCeti.fittingIdeal R M k).map σ := by
  let : Algebra R S := σ.toAlgebra
  let : Module R N := Module.compHom N σ
  have : IsScalarTower R S N := IsScalarTower.of_compHom R S N
  let g : M →ₗ[R] N :=
    { toFun := e
      map_add' := e.map_add
      map_smul' := fun r m ↦ e.map_smulₛₗ r m }
  have hg : IsBaseChange S g := by
    refine IsBaseChange.of_lift_unique _ fun Q _ _ _ _ f ↦ ?_
    refine ⟨{ toFun := fun n ↦ f (e.symm n)
              map_add' := fun x y ↦ by simp [map_add]
              map_smul' := fun s n ↦ ?_ }, ?_, fun h hh ↦ ?_⟩
    · have hs : f (e.symm (s • n)) = σ' s • f (e.symm n) := by
        rw [e.symm.map_smulₛₗ, f.map_smul]
      rw [hs, ← algebraMap_smul S (σ' s)]
      change σ (σ' s) • f (e.symm n) = s • f (e.symm n)
      rw [RingHomInvPair.comp_apply_eq₂]
    · ext m
      simp [g]
    · ext n
      simpa [g] using LinearMap.congr_fun hh (e.symm n)
  exact hg.fittingIdeal_eq_map k

/-- **Semilinear pushforward of Fitting ideals**: across a semilinear module equivalence
$e : M \simeq_{\sigma} N$ over mutually inverse ring homomorphisms $\sigma : R \to S$ and
$\sigma' : S \to R$, $\mathrm{Fitt}_k^S(N) = \mathrm{Fitt}_k^R(M).\mathrm{map}(\sigma)$. -/
theorem fittingIdeal_eq_map [Module.Finite S N] (e : M ≃ₛₗ[σ] N) (k : ℕ) :
    TauCeti.fittingIdeal S N k =
      (@TauCeti.fittingIdeal R M _ _ _
        (Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective) k).map σ := by
  have : Module.Finite R M := Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  exact fittingIdeal_eq_map_aux e k

/-- **Semilinear pullback of Fitting ideals**: across a semilinear module equivalence
$e : M \simeq_{\sigma} N$ over mutually inverse ring homomorphisms $\sigma : R \to S$ and
$\sigma' : S \to R$, $\mathrm{Fitt}_k^R(M) = \mathrm{Fitt}_k^S(N).\mathrm{comap}(\sigma)$. -/
theorem fittingIdeal_eq_comap [Module.Finite R M] (e : M ≃ₛₗ[σ] N) (k : ℕ) :
    TauCeti.fittingIdeal R M k =
      (@TauCeti.fittingIdeal S N _ _ _
        (Module.Finite.of_surjective e.toLinearMap e.surjective) k).comap σ := by
  have : Module.Finite S N := Module.Finite.of_surjective e.toLinearMap e.surjective
  rw [fittingIdeal_eq_map_aux e k]
  ext r
  simp only [Ideal.mem_comap]
  refine ⟨fun hr ↦ Ideal.mem_map_of_mem σ hr, fun hr ↦ ?_⟩
  have hsub : (TauCeti.fittingIdeal R M k).map σ ≤ (TauCeti.fittingIdeal R M k).comap σ' := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    simpa [Ideal.mem_comap, RingHomInvPair.comp_apply_eq] using hx
  simpa [Ideal.mem_comap, RingHomInvPair.comp_apply_eq] using hsub hr

end SemilinearTransport

end LinearEquiv

end
