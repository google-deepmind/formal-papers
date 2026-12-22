module

public import PaperLib.NumberTheory.AutomorphicForm.CubicSchurCore
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Cubic Schur Polynomials: Duality, Weyl Dimension, Norm Bounds, and Newton Sums

Analytic, duality, dimension, and power-sum theory for three-variable Schur polynomials
$s_{(k + l, k, 0)}(\alpha, \beta, \gamma)$ building on
`PaperLib.NumberTheory.AutomorphicForm.CubicSchurCore`:
* **Cofactor and unitary duality**: polynomial cofactor duality, multiset invariance, unitary
  duality over star semirings, and the complex set-equality bridge;
* **Weyl dimension and norm bounds**: exact tableau count
  $\frac{1}{2}(k + 1)(l + 1)(k + l + 2)$, general norm bound, induced-$\mathrm{GL}_2$ norm
  bounds (both exact $\alpha\beta = 1, \gamma = 1$ and twisted
  $\|\alpha\beta\| = 1, \|\gamma\| \le 1$);
* **Cubic power sums and Newton identities**: $p_k(\alpha, \beta, \gamma)$, low-degree and
  three-term recurrences, bivariate Newton polynomials $P_k(X_0, X_1)$ of total degree $\le k$,
  and norm bounds.

## Main declarations

- `AutomorphicForm.cubicSchurEval_cofactor`,
  `AutomorphicForm.cubicSchurEval_eq_of_multiset_eq`,
  `AutomorphicForm.cubicSchurEval_star_of_multiset_eq`,
  `AutomorphicForm.multiset_cofactor_eq_star_of_set_eq_complex`,
  `AutomorphicForm.cubicSchurEval_star_of_set_eq_complex`
- `AutomorphicForm.two_mul_card_boundedSSYT_cubicYoungDiagram`,
  `AutomorphicForm.two_mul_cubicSchurEval_one`, `AutomorphicForm.norm_cubicSchurEval_le`,
  `AutomorphicForm.two_mul_norm_cubicSchurEval_le`,
  `AutomorphicForm.norm_cubicSchurEval_one_right_le`,
  `AutomorphicForm.norm_cubicSchurEval_of_norm_mul_eq_one`
- `AutomorphicForm.cubicPowerSum`, `AutomorphicForm.cubicPowerSum_two`,
  `AutomorphicForm.cubicPowerSum_two_eq_cubicSchurEval`, `AutomorphicForm.cubicPowerSum_add_three`,
  `AutomorphicForm.cubicPowerSumPoly`, `AutomorphicForm.eval_cubicPowerSumPoly_of_mul_eq_one`,
  `AutomorphicForm.totalDegree_cubicPowerSumPoly_le`, `AutomorphicForm.norm_cubicPowerSum_le`

## References

* Jesse Jääsaari, *On Signs of Fourier Coefficients of Hecke-Maass Cusp Forms on
  $\mathrm{GL}_3$*, arXiv:2204.06261 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace AutomorphicForm

/-! ### 4. Cofactor and Unitary Duality, Weyl Dimension, and Norm Bounds -/

section Duality

/-- Polynomial cofactor duality for cubic Schur polynomials over any commutative semiring $R$:
$s_{(k+l, k, 0)}(\beta\gamma, \alpha\gamma, \alpha\beta) =
(\alpha\beta\gamma)^k s_{(l+k, l, 0)}(\alpha, \beta, \gamma)$. -/
theorem cubicSchurEval_cofactor {R : Type*} [CommSemiring R] (k l : ℕ) (α β γ : R) :
    cubicSchurEval k l (β * γ) (α * γ) (α * β) =
      (α * β * γ) ^ k * cubicSchurEval l k α β γ := by
  let xℤ : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 0
  let yℤ : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 1
  let zℤ : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 2
  have hvan : vandermonde3 (yℤ * zℤ) (xℤ * zℤ) (xℤ * yℤ) =
      -(xℤ * yℤ * zℤ) * vandermonde3 xℤ yℤ zℤ := by simp only [vandermonde3_def]; ring
  have hne : vandermonde3 (yℤ * zℤ) (xℤ * zℤ) (xℤ * yℤ) ≠ 0 := by
    intro h; have h0 := congrArg (MvPolynomial.eval ![(3 : ℤ), 2, 1]) h
    simp [vandermonde3_def, xℤ, yℤ, zℤ] at h0
  have halt : alternant3 (k + l + 2) (k + 1) 0 (yℤ * zℤ) (xℤ * zℤ) (xℤ * yℤ) =
      -(xℤ * yℤ * zℤ) ^ (k + 1) * alternant3 (l + k + 2) (l + 1) 0 xℤ yℤ zℤ := by
    rw [alternant3_expand, alternant3_expand, show l + k + 2 = k + l + 2 by omega]
    simp only [pow_zero, mul_one, mul_pow, show k + l + 2 = (k + 1) + (l + 1) by omega, pow_add]
    ring
  have hℤ : cubicSchurEval k l (yℤ * zℤ) (xℤ * zℤ) (xℤ * yℤ) =
      (xℤ * yℤ * zℤ) ^ k * cubicSchurEval l k xℤ yℤ zℤ := by
    refine mul_right_cancel₀ hne ?_
    rw [cubicSchurEval_mul_vandermonde3, halt, hvan]
    calc -(xℤ * yℤ * zℤ) ^ (k + 1) * alternant3 (l + k + 2) (l + 1) 0 xℤ yℤ zℤ
      _ = -(xℤ * yℤ * zℤ) ^ (k + 1) * (cubicSchurEval l k xℤ yℤ zℤ * vandermonde3 xℤ yℤ zℤ) := by
          rw [cubicSchurEval_mul_vandermonde3]
      _ = (xℤ * yℤ * zℤ) ^ k * cubicSchurEval l k xℤ yℤ zℤ *
            (-(xℤ * yℤ * zℤ) * vandermonde3 xℤ yℤ zℤ) := by rw [pow_succ]; ring
  have hℕ : cubicSchurEval k l
      ((MvPolynomial.X 1 : MvPolynomial (Fin 3) ℕ) * MvPolynomial.X 2)
      (MvPolynomial.X 0 * MvPolynomial.X 2) (MvPolynomial.X 0 * MvPolynomial.X 1) =
      (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) ^ k *
        cubicSchurEval l k (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) :=
    MvPolynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective <| by
      simpa only [map_cubicSchurEval, map_mul, map_pow, MvPolynomial.map_X] using hℤ
  simpa only [map_cubicSchurEval, map_mul, map_pow, MvPolynomial.eval₂Hom_X',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] using congrArg (MvPolynomial.eval₂Hom (Nat.castRingHom R) ![α, β, γ]) hℕ

private lemma cubicSchurEval_swap01 {R : Type*} [CommSemiring R] (k l : ℕ) (α β γ : R) :
    cubicSchurEval k l β α γ = cubicSchurEval k l α β γ := by
  have h := cubicSchurEval_perm k l α β γ (Equiv.swap 0 1)
  rw [cubicSchurEval_def]
  exact (congrArg (fun f ↦ MvPolynomial.eval f (cubicSchurPoly R k l))
    (by ext i; fin_cases i <;> rfl)).trans h

private lemma cubicSchurEval_swap12 {R : Type*} [CommSemiring R] (k l : ℕ) (α β γ : R) :
    cubicSchurEval k l α γ β = cubicSchurEval k l α β γ := by
  have h := cubicSchurEval_perm k l α β γ (Equiv.swap 1 2)
  rw [cubicSchurEval_def]
  exact (congrArg (fun f ↦ MvPolynomial.eval f (cubicSchurPoly R k l))
    (by ext i; fin_cases i <;> rfl)).trans h

/-- Multiset invariance of `AutomorphicForm.cubicSchurEval`: equal three-element multisets yield
equal cubic Schur values. -/
theorem cubicSchurEval_eq_of_multiset_eq {R : Type*} [CommSemiring R] (k l : ℕ)
    {α₁ β₁ γ₁ α₂ β₂ γ₂ : R}
    (h : Multiset.ofList [α₁, β₁, γ₁] = Multiset.ofList [α₂, β₂, γ₂]) :
    cubicSchurEval k l α₁ β₁ γ₁ = cubicSchurEval k l α₂ β₂ γ₂ := by
  have hperm : [α₁, β₁, γ₁].Perm [α₂, β₂, γ₂] := Multiset.coe_eq_coe.mp h
  have hmem : α₂ = α₁ ∨ α₂ = β₁ ∨ α₂ = γ₁ := by simpa using hperm.symm.subset (by simp)
  rcases hmem with h1 | h1 | h1
  · subst h1
    rcases List.perm_pair.mp ((List.perm_cons _).mp hperm) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (cubicSchurEval_swap12 k l _ _ _).symm
  · subst h1
    have hp2 := (List.perm_cons _).mp ((List.Perm.swap α₂ α₁ [γ₁]).symm.trans hperm)
    rcases List.perm_pair.mp hp2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact cubicSchurEval_swap01 k l _ _ _
    · rw [← cubicSchurEval_swap01, cubicSchurEval_swap12]
  · subst h1
    have hp2 := (List.perm_cons _).mp
      (((List.Perm.swap α₂ β₁ []).cons α₁ |>.trans (List.Perm.swap α₂ α₁ [β₁])).symm.trans hperm)
    rcases List.perm_pair.mp hp2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [cubicSchurEval_swap12, cubicSchurEval_swap01]
    · rw [cubicSchurEval_swap12, cubicSchurEval_swap01, cubicSchurEval_swap12]

/-- Unitary conjugation duality over any commutative star semiring $R$: if $\alpha\beta\gamma = 1$
and $\{\beta\gamma, \alpha\gamma, \alpha\beta\} = \{\alpha^*, \beta^*, \gamma^*\}$ as multisets,
then $s_{(l+k, l, 0)}(\alpha, \beta, \gamma) = s_{(k+l, k, 0)}(\alpha, \beta, \gamma)^*$. -/
theorem cubicSchurEval_star_of_multiset_eq {R : Type*} [CommSemiring R] [StarRing R]
    (k l : ℕ) {α β γ : R} (hprod : α * β * γ = 1)
    (hmult : Multiset.ofList [β * γ, α * γ, α * β] =
      Multiset.ofList [star α, star β, star γ]) :
    cubicSchurEval l k α β γ = star (cubicSchurEval k l α β γ) := by
  calc cubicSchurEval l k α β γ
    _ = (α * β * γ) ^ k * cubicSchurEval l k α β γ := by rw [hprod, one_pow, one_mul]
    _ = cubicSchurEval k l (β * γ) (α * γ) (α * β) := (cubicSchurEval_cofactor k l α β γ).symm
    _ = cubicSchurEval k l (star α) (star β) (star γ) :=
        cubicSchurEval_eq_of_multiset_eq k l hmult
    _ = star (cubicSchurEval k l α β γ) := (map_cubicSchurEval (starRingEnd R) k l α β γ).symm

private lemma inv_eq_star_of_two_eq {u v : ℂ} (hprod : u * u * v = 1) (huv : u ≠ v)
    (hset : ({u⁻¹, v⁻¹} : Set ℂ) = {star u, star v}) :
    u⁻¹ = star u ∧ v⁻¹ = star v := by
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hprod
  have hmem : u⁻¹ ∈ ({star u, star v} : Set ℂ) := hset ▸ Set.mem_insert u⁻¹ {v⁻¹}
  have hmemv : v⁻¹ ∈ ({star u, star v} : Set ℂ) := hset ▸ Set.mem_insert_of_mem u⁻¹ rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem hmemv
  rcases hmem with h1 | h2
  · rcases hmemv with h3 | h4
    · exact absurd (inv_injective (h1.trans h3.symm)) huv
    · exact ⟨h1, h4⟩
  · rcases hmemv with h3 | h4
    · have hv : v = (star u)⁻¹ := by rw [← h3, inv_inv]
      have hsu0 : star u ≠ 0 := star_ne_zero.mpr hu0
      have hsq : u ^ 2 = star u := by
        have h' := congrArg (· * star u) (by simpa [sq, hv] using hprod : u ^ 2 * (star u)⁻¹ = 1)
        rw [mul_assoc, inv_mul_cancel₀ hsu0, mul_one, one_mul] at h'; exact h'
      have hnorm : ‖u‖ ^ 2 = ‖u‖ := by
        simpa [norm_pow, Complex.norm_conj] using congrArg norm hsq
      have hnorm1 : ‖u‖ = 1 := mul_right_cancel₀ (norm_ne_zero_iff.mpr hu0) (by nlinarith)
      have hunit : u * star u = 1 := by
        have h' := Complex.mul_conj' u; rw [hnorm1, Complex.ofReal_one, one_pow] at h'; exact h'
      have hinv : u⁻¹ = star u :=
        eq_comm.mp (mul_left_cancel₀ hu0 (by rw [hunit, mul_inv_cancel₀ hu0]))
      exact absurd (inv_injective (hinv.trans h3.symm)) huv
    · exact absurd (inv_injective (h2.trans h4.symm)) huv

/-- Complex set-to-multiset bridge for unitary $\mathrm{GL}_3$ Satake triples: if
$\alpha, \beta, \gamma \in \mathbb{C}$ satisfy $\alpha\beta\gamma = 1$ and
$\{\alpha^{-1}, \beta^{-1}, \gamma^{-1}\} = \{\overline{\alpha}, \overline{\beta},
\overline{\gamma}\}$ as sets, then $(\beta\gamma, \alpha\gamma, \alpha\beta)$ and
$(\overline{\alpha}, \overline{\beta}, \overline{\gamma})$ agree as multisets. -/
theorem multiset_cofactor_eq_star_of_set_eq_complex {α β γ : ℂ} (hprod : α * β * γ = 1)
    (hset : ({α⁻¹, β⁻¹, γ⁻¹} : Set ℂ) = {star α, star β, star γ}) :
    Multiset.ofList [β * γ, α * γ, α * β] = Multiset.ofList [star α, star β, star γ] := by
  have hα0 : α ≠ 0 := fun h ↦ by simp [h] at hprod
  have hβ0 : β ≠ 0 := fun h ↦ by simp [h] at hprod
  have hγ0 : γ ≠ 0 := fun h ↦ by simp [h] at hprod
  have hbc : β * γ = α⁻¹ := mul_left_cancel₀ hα0 (by rw [mul_inv_cancel₀ hα0, ← mul_assoc, hprod])
  have hac : α * γ = β⁻¹ := mul_left_cancel₀ hβ0 (by
    rw [mul_inv_cancel₀ hβ0, mul_left_comm, ← mul_assoc, hprod])
  have hab : α * β = γ⁻¹ := mul_right_cancel₀ hγ0 (by rw [inv_mul_cancel₀ hγ0, hprod])
  rw [hbc, hac, hab]
  by_cases hαβ : α = β
  · subst hαβ
    by_cases hαγ : α = γ
    · subst hαγ
      have heq : α⁻¹ = star α := Set.singleton_eq_singleton_iff.mp (by simpa using hset)
      simp [heq]
    · obtain ⟨h1, h2⟩ := inv_eq_star_of_two_eq hprod hαγ (by simpa [Set.insert_idem] using hset)
      rw [h1, h2]
  · by_cases hαγ : α = γ
    · subst hαγ
      have hs : ({α⁻¹, β⁻¹} : Set ℂ) = {star α, star β} := by
        ext x; have hx := Set.ext_iff.mp hset x; simp only [Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx ⊢; tauto
      obtain ⟨h1, h2⟩ := inv_eq_star_of_two_eq (by linear_combination hprod) hαβ hs
      rw [h1, h2]
    · by_cases hβγ : β = γ
      · subst hβγ
        have hs : ({β⁻¹, α⁻¹} : Set ℂ) = {star β, star α} := by
          ext x; have hx := Set.ext_iff.mp hset x; simp only [Set.mem_insert_iff,
            Set.mem_singleton_iff] at hx ⊢; tauto
        obtain ⟨h1, h2⟩ := inv_eq_star_of_two_eq (by linear_combination hprod) (Ne.symm hαβ) hs
        rw [h1, h2]
      · have hnd1 : ([α⁻¹, β⁻¹, γ⁻¹] : List ℂ).Nodup := by
          simp [inv_injective.ne hαβ, inv_injective.ne hαγ, inv_injective.ne hβγ]
        have hnd2 : ([star α, star β, star γ] : List ℂ).Nodup := by
          have hst : Function.Injective (starRingEnd ℂ) := star_involutive.injective
          simp [hst.ne hαβ, hst.ne hαγ, hst.ne hβγ]
        exact Multiset.coe_eq_coe.mpr ((List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun x ↦ by
          have hx := Set.ext_iff.mp hset x; simpa using hx)

/-- Unitary conjugation duality for complex Satake parameters given by set equality:
if $\alpha\beta\gamma = 1$ and
$\{\alpha^{-1}, \beta^{-1}, \gamma^{-1}\} = \{\overline{\alpha}, \overline{\beta},
\overline{\gamma}\}$, then
$s_{(l+k, l, 0)}(\alpha, \beta, \gamma) = \overline{s_{(k+l, k, 0)}(\alpha, \beta, \gamma)}$. -/
theorem cubicSchurEval_star_of_set_eq_complex (k l : ℕ) {α β γ : ℂ} (hprod : α * β * γ = 1)
    (hset : ({α⁻¹, β⁻¹, γ⁻¹} : Set ℂ) = {star α, star β, star γ}) :
    cubicSchurEval l k α β γ = star (cubicSchurEval k l α β γ) :=
  cubicSchurEval_star_of_multiset_eq k l hprod
    (multiset_cofactor_eq_star_of_set_eq_complex hprod hset)

end Duality

section DimensionAndNormBounds

/-- Exact count of bounded semistandard Young tableaux of shape $(k+l, k, 0)$ in the alphabet
$\{0, 1, 2\}$ (the $\mathrm{GL}_3$ Weyl dimension formula):
$2 \cdot |\mathrm{BoundedSSYT}_3(k+l, k, 0)| = (k + 1)(l + 1)(k + l + 2)$. -/
theorem two_mul_card_boundedSSYT_cubicYoungDiagram (k l : ℕ) :
    2 * Fintype.card (TauCeti.BoundedSSYT 3 (cubicYoungDiagram k l)) =
      (k + 1) * (l + 1) * (k + l + 2) := by
  let t : Polynomial ℤ := Polynomial.X
  have hvan : vandermonde3 (t ^ 2) t 1 = (t + 1) * (t * (t - 1) ^ 3) := by
    rw [vandermonde3_def]; ring
  have hne : t * (t - 1) ^ 3 ≠ 0 := by
    intro h; have h2 := congrArg (Polynomial.eval 2) h; simp [t] at h2
  have hpoly : cubicSchurEval k l (t ^ 2) t 1 * (t + 1) =
      t ^ k * (∑ i ∈ Finset.range (k + 1), t ^ i) *
        (∑ i ∈ Finset.range (l + 1), t ^ i) *
        (∑ i ∈ Finset.range (k + l + 2), t ^ i) := by
    refine mul_right_cancel₀ hne ?_
    rw [mul_assoc, ← hvan, cubicSchurEval_mul_vandermonde3]
    set u : Polynomial ℤ := t ^ (k + 1)
    set v : Polynomial ℤ := t ^ (k + l + 2)
    have halt : alternant3 (k + l + 2) (k + 1) 0 (t ^ 2) t 1 = (v - u) * (v - 1) * (u - 1) := by
      rw [alternant3_expand]
      have hv2 : (t ^ 2) ^ (k + l + 2) = v ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
      have hu2 : (t ^ 2) ^ (k + 1) = u ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
      rw [hv2, hu2]; simp only [pow_zero, one_pow, mul_one, one_mul]; ring
    rw [halt]
    have hvu : v - u = t ^ (k + 1) * ((∑ i ∈ Finset.range (l + 1), t ^ i) * (t - 1)) := by
      have hv : v = t ^ (k + 1) * t ^ (l + 1) := by
        change t ^ (k + l + 2) = _; rw [show k + l + 2 = (k + 1) + (l + 1) by omega, pow_add]
      rw [hv, show u = t ^ (k + 1) * 1 by rw [mul_one], ← mul_sub, ← geom_sum_mul t (l + 1)]
    rw [(geom_sum_mul t (k + 1)).symm, (geom_sum_mul t (k + l + 2)).symm, hvu, pow_succ]; ring
  have hev := congrArg (Polynomial.evalRingHom (1 : ℤ)) hpoly
  have hev_sum : ∀ m : ℕ, Polynomial.evalRingHom (1 : ℤ) (∑ i ∈ Finset.range m, t ^ i) = m :=
    fun m ↦ by simp [t]
  rw [map_mul, map_mul, map_mul, map_mul, map_add, map_pow, map_cubicSchurEval, hev_sum, hev_sum,
    hev_sum] at hev
  simp only [Polynomial.coe_evalRingHom, t, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one, one_pow, one_mul] at hev
  have hcard : cubicSchurEval k l (1 : ℤ) 1 1 =
      (Fintype.card (TauCeti.BoundedSSYT 3 (cubicYoungDiagram k l)) : ℤ) := by
    have hones : (![(1 : ℤ), 1, 1] : Fin 3 → ℤ) = fun _ ↦ 1 := by ext i; fin_cases i <;> rfl
    rw [cubicSchurEval_def, cubicSchurPoly_def, hones,
      TauCeti.eval_one_diagramSchurPoly_eq_card_boundedSSYT, Nat.card_eq_fintype_card]
  rw [hcard] at hev
  exact Nat.cast_injective (R := ℤ) (by push_cast at hev ⊢; linarith)

/-- Weyl dimension formula for `AutomorphicForm.cubicSchurEval` evaluated at $(1, 1, 1)$ over any
commutative semiring $R$: $2\,s_{(k+l, k, 0)}(1, 1, 1) = (k + 1)(l + 1)(k + l + 2)$. -/
theorem two_mul_cubicSchurEval_one {R : Type*} [CommSemiring R] (k l : ℕ) :
    2 * cubicSchurEval k l (1 : R) 1 1 = ((k + 1) * (l + 1) * (k + l + 2) : R) := by
  have hones : (![(1 : R), 1, 1] : Fin 3 → R) = fun _ ↦ 1 := by ext i; fin_cases i <;> rfl
  rw [cubicSchurEval_def, cubicSchurPoly_def, hones,
    TauCeti.eval_one_diagramSchurPoly_eq_card_boundedSSYT, Nat.card_eq_fintype_card]
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using
    congrArg (Nat.cast (R := R)) (two_mul_card_boundedSSYT_cubicYoungDiagram k l)

private lemma card_boundedSSYT_cubicYoungDiagram_cast_real (k l : ℕ) :
    (Fintype.card (TauCeti.BoundedSSYT 3 (cubicYoungDiagram k l)) : ℝ) =
      (((k + 1) * (l + 1) * (k + l + 2) : ℝ) / 2) := by
  have h := congrArg (Nat.cast (R := ℝ)) (two_mul_card_boundedSSYT_cubicYoungDiagram k l)
  push_cast at h; linarith

private lemma weight_le_rowLen_zero {N : ℕ} {μ : YoungDiagram}
    (T : TauCeti.BoundedSSYT N μ) (i : Fin N) :
    TauCeti.BoundedSSYT.weight T i ≤ μ.rowLen 0 := by
  rw [TauCeti.BoundedSSYT.weight_apply, SemistandardYoungTableau.content_apply]
  have hle := Finset.card_le_card_of_injOn Prod.snd
    (s := μ.cells.filter fun c ↦ T.val c.1 c.2 = (i : ℕ)) (t := Finset.range (μ.rowLen 0))
    (fun c hc ↦ by
      rw [Finset.mem_coe, Finset.mem_filter, YoungDiagram.mem_cells] at hc
      rw [Finset.mem_coe, Finset.mem_range]
      exact (YoungDiagram.mem_iff_lt_rowLen.mp hc.1).trans_le (μ.rowLen_anti 0 c.1 (Nat.zero_le _)))
    (fun c₁ hc₁ c₂ hc₂ heq ↦ by
      rw [Finset.mem_coe, Finset.mem_filter, YoungDiagram.mem_cells] at hc₁ hc₂
      rcases c₁ with ⟨r₁, j₁⟩; rcases c₂ with ⟨r₂, j₂⟩; dsimp only at heq; subst heq
      rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
      · exact absurd (hc₁.2.trans hc₂.2.symm) (ne_of_lt (T.val.col_strict hlt hc₂.1))
      · rfl
      · exact absurd (hc₂.2.trans hc₁.2.symm) (ne_of_lt (T.val.col_strict hgt hc₁.1)))
  simpa only [Finset.card_range] using hle

/-- General norm bound for `AutomorphicForm.cubicSchurEval`: if $\|\alpha\|, \|\beta\|, \|\gamma\|
\le B$ with $0 \le B$, then
$\|s_{(k+l, k, 0)}(\alpha, \beta, \gamma)\| \le \frac{(k+1)(l+1)(k+l+2)}{2} B^{2k+l}$. -/
theorem norm_cubicSchurEval_le {R : Type*} [SeminormedCommRing R] [NormOneClass R]
    (k l : ℕ) {α β γ : R} {B : ℝ} (hB : 0 ≤ B)
    (hα : ‖α‖ ≤ B) (hβ : ‖β‖ ≤ B) (hγ : ‖γ‖ ≤ B) :
    ‖cubicSchurEval k l α β γ‖ ≤
      (((k + 1) * (l + 1) * (k + l + 2) : ℝ) / 2) * B ^ (2 * k + l) := by
  rw [cubicSchurEval_def, cubicSchurPoly_def, TauCeti.eval_diagramSchurPoly]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ T : TauCeti.BoundedSSYT 3 (cubicYoungDiagram k l),
        ‖∏ i : Fin 3, ![α, β, γ] i ^ TauCeti.BoundedSSYT.weight T i‖
    _ ≤ ∑ _T : TauCeti.BoundedSSYT 3 (cubicYoungDiagram k l), B ^ (2 * k + l) := by
        refine Finset.sum_le_sum fun T _ ↦ ?_
        have hsum : TauCeti.BoundedSSYT.weight T 0 + TauCeti.BoundedSSYT.weight T 1 +
            TauCeti.BoundedSSYT.weight T 2 = 2 * k + l := by
          simpa [Fin.sum_univ_three, card_cubicYoungDiagram] using TauCeti.BoundedSSYT.sum_weight T
        rw [Fin.prod_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons]
        have hp : ∀ (x : R), ‖x‖ ≤ B → ∀ n : ℕ, ‖x ^ n‖ ≤ B ^ n := fun x hx n ↦
          (norm_pow_le x n).trans (pow_le_pow_left₀ (norm_nonneg _) hx n)
        calc ‖α ^ TauCeti.BoundedSSYT.weight T 0 * β ^ TauCeti.BoundedSSYT.weight T 1 *
              γ ^ TauCeti.BoundedSSYT.weight T 2‖
          _ ≤ ‖α ^ TauCeti.BoundedSSYT.weight T 0‖ * ‖β ^ TauCeti.BoundedSSYT.weight T 1‖ *
              ‖γ ^ TauCeti.BoundedSSYT.weight T 2‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          _ ≤ B ^ TauCeti.BoundedSSYT.weight T 0 * B ^ TauCeti.BoundedSSYT.weight T 1 *
              B ^ TauCeti.BoundedSSYT.weight T 2 :=
            mul_le_mul (mul_le_mul (hp α hα _) (hp β hβ _) (norm_nonneg _) (pow_nonneg hB _))
              (hp γ hγ _) (norm_nonneg _) (mul_nonneg (pow_nonneg hB _) (pow_nonneg hB _))
          _ = B ^ (2 * k + l) := by rw [← pow_add, ← pow_add, hsum]
    _ = (((k + 1) * (l + 1) * (k + l + 2) : ℝ) / 2) * B ^ (2 * k + l) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          card_boundedSSYT_cubicYoungDiagram_cast_real]

/-- Cleared-denominator form of `AutomorphicForm.norm_cubicSchurEval_le`. -/
theorem two_mul_norm_cubicSchurEval_le {R : Type*} [SeminormedCommRing R] [NormOneClass R]
    (k l : ℕ) {α β γ : R} {B : ℝ} (hB : 0 ≤ B)
    (hα : ‖α‖ ≤ B) (hβ : ‖β‖ ≤ B) (hγ : ‖γ‖ ≤ B) :
    2 * ‖cubicSchurEval k l α β γ‖ ≤
      ((k + 1) * (l + 1) * (k + l + 2) : ℝ) * B ^ (2 * k + l) := by
  have := norm_cubicSchurEval_le k l hB hα hβ hγ; linarith

/-- Induced $\mathrm{GL}_2$ norm bound for `AutomorphicForm.cubicSchurEval`: if $\alpha\beta = 1$
and $\|\alpha\|, \|\beta\| \le B$ with $1 \le B$, then
$\|s_{(k+l, k, 0)}(\alpha, \beta, 1)\| \le \frac{(k+1)(l+1)(k+l+2)}{2} B^{k+l}$. -/
theorem norm_cubicSchurEval_one_right_le {R : Type*} [SeminormedCommRing R] [NormOneClass R]
    (k l : ℕ) {α β : R} {B : ℝ} (hB : 1 ≤ B) (hαβ : α * β = 1)
    (hα : ‖α‖ ≤ B) (hβ : ‖β‖ ≤ B) :
    ‖cubicSchurEval k l α β 1‖ ≤
      (((k + 1) * (l + 1) * (k + l + 2) : ℝ) / 2) * B ^ (k + l) := by
  rw [cubicSchurEval_def, cubicSchurPoly_def, TauCeti.eval_diagramSchurPoly]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ T : TauCeti.BoundedSSYT 3 (cubicYoungDiagram k l),
        ‖∏ i : Fin 3, ![α, β, (1 : R)] i ^ TauCeti.BoundedSSYT.weight T i‖
    _ ≤ ∑ _T : TauCeti.BoundedSSYT 3 (cubicYoungDiagram k l), B ^ (k + l) := by
        refine Finset.sum_le_sum fun T _ ↦ ?_
        rw [Fin.prod_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, one_pow, mul_one]
        set a := TauCeti.BoundedSSYT.weight T 0
        set b := TauCeti.BoundedSSYT.weight T 1
        have ha : a ≤ k + l := by
          simpa only [cubicYoungDiagram_rowLen_zero] using weight_le_rowLen_zero T 0
        have hb : b ≤ k + l := by
          simpa only [cubicYoungDiagram_rowLen_zero] using weight_le_rowLen_zero T 1
        rcases le_total a b with hab | hba
        · have hsimp : α ^ a * β ^ b = β ^ (b - a) := by
            conv_lhs => rw [← Nat.add_sub_of_le hab, pow_add, ← mul_assoc, ← mul_pow, hαβ,
              one_pow, one_mul]
          rw [hsimp]
          exact (norm_pow_le _ _).trans ((pow_le_pow_left₀ (norm_nonneg _) hβ _).trans
            (pow_le_pow_right₀ hB ((Nat.sub_le b a).trans hb)))
        · have hsimp : α ^ a * β ^ b = α ^ (a - b) := by
            conv_lhs => rw [← Nat.add_sub_of_le hba, pow_add, mul_right_comm, ← mul_pow, hαβ,
              one_pow, one_mul]
          rw [hsimp]
          exact (norm_pow_le _ _).trans ((pow_le_pow_left₀ (norm_nonneg _) hα _).trans
            (pow_le_pow_right₀ hB ((Nat.sub_le a b).trans ha)))
    _ = (((k + 1) * (l + 1) * (k + l + 2) : ℝ) / 2) * B ^ (k + l) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          card_boundedSSYT_cubicYoungDiagram_cast_real]

/-- General twisted induced-$\mathrm{GL}_2$ Schur bound over $\mathbb{C}$: if $\|\alpha\beta\| = 1$,
$\|\alpha\|, \|\beta\| \le B$ with $1 \le B$, and $\|\gamma\| \le 1$, then
$\|s_{(k+l, k, 0)}(\alpha, \beta, \gamma)\| \le \frac{(k+1)(l+1)(k+l+2)}{2} B^{k+l}$. -/
theorem norm_cubicSchurEval_of_norm_mul_eq_one (k l : ℕ) {α β γ : ℂ} {B : ℝ}
    (hB : 1 ≤ B) (hαβ : ‖α * β‖ = 1) (hα : ‖α‖ ≤ B) (hβ : ‖β‖ ≤ B) (hγ : ‖γ‖ ≤ 1) :
    ‖cubicSchurEval k l α β γ‖ ≤
      (((k + 1) * (l + 1) * (k + l + 2) : ℝ) / 2) * B ^ (k + l) := by
  rw [cubicSchurEval_def, cubicSchurPoly_def, TauCeti.eval_diagramSchurPoly]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun T _ ↦ ?_).trans
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      card_boundedSSYT_cubicYoungDiagram_cast_real]))
  rw [Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, norm_mul, norm_pow]
  set a := TauCeti.BoundedSSYT.weight T 0
  set b := TauCeti.BoundedSSYT.weight T 1
  have ha : a ≤ k + l := by
    simpa only [cubicYoungDiagram_rowLen_zero] using weight_le_rowLen_zero T 0
  have hb : b ≤ k + l := by
    simpa only [cubicYoungDiagram_rowLen_zero] using weight_le_rowLen_zero T 1
  have hmul1 : ‖α‖ * ‖β‖ = 1 := by simpa only [norm_mul] using hαβ
  have hab_le : ‖α‖ ^ a * ‖β‖ ^ b ≤ B ^ (k + l) := by
    rcases le_total a b with hab | hba
    · rw [show ‖α‖ ^ a * ‖β‖ ^ b = ‖β‖ ^ (b - a) by
        conv_lhs => rw [← Nat.add_sub_of_le hab, pow_add, ← mul_assoc, ← mul_pow, hmul1,
          one_pow, one_mul]]
      exact (pow_le_pow_left₀ (norm_nonneg _) hβ _).trans
        (pow_le_pow_right₀ hB ((Nat.sub_le b a).trans hb))
    · rw [show ‖α‖ ^ a * ‖β‖ ^ b = ‖α‖ ^ (a - b) by
        conv_lhs => rw [← Nat.add_sub_of_le hba, pow_add, mul_right_comm, ← mul_pow, hmul1,
          one_pow, one_mul]]
      exact (pow_le_pow_left₀ (norm_nonneg _) hα _).trans
        (pow_le_pow_right₀ hB ((Nat.sub_le a b).trans ha))
  exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hγ) (by positivity)).trans
    (by rwa [mul_one])

end DimensionAndNormBounds

/-! ### 5. Cubic Power Sums and Newton Identities -/

section CubicPowerSum

/-- The $k$-th cubic power sum $p_k(\alpha, \beta, \gamma) := \alpha^k + \beta^k + \gamma^k$ in a
commutative semiring $R$. -/
def cubicPowerSum {R : Type*} [CommSemiring R] (k : ℕ) (α β γ : R) : R :=
  α ^ k + β ^ k + γ ^ k

/-- Unfolding formula for `AutomorphicForm.cubicPowerSum`. -/
lemma cubicPowerSum_def {R : Type*} [CommSemiring R] (k : ℕ) (α β γ : R) :
    cubicPowerSum k α β γ = α ^ k + β ^ k + γ ^ k := rfl

/-- Evaluation of `AutomorphicForm.cubicPowerSum` at $k = 0$: $p_0(\alpha, \beta, \gamma) = 3$. -/
@[simp, grind =]
theorem cubicPowerSum_zero {R : Type*} [CommSemiring R] (α β γ : R) :
    cubicPowerSum 0 α β γ = 3 := by
  simp only [cubicPowerSum_def, pow_zero]; norm_num

/-- Evaluation of `AutomorphicForm.cubicPowerSum` at $k = 1$:
$p_1(\alpha, \beta, \gamma) = s_{(1, 0, 0)}(\alpha, \beta, \gamma)$. -/
@[simp, grind =]
theorem cubicPowerSum_one {R : Type*} [CommSemiring R] (α β γ : R) :
    cubicPowerSum 1 α β γ = cubicSchurEval 0 1 α β γ := by
  simp [cubicPowerSum_def]

section PowerSumRingIdentities

variable {R : Type*} [CommRing R]

/-- Degree-$2$ Newton identity:
$p_2(\alpha, \beta, \gamma) = s_{(1, 0, 0)}(\alpha, \beta, \gamma)^2 -
2\,s_{(1, 1, 0)}(\alpha, \beta, \gamma)$. -/
theorem cubicPowerSum_two (α β γ : R) :
    cubicPowerSum 2 α β γ = cubicSchurEval 0 1 α β γ ^ 2 - 2 * cubicSchurEval 1 0 α β γ := by
  rw [cubicPowerSum_def, cubicSchurEval_zero_one, cubicSchurEval_one_zero]; ring

/-- Schur difference formula for $p_2$:
$p_2(\alpha, \beta, \gamma) = s_{(2, 0, 0)}(\alpha, \beta, \gamma) -
s_{(1, 1, 0)}(\alpha, \beta, \gamma)$. -/
theorem cubicPowerSum_two_eq_cubicSchurEval (α β γ : R) :
    cubicPowerSum 2 α β γ = cubicSchurEval 0 2 α β γ - cubicSchurEval 1 0 α β γ := by
  rw [cubicPowerSum_def, cubicSchurEval_zero_two, cubicSchurEval_one_zero]; ring

/-- Three-term Newton recurrence for cubic power sums:
$p_{k+3} = s_{(1, 0, 0)} p_{k+2} - s_{(1, 1, 0)} p_{k+1} + (\alpha\beta\gamma)\,p_k$. -/
theorem cubicPowerSum_add_three (k : ℕ) (α β γ : R) :
    cubicPowerSum (k + 3) α β γ =
      cubicSchurEval 0 1 α β γ * cubicPowerSum (k + 2) α β γ -
        cubicSchurEval 1 0 α β γ * cubicPowerSum (k + 1) α β γ +
        α * β * γ * cubicPowerSum k α β γ := by
  rw [cubicPowerSum_def, cubicPowerSum_def, cubicPowerSum_def, cubicPowerSum_def,
    cubicSchurEval_zero_one, cubicSchurEval_one_zero]; ring

end PowerSumRingIdentities

private lemma totalDegree_X_le_one {σ R : Type*} [CommSemiring R] (i : σ) :
    (MvPolynomial.X i : MvPolynomial σ R).totalDegree ≤ 1 := by
  by_cases h : Nontrivial R
  · exact (MvPolynomial.totalDegree_X i).le
  · rw [not_nontrivial_iff_subsingleton] at h
    rw [Subsingleton.elim (MvPolynomial.X i : MvPolynomial σ R) 0, MvPolynomial.totalDegree_zero]
    exact Nat.zero_le 1

section PowerSumPoly

/-- Explicit bivariate Newton polynomial $P_k(X_0, X_1) \in R[X_0, X_1]$ expressing the $k$-th
cubic power sum $p_k(\alpha, \beta, \gamma)$ in terms of $e_1 = s_{(1, 0, 0)}$ and
$e_2 = s_{(1, 1, 0)}$ on $\alpha\beta\gamma = 1$. -/
noncomputable def cubicPowerSumPoly (R : Type*) [CommRing R] : ℕ → MvPolynomial (Fin 2) R
  | 0 => 3
  | 1 => MvPolynomial.X 0
  | 2 => MvPolynomial.X 0 ^ 2 - 2 * MvPolynomial.X 1
  | k + 3 =>
    MvPolynomial.X 0 * cubicPowerSumPoly R (k + 2) -
      MvPolynomial.X 1 * cubicPowerSumPoly R (k + 1) +
      cubicPowerSumPoly R k

/-- Value of `AutomorphicForm.cubicPowerSumPoly` at $k = 0$. -/
@[simp, grind =]
lemma cubicPowerSumPoly_zero (R : Type*) [CommRing R] : cubicPowerSumPoly R 0 = 3 := rfl

/-- Value of `AutomorphicForm.cubicPowerSumPoly` at $k = 1$. -/
@[simp, grind =]
lemma cubicPowerSumPoly_one (R : Type*) [CommRing R] :
    cubicPowerSumPoly R 1 = MvPolynomial.X 0 := rfl

/-- Value of `AutomorphicForm.cubicPowerSumPoly` at $k = 2$. -/
@[simp, grind =]
lemma cubicPowerSumPoly_two (R : Type*) [CommRing R] :
    cubicPowerSumPoly R 2 = MvPolynomial.X 0 ^ 2 - 2 * MvPolynomial.X 1 := rfl

/-- Three-term recurrence for `AutomorphicForm.cubicPowerSumPoly`. -/
lemma cubicPowerSumPoly_add_three (R : Type*) [CommRing R] (k : ℕ) :
    cubicPowerSumPoly R (k + 3) =
      MvPolynomial.X 0 * cubicPowerSumPoly R (k + 2) -
        MvPolynomial.X 1 * cubicPowerSumPoly R (k + 1) +
        cubicPowerSumPoly R k := rfl

/-- Evaluation of `AutomorphicForm.cubicPowerSumPoly` recovers `AutomorphicForm.cubicPowerSum`
whenever $\alpha\beta\gamma = 1$. -/
theorem eval_cubicPowerSumPoly_of_mul_eq_one {R : Type*} [CommRing R] {α β γ : R}
    (h : α * β * γ = 1) (k : ℕ) :
    cubicPowerSum k α β γ =
      MvPolynomial.eval ![cubicSchurEval 0 1 α β γ, cubicSchurEval 1 0 α β γ]
        (cubicPowerSumPoly R k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp
    | 1 => simp
    | 2 => rw [cubicPowerSum_two, cubicPowerSumPoly_two]; simp
    | k + 3 =>
      rw [cubicPowerSum_add_three, h, one_mul, cubicPowerSumPoly_add_three,
        ih (k + 2) (by omega), ih (k + 1) (by omega), ih k (by omega)]
      simp

/-- Total degree bound for `AutomorphicForm.cubicPowerSumPoly`: $\deg_{\mathrm{tot}} P_k \le k$. -/
theorem totalDegree_cubicPowerSumPoly_le (R : Type*) [CommRing R] (k : ℕ) :
    (cubicPowerSumPoly R k).totalDegree ≤ k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => exact (MvPolynomial.totalDegree_C (R := R) (3 : R)).le
    | 1 => exact totalDegree_X_le_one 0
    | 2 =>
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · exact (MvPolynomial.totalDegree_pow _ _).trans
          (by have := totalDegree_X_le_one (R := R) (0 : Fin 2); omega)
      · exact (MvPolynomial.totalDegree_mul _ _).trans (by
          rw [show (2 : MvPolynomial (Fin 2) R) = MvPolynomial.C 2 by rfl,
            MvPolynomial.totalDegree_C]
          have := totalDegree_X_le_one (R := R) (1 : Fin 2); omega)
    | k + 3 =>
      refine (MvPolynomial.totalDegree_add _ _).trans
        (max_le ((MvPolynomial.totalDegree_sub _ _).trans (max_le
          ((MvPolynomial.totalDegree_mul _ _).trans
            ((Nat.add_le_add (totalDegree_X_le_one 0) (ih (k + 2) (by omega))).trans (by omega)))
          ((MvPolynomial.totalDegree_mul _ _).trans
            ((Nat.add_le_add (totalDegree_X_le_one 1) (ih (k + 1) (by omega))).trans (by omega)))))
          ((ih k (by omega)).trans (by omega)))

end PowerSumPoly

/-- Norm bound for `AutomorphicForm.cubicPowerSum`: if $\|\alpha\|, \|\beta\|, \|\gamma\| \le B$,
then $\|p_k(\alpha, \beta, \gamma)\| \le 3 B^k$. -/
theorem norm_cubicPowerSum_le {R : Type*} [SeminormedCommRing R] [NormOneClass R]
    {α β γ : R} {B : ℝ} (hα : ‖α‖ ≤ B) (hβ : ‖β‖ ≤ B) (hγ : ‖γ‖ ≤ B) (k : ℕ) :
    ‖cubicPowerSum k α β γ‖ ≤ 3 * B ^ k := by
  rw [cubicPowerSum_def]
  have h1 : ‖α ^ k‖ ≤ B ^ k := (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hα _)
  have h2 : ‖β ^ k‖ ≤ B ^ k := (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hβ _)
  have h3 : ‖γ ^ k‖ ≤ B ^ k := (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hγ _)
  linarith [norm_add_le (α ^ k + β ^ k) (γ ^ k), norm_add_le (α ^ k) (β ^ k)]

end CubicPowerSum

/-! ### 6. Concrete Nontrivial Witnesses -/

section Witnesses

/-- Positive Weyl-dimension witness over $\mathbb{Z}$: $s_{(2, 1, 0)}(1, 1, 1) = 8$. -/
theorem cubicSchurEval_one_one_ones_int : cubicSchurEval 1 1 (1 : ℤ) 1 1 = 8 := by
  rw [cubicSchurEval_one_one]; norm_num

/-- Separation witness showing that $s_{(1, 1, 0)}$ and $s_{(1, 0, 0)}$ are distinct polynomials
over $\mathbb{Z}$: at $(2, 1, 0)$ they take values $2$ and $3$. -/
theorem cubicSchurEval_one_zero_ne_zero_one_int :
    cubicSchurEval 1 0 (2 : ℤ) 1 0 ≠ cubicSchurEval 0 1 (2 : ℤ) 1 0 := by
  rw [cubicSchurEval_one_zero, cubicSchurEval_zero_one]; norm_num

/-- Ramified specialization witness over $\mathbb{Z}$: $s_{(2, 1, 0)}(2, 3, 0) = 30$. -/
theorem cubicSchurEval_one_one_zero_right_int : cubicSchurEval 1 1 (2 : ℤ) 3 0 = 30 := by
  rw [cubicSchurEval_zero_right, completeSatakePoly_one]; norm_num

end Witnesses

end AutomorphicForm
