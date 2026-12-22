module

public import PaperLib.Algebra.Loop.Subquasigroup
public import Mathlib.Data.ENat.Basic

import Mathlib.Algebra.Group.Conj
import Mathlib.SetTheory.Cardinal.Basic

/-!
# Kepka's Isotopy Theorem for Countable Quasigroups

Every countable quasigroup `(Q, *)` of order at least $3$ is isotopic to a quasigroup having no
nonempty proper subquasigroups (Kepka 1978), together with the $3$-element simple witness
`Quasigroup.KepkaFin3` (`x * y = -(x + y) + 1` on `Fin 3`).

## Main declarations

- `Quasigroup.exists_isotope_no_proper_subquasigroup_of_countable`: every countable quasigroup
  `Q` with `3 ≤ ENat.card Q` admits permutations `π₁, π₂, π` such that `Isotope Q π₁ π₂ π` has
  no nonempty proper subquasigroup.
- `Quasigroup.exists_isotopic_no_proper_subquasigroup_of_countable`: unbundled `Quasigroup Q`
  formulation of Kepka's isotopy theorem with an explicit `Isotopism`.
- `Quasigroup.KepkaFin3`, `Quasigroup.KepkaFin3.eq_top_of_nonempty`,
  `Quasigroup.KepkaFin3.isSimple`: $3$-element simple quasigroup devoid of nonempty proper
  subquasigroups.

## References

* V. A. Artamonov, Sucheta Chakrabarti, Sharwan K. Tiwari, V. T. Markov, *Algebraic Properties
  of Subquasigroups and Construction of Cryptographically Suitable Finite Quasigroups*,
  arXiv:2112.05516 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Quasigroup

section Kepka

private lemma finThree_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

private lemma latinSquare_finThree_eq_add (L : LatinSquare (Fin 3)) (hred : L.IsReducedAt 0) :
    ∀ x y : Fin 3, L x y = x + y := by
  have h11_ne1 : L 1 1 ≠ 1 := fun h ↦
    absurd (L.row_injective 1 (h.trans (hred.2 1).symm)) (by decide)
  have h11_ne0 : L 1 1 ≠ 0 := by
    intro h
    have h12_ne1 : L 1 2 ≠ 1 := fun h' ↦
      absurd (L.row_injective 1 (h'.trans (hred.2 1).symm)) (by decide)
    have h12_ne0 : L 1 2 ≠ 0 := fun h' ↦
      absurd (L.row_injective 1 (h'.trans h.symm)) (by decide)
    have h12_eq2 : L 1 2 = 2 := by
      rcases finThree_cases (L 1 2) with h0 | h1 | h2
      · exact (h12_ne0 h0).elim
      · exact (h12_ne1 h1).elim
      · exact h2
    exact absurd (L.col_injective 2 (h12_eq2.trans (hred.1 2).symm)) (by decide)
  have h11 : L 1 1 = 2 := by
    rcases finThree_cases (L 1 1) with h0 | h1 | h2
    · exact (h11_ne0 h0).elim
    · exact (h11_ne1 h1).elim
    · exact h2
  have h12 : L 1 2 = 0 := by
    have hne1 : L 1 2 ≠ 1 := fun h ↦
      absurd (L.row_injective 1 (h.trans (hred.2 1).symm)) (by decide)
    have hne2 : L 1 2 ≠ 2 := fun h ↦
      absurd (L.row_injective 1 (h.trans h11.symm)) (by decide)
    rcases finThree_cases (L 1 2) with h0 | h1 | h2
    · exact h0
    · exact (hne1 h1).elim
    · exact (hne2 h2).elim
  have h21 : L 2 1 = 0 := by
    have hne1 : L 2 1 ≠ 1 := fun h ↦
      absurd (L.col_injective 1 (h.trans (hred.1 1).symm)) (by decide)
    have hne2 : L 2 1 ≠ 2 := fun h ↦
      absurd (L.col_injective 1 (h.trans h11.symm)) (by decide)
    rcases finThree_cases (L 2 1) with h0 | h1 | h2
    · exact h0
    · exact (hne1 h1).elim
    · exact (hne2 h2).elim
  have h22 : L 2 2 = 1 := by
    have hne0 : L 2 2 ≠ 0 := fun h ↦
      absurd (L.row_injective 2 (h.trans h21.symm)) (by decide)
    have hne2 : L 2 2 ≠ 2 := fun h ↦
      absurd (L.row_injective 2 (h.trans (hred.2 2).symm)) (by decide)
    rcases finThree_cases (L 2 2) with h0 | h1 | h2
    · exact (hne0 h0).elim
    · exact h1
    · exact (hne2 h2).elim
  intro x y
  fin_cases x <;> fin_cases y
  · exact hred.1 0
  · exact hred.1 1
  · exact hred.1 2
  · exact hred.2 1
  · exact h11
  · exact h12
  · exact hred.2 2
  · exact h21
  · exact h22

private lemma exists_perm_map_three {α : Type*} {u₁ u₂ u₃ v₁ v₂ v₃ : α}
    (hu₁₂ : u₁ ≠ u₂) (hu₁₃ : u₁ ≠ u₃) (hu₂₃ : u₂ ≠ u₃)
    (hv₁₂ : v₁ ≠ v₂) (hv₁₃ : v₁ ≠ v₃) (hv₂₃ : v₂ ≠ v₃) :
    ∃ ψ : Equiv.Perm α, ψ u₁ = v₁ ∧ ψ u₂ = v₂ ∧ ψ u₃ = v₃ := by
  classical
  let f₁ := Equiv.swap u₁ v₁
  have hf₁u₁ : f₁ u₁ = v₁ := Equiv.swap_apply_left u₁ v₁
  have hf₁u₂ : f₁ u₂ ≠ v₁ := fun h ↦ hu₁₂ (f₁.injective (hf₁u₁.trans h.symm))
  have hf₁u₃ : f₁ u₃ ≠ v₁ := fun h ↦ hu₁₃ (f₁.injective (hf₁u₁.trans h.symm))
  have hf₁_23 : f₁ u₂ ≠ f₁ u₃ := fun h ↦ hu₂₃ (f₁.injective h)
  let f₂ := Equiv.swap (f₁ u₂) v₂
  have hf₂v₁ : f₂ v₁ = v₁ := Equiv.swap_apply_of_ne_of_ne hf₁u₂.symm hv₁₂
  have hf₂u₂ : (f₂ * f₁) u₂ = v₂ := Equiv.swap_apply_left (f₁ u₂) v₂
  have hf₂u₁ : (f₂ * f₁) u₁ = v₁ := by change f₂ (f₁ u₁) = v₁; rw [hf₁u₁, hf₂v₁]
  have hf₂u₃_1 : (f₂ * f₁) u₃ ≠ v₁ := fun h ↦ hf₁u₃ (f₂.injective (h.trans hf₂v₁.symm))
  have hf₂u₃_2 : (f₂ * f₁) u₃ ≠ v₂ := fun h ↦
    hf₁_23 (f₂.injective (h.trans (Equiv.swap_apply_left (f₁ u₂) v₂).symm)).symm
  let f₃ := Equiv.swap ((f₂ * f₁) u₃) v₃
  refine ⟨f₃ * f₂ * f₁, ?_, ?_, ?_⟩
  · change f₃ ((f₂ * f₁) u₁) = v₁
    rw [hf₂u₁]
    exact Equiv.swap_apply_of_ne_of_ne hf₂u₃_1.symm hv₁₃
  · change f₃ ((f₂ * f₁) u₂) = v₂
    rw [hf₂u₂]
    exact Equiv.swap_apply_of_ne_of_ne hf₂u₃_2.symm hv₂₃
  · change f₃ ((f₂ * f₁) u₃) = v₃
    exact Equiv.swap_apply_left ((f₂ * f₁) u₃) v₃

private lemma kepka_of_reduced_four_le {α : Type*} (L : LatinSquare α)
    (hcard : 4 ≤ ENat.card α) {e₀ e₁ e₂ : α} (h01 : e₀ ≠ e₁) (h02 : e₀ ≠ e₂) (h12 : e₁ ≠ e₂)
    (hred : L.IsReducedAt e₀) (τ : Equiv.Perm α) (hτ0 : τ e₀ = e₁) (hτ1 : τ e₁ = e₂)
    (hτ_trans : ∀ x y : α, ∃ k : ℤ, (τ ^ k) x = y) :
    ∃ π₁ π₂ π : Equiv.Perm α,
      ∀ W : @Subquasigroup α (@ofLatinSquare α (L.isotopicMap π₁ π₂ π)),
        @Subquasigroup.Nonempty α (@ofLatinSquare α (L.isotopicMap π₁ π₂ π)) W →
          W = ⊤ := by
  classical
  obtain ⟨c, hc0, hc1, hc2⟩ : ∃ c : α, c ≠ e₀ ∧ c ≠ e₁ ∧ c ≠ L e₁ e₁ := by
    by_contra h
    push Not at h
    have hsub : (Set.univ : Set α) ⊆ {e₀, e₁, L e₁ e₁} := fun x _ ↦ by
      by_cases hx0 : x = e₀
      · exact Or.inl hx0
      · by_cases hx1 : x = e₁
        · exact Or.inr (Or.inl hx1)
        · exact Or.inr (Or.inr (h x hx0 hx1))
    have hle : ({e₀, e₁, L e₁ e₁} : Set α).encard ≤ 3 := by
      have h1 : ({e₁, L e₁ e₁} : Set α).encard ≤ (1 : ℕ∞) + 1 := by
        simpa [Set.encard_singleton] using Set.encard_insert_le ({L e₁ e₁} : Set α) e₁
      have h2 : ({e₀, e₁, L e₁ e₁} : Set α).encard ≤ ({e₁, L e₁ e₁} : Set α).encard + 1 :=
        Set.encard_insert_le _ _
      exact h2.trans (by rw [show (3 : ℕ∞) = (1 + 1) + 1 from rfl]; exact add_le_add_left h1 1)
    have h4 : (4 : ℕ∞) ≤ 3 :=
      hcard.trans ((Set.encard_univ α ▸ Set.encard_le_encard hsub).trans hle)
    exact absurd h4 (by decide)
  obtain ⟨ψ, hψ0, hψ1, hψ2⟩ :=
    exists_perm_map_three h01 h02 h12 hc1 hc0 h01.symm
  let σ : Equiv.Perm α := ψ * τ * ψ⁻¹
  have hσ1 : σ e₁ = e₀ := by
    have hin : ψ⁻¹ e₁ = e₁ := ψ.symm_apply_eq.mpr hψ1.symm
    change ψ (τ (ψ⁻¹ e₁)) = e₀
    rw [hin, hτ1, hψ2]
  have hσc : σ c = e₁ := by
    have hin : ψ⁻¹ c = e₀ := ψ.symm_apply_eq.mpr hψ0.symm
    change ψ (τ (ψ⁻¹ c)) = e₁
    rw [hin, hτ0, hψ1]
  have hσ_ne : σ (L e₁ e₁) ≠ e₁ := fun h ↦ hc2.symm (σ.injective (h.trans hσc.symm))
  have hσ_trans : ∀ x y : α, ∃ k : ℤ, (σ ^ k) x = y := by
    intro x y
    obtain ⟨k, hk⟩ := hτ_trans (ψ⁻¹ x) (ψ⁻¹ y)
    refine ⟨k, ?_⟩
    have hpow : σ ^ k = ψ * τ ^ k * ψ⁻¹ := conj_zpow
    rw [hpow]
    change ψ ((τ ^ k) (ψ⁻¹ x)) = y
    rw [hk]
    exact ψ.apply_symm_apply y
  let divA : Equiv.Perm α :=
    { toFun := fun x ↦ L.ldiv x e₁
      invFun := fun y ↦ L.rdiv e₁ y
      left_inv := fun x ↦ L.rdiv_eq_iff.mpr (L.apply_ldiv x e₁)
      right_inv := fun y ↦ L.ldiv_eq_iff.mpr (L.apply_rdiv e₁ y) }
  let π₂Inv : Equiv.Perm α := divA.trans (Equiv.swap e₀ e₁)
  let π₂ : Equiv.Perm α := π₂Inv.symm
  have hπ₂_0 : π₂.symm e₀ = e₀ := by
    change Equiv.swap e₀ e₁ (L.ldiv e₀ e₁) = e₀
    rw [L.ldiv_eq_iff.mpr (hred.1 e₁), Equiv.swap_apply_right]
  have hπ₂_1 : π₂.symm e₁ = e₁ := by
    change Equiv.swap e₀ e₁ (L.ldiv e₁ e₁) = e₁
    rw [L.ldiv_eq_iff.mpr (hred.2 e₁), Equiv.swap_apply_left]
  have hπ₂_ne : ∀ x : α, x ≠ e₀ → x ≠ e₁ → π₂.symm x = L.ldiv x e₁ := by
    intro x hx0 hx1
    change Equiv.swap e₀ e₁ (L.ldiv x e₁) = L.ldiv x e₁
    have hd0 : L.ldiv x e₁ ≠ e₀ := fun h ↦
      hx1 (by have h' := L.ldiv_eq_iff.mp h; rw [hred.2 x] at h'; exact h')
    have hd1 : L.ldiv x e₁ ≠ e₁ := fun h ↦
      hx0 (L.col_injective e₁ ((L.ldiv_eq_iff.mp h).trans (hred.1 e₁).symm))
    exact Equiv.swap_apply_of_ne_of_ne hd0 hd1
  let Q' : Quasigroup α := ofLatinSquare (L.isotopicMap 1 π₂ σ)
  refine ⟨1, π₂, σ, fun W hW ↦ ?_⟩
  have he₀ : e₀ ∈ W := by
    obtain ⟨x, hx⟩ := hW
    by_cases hx0 : x = e₀
    · exact hx0 ▸ hx
    · by_cases hx1 : x = e₁
      · let y : α := @HMul.hMul α α α (@instHMul α Q'.toMul) e₁ e₁
        have hyW : y ∈ W := @Subquasigroup.mul_mem α Q' W e₁ e₁ (hx1 ▸ hx) (hx1 ▸ hx)
        have hy_eq : y = σ (L e₁ e₁) := by
          change σ (L e₁ (π₂.symm e₁)) = σ (L e₁ e₁)
          rw [hπ₂_1]
        have hy_ne1 : y ≠ e₁ := hy_eq ▸ hσ_ne
        by_cases hy0 : y = e₀
        · exact hy0 ▸ hyW
        · have hyy : @HMul.hMul α α α (@instHMul α Q'.toMul) y y = e₀ := by
            change σ (L y (π₂.symm y)) = e₀
            rw [hπ₂_ne y hy0 hy_ne1, L.apply_ldiv, hσ1]
          exact hyy ▸ @Subquasigroup.mul_mem α Q' W y y hyW hyW
      · have hxx : @HMul.hMul α α α (@instHMul α Q'.toMul) x x = e₀ := by
          change σ (L x (π₂.symm x)) = e₀
          rw [hπ₂_ne x hx0 hx1, L.apply_ldiv, hσ1]
        exact hxx ▸ @Subquasigroup.mul_mem α Q' W x x hx hx
  have hσ_mem : ∀ x ∈ W, σ x ∈ W := by
    intro x hx
    have hmul : @HMul.hMul α α α (@instHMul α Q'.toMul) x e₀ = σ x := by
      change σ (L x (π₂.symm e₀)) = σ x
      rw [hπ₂_0, hred.2 x]
    exact hmul ▸ @Subquasigroup.mul_mem α Q' W x e₀ hx he₀
  have hσ_inv_mem : ∀ x ∈ W, σ⁻¹ x ∈ W := by
    intro x hx
    have hrdiv : @Quasigroup.rdiv α Q' x e₀ = σ⁻¹ x := by
      apply (@Quasigroup.rdiv_eq_iff α Q' x e₀ (σ⁻¹ x)).mpr
      change σ (L (σ⁻¹ x) (π₂.symm e₀)) = x
      rw [hπ₂_0, hred.2 (σ⁻¹ x)]
      exact σ.apply_symm_apply x
    exact hrdiv ▸ @Subquasigroup.rdiv_mem α Q' W x e₀ hx he₀
  have hpow_mem : ∀ k : ℤ, (σ ^ k) e₀ ∈ W := by
    intro k
    induction k using Int.induction_on with
    | zero => simpa using he₀
    | succ k ih =>
      rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
      exact hσ_mem _ ih
    | pred k ih =>
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
      exact hσ_inv_mem _ ih
  refine @Subquasigroup.ext α Q' W ⊤ fun y ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  obtain ⟨k, rfl⟩ := hσ_trans e₀ y
  exact hpow_mem k

private theorem kepka_of_equiv {Q α : Type*} [Quasigroup Q] (e : Q ≃ α) (q₀ : Q)
    (hα : ∀ (L : LatinSquare α), L.IsReducedAt (e q₀) →
      ∃ τ₁ τ₂ τ : Equiv.Perm α,
        ∀ W : @Subquasigroup α (@ofLatinSquare α (L.isotopicMap τ₁ τ₂ τ)),
          @Subquasigroup.Nonempty α (@ofLatinSquare α (L.isotopicMap τ₁ τ₂ τ)) W →
            W = ⊤) :
    ∃ π₁ π₂ π : Equiv.Perm Q,
      ∀ W : Subquasigroup (Isotope Q π₁ π₂ π), W.Nonempty → W = ⊤ := by
  let L₀ : LatinSquare Q := (toLatinSquare Q).reduceAt q₀
  have hL₀ : L₀.IsReducedAt q₀ := (toLatinSquare Q).isReducedAt_reduceAt q₀
  let Lα : LatinSquare α :=
    { toFun := fun x y ↦ e (L₀ (e.symm x) (e.symm y))
      row_bijective := fun x ↦
        e.bijective.comp ((L₀.row_bijective (e.symm x)).comp e.symm.bijective)
      col_bijective := fun y ↦
        e.bijective.comp ((L₀.col_bijective (e.symm y)).comp e.symm.bijective) }
  have hLα : Lα.IsReducedAt (e q₀) :=
    ⟨fun y ↦ by simp [Lα, hL₀.1], fun x ↦ by simp [Lα, hL₀.2]⟩
  obtain ⟨τ₁, τ₂, τ, hWα⟩ := hα Lα hLα
  let ρ₁ : Equiv.Perm Q := ((toLatinSquare Q).colEquiv q₀).trans
    ((toLatinSquare Q).rowEquiv q₀).symm
  let ρ₂ : Equiv.Perm Q := Equiv.refl Q
  let ρ : Equiv.Perm Q := ((toLatinSquare Q).rowEquiv q₀).symm
  let σ₁ : Equiv.Perm Q := (e.trans τ₁).trans e.symm
  let σ₂ : Equiv.Perm Q := (e.trans τ₂).trans e.symm
  let σ : Equiv.Perm Q := (e.trans τ).trans e.symm
  let π₁ : Equiv.Perm Q := ρ₁.trans σ₁
  let π₂ : Equiv.Perm Q := ρ₂.trans σ₂
  let π : Equiv.Perm Q := ρ.trans σ
  refine ⟨π₁, π₂, π, fun W hW ↦ ?_⟩
  let Qα : Quasigroup α := @ofLatinSquare α (Lα.isotopicMap τ₁ τ₂ τ)
  let φ : Isotope Q π₁ π₂ π → α := fun x ↦ e x.val
  have hφ_bij : Function.Bijective φ := e.bijective.comp (Isotope.equiv Q π₁ π₂ π).bijective
  have hφ_mul : ∀ x y : Isotope Q π₁ π₂ π,
      φ (x * y) = @HMul.hMul α α α (@instHMul α Qα.toMul) (φ x) (φ y) := by
    intro x y
    change e (π (π₁.symm x.val * π₂.symm y.val)) = τ (Lα (τ₁.symm (e x.val)) (τ₂.symm (e y.val)))
    have hL₀_eq : L₀ (σ₁.symm x.val) (σ₂.symm y.val) =
        ρ (ρ₁.symm (σ₁.symm x.val) * ρ₂.symm (σ₂.symm y.val)) := rfl
    have h1 : e.symm (τ₁.symm (e x.val)) = σ₁.symm x.val := rfl
    have h2 : e.symm (τ₂.symm (e y.val)) = σ₂.symm y.val := rfl
    have h3 : ∀ u : Q, e (σ (ρ u)) = τ (e (ρ u)) := fun u ↦ by
      change e (e.symm (τ (e (ρ u)))) = τ (e (ρ u))
      rw [Equiv.apply_symm_apply]
    simp only [Lα, h1, h2]
    rw [hL₀_eq]
    exact h3 (ρ₁.symm (σ₁.symm x.val) * ρ₂.symm (σ₂.symm y.val))
  let Wα_set : Set α := φ '' (W : Set (Isotope Q π₁ π₂ π))
  have hφ_ldiv : ∀ x y : Isotope Q π₁ π₂ π,
      φ (ldiv x y) = @Quasigroup.ldiv α Qα (φ x) (φ y) := by
    intro x y
    apply @Quasigroup.mul_left_cancel α Qα (φ x)
    rw [← hφ_mul, mul_ldiv_cancel, @Quasigroup.mul_ldiv_cancel α Qα]
  have hφ_rdiv : ∀ x y : Isotope Q π₁ π₂ π,
      φ (rdiv x y) = @Quasigroup.rdiv α Qα (φ x) (φ y) := by
    intro x y
    apply @Quasigroup.mul_right_cancel α Qα (φ y)
    rw [← hφ_mul, rdiv_mul_cancel, @Quasigroup.rdiv_mul_cancel α Qα]
  have hWα_sub : @IsSubquasigroup₀ α Qα Wα_set := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      exact ⟨x * y, W.mul_mem hx hy, hφ_mul x y⟩
    · rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      exact ⟨ldiv x y, W.ldiv_mem hx hy, hφ_ldiv x y⟩
    · rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      exact ⟨rdiv x y, W.rdiv_mem hx hy, hφ_rdiv x y⟩
  let Wα : @Subquasigroup α Qα := @Subquasigroup.ofIsSubquasigroup₀ α Qα Wα_set hWα_sub
  have hWα_ne : @Subquasigroup.Nonempty α Qα Wα := hW.image φ
  have hWα_top : Wα = ⊤ := hWα Wα hWα_ne
  refine Subquasigroup.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  have hx_mem : φ x ∈ Wα := by rw [hWα_top]; trivial
  obtain ⟨w, hw, hweq⟩ := hx_mem
  exact (hφ_bij.1 hweq) ▸ hw

private lemma fin_addRight_pow {n : ℕ} [NeZero n] (m : ℕ) (x : Fin n) :
    ((Equiv.addRight (1 : Fin n)) ^ m) x = x + Fin.ofNat n m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    simp only [Equiv.coe_addRight, add_assoc]
    congr 1
    ext
    simp [Fin.val_add, Nat.add_mod]

private lemma int_addRight_zpow (k : ℤ) (x : ℤ) :
    ((Equiv.addRight (1 : ℤ)) ^ k) x = x + k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih]
    simp only [Equiv.coe_addRight]
    omega
  | pred k ih =>
    rw [sub_eq_add_neg, add_comm (-(k : ℤ)) (-1), zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih]
    rw [Equiv.Perm.inv_def, Equiv.addRight_symm, Equiv.coe_addRight]
    change (x + -(k : ℤ)) + -1 = x + (-1 + -(k : ℤ))
    omega

/-- Kepka (1978): every countable quasigroup `Q` with at least `3` elements has an isotope
`Isotope Q π₁ π₂ π` admitting no nonempty proper subquasigroups. -/
theorem exists_isotope_no_proper_subquasigroup_of_countable {Q : Type*} [Quasigroup Q]
    [Countable Q] (hQ : 3 ≤ ENat.card Q) :
    ∃ π₁ π₂ π : Equiv.Perm Q,
      ∀ W : Subquasigroup (Isotope Q π₁ π₂ π), W.Nonempty → W = ⊤ := by
  classical
  have hnonempty : Nonempty Q :=
    (ENat.one_le_card_iff_nonempty Q).mp ((by decide : (1 : ℕ∞) ≤ 3).trans hQ)
  by_cases hfin : Finite Q
  · have hft : Nonempty (Fintype Q) := (finite_iff_nonempty_fintype Q).mp hfin
    obtain ⟨ft⟩ := hft
    have hn3 : 3 ≤ Fintype.card Q := by
      have hcard : (3 : ℕ∞) ≤ (Fintype.card Q : ℕ∞) := by
        simpa only [ENat.card_eq_coe_fintype_card] using hQ
      exact Nat.cast_le.mp hcard
    have hne0_card : NeZero (Fintype.card Q) := ⟨by omega⟩
    let e0 : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
    let q₀ : Q := e0.symm 0
    let e : Q ≃ Fin (Fintype.card Q) := e0.trans (Equiv.swap (e0 q₀) 0)
    have heq0 : e q₀ = 0 := by simp [e, q₀]
    by_cases hn_eq3 : Fintype.card Q = 3
    · let e3 : Q ≃ Fin 3 := e.trans (Fin.castOrderIso hn_eq3).toEquiv
      have he3 : e3 q₀ = 0 := by simp [e3, heq0]
      refine kepka_of_equiv e3 q₀ fun L hL ↦ ?_
      rw [he3] at hL
      let τ₁ := Equiv.neg (Fin 3)
      let τ₂ := Equiv.neg (Fin 3)
      let τ := Equiv.addRight (1 : Fin 3)
      refine ⟨τ₁, τ₂, τ, fun W hW ↦ ?_⟩
      let Q' : Quasigroup (Fin 3) := @ofLatinSquare (Fin 3) (L.isotopicMap τ₁ τ₂ τ)
      have hmul_eq : ∀ x y : Fin 3,
          @HMul.hMul (Fin 3) (Fin 3) (Fin 3) (@instHMul (Fin 3) Q'.toMul) x y = -(x + y) + 1 := by
        intro x y
        change L (-x) (-y) + 1 = -(x + y) + 1
        rw [latinSquare_finThree_eq_add L hL, neg_add]
      obtain ⟨x, hx⟩ := hW
      have hxx : @HMul.hMul (Fin 3) (Fin 3) (Fin 3) (@instHMul (Fin 3) Q'.toMul) x x ∈ W :=
        @Subquasigroup.mul_mem (Fin 3) Q' W x x hx hx
      have hxxxx : @HMul.hMul (Fin 3) (Fin 3) (Fin 3) (@instHMul (Fin 3) Q'.toMul)
          (@HMul.hMul (Fin 3) (Fin 3) (Fin 3) (@instHMul (Fin 3) Q'.toMul) x x)
          (@HMul.hMul (Fin 3) (Fin 3) (Fin 3) (@instHMul (Fin 3) Q'.toMul) x x) ∈ W :=
        @Subquasigroup.mul_mem (Fin 3) Q' W _ _ hxx hxx
      refine @Subquasigroup.ext (Fin 3) Q' W ⊤ fun y ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      rw [hmul_eq] at hxx
      rw [hmul_eq, hmul_eq] at hxxxx
      have hcov : y = x ∨ y = -(x + x) + 1 ∨ y = -(-(x + x) + 1 + (-(x + x) + 1)) + 1 := by
        fin_cases x <;> fin_cases y <;> decide
      rcases hcov with rfl | rfl | rfl
      · exact hx
      · exact hxx
      · exact hxxxx
    · have hn4 : 4 ≤ Fintype.card Q := by omega
      have hcard_fin : 4 ≤ ENat.card (Fin (Fintype.card Q)) := by
        rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
        exact Nat.cast_le.mpr hn4
      have h01 : (0 : Fin (Fintype.card Q)) ≠ 1 := by
        intro h
        have hv := congrArg Fin.val h
        simp [Nat.mod_eq_of_lt (by omega : 1 < Fintype.card Q)] at hv
      have h02 : (0 : Fin (Fintype.card Q)) ≠ 2 := by
        intro h
        have hv := congrArg Fin.val h
        simp [Nat.mod_eq_of_lt (by omega : 2 < Fintype.card Q)] at hv
      have h12 : (1 : Fin (Fintype.card Q)) ≠ 2 := by
        intro h
        have hv := congrArg Fin.val h
        simp [Nat.mod_eq_of_lt (by omega : 1 < Fintype.card Q),
          Nat.mod_eq_of_lt (by omega : 2 < Fintype.card Q)] at hv
      let τ : Equiv.Perm (Fin (Fintype.card Q)) := Equiv.addRight (1 : Fin (Fintype.card Q))
      have hτ0 : τ 0 = 1 := by simp [τ]
      have hτ1 : τ 1 = 2 := by
        change (1 : Fin (Fintype.card Q)) + 1 = 2
        ext
        simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < Fintype.card Q),
          Nat.mod_eq_of_lt (by omega : 2 < Fintype.card Q)]
      have hτ_trans : ∀ x y : Fin (Fintype.card Q), ∃ k : ℤ, (τ ^ k) x = y := by
        intro x y
        refine ⟨((y - x).val : ℕ), ?_⟩
        rw [zpow_natCast, fin_addRight_pow]
        have hof : Fin.ofNat (Fintype.card Q) (y - x).val = y - x :=
          Fin.ext (Nat.mod_eq_of_lt (y - x).isLt)
        rw [hof, add_sub_cancel]
      refine kepka_of_equiv e q₀ fun L hL ↦ ?_
      rw [heq0] at hL
      exact kepka_of_reduced_four_le L hcard_fin h01 h02 h12 hL τ hτ0 hτ1 hτ_trans
  · have hinf : Infinite Q := not_finite_iff_infinite.mp hfin
    have hcard_eq : Cardinal.mk Q = Cardinal.aleph0 :=
      le_antisymm Cardinal.mk_le_aleph0 (Cardinal.aleph0_le_mk Q)
    have hlift : Cardinal.lift.{_, 0} (Cardinal.mk ℕ) = Cardinal.lift.{0, _} (Cardinal.mk Q) := by
      rw [Cardinal.mk_nat, Cardinal.lift_aleph0, hcard_eq, Cardinal.lift_aleph0]
    obtain ⟨eNat⟩ := Cardinal.lift_mk_eq'.mp hlift
    let e0 : Q ≃ ℤ := eNat.symm.trans Equiv.intEquivNat.symm
    obtain ⟨q₀⟩ := hnonempty
    let e : Q ≃ ℤ := e0.trans (Equiv.swap (e0 q₀) 0)
    have heq0 : e q₀ = 0 := by simp [e]
    have hcard_int : 4 ≤ ENat.card ℤ := by
      rw [ENat.card_eq_top_of_infinite]
      exact le_top
    let τ : Equiv.Perm ℤ := Equiv.addRight (1 : ℤ)
    have hτ_trans : ∀ x y : ℤ, ∃ k : ℤ, (τ ^ k) x = y := fun x y ↦
      ⟨y - x, by rw [int_addRight_zpow]; omega⟩
    refine kepka_of_equiv e q₀ fun L hL ↦ ?_
    rw [heq0] at hL
    exact kepka_of_reduced_four_le L hcard_int (by decide) (by decide) (by decide) hL τ
      rfl rfl hτ_trans

private theorem exists_isotopic_of_isotope {Q : Type*} (inst₀ : Quasigroup Q)
    (π₁ π₂ π : Equiv.Perm Q)
    (hW : ∀ W : @Subquasigroup (@Isotope Q inst₀ π₁ π₂ π)
        (@Isotope.instQuasigroup Q inst₀ π₁ π₂ π),
      @Subquasigroup.Nonempty (@Isotope Q inst₀ π₁ π₂ π)
        (@Isotope.instQuasigroup Q inst₀ π₁ π₂ π) W → W = ⊤) :
    ∃ inst : Quasigroup Q,
      Nonempty (@Isotopism Q Q inst₀ inst) ∧
      ∀ W : @Subquasigroup Q inst,
        @Subquasigroup.Nonempty Q inst W → W = ⊤ := by
  let inst : Quasigroup Q := @isotopicMap Q inst₀ π₁ π₂ π
  refine ⟨inst, ⟨@Isotopism.mk Q Q inst₀ inst π₁ π₂ π fun x y ↦ ?_⟩, fun W hWne ↦ ?_⟩
  · have hmul : @HMul.hMul Q Q Q (@instHMul Q inst.toMul) (π₁ x) (π₂ y) =
        π (@HMul.hMul Q Q Q (@instHMul Q inst₀.toMul) (π₁.symm (π₁ x)) (π₂.symm (π₂ y))) := rfl
    rw [hmul, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  · let W' : @Subquasigroup (@Isotope Q inst₀ π₁ π₂ π)
        (@Isotope.instQuasigroup Q inst₀ π₁ π₂ π) :=
      { carrier := {x : @Isotope Q inst₀ π₁ π₂ π | (@Isotope.val Q inst₀ π₁ π₂ π x) ∈
          (@Subquasigroup.carrier Q inst W)}
        mul_mem' := fun {x y} hx hy ↦ W.mul_mem' hx hy
        ldiv_mem' := fun {x z} hx hz ↦ W.ldiv_mem' hx hz
        rdiv_mem' := fun {z y} hz hy ↦ W.rdiv_mem' hz hy }
    have hW'ne : @Subquasigroup.Nonempty (@Isotope Q inst₀ π₁ π₂ π)
        (@Isotope.instQuasigroup Q inst₀ π₁ π₂ π) W' := by
      rcases hWne with ⟨x, hx⟩
      exact ⟨@Isotope.mk Q inst₀ π₁ π₂ π x, hx⟩
    have hW'top := hW W' hW'ne
    have hcar : (@Subquasigroup.carrier (@Isotope Q inst₀ π₁ π₂ π)
        (@Isotope.instQuasigroup Q inst₀ π₁ π₂ π) W') = Set.univ :=
      congrArg (@Subquasigroup.carrier (@Isotope Q inst₀ π₁ π₂ π)
        (@Isotope.instQuasigroup Q inst₀ π₁ π₂ π)) hW'top
    have hW_car : (@Subquasigroup.carrier Q inst W) = Set.univ := by
      ext x
      refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      have hx' : @Isotope.mk Q inst₀ π₁ π₂ π x ∈
          (@Subquasigroup.carrier (@Isotope Q inst₀ π₁ π₂ π)
            (@Isotope.instQuasigroup Q inst₀ π₁ π₂ π) W') := by rw [hcar]; trivial
      exact hx'
    cases W
    congr 1

/-- Kepka (1978), unbundled carrier formulation: every countable quasigroup `(Q, *)` with at
least `3` elements is isotopic to a quasigroup structure on `Q` having no nonempty proper
subquasigroups. -/
theorem exists_isotopic_no_proper_subquasigroup_of_countable {Q : Type*} [inst₀ : Quasigroup Q]
    [Countable Q] (hQ : 3 ≤ ENat.card Q) :
    ∃ inst : Quasigroup Q,
      Nonempty (@Isotopism Q Q inst₀ inst) ∧
      ∀ W : @Subquasigroup Q inst,
        @Subquasigroup.Nonempty Q inst W → W = ⊤ := by
  obtain ⟨π₁, π₂, π, hW⟩ := exists_isotope_no_proper_subquasigroup_of_countable (Q := Q) hQ
  exact exists_isotopic_of_isotope inst₀ π₁ π₂ π hW

end Kepka

/-! ### Order-3 Kepka Witness -/

/-- A `3`-element quasigroup `(Fin 3, x * y = -(x + y) + 1)` witnessing Kepka's theorem in order
`3`: it is both simple and devoid of nonempty proper subquasigroups. -/
@[ext]
structure KepkaFin3 where
  /-- Underlying element of `Fin 3`. -/
  val : Fin 3
  deriving DecidableEq

namespace KepkaFin3

instance : Fintype KepkaFin3 :=
  Fintype.ofEquiv (Fin 3) ⟨KepkaFin3.mk, KepkaFin3.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance : Nontrivial KepkaFin3 := ⟨⟨⟨0⟩, ⟨1⟩, by decide⟩⟩

instance : Quasigroup KepkaFin3 where
  mul x y := ⟨-(x.val + y.val) + 1⟩
  ldiv x z := ⟨-x.val - z.val + 1⟩
  rdiv z y := ⟨-z.val - y.val + 1⟩
  mul_ldiv_cancel x z := KepkaFin3.ext (by fin_cases x <;> fin_cases z <;> decide)
  ldiv_mul_cancel x y := KepkaFin3.ext (by fin_cases x <;> fin_cases y <;> decide)
  rdiv_mul_cancel z y := KepkaFin3.ext (by fin_cases z <;> fin_cases y <;> decide)
  mul_rdiv_cancel x y := KepkaFin3.ext (by fin_cases x <;> fin_cases y <;> decide)

/-- `KepkaFin3` has no nonempty proper subquasigroup. -/
theorem eq_top_of_nonempty (W : Subquasigroup KepkaFin3) (hW : W.Nonempty) : W = ⊤ := by
  obtain ⟨⟨x⟩, hx⟩ := hW
  have hxx : (⟨x⟩ : KepkaFin3) * ⟨x⟩ ∈ W := W.mul_mem hx hx
  have hxxxx : ((⟨x⟩ : KepkaFin3) * ⟨x⟩) * (⟨x⟩ * ⟨x⟩) ∈ W := W.mul_mem hxx hxx
  refine Subquasigroup.ext fun ⟨y⟩ ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  have hcov : (⟨y⟩ : KepkaFin3) = ⟨x⟩ ∨ (⟨y⟩ : KepkaFin3) = ⟨x⟩ * ⟨x⟩ ∨
      (⟨y⟩ : KepkaFin3) = (⟨x⟩ * ⟨x⟩) * (⟨x⟩ * ⟨x⟩) := by
    fin_cases x <;> fin_cases y <;> decide
  rcases hcov with hy | hy | hy
  · rw [hy]; exact hx
  · rw [hy]; exact hxx
  · rw [hy]; exact hxxxx

/-- `KepkaFin3` is a simple quasigroup of order `3`. -/
theorem isSimple : IsSimple KepkaFin3 := by
  refine ⟨inferInstance, fun c ↦ ?_⟩
  by_cases hbot : c = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨a, b, hab, hcab⟩ : ∃ a b : KepkaFin3, a ≠ b ∧ c a b := by
      by_contra h
      push Not at h
      apply hbot
      ext x y
      exact ⟨fun hxy ↦ by by_contra hne; exact h x y hne hxy, fun hxy ↦ hxy ▸ c.refl x⟩
    have hB : MulAction.IsBlock (mulGroup KepkaFin3) {x : KepkaFin3 | c a x} :=
      Congruence.isBlock_mulGroup c a
    have hcard : Nat.card KepkaFin3 = 3 := by
      rw [Nat.card_eq_fintype_card]
      exact (Fintype.card_congr ⟨KepkaFin3.val, KepkaFin3.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩).trans
        (Fintype.card_fin 3)
    have hdvd : ({x : KepkaFin3 | c a x} : Set KepkaFin3).ncard ∣ 3 := by
      simpa only [hcard] using hB.ncard_dvd_card ⟨a, c.refl a⟩
    have hge2 : 2 ≤ ({x : KepkaFin3 | c a x} : Set KepkaFin3).ncard := by
      have h2 : ({a, b} : Set KepkaFin3) ⊆ {x : KepkaFin3 | c a x} := by
        intro z hz
        rcases hz with rfl | rfl
        · exact c.refl z
        · exact hcab
      simpa only [Set.ncard_pair hab] using Set.ncard_le_ncard h2
    have hle3 : ({x : KepkaFin3 | c a x} : Set KepkaFin3).ncard ≤ 3 :=
      Nat.le_of_dvd (by decide) hdvd
    have hne2 : ({x : KepkaFin3 | c a x} : Set KepkaFin3).ncard ≠ 2 := fun h2 ↦ by
      rw [h2] at hdvd; exact absurd hdvd (by decide)
    have h3 : ({x : KepkaFin3 | c a x} : Set KepkaFin3).ncard = 3 := by omega
    have huniv : ({x : KepkaFin3 | c a x} : Set KepkaFin3) = Set.univ :=
      Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by rw [h3, Set.ncard_univ, hcard])
    ext x y
    simp only [Congruence.top_apply, iff_true]
    have hax : c a x := by rw [Set.ext_iff] at huniv; exact (huniv x).mpr trivial
    have hay : c a y := by rw [Set.ext_iff] at huniv; exact (huniv y).mpr trivial
    exact c.trans (c.symm hax) hay

end KepkaFin3

end Quasigroup
