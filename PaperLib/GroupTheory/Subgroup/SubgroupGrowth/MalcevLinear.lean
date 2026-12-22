module

public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.GroupTheory.Solvable
public import Mathlib.Analysis.Complex.Polynomial.Basic

import Mathlib.LinearAlgebra.Determinant
import Mathlib.Algebra.Polynomial.Roots

/-!
# Mal'cev's Theorem for Solvable Linear Groups over `ℂ`

This module establishes Mal'cev's linear theorem over `ℂ`
(`PaperLib.malcev_linear_solvable_exists_triangularizable`): every solvable subgroup `Γ` of
`GL(V)` for a finite-dimensional `ℂ`-vector space `V` contains a finite-index normal
triangularizable subgroup `Δ` (`PaperLib.IsTriangularizable`).

## References

- A. I. Mal'cev, *On certain classes of infinite solvable groups*, Mat. Sbornik N.S. **28 (70)**
  (1951), 567–588; English transl., Amer. Math. Soc. Transl. (2) **2** (1956), 1–21.
- D. Segal, *Polycyclic Groups*, Cambridge Tracts in Mathematics **82**, Cambridge University
  Press, 1983, Chapter 3.
-/

public section

open scoped commutatorElement

namespace PaperLib

/-! ### Section 3: Mal'cev's Linear Theorem over `ℂ` -/

section MalcevLinear

/-- A subgroup `Δ` of `GL(V)` (represented as `V ≃ₗ[ℂ] V`) is triangularizable if it preserves a
finite flag `0 = W 0 ≤ W 1 ≤ ⋯ ≤ W m = ⊤` and acts by scalars on every quotient `W (j+1) / W j`. -/
def IsTriangularizable {V : Type*} [AddCommGroup V] [Module ℂ V]
    (Δ : Subgroup (V ≃ₗ[ℂ] V)) : Prop :=
  ∃ (m : ℕ) (W : Fin (m + 1) → Submodule ℂ V),
    W 0 = ⊥ ∧ W (Fin.last m) = ⊤ ∧ (∀ j : Fin m, W j.castSucc ≤ W j.succ) ∧
    (∀ g ∈ Δ, ∀ j : Fin (m + 1), ∀ v ∈ W j, g v ∈ W j) ∧
    (∀ g ∈ Δ, ∀ j : Fin m, ∃ c : ℂ, ∀ v ∈ W j.succ, g v - c • v ∈ W j.castSucc)

/-- Unfolding characterization of `IsTriangularizable`. -/
theorem isTriangularizable_iff {V : Type*} [AddCommGroup V] [Module ℂ V]
    {Δ : Subgroup (V ≃ₗ[ℂ] V)} :
    IsTriangularizable Δ ↔
      ∃ (m : ℕ) (W : Fin (m + 1) → Submodule ℂ V),
        W 0 = ⊥ ∧ W (Fin.last m) = ⊤ ∧ (∀ j : Fin m, W j.castSucc ≤ W j.succ) ∧
        (∀ g ∈ Δ, ∀ j : Fin (m + 1), ∀ v ∈ W j, g v ∈ W j) ∧
        (∀ g ∈ Δ, ∀ j : Fin m, ∃ c : ℂ, ∀ v ∈ W j.succ, g v - c • v ∈ W j.castSucc) :=
  Iff.rfl

private theorem isTriangularizable_mono {V : Type*} [AddCommGroup V] [Module ℂ V]
    {Δ₁ Δ₂ : Subgroup (V ≃ₗ[ℂ] V)} (hle : Δ₁ ≤ Δ₂) (h₂ : IsTriangularizable Δ₂) :
    IsTriangularizable Δ₁ := by
  obtain ⟨m, W, h0, hm, hmono, hinv, hsc⟩ := h₂
  exact ⟨m, W, h0, hm, hmono, fun g hg ↦ hinv g (hle hg), fun g hg ↦ hsc g (hle hg)⟩

private theorem isTriangularizable_of_scalar {V : Type*} [AddCommGroup V] [Module ℂ V]
    (Δ : Subgroup (V ≃ₗ[ℂ] V)) (hsc : ∀ g ∈ Δ, ∃ c : ℂ, ∀ v : V, g v = c • v) :
    IsTriangularizable Δ := by
  refine ⟨1, fun j ↦ if j = 0 then ⊥ else ⊤, by simp, by simp, ?_, ?_, ?_⟩
  · intro j; fin_cases j; simp
  · intro g _ j v hv
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, Submodule.mem_bot] at hv ⊢
      rw [hv, map_zero]
    · simp
  · intro g hg j
    fin_cases j
    obtain ⟨c, hc⟩ := hsc g hg
    refine ⟨c, fun v _ ↦ ?_⟩
    simp [hc v]

private theorem isTriangularizable_of_subsingleton {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Subsingleton V] (Δ : Subgroup (V ≃ₗ[ℂ] V)) : IsTriangularizable Δ :=
  isTriangularizable_of_scalar Δ fun _ _ ↦ ⟨1, fun _ ↦ Subsingleton.elim _ _⟩

/-- If `U` is a `Δ`-invariant subspace and `Δ` is triangularizable on `U` and on `V ⧸ U`, then
`Δ` is triangularizable on `V`. -/
private theorem isTriangularizable_of_submodule_quotient {V : Type*} [AddCommGroup V] [Module ℂ V]
    (Δ : Subgroup (V ≃ₗ[ℂ] V)) (U : Submodule ℂ V)
    (_hUinv : ∀ g ∈ Δ, ∀ u ∈ U, g u ∈ U)
    (hU_tri : ∃ (m₁ : ℕ) (W₁ : Fin (m₁ + 1) → Submodule ℂ V),
      W₁ 0 = ⊥ ∧ W₁ (Fin.last m₁) = U ∧ (∀ j : Fin m₁, W₁ j.castSucc ≤ W₁ j.succ) ∧
      (∀ g ∈ Δ, ∀ j : Fin (m₁ + 1), ∀ v ∈ W₁ j, g v ∈ W₁ j) ∧
      (∀ g ∈ Δ, ∀ j : Fin m₁, ∃ c : ℂ, ∀ v ∈ W₁ j.succ, g v - c • v ∈ W₁ j.castSucc))
    (hQ_tri : ∃ (m₂ : ℕ) (W₂ : Fin (m₂ + 1) → Submodule ℂ V),
      W₂ 0 = U ∧ W₂ (Fin.last m₂) = ⊤ ∧ (∀ j : Fin m₂, W₂ j.castSucc ≤ W₂ j.succ) ∧
      (∀ g ∈ Δ, ∀ j : Fin (m₂ + 1), ∀ v ∈ W₂ j, g v ∈ W₂ j) ∧
      (∀ g ∈ Δ, ∀ j : Fin m₂, ∃ c : ℂ, ∀ v ∈ W₂ j.succ, g v - c • v ∈ W₂ j.castSucc)) :
    IsTriangularizable Δ := by
  obtain ⟨m₁, W₁, h10, h1top, h1mono, h1inv, h1sc⟩ := hU_tri
  obtain ⟨m₂, W₂, h20, h2top, h2mono, h2inv, h2sc⟩ := hQ_tri
  let W : Fin (m₁ + m₂ + 1) → Submodule ℂ V := fun j ↦
    if h : j.val ≤ m₁ then W₁ ⟨j.val, by omega⟩ else W₂ ⟨j.val - m₁, by omega⟩
  refine ⟨m₁ + m₂, W, ?_, ?_, ?_, ?_, ?_⟩
  · simp [W, h10]
  · simp only [W, Fin.val_last]
    split_ifs with h
    · have hm2 : m₂ = 0 := by omega
      subst hm2
      have htop1 : W₁ ⟨m₁ + 0, by omega⟩ = U := by
        convert h1top using 2; ext; simp
      have htop2 : U = ⊤ := h20.symm.trans (by simpa using h2top)
      exact htop1.trans htop2
    · convert h2top using 2; ext; simp
  · intro j
    simp only [W, Fin.val_castSucc, Fin.val_succ]
    by_cases h1 : j.val + 1 ≤ m₁
    · have h2 : j.val ≤ m₁ := by omega
      simp only [h1, h2, ↓reduceDIte]
      exact h1mono ⟨j.val, by omega⟩
    · by_cases h2 : j.val ≤ m₁
      · simp only [h1, h2, ↓reduceDIte]
        have hjeq : j.val = m₁ := by omega
        have h1' : W₁ ⟨j.val, by omega⟩ = W₂ 0 := by
          convert h1top.trans h20.symm using 2; ext; exact hjeq
        rw [h1']
        have h2' : W₂ ⟨j.val + 1 - m₁, by omega⟩ = W₂ (⟨0, by omega⟩ : Fin m₂).succ := by
          congr 1; ext; simp; omega
        rw [h2']
        exact h2mono ⟨0, by omega⟩
      · simp only [h1, h2, ↓reduceDIte]
        have h2' : W₂ ⟨j.val + 1 - m₁, by omega⟩ = W₂ (⟨j.val - m₁, by omega⟩ : Fin m₂).succ := by
          congr 1; ext; simp; omega
        rw [h2']
        exact h2mono ⟨j.val - m₁, by omega⟩
  · intro g hg j v hv
    simp only [W] at hv ⊢
    split_ifs at hv ⊢ with h
    · exact h1inv g hg ⟨j.val, by omega⟩ v hv
    · exact h2inv g hg ⟨j.val - m₁, by omega⟩ v hv
  · intro g hg j
    simp only [W, Fin.val_castSucc, Fin.val_succ]
    by_cases h1 : j.val + 1 ≤ m₁
    · have h2 : j.val ≤ m₁ := by omega
      simp only [h1, h2, ↓reduceDIte]
      exact h1sc g hg ⟨j.val, by omega⟩
    · by_cases h2 : j.val ≤ m₁
      · simp only [h1, h2, ↓reduceDIte]
        have hjeq : j.val = m₁ := by omega
        have h1' : W₁ ⟨j.val, by omega⟩ = W₂ 0 := by
          convert h1top.trans h20.symm using 2; ext; exact hjeq
        rw [h1']
        have h2' : W₂ ⟨j.val + 1 - m₁, by omega⟩ = W₂ (⟨0, by omega⟩ : Fin m₂).succ := by
          congr 1; ext; simp; omega
        rw [h2']
        exact h2sc g hg ⟨0, by omega⟩
      · simp only [h1, h2, ↓reduceDIte]
        have h2' : W₂ ⟨j.val + 1 - m₁, by omega⟩ = W₂ (⟨j.val - m₁, by omega⟩ : Fin m₂).succ := by
          congr 1; ext; simp; omega
        rw [h2']
        exact h2sc g hg ⟨j.val - m₁, by omega⟩

/-- Restrict a subgroup `Γ` preserving a subspace `U` to `U ≃ₗ[ℂ] U`. -/
private def restrictToSubmodule {V : Type*} [AddCommGroup V] [Module ℂ V]
    (Γ : Subgroup (V ≃ₗ[ℂ] V)) (U : Submodule ℂ V)
    (hU : ∀ g ∈ Γ, ∀ u ∈ U, g u ∈ U) : Γ →* (U ≃ₗ[ℂ] U) where
  toFun g :=
    { toFun := fun u ↦ ⟨g.val u.val, hU g.val g.property u.val u.property⟩
      invFun := fun u ↦ ⟨g.val⁻¹ u.val, hU g.val⁻¹ (Γ.inv_mem g.property) u.val u.property⟩
      left_inv := fun u ↦ by ext; exact g.val.symm_apply_apply u.val
      right_inv := fun u ↦ by ext; exact g.val.apply_symm_apply u.val
      map_add' := fun a b ↦ by ext; exact map_add g.val a.val b.val
      map_smul' := fun c a ↦ by ext; exact map_smul g.val c a.val }
  map_one' := by ext u; rfl
  map_mul' := fun a b ↦ by ext u; rfl

private def mapToQuotient {V : Type*} [AddCommGroup V] [Module ℂ V]
    (Γ : Subgroup (V ≃ₗ[ℂ] V)) (U : Submodule ℂ V)
    (hU : ∀ g ∈ Γ, ∀ u ∈ U, g u ∈ U) : Γ →* ((V ⧸ U) ≃ₗ[ℂ] (V ⧸ U)) where
  toFun g :=
    { toFun := Submodule.mapQ U U g.val.toLinearMap (fun u hu ↦ hU g.val g.property u hu)
      invFun :=
        Submodule.mapQ U U g.val⁻¹.toLinearMap (fun u hu ↦ hU g.val⁻¹ (Γ.inv_mem g.property) u hu)
      left_inv := fun q ↦ by
        obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective U q
        change Submodule.mkQ U (g.val⁻¹ (g.val v)) = Submodule.mkQ U v
        simp
      right_inv := fun q ↦ by
        obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective U q
        change Submodule.mkQ U (g.val (g.val⁻¹ v)) = Submodule.mkQ U v
        simp
      map_add' := fun a b ↦ map_add _ a b
      map_smul' := fun c a ↦ map_smul _ c a }
  map_one' := by
    ext q; obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective U q; rfl
  map_mul' := fun a b ↦ by
    ext q; obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective U q; rfl

/-- Schur's Lemma over `ℂ`: if `Γ ≤ GL(V)` is irreducible on a finite-dimensional nonzero
`ℂ`-vector space `V`, then any linear map commuting with all elements of `Γ` is a scalar. -/
private theorem exists_scalar_of_commute_irreducible {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] (Γ : Subgroup (V ≃ₗ[ℂ] V))
    (hirr : ∀ W : Submodule ℂ V, (∀ g ∈ Γ, ∀ v ∈ W, g v ∈ W) → W = ⊥ ∨ W = ⊤)
    (T : V →ₗ[ℂ] V) (hcomm : ∀ g ∈ Γ, ∀ v : V, g (T v) = T (g v)) :
    ∃ c : ℂ, ∀ v : V, T v = c • v := by
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T
  obtain ⟨v₀, hv₀⟩ := hc.exists_hasEigenvector
  let E : Submodule ℂ V := LinearMap.ker (T - c • LinearMap.id)
  have hE_inv : ∀ g ∈ Γ, ∀ v ∈ E, g v ∈ E := by
    intro g hg v hv
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero] at hv ⊢
    rw [← hcomm g hg v, hv, map_smul]
  have hE_ne : E ≠ ⊥ := by
    intro hbot
    have hvE : v₀ ∈ E := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        sub_eq_zero]
      exact hv₀.apply_eq_smul
    rw [hbot, Submodule.mem_bot] at hvE
    exact hv₀.2 hvE
  have hE_top : E = ⊤ := (hirr E hE_inv).resolve_left hE_ne
  refine ⟨c, fun v ↦ ?_⟩
  have hvE : v ∈ E := by rw [hE_top]; trivial
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    sub_eq_zero] at hvE
  exact hvE

/-- Linear independence of nonzero simultaneous eigenspaces (weight spaces) of an abelian group
`A ≤ GL(V)` over `ℂ`. -/
private theorem weightSpace_linearIndependent {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A : Subgroup (V ≃ₗ[ℂ] V)) {ι : Type*} (χ : ι → A → ℂ) (hχ_inj : Function.Injective χ)
    (v : ι → V) (hv_wt : ∀ i, ∀ a : A, a.val (v i) = χ i a • v i) (hv_ne : ∀ i, v i ≠ 0) :
    LinearIndependent ℂ v := by
  classical
  rw [linearIndependent_iff']
  intro s c hsum
  induction hcard : s.card using Nat.strong_induction_on generalizing s c with
  | ind k ih =>
    intro i hi
    by_contra hci
    by_cases h1 : ∃ j ∈ s, j ≠ i ∧ c j ≠ 0
    · obtain ⟨j, hj, hji, hcj⟩ := h1
      have hne_fn : χ j ≠ χ i := fun h ↦ hji (hχ_inj h)
      obtain ⟨a, ha⟩ : ∃ a : A, χ j a ≠ χ i a := by
        by_contra hall; push Not at hall; exact hne_fn (funext hall)
      -- Apply (a - χ j a • id) to ∑ t ∈ s, c t • v t = 0 to eliminate j!
      let s' : Finset ι := s.erase j
      let c' : ι → ℂ := fun t ↦ (χ t a - χ j a) * c t
      have hsum' : ∑ t ∈ s', c' t • v t = 0 := by
        have happly : a.val (∑ t ∈ s, c t • v t) - χ j a • (∑ t ∈ s, c t • v t) = 0 := by
          rw [hsum, map_zero, smul_zero, sub_self]
        rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib] at happly
        have hterm : ∀ t ∈ s, a.val (c t • v t) - χ j a • (c t • v t) = c' t • v t := by
          intro t _
          rw [map_smul, hv_wt t a, smul_smul, smul_smul, ← sub_smul]
          congr 1; simp [c']; ring
        rw [Finset.sum_congr rfl hterm] at happly
        rw [← Finset.add_sum_erase s _ hj] at happly
        have hzj : c' j • v j = 0 := by simp [c']
        rw [hzj, zero_add] at happly
        exact happly
      have hs'_card : s'.card < k := by
        rw [← hcard]; exact Finset.card_erase_lt_of_mem hj
      have hi' : i ∈ s' := Finset.mem_erase.mpr ⟨hji.symm, hi⟩
      have hci' : c' i = 0 := ih s'.card hs'_card s' c' hsum' rfl i hi'
      have hdiff_ne : χ i a - χ j a ≠ 0 := sub_ne_zero.mpr ha.symm
      exact hci ((mul_eq_zero.mp hci').resolve_left hdiff_ne)
    · push Not at h1
      have honly : ∑ t ∈ s, c t • v t = c i • v i := by
        rw [← Finset.add_sum_erase s _ hi]
        have hrest : ∑ t ∈ s.erase i, c t • v t = 0 :=
          Finset.sum_eq_zero fun t ht ↦ by
            obtain ⟨hti, hts⟩ := Finset.mem_erase.mp ht
            rw [h1 t hts hti, zero_smul]
        rw [hrest, add_zero]
      rw [honly, smul_eq_zero] at hsum
      exact hci (hsum.resolve_right (hv_ne i))

/-- Finite index of the intersection of a subgroup with a finite-index subgroup, and taking normal
core inside `Γ`. -/
theorem exists_normal_finiteIndex_le {Γ : Type*} [Group Γ] {K : Subgroup Γ}
    (hK : K.FiniteIndex) :
    ∃ (Δ : Subgroup Γ) (_ : Δ.Normal), Δ.FiniteIndex ∧ Δ ≤ K := by
  have : K.FiniteIndex := hK
  exact ⟨K.normalCore, inferInstance, Subgroup.finiteIndex_normalCore K, Subgroup.normalCore_le K⟩

/-- Conjugation action of `G` on `B ⧸ center B` for a normal subgroup `B ◁ G`. -/
private def conjQuotAut {G : Type*} [Group G] (B : Subgroup G) [hB : B.Normal] :
    G →* MulAut (B ⧸ Subgroup.center B) :=
  let conjB : G → B →* B := fun g ↦
    { toFun := fun b ↦ ⟨g * b.val * g⁻¹, hB.conj_mem b.val b.property g⟩
      map_one' := Subtype.ext (by change g * 1 * g⁻¹ = 1; group)
      map_mul' := fun a b ↦ Subtype.ext (by
        change g * (a.val * b.val) * g⁻¹ = (g * a.val * g⁻¹) * (g * b.val * g⁻¹); group) }
  have hker : ∀ g : G, Subgroup.center B ≤
      ((QuotientGroup.mk' (Subgroup.center B)).comp (conjB g)).ker := fun g z hz ↦ by
    change QuotientGroup.mk' (Subgroup.center B) (conjB g z) = 1
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_center_iff]
    intro b
    apply Subtype.ext
    have hb' : g⁻¹ * b.val * g ∈ B := by simpa using hB.conj_mem b.val b.property g⁻¹
    have hcomm := congrArg Subtype.val (Subgroup.mem_center_iff.mp hz ⟨g⁻¹ * b.val * g, hb'⟩)
    change (g⁻¹ * b.val * g) * z.val = z.val * (g⁻¹ * b.val * g) at hcomm
    change b.val * (g * z.val * g⁻¹) = (g * z.val * g⁻¹) * b.val
    calc b.val * (g * z.val * g⁻¹) = g * ((g⁻¹ * b.val * g) * z.val) * g⁻¹ := by group
      _ = g * (z.val * (g⁻¹ * b.val * g)) * g⁻¹ := by rw [hcomm]
      _ = (g * z.val * g⁻¹) * b.val := by group
  { toFun := fun g ↦
      { toFun := QuotientGroup.lift (Subgroup.center B)
          ((QuotientGroup.mk' (Subgroup.center B)).comp (conjB g)) (hker g)
        invFun := QuotientGroup.lift (Subgroup.center B)
          ((QuotientGroup.mk' (Subgroup.center B)).comp (conjB g⁻¹)) (hker g⁻¹)
        left_inv := fun q ↦ by
          obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
          change QuotientGroup.mk (conjB g⁻¹ (conjB g b)) = QuotientGroup.mk b
          refine congrArg QuotientGroup.mk (Subtype.ext ?_)
          change g⁻¹ * (g * b.val * g⁻¹) * (g⁻¹)⁻¹ = b.val; group
        right_inv := fun q ↦ by
          obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
          change QuotientGroup.mk (conjB g (conjB g⁻¹ b)) = QuotientGroup.mk b
          refine congrArg QuotientGroup.mk (Subtype.ext ?_)
          change g * (g⁻¹ * b.val * (g⁻¹)⁻¹) * g⁻¹ = b.val; group
        map_mul' := fun a b ↦ map_mul _ a b }
    map_one' := MulEquiv.ext fun q ↦ by
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
      change QuotientGroup.mk (conjB 1 b) = QuotientGroup.mk b
      refine congrArg QuotientGroup.mk (Subtype.ext ?_)
      change 1 * b.val * 1⁻¹ = b.val; group
    map_mul' := fun g₁ g₂ ↦ MulEquiv.ext fun q ↦ by
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
      change QuotientGroup.mk (conjB (g₁ * g₂) b) = QuotientGroup.mk (conjB g₁ (conjB g₂ b))
      refine congrArg QuotientGroup.mk (Subtype.ext ?_)
      change (g₁ * g₂) * b.val * (g₁ * g₂)⁻¹ = g₁ * (g₂ * b.val * g₂⁻¹) * g₁⁻¹; group }

/-- Finite set of `d`-th roots of unity in `ℂ` for `0 < d`. -/
private theorem finite_rootsOfUnity_complex {d : ℕ} (hd : 0 < d) :
    Finite {z : ℂ | z ^ d = 1} := by
  have hsub : ({z : ℂ | z ^ d = 1} : Set ℂ) ⊆
      ↑((Polynomial.X ^ d - Polynomial.C (1 : ℂ) : Polynomial ℂ).roots.toFinset) := by
    intro z hz
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots]
    · simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C]
      exact sub_eq_zero.mpr hz
    · intro h0
      have hdeg := congrArg Polynomial.natDegree h0
      rw [Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_zero] at hdeg
      omega
  exact (Finset.finite_toSet _).subset hsub

/-- **Mal'cev's Linear Theorem over `ℂ`** (Mal'cev 1951): every solvable subgroup `Γ ≤ GL(V)` for
a finite-dimensional `ℂ`-vector space `V` has a finite-index normal triangularizable subgroup. -/
theorem malcev_linear_solvable_exists_triangularizable :
    ∀ (d : ℕ) {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
      Module.finrank ℂ V = d →
      ∀ (Γ : Subgroup (V ≃ₗ[ℂ] V)), Group.IsSolvable Γ →
        ∃ (Δ : Subgroup (V ≃ₗ[ℂ] V)),
          Δ ≤ Γ ∧ (Δ.subgroupOf Γ).Normal ∧ (Δ.subgroupOf Γ).FiniteIndex ∧
            IsTriangularizable Δ := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    classical
    intro V _ _ _ hdim Γ hsolv
    by_cases hd0 : d = 0
    · have : Subsingleton V :=
        Module.finrank_zero_iff.mp (hdim.trans hd0)
      exact ⟨Γ, le_rfl, by rw [Subgroup.subgroupOf_self]; infer_instance,
        by rw [Subgroup.subgroupOf_self]; infer_instance, isTriangularizable_of_subsingleton Γ⟩
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    have hV_nontriv : Nontrivial V := Module.nontrivial_of_finrank_pos (hdim ▸ hd_pos)
    -- Helper: handle any reducible subgroup K ≤ Γ of finite index in Γ!
    have handle_reducible :
        ∀ (K : Subgroup (V ≃ₗ[ℂ] V)), K ≤ Γ → (K.subgroupOf Γ).FiniteIndex →
          (∃ U : Submodule ℂ V, U ≠ ⊥ ∧ U ≠ ⊤ ∧ ∀ g ∈ K, ∀ u ∈ U, g u ∈ U) →
          ∃ (Δ : Subgroup (V ≃ₗ[ℂ] V)),
            Δ ≤ Γ ∧ (Δ.subgroupOf Γ).Normal ∧ (Δ.subgroupOf Γ).FiniteIndex ∧
              IsTriangularizable Δ := by
      intro K hKle hKfi ⟨U, hUbot, hUtop, hUinv⟩
      have hK_solv : Group.IsSolvable K := by
        have : Group.IsSolvable (K.subgroupOf Γ) := inferInstance
        exact Group.isSolvable_of_surjective
          (f := (Subgroup.subgroupOfEquivOfLe hKle).toMonoidHom)
          (Subgroup.subgroupOfEquivOfLe hKle).surjective
      have hU_lt : Module.finrank ℂ U < d := by
        rw [← hdim]
        exact Submodule.finrank_lt hUtop
      have hU_pos : 0 < Module.finrank ℂ U := by
        obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hUbot
        exact Module.finrank_pos_iff.mpr ⟨⟨⟨u, hu⟩, 0, fun h ↦ hu0 (congrArg Subtype.val h)⟩⟩
      have hQ_lt : Module.finrank ℂ (V ⧸ U) < d := by
        have hadd := Submodule.finrank_quotient_add_finrank U
        omega
      let ρ₁ : K →* (U ≃ₗ[ℂ] U) := restrictToSubmodule K U hUinv
      let ρ₂ : K →* ((V ⧸ U) ≃ₗ[ℂ] (V ⧸ U)) := mapToQuotient K U hUinv
      have hsolv1 : Group.IsSolvable ρ₁.range :=
        Group.isSolvable_of_surjective ρ₁.rangeRestrict_surjective
      have hsolv2 : Group.IsSolvable ρ₂.range :=
        Group.isSolvable_of_surjective ρ₂.rangeRestrict_surjective
      obtain ⟨Δ₁, hΔ₁le, _, hΔ₁fi, hΔ₁tri⟩ :=
        ih (Module.finrank ℂ U) hU_lt rfl ρ₁.range hsolv1
      obtain ⟨Δ₂, hΔ₂le, _, hΔ₂fi, hΔ₂tri⟩ :=
        ih (Module.finrank ℂ (V ⧸ U)) hQ_lt rfl ρ₂.range hsolv2
      -- Pull back Δ₁ and Δ₂ along ρ₁, ρ₂ into K, intersect, and take normal core in Γ.
      let K₁ : Subgroup K := Δ₁.comap ρ₁
      let K₂ : Subgroup K := Δ₂.comap ρ₂
      have hK₁fi : K₁.FiniteIndex := by
        have : (Δ₁.subgroupOf ρ₁.range).FiniteIndex := hΔ₁fi
        have h1 : K₁ = (Δ₁.subgroupOf ρ₁.range).comap ρ₁.rangeRestrict := by ext x; rfl
        rw [h1]
        infer_instance
      have hK₂fi : K₂.FiniteIndex := by
        have : (Δ₂.subgroupOf ρ₂.range).FiniteIndex := hΔ₂fi
        have h2 : K₂ = (Δ₂.subgroupOf ρ₂.range).comap ρ₂.rangeRestrict := by ext x; rfl
        rw [h2]
        infer_instance
      let K₁₂ : Subgroup K := K₁ ⊓ K₂
      have hK₁₂fi : K₁₂.FiniteIndex := inferInstance
      let embK : K →* Γ :=
        { toFun := fun x ↦ ⟨x.val, hKle x.property⟩
          map_one' := rfl
          map_mul' := fun _ _ ↦ rfl }
      let M : Subgroup Γ := K₁₂.map embK
      have hMfi : M.FiniteIndex := by
        have : (K.subgroupOf Γ).FiniteIndex := hKfi
        have hM_le : M ≤ K.subgroupOf Γ := by
          rintro _ ⟨x, _, rfl⟩; exact x.property
        have hrel : (M.subgroupOf (K.subgroupOf Γ)).FiniteIndex := by
          let eK : K ≃* K.subgroupOf Γ :=
            { toFun := fun x ↦ ⟨⟨x.val, hKle x.property⟩, x.property⟩
              invFun := fun y ↦ ⟨y.val.val, y.property⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl
              map_mul' := fun _ _ ↦ rfl }
          have heq : M.subgroupOf (K.subgroupOf Γ) = K₁₂.map eK.toMonoidHom := by
            ext ⟨⟨g, hgΓ⟩, hgK⟩
            simp only [Subgroup.mem_subgroupOf, M, Subgroup.mem_map, eK, embK]
            constructor
            · rintro ⟨x, hx, hxe⟩
              exact ⟨x, hx, Subtype.ext hxe⟩
            · rintro ⟨x, hx, hxe⟩
              exact ⟨x, hx, congrArg Subtype.val hxe⟩
          rw [heq]
          exact Subgroup.FiniteIndex.map_of_surjective K₁₂ eK.surjective
        have hidx_ne : M.index ≠ 0 := by
          rw [← Subgroup.relIndex_mul_index hM_le]
          have h1 : M.relIndex (K.subgroupOf Γ) ≠ 0 := by
            change (M.subgroupOf (K.subgroupOf Γ)).index ≠ 0
            exact Subgroup.index_ne_zero
          have h2 : (K.subgroupOf Γ).index ≠ 0 := Subgroup.index_ne_zero
          exact mul_ne_zero h1 h2
        exact ⟨hidx_ne⟩
      obtain ⟨ΔΓ, hΔΓn, hΔΓfi, hΔΓle⟩ := exists_normal_finiteIndex_le hMfi
      let Δ : Subgroup (V ≃ₗ[ℂ] V) := ΔΓ.map Γ.subtype
      have hΔle : Δ ≤ Γ := by rintro _ ⟨x, _, rfl⟩; exact x.property
      have hΔsub : Δ.subgroupOf Γ = ΔΓ := by
        ext ⟨g, hg⟩
        simp only [Subgroup.mem_subgroupOf, Δ, Subgroup.mem_map, Subgroup.coe_subtype]
        constructor
        · rintro ⟨x, hx, hxe⟩
          have hxeq : x = ⟨g, hg⟩ := Subtype.ext hxe
          exact hxeq ▸ hx
        · intro h; exact ⟨⟨g, hg⟩, h, rfl⟩
      have hΔleK : Δ ≤ K := by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨y, _, hy⟩ := hΔΓle hx
        have hxy : Γ.subtype x = y.val := (congrArg Subtype.val hy).symm
        exact hxy ▸ y.property
      have hΔ_in_K₁₂ : ∀ g (hg : g ∈ Δ), (⟨g, hΔleK hg⟩ : K) ∈ K₁₂ := by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨y, hy, hye⟩ := hΔΓle hx
        have : (⟨x.val, hΔleK ⟨x, hx, rfl⟩⟩ : K) = y :=
          Subtype.ext (congrArg Subtype.val hye).symm
        exact this ▸ hy
      -- Lift flags from U and V ⧸ U to V.
      obtain ⟨m₁, W₁, h10, h1top, h1mono, h1inv, h1sc⟩ := hΔ₁tri
      obtain ⟨m₂, W₂, h20, h2top, h2mono, h2inv, h2sc⟩ := hΔ₂tri
      have hΔ_tri : IsTriangularizable Δ := by
        refine isTriangularizable_of_submodule_quotient Δ U (fun g hg ↦ hUinv g (hΔleK hg)) ?_ ?_
        · refine ⟨m₁, fun j ↦ (W₁ j).map U.subtype, ?_, ?_, ?_, ?_, ?_⟩
          · simp [h10]
          · dsimp only; rw [h1top]; ext v; simp
          · intro j; exact Submodule.map_mono (h1mono j)
          · intro g hg j v hv
            obtain ⟨u, hu, rfl⟩ := hv
            have hg1 : ρ₁ ⟨g, hΔleK hg⟩ ∈ Δ₁ := (hΔ_in_K₁₂ g hg).1
            exact ⟨ρ₁ ⟨g, hΔleK hg⟩ u, h1inv _ hg1 j u hu, rfl⟩
          · intro g hg j
            have hg1 : ρ₁ ⟨g, hΔleK hg⟩ ∈ Δ₁ := (hΔ_in_K₁₂ g hg).1
            obtain ⟨c, hc⟩ := h1sc _ hg1 j
            refine ⟨c, fun v hv ↦ ?_⟩
            obtain ⟨u, hu, rfl⟩ := hv
            exact ⟨ρ₁ ⟨g, hΔleK hg⟩ u - c • u, hc u hu, rfl⟩
        · refine ⟨m₂, fun j ↦ (W₂ j).comap U.mkQ, ?_, ?_, ?_, ?_, ?_⟩
          · dsimp only; rw [h20]; ext v; simp
          · simp [h2top]
          · intro j; exact Submodule.comap_mono (h2mono j)
          · intro g hg j v hv
            have hg2 : ρ₂ ⟨g, hΔleK hg⟩ ∈ Δ₂ := (hΔ_in_K₁₂ g hg).2
            exact h2inv _ hg2 j (U.mkQ v) hv
          · intro g hg j
            have hg2 : ρ₂ ⟨g, hΔleK hg⟩ ∈ Δ₂ := (hΔ_in_K₁₂ g hg).2
            obtain ⟨c, hc⟩ := h2sc _ hg2 j
            refine ⟨c, fun v hv ↦ ?_⟩
            have hq := hc (U.mkQ v) hv
            simpa [ρ₂, mapToQuotient] using hq
      exact ⟨Δ, hΔle, hΔsub ▸ hΔΓn, hΔsub ▸ hΔΓfi, hΔ_tri⟩
    -- Check whether Γ is reducible on V.
    by_cases hred : ∃ U : Submodule ℂ V, U ≠ ⊥ ∧ U ≠ ⊤ ∧ ∀ g ∈ Γ, ∀ u ∈ U, g u ∈ U
    · exact handle_reducible Γ le_rfl (by rw [Subgroup.subgroupOf_self]; infer_instance) hred
    -- Otherwise Γ is irreducible on V!
    have hirr : ∀ W : Submodule ℂ V, (∀ g ∈ Γ, ∀ v ∈ W, g v ∈ W) → W = ⊥ ∨ W = ⊤ := by
      intro W hW
      by_contra h
      push Not at h
      exact hred ⟨W, h.1, h.2, hW⟩
    -- Helper: if A ◁ Γ is abelian and NOT contained in the scalars, then Γ has a finite-index
    -- reducible subgroup K ≤ Γ!
    have handle_nonscalar_normal_abelian :
        ∀ (A : Subgroup (V ≃ₗ[ℂ] V)), A ≤ Γ → (A.subgroupOf Γ).Normal →
          (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) →
          (∃ a ∈ A, ¬ ∃ c : ℂ, ∀ v : V, a v = c • v) →
          ∃ (Δ : Subgroup (V ≃ₗ[ℂ] V)),
            Δ ≤ Γ ∧ (Δ.subgroupOf Γ).Normal ∧ (Δ.subgroupOf Γ).FiniteIndex ∧
              IsTriangularizable Δ := by
      classical
      intro A hAle hAnorm hAcomm ⟨a₀, ha₀A, ha₀_nsc⟩
      -- Pick a nonzero A-invariant subspace U₀ of minimal finrank.
      have hex_U : ∃ n : ℕ, ∃ U : Submodule ℂ V, U ≠ ⊥ ∧
          (∀ a ∈ A, ∀ v ∈ U, a v ∈ U) ∧ Module.finrank ℂ U = n :=
        ⟨d, ⊤, top_ne_bot, fun _ _ _ _ ↦ trivial, by simpa using hdim⟩
      let n₀ := Nat.find hex_U
      obtain ⟨U₀, hU₀_ne, hU₀_inv, hU₀_dim⟩ := Nat.find_spec hex_U
      have hU₀_min : ∀ W : Submodule ℂ V, W ≤ U₀ → W ≠ ⊥ → (∀ a ∈ A, ∀ v ∈ W, a v ∈ W) →
          W = U₀ := by
        intro W hWle hWne hWinv
        have hge : n₀ ≤ Module.finrank ℂ W := Nat.find_min' hex_U ⟨W, hWne, hWinv, rfl⟩
        exact Submodule.eq_of_le_of_finrank_eq hWle (le_antisymm
          (Submodule.finrank_mono hWle) (hU₀_dim ▸ hge))
      -- Every a ∈ A acts as a scalar χ a on U₀!
      have hU₀_nontriv : Nontrivial U₀ := by
        obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU₀_ne
        exact ⟨⟨⟨v, hv⟩, 0, fun h ↦ hv0 (congrArg Subtype.val h)⟩⟩
      have hA_sc_U₀ : ∀ a : A, ∃ c : ℂ, ∀ u : U₀, a.val u.val = c • u.val := by
        intro a
        let Ta : U₀ →ₗ[ℂ] U₀ := (restrictToSubmodule A U₀ hU₀_inv a).toLinearMap
        obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue Ta
        obtain ⟨u₀, hu₀⟩ := hc.exists_hasEigenvector
        let E : Submodule ℂ V := (LinearMap.ker (Ta - c • LinearMap.id)).map U₀.subtype
        have hEle : E ≤ U₀ := by rintro _ ⟨u, _, rfl⟩; exact u.property
        have hEne : E ≠ ⊥ := by
          intro hbot
          have huE : u₀.val ∈ E := ⟨u₀, by
            rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
              LinearMap.id_apply, sub_eq_zero]
            exact hu₀.apply_eq_smul, rfl⟩
          rw [hbot, Submodule.mem_bot] at huE
          exact hu₀.2 (Subtype.ext huE)
        have hEinv : ∀ b ∈ A, ∀ v ∈ E, b v ∈ E := by
          intro b hb v hv
          obtain ⟨u, hu, rfl⟩ := hv
          rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
            LinearMap.id_apply, sub_eq_zero] at hu
          refine ⟨⟨b u.val, hU₀_inv b hb u.val u.property⟩, ?_, rfl⟩
          rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
            LinearMap.id_apply, sub_eq_zero]
          ext
          change a.val (b u.val) = c • (b u.val)
          have hcomm_ab : a.val (b u.val) = b (a.val u.val) := by
            have := hAcomm a.val a.property b hb
            exact LinearEquiv.congr_fun this u.val
          have hau : a.val u.val = c • u.val := congrArg Subtype.val hu
          rw [hcomm_ab, hau, map_smul]
        have hEeq : E = U₀ := hU₀_min E hEle hEne hEinv
        refine ⟨c, fun u ↦ ?_⟩
        have huE : u.val ∈ E := hEeq.symm ▸ u.property
        obtain ⟨u', hu', hu'eq⟩ := huE
        have heq : u' = u := Subtype.ext hu'eq
        subst heq
        rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
          LinearMap.id_apply, sub_eq_zero] at hu'
        exact congrArg Subtype.val hu'
      choose χ hχ using hA_sc_U₀
      -- Weight space W ψ := {v ∈ V | ∀ a : A, a v = ψ a • v}
      let W : (A → ℂ) → Submodule ℂ V := fun ψ ↦
        { carrier := {v : V | ∀ a : A, a.val v = ψ a • v}
          add_mem' := fun {x y} hx hy a ↦ by simp [hx a, hy a, smul_add]
          zero_mem' := fun a ↦ by simp
          smul_mem' := fun c x hx a ↦ by rw [map_smul, hx a, smul_comm] }
      have hWχ_ne : W χ ≠ ⊥ := by
        intro hbot
        have hle : U₀ ≤ W χ := fun v hv a ↦ hχ a ⟨v, hv⟩
        exact hU₀_ne (eq_bot_iff.mpr (hle.trans hbot.le))
      -- Γ-action on weights: conjWt g ψ a := ψ (g⁻¹ * a * g)
      have hAconj : ∀ (g : Γ) (a : A), g.val⁻¹ * a.val * g.val ∈ A := fun g a ↦ by
        have h1 : g⁻¹ * ⟨a.val, hAle a.property⟩ * g ∈ A.subgroupOf Γ := by
          have := hAnorm.conj_mem ⟨a.val, hAle a.property⟩ a.property g⁻¹
          simpa using this
        exact h1
      let conjWt : Γ → (A → ℂ) → (A → ℂ) := fun g ψ a ↦
        ψ ⟨g.val⁻¹ * a.val * g.val, hAconj g a⟩
      have hW_map : ∀ (g : Γ) (ψ : A → ℂ) (v : V), v ∈ W ψ → g.val v ∈ W (conjWt g ψ) := by
        intro g ψ v hv a
        have h1 : a.val (g.val v) = g.val ((g.val⁻¹ * a.val * g.val) v) := by
          change a.val (g.val v) = g.val (g.val⁻¹ (a.val (g.val v)))
          simp
        rw [h1, hv ⟨g.val⁻¹ * a.val * g.val, hAconj g a⟩, map_smul]
      have hW_ne_orb : ∀ g : Γ, W (conjWt g χ) ≠ ⊥ := by
        intro g hbot
        apply hWχ_ne
        rw [eq_bot_iff]
        intro v hv
        have hgv : g.val v ∈ W (conjWt g χ) := hW_map g χ v hv
        rw [hbot, Submodule.mem_bot] at hgv
        exact g.val.injective (hgv.trans (map_zero g.val).symm)
      -- The orbit Ω := {ψ : A → ℂ | ∃ g : Γ, ψ = conjWt g χ} is FINITE (size ≤ d)!
      let Ω : Set (A → ℂ) := Set.range fun g : Γ ↦ conjWt g χ
      have hΩ_fin : Ω.Finite := by
        have hv_ex : ∀ ψ : Ω, ∃ v : V, v ∈ W ψ.val ∧ v ≠ 0 := by
          rintro ⟨_, g, rfl⟩
          obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hW_ne_orb g)
          exact ⟨v, hv, hv0⟩
        choose vec hvec_mem hvec_ne using hv_ex
        have hli : LinearIndependent ℂ vec :=
          weightSpace_linearIndependent A (fun ψ : Ω ↦ ψ.val) Subtype.val_injective vec
            hvec_mem hvec_ne
        have hfin : Finite Ω := hli.finite
        exact Set.finite_coe_iff.mp hfin
      -- Check W χ ≠ ⊤ (otherwise every a ∈ A is a scalar, contradicting ha₀_nsc!).
      have hWχ_ne_top : W χ ≠ ⊤ := by
        intro htop
        apply ha₀_nsc
        refine ⟨χ ⟨a₀, ha₀A⟩, fun v ↦ ?_⟩
        have hv : v ∈ W χ := by rw [htop]; trivial
        exact hv ⟨a₀, ha₀A⟩
      -- Action of Γ on the finite set Ω gives a finite-index subgroup K ≤ Γ stabilizing W χ!
      have : Finite Ω := hΩ_fin.to_subtype
      have hconjWt_mul : ∀ (g₁ g₂ : Γ) (ψ : A → ℂ),
          conjWt (g₁ * g₂) ψ = conjWt g₁ (conjWt g₂ ψ) := by
        intro g₁ g₂ ψ
        funext a
        exact congrArg ψ (Subtype.ext (by simp only [Subgroup.coe_mul]; group))
      have hconjWt_one : ∀ (ψ : A → ℂ), conjWt 1 ψ = ψ := by
        intro ψ
        funext a
        exact congrArg ψ (Subtype.ext (by simp))
      let act : Γ →* Equiv.Perm Ω :=
        { toFun := fun g ↦
            { toFun := fun ψ ↦ ⟨conjWt g ψ.val, by
                obtain ⟨h, hh⟩ := ψ.property
                dsimp only at hh
                exact ⟨g * h, by dsimp only; rw [hconjWt_mul, hh]⟩⟩
              invFun := fun ψ ↦ ⟨conjWt g⁻¹ ψ.val, by
                obtain ⟨h, hh⟩ := ψ.property
                dsimp only at hh
                exact ⟨g⁻¹ * h, by dsimp only; rw [hconjWt_mul, hh]⟩⟩
              left_inv := fun ψ ↦ Subtype.ext (by
                dsimp only
                rw [← hconjWt_mul, inv_mul_cancel, hconjWt_one])
              right_inv := fun ψ ↦ Subtype.ext (by
                dsimp only
                rw [← hconjWt_mul, mul_inv_cancel, hconjWt_one]) }
          map_one' := by
            ext ψ; exact congrFun (hconjWt_one ψ.val) _
          map_mul' := fun g₁ g₂ ↦ by
            ext ψ; exact congrFun (hconjWt_mul g₁ g₂ ψ.val) _ }
      have hker_fi : act.ker.FiniteIndex := by
        have hfin_perm : Finite (Equiv.Perm Ω) := inferInstance
        have hfinQ : Finite (Γ ⧸ act.ker) :=
          Finite.of_injective (QuotientGroup.kerLift act) (QuotientGroup.kerLift_injective act)
        exact Subgroup.finiteIndex_of_finite_quotient
      let K : Subgroup (V ≃ₗ[ℂ] V) := act.ker.map Γ.subtype
      have hKle : K ≤ Γ := by rintro _ ⟨g, _, rfl⟩; exact g.property
      have hKsub : K.subgroupOf Γ = act.ker := by
        ext ⟨g, hg⟩
        simp only [Subgroup.mem_subgroupOf, K, Subgroup.mem_map, Subgroup.coe_subtype]
        constructor
        · rintro ⟨x, hx, hxe⟩
          have hxeq : x = ⟨g, hg⟩ := Subtype.ext hxe
          exact hxeq ▸ hx
        · intro h; exact ⟨⟨g, hg⟩, h, rfl⟩
      have hK_stab : ∀ g ∈ K, ∀ v ∈ W χ, g v ∈ W χ := by
        rintro _ ⟨g, hg, rfl⟩ v hv
        have hχ_mem : χ ∈ Ω := ⟨1, hconjWt_one χ⟩
        have hfix : conjWt g χ = χ := by
          have := congrArg (fun (e : Equiv.Perm Ω) ↦ (e ⟨χ, hχ_mem⟩).val) hg
          simpa [act] using this
        rw [← hfix]
        exact hW_map g χ v hv
      exact handle_reducible K hKle (hKsub ▸ hker_fi) ⟨W χ, hWχ_ne, hWχ_ne_top, hK_stab⟩
    -- Now Γ is irreducible on V! Check whether Γ is abelian.
    by_cases hΓcomm : ∀ g ∈ Γ, ∀ h ∈ Γ, g * h = h * g
    · refine ⟨Γ, le_rfl, by rw [Subgroup.subgroupOf_self]; infer_instance,
        by rw [Subgroup.subgroupOf_self]; infer_instance,
        isTriangularizable_of_scalar Γ fun g hg ↦ ?_⟩
      exact exists_scalar_of_commute_irreducible Γ hirr g.toLinearMap fun h hh v ↦
        LinearEquiv.congr_fun (hΓcomm h hh g hg) v
    -- Γ is non-abelian solvable: take the last nontrivial term of derivedSeries Γ!
    obtain ⟨s, hs⟩ := hsolv.solvable
    have hD1_ne : Subgroup.derivedSeries Γ 1 ≠ ⊥ := by
      intro hbot
      apply hΓcomm
      intro g hg h hh
      have hcomm : ⁅(⟨g, hg⟩ : Γ), ⟨h, hh⟩⁆ ∈ Subgroup.derivedSeries Γ 1 := by
        rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_zero]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
      rw [hbot, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at hcomm
      exact congrArg Subtype.val hcomm
    let S_der : Finset ℕ := (Finset.range (s + 1)).filter fun k ↦ Subgroup.derivedSeries Γ k ≠ ⊥
    have hs_pos : 0 < s := by
      by_contra h0
      have hs0 : s = 0 := by omega
      subst hs0
      exact hD1_ne
        (eq_bot_iff.mpr ((Subgroup.derivedSeries_antitone Γ (Nat.zero_le 1)).trans hs.le))
    have hS_ne : S_der.Nonempty :=
      ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hD1_ne⟩⟩
    let k : ℕ := S_der.max' hS_ne
    have hk_ne : Subgroup.derivedSeries Γ k ≠ ⊥ :=
      (Finset.mem_filter.mp (Finset.max'_mem S_der hS_ne)).2
    have hk_ge1 : 1 ≤ k := Finset.le_max' S_der 1
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hD1_ne⟩)
    have hk1_bot : Subgroup.derivedSeries Γ (k + 1) = ⊥ := by
      by_contra hne
      have hk1_le_s : k + 1 ≤ s := by
        by_contra hgt
        exact hne (eq_bot_iff.mpr ((Subgroup.derivedSeries_antitone Γ (by omega)).trans hs.le))
      have hle := Finset.le_max' S_der (k + 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩)
      omega
    let AΓ : Subgroup Γ := Subgroup.derivedSeries Γ k
    let A : Subgroup (V ≃ₗ[ℂ] V) := AΓ.map Γ.subtype
    have hAle : A ≤ Γ := by rintro _ ⟨x, _, rfl⟩; exact x.property
    have hAsub : A.subgroupOf Γ = AΓ := by
      ext ⟨g, hg⟩
      simp only [Subgroup.mem_subgroupOf, A, Subgroup.mem_map, Subgroup.coe_subtype]
      constructor
      · rintro ⟨x, hx, hxe⟩
        have hxeq : x = ⟨g, hg⟩ := Subtype.ext hxe
        exact hxeq ▸ hx
      · intro h; exact ⟨⟨g, hg⟩, h, rfl⟩
    have hAnorm : (A.subgroupOf Γ).Normal := hAsub ▸ inferInstance
    have hAcomm : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      have h1 : ⁅a, b⁆ ∈ Subgroup.derivedSeries Γ (k + 1) := by
        rw [Subgroup.derivedSeries_succ]
        exact Subgroup.commutator_mem_commutator ha hb
      rw [hk1_bot, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at h1
      exact congrArg Subtype.val h1
    by_cases hA_nsc : ∃ a ∈ A, ¬ ∃ c : ℂ, ∀ v : V, a v = c • v
    · exact handle_nonscalar_normal_abelian A hAle hAnorm hAcomm hA_nsc
    -- Subcase B: A consists of scalars! Look at B := derivedSeries Γ (k - 1) and Z := center B!
    push Not at hA_nsc
    let BΓ : Subgroup Γ := Subgroup.derivedSeries Γ (k - 1)
    let ZBΓ : Subgroup Γ := (Subgroup.center BΓ).map BΓ.subtype
    let ZB : Subgroup (V ≃ₗ[ℂ] V) := ZBΓ.map Γ.subtype
    have hZBle : ZB ≤ Γ := by rintro _ ⟨x, _, rfl⟩; exact x.property
    have hZBsub : ZB.subgroupOf Γ = ZBΓ := by
      ext ⟨g, hg⟩
      simp only [Subgroup.mem_subgroupOf, ZB, Subgroup.mem_map, Subgroup.coe_subtype]
      constructor
      · rintro ⟨x, hx, hxe⟩
        have hxeq : x = ⟨g, hg⟩ := Subtype.ext hxe
        exact hxeq ▸ hx
      · intro h; exact ⟨⟨g, hg⟩, h, rfl⟩
    have hBΓ_norm : BΓ.Normal := inferInstance
    have hZBΓ_norm : ZBΓ.Normal := by
      refine ⟨fun x hx g ↦ ?_⟩
      obtain ⟨z, hz, rfl⟩ := hx
      refine ⟨⟨g * z.val * g⁻¹, hBΓ_norm.conj_mem z.val z.property g⟩, ?_, rfl⟩
      rw [SetLike.mem_coe, Subgroup.mem_center_iff]
      intro b
      apply Subtype.ext
      have hb' : g⁻¹ * b.val * g ∈ BΓ := by
        have := hBΓ_norm.conj_mem b.val b.property g⁻¹; simpa using this
      have hcomm := congrArg Subtype.val (Subgroup.mem_center_iff.mp hz ⟨g⁻¹ * b.val * g, hb'⟩)
      change (g⁻¹ * b.val * g) * z.val = z.val * (g⁻¹ * b.val * g) at hcomm
      change b.val * (g * z.val * g⁻¹) = (g * z.val * g⁻¹) * b.val
      calc b.val * (g * z.val * g⁻¹) = g * ((g⁻¹ * b.val * g) * z.val) * g⁻¹ := by group
        _ = g * (z.val * (g⁻¹ * b.val * g)) * g⁻¹ := by rw [hcomm]
        _ = (g * z.val * g⁻¹) * b.val := by group
    have hZBcomm : ∀ a ∈ ZB, ∀ b ∈ ZB, a * b = b * a := by
      rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩ _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      have := congrArg Subtype.val (Subgroup.mem_center_iff.mp ha b)
      exact congrArg Subtype.val this.symm
    by_cases hZB_nsc : ∃ z ∈ ZB, ¬ ∃ c : ℂ, ∀ v : V, z v = c • v
    · exact handle_nonscalar_normal_abelian ZB hZBle (hZBsub ▸ hZBΓ_norm) hZBcomm hZB_nsc
    -- Now ZB ALSO consists of scalars! Show BΓ / center BΓ is finite, then C_K(B) has finite index!
    push Not at hZB_nsc
    have hZB_sc : ∀ z ∈ ZBΓ, ∃ c : ℂ, ∀ v : V, z.val v = c • v := fun z hz ↦
      hZB_nsc z.val ⟨z, hz, rfl⟩
    -- Take a finite subset S of BΓ whose linear maps span the ℂ-span of BΓ in End_ℂ(V).
    let spanB : Submodule ℂ (V →ₗ[ℂ] V) :=
      Submodule.span ℂ ((fun b : BΓ ↦ b.val.val.toLinearMap) '' Set.univ)
    have hspanB_fg : spanB.FG := IsNoetherian.noetherian spanB
    -- Extract a finite subset T : Finset BΓ spanning spanB.
    obtain ⟨T, hT_span⟩ :
        ∃ T : Finset BΓ,
          Submodule.span ℂ ((T.image fun b : BΓ ↦ b.val.val.toLinearMap : Finset (V →ₗ[ℂ] V)) :
            Set (V →ₗ[ℂ] V)) = spanB := by
      obtain ⟨F, hF⟩ := hspanB_fg
      have hF_mem : ∀ f ∈ F, f ∈ spanB := fun f hf ↦ hF ▸ Submodule.subset_span hf
      have hex_f : ∀ f : F, ∃ t : Finset BΓ,
          f.val ∈ Submodule.span ℂ ((t.image fun b : BΓ ↦
            b.val.val.toLinearMap : Finset (V →ₗ[ℂ] V)) :
            Set (V →ₗ[ℂ] V)) := by
        intro f
        have hmem := hF_mem f.val f.property
        rw [Finsupp.mem_span_image_iff_linearCombination] at hmem
        obtain ⟨c, _, hc⟩ := hmem
        refine ⟨c.support, ?_⟩
        rw [← hc, Finsupp.linearCombination_apply]
        exact Submodule.sum_mem _ fun b hb ↦ Submodule.smul_mem _ _
          (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨b, hb, rfl⟩)))
      choose t_of ht_of using hex_f
      let T : Finset BΓ := F.attach.biUnion t_of
      refine ⟨T, le_antisymm ?_ ?_⟩
      · rw [Submodule.span_le]
        intro x hx
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
        obtain ⟨b, _, rfl⟩ := hx
        exact Submodule.subset_span ⟨b, trivial, rfl⟩
      · rw [← hF, Submodule.span_le]
        intro f hf
        have h1 := ht_of ⟨f, hf⟩
        refine Submodule.span_mono ?_ h1
        exact Finset.coe_subset.mpr (Finset.image_subset_image
          (Finset.subset_biUnion_of_mem t_of (Finset.mem_attach F ⟨f, hf⟩)))
    -- Helper: extract the unique scalar from a scalar endomorphism on nonzero V.
    obtain ⟨v_nz, hv_nz⟩ := exists_ne (0 : V)
    have scalar_unique : ∀ {c₁ c₂ : ℂ}, (∀ v : V, c₁ • v = c₂ • v) → c₁ = c₂ := fun h ↦
      smul_left_injective ℂ hv_nz (h v_nz)
    -- Every commutator [g, b] lying in ZBΓ is a d-th root of unity times id!
    let μd := {z : ℂ | z ^ d = 1}
    have hμd_fin : Finite μd := finite_rootsOfUnity_complex hd_pos
    have hcomm_root : ∀ (g : Γ) (b : BΓ), ⁅g, b.val⁆ ∈ ZBΓ →
        ∃ z : μd, ∀ v : V, (⁅g, b.val⁆ : Γ).val v = z.val • v := by
      intro g b hmem
      obtain ⟨c, hc⟩ := hZB_sc ⁅g, b.val⁆ hmem
      have hdet1 : LinearMap.det (⁅g, b.val⁆ : Γ).val.toLinearMap = 1 := by
        have h1 : (⁅g, b.val⁆ : Γ).val.toLinearMap =
            g.val.toLinearMap * b.val.val.toLinearMap * g.val⁻¹.toLinearMap *
              b.val.val⁻¹.toLinearMap := rfl
        rw [h1, map_mul, map_mul, map_mul]
        have hg_inv : LinearMap.det g.val.toLinearMap * LinearMap.det g.val⁻¹.toLinearMap = 1 := by
          rw [← map_mul]; change LinearMap.det (g.val * g.val⁻¹).toLinearMap = 1; simp
        have hb_inv : LinearMap.det b.val.val.toLinearMap * LinearMap.det b.val.val⁻¹.toLinearMap =
          1 := by
          rw [← map_mul]; change LinearMap.det (b.val.val * b.val.val⁻¹).toLinearMap = 1; simp
        calc LinearMap.det g.val.toLinearMap * LinearMap.det b.val.val.toLinearMap *
              LinearMap.det g.val⁻¹.toLinearMap * LinearMap.det b.val.val⁻¹.toLinearMap
            = (LinearMap.det g.val.toLinearMap * LinearMap.det g.val⁻¹.toLinearMap) *
              (LinearMap.det b.val.val.toLinearMap * LinearMap.det b.val.val⁻¹.toLinearMap) := by
                ring
          _ = 1 * 1 := by rw [hg_inv, hb_inv]
          _ = 1 := one_mul 1
      have hdet_c : LinearMap.det (⁅g, b.val⁆ : Γ).val.toLinearMap = c ^ d := by
        have heq : (⁅g, b.val⁆ : Γ).val.toLinearMap = c • LinearMap.id := LinearMap.ext hc
        rw [heq, LinearMap.det_smul, hdim, LinearMap.det_id, mul_one]
      exact ⟨⟨c, hdet_c.symm.trans hdet1⟩, hc⟩
    -- Helper: if g ∈ Γ commutes with every b ∈ T, then g commutes with every b ∈ BΓ!
    have comm_of_comm_T : ∀ (g : Γ), (∀ b ∈ T, g * b.val = b.val * g) →
        ∀ b : BΓ, g * b.val = b.val * g := by
      intro g hgT b
      let CommG : Submodule ℂ (V →ₗ[ℂ] V) :=
        { carrier := {L : V →ₗ[ℂ] V | g.val.toLinearMap ∘ₗ L = L ∘ₗ g.val.toLinearMap}
          add_mem' := fun {L₁ L₂} h₁ h₂ ↦ by
            change g.val.toLinearMap ∘ₗ (L₁ + L₂) = (L₁ + L₂) ∘ₗ g.val.toLinearMap
            rw [LinearMap.comp_add, LinearMap.add_comp, h₁, h₂]
          zero_mem' := by simp
          smul_mem' := fun c L hL ↦ by
            change g.val.toLinearMap ∘ₗ (c • L) = (c • L) ∘ₗ g.val.toLinearMap
            rw [LinearMap.comp_smul, LinearMap.smul_comp, hL] }
      have hle : spanB ≤ CommG := by
        rw [← hT_span, Submodule.span_le]
        intro x hx
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
        obtain ⟨t, ht, rfl⟩ := hx
        ext v
        exact LinearEquiv.congr_fun (congrArg Subtype.val (hgT t ht)) v
      have hb_mem : b.val.val.toLinearMap ∈ CommG :=
        hle (Submodule.subset_span ⟨b, trivial, rfl⟩)
      ext v
      exact LinearMap.congr_fun hb_mem v
    -- Step 1: BΓ / center BΓ is FINITE!
    have hB_comm_ZB : ∀ b₁ b₂ : BΓ, ⁅b₁.val, b₂.val⁆ ∈ ZBΓ := by
      intro b₁ b₂
      have h1 : ⁅b₁.val, b₂.val⁆ ∈ AΓ := by
        have hk_eq : k - 1 + 1 = k := by omega
        change ⁅b₁.val, b₂.val⁆ ∈ Subgroup.derivedSeries Γ k
        rw [← hk_eq, Subgroup.derivedSeries_succ]
        exact Subgroup.commutator_mem_commutator b₁.property b₂.property
      have h2 : ⁅b₁.val, b₂.val⁆ ∈ BΓ :=
        Subgroup.derivedSeries_antitone Γ (by omega) h1
      refine ⟨⟨⁅b₁.val, b₂.val⁆, h2⟩, ?_, rfl⟩
      rw [SetLike.mem_coe, Subgroup.mem_center_iff]
      intro c
      apply Subtype.ext
      apply Subtype.ext
      obtain ⟨lam, hlam⟩ := hA_nsc (⁅b₁.val, b₂.val⁆ : Γ).val ⟨⁅b₁.val, b₂.val⁆, h1, rfl⟩
      ext v
      change c.val.val ((⁅b₁.val, b₂.val⁆ : Γ).val v) = (⁅b₁.val, b₂.val⁆ : Γ).val (c.val.val v)
      rw [hlam v, hlam (c.val.val v), map_smul]
    let Φ_map : BΓ → (T → μd) := fun b t ↦ (hcomm_root b.val t.val (hB_comm_ZB b t.val)).choose
    have hΦ_spec : ∀ (b : BΓ) (t : T) (v : V),
        (⁅b.val, t.val.val⁆ : Γ).val v = (Φ_map b t).val • v :=
      fun b t ↦ (hcomm_root b.val t.val (hB_comm_ZB b t.val)).choose_spec
    have hΦ_eq_iff : ∀ (b₁ b₂ : BΓ), Φ_map b₁ = Φ_map b₂ ↔ b₁⁻¹ * b₂ ∈ Subgroup.center BΓ := by
      intro b₁ b₂
      have hmul_comm : ∀ (x y : BΓ) (t : T),
          (Φ_map (x * y) t).val = (Φ_map x t).val * (Φ_map y t).val := by
        intro x y t
        refine scalar_unique fun v ↦ ?_
        have h1 : (⁅(x * y).val, t.val.val⁆ : Γ) =
          x.val * ⁅y.val, t.val.val⁆ * x.val⁻¹ * ⁅x.val, t.val.val⁆ :=
          commutatorElement_mul_left_eq_conj_mul x.val y.val t.val.val
        have h2 : (⁅(x * y).val, t.val.val⁆ : Γ).val v =
            x.val.val ((⁅y.val, t.val.val⁆ : Γ).val (x.val⁻¹.val ((⁅x.val,
              t.val.val⁆ : Γ).val v))) := by
          rw [h1]; rfl
        rw [← hΦ_spec (x * y) t v, h2, hΦ_spec x t v, map_smul, map_smul, map_smul, hΦ_spec y t,
          map_smul]
        have hxx : x.val.val (x.val⁻¹.val v) = v := x.val.val.apply_symm_apply v
        rw [hxx, smul_smul]
      constructor
      · intro heq
        rw [Subgroup.mem_center_iff]
        intro c
        have hcomm_c := comm_of_comm_T (b₁⁻¹ * b₂).val (fun t ht ↦ by
          have h1 : (Φ_map (b₁ * (b₁⁻¹ * b₂)) ⟨t, ht⟩).val =
              (Φ_map b₁ ⟨t, ht⟩).val * (Φ_map (b₁⁻¹ * b₂) ⟨t, ht⟩).val :=
            hmul_comm b₁ (b₁⁻¹ * b₂) ⟨t, ht⟩
          rw [mul_inv_cancel_left] at h1
          have h2 : (Φ_map b₂ ⟨t, ht⟩).val = (Φ_map b₁ ⟨t, ht⟩).val :=
            congrArg (fun f : T → μd ↦ (f ⟨t, ht⟩).val) heq.symm
          rw [h2] at h1
          have hne0 : (Φ_map b₁ ⟨t, ht⟩).val ≠ 0 := by
            intro hz
            have hpow : (Φ_map b₁ ⟨t, ht⟩).val ^ d = 1 := (Φ_map b₁ ⟨t, ht⟩).property
            rw [hz, zero_pow hd_pos.ne'] at hpow
            exact zero_ne_one hpow
          have hone : (Φ_map (b₁⁻¹ * b₂) ⟨t, ht⟩).val = 1 :=
            mul_left_cancel₀ hne0 (h1.symm.trans (mul_one _).symm)
          have htriv : (⁅(b₁⁻¹ * b₂).val, t.val⁆ : Γ) = 1 := by
            ext v
            rw [hΦ_spec (b₁⁻¹ * b₂) ⟨t, ht⟩ v, hone, one_smul]; rfl
          exact commutatorElement_eq_one_iff_mul_comm.mp htriv) c
        exact Subtype.ext hcomm_c.symm
      · intro hmem
        ext t
        have hcomm : (b₁⁻¹ * b₂).val * t.val.val = t.val.val * (b₁⁻¹ * b₂).val :=
          congrArg Subtype.val (Subgroup.mem_center_iff.mp hmem t.val).symm
        have htriv : (⁅(b₁⁻¹ * b₂).val, t.val.val⁆ : Γ) = 1 :=
          commutatorElement_eq_one_iff_mul_comm.mpr hcomm
        have hone : (Φ_map (b₁⁻¹ * b₂) t).val = 1 := scalar_unique fun v ↦ by
          rw [← hΦ_spec (b₁⁻¹ * b₂) t v, htriv]; simp
        have h1 := hmul_comm b₁ (b₁⁻¹ * b₂) t
        rw [mul_inv_cancel_left, hone, mul_one] at h1
        exact h1.symm
    have hBQ_fin : Finite (BΓ ⧸ Subgroup.center BΓ) := by
      let ψQ : BΓ ⧸ Subgroup.center BΓ → (T → μd) :=
        Quotient.lift Φ_map fun b₁ b₂ h ↦ by
          have hrel : b₁⁻¹ * b₂ ∈ Subgroup.center BΓ := QuotientGroup.leftRel_apply.mp h
          exact (hΦ_eq_iff b₁ b₂).mpr hrel
      have hψQ_inj : Function.Injective ψQ := by
        intro q₁ q₂ h
        obtain ⟨b₁, rfl⟩ := QuotientGroup.mk_surjective q₁
        obtain ⟨b₂, rfl⟩ := QuotientGroup.mk_surjective q₂
        rw [QuotientGroup.eq]
        exact (hΦ_eq_iff b₁ b₂).mp h
      exact Finite.of_injective ψQ hψQ_inj
    -- Step 2: Kernel KΓ of Γ → MulAut (BΓ ⧸ center BΓ) has finite index in Γ!
    let conjBQ : Γ →* MulAut (BΓ ⧸ Subgroup.center BΓ) := conjQuotAut BΓ
    have hAut_fin : Finite (MulAut (BΓ ⧸ Subgroup.center BΓ)) :=
      Finite.of_injective (fun e ↦ e.toEquiv) fun _ _ h ↦ MulEquiv.ext (Equiv.congr_fun h)
    let KΓ : Subgroup Γ := conjBQ.ker
    have hKΓ_fi : KΓ.FiniteIndex := by
      have : Finite (Γ ⧸ KΓ) :=
        Finite.of_injective (QuotientGroup.kerLift conjBQ) (QuotientGroup.kerLift_injective conjBQ)
      exact Subgroup.finiteIndex_of_finite_quotient
    -- Step 3: For g ∈ KΓ and b ∈ BΓ, ⁅g, b⁆ ∈ ZBΓ, so g ↦ (t ↦ scalar([g, t])) gives finite-index
    -- LΓ ≤ KΓ centralizing ALL of BΓ!
    have hKΓ_comm_ZB : ∀ (g : KΓ) (b : BΓ), ⁅g.val, b.val⁆ ∈ ZBΓ := by
      intro g b
      have hfix : conjBQ g.val (QuotientGroup.mk b) = QuotientGroup.mk b :=
        MulEquiv.congr_fun g.property (QuotientGroup.mk b)
      change QuotientGroup.mk (⟨g.val * b.val * g.val⁻¹,
        hBΓ_norm.conj_mem b.val b.property g.val⟩ : BΓ) =
        QuotientGroup.mk b at hfix
      rw [QuotientGroup.eq] at hfix
      have hinv := (Subgroup.center BΓ).inv_mem hfix
      let x : BΓ := ⟨g.val * b.val * g.val⁻¹, hBΓ_norm.conj_mem b.val b.property g.val⟩
      have hx : x * b⁻¹ ∈ Subgroup.center BΓ := by
        have hconj : b * (x⁻¹ * b)⁻¹ * b⁻¹ ∈ Subgroup.center BΓ :=
          (inferInstance : (Subgroup.center BΓ).Normal).conj_mem _ hinv b
        have heq : x * b⁻¹ = b * (x⁻¹ * b)⁻¹ * b⁻¹ := by group
        rw [heq]; exact hconj
      exact ⟨x * b⁻¹, hx, rfl⟩
    let Ψ_map : KΓ → (T → μd) := fun g t ↦ (hcomm_root g.val t.val (hKΓ_comm_ZB g t.val)).choose
    have hΨ_spec : ∀ (g : KΓ) (t : T) (v : V),
        (⁅g.val, t.val.val⁆ : Γ).val v = (Ψ_map g t).val • v :=
      fun g t ↦ (hcomm_root g.val t.val (hKΓ_comm_ZB g t.val)).choose_spec
    have hΨ_mul : ∀ (g₁ g₂ : KΓ) (t : T),
        (Ψ_map (g₁ * g₂) t).val = (Ψ_map g₁ t).val * (Ψ_map g₂ t).val := by
      intro g₁ g₂ t
      refine scalar_unique fun v ↦ ?_
      have h1 : (⁅(g₁ * g₂).val, t.val.val⁆ : Γ) =
          g₁.val * ⁅g₂.val, t.val.val⁆ * g₁.val⁻¹ * ⁅g₁.val, t.val.val⁆ :=
        commutatorElement_mul_left_eq_conj_mul g₁.val g₂.val t.val.val
      have h2 : (⁅(g₁ * g₂).val, t.val.val⁆ : Γ).val v =
          g₁.val.val ((⁅g₂.val, t.val.val⁆ : Γ).val (g₁.val⁻¹.val ((⁅g₁.val,
            t.val.val⁆ : Γ).val v))) := by
        rw [h1]; rfl
      rw [← hΨ_spec (g₁ * g₂) t v, h2, hΨ_spec g₁ t v, map_smul, map_smul, map_smul, hΨ_spec g₂ t,
        map_smul]
      have hgg : g₁.val.val (g₁.val⁻¹.val v) = v := g₁.val.val.apply_symm_apply v
      rw [hgg, smul_smul]
    let L_in_K : Subgroup KΓ :=
      { carrier := {g : KΓ | ∀ t : T, (Ψ_map g t).val = 1}
        one_mem' := fun t ↦ scalar_unique fun v ↦ by rw [← hΨ_spec 1 t v]; simp
        mul_mem' := fun {a b} ha hb t ↦ by rw [hΨ_mul, ha t, hb t, mul_one]
        inv_mem' := fun {a} ha t ↦ by
          have h1 := hΨ_mul a a⁻¹ t
          rw [mul_inv_cancel, ha t, one_mul] at h1
          have h2 : (Ψ_map 1 t).val = 1 := scalar_unique fun v ↦ by rw [← hΨ_spec 1 t v]; simp
          exact h1.symm.trans h2 }
    have hL_in_K_fi : L_in_K.FiniteIndex := by
      let ψL : KΓ ⧸ L_in_K → (T → μd) :=
        Quotient.lift Ψ_map fun g₁ g₂ h ↦ by
          have hrel : g₁⁻¹ * g₂ ∈ L_in_K := QuotientGroup.leftRel_apply.mp h
          ext t
          have h1 := hΨ_mul g₁ (g₁⁻¹ * g₂) t
          rw [mul_inv_cancel_left, hrel t, mul_one] at h1
          exact h1.symm
      have hψL_inj : Function.Injective ψL := by
        intro q₁ q₂ h
        obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
        obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
        rw [QuotientGroup.eq]
        intro t
        have h1 := hΨ_mul g₁ (g₁⁻¹ * g₂) t
        rw [mul_inv_cancel_left] at h1
        have h2 : (Ψ_map g₂ t).val = (Ψ_map g₁ t).val :=
          congrArg (fun f : T → μd ↦ (f t).val) h.symm
        rw [h2] at h1
        have hne0 : (Ψ_map g₁ t).val ≠ 0 := by
          intro hz
          have hpow : (Ψ_map g₁ t).val ^ d = 1 := (Ψ_map g₁ t).property
          rw [hz, zero_pow hd_pos.ne'] at hpow
          exact zero_ne_one hpow
        exact mul_left_cancel₀ hne0 (h1.symm.trans (mul_one _).symm)
      have : Finite (KΓ ⧸ L_in_K) := Finite.of_injective ψL hψL_inj
      exact Subgroup.finiteIndex_of_finite_quotient
    let LΓ : Subgroup Γ := L_in_K.map KΓ.subtype
    have hLΓ_fi : LΓ.FiniteIndex := by
      have hLle : LΓ ≤ KΓ := by rintro _ ⟨x, _, rfl⟩; exact x.property
      have hrel : LΓ.relIndex KΓ ≠ 0 := by
        change (LΓ.subgroupOf KΓ).index ≠ 0
        have heq : LΓ.subgroupOf KΓ = L_in_K := by
          ext ⟨g, hg⟩
          simp only [Subgroup.mem_subgroupOf, LΓ, Subgroup.mem_map, Subgroup.coe_subtype]
          constructor
          · rintro ⟨x, hx, hxe⟩
            have hxeq : x = ⟨g, hg⟩ := Subtype.ext hxe
            exact hxeq ▸ hx
          · intro h; exact ⟨⟨g, hg⟩, h, rfl⟩
        rw [heq]; exact Subgroup.index_ne_zero
      have hidx : LΓ.index ≠ 0 := by
        rw [← Subgroup.relIndex_mul_index hLle]
        exact mul_ne_zero hrel Subgroup.index_ne_zero
      exact ⟨hidx⟩
    let L : Subgroup (V ≃ₗ[ℂ] V) := LΓ.map Γ.subtype
    have hLle : L ≤ Γ := by rintro _ ⟨x, _, rfl⟩; exact x.property
    have hLsub : L.subgroupOf Γ = LΓ := by
      ext ⟨g, hg⟩
      simp only [Subgroup.mem_subgroupOf, L, Subgroup.mem_map, Subgroup.coe_subtype]
      constructor
      · rintro ⟨x, hx, hxe⟩
        have hxeq : x = ⟨g, hg⟩ := Subtype.ext hxe
        exact hxeq ▸ hx
      · intro h; exact ⟨⟨g, hg⟩, h, rfl⟩
    -- L commutes with every b ∈ BΓ!
    have hL_comm_B : ∀ g ∈ L, ∀ b : BΓ, g * b.val.val = b.val.val * g := by
      rintro _ ⟨_, ⟨g, hgL, rfl⟩, rfl⟩ b
      have hcomm := comm_of_comm_T g.val (fun t ht ↦ by
        have htriv : (⁅g.val, t.val⁆ : Γ) = 1 := by
          ext v; rw [hΨ_spec g ⟨t, ht⟩ v, hgL ⟨t, ht⟩, one_smul]; rfl
        exact commutatorElement_eq_one_iff_mul_comm.mp htriv) b
      exact congrArg Subtype.val hcomm
    -- L cannot be irreducible on V (else by Schur's lemma BΓ is scalar, contradicting
    -- [BΓ, BΓ] ≠ ⊥).
    by_cases hLred : ∃ U : Submodule ℂ V, U ≠ ⊥ ∧ U ≠ ⊤ ∧ ∀ g ∈ L, ∀ u ∈ U, g u ∈ U
    · exact handle_reducible L hLle (hLsub ▸ hLΓ_fi) hLred
    · exfalso
      have hLirr : ∀ W : Submodule ℂ V, (∀ g ∈ L, ∀ v ∈ W, g v ∈ W) → W = ⊥ ∨ W = ⊤ := by
        intro W hW
        by_contra h; push Not at h; exact hLred ⟨W, h.1, h.2, hW⟩
      have hB_sc : ∀ b : BΓ, ∃ c : ℂ, ∀ v : V, b.val.val v = c • v := fun b ↦
        exists_scalar_of_commute_irreducible L hLirr b.val.val.toLinearMap fun g hg v ↦
          LinearEquiv.congr_fun (hL_comm_B g hg b) v
      have hA_bot : AΓ = ⊥ := by
        have hk_eq : k - 1 + 1 = k := by omega
        change Subgroup.derivedSeries Γ k = ⊥
        rw [← hk_eq, Subgroup.derivedSeries_succ, eq_bot_iff, Subgroup.commutator_le]
        intro x hx y hy
        obtain ⟨cx, hcx⟩ := hB_sc ⟨x, hx⟩
        obtain ⟨cy, hcy⟩ := hB_sc ⟨y, hy⟩
        rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
        ext v
        change x.val (y.val v) = y.val (x.val v)
        rw [hcx, hcy, hcx, hcy, smul_smul, smul_smul, mul_comm]
      exact hk_ne hA_bot

end MalcevLinear

end PaperLib
