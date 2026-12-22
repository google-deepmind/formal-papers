module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.CurveBombieriBound
public import Mathlib.FieldTheory.Normal.Closure
public import TauCeti.FieldTheory.FunctionField.Consequences.GenusZero
public import TauCeti.FieldTheory.FunctionField.ConstantField
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
public import TauCeti.FieldTheory.FunctionField.SeparablyGenerated
import TauCeti.FieldTheory.FunctionField.Place.Extension.Independence

/-!
# The Riemann Hypothesis for Function Fields over Finite Fields (Bombieri–Weil)

This module proves the Riemann Hypothesis for algebraic function fields `F / k` over a finite
exact constant field `k` ($q = |k|$) using `CurveBombieriBound` and `CurveZetaEuler`:

* `TauCeti.galois_twist_lower_bound`: Bombieri's Galois-twist lower bound on $N_1(F' / k')$ for
  a Galois tower $k' \subseteq K' \subseteq F' \subseteq E'$ with $g(K') = 0$ and $|k'| = r^2$.
* `TauCeti.norm_eq_inv_sqrt_of_aeval_zetaPolynomial_eq_zero`: every complex root $t$ of
  $L_{F/k}(T)$ satisfies $\|t\| = |k|^{-1/2}$.
* `TauCeti.norm_eq_sqrt_of_mem_reciprocalRoots`: every reciprocal root $\alpha$ of $L_{F/k}(T)$
  satisfies $\|\alpha\| = \sqrt{|k|}$.
-/

@[expose] public section

open Polynomial
open scoped BigOperators IntermediateField TensorProduct

namespace TauCeti

/-! ### 1. Bombieri's Galois-twist lower bound -/

section GaloisTwist

/-- Transport of `Gal(L / k')` and `Gal(E' / K')` along a tensor-product isomorphism
`e_tens : L ⊗[k'] E' ≃ₐ[L] E'_N`. -/
private lemma constantExtension_lift_actions
    {k' K' E' L E'_N : Type*} [Field k'] [Field K'] [Field E'] [Field L] [Field E'_N]
    [Algebra k' K'] [Algebra k' E'] [Algebra K' E'] [IsScalarTower k' K' E']
    [Algebra k' L] [Algebra k' E'_N] [Algebra L E'_N] [Algebra E' E'_N]
    [IsScalarTower k' L E'_N]
    (e_tens : L ⊗[k'] E' ≃ₐ[L] E'_N)
    (he_tens : ∀ a x, e_tens (a ⊗ₜ[k'] x) = algebraMap L E'_N a * algebraMap E' E'_N x) :
    ∃ (liftL : (L ≃ₐ[k'] L) →* (E'_N ≃ₐ[k'] E'_N))
      (liftE : (E' ≃ₐ[K'] E') →* (E'_N ≃ₐ[k'] E'_N)),
      (∀ σ a, liftL σ (algebraMap L E'_N a) = algebraMap L E'_N (σ a)) ∧
      (∀ σ x, liftL σ (algebraMap E' E'_N x) = algebraMap E' E'_N x) ∧
      (∀ τ a, liftE τ (algebraMap L E'_N a) = algebraMap L E'_N a) ∧
      (∀ τ x, liftE τ (algebraMap E' E'_N x) = algebraMap E' E'_N (τ x)) ∧
      (∀ τ σ, Commute (liftE τ) (liftL σ)) := by
  let e₀ : L ⊗[k'] E' ≃ₐ[k'] E'_N := e_tens.restrictScalars k'
  have he₀_tmul (a : L) (x : E') :
      e₀ (a ⊗ₜ[k'] x) = algebraMap L E'_N a * algebraMap E' E'_N x := he_tens a x
  let liftL : (L ≃ₐ[k'] L) →* (E'_N ≃ₐ[k'] E'_N) :=
    { toFun := fun σ ↦
        (e₀.symm.trans
          (Algebra.TensorProduct.congr σ (AlgEquiv.refl : E' ≃ₐ[k'] E'))).trans e₀
      map_one' := by
        ext y
        obtain ⟨t, rfl⟩ := e₀.surjective y
        simp only [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, AlgEquiv.one_apply]
        congr 1
        induction t using TensorProduct.inductionOn with
        | tmul a x => simp
        | add u v hu hv => simp [map_add, hu, hv]
      map_mul' := fun σ₁ σ₂ ↦ by
        ext y
        obtain ⟨t, rfl⟩ := e₀.surjective y
        simp only [AlgEquiv.trans_apply, AlgEquiv.mul_apply, AlgEquiv.symm_apply_apply]
        congr 1
        induction t using TensorProduct.inductionOn with
        | tmul a x => simp
        | add u v hu hv => simp [map_add, hu, hv] }
  let liftE : (E' ≃ₐ[K'] E') →* (E'_N ≃ₐ[k'] E'_N) :=
    { toFun := fun τ ↦
        (e₀.symm.trans (Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[k'] L)
          (τ.restrictScalars k'))).trans e₀
      map_one' := by
        ext y
        obtain ⟨t, rfl⟩ := e₀.surjective y
        simp only [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, AlgEquiv.one_apply]
        congr 1
        induction t using TensorProduct.inductionOn with
        | tmul a x => simp
        | add u v hu hv => simp [map_add, hu, hv]
      map_mul' := fun τ₁ τ₂ ↦ by
        ext y
        obtain ⟨t, rfl⟩ := e₀.surjective y
        simp only [AlgEquiv.trans_apply, AlgEquiv.mul_apply, AlgEquiv.symm_apply_apply]
        congr 1
        induction t using TensorProduct.inductionOn with
        | tmul a x => simp
        | add u v hu hv => simp [map_add, hu, hv] }
  have hliftL_tmul (σ : L ≃ₐ[k'] L) (a : L) (x : E') :
      liftL σ (e₀ (a ⊗ₜ[k'] x)) = e₀ (σ a ⊗ₜ[k'] x) := by
    simp [liftL]
  have hliftE_tmul (τ : E' ≃ₐ[K'] E') (a : L) (x : E') :
      liftE τ (e₀ (a ⊗ₜ[k'] x)) = e₀ (a ⊗ₜ[k'] τ x) := by
    simp [liftE]
  refine ⟨liftL, liftE, ?_, ?_, ?_, ?_, ?_⟩
  · intro σ a
    have h1 : algebraMap L E'_N a = e₀ (a ⊗ₜ[k'] 1) := by rw [he₀_tmul, map_one, mul_one]
    have h2 : algebraMap L E'_N (σ a) = e₀ (σ a ⊗ₜ[k'] 1) := by
      rw [he₀_tmul, map_one, mul_one]
    rw [h1, hliftL_tmul, h2]
  · intro σ x
    have h1 : algebraMap E' E'_N x = e₀ (1 ⊗ₜ[k'] x) := by rw [he₀_tmul, map_one, one_mul]
    rw [h1, hliftL_tmul, map_one]
  · intro τ a
    have h1 : algebraMap L E'_N a = e₀ (a ⊗ₜ[k'] 1) := by rw [he₀_tmul, map_one, mul_one]
    rw [h1, hliftE_tmul, map_one]
  · intro τ x
    have h1 : algebraMap E' E'_N x = e₀ (1 ⊗ₜ[k'] x) := by rw [he₀_tmul, map_one, one_mul]
    have h2 : algebraMap E' E'_N (τ x) = e₀ (1 ⊗ₜ[k'] τ x) := by
      rw [he₀_tmul, map_one, one_mul]
    rw [h1, hliftE_tmul, h2]
  · intro τ σ
    change liftE τ * liftL σ = liftL σ * liftE τ
    ext y
    obtain ⟨t, rfl⟩ := e₀.surjective y
    induction t using TensorProduct.inductionOn with
    | tmul a x => simp only [AlgEquiv.mul_apply, hliftL_tmul, hliftE_tmul]
    | add u v hu hv =>
      simp only [map_add, AlgEquiv.mul_apply] at hu hv ⊢
      rw [hu, hv]

/-- Fibre properties over an unramified rational place `v` of `K' / k'` in the degree-`N`
constant extension `E'_N = E' · L`: the fibre `Φ v` has cardinality `N`, consists solely of
degree-`1` places of `E'_N / L`, and each `P_N ∈ Φ v` is fixed by a unique twisted Frobenius
`στ τ`. -/
private lemma galois_twist_fibre_props
    {k' K' E' L E'_N : Type*} [Field k'] [Finite k'] [Field K'] [Field E'] [Field L] [Field E'_N]
    [Algebra k' K'] [Algebra k' E'] [Algebra K' E'] [IsScalarTower k' K' E']
    [Algebra k' L] [Algebra k' E'_N] [Algebra L E'_N] [Algebra E' E'_N] [Algebra K' E'_N]
    [IsScalarTower k' L E'_N] [IsScalarTower k' E' E'_N]
    [IsScalarTower k' K' E'_N] [IsScalarTower K' E' E'_N]
    [FiniteDimensional K' E'] [IsGalois K' E']
    [FiniteDimensional k' L] [Normal k' L] [FiniteDimensional E' E'_N]
    [Algebra.IsIntegral K' E'_N]
    (hK' : IsFunctionField k' K') (hE' : IsFunctionField k' E')
    (hexK' : IsIntegrallyClosedIn k' K') (hexE' : IsIntegrallyClosedIn k' E')
    (hsplitL : Polynomial.IsSplittingField k' L (X ^ (Nat.card k' ^ Module.finrank K' E') - X))
    (hcompE : constantCompositum E' L E'_N = ⊤)
    (hrankL : Module.finrank k' L = Module.finrank K' E')
    (hrankE_N : Module.finrank E' E'_N = Module.finrank K' E')
    (φ : L ≃ₐ[k'] L)
    (liftL : (L ≃ₐ[k'] L) →* (E'_N ≃ₐ[k'] E'_N))
    (liftE : (E' ≃ₐ[K'] E') →* (E'_N ≃ₐ[k'] E'_N))
    (hliftL_L : ∀ σ a, liftL σ (algebraMap L E'_N a) = algebraMap L E'_N (σ a))
    (hliftL_E : ∀ σ x, liftL σ (algebraMap E' E'_N x) = algebraMap E' E'_N x)
    (hliftE_L : ∀ τ a, liftE τ (algebraMap L E'_N a) = algebraMap L E'_N a)
    (hliftE_E : ∀ τ x, liftE τ (algebraMap E' E'_N x) = algebraMap E' E'_N (τ x))
    (ρ : (E' ≃ₐ[K'] E') → ((L ≃ₐ[k'] L) →* (E'_N ≃ₐ[k'] E'_N)))
    (hρ_φ : ∀ τ, ρ τ φ = liftE τ * liftL φ)
    (hρ_semi : ∀ τ σ a, ρ τ σ (algebraMap L E'_N a) = algebraMap L E'_N (σ a))
    {v : Place k' K'} (hv1 : v.degree = 1)
    (hv_unram : ∀ P' : Place k' E', P'.restrict k' K' = v → Place.ramificationIdx K' P' = 1) :
    let Φv := {P_N : Place L E'_N | P_N.restrict k' K' = v}
    let στ := fun τ ↦
      Place.equivOfRingEquiv φ.toRingEquiv (ρ τ φ).toRingEquiv (hρ_semi τ φ)
    Φv.Finite ∧ Φv.ncard = Module.finrank K' E' ∧
      (∀ P_N ∈ Φv, P_N.degree = 1) ∧
      (∀ P_N ∈ Φv, ∃! τ : E' ≃ₐ[K'] E', στ τ P_N = P_N) := by
  classical
  set N : ℕ := Module.finrank K' E'
  have hN_pos : 0 < N := Module.finrank_pos
  have _ : Algebra.IsSeparable k' L := inferInstance
  have _ : FiniteDimensional K' E'_N := Module.Finite.trans E' E'_N
  set K'_N : IntermediateField K' E'_N := constantCompositum K' L E'_N
  let _ : Algebra L K'_N := constantCompositumAlgebra K' L E'_N
  have _ : IsScalarTower L K'_N E'_N := isScalarTower_constantCompositum K' L E'_N
  have _ : IsScalarTower k' L K'_N := isScalarTower_base_constantCompositum k' K' L E'_N
  have _ : IsScalarTower k' K' K'_N := IntermediateField.isScalarTower K'_N
  have hcompK : constantCompositum K' L K'_N = ⊤ :=
    (constantCompositum_eq_top_iff K' L E'_N K'_N).mpr rfl
  have _ : FiniteDimensional K' K'_N :=
    finiteDimensional_of_constantCompositum_eq_top (k := k') hcompK
  have _ : FiniteDimensional K'_N E'_N := Module.Finite.of_restrictScalars_finite K' K'_N E'_N
  have hrankK_N : Module.finrank K' K'_N = N := by
    have := finrank_constantCompositum_eq_finrank_of_isSeparable (k := k') K' L K'_N hexK'
    rwa [hcompK, IntermediateField.finrank_top', hrankL] at this
  have hrank_E_over_KN : Module.finrank K'_N E'_N = N := by
    have h1 := Module.finrank_mul_finrank K' E' E'_N
    have h2 := Module.finrank_mul_finrank K' K'_N E'_N
    rw [hrankE_N] at h1
    rw [hrankK_N] at h2
    exact Nat.eq_of_mul_eq_mul_left hN_pos (by rw [h2, ← h1])
  have hliftE_KN (τ : E' ≃ₐ[K'] E') (z : K'_N) : liftE τ (z : E'_N) = (z : E'_N) := by
    have hK'_fix (c : K') : liftE τ (algebraMap K' E'_N c) = algebraMap K' E'_N c := by
      rw [IsScalarTower.algebraMap_apply K' E' E'_N, hliftE_E, AlgEquiv.commutes]
    let S_fix : IntermediateField K' E'_N :=
      { carrier := {w : E'_N | liftE τ w = w}
        mul_mem' := fun ha hb ↦ by
          simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [map_mul, ha, hb]
        one_mem' := by simp
        add_mem' := fun ha hb ↦ by
          simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [map_add, ha, hb]
        zero_mem' := by simp
        inv_mem' := fun _ ha ↦ by simp only [Set.mem_ofPred_eq] at ha ⊢; rw [map_inv₀, ha]
        algebraMap_mem' := hK'_fix }
    have hK_le : K'_N ≤ S_fix :=
      (constantCompositum_le_iff K' L E'_N).mpr fun a ↦ hliftE_L τ a
    exact hK_le z.property
  let liftE_KN : (E' ≃ₐ[K'] E') →* (E'_N ≃ₐ[K'_N] E'_N) :=
    { toFun := fun τ ↦ AlgEquiv.ofCommutes (liftE τ).toRingEquiv (fun z ↦ hliftE_KN τ z)
      map_one' := by ext y; simp
      map_mul' := fun τ₁ τ₂ ↦ by ext y; simp }
  have hliftE_KN_inj : Function.Injective liftE_KN := by
    intro τ₁ τ₂ h
    ext x
    apply (algebraMap E' E'_N).injective
    have h1 := congrArg (fun g : E'_N ≃ₐ[K'_N] E'_N ↦ g (algebraMap E' E'_N x)) h
    change liftE τ₁ (algebraMap E' E'_N x) = liftE τ₂ (algebraMap E' E'_N x) at h1
    rwa [hliftE_E, hliftE_E] at h1
  have hcard_G : Nat.card (E' ≃ₐ[K'] E') = N := IsGalois.card_aut_eq_finrank K' E'
  have hcard_KN : Nat.card (E'_N ≃ₐ[K'_N] E'_N) = N := by
    have hle1 : N ≤ Nat.card (E'_N ≃ₐ[K'_N] E'_N) := by
      rw [← hcard_G]; exact Nat.card_le_card_of_injective liftE_KN hliftE_KN_inj
    have hle2 : Nat.card (E'_N ≃ₐ[K'_N] E'_N) ≤ N := by
      rw [← hrank_E_over_KN]
      calc Nat.card (E'_N ≃ₐ[K'_N] E'_N)
          ≤ Nat.card (E'_N →ₐ[K'_N] E'_N) :=
            Nat.card_le_card_of_injective AlgEquiv.toAlgHom AlgEquiv.coe_toAlgHom_injective
        _ = Fintype.card (E'_N →ₐ[K'_N] E'_N) := Nat.card_eq_fintype_card
        _ ≤ Module.finrank K'_N E'_N := AlgHom.card_le
    omega
  have _ : IsGalois K'_N E'_N := IsGalois.of_card_aut_eq_finrank K'_N E'_N
    (by rw [hcard_KN, hrank_E_over_KN])
  have hliftE_KN_surj : Function.Surjective liftE_KN :=
    (finite_bijective_of_injective_of_natCard_eq hliftE_KN_inj (hcard_G.trans hcard_KN.symm)).2
  set Φv : Set (Place L E'_N) := {P_N : Place L E'_N | P_N.restrict k' K' = v}
  set στ := fun τ ↦
    Place.equivOfRingEquiv φ.toRingEquiv (ρ τ φ).toRingEquiv (hρ_semi τ φ)
  obtain ⟨v_N, hv_N_res, hv_N_uniq⟩ :=
    Place.existsUnique_restrict_eq_of_degree_eq_one_of_constantCompositum_eq_top hK' hcompK hv1
  have hΦ_eq_KN : Φv = {P_N : Place L E'_N | P_N.restrict L K'_N = v_N} := by
    ext P_N
    simp only [Φv, Set.mem_ofPred_eq]
    constructor
    · intro hres
      refine hv_N_uniq (P_N.restrict L K'_N) ?_
      change (P_N.restrict L K'_N).restrict k' K' = v
      rw [Place.restrict_restrict, hres]
    · intro hres
      rw [← hv_N_res, ← hres, Place.restrict_restrict]
  have hΦ_fin : Φv.Finite := by
    rw [hΦ_eq_KN]
    exact Place.finite_setOf_restrict_eq L K'_N v_N
  have hdeg1 (P_N : Place L E'_N) (hP : P_N ∈ Φv) : P_N.degree = 1 := by
    set P' : Place k' E' := P_N.restrict k' E'
    have hP'_res : P'.restrict k' K' = v := by rw [Place.restrict_restrict]; exact hP
    have he1 : Place.ramificationIdx K' P' = 1 := hv_unram P' hP'_res
    have hfund :=
      Place.ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank (k := k') (F := K') P'
    have hf_eq : Place.relativeDegree k' K' P' = P'.degree := by
      have := Place.degree_eq_degree_restrict_mul_relativeDegree k' K' P'
      rw [hP'_res, hv1, one_mul] at this
      exact this.symm
    rw [he1, one_mul, hf_eq] at hfund
    have hdvd : P'.degree ∣ N := ⟨_, hfund.symm.trans (mul_comm _ _)⟩
    exact (degree_eq_one_iff_restrict_degree_dvd hE' hexE' hN_pos hsplitL hcompE P_N).mpr hdvd
  have hΦ_card : Φv.ncard = N := by
    obtain ⟨P'₀, hP'₀⟩ := Place.restrict_surjective (k := k') (F := K') hE' v
    dsimp only at hP'₀
    have he1 : Place.ramificationIdx K' P'₀ = 1 := hv_unram P'₀ hP'₀
    have hfund :=
      Place.ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank (k := k') (F := K') P'₀
    have hP'₀_deg : P'₀.degree = Place.relativeDegree k' K' P'₀ := by
      have := Place.degree_eq_degree_restrict_mul_relativeDegree k' K' P'₀
      rw [hP'₀, hv1, one_mul] at this
      exact this
    set fibE := {P' : Place k' E' | P'.restrict k' K' = v}
    have hfibE_fin : fibE.Finite := Place.finite_setOf_restrict_eq k' K' v
    have hfibE_card : fibE.ncard * P'₀.degree = N := by
      have h1 : {Q : Place k' E' | Q.restrict k' K' = P'₀.restrict k' K'} = fibE := by
        simp [fibE, hP'₀]
      rw [h1, he1, one_mul, ← hP'₀_deg] at hfund
      exact hfund
    have hdeg_const (P' : Place k' E') (hP' : P' ∈ fibE) : P'.degree = P'₀.degree := by
      have hrel :=
        Place.relativeDegree_eq_of_restrict_eq (k := k') (F := K') (hP'.trans hP'₀.symm)
      have h1 := Place.degree_eq_degree_restrict_mul_relativeDegree k' K' P'
      rw [hP', hv1, one_mul, hrel, ← hP'₀_deg] at h1
      exact h1
    have hfib_over_P' (P' : Place k' E') (hP' : P' ∈ fibE) :
        {P_N : Place L E'_N | P_N.restrict k' E' = P'}.ncard = P'.degree := by
      have hfinP' := Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top hE' hcompE P'
      have hsum := Place.finsum_degree_restrict_eq_degree_of_constantCompositum_eq_top
        hE' hexE' hcompE P'
      rw [finsum_mem_eq_finite_toFinset_sum _ hfinP'] at hsum
      rw [Set.ncard_eq_toFinset_card _ hfinP', ← hsum, Finset.card_eq_sum_ones]
      refine Finset.sum_congr rfl fun P_N hPN ↦ ?_
      have hres' : P_N.restrict k' E' = P' := hfinP'.mem_toFinset.mp hPN
      have hPN_in : P_N ∈ Φv := by
        change P_N.restrict k' K' = v
        have hres_eq : P_N.restrict k' K' = (P_N.restrict k' E').restrict k' K' :=
          (Place.restrict_restrict P_N).symm
        rw [hres_eq, hres', hP']
      exact (hdeg1 P_N hPN_in).symm
    rw [Set.ncard_eq_toFinset_card _ hfibE_fin] at hfibE_card
    rw [Set.ncard_eq_toFinset_card _ hΦ_fin]
    have hbi : hΦ_fin.toFinset.card =
        ∑ P' ∈ hfibE_fin.toFinset,
          (hΦ_fin.toFinset.filter fun P_N ↦ P_N.restrict k' E' = P').card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext P_N
        simp only [Finset.mem_biUnion, Finset.mem_filter, Set.Finite.mem_toFinset,
          Set.mem_ofPred_eq, fibE, Φv]
        constructor
        · intro h; exact ⟨P_N.restrict k' E', by rw [Place.restrict_restrict]; exact h, h, rfl⟩
        · rintro ⟨_, _, h, _⟩; exact h
      · intro P₁ _ P₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro P_N h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hbi]
    have hterm_eq : ∀ P' ∈ hfibE_fin.toFinset,
        (hΦ_fin.toFinset.filter fun P_N ↦ P_N.restrict k' E' = P').card = P'₀.degree := by
      intro P' hP'
      have hP'm : P' ∈ fibE := hfibE_fin.mem_toFinset.mp hP'
      have hfinP' := Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top hE' hcompE P'
      have hset :
          hΦ_fin.toFinset.filter (fun P_N ↦ P_N.restrict k' E' = P') = hfinP'.toFinset := by
        ext P_N
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Φv]
        refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
        have hres_eq : P_N.restrict k' K' = (P_N.restrict k' E').restrict k' K' :=
          (Place.restrict_restrict P_N).symm
        rw [hres_eq, h, hP'm]
      rw [hset, ← Set.ncard_eq_toFinset_card _ hfinP', hfib_over_P' P' hP'm, hdeg_const P' hP'm]
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, smul_eq_mul, hfibE_card]
  refine ⟨hΦ_fin, hΦ_card, hdeg1, fun P_N hPN ↦ ?_⟩
  set σ₀ := Place.equivOfRingEquiv φ.toRingEquiv (liftL φ).toRingEquiv (hliftL_L φ)
  have hσ₀_mem : σ₀ P_N ∈ Φv := by
    change (σ₀ P_N).restrict k' K' = v
    have hres : (σ₀ P_N).restrict k' K' = P_N.restrict k' K' := by
      refine (Place.restrict_eq_iff_integers_le k' K' (σ₀ P_N) (P_N.restrict k' K')).mpr ?_
      intro x hx
      have hx' : algebraMap K' E'_N x ∈ P_N.integers :=
        (Place.mem_integers_restrict_iff k' K' P_N x).mp hx
      rw [Place.mem_integers_iff, Place.valuation_equivOfRingEquiv]
      have hfix : (liftL φ).symm (algebraMap K' E'_N x) = algebraMap K' E'_N x := by
        apply (liftL φ).injective
        rw [(liftL φ).apply_symm_apply, IsScalarTower.algebraMap_apply K' E' E'_N, hliftL_E]
      change P_N.valuation ((liftL φ).symm (algebraMap K' E'_N x)) ≤ 1
      rw [hfix]
      exact P_N.mem_integers_iff.mp hx'
    exact hres.trans hPN
  have hστ_eq (τ : E' ≃ₐ[K'] E') (Q : Place L E'_N) :
      στ τ Q = (liftE_KN τ) • (σ₀ Q) := by
    apply Place.ext
    apply Valuation.ext
    intro z
    rw [Place.valuation_smul, Place.valuation_equivOfRingEquiv, Place.valuation_equivOfRingEquiv]
    congr 1
    change (ρ τ φ).symm z = (liftL φ).symm ((liftE_KN τ).symm z)
    apply (ρ τ φ).injective
    rw [(ρ τ φ).apply_symm_apply, hρ_φ τ, AlgEquiv.mul_apply, (liftL φ).apply_symm_apply]
    symm
    change liftE_KN τ ((liftE_KN τ).symm z) = z
    exact (liftE_KN τ).apply_symm_apply z
  let orb : (E' ≃ₐ[K'] E') → hΦ_fin.toFinset := fun τ ↦
    ⟨liftE_KN τ • (σ₀ P_N), hΦ_fin.mem_toFinset.mpr (by
      rw [hΦ_eq_KN] at hσ₀_mem ⊢
      change (liftE_KN τ • (σ₀ P_N)).restrict L K'_N = v_N
      rw [Place.restrict_smul]
      exact hσ₀_mem)⟩
  have horb_surj : Function.Surjective orb := by
    rintro ⟨Q, hQ⟩
    have hQ_KN : Q.restrict L K'_N = (σ₀ P_N).restrict L K'_N := by
      have h1 := hΦ_eq_KN ▸ hΦ_fin.mem_toFinset.mp hQ
      have h2 := hΦ_eq_KN ▸ hσ₀_mem
      exact h1.trans h2.symm
    obtain ⟨g, hg⟩ := (Place.restrict_eq_iff_exists_smul_eq (k := L) (F := K'_N)).mp hQ_KN.symm
    obtain ⟨τ, rfl⟩ := hliftE_KN_surj g
    exact ⟨τ, Subtype.ext hg⟩
  have hcard_orb : Nat.card (E' ≃ₐ[K'] E') = Nat.card hΦ_fin.toFinset := by
    rw [hcard_G, Nat.card_eq_fintype_card, Fintype.card_coe,
      ← Set.ncard_eq_toFinset_card _ hΦ_fin, hΦ_card]
  have horb_bij : Function.Bijective orb :=
    finite_bijective_of_surjective_of_natCard_eq horb_surj hcard_orb
  obtain ⟨τ₀, hτ₀⟩ := horb_bij.2 ⟨P_N, hΦ_fin.mem_toFinset.mpr hPN⟩
  have hτ₀_val : liftE_KN τ₀ • σ₀ P_N = P_N := congrArg Subtype.val hτ₀
  refine ⟨τ₀, ?_, fun τ hτ ↦ ?_⟩
  · change στ τ₀ P_N = P_N
    rw [hστ_eq τ₀ P_N, hτ₀_val]
  · change στ τ P_N = P_N at hτ
    apply horb_bij.1
    apply Subtype.ext
    change liftE_KN τ • σ₀ P_N = liftE_KN τ₀ • σ₀ P_N
    rw [← hστ_eq τ P_N, hτ, hτ₀_val]

/-- Bounding the contribution of the subgroup `H = Gal(E' / F')` inside `G = Gal(E' / K')`:
every place `P_N ∈ Φ_U` fixed by some `στ τ` (`τ ∈ H`) restricts to a rational place of
`F' / k'`, and at most `M = [E' : F']` places of `E'_N / L` lie over each such rational place. -/
private lemma galois_twist_H_sum_le
    {k' K' F' E' L E'_N : Type*} [Field k'] [Finite k'] [Field K'] [Field F'] [Field E']
    [Field L] [Field E'_N]
    [Algebra k' F']
    [Algebra K' F'] [Algebra K' E'] [Algebra F' E']
    [IsScalarTower K' F' E']
    [Algebra k' L] [Algebra k' E'_N] [Algebra L E'_N]
    [Algebra E' E'_N] [Algebra F' E'_N]
    [IsScalarTower k' L E'_N]
    [IsScalarTower k' F' E'_N] [IsScalarTower F' E' E'_N]
    [FiniteDimensional K' E']
    [FiniteDimensional k' L] [Normal k' L] [FiniteDimensional E' E'_N]
    [DecidableEq (Place L E'_N)]
    (hF' : IsFunctionField k' F') (hE'_N : IsFunctionField L E'_N)
    (hexF' : IsIntegrallyClosedIn k' F') (hex_N : IsIntegrallyClosedIn L E'_N)
    (hrankL : Module.finrank k' L = Module.finrank K' E')
    (hrankE_N : Module.finrank E' E'_N = Module.finrank K' E')
    (φ : L ≃ₐ[k'] L) (hφ_gen : ∀ σ : L ≃ₐ[k'] L, ∃ m : ℕ, σ = φ ^ m)
    (liftL : (L ≃ₐ[k'] L) →* (E'_N ≃ₐ[k'] E'_N))
    (liftE : (E' ≃ₐ[K'] E') →* (E'_N ≃ₐ[k'] E'_N))
    (hliftL_E : ∀ σ x, liftL σ (algebraMap E' E'_N x) = algebraMap E' E'_N x)
    (hliftE_E : ∀ τ x, liftE τ (algebraMap E' E'_N x) = algebraMap E' E'_N (τ x))
    (ρ : (E' ≃ₐ[K'] E') → ((L ≃ₐ[k'] L) →* (E'_N ≃ₐ[k'] E'_N)))
    (hρ_φ : ∀ τ, ρ τ φ = liftE τ * liftL φ)
    (hρ_semi : ∀ τ σ a, ρ τ σ (algebraMap L E'_N a) = algebraMap L E'_N (σ a))
    (Φ_U : Finset (Place L E'_N))
    (hdeg1 : ∀ P_N ∈ Φ_U, P_N.degree = 1)
    (huniq_fix : ∀ P_N ∈ Φ_U, ∀ τ₁ τ₂ : E' ≃ₐ[K'] E',
      Place.equivOfRingEquiv φ.toRingEquiv (ρ τ₁ φ).toRingEquiv (hρ_semi τ₁ φ) P_N =
        P_N →
      Place.equivOfRingEquiv φ.toRingEquiv (ρ τ₂ φ).toRingEquiv (hρ_semi τ₂ φ) P_N =
        P_N →
      τ₁ = τ₂)
    (H : Finset (E' ≃ₐ[K'] E'))
    (hH_fix : ∀ τ ∈ H, ∀ x : F', τ (algebraMap F' E' x) = algebraMap F' E' x) :
    let στ := fun τ ↦
      Place.equivOfRingEquiv φ.toRingEquiv (ρ τ φ).toRingEquiv (hρ_semi τ φ)
    ∑ τ ∈ H, (Φ_U.filter fun P_N ↦ στ τ P_N = P_N).card ≤
      Module.finrank F' E' * rationalPlaceCount k' F' := by
  classical
  set N : ℕ := Module.finrank K' E'
  set M : ℕ := Module.finrank F' E'
  have hN_pos : 0 < N := Module.finrank_pos
  have _ : Algebra.IsSeparable k' L := inferInstance
  have _ : FiniteDimensional F' E' := Module.Finite.of_restrictScalars_finite K' F' E'
  have _ : FiniteDimensional F' E'_N := Module.Finite.trans E' E'_N
  set F'_N : IntermediateField F' E'_N := constantCompositum F' L E'_N
  let _ : Algebra L F'_N := constantCompositumAlgebra F' L E'_N
  have _ : IsScalarTower L F'_N E'_N := isScalarTower_constantCompositum F' L E'_N
  have _ : IsScalarTower k' L F'_N := isScalarTower_base_constantCompositum k' F' L E'_N
  have _ : IsScalarTower k' F' F'_N := IntermediateField.isScalarTower F'_N
  have hcompF : constantCompositum F' L F'_N = ⊤ :=
    (constantCompositum_eq_top_iff F' L E'_N F'_N).mpr rfl
  have _ : FiniteDimensional F' F'_N :=
    finiteDimensional_of_constantCompositum_eq_top (k := k') hcompF
  have _ : FiniteDimensional F'_N E'_N := Module.Finite.of_restrictScalars_finite F' F'_N E'_N
  have hrankF_N : Module.finrank F' F'_N = N := by
    have := finrank_constantCompositum_eq_finrank_of_isSeparable (k := k') F' L F'_N hexF'
    rwa [hcompF, IntermediateField.finrank_top', hrankL] at this
  have hrank_E_over_FN : Module.finrank F'_N E'_N = M := by
    have h1 := Module.finrank_mul_finrank F' E' E'_N
    have h2 := Module.finrank_mul_finrank F' F'_N E'_N
    rw [hrankE_N] at h1
    rw [hrankF_N] at h2
    exact Nat.eq_of_mul_eq_mul_left hN_pos (by rw [h2, ← h1, mul_comm])
  set στ := fun τ ↦
    Place.equivOfRingEquiv φ.toRingEquiv (ρ τ φ).toRingEquiv (hρ_semi τ φ)
  set Φ_H : Finset (Place L E'_N) :=
    H.biUnion fun τ ↦ Φ_U.filter fun P_N ↦ στ τ P_N = P_N
  have hsum_eq_ΦH :
      ∑ τ ∈ H, (Φ_U.filter fun P_N ↦ στ τ P_N = P_N).card = Φ_H.card := by
    symm
    refine Finset.card_biUnion fun τ₁ _ τ₂ _ hne ↦ ?_
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro P_N h1 h2
    exact hne (huniq_fix P_N (Finset.mem_filter.mp h1).1 τ₁ τ₂
      (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)
  dsimp only
  rw [hsum_eq_ΦH]
  have hfinF' := finite_setOf_degree_eq_one hF'
  have hres_F' (P_N : Place L E'_N) (hP : P_N ∈ Φ_H) : (P_N.restrict k' F').degree = 1 := by
    obtain ⟨τ, hτH, hP_filt⟩ := Finset.mem_biUnion.mp hP
    obtain ⟨hP_U, hfix⟩ := Finset.mem_filter.mp hP_filt
    have hP1 : P_N.degree = 1 := hdeg1 P_N hP_U
    set Eτ := IntermediateField.fixedField (ρ τ).range
    have _ : Finite (ρ τ).range := Set.Finite.to_subtype (Set.finite_range (ρ τ))
    have hcomp_τ : constantCompositum Eτ L E'_N = ⊤ :=
      GaloisDescent.constantCompositum_fixedField_eq_top (hρ_semi τ)
    have _ : FiniteDimensional Eτ E'_N :=
      finiteDimensional_of_constantCompositum_eq_top (k := k') hcomp_τ
    have _ : Algebra.IsIntegral Eτ E'_N := Algebra.IsIntegral.of_finite Eτ E'_N
    have hQ1 : (P_N.restrict k' Eτ).degree = 1 :=
      ((rationalPlaceCount_fixedField_eq_card_fixed hE'_N hex_N φ hφ_gen (ρ τ)
        (hρ_semi τ)).2 P_N hP1).mpr hfix
    have hF'_le : ∀ x : F', algebraMap F' E'_N x ∈ Eτ := by
      intro x
      rw [IntermediateField.mem_fixedField_iff]
      rintro _ ⟨σ, rfl⟩
      obtain ⟨m, rfl⟩ := hφ_gen σ
      rw [map_pow, hρ_φ τ]
      have hstep : (liftE τ * liftL φ) (algebraMap F' E'_N x) = algebraMap F' E'_N x := by
        rw [AlgEquiv.mul_apply, IsScalarTower.algebraMap_apply F' E' E'_N, hliftL_E, hliftE_E,
          hH_fix τ hτH x]
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hstep]
    let _ : Algebra F' Eτ := ((algebraMap F' E'_N).codRestrict Eτ hF'_le).toAlgebra
    have _ : IsScalarTower k' F' Eτ := IsScalarTower.of_algebraMap_eq fun c ↦ Subtype.ext (by
      simp [RingHom.algebraMap_toAlgebra, IsScalarTower.algebraMap_apply k' F' E'_N])
    have _ : IsScalarTower F' Eτ E'_N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have _ : FiniteDimensional F' Eτ := Module.Finite.left F' Eτ E'_N
    have _ : Algebra.IsIntegral F' Eτ := Algebra.IsIntegral.of_finite F' Eτ
    have hres_eq : (P_N.restrict k' Eτ).restrict k' F' = P_N.restrict k' F' :=
      Place.restrict_restrict P_N
    have hdeg := Place.degree_eq_degree_restrict_mul_relativeDegree k' F' (P_N.restrict k' Eτ)
    rw [hQ1, hres_eq] at hdeg
    have hpos := Place.one_le_relativeDegree k' F' (P_N.restrict k' Eτ)
    have hpos2 := (P_N.restrict k' F').one_le_degree_of_isFunctionField hF'
    nlinarith
  have hcard_F' : rationalPlaceCount k' F' = hfinF'.toFinset.card := by
    rw [rationalPlaceCount_def, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfinF']
  rw [hcard_F']
  have hbi_F : Φ_H.card =
      ∑ P_F ∈ hfinF'.toFinset, (Φ_H.filter fun P_N ↦ P_N.restrict k' F' = P_F).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext P_N
      simp only [Finset.mem_biUnion, Finset.mem_filter, Set.Finite.mem_toFinset,
        Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨P_N.restrict k' F', hres_F' P_N h, h, rfl⟩,
        fun ⟨_, _, h, _⟩ ↦ h⟩
    · intro P₁ _ P₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro P_N h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hbi_F]
  calc ∑ P_F ∈ hfinF'.toFinset, (Φ_H.filter fun P_N ↦ P_N.restrict k' F' = P_F).card
      ≤ ∑ _P_F ∈ hfinF'.toFinset, M := by
        refine Finset.sum_le_sum fun P_F hPF ↦ ?_
        have hPF1 : P_F.degree = 1 := hfinF'.mem_toFinset.mp hPF
        obtain ⟨P_FN, -, hPFN_uniq⟩ :=
          Place.existsUnique_restrict_eq_of_degree_eq_one_of_constantCompositum_eq_top
            hF' hcompF hPF1
        set t := Φ_H.filter fun P_N ↦ P_N.restrict k' F' = P_F
        have ht : ∀ P_N ∈ t, P_N.restrict L F'_N = P_FN := fun P_N hPN ↦
          hPFN_uniq (P_N.restrict L F'_N) (by
            change (P_N.restrict L F'_N).restrict k' F' = P_F
            rw [Place.restrict_restrict]; exact (Finset.mem_filter.mp hPN).2)
        have hsum_le := Place.sum_ramificationIdx_mul_relativeDegree_le_finrank L F'_N P_FN t ht
        rw [hrank_E_over_FN] at hsum_le
        calc t.card
            = ∑ _P_N ∈ t, 1 := by simp
          _ ≤ ∑ P_N ∈ t,
                Place.ramificationIdx F'_N P_N * Place.relativeDegree L F'_N P_N := by
              refine Finset.sum_le_sum fun P_N _ ↦ ?_
              have h1 := Place.ramificationIdx_pos (F := F'_N) P_N
              have h2 := Place.one_le_relativeDegree L F'_N P_N
              nlinarith
          _ ≤ M := hsum_le
    _ = M * hfinF'.toFinset.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Bombieri upper bound applied to the fixed field `E'_N^{ρ(Gal(L/k'))}` of a semilinear Galois
twist `ρ_τ : Gal(L/k') →* Gal(E'_N/k')`. Factored with abstract field types to keep unification
fast. -/
private lemma galois_twist_fixedField_bound
    {k' L E'_N : Type*} [Field k'] [Finite k'] [Field L] [Field E'_N]
    [Algebra k' L] [Algebra k' E'_N] [Algebra L E'_N] [IsScalarTower k' L E'_N]
    [FiniteDimensional k' L] [Normal k' L] [Finite L]
    (hE'_N : IsFunctionField L E'_N) (hex_N : IsIntegrallyClosedIn L E'_N)
    {r gE : ℕ} (hcard : Nat.card k' = r ^ 2) (hgE : genus L E'_N = gE) (hr : 2 * gE + 1 < r)
    (φ : L ≃ₐ[k'] L) (hφ_gen : ∀ σ : L ≃ₐ[k'] L, ∃ m : ℕ, σ = φ ^ m)
    (ρ_τ : (L ≃ₐ[k'] L) →* (E'_N ≃ₐ[k'] E'_N))
    (hsemi : ∀ σ a, ρ_τ σ (algebraMap L E'_N a) = algebraMap L E'_N (σ a)) :
    Nat.card {P_N : Place L E'_N | P_N.degree = 1 ∧
      Place.equivOfRingEquiv φ.toRingEquiv (ρ_τ φ).toRingEquiv (hsemi φ) P_N = P_N} ≤
        r ^ 2 + (3 * gE + 1) * r + 2 * gE := by
  classical
  set Eτ := IntermediateField.fixedField ρ_τ.range
  have hcomp_τ : constantCompositum Eτ L E'_N = ⊤ :=
    GaloisDescent.constantCompositum_fixedField_eq_top hsemi
  have hex_τ : IsIntegrallyClosedIn k' Eτ :=
    GaloisDescent.isIntegrallyClosedIn_fixedField hsemi hex_N
  have _ : Finite ρ_τ.range := Set.Finite.to_subtype (Set.finite_range ρ_τ)
  have hEτ : IsFunctionField k' Eτ := hE'_N.of_finiteDimensional.fixedField ρ_τ.range
  have hg_τ : genus k' Eτ = gE := by
    have := genus_eq_genus_of_constantCompositum_eq_top hEτ hex_τ hcomp_τ
    omega
  have hcnt := (rationalPlaceCount_fixedField_eq_card_fixed hE'_N hex_N φ hφ_gen ρ_τ hsemi).1
  rw [← hcnt]
  have hb := rationalPlaceCount_le_of_card_eq_sq hEτ hex_τ hcard (by rwa [hg_τ])
  rwa [hg_τ] at hb

/-- Counting assembly for Bombieri's Galois-twist lower bound, parameterized by abstract field types
`L` and `E'_N` and an opaque semilinear twist family `ρ` so kernel typechecking stays fast. -/
private lemma galois_twist_combine
    {k' K' F' E' L E'_N : Type*} [Field k'] [Finite k'] [Field K'] [Field F'] [Field E']
    [Field L] [Field E'_N]
    [Algebra k' K'] [Algebra k' F'] [Algebra k' E']
    [Algebra K' F'] [Algebra K' E'] [Algebra F' E']
    [IsScalarTower k' K' E'] [IsScalarTower K' F' E']
    [Algebra k' L] [Algebra k' E'_N] [Algebra L E'_N]
    [Algebra E' E'_N] [Algebra F' E'_N] [Algebra K' E'_N]
    [IsScalarTower k' L E'_N] [IsScalarTower k' E' E'_N]
    [IsScalarTower k' F' E'_N] [IsScalarTower F' E' E'_N]
    [IsScalarTower k' K' E'_N] [IsScalarTower K' E' E'_N]
    [FiniteDimensional K' E'] [IsGalois K' E']
    [FiniteDimensional k' L] [Normal k' L] [Finite L]
    [FiniteDimensional E' E'_N] [Algebra.IsIntegral K' E'_N]
    (hK' : IsFunctionField k' K') (hF' : IsFunctionField k' F') (hE' : IsFunctionField k' E')
    (hE'_N : IsFunctionField L E'_N)
    (hexK' : IsIntegrallyClosedIn k' K') (hexF' : IsIntegrallyClosedIn k' F')
    (hexE' : IsIntegrallyClosedIn k' E') (hex_N : IsIntegrallyClosedIn L E'_N)
    {r : ℕ} (hcard : Nat.card k' = r ^ 2) (hr : 2 * genus k' E' + 1 < r)
    (hgK' : genus k' K' = 0) (hNK' : r ^ 2 ≤ rationalPlaceCount k' K')
    (hgE_N : genus L E'_N = genus k' E')
    (hsplitL : Polynomial.IsSplittingField k' L (X ^ (Nat.card k' ^ Module.finrank K' E') - X))
    (hcompE : constantCompositum E' L E'_N = ⊤)
    (hrankL : Module.finrank k' L = Module.finrank K' E')
    (hrankE_N : Module.finrank E' E'_N = Module.finrank K' E')
    (φ : L ≃ₐ[k'] L) (hφ_gen : ∀ σ : L ≃ₐ[k'] L, ∃ m : ℕ, σ = φ ^ m)
    (liftL : (L ≃ₐ[k'] L) →* (E'_N ≃ₐ[k'] E'_N))
    (liftE : (E' ≃ₐ[K'] E') →* (E'_N ≃ₐ[k'] E'_N))
    (hliftL_L : ∀ σ a, liftL σ (algebraMap L E'_N a) = algebraMap L E'_N (σ a))
    (hliftL_E : ∀ σ x, liftL σ (algebraMap E' E'_N x) = algebraMap E' E'_N x)
    (hliftE_L : ∀ τ a, liftE τ (algebraMap L E'_N a) = algebraMap L E'_N a)
    (hliftE_E : ∀ τ x, liftE τ (algebraMap E' E'_N x) = algebraMap E' E'_N (τ x))
    (ρ : (E' ≃ₐ[K'] E') → ((L ≃ₐ[k'] L) →* (E'_N ≃ₐ[k'] E'_N)))
    (hρ_φ : ∀ τ, ρ τ φ = liftE τ * liftL φ)
    (hρ_semi : ∀ τ σ a, ρ τ σ (algebraMap L E'_N a) = algebraMap L E'_N (σ a)) :
    (r ^ 2 : ℤ) -
        ((Module.finrank K' E' *
            (3 * genus k' E' + 2 * Module.finrank K' E' + 3) : ℕ) : ℤ) * r ≤
      (rationalPlaceCount k' F' : ℤ) := by
  classical
  set N : ℕ := Module.finrank K' E'
  set gE : ℕ := genus k' E'
  have _ : FiniteDimensional K' F' := Module.Finite.left K' F' E'
  have _ : FiniteDimensional F' E' := Module.Finite.of_restrictScalars_finite K' F' E'
  have _ : IsGalois F' E' := IsGalois.tower_top_of_isGalois K' F' E'
  set M : ℕ := Module.finrank F' E'
  have hM_pos : 0 < M := Module.finrank_pos
  have hM_le_N : M ≤ N := by
    have hmul := Module.finrank_mul_finrank K' F' E'
    have h1 : 0 < Module.finrank K' F' := Module.finrank_pos
    nlinarith
  let στ := fun τ ↦
    Place.equivOfRingEquiv φ.toRingEquiv (ρ τ φ).toRingEquiv (hρ_semi τ φ)
  have htwist_bound (τ : E' ≃ₐ[K'] E') :
      Nat.card {P_N : Place L E'_N | P_N.degree = 1 ∧ στ τ P_N = P_N} ≤
        r ^ 2 + (3 * gE + 1) * r + 2 * gE :=
    galois_twist_fixedField_bound hE'_N hex_N hcard hgE_N hr φ hφ_gen (ρ τ) (hρ_semi τ)
  set U : Set (Place k' K') :=
    {v : Place k' K' | v.degree = 1 ∧
      ∀ P' : Place k' E', P'.restrict k' K' = v → Place.ramificationIdx K' P' = 1}
  obtain ⟨hU_fin, hU_card⟩ := card_unramified_rationalPlaces_ge hK' hE' hexK' hexE' hgK' hNK'
  have hΦ_props (v : Place k' K') (hv : v ∈ U) :=
    galois_twist_fibre_props hK' hE' hexK' hexE' hsplitL hcompE hrankL hrankE_N φ liftL liftE
      hliftL_L hliftL_E hliftE_L hliftE_E ρ hρ_φ hρ_semi hv.1 hv.2
  set Φ_U : Set (Place L E'_N) := {P_N : Place L E'_N | P_N.restrict k' K' ∈ U}
  have hΦ_U_fin : Φ_U.Finite := by
    have heq : Φ_U = ⋃ v ∈ U, {P_N : Place L E'_N | P_N.restrict k' K' = v} := by
      ext P_N; simp [Φ_U]
    rw [heq]
    exact hU_fin.biUnion fun v hv ↦ (hΦ_props v hv).1
  have hΦ_U_card : hΦ_U_fin.toFinset.card = N * hU_fin.toFinset.card := by
    have hbi : hΦ_U_fin.toFinset.card =
        ∑ v ∈ hU_fin.toFinset,
          (hΦ_U_fin.toFinset.filter fun P_N ↦ P_N.restrict k' K' = v).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext P_N
        simp only [Finset.mem_biUnion, Finset.mem_filter, Set.Finite.mem_toFinset,
          Set.mem_ofPred_eq, Φ_U]
        exact ⟨fun h ↦ ⟨P_N.restrict k' K', h, h, rfl⟩, fun ⟨_, _, h, _⟩ ↦ h⟩
      · intro v₁ _ v₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro P_N h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hbi]
    have hterm (v : Place k' K') (hv : v ∈ hU_fin.toFinset) :
        (hΦ_U_fin.toFinset.filter fun P_N ↦ P_N.restrict k' K' = v).card = N := by
      have hvU : v ∈ U := hU_fin.mem_toFinset.mp hv
      have hfinv := (hΦ_props v hvU).1
      have hset :
          hΦ_U_fin.toFinset.filter (fun P_N ↦ P_N.restrict k' K' = v) = hfinv.toFinset := by
        ext P_N
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Φ_U]
        exact ⟨And.right, fun h ↦ ⟨h.symm ▸ hvU, h⟩⟩
      rw [hset, ← Set.ncard_eq_toFinset_card _ hfinv, (hΦ_props v hvU).2.1]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  have _ : Fintype (E' ≃ₐ[K'] E') := Fintype.ofFinite _
  set N_U : (E' ≃ₐ[K'] E') → ℕ := fun τ ↦
    (hΦ_U_fin.toFinset.filter fun P_N ↦ στ τ P_N = P_N).card
  have huniq_fix (P_N : Place L E'_N) (hP : P_N ∈ hΦ_U_fin.toFinset)
      (τ₁ τ₂ : E' ≃ₐ[K'] E') (h1 : στ τ₁ P_N = P_N) (h2 : στ τ₂ P_N = P_N) :
      τ₁ = τ₂ := by
    have hUmem : P_N.restrict k' K' ∈ U := hΦ_U_fin.mem_toFinset.mp hP
    obtain ⟨τ₀, -, huniq⟩ := (hΦ_props _ hUmem).2.2.2 P_N rfl
    exact (huniq τ₁ h1).trans (huniq τ₂ h2).symm
  have hsum_G : ∑ τ : E' ≃ₐ[K'] E', N_U τ = hΦ_U_fin.toFinset.card := by
    have hbi : hΦ_U_fin.toFinset =
        Finset.univ.biUnion (fun τ : E' ≃ₐ[K'] E' ↦
          hΦ_U_fin.toFinset.filter fun P_N ↦ στ τ P_N = P_N) := by
      ext P_N
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
        Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Φ_U]
      refine ⟨fun h ↦ ?_, fun ⟨_, h, _⟩ ↦ h⟩
      obtain ⟨τ, hτ, -⟩ := (hΦ_props _ h).2.2.2 P_N rfl
      exact ⟨τ, h, hτ⟩
    conv_rhs => rw [hbi]
    rw [Finset.card_biUnion]
    intro τ₁ _ τ₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro P_N h1 h2
    exact hne (huniq_fix P_N (Finset.mem_filter.mp h1).1 τ₁ τ₂
      (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)
  have hN_U_le (τ : E' ≃ₐ[K'] E') : N_U τ ≤ r ^ 2 + (3 * gE + 1) * r + 2 * gE := by
    have hfin_fix : {P_N : Place L E'_N | P_N.degree = 1 ∧ στ τ P_N = P_N}.Finite :=
      (finite_setOf_degree_eq_one hE'_N).subset fun _ h ↦ h.1
    have hsub :
        (hΦ_U_fin.toFinset.filter fun P_N ↦ στ τ P_N = P_N) ⊆ hfin_fix.toFinset := by
      intro P_N hP
      rw [Finset.mem_filter] at hP
      have hUmem : P_N.restrict k' K' ∈ U := hΦ_U_fin.mem_toFinset.mp hP.1
      exact hfin_fix.mem_toFinset.mpr ⟨(hΦ_props _ hUmem).2.2.1 P_N rfl, hP.2⟩
    calc N_U τ
        ≤ hfin_fix.toFinset.card := Finset.card_le_card hsub
      _ = Nat.card {P_N : Place L E'_N | P_N.degree = 1 ∧ στ τ P_N = P_N} := by
          rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin_fix]
      _ ≤ r ^ 2 + (3 * gE + 1) * r + 2 * gE := htwist_bound τ
  set H : Finset (E' ≃ₐ[K'] E') :=
    Finset.univ.filter fun τ ↦ ∀ x : F', τ (algebraMap F' E' x) = algebraMap F' E' x
  have hH_card : H.card = M := by
    let eH : (E' ≃ₐ[F'] E') → H := fun g ↦
      ⟨g.restrictScalars K',
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x ↦ g.commutes x⟩⟩
    have hbij : Function.Bijective eH := by
      constructor
      · intro g₁ g₂ h; ext y; exact congrArg (fun u : H ↦ u.val y) h
      · intro ⟨τ, hτ⟩
        refine ⟨AlgEquiv.ofCommutes τ.toRingEquiv (Finset.mem_filter.mp hτ).2,
          Subtype.ext (AlgEquiv.ext fun _ ↦ rfl)⟩
    have hcard_H := Nat.card_congr (Equiv.ofBijective eH hbij)
    rw [IsGalois.card_aut_eq_finrank F' E'] at hcard_H
    simpa using hcard_H.symm
  have hsum_H_le : ∑ τ ∈ H, N_U τ ≤ M * rationalPlaceCount k' F' :=
    galois_twist_H_sum_le hF' hE'_N hexF' hex_N hrankL hrankE_N φ hφ_gen liftL liftE
      hliftL_E hliftE_E ρ hρ_φ hρ_semi hΦ_U_fin.toFinset
      (fun P_N hP ↦ (hΦ_props _ (hΦ_U_fin.mem_toFinset.mp hP)).2.2.1 P_N rfl)
      huniq_fix H (fun _ hτ ↦ (Finset.mem_filter.mp hτ).2)
  have hsum_compl_le :
      ∑ τ ∈ Hᶜ, N_U τ ≤ (N - M) * (r ^ 2 + (3 * gE + 1) * r + 2 * gE) := by
    have hHc_card : Hᶜ.card = N - M := by
      have h1 := Finset.card_add_card_compl H
      have h2 : Fintype.card (E' ≃ₐ[K'] E') = N := by
        rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank K' E']
      rw [hH_card, h2] at h1
      omega
    calc ∑ τ ∈ Hᶜ, N_U τ
        ≤ ∑ _τ ∈ Hᶜ, (r ^ 2 + (3 * gE + 1) * r + 2 * gE) :=
          Finset.sum_le_sum fun τ _ ↦ hN_U_le τ
      _ = (N - M) * (r ^ 2 + (3 * gE + 1) * r + 2 * gE) := by
          rw [Finset.sum_const, smul_eq_mul, hHc_card]
  have hsplit_G : ∑ τ ∈ H, N_U τ + ∑ τ ∈ Hᶜ, N_U τ = N * hU_fin.toFinset.card := by
    rw [Finset.sum_add_sum_compl, hsum_G, hΦ_U_card]
  exact galois_twist_arith hM_pos hM_le_N hr hU_card hsplit_G hsum_H_le hsum_compl_le

/-- **Bombieri's Galois-twist lower bound**: for a Galois tower `k' ⊆ K' ⊆ F' ⊆ E'` of
function fields over a finite exact constant field `k'` with `|k'| = r ^ 2`, `g(K') = 0`,
`r ^ 2 ≤ N₁(K')`, and `2 * g(E') + 1 < r`, writing `N = [E' : K']` and `gE = g(E')`, we have
`r ^ 2 - N * (3 * gE + 2 * N + 3) * r ≤ N₁(F')`. -/
theorem galois_twist_lower_bound
    {k' K' F' E' : Type*} [Field k'] [Finite k'] [Field K'] [Field F'] [Field E']
    [Algebra k' K'] [Algebra k' F'] [Algebra k' E']
    [Algebra K' F'] [Algebra K' E'] [Algebra F' E']
    [IsScalarTower k' F' E']
    [IsScalarTower k' K' E'] [IsScalarTower K' F' E']
    [FiniteDimensional K' E'] [IsGalois K' E']
    (hK' : IsFunctionField k' K') (hF' : IsFunctionField k' F') (hE' : IsFunctionField k' E')
    (hexK' : IsIntegrallyClosedIn k' K') (hexF' : IsIntegrallyClosedIn k' F')
    (hexE' : IsIntegrallyClosedIn k' E')
    {r : ℕ} (hcard : Nat.card k' = r ^ 2) (hr : 2 * genus k' E' + 1 < r)
    (hgK' : genus k' K' = 0) (hNK' : r ^ 2 ≤ rationalPlaceCount k' K') :
    (r ^ 2 : ℤ) -
        ((Module.finrank K' E' *
            (3 * genus k' E' + 2 * Module.finrank K' E' + 3) : ℕ) : ℤ) * r ≤
      (rationalPlaceCount k' F' : ℤ) := by
  classical
  set N : ℕ := Module.finrank K' E'
  have hN_pos : 0 < N := Module.finrank_pos
  have _ : NeZero N := ⟨hN_pos.ne'⟩
  have _ : Fintype (E' ≃ₐ[K'] E') := Fintype.ofFinite _
  obtain ⟨E'_N, L, hfdL, hnormL, hsplitL, hcompE, -, hrankL, hex_N, hE'_N, hgE_N⟩ :=
    exists_constantExtension_of_pos hE' hexE' hN_pos
  have _ : FiniteDimensional k' L := hfdL
  have _ : Normal k' L := hnormL
  have _ : Algebra.IsSeparable k' L := inferInstance
  have _ : IsGalois k' L := ⟨⟩
  have _ : Finite L := Module.finite_of_finite k'
  have _ : FiniteDimensional E' E'_N :=
    finiteDimensional_of_constantCompositum_eq_top (k := k') hcompE
  have _ : FiniteDimensional K' E'_N := Module.Finite.trans E' E'_N
  have _ : Algebra.IsIntegral K' E'_N := Algebra.IsIntegral.of_finite K' E'_N
  let _ : Algebra F' E'_N := ((algebraMap E' E'_N).comp (algebraMap F' E')).toAlgebra
  have _ : IsScalarTower F' E' E'_N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower k' F' E'_N := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change algebraMap E' E'_N (algebraMap k' E' c) =
      algebraMap E' E'_N (algebraMap F' E' (algebraMap k' F' c))
    rw [← IsScalarTower.algebraMap_apply k' F' E']
  have _ : IsScalarTower k' K' E'_N := IsScalarTower.of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k' E' E'_N, IsScalarTower.algebraMap_apply K' E' E'_N,
      ← IsScalarTower.algebraMap_apply k' K' E']
  have _ : IsScalarTower K' F' E'_N := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change algebraMap E' E'_N (algebraMap K' E' c) =
      algebraMap E' E'_N (algebraMap F' E' (algebraMap K' F' c))
    rw [← IsScalarTower.algebraMap_apply K' F' E']
  have hrankE_N : Module.finrank E' E'_N = N := by
    have := finrank_constantCompositum_eq_finrank_of_isSeparable (k := k') E' L E'_N hexE'
    rwa [hcompE, IntermediateField.finrank_top', hrankL] at this
  let e_tens : L ⊗[k'] E' ≃ₐ[L] E'_N :=
    AlgEquiv.ofBijective _ (liftEquiv_constantExtension_bijective hexE' hcompE)
  have he_tens (a : L) (x : E') :
      e_tens (a ⊗ₜ[k'] x) = algebraMap L E'_N a * algebraMap E' E'_N x := by
    simp [e_tens, AlgHom.liftEquiv_tmul, Algebra.smul_def]
  obtain ⟨liftL, liftE, hliftL_L, hliftL_E, hliftE_L, hliftE_E, hcomm⟩ :=
    constantExtension_lift_actions (K' := K') e_tens he_tens
  obtain ⟨φ, eL, -, hφN, heL_apply, hφ_gen⟩ := exists_frobenius_galois_equiv hN_pos hsplitL
  have hpow_g (τ : E' ≃ₐ[K'] E') : (liftE τ * liftL φ) ^ N = 1 := by
    rw [(hcomm τ φ).mul_pow, ← map_pow, ← map_pow, hφN, map_one, mul_one]
    have hτN : τ ^ N = 1 := by
      have hcardG : Fintype.card (E' ≃ₐ[K'] E') = N := by
        rw [← Nat.card_eq_fintype_card]; exact IsGalois.card_aut_eq_finrank K' E'
      rw [← hcardG]; exact pow_card_eq_one
    rw [hτN, map_one]
  have hpow_mod_g (τ : E' ≃ₐ[K'] E') (k : ℕ) :
      (liftE τ * liftL φ) ^ (k % N) = (liftE τ * liftL φ) ^ k := by
    conv_rhs => rw [← Nat.div_add_mod k N, pow_add, pow_mul, hpow_g τ, one_pow, one_mul]
  let ρ : (E' ≃ₐ[K'] E') → ((L ≃ₐ[k'] L) →* (E'_N ≃ₐ[k'] E'_N)) := fun τ ↦
    MonoidHom.comp
      { toFun := fun x : Multiplicative (ZMod N) ↦
          (liftE τ * liftL φ) ^ (Multiplicative.toAdd x).val
        map_one' := by simp
        map_mul' := fun x y ↦ by simp only [toAdd_mul, ZMod.val_add, hpow_mod_g τ, pow_add] }
      eL.symm.toMonoidHom
  have hρ_φ (τ : E' ≃ₐ[K'] E') : ρ τ φ = liftE τ * liftL φ := by
    rcases eq_or_ne N 1 with hN1 | hN1
    · have hφ1 : φ = 1 := by simpa [hN1] using hφN
      have hg1 : liftE τ * liftL φ = 1 := by simpa [hN1] using hpow_g τ
      rw [hg1, hφ1, map_one]
    · have _ : Fact (1 < N) := ⟨by omega⟩
      have heL1 : eL (Multiplicative.ofAdd (1 : ZMod N)) = φ := by
        rw [heL_apply, toAdd_ofAdd, ZMod.val_one, pow_one]
      have hsymm : eL.symm φ = Multiplicative.ofAdd (1 : ZMod N) :=
        eL.symm_apply_eq.mpr heL1.symm
      change (liftE τ * liftL φ) ^ (Multiplicative.toAdd (eL.symm φ)).val = _
      rw [hsymm, toAdd_ofAdd, ZMod.val_one, pow_one]
  have hρ_semi (τ : E' ≃ₐ[K'] E') (σ : L ≃ₐ[k'] L) (a : L) :
      ρ τ σ (algebraMap L E'_N a) = algebraMap L E'_N (σ a) := by
    obtain ⟨m, rfl⟩ := hφ_gen σ
    rw [map_pow, hρ_φ τ]
    induction m generalizing a with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih]
      change liftE τ (liftL φ (algebraMap L E'_N ((φ ^ m) a))) = _
      rw [hliftL_L, hliftE_L, pow_succ', AlgEquiv.mul_apply]
  exact galois_twist_combine hK' hF' hE' hE'_N hexK' hexF' hexE' hex_N hcard hr hgK' hNK' hgE_N
    hsplitL hcompE hrankL hrankE_N φ hφ_gen liftL liftE hliftL_L hliftL_E hliftE_L hliftE_E
    ρ hρ_φ hρ_semi

end GaloisTwist

/-! ### 2. The Riemann Hypothesis for algebraic function fields over finite fields -/

section CurveRH

private lemma rationalPlaceCount_adjoin_simple
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    {x : F} (hx : Transcendental k x) :
    rationalPlaceCount k k⟮x⟯ = Nat.card k + 1 := by
  let e : RatFunc k ≃ₐ[k] k⟮x⟯ := RatFunc.algEquivOfTranscendental x hx
  let τ := Place.equivOfRingEquiv (RingEquiv.refl k) e.toRingEquiv (fun c ↦ e.commutes c)
  let e1 : {P : Place k (RatFunc k) // P.degree = 1} ≃ {P : Place k k⟮x⟯ | P.degree = 1} :=
    { toFun := fun P ↦ ⟨τ P.val, by
        exact (Place.degree_equivOfRingEquiv (RingEquiv.refl k) e.toRingEquiv
          (fun c ↦ e.commutes c) P.val).trans P.property⟩
      invFun := fun Q ↦ ⟨τ.symm Q.val, by
        have := Place.degree_equivOfRingEquiv (RingEquiv.refl k) e.toRingEquiv
          (fun c ↦ e.commutes c) (τ.symm Q.val)
        rw [Equiv.apply_symm_apply] at this
        exact this.symm.trans Q.property⟩
      left_inv := fun P ↦ Subtype.ext (τ.symm_apply_apply P.val)
      right_inv := fun Q ↦ Subtype.ext (τ.apply_symm_apply Q.val) }
  rw [rationalPlaceCount_def, ← Nat.card_congr e1,
    ← Nat.card_congr (Place.ratFuncDegreeOneEquiv k)]
  simp

private lemma isIntegrallyClosedIn_adjoin_simple
    {k F : Type*} [Field k] [Field F] [Algebra k F]
    {x : F} (hx : Transcendental k x) :
    IsIntegrallyClosedIn k k⟮x⟯ := by
  let e : RatFunc k ≃ₐ[k] k⟮x⟯ := RatFunc.algEquivOfTranscendental x hx
  refine isIntegrallyClosedIn_iff_forall_isAlgebraic.mpr fun y hy ↦ ?_
  obtain ⟨c, hc⟩ := isIntegrallyClosedIn_iff_forall_isAlgebraic.mp
    (isIntegrallyClosedIn_ratFunc (k := k)) (e.symm y) (hy.algHom e.symm.toAlgHom)
  exact ⟨c, by rw [← e.commutes c, hc, e.apply_symm_apply]⟩

private lemma isSplittingField_of_natCard_eq_pow
    {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K]
    {n : ℕ} (hn : 0 < n) (hcard : Nat.card K = Nat.card k ^ n) :
    Polynomial.IsSplittingField k K (X ^ (Nat.card k ^ n) - X) := by
  classical
  have hK_ne : Nat.card K ≠ 0 := by rw [hcard]; exact pow_ne_zero _ Finite.card_pos.ne'
  have _ : Finite K := Nat.finite_of_card_ne_zero hK_ne
  have _ : Fintype K := Fintype.ofFinite K
  set q := Nat.card k
  set f : Polynomial k := X ^ (q ^ n) - X
  have hq1 : 1 < q := Finite.one_lt_card
  have hqn1 : 1 < q ^ n := one_lt_pow₀ hq1 hn.ne'
  have hpowK (a : K) : a ^ (q ^ n) = a := by
    rw [← hcard, Nat.card_eq_fintype_card]; exact FiniteField.pow_card a
  have hfK_deg : (f.map (algebraMap k K)).natDegree = q ^ n := by
    have hlt : (X : Polynomial K).natDegree < (X ^ (q ^ n) : Polynomial K).natDegree := by
      rw [natDegree_X, natDegree_X_pow]; exact hqn1
    simp only [f, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X]
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
  have hfK_ne : f.map (algebraMap k K) ≠ 0 := by
    intro h0; have := congrArg natDegree h0; rw [hfK_deg, natDegree_zero] at this; omega
  have hroot_all (a : K) : a ∈ (f.map (algebraMap k K)).roots := by
    rw [Polynomial.mem_roots hfK_ne]
    simp [f, hpowK a]
  have hcard_roots : (f.map (algebraMap k K)).roots.card = q ^ n := by
    refine le_antisymm ((Polynomial.card_roots' _).trans_eq hfK_deg) ?_
    have hsub : (Finset.univ : Finset K) ⊆ (f.map (algebraMap k K)).roots.toFinset :=
      fun a _ ↦ Multiset.mem_toFinset.mpr (hroot_all a)
    calc q ^ n = Fintype.card K := by rw [← Nat.card_eq_fintype_card, hcard]
      _ = (Finset.univ : Finset K).card := Finset.card_univ.symm
      _ ≤ (f.map (algebraMap k K)).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ (f.map (algebraMap k K)).roots.card := Multiset.toFinset_card_le _
  have hsplits : (f.map (algebraMap k K)).Splits :=
    Polynomial.splits_iff_card_roots.mpr (hcard_roots.trans hfK_deg.symm)
  have hadj : Algebra.adjoin k (f.rootSet K) = ⊤ := by
    rw [eq_top_iff]
    intro a _
    refine Algebra.subset_adjoin ?_
    rw [Polynomial.mem_rootSet]
    exact ⟨by intro h0; apply hfK_ne; rw [h0, Polynomial.map_zero], by simp [f, hpowK a]⟩
  exact ⟨hsplits, hadj⟩

/-- Lifting a finite Galois extension `E / K` along a constant extension `E' = E · k'` over an
intermediate field `K'` containing `K` and `k'`: `E' / K'` is finite Galois of degree
`[E' : K'] ≤ [E : K]`. -/
private lemma isGalois_constantExtension_of_primitive
    {k' K K' E E' : Type*} [Field k'] [Field K] [Field K'] [Field E] [Field E']
    [Algebra K E] [Algebra K K'] [Algebra K E'] [Algebra K' E'] [Algebra E E']
    [Algebra k' K'] [Algebra k' E']
    [IsScalarTower K K' E'] [IsScalarTower K E E'] [IsScalarTower k' K' E']
    [FiniteDimensional K E] [IsGalois K E]
    (hcompE' : constantCompositum E k' E' = ⊤) :
    ∃ (_ : FiniteDimensional K' E') (_ : IsGalois K' E'),
      Module.finrank K' E' ≤ Module.finrank K E := by
  classical
  obtain ⟨α, hα_prim⟩ := Field.exists_primitive_element K E
  have hE'_eq_adj : K'⟮algebraMap E E' α⟯ = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy_comp : y ∈ constantCompositum E k' E' := by rw [hcompE']; trivial
    have hE_in : ∀ w : E, algebraMap E E' w ∈ K'⟮algebraMap E E' α⟯ := by
      intro w
      have hw : w ∈ K⟮α⟯ := by rw [hα_prim]; trivial
      have hle_w : K⟮α⟯ ≤
          (K'⟮algebraMap E E' α⟯.restrictScalars K).comap (IsScalarTower.toAlgHom K E E') := by
        refine IntermediateField.adjoin_le_iff.mpr ?_
        intro u hu; rw [Set.mem_singleton_iff] at hu; rw [hu]
        exact IntermediateField.mem_adjoin_simple_self K' (algebraMap E E' α)
      exact hle_w hw
    let S_sub : IntermediateField E E' :=
      { carrier := (K'⟮algebraMap E E' α⟯ : Set E')
        mul_mem' := mul_mem
        one_mem' := one_mem _
        add_mem' := add_mem
        zero_mem' := zero_mem _
        inv_mem' := fun _ h ↦ inv_mem h
        algebraMap_mem' := hE_in }
    have hle2 : constantCompositum E k' E' ≤ S_sub :=
      (constantCompositum_le_iff E k' E').mpr fun c ↦ by
        have h := K'⟮algebraMap E E' α⟯.algebraMap_mem (algebraMap k' K' c)
        rwa [← IsScalarTower.algebraMap_apply k' K' E'] at h
    exact hle2 hy_comp
  have hα_int_K : IsIntegral K α := IsGalois.integral K α
  have hα_sep_K : Polynomial.Separable (minpoly K α) := IsGalois.separable K α
  have hα_splits_E : ((minpoly K α).map (algebraMap K E)).Splits := IsGalois.splits K α
  have hα_int_K' : IsIntegral K' (algebraMap E E' α) :=
    (hα_int_K.map (IsScalarTower.toAlgHom K E E')).tower_top
  have hmin_dvd : minpoly K' (algebraMap E E' α) ∣ (minpoly K α).map (algebraMap K K') := by
    refine minpoly.dvd K' (algebraMap E E' α) ?_
    rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero]
  have hα_sep_K' : Polynomial.Separable (minpoly K' (algebraMap E E' α)) :=
    (hα_sep_K.map (f := algebraMap K K')).of_dvd hmin_dvd
  have hα_splits_E' : ((minpoly K' (algebraMap E E' α)).map (algebraMap K' E')).Splits := by
    have hmap_ne : ((minpoly K α).map (algebraMap K E')).Splits := by
      have : (minpoly K α).map (algebraMap K E') =
          ((minpoly K α).map (algebraMap K E)).map (algebraMap E E') := by
        rw [Polynomial.map_map, IsScalarTower.algebraMap_eq K E E']
      rw [this]
      exact hα_splits_E.map _
    have hdvd' : (minpoly K' (algebraMap E E' α)).map (algebraMap K' E') ∣
        (minpoly K α).map (algebraMap K E') := by
      have h1 := Polynomial.map_dvd (algebraMap K' E') hmin_dvd
      rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq K K' E'] at h1
    exact hmap_ne.of_dvd (Polynomial.map_ne_zero (minpoly.ne_zero hα_int_K)) hdvd'
  let eTop : K'⟮algebraMap E E' α⟯ ≃ₐ[K'] E' :=
    (IntermediateField.equivOfEq hE'_eq_adj).trans IntermediateField.topEquiv
  have hfd : FiniteDimensional K' E' := by
    have _ : FiniteDimensional K' K'⟮algebraMap E E' α⟯ :=
      IntermediateField.adjoin.finiteDimensional hα_int_K'
    exact eTop.toLinearEquiv.finiteDimensional
  have hgal : IsGalois K' E' := by
    have hadj_top : Algebra.adjoin K'
        ((minpoly K' (algebraMap E E' α)).rootSet E') = ⊤ := by
      rw [eq_top_iff]
      have hsub : Algebra.adjoin K' ({algebraMap E E' α} : Set E') = ⊤ := by
        have h1 := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
          (F := K') hα_int_K'.isAlgebraic
        rw [hE'_eq_adj] at h1
        exact h1.symm
      rw [← hsub]
      refine Algebra.adjoin_mono ?_
      rw [Set.singleton_subset_iff, Polynomial.mem_rootSet]
      exact ⟨minpoly.ne_zero hα_int_K', minpoly.aeval K' _⟩
    have hsplit_E' : Polynomial.IsSplittingField K' E' (minpoly K' (algebraMap E E' α)) :=
      ⟨hα_splits_E', hadj_top⟩
    have _ : Normal K' E' :=
      Normal.of_isSplittingField (hFEp := hsplit_E') (minpoly K' (algebraMap E E' α))
    have _ : Algebra.IsSeparable K' K'⟮algebraMap E E' α⟯ :=
      (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable K' E').mpr hα_sep_K'
    have _ : Algebra.IsSeparable K' E' := ⟨fun y ↦ by
      rw [← eTop.apply_symm_apply y, IsSeparable, minpoly.algEquiv_eq eTop]
      exact Algebra.IsSeparable.isSeparable K' (eTop.symm y)⟩
    exact ⟨⟩
  have hle : Module.finrank K' E' ≤ Module.finrank K E := by
    let eTop2 : K⟮α⟯ ≃ₐ[K] E :=
      (IntermediateField.equivOfEq hα_prim).trans IntermediateField.topEquiv
    rw [← eTop.toLinearEquiv.finrank_eq, IntermediateField.adjoin.finrank hα_int_K',
      ← eTop2.toLinearEquiv.finrank_eq, IntermediateField.adjoin.finrank hα_int_K]
    calc (minpoly K' (algebraMap E E' α)).natDegree
        ≤ ((minpoly K α).map (algebraMap K K')).natDegree :=
          Polynomial.natDegree_le_of_dvd hmin_dvd
            (Polynomial.map_ne_zero (minpoly.ne_zero hα_int_K))
      _ = (minpoly K α).natDegree :=
          Polynomial.natDegree_map_eq_of_injective (algebraMap K K').injective (minpoly K α)
  exact ⟨hfd, hgal, hle⟩

/-- Single constant-extension step for the Riemann Hypothesis: given abstract field types
`k ⊆ k₀`, `k ⊆ K ⊆ F ⊆ E` with `E / K` finite Galois, `K ⊆ k(x)`, and `E' = E · k'` a
degree-`2m` constant extension of `E / k₀`, bound `placeDegreeDivSum k F (2 * d * m)` above and
below. -/
private lemma placeDegreeDivSum_bounds_of_constantExtension
    {k k₀ k' K F E E' : Type*} [Field k] [Finite k] [Field k₀] [Field k'] [Field K]
    [Field F] [Field E] [Field E']
    [Algebra k k₀] [Algebra k F]
    [Algebra K F] [Algebra K E] [Algebra F E]
    [IsScalarTower K F E]
    [Algebra k₀ k'] [Algebra k k'] [Algebra k' E'] [Algebra E E'] [Algebra k E']
    [Algebra F E']
    [IsScalarTower k k₀ k'] [IsScalarTower k k' E']
    [IsScalarTower F E E'] [IsScalarTower k F E']
    {x : F} (hx : Transcendental k x) (hK_sub : ∀ z : K, algebraMap K F z ∈ k⟮x⟯)
    (hfdE : FiniteDimensional K E) [IsGalois K E]
    [FiniteDimensional k k₀] [FiniteDimensional k₀ k']
    (hF : IsFunctionField k F) (hexF : IsIntegrallyClosedIn k F)
    (hE' : IsFunctionField k' E') (hexE' : IsIntegrallyClosedIn k' E')
    (hcompE' : constantCompositum E k' E' = ⊤)
    {m : ℕ} (hm_pos : 0 < m)
    (hcard_k' : Nat.card k' = Nat.card k ^ (2 * Module.finrank k k₀ * m))
    (hr_gE : 2 * genus k' E' + 1 < Nat.card k ^ (Module.finrank k k₀ * m))
    (hr_gF : 2 * genus k F + 1 < Nat.card k ^ (Module.finrank k k₀ * m)) :
    let d := Module.finrank k k₀
    let r := Nat.card k ^ (d * m)
    let N₀ := Module.finrank K E
    let gE := genus k' E'
    let gF := genus k F
    (r ^ 2 : ℤ) - ((N₀ * (3 * gE + 2 * N₀ + 3) : ℕ) : ℤ) * r ≤
        (placeDegreeDivSum k F (2 * d * m) : ℤ) ∧
      placeDegreeDivSum k F (2 * d * m) ≤ r ^ 2 + (3 * gF + 1) * r + 2 * gF := by
  classical
  have _ : FiniteDimensional K E := hfdE
  set q := Nat.card k
  set d := Module.finrank k k₀
  set r := q ^ (d * m)
  set N₀ := Module.finrank K E
  set gE := genus k' E'
  set gF := genus k F
  have hd_pos : 0 < d := Module.finrank_pos
  have h2dm_pos : 0 < 2 * d * m := by positivity
  have _ : FiniteDimensional k k' := Module.Finite.trans k₀ k'
  have _ : Finite k' := Module.finite_of_finite k
  have hcard_k'_sq : Nat.card k' = r ^ 2 := by
    rw [hcard_k', show r ^ 2 = q ^ (d * m * 2) by rw [← pow_mul]]
    congr 1; ring
  have hsplit_k_k' : Polynomial.IsSplittingField k k' (X ^ (q ^ (2 * d * m)) - X) :=
    isSplittingField_of_natCard_eq_pow h2dm_pos hcard_k'
  have _ : Normal k k' :=
    Normal.of_isSplittingField (hFEp := hsplit_k_k') (X ^ (q ^ (2 * d * m)) - X)
  have _ : Algebra.IsSeparable k k' := inferInstance
  set x' : E' := algebraMap F E' x
  have hx' : Transcendental k' x' := by
    have hx_E' : Transcendental k x' :=
      (transcendental_algebraMap_iff (algebraMap F E').injective).mpr hx
    exact (Algebra.IsAlgebraic.transcendental_iff k k').mp hx_E'
  set K' : IntermediateField k' E' := k'⟮x'⟯
  set F' : IntermediateField F E' := constantCompositum F k' E'
  let _ : Algebra k' F' := constantCompositumAlgebra F k' E'
  have _ : IsScalarTower k' F' E' := isScalarTower_constantCompositum F k' E'
  have _ : IsScalarTower k k' F' := isScalarTower_base_constantCompositum k F k' E'
  have hcompF' : constantCompositum F k' F' = ⊤ :=
    (constantCompositum_eq_top_iff F k' E' F').mpr rfl
  have hF' : IsFunctionField k' F' := hF.of_constantCompositum_eq_top hcompF'
  have hexF' : IsIntegrallyClosedIn k' F' :=
    IsIntegrallyClosedIn.of_constantCompositum_eq_top (k := k) (F := F) hexF hcompF'
  have hgF' : genus k' F' = gF := genus_eq_genus_of_constantCompositum_eq_top hF hexF hcompF'
  have hNF'_eq : rationalPlaceCount k' F' = placeDegreeDivSum k F (2 * d * m) :=
    rationalPlaceCount_constantExtension hF hexF h2dm_pos hsplit_k_k' hcompF'
  have hK'_le_F' : ∀ z : K', (z : E') ∈ F' := by
    let S_F' : IntermediateField k' E' :=
      { carrier := (F' : Set E')
        mul_mem' := mul_mem
        one_mem' := one_mem _
        add_mem' := add_mem
        zero_mem' := zero_mem _
        inv_mem' := fun _ h ↦ inv_mem h
        algebraMap_mem' := fun c ↦ by
          have hc : algebraMap k' E' c = ((algebraMap k' F' c : F') : E') :=
            IsScalarTower.algebraMap_apply k' F' E' c
          rw [hc]
          exact (algebraMap k' F' c).property }
    have hle : K' ≤ S_F' := by
      refine IntermediateField.adjoin_le_iff.mpr ?_
      intro y hy; rw [Set.mem_singleton_iff] at hy; rw [hy]
      exact F'.algebraMap_mem x
    exact fun z ↦ hle z.property
  let _ : Algebra K' F' := ((algebraMap K' E').codRestrict F' hK'_le_F').toAlgebra
  have _ : IsScalarTower k' K' F' := IsScalarTower.of_algebraMap_eq fun c ↦ Subtype.ext (by
    change algebraMap k' E' c = (algebraMap K' E') (algebraMap k' K' c)
    rw [← IsScalarTower.algebraMap_apply k' K' E'])
  have _ : IsScalarTower K' F' E' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra K E' := ((algebraMap E E').comp (algebraMap K E)).toAlgebra
  have _ : IsScalarTower K E E' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower K F E' := IsScalarTower.of_algebraMap_eq fun z ↦ by
    change algebraMap E E' (algebraMap K E z) = algebraMap F E' (algebraMap K F z)
    rw [IsScalarTower.algebraMap_apply K F E, ← IsScalarTower.algebraMap_apply F E E']
  have hK_le_K' : ∀ z : K, algebraMap K E' z ∈ K' := by
    have hsub : k⟮x⟯ ≤ (K'.restrictScalars k).comap (IsScalarTower.toAlgHom k F E') := by
      refine IntermediateField.adjoin_le_iff.mpr ?_
      intro w hw; rw [Set.mem_singleton_iff] at hw; rw [hw]
      exact IntermediateField.mem_adjoin_simple_self k' x'
    intro z
    have hz : algebraMap F E' (algebraMap K F z) ∈ K' := hsub (hK_sub z)
    simpa [IsScalarTower.algebraMap_apply K F E'] using hz
  let _ : Algebra K K' := ((algebraMap K E').codRestrict K' hK_le_K').toAlgebra
  have _ : IsScalarTower K K' E' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨hfd_KE, hgal_KE, hN'_le⟩ :=
    isGalois_constantExtension_of_primitive (k' := k') (K := K) (K' := K') (E := E) (E' := E')
      hcompE'
  have _ : FiniteDimensional K' E' := hfd_KE
  have _ : IsGalois K' E' := hgal_KE
  have hK'_ff : IsFunctionField k' K' := hx'.isFunctionField_adjoin
  have hexK' : IsIntegrallyClosedIn k' K' := isIntegrallyClosedIn_adjoin_simple hx'
  have hgK' : genus k' K' = 0 := genus_adjoin_simple_eq_zero
  have hNK' : r ^ 2 ≤ rationalPlaceCount k' K' := by
    rw [rationalPlaceCount_adjoin_simple hx', hcard_k'_sq]; omega
  have hlow := galois_twist_lower_bound hK'_ff hF' hE' hexK' hexF' hexE' hcard_k'_sq hr_gE hgK' hNK'
  have hup := rationalPlaceCount_le_of_card_eq_sq hF' hexF' hcard_k'_sq (by rwa [hgF'])
  rw [hNF'_eq] at hlow
  rw [hNF'_eq, hgF'] at hup
  refine ⟨?_, hup⟩
  have hmono : Module.finrank K' E' * (3 * gE + 2 * Module.finrank K' E' + 3) ≤
      N₀ * (3 * gE + 2 * N₀ + 3) := Nat.mul_le_mul hN'_le (by omega)
  have hmonoZ :
      ((Module.finrank K' E' * (3 * gE + 2 * Module.finrank K' E' + 3) : ℕ) : ℤ) * r ≤
      ((N₀ * (3 * gE + 2 * N₀ + 3) : ℕ) : ℤ) * r :=
    mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hmono) (Int.natCast_nonneg r)
  linarith

/-- Given an abstract finite Galois cover `E / K` of `F / k` with `K ⊆ k(x)` and exact constant
field `k₀`, every reciprocal root `α` in the Weil trace multiset `R₀` satisfies `‖α‖ ≤ √|k|`. -/
private lemma norm_le_sqrt_of_galois_cover
    {k k₀ K F E : Type*} [Field k] [Finite k] [Field k₀] [Field K] [Field F] [Field E]
    [Algebra k k₀] [Algebra k F] [Algebra k E] [Algebra k₀ E]
    [Algebra K F] [Algebra K E] [Algebra F E]
    [IsScalarTower k k₀ E]
    [IsScalarTower k F E] [IsScalarTower K F E]
    {x : F} (hx : Transcendental k x) (hK_sub : ∀ z : K, algebraMap K F z ∈ k⟮x⟯)
    (hfdE : FiniteDimensional K E) [IsGalois K E]
    [FiniteDimensional k k₀] [Finite k₀]
    (hF : IsFunctionField k F) (hexF : IsIntegrallyClosedIn k F)
    (hE_k₀ : IsFunctionField k₀ E) (hexE_k₀ : IsIntegrallyClosedIn k₀ E)
    {R₀ : Multiset ℂ}
    (htrace : ∀ n : ℕ, 0 < n →
      (placeDegreeDivSum k F n : ℂ) =
        (Nat.card k : ℂ) ^ n + 1 - (R₀.map (· ^ n)).sum) :
    ∀ α ∈ R₀, ‖α‖ ≤ Real.sqrt (Nat.card k) := by
  classical
  have _ : FiniteDimensional K E := hfdE
  set q := Nat.card k
  have hq_pos : 0 < q := Finite.card_pos
  have hq_gt : 1 < q := Finite.one_lt_card
  set d : ℕ := Module.finrank k k₀
  have hd_pos : 0 < d := Module.finrank_pos
  have hcard_k₀ : Nat.card k₀ = q ^ d := by
    have _ : Fintype k := Fintype.ofFinite k
    have _ : Fintype k₀ := Fintype.ofFinite k₀
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := k) (V := k₀)]
    simp only [q, d, Nat.card_eq_fintype_card]
  set gF : ℕ := genus k F
  set gE : ℕ := genus k₀ E
  set N₀ : ℕ := Module.finrank K E
  set C : ℝ := ((N₀ * (3 * gE + 2 * N₀ + 3) + 3 * gF + 2 * gF + 3 : ℕ) : ℝ)
  set m₀ : ℕ := 2 * max gE gF + 2
  have hbound : ∀ m : ℕ, m₀ ≤ m →
      ‖((R₀.map (· ^ (2 * d))).map (· ^ m)).sum‖ ≤ C * ((q : ℝ) ^ d) ^ m := by
    intro m hm
    have hm_pos : 0 < m := by omega
    have h2m_pos : 0 < 2 * m := by omega
    have h2dm_pos : 0 < 2 * d * m := by positivity
    set r : ℕ := q ^ (d * m)
    have hr_ge : 2 * max gE gF + 2 ≤ r := by
      have h1 : 2 ^ (d * m) ≤ r := Nat.pow_le_pow_left hq_gt (d * m)
      have h2 : d * m < 2 ^ (d * m) := Nat.lt_two_pow_self
      have h3 : m ≤ d * m := Nat.le_mul_of_pos_left m hd_pos
      omega
    have hr_gE : 2 * gE + 1 < r := by have := le_max_left gE gF; omega
    have hr_gF : 2 * gF + 1 < r := by have := le_max_right gE gF; omega
    obtain ⟨E', k', hfdk', -, -, hcompE', hcardk', -, hexE', hE', hgE'⟩ :=
      exists_constantExtension_of_pos hE_k₀ hexE_k₀ h2m_pos
    have _ : FiniteDimensional k₀ k' := hfdk'
    let _ : Algebra k k' := ((algebraMap k₀ k').comp (algebraMap k k₀)).toAlgebra
    have _ : IsScalarTower k k₀ k' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let _ : Algebra k E' := ((algebraMap E E').comp (algebraMap k E)).toAlgebra
    have _ : IsScalarTower k E E' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have _ : IsScalarTower k k' E' := IsScalarTower.of_algebraMap_eq fun c ↦ by
      change algebraMap E E' (algebraMap k E c) =
        algebraMap k' E' (algebraMap k₀ k' (algebraMap k k₀ c))
      rw [← IsScalarTower.algebraMap_apply k₀ k' E', IsScalarTower.algebraMap_apply k₀ E E',
        ← IsScalarTower.algebraMap_apply k k₀ E]
    let _ : Algebra F E' := ((algebraMap E E').comp (algebraMap F E)).toAlgebra
    have _ : IsScalarTower F E E' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have _ : IsScalarTower k F E' := IsScalarTower.of_algebraMap_eq fun c ↦ by
      change algebraMap E E' (algebraMap k E c) =
        algebraMap E E' (algebraMap F E (algebraMap k F c))
      rw [← IsScalarTower.algebraMap_apply k F E]
    have hcard_k'_pow : Nat.card k' = q ^ (2 * d * m) := by
      rw [hcardk', hcard_k₀, ← pow_mul]
      congr 1; ring
    obtain ⟨hlow', hup⟩ := placeDegreeDivSum_bounds_of_constantExtension
      (k := k) (k₀ := k₀) (k' := k') (K := K) (F := F) (E := E) (E' := E') hx hK_sub hfdE
      hF hexF hE' hexE' hcompE' hm_pos hcard_k'_pow (by rwa [hgE']) hr_gF
    rw [hgE'] at hlow'
    have htr := htrace (2 * d * m) h2dm_pos
    have hpow_sum : ((R₀.map (· ^ (2 * d))).map (· ^ m)).sum =
        (R₀.map (· ^ (2 * d * m))).sum := by
      rw [Multiset.map_map]
      congr 1; ext α; simp [← pow_mul]
    rw [hpow_sum]
    have hsum_cast : (R₀.map (· ^ (2 * d * m))).sum =
        ((((r : ℤ) ^ 2 + 1 - (placeDegreeDivSum k F (2 * d * m) : ℤ) : ℤ)) : ℂ) := by
      have hqpow : (q : ℂ) ^ (2 * d * m) = (r : ℂ) ^ 2 := by
        simp only [r, Nat.cast_pow, ← pow_mul]; congr 1; ring
      rw [hqpow] at htr
      rw [Int.cast_sub, Int.cast_add, Int.cast_pow, Int.cast_natCast, Int.cast_one,
        Int.cast_natCast]
      linear_combination htr
    rw [hsum_cast, Complex.norm_intCast]
    have habs : |((r : ℤ) ^ 2 + 1 - (placeDegreeDivSum k F (2 * d * m) : ℤ))| ≤
        ((N₀ * (3 * gE + 2 * N₀ + 3) + 3 * gF + 2 * gF + 3 : ℕ) : ℤ) * r := by
      have hr1 : (1 : ℤ) ≤ r := by omega
      have hN₀0 : (0 : ℤ) ≤ (N₀ : ℤ) * (3 * (gE : ℤ) + 2 * (N₀ : ℤ) + 3) := by positivity
      have hgF0 : (0 : ℤ) ≤ (gF : ℤ) := by positivity
      have hlowZ : (r : ℤ) ^ 2 -
          ((N₀ * (3 * gE + 2 * N₀ + 3) : ℕ) : ℤ) * (r : ℤ) ≤
          (placeDegreeDivSum k F (2 * d * m) : ℤ) := hlow'
      have hupZ : (placeDegreeDivSum k F (2 * d * m) : ℤ) ≤
          (r : ℤ) ^ 2 + (3 * (gF : ℤ) + 1) * (r : ℤ) + 2 * (gF : ℤ) := by exact_mod_cast hup
      rw [abs_le]
      constructor
      · push_cast at hlowZ ⊢; nlinarith
      · push_cast at hlowZ ⊢; nlinarith
    have hcast_r : ((r : ℤ) : ℝ) = ((q : ℝ) ^ d) ^ m := by simp [r, ← pow_mul]
    have hreal : (|((r : ℤ) ^ 2 + 1 - (placeDegreeDivSum k F (2 * d * m) : ℤ))| : ℝ) ≤
        C * ((q : ℝ) ^ d) ^ m := by
      rw [← hcast_r]
      have := (Int.cast_le (R := ℝ)).mpr habs
      simpa [C] using this
    exact_mod_cast hreal
  have hqd_pos : (0 : ℝ) < (q : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr hq_pos) d
  have hcomp := norm_le_of_sum_pow_le (R₀.map (· ^ (2 * d))) hqd_pos m₀ hbound
  intro α hα
  have h1 := hcomp (α ^ (2 * d)) (Multiset.mem_map_of_mem _ hα)
  rw [norm_pow] at h1
  have h2 : (Real.sqrt q) ^ (2 * d) = (q : ℝ) ^ d := by
    rw [pow_mul, Real.sq_sqrt (Nat.cast_nonneg q)]
  rw [← h2] at h1
  have h2d_pos : 0 < 2 * d := by omega
  by_contra hlt
  push Not at hlt
  have := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg q) h2d_pos.ne'
  linarith

/-- **The Riemann Hypothesis for function fields (root form)**: every complex root `t` of the
$L$-polynomial `L_{F/k}(T)` of an algebraic function field `F / k` over a finite exact constant
field `k` satisfies `‖t‖ = (Real.sqrt |k|)⁻¹`. -/
theorem norm_eq_inv_sqrt_of_aeval_zetaPolynomial_eq_zero
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {t : ℂ} (ht : Polynomial.aeval t (TauCeti.zetaPolynomial k F) = 0) :
    ‖t‖ = (Real.sqrt (Nat.card k))⁻¹ := by
  classical
  set q := Nat.card k
  have hq_pos : 0 < q := Finite.card_pos
  obtain ⟨R₀, -, hR₀_ne, hR₀_prod, htrace⟩ :=
    exists_reciprocalRoots_and_trace_formula hF hex
  have hR₀_le : ∀ α ∈ R₀, ‖α‖ ≤ Real.sqrt q := by
    obtain ⟨x, hx, hsep_x⟩ := hF.exists_transcendental_and_isSeparable_adjoin_of_perfectField
    have _ : Algebra.IsSeparable k⟮x⟯ F := hsep_x
    have _ : FiniteDimensional k⟮x⟯ F := hF.finiteDimensional_adjoin hx
    have _ : Algebra.IsAlgebraic k⟮x⟯ (AlgebraicClosure F) :=
      Algebra.IsAlgebraic.trans k⟮x⟯ F (AlgebraicClosure F)
    have _ : IsAlgClosure k⟮x⟯ (AlgebraicClosure F) := ⟨inferInstance, inferInstance⟩
    set E : IntermediateField k⟮x⟯ (AlgebraicClosure F) :=
      IntermediateField.normalClosure k⟮x⟯ F (AlgebraicClosure F)
    have _ : IsGalois k⟮x⟯ E :=
      IsGalois.normalClosure_of_isSeparable k⟮x⟯ F (AlgebraicClosure F)
    have hfd_E : FiniteDimensional k⟮x⟯ E := inferInstance
    let _ : Algebra k E :=
      ((algebraMap k (AlgebraicClosure F)).codRestrict E (fun c ↦
        E.algebraMap_mem (algebraMap k k⟮x⟯ c))).toAlgebra
    have _ : IsScalarTower k k⟮x⟯ E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have _ : IsScalarTower k F E := IsScalarTower.of_algebraMap_eq fun c ↦ Subtype.ext (by
      change algebraMap k (AlgebraicClosure F) c =
        algebraMap F (AlgebraicClosure F) (algebraMap k F c)
      exact IsScalarTower.algebraMap_apply k F (AlgebraicClosure F) c)
    have hE_k : IsFunctionField k E := hx.isFunctionField_adjoin.finite_extension
    set k₀ : IntermediateField k E := _root_.algebraicClosure k E
    have _ : FiniteDimensional k k₀ := hE_k.finiteDimensional_algebraicClosure
    have _ : Finite k₀ := Module.finite_of_finite k
    have hE_k₀ : IsFunctionField k₀ E := hE_k.algebraicClosure
    have hexE_k₀ : IsIntegrallyClosedIn k₀ E := isIntegrallyClosedIn_algebraicClosure
    exact norm_le_sqrt_of_galois_cover (k := k) (k₀ := k₀) (K := k⟮x⟯) (F := F) (E := E) hx
      (fun z ↦ z.property) hfd_E hF hex hE_k₀ hexE_k₀ htrace
  have hroot_ge : ∀ z : ℂ, Polynomial.aeval z (TauCeti.zetaPolynomial k F) = 0 →
      (Real.sqrt q)⁻¹ ≤ ‖z‖ := by
    intro z hz
    have heval : ((TauCeti.zetaPolynomial k F).map (Int.castRingHom ℂ)).eval z = 0 := by
      rw [Polynomial.eval_map]; exact hz
    rw [hR₀_prod, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff] at heval
    obtain ⟨p, hp, hp0⟩ := Multiset.mem_map.mp heval
    obtain ⟨α, hαR, rfl⟩ := Multiset.mem_map.mp hp
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, sub_eq_zero] at hp0
    have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr (hR₀_ne α hαR)
    have hmul : ‖α‖ * ‖z‖ = 1 := by rw [← norm_mul, ← hp0, norm_one]
    have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq_pos)
    have hα_le := hR₀_le α hαR
    have : 1 ≤ Real.sqrt q * ‖z‖ := by nlinarith
    exact (inv_le_iff_one_le_mul₀' hsq_pos).mpr this
  have ht_ne : t ≠ 0 := by
    rintro rfl
    have h0 : Polynomial.aeval (0 : ℂ) (TauCeti.zetaPolynomial k F) = 1 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero,
        TauCeti.coeff_zero_zetaPolynomial hF, map_one]
    rw [h0] at ht
    exact one_ne_zero ht
  have hD₁ := exists_divisor_degree_eq_one hF hex
  have hfe := TauCeti.aeval_zetaPolynomial_functional_equation hF hD₁ (E := ℂ) ht_ne
  rw [ht] at hfe
  have hfac_ne : ((q : ℂ) ^ genus k F * t ^ (2 * genus k F)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hq_pos.ne')) (pow_ne_zero _ ht_ne)
  have ht'_zero : Polynomial.aeval (1 / ((q : ℂ) * t)) (TauCeti.zetaPolynomial k F) = 0 :=
    (mul_eq_zero.mp hfe.symm).resolve_left hfac_ne
  have hge1 := hroot_ge t ht
  have hge2 := hroot_ge (1 / ((q : ℂ) * t)) ht'_zero
  have hnorm_t' : ‖(1 : ℂ) / ((q : ℂ) * t)‖ = ((q : ℝ) * ‖t‖)⁻¹ := by
    rw [one_div, norm_inv, norm_mul, Complex.norm_natCast]
  rw [hnorm_t'] at hge2
  have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq_pos)
  have hq_real_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
  have ht_norm_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht_ne
  have hle : ‖t‖ ≤ (Real.sqrt q)⁻¹ := by
    have h1 : (q : ℝ) * ‖t‖ ≤ Real.sqrt q :=
      (inv_le_inv₀ hsq_pos (mul_pos hq_real_pos ht_norm_pos)).mp hge2
    have h2 : (Real.sqrt q) ^ 2 = (q : ℝ) := Real.sq_sqrt (Nat.cast_nonneg q)
    have h3 : Real.sqrt q * ‖t‖ ≤ 1 := by nlinarith
    have h4 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hsq_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hsq_pos.ne', one_mul, mul_one] at h4
  exact le_antisymm hle hge1

/-- **The Riemann Hypothesis for function fields (reciprocal-root form)**: if
`L_{F/k}(T) = ∏ α ∈ R, (1 - α T)` over `ℂ` with every `α ∈ R` nonzero, then `‖α‖ = √|k|`
for every `α ∈ R`. -/
theorem norm_eq_sqrt_of_mem_reciprocalRoots
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {R : Multiset ℂ}
    (hprod : (TauCeti.zetaPolynomial k F).map (Int.castRingHom ℂ) =
      (R.map fun α ↦ 1 - C α * X).prod)
    {α : ℂ} (hα : α ∈ R) (hα0 : α ≠ 0) :
    ‖α‖ = Real.sqrt (Nat.card k) := by
  have hzero : Polynomial.aeval α⁻¹ (TauCeti.zetaPolynomial k F) = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    change ((TauCeti.zetaPolynomial k F).map (Int.castRingHom ℂ)).eval α⁻¹ = 0
    rw [hprod, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff]
    exact Multiset.mem_map.mpr ⟨1 - C α * X, Multiset.mem_map_of_mem _ hα, by
      simp [mul_inv_cancel₀ hα0]⟩
  have hnorm := norm_eq_inv_sqrt_of_aeval_zetaPolynomial_eq_zero hF hex hzero
  rw [norm_inv, inv_inj] at hnorm
  exact hnorm

end CurveRH

end TauCeti
