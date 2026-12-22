/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.NeronJacobian

/-!
# Unified Elkik `D₂`/`D₃` Lifting Core and Prime-to-Principal Spreading

This module packages the shared algebraic lifting core used across the reduced non-domain,
integral domain, and reduced-base Elkik lifting steps for Néron–Popescu general
desingularization.

## Main declarations

* `Algebra.quotient_localizationAway_equiv_of_vanish`: for ideals `I ≤ J` of `R` where `J`
  vanishes in `(R ⧸ I)_s`, identifies `(R ⧸ J)_s` with `(R ⧸ I)_s` as `A`-algebras.
* `Algebra.exists_elkik_D2`: constructs `D₂ = D₁[S, T] ⧸ (F)`, `X_poly`, `ψ₂ : D₂ →ₐ[A] R`,
  and `Δ_F = det(∂F/∂S)` with `f(X_poly) = c³ · F`, `Δ_F ≡ 1 (mod C c)`, and `(D₂)_{Δ_F}` smooth
  over `D₁`.
* `Algebra.elkik_D3_localizationAway_c_equiv`: identifies `(D₃)_c` with
  `(D₁)_c[S, X] ⧸ (f(X), g(X))` sending `C d ↦ C (algebraMap D₁ (D₁)_c d)` and
  `X_poly k ↦ X (Sum.inr k)`.
* `Algebra.exists_away_factorization_of_atPrime`: spreads out a smooth factorization over
  `Localization.AtPrime q` to `Localization.Away s` for a single `s ∉ q`.
-/

public section

open MvPolynomial

universe u

namespace Algebra

/-! ### 1. Quotient Localization Equivalence -/

section QuotientLocalization

/-- If `I ≤ J` are ideals of `R` and every element of `J` maps to `0` in `Localization.Away s`
(for `s : R ⧸ I`), then `Localization.Away (Ideal.Quotient.factor hIJ s)` is isomorphic as an
`A`-algebra to `Localization.Away s`. -/
theorem quotient_localizationAway_equiv_of_vanish {A R : Type u} [CommRing A] [CommRing R]
    [Algebra A R] {I J : Ideal R} (hIJ : I ≤ J) (s : R ⧸ I)
    (hvan : ∀ x ∈ J, algebraMap (R ⧸ I) (Localization.Away s) (Ideal.Quotient.mk I x) = 0) :
    Nonempty (Localization.Away (Ideal.Quotient.factor hIJ s) ≃ₐ[A] Localization.Away s) := by
  let L₁ := Localization.Away s
  let s₂ : R ⧸ J := Ideal.Quotient.factor hIJ s
  let L₂ := Localization.Away s₂
  let π : (R ⧸ I) →ₐ[A] (R ⧸ J) := Ideal.Quotient.factorₐ A hIJ
  have hπ_unit : IsUnit (((IsScalarTower.toAlgHom A (R ⧸ J) L₂).comp π) s) := by
    change IsUnit (algebraMap (R ⧸ J) L₂ s₂)
    exact IsLocalization.Away.algebraMap_isUnit s₂
  let fwd : L₁ →ₐ[A] L₂ := IsLocalization.Away.liftAlgHom s hπ_unit
  have hker : J ≤ RingHom.ker ((IsScalarTower.toAlgHom A (R ⧸ I) L₁).comp
      (Ideal.Quotient.mkₐ A I)).toRingHom := fun x hx ↦ hvan x hx
  let bwd₀ : (R ⧸ J) →ₐ[A] L₁ :=
    Ideal.Quotient.liftₐ J ((IsScalarTower.toAlgHom A (R ⧸ I) L₁).comp
      (Ideal.Quotient.mkₐ A I)) fun x hx ↦ hker hx
  have hbwd_unit : IsUnit (bwd₀ s₂) := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective s
    change IsUnit (algebraMap (R ⧸ I) L₁ (Ideal.Quotient.mk I r))
    exact IsLocalization.Away.algebraMap_isUnit (Ideal.Quotient.mk I r)
  let bwd : L₂ →ₐ[A] L₁ := IsLocalization.Away.liftAlgHom s₂ hbwd_unit
  have hfb : fwd.comp bwd = AlgHom.id A L₂ := by
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers s₂)
    apply RingHom.ext
    intro y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h1 : bwd (algebraMap (R ⧸ J) L₂ (Ideal.Quotient.mk J r)) =
        algebraMap (R ⧸ I) L₁ (Ideal.Quotient.mk I r) := IsLocalization.lift_eq _ _
    have h2 : fwd (algebraMap (R ⧸ I) L₁ (Ideal.Quotient.mk I r)) =
        algebraMap (R ⧸ J) L₂ (Ideal.Quotient.mk J r) := IsLocalization.lift_eq _ _
    change fwd (bwd (algebraMap (R ⧸ J) L₂ (Ideal.Quotient.mk J r))) =
      algebraMap (R ⧸ J) L₂ (Ideal.Quotient.mk J r)
    rw [h1, h2]
  have hbf : bwd.comp fwd = AlgHom.id A L₁ := by
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers s)
    apply RingHom.ext
    intro y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h1 : fwd (algebraMap (R ⧸ I) L₁ (Ideal.Quotient.mk I r)) =
        algebraMap (R ⧸ J) L₂ (Ideal.Quotient.mk J r) := IsLocalization.lift_eq _ _
    have h2 : bwd (algebraMap (R ⧸ J) L₂ (Ideal.Quotient.mk J r)) =
        algebraMap (R ⧸ I) L₁ (Ideal.Quotient.mk I r) := IsLocalization.lift_eq _ _
    change bwd (fwd (algebraMap (R ⧸ I) L₁ (Ideal.Quotient.mk I r))) =
      algebraMap (R ⧸ I) L₁ (Ideal.Quotient.mk I r)
    rw [h1, h2]
  exact ⟨AlgEquiv.ofAlgHom bwd fwd hbf hfb⟩

end QuotientLocalization

/-! ### 2. Unified Elkik `D₂` Lifting Step -/

section ElkikD2

private lemma smooth_localizationAway_inl_det {D₁ : Type u} [CommRing D₁] {n m : ℕ}
    (F : Fin m → MvPolynomial (Fin m ⊕ Fin n) D₁) :
    Algebra.Smooth D₁ (Localization.Away (Ideal.Quotient.mk (Ideal.span (Set.range F))
      (Matrix.det (Matrix.of fun i j : Fin m ↦ MvPolynomial.pderiv (Sum.inl j) (F i))))) := by
  classical
  let Poly := MvPolynomial (Fin m ⊕ Fin n) D₁
  let JF : Matrix (Fin m) (Fin m) Poly :=
    Matrix.of fun i j ↦ MvPolynomial.pderiv (Sum.inl j) (F i)
  let Δ_F : Poly := Matrix.det JF
  let eIdx : Fin (m + n) ≃ Fin m ⊕ Fin n := finSumFinEquiv.symm
  let ren : Poly ≃ₐ[D₁] MvPolynomial (Fin (m + n)) D₁ :=
    MvPolynomial.renameEquiv D₁ eIdx.symm
  let F' : Fin m → MvPolynomial (Fin (m + n)) D₁ := fun i ↦ ren (F i)
  let col' : Fin m → Fin (m + n) := fun j ↦ eIdx.symm (Sum.inl j)
  have hcol' : Function.Injective col' := eIdx.symm.injective.comp Sum.inl_injective
  let Δ' : MvPolynomial (Fin (m + n)) D₁ :=
    Matrix.det (Matrix.of fun i j : Fin m ↦ MvPolynomial.pderiv (col' j) (F' i))
  have hΔ'_eq : ren Δ_F = Δ' := by
    dsimp only [Δ_F, Δ']
    change ren.toRingHom JF.det = _
    rw [RingHom.map_det]
    congr 1
    ext i j : 1
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, JF, Matrix.of_apply, F', col', ren]
    change MvPolynomial.rename eIdx.symm (MvPolynomial.pderiv (Sum.inl j) (F i)) =
      MvPolynomial.pderiv (eIdx.symm (Sum.inl j)) (MvPolynomial.rename eIdx.symm (F i))
    exact (MvPolynomial.pderiv_rename eIdx.symm.injective (Sum.inl j) (F i)).symm
  have hsm' := smooth_localizationAway_det F' col' hcol'
  have hspan : Ideal.map ren.toRingHom (Ideal.span (Set.range F)) = Ideal.span (Set.range F') := by
    rw [Ideal.map_span]
    congr 1
    ext x
    simp [F', Set.mem_range]
  let qFwd : (Poly ⧸ Ideal.span (Set.range F)) →ₐ[D₁]
      (MvPolynomial (Fin (m + n)) D₁ ⧸ Ideal.span (Set.range F')) :=
    Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ D₁ _).comp ren.toAlgHom) fun p hp ↦ by
      rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, ← hspan]
      exact Ideal.mem_map_of_mem _ hp
  let qBwd : (MvPolynomial (Fin (m + n)) D₁ ⧸ Ideal.span (Set.range F')) →ₐ[D₁]
      (Poly ⧸ Ideal.span (Set.range F)) :=
    Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ D₁ _).comp ren.symm.toAlgHom) fun p hp ↦ by
      rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      rw [← hspan] at hp
      obtain ⟨x, hx, hxe⟩ := (Ideal.mem_map_iff_of_surjective _ ren.surjective).mp hp
      have hxeq : ren.symm p = x := by rw [← hxe]; exact ren.symm_apply_apply x
      change ren.symm p ∈ _
      rw [hxeq]
      exact hx
  have hfb : qFwd.comp qBwd = AlgHom.id D₁ _ := by
    apply AlgHom.toRingHom_injective
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro d
      change Ideal.Quotient.mk _ (ren (ren.symm (MvPolynomial.C d))) =
        Ideal.Quotient.mk _ (MvPolynomial.C d)
      rw [AlgEquiv.apply_symm_apply]
    · intro k
      change Ideal.Quotient.mk _ (ren (ren.symm (X k))) = Ideal.Quotient.mk _ (X k)
      rw [AlgEquiv.apply_symm_apply]
  have hbf : qBwd.comp qFwd = AlgHom.id D₁ _ := by
    apply AlgHom.toRingHom_injective
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro d
      change Ideal.Quotient.mk _ (ren.symm (ren (MvPolynomial.C d))) =
        Ideal.Quotient.mk _ (MvPolynomial.C d)
      rw [AlgEquiv.symm_apply_apply]
    · intro v
      change Ideal.Quotient.mk _ (ren.symm (ren (X v))) = Ideal.Quotient.mk _ (X v)
      rw [AlgEquiv.symm_apply_apply]
  let eQ : (Poly ⧸ Ideal.span (Set.range F)) ≃ₐ[D₁]
      (MvPolynomial (Fin (m + n)) D₁ ⧸ Ideal.span (Set.range F')) :=
    AlgEquiv.ofAlgHom qFwd qBwd hfb hbf
  have heQ_Δ : eQ (Ideal.Quotient.mk _ Δ_F) = Ideal.Quotient.mk _ Δ' := by
    change Ideal.Quotient.mk _ (ren Δ_F) = Ideal.Quotient.mk _ Δ'
    rw [hΔ'_eq]
  let B₁ := Poly ⧸ Ideal.span (Set.range F)
  let B₂ := MvPolynomial (Fin (m + n)) D₁ ⧸ Ideal.span (Set.range F')
  let d₁ : B₁ := Ideal.Quotient.mk _ Δ_F
  let d₂ : B₂ := Ideal.Quotient.mk _ Δ'
  have hu₁ : IsUnit (((IsScalarTower.toAlgHom D₁ B₁ (Localization.Away d₁)).comp
      eQ.symm.toAlgHom) d₂) := by
    have : eQ.symm d₂ = d₁ := eQ.symm_apply_eq.mpr heQ_Δ.symm
    simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', AlgEquiv.coe_toAlgHom, this]
    exact IsLocalization.Away.algebraMap_isUnit d₁
  have hu₂ : IsUnit (((IsScalarTower.toAlgHom D₁ B₂ (Localization.Away d₂)).comp
      eQ.toAlgHom) d₁) := by
    have hq : eQ d₁ = d₂ := heQ_Δ
    simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', AlgEquiv.coe_toAlgHom, hq]
    exact IsLocalization.Away.algebraMap_isUnit d₂
  let locFwd : Localization.Away d₂ →ₐ[D₁] Localization.Away d₁ :=
    IsLocalization.Away.liftAlgHom d₂ hu₁
  let locBwd : Localization.Away d₁ →ₐ[D₁] Localization.Away d₂ :=
    IsLocalization.Away.liftAlgHom d₁ hu₂
  have hlfb : locFwd.comp locBwd = AlgHom.id D₁ (Localization.Away d₁) := by
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers d₁)
    apply RingHom.ext; intro x
    have h1 : locBwd (algebraMap B₁ (Localization.Away d₁) x) =
        algebraMap B₂ (Localization.Away d₂) (eQ x) := IsLocalization.lift_eq _ _
    have h2 : locFwd (algebraMap B₂ (Localization.Away d₂) (eQ x)) =
        algebraMap B₁ (Localization.Away d₁) (eQ.symm (eQ x)) := IsLocalization.lift_eq _ _
    change locFwd (locBwd (algebraMap B₁ (Localization.Away d₁) x)) =
      algebraMap B₁ (Localization.Away d₁) x
    rw [h1, h2, AlgEquiv.symm_apply_apply]
  have hlbf : locBwd.comp locFwd = AlgHom.id D₁ (Localization.Away d₂) := by
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers d₂)
    apply RingHom.ext; intro x
    have h1 : locFwd (algebraMap B₂ (Localization.Away d₂) x) =
        algebraMap B₁ (Localization.Away d₁) (eQ.symm x) := IsLocalization.lift_eq _ _
    have h2 : locBwd (algebraMap B₁ (Localization.Away d₁) (eQ.symm x)) =
        algebraMap B₂ (Localization.Away d₂) (eQ (eQ.symm x)) := IsLocalization.lift_eq _ _
    change locBwd (locFwd (algebraMap B₂ (Localization.Away d₂) x)) =
      algebraMap B₂ (Localization.Away d₂) x
    rw [h1, h2, AlgEquiv.apply_symm_apply]
  exact Algebra.Smooth.of_equiv (AlgEquiv.ofAlgHom locFwd locBwd hlfb hlbf)

/-- **Unified Elkik `D₂` Lifting Step**:
Given `ψ₁ : D₁ →ₐ[A] R`, `c : D₁` whose image `r = ψ₁ c` satisfies
`r² · a = 0 → r · a = 0`, `f : Fin m → A[X]` vanishing at `x : Fin n → R`, a lift
`P : Fin n → D₁` congruent to `x` mod `r⁴`, and `H` with `J_f(P) · H = c · I + c⁴ · M`
and `f(P) = c⁴ · v_f`, constructs `F : Fin m → D₁[S, T]`, `X_poly : Fin n → D₁[S, T]`,
`ψ₂ : D₁[S, T] ⧸ (F) →ₐ[A] R`,
and `Δ_F = det(∂F/∂S)` such that:
- `f_j(X_poly) = c³ · F_j` in `D₁[S, T]`,
- `ψ₂(X_poly k) = x k` and `ψ₂(C d) = ψ₁ d`,
- `Δ_F ≡ 1 (mod C c)` and `(D₁[S, T] ⧸ (F))_{Δ_F}` is smooth over `D₁`. -/
theorem exists_elkik_D2 {A D₁ R : Type u} [CommRing A] [CommRing D₁] [CommRing R]
    [Algebra A D₁] [Algebra A R] (ψ₁ : D₁ →ₐ[A] R) (c : D₁)
    {n m : ℕ} (f : Fin m → MvPolynomial (Fin n) A)
    (P : Fin n → D₁) (H : Matrix (Fin n) (Fin m) D₁)
    (x w : Fin n → R) (v_f : Fin m → D₁) (M : Matrix (Fin m) (Fin m) D₁)
    (hx_P : ∀ k : Fin n, ψ₁ (P k) + (ψ₁ c) ^ 4 * w k = x k)
    (hf_x : ∀ j : Fin m, MvPolynomial.aeval x (f j) = 0)
    (hf_P : ∀ j : Fin m, MvPolynomial.aeval P (f j) = c ^ 4 * v_f j)
    (hJH : ∀ i j : Fin m,
      (∑ k : Fin n, MvPolynomial.aeval P (MvPolynomial.pderiv k (f i)) * H k j) =
        (if i = j then c else 0) + c ^ 4 * M i j)
    (hann : ∀ a : R, (ψ₁ c) ^ 2 * a = 0 → ψ₁ c * a = 0) :
    ∃ (F : Fin m → MvPolynomial (Fin m ⊕ Fin n) D₁)
      (X_poly : Fin n → MvPolynomial (Fin m ⊕ Fin n) D₁)
      (ψ₂ : (MvPolynomial (Fin m ⊕ Fin n) D₁ ⧸ Ideal.span (Set.range F)) →ₐ[A] R)
      (Δ_F : MvPolynomial (Fin m ⊕ Fin n) D₁),
      (∀ k : Fin n, X_poly k = MvPolynomial.C (P k) +
        MvPolynomial.C (c ^ 2) *
          ((∑ i : Fin m, MvPolynomial.C (H k i) * X (Sum.inl i)) +
            MvPolynomial.C c * X (Sum.inr k))) ∧
      (∀ j : Fin m, MvPolynomial.eval₂ (MvPolynomial.C.comp (algebraMap A D₁)) X_poly (f j) =
        MvPolynomial.C (c ^ 3) * F j) ∧
      (∀ d : D₁, ψ₂ (Ideal.Quotient.mk _ (MvPolynomial.C d)) = ψ₁ d) ∧
      (∀ k : Fin n, ψ₂ (Ideal.Quotient.mk _ (X_poly k)) = x k) ∧
      (Δ_F = Matrix.det (Matrix.of fun i j : Fin m ↦ MvPolynomial.pderiv (Sum.inl j) (F i))) ∧
      (Δ_F - 1 ∈ Ideal.span {MvPolynomial.C c}) ∧
      Algebra.Smooth D₁ (Localization.Away
        (Ideal.Quotient.mk (Ideal.span (Set.range F)) Δ_F)) := by
  classical
  let Poly := MvPolynomial (Fin m ⊕ Fin n) D₁
  let ιP : A →+* Poly := MvPolynomial.C.comp (algebraMap A D₁)
  let V : Fin n → Poly := fun k ↦
    (∑ i : Fin m, MvPolynomial.C (H k i) * X (Sum.inl i)) + MvPolynomial.C c * X (Sum.inr k)
  let X_poly : Fin n → Poly := fun k ↦ MvPolynomial.C (P k) + MvPolynomial.C (c ^ 2) * V k
  -- Quadratic Taylor expansion in `Poly` with `t = C (c ^ 2)`.
  have htaylor (j : Fin m) : ∃ Q : Poly,
      MvPolynomial.eval₂ ιP X_poly (f j) =
        MvPolynomial.C (MvPolynomial.aeval P (f j)) +
          MvPolynomial.C (c ^ 2) *
            (∑ k : Fin n, MvPolynomial.C (MvPolynomial.aeval P (MvPolynomial.pderiv k (f j))) *
              V k) +
          MvPolynomial.C (c ^ 2) ^ 2 * Q := by
    obtain ⟨Q, hQ⟩ := exists_mvPolynomial_taylor_quad
      (MvPolynomial.map ιP (f j)) (fun k ↦ MvPolynomial.C (P k)) V (MvPolynomial.C (c ^ 2))
    refine ⟨Q, ?_⟩
    have hlhs : MvPolynomial.eval₂ ιP X_poly (f j) =
        MvPolynomial.eval (fun k ↦ MvPolynomial.C (P k) + MvPolynomial.C (c ^ 2) * V k)
          (MvPolynomial.map ιP (f j)) := by
      rw [MvPolynomial.eval_map]
    have hevP (p : MvPolynomial (Fin n) A) :
        MvPolynomial.eval (fun k ↦ MvPolynomial.C (P k)) (MvPolynomial.map ιP p) =
          MvPolynomial.C (MvPolynomial.aeval P p) := by
      rw [MvPolynomial.eval_map]
      change MvPolynomial.eval₂ (MvPolynomial.C.comp (algebraMap A D₁))
        (fun k ↦ MvPolynomial.C (P k)) p =
        MvPolynomial.C (MvPolynomial.eval₂ (algebraMap A D₁) P p)
      rw [← MvPolynomial.hom_eval₂]
    rw [hlhs, hQ, hevP (f j)]
    congr 2
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [MvPolynomial.pderiv_map, hevP]
  choose Q hQ using htaylor
  let F : Fin m → Poly := fun j ↦
    MvPolynomial.C (c * v_f j) + X (Sum.inl j) +
      MvPolynomial.C (c ^ 3) * (∑ i : Fin m, MvPolynomial.C (M j i) * X (Sum.inl i)) +
      (∑ k : Fin n, MvPolynomial.C (MvPolynomial.aeval P (MvPolynomial.pderiv k (f j))) *
        X (Sum.inr k)) +
      MvPolynomial.C c * Q j
  have hF_mul (j : Fin m) :
      MvPolynomial.eval₂ ιP X_poly (f j) = MvPolynomial.C (c ^ 3) * F j := by
    rw [hQ j, hf_P j]
    have hlin :
        ∑ k : Fin n, MvPolynomial.C (MvPolynomial.aeval P (MvPolynomial.pderiv k (f j))) * V k =
          MvPolynomial.C c * X (Sum.inl j) +
            MvPolynomial.C (c ^ 4) * (∑ i : Fin m, MvPolynomial.C (M j i) * X (Sum.inl i)) +
            MvPolynomial.C c *
              (∑ k : Fin n, MvPolynomial.C (MvPolynomial.aeval P (MvPolynomial.pderiv k (f j))) *
                X (Sum.inr k)) := by
      simp_rw [V, mul_add, Finset.sum_add_distrib]
      congr 1
      · simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        have hterm (i : Fin m) :
            ∑ k : Fin n,
              MvPolynomial.C (MvPolynomial.aeval P (MvPolynomial.pderiv k (f j))) *
                (MvPolynomial.C (H k i) * (X (Sum.inl i) : Poly)) =
              (if j = i then MvPolynomial.C c * (X (Sum.inl i) : Poly) else 0) +
                MvPolynomial.C (c ^ 4) * (MvPolynomial.C (M j i) * (X (Sum.inl i) : Poly)) := by
          have hpull : ∑ k : Fin n,
              MvPolynomial.C (MvPolynomial.aeval P (MvPolynomial.pderiv k (f j))) *
                (MvPolynomial.C (H k i) * (X (Sum.inl i) : Poly)) =
              MvPolynomial.C (∑ k : Fin n, MvPolynomial.aeval P (MvPolynomial.pderiv k (f j)) *
                H k i) * (X (Sum.inl i) : Poly) := by
            rw [map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [map_mul, mul_assoc]
          rw [hpull, hJH j i, map_add, map_mul, add_mul]
          by_cases hji : j = i
          · subst hji; simp [mul_assoc]
          · simp [hji, mul_assoc]
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hlin]
    dsimp only [F]
    simp only [map_pow, map_mul]
    ring
  -- Construct `ψ₂ : D₁[S, T] ⧸ (F) →ₐ[A] R` via `S = -θ₀(F), T = r · w`.
  let r : R := ψ₁ c
  let θ₀ : Poly →+* R := MvPolynomial.eval₂Hom ψ₁.toRingHom
    (Sum.elim (fun _ ↦ 0) (fun k ↦ r * w k))
  have hθ₀_C (d : D₁) : θ₀ (MvPolynomial.C d) = ψ₁ d := MvPolynomial.eval₂Hom_C _ _ d
  have hθ₀_Xl (i : Fin m) : θ₀ (X (Sum.inl i)) = 0 :=
    MvPolynomial.eval₂Hom_X' _ _ (Sum.inl i)
  have hθ₀_Xr (k : Fin n) : θ₀ (X (Sum.inr k)) = r * w k :=
    MvPolynomial.eval₂Hom_X' _ _ (Sum.inr k)
  have hθ₀_X (k : Fin n) : θ₀ (X_poly k) = x k := by
    simp only [X_poly, V, map_add, map_mul, map_sum, hθ₀_C, hθ₀_Xl, hθ₀_Xr, mul_zero,
      Finset.sum_const_zero, zero_add, map_pow]
    rw [← hx_P k]
    dsimp only [r]
    ring
  have hθ₀_F_ann (j : Fin m) : r * θ₀ (F j) = 0 := by
    have hr3 : r ^ 3 * θ₀ (F j) = 0 := by
      have h1 := congrArg θ₀ (hF_mul j)
      have h2 : θ₀ (MvPolynomial.C (c ^ 3) * F j) = r ^ 3 * θ₀ (F j) := by
        rw [map_mul, hθ₀_C, map_pow]
      have h3 : θ₀ (MvPolynomial.eval₂ ιP X_poly (f j)) = MvPolynomial.aeval x (f j) := by
        rw [MvPolynomial.hom_eval₂]
        have hbase : θ₀.comp ιP = algebraMap A R := by
          ext a
          change θ₀ (MvPolynomial.C (algebraMap A D₁ a)) = algebraMap A R a
          rw [hθ₀_C, AlgHom.commutes]
        have hvars : (fun k ↦ θ₀ (X_poly k)) = x := funext hθ₀_X
        rw [hbase, hvars]
        rfl
      rw [h2, h3, hf_x j] at h1
      exact h1.symm
    have hr2 : r ^ 2 * θ₀ (F j) = 0 := by
      have hsq : r ^ 2 * (r * θ₀ (F j)) = 0 := by rw [← mul_assoc, ← pow_succ]; exact hr3
      have := hann (r * θ₀ (F j)) hsq
      rwa [← mul_assoc, ← sq] at this
    exact hann (θ₀ (F j)) hr2
  let s₀ : Fin m → R := fun j ↦ -θ₀ (F j)
  have hs₀_ann (j : Fin m) : r * s₀ j = 0 := by simp [s₀, hθ₀_F_ann j]
  let annI : Ideal R := Ideal.span (Set.range s₀)
  have hannI (a : R) (ha : a ∈ annI) : r * a = 0 := by
    refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
      (fun y z _ _ hy hz ↦ by rw [mul_add, hy, hz, add_zero])
      (fun u y _ hy ↦ by rw [smul_eq_mul, mul_left_comm, hy, mul_zero]) ha
    obtain ⟨j, rfl⟩ := hy
    exact hs₀_ann j
  let θ₁ : Poly →+* R := MvPolynomial.eval₂Hom ψ₁.toRingHom
    (Sum.elim s₀ (fun k ↦ r * w k))
  have hθ₁_C (d : D₁) : θ₁ (MvPolynomial.C d) = ψ₁ d := MvPolynomial.eval₂Hom_C _ _ d
  have hθ₁_Xl (i : Fin m) : θ₁ (X (Sum.inl i)) = s₀ i :=
    MvPolynomial.eval₂Hom_X' _ _ (Sum.inl i)
  have hθ₁_Xr (k : Fin n) : θ₁ (X (Sum.inr k)) = r * w k :=
    MvPolynomial.eval₂Hom_X' _ _ (Sum.inr k)
  have hθ_diff (p : Poly) : θ₁ p - θ₀ p ∈ annI := by
    refine mvPolynomial_eval₂_sub_mem_ideal ψ₁.toRingHom annI p fun v ↦ ?_
    cases v with
    | inl i =>
      simp only [Sum.elim_inl, sub_zero]
      exact Ideal.subset_span (Set.mem_range_self i)
    | inr k => simp
  have hθ₁_X (k : Fin n) : θ₁ (X_poly k) = x k := by
    have hdiff : θ₁ (X_poly k) - θ₀ (X_poly k) = 0 := by
      simp only [X_poly, V, map_add, map_mul, map_sum, map_pow, hθ₁_C, hθ₁_Xl, hθ₁_Xr,
        hθ₀_C, hθ₀_Xl, hθ₀_Xr, mul_zero, Finset.sum_const_zero, zero_add]
      have hkill : r ^ 2 * ∑ i : Fin m, ψ₁ (H k i) * s₀ i = 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        calc r ^ 2 * (ψ₁ (H k i) * s₀ i) = (r * ψ₁ (H k i)) * (r * s₀ i) := by ring
          _ = 0 := by rw [hs₀_ann i, mul_zero]
      change ψ₁ (P k) + r ^ 2 * ((∑ i, ψ₁ (H k i) * s₀ i) + r * (r * w k)) -
        (ψ₁ (P k) + r ^ 2 * (r * (r * w k))) = 0
      rw [mul_add, hkill, zero_add, sub_self]
    rw [sub_eq_zero.mp hdiff, hθ₀_X k]
  have hθ₁_F (j : Fin m) : θ₁ (F j) = 0 := by
    have hQ_eq : r * θ₁ (Q j) = r * θ₀ (Q j) := by
      rw [← sub_eq_zero, ← mul_sub]
      exact hannI _ (hθ_diff (Q j))
    have hM_kill : r ^ 3 * ∑ i : Fin m, ψ₁ (M j i) * s₀ i = 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      calc r ^ 3 * (ψ₁ (M j i) * s₀ i) = (r ^ 2 * ψ₁ (M j i)) * (r * s₀ i) := by ring
        _ = 0 := by rw [hs₀_ann i, mul_zero]
    have hdiff : θ₁ (F j) = θ₀ (F j) + s₀ j := by
      dsimp only [F]
      simp only [map_add, map_mul, map_pow, map_sum, hθ₁_C, hθ₁_Xl, hθ₁_Xr,
        hθ₀_C, hθ₀_Xl, hθ₀_Xr, mul_zero, Finset.sum_const_zero]
      change ψ₁ c * ψ₁ (v_f j) + s₀ j + r ^ 3 * ∑ i, ψ₁ (M j i) * s₀ i +
          (∑ k, ψ₁ (MvPolynomial.aeval P (MvPolynomial.pderiv k (f j))) * (r * w k)) +
          r * θ₁ (Q j) =
        ψ₁ c * ψ₁ (v_f j) + 0 + 0 +
          (∑ k, ψ₁ (MvPolynomial.aeval P (MvPolynomial.pderiv k (f j))) * (r * w k)) +
          r * θ₀ (Q j) + s₀ j
      rw [hM_kill, hQ_eq]
      ring
    rw [hdiff]
    dsimp only [s₀]
    exact add_neg_cancel _
  let θ₁Alg : Poly →ₐ[A] R :=
    { θ₁ with
      commutes' := fun a ↦ by
        change θ₁ (MvPolynomial.C (algebraMap A D₁ a)) = algebraMap A R a
        rw [hθ₁_C, AlgHom.commutes] }
  have hθ₁_ker : Ideal.span (Set.range F) ≤ RingHom.ker θ₁Alg.toRingHom := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact hθ₁_F j
  let ψ₂ : (Poly ⧸ Ideal.span (Set.range F)) →ₐ[A] R :=
    Ideal.Quotient.liftₐ (Ideal.span (Set.range F)) θ₁Alg fun p hp ↦ hθ₁_ker hp
  -- Compute `Δ_F = det(∂F/∂S)` and check `Δ_F ≡ 1 (mod c)`.
  let JF : Matrix (Fin m) (Fin m) Poly :=
    Matrix.of fun i j ↦ MvPolynomial.pderiv (Sum.inl j) (F i)
  let Δ_F : Poly := Matrix.det JF
  have hΔ_mod : Δ_F - 1 ∈ Ideal.span {MvPolynomial.C c} := by
    let Ic : Ideal Poly := Ideal.span {MvPolynomial.C c}
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero]
    have hmap :
        (Ideal.Quotient.mk Ic).mapMatrix JF = (1 : Matrix (Fin m) (Fin m) (Poly ⧸ Ic)) := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, JF, Matrix.of_apply, Matrix.one_apply]
      have hderiv : MvPolynomial.pderiv (Sum.inl j) (F i) =
          (if i = j then 1 else 0) +
            MvPolynomial.C c * (MvPolynomial.C (c ^ 2) * MvPolynomial.C (M i j) +
              MvPolynomial.pderiv (Sum.inl j) (Q i)) := by
        dsimp only [F]
        simp only [map_add, MvPolynomial.pderiv_C, zero_add]
        have hT0 : MvPolynomial.pderiv (Sum.inl j)
            (∑ k : Fin n, MvPolynomial.C (MvPolynomial.aeval P (MvPolynomial.pderiv k (f i))) *
              X (Sum.inr k)) = 0 := by
          rw [map_sum]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [Derivation.leibniz, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X,
            Pi.single_eq_of_ne (by simp)]
          simp
        have hM_d : MvPolynomial.pderiv (Sum.inl j : Fin m ⊕ Fin n)
            ((MvPolynomial.C (c ^ 3) : Poly) *
              ∑ l : Fin m, MvPolynomial.C (M i l) * X (Sum.inl l)) =
            (MvPolynomial.C (c ^ 3) : Poly) * MvPolynomial.C (M i j) := by
          rw [Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero, smul_eq_mul, map_sum]
          congr 1
          have hterm (l : Fin m) :
              MvPolynomial.pderiv (Sum.inl j : Fin m ⊕ Fin n)
                ((MvPolynomial.C (M i l) : Poly) * X (Sum.inl l)) =
                if l = j then (MvPolynomial.C (M i l) : Poly) else 0 := by
            rw [Derivation.leibniz, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X, smul_zero,
              add_zero, smul_eq_mul]
            by_cases hlj : l = j
            · subst hlj; simp
            · simp [hlj]
          simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        have hQ_d : MvPolynomial.pderiv (Sum.inl j) (MvPolynomial.C c * Q i) =
            MvPolynomial.C c * MvPolynomial.pderiv (Sum.inl j) (Q i) := by
          rw [Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero, smul_eq_mul]
        have hX_d : MvPolynomial.pderiv (Sum.inl j) (X (Sum.inl i) : Poly) =
            if i = j then 1 else 0 := by
          rw [MvPolynomial.pderiv_X]
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij]
        rw [hX_d, hM_d, hT0, add_zero, hQ_d]
        have hc3 : (MvPolynomial.C (c ^ 3) : Poly) = MvPolynomial.C c * MvPolynomial.C (c ^ 2) := by
          rw [← map_mul, ← pow_succ']
        rw [hc3]
        ring
      rw [hderiv, map_add, map_mul]
      have hc0 : Ideal.Quotient.mk Ic (MvPolynomial.C c) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [hc0, zero_mul, add_zero]
      by_cases hij : i = j <;> simp [hij]
    calc Ideal.Quotient.mk Ic Δ_F
        = ((Ideal.Quotient.mk Ic).mapMatrix JF).det := RingHom.map_det _ _
      _ = (1 : Matrix (Fin m) (Fin m) (Poly ⧸ Ic)).det := by rw [hmap]
      _ = 1 := Matrix.det_one
  exact ⟨F, X_poly, ψ₂, Δ_F, fun _ ↦ rfl, hF_mul,
    fun d ↦ by change θ₁ (MvPolynomial.C d) = ψ₁ d; exact hθ₁_C d,
    fun k ↦ by change θ₁ (X_poly k) = x k; exact hθ₁_X k, rfl, hΔ_mod,
    smooth_localizationAway_inl_det F⟩

end ElkikD2

/-! ### 3. Localization-at-`c` Equivalence for `D₃` -/

section ElkikD3Localization

/-- Given the Elkik lifting data `X_poly` and `F` satisfying `f(X_poly) = c³ · F`, let
`D₃ = D₁[S, T] ⧸ (F, g(X_poly))` and `L₁ = Localization.Away c`. Then `(D₃)_c` is isomorphic as an
`A`-algebra to `L₁[S, X] ⧸ (f(X), g(X))` via an isomorphism sending
`C d ↦ C (algebraMap D₁ L₁ d)` and `X_poly k ↦ X (Sum.inr k)`. -/
theorem elkik_D3_localizationAway_c_equiv {A D₁ : Type u} [CommRing A] [CommRing D₁]
    [Algebra A D₁] (c : D₁) {n m t : ℕ}
    (f : Fin m → MvPolynomial (Fin n) A) (g : Fin t → MvPolynomial (Fin n) A)
    (P : Fin n → D₁) (H : Matrix (Fin n) (Fin m) D₁)
    (F : Fin m → MvPolynomial (Fin m ⊕ Fin n) D₁)
    (X_poly : Fin n → MvPolynomial (Fin m ⊕ Fin n) D₁)
    (hX : ∀ k : Fin n, X_poly k = MvPolynomial.C (P k) +
      MvPolynomial.C (c ^ 2) *
        ((∑ i : Fin m, MvPolynomial.C (H k i) * X (Sum.inl i)) +
          MvPolynomial.C c * X (Sum.inr k)))
    (hF : ∀ j : Fin m,
      MvPolynomial.eval₂ (MvPolynomial.C.comp (algebraMap A D₁)) X_poly (f j) =
        MvPolynomial.C (c ^ 3) * F j) :
    let gX : Fin t → MvPolynomial (Fin m ⊕ Fin n) D₁ :=
      fun l ↦ MvPolynomial.eval₂ (MvPolynomial.C.comp (algebraMap A D₁)) X_poly (g l)
    let I₃ : Ideal (MvPolynomial (Fin m ⊕ Fin n) D₁) :=
      Ideal.span (Set.range F ∪ Set.range gX)
    let D₃ := MvPolynomial (Fin m ⊕ Fin n) D₁ ⧸ I₃
    let L₁ := Localization.Away c
    let fL : Fin m → MvPolynomial (Fin m ⊕ Fin n) L₁ :=
      fun j ↦ MvPolynomial.rename Sum.inr (MvPolynomial.map (algebraMap A L₁) (f j))
    let gL : Fin t → MvPolynomial (Fin m ⊕ Fin n) L₁ :=
      fun l ↦ MvPolynomial.rename Sum.inr (MvPolynomial.map (algebraMap A L₁) (g l))
    let IL : Ideal (MvPolynomial (Fin m ⊕ Fin n) L₁) :=
      Ideal.span (Set.range fL ∪ Set.range gL)
    ∃ e : Localization.Away (Ideal.Quotient.mk I₃ (MvPolynomial.C c)) ≃ₐ[A]
        (MvPolynomial (Fin m ⊕ Fin n) L₁ ⧸ IL),
      (∀ d : D₁, e (algebraMap D₃ _ (Ideal.Quotient.mk I₃ (MvPolynomial.C d))) =
        Ideal.Quotient.mk IL (MvPolynomial.C (algebraMap D₁ L₁ d))) ∧
      (∀ k : Fin n, e (algebraMap D₃ _ (Ideal.Quotient.mk I₃ (X_poly k))) =
        Ideal.Quotient.mk IL (X (Sum.inr k))) := by
  classical
  intro gX I₃ D₃ L₁ fL gL IL
  let Target := MvPolynomial (Fin m ⊕ Fin n) L₁ ⧸ IL
  let c₃ : D₃ := Ideal.Quotient.mk I₃ (MvPolynomial.C c)
  let LD₃ := Localization.Away c₃
  let cL : L₁ := algebraMap D₁ L₁ c
  have hcL_unit : IsUnit cL := IsLocalization.Away.algebraMap_isUnit c
  let cInv : L₁ := ↑(hcL_unit.unit⁻¹)
  have hcL_inv : cL * cInv = 1 := hcL_unit.mul_val_inv
  have hinv_cL : cInv * cL = 1 := by rw [mul_comm]; exact hcL_inv
  -- Forward map `D₁[S, T] → Target`:
  -- `S_i ↦ S_i`, `T_k ↦ cInv³ * (X_k - P_k - c² (H S)_k)`.
  let qT : MvPolynomial (Fin m ⊕ Fin n) L₁ →ₐ[A] Target := Ideal.Quotient.mkₐ A IL
  let tVal : Fin n → Target := fun k ↦
    qT (MvPolynomial.C (cInv ^ 3) *
      (X (Sum.inr k) - MvPolynomial.C (algebraMap D₁ L₁ (P k)) -
        MvPolynomial.C (cL ^ 2) *
          ∑ i : Fin m, MvPolynomial.C (algebraMap D₁ L₁ (H k i)) * X (Sum.inl i)))
  let fwdPoly : MvPolynomial (Fin m ⊕ Fin n) D₁ →ₐ[A] Target :=
    { MvPolynomial.eval₂Hom ((qT.toRingHom.comp MvPolynomial.C).comp (algebraMap D₁ L₁))
        (Sum.elim (fun i ↦ qT (X (Sum.inl i))) tVal) with
      commutes' := fun a ↦ by
        change MvPolynomial.eval₂ _ _ (MvPolynomial.C (algebraMap A D₁ a)) =
          algebraMap A Target a
        rw [MvPolynomial.eval₂_C]
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          ← IsScalarTower.algebraMap_apply A D₁ L₁]
        rfl }
  have hfwd_C (d : D₁) :
      fwdPoly (MvPolynomial.C d) = qT (MvPolynomial.C (algebraMap D₁ L₁ d)) :=
    MvPolynomial.eval₂Hom_C _ _ d
  have hfwd_Xl (i : Fin m) : fwdPoly (X (Sum.inl i)) = qT (X (Sum.inl i)) :=
    MvPolynomial.eval₂Hom_X' _ _ (Sum.inl i)
  have hfwd_Xr (k : Fin n) : fwdPoly (X (Sum.inr k)) = tVal k :=
    MvPolynomial.eval₂Hom_X' _ _ (Sum.inr k)
  have hfwd_Xpoly (k : Fin n) : fwdPoly (X_poly k) = qT (X (Sum.inr k)) := by
    rw [hX k]
    simp only [map_add, map_mul, map_pow, map_sum, hfwd_C, hfwd_Xl, hfwd_Xr, tVal]
    simp only [← map_mul, ← map_pow, ← map_sum, ← map_add]
    congr 1
    have hc3 : (MvPolynomial.C (cL ^ 3) : MvPolynomial (Fin m ⊕ Fin n) L₁) *
        MvPolynomial.C (cInv ^ 3) = 1 := by
      rw [← map_mul, ← mul_pow, hcL_inv, one_pow, map_one]
    have hmul : (MvPolynomial.C cL : MvPolynomial (Fin m ⊕ Fin n) L₁) ^ 2 *
        (MvPolynomial.C cL * MvPolynomial.C (cInv ^ 3)) = 1 := by
      rw [← mul_assoc, ← pow_succ, ← map_pow, hc3]
    rw [show MvPolynomial.C (algebraMap D₁ L₁ (c ^ 2)) =
      (MvPolynomial.C cL : MvPolynomial (Fin m ⊕ Fin n) L₁) ^ 2 by rw [map_pow, map_pow]]
    calc MvPolynomial.C (algebraMap D₁ L₁ (P k)) +
          MvPolynomial.C cL ^ 2 *
            ((∑ i, MvPolynomial.C (algebraMap D₁ L₁ (H k i)) * X (Sum.inl i)) +
              MvPolynomial.C (algebraMap D₁ L₁ c) *
                (MvPolynomial.C (cInv ^ 3) *
                  (X (Sum.inr k) - MvPolynomial.C (algebraMap D₁ L₁ (P k)) -
                    MvPolynomial.C (cL ^ 2) *
                      ∑ i, MvPolynomial.C (algebraMap D₁ L₁ (H k i)) * X (Sum.inl i))))
        = MvPolynomial.C (algebraMap D₁ L₁ (P k)) +
            MvPolynomial.C cL ^ 2 *
              (∑ i, MvPolynomial.C (algebraMap D₁ L₁ (H k i)) * X (Sum.inl i)) +
            (MvPolynomial.C (algebraMap D₁ L₁ c) ^ 2 *
              (MvPolynomial.C (algebraMap D₁ L₁ c) * MvPolynomial.C (cInv ^ 3))) *
              (X (Sum.inr k) - MvPolynomial.C (algebraMap D₁ L₁ (P k)) -
                MvPolynomial.C cL ^ 2 *
                  ∑ i, MvPolynomial.C (algebraMap D₁ L₁ (H k i)) * X (Sum.inl i)) := by
            simp only [cL, map_pow]; ring
      _ = X (Sum.inr k) := by rw [hmul, one_mul]; ring
  have hfwd_eval (p : MvPolynomial (Fin n) A) :
      fwdPoly (MvPolynomial.eval₂ (MvPolynomial.C.comp (algebraMap A D₁)) X_poly p) =
        qT (MvPolynomial.rename Sum.inr (MvPolynomial.map (algebraMap A L₁) p)) := by
    change fwdPoly.toRingHom
      (MvPolynomial.eval₂ (MvPolynomial.C.comp (algebraMap A D₁)) X_poly p) = _
    rw [MvPolynomial.hom_eval₂]
    have hcomp : (qT.toRingHom.comp (MvPolynomial.rename Sum.inr).toRingHom).comp
        (MvPolynomial.map (algebraMap A L₁)) =
        MvPolynomial.eval₂Hom (fwdPoly.toRingHom.comp (MvPolynomial.C.comp (algebraMap A D₁)))
          (fwdPoly.toRingHom ∘ X_poly) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp only [RingHom.comp_apply, MvPolynomial.map_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.rename_C, MvPolynomial.eval₂Hom_C]
        rw [hfwd_C, ← IsScalarTower.algebraMap_apply A D₁ L₁]
      · intro k
        simp only [RingHom.comp_apply, MvPolynomial.map_X, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.rename_X, MvPolynomial.eval₂Hom_X', Function.comp_apply]
        exact (hfwd_Xpoly k).symm
    exact (RingHom.congr_fun hcomp p).symm
  have hfwd_ker : I₃ ≤ RingHom.ker fwdPoly.toRingHom := by
    rw [Ideal.span_le]
    rintro p (⟨j, rfl⟩ | ⟨l, rfl⟩)
    · simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      have h0 : fwdPoly (MvPolynomial.C (c ^ 3) * F j) = 0 := by
        rw [← hF j, hfwd_eval (f j)]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.subset_span (Or.inl (Set.mem_range_self j)))
      rw [map_mul, hfwd_C, map_pow] at h0
      have hu : IsUnit (qT (MvPolynomial.C (cL ^ 3))) :=
        ((hcL_unit.pow 3).map MvPolynomial.C).map qT.toRingHom
      exact hu.mul_right_eq_zero.mp h0
    · simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, gX]
      rw [hfwd_eval (g l)]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr (Set.mem_range_self l)))
  let fwd₀ : D₃ →ₐ[A] Target := Ideal.Quotient.liftₐ I₃ fwdPoly fun p hp ↦ hfwd_ker hp
  have hfwd₀_c : IsUnit (fwd₀ c₃) := by
    change IsUnit (fwdPoly (MvPolynomial.C c))
    rw [hfwd_C]
    exact (hcL_unit.map MvPolynomial.C).map qT.toRingHom
  let fwd : LD₃ →ₐ[A] Target := IsLocalization.Away.liftAlgHom c₃ hfwd₀_c
  -- Backward map `Target → LD₃`: `d ∈ L₁ ↦ C d`, `S_i ↦ S_i`, `X_k ↦ X_poly k`.
  let qD₃ : MvPolynomial (Fin m ⊕ Fin n) D₁ →ₐ[A] D₃ := Ideal.Quotient.mkₐ A I₃
  let toLD₃ : D₁ →ₐ[A] LD₃ :=
    (IsScalarTower.toAlgHom A D₃ LD₃).comp
      (qD₃.comp (IsScalarTower.toAlgHom A D₁ (MvPolynomial (Fin m ⊕ Fin n) D₁)))
  have htoLD₃_c : IsUnit (toLD₃ c) := by
    change IsUnit (algebraMap D₃ LD₃ c₃)
    exact IsLocalization.Away.algebraMap_isUnit c₃
  let fromL₁ : L₁ →ₐ[A] LD₃ := IsLocalization.Away.liftAlgHom c htoLD₃_c
  let bwdPoly : MvPolynomial (Fin m ⊕ Fin n) L₁ →ₐ[A] LD₃ :=
    { MvPolynomial.eval₂Hom fromL₁.toRingHom
        (Sum.elim (fun i ↦ algebraMap D₃ LD₃ (qD₃ (X (Sum.inl i))))
          (fun k ↦ algebraMap D₃ LD₃ (qD₃ (X_poly k)))) with
      commutes' := fun a ↦ by
        change MvPolynomial.eval₂ fromL₁.toRingHom _ (MvPolynomial.C (algebraMap A L₁ a)) =
          algebraMap A LD₃ a
        rw [MvPolynomial.eval₂_C]
        exact AlgHom.commutes fromL₁ a }
  have hbwd_C (d : D₁) : bwdPoly (MvPolynomial.C (algebraMap D₁ L₁ d)) =
      algebraMap D₃ LD₃ (qD₃ (MvPolynomial.C d)) := by
    have hC : bwdPoly (MvPolynomial.C (algebraMap D₁ L₁ d)) =
        fromL₁ (algebraMap D₁ L₁ d) := MvPolynomial.eval₂Hom_C _ _ _
    rw [hC]
    exact IsLocalization.lift_eq _ _
  have hbwd_eval (p : MvPolynomial (Fin n) A) :
      bwdPoly (MvPolynomial.rename Sum.inr (MvPolynomial.map (algebraMap A L₁) p)) =
        algebraMap D₃ LD₃
          (qD₃ (MvPolynomial.eval₂ (MvPolynomial.C.comp (algebraMap A D₁)) X_poly p)) := by
    have hcomp : (bwdPoly.toRingHom.comp (MvPolynomial.rename Sum.inr).toRingHom).comp
        (MvPolynomial.map (algebraMap A L₁)) =
        ((IsScalarTower.toAlgHom A D₃ LD₃).comp qD₃).toRingHom.comp
          (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap A D₁)) X_poly) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp only [RingHom.comp_apply, MvPolynomial.map_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.rename_C, MvPolynomial.eval₂Hom_C,
          IsScalarTower.algebraMap_apply A D₁ L₁, hbwd_C]
        rfl
      · intro k
        simp only [RingHom.comp_apply, MvPolynomial.map_X, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.rename_X, MvPolynomial.eval₂Hom_X']
        change MvPolynomial.eval₂Hom fromL₁.toRingHom _ (X (Sum.inr k)) = _
        rw [MvPolynomial.eval₂Hom_X']
        rfl
    exact RingHom.congr_fun hcomp p
  have hbwd_ker : IL ≤ RingHom.ker bwdPoly.toRingHom := by
    rw [Ideal.span_le]
    rintro p (⟨j, rfl⟩ | ⟨l, rfl⟩)
    · simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, fL]
      rw [hbwd_eval (f j), hF j, map_mul, map_mul]
      have h0 : qD₃ (F j) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inl (Set.mem_range_self j)))
      rw [h0, map_zero, mul_zero]
    · simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, gL]
      rw [hbwd_eval (g l)]
      have h0 : qD₃ (gX l) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr (Set.mem_range_self l)))
      rw [show qD₃ (MvPolynomial.eval₂ (MvPolynomial.C.comp (algebraMap A D₁)) X_poly (g l)) =
        qD₃ (gX l) from rfl, h0, map_zero]
  let bwd : Target →ₐ[A] LD₃ := Ideal.Quotient.liftₐ IL bwdPoly fun p hp ↦ hbwd_ker hp
  -- Check `fwd.comp bwd = id` and `bwd.comp fwd = id`.
  have hfb : fwd.comp bwd = AlgHom.id A Target := by
    apply AlgHom.toRingHom_injective
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro xL
      obtain ⟨⟨d, t⟩, ht⟩ := IsLocalization.surj (Submonoid.powers c) xL
      obtain ⟨r, hr⟩ := t.property
      have hr' : c ^ r = t.val := hr
      have hstep : fwd (fromL₁ xL) = qT (MvPolynomial.C xL) := by
        have hmul : (qT (MvPolynomial.C cL)) ^ r * fwd (fromL₁ xL) =
            (qT (MvPolynomial.C cL)) ^ r * qT (MvPolynomial.C xL) := by
          have h1 : fwd (fromL₁ (algebraMap D₁ L₁ (c ^ r) * xL)) =
              fwd (fromL₁ (algebraMap D₁ L₁ d)) := by
            rw [show algebraMap D₁ L₁ (c ^ r) * xL = xL * algebraMap D₁ L₁ t.val by
              rw [mul_comm, hr']]
            rw [ht]
          have h2 : fwd (fromL₁ (algebraMap D₁ L₁ (c ^ r))) = qT (MvPolynomial.C cL) ^ r := by
            have hl : fromL₁ (algebraMap D₁ L₁ (c ^ r)) =
                algebraMap D₃ LD₃ (qD₃ (MvPolynomial.C (c ^ r))) := IsLocalization.lift_eq _ _
            rw [hl]
            have hf : fwd (algebraMap D₃ LD₃ (qD₃ (MvPolynomial.C (c ^ r)))) =
                fwd₀ (qD₃ (MvPolynomial.C (c ^ r))) := IsLocalization.lift_eq _ _
            rw [hf]
            change fwdPoly (MvPolynomial.C (c ^ r)) = _
            rw [hfwd_C, map_pow, map_pow, map_pow]
          have h3 : fwd (fromL₁ (algebraMap D₁ L₁ d)) =
              qT (MvPolynomial.C (algebraMap D₁ L₁ d)) := by
            have hl : fromL₁ (algebraMap D₁ L₁ d) =
                algebraMap D₃ LD₃ (qD₃ (MvPolynomial.C d)) := IsLocalization.lift_eq _ _
            rw [hl]
            have hf : fwd (algebraMap D₃ LD₃ (qD₃ (MvPolynomial.C d))) =
                fwd₀ (qD₃ (MvPolynomial.C d)) := IsLocalization.lift_eq _ _
            rw [hf]
            exact hfwd_C d
          rw [map_mul, map_mul, h2, h3] at h1
          rw [h1, ← map_pow, ← map_pow, ← map_mul, ← map_mul, ← map_pow]
          congr 2
          rw [show algebraMap D₁ L₁ (c ^ r) * xL = xL * algebraMap D₁ L₁ t.val by
            rw [mul_comm, hr']]
          exact ht.symm
        have hu : IsUnit ((qT (MvPolynomial.C cL)) ^ r) :=
          ((hcL_unit.map MvPolynomial.C).map qT.toRingHom).pow r
        exact hu.mul_left_cancel hmul
      simp only [RingHom.comp_apply, RingHom.coe_coe, AlgHom.comp_apply]
      change fwd (bwdPoly (MvPolynomial.C xL)) = qT (MvPolynomial.C xL)
      have hC : bwdPoly (MvPolynomial.C xL) = fromL₁ xL := MvPolynomial.eval₂Hom_C _ _ xL
      rw [hC]
      exact hstep
    · intro v
      cases v with
      | inl i =>
        simp only [RingHom.comp_apply, RingHom.coe_coe, AlgHom.comp_apply]
        change fwd (bwdPoly (X (Sum.inl i))) = qT (X (Sum.inl i))
        have hXl : bwdPoly (X (Sum.inl i)) = algebraMap D₃ LD₃ (qD₃ (X (Sum.inl i))) :=
          MvPolynomial.eval₂Hom_X' _ _ (Sum.inl i)
        rw [hXl, show fwd (algebraMap D₃ LD₃ (qD₃ (X (Sum.inl i)))) =
          fwd₀ (qD₃ (X (Sum.inl i))) from IsLocalization.lift_eq _ _]
        exact hfwd_Xl i
      | inr k =>
        simp only [RingHom.comp_apply, RingHom.coe_coe, AlgHom.comp_apply]
        change fwd (bwdPoly (X (Sum.inr k))) = qT (X (Sum.inr k))
        have hXr : bwdPoly (X (Sum.inr k)) = algebraMap D₃ LD₃ (qD₃ (X_poly k)) :=
          MvPolynomial.eval₂Hom_X' _ _ (Sum.inr k)
        have hfwd_k : fwd (algebraMap D₃ LD₃ (qD₃ (X_poly k))) = fwd₀ (qD₃ (X_poly k)) :=
          IsLocalization.lift_eq _ _
        rw [hXr, hfwd_k]
        exact hfwd_Xpoly k
  have hbf : bwd.comp fwd = AlgHom.id A LD₃ := by
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers c₃)
    apply RingHom.ext
    intro y
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h1 : fwd (algebraMap D₃ LD₃ (Ideal.Quotient.mk I₃ p)) = fwdPoly p :=
      IsLocalization.lift_eq _ _
    change bwd (fwd (algebraMap D₃ LD₃ (Ideal.Quotient.mk I₃ p))) =
      algebraMap D₃ LD₃ (Ideal.Quotient.mk I₃ p)
    rw [h1]
    change (bwd.comp fwdPoly) p = ((IsScalarTower.toAlgHom A D₃ LD₃).comp qD₃) p
    congr 1
    apply AlgHom.toRingHom_injective
    apply MvPolynomial.ringHom_ext
    · intro d
      change bwd (fwdPoly (MvPolynomial.C d)) = algebraMap D₃ LD₃ (qD₃ (MvPolynomial.C d))
      rw [hfwd_C]
      exact hbwd_C d
    · intro v
      cases v with
      | inl i =>
        change bwd (fwdPoly (X (Sum.inl i))) = algebraMap D₃ LD₃ (qD₃ (X (Sum.inl i)))
        rw [hfwd_Xl]
        change MvPolynomial.eval₂Hom fromL₁.toRingHom _ (X (Sum.inl i)) = _
        rw [MvPolynomial.eval₂Hom_X']
        rfl
      | inr k =>
        change bwd (fwdPoly (X (Sum.inr k))) = algebraMap D₃ LD₃ (qD₃ (X (Sum.inr k)))
        rw [hfwd_Xr]
        have hcLD_unit : IsUnit (algebraMap D₃ LD₃ c₃) :=
          IsLocalization.Away.algebraMap_isUnit c₃
        apply (hcLD_unit.pow 3).mul_left_cancel
        have hc_from : fromL₁ cL = algebraMap D₃ LD₃ c₃ := IsLocalization.lift_eq _ _
        have hcinv_from : fromL₁ cInv * algebraMap D₃ LD₃ c₃ = 1 := by
          rw [← hc_from, ← map_mul, hinv_cL, map_one]
        have hbwd_tVal : bwd (tVal k) = fromL₁ cInv ^ 3 *
            (algebraMap D₃ LD₃ (qD₃ (X_poly k)) -
              algebraMap D₃ LD₃ (qD₃ (MvPolynomial.C (P k))) -
              (algebraMap D₃ LD₃ c₃) ^ 2 *
                ∑ i : Fin m, algebraMap D₃ LD₃ (qD₃ (MvPolynomial.C (H k i))) *
                  algebraMap D₃ LD₃ (qD₃ (X (Sum.inl i)))) := by
          dsimp only [tVal]
          change bwdPoly _ = _
          simp only [map_mul, map_sub, map_sum, map_pow]
          have hC_inv : bwdPoly (MvPolynomial.C cInv) = fromL₁ cInv :=
            MvPolynomial.eval₂Hom_C _ _ cInv
          have hC_cL : bwdPoly (MvPolynomial.C cL) = algebraMap D₃ LD₃ c₃ := by
            rw [show bwdPoly (MvPolynomial.C cL) = fromL₁ cL from
              MvPolynomial.eval₂Hom_C _ _ cL, hc_from]
          have hXr_eq : bwdPoly (X (Sum.inr k)) = algebraMap D₃ LD₃ (qD₃ (X_poly k)) :=
            MvPolynomial.eval₂Hom_X' _ _ (Sum.inr k)
          have hXl_eq (i : Fin m) : bwdPoly (X (Sum.inl i)) =
              algebraMap D₃ LD₃ (qD₃ (X (Sum.inl i))) :=
            MvPolynomial.eval₂Hom_X' _ _ (Sum.inl i)
          simp only [hC_inv, hC_cL, hXr_eq, hXl_eq, hbwd_C]
        rw [hbwd_tVal, ← mul_assoc, ← mul_pow,
          mul_comm (algebraMap D₃ LD₃ c₃), hcinv_from,
          one_pow, one_mul, hX k]
        simp only [map_add, map_mul, map_pow, map_sum]
        change _ = (algebraMap D₃ LD₃ c₃) ^ 3 * algebraMap D₃ LD₃ (qD₃ (X (Sum.inr k)))
        have hc3_eq : algebraMap D₃ LD₃ (qD₃ (MvPolynomial.C c)) =
            algebraMap D₃ LD₃ c₃ := rfl
        rw [hc3_eq]
        ring
  refine ⟨AlgEquiv.ofAlgHom fwd bwd hfb hbf, fun d ↦ ?_, fun k ↦ ?_⟩
  · change fwd (algebraMap D₃ LD₃ (Ideal.Quotient.mk I₃ (MvPolynomial.C d))) = _
    rw [show fwd (algebraMap D₃ LD₃ (Ideal.Quotient.mk I₃ (MvPolynomial.C d))) =
      fwdPoly (MvPolynomial.C d) from IsLocalization.lift_eq _ _]
    exact hfwd_C d
  · change fwd (algebraMap D₃ LD₃ (Ideal.Quotient.mk I₃ (X_poly k))) = _
    rw [show fwd (algebraMap D₃ LD₃ (Ideal.Quotient.mk I₃ (X_poly k))) =
      fwdPoly (X_poly k) from IsLocalization.lift_eq _ _]
    exact hfwd_Xpoly k

end ElkikD3Localization

/-! ### 4. Prime-to-Principal Spreading of Smooth Factorization -/

section Spreading

/-- If `B` is a finitely presented `A`-algebra mapping to `R` via `φ`, `q` is a prime ideal of
`R`, and `Localization.AtPrime q` has smooth factorization over `A`, then there exists `s ∉ q`
such that `B → Localization.Away s` factors through a smooth `A`-algebra. -/
theorem exists_away_factorization_of_atPrime {A B R : Type u} [CommRing A] [CommRing B]
    [CommRing R] [Algebra A B] [Algebra A R] [Algebra.FinitePresentation A B]
    (φ : B →ₐ[A] R) (q : Ideal R) [q.IsPrime]
    (hq : HasSmoothFactorization A (Localization.AtPrime q)) :
    ∃ (s : R) (_ : s ∉ q) (C : Type u) (_ : CommRing C) (_ : Algebra A C)
      (gC : B →ₐ[A] C) (ψC : C →ₐ[A] Localization.Away s),
      Algebra.Smooth A C ∧
      ψC.comp gC = (IsScalarTower.toAlgHom A R (Localization.Away s)).comp φ := by
  classical
  obtain ⟨C, _, _, gC, ψq, hC_sm, hψq_comp⟩ :=
    hq B ((IsScalarTower.toAlgHom A R (Localization.AtPrime q)).comp φ)
  obtain ⟨nB, mB, rB, ⟨eB⟩⟩ := exists_mvPolynomial_quotient_equiv (A := A) (B := B)
  obtain ⟨nC, mC, rC, ⟨eC⟩⟩ := exists_mvPolynomial_quotient_equiv (A := A) (B := C)
  let Bpres := MvPolynomial (Fin nB) A ⧸ Ideal.span (Set.range rB)
  let Cpres := MvPolynomial (Fin nC) A ⧸ Ideal.span (Set.range rC)
  let ψCp : Cpres →ₐ[A] Localization.AtPrime q := ψq.comp eC.toAlgHom
  let gBC : Bpres →ₐ[A] Cpres := eC.symm.toAlgHom.comp (gC.comp eB.toAlgHom)
  let φB : Bpres →ₐ[A] R := φ.comp eB.toAlgHom
  -- Write each `ψCp (X i) = y i / t i` (`t i ∉ q`).
  have hy_ex (i : Fin nC) : ∃ (y : R) (t : q.primeCompl),
      algebraMap R (Localization.AtPrime q) t.val * ψCp (Ideal.Quotient.mk _ (X i)) =
        algebraMap R (Localization.AtPrime q) y := by
    obtain ⟨⟨y, t⟩, hy⟩ :=
      IsLocalization.surj q.primeCompl (ψCp (Ideal.Quotient.mk _ (X i)))
    exact ⟨y, t, by rw [mul_comm]; exact hy⟩
  choose y₀ t₀ hy₀ using hy_ex
  let tProd : q.primeCompl := ∏ i : Fin nC, t₀ i
  let y : Fin nC → R := fun i ↦ (∏ j ∈ Finset.univ.erase i, (t₀ j : R)) * y₀ i
  have hy_spec (i : Fin nC) :
      algebraMap R (Localization.AtPrime q) tProd.val * ψCp (Ideal.Quotient.mk _ (X i)) =
        algebraMap R (Localization.AtPrime q) (y i) := by
    have hprod : (tProd : R) = (∏ j ∈ Finset.univ.erase i, (t₀ j : R)) * (t₀ i : R) := by
      have hcoe : (tProd : R) = ∏ j : Fin nC, (t₀ j : R) :=
        map_prod q.primeCompl.subtype _ _
      rw [hcoe, ← Finset.mul_prod_erase Finset.univ (fun j ↦ (t₀ j : R)) (Finset.mem_univ i),
        mul_comm]
    rw [hprod, map_mul, mul_assoc, hy₀ i, ← map_mul]
  -- Pick polynomial lifts `P α` of `gBC (X α)`.
  have hP_ex (α : Fin nB) : ∃ p : MvPolynomial (Fin nC) A,
      Ideal.Quotient.mk (Ideal.span (Set.range rC)) p = gBC (Ideal.Quotient.mk _ (X α)) :=
    Ideal.Quotient.mk_surjective _
  choose P hP using hP_ex
  -- Work inside `Localization.Away tProd.1`: `evT : A[X_C] → R_{tProd}`, `X_i ↦ y i / tProd`.
  let Lt := Localization.Away (tProd : R)
  have ht_unit : IsUnit (algebraMap R Lt (tProd : R)) := IsLocalization.Away.algebraMap_isUnit _
  let yLt : Fin nC → Lt := fun i ↦ ↑(ht_unit.unit⁻¹) * algebraMap R Lt (y i)
  let evT : MvPolynomial (Fin nC) A →ₐ[A] Lt := MvPolynomial.aeval yLt
  -- Map `Lt → Localization.AtPrime q`.
  have ht_unit_q : IsUnit (algebraMap R (Localization.AtPrime q) (tProd : R)) :=
    IsLocalization.map_units (Localization.AtPrime q) tProd
  have ht_unit_q' : IsUnit ((IsScalarTower.toAlgHom A R (Localization.AtPrime q)) (tProd : R)) :=
    ht_unit_q
  let ιLt : Lt →ₐ[A] Localization.AtPrime q :=
    IsLocalization.Away.liftAlgHom (tProd : R) ht_unit_q'
  have hιLt_y (i : Fin nC) : ιLt (yLt i) = ψCp (Ideal.Quotient.mk _ (X i)) := by
    apply ht_unit_q.mul_left_cancel
    have ht_map : ιLt (algebraMap R Lt (tProd : R)) =
        algebraMap R (Localization.AtPrime q) tProd.val :=
      IsLocalization.lift_eq _ _
    have hy_map : ιLt (algebraMap R Lt (y i)) = algebraMap R (Localization.AtPrime q) (y i) :=
      IsLocalization.lift_eq _ _
    have hmul : algebraMap R Lt (tProd : R) * yLt i = algebraMap R Lt (y i) := by
      dsimp only [yLt]
      rw [← mul_assoc, ht_unit.mul_val_inv, one_mul]
    calc algebraMap R (Localization.AtPrime q) (tProd : R) * ιLt (yLt i)
        = ιLt (algebraMap R Lt (tProd : R)) * ιLt (yLt i) := by rw [ht_map]
      _ = ιLt (algebraMap R Lt (tProd : R) * yLt i) := (map_mul _ _ _).symm
      _ = ιLt (algebraMap R Lt (y i)) := by rw [hmul]
      _ = algebraMap R (Localization.AtPrime q) (y i) := hy_map
      _ = algebraMap R (Localization.AtPrime q) (tProd : R) *
            ψCp (Ideal.Quotient.mk _ (X i)) := (hy_spec i).symm
  have hιLt_evT : ιLt.comp evT = ψCp.comp (Ideal.Quotient.mkₐ A _) := by
    ext i
    simp [evT, hιLt_y i]
    rfl
  -- Each `evT (rC j)` and `evT (P α) - algebraMap R Lt (φB (X α))` maps to `0` in `R_q`!
  -- Clear denominators in `Lt` to find `u_j, v_α ∈ q.primeCompl` killing them in `R`.
  have hkill_rC (j : Fin mC) : ∃ (u : q.primeCompl),
      algebraMap R Lt u.val * evT (rC j) = 0 := by
    obtain ⟨⟨num, denom⟩, hnd⟩ :=
      IsLocalization.surj (Submonoid.powers (tProd : R)) (evT (rC j))
    have hzero_q : algebraMap R (Localization.AtPrime q) num = 0 := by
      have h1 : ιLt (evT (rC j) * algebraMap R Lt denom.val) =
          algebraMap R (Localization.AtPrime q) num := by
        rw [hnd]
        exact IsLocalization.lift_eq _ _
      have h2 : ιLt (evT (rC j)) = 0 := by
        rw [← AlgHom.comp_apply, hιLt_evT, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self j)), map_zero]
      rw [map_mul, h2, zero_mul] at h1
      exact h1.symm
    obtain ⟨u, hu⟩ :=
      (IsLocalization.map_eq_zero_iff q.primeCompl (Localization.AtPrime q) _).mp hzero_q
    refine ⟨u, ?_⟩
    have hdenom_unit : IsUnit (algebraMap R Lt denom.val) :=
      IsLocalization.map_units Lt denom
    apply hdenom_unit.mul_right_cancel
    rw [zero_mul, mul_assoc, hnd, ← map_mul, hu, map_zero]
  have hkill_P (α : Fin nB) : ∃ (v : q.primeCompl),
      algebraMap R Lt v.val *
        (evT (P α) - algebraMap R Lt (φB (Ideal.Quotient.mk _ (X α)))) = 0 := by
    let diff := evT (P α) - algebraMap R Lt (φB (Ideal.Quotient.mk _ (X α)))
    obtain ⟨⟨num, denom⟩, hnd⟩ := IsLocalization.surj (Submonoid.powers (tProd : R)) diff
    have hzero_q : algebraMap R (Localization.AtPrime q) num = 0 := by
      have h1 : ιLt (diff * algebraMap R Lt denom.val) =
          algebraMap R (Localization.AtPrime q) num := by
        rw [hnd]
        exact IsLocalization.lift_eq _ _
      have h2 : ιLt diff = 0 := by
        dsimp only [diff]
        rw [map_sub, ← AlgHom.comp_apply, hιLt_evT, AlgHom.comp_apply,
          Ideal.Quotient.mkₐ_eq_mk, hP α]
        have hι_R : ιLt (algebraMap R Lt (φB (Ideal.Quotient.mk _ (X α)))) =
            algebraMap R (Localization.AtPrime q) (φB (Ideal.Quotient.mk _ (X α))) :=
          IsLocalization.lift_eq _ _
        rw [hι_R]
        have hcomm := AlgHom.congr_fun hψq_comp (eB (Ideal.Quotient.mk _ (X α)))
        have : ψCp (gBC (Ideal.Quotient.mk _ (X α))) =
            algebraMap R (Localization.AtPrime q) (φB (Ideal.Quotient.mk _ (X α))) := by
          simpa [ψCp, gBC, φB] using hcomm
        rw [this, sub_self]
      rw [map_mul, h2, zero_mul] at h1
      exact h1.symm
    obtain ⟨v, hv⟩ :=
      (IsLocalization.map_eq_zero_iff q.primeCompl (Localization.AtPrime q) _).mp hzero_q
    refine ⟨v, ?_⟩
    have hdenom_unit : IsUnit (algebraMap R Lt denom.val) :=
      IsLocalization.map_units Lt denom
    apply hdenom_unit.mul_right_cancel
    rw [zero_mul, mul_assoc, hnd, ← map_mul, hv, map_zero]
  choose uC huC using hkill_rC
  choose vB hvB using hkill_P
  let sSub : q.primeCompl := tProd * (∏ j : Fin mC, uC j) * (∏ α : Fin nB, vB α)
  let s : R := sSub.val
  have hs_eq : s = (tProd : R) * (∏ j : Fin mC, (uC j : R)) * (∏ α : Fin nB, (vB α : R)) := by
    have h1 : (∏ j : Fin mC, uC j : q.primeCompl).val = ∏ j : Fin mC, (uC j : R) :=
      map_prod q.primeCompl.subtype _ _
    have h2 : (∏ α : Fin nB, vB α : q.primeCompl).val = ∏ α : Fin nB, (vB α : R) :=
      map_prod q.primeCompl.subtype _ _
    change ((tProd * (∏ j : Fin mC, uC j) * (∏ α : Fin nB, vB α) : q.primeCompl) : R) = _
    rw [Submonoid.coe_mul, Submonoid.coe_mul, h1, h2]
  let Ls := Localization.Away s
  have hs_unit : IsUnit (algebraMap R Ls s) := IsLocalization.Away.algebraMap_isUnit s
  have ht_unit_s : IsUnit ((IsScalarTower.toAlgHom A R Ls) tProd.val) := by
    have hdvd : (tProd : R) ∣ s :=
      ⟨(∏ j : Fin mC, (uC j : R)) * (∏ α : Fin nB, (vB α : R)), by rw [hs_eq]; ring⟩
    exact isUnit_of_dvd_unit (map_dvd (algebraMap R Ls) hdvd) hs_unit
  let toLs : Lt →ₐ[A] Ls := IsLocalization.Away.liftAlgHom (tProd : R) ht_unit_s
  have htoLs_R (r : R) : toLs (algebraMap R Lt r) = algebraMap R Ls r := IsLocalization.lift_eq _ _
  have huC_unit (j : Fin mC) : IsUnit (algebraMap R Ls (uC j).val) := by
    have hdvd : (uC j : R) ∣ s := by
      have h1 : (uC j : R) ∣ ∏ k : Fin mC, (uC k : R) :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      have h2 : (∏ k : Fin mC, (uC k : R)) ∣ s :=
        ⟨(tProd : R) * ∏ α : Fin nB, (vB α : R), by rw [hs_eq]; ring⟩
      exact dvd_trans h1 h2
    exact isUnit_of_dvd_unit (map_dvd (algebraMap R Ls) hdvd) hs_unit
  have hvB_unit (α : Fin nB) : IsUnit (algebraMap R Ls (vB α).val) := by
    have hdvd : (vB α : R) ∣ s := by
      have h1 : (vB α : R) ∣ ∏ β : Fin nB, (vB β : R) :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ α)
      have h2 : (∏ β : Fin nB, (vB β : R)) ∣ s :=
        ⟨(tProd : R) * ∏ j : Fin mC, (uC j : R), by rw [hs_eq]; ring⟩
      exact dvd_trans h1 h2
    exact isUnit_of_dvd_unit (map_dvd (algebraMap R Ls) hdvd) hs_unit
  have hker_C : Ideal.span (Set.range rC) ≤ RingHom.ker (toLs.comp evT).toRingHom := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AlgHom.comp_apply]
    have h0 := congrArg toLs (huC j)
    rw [map_mul, map_zero, htoLs_R] at h0
    exact (huC_unit j).mul_right_eq_zero.mp h0
  let ψCp_s : Cpres →ₐ[A] Ls := Ideal.Quotient.liftₐ _ (toLs.comp evT) fun p hp ↦ hker_C hp
  let ψC : C →ₐ[A] Ls := ψCp_s.comp eC.symm.toAlgHom
  have hcomp_s : ψC.comp gC = (IsScalarTower.toAlgHom A R Ls).comp φ := by
    have hpres : ψCp_s.comp gBC = (IsScalarTower.toAlgHom A R Ls).comp φB := by
      apply AlgHom.toRingHom_injective
      apply Ideal.Quotient.ringHom_ext
      apply MvPolynomial.ringHom_ext
      · intro a
        change ψCp_s (gBC (algebraMap A Bpres a)) = algebraMap R Ls (φB (algebraMap A Bpres a))
        rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes,
          ← IsScalarTower.algebraMap_apply A R Ls]
      · intro α
        change ψCp_s (gBC (Ideal.Quotient.mk _ (X α))) =
          algebraMap R Ls (φB (Ideal.Quotient.mk _ (X α)))
        rw [← hP α]
        change toLs (evT (P α)) = algebraMap R Ls (φB (Ideal.Quotient.mk _ (X α)))
        have h0 := congrArg toLs (hvB α)
        rw [map_mul, map_sub, map_zero, htoLs_R, htoLs_R] at h0
        exact sub_eq_zero.mp ((hvB_unit α).mul_right_eq_zero.mp h0)
    ext b
    have := AlgHom.congr_fun hpres (eB.symm b)
    simpa [ψC, gBC, φB] using this
  exact ⟨s, sSub.property, C, inferInstance, inferInstance, gC, ψC, hC_sm, hcomp_s⟩

end Spreading

end Algebra
