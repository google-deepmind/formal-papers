/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovKaehler
public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovParabolicLie
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Adjoint.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.CounitPoints
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Product
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Representation
import TauCeti.Algebra.AlgebraicGroup.Connected.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.Tangent.Conjugation

/-!
# Infinitesimal Criterion for Generic Multi-Transitivity on Flag Varieties

This file combines the Kähler generic-smoothness / local-flatness criterion from
`PopovKaehler.lean` with the parabolic tangent Lie algebra identification from
`PopovParabolicLie.lean` to prove the master infinitesimal criterion for generic `n`-transitivity
of a Chevalley group `D.points K` on `(G(K) / P_J(K))^n` over an algebraically closed field `K`
of characteristic zero:

`IsGenericallyTransitiveOnFlag D K J n ↔ ∃ g : Fin n → D.points K,`
the linear map `(X, Y) ↦ (fun k ↦ X + Ad(g k)(Y k))` from `𝔤_K × 𝔭_{J, K}^n` to `𝔤_K^n` is
surjective.

## Main declarations

- `TauCeti.PopovProof.hopfPow`: iterated Hopf algebra tensor power `H^{⊗ n}` with inclusions
  `hopfPowIn`, universal lifting `hopfPowLift`, points equivalence `hopfPowPointsMulEquiv`, and
  tangent derivation equivalence `hopfPowDerivEquiv`.
- `TauCeti.PopovProof.psiAlgHom`: the coordinate morphism `O(G)^⊗n →ₐ[K] O(G) ⊗ O(P_J)^⊗n`
  dual to `(a, p_0, ..., p_{n-1}) ↦ (a * g_0 * p_0, ..., a * g_{n-1} * p_{n-1})`.
- `TauCeti.PopovProof.isGenericallyTransitiveOnFlag_iff_exists_surjective_adjoint`:
  the master infinitesimal criterion.
-/

public section

open scoped TensorProduct
open TauCeti TauCeti.DynkinType WithConv
open PaperLib.AlgebraicGeometry.SphericalFlagVariety.ChevalleyParabolic

namespace TauCeti.PopovProof

universe u

/-! ### Part 1: Iterated Hopf Algebra Tensor Powers -/

section HopfPow

variable (K : Type u) [Field K]

/-- The `n`-fold tensor power of a commutative Hopf algebra over `K`. -/
@[expose] noncomputable def hopfPow (H : _root_.CommHopfAlgCat.{u} K) :
    ℕ → _root_.CommHopfAlgCat.{u} K
  | 0 => _root_.CommHopfAlgCat.of K K
  | n + 1 => _root_.CommHopfAlgCat.of K (H ⊗[K] hopfPow H n)

/-- Finite-type instance on `hopfPow`. -/
instance hopfPow_finiteType (H : _root_.CommHopfAlgCat.{u} K) [Algebra.FiniteType K H] :
    ∀ n : ℕ, Algebra.FiniteType K (hopfPow K H n)
  | 0 => Algebra.FiniteType.of_surjective (AlgHom.id K K) Function.surjective_id
  | n + 1 => by
    have : Algebra.FiniteType K (hopfPow K H n) := hopfPow_finiteType H n
    change Algebra.FiniteType K (H ⊗[K] hopfPow K H n)
    exact Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType K H)
      (inferInstance : Algebra.FiniteType H (H ⊗[K] hopfPow K H n))

/-- Connectedness of `hopfPow` over an algebraically closed field. -/
instance hopfPow_connected [IsAlgClosed K] (H : _root_.CommHopfAlgCat.{u} K)
    [ConnectedSpace (PrimeSpectrum H)] :
    ∀ n : ℕ, ConnectedSpace (PrimeSpectrum (hopfPow K H n))
  | 0 => inferInstanceAs (ConnectedSpace (PrimeSpectrum K))
  | n + 1 =>
    (TauCeti.geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace K _).mp
      (TauCeti.geometricallyConnectedCommHopfAlgProperty.tensorProduct H (hopfPow K H n)
        ((TauCeti.geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace K H).mpr
          inferInstance)
        ((TauCeti.geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace K _).mpr
          (hopfPow_connected H n)))

/-- Domain instance on `hopfPow` over an algebraically closed field of characteristic zero. -/
instance hopfPow_isDomain [IsAlgClosed K] [CharZero K] (H : _root_.CommHopfAlgCat.{u} K)
    [Algebra.FiniteType K H] [ConnectedSpace (PrimeSpectrum H)] (n : ℕ) :
    IsDomain (hopfPow K H n) :=
  isDomain_of_connectedSpace_charZero (hopfPow K H n)

/-- Canonical `k`-th bialgebra inclusion `H →ₐc[K] hopfPow K H n`. -/
noncomputable def hopfPowIn (H : _root_.CommHopfAlgCat.{u} K) :
    ∀ {n : ℕ}, Fin n → (H →ₐc[K] hopfPow K H n)
  | 0, k => Fin.elim0 k
  | _ + 1, k =>
    Fin.cases
      (TauCeti.Bialgebra.TensorProduct.includeLeft (R := K) (H₁ := H) (H₂ := hopfPow K H _))
      (fun j ↦ (TauCeti.Bialgebra.TensorProduct.includeRight (R := K) (H₁ := H)
        (H₂ := hopfPow K H _)).comp (hopfPowIn H j))
      k

/-- The `0`-th factor inclusion into `hopfPow K H (n + 1)` is `includeLeft`. -/
@[simp] theorem hopfPowIn_zero (H : _root_.CommHopfAlgCat.{u} K) (n : ℕ) :
    hopfPowIn K H (n := n + 1) 0 =
      TauCeti.Bialgebra.TensorProduct.includeLeft (R := K) (H₁ := H) (H₂ := hopfPow K H n) := by
  rfl

/-- The `j.succ`-th factor inclusion factors through `includeRight`. -/
@[simp] theorem hopfPowIn_succ (H : _root_.CommHopfAlgCat.{u} K) {n : ℕ} (j : Fin n) :
    hopfPowIn K H (n := n + 1) j.succ =
      (TauCeti.Bialgebra.TensorProduct.includeRight (R := K) (H₁ := H)
        (H₂ := hopfPow K H n)).comp (hopfPowIn K H j) := by rfl

section
variable {K}

/-- Universal `K`-algebra lifting from `hopfPow K H n`. -/
noncomputable def hopfPowLift {H : _root_.CommHopfAlgCat.{u} K}
    {R : Type*} [CommRing R] [Algebra K R] :
    ∀ {n : ℕ}, (Fin n → (H →ₐ[K] R)) → (hopfPow K H n →ₐ[K] R)
  | 0, _ => Algebra.ofId K R
  | _ + 1, f => Algebra.TensorProduct.lift (f 0) (hopfPowLift (fun j ↦ f j.succ))
      (fun _ _ ↦ Commute.all _ _)

/-- Precomposing `hopfPowLift f` with the `k`-th inclusion `hopfPowIn K H k` recovers `f k`. -/
theorem hopfPowLift_comp_hopfPowIn {H : _root_.CommHopfAlgCat.{u} K}
    {R : Type*} [CommRing R] [Algebra K R] :
    ∀ {n : ℕ} (f : Fin n → (H →ₐ[K] R)) (k : Fin n),
      (hopfPowLift f).comp (hopfPowIn K H k).toAlgHom = f k
  | 0, _, k => Fin.elim0 k
  | n + 1, f, k => by
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · ext x
      have h0 : (hopfPowIn K H (n := n + 1) 0 : H → H ⊗[K] hopfPow K H n) x = x ⊗ₜ[K] 1 :=
        TauCeti.Bialgebra.TensorProduct.includeLeft_apply x
      rw [AlgHom.comp_apply, BialgHom.coe_toAlgHom, h0]
      exact (Algebra.TensorProduct.lift_tmul (f 0) (hopfPowLift fun j ↦ f j.succ) _ x 1).trans
        (by rw [map_one, mul_one])
    · ext x
      have hs : (hopfPowIn K H (n := n + 1) j.succ : H → H ⊗[K] hopfPow K H n) x =
          (1 : H) ⊗ₜ[K] hopfPowIn K H j x :=
        TauCeti.Bialgebra.TensorProduct.includeRight_apply (hopfPowIn K H j x)
      rw [AlgHom.comp_apply, BialgHom.coe_toAlgHom, hs]
      refine (Algebra.TensorProduct.lift_tmul (f 0) (hopfPowLift fun j ↦ f j.succ) _ 1
        (hopfPowIn K H j x)).trans ?_
      rw [map_one, one_mul]
      exact AlgHom.congr_fun (hopfPowLift_comp_hopfPowIn (fun j ↦ f j.succ) j) x

/-- Two `K`-algebra maps out of `hopfPow K H n` agree if they agree on every factor inclusion. -/
theorem hopfPow_algHom_ext {H : _root_.CommHopfAlgCat.{u} K}
    {R : Type*} [CommRing R] [Algebra K R] :
    ∀ {n : ℕ} {φ₁ φ₂ : hopfPow K H n →ₐ[K] R},
      (∀ k : Fin n, φ₁.comp (hopfPowIn K H k).toAlgHom = φ₂.comp (hopfPowIn K H k).toAlgHom) →
      φ₁ = φ₂
  | 0, _, _, _ => by ext
  | n + 1, φ₁, φ₂, h => by
    let φ₁' : H ⊗[K] hopfPow K H n →ₐ[K] R := φ₁
    let φ₂' : H ⊗[K] hopfPow K H n →ₐ[K] R := φ₂
    change φ₁' = φ₂'
    refine Algebra.TensorProduct.ext ?_ ?_
    · ext x
      have h0 : (hopfPowIn K H (n := n + 1) 0 : H → H ⊗[K] hopfPow K H n) x = x ⊗ₜ[K] 1 :=
        TauCeti.Bialgebra.TensorProduct.includeLeft_apply x
      have hx := AlgHom.congr_fun (h 0) x
      rwa [AlgHom.comp_apply, AlgHom.comp_apply, BialgHom.coe_toAlgHom, h0] at hx
    · refine hopfPow_algHom_ext fun j ↦ ?_; ext x
      have hs : (hopfPowIn K H (n := n + 1) j.succ : H → H ⊗[K] hopfPow K H n) x =
          (1 : H) ⊗ₜ[K] hopfPowIn K H j x :=
        TauCeti.Bialgebra.TensorProduct.includeRight_apply (hopfPowIn K H j x)
      have hx := AlgHom.congr_fun (h j.succ) x
      rwa [AlgHom.comp_apply, AlgHom.comp_apply, BialgHom.coe_toAlgHom, hs] at hx

/-- Any `K`-subalgebra of `hopfPow K H n` containing the image of every factor inclusion is `⊤`. -/
theorem subalgebra_eq_top_of_range_hopfPowIn_le {H : _root_.CommHopfAlgCat.{u} K} :
    ∀ {n : ℕ} (S : Subalgebra K (hopfPow K H n)),
      (∀ k : Fin n, ∀ q : H, hopfPowIn K H k q ∈ S) → S = ⊤
  | 0, S, _ => eq_top_iff.mpr fun x _ ↦ S.algebraMap_mem x
  | n + 1, S, hS => by
    let S' : Subalgebra K (H ⊗[K] hopfPow K H n) := S
    have hS' : ∀ (k : Fin (n + 1)) (q : H), (hopfPowIn K H k q : H ⊗[K] hopfPow K H n) ∈ S' := hS
    change S' = ⊤
    refine eq_top_iff.mpr fun z _ ↦ ?_
    have hright : S'.comap (TauCeti.Bialgebra.TensorProduct.includeRight (R := K) (H₁ := H)
        (H₂ := hopfPow K H n)).toAlgHom = ⊤ :=
      subalgebra_eq_top_of_range_hopfPowIn_le _ fun j q ↦ hS' j.succ q
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      rw [show a ⊗ₜ[K] b = (a ⊗ₜ[K] (1 : hopfPow K H n)) * ((1 : H) ⊗ₜ[K] b) by
        simp [Algebra.TensorProduct.tmul_mul_tmul]]
      have h0 : (hopfPowIn K H (n := n + 1) 0 : H → H ⊗[K] hopfPow K H n) a = a ⊗ₜ[K] 1 :=
        TauCeti.Bialgebra.TensorProduct.includeLeft_apply a
      refine S'.mul_mem (h0 ▸ hS' 0 a) ?_
      have hb : b ∈ S'.comap (TauCeti.Bialgebra.TensorProduct.includeRight (R := K) (H₁ := H)
          (H₂ := hopfPow K H n)).toAlgHom := hright.symm ▸ trivial
      rwa [Subalgebra.mem_comap, BialgHom.coe_toAlgHom,
        TauCeti.Bialgebra.TensorProduct.includeRight_apply] at hb
    | add x y hx hy => exact S'.add_mem (hx trivial) (hy trivial)

end

/-- The group isomorphism identifying `R`-points of `hopfPow K H n` with `Fin n`-tuples of
`R`-points of `H`. -/
noncomputable def hopfPowPointsMulEquiv (H : _root_.CommHopfAlgCat.{u} K)
    (R : Type*) [CommRing R] [Algebra K R] (n : ℕ) :
    WithConv (hopfPow K H n →ₐ[K] R) ≃* (Fin n → WithConv (H →ₐ[K] R)) where
  toFun x k := BialgHom.mapDomain (hopfPowIn K H k) x
  invFun f := toConv (hopfPowLift fun k ↦ (f k).ofConv)
  left_inv x := WithConv.ext <| hopfPow_algHom_ext fun k ↦ by
    dsimp only
    rw [ofConv_toConv, hopfPowLift_comp_hopfPowIn, BialgHom.mapDomain_apply, ofConv_toConv]
  right_inv f := by
    ext k a; dsimp only
    rw [BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.comp_apply, ofConv_toConv]
    exact AlgHom.congr_fun (hopfPowLift_comp_hopfPowIn (fun j ↦ (f j).ofConv) k) a
  map_mul' x y := by
    ext k a
    change (BialgHom.mapDomain (hopfPowIn K H k) (x * y)).ofConv a = _
    rw [map_mul]; rfl

/-- Evaluating `hopfPowPointsMulEquiv` at coordinate `k` pulls back along `hopfPowIn K H k`. -/
@[simp] theorem hopfPowPointsMulEquiv_apply (H : _root_.CommHopfAlgCat.{u} K)
    {R : Type*} [CommRing R] [Algebra K R] {n : ℕ}
    (x : WithConv (hopfPow K H n →ₐ[K] R)) (k : Fin n) :
    hopfPowPointsMulEquiv K H R n x k = BialgHom.mapDomain (hopfPowIn K H k) x := by
  rw [hopfPowPointsMulEquiv]; rfl

/-- The linear equivalence identifying tangent derivations of `hopfPow K H n` with `Fin n`-tuples
of tangent derivations of `H`. -/
noncomputable def hopfPowDerivEquiv (H : _root_.CommHopfAlgCat.{u} K) :
    ∀ n : ℕ,
      Derivation K (hopfPow K H n) (Bialgebra.CounitAlgebra K (hopfPow K H n) K) ≃ₗ[K]
        (Fin n → Derivation K H (Bialgebra.CounitAlgebra K H K))
  | 0 =>
    { toFun := fun _ ↦ Fin.elim0
      invFun := fun _ ↦ 0
      map_add' := fun _ _ ↦ funext fun k ↦ Fin.elim0 k
      map_smul' := fun _ _ ↦ funext fun k ↦ Fin.elim0 k
      left_inv := fun d ↦ by
        ext x; change 0 = d (algebraMap K K x); exact (d.map_algebraMap x).symm
      right_inv := fun _ ↦ funext fun k ↦ Fin.elim0 k }
  | n + 1 =>
    let eProd := (Derivation.tensorProductLieEquiv (R := K) (B := K) (H₁ := H)
      (H₂ := hopfPow K H n)).toLinearEquiv
    let eRec := (LinearEquiv.refl K _).prodCongr (hopfPowDerivEquiv H n)
    let eFin : (Derivation K H (Bialgebra.CounitAlgebra K H K) ×
        (Fin n → Derivation K H (Bialgebra.CounitAlgebra K H K))) ≃ₗ[K]
        (Fin (n + 1) → Derivation K H (Bialgebra.CounitAlgebra K H K)) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun f ↦ (f 0, fun j ↦ f j.succ)
        map_add' := fun _ _ ↦ by ext k; exact Fin.cases (by simp) (fun _ ↦ by simp) k
        map_smul' := fun _ _ ↦ by ext k; exact Fin.cases (by simp) (fun _ ↦ by simp) k
        left_inv := fun _ ↦ by ext <;> simp
        right_inv := fun _ ↦ by ext k; exact Fin.cases (by simp) (fun _ ↦ by simp) k }
    (eProd.trans eRec).trans eFin

/-- The `k`-th component of `hopfPowDerivEquiv` pulls back a derivation along `hopfPowIn K H k`. -/
theorem hopfPowDerivEquiv_apply (H : _root_.CommHopfAlgCat.{u} K) :
    ∀ {n : ℕ}
      (d : Derivation K (hopfPow K H n) (Bialgebra.CounitAlgebra K (hopfPow K H n) K))
      (k : Fin n),
      hopfPowDerivEquiv K H n d k = derivationComp (B := K) (hopfPowIn K H k) d
  | 0, _, k => Fin.elim0 k
  | n + 1, d, k => by
    let d' : Derivation K (H ⊗[K] hopfPow K H n)
        (Bialgebra.CounitAlgebra K (H ⊗[K] hopfPow K H n) K) := d
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · exact congrArg Prod.fst (Derivation.tensorProductLieEquiv_apply (R := K) (B := K)
        (H₁ := H) (H₂ := hopfPow K H n) d')
    · have hrec := hopfPowDerivEquiv_apply H
        (Derivation.tensorProductLieEquiv (R := K) (B := K) (H₁ := H) (H₂ := hopfPow K H n) d').2 j
      have hsnd := congrArg (derivationComp (B := K) (hopfPowIn K H j))
        (congrArg Prod.snd (Derivation.tensorProductLieEquiv_apply (R := K) (B := K)
          (H₁ := H) (H₂ := hopfPow K H n) d'))
      exact hrec.trans (hsnd.trans (by rw [← LinearMap.comp_apply, ← derivationComp_comp]; rfl))

end HopfPow

/-! ### Part 2: Coordinate Morphism and Zariski Topology Bridge -/

section ZariskiBridge

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
variable (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]

/-- Identification of `K`-points of `hopfPow K (D.chevalleyHopfAlgebra K) n` with
`Fin n → D.points K`. -/
noncomputable def pointsAEquiv (n : ℕ) :
    WithConv (hopfPow K (D.chevalleyHopfAlgebra K) n →ₐ[K] K) ≃* (Fin n → D.points K) :=
  (hopfPowPointsMulEquiv K (D.chevalleyHopfAlgebra K) K n).trans
    (MulEquiv.piCongrRight fun _ ↦ D.chevalleyPointsMulEquiv K)

omit [IsAlgClosed K] [CharZero K] in
/-- Evaluating `pointsAEquiv` at coordinate `j` extracts the `j`-th Chevalley group point. -/
@[simp] theorem pointsAEquiv_apply (n : ℕ)
    (x : WithConv (hopfPow K (D.chevalleyHopfAlgebra K) n →ₐ[K] K)) (j : Fin n) :
    pointsAEquiv D K n x j = D.chevalleyPointsMulEquiv K
      (BialgHom.mapDomain (hopfPowIn K (D.chevalleyHopfAlgebra K) j) x) := by rfl

/-- Matrix tuple associated to a tuple of `K`-points of `D`. -/
def matOfPoints {n : ℕ} (h : Fin n → D.points K) :
    Fin n → Matrix (Fin D.dim) (Fin D.dim) K :=
  fun k ↦ ((h k : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K)

/-- Polynomial coordinate evaluation `K[X_{k,r,c}] →ₐ[K] hopfPow K (D.chevalleyHopfAlgebra K) n`. -/
noncomputable def polyToHopfPow (n : ℕ) :
    MvPolynomial (Fin n × Fin D.dim × Fin D.dim) K →ₐ[K]
      hopfPow K (D.chevalleyHopfAlgebra K) n :=
  MvPolynomial.aeval fun p : Fin n × Fin D.dim × Fin D.dim ↦
    hopfPowIn K (D.chevalleyHopfAlgebra K) p.1
      ((CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra K D.dim)
        (D.chevalleyHopfIdeal K)).hom (GeneralLinear.genericMatrix K D.dim p.2.1 p.2.2))

omit [IsAlgClosed K] [CharZero K] in
/-- Evaluating `polyToHopfPow` at a point `x` equals polynomial evaluation on the matrix tuple
`matOfPoints (pointsAEquiv x)`. -/
theorem eval_polyToHopfPow {n : ℕ}
    (x : WithConv (hopfPow K (D.chevalleyHopfAlgebra K) n →ₐ[K] K))
    (P : MvPolynomial (Fin n × Fin D.dim × Fin D.dim) K) :
    x.ofConv (polyToHopfPow D K n P) =
      MvPolynomial.eval
        (fun p : Fin n × Fin D.dim × Fin D.dim ↦
          matOfPoints D K (pointsAEquiv D K n x) p.1 p.2.1 p.2.2) P := by
  have hhom : x.ofConv.comp (polyToHopfPow D K n) =
      MvPolynomial.aeval (fun p : Fin n × Fin D.dim × Fin D.dim ↦
        matOfPoints D K (pointsAEquiv D K n x) p.1 p.2.1 p.2.2) := by
    refine MvPolynomial.algHom_ext fun p ↦ ?_
    simp only [AlgHom.comp_apply, polyToHopfPow, MvPolynomial.aeval_X, matOfPoints, pointsAEquiv,
      MulEquiv.trans_apply, MulEquiv.piCongrRight_apply, hopfPowPointsMulEquiv_apply,
      D.coe_chevalleyPointsMulEquiv, GeneralLinear.pointsMulEquiv_apply,
      GeneralLinear.pointToGeneralLinear_apply, BialgHom.mapDomain_apply,
      GeneralLinear.genericMatrix_apply]
    change _ = (CommHopfAlgCat.quotientPointsHom (GeneralLinear.coordinateHopfAlgebra K D.dim)
      (D.chevalleyHopfIdeal K) (CommAlgCat.of K K)
      (toConv (x.ofConv.comp (hopfPowIn K (D.chevalleyHopfAlgebra K) p.1).toAlgHom))).ofConv _
    rw [CommHopfAlgCat.quotientPointsHom_apply]; rfl
  exact (AlgHom.congr_fun hhom P).trans rfl

/-- Product of determinants across the `n` matrix coordinates in `K[X_{k,r,c}]`. -/
noncomputable def detPoly (n : ℕ) : MvPolynomial (Fin n × Fin D.dim × Fin D.dim) K :=
  ∏ k : Fin n, Matrix.det (Matrix.of fun r c : Fin D.dim ↦ MvPolynomial.X (k, r, c))

/-- Product of determinants across the `n` factors of `hopfPow K (D.chevalleyHopfAlgebra K) n`. -/
noncomputable def detPow (n : ℕ) : hopfPow K (D.chevalleyHopfAlgebra K) n :=
  ∏ k : Fin n, hopfPowIn K (D.chevalleyHopfAlgebra K) k
    ((CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra K D.dim)
      (D.chevalleyHopfIdeal K)).hom (GeneralLinear.genericMatrix K D.dim).det)

omit [IsAlgClosed K] [CharZero K] in
private theorem polyToHopfPow_detPoly_factor (n : ℕ) (k : Fin n) :
    polyToHopfPow D K n (Matrix.det (Matrix.of fun r c : Fin D.dim ↦ MvPolynomial.X (k, r, c))) =
      hopfPowIn K (D.chevalleyHopfAlgebra K) k
        ((CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra K D.dim)
          (D.chevalleyHopfIdeal K)).hom (GeneralLinear.genericMatrix K D.dim).det) := by
  rw [AlgHom.map_det]
  change _ = ((hopfPowIn K (D.chevalleyHopfAlgebra K) k).toAlgHom.comp
    (CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra K D.dim)
      (D.chevalleyHopfIdeal K)).hom.toAlgHom) (GeneralLinear.genericMatrix K D.dim).det
  rw [AlgHom.map_det]; congr 1; ext r c; simp [polyToHopfPow]

omit [IsAlgClosed K] [CharZero K] in
private theorem polyToHopfPow_detPoly (n : ℕ) :
    polyToHopfPow D K n (detPoly D K n) = detPow D K n := by
  simp only [detPoly, detPow, map_prod, polyToHopfPow_detPoly_factor]

omit [IsAlgClosed K] [CharZero K] in
/-- `detPow` is nonvanishing at every `K`-point. -/
private theorem eval_detPow_ne_zero {n : ℕ}
    (x : WithConv (hopfPow K (D.chevalleyHopfAlgebra K) n →ₐ[K] K)) :
    x.ofConv (detPow D K n) ≠ 0 := by
  rw [← polyToHopfPow_detPoly, eval_polyToHopfPow, detPoly, map_prod]
  refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
  rw [RingHom.map_det]
  have hmat :
      (MvPolynomial.eval fun p : Fin n × Fin D.dim × Fin D.dim ↦
        matOfPoints D K (pointsAEquiv D K n x) p.1 p.2.1 p.2.2).mapMatrix
        (Matrix.of fun r c : Fin D.dim ↦ MvPolynomial.X (k, r, c)) =
      matOfPoints D K (pointsAEquiv D K n x) k := by ext r c; simp
  rw [hmat]
  exact Matrix.GeneralLinearGroup.det_ne_zero (pointsAEquiv D K n x k : GL (Fin D.dim) K)

omit [IsAlgClosed K] [CharZero K] in
/-- Every element of `hopfPow K (D.chevalleyHopfAlgebra K) n` becomes a polynomial after multiplying
by a power of `detPow`. -/
private theorem exists_pow_detPow_mul_eq_polyToHopfPow {n : ℕ}
    (a : hopfPow K (D.chevalleyHopfAlgebra K) n) :
    ∃ (m : ℕ) (P : MvPolynomial (Fin n × Fin D.dim × Fin D.dim) K),
      detPow D K n ^ m * a = polyToHopfPow D K n P := by
  let S : Subalgebra K (hopfPow K (D.chevalleyHopfAlgebra K) n) :=
    { carrier := {x | ∃ (m : ℕ) (P : MvPolynomial (Fin n × Fin D.dim × Fin D.dim) K),
        detPow D K n ^ m * x = polyToHopfPow D K n P}
      mul_mem' := fun {x y} ⟨m₁, P₁, h₁⟩ ⟨m₂, P₂, h₂⟩ ↦
        ⟨m₁ + m₂, P₁ * P₂, by rw [pow_add, map_mul, ← h₁, ← h₂]; ring⟩
      one_mem' := ⟨0, 1, by simp⟩
      add_mem' := fun {x y} ⟨m₁, P₁, h₁⟩ ⟨m₂, P₂, h₂⟩ ↦
        ⟨m₁ + m₂, detPoly D K n ^ m₂ * P₁ + detPoly D K n ^ m₁ * P₂, by
          rw [map_add, map_mul, map_mul, map_pow, map_pow, polyToHopfPow_detPoly, ← h₁, ← h₂,
            pow_add]; ring⟩
      zero_mem' := ⟨0, 0, by simp⟩
      algebraMap_mem' := fun c ↦ ⟨0, MvPolynomial.C c, by simp [polyToHopfPow]⟩ }
  suffices htop : S = ⊤ by
    have ha : a ∈ S := htop.symm ▸ trivial
    exact ha
  refine subalgebra_eq_top_of_range_hopfPowIn_le S fun k q ↦ ?_
  let πG := (CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra K D.dim)
    (D.chevalleyHopfIdeal K)).hom
  obtain ⟨y, rfl⟩ := CommHopfAlgCat.mkQuotient_surjective
    (GeneralLinear.coordinateHopfAlgebra K D.dim) (D.chevalleyHopfIdeal K) q
  let dX : MvPolynomial (Fin D.dim × Fin D.dim) K :=
    Matrix.det (Matrix.mvPolynomialX (Fin D.dim) (Fin D.dim) K)
  let z : GeneralLinear.CoordinateRing K D.dim :=
    (GeneralLinear.coordinateHopfAlgebraAlgEquiv K D.dim).symm y
  obtain ⟨⟨p, ⟨_, ⟨m, rfl⟩⟩⟩, hz⟩ := IsLocalization.mk'_surjective (Submonoid.powers dX) z
  have hmul_loc : GeneralLinear.coordinateRingMap K D.dim (dX ^ m) * z =
      GeneralLinear.coordinateRingMap K D.dim p := by
    have hspec := IsLocalization.mk'_spec' (S := GeneralLinear.CoordinateRing K D.dim)
      (M := Submonoid.powers dX) p ⟨dX ^ m, ⟨m, rfl⟩⟩
    dsimp only at hz; rw [hz] at hspec
    simpa [GeneralLinear.coordinateRingMap_apply, mul_comm] using hspec
  let fk : GeneralLinear.CoordinateRing K D.dim →ₐ[K] hopfPow K (D.chevalleyHopfAlgebra K) n :=
    ((hopfPowIn K (D.chevalleyHopfAlgebra K) k).toAlgHom.comp πG.toAlgHom).comp
      (GeneralLinear.coordinateHopfAlgebraAlgEquiv K D.dim).toAlgHom
  have hfk_eq := congrArg fk hmul_loc
  rw [map_mul] at hfk_eq
  have hfk_z : fk z = hopfPowIn K (D.chevalleyHopfAlgebra K) k (πG y) := by simp [fk, z]
  have hfk_comp : fk.comp (GeneralLinear.coordinateRingMap K D.dim) =
      (polyToHopfPow D K n).comp (MvPolynomial.rename fun rc ↦ (k, rc)) :=
    MvPolynomial.algHom_ext fun rc ↦ by
      simp [fk, polyToHopfPow, πG, GeneralLinear.genericMatrix_apply]
  have hfk_p : fk (GeneralLinear.coordinateRingMap K D.dim p) =
      polyToHopfPow D K n (MvPolynomial.rename (fun rc ↦ (k, rc)) p) :=
    AlgHom.congr_fun hfk_comp p
  have hfk_dX : fk (GeneralLinear.coordinateRingMap K D.dim (dX ^ m)) =
      (hopfPowIn K (D.chevalleyHopfAlgebra K) k
        (πG (GeneralLinear.genericMatrix K D.dim).det)) ^ m := by
    rw [map_pow, map_pow]; congr 1
    have hren : MvPolynomial.rename (fun rc : Fin D.dim × Fin D.dim ↦ (k, rc)) dX =
        Matrix.det (Matrix.of fun r c : Fin D.dim ↦ MvPolynomial.X (k, r, c)) := by
      rw [AlgHom.map_det]; congr 1; ext r c; simp [Matrix.mvPolynomialX]
    rw [← AlgHom.comp_apply fk (GeneralLinear.coordinateRingMap K D.dim) dX,
      hfk_comp, AlgHom.comp_apply, hren, polyToHopfPow_detPoly_factor]
  rw [hfk_z, hfk_p, hfk_dX] at hfk_eq
  let restPoly : MvPolynomial (Fin n × Fin D.dim × Fin D.dim) K :=
    ∏ j ∈ Finset.univ.erase k, Matrix.det (Matrix.of fun r c : Fin D.dim ↦ MvPolynomial.X (j, r, c))
  refine ⟨m, restPoly ^ m * MvPolynomial.rename (fun rc ↦ (k, rc)) p, ?_⟩
  have hdet_split : detPow D K n =
      hopfPowIn K (D.chevalleyHopfAlgebra K) k (πG (GeneralLinear.genericMatrix K D.dim).det) *
        polyToHopfPow D K n restPoly := by
    rw [detPow, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    congr 1; simp only [restPoly, map_prod, polyToHopfPow_detPoly_factor]
  rw [hdet_split, mul_pow, mul_comm _ ((polyToHopfPow D K n restPoly) ^ m), mul_assoc, hfk_eq,
    map_mul, map_pow]

omit [IsAlgClosed K] [CharZero K] in
/-- Principal open subsets of `hopfPow K (D.chevalleyHopfAlgebra K) n` map to Zariski-open subsets
of `Fin n → D.points K` under `pointsAEquiv`. -/
private theorem isOpen_pointsAEquiv_basicOpen {n : ℕ}
    (a : hopfPow K (D.chevalleyHopfAlgebra K) n) :
    @IsOpen _ (D.pointsTupleTopology K n)
      {h : Fin n → D.points K | ((pointsAEquiv D K n).symm h).ofConv a ≠ 0} := by
  obtain ⟨m, P, hP⟩ := exists_pow_detPow_mul_eq_polyToHopfPow D K a
  let instPts : TopologicalSpace (Fin n → D.points K) := D.pointsTupleTopology K n
  let instMat : TopologicalSpace (Fin n → Matrix (Fin D.dim) (Fin D.dim) K) :=
    MatrixTupleZariski.topology D.dim n K
  rw [D.pointsTupleTopology_def K n, isOpen_induced_iff]
  refine ⟨{M : Fin n → Matrix (Fin D.dim) (Fin D.dim) K |
      MvPolynomial.eval (fun p ↦ M p.1 p.2.1 p.2.2) P ≠ 0},
    MatrixTupleZariski.isOpen_principal P, ?_⟩
  ext h
  change (MvPolynomial.eval (fun p ↦ matOfPoints D K h p.1 p.2.1 p.2.2) P ≠ 0) ↔
    ((pointsAEquiv D K n).symm h).ofConv a ≠ 0
  have hev := eval_polyToHopfPow D K ((pointsAEquiv D K n).symm h) P
  rw [MulEquiv.apply_symm_apply] at hev
  rw [← hev, ← hP, map_mul, map_pow]
  exact mul_ne_zero_iff_left (pow_ne_zero m (eval_detPow_ne_zero D K _))

omit [IsAlgClosed K] [CharZero K] in
/-- Every Zariski-open neighborhood in `Fin n → D.points K` contains a nonempty principal open
subset coming from `hopfPow K (D.chevalleyHopfAlgebra K) n`. -/
theorem exists_mem_basicOpen_subset_of_isOpen {n : ℕ}
    {W : Set (Fin n → D.points K)} (hW : @IsOpen _ (D.pointsTupleTopology K n) W)
    {h₀ : Fin n → D.points K} (hh₀ : h₀ ∈ W) :
    ∃ a : hopfPow K (D.chevalleyHopfAlgebra K) n,
      a ≠ 0 ∧ ∀ x : hopfPow K (D.chevalleyHopfAlgebra K) n →ₐ[K] K,
        x a ≠ 0 → pointsAEquiv D K n (toConv x) ∈ W := by
  let instPts : TopologicalSpace (Fin n → D.points K) := D.pointsTupleTopology K n
  let instMat : TopologicalSpace (Fin n → Matrix (Fin D.dim) (Fin D.dim) K) :=
    MatrixTupleZariski.topology D.dim n K
  rw [D.pointsTupleTopology_def K n, isOpen_induced_iff] at hW
  obtain ⟨V, hV, rfl⟩ := hW
  obtain ⟨S, hS⟩ := MatrixTupleZariski.isClosed_iff_exists_zeroLocus.mp
    ((@isClosed_compl_iff _ (MatrixTupleZariski.topology D.dim n K) V).mpr hV)
  have hh₀_not : matOfPoints D K h₀ ∉ Vᶜ := fun h ↦ h hh₀
  rw [hS] at hh₀_not
  change ¬ ∀ P ∈ S, MvPolynomial.eval (fun p ↦ matOfPoints D K h₀ p.1 p.2.1 p.2.2) P = 0 at hh₀_not
  push Not at hh₀_not
  obtain ⟨P, hPS, hPne⟩ := hh₀_not
  refine ⟨polyToHopfPow D K n P, fun h0 ↦ ?_, fun x hxa ↦ ?_⟩
  · have hev := eval_polyToHopfPow D K ((pointsAEquiv D K n).symm h₀) P
    rw [MulEquiv.apply_symm_apply, h0, map_zero] at hev
    exact hPne hev.symm
  · by_contra hnot
    have hmem : matOfPoints D K (pointsAEquiv D K n (toConv x)) ∈ Vᶜ := hnot
    rw [hS] at hmem
    have hev := eval_polyToHopfPow D K (toConv x) P
    rw [ofConv_toConv, hmem P hPS] at hev
    exact hxa hev

/-- The coordinate Hopf algebra `O(G) ⊗ O(P_J)^{⊗ n}` of the domain `G × P_J^n`. -/
noncomputable abbrev domainHopfAlgebra (J : Set (Fin t.rank)) (n : ℕ) :
    _root_.CommHopfAlgCat.{u} K :=
  _root_.CommHopfAlgCat.of K
    (D.chevalleyHopfAlgebra K ⊗[K] hopfPow K (D.parabolicHopfAlgebra K J) n)

/-- Finite-type instance on `domainHopfAlgebra` over any field `K`. -/
instance domainHopfAlgebra_finiteType (J : Set (Fin t.rank)) (n : ℕ) :
    Algebra.FiniteType K (domainHopfAlgebra D K J n) :=
  Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType K (D.chevalleyHopfAlgebra K))
    (inferInstance : Algebra.FiniteType (D.chevalleyHopfAlgebra K)
      (D.chevalleyHopfAlgebra K ⊗[K] hopfPow K (D.parabolicHopfAlgebra K J) n))

/-- Connectedness of `PrimeSpectrum (domainHopfAlgebra D K J n)` over an algebraically closed field
`K` of characteristic zero. -/
instance domainHopfAlgebra_connected (J : Set (Fin t.rank)) (n : ℕ) :
    ConnectedSpace (PrimeSpectrum (domainHopfAlgebra D K J n)) :=
  (TauCeti.geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace K _).mp
    (TauCeti.geometricallyConnectedCommHopfAlgProperty.tensorProduct _ _
      ((TauCeti.geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace K _).mpr inferInstance)
      ((TauCeti.geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace K _).mpr
        inferInstance))

/-- The coordinate morphism `O(G)^{⊗ n} →ₐ[K] O(G) ⊗ O(P_J)^{⊗ n}` dual to
`(a, p_0, ..., p_{n-1}) ↦ (a * g_0 * p_0, ..., a * g_{n-1} * p_{n-1})`. -/
noncomputable def psiAlgHom (J : Set (Fin t.rank)) {n : ℕ} (g : Fin n → D.points K) :
    hopfPow K (D.chevalleyHopfAlgebra K) n →ₐ[K] domainHopfAlgebra D K J n :=
  let Q := D.chevalleyHopfAlgebra K
  let QJ := D.parabolicHopfAlgebra K J
  let B := domainHopfAlgebra D K J n
  let πJ : Q →ₐc[K] QJ := (CommHopfAlgCat.mkQuotient Q (D.parabolicHopfIdeal K J)).hom
  let ιG : Q →ₐc[K] B :=
    TauCeti.Bialgebra.TensorProduct.includeLeft (R := K) (H₁ := Q) (H₂ := hopfPow K QJ n)
  let ιP (k : Fin n) : QJ →ₐc[K] B :=
    (TauCeti.Bialgebra.TensorProduct.includeRight (R := K) (H₁ := Q) (H₂ := hopfPow K QJ n)).comp
      (hopfPowIn K QJ k)
  hopfPowLift fun k : Fin n ↦
    (toConv ιG.toAlgHom *
      AlgHom.mapValue (Algebra.ofId K B) ((D.chevalleyPointsMulEquiv K).symm (g k)) *
      toConv ((ιP k).toAlgHom.comp πJ.toAlgHom)).ofConv

private noncomputable abbrev domainInclG (J : Set (Fin t.rank)) (n : ℕ) :
    D.chevalleyHopfAlgebra K →ₐc[K] domainHopfAlgebra D K J n :=
  TauCeti.Bialgebra.TensorProduct.includeLeft (R := K)
    (H₁ := D.chevalleyHopfAlgebra K) (H₂ := hopfPow K (D.parabolicHopfAlgebra K J) n)

private noncomputable abbrev domainInclP (J : Set (Fin t.rank)) {n : ℕ} (k : Fin n) :
    D.parabolicHopfAlgebra K J →ₐc[K] domainHopfAlgebra D K J n :=
  (TauCeti.Bialgebra.TensorProduct.includeRight (R := K)
    (H₁ := D.chevalleyHopfAlgebra K) (H₂ := hopfPow K (D.parabolicHopfAlgebra K J) n)).comp
    (hopfPowIn K (D.parabolicHopfAlgebra K J) k)

omit [IsAlgClosed K] [CharZero K] in
/-- Functorial action of `psiAlgHom` on `R`-points for any commutative `K`-algebra `R`. -/
theorem mapDomain_comp_psiAlgHom {J : Set (Fin t.rank)} {n : ℕ} (g : Fin n → D.points K)
    {R : Type*} [CommRing R] [Algebra K R]
    (y : WithConv (domainHopfAlgebra D K J n →ₐ[K] R)) (k : Fin n) :
    BialgHom.mapDomain (hopfPowIn K (D.chevalleyHopfAlgebra K) k)
        (toConv (y.ofConv.comp (psiAlgHom D K J g))) =
      BialgHom.mapDomain
          (TauCeti.Bialgebra.TensorProduct.includeLeft (R := K)
            (H₁ := D.chevalleyHopfAlgebra K) (H₂ := hopfPow K (D.parabolicHopfAlgebra K J) n)) y *
        AlgHom.mapValue (Algebra.ofId K R) ((D.chevalleyPointsMulEquiv K).symm (g k)) *
        BialgHom.mapDomain
          (((TauCeti.Bialgebra.TensorProduct.includeRight (R := K)
            (H₁ := D.chevalleyHopfAlgebra K) (H₂ := hopfPow K (D.parabolicHopfAlgebra K J) n)).comp
            (hopfPowIn K (D.parabolicHopfAlgebra K J) k)).comp
            (CommHopfAlgCat.mkQuotient (D.chevalleyHopfAlgebra K)
              (D.parabolicHopfIdeal K J)).hom) y := by
  let πJ := (CommHopfAlgCat.mkQuotient (D.chevalleyHopfAlgebra K) (D.parabolicHopfIdeal K J)).hom
  have h1 : BialgHom.mapDomain (hopfPowIn K (D.chevalleyHopfAlgebra K) k)
        (toConv (y.ofConv.comp (psiAlgHom D K J g))) =
      AlgHom.mapValue y.ofConv
        (toConv (domainInclG D K J n).toAlgHom *
          AlgHom.mapValue (Algebra.ofId K (domainHopfAlgebra D K J n))
            ((D.chevalleyPointsMulEquiv K).symm (g k)) *
          toConv ((domainInclP D K J k).toAlgHom.comp πJ.toAlgHom)) := by
    apply WithConv.ext
    rw [BialgHom.mapDomain_apply, AlgHom.mapValue_apply, ofConv_toConv, ofConv_toConv,
      AlgHom.comp_assoc, psiAlgHom, hopfPowLift_comp_hopfPowIn]
  have hmapVal (z : WithConv (D.chevalleyHopfAlgebra K →ₐ[K] K)) :
      AlgHom.mapValue y.ofConv (AlgHom.mapValue (Algebra.ofId K (domainHopfAlgebra D K J n)) z) =
        AlgHom.mapValue (Algebra.ofId K R) z :=
    WithConv.ext <| AlgHom.ext fun a ↦ by
      simp only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, Algebra.ofId_apply]
      exact y.ofConv.commutes (z.ofConv a)
  have hL : AlgHom.mapValue y.ofConv (toConv (domainInclG D K J n).toAlgHom) =
      BialgHom.mapDomain (domainInclG D K J n) y :=
    WithConv.ext <| AlgHom.ext fun a ↦ by simp [AlgHom.mapValue_apply, BialgHom.mapDomain_apply]
  have hR : AlgHom.mapValue y.ofConv (toConv ((domainInclP D K J k).toAlgHom.comp πJ.toAlgHom)) =
      BialgHom.mapDomain ((domainInclP D K J k).comp πJ) y :=
    WithConv.ext <| AlgHom.ext fun a ↦ by simp [AlgHom.mapValue_apply, BialgHom.mapDomain_apply]
  rw [h1, map_mul, map_mul, hmapVal, hL, hR]

/-- `K`-points in the image of `psiAlgHom D K J g` are precisely tuples `k ↦ a * g k * p k` with
`a ∈ G(K)` and `p k ∈ P_J(K)`. -/
theorem exists_comp_psiAlgHom_iff {J : Set (Fin t.rank)} {n : ℕ}
    (g h : Fin n → D.points K) :
    (∃ y : domainHopfAlgebra D K J n →ₐ[K] K,
      y.comp (psiAlgHom D K J g) = ((pointsAEquiv D K n).symm h).ofConv) ↔
      (fun k : Fin n ↦ (h k : D.points K ⧸ D.standardParabolic K J)) ∈
        MulAction.orbit (D.points K)
          (fun k : Fin n ↦ (g k : D.points K ⧸ D.standardParabolic K J)) := by
  let Q := D.chevalleyHopfAlgebra K; let QJ := D.parabolicHopfAlgebra K J
  let πJ : Q →ₐc[K] QJ := (CommHopfAlgCat.mkQuotient Q (D.parabolicHopfIdeal K J)).hom
  let ιG := domainInclG D K J n; let ιP (k : Fin n) := domainInclP D K J k
  have hmapId (z : WithConv (Q →ₐ[K] K)) : AlgHom.mapValue (Algebra.ofId K K) z = z :=
    WithConv.ext <| AlgHom.ext fun q ↦ by simp
  constructor
  · rintro ⟨y, hy⟩
    let a : D.points K := D.chevalleyPointsMulEquiv K (BialgHom.mapDomain ιG (toConv y))
    refine ⟨a, funext fun k ↦ ?_⟩
    have hk := mapDomain_comp_psiAlgHom D K g (toConv y) k
    rw [ofConv_toConv, hy, hmapId] at hk
    have hcomp := congrArg (D.chevalleyPointsMulEquiv K) hk
    have hlhs : D.chevalleyPointsMulEquiv K
        (BialgHom.mapDomain (hopfPowIn K Q k) ((pointsAEquiv D K n).symm h)) = h k := by
      have h0 := congrFun ((pointsAEquiv D K n).apply_symm_apply h) k
      rwa [pointsAEquiv_apply] at h0
    rw [hlhs, map_mul, map_mul, MulEquiv.apply_symm_apply] at hcomp
    let pk : D.points K :=
      D.chevalleyPointsMulEquiv K (BialgHom.mapDomain ((ιP k).comp πJ) (toConv y))
    have hpk_mem : pk ∈ D.standardParabolic K J := by
      rw [← D.map_quotientPointsSubgroup_parabolicHopfIdeal K J]
      exact ⟨BialgHom.mapDomain ((ιP k).comp πJ) (toConv y),
        ⟨BialgHom.mapDomain (ιP k) (toConv y),
          (DFunLike.congr_fun (BialgHom.mapDomain_comp (ιP k) πJ) (toConv y)).symm⟩, rfl⟩
    change (a * g k : D.points K) = (h k : D.points K ⧸ D.standardParabolic K J)
    rw [QuotientGroup.eq]
    have heq : (a * g k)⁻¹ * h k = pk := by
      dsimp only [a, pk, ιG, ιP, πJ, Q, QJ]; rw [hcomp]; group
    rwa [heq]
  · rintro ⟨a, ha⟩
    have hlift (k : Fin n) :
        ∃ yp : WithConv (QJ →ₐ[K] K),
          D.chevalleyPointsMulEquiv K (BialgHom.mapDomain πJ yp) = (a * g k)⁻¹ * h k := by
      have hmem : (a * g k)⁻¹ * h k ∈ D.standardParabolic K J := QuotientGroup.eq.mp (congrFun ha k)
      rw [← D.map_quotientPointsSubgroup_parabolicHopfIdeal K J] at hmem
      obtain ⟨_, ⟨yp, rfl⟩, hq⟩ := hmem; exact ⟨yp, hq⟩
    choose yp hyp using hlift
    let y : domainHopfAlgebra D K J n →ₐ[K] K :=
      Algebra.TensorProduct.lift ((D.chevalleyPointsMulEquiv K).symm a).ofConv
        (hopfPowLift fun k ↦ (yp k).ofConv) (fun _ _ ↦ Commute.all _ _)
    refine ⟨y, ?_⟩
    have hyG : BialgHom.mapDomain ιG (toConv y) = (D.chevalleyPointsMulEquiv K).symm a := by
      apply WithConv.ext; ext q
      rw [BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.comp_apply, BialgHom.coe_toAlgHom]
      dsimp only [ιG, y]
      rw [TauCeti.Bialgebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.lift_tmul,
        map_one, mul_one]
    have hyP (k : Fin n) : BialgHom.mapDomain (ιP k) (toConv y) = yp k := by
      apply WithConv.ext; ext q
      rw [BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.comp_apply, BialgHom.coe_toAlgHom]
      dsimp only [ιP, y]
      rw [BialgHom.comp_apply, TauCeti.Bialgebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      exact AlgHom.congr_fun (hopfPowLift_comp_hopfPowIn (fun j ↦ (yp j).ofConv) k) q
    apply toConv_injective; apply (pointsAEquiv D K n).injective
    rw [MulEquiv.apply_symm_apply]; ext1 k
    have hk := mapDomain_comp_psiAlgHom D K g (toConv y) k
    rw [ofConv_toConv, hmapId] at hk
    change D.chevalleyPointsMulEquiv K
        (BialgHom.mapDomain (hopfPowIn K Q k) (toConv (y.comp (psiAlgHom D K J g)))) = h k
    rw [hk, map_mul, map_mul, hyG, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply,
      BialgHom.mapDomain_comp, MonoidHom.comp_apply, hyP k, hyp k]
    group

/-- Generic `n`-transitivity on `G(K) / P_J(K)` is equivalent to existence of a tuple `g` for
which the coordinate morphism `psiAlgHom D K J g` is injective. -/
theorem isGenericallyTransitiveOnFlag_iff_exists_injective_psiAlgHom
    (J : Set (Fin t.rank)) (n : ℕ) :
    IsGenericallyTransitiveOnFlag D K J n ↔
      ∃ g : Fin n → D.points K, Function.Injective (psiAlgHom D K J g) := by
  let A := hopfPow K (D.chevalleyHopfAlgebra K) n; let B := domainHopfAlgebra D K J n
  let q : (Fin n → D.points K) → (Fin n → D.points K ⧸ D.standardParabolic K J) :=
    fun h k ↦ (h k : D.points K ⧸ D.standardParabolic K J)
  rw [isGenericallyTransitiveOnFlag_iff_exists_dense_isOpen_subset_orbit D K J n]
  constructor
  · rintro ⟨x, U, hU, _, ⟨y₀, hy₀⟩, hUsub⟩
    choose g hg using fun k : Fin n ↦ QuotientGroup.mk_surjective (x k)
    choose h₀ hh₀ using fun k : Fin n ↦ QuotientGroup.mk_surjective (y₀ k)
    have hh₀_mem : h₀ ∈ q ⁻¹' U := by
      change q h₀ ∈ U; rwa [show q h₀ = y₀ from funext hh₀]
    obtain ⟨a, ha_ne, ha_cov⟩ := exists_mem_basicOpen_subset_of_isOpen D K
      ((D.isOpen_flagTupleTopology_iff K).mp hU) hh₀_mem
    refine ⟨g, (injective_iff_exists_nonempty_basicOpen_subset_range_points A B
      (psiAlgHom D K J g)).mpr ⟨a, ha_ne, fun z hza ↦ ?_⟩⟩
    have horb : q (pointsAEquiv D K n (toConv z)) ∈ MulAction.orbit (D.points K) (q g) := by
      rw [show q g = x from funext hg]; exact hUsub (ha_cov z hza)
    obtain ⟨y, hy⟩ := (exists_comp_psiAlgHom_iff D K g (pointsAEquiv D K n (toConv z))).mpr horb
    rw [MulEquiv.symm_apply_apply, ofConv_toConv] at hy
    exact ⟨y, hy⟩
  · rintro ⟨g, hinj⟩
    obtain ⟨a, ha_ne, hcov⟩ := (injective_iff_exists_nonempty_basicOpen_subset_range_points A B
      (psiAlgHom D K J g)).mp hinj
    let W : Set (Fin n → D.points K) := {h | ((pointsAEquiv D K n).symm h).ofConv a ≠ 0}
    have hW_ne : W.Nonempty := by
      by_contra hEmpty
      refine ha_ne (TauCeti.eq_of_forall_algHom_apply_eq (k := K) (K := K) fun z ↦ ?_)
      rw [map_zero]; by_contra hza
      exact hEmpty ⟨pointsAEquiv D K n (toConv z), by
        change ((pointsAEquiv D K n).symm (pointsAEquiv D K n (toConv z))).ofConv a ≠ 0
        rwa [MulEquiv.symm_apply_apply, ofConv_toConv]⟩
    have hW_dense : @Dense _ (D.flagTupleTopology K J n) (q '' W) := by
      rw [@dense_iff_inter_open _ (D.flagTupleTopology K J n)]
      rintro V hV ⟨z, hzV⟩
      choose h₁ hh₁ using fun k : Fin n ↦ QuotientGroup.mk_surjective (z k)
      have hh₁_mem : h₁ ∈ q ⁻¹' V := by
        change q h₁ ∈ V; rwa [show q h₁ = z from funext hh₁]
      obtain ⟨b, hb_ne, hb_cov⟩ := exists_mem_basicOpen_subset_of_isOpen D K
        ((D.isOpen_flagTupleTopology_iff K).mp hV) hh₁_mem
      have hab_ne : a * b ≠ 0 := mul_ne_zero ha_ne hb_ne
      have hex : ∃ y : A →ₐ[K] K, y (a * b) ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hab_ne (TauCeti.eq_of_forall_algHom_apply_eq (k := K) (K := K) fun y ↦
          (hall y).trans (map_zero y).symm)
      obtain ⟨y, hy⟩ := hex
      rw [map_mul] at hy
      let h := pointsAEquiv D K n (toConv y)
      refine ⟨q h, hb_cov y (right_ne_zero_of_mul hy), h, ?_, rfl⟩
      change ((pointsAEquiv D K n).symm h).ofConv a ≠ 0
      rw [MulEquiv.symm_apply_apply, ofConv_toConv]
      exact left_ne_zero_of_mul hy
    refine ⟨q g, q '' W, D.isOpenMap_multipleFlagQuotient K (fun _ ↦ J) W
      (isOpen_pointsAEquiv_basicOpen D K a), hW_dense, hW_ne.image q, ?_⟩
    rintro _ ⟨h, hhW, rfl⟩
    exact (exists_comp_psiAlgHom_iff D K g h).mp (hcov ((pointsAEquiv D K n).symm h).ofConv hhW)

end ZariskiBridge

/-! ### Part 3: Cotangent-Derivation Duality and Dual-Number Differential -/

section Differential

variable {K : Type u} [Field K]

/-- The derivation-precomposition linear map dual to `cotangentMapOfCounitPreserving`. -/
noncomputable def derivationPrecomp {A B : Type u} [CommRing A] [HopfAlgebra K A]
    [CommRing B] [HopfAlgebra K B] (φ : A →ₐ[K] B)
    (hφ : (Bialgebra.counitAlgHom K B).comp φ = Bialgebra.counitAlgHom K A) :
    Derivation K B (Bialgebra.CounitAlgebra K B K) →ₗ[K]
      Derivation K A (Bialgebra.CounitAlgebra K A K) :=
  (Derivation.cotangentLinearEquiv (R := K) (A := A) (B := K)).toLinearMap ∘ₗ
    (cotangentMapOfCounitPreserving φ hφ).dualMap ∘ₗ
    (Derivation.cotangentLinearEquiv (R := K) (A := B) (B := K)).symm.toLinearMap

private theorem algEquivSelf_derivationPrecomp_apply {A B : Type u} [CommRing A] [HopfAlgebra K A]
    [CommRing B] [HopfAlgebra K B] (φ : A →ₐ[K] B)
    (hφ : (Bialgebra.counitAlgHom K B).comp φ = Bialgebra.counitAlgHom K A)
    (d : Derivation K B (Bialgebra.CounitAlgebra K B K)) (a : A) :
    Bialgebra.CounitAlgebra.algEquivSelf K A K (derivationPrecomp φ hφ d a) =
      Bialgebra.CounitAlgebra.algEquivSelf K B K (d (φ a)) := by
  change Bialgebra.CounitAlgebra.algEquivSelf K A K
      (Derivation.cotangentLinearEquiv (R := K) (A := A) (B := K)
        (((Derivation.cotangentLinearEquiv (R := K) (A := B) (B := K)).symm d).comp
          (cotangentMapOfCounitPreserving φ hφ)) a) = _
  rw [Derivation.algEquivSelf_cotangentLinearEquiv_apply, LinearMap.comp_apply,
    cotangentMapOfCounitPreserving_cotangentMap,
    ← Derivation.algEquivSelf_cotangentLinearEquiv_apply, LinearEquiv.apply_symm_apply]

/-- Injectivity of the cotangent map is equivalent to surjectivity of `derivationPrecomp`. -/
theorem injective_cotangentMap_iff_surjective_derivationPrecomp
    {A B : Type u} [CommRing A] [HopfAlgebra K A] [CommRing B] [HopfAlgebra K B]
    (φ : A →ₐ[K] B)
    (hφ : (Bialgebra.counitAlgHom K B).comp φ = Bialgebra.counitAlgHom K A) :
    Function.Injective (cotangentMapOfCounitPreserving φ hφ) ↔
      Function.Surjective (derivationPrecomp φ hφ) := by
  rw [← LinearMap.dualMap_surjective_iff]
  let eA := Derivation.cotangentLinearEquiv (R := K) (A := A) (B := K)
  let eB := Derivation.cotangentLinearEquiv (R := K) (A := B) (B := K)
  constructor
  · intro hsurj dA
    obtain ⟨β, hβ⟩ := hsurj (eA.symm dA)
    refine ⟨eB β, ?_⟩
    change eA ((cotangentMapOfCounitPreserving φ hφ).dualMap (eB.symm (eB β))) = dA
    rw [LinearEquiv.symm_apply_apply, hβ, LinearEquiv.apply_symm_apply]
  · intro hsurj α
    obtain ⟨dB, hdB⟩ := hsurj (eA α)
    exact ⟨eB.symm dB, eA.injective hdB⟩

/-- Composing `Derivation.dualNumberPoint d` with a counit-preserving map corresponds to
`derivationPrecomp`. -/
theorem comp_dualNumberPoint {A B : Type u} [CommRing A] [HopfAlgebra K A]
    [CommRing B] [HopfAlgebra K B] (φ : A →ₐ[K] B)
    (hφ : (Bialgebra.counitAlgHom K B).comp φ = Bialgebra.counitAlgHom K A)
    (d : Derivation K B (Bialgebra.CounitAlgebra K B K)) :
    toConv (d.dualNumberPoint.ofConv.comp φ) = (derivationPrecomp φ hφ d).dualNumberPoint := by
  apply WithConv.ext; ext a
  · simp only [AlgHom.comp_apply, Derivation.dualNumberPoint_apply, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero, Algebra.algebraMap_self,
      RingHom.id_apply]
    simpa only [AlgHom.comp_apply, Bialgebra.counitAlgHom_apply] using AlgHom.congr_fun hφ a
  · simp only [AlgHom.comp_apply, Derivation.dualNumberPoint_apply, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
      algEquivSelf_derivationPrecomp_apply]

/-- Conjugating `Derivation.dualNumberPoint d` by a constant dual-number point `h` corresponds to
`Derivation.adDerivation`. -/
theorem constDual_mul_dualNumberPoint_mul_inv {H : Type u} [CommRing H] [HopfAlgebra K H]
    (h : WithConv (H →ₐ[K] K)) (d : Derivation K H (Bialgebra.CounitAlgebra K H K)) :
    AlgHom.mapValue (Algebra.ofId K (DualNumber K)) h * d.dualNumberPoint *
      (AlgHom.mapValue (Algebra.ofId K (DualNumber K)) h)⁻¹ =
      (Derivation.adDerivation K (Derivation.pointInCounitAlgebra K h) d).dualNumberPoint := by
  rw [← TauCeti.HopfAlgebra.mapDomain_pointConjugationBialgEquiv,
    Derivation.mapDomain_dualNumberPoint,
    TauCeti.derivationComp_pointConjugationBialgEquiv,
    Derivation.mapValue_ofId_eq_pointInCounitAlgebra]

end Differential

/-! ### Part 4: Identifying the Differential with the Adjoint Map on `𝔤_K` -/

section MasterCriterion

attribute [local instance 100] LieRing.ofAssociativeRing

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
variable (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]

private noncomputable def chevalleySubalgebraMatrixEquiv :
    (D.chevalleyHopfIdeal K).lieSubalgebra (B := K) ≃ₗ[K] lieImage D K :=
  let e := GeneralLinear.tangentLieEquivMatrix (R := K) (B := K) D.dim
  let f : (D.chevalleyHopfIdeal K).lieSubalgebra (B := K) →ₗ[K] lieImage D K :=
    { toFun := fun d ↦
        ⟨e d.val, by rw [← map_tangentLieEquivMatrix_chevalleyHopfIdeal D K]; exact ⟨d.val,
            d.property, rfl⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun c d ↦ Subtype.ext (by simp [e]) }
  LinearEquiv.ofBijective f
    ⟨fun _ _ h ↦ Subtype.ext (e.injective (congrArg Subtype.val h)),
     fun ⟨_, hX⟩ ↦ by
       rw [← map_tangentLieEquivMatrix_chevalleyHopfIdeal D K] at hX
       obtain ⟨d, hd, rfl⟩ := hX; exact ⟨⟨d, hd⟩, rfl⟩⟩

/-- Linear equivalence `K ⊗[ℚ] t.lieAlgebra ht ≃ₗ[K] Derivation K (D.chevalleyHopfAlgebra K) _`. -/
noncomputable def chevalleyTangentEquiv :
    (K ⊗[ℚ] t.lieAlgebra ht) ≃ₗ[K]
      Derivation K (D.chevalleyHopfAlgebra K)
        (Bialgebra.CounitAlgebra K (D.chevalleyHopfAlgebra K) K) :=
  ((lieImageEquiv D K).toLinearEquiv.trans (chevalleySubalgebraMatrixEquiv D K).symm).trans
    (HopfIdeal.quotientLieEquiv (B := K) (D.chevalleyHopfIdeal K)).toLinearEquiv.symm

/-- Computing `tangentMatrix` after `quotientLieHom` on `chevalleyTangentEquiv` recovers
`lieRepMatrix`. -/
theorem tangentMatrix_quotientLieHom_chevalleyTangentEquiv (x : K ⊗[ℚ] t.lieAlgebra ht) :
    GeneralLinear.tangentMatrix D.dim
        (HopfIdeal.quotientLieHom (D.chevalleyHopfIdeal K) (chevalleyTangentEquiv D K x)) =
      lieRepMatrix D K x := by
  have h1 : HopfIdeal.quotientLieHom (D.chevalleyHopfIdeal K) (chevalleyTangentEquiv D K x) =
      ((chevalleySubalgebraMatrixEquiv D K).symm (lieImageEquiv D K x)).val := by
    rw [← HopfIdeal.quotientLieEquiv_apply_coe]
    exact congrArg Subtype.val
      ((HopfIdeal.quotientLieEquiv (B := K) (D.chevalleyHopfIdeal K)).apply_symm_apply _)
  rw [h1, ← GeneralLinear.tangentLieEquivMatrix_apply]
  have h2 := congrArg Subtype.val
    ((chevalleySubalgebraMatrixEquiv D K).apply_symm_apply (lieImageEquiv D K x))
  rwa [coe_lieImageEquiv_apply] at h2

/-- Under `chevalleyTangentEquiv`, `Derivation.adDerivation` corresponds to `adjointLieEquiv`. -/
theorem chevalleyTangentEquiv_adjointLieEquiv
    (h : WithConv (D.chevalleyHopfAlgebra K →ₐ[K] K)) (x : K ⊗[ℚ] t.lieAlgebra ht) :
    chevalleyTangentEquiv D K (adjointLieEquiv D K (D.chevalleyPointsMulEquiv K h) x) =
      Derivation.adDerivation K (Derivation.pointInCounitAlgebra K h)
        (chevalleyTangentEquiv D K x) := by
  let πG := (CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra K D.dim)
    (D.chevalleyHopfIdeal K)).hom
  apply HopfIdeal.quotientLieHom_injective (B := K) (D.chevalleyHopfIdeal K)
  apply (GeneralLinear.tangentLieEquivMatrix (R := K) (B := K) D.dim).injective
  change GeneralLinear.tangentLieEquivMatrix (R := K) (B := K) D.dim _ =
    GeneralLinear.tangentLieEquivMatrix (R := K) (B := K) D.dim _
  rw [GeneralLinear.tangentLieEquivMatrix_apply, GeneralLinear.tangentLieEquivMatrix_apply,
    tangentMatrix_quotientLieHom_chevalleyTangentEquiv, lieRepMatrix_adjointLieEquiv]
  have hcomm : HopfIdeal.quotientLieHom (D.chevalleyHopfIdeal K)
      (Derivation.adDerivation K (Derivation.pointInCounitAlgebra K h)
        (chevalleyTangentEquiv D K x)) =
      Derivation.adDerivation K (Derivation.pointInCounitAlgebra K (BialgHom.mapDomain πG h))
        (HopfIdeal.quotientLieHom (D.chevalleyHopfIdeal K) (chevalleyTangentEquiv D K x)) := by
    rw [HopfIdeal.quotientLieHom_apply, HopfIdeal.quotientLieHom_apply]
    change derivationComp (B := K) πG _ =
      Derivation.adDerivation K _ (derivationComp (B := K) πG _)
    rw [TauCeti.derivationComp_adDerivation]
    congr 1
    simpa only [toConv_ofConv, ← BialgHom.mapDomain_apply] using
      (Derivation.pointInCounitAlgebra_comp K πG h.ofConv).symm
  rw [hcomm, GeneralLinear.tangentMatrix_adDerivation,
    tangentMatrix_quotientLieHom_chevalleyTangentEquiv]
  have hcounit : GeneralLinear.counitPointsMulEquiv D.dim
      (Derivation.pointInCounitAlgebra K (BialgHom.mapDomain πG h)) =
      (D.chevalleyPointsMulEquiv K h : Matrix.GeneralLinearGroup (Fin D.dim) K) := by
    rw [GeneralLinear.counitPointsMulEquiv_eq_pointsMulEquiv, D.coe_chevalleyPointsMulEquiv K h]
    congr 1; apply WithConv.ext; ext a
    simp only [Derivation.pointInCounitAlgebra_eq_pointsMulEquiv_symm,
      AlgHom.mapValue_apply, BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.comp_apply,
      Bialgebra.CounitAlgebra.pointsMulEquiv_symm_apply]
    change (Bialgebra.CounitAlgebra.algEquivSelf K _ K)
        ((Bialgebra.CounitAlgebra.algEquivSelf K _ K).symm (h.ofConv (πG a))) = _
    rw [AlgEquiv.apply_symm_apply, CommHopfAlgCat.quotientPointsHom_apply]; rfl
  rw [hcounit]

/-- Under `chevalleyTangentEquiv`, tangent derivations of `D.parabolicHopfAlgebra K J` pull back
to `parabolicLieSubalgebra t ht J K`. -/
theorem range_derivationComp_parabolic_eq (J : Set (Fin t.rank)) :
    LinearMap.range
        ((chevalleyTangentEquiv D K).symm.toLinearMap.comp
          (derivationComp (B := K)
            (CommHopfAlgCat.mkQuotient (D.chevalleyHopfAlgebra K)
              (D.parabolicHopfIdeal K J)).hom)) =
      (parabolicLieSubalgebra t ht J K).toSubmodule := by
  let πJ := (CommHopfAlgCat.mkQuotient (D.chevalleyHopfAlgebra K) (D.parabolicHopfIdeal K J)).hom
  ext x; constructor
  · rintro ⟨dP, hdP⟩
    have hmat : GeneralLinear.tangentMatrix D.dim
        (HopfIdeal.quotientLieHom (D.chevalleyHopfIdeal K) (derivationComp (B := K) πJ dP)) =
        lieRepMatrix D K x := by
      have hd : derivationComp (B := K) πJ dP = chevalleyTangentEquiv D K x :=
        (chevalleyTangentEquiv D K).symm.injective (by rwa [LinearEquiv.symm_apply_apply])
      rw [hd, tangentMatrix_quotientLieHom_chevalleyTangentEquiv]
    have hmem : lieRepMatrix D K x ∈ (parabolicLieSubalgebra t ht J K).map (lieRepMatrix D K) := by
      rw [← map_tangentLieEquivMatrix_parabolicHopfIdeal t ht D K J, ← hmat,
        ← GeneralLinear.tangentLieEquivMatrix_apply]
      refine ⟨HopfIdeal.quotientLieHom (D.chevalleyHopfIdeal K) (derivationComp (B := K) πJ dP),
        ⟨derivationComp (B := K) πJ dP, ?_, rfl⟩, rfl⟩
      change derivationComp (Bialgebra.Quotient.mkBialgHom (D.parabolicHopfIdeal K J).toIdeal) dP ∈
        _
      rw [← HopfIdeal.quotientLieHom_apply, ← HopfIdeal.quotientLieEquiv_apply_coe]
      exact (HopfIdeal.quotientLieEquiv (B := K) (D.parabolicHopfIdeal K J) dP).property
    obtain ⟨y, hy, hyx⟩ := hmem
    rwa [← lieRepMatrix_injective D K hyx]
  · intro hx
    have hmem : lieRepMatrix D K x ∈
        (((D.parabolicHopfIdeal K J).lieSubalgebra (B := K)).map
          (HopfIdeal.quotientLieHom (B := K) (D.chevalleyHopfIdeal K))).map
          (GeneralLinear.tangentLieEquivMatrix (R := K) (B := K) D.dim).toLieHom := by
      rw [map_tangentLieEquivMatrix_parabolicHopfIdeal t ht D K J]; exact ⟨x, hx, rfl⟩
    obtain ⟨_, ⟨dG, hdG, rfl⟩, hX⟩ := hmem
    let dP := (HopfIdeal.quotientLieEquiv (B := K) (D.parabolicHopfIdeal K J)).symm ⟨dG, hdG⟩
    refine ⟨dP, (chevalleyTangentEquiv D K).injective ?_⟩
    change (chevalleyTangentEquiv D K)
        ((chevalleyTangentEquiv D K).symm (derivationComp (B := K) πJ dP)) = _
    rw [LinearEquiv.apply_symm_apply]
    apply HopfIdeal.quotientLieHom_injective (B := K) (D.chevalleyHopfIdeal K)
    apply (GeneralLinear.tangentLieEquivMatrix (R := K) (B := K) D.dim).injective
    have hdP : derivationComp (B := K) πJ dP = dG := by
      change derivationComp (Bialgebra.Quotient.mkBialgHom (D.parabolicHopfIdeal K J).toIdeal) dP =
        dG
      rw [← HopfIdeal.quotientLieHom_apply, ← HopfIdeal.quotientLieEquiv_apply_coe]
      exact congrArg Subtype.val
        ((HopfIdeal.quotientLieEquiv (B := K) (D.parabolicHopfIdeal K J)).apply_symm_apply _)
    rw [hdP]
    change GeneralLinear.tangentLieEquivMatrix (R := K) (B := K) D.dim _ =
      GeneralLinear.tangentLieEquivMatrix (R := K) (B := K) D.dim _
    rw [GeneralLinear.tangentLieEquivMatrix_apply, GeneralLinear.tangentLieEquivMatrix_apply,
      tangentMatrix_quotientLieHom_chevalleyTangentEquiv]
    simpa [LieEquiv.coe_toLieHom, GeneralLinear.tangentLieEquivMatrix_apply] using hX

omit [IsAlgClosed K] [CharZero K] in
/-- Differential formula for the `k`-th component of `translatedAlgHom (psiAlgHom D K J g) y0`. -/
private theorem derivationComp_derivationPrecomp_translated_psiAlgHom {J : Set (Fin t.rank)}
    {n : ℕ} (g : Fin n → D.points K) (y0 : WithConv (domainHopfAlgebra D K J n →ₐ[K] K))
    (dB : Derivation K (domainHopfAlgebra D K J n)
      (Bialgebra.CounitAlgebra K (domainHopfAlgebra D K J n) K)) (k : Fin n) :
    let Q := D.chevalleyHopfAlgebra K
    let QJ := D.parabolicHopfAlgebra K J
    let B := domainHopfAlgebra D K J n
    let πJ : Q →ₐc[K] QJ := (CommHopfAlgCat.mkQuotient Q (D.parabolicHopfIdeal K J)).hom
    let ιG : Q →ₐc[K] B :=
      TauCeti.Bialgebra.TensorProduct.includeLeft (R := K) (H₁ := Q) (H₂ := hopfPow K QJ n)
    let ιP : QJ →ₐc[K] B :=
      (TauCeti.Bialgebra.TensorProduct.includeRight (R := K) (H₁ := Q)
        (H₂ := hopfPow K QJ n)).comp (hopfPowIn K QJ k)
    derivationComp (B := K) (hopfPowIn K Q k)
        (derivationPrecomp (translatedAlgHom (psiAlgHom D K J g) y0)
          (counitAlgHom_comp_translatedAlgHom (psiAlgHom D K J g) y0) dB) =
      Derivation.adDerivation K
          (Derivation.pointInCounitAlgebra K ((D.chevalleyPointsMulEquiv K).symm (g k) *
            BialgHom.mapDomain (ιP.comp πJ) y0)⁻¹)
          (derivationComp (B := K) ιG dB) +
        derivationComp (B := K) πJ (derivationComp (B := K) ιP dB) := by
  intro Q QJ B πJ ιG ιP
  let A := hopfPow K Q n; let φ := psiAlgHom D K J g; let φ_tr := translatedAlgHom φ y0
  let hφ_tr := counitAlgHom_comp_translatedAlgHom φ y0
  let y0G : WithConv (Q →ₐ[K] K) := BialgHom.mapDomain ιG y0
  let y0PQ : WithConv (Q →ₐ[K] K) := BialgHom.mapDomain (ιP.comp πJ) y0
  let gQ : WithConv (Q →ₐ[K] K) := (D.chevalleyPointsMulEquiv K).symm (g k)
  apply Derivation.dualNumberPoint_injective
  rw [← Derivation.mapDomain_dualNumberPoint, ← comp_dualNumberPoint φ_tr hφ_tr dB]
  let x0 : WithConv (A →ₐ[K] K) := toConv (y0.ofConv.comp φ)
  have hcomp_tr : toConv (dB.dualNumberPoint.ofConv.comp φ_tr) =
      AlgHom.mapValue (Algebra.ofId K (DualNumber K)) x0⁻¹ *
        toConv ((AlgHom.mapValue (Algebra.ofId K (DualNumber K)) y0 *
          dB.dualNumberPoint).ofConv.comp φ) := by
    have hL1 := HopfAlgebra.toConv_comp_leftTranslationAlgEquiv y0 dB.dualNumberPoint
    have hL2 := HopfAlgebra.toConv_comp_leftTranslationAlgEquiv x0⁻¹
      (toConv ((dB.dualNumberPoint.ofConv.comp
        (HopfAlgebra.leftTranslationAlgEquiv y0).toAlgHom).comp φ))
    rw [ofConv_toConv] at hL2
    dsimp only [φ_tr]
    rw [translatedAlgHom_eq φ y0, ← AlgHom.comp_assoc, ← AlgHom.comp_assoc, hL2]
    congr 2; rw [← hL1, ofConv_toConv]
  rw [hcomp_tr, map_mul, mapDomain_comp_psiAlgHom D K g]
  have hx0k : BialgHom.mapDomain (hopfPowIn K Q k) x0 = y0G * gQ * y0PQ := by
    have hmapId (z : WithConv (Q →ₐ[K] K)) : AlgHom.mapValue (Algebra.ofId K K) z = z :=
      WithConv.ext <| AlgHom.ext fun a ↦ by simp
    simpa only [x0, y0G, y0PQ, gQ, hmapId] using mapDomain_comp_psiAlgHom D K g y0 k
  have hcomm_map {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra K H₁]
      [CommRing H₂] [HopfAlgebra K H₂] (f : H₁ →ₐc[K] H₂) (z : WithConv (H₂ →ₐ[K] K)) :
      BialgHom.mapDomain f (AlgHom.mapValue (Algebra.ofId K (DualNumber K)) z) =
        AlgHom.mapValue (Algebra.ofId K (DualNumber K)) (BialgHom.mapDomain f z) :=
    DFunLike.congr_fun (BialgHom.mapValue_mapDomain f (Algebra.ofId K (DualNumber K))) z
  have hcomp_d : derivationComp (B := K) (ιP.comp πJ) dB =
      derivationComp (B := K) πJ (derivationComp (B := K) ιP dB) := by
    rw [derivationComp_comp, LinearMap.comp_apply]
  rw [hcomm_map, map_inv, hx0k, map_mul, map_mul, hcomm_map, hcomm_map,
    Derivation.mapDomain_dualNumberPoint, Derivation.mapDomain_dualNumberPoint, hcomp_d,
    Derivation.dualNumberPoint_add, ← constDual_mul_dualNumberPoint_mul_inv]
  let c := AlgHom.mapValue (H := Q) (Algebra.ofId K (DualNumber K))
  have hc_mul (u v : WithConv (Q →ₐ[K] K)) : c (u * v) = c u * c v := map_mul c u v
  have hc_inv (u : WithConv (Q →ₐ[K] K)) : c u⁻¹ = (c u)⁻¹ := map_inv c u
  change c (y0G * gQ * y0PQ)⁻¹ *
      (c y0G * (derivationComp (B := K) ιG dB).dualNumberPoint * c gQ *
        (c y0PQ *
          (derivationComp (B := K) πJ (derivationComp (B := K) ιP dB)).dualNumberPoint)) =
    c (gQ * y0PQ)⁻¹ * (derivationComp (B := K) ιG dB).dualNumberPoint * (c (gQ * y0PQ)⁻¹)⁻¹ *
      (derivationComp (B := K) πJ (derivationComp (B := K) ιP dB)).dualNumberPoint
  simp only [hc_inv, hc_mul, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]

/-- Transport surjectivity of `derivationPrecomp` of the translated map to `𝔤_K`. -/
private theorem surj_derivationPrecomp_translated_psiAlgHom_iff {J : Set (Fin t.rank)} {n : ℕ}
    (g : Fin n → D.points K) (y0 : WithConv (domainHopfAlgebra D K J n →ₐ[K] K)) :
    Function.Surjective
        (derivationPrecomp (translatedAlgHom (psiAlgHom D K J g) y0)
          (counitAlgHom_comp_translatedAlgHom (psiAlgHom D K J g) y0)) ↔
      Function.Surjective
        (fun p : (K ⊗[ℚ] t.lieAlgebra ht) × (Fin n → parabolicLieSubalgebra t ht J K) ↦
          fun k : Fin n ↦
            adjointLieEquiv D K
                (g k * D.chevalleyPointsMulEquiv K
                  (BialgHom.mapDomain
                    (((TauCeti.Bialgebra.TensorProduct.includeRight (R := K)
                        (H₁ := D.chevalleyHopfAlgebra K)
                        (H₂ := hopfPow K (D.parabolicHopfAlgebra K J) n)).comp
                      (hopfPowIn K (D.parabolicHopfAlgebra K J) k)).comp
                      (CommHopfAlgCat.mkQuotient (D.chevalleyHopfAlgebra K)
                        (D.parabolicHopfIdeal K J)).hom) y0))⁻¹ p.1 +
              (p.2 k).val) := by
  let Q := D.chevalleyHopfAlgebra K; let QJ := D.parabolicHopfAlgebra K J
  let πJ : Q →ₐc[K] QJ := (CommHopfAlgCat.mkQuotient Q (D.parabolicHopfIdeal K J)).hom
  let ιP (k : Fin n) := domainInclP D K J k; let ιG := domainInclG D K J n
  let p0 (k : Fin n) : D.points K :=
    D.chevalleyPointsMulEquiv K (BialgHom.mapDomain ((ιP k).comp πJ) y0)
  let A := hopfPow K Q n; let B := domainHopfAlgebra D K J n
  let φ_tr := translatedAlgHom (psiAlgHom D K J g) y0
  let hφ_tr := counitAlgHom_comp_translatedAlgHom (psiAlgHom D K J g) y0
  let eB : Derivation K B (Bialgebra.CounitAlgebra K B K) ≃ₗ[K]
      Derivation K Q (Bialgebra.CounitAlgebra K Q K) ×
      (Fin n → Derivation K QJ (Bialgebra.CounitAlgebra K QJ K)) :=
    (Derivation.tensorProductLieEquiv (R := K) (B := K) (H₁ := Q)
      (H₂ := hopfPow K QJ n)).toLinearEquiv.trans
      ((LinearEquiv.refl K _).prodCongr (hopfPowDerivEquiv K QJ n))
  let eA : Derivation K A (Bialgebra.CounitAlgebra K A K) ≃ₗ[K]
      (Fin n → K ⊗[ℚ] t.lieAlgebra ht) :=
    (hopfPowDerivEquiv K Q n).trans
      (LinearEquiv.piCongrRight fun _ ↦ (chevalleyTangentEquiv D K).symm)
  have heB_fst (dB : Derivation K B (Bialgebra.CounitAlgebra K B K)) :
      (eB dB).1 = derivationComp (B := K) ιG dB := by
    change (Derivation.tensorProductLieEquiv (R := K) (B := K) (H₁ := Q)
      (H₂ := hopfPow K QJ n) dB).1 = _
    rw [Derivation.tensorProductLieEquiv_apply]
  have heB_snd (dB : Derivation K B (Bialgebra.CounitAlgebra K B K)) (k : Fin n) :
      (eB dB).2 k = derivationComp (B := K) (ιP k) dB := by
    change hopfPowDerivEquiv K QJ n
      (Derivation.tensorProductLieEquiv (R := K) (B := K) (H₁ := Q)
        (H₂ := hopfPow K QJ n) dB).2 k = _
    rw [Derivation.tensorProductLieEquiv_apply, hopfPowDerivEquiv_apply]
    change (derivationComp (B := K) (hopfPowIn K QJ k)).comp
      (derivationComp (B := K) (TauCeti.Bialgebra.TensorProduct.includeRight (R := K)
        (H₁ := Q) (H₂ := hopfPow K QJ n))) dB = _
    rw [← derivationComp_comp]
  have hcomp_eval (dB : Derivation K B (Bialgebra.CounitAlgebra K B K)) (k : Fin n) :
      eA (derivationPrecomp φ_tr hφ_tr dB) k =
        adjointLieEquiv D K (g k * p0 k)⁻¹ ((chevalleyTangentEquiv D K).symm (eB dB).1) +
          (chevalleyTangentEquiv D K).symm (derivationComp (B := K) πJ ((eB dB).2 k)) := by
    change (chevalleyTangentEquiv D K).symm
      (hopfPowDerivEquiv K Q n (derivationPrecomp φ_tr hφ_tr dB) k) = _
    rw [hopfPowDerivEquiv_apply,
      derivationComp_derivationPrecomp_translated_psiAlgHom D K g y0 dB k,
      map_add, heB_fst, heB_snd]
    congr 1; apply (chevalleyTangentEquiv D K).injective; rw [LinearEquiv.apply_symm_apply]
    have hpt : D.chevalleyPointsMulEquiv K
        ((D.chevalleyPointsMulEquiv K).symm (g k) *
          BialgHom.mapDomain ((ιP k).comp πJ) y0)⁻¹ = (g k * p0 k)⁻¹ := by
      rw [map_inv, map_mul, MulEquiv.apply_symm_apply]
    rw [← hpt, chevalleyTangentEquiv_adjointLieEquiv, LinearEquiv.apply_symm_apply]
  constructor
  · intro hsurj Z
    obtain ⟨dB, hdB⟩ := hsurj (eA.symm Z)
    have hmemP (k : Fin n) :
        (chevalleyTangentEquiv D K).symm (derivationComp (B := K) πJ ((eB dB).2 k)) ∈
          parabolicLieSubalgebra t ht J K := by
      rw [← LieSubalgebra.mem_toSubmodule, ← range_derivationComp_parabolic_eq D K J]
      exact ⟨(eB dB).2 k, rfl⟩
    refine ⟨((chevalleyTangentEquiv D K).symm (eB dB).1, fun k ↦ ⟨_, hmemP k⟩), funext fun k ↦ ?_⟩
    dsimp only; rw [← hcomp_eval dB k, hdB, LinearEquiv.apply_symm_apply]
  · intro hsurj dA
    obtain ⟨⟨X, Y⟩, hXY⟩ := hsurj (eA dA)
    have hdP_ex (k : Fin n) :
        ∃ dPk : Derivation K QJ (Bialgebra.CounitAlgebra K QJ K),
          (chevalleyTangentEquiv D K).symm (derivationComp (B := K) πJ dPk) = (Y k).val := by
      have hmem : (Y k).val ∈ LinearMap.range
          ((chevalleyTangentEquiv D K).symm.toLinearMap.comp (derivationComp (B := K) πJ)) := by
        rw [range_derivationComp_parabolic_eq D K J]; exact (Y k).property
      exact hmem
    choose dP hdP using hdP_ex
    let dB := eB.symm (chevalleyTangentEquiv D K X, dP)
    refine ⟨dB, eA.injective (funext fun k ↦ ?_)⟩
    rw [hcomp_eval dB k, LinearEquiv.apply_symm_apply]
    simp only [LinearEquiv.symm_apply_apply, hdP]
    exact congrFun hXY k

/-- For any base point `y0`, injectivity of the cotangent map of
`translatedAlgHom (psiAlgHom D K J g) y0` is equivalent to surjectivity of
`(X, Y) ↦ (fun k ↦ X + adjointLieEquiv D K (g k) (Y k).1)`. -/
theorem injective_cotangent_translated_psiAlgHom_iff {J : Set (Fin t.rank)} {n : ℕ}
    (g : Fin n → D.points K) (y0 : WithConv (domainHopfAlgebra D K J n →ₐ[K] K)) :
    Function.Injective
        (cotangentMapOfCounitPreserving (translatedAlgHom (psiAlgHom D K J g) y0)
          (counitAlgHom_comp_translatedAlgHom (psiAlgHom D K J g) y0)) ↔
      Function.Surjective
        (fun p : (K ⊗[ℚ] t.lieAlgebra ht) × (Fin n → parabolicLieSubalgebra t ht J K) ↦
          fun k : Fin n ↦ p.1 + adjointLieEquiv D K (g k) (p.2 k).val) := by
  let Q := D.chevalleyHopfAlgebra K; let QJ := D.parabolicHopfAlgebra K J
  let πJ : Q →ₐc[K] QJ := (CommHopfAlgCat.mkQuotient Q (D.parabolicHopfIdeal K J)).hom
  let ιP (k : Fin n) := domainInclP D K J k
  let p0 (k : Fin n) : D.points K :=
    D.chevalleyPointsMulEquiv K (BialgHom.mapDomain ((ιP k).comp πJ) y0)
  have hp0_mem (k : Fin n) : p0 k ∈ D.standardParabolic K J := by
    rw [← D.map_quotientPointsSubgroup_parabolicHopfIdeal K J]
    exact ⟨BialgHom.mapDomain ((ιP k).comp πJ) y0,
      ⟨BialgHom.mapDomain (ιP k) y0,
        (DFunLike.congr_fun (BialgHom.mapDomain_comp (ιP k) πJ) y0).symm⟩, rfl⟩
  rw [injective_cotangentMap_iff_surjective_derivationPrecomp,
    surj_derivationPrecomp_translated_psiAlgHom_iff D K g y0]
  have hadj_mul (a b : D.points K) (x : K ⊗[ℚ] t.lieAlgebra ht) :
      adjointLieEquiv D K (a * b) x = adjointLieEquiv D K a (adjointLieEquiv D K b x) := by
    rw [← adjointAction_smul, map_mul, mul_smul, adjointAction_smul, adjointAction_smul]
  have hadj_one (x : K ⊗[ℚ] t.lieAlgebra ht) : adjointLieEquiv D K 1 x = x := by
    rw [← adjointAction_smul, map_one, one_smul]
  have hadj_cancel (a : D.points K) (x : K ⊗[ℚ] t.lieAlgebra ht) :
      adjointLieEquiv D K a (adjointLieEquiv D K a⁻¹ x) = x := by
    rw [← hadj_mul, mul_inv_cancel, hadj_one]
  have hadj_cancel' (a : D.points K) (x : K ⊗[ℚ] t.lieAlgebra ht) :
      adjointLieEquiv D K a⁻¹ (adjointLieEquiv D K a x) = x := by
    rw [← hadj_mul, inv_mul_cancel, hadj_one]
  constructor
  · intro hsurj Z
    obtain ⟨⟨X, Y⟩, hXY⟩ := hsurj (fun k ↦ adjointLieEquiv D K (g k * p0 k)⁻¹ (Z k))
    refine ⟨(X, fun k ↦ ⟨adjointLieEquiv D K (p0 k) (Y k).val,
        adjointLieEquiv_mem_parabolicLieSubalgebra t ht (hp0_mem k) (Y k).property⟩),
      funext fun k ↦ ?_⟩
    have hk := congrArg (adjointLieEquiv D K (g k * p0 k)) (congrFun hXY k)
    rwa [map_add, hadj_cancel, hadj_cancel, hadj_mul] at hk
  · intro hsurj Z
    obtain ⟨⟨X, Y⟩, hXY⟩ := hsurj (fun k ↦ adjointLieEquiv D K (g k * p0 k) (Z k))
    refine ⟨(X, fun k ↦ ⟨adjointLieEquiv D K (p0 k)⁻¹ (Y k).val,
        adjointLieEquiv_mem_parabolicLieSubalgebra t ht (inv_mem (hp0_mem k)) (Y k).property⟩),
      funext fun k ↦ ?_⟩
    have hk := congrArg (adjointLieEquiv D K (g k * p0 k)⁻¹) (congrFun hXY k)
    rw [map_add, hadj_cancel'] at hk
    rwa [show adjointLieEquiv D K (g k * p0 k)⁻¹ (adjointLieEquiv D K (g k) (Y k).val) =
        adjointLieEquiv D K (p0 k)⁻¹ (Y k).val by rw [mul_inv_rev, hadj_mul, hadj_cancel']] at hk

/-- **Master Infinitesimal Criterion for Generic Multi-Transitivity**:
over an algebraically closed field `K` of characteristic zero, `D.points K` acts generically
`n`-transitively on `(G(K) / P_J(K))^n` if and only if there exists `g : Fin n → D.points K`
such that `(X, Y) ↦ (fun k ↦ X + Ad(g k)(Y k))` is surjective from
`𝔤_K × 𝔭_{J, K}^n` to `𝔤_K^n`. -/
theorem isGenericallyTransitiveOnFlag_iff_exists_surjective_adjoint
    (J : Set (Fin t.rank)) (n : ℕ) :
    IsGenericallyTransitiveOnFlag D K J n ↔
      ∃ g : Fin n → D.points K,
        Function.Surjective
          (fun p : (K ⊗[ℚ] t.lieAlgebra ht) × (Fin n → parabolicLieSubalgebra t ht J K) ↦
            fun k : Fin n ↦ p.1 + adjointLieEquiv D K (g k) (p.2 k).val) := by
  let A := hopfPow K (D.chevalleyHopfAlgebra K) n; let B := domainHopfAlgebra D K J n
  rw [isGenericallyTransitiveOnFlag_iff_exists_injective_psiAlgHom]
  constructor
  · rintro ⟨g, hinj⟩
    obtain ⟨y0, hcot⟩ := exists_point_injective_cotangent_of_injective A B (psiAlgHom D K J g) hinj
    exact ⟨g, (injective_cotangent_translated_psiAlgHom_iff D K g y0).mp hcot⟩
  · rintro ⟨g, hsurj⟩
    have hcot := (injective_cotangent_translated_psiAlgHom_iff D K g 1).mpr hsurj
    exact ⟨g, (injective_translatedAlgHom_iff (psiAlgHom D K J g) 1).mp
      (injective_of_injective_cotangent A B _ (counitAlgHom_comp_translatedAlgHom _ 1) hcot)⟩

end MasterCriterion

end TauCeti.PopovProof
