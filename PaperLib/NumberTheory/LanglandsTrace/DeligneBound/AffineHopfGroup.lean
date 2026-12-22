module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Maps

import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Nullstellensatz
import TauCeti.RingTheory.TensorProduct.IsDomain

/-!
# Commutative Hopf Algebras and Identity Component of Affine Algebraic Groups

This file develops the commutative Hopf algebra foundations for reduced affine algebraic groups
over an algebraically closed field `K`:
1. Nullstellensatz point separation (`Dwork.exists_algHom_ne_zero_of_isReduced`).
2. Commutative Hopf algebras (`Dwork.AffineGroupAlg`), convolution identities (antipode involution
   and anti-comultiplicativity), the group of `K`-points (`Dwork.AffineGroupPt`), and left/right
   translation automorphisms.
3. Existence and uniqueness of the minimal prime `P₀ ⊆ ker ε`, the connected-component Hopf domain
   `H° = H ⧸ P₀`, normality and finite index of `G° ⊴ G`, and the isomorphism
   `AffineGroupPt hg.idCompHopf ≃* hg.idCompSubgroup`.
-/

@[expose] public section

open scoped TensorProduct

namespace Dwork

section NullstellensatzAndDomains

variable {K : Type*} [Field K]

/-- Over an algebraically closed field `K`, any nonzero element of a reduced finitely generated
`K`-algebra is separated from zero by a `K`-algebra homomorphism `A →ₐ[K] K`. -/
theorem exists_algHom_ne_zero_of_isReduced [IsAlgClosed K] {A : Type*} [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [IsReduced A] {a : A} (ha : a ≠ 0) :
    ∃ χ : A →ₐ[K] K, χ a ≠ 0 := by
  classical
  obtain ⟨s, hs⟩ := ‹Algebra.FiniteType K A›.out
  let g : s → A := Subtype.val
  let φ : MvPolynomial s K →ₐ[K] A := MvPolynomial.aeval g
  have hφ_surj : Function.Surjective φ := by
    intro y
    have hy : y ∈ Algebra.adjoin K (s : Set A) := hs ▸ Algebra.mem_top
    induction hy using Algebra.adjoin_induction with
    | mem x hx => exact ⟨MvPolynomial.X ⟨x, hx⟩, by simp [φ, g]⟩
    | algebraMap c => exact ⟨MvPolynomial.C c, by simp [φ]⟩
    | add x y _ _ hx hy =>
      rcases hx with ⟨px, rfl⟩; rcases hy with ⟨py, rfl⟩
      exact ⟨px + py, map_add φ px py⟩
    | mul x y _ _ hx hy =>
      rcases hx with ⟨px, rfl⟩; rcases hy with ⟨py, rfl⟩
      exact ⟨px * py, map_mul φ px py⟩
  let I : Ideal (MvPolynomial s K) := RingHom.ker φ.toRingHom
  obtain ⟨p, rfl⟩ := hφ_surj a
  have hp_not_rad : p ∉ I.radical := by
    rintro ⟨n, hn⟩
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_pow] at hn
    exact ha (IsReduced.eq_zero (φ p) ⟨n, hn⟩)
  rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := K),
    MvPolynomial.mem_vanishingIdeal_iff] at hp_not_rad
  push Not at hp_not_rad
  obtain ⟨x, hx_zero, hpx⟩ := hp_not_rad
  have hI_le : I ≤ RingHom.ker (MvPolynomial.aeval x : MvPolynomial s K →ₐ[K] K).toRingHom :=
    fun q hq => (MvPolynomial.mem_zeroLocus_iff (I := I)).mp hx_zero q hq
  refine ⟨AlgHom.liftOfSurjective φ hφ_surj (MvPolynomial.aeval x) hI_le, ?_⟩
  rw [AlgHom.liftOfSurjective_apply]
  exact hpx

end NullstellensatzAndDomains

section HopfAlgebra

/-- A commutative Hopf algebra over `K` (coordinate ring of an affine group scheme over `K`). -/
structure AffineGroupAlg (K H : Type*) [Field K] [CommRing H] [Algebra K H] where
  /-- Comultiplication `H →ₐ[K] H ⊗[K] H`. -/
  comul : H →ₐ[K] H ⊗[K] H
  /-- Counit `H →ₐ[K] K`. -/
  counit : H →ₐ[K] K
  /-- Antipode `H →ₐ[K] H`. -/
  antipode : H →ₐ[K] H
  coassoc : ∀ h : H,
    Algebra.TensorProduct.map comul (AlgHom.id K H) (comul h) =
      (Algebra.TensorProduct.assoc K K K H H H).symm
        (Algebra.TensorProduct.map (AlgHom.id K H) comul (comul h))
  counit_left : ∀ h : H,
    Algebra.TensorProduct.lid K H
      (Algebra.TensorProduct.map counit (AlgHom.id K H) (comul h)) = h
  counit_right : ∀ h : H,
    Algebra.TensorProduct.rid K K H
      (Algebra.TensorProduct.map (AlgHom.id K H) counit (comul h)) = h
  antipode_left : ∀ h : H,
    Algebra.TensorProduct.lmul' K (S := H)
      (Algebra.TensorProduct.map antipode (AlgHom.id K H) (comul h)) =
        algebraMap K H (counit h)
  antipode_right : ∀ h : H,
    Algebra.TensorProduct.lmul' K (S := H)
      (Algebra.TensorProduct.map (AlgHom.id K H) antipode (comul h)) =
        algebraMap K H (counit h)

variable {K H : Type*} [Field K] [CommRing H] [Algebra K H]

namespace AffineGroupAlg

/-- Convolution product of two `K`-algebra homomorphisms `H →ₐ[K] A`. -/
noncomputable def conv (hg : AffineGroupAlg K H) {A : Type*} [CommRing A] [Algebra K A]
    (f g : H →ₐ[K] A) : H →ₐ[K] A :=
  (Algebra.TensorProduct.lmul' K (S := A)).comp
    ((Algebra.TensorProduct.map f g).comp hg.comul)

/-- Convolution unit `H →ₐ[K] A`, given by `algebraMap K A ∘ ε`. -/
def convUnit (hg : AffineGroupAlg K H) {A : Type*} [CommRing A] [Algebra K A] : H →ₐ[K] A :=
  (Algebra.ofId K A).comp hg.counit

@[simp]
lemma convUnit_apply (hg : AffineGroupAlg K H) {A : Type*} [CommRing A] [Algebra K A] (h : H) :
    hg.convUnit (A := A) h = algebraMap K A (hg.counit h) := rfl

lemma conv_assoc (hg : AffineGroupAlg K H) {A : Type*} [CommRing A] [Algebra K A]
    (f g k : H →ₐ[K] A) :
    hg.conv (hg.conv f g) k = hg.conv f (hg.conv g k) := by
  ext h
  change (Algebra.TensorProduct.lmul' K (S := A))
      (Algebra.TensorProduct.map (hg.conv f g) k (hg.comul h)) =
    (Algebra.TensorProduct.lmul' K (S := A))
      (Algebra.TensorProduct.map f (hg.conv g k) (hg.comul h))
  have hL : ∀ t : H ⊗[K] H,
      (Algebra.TensorProduct.lmul' K (S := A)) (Algebra.TensorProduct.map (hg.conv f g) k t) =
      (Algebra.TensorProduct.lmul' K (S := A))
        (Algebra.TensorProduct.map (Algebra.TensorProduct.lmul' K (S := A)) (AlgHom.id K A)
          (Algebra.TensorProduct.map (Algebra.TensorProduct.map f g) k
            (Algebra.TensorProduct.map hg.comul (AlgHom.id K H) t))) := fun t => by
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      change (Algebra.TensorProduct.lmul' K (S := A))
          (Algebra.TensorProduct.map f g (hg.comul a)) * k b = _
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq]
      generalize hg.comul a = u
      induction u using TensorProduct.inductionOn with
      | tmul a₁ a₂ => simp
      | add x y hx hy =>
        simp only [map_add, TensorProduct.add_tmul] at hx hy ⊢
        rw [add_mul, hx, hy]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hR : ∀ t : H ⊗[K] H,
      (Algebra.TensorProduct.lmul' K (S := A)) (Algebra.TensorProduct.map f (hg.conv g k) t) =
      (Algebra.TensorProduct.lmul' K (S := A))
        (Algebra.TensorProduct.map (AlgHom.id K A) (Algebra.TensorProduct.lmul' K (S := A))
          (Algebra.TensorProduct.map f (Algebra.TensorProduct.map g k)
            (Algebra.TensorProduct.map (AlgHom.id K H) hg.comul t))) := fun t => by
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      change f a * (Algebra.TensorProduct.lmul' K (S := A))
          (Algebra.TensorProduct.map g k (hg.comul b)) = _
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq]
      generalize hg.comul b = u
      induction u using TensorProduct.inductionOn with
      | tmul b₁ b₂ => simp
      | add x y hx hy =>
        simp only [map_add, TensorProduct.tmul_add] at hx hy ⊢
        rw [mul_add, hx, hy]
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [hL, hR, hg.coassoc h]
  generalize Algebra.TensorProduct.map (AlgHom.id K H) hg.comul (hg.comul h) = w
  induction w using TensorProduct.inductionOn with
  | tmul a u =>
    induction u using TensorProduct.inductionOn with
    | tmul b c =>
      change (f a * g b) * k c = f a * (g b * k c)
      exact mul_assoc _ _ _
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

lemma conv_unit_left (hg : AffineGroupAlg K H) {A : Type*} [CommRing A] [Algebra K A]
    (f : H →ₐ[K] A) : hg.conv hg.convUnit f = f := by
  ext h
  have h1 : ∀ t : H ⊗[K] H,
      (Algebra.TensorProduct.lmul' K (S := A))
        (Algebra.TensorProduct.map hg.convUnit f t) =
      f (Algebra.TensorProduct.lid K H
        (Algebra.TensorProduct.map hg.counit (AlgHom.id K H) t)) := fun t => by
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [Algebra.TensorProduct.map_tmul, convUnit_apply,
        Algebra.TensorProduct.lmul'_apply_tmul, AlgHom.coe_id, id_eq,
        Algebra.TensorProduct.lid_tmul, Algebra.smul_def, map_mul, AlgHom.commutes]
    | add x y hx hy => simp only [map_add, hx, hy]
  change (Algebra.TensorProduct.lmul' K (S := A))
    (Algebra.TensorProduct.map hg.convUnit f (hg.comul h)) = f h
  rw [h1, hg.counit_left]

lemma conv_unit_right (hg : AffineGroupAlg K H) {A : Type*} [CommRing A] [Algebra K A]
    (f : H →ₐ[K] A) : hg.conv f hg.convUnit = f := by
  ext h
  have h1 : ∀ t : H ⊗[K] H,
      (Algebra.TensorProduct.lmul' K (S := A))
        (Algebra.TensorProduct.map f hg.convUnit t) =
      f (Algebra.TensorProduct.rid K K H
        (Algebra.TensorProduct.map (AlgHom.id K H) hg.counit t)) := fun t => by
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [Algebra.TensorProduct.map_tmul, convUnit_apply,
        Algebra.TensorProduct.lmul'_apply_tmul, AlgHom.coe_id, id_eq,
        Algebra.TensorProduct.rid_tmul, Algebra.smul_def, map_mul, AlgHom.commutes, mul_comm]
    | add x y hx hy => simp only [map_add, hx, hy]
  change (Algebra.TensorProduct.lmul' K (S := A))
    (Algebra.TensorProduct.map f hg.convUnit (hg.comul h)) = f h
  rw [h1, hg.counit_right]

lemma conv_comp (hg : AffineGroupAlg K H) {A B : Type*} [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] (ψ : A →ₐ[K] B) (f g : H →ₐ[K] A) :
    ψ.comp (hg.conv f g) = hg.conv (ψ.comp f) (ψ.comp g) := by
  ext h
  have h1 : ∀ t : H ⊗[K] H,
      ψ ((Algebra.TensorProduct.lmul' K (S := A)) (Algebra.TensorProduct.map f g t)) =
      (Algebra.TensorProduct.lmul' K (S := B))
        (Algebra.TensorProduct.map (ψ.comp f) (ψ.comp g) t) := fun t => by
    induction t using TensorProduct.inductionOn with
    | tmul a b => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  exact h1 (hg.comul h)

lemma conv_unique_inv (hg : AffineGroupAlg K H) {A : Type*} [CommRing A] [Algebra K A]
    {f g k : H →ₐ[K] A} (hfg : hg.conv f g = hg.convUnit) (hkf : hg.conv k f = hg.convUnit) :
    g = k := by
  calc g = hg.conv hg.convUnit g := (hg.conv_unit_left g).symm
    _ = hg.conv (hg.conv k f) g := by rw [hkf]
    _ = hg.conv k (hg.conv f g) := hg.conv_assoc k f g
    _ = hg.conv k hg.convUnit := by rw [hfg]
    _ = k := hg.conv_unit_right k

lemma counit_antipode (hg : AffineGroupAlg K H) (h : H) :
    hg.counit (hg.antipode h) = hg.counit h := by
  have h1 : hg.conv (hg.counit.comp hg.antipode) hg.counit = hg.convUnit (A := K) := by
    have h0 := hg.conv_comp hg.counit hg.antipode (AlgHom.id K H)
    rw [AlgHom.comp_id] at h0
    rw [← h0]
    ext x
    change hg.counit ((Algebra.TensorProduct.lmul' K (S := H))
      (Algebra.TensorProduct.map hg.antipode (AlgHom.id K H) (hg.comul x))) = hg.counit x
    rw [hg.antipode_left, AlgHom.commutes]; rfl
  have h2 : hg.counit.comp hg.antipode = hg.counit := by
    have := hg.conv_unit_right (hg.counit.comp hg.antipode)
    have hcu : hg.convUnit (A := K) = hg.counit := by ext x; simp
    rw [hcu] at h1 this
    exact this.symm.trans h1
  exact congrArg (fun f : H →ₐ[K] K => f h) h2

lemma antipode_antipode (hg : AffineGroupAlg K H) (h : H) :
    hg.antipode (hg.antipode h) = h := by
  have h1 : hg.conv (hg.antipode.comp hg.antipode) hg.antipode = hg.convUnit (A := H) := by
    have hcomm : hg.conv (hg.antipode.comp hg.antipode) hg.antipode =
        hg.antipode.comp (hg.conv hg.antipode (AlgHom.id K H)) := by
      ext x
      have ht : ∀ t : H ⊗[K] H,
          (Algebra.TensorProduct.lmul' K (S := H))
            (Algebra.TensorProduct.map (hg.antipode.comp hg.antipode) hg.antipode t) =
          hg.antipode ((Algebra.TensorProduct.lmul' K (S := H))
            (Algebra.TensorProduct.map hg.antipode (AlgHom.id K H) t)) := fun t => by
        induction t using TensorProduct.inductionOn with
        | tmul a b => simp [mul_comm]
        | add x y hx hy => simp only [map_add, hx, hy]
      exact ht (hg.comul x)
    rw [hcomm]
    ext x
    change hg.antipode ((Algebra.TensorProduct.lmul' K (S := H))
      (Algebra.TensorProduct.map hg.antipode (AlgHom.id K H) (hg.comul x))) =
      algebraMap K H (hg.counit x)
    rw [hg.antipode_left, AlgHom.commutes]
  have h2 : hg.conv hg.antipode (AlgHom.id K H) = hg.convUnit (A := H) := by
    ext x; exact hg.antipode_left x
  exact congrArg (fun f : H →ₐ[K] H => f h) (hg.conv_unique_inv h2 h1).symm

lemma comul_antipode (hg : AffineGroupAlg K H) (h : H) :
    hg.comul (hg.antipode h) =
      Algebra.TensorProduct.map hg.antipode hg.antipode
        (Algebra.TensorProduct.comm K H H (hg.comul h)) := by
  let S2 : H →ₐ[K] H ⊗[K] H :=
    (Algebra.TensorProduct.map hg.antipode hg.antipode).comp
      ((Algebra.TensorProduct.comm K H H).toAlgHom.comp hg.comul)
  have h1 : hg.conv hg.comul (hg.comul.comp hg.antipode) = hg.convUnit := by
    have h0 := hg.conv_comp hg.comul (AlgHom.id K H) hg.antipode
    rw [AlgHom.comp_id] at h0
    rw [← h0]
    ext x
    change hg.comul ((Algebra.TensorProduct.lmul' K (S := H))
      (Algebra.TensorProduct.map (AlgHom.id K H) hg.antipode (hg.comul x))) =
      algebraMap K (H ⊗[K] H) (hg.counit x)
    rw [hg.antipode_right, AlgHom.commutes]
  have h2 : hg.conv S2 hg.comul = hg.convUnit := by
    ext x
    let pair : (H ⊗[K] H) ⊗[K] (H ⊗[K] H) →ₐ[K] H ⊗[K] H :=
      (Algebra.TensorProduct.lmul' K (S := H ⊗[K] H)).comp
        (Algebra.TensorProduct.map
          ((Algebra.TensorProduct.map hg.antipode hg.antipode).comp
            (Algebra.TensorProduct.comm K H H).toAlgHom)
          (AlgHom.id K (H ⊗[K] H)))
    have hstep1 : hg.conv S2 hg.comul x =
        pair (Algebra.TensorProduct.map hg.comul hg.comul (hg.comul x)) := by
      change (Algebra.TensorProduct.lmul' K (S := H ⊗[K] H))
        (Algebra.TensorProduct.map S2 hg.comul (hg.comul x)) = _
      generalize hg.comul x = t
      induction t using TensorProduct.inductionOn with
      | tmul a b => rfl
      | add u v hu hv => simp only [map_add, hu, hv]
    rw [hstep1]
    have h4 : Algebra.TensorProduct.map hg.comul hg.comul (hg.comul x) =
        Algebra.TensorProduct.map (AlgHom.id K (H ⊗[K] H)) hg.comul
          ((Algebra.TensorProduct.assoc K K K H H H).symm
            (Algebra.TensorProduct.map (AlgHom.id K H) hg.comul (hg.comul x))) := by
      rw [← hg.coassoc x]
      generalize hg.comul x = t
      induction t using TensorProduct.inductionOn with
      | tmul a b => simp
      | add u v hu hv => simp only [map_add, hu, hv]
    rw [h4]
    have hcollapse : ∀ a b : H,
        pair (Algebra.TensorProduct.map (AlgHom.id K (H ⊗[K] H)) hg.comul
          ((Algebra.TensorProduct.assoc K K K H H H).symm (a ⊗ₜ[K] hg.comul b))) =
        (1 : H) ⊗ₜ[K] (hg.antipode a * b) := fun a b => by
      let ψ : H ⊗[K] (H ⊗[K] H) →ₗ[K] H ⊗[K] H :=
        TensorProduct.lift
          (LinearMap.mk₂ K (fun (b₁ : H) (u : H ⊗[K] H) => pair ((a ⊗ₜ[K] b₁) ⊗ₜ[K] u))
            (fun _ _ _ => by simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add])
            (fun _ _ _ => by
              rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← TensorProduct.smul_tmul',
                ← TensorProduct.smul_tmul', map_smul])
            (fun _ _ _ => by simp only [TensorProduct.tmul_add, map_add])
            (fun _ _ _ => by simp only [TensorProduct.tmul_smul, map_smul]))
      have hψ1 : ∀ w : H ⊗[K] H,
          pair (Algebra.TensorProduct.map (AlgHom.id K (H ⊗[K] H)) hg.comul
            ((Algebra.TensorProduct.assoc K K K H H H).symm (a ⊗ₜ[K] w))) =
          ψ (Algebra.TensorProduct.map (AlgHom.id K H) hg.comul w) := fun w => by
        induction w using TensorProduct.inductionOn with
        | tmul c d => rfl
        | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv]
      rw [hψ1 (hg.comul b)]
      let φ : (H ⊗[K] H) ⊗[K] H →ₗ[K] H ⊗[K] H :=
        TensorProduct.lift (LinearMap.mk₂ K (fun (u : H ⊗[K] H) (d : H) =>
          ((Algebra.TensorProduct.lmul' K (S := H))
            (Algebra.TensorProduct.map hg.antipode (AlgHom.id K H) u)) ⊗ₜ[K]
            (hg.antipode a * d))
          (fun _ _ _ => by simp only [map_add, TensorProduct.add_tmul])
          (fun _ _ _ => by simp only [map_smul, TensorProduct.smul_tmul'])
          (fun _ _ _ => by simp only [mul_add, TensorProduct.tmul_add])
          (fun _ _ _ => by simp only [mul_smul_comm, TensorProduct.tmul_smul]))
      have hψ2 : ∀ z : (H ⊗[K] H) ⊗[K] H,
          ψ (Algebra.TensorProduct.assoc K K K H H H z) = φ z := fun z => by
        induction z using TensorProduct.inductionOn with
        | tmul u d =>
          induction u using TensorProduct.inductionOn with
          | tmul c₁ c₂ =>
            change pair ((a ⊗ₜ[K] c₁) ⊗ₜ[K] (c₂ ⊗ₜ[K] d)) =
              (hg.antipode c₁ * c₂) ⊗ₜ[K] (hg.antipode a * d)
            simp [pair, Algebra.TensorProduct.tmul_mul_tmul]
          | add u₁ u₂ hu₁ hu₂ => simp only [TensorProduct.add_tmul, map_add, hu₁, hu₂]
        | add u v hu hv => simp only [map_add, hu, hv]
      have hco : Algebra.TensorProduct.map (AlgHom.id K H) hg.comul (hg.comul b) =
          Algebra.TensorProduct.assoc K K K H H H
            (Algebra.TensorProduct.map hg.comul (AlgHom.id K H) (hg.comul b)) := by
        rw [hg.coassoc b, AlgEquiv.apply_symm_apply]
      rw [hco, hψ2]
      have hψ3 : ∀ t : H ⊗[K] H,
          φ (Algebra.TensorProduct.map hg.comul (AlgHom.id K H) t) =
          (1 : H) ⊗ₜ[K] (hg.antipode a * Algebra.TensorProduct.lid K H
            (Algebra.TensorProduct.map hg.counit (AlgHom.id K H) t)) := fun t => by
        induction t using TensorProduct.inductionOn with
        | tmul c d =>
          change ((Algebra.TensorProduct.lmul' K (S := H))
              (Algebra.TensorProduct.map hg.antipode (AlgHom.id K H) (hg.comul c))) ⊗ₜ[K]
              (hg.antipode a * d) =
            (1 : H) ⊗ₜ[K] (hg.antipode a * (hg.counit c • d))
          rw [hg.antipode_left c, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul,
            mul_smul_comm]
        | add u v hu hv => simp only [map_add, mul_add, TensorProduct.tmul_add, hu, hv]
      rw [hψ3, hg.counit_left]
    have hfinal : ∀ t : H ⊗[K] H,
        pair (Algebra.TensorProduct.map (AlgHom.id K (H ⊗[K] H)) hg.comul
          ((Algebra.TensorProduct.assoc K K K H H H).symm
            (Algebra.TensorProduct.map (AlgHom.id K H) hg.comul t))) =
        (1 : H) ⊗ₜ[K] ((Algebra.TensorProduct.lmul' K (S := H))
          (Algebra.TensorProduct.map hg.antipode (AlgHom.id K H) t)) := fun t => by
      induction t using TensorProduct.inductionOn with
      | tmul a b =>
        simpa only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
          Algebra.TensorProduct.lmul'_apply_tmul] using hcollapse a b
      | add u v hu hv => simp only [map_add, TensorProduct.tmul_add, hu, hv]
    rw [hfinal, hg.antipode_left x, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
      ← Algebra.TensorProduct.one_def, ← Algebra.algebraMap_eq_smul_one]
    rfl
  exact congrArg (fun f : H →ₐ[K] H ⊗[K] H => f h) (hg.conv_unique_inv h1 h2)

end AffineGroupAlg

/-- The group of `K`-rational points of the affine group scheme `Spec H`. -/
structure AffineGroupPt (hg : AffineGroupAlg K H) where
  /-- Underlying `K`-algebra homomorphism `H →ₐ[K] K`. -/
  toAlgHom : H →ₐ[K] K

@[ext]
lemma AffineGroupPt.ext {hg : AffineGroupAlg K H} {g₁ g₂ : AffineGroupPt hg}
    (h : g₁.toAlgHom = g₂.toAlgHom) : g₁ = g₂ := by
  cases g₁; cases g₂; congr

noncomputable instance (hg : AffineGroupAlg K H) : Group (AffineGroupPt hg) where
  one := ⟨hg.counit⟩
  mul g₁ g₂ := ⟨hg.conv g₁.toAlgHom g₂.toAlgHom⟩
  inv g := ⟨g.toAlgHom.comp hg.antipode⟩
  mul_assoc g₁ g₂ g₃ := AffineGroupPt.ext (hg.conv_assoc g₁.toAlgHom g₂.toAlgHom g₃.toAlgHom)
  one_mul g := AffineGroupPt.ext (by
    change hg.conv hg.counit g.toAlgHom = g.toAlgHom
    have hcu : hg.convUnit (A := K) = hg.counit := by ext x; simp
    rw [← hcu]; exact hg.conv_unit_left g.toAlgHom)
  mul_one g := AffineGroupPt.ext (by
    change hg.conv g.toAlgHom hg.counit = g.toAlgHom
    have hcu : hg.convUnit (A := K) = hg.counit := by ext x; simp
    rw [← hcu]; exact hg.conv_unit_right g.toAlgHom)
  inv_mul_cancel g := AffineGroupPt.ext (by
    change hg.conv (g.toAlgHom.comp hg.antipode) g.toAlgHom = hg.counit
    have h1 := hg.conv_comp g.toAlgHom hg.antipode (AlgHom.id K H)
    rw [AlgHom.comp_id] at h1
    rw [← h1]
    ext x
    change g.toAlgHom ((Algebra.TensorProduct.lmul' K (S := H))
      (Algebra.TensorProduct.map hg.antipode (AlgHom.id K H) (hg.comul x))) = hg.counit x
    rw [hg.antipode_left, AlgHom.commutes]; rfl)

@[simp]
lemma AffineGroupPt.one_toAlgHom (hg : AffineGroupAlg K H) :
    (1 : AffineGroupPt hg).toAlgHom = hg.counit := rfl

@[simp]
lemma AffineGroupPt.mul_toAlgHom (hg : AffineGroupAlg K H) (g₁ g₂ : AffineGroupPt hg) :
    (g₁ * g₂).toAlgHom = hg.conv g₁.toAlgHom g₂.toAlgHom := rfl

@[simp]
lemma AffineGroupPt.inv_toAlgHom (hg : AffineGroupAlg K H) (g : AffineGroupPt hg) :
    g⁻¹.toAlgHom = g.toAlgHom.comp hg.antipode := rfl

/-- Left translation `L_g : H →ₐ[K] H` corresponding to `x ↦ g * x` on `K`-points. -/
noncomputable def AffineGroupAlg.leftTrans (hg : AffineGroupAlg K H) (g : AffineGroupPt hg) :
    H →ₐ[K] H :=
  (Algebra.TensorProduct.lid K H).toAlgHom.comp
    ((Algebra.TensorProduct.map g.toAlgHom (AlgHom.id K H)).comp hg.comul)

/-- Right translation `R_g : H →ₐ[K] H` corresponding to `x ↦ x * g` on `K`-points. -/
noncomputable def AffineGroupAlg.rightTrans (hg : AffineGroupAlg K H) (g : AffineGroupPt hg) :
    H →ₐ[K] H :=
  (Algebra.TensorProduct.rid K K H).toAlgHom.comp
    ((Algebra.TensorProduct.map (AlgHom.id K H) g.toAlgHom).comp hg.comul)

lemma AffineGroupAlg.comp_leftTrans (hg : AffineGroupAlg K H) (g x : AffineGroupPt hg) :
    x.toAlgHom.comp (hg.leftTrans g) = (g * x).toAlgHom := by
  ext h
  have h1 : ∀ t : H ⊗[K] H,
      x.toAlgHom (Algebra.TensorProduct.lid K H
        (Algebra.TensorProduct.map g.toAlgHom (AlgHom.id K H) t)) =
      (Algebra.TensorProduct.lmul' K (S := K))
        (Algebra.TensorProduct.map g.toAlgHom x.toAlgHom t) := fun t => by
    induction t using TensorProduct.inductionOn with
    | tmul a b => simp [Algebra.smul_def]
    | add u v hu hv => simp only [map_add, hu, hv]
  exact h1 (hg.comul h)

lemma AffineGroupAlg.comp_rightTrans (hg : AffineGroupAlg K H) (g x : AffineGroupPt hg) :
    x.toAlgHom.comp (hg.rightTrans g) = (x * g).toAlgHom := by
  ext h
  have h1 : ∀ t : H ⊗[K] H,
      x.toAlgHom (Algebra.TensorProduct.rid K K H
        (Algebra.TensorProduct.map (AlgHom.id K H) g.toAlgHom t)) =
      (Algebra.TensorProduct.lmul' K (S := K))
        (Algebra.TensorProduct.map x.toAlgHom g.toAlgHom t) := fun t => by
    induction t using TensorProduct.inductionOn with
    | tmul a b => simp [Algebra.smul_def, mul_comm]
    | add u v hu hv => simp only [map_add, hu, hv]
  exact h1 (hg.comul h)

lemma AffineGroupAlg.leftTrans_one (hg : AffineGroupAlg K H) :
    hg.leftTrans 1 = AlgHom.id K H := by
  ext h; exact hg.counit_left h

lemma AffineGroupAlg.rightTrans_one (hg : AffineGroupAlg K H) :
    hg.rightTrans 1 = AlgHom.id K H := by
  ext h; exact hg.counit_right h

lemma AffineGroupAlg.leftTrans_mul (hg : AffineGroupAlg K H) (g₁ g₂ : AffineGroupPt hg) :
    hg.leftTrans (g₁ * g₂) = (hg.leftTrans g₂).comp (hg.leftTrans g₁) := by
  ext h
  have hL : ∀ t : H ⊗[K] H,
      (Algebra.TensorProduct.lid K H)
        (Algebra.TensorProduct.map (g₁ * g₂).toAlgHom (AlgHom.id K H) t) =
      (Algebra.TensorProduct.lid K H)
        (Algebra.TensorProduct.map (Algebra.TensorProduct.lmul' K (S := K)) (AlgHom.id K H)
          (Algebra.TensorProduct.map (Algebra.TensorProduct.map g₁.toAlgHom g₂.toAlgHom)
            (AlgHom.id K H) (Algebra.TensorProduct.map hg.comul (AlgHom.id K H) t))) := fun t => by
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      change (Algebra.TensorProduct.lmul' K (S := K))
          (Algebra.TensorProduct.map g₁.toAlgHom g₂.toAlgHom (hg.comul a)) • b = _
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq]
      generalize hg.comul a = u
      induction u using TensorProduct.inductionOn with
      | tmul a₁ a₂ => simp
      | add x y hx hy =>
        simp only [map_add, TensorProduct.add_tmul] at hx hy ⊢
        rw [add_smul, hx, hy]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hR : ∀ t : H ⊗[K] H,
      hg.leftTrans g₂ (Algebra.TensorProduct.lid K H
        (Algebra.TensorProduct.map g₁.toAlgHom (AlgHom.id K H) t)) =
      (Algebra.TensorProduct.lid K H)
        (Algebra.TensorProduct.map g₁.toAlgHom (hg.leftTrans g₂) t) := fun t => by
    induction t using TensorProduct.inductionOn with
    | tmul a b => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  change (Algebra.TensorProduct.lid K H)
      (Algebra.TensorProduct.map (g₁ * g₂).toAlgHom (AlgHom.id K H) (hg.comul h)) =
    hg.leftTrans g₂ (Algebra.TensorProduct.lid K H
      (Algebra.TensorProduct.map g₁.toAlgHom (AlgHom.id K H) (hg.comul h)))
  rw [hL, hg.coassoc h, hR]
  have hR2 : ∀ t : H ⊗[K] H,
      (Algebra.TensorProduct.lid K H) (Algebra.TensorProduct.map g₁.toAlgHom (hg.leftTrans g₂) t) =
      (Algebra.TensorProduct.lid K H)
        (Algebra.TensorProduct.map g₁.toAlgHom
          ((Algebra.TensorProduct.lid K H).toAlgHom.comp
            (Algebra.TensorProduct.map g₂.toAlgHom (AlgHom.id K H)))
          (Algebra.TensorProduct.map (AlgHom.id K H) hg.comul t)) := fun t => by
    induction t using TensorProduct.inductionOn with
    | tmul a b => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [hR2]
  generalize Algebra.TensorProduct.map (AlgHom.id K H) hg.comul (hg.comul h) = w
  induction w using TensorProduct.inductionOn with
  | tmul a u =>
    induction u using TensorProduct.inductionOn with
    | tmul b c =>
      change (g₁.toAlgHom a * g₂.toAlgHom b) • c = g₁.toAlgHom a • (g₂.toAlgHom b • c)
      exact mul_smul _ _ _
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

lemma AffineGroupAlg.rightTrans_mul (hg : AffineGroupAlg K H) (g₁ g₂ : AffineGroupPt hg) :
    hg.rightTrans (g₁ * g₂) = (hg.rightTrans g₁).comp (hg.rightTrans g₂) := by
  ext h
  have hL : ∀ t : H ⊗[K] H,
      (Algebra.TensorProduct.rid K K H)
        (Algebra.TensorProduct.map (AlgHom.id K H) (g₁ * g₂).toAlgHom t) =
      (Algebra.TensorProduct.rid K K H)
        (Algebra.TensorProduct.map (AlgHom.id K H) (Algebra.TensorProduct.lmul' K (S := K))
          (Algebra.TensorProduct.map (AlgHom.id K H)
            (Algebra.TensorProduct.map g₁.toAlgHom g₂.toAlgHom)
            (Algebra.TensorProduct.map (AlgHom.id K H) hg.comul t))) := fun t => by
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      change (Algebra.TensorProduct.lmul' K (S := K))
          (Algebra.TensorProduct.map g₁.toAlgHom g₂.toAlgHom (hg.comul b)) • a = _
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq]
      generalize hg.comul b = u
      induction u using TensorProduct.inductionOn with
      | tmul b₁ b₂ => simp
      | add x y hx hy =>
        simp only [map_add, TensorProduct.tmul_add] at hx hy ⊢
        rw [add_smul, hx, hy]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hR : ∀ t : H ⊗[K] H,
      hg.rightTrans g₁ (Algebra.TensorProduct.rid K K H
        (Algebra.TensorProduct.map (AlgHom.id K H) g₂.toAlgHom t)) =
      (Algebra.TensorProduct.rid K K H)
        (Algebra.TensorProduct.map
          ((Algebra.TensorProduct.rid K K H).toAlgHom.comp
            (Algebra.TensorProduct.map (AlgHom.id K H) g₁.toAlgHom))
          g₂.toAlgHom (Algebra.TensorProduct.map hg.comul (AlgHom.id K H) t)) := fun t => by
    induction t using TensorProduct.inductionOn with
    | tmul a b => simp [rightTrans]
    | add x y hx hy => simp only [map_add, hx, hy]
  change (Algebra.TensorProduct.rid K K H)
      (Algebra.TensorProduct.map (AlgHom.id K H) (g₁ * g₂).toAlgHom (hg.comul h)) =
    hg.rightTrans g₁ (Algebra.TensorProduct.rid K K H
      (Algebra.TensorProduct.map (AlgHom.id K H) g₂.toAlgHom (hg.comul h)))
  rw [hL, hR, hg.coassoc h]
  generalize Algebra.TensorProduct.map (AlgHom.id K H) hg.comul (hg.comul h) = w
  induction w using TensorProduct.inductionOn with
  | tmul a u =>
    induction u using TensorProduct.inductionOn with
    | tmul b c =>
      change (g₁.toAlgHom b * g₂.toAlgHom c) • a = g₂.toAlgHom c • (g₁.toAlgHom b • a)
      rw [mul_comm, mul_smul]
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Left translation as a `K`-algebra automorphism of `H`. -/
noncomputable def AffineGroupAlg.leftTransEquiv (hg : AffineGroupAlg K H) (g : AffineGroupPt hg) :
    H ≃ₐ[K] H :=
  AlgEquiv.ofAlgHom (hg.leftTrans g) (hg.leftTrans g⁻¹)
    (by rw [← hg.leftTrans_mul, inv_mul_cancel, hg.leftTrans_one])
    (by rw [← hg.leftTrans_mul, mul_inv_cancel, hg.leftTrans_one])

/-- Right translation as a `K`-algebra automorphism of `H`. -/
noncomputable def AffineGroupAlg.rightTransEquiv (hg : AffineGroupAlg K H) (g : AffineGroupPt hg) :
    H ≃ₐ[K] H :=
  AlgEquiv.ofAlgHom (hg.rightTrans g) (hg.rightTrans g⁻¹)
    (by rw [← hg.rightTrans_mul, mul_inv_cancel, hg.rightTrans_one])
    (by rw [← hg.rightTrans_mul, inv_mul_cancel, hg.rightTrans_one])

end HopfAlgebra

section IdentityComponent

variable {K H : Type*} [Field K] [IsAlgClosed K] [CommRing H] [Algebra K H]

/-- The augmentation ideal `ker ε` of a commutative Hopf algebra. -/
def AffineGroupAlg.augIdeal (hg : AffineGroupAlg K H) : Ideal H :=
  RingHom.ker hg.counit.toRingHom

omit [IsAlgClosed K] in
lemma AffineGroupAlg.augIdeal_isPrime (hg : AffineGroupAlg K H) :
    hg.augIdeal.IsPrime := by
  rw [AffineGroupAlg.augIdeal]
  exact RingHom.ker_isPrime hg.counit.toRingHom

/-- Over an algebraically closed field `K`, there is a unique minimal prime ideal `P₀` of `H`
contained in the augmentation ideal `ker ε`. -/
theorem AffineGroupAlg.existsUnique_minimalPrime_le_augIdeal (hg : AffineGroupAlg K H) :
    ∃! P : Ideal H, P ∈ minimalPrimes H ∧ P ≤ hg.augIdeal := by
  have : hg.augIdeal.IsPrime := hg.augIdeal_isPrime
  obtain ⟨P₀, hP₀_min, hP₀_le⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal H))
    (J := hg.augIdeal) bot_le
  refine ⟨P₀, ⟨hP₀_min, hP₀_le⟩, fun P₁ ⟨hP₁_min, hP₁_le⟩ => ?_⟩
  have hprime₀ : P₀.IsPrime := hP₀_min.1.1
  have hprime₁ : P₁.IsPrime := hP₁_min.1.1
  have : IsDomain (H ⧸ P₀) := Ideal.Quotient.isDomain P₀
  have : IsDomain (H ⧸ P₁) := Ideal.Quotient.isDomain P₁
  have : IsDomain ((H ⧸ P₀) ⊗[K] (H ⧸ P₁)) :=
    TauCeti.isDomain_tensorProduct_of_isAlgClosed (K := K) (H ⧸ P₀) (H ⧸ P₁)
  let φ : H →ₐ[K] (H ⧸ P₀) ⊗[K] (H ⧸ P₁) :=
    (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ K P₀) (Ideal.Quotient.mkₐ K P₁)).comp hg.comul
  let Q : Ideal H := RingHom.ker φ.toRingHom
  have hQ_prime : Q.IsPrime := RingHom.ker_isPrime φ.toRingHom
  let ε₀ : H ⧸ P₀ →ₐ[K] K := Ideal.Quotient.liftₐ P₀ hg.counit fun x hx => hP₀_le hx
  let ε₁ : H ⧸ P₁ →ₐ[K] K := Ideal.Quotient.liftₐ P₁ hg.counit fun x hx => hP₁_le hx
  have hQ_le₀ : Q ≤ P₀ := by
    intro h hh
    have hφ0 : φ h = 0 := hh
    have hcomp : ((Algebra.TensorProduct.rid K K (H ⧸ P₀)).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id K (H ⧸ P₀)) ε₁)) (φ h) =
        Ideal.Quotient.mkₐ K P₀ h := by
      have ht : ∀ t : H ⊗[K] H,
          (Algebra.TensorProduct.rid K K (H ⧸ P₀))
            (Algebra.TensorProduct.map (AlgHom.id K (H ⧸ P₀)) ε₁
              (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ K P₀)
                (Ideal.Quotient.mkₐ K P₁) t)) =
          Ideal.Quotient.mkₐ K P₀ (Algebra.TensorProduct.rid K K H
            (Algebra.TensorProduct.map (AlgHom.id K H) hg.counit t)) := fun t => by
        induction t using TensorProduct.inductionOn with
        | tmul a b =>
          simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
            Algebra.TensorProduct.rid_tmul, map_smul]; rfl
        | add u v hu hv => simp only [map_add, hu, hv]
      exact (ht (hg.comul h)).trans (congrArg (Ideal.Quotient.mkₐ K P₀) (hg.counit_right h))
    rw [hφ0, map_zero] at hcomp
    exact Ideal.Quotient.eq_zero_iff_mem.mp hcomp.symm
  have hQ_le₁ : Q ≤ P₁ := by
    intro h hh
    have hφ0 : φ h = 0 := hh
    have hcomp : ((Algebra.TensorProduct.lid K (H ⧸ P₁)).toAlgHom.comp
        (Algebra.TensorProduct.map ε₀ (AlgHom.id K (H ⧸ P₁)))) (φ h) =
        Ideal.Quotient.mkₐ K P₁ h := by
      have ht : ∀ t : H ⊗[K] H,
          (Algebra.TensorProduct.lid K (H ⧸ P₁))
            (Algebra.TensorProduct.map ε₀ (AlgHom.id K (H ⧸ P₁))
              (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ K P₀)
                (Ideal.Quotient.mkₐ K P₁) t)) =
          Ideal.Quotient.mkₐ K P₁ (Algebra.TensorProduct.lid K H
            (Algebra.TensorProduct.map hg.counit (AlgHom.id K H) t)) := fun t => by
        induction t using TensorProduct.inductionOn with
        | tmul a b =>
          simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
            Algebra.TensorProduct.lid_tmul, map_smul]; rfl
        | add u v hu hv => simp only [map_add, hu, hv]
      exact (ht (hg.comul h)).trans (congrArg (Ideal.Quotient.mkₐ K P₁) (hg.counit_left h))
    rw [hφ0, map_zero] at hcomp
    exact Ideal.Quotient.eq_zero_iff_mem.mp hcomp.symm
  have hQP₀ : Q = P₀ := le_antisymm hQ_le₀ (hP₀_min.2 ⟨hQ_prime, bot_le⟩ hQ_le₀)
  have hQP₁ : Q = P₁ := le_antisymm hQ_le₁ (hP₁_min.2 ⟨hQ_prime, bot_le⟩ hQ_le₁)
  exact hQP₁.symm.trans hQP₀

/-- The unique minimal prime `P₀ ⊆ ker ε`, defining the identity component `H° = H ⧸ P₀`. -/
noncomputable def AffineGroupAlg.idCompIdeal (hg : AffineGroupAlg K H) : Ideal H :=
  (hg.existsUnique_minimalPrime_le_augIdeal).choose

lemma AffineGroupAlg.idCompIdeal_mem_minimalPrimes (hg : AffineGroupAlg K H) :
    hg.idCompIdeal ∈ minimalPrimes H :=
  (hg.existsUnique_minimalPrime_le_augIdeal).choose_spec.1.1

lemma AffineGroupAlg.idCompIdeal_le_augIdeal (hg : AffineGroupAlg K H) :
    hg.idCompIdeal ≤ hg.augIdeal :=
  (hg.existsUnique_minimalPrime_le_augIdeal).choose_spec.1.2

lemma AffineGroupAlg.idCompIdeal_unique (hg : AffineGroupAlg K H) {P : Ideal H}
    (hmin : P ∈ minimalPrimes H) (hle : P ≤ hg.augIdeal) : P = hg.idCompIdeal :=
  (hg.existsUnique_minimalPrime_le_augIdeal).choose_spec.2 P ⟨hmin, hle⟩

instance AffineGroupAlg.idCompIdeal_isPrime (hg : AffineGroupAlg K H) :
    hg.idCompIdeal.IsPrime :=
  hg.idCompIdeal_mem_minimalPrimes.1.1

/-- Coordinate ring `H° = H ⧸ P₀` of the identity component of `Spec H`. -/
abbrev AffineGroupAlg.IdCompRing (hg : AffineGroupAlg K H) := H ⧸ hg.idCompIdeal

omit [IsAlgClosed K] in
lemma AffineGroupAlg.comap_minimalPrime_of_algEquiv (e : H ≃ₐ[K] H) {P : Ideal H}
    (hP : P ∈ minimalPrimes H) : P.comap e.toRingHom ∈ minimalPrimes H := by
  have hQ_prime : (P.comap e.toRingHom).IsPrime := hP.1.1.comap e.toRingHom
  refine ⟨⟨hQ_prime, bot_le⟩, fun Q ⟨hQ', _⟩ hle => ?_⟩
  have hmap_prime : (Q.comap e.symm.toRingHom).IsPrime := hQ'.comap e.symm.toRingHom
  have hmap_le : Q.comap e.symm.toRingHom ≤ P := by
    intro x hx
    have h1 : e.symm x ∈ P.comap e.toRingHom := hle hx
    simpa [Ideal.mem_comap] using h1
  have hP_le : P ≤ Q.comap e.symm.toRingHom := hP.2 ⟨hmap_prime, bot_le⟩ hmap_le
  intro x hx
  have : e x ∈ Q.comap e.symm.toRingHom := hP_le hx
  simpa [Ideal.mem_comap] using this

lemma AffineGroupAlg.comul_idCompIdeal (hg : AffineGroupAlg K H) :
    hg.idCompIdeal ≤ RingHom.ker
      (((Algebra.TensorProduct.map (Ideal.Quotient.mkₐ K hg.idCompIdeal)
        (Ideal.Quotient.mkₐ K hg.idCompIdeal)).comp hg.comul).toRingHom) := by
  let P₀ := hg.idCompIdeal
  have : IsDomain ((H ⧸ P₀) ⊗[K] (H ⧸ P₀)) :=
    TauCeti.isDomain_tensorProduct_of_isAlgClosed (K := K) (H ⧸ P₀) (H ⧸ P₀)
  let φ : H →ₐ[K] (H ⧸ P₀) ⊗[K] (H ⧸ P₀) :=
    (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ K P₀) (Ideal.Quotient.mkₐ K P₀)).comp hg.comul
  let Q : Ideal H := RingHom.ker φ.toRingHom
  have hQ_prime : Q.IsPrime := RingHom.ker_isPrime φ.toRingHom
  let ε₀ : H ⧸ P₀ →ₐ[K] K :=
    Ideal.Quotient.liftₐ P₀ hg.counit fun x hx => hg.idCompIdeal_le_augIdeal hx
  have hQ_le : Q ≤ P₀ := by
    intro h hh
    have hφ0 : φ h = 0 := hh
    have hcomp : ((Algebra.TensorProduct.rid K K (H ⧸ P₀)).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id K (H ⧸ P₀)) ε₀)) (φ h) =
        Ideal.Quotient.mkₐ K P₀ h := by
      have ht : ∀ t : H ⊗[K] H,
          (Algebra.TensorProduct.rid K K (H ⧸ P₀))
            (Algebra.TensorProduct.map (AlgHom.id K (H ⧸ P₀)) ε₀
              (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ K P₀)
                (Ideal.Quotient.mkₐ K P₀) t)) =
          Ideal.Quotient.mkₐ K P₀ (Algebra.TensorProduct.rid K K H
            (Algebra.TensorProduct.map (AlgHom.id K H) hg.counit t)) := fun t => by
        induction t using TensorProduct.inductionOn with
        | tmul a b =>
          simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
            Algebra.TensorProduct.rid_tmul, map_smul]; rfl
        | add u v hu hv => simp only [map_add, hu, hv]
      exact (ht (hg.comul h)).trans (congrArg (Ideal.Quotient.mkₐ K P₀) (hg.counit_right h))
    rw [hφ0, map_zero] at hcomp
    exact Ideal.Quotient.eq_zero_iff_mem.mp hcomp.symm
  exact hg.idCompIdeal_mem_minimalPrimes.2 ⟨hQ_prime, bot_le⟩ hQ_le

lemma AffineGroupAlg.antipode_idCompIdeal (hg : AffineGroupAlg K H) {p : H}
    (hp : p ∈ hg.idCompIdeal) : hg.antipode p ∈ hg.idCompIdeal := by
  let eS : H ≃ₐ[K] H := AlgEquiv.ofAlgHom hg.antipode hg.antipode
    (by ext h; exact hg.antipode_antipode h) (by ext h; exact hg.antipode_antipode h)
  have hmin : hg.idCompIdeal.comap eS.toRingHom ∈ minimalPrimes H :=
    AffineGroupAlg.comap_minimalPrime_of_algEquiv eS hg.idCompIdeal_mem_minimalPrimes
  have hle : hg.idCompIdeal.comap eS.toRingHom ≤ hg.augIdeal := fun x hx => by
    have h1 : hg.counit (hg.antipode x) = 0 := hg.idCompIdeal_le_augIdeal hx
    rwa [hg.counit_antipode] at h1
  have heq : hg.idCompIdeal.comap eS.toRingHom = hg.idCompIdeal := hg.idCompIdeal_unique hmin hle
  rw [← heq] at hp
  exact hp

/-- Induced Hopf algebra structure on the identity component domain `H° = H ⧸ P₀`. -/
noncomputable def AffineGroupAlg.idCompHopf (hg : AffineGroupAlg K H) :
    AffineGroupAlg K hg.IdCompRing := by
  let P₀ := hg.idCompIdeal
  let π : H →ₐ[K] H ⧸ P₀ := Ideal.Quotient.mkₐ K P₀
  let comul₀ : H ⧸ P₀ →ₐ[K] (H ⧸ P₀) ⊗[K] (H ⧸ P₀) :=
    Ideal.Quotient.liftₐ P₀ ((Algebra.TensorProduct.map π π).comp hg.comul)
      fun x hx => hg.comul_idCompIdeal hx
  let counit₀ : H ⧸ P₀ →ₐ[K] K :=
    Ideal.Quotient.liftₐ P₀ hg.counit fun x hx => hg.idCompIdeal_le_augIdeal hx
  let antipode₀ : H ⧸ P₀ →ₐ[K] H ⧸ P₀ :=
    Ideal.Quotient.liftₐ P₀ (π.comp hg.antipode)
      fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr (hg.antipode_idCompIdeal hx)
  refine
    { comul := comul₀
      counit := counit₀
      antipode := antipode₀
      coassoc := fun q => ?_
      counit_left := fun q => ?_
      counit_right := fun q => ?_
      antipode_left := fun q => ?_
      antipode_right := fun q => ?_ }
  · obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hL : ∀ t : H ⊗[K] H,
        Algebra.TensorProduct.map comul₀ (AlgHom.id K (H ⧸ P₀))
          (Algebra.TensorProduct.map π π t) =
        Algebra.TensorProduct.map (Algebra.TensorProduct.map π π) π
          (Algebra.TensorProduct.map hg.comul (AlgHom.id K H) t) := fun t => by
      induction t using TensorProduct.inductionOn with
      | tmul a b => rfl
      | add u v hu hv => simp only [map_add, hu, hv]
    have hR : ∀ t : H ⊗[K] H,
        (Algebra.TensorProduct.assoc K K K (H ⧸ P₀) (H ⧸ P₀) (H ⧸ P₀)).symm
          (Algebra.TensorProduct.map (AlgHom.id K (H ⧸ P₀)) comul₀
            (Algebra.TensorProduct.map π π t)) =
        Algebra.TensorProduct.map (Algebra.TensorProduct.map π π) π
          ((Algebra.TensorProduct.assoc K K K H H H).symm
            (Algebra.TensorProduct.map (AlgHom.id K H) hg.comul t)) := fun t => by
      induction t using TensorProduct.inductionOn with
      | tmul a b =>
        simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq]
        change (Algebra.TensorProduct.assoc K K K (H ⧸ P₀) (H ⧸ P₀) (H ⧸ P₀)).symm
            (π a ⊗ₜ[K] Algebra.TensorProduct.map π π (hg.comul b)) = _
        generalize hg.comul b = w
        induction w using TensorProduct.inductionOn with
        | tmul b₁ b₂ => rfl
        | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv]
      | add u v hu hv => simp only [map_add, hu, hv]
    change Algebra.TensorProduct.map comul₀ (AlgHom.id K (H ⧸ P₀))
        (Algebra.TensorProduct.map π π (hg.comul h)) =
      (Algebra.TensorProduct.assoc K K K (H ⧸ P₀) (H ⧸ P₀) (H ⧸ P₀)).symm
        (Algebra.TensorProduct.map (AlgHom.id K (H ⧸ P₀)) comul₀
          (Algebra.TensorProduct.map π π (hg.comul h)))
    rw [hL, hR, hg.coassoc h]
  · obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective q
    have h1 : ∀ t : H ⊗[K] H,
        Algebra.TensorProduct.lid K (H ⧸ P₀)
          (Algebra.TensorProduct.map counit₀ (AlgHom.id K (H ⧸ P₀))
            (Algebra.TensorProduct.map π π t)) =
        π (Algebra.TensorProduct.lid K H
          (Algebra.TensorProduct.map hg.counit (AlgHom.id K H) t)) := fun t => by
      induction t using TensorProduct.inductionOn with
      | tmul a b =>
        simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
          Algebra.TensorProduct.lid_tmul, map_smul]; rfl
      | add u v hu hv => simp only [map_add, hu, hv]
    exact (h1 (hg.comul h)).trans (congrArg π (hg.counit_left h))
  · obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective q
    have h1 : ∀ t : H ⊗[K] H,
        Algebra.TensorProduct.rid K K (H ⧸ P₀)
          (Algebra.TensorProduct.map (AlgHom.id K (H ⧸ P₀)) counit₀
            (Algebra.TensorProduct.map π π t)) =
        π (Algebra.TensorProduct.rid K K H
          (Algebra.TensorProduct.map (AlgHom.id K H) hg.counit t)) := fun t => by
      induction t using TensorProduct.inductionOn with
      | tmul a b =>
        simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
          Algebra.TensorProduct.rid_tmul, map_smul]; rfl
      | add u v hu hv => simp only [map_add, hu, hv]
    exact (h1 (hg.comul h)).trans (congrArg π (hg.counit_right h))
  · obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective q
    have h1 : ∀ t : H ⊗[K] H,
        (Algebra.TensorProduct.lmul' K (S := H ⧸ P₀))
          (Algebra.TensorProduct.map antipode₀ (AlgHom.id K (H ⧸ P₀))
            (Algebra.TensorProduct.map π π t)) =
        π ((Algebra.TensorProduct.lmul' K (S := H))
          (Algebra.TensorProduct.map hg.antipode (AlgHom.id K H) t)) := fun t => by
      induction t using TensorProduct.inductionOn with
      | tmul a b =>
        simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
          Algebra.TensorProduct.lmul'_apply_tmul, map_mul]; rfl
      | add u v hu hv => simp only [map_add, hu, hv]
    exact (h1 (hg.comul h)).trans (by rw [hg.antipode_left h, AlgHom.commutes]; rfl)
  · obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective q
    have h1 : ∀ t : H ⊗[K] H,
        (Algebra.TensorProduct.lmul' K (S := H ⧸ P₀))
          (Algebra.TensorProduct.map (AlgHom.id K (H ⧸ P₀)) antipode₀
            (Algebra.TensorProduct.map π π t)) =
        π ((Algebra.TensorProduct.lmul' K (S := H))
          (Algebra.TensorProduct.map (AlgHom.id K H) hg.antipode t)) := fun t => by
      induction t using TensorProduct.inductionOn with
      | tmul a b =>
        simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
          Algebra.TensorProduct.lmul'_apply_tmul, map_mul]; rfl
      | add u v hu hv => simp only [map_add, hu, hv]
    exact (h1 (hg.comul h)).trans (by rw [hg.antipode_right h, AlgHom.commutes]; rfl)

/-- The identity component subgroup `G° = {g ∈ G | P₀ ≤ ker g}` of `AffineGroupPt hg`. -/
noncomputable def AffineGroupAlg.idCompSubgroup (hg : AffineGroupAlg K H) :
    Subgroup (AffineGroupPt hg) where
  carrier := {g | hg.idCompIdeal ≤ RingHom.ker g.toAlgHom.toRingHom}
  one_mem' := hg.idCompIdeal_le_augIdeal
  mul_mem' {g₁ g₂} h₁ h₂ p hp := by
    let P₀ := hg.idCompIdeal
    let π := Ideal.Quotient.mkₐ K P₀
    let g₁' : H ⧸ P₀ →ₐ[K] K := Ideal.Quotient.liftₐ P₀ g₁.toAlgHom fun x hx => h₁ hx
    let g₂' : H ⧸ P₀ →ₐ[K] K := Ideal.Quotient.liftₐ P₀ g₂.toAlgHom fun x hx => h₂ hx
    have hcomp : ∀ t : H ⊗[K] H,
        (Algebra.TensorProduct.lmul' K (S := K))
          (Algebra.TensorProduct.map g₁.toAlgHom g₂.toAlgHom t) =
        (Algebra.TensorProduct.lmul' K (S := K))
          (Algebra.TensorProduct.map g₁' g₂' (Algebra.TensorProduct.map π π t)) := fun t => by
      induction t using TensorProduct.inductionOn with
      | tmul a b =>
        simp only [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul]; rfl
      | add u v hu hv => simp only [map_add, hu, hv]
    change (Algebra.TensorProduct.lmul' K (S := K))
      (Algebra.TensorProduct.map g₁.toAlgHom g₂.toAlgHom (hg.comul p)) = 0
    rw [hcomp]
    have h0 : Algebra.TensorProduct.map π π (hg.comul p) = 0 := hg.comul_idCompIdeal hp
    rw [h0, map_zero, map_zero]
  inv_mem' {g} hg₀ p hp := hg₀ (hg.antipode_idCompIdeal hp)

lemma AffineGroupAlg.idCompSubgroup_normal (hg : AffineGroupAlg K H) :
    hg.idCompSubgroup.Normal := by
  constructor
  intro g hg₀ x
  let C : H ≃ₐ[K] H := (hg.rightTransEquiv x⁻¹).trans (hg.leftTransEquiv x)
  have hC_eval : ∀ y : AffineGroupPt hg, y.toAlgHom.comp C.toAlgHom = (x * y * x⁻¹).toAlgHom := by
    intro y
    calc y.toAlgHom.comp C.toAlgHom
        = (y.toAlgHom.comp (hg.leftTrans x)).comp (hg.rightTrans x⁻¹) := rfl
      _ = (x * y).toAlgHom.comp (hg.rightTrans x⁻¹) := by rw [hg.comp_leftTrans]
      _ = (x * y * x⁻¹).toAlgHom := hg.comp_rightTrans x⁻¹ (x * y)
  have hmin : hg.idCompIdeal.comap C.toRingHom ∈ minimalPrimes H :=
    AffineGroupAlg.comap_minimalPrime_of_algEquiv C hg.idCompIdeal_mem_minimalPrimes
  have hle : hg.idCompIdeal.comap C.toRingHom ≤ hg.augIdeal := fun p hp => by
    have h1 : hg.counit (C p) = 0 := hg.idCompIdeal_le_augIdeal hp
    have h2 := congrArg (fun f : H →ₐ[K] K => f p) (hC_eval 1)
    rw [mul_one, mul_inv_cancel] at h2
    exact h2.symm.trans h1
  have heq : hg.idCompIdeal.comap C.toRingHom = hg.idCompIdeal := hg.idCompIdeal_unique hmin hle
  intro p hp
  have hCp : C p ∈ hg.idCompIdeal := by rw [← heq] at hp; exact hp
  have h2 := congrArg (fun f : H →ₐ[K] K => f p) (hC_eval g)
  change (x * g * x⁻¹).toAlgHom p = 0
  rw [← h2]
  exact hg₀ hCp

lemma AffineGroupAlg.mem_idCompSubgroup_iff_comap_leftTrans (hg : AffineGroupAlg K H)
    (g : AffineGroupPt hg) :
    g ∈ hg.idCompSubgroup ↔
      hg.idCompIdeal.comap (hg.leftTransEquiv g).toRingHom = hg.idCompIdeal := by
  let P₀ := hg.idCompIdeal
  let π := Ideal.Quotient.mkₐ K P₀
  constructor
  · intro hg₀
    have hsub : P₀ ≤ P₀.comap (hg.leftTransEquiv g).toRingHom := by
      intro p hp
      let g' : H ⧸ P₀ →ₐ[K] K := Ideal.Quotient.liftₐ P₀ g.toAlgHom fun x hx => hg₀ hx
      have h1 : ∀ t : H ⊗[K] H,
          π (Algebra.TensorProduct.lid K H
            (Algebra.TensorProduct.map g.toAlgHom (AlgHom.id K H) t)) =
          Algebra.TensorProduct.lid K (H ⧸ P₀)
            (Algebra.TensorProduct.map g' (AlgHom.id K (H ⧸ P₀))
              (Algebra.TensorProduct.map π π t)) := fun t => by
        induction t using TensorProduct.inductionOn with
        | tmul a b =>
          simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
            Algebra.TensorProduct.lid_tmul, map_smul]; rfl
        | add u v hu hv => simp only [map_add, hu, hv]
      change hg.leftTrans g p ∈ P₀
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change π (Algebra.TensorProduct.lid K H
        (Algebra.TensorProduct.map g.toAlgHom (AlgHom.id K H) (hg.comul p))) = 0
      have h0 : Algebra.TensorProduct.map π π (hg.comul p) = 0 := hg.comul_idCompIdeal hp
      rw [h1, h0, map_zero, map_zero]
    have hmin := AffineGroupAlg.comap_minimalPrime_of_algEquiv (hg.leftTransEquiv g)
      hg.idCompIdeal_mem_minimalPrimes
    exact le_antisymm (hmin.2 ⟨hg.idCompIdeal_isPrime, bot_le⟩ hsub) hsub
  · intro heq p hp
    have hLp : hg.leftTrans g p ∈ P₀ := by rw [← heq] at hp; exact hp
    have h1 : hg.counit (hg.leftTrans g p) = 0 := hg.idCompIdeal_le_augIdeal hLp
    have h2 := congrArg (fun f : H →ₐ[K] K => f p) (hg.comp_leftTrans g 1)
    rw [mul_one] at h2
    exact h2.symm.trans h1

lemma AffineGroupAlg.idCompSubgroup_finite_quotient [Algebra.FiniteType K H]
    (hg : AffineGroupAlg K H) :
    Finite (AffineGroupPt hg ⧸ hg.idCompSubgroup) := by
  have : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing K H
  have : hg.idCompSubgroup.Normal := hg.idCompSubgroup_normal
  have hfin : (minimalPrimes H).Finite := minimalPrimes.finite_of_isNoetherianRing H
  have : Finite (minimalPrimes H) := hfin.to_subtype
  let f : AffineGroupPt hg → minimalPrimes H := fun g =>
    ⟨hg.idCompIdeal.comap (hg.leftTransEquiv g).toRingHom,
      AffineGroupAlg.comap_minimalPrime_of_algEquiv (hg.leftTransEquiv g)
        hg.idCompIdeal_mem_minimalPrimes⟩
  have hf_eq : ∀ g₁ g₂ : AffineGroupPt hg, f g₁ = f g₂ →
      (QuotientGroup.mk g₁ : AffineGroupPt hg ⧸ hg.idCompSubgroup) = QuotientGroup.mk g₂ := by
    intro g₁ g₂ h12
    have hval : hg.idCompIdeal.comap (hg.leftTransEquiv g₁).toRingHom =
        hg.idCompIdeal.comap (hg.leftTransEquiv g₂).toRingHom := congrArg Subtype.val h12
    have hmem : g₂⁻¹ * g₁ ∈ hg.idCompSubgroup := by
      rw [hg.mem_idCompSubgroup_iff_comap_leftTrans]
      ext x
      have hx := Ideal.ext_iff.mp hval (hg.leftTrans g₂⁻¹ x)
      simp only [Ideal.mem_comap] at hx ⊢
      change hg.leftTrans g₁ (hg.leftTrans g₂⁻¹ x) ∈ hg.idCompIdeal ↔
        hg.leftTrans g₂ (hg.leftTrans g₂⁻¹ x) ∈ hg.idCompIdeal at hx
      change hg.leftTrans (g₂⁻¹ * g₁) x ∈ hg.idCompIdeal ↔ x ∈ hg.idCompIdeal
      rw [hg.leftTrans_mul]
      change hg.leftTrans g₁ (hg.leftTrans g₂⁻¹ x) ∈ hg.idCompIdeal ↔ x ∈ hg.idCompIdeal
      have hcancel : hg.leftTrans g₂ (hg.leftTrans g₂⁻¹ x) = x := by
        change ((hg.leftTrans g₂).comp (hg.leftTrans g₂⁻¹)) x = x
        rw [← hg.leftTrans_mul, inv_mul_cancel, hg.leftTrans_one]; rfl
      rwa [hcancel] at hx
    rw [QuotientGroup.eq]
    have hinv : (g₂⁻¹ * g₁)⁻¹ ∈ hg.idCompSubgroup := hg.idCompSubgroup.inv_mem hmem
    simpa [mul_assoc] using hinv
  let qf : AffineGroupPt hg ⧸ hg.idCompSubgroup → minimalPrimes H := fun q => f q.out
  refine Finite.of_injective qf fun q₁ q₂ hq => ?_
  have h1 := hf_eq q₁.out q₂.out hq
  simpa only [Quotient.out_eq] using h1

/-- Equivalence between `K`-points of `H° = H ⧸ P₀` and elements of `G°`. -/
noncomputable def AffineGroupAlg.idCompPtEquiv (hg : AffineGroupAlg K H) :
    AffineGroupPt hg.idCompHopf ≃* hg.idCompSubgroup where
  toFun g := ⟨⟨g.toAlgHom.comp (Ideal.Quotient.mkₐ K hg.idCompIdeal)⟩,
    fun p hp => by
      change g.toAlgHom (Ideal.Quotient.mk hg.idCompIdeal p) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]⟩
  invFun g := ⟨Ideal.Quotient.liftₐ hg.idCompIdeal g.val.toAlgHom fun p hp => g.property hp⟩
  left_inv g := AffineGroupPt.ext (by
    ext q
    obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective q
    rfl)
  right_inv g := Subtype.ext (AffineGroupPt.ext (by ext h; rfl))
  map_mul' g₁ g₂ := Subtype.ext (AffineGroupPt.ext (by
    ext h
    let π := Ideal.Quotient.mkₐ K hg.idCompIdeal
    have h1 : ∀ t : H ⊗[K] H,
        (Algebra.TensorProduct.lmul' K (S := K))
          (Algebra.TensorProduct.map g₁.toAlgHom g₂.toAlgHom
            (Algebra.TensorProduct.map π π t)) =
        (Algebra.TensorProduct.lmul' K (S := K))
          (Algebra.TensorProduct.map (g₁.toAlgHom.comp π) (g₂.toAlgHom.comp π) t) := fun t => by
      induction t using TensorProduct.inductionOn with
      | tmul a b => simp [π]
      | add u v hu hv => simp only [map_add, hu, hv]
    exact h1 (hg.comul h)))

end IdentityComponent

end Dwork
