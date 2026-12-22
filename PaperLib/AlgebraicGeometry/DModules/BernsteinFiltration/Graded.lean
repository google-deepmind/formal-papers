module

public import PaperLib.AlgebraicGeometry.DModules.BernsteinFiltration.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Data.Sym.Card
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# PBW Bases, Associated Graded Polynomial Isomorphism, and Krull Dimension

This module constructs the characteristic-zero PBW basis `WeylAlgebra.pbwBasis` and filtered PBW
basis `WeylAlgebra.bernsteinFiltrationBasis` of `bernsteinFiltration K σ m` with stars-and-bars
dimension `(2 * card σ + m).choose m`, proves the graded polynomial isomorphism
`WeylAlgebra.associatedGradedBernsteinEquiv` between `MvPolynomial (σ ⊕ σ) K` and
`Algebra.Filtration.AssociatedGraded (bernsteinFiltration K σ)`, deduces that `WeylAlgebra K σ` is
an integral domain and left/right Noetherian, and computes the Krull dimension `2 * Fintype.card σ`
of the associated graded ring over a characteristic-zero field.

## Main declarations

- `WeylAlgebra.associatedGradedBernsteinAlgHom`, `WeylAlgebra.associatedGradedBernsteinAlgHom_def`,
  `WeylAlgebra.associatedGradedBernsteinAlgHom_bijective`,
  `WeylAlgebra.associatedGradedBernsteinEquiv`, `WeylAlgebra.associatedGradedBernsteinEquiv_def`,
  `WeylAlgebra.map_homogeneousSubmodule_associatedGradedBernsteinEquiv`: canonical graded
  polynomial algebra isomorphism onto `AssociatedGraded (bernsteinFiltration K σ)`.
- `WeylAlgebra.mvPolySumLinearEquiv`, `WeylAlgebra.pbwBasis`,
  `WeylAlgebra.bernsteinFiltrationBasis`, `WeylAlgebra.bernsteinIndexEquivSym`,
  `WeylAlgebra.card_bernsteinIndex`, `WeylAlgebra.finrank_bernsteinFiltration`,
  `WeylAlgebra.finrank_bernsteinFiltration_symm`: characteristic-zero PBW bases and binomial
  dimension formulas.
- `WeylAlgebra.instIsDomainAssociatedGradedBernstein`, `WeylAlgebra.instIsDomain`,
  `WeylAlgebra.instIsNoetherianRingAssociatedGradedBernstein`, `WeylAlgebra.instIsNoetherianRing`,
  `WeylAlgebra.instIsNoetherianRingMulOpposite`,
  `WeylAlgebra.ringKrullDim_associatedGradedBernstein`: domain, left/right Noetherianity, and
  Krull dimension `2 * Fintype.card σ`.
-/

public section

namespace WeylAlgebra

section PBWBasisAndGraded
private lemma sumFinsuppEquivProdFinsupp_symm_eq_add_mapDomain {σ : Type*} (α β : σ →₀ ℕ) :
    Finsupp.sumFinsuppEquivProdFinsupp.symm (α, β) =
      Finsupp.mapDomain Sum.inl α + Finsupp.mapDomain Sum.inr β := by
  ext (i | j)
  · rw [Finsupp.sumFinsuppEquivProdFinsupp_symm_inl, add_apply,
      Finsupp.mapDomain_apply_of_injective Sum.inl_injective α i,
      Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨x, ⟨⟩⟩), add_zero]
  · rw [Finsupp.sumFinsuppEquivProdFinsupp_symm_inr, add_apply,
      Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨x, ⟨⟩⟩),
      Finsupp.mapDomain_apply_of_injective Sum.inr_injective β j, zero_add]

private lemma sumFinsupp_symm_monomial_split {k σ : Type*} [CommSemiring k]
    (α β : σ →₀ ℕ) (r : k) :
    MvPolynomial.monomial (Finsupp.sumFinsuppEquivProdFinsupp.symm (α, β)) r =
      r • (MvPolynomial.rename Sum.inl (MvPolynomial.monomial α (1 : k)) *
        MvPolynomial.rename Sum.inr (MvPolynomial.monomial β (1 : k))) := by
  rw [MvPolynomial.rename_monomial, MvPolynomial.rename_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.smul_monomial, smul_eq_mul,
    mul_one, sumFinsuppEquivProdFinsupp_symm_eq_add_mapDomain]

private lemma symbol_congr_bernstein {k σ : Type*} [CommRing k] {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (u : bernsteinFiltration k σ m₁) (v : bernsteinFiltration k σ m₂) (huv : u.val = v.val) :
    Algebra.Filtration.symbol (bernsteinFiltration k σ) m₁ u =
      Algebra.Filtration.symbol (bernsteinFiltration k σ) m₂ v := by
  subst hm; exact congrArg _ (Subtype.ext huv)

section GradedAlgHom

variable (k σ : Type*) [CommRing k]

/-- Canonical `k`-algebra homomorphism from `MvPolynomial (σ ⊕ σ) k` to
`Algebra.Filtration.AssociatedGraded (bernsteinFiltration k σ)` sending `X (.inl i)` to
`symbol _ 1 ⟨X k i, _⟩` and `X (.inr i)` to `symbol _ 1 ⟨D k i, _⟩`. -/
noncomputable def associatedGradedBernsteinAlgHom :
    MvPolynomial (σ ⊕ σ) k →ₐ[k]
      Algebra.Filtration.AssociatedGraded (bernsteinFiltration k σ) :=
  MvPolynomial.aeval (Sum.elim
    (fun i : σ ↦ Algebra.Filtration.symbol (bernsteinFiltration k σ) 1
      ⟨X k i, X_mem_bernsteinFiltration_one i⟩)
    (fun i : σ ↦ Algebra.Filtration.symbol (bernsteinFiltration k σ) 1
      ⟨D k i, D_mem_bernsteinFiltration_one i⟩))

/-- Definitional expansion of `WeylAlgebra.associatedGradedBernsteinAlgHom`. -/
theorem associatedGradedBernsteinAlgHom_def :
    associatedGradedBernsteinAlgHom k σ = MvPolynomial.aeval (Sum.elim
      (fun i : σ ↦ Algebra.Filtration.symbol (bernsteinFiltration k σ) 1
        ⟨X k i, X_mem_bernsteinFiltration_one i⟩)
      (fun i : σ ↦ Algebra.Filtration.symbol (bernsteinFiltration k σ) 1
        ⟨D k i, D_mem_bernsteinFiltration_one i⟩)) := by rfl

/-- Evaluation of `associatedGradedBernsteinAlgHom k σ` on the coordinate indeterminate
`MvPolynomial.X (Sum.inl i)`. -/
@[simp, grind =]
theorem associatedGradedBernsteinAlgHom_X_inl (i : σ) :
    associatedGradedBernsteinAlgHom k σ (MvPolynomial.X (Sum.inl i)) =
      Algebra.Filtration.symbol (bernsteinFiltration k σ) 1
        ⟨X k i, X_mem_bernsteinFiltration_one i⟩ := by simp [associatedGradedBernsteinAlgHom]

/-- Evaluation of `associatedGradedBernsteinAlgHom k σ` on the differential indeterminate
`MvPolynomial.X (Sum.inr i)`. -/
@[simp, grind =]
theorem associatedGradedBernsteinAlgHom_X_inr (i : σ) :
    associatedGradedBernsteinAlgHom k σ (MvPolynomial.X (Sum.inr i)) =
      Algebra.Filtration.symbol (bernsteinFiltration k σ) 1
        ⟨D k i, D_mem_bernsteinFiltration_one i⟩ := by simp [associatedGradedBernsteinAlgHom]

private lemma symbol_monomial_gen (M : (σ →₀ ℕ) → WeylAlgebra k σ) (g : σ → WeylAlgebra k σ)
    (inj : σ → σ ⊕ σ) (h0 : M 0 = 1) (hadd : ∀ α β, M (α + β) = M α * M β)
    (hsingle : ∀ i d, M (Finsupp.single i d) = g i ^ d)
    (hmem : ∀ α : σ →₀ ℕ, M α ∈ bernsteinFiltration k σ (α.sum fun _ d ↦ d))
    (hg1 : ∀ i, g i ∈ bernsteinFiltration k σ 1)
    (himg : ∀ i, associatedGradedBernsteinAlgHom k σ (MvPolynomial.X (inj i)) =
      Algebra.Filtration.symbol (bernsteinFiltration k σ) 1 ⟨g i, hg1 i⟩) (α : σ →₀ ℕ) :
    Algebra.Filtration.symbol (bernsteinFiltration k σ) (α.sum fun _ d ↦ d) ⟨M α, hmem α⟩ =
      associatedGradedBernsteinAlgHom k σ
        (MvPolynomial.rename inj (MvPolynomial.monomial α (1 : k))) := by
  classical
  have hgpow : ∀ i n, g i ^ n ∈ bernsteinFiltration k σ n := fun i n ↦ by
    have h := hmem (Finsupp.single i n)
    rwa [hsingle, Finsupp.sum_single_index (a := i) (b := n) rfl] at h
  induction α using Finsupp.induction with
  | zero =>
    rw [MvPolynomial.monomial_zero', MvPolynomial.C_1, map_one, map_one,
      ← Algebra.Filtration.symbol_one (bernsteinFiltration k σ)]
    exact symbol_congr_bernstein Finsupp.sum_zero_index _ _ h0
  | single_add i d α _ _ ih =>
    rw [show MvPolynomial.monomial (Finsupp.single i d + α) (1 : k) =
      MvPolynomial.X i ^ d * MvPolynomial.monomial α 1 by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul],
      map_mul, map_pow, MvPolynomial.rename_X, map_mul, map_pow, himg, ← ih]
    have hpow : ∀ n : ℕ,
        (Algebra.Filtration.symbol (bernsteinFiltration k σ) 1 ⟨g i, hg1 i⟩) ^ n =
          Algebra.Filtration.symbol (bernsteinFiltration k σ) n ⟨g i ^ n, hgpow i n⟩ := fun n ↦ by
      induction n with
      | zero =>
        rw [pow_zero, ← Algebra.Filtration.symbol_one (bernsteinFiltration k σ)]
        exact congrArg _ (Subtype.ext (pow_zero _).symm)
      | succ n ihn =>
        rw [pow_succ', ihn, Algebra.Filtration.symbol_mul_symbol]
        exact symbol_congr_bernstein (Nat.add_comm 1 n) _ _ (pow_succ' (g i) n).symm
    rw [hpow d, Algebra.Filtration.symbol_mul_symbol]
    have hsum : (Finsupp.single i d + α).sum (fun _ e ↦ e) = d + α.sum (fun _ e ↦ e) := by
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_single_index (a := i) (b := d) rfl]
    exact symbol_congr_bernstein hsum _ _ ((hadd _ _).trans (congrArg (· * M α) (hsingle i d)))

private lemma associatedGradedBernsteinAlgHom_monomial_symm (α β : σ →₀ ℕ) (r : k) :
    associatedGradedBernsteinAlgHom k σ
      (MvPolynomial.monomial (Finsupp.sumFinsuppEquivProdFinsupp.symm (α, β)) r) =
    r • Algebra.Filtration.symbol (bernsteinFiltration k σ)
      ((α.sum fun _ d ↦ d) + (β.sum fun _ d ↦ d))
      ⟨XMonomial k α * DMonomial k β, XMonomial_mul_DMonomial_mem_bernsteinFiltration le_rfl⟩ := by
  have hX : ∀ γ : σ →₀ ℕ, XMonomial k γ ∈ bernsteinFiltration k σ (γ.sum fun _ d ↦ d) := fun γ ↦ by
    simpa using XMonomial_mul_DMonomial_mem_bernsteinFiltration (k := k) (α := γ) (β := 0)
      (m := γ.sum fun _ d ↦ d) (by simp)
  have hD : ∀ γ : σ →₀ ℕ, DMonomial k γ ∈ bernsteinFiltration k σ (γ.sum fun _ d ↦ d) := fun γ ↦ by
    simpa using XMonomial_mul_DMonomial_mem_bernsteinFiltration (k := k) (α := 0) (β := γ)
      (m := γ.sum fun _ d ↦ d) (by simp)
  rw [sumFinsupp_symm_monomial_split, AlgHom.map_smul_of_tower, map_mul,
    ← symbol_monomial_gen k σ (XMonomial k) (X k) Sum.inl (XMonomial_zero k)
      (XMonomial_add (k := k)) (XMonomial_single (k := k)) hX X_mem_bernsteinFiltration_one
      (associatedGradedBernsteinAlgHom_X_inl k σ) α,
    ← symbol_monomial_gen k σ (DMonomial k) (D k) Sum.inr (DMonomial_zero k)
      (DMonomial_add (k := k)) (DMonomial_single (k := k)) hD D_mem_bernsteinFiltration_one
      (associatedGradedBernsteinAlgHom_X_inr k σ) β,
    Algebra.Filtration.symbol_mul_symbol]

end GradedAlgHom

variable (K σ : Type*) [CommRing K] [IsDomain K] [CharZero K]

/-- Linear equivalence from `MvPolynomial (σ ⊕ σ) K` onto `WeylAlgebra K σ` sending a monomial
indexed by `s : σ ⊕ σ →₀ ℕ` to `XMonomial K α * DMonomial K β`, where `(α, β)` is the
`(inl, inr)` split of `s`. -/
noncomputable def mvPolySumLinearEquiv : MvPolynomial (σ ⊕ σ) K ≃ₗ[K] WeylAlgebra K σ :=
  ((MvPolynomial.renameEquiv K (Equiv.sumComm σ σ)).toLinearEquiv.trans
    (MvPolynomial.sumAlgEquiv K σ σ).toLinearEquiv).trans (pbwLinearEquiv K σ)

/-- Definitional expansion of `WeylAlgebra.mvPolySumLinearEquiv`. -/
theorem mvPolySumLinearEquiv_def :
    mvPolySumLinearEquiv K σ =
      ((MvPolynomial.renameEquiv K (Equiv.sumComm σ σ)).toLinearEquiv.trans
        (MvPolynomial.sumAlgEquiv K σ σ).toLinearEquiv).trans (pbwLinearEquiv K σ) := by rfl

private lemma mvPolySumLinearEquiv_monomial_symm (α β : σ →₀ ℕ) (r : K) :
    mvPolySumLinearEquiv K σ
      (MvPolynomial.monomial (Finsupp.sumFinsuppEquivProdFinsupp.symm (α, β)) r) =
      r • (XMonomial K α * DMonomial K β) := by
  rw [sumFinsupp_symm_monomial_split, LinearEquiv.map_smul]; congr 1
  change pbwLinearMap K σ (MvPolynomial.sumAlgEquiv K σ σ (MvPolynomial.rename (Equiv.sumComm σ σ)
    (MvPolynomial.rename Sum.inl (MvPolynomial.monomial α 1) *
      MvPolynomial.rename Sum.inr (MvPolynomial.monomial β 1)))) = _
  rw [map_mul, MvPolynomial.rename_rename, MvPolynomial.rename_rename,
    show (Equiv.sumComm σ σ ∘ Sum.inl : σ → σ ⊕ σ) = Sum.inr from rfl,
    show (Equiv.sumComm σ σ ∘ Sum.inr : σ → σ ⊕ σ) = Sum.inl from rfl, map_mul]
  have h1 : MvPolynomial.sumAlgEquiv K σ σ
      (MvPolynomial.rename Sum.inr (MvPolynomial.monomial α 1)) =
      MvPolynomial.C (MvPolynomial.monomial α 1) :=
    AlgHom.congr_fun (MvPolynomial.sumAlgEquiv_comp_rename_inr (R := K) (S₁ := σ) (S₂ := σ))
      (MvPolynomial.monomial α 1)
  have h2 : MvPolynomial.sumAlgEquiv K σ σ (MvPolynomial.rename Sum.inl (MvPolynomial.monomial β 1))
      = MvPolynomial.monomial β 1 := by
    have hcomp := AlgHom.congr_fun
      (MvPolynomial.sumAlgEquiv_comp_rename_inl (R := K) (S₁ := σ) (S₂ := σ))
      (MvPolynomial.monomial β 1)
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at hcomp
    rw [hcomp, MvPolynomial.mapAlgHom_apply, MvPolynomial.map_monomial, map_one]
  rw [h1, h2, MvPolynomial.C_mul_monomial, mul_one, pbwLinearMap_monomial,
    ofMvPolynomialX_monomial, one_smul]

/-- Global `K`-basis of `WeylAlgebra K σ` indexed by `(σ →₀ ℕ) × (σ →₀ ℕ)`, sending `(α, β)` to
`XMonomial K α * DMonomial K β`. -/
noncomputable def pbwBasis :
    Module.Basis ((σ →₀ ℕ) × (σ →₀ ℕ)) K (WeylAlgebra K σ) :=
  ((MvPolynomial.basisMonomials (σ ⊕ σ) K).reindex Finsupp.sumFinsuppEquivProdFinsupp).map
    (mvPolySumLinearEquiv K σ)

/-- Evaluation of the global PBW basis `pbwBasis K σ` on a multi-index pair `p`. -/
@[simp, grind =]
theorem pbwBasis_apply (p : (σ →₀ ℕ) × (σ →₀ ℕ)) :
    pbwBasis K σ p = XMonomial K p.1 * DMonomial K p.2 := by
  rw [pbwBasis, Module.Basis.map_apply, Module.Basis.reindex_apply,
    MvPolynomial.coe_basisMonomials, mvPolySumLinearEquiv_monomial_symm, one_smul]

/-- Characteristic-zero PBW `K`-basis of `bernsteinFiltration K σ m`, indexed by pairs `(α, β)`
of total weight `(α.sum fun _ d ↦ d) + (β.sum fun _ d ↦ d) ≤ m`. -/
noncomputable def bernsteinFiltrationBasis (m : ℕ) :
    Module.Basis
      {p : (σ →₀ ℕ) × (σ →₀ ℕ) // (p.1.sum fun _ d ↦ d) + (p.2.sum fun _ d ↦ d) ≤ m}
      K (bernsteinFiltration K σ m) :=
  let v : {p : (σ →₀ ℕ) × (σ →₀ ℕ) // (p.1.sum fun _ d ↦ d) + (p.2.sum fun _ d ↦ d) ≤ m} →
      bernsteinFiltration K σ m := fun p ↦
    ⟨XMonomial K p.val.1 * DMonomial K p.val.2, XMonomial_mul_DMonomial_mem_bernsteinFiltration
        p.property⟩
  Module.Basis.mk (v := v)
    (by
      have hcomp : (bernsteinFiltration K σ m).subtype ∘ v = pbwBasis K σ ∘ Subtype.val := by
        ext p; simp [v]
      exact LinearIndependent.of_comp (bernsteinFiltration K σ m).subtype
        (hcomp.symm ▸ (pbwBasis K σ).linearIndependent.comp Subtype.val Subtype.val_injective))
    (fun ⟨w, hw⟩ _ ↦
      Submodule.span_induction
        (p := fun u hu ↦
          (⟨u, (bernsteinFiltration_def K σ m).symm ▸ hu⟩ : bernsteinFiltration K σ m) ∈
            Submodule.span K (Set.range v))
        (by rintro _ ⟨α, β, hab, rfl⟩; exact Submodule.subset_span ⟨⟨(α, β), hab⟩, rfl⟩)
        (Submodule.zero_mem _) (fun _ _ _ _ ↦ Submodule.add_mem _)
        (fun r _ _ ↦ Submodule.smul_mem _ r) ((bernsteinFiltration_def K σ m) ▸ hw))

/-- Underlying Weyl algebra element of the `p`-th basis vector of
`bernsteinFiltrationBasis K σ m`. -/
@[simp, grind =]
theorem coe_bernsteinFiltrationBasis_apply (m : ℕ)
    (p : {p : (σ →₀ ℕ) × (σ →₀ ℕ) // (p.1.sum fun _ d ↦ d) + (p.2.sum fun _ d ↦ d) ≤ m}) :
    ((bernsteinFiltrationBasis K σ m p : bernsteinFiltration K σ m) : WeylAlgebra K σ) =
      XMonomial K p.val.1 * DMonomial K p.val.2 := by simp [bernsteinFiltrationBasis]

/-- Every step `bernsteinFiltration K σ m` is a free `K`-module over a characteristic-zero
integral domain `K`. -/
instance instModuleFreeBernsteinFiltration (m : ℕ) :
    Module.Free K (bernsteinFiltration K σ m) :=
  Module.Free.of_basis (bernsteinFiltrationBasis K σ m)

/-- Combinatorial equivalence between multi-index pairs `(α, β)` of weight `≤ m` on a `Fintype σ`
and multisets `Sym (Option (σ ⊕ σ)) m` via slack at `none`. -/
noncomputable def bernsteinIndexEquivSym [Fintype σ] (m : ℕ) :
    {p : (σ →₀ ℕ) × (σ →₀ ℕ) // (p.1.sum fun _ d ↦ d) + (p.2.sum fun _ d ↦ d) ≤ m} ≃
      Sym (Option (σ ⊕ σ)) m := by
  classical
  have hsum : ∀ p : (σ →₀ ℕ) × (σ →₀ ℕ),
      (p.1.sum fun _ d ↦ d) + (p.2.sum fun _ d ↦ d) = ∑ u : σ ⊕ σ, Sum.elim p.1 p.2 u :=
    fun ⟨α, β⟩ ↦ by
      rw [Fintype.sum_sum_type, Finsupp.sum_fintype _ _ (fun _ ↦ rfl),
        Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; rfl
  let e₁ : {p : (σ →₀ ℕ) × (σ →₀ ℕ) // (p.1.sum fun _ d ↦ d) + (p.2.sum fun _ d ↦ d) ≤ m} ≃
      {f : σ ⊕ σ → ℕ // ∑ u, f u ≤ m} :=
    { toFun := fun p ↦ ⟨Sum.elim p.val.1 p.val.2, (hsum p.val) ▸ p.property⟩
      invFun := fun f ↦
        ⟨(Finsupp.equivFunOnFinite.symm (f.val ∘ Sum.inl),
          Finsupp.equivFunOnFinite.symm (f.val ∘ Sum.inr)), by
          rw [hsum, show Sum.elim (Finsupp.equivFunOnFinite.symm (f.val ∘ Sum.inl))
            (Finsupp.equivFunOnFinite.symm (f.val ∘ Sum.inr)) = f.val by ext (_ | _) <;> rfl]
          exact f.property⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by ext i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ by ext (_ | _) <;> rfl }
  let pad : (σ ⊕ σ → ℕ) → Option (σ ⊕ σ) → ℕ | f, none => m - ∑ u, f u | f, some u => f u
  let e₂ : {f : σ ⊕ σ → ℕ // ∑ u, f u ≤ m} ≃ {P : Option (σ ⊕ σ) → ℕ // ∑ x, P x = m} :=
    { toFun := fun f ↦ ⟨pad f.val, by rw [Fintype.sum_option]; exact Nat.sub_add_cancel f.property⟩
      invFun := fun P ↦ ⟨fun u ↦ P.val (some u), by
        have hP := P.property; rw [Fintype.sum_option] at hP; change ∑ u, P.val (some u) ≤ m; omega⟩
      left_inv := fun ⟨_, _⟩ ↦ by ext; rfl
      right_inv := fun ⟨P, hP⟩ ↦ by
        rw [Fintype.sum_option] at hP; ext (_ | _)
        · change m - ∑ u, P (some u) = P none; omega
        · rfl }
  exact (e₁.trans e₂).trans (Sym.equivNatSumOfFintype (Option (σ ⊕ σ)) m).symm

/-- For `[Fintype σ]`, the index type of `bernsteinFiltrationBasis` is a `Fintype`. -/
noncomputable scoped instance instFintypeBernsteinIndex [Fintype σ] (m : ℕ) :
    Fintype {p : (σ →₀ ℕ) × (σ →₀ ℕ) // (p.1.sum fun _ d ↦ d) + (p.2.sum fun _ d ↦ d) ≤ m} := by
  classical exact Fintype.ofEquiv (Sym (Option (σ ⊕ σ)) m) (bernsteinIndexEquivSym σ m).symm

/-- Stars-and-bars cardinality of `{p // |p.1| + |p.2| ≤ m}` equals `(2 * card σ + m).choose m`. -/
theorem card_bernsteinIndex [Fintype σ] (m : ℕ) :
    Fintype.card
      {p : (σ →₀ ℕ) × (σ →₀ ℕ) // (p.1.sum fun _ d ↦ d) + (p.2.sum fun _ d ↦ d) ≤ m} =
      (2 * Fintype.card σ + m).choose m := by
  classical
  rw [Fintype.card_congr (bernsteinIndexEquivSym σ m), Sym.card_sym_eq_choose,
    Fintype.card_option, Fintype.card_sum, ← two_mul]; congr 1; omega

/-- Every step `bernsteinFiltration K σ m` is finitely generated over `K` when `σ` is finite. -/
instance instModuleFiniteBernsteinFiltration [Finite σ] (m : ℕ) :
    Module.Finite K (bernsteinFiltration K σ m) := by
  cases nonempty_fintype σ; exact Module.Finite.of_basis (bernsteinFiltrationBasis K σ m)

/-- Binomial dimension formula for `bernsteinFiltration K σ m` (`(2 n + m).choose m` form). -/
theorem finrank_bernsteinFiltration [Fintype σ] (m : ℕ) :
    Module.finrank K (bernsteinFiltration K σ m) = (2 * Fintype.card σ + m).choose m := by
  rw [Module.finrank_eq_card_basis (bernsteinFiltrationBasis K σ m), card_bernsteinIndex]

/-- Symmetric binomial dimension formula `(m + 2 n).choose (2 n)` for
`bernsteinFiltration K σ m`. -/
theorem finrank_bernsteinFiltration_symm [Fintype σ] (m : ℕ) :
    Module.finrank K (bernsteinFiltration K σ m) =
      (m + 2 * Fintype.card σ).choose (2 * Fintype.card σ) := by
  rw [finrank_bernsteinFiltration, add_comm, Nat.choose_symm_add]

omit [IsDomain K] [CharZero K] in
private lemma principalSymbol_congr_deg {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (u : bernsteinFiltration K σ m₁) (v : bernsteinFiltration K σ m₂) (huv : u.val = v.val) :
    (DirectSum.of (Algebra.Filtration.GradedPiece (bernsteinFiltration K σ)) m₁
      (Algebra.Filtration.principalSymbol (bernsteinFiltration K σ) m₁ u)) m₂ =
      Algebra.Filtration.principalSymbol (bernsteinFiltration K σ) m₂ v := by
  subst hm; rw [DirectSum.of_eq_same]; exact congrArg _ (Subtype.ext huv)

private lemma degree_sumFinsupp_symm {σ : Type*} (α β : σ →₀ ℕ) :
    (Finsupp.sumFinsuppEquivProdFinsupp.symm (α, β)).degree =
      (α.sum fun _ d ↦ d) + (β.sum fun _ d ↦ d) := by
  change (Finsupp.sumFinsuppEquivProdFinsupp.symm (α, β)).sum (fun _ d ↦ d) = _
  rw [sumFinsuppEquivProdFinsupp_symm_eq_add_mapDomain,
    Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
    Finsupp.sum_mapDomain_index_inj Sum.inl_injective,
    Finsupp.sum_mapDomain_index_inj Sum.inr_injective]

omit [IsDomain K] [CharZero K] in
private lemma exists_homogeneous_preimage_symbol (m : ℕ) (w : WeylAlgebra K σ)
    (hw : w ∈ bernsteinFiltration K σ m) :
    ∃ f ∈ MvPolynomial.homogeneousSubmodule (σ ⊕ σ) K m,
      associatedGradedBernsteinAlgHom K σ f =
        Algebra.Filtration.symbol (bernsteinFiltration K σ) m ⟨w, hw⟩ := by
  classical
  have hgen : ∀ u, u ∈ bernsteinFiltration K σ m → ∀ hu : u ∈ bernsteinFiltration K σ m,
      ∃ f ∈ MvPolynomial.homogeneousSubmodule (σ ⊕ σ) K m,
        associatedGradedBernsteinAlgHom K σ f =
          Algebra.Filtration.symbol (bernsteinFiltration K σ) m ⟨u, hu⟩ := by
    intro u hu₀
    rw [bernsteinFiltration_def] at hu₀
    refine Submodule.span_induction
      (p := fun u _ ↦ ∀ hu : u ∈ bernsteinFiltration K σ m,
        ∃ f ∈ MvPolynomial.homogeneousSubmodule (σ ⊕ σ) K m,
          associatedGradedBernsteinAlgHom K σ f =
            Algebra.Filtration.symbol (bernsteinFiltration K σ) m ⟨u, hu⟩)
      ?_ (fun _ ↦ ⟨0, zero_mem _, by
        rw [map_zero]; symm
        exact (Algebra.Filtration.symbol_eq_zero_iff _ _).mpr (zero_mem _)⟩)
      (fun u₁ u₂ hu₁ hu₂ ih₁ ih₂ _ ↦ by
        obtain ⟨f₁, hf₁m, hf₁⟩ := ih₁ ((bernsteinFiltration_def K σ m).symm ▸ hu₁)
        obtain ⟨f₂, hf₂m, hf₂⟩ := ih₂ ((bernsteinFiltration_def K σ m).symm ▸ hu₂)
        exact ⟨f₁ + f₂, add_mem hf₁m hf₂m, by rw [map_add, hf₁, hf₂, ← map_add]; rfl⟩)
      (fun r u hu₁ ih _ ↦ by
        obtain ⟨f, hfm, hf⟩ := ih ((bernsteinFiltration_def K σ m).symm ▸ hu₁)
        exact ⟨r • f, Submodule.smul_mem _ r hfm, by
          rw [AlgHom.map_smul_of_tower, hf, ← map_smul]; rfl⟩) hu₀
    rintro _ ⟨α, β, hab, rfl⟩ hw_ab
    rcases eq_or_lt_of_le hab with heq_ab | hlt
    · let idx := Finsupp.sumFinsuppEquivProdFinsupp.symm (α, β)
      refine ⟨MvPolynomial.monomial idx (1 : K),
        MvPolynomial.isHomogeneous_monomial _ ((degree_sumFinsupp_symm α β).trans heq_ab), ?_⟩
      rw [associatedGradedBernsteinAlgHom_monomial_symm, ← map_smul]
      exact symbol_congr_bernstein heq_ab _ _ (one_smul K _)
    · refine ⟨0, zero_mem _, ?_⟩
      rw [map_zero]; symm; rw [Algebra.Filtration.symbol_eq_zero_iff]
      cases m with
      | zero => omega
      | succ m' =>
        rw [Algebra.Filtration.prev_succ]
        exact XMonomial_mul_DMonomial_mem_bernsteinFiltration (by omega)
  exact hgen w hw hw

private lemma associatedGradedBernsteinAlgHom_injective :
    Function.Injective (associatedGradedBernsteinAlgHom K σ) := by
  classical
  intro f₁ f₂ heq
  rw [← sub_eq_zero, ← map_sub] at heq; rw [← sub_eq_zero]
  set f := f₁ - f₂
  by_contra hf0
  let degFun : (σ ⊕ σ →₀ ℕ) → ℕ := fun s ↦
    ((Finsupp.sumFinsuppEquivProdFinsupp s).1.sum fun _ d ↦ d) +
      ((Finsupp.sumFinsuppEquivProdFinsupp s).2.sum fun _ d ↦ d)
  have hsupp : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf0
  obtain ⟨s₀, hs₀, hmax⟩ := f.support.exists_max_image degFun hsupp
  have hcomp_m : ∀ m : ℕ, (∀ s ∈ f.support, degFun s ≤ m) → degFun s₀ = m → False := by
    intro m hmax_m hm0
    have hcomp := congrArg
      (fun z : Algebra.Filtration.AssociatedGraded (bernsteinFiltration K σ) ↦ z m) heq
    rw [DirectSum.zero_apply] at hcomp
    let liftElem : (σ ⊕ σ →₀ ℕ) → bernsteinFiltration K σ m := fun s ↦
      if hs : s ∈ f.support then
        ⟨f.coeff s • (XMonomial K (Finsupp.sumFinsuppEquivProdFinsupp s).1 *
            DMonomial K (Finsupp.sumFinsuppEquivProdFinsupp s).2),
          Submodule.smul_mem _ _ (XMonomial_mul_DMonomial_mem_bernsteinFiltration (hmax_m s hs))⟩
      else 0
    have hm_eq : (associatedGradedBernsteinAlgHom K σ f) m =
        Algebra.Filtration.principalSymbol (bernsteinFiltration K σ) m
          (∑ s ∈ f.support, liftElem s) := by
      conv_lhs => rw [← f.support_sum_monomial_coeff, map_sum]
      have heval : ∀ (S : Finset (σ ⊕ σ →₀ ℕ))
          (g : (σ ⊕ σ →₀ ℕ) → Algebra.Filtration.AssociatedGraded (bernsteinFiltration K σ)),
          (∑ s ∈ S, g s) m = ∑ s ∈ S, (g s) m := fun S g ↦ by
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, DirectSum.add_apply, ih]
      rw [heval, map_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [show MvPolynomial.monomial s (f.coeff s) =
          MvPolynomial.monomial (Finsupp.sumFinsuppEquivProdFinsupp.symm
            (Finsupp.sumFinsuppEquivProdFinsupp s)) (f.coeff s) by rw [Equiv.symm_apply_apply],
        associatedGradedBernsteinAlgHom_monomial_symm]
      simp only [liftElem, hs, ↓reduceDIte]
      change (f.coeff s • Algebra.Filtration.symbol (bernsteinFiltration K σ) (degFun s) _) m = _
      rcases eq_or_lt_of_le (hmax_m s hs) with heq_deg | hlt_deg
      · rw [← map_smul, Algebra.Filtration.symbol_def, LinearMap.comp_apply, DirectSum.lof_eq_of]
        exact principalSymbol_congr_deg K σ heq_deg _ _ rfl
      · rw [← map_smul, Algebra.Filtration.symbol_def, LinearMap.comp_apply, DirectSum.lof_eq_of,
          DirectSum.of_eq_of_ne _ _ _ (ne_of_gt hlt_deg)]
        symm; rw [Algebra.Filtration.principalSymbol_eq_zero_iff]
        cases m with
        | zero => omega
        | succ m' =>
          rw [Algebra.Filtration.prev_succ]
          exact Submodule.smul_mem _ _
            (XMonomial_mul_DMonomial_mem_bernsteinFiltration (Nat.lt_succ_iff.mp hlt_deg))
    rw [hm_eq, Algebra.Filtration.principalSymbol_eq_zero_iff] at hcomp
    have hcoord_prev : ∀ w ∈ Algebra.Filtration.prev (bernsteinFiltration K σ) m,
        (pbwBasis K σ).repr w (Finsupp.sumFinsuppEquivProdFinsupp s₀) = 0 := by
      cases m with
      | zero => intro w hw; rw [Algebra.Filtration.prev_zero, Submodule.mem_bot] at hw; simp [hw]
      | succ m' =>
        intro w hw; rw [Algebra.Filtration.prev_succ, bernsteinFiltration_def] at hw
        refine Submodule.span_induction
          (p := fun u _ ↦ (pbwBasis K σ).repr u (Finsupp.sumFinsuppEquivProdFinsupp s₀) = 0)
          ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add, add_apply, h₁, h₂, add_zero])
          (fun r _ _ hu ↦ by rw [map_smul, smul_apply, hu, smul_zero]) hw
        rintro _ ⟨α, β, hab, rfl⟩
        rw [show XMonomial K α * DMonomial K β = pbwBasis K σ (α, β) from
          (pbwBasis_apply K σ (α, β)).symm, Module.Basis.repr_self]
        refine Finsupp.single_eq_of_ne fun heq_pair ↦ ?_
        have hp1 : (Finsupp.sumFinsuppEquivProdFinsupp s₀).1 = α := congrArg Prod.fst heq_pair
        have hp2 : (Finsupp.sumFinsuppEquivProdFinsupp s₀).2 = β := congrArg Prod.snd heq_pair
        change ((Finsupp.sumFinsuppEquivProdFinsupp s₀).1.sum fun _ d ↦ d) +
          ((Finsupp.sumFinsuppEquivProdFinsupp s₀).2.sum fun _ d ↦ d) = m' + 1 at hm0
        rw [hp1, hp2] at hm0; omega
    have hrepr := hcoord_prev _ hcomp
    have hsum_apply : ∀ (S : Finset (σ ⊕ σ →₀ ℕ))
        (g : (σ ⊕ σ →₀ ℕ) → ((σ →₀ ℕ) × (σ →₀ ℕ) →₀ K)) (p : (σ →₀ ℕ) × (σ →₀ ℕ)),
        (∑ s ∈ S, g s) p = ∑ s ∈ S, g s p := fun S g p ↦ by
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]
    rw [Submodule.coe_sum, map_sum, hsum_apply, Finset.sum_eq_single s₀] at hrepr
    · simp only [liftElem, hs₀, ↓reduceDIte, map_smul, ← pbwBasis_apply,
        Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
        Finsupp.single_eq_same] at hrepr
      exact (Finsupp.mem_support_iff.mp hs₀) hrepr
    · intro s hs hne
      simp only [liftElem, hs, ↓reduceDIte, map_smul, ← pbwBasis_apply,
        Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]
      exact Finsupp.single_eq_of_ne (Finsupp.sumFinsuppEquivProdFinsupp.injective.ne hne.symm)
    · exact fun hnot ↦ absurd hs₀ hnot
  exact hcomp_m (degFun s₀) hmax rfl

/-- Bijectivity of `associatedGradedBernsteinAlgHom K σ` over a characteristic-zero integral
domain `K`. -/
theorem associatedGradedBernsteinAlgHom_bijective :
    Function.Bijective (associatedGradedBernsteinAlgHom K σ) := by
  refine ⟨associatedGradedBernsteinAlgHom_injective K σ, fun z ↦ ?_⟩
  induction z using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨p₁, rfl⟩ := ih₁; obtain ⟨p₂, rfl⟩ := ih₂; exact ⟨p₁ + p₂, map_add _ _ _⟩
  | of m u =>
    obtain ⟨⟨x, hx⟩, rfl⟩ :=
      Algebra.Filtration.principalSymbol_surjective (bernsteinFiltration K σ) m u
    obtain ⟨f, _, hf⟩ := exists_homogeneous_preimage_symbol K σ m x hx
    exact ⟨f, hf⟩

/-- **Associated graded polynomial isomorphism for the Bernstein filtration**: over any
characteristic-zero integral domain `K` and index type `σ`, `MvPolynomial (σ ⊕ σ) K` is canonically
isomorphic as a `K`-algebra to `Algebra.Filtration.AssociatedGraded (bernsteinFiltration K σ)`. -/
noncomputable def associatedGradedBernsteinEquiv :
    MvPolynomial (σ ⊕ σ) K ≃ₐ[K]
      Algebra.Filtration.AssociatedGraded (bernsteinFiltration K σ) :=
  AlgEquiv.ofBijective (associatedGradedBernsteinAlgHom K σ)
    (associatedGradedBernsteinAlgHom_bijective K σ)

/-- Definitional expansion of `WeylAlgebra.associatedGradedBernsteinEquiv`. -/
theorem associatedGradedBernsteinEquiv_def :
    associatedGradedBernsteinEquiv K σ = AlgEquiv.ofBijective (associatedGradedBernsteinAlgHom K σ)
      (associatedGradedBernsteinAlgHom_bijective K σ) := by rfl

/-- Evaluation of `associatedGradedBernsteinEquiv K σ` on the coordinate indeterminate
`MvPolynomial.X (Sum.inl i)`. -/
@[simp, grind =]
theorem associatedGradedBernsteinEquiv_X_inl (i : σ) :
    associatedGradedBernsteinEquiv K σ (MvPolynomial.X (Sum.inl i)) =
      Algebra.Filtration.symbol (bernsteinFiltration K σ) 1
        ⟨X K i, X_mem_bernsteinFiltration_one i⟩ :=
  associatedGradedBernsteinAlgHom_X_inl K σ i

/-- Evaluation of `associatedGradedBernsteinEquiv K σ` on the differential indeterminate
`MvPolynomial.X (Sum.inr i)`. -/
@[simp, grind =]
theorem associatedGradedBernsteinEquiv_X_inr (i : σ) :
    associatedGradedBernsteinEquiv K σ (MvPolynomial.X (Sum.inr i)) =
      Algebra.Filtration.symbol (bernsteinFiltration K σ) 1
        ⟨D K i, D_mem_bernsteinFiltration_one i⟩ :=
  associatedGradedBernsteinAlgHom_X_inr K σ i

/-- Evaluation of `(associatedGradedBernsteinEquiv K σ).symm` on the degree-`1` symbol of
`X K i`. -/
@[simp, grind =]
theorem associatedGradedBernsteinEquiv_symm_symbol_X (i : σ) :
    (associatedGradedBernsteinEquiv K σ).symm
      (Algebra.Filtration.symbol (bernsteinFiltration K σ) 1
        ⟨X K i, X_mem_bernsteinFiltration_one i⟩) = MvPolynomial.X (Sum.inl i) :=
  (associatedGradedBernsteinEquiv K σ).injective (by simp)

/-- Evaluation of `(associatedGradedBernsteinEquiv K σ).symm` on the degree-`1` symbol of
`D K i`. -/
@[simp, grind =]
theorem associatedGradedBernsteinEquiv_symm_symbol_D (i : σ) :
    (associatedGradedBernsteinEquiv K σ).symm
      (Algebra.Filtration.symbol (bernsteinFiltration K σ) 1
        ⟨D K i, D_mem_bernsteinFiltration_one i⟩) = MvPolynomial.X (Sum.inr i) :=
  (associatedGradedBernsteinEquiv K σ).injective (by simp)

/-- Under `associatedGradedBernsteinEquiv K σ`, the `m`-th homogeneous polynomial submodule
`MvPolynomial.homogeneousSubmodule (σ ⊕ σ) K m` maps bijectively onto the `m`-th graded piece of
`AssociatedGraded (bernsteinFiltration K σ)`. -/
theorem map_homogeneousSubmodule_associatedGradedBernsteinEquiv (m : ℕ) :
    (MvPolynomial.homogeneousSubmodule (σ ⊕ σ) K m).map
      (associatedGradedBernsteinEquiv K σ).toLinearMap =
      LinearMap.range
        (DirectSum.lof K ℕ (Algebra.Filtration.GradedPiece (bernsteinFiltration K σ)) m) := by
  classical
  refine le_antisymm ?_ ?_
  · rw [Submodule.map_le_iff_le_comap]
    intro f hf; rw [MvPolynomial.mem_homogeneousSubmodule] at hf
    rw [Submodule.mem_comap, AlgEquiv.toLinearMap_apply, ← f.support_sum_monomial_coeff, map_sum]
    refine Submodule.sum_mem _ fun s hs ↦ ?_
    have hdeg : s.degree = m := by
      have hw := hf (MvPolynomial.mem_support_iff.mp hs)
      rw [Finsupp.weight_apply, Finsupp.sum] at hw; rw [Finsupp.degree_apply]
      simpa only [Pi.one_apply, smul_eq_mul, mul_one] using hw
    have hsum_deg : ((Finsupp.sumFinsuppEquivProdFinsupp s).1.sum fun _ d ↦ d) +
        ((Finsupp.sumFinsuppEquivProdFinsupp s).2.sum fun _ d ↦ d) = m := by
      rw [← degree_sumFinsupp_symm, Equiv.symm_apply_apply, hdeg]
    change associatedGradedBernsteinAlgHom K σ (MvPolynomial.monomial s (f.coeff s)) ∈ _
    rw [show MvPolynomial.monomial s (f.coeff s) =
        MvPolynomial.monomial (Finsupp.sumFinsuppEquivProdFinsupp.symm
          (Finsupp.sumFinsuppEquivProdFinsupp s)) (f.coeff s) by rw [Equiv.symm_apply_apply],
      associatedGradedBernsteinAlgHom_monomial_symm]
    refine Submodule.smul_mem _ _ ?_
    rw [symbol_congr_bernstein hsum_deg _
      ⟨_, XMonomial_mul_DMonomial_mem_bernsteinFiltration (le_of_eq hsum_deg)⟩ rfl]
    exact ⟨Algebra.Filtration.principalSymbol (bernsteinFiltration K σ) m _, rfl⟩
  · rintro _ ⟨u, rfl⟩
    obtain ⟨⟨x, hx⟩, rfl⟩ :=
      Algebra.Filtration.principalSymbol_surjective (bernsteinFiltration K σ) m u
    rw [Algebra.Filtration.lof_principalSymbol]
    obtain ⟨f, hfm, hf⟩ := exists_homogeneous_preimage_symbol K σ m x hx
    exact ⟨f, hfm, hf⟩

/-- Over a characteristic-zero integral domain `K`,
`Algebra.Filtration.AssociatedGraded (bernsteinFiltration K σ)` is an integral domain. -/
instance instIsDomainAssociatedGradedBernstein :
    IsDomain (Algebra.Filtration.AssociatedGraded (bernsteinFiltration K σ)) :=
  (associatedGradedBernsteinEquiv K σ).symm.toMulEquiv.isDomain (MvPolynomial (σ ⊕ σ) K)

/-- Over a characteristic-zero integral domain `K`, `WeylAlgebra K σ` is a domain (`IsDomain`). -/
instance instIsDomain : IsDomain (WeylAlgebra K σ) :=
  Algebra.Filtration.isDomain_of_associatedGraded (bernsteinFiltration K σ)

/-- Over a characteristic-zero Noetherian domain `K` and finite index set `σ`,
`Algebra.Filtration.AssociatedGraded (bernsteinFiltration K σ)` is a Noetherian ring. -/
instance instIsNoetherianRingAssociatedGradedBernstein [IsNoetherianRing K] [Finite σ] :
    IsNoetherianRing (Algebra.Filtration.AssociatedGraded (bernsteinFiltration K σ)) :=
  isNoetherianRing_of_ringEquiv (MvPolynomial (σ ⊕ σ) K)
    (associatedGradedBernsteinEquiv K σ).toRingEquiv

/-- Over a characteristic-zero Noetherian domain `K` and finite index set `σ`, `WeylAlgebra K σ` is
left Noetherian. -/
instance instIsNoetherianRing [IsNoetherianRing K] [Finite σ] :
    IsNoetherianRing (WeylAlgebra K σ) :=
  Algebra.Filtration.isNoetherianRing_of_associatedGraded (bernsteinFiltration K σ)

/-- Over a characteristic-zero Noetherian domain `K` and finite index set `σ`, `WeylAlgebra K σ` is
right Noetherian (`IsNoetherianRing (WeylAlgebra K σ)ᵐᵒᵖ`). -/
instance instIsNoetherianRingMulOpposite [IsNoetherianRing K] [Finite σ] :
    IsNoetherianRing (WeylAlgebra K σ)ᵐᵒᵖ :=
  isNoetherianRing_of_ringEquiv (WeylAlgebra K σ) (transposeAlgEquiv K σ).toRingEquiv

end PBWBasisAndGraded

section KrullDimGraded

/-- Over a characteristic-zero field `F` and finite index set `σ` (`[Fintype σ]`), the Krull
dimension of `Algebra.Filtration.AssociatedGraded (bernsteinFiltration F σ)` equals
`2 * Fintype.card σ`. -/
theorem ringKrullDim_associatedGradedBernstein (F σ : Type*) [Field F] [CharZero F] [Fintype σ] :
    ringKrullDim (Algebra.Filtration.AssociatedGraded (bernsteinFiltration F σ)) =
      (2 * Fintype.card σ : ℕ) := by
  rw [← ringKrullDim_eq_of_ringEquiv (associatedGradedBernsteinEquiv F σ).toRingEquiv,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_eq_fintype_card, Fintype.card_sum, ← two_mul]

end KrullDimGraded

end WeylAlgebra
