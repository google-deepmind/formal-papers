module

public import PaperLib.Algebra.HomAlgebra.Bialgebra
public import PaperLib.Algebra.HomAlgebra.MatchedPair

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Finite-Dimensional Bialgebra Duality: Coadjoint Matched Pairs and Standard Manin Triples

Finite-dimensional duality (`[Module.Free R A] [Module.Finite R A]`) between transposed
Hom-Poisson bialgebras, coadjoint matched pairs, and standard Manin triples on
`A × Module.Dual R A`, together with the forced `3`-torsion identities and `3`-dimensional and
`4`-dimensional involutive-twist standard Manin triple witnesses over arbitrary commutative rings
`R` and `ZMod 3`.

## Main declarations

- `LinearMap.coadjDualMulAction`, `LinearMap.coadjDualLieAction`,
  `LinearMap.isTransposedHomPoissonRep_coadj_iff`,
  `LinearMap.isTransposedHomPoissonRep_coadj_id_iff`,
  `LinearMap.isTransposedHomPoissonRep_coadjDual_iff`,
  `LinearMap.isTransposedHomPoissonRep_coadjDual_id_iff`: coadjoint actions and `3`-torsion
  representation equivalences.
- `LinearMap.isTransposedHomPoissonBialgebra_iff_isTransposedHomPoissonMatchedPair_coadj`,
  `LinearMap.isStdHomManinTriple_coadjBicrossed_iff`,
  `LinearMap.IsStdHomManinTriple.eq_coadjBicrossed`,
  `LinearMap.IsStdHomManinTriple.three_nsmul_mul_br_eq_zero`,
  `LinearMap.IsStdHomManinTriple.three_nsmul_mul_br_eq_zero_id`: finite-dimensional duality
  between bialgebras, coadjoint matched pairs, and standard Manin triples.
- `LinearMap.isStdHomManinTriple_bialgWitness0`,
  `LinearMap.isTransposedHomPoissonMatchedPair_bialgWitnessTwisted`,
  `LinearMap.isStdHomManinTriple_bialgWitnessTwisted`,
  `LinearMap.isStdHomManinTriple_bialgWitness3`,
  `LinearMap.bialgWitness3_mul_br_ne_zero`: coadjoint matched-pair and standard Manin triple
  instantiations over commutative rings `R` and `ZMod 3`.

## References

* Ismail Laraiedh, Sergei Silvestrov, *Transposed Hom-Poisson and Hom-pre-Lie Poisson algebras
  and bialgebras*, arXiv:2106.03277 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped TensorProduct

namespace LinearMap

/-! ### Finite-Dimensional Duality: Coadjoint Matched Pairs and Standard Manin Triples -/

section CoadjointDuality
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Coadjoint action `s_B : Module.Dual R A →ₗ[R] Module.End R A` dual to `dualComulMul Δ`,
characterized by `b (coadjDualMulAction Δ a x) = dualComulMul Δ a b x`. -/
def coadjDualMulAction (Δ : A →ₗ[R] A ⊗[R] A) : Module.Dual R A →ₗ[R] Module.End R A where
  toFun a := (TensorProduct.lid R A).toLinearMap ∘ₗ a.rTensor A ∘ₗ Δ
  map_add' _ _ := by
    ext x; simp only [LinearMap.comp_apply, LinearMap.rTensor_add, map_add, LinearMap.add_apply]
  map_smul' _ _ := by
    ext x; simp only [LinearMap.comp_apply, LinearMap.rTensor_smul, map_smul, RingHom.id_apply,
      LinearMap.smul_apply]

theorem coadjDualMulAction_def (Δ : A →ₗ[R] A ⊗[R] A) (a : Module.Dual R A) :
    coadjDualMulAction Δ a = (TensorProduct.lid R A).toLinearMap ∘ₗ a.rTensor A ∘ₗ Δ := rfl

@[simp, grind =] theorem apply_coadjDualMulAction (Δ : A →ₗ[R] A ⊗[R] A)
    (a b : Module.Dual R A) (x : A) :
    b (coadjDualMulAction Δ a x) = dualComulMul Δ a b x := by
  simp only [coadjDualMulAction_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    dualComulMul_apply]
  have h (t : A ⊗[R] A) : b ((TensorProduct.lid R A) (a.rTensor A t)) =
      TensorProduct.dualDistrib R A A (a ⊗ₜ[R] b) t :=
    t.inductionOn (fun _ _ ↦ by
        simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul, smul_eq_mul,
          TensorProduct.dualDistrib_apply])
      (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])
  exact h (Δ x)

/-- Coadjoint Lie action `ρ_B = -coadjDualMulAction δ` dual to `dualComulMul δ`, characterized
by `b (coadjDualLieAction δ a x) = -dualComulMul δ a b x`. -/
def coadjDualLieAction (δ : A →ₗ[R] A ⊗[R] A) : Module.Dual R A →ₗ[R] Module.End R A :=
  -coadjDualMulAction δ

theorem coadjDualLieAction_def (δ : A →ₗ[R] A ⊗[R] A) :
    coadjDualLieAction δ = -coadjDualMulAction δ := rfl

@[simp, grind =] theorem apply_coadjDualLieAction (δ : A →ₗ[R] A ⊗[R] A)
    (a b : Module.Dual R A) (x : A) :
    b (coadjDualLieAction δ a x) = -dualComulMul δ a b x := by
  simp [coadjDualLieAction_def]

private lemma map_id_alpha_of_cocomm {Δ : A →ₗ[R] A ⊗[R] A} {α : Module.End R A}
    (hc : IsHomCocommutative Δ) (hα : TensorProduct.map α LinearMap.id ∘ₗ Δ = Δ ∘ₗ α) :
    TensorProduct.map LinearMap.id α ∘ₗ Δ = Δ ∘ₗ α := by
  ext x
  have hcomm (t : A ⊗[R] A) :
      (TensorProduct.comm R A A) (TensorProduct.map α LinearMap.id t) =
        TensorProduct.map LinearMap.id α ((TensorProduct.comm R A A) t) :=
    t.inductionOn (fun _ _ ↦ by simp) (fun _ _ ha hb ↦ by simp only [map_add, ha, hb])
  have h1 := LinearMap.congr_fun hα x
  have h2 := LinearMap.congr_fun hc x
  have h3 := LinearMap.congr_fun hc (α x)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h1 h2 h3 ⊢
  rw [← h2, ← hcomm (Δ x), h1, h3]

private lemma map_id_alpha_of_skew {δ : A →ₗ[R] A ⊗[R] A} {α : Module.End R A}
    (hs : (TensorProduct.comm R A A).toLinearMap ∘ₗ δ = -δ)
    (hα : TensorProduct.map α LinearMap.id ∘ₗ δ = δ ∘ₗ α) :
    TensorProduct.map LinearMap.id α ∘ₗ δ = δ ∘ₗ α := by
  ext x
  have hcomm (t : A ⊗[R] A) :
      (TensorProduct.comm R A A) (TensorProduct.map α LinearMap.id t) =
        TensorProduct.map LinearMap.id α ((TensorProduct.comm R A A) t) :=
    t.inductionOn (fun _ _ ↦ by simp) (fun _ _ ha hb ↦ by simp only [map_add, ha, hb])
  have h1 := LinearMap.congr_fun hα x
  have h2 : -((TensorProduct.comm R A A) (δ x)) = δ x := by
    have h := LinearMap.congr_fun hs x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.neg_apply] at h
    rw [h, neg_neg]
  have h3 : -((TensorProduct.comm R A A) (δ (α x))) = δ (α x) := by
    have h := LinearMap.congr_fun hs (α x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.neg_apply] at h
    rw [h, neg_neg]
  simp only [LinearMap.comp_apply] at h1 ⊢
  rw [← h2, map_neg, ← hcomm (δ x), h1, h3]

section TorsionAndDualRep

/-- Equivalence between the coadjoint representation condition on `Module.Dual R A` and the
`3`-torsion identities under centroid and `α²`-stability hypotheses (when `2` is invertible). -/
theorem isTransposedHomPoissonRep_coadj_iff [Invertible (2 : R)]
    {μ br : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} (h : IsTransposedHomPoisson μ br α)
    (hinj : Function.Injective (Module.Dual.eval R A))
    (hαμ : ∀ x y : A, α (μ x y) = μ (α x) y) (hαbr : ∀ x y : A, α (br x y) = br (α x) y)
    (hα2μ : ∀ x y : A, μ (α (α x)) y = μ (α x) y)
    (hα2br : ∀ x y : A, br (α (α x)) y = br (α x) y) :
    IsTransposedHomPoissonRep μ br α (-dualNegTrans (leftAction μ))
        (dualNegTrans (leftAction br)) (Module.Dual.transpose α) ↔
      (∀ x y z : A, (3 : ℕ) • μ (α z) (br x y) = 0) ∧
        (∀ x y z : A, (3 : ℕ) • br (μ (α x) y) z = 0) := by
  have hαμR : ∀ a b : A, α (μ a b) = μ a (α b) := fun a b ↦ by
    rw [h.1.comm a b, hαμ b a, h.1.comm (α b) a]
  have hαbrR : ∀ a b : A, α (br a b) = br a (α b) := fun a b ↦ by
    rw [h.2.1.skew a b, map_neg, hαbr b a, h.2.1.skew (α b) a, neg_neg]
  have h1 : ∀ x : A, α ∘ₗ leftAction μ (α x) = leftAction μ x ∘ₗ α := fun x ↦ by
    ext y
    simp only [LinearMap.comp_apply, leftAction_apply]
    rw [hαμ (α x) y, hα2μ x y, ← hαμR x y, hαμ x y]
  have h2 : ∀ x : A, α ∘ₗ leftAction br (α x) = leftAction br x ∘ₗ α := fun x ↦ by
    ext y
    simp only [LinearMap.comp_apply, leftAction_apply]
    rw [hαbr (α x) y, hα2br x y, ← hαbrR x y, hαbr x y]
  have h3 : ∀ x y : A, α ∘ₗ leftAction μ (μ x y) = leftAction μ y ∘ₗ leftAction μ (α x) :=
    fun x y ↦ by
      ext z; simp only [LinearMap.comp_apply, leftAction_apply]
      rw [hαμR (μ x y) z, h.1.assoc x y z, h.1.comm y z, ← h.1.assoc x z y,
        ← hαμR (μ x z) y, hαμ (μ x z) y, hαμ x z, h.1.comm (μ (α x) z) y]
  have h4 : ∀ x y : A, -(α ∘ₗ leftAction br (br x y)) =
      leftAction br y ∘ₗ leftAction br (α x) - leftAction br x ∘ₗ leftAction br (α y) :=
    fun x y ↦ by
      ext z
      simp only [LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.sub_apply, leftAction_apply]
      rw [hαbrR (br x y) z, h.2.1.skew (br x y) (α z), neg_neg,
        eq_neg_of_add_eq_zero_right (h.2.1.jacobi x y z),
        ← hαbr x (br y z), hαbrR x (br y z), hαbr y z,
        h.2.1.skew z x, map_neg, ← hαbr y (br x z), hαbrR y (br x z), hαbr x z]
      abel
  have h5_iff : (∀ x y : A,
      (2 : ℕ) • (α ∘ₗ leftAction μ (br x y)) =
        leftAction μ x ∘ₗ leftAction br (α y) - leftAction μ y ∘ₗ leftAction br (α x)) ↔
      ∀ x y z : A, (3 : ℕ) • μ (α z) (br x y) = 0 := by
    simp only [LinearMap.ext_iff, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.sub_apply, leftAction_apply]
    refine ⟨fun h5 x y z ↦ ?_, fun h3 x y z ↦ ?_⟩
    · have hz := h5 x y z
      rw [h.1.comm (br x y) z, hαμ z (br x y), ← hαbr y z, ← hαμR x (br y z), hαμ x (br y z),
        ← hαbr x z, ← hαμR y (br x z), hαμ y (br x z), h.2.1.skew x z, map_neg,
        sub_neg_eq_add, eq_neg_of_add_eq_zero_left (h.cyclic_mul_apply x y z)] at hz
      rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul, hz, neg_add_cancel]
    · have hz := h3 x y z
      rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul] at hz
      rw [h.1.comm (br x y) z, hαμ z (br x y), ← hαbr y z, ← hαμR x (br y z), hαμ x (br y z),
        ← hαbr x z, ← hαμR y (br x z), hαμ y (br x z), h.2.1.skew x z, map_neg, sub_neg_eq_add,
        eq_neg_of_add_eq_zero_left (h.cyclic_mul_apply x y z)]
      exact eq_neg_of_add_eq_zero_left hz
  rw [isTransposedHomPoissonRep_dual_iff_of_injective_eval hinj]
  refine ⟨fun ⟨_, _, _, _, h5, h6⟩ ↦ ?_, fun ⟨h3a, h3b⟩ ↦ ?_⟩
  · have h3a := h5_iff.mp h5
    refine ⟨h3a, fun x y z ↦ ?_⟩
    have hz := LinearMap.congr_fun (h6 x z) y
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.add_apply,
      leftAction_apply] at hz
    have hbr_c : br (α z) (μ x y) = -br (μ (α x) y) z := by
      rw [← hαbr z (μ x y), hαbrR z (μ x y), hαμ x y, h.2.1.skew z (μ (α x) y)]
    have htl2 : br (μ x z) (α y) = (2 : ℕ) • μ (α x) (br z y) + br (μ (α x) y) z := by
      have htl' := h.transposedHomLeibniz z y x
      rw [hbr_c] at htl'
      exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr htl'.symm]; abel)
    rw [h.2.1.skew z (μ (α x) y), hαbrR (μ x z) y, ← hαbr z y, ← hαμR x (br z y), hαμ x (br z y),
      htl2, smul_neg] at hz
    have hsum : (3 : ℕ) • br (μ (α x) y) z + (3 : ℕ) • μ (α x) (br z y) = 0 := by
      have heq : (3 : ℕ) • br (μ (α x) y) z + (3 : ℕ) • μ (α x) (br z y) =
          (2 : ℕ) • μ (α x) (br z y) + br (μ (α x) y) z + μ (α x) (br z y) -
            (-((2 : ℕ) • br (μ (α x) y) z)) := by
        rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul, add_nsmul, one_nsmul]; abel
      rw [heq, ← hz, sub_self]
    rwa [h3a z y x, add_zero] at hsum
  · refine ⟨h1, h2, h3, h4, h5_iff.mpr h3a, fun x y ↦ ?_⟩
    ext z
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.add_apply, leftAction_apply]
    have hbr_c : br (α y) (μ x z) = -br (μ (α x) z) y := by
      rw [← hαbr y (μ x z), hαbrR y (μ x z), hαμ x z, h.2.1.skew y (μ (α x) z)]
    have htl' := h.transposedHomLeibniz y z x
    rw [hbr_c] at htl'
    have htl2 : br (μ x y) (α z) = (2 : ℕ) • μ (α x) (br y z) + br (μ (α x) z) y :=
      eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr htl'.symm]; abel)
    rw [h.2.1.skew y (μ (α x) z), hαbrR (μ x y) z, ← hαbr y z, ← hαμR x (br y z), hαμ x (br y z),
      htl2, smul_neg]
    have h3z := h3b x z y; have h3m := h3a y z x
    rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul] at h3z h3m
    exact eq_of_sub_eq_zero (by
      calc -((2 : ℕ) • br (μ (α x) z) y) - ((2 : ℕ) • μ (α x) (br y z) + br (μ (α x) z) y +
              μ (α x) (br y z))
          = -((2 : ℕ) • br (μ (α x) z) y + br (μ (α x) z) y) -
              ((2 : ℕ) • μ (α x) (br y z) + μ (α x) (br y z)) := by abel
        _ = 0 := by rw [h3z, h3m]; simp)

/-- Untwisted (`α = LinearMap.id`) specialization of
`LinearMap.isTransposedHomPoissonRep_coadj_iff`. -/
theorem isTransposedHomPoissonRep_coadj_id_iff [Invertible (2 : R)]
    {μ br : A →ₗ[R] A →ₗ[R] A} (h : IsTransposedHomPoisson μ br LinearMap.id)
    (hinj : Function.Injective (Module.Dual.eval R A)) :
    IsTransposedHomPoissonRep μ br LinearMap.id (-dualNegTrans (leftAction μ))
        (dualNegTrans (leftAction br))
        (Module.Dual.transpose (LinearMap.id : Module.End R A)) ↔
      (∀ x y z : A, (3 : ℕ) • μ z (br x y) = 0) ∧
        (∀ x y z : A, (3 : ℕ) • br (μ x y) z = 0) :=
  isTransposedHomPoissonRep_coadj_iff h hinj (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private lemma isTransposedHomPoissonRep_conj {B V W : Type*} [AddCommGroup B] [Module R B]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    {μ br : B →ₗ[R] B →ₗ[R] B} {α : Module.End R B}
    {s ρ : B →ₗ[R] Module.End R V} {β : Module.End R V} (e : V ≃ₗ[R] W)
    (h : IsTransposedHomPoissonRep μ br α s ρ β) :
    IsTransposedHomPoissonRep μ br α (e.conj.toLinearMap ∘ₗ s) (e.conj.toLinearMap ∘ₗ ρ)
      (e.conj β) := by
  refine ⟨⟨fun x y ↦ ?_, fun x ↦ ?_⟩, ⟨fun x y ↦ ?_, fun x ↦ ?_⟩, fun x y ↦ ?_, fun x y ↦ ?_⟩ <;>
    ext w <;> simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.conj_apply,
      LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, e.symm_apply_apply]
  · rw [h.1.map_mul x y (e.symm w)]
  · rw [h.1.beta_apply x (e.symm w)]
  · rw [h.2.1.map_br x y (e.symm w), map_sub]
  · rw [h.2.1.beta_apply x (e.symm w)]
  · rw [← map_nsmul, h.two_nsmul_br_apply x y (e.symm w), map_sub]
  · rw [← map_nsmul, h.two_nsmul_mul_apply x y (e.symm w), map_add]

/-- Equivalence between the dual-algebra coadjoint representation `(coadjDualMulAction Δ,
coadjDualLieAction δ, α)` on `A` and the `3`-torsion identities on `Module.Dual R A` under
centroid and `α²`-stability hypotheses. -/
theorem isTransposedHomPoissonRep_coadjDual_iff [Invertible (2 : R)]
    [Module.Free R A] [Module.Finite R A] {Δ δ : A →ₗ[R] A ⊗[R] A} {α : Module.End R A}
    (hC : IsTransposedHomPoissonCoalgebra Δ δ α)
    (hαΔ : TensorProduct.map α LinearMap.id ∘ₗ Δ = Δ ∘ₗ α)
    (hαδ : TensorProduct.map α LinearMap.id ∘ₗ δ = δ ∘ₗ α)
    (hα2Δ : TensorProduct.map (α ∘ₗ α) LinearMap.id ∘ₗ Δ = TensorProduct.map α LinearMap.id ∘ₗ Δ)
    (hα2δ : TensorProduct.map (α ∘ₗ α) LinearMap.id ∘ₗ δ = TensorProduct.map α LinearMap.id ∘ₗ δ) :
    IsTransposedHomPoissonRep (dualComulMul Δ) (dualComulMul δ) (Module.Dual.transpose α)
        (coadjDualMulAction Δ) (coadjDualLieAction δ) α ↔
      (∀ a b c : Module.Dual R A,
          (3 : ℕ) • dualComulMul Δ (Module.Dual.transpose α c) (dualComulMul δ a b) = 0) ∧
        (∀ a b c : Module.Dual R A,
          (3 : ℕ) • dualComulMul δ (dualComulMul Δ (Module.Dual.transpose α a) b) c = 0) := by
  have hD := (isTransposedHomPoisson_dualComulMul_iff Δ δ α).mpr hC
  let e : A ≃ₗ[R] Module.Dual R (Module.Dual R A) := Module.evalEquiv R A
  have hinj : Function.Injective (Module.Dual.eval R (Module.Dual R A)) := fun φ₁ φ₂ hφ ↦ by
    ext x; simpa [e] using LinearMap.congr_fun hφ (e x)
  have hαμ : ∀ a b : Module.Dual R A,
      Module.Dual.transpose α (dualComulMul Δ a b) =
        dualComulMul Δ (Module.Dual.transpose α a) b := fun a b ↦ by
    ext x; simp only [Module.Dual.transpose_apply, dualComulMul_apply, LinearMap.comp_apply]
    change TensorProduct.dualDistrib R A A (a ⊗ₜ[R] b) ((Δ ∘ₗ α) x) = _
    rw [← hαΔ, LinearMap.comp_apply, dualDistrib_map_right]; rfl
  have hαbr : ∀ a b : Module.Dual R A,
      Module.Dual.transpose α (dualComulMul δ a b) =
        dualComulMul δ (Module.Dual.transpose α a) b := fun a b ↦ by
    ext x; simp only [Module.Dual.transpose_apply, dualComulMul_apply, LinearMap.comp_apply]
    change TensorProduct.dualDistrib R A A (a ⊗ₜ[R] b) ((δ ∘ₗ α) x) = _
    rw [← hαδ, LinearMap.comp_apply, dualDistrib_map_right]; rfl
  have hα2 (γ : A →ₗ[R] A ⊗[R] A)
      (hγ : TensorProduct.map (α ∘ₗ α) LinearMap.id ∘ₗ γ = TensorProduct.map α LinearMap.id ∘ₗ γ)
      (a b : Module.Dual R A) :
      dualComulMul γ (Module.Dual.transpose α (Module.Dual.transpose α a)) b =
        dualComulMul γ (Module.Dual.transpose α a) b := by
    ext x; simp only [dualComulMul_apply]
    have hx := LinearMap.congr_fun hγ x; simp only [LinearMap.comp_apply] at hx
    have hl : TensorProduct.dualDistrib R A A
        ((Module.Dual.transpose α (Module.Dual.transpose α a)) ⊗ₜ[R] b) (γ x) =
        TensorProduct.dualDistrib R A A (a ⊗ₜ[R] b)
          (TensorProduct.map (α ∘ₗ α) LinearMap.id (γ x)) := by rw [dualDistrib_map_right]; rfl
    have hr : TensorProduct.dualDistrib R A A ((Module.Dual.transpose α a) ⊗ₜ[R] b) (γ x) =
        TensorProduct.dualDistrib R A A (a ⊗ₜ[R] b) (TensorProduct.map α LinearMap.id (γ x)) := by
      rw [dualDistrib_map_right]; rfl
    rw [hl, hr, hx]
  have hs : e.conj.toLinearMap ∘ₗ coadjDualMulAction Δ =
      -dualNegTrans (leftAction (dualComulMul Δ)) := by ext a φ b; simp [e]
  have hρ : e.conj.toLinearMap ∘ₗ coadjDualLieAction δ =
      dualNegTrans (leftAction (dualComulMul δ)) := by ext a φ b; simp [e]
  have hβ : e.conj α = Module.Dual.transpose (Module.Dual.transpose α) := by
    ext φ b
    simp only [e, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      Module.evalEquiv_apply, Module.Dual.transpose_apply]
    change (Module.evalEquiv R A ((Module.evalEquiv R A).symm φ)) (b ∘ₗ α) = φ (b ∘ₗ α)
    rw [LinearEquiv.apply_symm_apply]
  have hiff : IsTransposedHomPoissonRep (dualComulMul Δ) (dualComulMul δ)
      (Module.Dual.transpose α) (coadjDualMulAction Δ) (coadjDualLieAction δ) α ↔
      IsTransposedHomPoissonRep (dualComulMul Δ) (dualComulMul δ) (Module.Dual.transpose α)
        (-dualNegTrans (leftAction (dualComulMul Δ))) (dualNegTrans (leftAction (dualComulMul δ)))
        (Module.Dual.transpose (Module.Dual.transpose α)) := by
    refine ⟨fun hrep ↦ ?_, fun hrep ↦ ?_⟩
    · rw [← hs, ← hρ, ← hβ]; exact isTransposedHomPoissonRep_conj e hrep
    · have hback := isTransposedHomPoissonRep_conj e.symm hrep
      have hs' : e.symm.conj.toLinearMap ∘ₗ (-dualNegTrans (leftAction (dualComulMul Δ))) =
          coadjDualMulAction Δ := by ext a x; apply e.injective; ext b; simp [e]
      have hρ' : e.symm.conj.toLinearMap ∘ₗ dualNegTrans (leftAction (dualComulMul δ)) =
          coadjDualLieAction δ := by ext a x; apply e.injective; ext b; simp [e]
      have hβ' : e.symm.conj (Module.Dual.transpose (Module.Dual.transpose α)) = α := by
        ext x; apply e.injective; ext b
        simp [e, Module.Dual.eval_apply, Module.Dual.transpose_apply]
      rwa [hs', hρ', hβ'] at hback
  exact hiff.trans (isTransposedHomPoissonRep_coadj_iff hD hinj hαμ hαbr (hα2 Δ hα2Δ) (hα2 δ hα2δ))

/-- Untwisted (`α = LinearMap.id`) specialization of
`LinearMap.isTransposedHomPoissonRep_coadjDual_iff`. -/
theorem isTransposedHomPoissonRep_coadjDual_id_iff [Invertible (2 : R)]
    [Module.Free R A] [Module.Finite R A] {Δ δ : A →ₗ[R] A ⊗[R] A}
    (hC : IsTransposedHomPoissonCoalgebra Δ δ LinearMap.id) :
    IsTransposedHomPoissonRep (dualComulMul Δ) (dualComulMul δ)
        (Module.Dual.transpose (LinearMap.id : Module.End R A))
        (coadjDualMulAction Δ) (coadjDualLieAction δ) LinearMap.id ↔
      (∀ a b c : Module.Dual R A, (3 : ℕ) • dualComulMul Δ c (dualComulMul δ a b) = 0) ∧
        (∀ a b c : Module.Dual R A, (3 : ℕ) • dualComulMul δ (dualComulMul Δ a b) c = 0) := by
  have hid : Module.Dual.transpose (LinearMap.id : Module.End R A) = LinearMap.id := by
    ext a x; rfl
  simpa [hid] using isTransposedHomPoissonRep_coadjDual_iff hC (by ext; simp) (by ext; simp)
    (by ext; simp) (by ext; simp)

end TorsionAndDualRep

section MainDuality
variable [Module.Free R A] [Module.Finite R A]

omit [Module.Free R A] [Module.Finite R A] in
private lemma dualDistrib_tmul_swap_of_cocomm {Δ : A →ₗ[R] A ⊗[R] A}
    (hcocomm : IsHomCocommutative Δ) (u v : Module.Dual R A) (x : A) :
    TensorProduct.dualDistrib R A A (u ⊗ₜ[R] v) (Δ x) =
      TensorProduct.dualDistrib R A A (v ⊗ₜ[R] u) (Δ x) := by
  have hcx := LinearMap.congr_fun hcocomm x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hcx
  rw [← dualDistrib_comm_right v u (Δ x), hcx]

private lemma mp_assoc_1_iff (μ : A →ₗ[R] A →ₗ[R] A) (Δ : A →ₗ[R] A ⊗[R] A)
    (α : Module.End R A) (hμ : IsSymmMul μ) (hcocomm : IsHomCocommutative Δ)
    (sA : A →ₗ[R] Module.End R (Module.Dual R A)) (hsA : ∀ x a y, sA x a y = a (μ x y)) :
    (∀ (x : A) (a b : Module.Dual R A),
        sA (α x) (dualComulMul Δ a b) =
          dualComulMul Δ (Module.Dual.transpose α a) (sA x b) +
            sA (coadjDualMulAction Δ b x) (Module.Dual.transpose α a)) ↔
      ∀ x y : A, Δ (μ (α x) y) =
        TensorProduct.map α (μ x) (Δ y) + TensorProduct.map (α ∘ₗ μ y) LinearMap.id (Δ x) := by
  have hsab (x : A) (b : Module.Dual R A) : sA x b = b ∘ₗ μ x := by ext; simp [hsA]
  refine ⟨fun hm x y ↦ eq_of_dualDistrib_tmul_eq fun a b ↦ ?_, fun hb x a b ↦ ?_⟩
  · have h := LinearMap.congr_fun (hm x a b) y
    simp only [hsA, LinearMap.add_apply, dualComulMul_apply, Module.Dual.transpose_apply] at h
    rw [hsab, hμ.comm (coadjDualMulAction Δ b x) y] at h
    have h2 : (a ∘ₗ α) (μ y (coadjDualMulAction Δ b x)) =
        TensorProduct.dualDistrib R A A ((a ∘ₗ α ∘ₗ μ y) ⊗ₜ[R] b) (Δ x) := by
      change (a ∘ₗ α ∘ₗ μ y) (coadjDualMulAction Δ b x) = _
      rw [apply_coadjDualMulAction, dualComulMul_apply,
        dualDistrib_tmul_swap_of_cocomm hcocomm]
    rw [h2] at h
    have hid : b ∘ₗ LinearMap.id = b := by ext; simp
    rw [map_add, dualDistrib_map_right, dualDistrib_map_right, hid]; exact h
  · ext y
    have h := congrArg (TensorProduct.dualDistrib R A A (a ⊗ₜ[R] b)) (hb x y)
    have hid : b ∘ₗ LinearMap.id = b := by ext; simp
    simp only [map_add, dualDistrib_map_right, hid] at h
    simp only [hsA, LinearMap.add_apply, dualComulMul_apply, Module.Dual.transpose_apply]
    rw [hsab, hμ.comm (coadjDualMulAction Δ b x) y]
    have h2 : (a ∘ₗ α) (μ y (coadjDualMulAction Δ b x)) =
        TensorProduct.dualDistrib R A A ((a ∘ₗ α ∘ₗ μ y) ⊗ₜ[R] b) (Δ x) := by
      change (a ∘ₗ α ∘ₗ μ y) (coadjDualMulAction Δ b x) = _
      rw [apply_coadjDualMulAction, dualComulMul_apply,
        dualDistrib_tmul_swap_of_cocomm hcocomm]
    rw [h2]; exact h

private lemma mp_assoc_2_iff (μ : A →ₗ[R] A →ₗ[R] A) (Δ : A →ₗ[R] A ⊗[R] A)
    (α : Module.End R A) (hμ : IsSymmMul μ) (hcocomm : IsHomCocommutative Δ)
    (sA : A →ₗ[R] Module.End R (Module.Dual R A)) (hsA : ∀ x a y, sA x a y = a (μ x y)) :
    (∀ (x : A) (a b : Module.Dual R A),
        dualComulMul Δ (sA x a) (Module.Dual.transpose α b) +
            sA (coadjDualMulAction Δ a x) (Module.Dual.transpose α b) =
          dualComulMul Δ (Module.Dual.transpose α a) (sA x b) +
            sA (coadjDualMulAction Δ b x) (Module.Dual.transpose α a)) ↔
      ∀ x y : A, ((LinearMap.id : Module.End R (A ⊗[R] A)) - (TensorProduct.comm R A A).toLinearMap)
        (TensorProduct.map (μ x) α (Δ y) +
          TensorProduct.map LinearMap.id (α ∘ₗ μ y) (Δ x)) = 0 := by
  have hsau (x : A) (u : Module.Dual R A) : sA x u = u ∘ₗ μ x := by ext; simp [hsA]
  have hterm (u v : Module.Dual R A) (x y : A) :
      (v ∘ₗ α) (μ (coadjDualMulAction Δ u x) y) =
        TensorProduct.dualDistrib R A A (u ⊗ₜ[R] (v ∘ₗ α ∘ₗ μ y)) (Δ x) := by
    rw [hμ.comm _ y]
    change (v ∘ₗ α ∘ₗ μ y) (coadjDualMulAction Δ u x) = _
    rw [apply_coadjDualMulAction, dualComulMul_apply]
  refine ⟨fun hm x y ↦ eq_of_dualDistrib_tmul_eq fun a b ↦ ?_, fun hb x a b ↦ ?_⟩
  · have h := LinearMap.congr_fun (hm x a b) y
    simp only [LinearMap.add_apply, dualComulMul_apply, hsA, Module.Dual.transpose_apply] at h
    rw [hsau, hsau, hterm a b x y, hterm b a x y] at h
    have hid_l : a ∘ₗ LinearMap.id = a := by ext; simp
    have hid_r : b ∘ₗ LinearMap.id = b := by ext; simp
    simp only [map_zero, LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_toLinearMap,
        map_sub,
      map_add, dualDistrib_comm_right, dualDistrib_map_right, hid_l, hid_r]
    rw [dualDistrib_tmul_swap_of_cocomm hcocomm (b ∘ₗ μ x) (a ∘ₗ α) y, ← sub_eq_zero.mpr h]; abel
  · ext y
    have h := congrArg (TensorProduct.dualDistrib R A A (a ⊗ₜ[R] b)) (hb x y)
    have hid_l : a ∘ₗ LinearMap.id = a := by ext; simp
    have hid_r : b ∘ₗ LinearMap.id = b := by ext; simp
    simp only [map_zero, LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_toLinearMap,
        map_sub,
      map_add, dualDistrib_comm_right, dualDistrib_map_right, hid_l, hid_r] at h
    simp only [LinearMap.add_apply, dualComulMul_apply, hsA, Module.Dual.transpose_apply]
    rw [hsau, hsau, hterm a b x y, hterm b a x y,
      dualDistrib_tmul_swap_of_cocomm hcocomm (a ∘ₗ α) (b ∘ₗ μ x) y]
    exact eq_of_sub_eq_zero (by rw [← h]; abel)

private lemma mp_assoc_3_iff (μ : A →ₗ[R] A →ₗ[R] A) (Δ : A →ₗ[R] A ⊗[R] A)
    (α : Module.End R A) (sA : A →ₗ[R] Module.End R (Module.Dual R A))
    (hsA : ∀ x a y, sA x a y = a (μ x y)) :
    (∀ (x y : A) (a : Module.Dual R A),
        coadjDualMulAction Δ (Module.Dual.transpose α a) (μ x y) =
          μ (α x) (coadjDualMulAction Δ a y) + coadjDualMulAction Δ (sA y a) (α x)) ↔
      ∀ x y : A, TensorProduct.map α LinearMap.id (Δ (μ x y)) =
        TensorProduct.map LinearMap.id (μ (α x)) (Δ y) +
          TensorProduct.map (μ y) LinearMap.id (Δ (α x)) := by
  have hsay (y : A) (a : Module.Dual R A) : sA y a = a ∘ₗ μ y := by ext; simp [hsA]
  refine ⟨fun hm x y ↦ eq_of_dualDistrib_tmul_eq fun a b ↦ ?_, fun hb x y a ↦ ?_⟩
  · have h := congrArg b (hm x y a)
    simp only [map_add, apply_coadjDualMulAction, dualComulMul_apply,
      Module.Dual.transpose_apply] at h
    rw [hsay] at h
    have h1 : b (μ (α x) (coadjDualMulAction Δ a y)) =
        TensorProduct.dualDistrib R A A (a ⊗ₜ[R] (b ∘ₗ μ (α x))) (Δ y) := by
      change (b ∘ₗ μ (α x)) (coadjDualMulAction Δ a y) = _
      rw [apply_coadjDualMulAction, dualComulMul_apply]
    rw [h1] at h
    have hid_l : a ∘ₗ LinearMap.id = a := by ext; simp
    have hid_r : b ∘ₗ LinearMap.id = b := by ext; simp
    simp only [map_add, dualDistrib_map_right, hid_l, hid_r]; exact h
  · apply (Module.evalEquiv R A).injective; apply LinearMap.ext; intro b
    have h := congrArg (TensorProduct.dualDistrib R A A (a ⊗ₜ[R] b)) (hb x y)
    have hid_l : a ∘ₗ LinearMap.id = a := by ext; simp
    have hid_r : b ∘ₗ LinearMap.id = b := by ext; simp
    simp only [map_add, dualDistrib_map_right, hid_l, hid_r] at h
    rw [Module.evalEquiv_apply, Module.evalEquiv_apply, Module.Dual.eval_apply,
      Module.Dual.eval_apply]
    simp only [map_add, apply_coadjDualMulAction, dualComulMul_apply, Module.Dual.transpose_apply,
      hsay]
    have h1 : b (μ (α x) (coadjDualMulAction Δ a y)) =
        TensorProduct.dualDistrib R A A (a ⊗ₜ[R] (b ∘ₗ μ (α x))) (Δ y) := by
      change (b ∘ₗ μ (α x)) (coadjDualMulAction Δ a y) = _
      rw [apply_coadjDualMulAction, dualComulMul_apply]
    rw [h1]; exact h

private lemma mp_assoc_4_iff (μ : A →ₗ[R] A →ₗ[R] A) (Δ : A →ₗ[R] A ⊗[R] A)
    (α : Module.End R A) (hμ : IsSymmMul μ) (sA : A →ₗ[R] Module.End R (Module.Dual R A))
    (hsA : ∀ x a y, sA x a y = a (μ x y)) :
    (∀ (x y : A) (a : Module.Dual R A),
        μ (coadjDualMulAction Δ a x) (α y) + coadjDualMulAction Δ (sA x a) (α y) =
          μ (α x) (coadjDualMulAction Δ a y) + coadjDualMulAction Δ (sA y a) (α x)) ↔
      ∀ x y : A, TensorProduct.map LinearMap.id (μ (α y)) (Δ x) +
          TensorProduct.map (μ x) LinearMap.id (Δ (α y)) =
        TensorProduct.map LinearMap.id (μ (α x)) (Δ y) +
          TensorProduct.map (μ y) LinearMap.id (Δ (α x)) := by
  have hsau (u : A) (a : Module.Dual R A) : sA u a = a ∘ₗ μ u := by ext; simp [hsA]
  have h1 (u v : A) (a b : Module.Dual R A) :
      b (μ (coadjDualMulAction Δ a u) (α v)) =
        TensorProduct.dualDistrib R A A (a ⊗ₜ[R] (b ∘ₗ μ (α v))) (Δ u) := by
    rw [hμ.comm _ (α v)]
    change (b ∘ₗ μ (α v)) (coadjDualMulAction Δ a u) = _
    rw [apply_coadjDualMulAction, dualComulMul_apply]
  have h2 (u v : A) (a b : Module.Dual R A) :
      b (μ (α u) (coadjDualMulAction Δ a v)) =
        TensorProduct.dualDistrib R A A (a ⊗ₜ[R] (b ∘ₗ μ (α u))) (Δ v) := by
    change (b ∘ₗ μ (α u)) (coadjDualMulAction Δ a v) = _
    rw [apply_coadjDualMulAction, dualComulMul_apply]
  refine ⟨fun hm x y ↦ eq_of_dualDistrib_tmul_eq fun a b ↦ ?_, fun hb x y a ↦ ?_⟩
  · have h := congrArg b (hm x y a)
    simp only [map_add, apply_coadjDualMulAction, dualComulMul_apply, hsau] at h
    rw [h1 x y a b, h2 x y a b] at h
    have hid_l : a ∘ₗ LinearMap.id = a := by ext; simp
    have hid_r : b ∘ₗ LinearMap.id = b := by ext; simp
    simp only [map_add, dualDistrib_map_right, hid_l, hid_r]; exact h
  · apply (Module.evalEquiv R A).injective; apply LinearMap.ext; intro b
    have h := congrArg (TensorProduct.dualDistrib R A A (a ⊗ₜ[R] b)) (hb x y)
    have hid_l : a ∘ₗ LinearMap.id = a := by ext; simp
    have hid_r : b ∘ₗ LinearMap.id = b := by ext; simp
    simp only [map_add, dualDistrib_map_right, hid_l, hid_r] at h
    rw [Module.evalEquiv_apply, Module.evalEquiv_apply, Module.Dual.eval_apply,
      Module.Dual.eval_apply]
    simp only [map_add, apply_coadjDualMulAction, dualComulMul_apply, hsau]
    rw [h1 x y a b, h2 x y a b]; exact h

private lemma mp_lie_1_iff (br : A →ₗ[R] A →ₗ[R] A) (δ : A →ₗ[R] A ⊗[R] A)
    (α : Module.End R A) (hbr : IsSkewMul br) :
    (∀ (x y : A) (a : Module.Dual R A),
        coadjDualLieAction δ (Module.Dual.transpose α a) (br x y) =
          br (coadjDualLieAction δ a x) (α y) + br (α x) (coadjDualLieAction δ a y) +
            coadjDualLieAction δ (dualNegTrans (leftAction br) y a) (α x) -
            coadjDualLieAction δ (dualNegTrans (leftAction br) x a) (α y)) ↔
      ∀ x y : A, TensorProduct.map α LinearMap.id (δ (br x y)) =
        TensorProduct.map (br x) LinearMap.id (δ (α y)) +
          TensorProduct.map LinearMap.id (br (α x)) (δ y) -
          TensorProduct.map (br y) LinearMap.id (δ (α x)) -
          TensorProduct.map LinearMap.id (br (α y)) (δ x) := by
  have h1 (a b : Module.Dual R A) (x y : A) :
      b (br (coadjDualLieAction δ a x) (α y)) =
        TensorProduct.dualDistrib R A A (a ⊗ₜ[R] (b ∘ₗ br (α y))) (δ x) := by
    rw [hbr.skew _ (α y), map_neg]
    change -(b ∘ₗ br (α y)) (coadjDualLieAction δ a x) = _
    rw [apply_coadjDualLieAction, dualComulMul_apply, neg_neg]
  have h2 (a b : Module.Dual R A) (x y : A) :
      b (br (α x) (coadjDualLieAction δ a y)) =
        -TensorProduct.dualDistrib R A A (a ⊗ₜ[R] (b ∘ₗ br (α x))) (δ y) := by
    change (b ∘ₗ br (α x)) (coadjDualLieAction δ a y) = _
    rw [apply_coadjDualLieAction, dualComulMul_apply]
  refine ⟨fun hm x y ↦ eq_of_dualDistrib_tmul_eq fun a b ↦ ?_, fun hb x y a ↦ ?_⟩
  · have h := congrArg b (hm x y a)
    simp only [map_sub, map_add, apply_coadjDualLieAction, dualComulMul_apply,
      Module.Dual.transpose_apply] at h
    have hL : dualNegTrans (leftAction br) y a = -(a ∘ₗ br y) := by ext; simp
    have hR : dualNegTrans (leftAction br) x a = -(a ∘ₗ br x) := by ext; simp
    rw [h1 a b x y, h2 a b x y, hL, hR] at h
    simp only [TensorProduct.neg_tmul, map_neg, LinearMap.neg_apply, neg_neg] at h
    have hid_l : a ∘ₗ LinearMap.id = a := by ext; simp
    have hid_r : b ∘ₗ LinearMap.id = b := by ext; simp
    simp only [map_sub, map_add, dualDistrib_map_right, hid_l, hid_r]
    exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr h.symm]; abel)
  · apply (Module.evalEquiv R A).injective; apply LinearMap.ext; intro b
    have h := congrArg (TensorProduct.dualDistrib R A A (a ⊗ₜ[R] b)) (hb x y)
    have hid_l : a ∘ₗ LinearMap.id = a := by ext; simp
    have hid_r : b ∘ₗ LinearMap.id = b := by ext; simp
    simp only [map_sub, map_add, dualDistrib_map_right, hid_l, hid_r] at h
    rw [Module.evalEquiv_apply, Module.evalEquiv_apply, Module.Dual.eval_apply,
      Module.Dual.eval_apply]
    simp only [map_sub, map_add]
    have hL : dualNegTrans (leftAction br) y a = -(a ∘ₗ br y) := by ext; simp
    have hR : dualNegTrans (leftAction br) x a = -(a ∘ₗ br x) := by ext; simp
    rw [h1 a b x y, h2 a b x y, hL, hR]
    simp only [apply_coadjDualLieAction, dualComulMul_apply, Module.Dual.transpose_apply,
      map_neg, LinearMap.neg_apply, neg_neg]
    exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr h.symm]; abel)

private lemma mp_lie_2_iff (br : A →ₗ[R] A →ₗ[R] A) (δ : A →ₗ[R] A ⊗[R] A)
    (α : Module.End R A) (hbr : IsSkewMul br)
    (hδ : (TensorProduct.comm R A A).toLinearMap ∘ₗ δ = -δ) :
    (∀ (x : A) (a b : Module.Dual R A),
        dualNegTrans (leftAction br) (α x) (dualComulMul δ a b) =
          dualComulMul δ (dualNegTrans (leftAction br) x a) (Module.Dual.transpose α b) +
            dualComulMul δ (Module.Dual.transpose α a) (dualNegTrans (leftAction br) x b) +
            dualNegTrans (leftAction br) (coadjDualLieAction δ b x)
              (Module.Dual.transpose α a) -
            dualNegTrans (leftAction br) (coadjDualLieAction δ a x)
              (Module.Dual.transpose α b)) ↔
      ∀ x y : A, δ (br (α x) y) =
        (TensorProduct.map (br x) α + TensorProduct.map α (br x)) (δ y) -
          (TensorProduct.map (α ∘ₗ br y) (LinearMap.id (R := R) (M := A)) +
            TensorProduct.map (LinearMap.id (R := R) (M := A)) (α ∘ₗ br y)) (δ x) := by
  have hterm (u v : Module.Dual R A) (x y : A) :
      dualNegTrans (leftAction br) (coadjDualLieAction δ v x) (Module.Dual.transpose α u) y =
        -TensorProduct.dualDistrib R A A (v ⊗ₜ[R] (u ∘ₗ α ∘ₗ br y)) (δ x) := by
    simp only [dualNegTrans_apply_apply, leftAction_apply, Module.Dual.transpose_apply]
    rw [hbr.skew _ y, map_neg, neg_neg]
    change (u ∘ₗ α ∘ₗ br y) (coadjDualLieAction δ v x) = _
    rw [apply_coadjDualLieAction, dualComulMul_apply]
  have hflip (u v : Module.Dual R A) (x : A) :
      TensorProduct.dualDistrib R A A (v ⊗ₜ[R] u) (δ x) =
        -TensorProduct.dualDistrib R A A (u ⊗ₜ[R] v) (δ x) := by
    have hx := LinearMap.congr_fun hδ x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.neg_apply] at hx
    rw [← dualDistrib_comm_right u v (δ x), hx, map_neg]
  refine ⟨fun hm x y ↦ eq_of_dualDistrib_tmul_eq fun a b ↦ ?_, fun hb x a b ↦ ?_⟩
  · have h := LinearMap.congr_fun (hm x a b) y
    simp only [LinearMap.sub_apply, LinearMap.add_apply, dualNegTrans_apply_apply,
      leftAction_apply, dualComulMul_apply, Module.Dual.transpose_apply] at h
    have ht1 : dualNegTrans (leftAction br) x a = -(a ∘ₗ br x) := by ext; simp
    have ht2 : dualNegTrans (leftAction br) x b = -(b ∘ₗ br x) := by ext; simp
    have ht3 := hterm a b x y
    have ht4 := hterm b a x y
    simp only [dualNegTrans_apply_apply, leftAction_apply, Module.Dual.transpose_apply] at ht3 ht4
    rw [ht3, ht4, hflip (a ∘ₗ α ∘ₗ br y) b x, neg_neg, ht1, ht2] at h
    simp only [TensorProduct.neg_tmul, TensorProduct.tmul_neg, map_neg, LinearMap.neg_apply] at h
    have hid_l : a ∘ₗ LinearMap.id = a := by ext; simp
    have hid_r : b ∘ₗ LinearMap.id = b := by ext; simp
    simp only [map_sub, map_add, LinearMap.add_apply, dualDistrib_map_right, hid_l, hid_r]
    exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr h.symm]; abel)
  · ext y
    have h := congrArg (TensorProduct.dualDistrib R A A (a ⊗ₜ[R] b)) (hb x y)
    have hid_l : a ∘ₗ LinearMap.id = a := by ext; simp
    have hid_r : b ∘ₗ LinearMap.id = b := by ext; simp
    simp only [map_sub, map_add, LinearMap.add_apply, dualDistrib_map_right, hid_l, hid_r] at h
    simp only [LinearMap.sub_apply, LinearMap.add_apply, dualNegTrans_apply_apply,
      leftAction_apply, dualComulMul_apply, Module.Dual.transpose_apply]
    have ht1 : dualNegTrans (leftAction br) x a = -(a ∘ₗ br x) := by ext; simp
    have ht2 : dualNegTrans (leftAction br) x b = -(b ∘ₗ br x) := by ext; simp
    have ht3 := hterm a b x y
    have ht4 := hterm b a x y
    simp only [dualNegTrans_apply_apply, leftAction_apply, Module.Dual.transpose_apply] at ht3 ht4
    rw [ht3, ht4, hflip (a ∘ₗ α ∘ₗ br y) b x, neg_neg, ht1, ht2]
    simp only [TensorProduct.neg_tmul, TensorProduct.tmul_neg, map_neg, LinearMap.neg_apply]
    exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr h.symm]; abel)

private lemma mp_thp_1_iff (μ br : A →ₗ[R] A →ₗ[R] A) (Δ δ : A →ₗ[R] A ⊗[R] A)
    (α : Module.End R A) (hbr : IsSkewMul br) (hcocomm : IsHomCocommutative Δ)
    (sA : A →ₗ[R] Module.End R (Module.Dual R A)) (hsA : ∀ x a y, sA x a y = a (μ x y)) :
    (∀ (x : A) (a b : Module.Dual R A),
        (2 : ℕ) • sA (α x) (dualComulMul δ a b) =
          dualNegTrans (leftAction br) (coadjDualMulAction Δ a x) (Module.Dual.transpose α b) +
            dualComulMul δ (sA x a) (Module.Dual.transpose α b) -
            dualNegTrans (leftAction br) (coadjDualMulAction Δ b x) (Module.Dual.transpose α a) +
            dualComulMul δ (Module.Dual.transpose α a) (sA x b)) ↔
      ∀ x y : A, (2 : ℕ) • δ (μ (α x) y) =
        (TensorProduct.map (μ x) α + TensorProduct.map α (μ x)) (δ y) +
          (TensorProduct.map (LinearMap.id (R := R) (M := A)) (α ∘ₗ br y) -
            TensorProduct.map (α ∘ₗ br y) (LinearMap.id (R := R) (M := A))) (Δ x) := by
  have hsax (x : A) (u : Module.Dual R A) : sA x u = u ∘ₗ μ x := by ext; simp [hsA]
  have hL (u v : Module.Dual R A) (x y : A) :
      dualNegTrans (leftAction br) (coadjDualMulAction Δ u x) (Module.Dual.transpose α v) y =
        TensorProduct.dualDistrib R A A (u ⊗ₜ[R] (v ∘ₗ α ∘ₗ br y)) (Δ x) := by
    simp only [dualNegTrans_apply_apply, leftAction_apply, Module.Dual.transpose_apply]
    rw [hbr.skew _ y, map_neg, neg_neg]
    change (v ∘ₗ α ∘ₗ br y) (coadjDualMulAction Δ u x) = _
    rw [apply_coadjDualMulAction, dualComulMul_apply]
  refine ⟨fun hm x y ↦ eq_of_dualDistrib_tmul_eq fun a b ↦ ?_, fun hb x a b ↦ ?_⟩
  · have h := LinearMap.congr_fun (hm x a b) y
    have htra : Module.Dual.transpose α a = a ∘ₗ α := rfl
    have htrb : Module.Dual.transpose α b = b ∘ₗ α := rfl
    simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, hsA] at h
    rw [hL a b x y, hL b a x y, dualDistrib_tmul_swap_of_cocomm hcocomm b (a ∘ₗ α ∘ₗ br y) x,
      dualComulMul_apply, dualComulMul_apply, dualComulMul_apply, hsax, hsax, htra, htrb] at h
    have hid_l : a ∘ₗ LinearMap.id = a := by ext; simp
    have hid_r : b ∘ₗ LinearMap.id = b := by ext; simp
    simp only [map_nsmul, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
      dualDistrib_map_right, hid_l, hid_r]
    exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr h]; abel)
  · ext y
    have h := congrArg (TensorProduct.dualDistrib R A A (a ⊗ₜ[R] b)) (hb x y)
    have hid_l : a ∘ₗ LinearMap.id = a := by ext; simp
    have hid_r : b ∘ₗ LinearMap.id = b := by ext; simp
    simp only [map_nsmul, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
      dualDistrib_map_right, hid_l, hid_r] at h
    have htra : Module.Dual.transpose α a = a ∘ₗ α := rfl
    have htrb : Module.Dual.transpose α b = b ∘ₗ α := rfl
    simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, hsA]
    rw [hL a b x y, hL b a x y, dualDistrib_tmul_swap_of_cocomm hcocomm b (a ∘ₗ α ∘ₗ br y) x,
      dualComulMul_apply, dualComulMul_apply, dualComulMul_apply, hsax, hsax, htra, htrb]
    exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr h]; abel)

private lemma mp_thp_2_iff (μ br : A →ₗ[R] A →ₗ[R] A) (Δ δ : A →ₗ[R] A ⊗[R] A)
    (α : Module.End R A) (hμ : IsSymmMul μ) (hbr : IsSkewMul br)
    (hδ : (TensorProduct.comm R A A).toLinearMap ∘ₗ δ = -δ)
    (sA : A →ₗ[R] Module.End R (Module.Dual R A)) (hsA : ∀ x a y, sA x a y = a (μ x y)) :
    (∀ (x : A) (a b : Module.Dual R A),
        (2 : ℕ) • dualComulMul Δ (Module.Dual.transpose α a) (dualNegTrans (leftAction br) x b) -
            (2 : ℕ) • sA (coadjDualLieAction δ b x) (Module.Dual.transpose α a) =
          dualComulMul δ (sA x a) (Module.Dual.transpose α b) +
            dualNegTrans (leftAction br) (coadjDualMulAction Δ a x) (Module.Dual.transpose α b) +
            dualNegTrans (leftAction br) (α x) (dualComulMul Δ a b)) ↔
      ∀ x y : A, Δ (br (α x) y) =
        TensorProduct.map (μ x) α (δ y) +
          (2 : ℕ) • TensorProduct.map (α ∘ₗ μ y) LinearMap.id (δ x) +
          TensorProduct.map LinearMap.id (α ∘ₗ br y) (Δ x) +
          (2 : ℕ) • TensorProduct.map α (br x) (Δ y) := by
  have hsax (x : A) (u : Module.Dual R A) : sA x u = u ∘ₗ μ x := by ext; simp [hsA]
  have hflip (u v : Module.Dual R A) (x : A) :
      TensorProduct.dualDistrib R A A (v ⊗ₜ[R] u) (δ x) =
        -TensorProduct.dualDistrib R A A (u ⊗ₜ[R] v) (δ x) := by
    have hx := LinearMap.congr_fun hδ x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.neg_apply] at hx
    rw [← dualDistrib_comm_right u v (δ x), hx, map_neg]
  have hsB_br (a b : Module.Dual R A) (x y : A) :
      dualNegTrans (leftAction br) (coadjDualMulAction Δ a x) (Module.Dual.transpose α b) y =
        TensorProduct.dualDistrib R A A (a ⊗ₜ[R] (b ∘ₗ α ∘ₗ br y)) (Δ x) := by
    simp only [dualNegTrans_apply_apply, leftAction_apply, Module.Dual.transpose_apply]
    rw [hbr.skew _ y, map_neg, neg_neg]
    change (b ∘ₗ α ∘ₗ br y) (coadjDualMulAction Δ a x) = _
    rw [apply_coadjDualMulAction, dualComulMul_apply]
  have hsA_ρB (a b : Module.Dual R A) (x y : A) :
      sA (coadjDualLieAction δ b x) (Module.Dual.transpose α a) y =
        TensorProduct.dualDistrib R A A ((a ∘ₗ α ∘ₗ μ y) ⊗ₜ[R] b) (δ x) := by
    rw [hsA, Module.Dual.transpose_apply, hμ.comm _ y]
    change (a ∘ₗ α ∘ₗ μ y) (coadjDualLieAction δ b x) = _
    rw [apply_coadjDualLieAction, dualComulMul_apply, hflip, neg_neg]
  refine ⟨fun hm x y ↦ eq_of_dualDistrib_tmul_eq fun a b ↦ ?_, fun hb x a b ↦ ?_⟩
  · have h := LinearMap.congr_fun (hm x a b) y
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at h
    rw [hsA_ρB a b x y, hsB_br a b x y] at h
    have ht1 : dualNegTrans (leftAction br) x b = -(b ∘ₗ br x) := by ext; simp
    have ht2 : dualNegTrans (leftAction br) (α x) (dualComulMul Δ a b) y =
        -TensorProduct.dualDistrib R A A (a ⊗ₜ[R] b) (Δ (br (α x) y)) := by
      simp [dualComulMul_apply]
    have ht3 : dualComulMul Δ (Module.Dual.transpose α a) (-(b ∘ₗ br x)) y =
        -TensorProduct.dualDistrib R A A ((a ∘ₗ α) ⊗ₜ[R] (b ∘ₗ br x)) (Δ y) := by
      simp only [map_neg]; rfl
    have htr : Module.Dual.transpose α b = b ∘ₗ α := rfl
    rw [ht1, ht2, ht3, hsax, htr, smul_neg] at h
    have hid_l : a ∘ₗ LinearMap.id = a := by ext; simp
    have hid_r : b ∘ₗ LinearMap.id = b := by ext; simp
    simp only [dualComulMul_apply, map_add, map_nsmul, dualDistrib_map_right, hid_l, hid_r] at h ⊢
    exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr h]; abel)
  · ext y
    have h := congrArg (TensorProduct.dualDistrib R A A (a ⊗ₜ[R] b)) (hb x y)
    have hid_l : a ∘ₗ LinearMap.id = a := by ext; simp
    have hid_r : b ∘ₗ LinearMap.id = b := by ext; simp
    simp only [map_add, map_nsmul, dualDistrib_map_right, hid_l, hid_r] at h
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply]
    rw [hsA_ρB a b x y, hsB_br a b x y]
    have ht1 : dualNegTrans (leftAction br) x b = -(b ∘ₗ br x) := by ext; simp
    have ht2 : dualNegTrans (leftAction br) (α x) (dualComulMul Δ a b) y =
        -TensorProduct.dualDistrib R A A (a ⊗ₜ[R] b) (Δ (br (α x) y)) := by
      simp [dualComulMul_apply]
    have ht3 : dualComulMul Δ (Module.Dual.transpose α a) (-(b ∘ₗ br x)) y =
        -TensorProduct.dualDistrib R A A ((a ∘ₗ α) ⊗ₜ[R] (b ∘ₗ br x)) (Δ y) := by
      simp only [map_neg]; rfl
    have htr : Module.Dual.transpose α b = b ∘ₗ α := rfl
    rw [ht1, ht2, ht3, hsax, htr, smul_neg]
    simp only [dualComulMul_apply] at h ⊢
    exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr h]; abel)

private lemma mp_thp_3_iff (μ br : A →ₗ[R] A →ₗ[R] A) (Δ δ : A →ₗ[R] A ⊗[R] A)
    (α : Module.End R A) (hbr : IsSkewMul br)
    (sA : A →ₗ[R] Module.End R (Module.Dual R A)) (hsA : ∀ x a y, sA x a y = a (μ x y)) :
    (∀ (x y : A) (a : Module.Dual R A),
        (2 : ℕ) • coadjDualMulAction Δ (Module.Dual.transpose α a) (br x y) =
          coadjDualLieAction δ (sA x a) (α y) + br (coadjDualMulAction Δ a x) (α y) -
            coadjDualLieAction δ (sA y a) (α x) + br (α x) (coadjDualMulAction Δ a y)) ↔
      ∀ x y : A, (2 : ℕ) • TensorProduct.map α LinearMap.id (Δ (br x y)) =
        TensorProduct.map (μ y) LinearMap.id (δ (α x)) -
          TensorProduct.map (μ x) LinearMap.id (δ (α y)) +
          TensorProduct.map LinearMap.id (br (α x)) (Δ y) -
          TensorProduct.map LinearMap.id (br (α y)) (Δ x) := by
  have hsau (u : A) (a : Module.Dual R A) : sA u a = a ∘ₗ μ u := by ext; simp [hsA]
  have hskew (a b : Module.Dual R A) (x y : A) :
      b (br (coadjDualMulAction Δ a x) (α y)) =
        -TensorProduct.dualDistrib R A A (a ⊗ₜ[R] (b ∘ₗ br (α y))) (Δ x) := by
    rw [hbr.skew _ (α y), map_neg]
    change -(b ∘ₗ br (α y)) (coadjDualMulAction Δ a x) = _
    rw [apply_coadjDualMulAction, dualComulMul_apply]
  have hright (a b : Module.Dual R A) (x y : A) :
      b (br (α x) (coadjDualMulAction Δ a y)) =
        TensorProduct.dualDistrib R A A (a ⊗ₜ[R] (b ∘ₗ br (α x))) (Δ y) := by
    change (b ∘ₗ br (α x)) (coadjDualMulAction Δ a y) = _
    rw [apply_coadjDualMulAction, dualComulMul_apply]
  refine ⟨fun hm x y ↦ eq_of_dualDistrib_tmul_eq fun a b ↦ ?_, fun hb x y a ↦ ?_⟩
  · have h := congrArg b (hm x y a)
    simp only [map_nsmul, map_add, map_sub, apply_coadjDualMulAction, apply_coadjDualLieAction,
      dualComulMul_apply, hsau, Module.Dual.transpose_apply] at h
    rw [hskew a b x y, hright a b x y] at h
    have hid_l : a ∘ₗ LinearMap.id = a := by ext; simp
    have hid_r : b ∘ₗ LinearMap.id = b := by ext; simp
    simp only [map_nsmul, map_sub, map_add, dualDistrib_map_right, hid_l, hid_r]
    exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr h]; abel)
  · apply (Module.evalEquiv R A).injective; apply LinearMap.ext; intro b
    have h := congrArg (TensorProduct.dualDistrib R A A (a ⊗ₜ[R] b)) (hb x y)
    have hid_l : a ∘ₗ LinearMap.id = a := by ext; simp
    have hid_r : b ∘ₗ LinearMap.id = b := by ext; simp
    simp only [map_nsmul, map_sub, map_add, dualDistrib_map_right, hid_l, hid_r] at h
    rw [Module.evalEquiv_apply, Module.evalEquiv_apply, Module.Dual.eval_apply,
      Module.Dual.eval_apply]
    simp only [map_nsmul, map_add, map_sub]
    rw [hskew a b x y, hright a b x y]
    simp only [apply_coadjDualMulAction, apply_coadjDualLieAction, dualComulMul_apply, hsau,
      Module.Dual.transpose_apply]
    exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr h]; abel)

private lemma mp_thp_4_iff (μ br : A →ₗ[R] A →ₗ[R] A) (Δ δ : A →ₗ[R] A ⊗[R] A)
    (α : Module.End R A) (hbr : IsSkewMul br)
    (sA : A →ₗ[R] Module.End R (Module.Dual R A)) (hsA : ∀ x a y, sA x a y = a (μ x y)) :
    (∀ (x y : A) (a : Module.Dual R A),
        (2 : ℕ) • μ (α x) (coadjDualLieAction δ a y) -
            (2 : ℕ) • coadjDualMulAction Δ (dualNegTrans (leftAction br) y a) (α x) =
          br (coadjDualMulAction Δ a x) (α y) + coadjDualLieAction δ (sA x a) (α y) +
            coadjDualLieAction δ (Module.Dual.transpose α a) (μ x y)) ↔
      ∀ x y : A, TensorProduct.map α LinearMap.id (δ (μ x y)) =
        (2 : ℕ) • TensorProduct.map LinearMap.id (μ (α x)) (δ y) -
          TensorProduct.map (μ x) LinearMap.id (δ (α y)) -
          TensorProduct.map LinearMap.id (br (α y)) (Δ x) -
          (2 : ℕ) • TensorProduct.map (br y) LinearMap.id (Δ (α x)) := by
  have hsax (x : A) (a : Module.Dual R A) : sA x a = a ∘ₗ μ x := by ext; simp [hsA]
  have hskew (a b : Module.Dual R A) (x y : A) :
      b (br (coadjDualMulAction Δ a x) (α y)) =
        -TensorProduct.dualDistrib R A A (a ⊗ₜ[R] (b ∘ₗ br (α y))) (Δ x) := by
    rw [hbr.skew _ (α y), map_neg]
    change -(b ∘ₗ br (α y)) (coadjDualMulAction Δ a x) = _
    rw [apply_coadjDualMulAction, dualComulMul_apply]
  have hmul_r (a b : Module.Dual R A) (x y : A) :
      b (μ (α x) (coadjDualLieAction δ a y)) =
        -TensorProduct.dualDistrib R A A (a ⊗ₜ[R] (b ∘ₗ μ (α x))) (δ y) := by
    change (b ∘ₗ μ (α x)) (coadjDualLieAction δ a y) = _
    rw [apply_coadjDualLieAction, dualComulMul_apply]
  refine ⟨fun hm x y ↦ eq_of_dualDistrib_tmul_eq fun a b ↦ ?_, fun hb x y a ↦ ?_⟩
  · have h := congrArg b (hm x y a)
    simp only [map_sub, map_nsmul, map_add, apply_coadjDualLieAction, apply_coadjDualMulAction,
      dualComulMul_apply, hsax, Module.Dual.transpose_apply] at h
    have hbr_y : dualNegTrans (leftAction br) y a = -(a ∘ₗ br y) := by ext; simp
    rw [hskew a b x y, hmul_r a b x y, hbr_y] at h
    simp only [TensorProduct.neg_tmul, map_neg, LinearMap.neg_apply, smul_neg] at h
    have hid_l : a ∘ₗ LinearMap.id = a := by ext; simp
    have hid_r : b ∘ₗ LinearMap.id = b := by ext; simp
    simp only [map_sub, map_nsmul, dualDistrib_map_right, hid_l, hid_r]
    exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr h]; abel)
  · apply (Module.evalEquiv R A).injective; apply LinearMap.ext; intro b
    have h := congrArg (TensorProduct.dualDistrib R A A (a ⊗ₜ[R] b)) (hb x y)
    have hid_l : a ∘ₗ LinearMap.id = a := by ext; simp
    have hid_r : b ∘ₗ LinearMap.id = b := by ext; simp
    simp only [map_sub, map_nsmul, dualDistrib_map_right, hid_l, hid_r] at h
    rw [Module.evalEquiv_apply, Module.evalEquiv_apply, Module.Dual.eval_apply,
      Module.Dual.eval_apply]
    simp only [map_sub, map_nsmul, map_add]
    have hbr_y : dualNegTrans (leftAction br) y a = -(a ∘ₗ br y) := by ext; simp
    rw [hskew a b x y, hmul_r a b x y, hbr_y]
    simp only [apply_coadjDualLieAction, apply_coadjDualMulAction, dualComulMul_apply, hsax,
      Module.Dual.transpose_apply, map_neg, LinearMap.neg_apply, smul_neg]
    exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr h]; abel)

/-- **Finite-dimensional bialgebra--matched-pair duality**: over any commutative ring
`R` with `[Module.Free R A] [Module.Finite R A]`, given coadjoint representations on `A*` and
`A`, `(μ, br, Δ, δ, α)` is a transposed Hom-Poisson bialgebra iff `(A, Module.Dual R A,
-dualNegTrans (leftAction μ), dualNegTrans (leftAction br), α*, coadjDualMulAction Δ,
coadjDualLieAction δ, α)` is a matched pair of transposed Hom-Poisson algebras. -/
theorem isTransposedHomPoissonBialgebra_iff_isTransposedHomPoissonMatchedPair_coadj
    {μ br : A →ₗ[R] A →ₗ[R] A} {Δ δ : A →ₗ[R] A ⊗[R] A} {α : Module.End R A}
    (hA : IsTransposedHomPoisson μ br α) (hC : IsTransposedHomPoissonCoalgebra Δ δ α)
    (hrepA : IsTransposedHomPoissonRep μ br α (-dualNegTrans (leftAction μ))
      (dualNegTrans (leftAction br)) (Module.Dual.transpose α))
    (hrepB : IsTransposedHomPoissonRep (dualComulMul Δ) (dualComulMul δ)
      (Module.Dual.transpose α) (coadjDualMulAction Δ) (coadjDualLieAction δ) α) :
    IsTransposedHomPoissonBialgebra μ br Δ δ α ↔
      IsTransposedHomPoissonMatchedPair μ br (dualComulMul Δ) (dualComulMul δ) α
        (Module.Dual.transpose α) (-dualNegTrans (leftAction μ)) (dualNegTrans (leftAction br))
        (coadjDualMulAction Δ) (coadjDualLieAction δ) := by
  have hsA : ∀ x a y, (-dualNegTrans (leftAction μ)) x a y = a (μ x y) :=
    fun x a y ↦ neg_dualNegTrans_apply_apply (leftAction μ) x a y
  rw [isTransposedHomPoissonBialgebra_iff, isTransposedHomPoissonMatchedPair_iff,
    isHomAssocMatchedPair_iff, isHomLieMatchedPair_iff,
    mp_assoc_1_iff μ Δ α hA.1.isSymmMul hC.1 _ hsA,
    mp_assoc_2_iff μ Δ α hA.1.isSymmMul hC.1 _ hsA,
    mp_assoc_3_iff μ Δ α _ hsA,
    mp_assoc_4_iff μ Δ α hA.1.isSymmMul _ hsA,
    mp_lie_1_iff br δ α hA.2.1.1, mp_lie_2_iff br δ α hA.2.1.1 hC.2.2.1.1,
    mp_thp_1_iff μ br Δ δ α hA.2.1.1 hC.1 _ hsA,
    mp_thp_2_iff μ br Δ δ α hA.1.1 hA.2.1.1 hC.2.2.1.1 _ hsA,
    mp_thp_3_iff μ br Δ δ α hA.2.1.1 _ hsA, mp_thp_4_iff μ br Δ δ α hA.2.1.1 _ hsA]
  refine ⟨fun ⟨_, _, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ ↦
      ⟨hrepA, hrepB, ⟨hrepA.1, hrepB.1, e2, e3, e1, e4⟩, ⟨hrepA.2.1, hrepB.2.1, e5, e6⟩,
        e7, e8, e9, e10⟩,
    fun ⟨_, _, ⟨_, _, e2, e3, e1, e4⟩, ⟨_, _, e5, e6⟩, e7, e8, e9, e10⟩ ↦
      ⟨hA, hC, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩⟩

/-- **Finite-dimensional bialgebra--Manin-triple duality**: under the
centroid compatibilities on `μ, br, Δ, δ`, the coadjoint bicrossed product makes
`(A × Module.Dual R A, A, Module.Dual R A, α ⊕ α*, stdManinBilinForm R A)` a standard Manin
triple iff `(μ, br, Δ, δ, α)` is a transposed Hom-Poisson bialgebra. -/
theorem isStdHomManinTriple_coadjBicrossed_iff
    {μ br : A →ₗ[R] A →ₗ[R] A} {Δ δ : A →ₗ[R] A ⊗[R] A} {α : Module.End R A}
    (hA : IsTransposedHomPoisson μ br α) (hC : IsTransposedHomPoissonCoalgebra Δ δ α)
    (hrepA : IsTransposedHomPoissonRep μ br α (-dualNegTrans (leftAction μ))
      (dualNegTrans (leftAction br)) (Module.Dual.transpose α))
    (hrepB : IsTransposedHomPoissonRep (dualComulMul Δ) (dualComulMul δ)
      (Module.Dual.transpose α) (coadjDualMulAction Δ) (coadjDualLieAction δ) α)
    (hαμ : ∀ x y : A, α (μ x y) = μ (α x) y) (hαbr : ∀ x y : A, α (br x y) = br (α x) y)
    (hαΔ : TensorProduct.map α LinearMap.id ∘ₗ Δ = Δ ∘ₗ α)
    (hαδ : TensorProduct.map α LinearMap.id ∘ₗ δ = δ ∘ₗ α) :
    IsStdHomManinTriple μ br (dualComulMul Δ) (dualComulMul δ) α
        (homBicrossedCommMul μ (dualComulMul Δ) (-dualNegTrans (leftAction μ))
          (coadjDualMulAction Δ))
        (homBicrossedLieBr br (dualComulMul δ) (dualNegTrans (leftAction br))
          (coadjDualLieAction δ)) ↔
      IsTransposedHomPoissonBialgebra μ br Δ δ α := by
  have hB := (isTransposedHomPoisson_dualComulMul_iff Δ δ α).mpr hC
  have hαμR : ∀ x y : A, α (μ x y) = μ x (α y) := fun x y ↦ by
    rw [hA.1.comm x y, hαμ y x, hA.1.comm (α y) x]
  have hαbrR : ∀ x y : A, α (br x y) = br x (α y) := fun x y ↦ by
    rw [hA.2.1.skew x y, map_neg, hαbr y x, hA.2.1.skew (α y) x, neg_neg]
  have hΔR := map_id_alpha_of_cocomm hC.1 hαΔ
  have hδR := map_id_alpha_of_skew hC.2.2.1.1 hαδ
  have hinv : IsInvariantHomBilinForm
      (homBicrossedCommMul μ (dualComulMul Δ) (-dualNegTrans (leftAction μ))
        (coadjDualMulAction Δ))
      (homBicrossedLieBr br (dualComulMul δ) (dualNegTrans (leftAction br))
        (coadjDualLieAction δ))
      (homSemidirectAlpha α (Module.Dual.transpose α)) (stdManinBilinForm R A) := by
    refine ⟨fun ⟨x, a⟩ ⟨y, b⟩ ⟨z, c⟩ ↦ ?_, fun ⟨x, a⟩ ⟨y, b⟩ ⟨z, c⟩ ↦ ?_⟩
    · simp only [stdManinBilinForm_apply, homBicrossedCommMul_apply, homSemidirectAlpha_apply,
        map_add, LinearMap.add_apply, LinearMap.neg_apply, dualNegTrans_apply_apply, neg_neg,
        leftAction_apply, Module.Dual.transpose_apply, apply_coadjDualMulAction,
        dualComulMul_apply]
      have hΔR' (u v : Module.Dual R A) (w : A) :
          TensorProduct.dualDistrib R A A (u ⊗ₜ[R] (v ∘ₗ α)) (Δ w) =
            TensorProduct.dualDistrib R A A (u ⊗ₜ[R] v) (Δ (α w)) := by
        have hid : u ∘ₗ LinearMap.id = u := by ext; simp
        rw [← hid, ← dualDistrib_map_right LinearMap.id α]
        change TensorProduct.dualDistrib R A A (u ⊗ₜ[R] v)
          ((TensorProduct.map LinearMap.id α ∘ₗ Δ) w) = _
        rw [hΔR]; rfl
      have hc (u v : Module.Dual R A) (w : A) :
          TensorProduct.dualDistrib R A A (u ⊗ₜ[R] v) (Δ (α w)) =
            TensorProduct.dualDistrib R A A (v ⊗ₜ[R] u) (Δ (α w)) := by
        have hcx := LinearMap.congr_fun hC.1 (α w)
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hcx
        rw [← dualDistrib_comm_right v u (Δ (α w)), hcx]
      rw [hΔR' a c y, hΔR' b c x, hΔR' b a z, hΔR' c a y, hc a c y, hc b c x, hc a b z]
      simp only [LinearMap.comp_apply]
      rw [hαμ x y, hA.1.comm (α x) y, hαμR y z, ← hαμR x z, hαμ x z, hA.1.comm (α x) z]
      abel
    · simp only [stdManinBilinForm_apply, homBicrossedLieBr_apply, homSemidirectAlpha_apply,
        map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, dualNegTrans_apply_apply,
        leftAction_apply, Module.Dual.transpose_apply, apply_coadjDualLieAction,
        dualComulMul_apply]
      have hδR' (u v : Module.Dual R A) (w : A) :
          TensorProduct.dualDistrib R A A (u ⊗ₜ[R] (v ∘ₗ α)) (δ w) =
            TensorProduct.dualDistrib R A A (u ⊗ₜ[R] v) (δ (α w)) := by
        have hid : u ∘ₗ LinearMap.id = u := by ext; simp
        rw [← hid, ← dualDistrib_map_right LinearMap.id α]
        change TensorProduct.dualDistrib R A A (u ⊗ₜ[R] v)
          ((TensorProduct.map LinearMap.id α ∘ₗ δ) w) = _
        rw [hδR]; rfl
      have hc (u v : Module.Dual R A) (w : A) :
          TensorProduct.dualDistrib R A A (u ⊗ₜ[R] v) (δ (α w)) =
            -TensorProduct.dualDistrib R A A (v ⊗ₜ[R] u) (δ (α w)) := by
        have hcx := LinearMap.congr_fun hC.2.2.1.1 (α w)
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.neg_apply] at hcx
        rw [← dualDistrib_comm_right v u (δ (α w)), hcx, map_neg]
      rw [hδR' a c y, hδR' b c x, hδR' b a z, hδR' c a y, hc a c y, hc a b z]
      simp only [LinearMap.comp_apply]
      rw [hαbr x y, hA.2.1.skew (α x) y, map_neg, hαbrR y z, ← hαbrR x z, hαbr x z,
        hA.2.1.skew (α x) z, map_neg]
      abel
  have hinl : IsHomPairHom μ br α
      (homBicrossedCommMul μ (dualComulMul Δ) (-dualNegTrans (leftAction μ))
        (coadjDualMulAction Δ))
      (homBicrossedLieBr br (dualComulMul δ) (dualNegTrans (leftAction br))
        (coadjDualLieAction δ))
      (homSemidirectAlpha α (Module.Dual.transpose α)) (LinearMap.inl R A (Module.Dual R A)) :=
    ⟨by ext x <;> simp, fun _ _ ↦ by ext <;> simp, fun _ _ ↦ by ext <;> simp⟩
  have hinr : IsHomPairHom (dualComulMul Δ) (dualComulMul δ) (Module.Dual.transpose α)
      (homBicrossedCommMul μ (dualComulMul Δ) (-dualNegTrans (leftAction μ))
        (coadjDualMulAction Δ))
      (homBicrossedLieBr br (dualComulMul δ) (dualNegTrans (leftAction br))
        (coadjDualLieAction δ))
      (homSemidirectAlpha α (Module.Dual.transpose α)) (LinearMap.inr R A (Module.Dual R A)) :=
    ⟨by ext a <;> simp, fun _ _ ↦ by ext <;> simp, fun _ _ ↦ by ext <;> simp⟩
  rw [isStdHomManinTriple_iff, isTransposedHomPoisson_homBicrossed_iff hA hB
    hrepA.1.equivariant hrepA.2.1.equivariant hrepB.1.equivariant hrepB.2.1.equivariant,
    ← isTransposedHomPoissonBialgebra_iff_isTransposedHomPoissonMatchedPair_coadj hA hC hrepA hrepB]
  exact ⟨fun ⟨htp, _⟩ ↦ htp, fun htp ↦ ⟨htp, hinl, hinr, hinv⟩⟩

/-- **Uniqueness of standard Manin triples (converse to Part (b))**: when `α` is bijective and
satisfies the centroid compatibilities, every standard Manin triple for `(μ, br, dualComulMul Δ,
dualComulMul δ, α)` coincides with the coadjoint bicrossed product. -/
theorem IsStdHomManinTriple.eq_coadjBicrossed {μ br : A →ₗ[R] A →ₗ[R] A}
    {Δ δ : A →ₗ[R] A ⊗[R] A} {α : Module.End R A}
    {μD brD : (A × Module.Dual R A) →ₗ[R] (A × Module.Dual R A) →ₗ[R] (A × Module.Dual R A)}
    (h : IsStdHomManinTriple μ br (dualComulMul Δ) (dualComulMul δ) α μD brD)
    (hbij : Function.Bijective α) (hcocomm : IsHomCocommutative Δ)
    (hskewco : (TensorProduct.comm R A A).toLinearMap ∘ₗ δ = -δ)
    (hαμ : ∀ x y : A, α (μ x y) = μ (α x) y) (hαbr : ∀ x y : A, α (br x y) = br (α x) y)
    (hαΔ : TensorProduct.map α LinearMap.id ∘ₗ Δ = Δ ∘ₗ α)
    (hαδ : TensorProduct.map α LinearMap.id ∘ₗ δ = δ ∘ₗ α) :
    μD = homBicrossedCommMul μ (dualComulMul Δ) (-dualNegTrans (leftAction μ))
        (coadjDualMulAction Δ) ∧
      brD = homBicrossedLieBr br (dualComulMul δ) (dualNegTrans (leftAction br))
        (coadjDualLieAction δ) := by
  have hA := h.isTransposedHomPoisson_left
  have hαμR : ∀ x y : A, α (μ x y) = μ x (α y) := fun x y ↦ by
    rw [hA.1.comm x y, hαμ y x, hA.1.comm (α y) x]
  have hαbrR : ∀ x y : A, α (br x y) = br x (α y) := fun x y ↦ by
    rw [hA.2.1.skew x y, map_neg, hαbr y x, hA.2.1.skew (α y) x, neg_neg]
  have hΔR := map_id_alpha_of_cocomm hcocomm hαΔ
  have hδR := map_id_alpha_of_skew hskewco hαδ
  have hinjEval : Function.Injective (Module.Dual.eval R A) := (Module.evalEquiv R A).injective
  have hmul_xr : ∀ (x : A) (b : Module.Dual R A),
      μD (x, 0) (0, b) = (coadjDualMulAction Δ b x, (-dualNegTrans (leftAction μ)) x b) := by
    intro x b; apply Prod.ext
    · apply hbij.1; apply hinjEval; ext c
      have heq := h.2.2.2.mul_apply (x, 0) (0, b) (0, c)
      have hinr := h.2.2.1.map_mul b c; simp only [LinearMap.inr_apply] at hinr
      simp only [stdManinBilinForm_apply, homSemidirectAlpha_apply, Module.Dual.transpose_apply,
        ← hinr, zero_add, map_zero] at heq
      have hr : TensorProduct.dualDistrib R A A (b ⊗ₜ[R] c) (Δ (α x)) =
          (c ∘ₗ α) (coadjDualMulAction Δ b x) := by
        have hid : b ∘ₗ LinearMap.id = b := by ext; simp
        change TensorProduct.dualDistrib R A A (b ⊗ₜ[R] c) ((Δ ∘ₗ α) x) = _
        rw [← hΔR, LinearMap.comp_apply, dualDistrib_map_right, hid]
        change dualComulMul Δ b (c ∘ₗ α) x = _
        rw [← apply_coadjDualMulAction]
      simpa only [dualComulMul_apply, Module.Dual.eval_apply, LinearMap.comp_apply] using
        heq.trans hr
    · ext z; obtain ⟨y, rfl⟩ := hbij.2 z
      have heq := h.2.2.2.mul_apply (0, b) (x, 0) (y, 0)
      have hinl := h.2.1.map_mul x y; simp only [LinearMap.inl_apply] at hinl
      rw [h.1.1.comm (0, b) (x, 0)] at heq
      simp only [stdManinBilinForm_apply, homSemidirectAlpha_apply, Module.Dual.transpose_apply,
        ← hinl, map_zero, LinearMap.zero_apply, add_zero] at heq
      rw [heq]
      simp only [LinearMap.comp_apply, LinearMap.neg_apply, dualNegTrans_apply_apply, neg_neg,
        leftAction_apply]
      rw [hαμR x y]
  have hbr_xr : ∀ (x : A) (b : Module.Dual R A),
      brD (x, 0) (0, b) = (-coadjDualLieAction δ b x, dualNegTrans (leftAction br) x b) := by
    intro x b; apply Prod.ext
    · apply hbij.1; apply hinjEval; ext c
      have heq := h.2.2.2.br_apply (x, 0) (0, b) (0, c)
      have hinr := h.2.2.1.map_br b c; simp only [LinearMap.inr_apply] at hinr
      simp only [stdManinBilinForm_apply, homSemidirectAlpha_apply, Module.Dual.transpose_apply,
        ← hinr, zero_add, map_zero] at heq
      have hr : TensorProduct.dualDistrib R A A (b ⊗ₜ[R] c) (δ (α x)) =
          (c ∘ₗ α) (-coadjDualLieAction δ b x) := by
        have hid : b ∘ₗ LinearMap.id = b := by ext; simp
        change TensorProduct.dualDistrib R A A (b ⊗ₜ[R] c) ((δ ∘ₗ α) x) = _
        rw [← hδR, LinearMap.comp_apply, dualDistrib_map_right, hid]
        change dualComulMul δ b (c ∘ₗ α) x = _
        have h' := apply_coadjDualLieAction δ b (c ∘ₗ α) x
        simp only [LinearMap.comp_apply, map_neg] at h' ⊢
        exact neg_eq_iff_eq_neg.mp h'.symm
      simpa only [dualComulMul_apply, Module.Dual.eval_apply, LinearMap.comp_apply] using
        heq.trans hr
    · ext z; obtain ⟨y, rfl⟩ := hbij.2 z
      have heq := h.2.2.2.br_apply (0, b) (x, 0) (y, 0)
      have hinl := h.2.1.map_br x y; simp only [LinearMap.inl_apply] at hinl
      rw [h.1.2.1.skew (0, b) (x, 0), map_neg, LinearMap.neg_apply] at heq
      simp only [stdManinBilinForm_apply, homSemidirectAlpha_apply, Module.Dual.transpose_apply,
        ← hinl, map_zero, LinearMap.zero_apply, add_zero] at heq
      rw [neg_eq_iff_eq_neg.mp heq]
      simp only [LinearMap.comp_apply, dualNegTrans_apply_apply, leftAction_apply]
      rw [hαbrR x y]
  have hsplit : ∀ (u : A) (c : Module.Dual R A), (u, c) = (u, 0) + (0, c) := by
    intro u c; ext <;> simp
  refine ⟨LinearMap.ext fun p₁ ↦ LinearMap.ext fun p₂ ↦ ?_,
      LinearMap.ext fun p₁ ↦ LinearMap.ext fun p₂ ↦ ?_⟩
  · rcases p₁ with ⟨x₁, a₁⟩; rcases p₂ with ⟨x₂, a₂⟩
    rw [hsplit x₁ a₁, hsplit x₂ a₂]
    simp only [map_add, LinearMap.add_apply]
    have hl := h.2.1.map_mul x₁ x₂; have hr := h.2.2.1.map_mul a₁ a₂
    simp only [LinearMap.inl_apply, LinearMap.inr_apply] at hl hr
    rw [← hl, ← hr, hmul_xr x₁ a₂, h.1.1.comm (0, a₁) (x₂, 0), hmul_xr x₂ a₁]
    ext <;> simp
  · rcases p₁ with ⟨x₁, a₁⟩; rcases p₂ with ⟨x₂, a₂⟩
    rw [hsplit x₁ a₁, hsplit x₂ a₂]
    simp only [map_add, LinearMap.add_apply]
    have hl := h.2.1.map_br x₁ x₂; have hr := h.2.2.1.map_br a₁ a₂
    simp only [LinearMap.inl_apply, LinearMap.inr_apply] at hl hr
    rw [← hl, ← hr, hbr_xr x₁ a₂, h.1.2.1.skew (0, a₁) (x₂, 0), hbr_xr x₂ a₁]
    ext <;> simp

omit [Module.Free R A] [Module.Finite R A] in
/-- **Forced `3`-torsion in any standard Manin triple**: under `[Invertible (2 : R)]`, injective
evaluation, surjective `α`, and the centroid conditions on `(μD, brD, α ⊕ α*)`, every standard
Manin triple forces `(3 : ℕ) • μD ((α ⊕ α*) w) (brD u v) = 0`, and hence both
`(3 : ℕ) • μ (α z) (br x y) = 0` and `(3 : ℕ) • br (μ (α x) v) y = 0` on `A`. -/
theorem IsStdHomManinTriple.three_nsmul_mul_br_eq_zero [Invertible (2 : R)]
    {μ br : A →ₗ[R] A →ₗ[R] A}
    {μB brB : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A} {α : Module.End R A}
    {μD brD : (A × Module.Dual R A) →ₗ[R] (A × Module.Dual R A) →ₗ[R] (A × Module.Dual R A)}
    (h : IsStdHomManinTriple μ br μB brB α μD brD)
    (hinj : Function.Injective (Module.Dual.eval R A)) (hsurj : Function.Surjective α)
    (hαDμ : ∀ u v : A × Module.Dual R A,
      homSemidirectAlpha α (Module.Dual.transpose α) (μD u v) =
        μD (homSemidirectAlpha α (Module.Dual.transpose α) u) v)
    (hαDbr : ∀ u v : A × Module.Dual R A,
      homSemidirectAlpha α (Module.Dual.transpose α) (brD u v) =
        brD (homSemidirectAlpha α (Module.Dual.transpose α) u) v) :
    (∀ u v w : A × Module.Dual R A,
        (3 : ℕ) • μD (homSemidirectAlpha α (Module.Dual.transpose α) w) (brD u v) = 0) ∧
      (∀ x y z : A, (3 : ℕ) • μ (α z) (br x y) = 0) ∧
      (∀ x v y : A, (3 : ℕ) • br (μ (α x) v) y = 0) := by
  have h3D : ∀ u v w : A × Module.Dual R A,
      (3 : ℕ) • μD (homSemidirectAlpha α (Module.Dual.transpose α) w) (brD u v) = 0 :=
    h.1.three_nsmul_mul_br_eq_zero_of_invariant
      (stdManinBilinForm_nondegenerate_of_injective_eval hinj) h.2.2.2
      (fun ⟨x, a⟩ ⟨y, b⟩ ↦ by
        simp only [stdManinBilinForm_apply, homSemidirectAlpha_apply, Module.Dual.transpose_apply]
        rfl)
      hαDμ hαDbr
  have hA := h.isTransposedHomPoisson_left
  have hαμ : ∀ x y : A, α (μ x y) = μ (α x) y := fun x y ↦ by
    have ht := congrArg Prod.fst (hαDμ (x, 0) (y, 0))
    have hm1 : μD (x, 0) (y, 0) = (μ x y, 0) := (h.2.1.map_mul x y).symm
    have hm2 : μD (α x, 0) (y, 0) = (μ (α x) y, 0) := (h.2.1.map_mul (α x) y).symm
    simpa [hm1, hm2] using ht
  have hαbr : ∀ x y : A, α (br x y) = br (α x) y := fun x y ↦ by
    have ht := congrArg Prod.fst (hαDbr (x, 0) (y, 0))
    have hb1 : brD (x, 0) (y, 0) = (br x y, 0) := (h.2.1.map_br x y).symm
    have hb2 : brD (α x, 0) (y, 0) = (br (α x) y, 0) := (h.2.1.map_br (α x) y).symm
    simpa [hb1, hb2] using ht
  have hαμR : ∀ x y : A, α (μ x y) = μ x (α y) := fun x y ↦ by
    rw [hA.1.comm x y, hαμ y x, hA.1.comm (α y) x]
  have hαbrR : ∀ x y : A, α (br x y) = br x (α y) := fun x y ↦ by
    rw [hA.2.1.skew x y, map_neg, hαbr y x, hA.2.1.skew (α y) x, neg_neg]
  refine ⟨h3D, fun x y z ↦ ?_, fun x v y ↦ ?_⟩
  · have ht := congrArg Prod.fst (h3D (x, 0) (y, 0) (z, 0))
    have hb1 : brD (x, 0) (y, 0) = (br x y, 0) := (h.2.1.map_br x y).symm
    have hm2 : μD (α z, 0) (br x y, 0) = (μ (α z) (br x y), 0) :=
      (h.2.1.map_mul (α z) (br x y)).symm
    simpa [hb1, hm2] using ht
  · apply hinj; ext c
    obtain ⟨v₀, rfl⟩ := hsurj v
    have h0 := congrArg (fun p ↦ stdManinBilinForm R A p (α v₀, 0)) (h3D (y, 0) (0, c) (x, 0))
    rw [map_nsmul, LinearMap.smul_apply, map_zero, LinearMap.zero_apply] at h0
    have heq : stdManinBilinForm R A (μD (α x, 0) (brD (y, 0) (0, c))) (α v₀, 0) =
        c (br (μ (α x) (α v₀)) y) := by
      rw [h.1.1.comm (α x, 0) (brD (y, 0) (0, c))]
      have hm := h.2.2.2.mul_apply (brD (y, 0) (0, c)) (α x, 0) (v₀, 0)
      simp only [homSemidirectAlpha_apply, map_zero] at hm
      rw [hm]
      have hinl : μD (α x, 0) (v₀, 0) = (μ (α x) v₀, 0) := (h.2.1.map_mul (α x) v₀).symm
      rw [hinl]
      have hadj : ∀ u w : A × Module.Dual R A,
          stdManinBilinForm R A (homSemidirectAlpha α (Module.Dual.transpose α) u) w =
            stdManinBilinForm R A u (homSemidirectAlpha α (Module.Dual.transpose α) w) :=
        fun ⟨x₁, a₁⟩ ⟨x₂, a₂⟩ ↦ rfl
      change stdManinBilinForm R A
          (homSemidirectAlpha α (Module.Dual.transpose α) (brD (y, 0) (0, c)))
          (μ (α x) v₀, 0) = _
      rw [hadj, show homSemidirectAlpha α (Module.Dual.transpose α) (μ (α x) v₀, 0) =
          (α (μ (α x) v₀), 0) from by ext <;> simp, hαμR (α x) v₀, ← hαμ x (α v₀)]
      have hb := h.2.2.2.br_apply (0, c) (y, 0) (μ x (α v₀), 0)
      rw [show (brD (y, 0) (0, c)) = -brD (0, c) (y, 0) from h.1.2.1.skew _ _,
        map_neg, LinearMap.neg_apply, show (α (μ x (α v₀)), (0 : Module.Dual R A)) =
          homSemidirectAlpha α (Module.Dual.transpose α) (μ x (α v₀), 0) from by ext <;> simp,
        hb]
      change -(stdManinBilinForm R A
        (homSemidirectAlpha α (Module.Dual.transpose α) (0, c))
        (brD (y, 0) (μ x (α v₀), 0))) = _
      have hbr_in := h.2.1.map_br y (μ x (α v₀))
      simp only [LinearMap.inl_apply] at hbr_in
      rw [hadj, ← hbr_in]
      simp only [stdManinBilinForm_apply, homSemidirectAlpha_apply, map_zero, add_zero]
      rw [hαbrR y (μ x (α v₀)), hA.2.1.skew y (α (μ x (α v₀))), map_neg, neg_neg]
    have hs' : stdManinBilinForm R A (μD (homSemidirectAlpha α (Module.Dual.transpose α) (x, 0))
        (brD (y, 0) (0, c))) (α v₀, 0) = c (br (μ (α x) (α v₀)) y) := by
      simpa using heq
    rw [hs', ← map_nsmul] at h0
    simpa [Module.evalEquiv_apply, Module.Dual.eval_apply] using h0

omit [Module.Free R A] [Module.Finite R A] in
/-- Untwisted (`α = LinearMap.id`) specialization of
`LinearMap.IsStdHomManinTriple.three_nsmul_mul_br_eq_zero`. -/
theorem IsStdHomManinTriple.three_nsmul_mul_br_eq_zero_id [Invertible (2 : R)]
    {μ br : A →ₗ[R] A →ₗ[R] A}
    {μB brB : Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A}
    {μD brD : (A × Module.Dual R A) →ₗ[R] (A × Module.Dual R A) →ₗ[R] (A × Module.Dual R A)}
    (h : IsStdHomManinTriple μ br μB brB LinearMap.id μD brD)
    (hinj : Function.Injective (Module.Dual.eval R A)) :
    (∀ u v w : A × Module.Dual R A, (3 : ℕ) • μD w (brD u v) = 0) ∧
      (∀ x y z : A, (3 : ℕ) • μ z (br x y) = 0) ∧
      (∀ x v y : A, (3 : ℕ) • br (μ x v) y = 0) := by
  have hid : Module.Dual.transpose (LinearMap.id : Module.End R A) = LinearMap.id := by
    ext a x; rfl
  exact h.three_nsmul_mul_br_eq_zero hinj Function.surjective_id
    (fun u v ↦ by simp [hid]) (fun u v ↦ by simp [hid])

end MainDuality
end CoadjointDuality


/-! ### 3. Standard Manin Triple Witnesses -/

section ManinWitnesses

section CommRingManinWitnesses
variable (R : Type*) [CommRing R]

/-- The `3`-dimensional untwisted witness over any commutative ring `R` yields a standard Manin
triple on `(Fin 3 → R) × Module.Dual R (Fin 3 → R)`. -/
theorem isStdHomManinTriple_bialgWitness0 :
    IsStdHomManinTriple (bialgWitness0Mul R) (bialgWitness0Br R)
      (dualComulMul (bialgWitness0Delta R)) (dualComulMul (bialgWitness0DeltaLie R)) LinearMap.id
      (homBicrossedCommMul (bialgWitness0Mul R) (dualComulMul (bialgWitness0Delta R))
        (-dualNegTrans (leftAction (bialgWitness0Mul R)))
        (coadjDualMulAction (bialgWitness0Delta R)))
      (homBicrossedLieBr (bialgWitness0Br R) (dualComulMul (bialgWitness0DeltaLie R))
        (dualNegTrans (leftAction (bialgWitness0Br R)))
        (coadjDualLieAction (bialgWitness0DeltaLie R))) := by
  have hb := isTransposedHomPoissonBialgebra_bialgWitness0 R
  have hrepA : IsTransposedHomPoissonRep (bialgWitness0Mul R) (bialgWitness0Br R) LinearMap.id
      (-dualNegTrans (leftAction (bialgWitness0Mul R)))
      (dualNegTrans (leftAction (bialgWitness0Br R)))
      (Module.Dual.transpose (LinearMap.id : Module.End R (Fin 3 → R))) := by
    refine IsTransposedHomPoissonRep.dual (fun x ↦ ?_) (fun x ↦ ?_) (fun x y ↦ ?_)
      (fun x y ↦ ?_) (fun x y ↦ ?_) (fun x y ↦ ?_) <;>
      ext z i <;> fin_cases i <;> first | (simp; done) | (simp; ring)
  have hc1 (a : Module.Dual R (Fin 3 → R)) (x : Fin 3 → R) :
      coadjDualMulAction (bialgWitness0Delta R) a x =
        x 0 • (a (Pi.single 1 1) • Pi.single 1 1) := by
    simp [coadjDualMulAction_def]
  have hc2 (a : Module.Dual R (Fin 3 → R)) (x : Fin 3 → R) :
      coadjDualLieAction (bialgWitness0DeltaLie R) a x =
        -(x 2 • (a (Pi.single 1 1) • Pi.single 2 1 - a (Pi.single 2 1) • Pi.single 1 1)) := by
    simp [coadjDualLieAction_def, coadjDualMulAction_def]
  have hrepB : IsTransposedHomPoissonRep (dualComulMul (bialgWitness0Delta R))
      (dualComulMul (bialgWitness0DeltaLie R))
      (Module.Dual.transpose (LinearMap.id : Module.End R (Fin 3 → R)))
      (coadjDualMulAction (bialgWitness0Delta R))
      (coadjDualLieAction (bialgWitness0DeltaLie R)) LinearMap.id := by
    refine ⟨⟨fun a b ↦ ?_, fun a ↦ ?_⟩, ⟨fun a b ↦ ?_, fun a ↦ ?_⟩, fun a b ↦ ?_, fun a b ↦ ?_⟩ <;>
      (apply LinearMap.ext; intro x; ext i; fin_cases i) <;>
      first | (simp [hc1, hc2, Module.Dual.transpose_apply, dualComulMul_apply]; done) |
        (simp [hc2, Module.Dual.transpose_apply, dualComulMul_apply]; ring)
  exact (isStdHomManinTriple_coadjBicrossed_iff hb.1 hb.2.1 hrepA hrepB (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (by ext; simp) (by ext; simp)).mpr hb

@[simp] private lemma bialgWitnessTwistedAlpha_single_one :
    bialgWitnessTwistedAlpha R (Pi.single 1 1) = Pi.single 1 1 := by
  ext i; fin_cases i <;> simp

@[simp] private lemma bialgWitnessTwistedAlpha_single_two :
    bialgWitnessTwistedAlpha R (Pi.single 2 1) = Pi.single 2 1 := by
  ext i; fin_cases i <;> simp

private lemma coadjRepA_bialgWitnessTwisted :
    IsTransposedHomPoissonRep (bialgWitnessTwistedMul R) (bialgWitnessTwistedBr R)
      (bialgWitnessTwistedAlpha R) (-dualNegTrans (leftAction (bialgWitnessTwistedMul R)))
      (dualNegTrans (leftAction (bialgWitnessTwistedBr R)))
      (Module.Dual.transpose (bialgWitnessTwistedAlpha R)) := by
  refine IsTransposedHomPoissonRep.dual (fun x ↦ ?_) (fun x ↦ ?_) (fun x y ↦ ?_)
    (fun x y ↦ ?_) (fun x y ↦ ?_) (fun x y ↦ ?_) <;>
    (apply LinearMap.ext; intro z; ext i; fin_cases i) <;> first | (simp; done) | (simp; ring)

private lemma coadjRepB_bialgWitnessTwisted :
    IsTransposedHomPoissonRep (dualComulMul (bialgWitnessTwistedDelta R))
      (dualComulMul (bialgWitnessTwistedDeltaLie R))
      (Module.Dual.transpose (bialgWitnessTwistedAlpha R))
      (coadjDualMulAction (bialgWitnessTwistedDelta R))
      (coadjDualLieAction (bialgWitnessTwistedDeltaLie R))
      (bialgWitnessTwistedAlpha R) := by
  have hc1 (a : Module.Dual R (Fin 4 → R)) (x : Fin 4 → R) :
      coadjDualMulAction (bialgWitnessTwistedDelta R) a x =
        x 0 • (a (Pi.single 1 1) • Pi.single 1 1) := by
    simp [coadjDualMulAction_def]
  have hc2 (a : Module.Dual R (Fin 4 → R)) (x : Fin 4 → R) :
      coadjDualLieAction (bialgWitnessTwistedDeltaLie R) a x =
        -(x 2 • (a (Pi.single 1 1) • Pi.single 2 1 - a (Pi.single 2 1) • Pi.single 1 1)) := by
    simp [coadjDualLieAction_def, coadjDualMulAction_def]
  refine ⟨⟨fun a b ↦ ?_, fun a ↦ ?_⟩, ⟨fun a b ↦ ?_, fun a ↦ ?_⟩, fun a b ↦ ?_, fun a b ↦ ?_⟩ <;>
    (apply LinearMap.ext; intro x; ext i; fin_cases i) <;>
    first | (simp [hc1, hc2, Module.Dual.transpose_apply, dualComulMul_apply]; done) |
      (simp [hc2, Module.Dual.transpose_apply, dualComulMul_apply]; ring)

/-- The `4`-dimensional involutive-twist witness yields a coadjoint matched pair of transposed
Hom-Poisson algebras over any commutative ring `R`. -/
theorem isTransposedHomPoissonMatchedPair_bialgWitnessTwisted :
    IsTransposedHomPoissonMatchedPair (bialgWitnessTwistedMul R) (bialgWitnessTwistedBr R)
      (dualComulMul (bialgWitnessTwistedDelta R))
      (dualComulMul (bialgWitnessTwistedDeltaLie R))
      (bialgWitnessTwistedAlpha R) (Module.Dual.transpose (bialgWitnessTwistedAlpha R))
      (-dualNegTrans (leftAction (bialgWitnessTwistedMul R)))
      (dualNegTrans (leftAction (bialgWitnessTwistedBr R)))
      (coadjDualMulAction (bialgWitnessTwistedDelta R))
      (coadjDualLieAction (bialgWitnessTwistedDeltaLie R)) := by
  have hb := isTransposedHomPoissonBialgebra_bialgWitnessTwisted R
  exact (isTransposedHomPoissonBialgebra_iff_isTransposedHomPoissonMatchedPair_coadj hb.1 hb.2.1
    (coadjRepA_bialgWitnessTwisted R) (coadjRepB_bialgWitnessTwisted R)).mp hb

/-- The `4`-dimensional involutive-twist witness yields a standard Manin triple on
`(Fin 4 → R) × Module.Dual R (Fin 4 → R)` over any commutative ring `R`. -/
theorem isStdHomManinTriple_bialgWitnessTwisted :
    IsStdHomManinTriple (bialgWitnessTwistedMul R) (bialgWitnessTwistedBr R)
      (dualComulMul (bialgWitnessTwistedDelta R))
      (dualComulMul (bialgWitnessTwistedDeltaLie R))
      (bialgWitnessTwistedAlpha R)
      (homBicrossedCommMul (bialgWitnessTwistedMul R)
        (dualComulMul (bialgWitnessTwistedDelta R))
        (-dualNegTrans (leftAction (bialgWitnessTwistedMul R)))
        (coadjDualMulAction (bialgWitnessTwistedDelta R)))
      (homBicrossedLieBr (bialgWitnessTwistedBr R)
        (dualComulMul (bialgWitnessTwistedDeltaLie R))
        (dualNegTrans (leftAction (bialgWitnessTwistedBr R)))
        (coadjDualLieAction (bialgWitnessTwistedDeltaLie R))) := by
  have hb := isTransposedHomPoissonBialgebra_bialgWitnessTwisted R
  exact (isStdHomManinTriple_coadjBicrossed_iff hb.1 hb.2.1 (coadjRepA_bialgWitnessTwisted R)
    (coadjRepB_bialgWitnessTwisted R)
    (fun _ _ ↦ by ext i; fin_cases i <;> simp)
    (fun _ _ ↦ by ext i; fin_cases i <;> simp)
    (by ext x; simp) (by ext x; simp)).mpr hb

end CommRingManinWitnesses


/-- The characteristic-3 `3`-dimensional witness yields a standard Manin triple on
`(Fin 3 → ZMod 3) × Module.Dual (ZMod 3) (Fin 3 → ZMod 3)`. -/
theorem isStdHomManinTriple_bialgWitness3 :
    IsStdHomManinTriple bialgWitness3Mul bialgWitness3Br
      (dualComulMul bialgWitness3Delta) (dualComulMul bialgWitness3DeltaLie) LinearMap.id
      (homBicrossedCommMul bialgWitness3Mul (dualComulMul bialgWitness3Delta)
        (-dualNegTrans (leftAction bialgWitness3Mul)) (coadjDualMulAction bialgWitness3Delta))
      (homBicrossedLieBr bialgWitness3Br (dualComulMul bialgWitness3DeltaLie)
        (dualNegTrans (leftAction bialgWitness3Br))
        (coadjDualLieAction bialgWitness3DeltaLie)) := by
  let _ : Invertible (2 : ZMod 3) := ⟨2, by decide, by decide⟩
  have hb := isTransposedHomPoissonBialgebra_bialgWitness3
  have h3A (u : Fin 3 → ZMod 3) : (3 : ℕ) • u = 0 := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod 3), show ((3 : ℕ) : ZMod 3) = 0 from rfl, zero_smul]
  have h3D (u : Module.Dual (ZMod 3) (Fin 3 → ZMod 3)) : (3 : ℕ) • u = 0 := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod 3), show ((3 : ℕ) : ZMod 3) = 0 from rfl, zero_smul]
  have hrepA : IsTransposedHomPoissonRep bialgWitness3Mul bialgWitness3Br LinearMap.id
      (-dualNegTrans (leftAction bialgWitness3Mul)) (dualNegTrans (leftAction bialgWitness3Br))
      (Module.Dual.transpose (LinearMap.id : Module.End (ZMod 3) (Fin 3 → ZMod 3))) := by
    rw [isTransposedHomPoissonRep_coadj_id_iff hb.1
      (Module.evalEquiv (ZMod 3) (Fin 3 → ZMod 3)).injective]
    exact ⟨fun _ _ _ ↦ h3A _, fun _ _ _ ↦ h3A _⟩
  have hrepB : IsTransposedHomPoissonRep (dualComulMul bialgWitness3Delta)
      (dualComulMul bialgWitness3DeltaLie)
      (Module.Dual.transpose (LinearMap.id : Module.End (ZMod 3) (Fin 3 → ZMod 3)))
      (coadjDualMulAction bialgWitness3Delta) (coadjDualLieAction bialgWitness3DeltaLie)
      LinearMap.id := by
    rw [isTransposedHomPoissonRep_coadjDual_id_iff hb.2.1]
    exact ⟨fun _ _ _ ↦ h3D _, fun _ _ _ ↦ h3D _⟩
  exact (isStdHomManinTriple_coadjBicrossed_iff hb.1 hb.2.1 hrepA hrepB (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (by ext; simp) (by ext; simp)).mpr hb

/-- In the characteristic-3 standard Manin triple, `z · [[x, y]] ≠ 0` (`e₀ · [[e₀, e₂*]] ≠ 0`).
-/
theorem bialgWitness3_mul_br_ne_zero :
    let μD := homBicrossedCommMul bialgWitness3Mul (dualComulMul bialgWitness3Delta)
      (-dualNegTrans (leftAction bialgWitness3Mul)) (coadjDualMulAction bialgWitness3Delta)
    let brD := homBicrossedLieBr bialgWitness3Br (dualComulMul bialgWitness3DeltaLie)
      (dualNegTrans (leftAction bialgWitness3Br)) (coadjDualLieAction bialgWitness3DeltaLie)
    μD (Pi.single 0 1, 0) (brD (Pi.single 0 1, 0) (0, LinearMap.proj 2)) ≠ 0 := by
  intro μD brD h0
  have hv := LinearMap.congr_fun (congrArg Prod.snd h0) (Pi.single 0 1)
  simp [μD, brD] at hv

end ManinWitnesses

end LinearMap
