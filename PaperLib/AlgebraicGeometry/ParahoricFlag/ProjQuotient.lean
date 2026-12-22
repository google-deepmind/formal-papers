module

public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.KrullDimension
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Quotient
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Affine
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.ClosedImmersion
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.FrobeniusEndomorphism
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.GeneralLinear
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Power
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Scaling
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Translation
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Power
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Ample
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Coproduct
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.ReesAlgebra
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Spreading
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricBaseChange
public import TauCeti.AlgebraicGeometry.Scheme.CohenMacaulay
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.LinearAlgebra.SymmetricAlgebra.GradedMap
public import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Dehomogenization
public import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
public import TauCeti.Topology.KrullDimension.Basic

import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.RingTheory.KrullDimension.Polynomial
import TauCeti.RingTheory.KrullDimension.Quotient

/-!
# Projective Quotients and Rational Points of `Proj` Schemes

This module develops scheme-theoretic infrastructure for closed subschemes
`Proj (k[X₀, …, X_M] ⧸ I)` of projective space `ℙ^M_k` over an arbitrary field `k`:

1. Projective `k`-points `ProjPt k M`, coordinate embeddings `ProjPt.embed`, and the explicit
   bijection `projKPointsEquiv` with `Spec k`-sections of `Proj I.quotientGrading`.
2. Projectivity over `k` (`isProjectiveOver_projQuotient`), coordinate closed immersions
   `projCoordMap`, and canonical isomorphisms `Proj (⊥) ≅ Spec k` (`M = 0`) and
   `Proj (⊥) ≅ projectiveLine k` (`M = 1`) over `Spec k`.
3. Basic properties of `ℙ^M_k = Proj (k[X₀, …, X_M] ⧸ ⊥)` (`projBot_properties`): projective over
   `k`, normal, Cohen–Macaulay, integral, and of topological Krull dimension `M`.
-/

public section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization MvPolynomial
open scoped DirectSum

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry.Parahoric

universe u

section ProjPt

variable (k : Type u) [Field k]

/-- Equivalence relation on nonzero vectors in `k^{M + 1}` by scaling by units `kˣ`. -/
def projPtSetoid (M : ℕ) : Setoid {v : Fin (M + 1) → k // v ≠ 0} where
  r u v := ∃ c : kˣ, ∀ i, u.val i = (c : k) * v.val i
  iseqv :=
    { refl := fun _ => ⟨1, fun _ => by simp⟩
      symm := fun ⟨c, hc⟩ => ⟨c⁻¹, fun i => by rw [hc i, ← mul_assoc, Units.inv_mul, one_mul]⟩
      trans := fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ =>
        ⟨c₁ * c₂, fun i => by rw [h₁ i, h₂ i, Units.val_mul, mul_assoc]⟩ }

/-- `k`-rational projective points of `ℙ^M_k`: nonzero tuples in `k^{M+1}` modulo `kˣ`. -/
def ProjPt (M : ℕ) : Type u :=
  Quotient (projPtSetoid k M)

variable {k}

/-- Construct a projective point `[v₀ : … : v_M]` from a nonzero vector `v`. -/
def ProjPt.mk {M : ℕ} (v : Fin (M + 1) → k) (hv : v ≠ 0) : ProjPt k M :=
  Quotient.mk (projPtSetoid k M) ⟨v, hv⟩

@[simp]
theorem ProjPt.mk_eq_mk_iff {M : ℕ} {u v : Fin (M + 1) → k} (hu : u ≠ 0) (hv : v ≠ 0) :
    ProjPt.mk u hu = ProjPt.mk v hv ↔ ∃ c : kˣ, ∀ i, u i = (c : k) * v i :=
  Quotient.eq (r := projPtSetoid k M)

@[simp]
theorem ProjPt.mk_smul {M : ℕ} (c : kˣ) (v : Fin (M + 1) → k) (hv : v ≠ 0) :
    ProjPt.mk (fun i => (c : k) * v i)
      (fun h => hv (funext fun i => (mul_eq_zero.mp (congrFun h i)).resolve_left c.ne_zero)) =
      ProjPt.mk v hv :=
  (ProjPt.mk_eq_mk_iff _ hv).mpr ⟨c, fun _ => rfl⟩

theorem ProjPt.exists_rep {M : ℕ} (P : ProjPt k M) :
    ∃ (v : Fin (M + 1) → k) (hv : v ≠ 0), P = ProjPt.mk v hv := by
  induction P using Quotient.inductionOn with
  | _ x => exact ⟨x.val, x.property, rfl⟩

/-- Coordinate padding `k^{M₁ + 1} → k^{M₂ + 1}` for `M₁ ≤ M₂`. -/
def padVec {M₁ M₂ : ℕ} (_h : M₁ ≤ M₂) (v : Fin (M₁ + 1) → k) : Fin (M₂ + 1) → k :=
  fun i => if hi : i.val < M₁ + 1 then v ⟨i.val, hi⟩ else 0

@[simp]
theorem padVec_of_lt {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) (v : Fin (M₁ + 1) → k)
    (i : Fin (M₂ + 1)) (hi : i.val < M₁ + 1) :
    padVec h v i = v ⟨i.val, hi⟩ := by
  simp only [padVec, hi, ↓reduceDIte]

@[simp]
theorem padVec_of_ge {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) (v : Fin (M₁ + 1) → k)
    (i : Fin (M₂ + 1)) (hi : ¬ i.val < M₁ + 1) :
    padVec h v i = 0 := by
  simp only [padVec, hi, ↓reduceDIte]

theorem padVec_ne_zero {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) {v : Fin (M₁ + 1) → k} (hv : v ≠ 0) :
    padVec h v ≠ 0 := by
  intro h0
  apply hv
  ext j
  have := congrFun h0 ⟨j.val, by omega⟩
  simpa [padVec, j.isLt] using this

/-- Coordinate embedding `ℙ^{M₁}(k) ↪ ℙ^{M₂}(k)` for `M₁ ≤ M₂`, padding trailing zeros. -/
def ProjPt.embed {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) : ProjPt k M₁ ↪ ProjPt k M₂ where
  toFun := Quotient.lift (fun v => ProjPt.mk (padVec h v.val) (padVec_ne_zero h v.property))
    fun u v ⟨c, hc⟩ => by
      rw [ProjPt.mk_eq_mk_iff]
      refine ⟨c, fun i => ?_⟩
      by_cases hi : i.val < M₁ + 1
      · simp [padVec, hi, hc]
      · simp [padVec, hi]
  inj' := by
    intro P Q hPQ
    obtain ⟨u, hu, rfl⟩ := P.exists_rep
    obtain ⟨v, hv, rfl⟩ := Q.exists_rep
    change ProjPt.mk (padVec h u) _ = ProjPt.mk (padVec h v) _ at hPQ
    rw [ProjPt.mk_eq_mk_iff] at hPQ ⊢
    obtain ⟨c, hc⟩ := hPQ
    refine ⟨c, fun j => ?_⟩
    have := hc ⟨j.val, by omega⟩
    simpa [padVec, j.isLt] using this

@[simp]
theorem ProjPt.embed_mk {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) (v : Fin (M₁ + 1) → k) (hv : v ≠ 0) :
    ProjPt.embed h (ProjPt.mk v hv) = ProjPt.mk (padVec h v) (padVec_ne_zero h hv) := by
  rfl

/-- Evaluation of a homogeneous polynomial vanishes at a projective point. -/
def ProjPt.Vanishes {M : ℕ}
    (I : HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) k)) (P : ProjPt k M) : Prop :=
  Quotient.liftOn P (fun v => ∀ F ∈ I.toIdeal, eval v.val F = 0) fun u v ⟨c, hc⟩ => by
    have hsmul : ∀ (n : ℕ) (G : MvPolynomial (Fin (M + 1)) k), G.IsHomogeneous n →
        eval u.val G = (c : k) ^ n * eval v.val G := fun n G hG => by
      have hu : u.val = (c : k) • v.val := funext hc
      rw [hu, hG.eval_smul (c : k) v.val]
    apply propext
    constructor
    · intro h F hF
      rw [← sum_homogeneousComponent F, map_sum]
      refine Finset.sum_eq_zero fun n _ => ?_
      have hFn : homogeneousComponent n F ∈ I.toIdeal :=
        homogeneousComponent_mem_of_mem I.isHomogeneous hF n
      have h0 := h _ hFn
      rw [hsmul n _ (homogeneousComponent_isHomogeneous n F)] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero n c.ne_zero)
    · intro h F hF
      rw [← sum_homogeneousComponent F, map_sum]
      refine Finset.sum_eq_zero fun n _ => ?_
      have hFn : homogeneousComponent n F ∈ I.toIdeal :=
        homogeneousComponent_mem_of_mem I.isHomogeneous hF n
      rw [hsmul n _ (homogeneousComponent_isHomogeneous n F), h _ hFn, mul_zero]

@[simp]
theorem ProjPt.vanishes_mk {M : ℕ}
    (I : HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) k))
    (v : Fin (M + 1) → k) (hv : v ≠ 0) :
    (ProjPt.mk v hv).Vanishes I ↔ ∀ F ∈ I.toIdeal, eval v F = 0 := by
  rfl

@[simp]
theorem ProjPt.vanishes_bot {M : ℕ} (P : ProjPt k M) :
    P.Vanishes (⊥ : HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) k)) := by
  obtain ⟨v, hv, rfl⟩ := P.exists_rep
  simp

/-- `ℙ⁰(k)` is a singleton. -/
noncomputable def projPtZeroEquivUnit : ProjPt k 0 ≃ Unit where
  toFun _ := ()
  invFun _ := ProjPt.mk (fun _ => 1) fun h => one_ne_zero (congrFun h 0)
  left_inv P := by
    obtain ⟨v, hv, rfl⟩ := P.exists_rep
    have hv0 : v 0 ≠ 0 := fun h => hv (funext fun i => by fin_cases i; exact h)
    symm
    rw [ProjPt.mk_eq_mk_iff]
    refine ⟨Units.mk0 (v 0) hv0, fun i => ?_⟩
    fin_cases i
    simp
  right_inv _ := rfl

/-- `ℙ¹(k) ≃ Option k` via `[1 : x] ↔ some x` and `[0 : 1] ↔ none`. -/
noncomputable def projPtOneEquivOption : ProjPt k 1 ≃ Option k := by
  let _ : DecidableEq k := Classical.decEq k
  let toOpt : ProjPt k 1 → Option k :=
    Quotient.lift
      (fun v => if v.val 0 = 0 then none else some (v.val 1 * (v.val 0)⁻¹))
      fun u v ⟨c, hc⟩ => by
        by_cases h0 : v.val 0 = 0
        · have hu0 : u.val 0 = 0 := by rw [hc 0, h0, mul_zero]
          simp [h0, hu0]
        · have hu0 : u.val 0 ≠ 0 := by rw [hc 0]; exact mul_ne_zero c.ne_zero h0
          simp only [h0, hu0, ↓reduceIte, Option.some.injEq]
          rw [hc 0, hc 1, mul_inv_rev]
          field_simp [c.ne_zero, h0]
  let ofOpt : Option k → ProjPt k 1
    | none => ProjPt.mk ![0, 1] fun h => one_ne_zero (congrFun h 1)
    | some x => ProjPt.mk ![1, x] fun h => one_ne_zero (congrFun h 0)
  refine
    { toFun := toOpt
      invFun := ofOpt
      left_inv := fun P => by
        obtain ⟨v, hv, rfl⟩ := P.exists_rep
        change ofOpt (if v 0 = 0 then none else some (v 1 * (v 0)⁻¹)) = ProjPt.mk v hv
        split_ifs with h0
        · have hv1 : v 1 ≠ 0 := fun h1 => hv (funext fun i => by fin_cases i <;> assumption)
          rw [ProjPt.mk_eq_mk_iff]
          refine ⟨(Units.mk0 (v 1) hv1)⁻¹, fun i => ?_⟩
          fin_cases i
          · simp [h0]
          · simp [inv_mul_cancel₀ hv1]
        · rw [ProjPt.mk_eq_mk_iff]
          refine ⟨(Units.mk0 (v 0) h0)⁻¹, fun i => ?_⟩
          fin_cases i
          · simp [inv_mul_cancel₀ h0]
          · simp [mul_comm]
      right_inv := fun o => by
        cases o with
        | none => simp [toOpt, ofOpt, ProjPt.mk]
        | some x => simp [toOpt, ofOpt, ProjPt.mk] }

theorem card_projPt_zero : Nat.card (ProjPt k 0) = 1 := by
  rw [Nat.card_congr projPtZeroEquivUnit, Nat.card_unique]

theorem card_projPt_one [Finite k] : Nat.card (ProjPt k 1) = Nat.card k + 1 := by
  let _ : Fintype k := Fintype.ofFinite k
  rw [Nat.card_congr projPtOneEquivOption, Nat.card_eq_fintype_card, Fintype.card_option,
    Nat.card_eq_fintype_card]

theorem nonempty_projPt_equiv_self_of_infinite {M : ℕ} (hM : 1 ≤ M) [Infinite k] :
    Nonempty (ProjPt k M ≃ k) := by
  apply Cardinal.eq.mp
  apply le_antisymm
  · have hsurj : Function.Surjective (fun v : {v : Fin (M + 1) → k // v ≠ 0} =>
        ProjPt.mk v.val v.property) := fun P => by
      obtain ⟨v, hv, rfl⟩ := P.exists_rep
      exact ⟨⟨v, hv⟩, rfl⟩
    calc Cardinal.mk (ProjPt k M)
        ≤ Cardinal.mk {v : Fin (M + 1) → k // v ≠ 0} := Cardinal.mk_le_of_surjective hsurj
      _ ≤ Cardinal.mk (Fin (M + 1) → k) := Cardinal.mk_subtype_le _
      _ = Cardinal.mk k ^ (M + 1) := by
          simp only [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.mk_fintype, Fintype.card_fin,
            Cardinal.lift_uzero, Cardinal.lift_natCast, Cardinal.power_natCast]
      _ = Cardinal.mk k := Cardinal.power_nat_eq (Cardinal.aleph0_le_mk k) (Nat.succ_pos M)
  · let f : k → ProjPt k M := fun x =>
      ProjPt.embed hM (projPtOneEquivOption.symm (some x))
    have hf : Function.Injective f :=
      (ProjPt.embed hM).injective.comp
        (projPtOneEquivOption.symm.injective.comp (Option.some_injective k))
    exact Cardinal.mk_le_of_injective hf

end ProjPt

section ProjQuotientSchemes

variable {k : Type u} [Field k]

/-- Standard graded surjection `Sym_k (k^{M + 1}) →+*ᵍ (k[X₀, …, X_M] ⧸ I)`. -/
private noncomputable def symToQuotient {M : ℕ}
    (I : HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) k)) :
    TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (M + 1) → k) →+*ᵍ I.quotientGrading :=
  SymmetricAlgebra.gradedLift k I.quotientGrading
    ((Pi.basisFun k (Fin (M + 1))).constr k fun j =>
      (⟨Ideal.Quotient.mk I.toIdeal (X j), I.mk_X_mem_quotientGrading j⟩ : I.quotientGrading 1))

private theorem symToQuotient_range_adjoin {M : ℕ}
    (I : HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) k)) :
    Algebra.adjoin k (Set.range fun m : Fin (M + 1) → k =>
      (((Pi.basisFun k (Fin (M + 1))).constr k fun j =>
        (⟨Ideal.Quotient.mk I.toIdeal (X j), I.mk_X_mem_quotientGrading j⟩ :
          I.quotientGrading 1)) m :
          MvPolynomial (Fin (M + 1)) k ⧸ I.toIdeal)) = ⊤ := by
  have hall : ∀ p : MvPolynomial (Fin (M + 1)) k,
      Ideal.Quotient.mk I.toIdeal p ∈ Algebra.adjoin k (Set.range fun m : Fin (M + 1) → k =>
        (((Pi.basisFun k (Fin (M + 1))).constr k fun j =>
          (⟨Ideal.Quotient.mk I.toIdeal (X j), I.mk_X_mem_quotientGrading j⟩ :
            I.quotientGrading 1)) m :
            MvPolynomial (Fin (M + 1)) k ⧸ I.toIdeal)) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      change algebraMap k (MvPolynomial (Fin (M + 1)) k ⧸ I.toIdeal) a ∈ _
      exact Subalgebra.algebraMap_mem _ a
    | add p q hp hq =>
      rw [map_add]
      exact add_mem hp hq
    | mul_X p j hp =>
      rw [map_mul]
      refine mul_mem hp (Algebra.subset_adjoin ⟨Pi.basisFun k (Fin (M + 1)) j, ?_⟩)
      dsimp only
      rw [Module.Basis.constr_basis]
  refine eq_top_iff.mpr fun x _ => ?_
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact hall p

/-- Every projective scheme `Proj (k[X₀, …, X_M] ⧸ I)` is projective over `k`. -/
theorem isProjectiveOver_projQuotient {M : ℕ}
    (I : HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) k)) :
    (Proj I.quotientGrading).IsProjectiveOver k := by
  let f : (Fin (M + 1) → k) →ₗ[k] I.quotientGrading 1 :=
    (Pi.basisFun k (Fin (M + 1))).constr k fun j =>
      ⟨Ideal.Quotient.mk I.toIdeal (X j), I.mk_X_mem_quotientGrading j⟩
  have htop : Algebra.adjoin k (Set.range fun m =>
      (f m : MvPolynomial (Fin (M + 1)) k ⧸ I.toIdeal)) = ⊤ :=
    symToQuotient_range_adjoin I
  have hadj : ∀ i, 0 < i →
      (I.quotientGrading i : Set (MvPolynomial (Fin (M + 1)) k ⧸ I.toIdeal)) ⊆
        (Algebra.adjoin k (Set.range fun m =>
          (f m : MvPolynomial (Fin (M + 1)) k ⧸ I.toIdeal)) :
          Set (MvPolynomial (Fin (M + 1)) k ⧸ I.toIdeal)) := by
    intro _ _ x _
    rw [SetLike.mem_coe, htop]
    exact Algebra.mem_top
  let φ := Proj.map (SymmetricAlgebra.gradedLift k I.quotientGrading f)
    (HomogeneousIdeal.irrelevant_le_map_of_grade_subset_range _ fun i hi =>
      (hadj i hi).trans
        (SymmetricAlgebra.adjoin_range_subset_range_gradedLift k I.quotientGrading f))
  have _ : IsClosedImmersion φ := Proj.isClosedImmersion_map_gradedLift I.quotientGrading hadj
  have _ : φ.IsOver (Spec (.of k)) := by
    constructor
    rw [HomogeneousIdeal.over_proj_quotientGrading, TauCeti.SymmetricAlgebra.over_eq_projToSpec]
    simpa only [TauCeti.SymmetricAlgebra.projToSpec_def, Proj.toSpecCoeff_def] using
      Proj.map_toSpecCoeff
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (M + 1) → k))
        (SymmetricAlgebra.gradedLift k I.quotientGrading f)
        (HomogeneousIdeal.irrelevant_le_map_of_grade_subset_range _ fun i hi =>
          (hadj i hi).trans
            (SymmetricAlgebra.adjoin_range_subset_range_gradedLift k I.quotientGrading f))
        fun r => SymmetricAlgebra.gradedLift_gradedZeroRingHom_algebraMap k I.quotientGrading f r
  exact Scheme.IsProjectiveOver.of_isClosedImmersion k φ

/-- Graded isomorphism between `Sym_k (k^{M + 1})` and `k[X₀, …, X_M] ⧸ ⊥`. -/
private noncomputable def symEquivQuotientBot (M : ℕ) :
    SymmetricAlgebra k (Fin (M + 1) → k) ≃ₐ[k]
      MvPolynomial (Fin (M + 1)) k ⧸
        (⊥ : HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) k)).toIdeal :=
  (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun k (Fin (M + 1)))).trans
    ((AlgEquiv.quotientBot k (MvPolynomial (Fin (M + 1)) k)).symm.trans
      (Ideal.quotientEquivAlgOfEq k (by simp)))

private theorem symEquivQuotientBot_apply_ι (M : ℕ) (j : Fin (M + 1)) :
    symEquivQuotientBot (k := k) M
        (SymmetricAlgebra.ι k (Fin (M + 1) → k) (Pi.basisFun k (Fin (M + 1)) j)) =
      Ideal.Quotient.mk
        (⊥ : HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) k)).toIdeal (X j) := by
  dsimp [symEquivQuotientBot]
  rw [SymmetricAlgebra.equivMvPolynomial_ι_apply]

private theorem equivMvPolynomial_symm_mem_homogeneousSubmodule {M n : ℕ}
    {p : MvPolynomial (Fin (M + 1)) k} (hp : p.IsHomogeneous n) :
    (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun k (Fin (M + 1)))).symm p ∈
      TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (M + 1) → k) n := by
  let b := Pi.basisFun k (Fin (M + 1))
  let e := SymmetricAlgebra.equivMvPolynomial b
  change e.symm p ∈ _
  have hX : ∀ j : Fin (M + 1), e.symm (X j) = SymmetricAlgebra.ι k (Fin (M + 1) → k) (b j) :=
    fun j => by
      apply e.injective
      rw [e.apply_symm_apply]
      exact (SymmetricAlgebra.equivMvPolynomial_ι_apply b j).symm
  rw [p.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, e.symm.commutes, Finsupp.prod, map_prod]
  simp only [map_pow, hX]
  have hdeg : s.degree = n := by
    rw [Finsupp.degree_eq_weight_one]
    exact hp (mem_support_iff.mp hs)
  have hsum : ∑ i ∈ s.support, s i = n := by
    have hsub : ∑ i ∈ s.support, s i = ∑ i : Fin (M + 1), s i :=
      Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
        simpa [Finsupp.notMem_support_iff] using hi
    rw [hsub]
    simpa [Finsupp.degree_eq_sum, Finsupp.sum_fintype] using hdeg
  have hprod : (∏ i ∈ s.support, SymmetricAlgebra.ι k (Fin (M + 1) → k) (b i) ^ s i) ∈
      TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (M + 1) → k) (∑ i ∈ s.support, s i) := by
    classical
    induction s.support using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      exact SetLike.GradedOne.one_mem
    | @insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have hpow : SymmetricAlgebra.ι k (Fin (M + 1) → k) (b a) ^ s a ∈
          TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (M + 1) → k) (s a) := by
        simpa [smul_eq_mul, mul_one] using SetLike.pow_mem_graded (s a)
          (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule k (Fin (M + 1) → k) (b a))
      exact SetLike.GradedMul.mul_mem hpow ih
  rw [hsum] at hprod
  rw [← Algebra.smul_def]
  exact Submodule.smul_mem _ _ hprod

/-- Canonical isomorphism `Proj (k[X₀, …, X_M] ⧸ ⊥) ≅ Proj (Sym_k (k^{M + 1}))` over `Spec k`. -/
noncomputable def projBotIsoProjSym (M : ℕ) :
    Proj (⊥ : HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) k)).quotientGrading ≅
      Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (M + 1) → k)) := by
  let I : HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) k) := ⊥
  let e := symEquivQuotientBot (k := k) M
  let lin : (Fin (M + 1) → k) →ₗ[k] I.quotientGrading 1 :=
    (Pi.basisFun k (Fin (M + 1))).constr k fun j =>
      ⟨Ideal.Quotient.mk I.toIdeal (X j), I.mk_X_mem_quotientGrading j⟩
  let f : TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (M + 1) → k) →+*ᵍ
      I.quotientGrading :=
    SymmetricAlgebra.gradedLift k I.quotientGrading lin
  have hf_eq : ∀ a, f a = e a := by
    have hEq : SymmetricAlgebra.lift ((I.quotientGrading 1).subtype.comp lin) = e.toAlgHom := by
      apply SymmetricAlgebra.algHom_ext
      apply (Pi.basisFun k (Fin (M + 1))).ext
      intro j
      change SymmetricAlgebra.lift ((I.quotientGrading 1).subtype.comp lin)
          (SymmetricAlgebra.ι k _ (Pi.basisFun k (Fin (M + 1)) j)) =
        e (SymmetricAlgebra.ι k _ (Pi.basisFun k (Fin (M + 1)) j))
      rw [SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply, Submodule.coe_subtype]
      dsimp only [lin]
      rw [Module.Basis.constr_basis]
      exact (symEquivQuotientBot_apply_ι M j).symm
    intro a
    rw [show f a = SymmetricAlgebra.lift ((I.quotientGrading 1).subtype.comp lin) a from
      SymmetricAlgebra.gradedLift_apply k I.quotientGrading lin a]
    exact AlgHom.congr_fun hEq a
  let g : I.quotientGrading →+*ᵍ
      TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (M + 1) → k) :=
    { toRingHom := e.symm.toRingHom
      map_mem := fun {n x} hx => by
        obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
        have heq : e.symm (Ideal.Quotient.mk I.toIdeal p) =
            (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun k (Fin (M + 1)))).symm p := by
          dsimp [e, symEquivQuotientBot, I]
          rfl
        change e.symm (Ideal.Quotient.mk I.toIdeal p) ∈ _
        rw [heq]
        exact equivMvPolynomial_symm_mem_homogeneousSubmodule hp }
  exact Proj.mapIso f g
    (fun x => by rw [hf_eq]; exact e.apply_symm_apply x)
    (fun x => by change e.symm (f x) = x; rw [hf_eq]; exact e.symm_apply_apply x)

theorem projBotIsoProjSym_isOver (M : ℕ) :
    (projBotIsoProjSym (k := k) M).hom.IsOver (Spec (.of k)) := by
  constructor
  dsimp only [projBotIsoProjSym]
  rw [Proj.mapIso_hom, HomogeneousIdeal.over_proj_quotientGrading,
    TauCeti.SymmetricAlgebra.over_eq_projToSpec]
  let I : HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) k) := ⊥
  let lin : (Fin (M + 1) → k) →ₗ[k] I.quotientGrading 1 :=
    (Pi.basisFun k (Fin (M + 1))).constr k fun j =>
      ⟨Ideal.Quotient.mk I.toIdeal (X j), I.mk_X_mem_quotientGrading j⟩
  simpa only [TauCeti.SymmetricAlgebra.projToSpec_def, Proj.toSpecCoeff_def] using
    Proj.map_toSpecCoeff
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin (M + 1) → k))
      (SymmetricAlgebra.gradedLift k I.quotientGrading lin) _
      fun r => SymmetricAlgebra.gradedLift_gradedZeroRingHom_algebraMap k I.quotientGrading lin r

/-- Canonical isomorphism `Proj (k[X₀, X₁] ⧸ ⊥) ≅ projectiveLine k` over `Spec k`. -/
noncomputable def projBotOneIsoProjectiveLine :
    Proj (⊥ : HomogeneousIdeal (homogeneousSubmodule (Fin 2) k)).quotientGrading ≅
      TauCeti.AlgebraicGeometry.projectiveLine k :=
  projBotIsoProjSym 1

theorem projBotOneIsoProjectiveLine_isOver :
    (projBotOneIsoProjectiveLine (k := k)).hom.IsOver (Spec (.of k)) :=
  projBotIsoProjSym_isOver 1

/-- Canonical isomorphism `Proj (k[X₀] ⧸ ⊥) ≅ Spec k` over `Spec k`. -/
noncomputable def projBotZeroIsoSpec :
    Proj (⊥ : HomogeneousIdeal (homogeneousSubmodule (Fin 1) k)).quotientGrading ≅
      Spec (.of k) := by
  let I : HomogeneousIdeal (homogeneousSubmodule (Fin 1) k) := ⊥
  have htop : Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X 0)) = ⊤ :=
    eq_top_iff.mpr (I.iSup_basicOpen_eq_top.symm.le.trans (iSup_le fun i => by
      fin_cases i; exact le_rfl))
  have hU : (Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X 0)) : Scheme.{u}) ≅
      Proj I.quotientGrading :=
    (Proj I.quotientGrading).isoOfEq htop ≪≫ (Proj I.quotientGrading).topIso
  let eRing : Away I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X 0)) ≃ₐ[k] k :=
    (I.awayEquivDehomogenize 0).trans
      ((Ideal.quotientEquivAlgOfEq k (by simp [I])).trans
        ((AlgEquiv.quotientBot k (MvPolynomial (Fin 0) k)).trans
          (MvPolynomial.isEmptyAlgEquiv k (Fin 0))))
  exact hU.symm ≪≫ Proj.basicOpenIsoSpec I.quotientGrading _ (I.mk_X_mem_quotientGrading 0) one_pos
    ≪≫ Scheme.Spec.mapIso eRing.symm.toRingEquiv.toCommRingCatIso.op

theorem projBotZeroIsoSpec_isOver :
    (projBotZeroIsoSpec (k := k)).hom.IsOver (Spec (.of k)) := by
  constructor
  change (projBotZeroIsoSpec (k := k)).hom ≫ 𝟙 (Spec (.of k)) = _
  rw [Category.comp_id]
  let I : HomogeneousIdeal (homogeneousSubmodule (Fin 1) k) := ⊥
  have htop : Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X 0)) = ⊤ :=
    eq_top_iff.mpr (I.iSup_basicOpen_eq_top.symm.le.trans (iSup_le fun i => by
      fin_cases i; exact le_rfl))
  have hepi : Epi (Proj.awayι I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X 0))
      (I.mk_X_mem_quotientGrading 0) one_pos) := by
    have hι : Proj.awayι I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X 0))
        (I.mk_X_mem_quotientGrading 0) one_pos =
        (Proj.basicOpenIsoSpec I.quotientGrading _ (I.mk_X_mem_quotientGrading 0) one_pos).inv ≫
          (Proj.basicOpen I.quotientGrading _).ι :=
      (Proj.basicOpenIsoSpec_inv_ι _ _ _ _).symm
    rw [hι]
    have : IsIso (Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X 0))).ι := by
      rw [htop, ← Scheme.topIso_hom]
      infer_instance
    infer_instance
  rw [← cancel_epi (Proj.awayι I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X 0))
    (I.mk_X_mem_quotientGrading 0) one_pos)]
  rw [HomogeneousIdeal.over_proj_quotientGrading, Proj.awayι_toSpecCoeff]
  dsimp only [projBotZeroIsoSpec]
  have h1 : Proj.awayι I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X 0))
      (I.mk_X_mem_quotientGrading 0) one_pos ≫
      ((Proj I.quotientGrading).isoOfEq htop ≪≫ (Proj I.quotientGrading).topIso).symm.hom =
      (Proj.basicOpenIsoSpec I.quotientGrading _
        (I.mk_X_mem_quotientGrading 0) one_pos).inv := by
    rw [← cancel_mono (Proj.basicOpen I.quotientGrading _).ι]
    simp [Proj.basicOpenIsoSpec_inv_ι]
  rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, ← Category.assoc, h1]
  dsimp only [I]
  rw [Category.assoc, Iso.inv_hom_id_assoc]
  change Spec.map _ = Spec.map _
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  let eRing : Away I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X 0)) ≃ₐ[k] k :=
    (I.awayEquivDehomogenize 0).trans
      ((Ideal.quotientEquivAlgOfEq k (by simp [I])).trans
        ((AlgEquiv.quotientBot k (MvPolynomial (Fin 0) k)).trans
          (MvPolynomial.isEmptyAlgEquiv k (Fin 0))))
  exact eRing.symm.commutes r

/-- Coordinate projection `k[X₀, …, X_{M₂}] →ₐ[k] k[X₀, …, X_{M₁}]` setting `X_i = 0` for
`i > M₁`. -/
noncomputable def projCoordProjHom {M₁ M₂ : ℕ} (_h : M₁ ≤ M₂) :
    MvPolynomial (Fin (M₂ + 1)) k →ₐ[k] MvPolynomial (Fin (M₁ + 1)) k :=
  aeval fun i => if hi : i.val < M₁ + 1 then X ⟨i.val, hi⟩ else 0

@[simp]
theorem projCoordProjHom_X_of_lt {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) (i : Fin (M₂ + 1))
    (hi : i.val < M₁ + 1) :
    projCoordProjHom (k := k) h (X i) = X ⟨i.val, hi⟩ := by
  simp only [projCoordProjHom, aeval_X, hi, ↓reduceDIte]

@[simp]
theorem projCoordProjHom_X_of_ge {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) (i : Fin (M₂ + 1))
    (hi : ¬ i.val < M₁ + 1) :
    projCoordProjHom (k := k) h (X i) = 0 := by
  simp only [projCoordProjHom, aeval_X, hi, ↓reduceDIte]

theorem eval_projCoordProjHom {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) (v : Fin (M₁ + 1) → k)
    (F : MvPolynomial (Fin (M₂ + 1)) k) :
    eval v (projCoordProjHom (k := k) h F) = eval (padVec h v) F := by
  have hcomp : (aeval v).comp (projCoordProjHom (k := k) h) = aeval (padVec h v) := by
    ext i
    by_cases hi : i.val < M₁ + 1
    · simp only [AlgHom.comp_apply, projCoordProjHom_X_of_lt h i hi, aeval_X, padVec_of_lt h v i hi]
    · simp only [AlgHom.comp_apply, projCoordProjHom_X_of_ge h i hi, map_zero, aeval_X,
        padVec_of_ge h v i hi]
  exact AlgHom.congr_fun hcomp F

theorem projCoordProjHom_surjective {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) :
    Function.Surjective (projCoordProjHom (k := k) h) := fun p => by
  refine ⟨rename (fun j : Fin (M₁ + 1) => (⟨j.val, by omega⟩ : Fin (M₂ + 1))) p, ?_⟩
  have hcomp : (projCoordProjHom (k := k) h).comp
      (rename (fun j : Fin (M₁ + 1) => (⟨j.val, by omega⟩ : Fin (M₂ + 1)))) = AlgHom.id k _ := by
    ext j
    simp only [AlgHom.comp_apply, rename_X, AlgHom.id_apply,
      projCoordProjHom_X_of_lt h ⟨j.val, by omega⟩ j.isLt]
  exact AlgHom.congr_fun hcomp p

theorem projCoordProjHom_isHomogeneous {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) {n : ℕ}
    {F : MvPolynomial (Fin (M₂ + 1)) k} (hF : F.IsHomogeneous n) :
    (projCoordProjHom (k := k) h F).IsHomogeneous n := by
  rw [F.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun s hs => ?_
  rw [monomial_eq, map_mul, algHom_C, Finsupp.prod, map_prod]
  simp only [map_pow]
  have hdeg : s.degree = n := by
    rw [Finsupp.degree_eq_weight_one]
    exact hF (mem_support_iff.mp hs)
  have hprod : (∏ i ∈ s.support, projCoordProjHom (k := k) h (X i) ^ s i).IsHomogeneous
      (∑ i ∈ s.support, s i) := by
    refine IsHomogeneous.prod s.support _ (fun i => s i) fun i _ => ?_
    by_cases hi : i.val < M₁ + 1
    · rw [projCoordProjHom_X_of_lt h i hi]
      have hx := (isHomogeneous_X k (⟨i.val, hi⟩ : Fin (M₁ + 1))).pow (s i)
      rwa [one_mul] at hx
    · rw [projCoordProjHom_X_of_ge h i hi]
      rcases eq_or_ne (s i) 0 with h0 | hne
      · simp [h0, isHomogeneous_one]
      · rw [zero_pow hne]
        exact isHomogeneous_zero _ _ _
  have hsum : ∑ i ∈ s.support, s i = n := by
    have hsub : ∑ i ∈ s.support, s i = ∑ i : Fin (M₂ + 1), s i :=
      Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
        simpa [Finsupp.notMem_support_iff] using hi
    rw [hsub]
    simpa [Finsupp.degree_eq_sum, Finsupp.sum_fintype] using hdeg
  rw [hsum] at hprod
  rw [MvPolynomial.algebraMap_eq]
  have hmul := (isHomogeneous_C (Fin (M₁ + 1)) (F.coeff s)).mul hprod
  rwa [zero_add] at hmul

/-- Surjective graded ring map `(k[X₀, …, X_{M₂}] ⧸ I₂) →+*ᵍ (k[X₀, …, X_{M₁}] ⧸ I₁)` induced by
coordinate projection when `projCoordProjHom` maps `I₂` into `I₁`. -/
noncomputable def projCoordGradedHom {M₁ M₂ : ℕ} (h : M₁ ≤ M₂)
    {I₁ : HomogeneousIdeal (homogeneousSubmodule (Fin (M₁ + 1)) k)}
    {I₂ : HomogeneousIdeal (homogeneousSubmodule (Fin (M₂ + 1)) k)}
    (hle : I₂.toIdeal.map (projCoordProjHom (k := k) h) ≤ I₁.toIdeal) :
    I₂.quotientGrading →+*ᵍ I₁.quotientGrading where
  toRingHom := (Ideal.quotientMapₐ I₁.toIdeal (projCoordProjHom (k := k) h)
    (Ideal.map_le_iff_le_comap.mp hle)).toRingHom
  map_mem := fun {n x} hx => by
    obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
    exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ I₁.toIdeal
      (projCoordProjHom_isHomogeneous h hp)

theorem projCoordGradedHom_surjective {M₁ M₂ : ℕ} (h : M₁ ≤ M₂)
    {I₁ : HomogeneousIdeal (homogeneousSubmodule (Fin (M₁ + 1)) k)}
    {I₂ : HomogeneousIdeal (homogeneousSubmodule (Fin (M₂ + 1)) k)}
    (hle : I₂.toIdeal.map (projCoordProjHom (k := k) h) ≤ I₁.toIdeal) :
    Function.Surjective (projCoordGradedHom h hle) := fun y => by
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨p, rfl⟩ := projCoordProjHom_surjective h q
  exact ⟨Ideal.Quotient.mk I₂.toIdeal p, rfl⟩

/-- Coordinate closed immersion `Proj (k[X₀, …, X_{M₁}] ⧸ I₁) ⟶ Proj (k[X₀, …, X_{M₂}] ⧸ I₂)`
over `Spec k`. -/
noncomputable def projCoordMap {M₁ M₂ : ℕ} (h : M₁ ≤ M₂)
    {I₁ : HomogeneousIdeal (homogeneousSubmodule (Fin (M₁ + 1)) k)}
    {I₂ : HomogeneousIdeal (homogeneousSubmodule (Fin (M₂ + 1)) k)}
    (hle : I₂.toIdeal.map (projCoordProjHom (k := k) h) ≤ I₁.toIdeal) :
    Proj I₁.quotientGrading ⟶ Proj I₂.quotientGrading :=
  Proj.map (projCoordGradedHom h hle)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (projCoordGradedHom_surjective h hle))

theorem isClosedImmersion_projCoordMap {M₁ M₂ : ℕ} (h : M₁ ≤ M₂)
    {I₁ : HomogeneousIdeal (homogeneousSubmodule (Fin (M₁ + 1)) k)}
    {I₂ : HomogeneousIdeal (homogeneousSubmodule (Fin (M₂ + 1)) k)}
    (hle : I₂.toIdeal.map (projCoordProjHom (k := k) h) ≤ I₁.toIdeal) :
    IsClosedImmersion (projCoordMap h hle) :=
  Proj.isClosedImmersion_map _ _ (projCoordGradedHom_surjective h hle)

theorem isOver_projCoordMap {M₁ M₂ : ℕ} (h : M₁ ≤ M₂)
    {I₁ : HomogeneousIdeal (homogeneousSubmodule (Fin (M₁ + 1)) k)}
    {I₂ : HomogeneousIdeal (homogeneousSubmodule (Fin (M₂ + 1)) k)}
    (hle : I₂.toIdeal.map (projCoordProjHom (k := k) h) ≤ I₁.toIdeal) :
    (projCoordMap h hle).IsOver (Spec (.of k)) := by
  constructor
  dsimp only [projCoordMap]
  rw [HomogeneousIdeal.over_proj_quotientGrading, HomogeneousIdeal.over_proj_quotientGrading]
  refine Proj.map_toSpecCoeff _ _ _ fun r => Subtype.ext ?_
  change Ideal.quotientMapₐ I₁.toIdeal (projCoordProjHom (k := k) h)
      (Ideal.map_le_iff_le_comap.mp hle) (algebraMap k _ r) = algebraMap k _ r
  exact AlgHom.commutes _ r

/-- Evaluation ring hom `(k[X₀, …, X_M] ⧸ I) →ₐ[k] k` at a zero `v` of `I`. -/
private noncomputable def evalQuotient {M : ℕ}
    (I : HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) k))
    (v : Fin (M + 1) → k) (hvI : ∀ F ∈ I.toIdeal, eval v F = 0) :
    MvPolynomial (Fin (M + 1)) k ⧸ I.toIdeal →ₐ[k] k :=
  Ideal.Quotient.liftₐ I.toIdeal (aeval v) fun F hF => hvI F hF

private theorem evalQuotient_mk {M : ℕ}
    (I : HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) k))
    (v : Fin (M + 1) → k) (hvI : ∀ F ∈ I.toIdeal, eval v F = 0)
    (p : MvPolynomial (Fin (M + 1)) k) :
    evalQuotient I v hvI (Ideal.Quotient.mk I.toIdeal p) = eval v p :=
  rfl

private theorem evalQuotient_mk_X {M : ℕ}
    (I : HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) k))
    (v : Fin (M + 1) → k) (hvI : ∀ F ∈ I.toIdeal, eval v F = 0) (i : Fin (M + 1)) :
    evalQuotient I v hvI (Ideal.Quotient.mk I.toIdeal (X i)) = v i := by
  rw [evalQuotient_mk, eval_X]

private theorem evalQuotient_isUnit_mk_X {M : ℕ}
    (I : HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) k))
    (v : Fin (M + 1) → k) (hvI : ∀ F ∈ I.toIdeal, eval v F = 0)
    (i : Fin (M + 1)) (hvi : v i ≠ 0) :
    IsUnit ((evalQuotient I v hvI).toRingHom (Ideal.Quotient.mk I.toIdeal (X i))) := by
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, evalQuotient_mk_X]
  exact isUnit_iff_ne_zero.mpr hvi

private theorem evalQuotient_isUnit_mk_X_unit {M : ℕ}
    (I : HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) k))
    (v : Fin (M + 1) → k) (hvI : ∀ F ∈ I.toIdeal, eval v F = 0)
    (i : Fin (M + 1)) (hvi : v i ≠ 0) :
    ((evalQuotient_isUnit_mk_X I v hvI i hvi).unit : k) = v i := by
  rw [IsUnit.unit_spec, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, evalQuotient_mk_X]

private theorem projPt_exists_rep_ne_zero {M : ℕ} (P : ProjPt k M) :
    ∃ (v : Fin (M + 1) → k) (hv : v ≠ 0) (i : Fin (M + 1)), P = ProjPt.mk v hv ∧ v i ≠ 0 := by
  obtain ⟨v, hv, hP⟩ := P.exists_rep
  have hi : ∃ i, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  obtain ⟨i, hi⟩ := hi
  exact ⟨v, hv, i, hP, hi⟩

/-- Forward map from vanishing projective points to `Spec k`-sections of `Proj I.quotientGrading`.
-/
private noncomputable def projPtToSection {M : ℕ}
    (I : HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) k))
    (P : {P : ProjPt k M // P.Vanishes I}) :
    {f : Spec (.of k) ⟶ Proj I.quotientGrading // f.IsOver (Spec (.of k))} := by
  let hrep := projPt_exists_rep_ne_zero P.val
  let v := hrep.choose
  let hv := hrep.choose_spec.choose
  let i := hrep.choose_spec.choose_spec.choose
  have hP : P.val = ProjPt.mk v hv := hrep.choose_spec.choose_spec.choose_spec.1
  have hvi : v i ≠ 0 := hrep.choose_spec.choose_spec.choose_spec.2
  have hvI : ∀ F ∈ I.toIdeal, eval v F = 0 := by
    have := P.property
    rw [hP, ProjPt.vanishes_mk] at this
    exact this
  let φ := evalQuotient I v hvI
  have hu : IsUnit (φ.toRingHom (Ideal.Quotient.mk I.toIdeal (X i))) :=
    evalQuotient_isUnit_mk_X I v hvI i hvi
  refine ⟨Spec.map (CommRingCat.ofHom (Away.lift I.quotientGrading φ.toRingHom hu)) ≫
    Proj.awayι I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X i))
      (I.mk_X_mem_quotientGrading i) one_pos, ?_⟩
  constructor
  change _ = 𝟙 (Spec (.of k))
  rw [HomogeneousIdeal.over_proj_quotientGrading, Category.assoc, Proj.awayι_toSpecCoeff,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hring : (Away.lift I.quotientGrading φ.toRingHom hu).comp (algebraMap k _) =
      RingHom.id k := by
    ext r
    simp only [RingHom.comp_apply, RingHom.id_apply]
    refine (Away.lift_algebraMap _ _ (algebraMap k (I.quotientGrading 0) r)).trans ?_
    change φ (algebraMap k _ r) = r
    exact φ.commutes r
  rw [hring]
  exact Spec.map_id _

private theorem projPtToSection_eq_chart {M : ℕ}
    (I : HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) k))
    (v : Fin (M + 1) → k) (hv : v ≠ 0) (hvI : ∀ F ∈ I.toIdeal, eval v F = 0)
    (i : Fin (M + 1)) (hvi : v i ≠ 0) :
    (projPtToSection I ⟨ProjPt.mk v hv, (ProjPt.vanishes_mk I v hv).mpr hvI⟩).val =
      Spec.map (CommRingCat.ofHom
        (Away.lift I.quotientGrading (evalQuotient I v hvI).toRingHom
          (evalQuotient_isUnit_mk_X I v hvI i hvi))) ≫
        Proj.awayι I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X i))
          (I.mk_X_mem_quotientGrading i) one_pos := by
  dsimp only [projPtToSection]
  set hrep := projPt_exists_rep_ne_zero (ProjPt.mk v hv)
  set w := hrep.choose
  set hw := hrep.choose_spec.choose
  set j := hrep.choose_spec.choose_spec.choose
  have hP : ProjPt.mk v hv = ProjPt.mk w hw := hrep.choose_spec.choose_spec.choose_spec.1
  have hwj : w j ≠ 0 := hrep.choose_spec.choose_spec.choose_spec.2
  obtain ⟨c, hc⟩ := (ProjPt.mk_eq_mk_iff hv hw).mp hP
  have hwi : w i ≠ 0 := fun h0 => hvi (by
    rw [hc i]; change (c : k) * w i = 0; rw [h0, mul_zero])
  have hwI : ∀ F ∈ I.toIdeal, eval w F = 0 := fun F hF => by
    have hvan : (ProjPt.mk w hw).Vanishes I := hP ▸ (ProjPt.vanishes_mk I v hv).mpr hvI
    exact (ProjPt.vanishes_mk I w hw).mp hvan F hF
  have hu_wj := evalQuotient_isUnit_mk_X I w hwI j hwj
  have hu_wi := evalQuotient_isUnit_mk_X I w hwI i hwi
  have hchart := Proj.SpecMap_awayLift_awayι_eq (evalQuotient I w hwI).toRingHom
    (I.mk_X_mem_quotientGrading j) one_pos (I.mk_X_mem_quotientGrading i) one_pos hu_wj hu_wi
  refine hchart.trans ?_
  congr 3
  refine Away.lift_eq_of_forall_mem _ _ c⁻¹ (fun n a ha => ?_) (I.mk_X_mem_quotientGrading i) _ _
  obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp ha
  change eval w p = ((c⁻¹ : kˣ) : k) ^ n * eval v p
  have hw_eq : w = ((c⁻¹ : kˣ) : k) • v := funext fun t => by
    have ht := hc t
    change v t = (c : k) * w t at ht
    simp [ht]
  rw [hw_eq, hp.eval_smul _ v]

private theorem projPtToSection_injective {M : ℕ}
    (I : HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) k)) :
    Function.Injective (projPtToSection I) := by
  rintro ⟨P₁, hP₁⟩ ⟨P₂, hP₂⟩ hEq
  obtain ⟨v₁, hv₁, rfl⟩ := P₁.exists_rep
  obtain ⟨v₂, hv₂, rfl⟩ := P₂.exists_rep
  have hv₁I : ∀ F ∈ I.toIdeal, eval v₁ F = 0 := (ProjPt.vanishes_mk I v₁ hv₁).mp hP₁
  have hv₂I : ∀ F ∈ I.toIdeal, eval v₂ F = 0 := (ProjPt.vanishes_mk I v₂ hv₂).mp hP₂
  have hi : ∃ i, v₁ i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv₁ (funext h)
  obtain ⟨i, hvi⟩ := hi
  have hf1 := projPtToSection_eq_chart I v₁ hv₁ hv₁I i hvi
  have hfEq : (projPtToSection I ⟨ProjPt.mk v₁ hv₁, hP₁⟩).val =
      (projPtToSection I ⟨ProjPt.mk v₂ hv₂, hP₂⟩).val := congrArg Subtype.val hEq
  let pt : Spec (.of k) := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum k)
  have hpt : (projPtToSection I ⟨ProjPt.mk v₁ hv₁, hP₁⟩).val pt ∈
      Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X i)) := by
    rw [hf1,
      ← Proj.opensRange_awayι I.quotientGrading _ (I.mk_X_mem_quotientGrading i) one_pos]
    exact ⟨_, (Scheme.Hom.comp_apply _ _ pt).symm⟩
  have hv₂i : v₂ i ≠ 0 := by
    have hj : ∃ j, v₂ j ≠ 0 := by
      by_contra h
      push Not at h
      exact hv₂ (funext h)
    obtain ⟨j, hv₂j⟩ := hj
    rw [hfEq, projPtToSection_eq_chart I v₂ hv₂ hv₂I j hv₂j] at hpt
    have hpre : pt ∈
        (Spec.map (CommRingCat.ofHom (Away.lift I.quotientGrading
          (evalQuotient I v₂ hv₂I).toRingHom
          (evalQuotient_isUnit_mk_X I v₂ hv₂I j hv₂j))) ≫
          Proj.awayι I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X j))
            (I.mk_X_mem_quotientGrading j) one_pos) ⁻¹ᵁ
          Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X i)) := hpt
    rw [Scheme.Hom.comp_preimage,
      Proj.awayι_preimage_basicOpen I.quotientGrading (I.mk_X_mem_quotientGrading j) one_pos
        (I.mk_X_mem_quotientGrading i) one_pos,
      SpecMap_preimage_basicOpen] at hpre
    have hne : Away.lift I.quotientGrading (evalQuotient I v₂ hv₂I).toRingHom
        (evalQuotient_isUnit_mk_X I v₂ hv₂I j hv₂j)
        (Away.isLocalizationElem (I.mk_X_mem_quotientGrading j)
          (I.mk_X_mem_quotientGrading i)) ≠ 0 := by
      have hm := (PrimeSpectrum.mem_basicOpen _ pt).mp hpre
      simpa [pt, Ideal.mem_bot] using hm
    intro h0
    apply hne
    change Away.lift I.quotientGrading (evalQuotient I v₂ hv₂I).toRingHom
      (evalQuotient_isUnit_mk_X I v₂ hv₂I j hv₂j)
      (Away.mk I.quotientGrading (I.mk_X_mem_quotientGrading j) 1
        (Ideal.Quotient.mk I.toIdeal (X i) ^ 1) _) = 0
    rw [Away.lift_mk, pow_one]
    have hX : (evalQuotient I v₂ hv₂I).toRingHom (Ideal.Quotient.mk I.toIdeal (X i)) = 0 := by
      simpa [evalQuotient_mk_X] using h0
    rw [hX, zero_mul]
  rw [hf1, projPtToSection_eq_chart I v₂ hv₂ hv₂I i hv₂i] at hfEq
  have hSpec : Spec.map (CommRingCat.ofHom (Away.lift I.quotientGrading
        (evalQuotient I v₁ hv₁I).toRingHom (evalQuotient_isUnit_mk_X I v₁ hv₁I i hvi))) =
      Spec.map (CommRingCat.ofHom (Away.lift I.quotientGrading
        (evalQuotient I v₂ hv₂I).toRingHom (evalQuotient_isUnit_mk_X I v₂ hv₂I i hv₂i))) :=
    (cancel_mono (Proj.awayι I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X i))
      (I.mk_X_mem_quotientGrading i) one_pos)).mp hfEq
  have hRing : Away.lift I.quotientGrading (evalQuotient I v₁ hv₁I).toRingHom
        (evalQuotient_isUnit_mk_X I v₁ hv₁I i hvi) =
      Away.lift I.quotientGrading (evalQuotient I v₂ hv₂I).toRingHom
        (evalQuotient_isUnit_mk_X I v₂ hv₂I i hv₂i) := by
    have h := Spec.map_injective hSpec
    exact congrArg CommRingCat.Hom.hom h
  apply Subtype.ext
  rw [ProjPt.mk_eq_mk_iff]
  refine ⟨Units.mk0 (v₁ i) hvi * (Units.mk0 (v₂ i) hv₂i)⁻¹, fun j => ?_⟩
  have hj := RingHom.congr_fun hRing
    (Away.mk I.quotientGrading (I.mk_X_mem_quotientGrading i) 1
      (Ideal.Quotient.mk I.toIdeal (X j)) (by simpa using I.mk_X_mem_quotientGrading j))
  rw [Away.lift_mk, Away.lift_mk] at hj
  simp only [pow_one, Units.val_inv_eq_inv_val] at hj
  have hX1 : (evalQuotient I v₁ hv₁I).toRingHom (Ideal.Quotient.mk I.toIdeal (X j)) = v₁ j :=
    evalQuotient_mk_X I v₁ hv₁I j
  have hX2 : (evalQuotient I v₂ hv₂I).toRingHom (Ideal.Quotient.mk I.toIdeal (X j)) = v₂ j :=
    evalQuotient_mk_X I v₂ hv₂I j
  rw [evalQuotient_isUnit_mk_X_unit I v₁ hv₁I i hvi,
    evalQuotient_isUnit_mk_X_unit I v₂ hv₂I i hv₂i, hX1, hX2] at hj
  simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
  field_simp [hvi, hv₂i] at hj ⊢
  linear_combination hj

private theorem projPtToSection_surjective {M : ℕ}
    (I : HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) k)) :
    Function.Surjective (projPtToSection I) := by
  rintro ⟨f, hf⟩
  let pt : Spec (.of k) := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum k)
  have hcov : f pt ∈ ⨆ i, Proj.basicOpen I.quotientGrading
      (Ideal.Quotient.mk I.toIdeal (X i)) := by
    rw [I.iSup_basicOpen_eq_top]
    trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hcov
  have hrange : Set.range f ⊆ Set.range (Proj.awayι I.quotientGrading
      (Ideal.Quotient.mk I.toIdeal (X i)) (I.mk_X_mem_quotientGrading i) one_pos) := by
    rintro _ ⟨x, rfl⟩
    have hx : x = pt := Subsingleton.elim x pt
    rw [hx]
    have hmem : f pt ∈ (Proj.awayι I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X i))
        (I.mk_X_mem_quotientGrading i) one_pos).opensRange := by
      rw [Proj.opensRange_awayι]
      exact hi
    exact hmem
  let g : Spec (.of k) ⟶
      Spec (.of (Away I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X i)))) :=
    IsOpenImmersion.lift (Proj.awayι I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X i))
      (I.mk_X_mem_quotientGrading i) one_pos) f hrange
  have hg : g ≫ Proj.awayι I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X i))
      (I.mk_X_mem_quotientGrading i) one_pos = f :=
    IsOpenImmersion.lift_fac _ _ _
  obtain ⟨ψCat, hψCat⟩ := Spec.map_surjective g
  let ψ : Away I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X i)) →+* k := ψCat.hom
  have hψ_alg : ∀ r : k, ψ (algebraMap k _ r) = r := fun r => by
    have hspec : Spec.map (CommRingCat.ofHom (ψ.comp (algebraMap k _))) = 𝟙 (Spec (.of k)) := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp,
        show CommRingCat.ofHom ψ = ψCat from rfl, hψCat,
        ← Proj.awayι_toSpecCoeff I.quotientGrading (I.mk_X_mem_quotientGrading i) one_pos,
        ← Category.assoc, hg, ← HomogeneousIdeal.over_proj_quotientGrading, hf.comp_over]
      rfl
    have hhom : CommRingCat.ofHom (ψ.comp (algebraMap k _)) = 𝟙 (CommRingCat.of k) :=
      Spec.map_injective (hspec.trans (Spec.map_id _).symm)
    exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom hhom) r
  let ψₐ : Away I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X i)) →ₐ[k] k :=
    { ψ with commutes' := hψ_alg }
  let ψ' := ψₐ.comp (I.awayEquivDehomogenize i).symm.toAlgHom
  let v : Fin (M + 1) → k := i.insertNth 1 fun j => ψ' (Ideal.Quotient.mk _ (X j))
  have hvi : v i ≠ 0 := by simp [v]
  have hv : v ≠ 0 := fun h => hvi (congrFun h i)
  have hvI : ∀ F ∈ I.toIdeal, eval v F = 0 := fun F hF => by
    have h1 : eval v F = eval (fun j => ψ' (Ideal.Quotient.mk _ (X j)))
        (TauCeti.dehomogenize i F) := (TauCeti.eval_dehomogenize i F _).symm
    rw [h1]
    have h2 : aeval (fun j => ψ' (Ideal.Quotient.mk _ (X j))) =
        ψ'.comp (Ideal.Quotient.mkₐ k _) := by
      ext j; simp
    change aeval (fun j => ψ' (Ideal.Quotient.mk _ (X j))) (TauCeti.dehomogenize i F) = 0
    have hmem : TauCeti.dehomogenize i F ∈
        I.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := k) i)) :=
      Ideal.mem_map_of_mem (RingHomClass.toRingHom (TauCeti.dehomogenize (R := k) i)) hF
    rw [h2, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
  refine ⟨⟨ProjPt.mk v hv, (ProjPt.vanishes_mk I v hv).mpr hvI⟩, Subtype.ext ?_⟩
  change (projPtToSection I ⟨ProjPt.mk v hv, (ProjPt.vanishes_mk I v hv).mpr hvI⟩).val = f
  rw [projPtToSection_eq_chart I v hv hvI i hvi, ← hg, ← hψCat]
  congr 2
  ext z
  obtain ⟨w, rfl⟩ := (I.awayEquivDehomogenize i).symm.surjective z
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective w
  have hL : (Away.lift I.quotientGrading (evalQuotient I v hvI).toRingHom
      (evalQuotient_isUnit_mk_X I v hvI i hvi)).comp
      ((I.awayEquivDehomogenize i).symm.toRingHom.comp (Ideal.Quotient.mk _)) =
      ψ.comp ((I.awayEquivDehomogenize i).symm.toRingHom.comp (Ideal.Quotient.mk _)) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun j => ?_
    · change Away.lift I.quotientGrading (evalQuotient I v hvI).toRingHom _
          ((I.awayEquivDehomogenize i).symm (Ideal.Quotient.mk _ (C r))) =
        ψ ((I.awayEquivDehomogenize i).symm (Ideal.Quotient.mk _ (C r)))
      have hC : (I.awayEquivDehomogenize i).symm (Ideal.Quotient.mk _ (C r)) =
          algebraMap k _ r := by
        change (I.awayEquivDehomogenize i).symm (algebraMap k _ r) = _
        exact (I.awayEquivDehomogenize i).symm.commutes r
      rw [hC, hψ_alg]
      refine (Away.lift_algebraMap _ _ (algebraMap k (I.quotientGrading 0) r)).trans ?_
      exact (evalQuotient I v hvI).commutes r
    · change Away.lift I.quotientGrading (evalQuotient I v hvI).toRingHom _
          ((I.awayEquivDehomogenize i).symm (Ideal.Quotient.mk _ (X j))) =
        ψ' (Ideal.Quotient.mk _ (X j))
      rw [I.awayEquivDehomogenize_symm_mk_X, Away.lift_mk, pow_one, Units.val_inv_eq_inv_val]
      have hX : (evalQuotient I v hvI).toRingHom
          (Ideal.Quotient.mk I.toIdeal (X (i.succAbove j))) = v (i.succAbove j) :=
        evalQuotient_mk_X I v hvI (i.succAbove j)
      rw [evalQuotient_isUnit_mk_X_unit I v hvI i hvi, hX]
      simp [v]
  exact RingHom.congr_fun hL p

/-- Explicit bijection between `Spec k`-sections of `Proj (k[X₀, …, X_M] ⧸ I)` and projective
`k`-points in `ℙ^M(k)` where `I` vanishes. -/
noncomputable def projKPointsEquiv {M : ℕ}
    (I : HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) k)) :
    {f : Spec (.of k) ⟶ Proj I.quotientGrading // f.IsOver (Spec (.of k))} ≃
      {P : ProjPt k M // P.Vanishes I} :=
  (Equiv.ofBijective (projPtToSection I)
    ⟨projPtToSection_injective I, projPtToSection_surjective I⟩).symm

private theorem specMap_awayLift_comp_projMap {M₁ M₂ : ℕ}
    {I₁ : HomogeneousIdeal (homogeneousSubmodule (Fin (M₁ + 1)) k)}
    {I₂ : HomogeneousIdeal (homogeneousSubmodule (Fin (M₂ + 1)) k)}
    (f : GradedRingHom I₂.quotientGrading I₁.quotientGrading)
    (hf : HomogeneousIdeal.irrelevant I₁.quotientGrading ≤
      HomogeneousIdeal.map f (HomogeneousIdeal.irrelevant I₂.quotientGrading))
    (φ₁ : MvPolynomial (Fin (M₁ + 1)) k ⧸ I₁.toIdeal →+* k)
    (φ₂ : MvPolynomial (Fin (M₂ + 1)) k ⧸ I₂.toIdeal →+* k)
    (hφ : ∀ a, φ₁ (f a) = φ₂ a)
    (x : MvPolynomial (Fin (M₂ + 1)) k ⧸ I₂.toIdeal) (hx : x ∈ I₂.quotientGrading 1)
    (y : MvPolynomial (Fin (M₁ + 1)) k ⧸ I₁.toIdeal) (hy : y ∈ I₁.quotientGrading 1)
    (hxy : f x = y) (hu₁ : IsUnit (φ₁ y)) (hu₂ : IsUnit (φ₂ x)) :
    (Spec.map (CommRingCat.ofHom (Away.lift I₁.quotientGrading φ₁ hu₁)) ≫
      Proj.awayι I₁.quotientGrading y hy one_pos) ≫ Proj.map f hf =
    Spec.map (CommRingCat.ofHom (Away.lift I₂.quotientGrading φ₂ hu₂)) ≫
      Proj.awayι I₂.quotientGrading x hx one_pos := by
  subst hxy
  rw [Category.assoc, Proj.awayι_comp_map f hf one_pos x hx, ← Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  congr 3
  ext z
  obtain ⟨m, a, ha, rfl⟩ := Away.mk_surjective I₂.quotientGrading hx z
  rw [RingHom.comp_apply, Away.map_mk, Away.lift_mk, Away.lift_mk, hφ a]
  congr 2
  have hu_eq : hu₁.unit = hu₂.unit := Units.ext (by simp [hφ x])
  rw [hu_eq]

theorem projKPointsEquiv_comp_projCoordMap {M₁ M₂ : ℕ} (h : M₁ ≤ M₂)
    {I₁ : HomogeneousIdeal (homogeneousSubmodule (Fin (M₁ + 1)) k)}
    {I₂ : HomogeneousIdeal (homogeneousSubmodule (Fin (M₂ + 1)) k)}
    (hle : I₂.toIdeal.map (projCoordProjHom (k := k) h) ≤ I₁.toIdeal)
    (f : {f : Spec (.of k) ⟶ Proj I₁.quotientGrading // f.IsOver (Spec (.of k))}) :
    (projKPointsEquiv I₂ ⟨f.val ≫ projCoordMap h hle,
      ⟨by rw [Category.assoc, (isOver_projCoordMap h hle).comp_over, f.property.comp_over]⟩⟩).val =
      ProjPt.embed h (projKPointsEquiv I₁ f).val := by
  obtain ⟨⟨P, hP⟩, rfl⟩ := (projKPointsEquiv I₁).symm.surjective f
  rw [Equiv.apply_symm_apply]
  obtain ⟨v, hv, rfl⟩ := P.exists_rep
  have hvI : ∀ F ∈ I₁.toIdeal, eval v F = 0 := (ProjPt.vanishes_mk I₁ v hv).mp hP
  have hi : ∃ i, v i ≠ 0 := by
    by_contra h0; push Not at h0; exact hv (funext h0)
  obtain ⟨i, hvi⟩ := hi
  have hv₂I : ∀ F ∈ I₂.toIdeal, eval (padVec h v) F = 0 := fun F hF => by
    rw [← eval_projCoordProjHom h v F]
    exact hvI _ (hle (Ideal.mem_map_of_mem _ hF))
  have hP2 : (ProjPt.embed h (ProjPt.mk v hv)).Vanishes I₂ := by
    rw [ProjPt.embed_mk, ProjPt.vanishes_mk]
    exact hv₂I
  suffices hEq : (⟨((projKPointsEquiv I₁).symm ⟨ProjPt.mk v hv, hP⟩).val ≫ projCoordMap h hle,
      ⟨by rw [Category.assoc, (isOver_projCoordMap h hle).comp_over,
        ((projKPointsEquiv I₁).symm ⟨ProjPt.mk v hv, hP⟩).property.comp_over]⟩⟩ :
      {g : Spec (.of k) ⟶ Proj I₂.quotientGrading // g.IsOver (Spec (.of k))}) =
      (projKPointsEquiv I₂).symm ⟨ProjPt.embed h (ProjPt.mk v hv), hP2⟩ by
    rw [hEq, Equiv.apply_symm_apply]
  apply Subtype.ext
  change (projPtToSection I₁ ⟨ProjPt.mk v hv, hP⟩).val ≫ projCoordMap h hle =
    (projPtToSection I₂ ⟨ProjPt.mk (padVec h v) (padVec_ne_zero h hv), hP2⟩).val
  let i₂ : Fin (M₂ + 1) := ⟨i.val, by omega⟩
  have hvi₂ : padVec h v i₂ ≠ 0 := by simpa [i₂, padVec, i.isLt] using hvi
  rw [projPtToSection_eq_chart I₁ v hv hvI i hvi,
    projPtToSection_eq_chart I₂ (padVec h v) (padVec_ne_zero h hv) hv₂I i₂ hvi₂]
  have hmap_X : projCoordGradedHom h hle (Ideal.Quotient.mk I₂.toIdeal (X i₂)) =
      Ideal.Quotient.mk I₁.toIdeal (X i) := by
    change Ideal.Quotient.mk I₁.toIdeal (projCoordProjHom (k := k) h (X i₂)) = _
    simp [i₂, i.isLt]
  have hφ : ∀ a : MvPolynomial (Fin (M₂ + 1)) k ⧸ I₂.toIdeal,
      (evalQuotient I₁ v hvI).toRingHom (projCoordGradedHom h hle a) =
        (evalQuotient I₂ (padVec h v) hv₂I).toRingHom a := fun a => by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact eval_projCoordProjHom h v p
  exact specMap_awayLift_comp_projMap (projCoordGradedHom h hle)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (projCoordGradedHom_surjective h hle))
    (evalQuotient I₁ v hvI).toRingHom (evalQuotient I₂ (padVec h v) hv₂I).toRingHom hφ
    (Ideal.Quotient.mk I₂.toIdeal (X i₂)) (I₂.mk_X_mem_quotientGrading i₂)
    (Ideal.Quotient.mk I₁.toIdeal (X i)) (I₁.mk_X_mem_quotientGrading i) hmap_X
    (evalQuotient_isUnit_mk_X I₁ v hvI i hvi)
    (evalQuotient_isUnit_mk_X I₂ (padVec h v) hv₂I i₂ hvi₂)

/-- `Proj (k[X₀, …, X_M] ⧸ ⊥)` is projective over `k`, normal, Cohen–Macaulay, integral, and of
topological Krull dimension `M`. -/
theorem projBot_properties (M : ℕ) :
    let I : HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) k) := ⊥
    (Proj I.quotientGrading).IsProjectiveOver k ∧
      TauCeti.AlgebraicGeometry.IsNormalScheme (Proj I.quotientGrading) ∧
      (Proj I.quotientGrading).IsCohenMacaulay ∧
      IsIntegral (Proj I.quotientGrading) ∧
      topologicalKrullDim (Proj I.quotientGrading) = (M : WithBot ℕ∞) := by
  intro I
  have hproj : (Proj I.quotientGrading).IsProjectiveOver k := isProjectiveOver_projQuotient I
  have hreg_chart : ∀ i : Fin (M + 1),
      IsRegularRing (Away I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X i))) := by
    intro i
    let e : Away I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X i)) ≃+*
        MvPolynomial (Fin M) k :=
      (I.awayEquivDehomogenize i).toRingEquiv.trans
        ((Ideal.quotientEquivAlgOfEq k (by simp [I])).toRingEquiv.trans
          (RingEquiv.quotientBot (MvPolynomial (Fin M) k)))
    exact IsRegularRing.of_ringEquiv e.symm
  let U : Fin (M + 1) → (Proj I.quotientGrading).Opens :=
    fun i => Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X i))
  have hcov : TopologicalSpace.IsOpenCover U := I.iSup_basicOpen_eq_top
  let 𝒰 := (Proj I.quotientGrading).openCoverOfIsOpenCover U hcov
  have hnorm : TauCeti.AlgebraicGeometry.IsNormalScheme (Proj I.quotientGrading) := by
    rw [TauCeti.AlgebraicGeometry.isNormalScheme_iff_openCover 𝒰]
    intro i
    have _ := hreg_chart i
    have _ : TauCeti.AlgebraicGeometry.IsNormalScheme (Spec (.of
        (Away I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X i))))) := by
      rw [TauCeti.AlgebraicGeometry.isNormalScheme_Spec_iff_forall_localization]
      intro p _
      have _ : IsRegularLocalRing (Localization.AtPrime p) :=
        IsRegularRing.isRegularLocalRing_localization p
      exact ⟨inferInstance, inferInstance⟩
    let eOpen := Proj.basicOpenIsoSpec I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X i))
      (I.mk_X_mem_quotientGrading i) one_pos
    exact @TauCeti.AlgebraicGeometry.IsNormalScheme.of_isOpenImmersion _ _ eOpen.hom
      (IsOpenImmersion.of_isIso eOpen.hom) _
  have hcm : (Proj I.quotientGrading).IsCohenMacaulay := by
    rw [Scheme.isCohenMacaulay_iff_openCover 𝒰]
    intro i
    have _ := hreg_chart i
    have hcmRing : TauCeti.Ring.IsCohenMacaulay
        (Away I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X i))) :=
      TauCeti.Ring.isCohenMacaulay_iff_forall_localization.mpr fun p _ => by
        have _ : IsRegularLocalRing (Localization.AtPrime p) :=
          IsRegularRing.isRegularLocalRing_localization p
        exact TauCeti.IsRegularLocalRing.isCohenMacaulay
    have _ : (Spec (.of
        (Away I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X i))))).IsCohenMacaulay :=
      (Scheme.isCohenMacaulay_Spec_iff _).mpr hcmRing
    let eOpen := Proj.basicOpenIsoSpec I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X i))
      (I.mk_X_mem_quotientGrading i) one_pos
    exact @Scheme.IsCohenMacaulay.of_isOpenImmersion _ _ eOpen.hom
      (IsOpenImmersion.of_isIso eOpen.hom) _
  have hint : IsIntegral (Proj I.quotientGrading) := by
    let eS : MvPolynomial (Fin (M + 1)) k ⧸ I.toIdeal ≃+* MvPolynomial (Fin (M + 1)) k :=
      (Ideal.quotientEquivAlgOfEq k (by simp [I])).toRingEquiv.trans
        (RingEquiv.quotientBot (MvPolynomial (Fin (M + 1)) k))
    have _ : IsDomain (MvPolynomial (Fin (M + 1)) k ⧸ I.toIdeal) :=
      eS.toMulEquiv.isDomain (MvPolynomial (Fin (M + 1)) k)
    refine Proj.isIntegral_of_isDomain I.quotientGrading fun h => ?_
    have hx : Ideal.Quotient.mk I.toIdeal (X (0 : Fin (M + 1))) ∈
        HomogeneousIdeal.irrelevant I.quotientGrading := by
      rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
        DirectSum.decompose_of_mem_ne _ (I.mk_X_mem_quotientGrading 0) one_ne_zero]
    have hx0 : Ideal.Quotient.mk I.toIdeal (X (0 : Fin (M + 1))) = 0 := by
      have hx' : Ideal.Quotient.mk I.toIdeal (X (0 : Fin (M + 1))) ∈
          (⊥ : HomogeneousIdeal I.quotientGrading).toIdeal := h ▸ hx
      simpa [HomogeneousIdeal.toIdeal_bot] using hx'
    exact MvPolynomial.X_ne_zero (0 : Fin (M + 1))
      (Ideal.mem_bot.mp ((Ideal.Quotient.eq_zero_iff_mem.mp hx0) :
        X (0 : Fin (M + 1)) ∈ (⊥ : Ideal (MvPolynomial (Fin (M + 1)) k))))
  have hdim : topologicalKrullDim (Proj I.quotientGrading) = (M : WithBot ℕ∞) := by
    apply le_antisymm
    · have h1 := Proj.topologicalKrullDim_add_one_le_ringKrullDim I.quotientGrading
      let eS : MvPolynomial (Fin (M + 1)) k ⧸ I.toIdeal ≃+* MvPolynomial (Fin (M + 1)) k :=
        (Ideal.quotientEquivAlgOfEq k (by simp [I])).toRingEquiv.trans
          (RingEquiv.quotientBot (MvPolynomial (Fin (M + 1)) k))
      have hring : ringKrullDim (MvPolynomial (Fin (M + 1)) k ⧸ I.toIdeal) =
          ((M + 1 : ℕ) : WithBot ℕ∞) := by
        rw [ringKrullDim_eq_of_ringEquiv eS,
          MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
          zero_add, Nat.card_fin]
      rw [hring] at h1
      cases hd : topologicalKrullDim (Proj I.quotientGrading) with
      | bot => exact bot_le
      | coe d =>
        rw [hd] at h1
        have h1' : d + 1 ≤ (M : ℕ∞) + 1 := by exact_mod_cast h1
        have hle : d ≤ M := by
          cases d with
          | top => simp at h1'
          | coe n =>
            have hlt : n + 1 ≤ M + 1 :=
              ENat.natCast_le_natCast.mp (by simpa [← Nat.cast_add] using h1')
            exact_mod_cast Nat.le_of_add_le_add_right hlt
        exact WithBot.coe_le_coe.mpr hle
    · let e : Away I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X 0)) ≃+*
          MvPolynomial (Fin M) k :=
        (I.awayEquivDehomogenize 0).toRingEquiv.trans
          ((Ideal.quotientEquivAlgOfEq k (by simp [I])).toRingEquiv.trans
            (RingEquiv.quotientBot (MvPolynomial (Fin M) k)))
      have hopen : IsOpenImmersion (Proj.awayι I.quotientGrading
          (Ideal.Quotient.mk I.toIdeal (X 0)) (I.mk_X_mem_quotientGrading 0) one_pos) :=
        inferInstance
      have hle := hopen.base_open.isInducing.topologicalKrullDim_le
      have hspec : topologicalKrullDim
          (Spec (.of (Away I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X 0))))) =
          (M : WithBot ℕ∞) := by
        change topologicalKrullDim (PrimeSpectrum _) = _
        rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_eq_of_ringEquiv e,
          MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
          zero_add, Nat.card_fin]
      exact hspec ▸ hle
  exact ⟨hproj, hnorm, hcm, hint, hdim⟩

end ProjQuotientSchemes

end AlgebraicGeometry.Parahoric
