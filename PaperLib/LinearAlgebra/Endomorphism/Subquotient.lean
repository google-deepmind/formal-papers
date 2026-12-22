module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Induced Quotient and Subquotient Endomorphisms

When a linear endomorphism `f : Module.End R M` preserves a submodule `P ≤ M` without admitting an
`f`-invariant direct-sum complement, `f` need not decompose into Peirce corners, yet it canonically
descends to a quotient endomorphism `f.quotientEnd P hP` on `M ⧸ P` and, for a second
`f`-invariant submodule `Q ≤ M`, to a subquotient endomorphism `f.subquotientEnd P Q hP hQ` on
`Q ⧸ P.comap Q.subtype`.

This module develops the functoriality and first-isomorphism intertwining calculus of `quotientEnd`
and `subquotientEnd`:

1. **Quotient and subquotient endomorphisms over general rings**: definitions and evaluation laws
   for
   `Module.End.quotientEnd` and `Module.End.subquotientEnd`, preservation of `0`, `1`, `+`, `*`,
   `^`, `-`, and subtraction, and first-isomorphism linear equivalences
   `Module.End.subquotientQuotientMapEquiv` (`(Q ⧸ P.comap Q.subtype) ≃ₗ[R] Q.map P.mkQ`) and
   `Module.End.subquotientTopEquiv` (`(Q ⧸ P.comap Q.subtype) ≃ₗ[R] M ⧸ P` when `Q = ⊤`)
   intertwining `subquotientEnd` with `quotientEnd`.
2. **Scalar and polynomial functoriality over commutative rings**: compatibility of `quotientEnd`
   and `subquotientEnd` with scalar multiplication and `Polynomial.aeval` (`quotientEnd_aeval`,
   `subquotientEnd_aeval`).

## Main declarations

- `Module.End.quotientEnd`, `Module.End.mapsTo_comap_subtype`, `Module.End.subquotientEnd`: induced
  quotient and subquotient endomorphisms over arbitrary rings.
- `Module.End.subquotientEnd_zero`, `Module.End.subquotientEnd_one`,
  `Module.End.subquotientEnd_add`,
  `Module.End.subquotientEnd_mul`, `Module.End.subquotientEnd_pow`, `Module.End.subquotientEnd_neg`,
  `Module.End.subquotientEnd_sub`, `Module.End.subquotientEnd_smul`,
  `Module.End.subquotientEnd_aeval`: algebraic and polynomial functoriality of `subquotientEnd`.
- `Module.End.subquotientQuotientMapEquiv`,
  `Module.End.subquotientQuotientMapEquiv_comp_subquotientEnd`,
  `Module.End.conjRingEquiv_subquotientQuotientMapEquiv_subquotientEnd`,
  `Module.End.subquotientTopEquiv`, `Module.End.subquotientTopEquiv_comp_subquotientEnd`,
  `Module.End.conjRingEquiv_subquotientTopEquiv_subquotientEnd`: quotient-image and top-submodule
  first-isomorphism equivalences and intertwining laws.
-/

@[expose] public section

open Polynomial

namespace Module.End

/-! ### 1. Induced quotient and subquotient endomorphisms over rings -/

section Ring

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- The induced quotient endomorphism `f_{M / P} ∈ End_R(M ⧸ P)` for an `f`-invariant submodule
`P ≤ M`, sending `x + P` to `f x + P`. -/
def quotientEnd (f : End R M) (P : Submodule R M) (hP : ∀ x ∈ P, f x ∈ P) : End R (M ⧸ P) :=
  P.mapQ P f hP

/-- Definitional unfolding of `Module.End.quotientEnd`. -/
theorem quotientEnd_def (f : End R M) (P : Submodule R M) (hP : ∀ x ∈ P, f x ∈ P) :
    f.quotientEnd P hP = P.mapQ P f hP := rfl

/-- Evaluating `f.quotientEnd P hP` on a coset `x + P` gives `f x + P`. -/
@[simp, grind =]
theorem quotientEnd_mk (f : End R M) (P : Submodule R M)
    (hP : ∀ x ∈ P, f x ∈ P) (x : M) :
    f.quotientEnd P hP (Submodule.Quotient.mk x) = Submodule.Quotient.mk (f x) := rfl

/-- `f.quotientEnd P hP` intertwines the quotient projection `P.mkQ` with `f`. -/
theorem quotientEnd_comp_mkQ (f : End R M) (P : Submodule R M) (hP : ∀ x ∈ P, f x ∈ P) :
    (f.quotientEnd P hP).comp P.mkQ = P.mkQ.comp f := P.mapQ_mkQ P f

/-- The induced quotient endomorphism of `0` is `0`. -/
@[simp]
theorem quotientEnd_zero (P : Submodule R M)
    (hP : ∀ x ∈ P, (0 : End R M) x ∈ P := fun _ _ ↦ P.zero_mem) :
    quotientEnd (0 : End R M) P hP = 0 := P.mapQ_zero P hP

/-- The induced quotient endomorphism of `1` is `1`. -/
@[simp]
theorem quotientEnd_one (P : Submodule R M)
    (hP : ∀ x ∈ P, (1 : End R M) x ∈ P := fun _ hx ↦ hx) :
    quotientEnd (1 : End R M) P hP = 1 := P.mapQ_id hP

/-- Passing to `quotientEnd` commutes with addition of `P`-preserving endomorphisms. -/
theorem quotientEnd_add {f g : End R M} (P : Submodule R M)
    (hfP : ∀ x ∈ P, f x ∈ P) (hgP : ∀ x ∈ P, g x ∈ P)
    (hfgP : ∀ x ∈ P, (f + g) x ∈ P := fun x hx ↦ P.add_mem (hfP x hx) (hgP x hx)) :
    quotientEnd (f + g) P hfgP = f.quotientEnd P hfP + g.quotientEnd P hgP := by
  refine Submodule.quot_hom_ext P _ _ fun x ↦ ?_
  simp

/-- Passing to `quotientEnd` commutes with multiplication of `P`-preserving endomorphisms. -/
theorem quotientEnd_mul {f g : End R M} (P : Submodule R M)
    (hfP : ∀ x ∈ P, f x ∈ P) (hgP : ∀ x ∈ P, g x ∈ P)
    (hfgP : ∀ x ∈ P, (f * g) x ∈ P := fun x hx ↦ hfP (g x) (hgP x hx)) :
    quotientEnd (f * g) P hfgP = f.quotientEnd P hfP * g.quotientEnd P hgP := by
  refine Submodule.quot_hom_ext P _ _ fun x ↦ ?_
  simp

/-- Passing to `quotientEnd` commutes with natural powers of a `P`-preserving endomorphism. -/
theorem quotientEnd_pow {f : End R M} (P : Submodule R M) (hfP : ∀ x ∈ P, f x ∈ P) (k : ℕ)
    (hfkP : ∀ x ∈ P, (f ^ k) x ∈ P := P.le_comap_pow_of_le_comap hfP k) :
    quotientEnd (f ^ k) P hfkP = f.quotientEnd P hfP ^ k := P.mapQ_pow hfP k hfkP

/-- Passing to `quotientEnd` commutes with negation of a `P`-preserving endomorphism. -/
theorem quotientEnd_neg {f : End R M} (P : Submodule R M) (hfP : ∀ x ∈ P, f x ∈ P)
    (hnfP : ∀ x ∈ P, (-f) x ∈ P := fun x hx ↦ P.neg_mem (hfP x hx)) :
    quotientEnd (-f) P hnfP = -f.quotientEnd P hfP := by
  refine Submodule.quot_hom_ext P _ _ fun x ↦ ?_
  simp

/-- Passing to `quotientEnd` commutes with subtraction of `P`-preserving endomorphisms. -/
theorem quotientEnd_sub {f g : End R M} (P : Submodule R M)
    (hfP : ∀ x ∈ P, f x ∈ P) (hgP : ∀ x ∈ P, g x ∈ P)
    (hfgP : ∀ x ∈ P, (f - g) x ∈ P := fun x hx ↦ P.sub_mem (hfP x hx) (hgP x hx)) :
    quotientEnd (f - g) P hfgP = f.quotientEnd P hfP - g.quotientEnd P hgP := by
  refine Submodule.quot_hom_ext P _ _ fun x ↦ ?_
  simp

/-- If `f` preserves both `P` and `Q`, then `f|_Q` preserves the pullback `P.comap Q.subtype`. -/
theorem mapsTo_comap_subtype {f : End R M} {P Q : Submodule R M}
    (hP : ∀ x ∈ P, f x ∈ P) (hQ : ∀ x ∈ Q, f x ∈ Q) :
    ∀ y ∈ P.comap Q.subtype, f.restrict hQ y ∈ P.comap Q.subtype := fun _ hy ↦ hP _ hy

/-- The induced subquotient endomorphism `f_{Q / P} ∈ End_R(Q ⧸ P.comap Q.subtype)` for two
`f`-invariant submodules `P, Q ≤ M`. -/
def subquotientEnd (f : End R M) (P Q : Submodule R M)
    (hP : ∀ x ∈ P, f x ∈ P) (hQ : ∀ x ∈ Q, f x ∈ Q) :
    End R (Q ⧸ P.comap Q.subtype) :=
  quotientEnd (f.restrict hQ) (P.comap Q.subtype) (mapsTo_comap_subtype hP hQ)

/-- Definitional unfolding of `Module.End.subquotientEnd`. -/
theorem subquotientEnd_def (f : End R M) (P Q : Submodule R M)
    (hP : ∀ x ∈ P, f x ∈ P) (hQ : ∀ x ∈ Q, f x ∈ Q) :
    f.subquotientEnd P Q hP hQ =
      quotientEnd (f.restrict hQ) (P.comap Q.subtype) (mapsTo_comap_subtype hP hQ) := rfl

/-- Evaluating `f.subquotientEnd P Q hP hQ` on the coset of `y : Q` gives the coset of
`f.restrict hQ y`. -/
@[simp, grind =]
theorem subquotientEnd_mk (f : End R M) (P Q : Submodule R M)
    (hP : ∀ x ∈ P, f x ∈ P) (hQ : ∀ x ∈ Q, f x ∈ Q) (y : Q) :
    f.subquotientEnd P Q hP hQ (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (f.restrict hQ y) := rfl

/-- The induced subquotient endomorphism of `0` is `0`. -/
@[simp]
theorem subquotientEnd_zero (P Q : Submodule R M)
    (hP : ∀ x ∈ P, (0 : End R M) x ∈ P := fun _ _ ↦ P.zero_mem)
    (hQ : ∀ x ∈ Q, (0 : End R M) x ∈ Q := fun _ _ ↦ Q.zero_mem) :
    subquotientEnd (0 : End R M) P Q hP hQ = 0 := Submodule.quot_hom_ext _ _ _ fun _ ↦ rfl

/-- The induced subquotient endomorphism of `1` is `1`. -/
@[simp]
theorem subquotientEnd_one (P Q : Submodule R M)
    (hP : ∀ x ∈ P, (1 : End R M) x ∈ P := fun _ hx ↦ hx)
    (hQ : ∀ x ∈ Q, (1 : End R M) x ∈ Q := fun _ hx ↦ hx) :
    subquotientEnd (1 : End R M) P Q hP hQ = 1 := Submodule.quot_hom_ext _ _ _ fun _ ↦ rfl

/-- Passing to `subquotientEnd` commutes with addition of `(P, Q)`-preserving endomorphisms. -/
theorem subquotientEnd_add {f g : End R M} (P Q : Submodule R M)
    (hfP : ∀ x ∈ P, f x ∈ P) (hfQ : ∀ x ∈ Q, f x ∈ Q)
    (hgP : ∀ x ∈ P, g x ∈ P) (hgQ : ∀ x ∈ Q, g x ∈ Q)
    (hfgP : ∀ x ∈ P, (f + g) x ∈ P := fun x hx ↦ P.add_mem (hfP x hx) (hgP x hx))
    (hfgQ : ∀ x ∈ Q, (f + g) x ∈ Q := fun x hx ↦ Q.add_mem (hfQ x hx) (hgQ x hx)) :
    subquotientEnd (f + g) P Q hfgP hfgQ =
      f.subquotientEnd P Q hfP hfQ + g.subquotientEnd P Q hgP hgQ := by
  refine Submodule.quot_hom_ext _ _ _ fun y ↦ ?_
  simp only [subquotientEnd_mk, LinearMap.add_apply, ← Submodule.Quotient.mk_add]
  congr 1

/-- `subquotientEnd` commutes with multiplication of `(P, Q)`-preserving endomorphisms. -/
theorem subquotientEnd_mul {f g : End R M} (P Q : Submodule R M)
    (hfP : ∀ x ∈ P, f x ∈ P) (hfQ : ∀ x ∈ Q, f x ∈ Q)
    (hgP : ∀ x ∈ P, g x ∈ P) (hgQ : ∀ x ∈ Q, g x ∈ Q)
    (hfgP : ∀ x ∈ P, (f * g) x ∈ P := fun x hx ↦ hfP (g x) (hgP x hx))
    (hfgQ : ∀ x ∈ Q, (f * g) x ∈ Q := fun x hx ↦ hfQ (g x) (hgQ x hx)) :
    subquotientEnd (f * g) P Q hfgP hfgQ =
      f.subquotientEnd P Q hfP hfQ * g.subquotientEnd P Q hgP hgQ :=
  Submodule.quot_hom_ext _ _ _ fun _ ↦ rfl

/-- `subquotientEnd` commutes with natural powers of a `(P, Q)`-preserving endomorphism. -/
theorem subquotientEnd_pow {f : End R M} (P Q : Submodule R M)
    (hfP : ∀ x ∈ P, f x ∈ P) (hfQ : ∀ x ∈ Q, f x ∈ Q) (k : ℕ)
    (hfkP : ∀ x ∈ P, (f ^ k) x ∈ P := P.le_comap_pow_of_le_comap hfP k)
    (hfkQ : ∀ x ∈ Q, (f ^ k) x ∈ Q := Q.le_comap_pow_of_le_comap hfQ k) :
    subquotientEnd (f ^ k) P Q hfkP hfkQ = f.subquotientEnd P Q hfP hfQ ^ k := by
  induction k with
  | zero => exact subquotientEnd_one P Q hfkP hfkQ
  | succ k ih =>
    have hP' : ∀ x ∈ P, (f ^ k) x ∈ P := P.le_comap_pow_of_le_comap hfP k
    have hQ' : ∀ x ∈ Q, (f ^ k) x ∈ Q := Q.le_comap_pow_of_le_comap hfQ k
    have hmul : subquotientEnd (f ^ (k + 1)) P Q hfkP hfkQ =
        subquotientEnd (f ^ k) P Q hP' hQ' * f.subquotientEnd P Q hfP hfQ := by
      simpa only [pow_succ] using subquotientEnd_mul P Q hP' hQ' hfP hfQ hfkP hfkQ
    rw [hmul, ih, pow_succ]

/-- Passing to `subquotientEnd` commutes with negation of a `(P, Q)`-preserving endomorphism. -/
theorem subquotientEnd_neg {f : End R M} (P Q : Submodule R M)
    (hfP : ∀ x ∈ P, f x ∈ P) (hfQ : ∀ x ∈ Q, f x ∈ Q)
    (hnfP : ∀ x ∈ P, (-f) x ∈ P := fun x hx ↦ P.neg_mem (hfP x hx))
    (hnfQ : ∀ x ∈ Q, (-f) x ∈ Q := fun x hx ↦ Q.neg_mem (hfQ x hx)) :
    subquotientEnd (-f) P Q hnfP hnfQ = -f.subquotientEnd P Q hfP hfQ := by
  refine Submodule.quot_hom_ext _ _ _ fun y ↦ ?_
  simp only [subquotientEnd_mk, LinearMap.neg_apply, ← Submodule.Quotient.mk_neg]
  congr 1

/-- Passing to `subquotientEnd` commutes with subtraction of `(P, Q)`-preserving endomorphisms. -/
theorem subquotientEnd_sub {f g : End R M} (P Q : Submodule R M)
    (hfP : ∀ x ∈ P, f x ∈ P) (hfQ : ∀ x ∈ Q, f x ∈ Q)
    (hgP : ∀ x ∈ P, g x ∈ P) (hgQ : ∀ x ∈ Q, g x ∈ Q)
    (hfgP : ∀ x ∈ P, (f - g) x ∈ P := fun x hx ↦ P.sub_mem (hfP x hx) (hgP x hx))
    (hfgQ : ∀ x ∈ Q, (f - g) x ∈ Q := fun x hx ↦ Q.sub_mem (hfQ x hx) (hgQ x hx)) :
    subquotientEnd (f - g) P Q hfgP hfgQ =
      f.subquotientEnd P Q hfP hfQ - g.subquotientEnd P Q hgP hgQ := by
  refine Submodule.quot_hom_ext _ _ _ fun y ↦ ?_
  simp only [subquotientEnd_mk, LinearMap.sub_apply, ← Submodule.Quotient.mk_sub]
  congr 1

/-- If `f` preserves `P` and `Q`, then `f_{M / P}` preserves the quotient image `Q.map P.mkQ`. -/
theorem mapsTo_map_mkQ {f : End R M} {P Q : Submodule R M}
    (hP : ∀ x ∈ P, f x ∈ P) (hQ : ∀ x ∈ Q, f x ∈ Q) :
    ∀ z ∈ Q.map P.mkQ, f.quotientEnd P hP z ∈ Q.map P.mkQ := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨f x, hQ x hx, rfl⟩

/-- Canonical `R`-linear isomorphism `Q ⧸ P.comap Q.subtype ≃ₗ[R] Q.map P.mkQ` sending `y +
P.comap Q.subtype` to `P.mkQ y`. -/
noncomputable def subquotientQuotientMapEquiv (P Q : Submodule R M) :
    (Q ⧸ P.comap Q.subtype) ≃ₗ[R] Q.map P.mkQ :=
  (Submodule.quotEquivOfEq (P.comap Q.subtype) (LinearMap.ker (P.mkQ.comp Q.subtype)) (by
      ext y
      simp [LinearMap.mem_ker])).trans <|
    (P.mkQ.comp Q.subtype).quotKerEquivRange.trans <|
      LinearEquiv.ofEq _ _ (by rw [LinearMap.range_comp, Submodule.range_subtype])

/-- Definitional unfolding of `Module.End.subquotientQuotientMapEquiv`. -/
theorem subquotientQuotientMapEquiv_def (P Q : Submodule R M) : subquotientQuotientMapEquiv P Q =
      ((Submodule.quotEquivOfEq (P.comap Q.subtype) (LinearMap.ker (P.mkQ.comp Q.subtype)) (by
          ext y
          simp [LinearMap.mem_ker])).trans <|
        (P.mkQ.comp Q.subtype).quotKerEquivRange.trans <|
          LinearEquiv.ofEq _ _ (by rw [LinearMap.range_comp, Submodule.range_subtype])) := rfl

/-- Coercion of `subquotientQuotientMapEquiv P Q` applied to the coset of `y : Q` equals
`P.mkQ y`. -/
@[simp, grind =]
theorem coe_subquotientQuotientMapEquiv_mk (P Q : Submodule R M) (y : Q) :
    (subquotientQuotientMapEquiv P Q (Submodule.Quotient.mk y) : M ⧸ P) = P.mkQ y := rfl

/-- Evaluating `subquotientQuotientMapEquiv P Q` on the coset of `y : Q` gives
`⟨P.mkQ y, _⟩ ∈ Q.map P.mkQ`. -/
@[simp]
theorem subquotientQuotientMapEquiv_apply (P Q : Submodule R M) (y : Q) :
    subquotientQuotientMapEquiv P Q (Submodule.Quotient.mk y) =
      ⟨P.mkQ y, ⟨y.val, y.property, rfl⟩⟩ := rfl

/-- `subquotientQuotientMapEquiv P Q` intertwines `f.subquotientEnd P Q hP hQ` with the
restriction of `f.quotientEnd P hP` to `Q.map P.mkQ`. -/
theorem subquotientQuotientMapEquiv_comp_subquotientEnd (f : End R M) (P Q : Submodule R M)
    (hP : ∀ x ∈ P, f x ∈ P) (hQ : ∀ x ∈ Q, f x ∈ Q) :
    (subquotientQuotientMapEquiv P Q).toLinearMap ∘ₗ f.subquotientEnd P Q hP hQ =
      (f.quotientEnd P hP).restrict (mapsTo_map_mkQ hP hQ) ∘ₗ
        (subquotientQuotientMapEquiv P Q).toLinearMap := by
  refine Submodule.quot_hom_ext _ _ _ fun y ↦ Subtype.ext ?_
  rfl

/-- Conjugating `f.subquotientEnd P Q hP hQ` along `subquotientQuotientMapEquiv P Q` yields the
restriction of `f.quotientEnd P hP` to `Q.map P.mkQ`. -/
@[simp]
theorem conjRingEquiv_subquotientQuotientMapEquiv_subquotientEnd (f : End R M)
    (P Q : Submodule R M) (hP : ∀ x ∈ P, f x ∈ P) (hQ : ∀ x ∈ Q, f x ∈ Q) :
    (subquotientQuotientMapEquiv P Q).conjRingEquiv (f.subquotientEnd P Q hP hQ) =
      (f.quotientEnd P hP).restrict (mapsTo_map_mkQ hP hQ) := by
  refine LinearMap.ext fun z ↦ ?_
  obtain ⟨q, rfl⟩ := (subquotientQuotientMapEquiv P Q).surjective z
  have h := LinearMap.congr_fun (subquotientQuotientMapEquiv_comp_subquotientEnd f P Q hP hQ) q
  change (subquotientQuotientMapEquiv P Q)
    (f.subquotientEnd P Q hP hQ ((subquotientQuotientMapEquiv P Q).symm
      (subquotientQuotientMapEquiv P Q q))) = _
  rw [LinearEquiv.symm_apply_apply]
  exact h

/-- When `Q = ⊤`, the subquotient `Q ⧸ P.comap Q.subtype` is canonically `R`-linearly isomorphic
to `M ⧸ P`. -/
noncomputable def subquotientTopEquiv (P : Submodule R M) {Q : Submodule R M} (hQtop : Q = ⊤) :
    (Q ⧸ P.comap Q.subtype) ≃ₗ[R] M ⧸ P :=
  (subquotientQuotientMapEquiv P Q).trans <|
    LinearEquiv.ofTop (Q.map P.mkQ) <| by
      rw [hQtop, Submodule.map_top, Submodule.range_mkQ]

/-- Definitional unfolding of `Module.End.subquotientTopEquiv`. -/
theorem subquotientTopEquiv_def (P : Submodule R M) {Q : Submodule R M} (hQtop : Q = ⊤) :
    subquotientTopEquiv P hQtop =
      ((subquotientQuotientMapEquiv P Q).trans <|
        LinearEquiv.ofTop (Q.map P.mkQ) <| by
          rw [hQtop, Submodule.map_top, Submodule.range_mkQ]) := rfl

/-- Evaluating `subquotientTopEquiv P hQtop` on the coset of `y : Q` gives `P.mkQ y`. -/
@[simp, grind =]
theorem subquotientTopEquiv_apply (P : Submodule R M) {Q : Submodule R M}
    (hQtop : Q = ⊤) (y : Q) :
    subquotientTopEquiv P hQtop (Submodule.Quotient.mk y) = P.mkQ y := rfl

/-- Evaluating `(subquotientTopEquiv P hQtop).symm` on the coset of `x : M` lifts `x` into `Q`. -/
@[simp, grind =]
theorem subquotientTopEquiv_symm_mk (P : Submodule R M) {Q : Submodule R M}
    (hQtop : Q = ⊤)
    (x : M) :
    (subquotientTopEquiv P hQtop).symm (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨x, hQtop ▸ Submodule.mem_top⟩ := by
  apply (subquotientTopEquiv P hQtop).injective
  rw [LinearEquiv.apply_symm_apply, subquotientTopEquiv_apply, Submodule.mkQ_apply]

/-- When `Q = ⊤`, `subquotientTopEquiv P hQtop` intertwines `f.subquotientEnd P Q hP hQ` with
`f.quotientEnd P hP`. -/
theorem subquotientTopEquiv_comp_subquotientEnd (f : End R M) (P : Submodule R M)
    {Q : Submodule R M} (hQtop : Q = ⊤) (hP : ∀ x ∈ P, f x ∈ P) (hQ : ∀ x ∈ Q, f x ∈ Q) :
    (subquotientTopEquiv P hQtop).toLinearMap ∘ₗ f.subquotientEnd P Q hP hQ =
      f.quotientEnd P hP ∘ₗ (subquotientTopEquiv P hQtop).toLinearMap :=
  Submodule.quot_hom_ext _ _ _ fun _ ↦ rfl

/-- When `Q = ⊤`, conjugating `f.subquotientEnd P Q hP hQ` along `subquotientTopEquiv P hQtop`
recovers `f.quotientEnd P hP`. -/
@[simp]
theorem conjRingEquiv_subquotientTopEquiv_subquotientEnd (f : End R M) (P : Submodule R M)
    {Q : Submodule R M} (hQtop : Q = ⊤) (hP : ∀ x ∈ P, f x ∈ P) (hQ : ∀ x ∈ Q, f x ∈ Q) :
    (subquotientTopEquiv P hQtop).conjRingEquiv (f.subquotientEnd P Q hP hQ) =
      f.quotientEnd P hP := by
  refine LinearMap.ext fun z ↦ ?_
  obtain ⟨q, rfl⟩ := (subquotientTopEquiv P hQtop).surjective z
  have h := LinearMap.congr_fun (subquotientTopEquiv_comp_subquotientEnd f P hQtop hP hQ) q
  change (subquotientTopEquiv P hQtop)
    (f.subquotientEnd P Q hP hQ ((subquotientTopEquiv P hQtop).symm
      (subquotientTopEquiv P hQtop q))) = _
  rw [LinearEquiv.symm_apply_apply]
  exact h


end Ring

/-! ### 2. Scalar and polynomial functoriality over commutative rings -/

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Over a commutative ring `R`, `quotientEnd` commutes with scalar multiplication. -/
theorem quotientEnd_smul (c : R) {f : End R M} (P : Submodule R M) (hfP : ∀ x ∈ P, f x ∈ P)
    (hcfP : ∀ x ∈ P, (c • f) x ∈ P := fun x hx ↦ P.smul_mem c (hfP x hx)) :
    quotientEnd (c • f) P hcfP = c • f.quotientEnd P hfP := Submodule.quot_hom_ext P _ _ fun _ ↦ rfl

/-- Over a commutative ring `R`, any `f`-invariant submodule `P` is invariant under `aeval f p`. -/
theorem mapsTo_aeval {f : End R M} {P : Submodule R M} (hfP : ∀ x ∈ P, f x ∈ P) (p : R[X]) :
    ∀ x ∈ P, aeval f p x ∈ P := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro x hx
    rw [map_add, LinearMap.add_apply]
    exact P.add_mem (hp x hx) (hq x hx)
  | monomial k a =>
    intro x hx
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.smul_apply]
    exact P.smul_mem a (P.le_comap_pow_of_le_comap hfP k hx)

/-- Over a commutative ring `R`, `quotientEnd` commutes with polynomial evaluation `aeval`. -/
theorem quotientEnd_aeval {f : End R M} (P : Submodule R M) (hfP : ∀ x ∈ P, f x ∈ P) (p : R[X])
    (hpP : ∀ x ∈ P, aeval f p x ∈ P := mapsTo_aeval hfP p) :
    quotientEnd (aeval f p) P hpP = aeval (f.quotientEnd P hfP) p := by
  refine Submodule.quot_hom_ext P _ _ fun x ↦ ?_
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [quotientEnd_mk, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
      Submodule.Quotient.mk_add, ← quotientEnd_mk _ P (mapsTo_aeval hfP p),
      ← quotientEnd_mk _ P (mapsTo_aeval hfP q), ihp (mapsTo_aeval hfP p),
      ihq (mapsTo_aeval hfP q)]
  | monomial k a =>
    have hfk : ∀ y ∈ P, (f ^ k) y ∈ P := P.le_comap_pow_of_le_comap hfP k
    have hpow := LinearMap.congr_fun (quotientEnd_pow P hfP k hfk) (Submodule.Quotient.mk x)
    rw [quotientEnd_mk] at hpow
    have hmon1 : aeval f (monomial k a) = a • (f ^ k) := by
      rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    have hmon2 : aeval (f.quotientEnd P hfP) (monomial k a) =
        a • (f.quotientEnd P hfP ^ k) := by
      rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rw [quotientEnd_mk, hmon1, hmon2, LinearMap.smul_apply, LinearMap.smul_apply,
      Submodule.Quotient.mk_smul, hpow]

/-- Over a commutative ring `R`, `subquotientEnd` commutes with scalar multiplication. -/
theorem subquotientEnd_smul (c : R) {f : End R M} (P Q : Submodule R M)
    (hfP : ∀ x ∈ P, f x ∈ P) (hfQ : ∀ x ∈ Q, f x ∈ Q)
    (hcfP : ∀ x ∈ P, (c • f) x ∈ P := fun x hx ↦ P.smul_mem c (hfP x hx))
    (hcfQ : ∀ x ∈ Q, (c • f) x ∈ Q := fun x hx ↦ Q.smul_mem c (hfQ x hx)) :
    subquotientEnd (c • f) P Q hcfP hcfQ = c • f.subquotientEnd P Q hfP hfQ :=
  Submodule.quot_hom_ext _ _ _ fun _ ↦ rfl

/-- Over a commutative ring `R`, `subquotientEnd` commutes with polynomial evaluation `aeval`. -/
theorem subquotientEnd_aeval {f : End R M} (P Q : Submodule R M)
    (hfP : ∀ x ∈ P, f x ∈ P) (hfQ : ∀ x ∈ Q, f x ∈ Q) (p : R[X])
    (hpP : ∀ x ∈ P, aeval f p x ∈ P := mapsTo_aeval hfP p)
    (hpQ : ∀ x ∈ Q, aeval f p x ∈ Q := mapsTo_aeval hfQ p) :
    subquotientEnd (aeval f p) P Q hpP hpQ = aeval (f.subquotientEnd P Q hfP hfQ) p := by
  refine Submodule.quot_hom_ext _ _ _ fun y ↦ ?_
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    have hpP' : ∀ x ∈ P, aeval f p x ∈ P := mapsTo_aeval hfP p
    have hpQ' : ∀ x ∈ Q, aeval f p x ∈ Q := mapsTo_aeval hfQ p
    have hqP' : ∀ x ∈ P, aeval f q x ∈ P := mapsTo_aeval hfP q
    have hqQ' : ∀ x ∈ Q, aeval f q x ∈ Q := mapsTo_aeval hfQ q
    have hadd_restrict : (aeval f (p + q)).restrict hpQ y =
        (aeval f p).restrict hpQ' y + (aeval f q).restrict hqQ' y := by
      apply Subtype.ext
      simp [map_add]
    rw [subquotientEnd_mk, hadd_restrict, Submodule.Quotient.mk_add,
      ← subquotientEnd_mk _ P Q hpP' hpQ', ← subquotientEnd_mk _ P Q hqP' hqQ',
      ihp hpP' hpQ', ihq hqP' hqQ', map_add, LinearMap.add_apply]
  | monomial k a =>
    have hfkP : ∀ x ∈ P, (f ^ k) x ∈ P := P.le_comap_pow_of_le_comap hfP k
    have hfkQ : ∀ x ∈ Q, (f ^ k) x ∈ Q := Q.le_comap_pow_of_le_comap hfQ k
    have hpow := LinearMap.congr_fun (subquotientEnd_pow P Q hfP hfQ k hfkP hfkQ)
      (Submodule.Quotient.mk y)
    rw [subquotientEnd_mk] at hpow
    have hmon_restrict : (aeval f (monomial k a)).restrict hpQ y =
        a • (f ^ k).restrict hfkQ y := by
      apply Subtype.ext
      simp [aeval_monomial, Algebra.algebraMap_eq_smul_one]
    have hmon2 : aeval (f.subquotientEnd P Q hfP hfQ) (monomial k a) =
        a • (f.subquotientEnd P Q hfP hfQ ^ k) := by
      rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rw [subquotientEnd_mk, hmon_restrict, Submodule.Quotient.mk_smul, hpow, hmon2,
      LinearMap.smul_apply]


end CommRing

end Module.End
