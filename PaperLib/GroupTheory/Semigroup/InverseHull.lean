module

public import PaperLib.GroupTheory.Semigroup.InverseStructure
public import PaperLib.GroupTheory.Semigroup.LeftAmple

/-!
# Inverse Hulls and the Fountain–Gould $(2, 1)$-Representation of Left Ample Semigroups

Reusable algebraic infrastructure for the right regular partial representation of left ample
semigroups into the symmetric inverse monoid $\mathcal{I}(S)$ (`InverseSemigroup.PartialPerm S`),
the Fountain–Gould $(2, 1)$-representation theorem (in both general and unital forms), inverse
subsemigroup generation, the inverse hull $\Sigma(S)$, partial right translations, and the right
cancellative monoid specialization:

1. **Identity API for `PartialPerm` and inverse subsemigroup closure**:
   `InverseSemigroup.PartialPerm.partialId_univ`, `dom_one`, `ran_one`, `toPEquiv_one_apply`, and
   the closure operator `InverseSemigroup.InverseSubsemigroup.closure` with Galois characterization
   and structural induction.
2. **Right regular partial translation $\rho_a$ and $(2, 1)$-embedding $\theta_S$**:
   `LeftAmple.rho` sending $a \in S$ to the partial bijection $x \mapsto x a$ from $S a^+$ onto
   $S a$, multiplicative and $(2, 1)$-homomorphism properties (`LeftAmple.thetaS`,
   `LeftAmple.isTwoOneHom_thetaS`), injectivity, and unital specialization
   `LeftAmple.thetaSMonoidHom` for left ample monoids.
3. **Fountain–Gould $(2, 1)$-representation theorem**: `MulEquiv.isLeftAmple_iff`, the five-way
   general characterization `Semigroup.isLeftAmple_tfae`, and the five-way unital characterization
   `Semigroup.isLeftAmple_monoid_tfae`.
4. **Inverse hull $\Sigma(S)$, algebraic quotient formulas, and partial right translations**:
   `LeftAmple.inverseHullSubsemigroup`, `LeftAmple.InverseHull`, `LeftAmple.thetaHull`,
   `LeftAmple.inverseHull_induction`, domain/range/action formulas for $\rho_a^* \rho_b$,
   preservation and reflection of $\mathcal{L}$ and $\mathcal{R}^*$
   (`LeftAmple.greenL_thetaHull_iff`, `LeftAmple.greenR_thetaHull_iff`), the principal-ideal
   intersection identity $\rho_b \rho_c^* = \rho_u^* \rho_v$, and the inverse subsemigroup of
   one-one partial right translations (`LeftAmple.IsPartialRightTranslation`).
5. **Monoid and right cancellative monoid specializations**: `InverseMonoid` structure on
   `LeftAmple.InverseHull hM` for any left ample monoid $M$, `LeftAmple.thetaHullMonoidHom`,
   total domains $\mathrm{dom}(\rho_a) = M$ and inclusion $\mathrm{im}\,\theta_M \subseteq R_1$
   for right cancellative monoids, and concrete `[Nontrivial]` witnesses on `Multiplicative ℕ`
   and `Semigroup.BicyclicMonoid`.

## Main declarations

- `InverseSemigroup.PartialPerm.partialId_univ`, `InverseSemigroup.PartialPerm.dom_one`,
  `InverseSemigroup.PartialPerm.ran_one`, `InverseSemigroup.InverseSubsemigroup.closure`,
  `InverseSemigroup.InverseSubsemigroup.closure_induction`.
- `LeftAmple.rho`, `LeftAmple.dom_rho`, `LeftAmple.ran_rho`, `LeftAmple.rho_mul`,
  `LeftAmple.rho_plus`, `LeftAmple.rho_mul_star`, `LeftAmple.rho_injective`,
  `LeftAmple.thetaS`, `LeftAmple.isTwoOneHom_thetaS`, `LeftAmple.rho_one`, `LeftAmple.thetaS_one`,
  `LeftAmple.thetaSMonoidHom`.
- `MulEquiv.isLeftAmple_iff`, `Semigroup.isLeftAmple_tfae`, `Semigroup.isLeftAmple_monoid_tfae`.
- `LeftAmple.inverseHullSubsemigroup`, `LeftAmple.InverseHull`, `LeftAmple.thetaHull`,
  `LeftAmple.thetaHull_injective`, `LeftAmple.isTwoOneHom_thetaHull`,
  `LeftAmple.inverseHull_induction`, `LeftAmple.inverseHull_eq_closure`,
  `LeftAmple.dom_star_rho_mul_rho`, `LeftAmple.ran_star_rho_mul_rho`,
  `LeftAmple.star_rho_mul_rho_apply`, `LeftAmple.greenL_thetaHull_iff`,
  `LeftAmple.greenR_thetaHull_iff`, `LeftAmple.rho_mul_star_rho_eq_star_rho_mul_rho`,
  `LeftAmple.thetaHull_mul_star_thetaHull_eq_star_thetaHull_mul_thetaHull`,
  `LeftAmple.IsPartialRightTranslation`, `LeftAmple.isPartialRightTranslation_of_mem_inverseHull`.
- `LeftAmple.instMonoidInverseHull`, `LeftAmple.instInverseMonoidInverseHull`,
  `LeftAmple.thetaHullMonoidHom`, `LeftAmple.dom_rho_of_isRightCancelMul`,
  `LeftAmple.greenR_thetaHull_one`, `LeftAmple.instNontrivialInverseHullMulNat`,
  `LeftAmple.instNontrivialInverseHullBicyclic`.
-/

@[expose] public section

universe u

/-! ### 1. Identity API for `PartialPerm` and Inverse Subsemigroup Closure -/

namespace InverseSemigroup

namespace PartialPerm
variable {X : Type*}

/-- The partial identity supported on `Set.univ` is the multiplicative identity `1` of
`PartialPerm X`. -/
@[simp, grind =]
theorem partialId_univ : partialId (Set.univ : Set X) = 1 :=
  le_antisymm
    (Pseudogroup.mem_idempotents_iff_le_one.mp (partialId_mem_idempotents Set.univ))
    (by
      rw [mem_idempotents_iff_eq_partialId.mp
        (Pseudogroup.one_mem_idempotents (P := PartialPerm X))]
      exact partialId_le_partialId_iff.mpr (Set.subset_univ _))

/-- The domain of the identity partial bijection `1 : PartialPerm X` is `Set.univ`. -/
@[simp, grind =]
theorem dom_one : (1 : PartialPerm X).dom = Set.univ := by rw [← partialId_univ, dom_partialId]

/-- The range of the identity partial bijection `1 : PartialPerm X` is `Set.univ`. -/
@[simp, grind =]
theorem ran_one : (1 : PartialPerm X).ran = Set.univ := by rw [← partialId_univ, ran_partialId]

/-- Evaluation of `(1 : PartialPerm X).toPEquiv` at `x` yields `some x`. -/
@[grind =]
theorem toPEquiv_one_apply (x : X) : (1 : PartialPerm X).toPEquiv x = some x := by
  rw [← partialId_univ, toPEquiv_partialId_eq_some_iff]; exact ⟨trivial, rfl⟩

/-- Graph membership characterization for the identity partial bijection `1 : PartialPerm X`. -/
theorem mem_toPEquiv_one_iff {x y : X} : y ∈ (1 : PartialPerm X).toPEquiv x ↔ x = y := by
  rw [← partialId_univ, mem_toPEquiv_partialId_iff]; exact ⟨And.right, fun h ↦ ⟨trivial, h⟩⟩
end PartialPerm

namespace InverseSubsemigroup
variable {S : Type*} [InverseSemigroup S]
/-- The smallest inverse subsemigroup of `S` containing a subset `s : Set S`. -/
def closure (s : Set S) : InverseSubsemigroup S where
  carrier := {x : S | ∀ T : InverseSubsemigroup S, s ⊆ T → x ∈ T}
  mul_mem' {_ _} ha hb T hT := T.mul_mem (ha T hT) (hb T hT)
  star_mem' {_} ha T hT := T.star_mem (ha T hT)

lemma closure_def (s : Set S) :
    (closure s : Set S) = {x : S | ∀ T : InverseSubsemigroup S, s ⊆ T → x ∈ T} := rfl

@[simp, grind =]
theorem mem_closure_iff {s : Set S} {x : S} :
    x ∈ closure s ↔ ∀ T : InverseSubsemigroup S, s ⊆ T → x ∈ T := Iff.rfl

/-- Every generating subset `s` is contained in `closure s`. -/
theorem subset_closure {s : Set S} : s ⊆ closure s := fun _ hx _ hT ↦ hT hx

/-- Galois characterization: `closure s ≤ T ↔ s ⊆ T`. -/
@[simp, grind =]
theorem closure_le {s : Set S} {T : InverseSubsemigroup S} : closure s ≤ T ↔ s ⊆ T :=
  ⟨fun h ↦ subset_closure.trans h, fun h _ hx ↦ hx T h⟩

/-- If `s ⊆ T`, then `closure s ≤ T`. -/
theorem closure_min {s : Set S} {T : InverseSubsemigroup S} (h : s ⊆ T) : closure s ≤ T :=
  closure_le.mpr h

/-- Monotonicity of `InverseSubsemigroup.closure`. -/
theorem closure_mono {s t : Set S} (h : s ⊆ t) : closure s ≤ closure t :=
  closure_min (h.trans subset_closure)

/-- The closure of a subset bounded by `T` and containing `T` equals `T`. -/
theorem closure_eq_of_le {s : Set S} {T : InverseSubsemigroup S} (h₁ : s ⊆ T)
    (h₂ : (T : Set S) ⊆ closure s) : closure s = T :=
  le_antisymm (closure_min h₁) h₂

/-- The closure of the carrier of an inverse subsemigroup is itself. -/
@[simp, grind =]
theorem closure_coe_eq (T : InverseSubsemigroup S) : closure (T : Set S) = T :=
  closure_eq_of_le Set.Subset.rfl subset_closure

/-- Structural induction principle for membership in `InverseSubsemigroup.closure s`. -/
@[elab_as_elim]
theorem closure_induction {s : Set S} {p : S → Prop} (mem : ∀ x ∈ s, p x)
    (mul : ∀ x y : S, x ∈ closure s → y ∈ closure s → p x → p y → p (x * y))
    (star : ∀ x : S, x ∈ closure s → p x → p (star x)) {x : S} (hx : x ∈ closure s) : p x := by
  let T : InverseSubsemigroup S :=
    { carrier := {y : S | y ∈ closure s ∧ p y}
      mul_mem' := fun {a b} ha hb ↦ ⟨(closure s).mul_mem ha.1 hb.1, mul a b ha.1 hb.1 ha.2 hb.2⟩
      star_mem' := fun {a} ha ↦ ⟨(closure s).star_mem ha.1, star a ha.1 ha.2⟩ }
  exact (closure_min (T := T) (fun y hy ↦ ⟨subset_closure hy, mem y hy⟩) hx).2
end InverseSubsemigroup

end InverseSemigroup

/-! ### 2. Right Regular Partial Translation $\rho_a$ and $(2, 1)$-Embedding $\theta_S$ -/

namespace LeftAmple

open Semigroup InverseSemigroup

section RightRegularRepresentation
variable {S : Type*} [Semigroup S]

private lemma plus_mul_plus_left (hS : IsLeftAmple S) (a b : S) :
    hS.plus (a * b) * hS.plus a = hS.plus (a * b) := by
  have h1 := (hS.plus_greenRStar (a * b) (hS.plus a : WithOne S) 1).mp <| by
    rw [← WithOne.coe_mul, ← mul_assoc, hS.plus_mul_self, one_mul]
  rw [← WithOne.coe_mul, one_mul] at h1; rw [hS.plus_mul_plus_comm]
  exact WithOne.coe_inj.mp h1

private lemma right_cancel_to_plus (hS : IsLeftAmple S) {a s t : S} (h : s * a = t * a) :
    s * hS.plus a = t * hS.plus a :=
  hS.isLeftAmpleUnaryOp_plus.2.2.2.2 a s t h

/-- The right regular partial translation $\rho_a \in \mathcal{I}(S)$ of an element $a$ in a left
ample semigroup $S$, acting by $x \mapsto x a$ with domain $S a^+$ and range $S a$. -/
noncomputable def rho (hS : IsLeftAmple S) (a : S) : PartialPerm S :=
  ⟨{ toFun := fun x ↦
      have := Classical.propDecidable (x ∈ leftIdeal (hS.plus a))
      if x ∈ leftIdeal (hS.plus a) then some (x * a) else none
     invFun := fun y ↦
      have := Classical.propDecidable (∃ s : S, y = s * a)
      if h : ∃ s : S, y = s * a then some (Classical.choose h * hS.plus a) else none
     inv := fun x y ↦ by
      classical
      refine ⟨fun hinv ↦ ?_, fun hto ↦ ?_⟩
      · split_ifs at hinv with hy; rcases hinv with ⟨⟩
        have hxmem : Classical.choose hy * hS.plus a ∈ leftIdeal (hS.plus a) :=
          mul_mem_leftIdeal _ _
        simp only [hxmem, ↓reduceIte]
        exact congrArg some (by rw [mul_assoc, hS.plus_mul_self, ← Classical.choose_spec hy])
      · split_ifs at hto with hx; rcases hto with ⟨⟩
        have hy : ∃ s : S, x * a = s * a := ⟨x, rfl⟩
        simp only [hy, ↓reduceDIte]
        have hxplus : x * hS.plus a = x :=
          (mem_leftIdeal_iff_mul_eq_of_isIdempotentElem (hS.plus_isIdempotentElem a)).mp hx
        exact congrArg some
          ((right_cancel_to_plus hS (Classical.choose_spec hy).symm).trans hxplus) }⟩

lemma rho_def (hS : IsLeftAmple S) (a x : S) :
    (rho hS a).toPEquiv x =
      (have := Classical.propDecidable (x ∈ leftIdeal (hS.plus a))
       if x ∈ leftIdeal (hS.plus a) then some (x * a) else none) := rfl

/-- Evaluation characterization for `(LeftAmple.rho hS a).toPEquiv x = some y`. -/
@[simp, grind =]
theorem toPEquiv_rho_eq_some_iff (hS : IsLeftAmple S) {a x y : S} :
    (rho hS a).toPEquiv x = some y ↔ x ∈ leftIdeal (hS.plus a) ∧ y = x * a := by
  classical
  rw [rho_def]
  by_cases hx : x ∈ leftIdeal (hS.plus a)
  · simp only [hx, ↓reduceIte, Option.some.injEq, true_and, eq_comm]
  · simp only [hx, ↓reduceIte, reduceCtorEq, false_and]

/-- Graph membership characterization for `LeftAmple.rho hS a`. -/
@[grind =]
theorem mem_toPEquiv_rho_iff (hS : IsLeftAmple S) {a x y : S} :
    y ∈ (rho hS a).toPEquiv x ↔ x ∈ leftIdeal (hS.plus a) ∧ y = x * a :=
  toPEquiv_rho_eq_some_iff hS

/-- On its domain $S a^+$, `(rho hS a).toPEquiv` maps `x` to `some (x * a)`. -/
theorem rho_apply_of_mem (hS : IsLeftAmple S) {a x : S} (hx : x ∈ leftIdeal (hS.plus a)) :
    (rho hS a).toPEquiv x = some (x * a) := (toPEquiv_rho_eq_some_iff hS).mpr ⟨hx, rfl⟩

/-- Outside its domain $S a^+$, `(rho hS a).toPEquiv` returns `none`. -/
theorem rho_apply_of_notMem (hS : IsLeftAmple S) {a x : S} (hx : x ∉ leftIdeal (hS.plus a)) :
    (rho hS a).toPEquiv x = none := by classical rw [rho_def]; simp only [hx, ↓reduceIte]

/-- Evaluation of `rho hS a` on a typical domain element $s a^+$ yields $s a$. -/
@[simp, grind =]
theorem rho_apply_mul_plus (hS : IsLeftAmple S) (s a : S) :
    (rho hS a).toPEquiv (s * hS.plus a) = some (s * a) := by
  rw [rho_apply_of_mem hS (mul_mem_leftIdeal s (hS.plus a)), mul_assoc, hS.plus_mul_self]

/-- Inverse evaluation of `rho hS a` on a typical range element $s a$ yields $s a^+$. -/
@[simp, grind =]
theorem rho_symm_apply_mul (hS : IsLeftAmple S) (s a : S) :
    (rho hS a).toPEquiv.symm (s * a) = some (s * hS.plus a) :=
  Option.mem_def.mp ((PEquiv.mem_iff_mem (rho hS a).toPEquiv).mpr
    (Option.mem_def.mpr (rho_apply_mul_plus hS s a)))

/-- Evaluation of `(star (rho hS a)).toPEquiv` on a typical range element $s a$ yields $s a^+$. -/
theorem star_rho_apply_mul (hS : IsLeftAmple S) (s a : S) :
    (star (rho hS a)).toPEquiv (s * a) = some (s * hS.plus a) := rho_symm_apply_mul hS s a

/-- The domain of $\rho_a$ is the principal left ideal $S a^+$. -/
@[simp, grind =]
theorem dom_rho (hS : IsLeftAmple S) (a : S) : (rho hS a).dom = leftIdeal (hS.plus a) :=
  Set.ext fun x ↦ by
    simp only [PartialPerm.mem_dom_iff, mem_toPEquiv_rho_iff]
    exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨x * a, hx, rfl⟩⟩

/-- The range of $\rho_a$ is the principal left ideal $S a$. -/
@[simp, grind =]
theorem ran_rho (hS : IsLeftAmple S) (a : S) : (rho hS a).ran = leftIdeal a :=
  Set.ext fun y ↦ by
    simp only [PartialPerm.mem_ran_iff, mem_toPEquiv_rho_iff, mem_leftIdeal_iff]
    exact ⟨fun ⟨x, _, hy⟩ ↦ ⟨x, hy⟩,
      fun ⟨s, hs⟩ ↦ ⟨s * hS.plus a, ⟨s, rfl⟩, by rw [mul_assoc, hS.plus_mul_self, hs]⟩⟩

/-- Membership characterization for `(rho hS a).dom`. -/
theorem rho_mem_dom_iff (hS : IsLeftAmple S) {a x : S} :
    x ∈ (rho hS a).dom ↔ x ∈ leftIdeal (hS.plus a) := by rw [dom_rho]

/-- Multiplicative membership characterization: $x \in \mathrm{dom}(\rho_a) \iff x a^+ = x$. -/
theorem rho_mem_dom_iff_mul_plus (hS : IsLeftAmple S) {a x : S} :
    x ∈ (rho hS a).dom ↔ x * hS.plus a = x := by
  rw [dom_rho, mem_leftIdeal_iff_mul_eq_of_isIdempotentElem (hS.plus_isIdempotentElem a)]

/-- Membership characterization for `(rho hS a).ran`. -/
theorem rho_mem_ran_iff (hS : IsLeftAmple S) {a y : S} :
    y ∈ (rho hS a).ran ↔ y ∈ leftIdeal a := by rw [ran_rho]

/-- The map $a \mapsto \rho_a$ is a semigroup homomorphism: $\rho_{a b} = \rho_a \rho_b$. -/
theorem rho_mul (hS : IsLeftAmple S) (a b : S) : rho hS (a * b) = rho hS a * rho hS b := by
  refine PartialPerm.ext_mem_iff fun x y ↦ ?_
  simp only [PartialPerm.toPEquiv_mul, PEquiv.mem_trans, mem_toPEquiv_rho_iff,
    mem_leftIdeal_iff_mul_eq_of_isIdempotentElem (hS.plus_isIdempotentElem _)]
  have hamp : a * hS.plus b = hS.plus (a * b) * a := by
    rw [hS.plus_mul_left a b]; exact hS.ample_left a (hS.plus_isIdempotentElem b)
  refine ⟨fun ⟨hxab, hy⟩ ↦ ⟨x * a, ⟨?_, rfl⟩, ?_, by rw [hy, mul_assoc]⟩,
    fun ⟨_, ⟨hxa, rfl⟩, hxab, hy⟩ ↦ ⟨?_, by rw [hy, mul_assoc]⟩⟩
  · calc x * hS.plus a = (x * hS.plus (a * b)) * hS.plus a := by rw [hxab]
      _ = x * (hS.plus (a * b) * hS.plus a) := mul_assoc _ _ _
      _ = x := by rw [plus_mul_plus_left hS a b, hxab]
  · calc (x * a) * hS.plus b = x * (a * hS.plus b) := mul_assoc _ _ _
      _ = (x * hS.plus (a * b)) * a := by rw [hamp, mul_assoc]
      _ = x * a := by rw [hxab]
  · have heq : (x * hS.plus (a * b)) * a = x * a := by
      rw [mul_assoc, ← hamp, ← mul_assoc, hxab]
    calc x * hS.plus (a * b) = x * (hS.plus (a * b) * hS.plus a) := by
          rw [plus_mul_plus_left hS a b]
      _ = (x * hS.plus (a * b)) * hS.plus a := (mul_assoc _ _ _).symm
      _ = x * hS.plus a := right_cancel_to_plus hS heq
      _ = x := hxa

/-- On `plus`-idempotents, $\rho_{a^+} = \mathrm{id}_{S a^+}$. -/
theorem rho_plus (hS : IsLeftAmple S) (a : S) :
    rho hS (hS.plus a) = PartialPerm.partialId (leftIdeal (hS.plus a)) :=
  PartialPerm.ext_mem_iff fun x y ↦ by
    simp only [mem_toPEquiv_rho_iff, hS.plus_plus, PartialPerm.mem_toPEquiv_partialId_iff]
    refine ⟨fun ⟨hx, hy⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hxy⟩ ↦ ⟨hx, ?_⟩⟩
    · rw [hy, (mem_leftIdeal_iff_mul_eq_of_isIdempotentElem (hS.plus_isIdempotentElem a)).mp hx]
    · rw [← hxy,
        (mem_leftIdeal_iff_mul_eq_of_isIdempotentElem (hS.plus_isIdempotentElem a)).mp hx]

/-- For every $a \in S$, $\rho_a \rho_a^* = \rho_{a^+}$. -/
theorem rho_mul_star (hS : IsLeftAmple S) (a : S) :
    rho hS a * star (rho hS a) = rho hS (hS.plus a) := by
  rw [PartialPerm.mul_star_self_eq_partialId_dom, dom_rho, rho_plus]

/-- The right regular representation $a \mapsto \rho_a$ is injective on any left ample semigroup. -/
theorem rho_injective (hS : IsLeftAmple S) : Function.Injective (rho hS) := fun a b hab ↦ by
  have hdom : leftIdeal (hS.plus a) = leftIdeal (hS.plus b) := by
    rw [← dom_rho hS a, ← dom_rho hS b, hab]
  have ha_mem : hS.plus a ∈ leftIdeal (hS.plus a) :=
    (mem_leftIdeal_iff_mul_eq_of_isIdempotentElem (hS.plus_isIdempotentElem a)).mpr
      (hS.plus_isIdempotentElem a).eq
  have hb_mem : hS.plus b ∈ leftIdeal (hS.plus b) :=
    (mem_leftIdeal_iff_mul_eq_of_isIdempotentElem (hS.plus_isIdempotentElem b)).mpr
      (hS.plus_isIdempotentElem b).eq
  have hab_plus : hS.plus a * hS.plus b = hS.plus a :=
    (mem_leftIdeal_iff_mul_eq_of_isIdempotentElem (hS.plus_isIdempotentElem b)).mp (hdom ▸ ha_mem)
  have hba_plus : hS.plus b * hS.plus a = hS.plus b :=
    (mem_leftIdeal_iff_mul_eq_of_isIdempotentElem (hS.plus_isIdempotentElem a)).mp
      (hdom.symm ▸ hb_mem)
  have hplus_eq : hS.plus a = hS.plus b :=
    hab_plus.symm.trans ((hS.plus_mul_plus_comm a b).trans hba_plus)
  have heval : (rho hS a).toPEquiv (hS.plus a) = (rho hS b).toPEquiv (hS.plus a) :=
    congrArg (fun f : PartialPerm S ↦ f.toPEquiv (hS.plus a)) hab
  rw [rho_apply_of_mem hS ha_mem, hS.plus_mul_self,
    rho_apply_of_mem hS (hdom ▸ ha_mem), hplus_eq, hS.plus_mul_self] at heval
  exact Option.some.inj heval

@[simp, grind =]
theorem rho_inj (hS : IsLeftAmple S) {a b : S} : rho hS a = rho hS b ↔ a = b :=
  (rho_injective hS).eq_iff

/-- The canonical $(2, 1)$-embedding $\theta_S : S \to_{\mathrm{n}*} \mathcal{I}(S)$ sending
$a \mapsto \rho_a$. -/
noncomputable def thetaS (hS : IsLeftAmple S) : S →ₙ* PartialPerm S where
  toFun := rho hS
  map_mul' := rho_mul hS

lemma thetaS_def (hS : IsLeftAmple S) : thetaS hS = ⟨rho hS, rho_mul hS⟩ := rfl

@[simp, grind =] lemma thetaS_apply (hS : IsLeftAmple S) (a : S) : thetaS hS a = rho hS a := rfl

/-- The canonical representation $\theta_S : S \to_{\mathrm{n}*} \mathcal{I}(S)$ is injective. -/
theorem thetaS_injective (hS : IsLeftAmple S) : Function.Injective (thetaS hS) := rho_injective hS

/-- For every $a \in S$, $\theta_S(a^+) = \theta_S(a) \theta_S(a)^*$. -/
theorem thetaS_plus (hS : IsLeftAmple S) (a : S) :
    thetaS hS (hS.plus a) = thetaS hS a * star (thetaS hS a) := (rho_mul_star hS a).symm

/-- The canonical representation $\theta_S : S \to_{\mathrm{n}*} \mathcal{I}(S)$ is a
$(2, 1)$-morphism. -/
theorem isTwoOneHom_thetaS (hS : IsLeftAmple S) :
    IsTwoOneHom hS (InverseSemigroup.isLeftAmple (PartialPerm S)) (thetaS hS) := fun a ↦ by
  rw [InverseSemigroup.plus_eq_mul_star, thetaS_plus]
end RightRegularRepresentation

section MonoidRepresentation
variable {M : Type*} [Monoid M]
/-- For a left ample monoid $M$, $\rho_1 = 1$ in $\mathcal{I}(M)$. -/
@[simp, grind =]
theorem rho_one (hM : IsLeftAmple M) : rho hM 1 = 1 := by
  have hp1 : hM.plus (1 : M) = 1 := hM.plus_of_isIdempotentElem IsIdempotentElem.one
  have huniv : leftIdeal (1 : M) = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun x ↦ ⟨x, (mul_one x).symm⟩
  calc rho hM 1 = rho hM (hM.plus 1) := by rw [hp1]
    _ = PartialPerm.partialId (leftIdeal (hM.plus 1)) := rho_plus hM 1
    _ = 1 := by rw [hp1, huniv, PartialPerm.partialId_univ]

/-- For a left ample monoid $M$, $\theta_M(1) = 1$ in $\mathcal{I}(M)$. -/
theorem thetaS_one (hM : IsLeftAmple M) : thetaS hM 1 = 1 := rho_one hM

/-- The unital $(2, 1)$-embedding $\theta_M : M \to^* \mathcal{I}(M)$ of a left ample monoid $M$.
-/
noncomputable def thetaSMonoidHom (hM : IsLeftAmple M) : M →* PartialPerm M where
  toFun := rho hM
  map_one' := rho_one hM
  map_mul' := rho_mul hM

lemma thetaSMonoidHom_def (hM : IsLeftAmple M) :
    thetaSMonoidHom hM = ⟨⟨rho hM, rho_one hM⟩, rho_mul hM⟩ := rfl

@[simp, grind =]
lemma thetaSMonoidHom_apply (hM : IsLeftAmple M) (a : M) : thetaSMonoidHom hM a = rho hM a := rfl

@[simp, grind =]
lemma thetaSMonoidHom_toMulHom (hM : IsLeftAmple M) :
    (thetaSMonoidHom hM).toMulHom = thetaS hM := rfl

/-- The unital representation $\theta_M : M \to^* \mathcal{I}(M)$ is injective. -/
theorem thetaSMonoidHom_injective (hM : IsLeftAmple M) :
    Function.Injective (thetaSMonoidHom hM) := rho_injective hM
end MonoidRepresentation

end LeftAmple

/-! ### 3. Fountain–Gould $(2, 1)$-Representation Theorem (General and Unital TFAE) -/

private lemma isLeftAmple_of_mulEquiv {A B : Type*} [Semigroup A] [Semigroup B] (φ : A ≃* B)
    (hB : Semigroup.IsLeftAmple B) : Semigroup.IsLeftAmple A := by
  have hU := hB.isLeftAmpleUnaryOp_plus
  refine Semigroup.IsLeftAmpleUnaryOp.isLeftAmple (u := fun a ↦ φ.symm (hB.plus (φ a)))
    ⟨fun a ↦ ?_, fun a ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_, fun a x y hxy ↦ ?_⟩
  · change φ.symm (hB.plus (φ a)) * φ.symm (hB.plus (φ a)) = φ.symm (hB.plus (φ a))
    rw [← map_mul, (hU.1 (φ a)).eq]
  · apply φ.injective; rw [map_mul, φ.apply_symm_apply, hU.2.1 (φ a)]
  · apply φ.injective; rw [map_mul, map_mul, φ.apply_symm_apply, φ.apply_symm_apply,
      hU.2.2.1 (φ a) (φ b)]
  · apply φ.injective
    rw [map_mul, map_mul, φ.apply_symm_apply, φ.apply_symm_apply, map_mul, φ.apply_symm_apply]
    exact hU.2.2.2.1 (φ a) (φ b)
  · apply φ.injective
    rw [map_mul, map_mul, φ.apply_symm_apply]
    exact hU.2.2.2.2 (φ a) (φ x) (φ y) (by rw [← map_mul, ← map_mul, hxy])

/-- Multiplicative equivalences preserve and reflect `Semigroup.IsLeftAmple`. -/
theorem MulEquiv.isLeftAmple_iff {S T : Type*} [Semigroup S] [Semigroup T] (e : S ≃* T) :
    Semigroup.IsLeftAmple S ↔ Semigroup.IsLeftAmple T :=
  ⟨isLeftAmple_of_mulEquiv e.symm, isLeftAmple_of_mulEquiv e⟩

namespace Semigroup

private lemma exists_subsemigroup_mulEquiv_of_injective {S Q : Type*} [Semigroup S]
    [InverseSemigroup Q] {f : S →ₙ* Q} (hf : Function.Injective f)
    (hplus : ∀ a : S, ∃ b : S, f b = f a * star (f a)) :
    ∃ U : Subsemigroup Q, (∀ x ∈ U, x * star x ∈ U) ∧ Nonempty (S ≃* U) := by
  let U : Subsemigroup Q :=
    { carrier := Set.range f
      mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, map_mul f a b⟩ }
  refine ⟨U, ?_, ⟨MulEquiv.ofBijective
      ({ toFun := fun a ↦ ⟨f a, ⟨a, rfl⟩⟩
         map_mul' := fun a b ↦ Subtype.ext (map_mul f a b) } : S →ₙ* U)
      ⟨fun a b h ↦ hf (congrArg Subtype.val h), fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩⟩⟩
  rintro _ ⟨a, rfl⟩; exact hplus a

/-- **Fountain–Gould $(2, 1)$-representation theorem** (general semigroup form): a semigroup $S$ is
left ample if and only if it embeds into $\mathcal{I}(S)$ (equivalently, into some inverse
semigroup $Q$) as a subsemigroup closed under $x \mapsto x x^*$. -/
theorem isLeftAmple_tfae (S : Type u) [Semigroup S] :
    [ IsLeftAmple S,
      ∃ (f : S →ₙ* InverseSemigroup.PartialPerm S),
        Function.Injective f ∧ ∀ a : S, ∃ b : S, f b = f a * star (f a),
      ∃ (U : Subsemigroup (InverseSemigroup.PartialPerm S)),
        (∀ x ∈ U, x * star x ∈ U) ∧ Nonempty (S ≃* U),
      ∃ (Q : Type u) (_ : InverseSemigroup Q) (f : S →ₙ* Q),
        Function.Injective f ∧ ∀ a : S, ∃ b : S, f b = f a * star (f a),
      ∃ (Q : Type u) (_ : InverseSemigroup Q) (U : Subsemigroup Q),
        (∀ x ∈ U, x * star x ∈ U) ∧ Nonempty (S ≃* U) ].TFAE := by
  tfae_have 1 → 2 := fun hS ↦
    ⟨LeftAmple.thetaS hS, LeftAmple.thetaS_injective hS,
      fun a ↦ ⟨hS.plus a, LeftAmple.thetaS_plus hS a⟩⟩
  tfae_have 2 → 3 := fun ⟨_, hf, hplus⟩ ↦ exists_subsemigroup_mulEquiv_of_injective hf hplus
  tfae_have 3 → 5 := fun ⟨U, hU, he⟩ ↦ ⟨InverseSemigroup.PartialPerm S, inferInstance, U, hU, he⟩
  tfae_have 2 → 4 := fun ⟨f, hf, hplus⟩ ↦
    ⟨InverseSemigroup.PartialPerm S, inferInstance, f, hf, hplus⟩
  tfae_have 4 → 5 := fun ⟨Q, _, _, hf, hplus⟩ ↦
    let ⟨U, hU, he⟩ := exists_subsemigroup_mulEquiv_of_injective hf hplus
    ⟨Q, inferInstance, U, hU, he⟩
  tfae_have 5 → 1 := fun ⟨_, _, U, hU, ⟨e⟩⟩ ↦
    e.isLeftAmple_iff.mpr (InverseSemigroup.isLeftAmple_subsemigroup_of_mul_star_mem U hU)
  tfae_finish

private lemma exists_submonoid_mulEquiv_of_injective {M Q : Type*} [Monoid M] [InverseMonoid Q]
    {f : M →* Q} (hf : Function.Injective f)
    (hplus : ∀ a : M, ∃ b : M, f b = f a * star (f a)) :
    ∃ U : Submonoid Q, (∀ x ∈ U, x * star x ∈ U) ∧ Nonempty (M ≃* U) := by
  let U : Submonoid Q :=
    { carrier := Set.range f
      one_mem' := ⟨1, map_one f⟩
      mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, map_mul f a b⟩ }
  refine ⟨U, ?_, ⟨MulEquiv.ofBijective
      ({ toFun := fun a ↦ ⟨f a, ⟨a, rfl⟩⟩
         map_mul' := fun a b ↦ Subtype.ext (map_mul f a b) } : M →ₙ* U)
      ⟨fun a b h ↦ hf (congrArg Subtype.val h), fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩⟩⟩
  rintro _ ⟨a, rfl⟩; exact hplus a

/-- **Fountain–Gould $(2, 1)$-representation theorem** (unital monoid form): a monoid $M$ is left
ample if and only if it embeds unital-homomorphically into $\mathcal{I}(M)$ (equivalently, into
some inverse monoid $Q$) as a submonoid closed under $x \mapsto x x^*$. -/
theorem isLeftAmple_monoid_tfae (M : Type u) [Monoid M] :
    [ IsLeftAmple M,
      ∃ (f : M →* InverseSemigroup.PartialPerm M),
        Function.Injective f ∧ ∀ a : M, ∃ b : M, f b = f a * star (f a),
      ∃ (U : Submonoid (InverseSemigroup.PartialPerm M)),
        (∀ x ∈ U, x * star x ∈ U) ∧ Nonempty (M ≃* U),
      ∃ (Q : Type u) (_ : InverseMonoid Q) (f : M →* Q),
        Function.Injective f ∧ ∀ a : M, ∃ b : M, f b = f a * star (f a),
      ∃ (Q : Type u) (_ : InverseMonoid Q) (U : Submonoid Q),
        (∀ x ∈ U, x * star x ∈ U) ∧ Nonempty (M ≃* U) ].TFAE := by
  tfae_have 1 → 2 := fun hM ↦
    ⟨LeftAmple.thetaSMonoidHom hM, LeftAmple.thetaSMonoidHom_injective hM,
      fun a ↦ ⟨hM.plus a, LeftAmple.thetaS_plus hM a⟩⟩
  tfae_have 2 → 3 := fun ⟨_, hf, hplus⟩ ↦ exists_submonoid_mulEquiv_of_injective hf hplus
  tfae_have 3 → 5 := fun ⟨U, hU, he⟩ ↦ ⟨InverseSemigroup.PartialPerm M, inferInstance, U, hU, he⟩
  tfae_have 2 → 4 := fun ⟨f, hf, hplus⟩ ↦
    ⟨InverseSemigroup.PartialPerm M, inferInstance, f, hf, hplus⟩
  tfae_have 4 → 5 := fun ⟨Q, _, _, hf, hplus⟩ ↦
    let ⟨U, hU, he⟩ := exists_submonoid_mulEquiv_of_injective hf hplus
    ⟨Q, inferInstance, U, hU, he⟩
  tfae_have 5 → 1 := fun ⟨_, _, U, hU, ⟨e⟩⟩ ↦ by
    let e' : M ≃* U.toSubsemigroup :=
      { toFun := fun m ↦ ⟨(e m : _), (e m).property⟩
        invFun := fun u ↦ e.symm ⟨u.val, u.property⟩
        left_inv := fun m ↦ e.symm_apply_apply m
        right_inv := fun u ↦ Subtype.ext (congrArg Subtype.val
            (e.apply_symm_apply ⟨u.val, u.property⟩))
        map_mul' := fun a b ↦ Subtype.ext (congrArg Subtype.val (map_mul e a b)) }
    exact e'.isLeftAmple_iff.mpr
      (InverseSemigroup.isLeftAmple_subsemigroup_of_mul_star_mem U.toSubsemigroup hU)
  tfae_finish

end Semigroup

/-! ### 4. Inverse Hull $\Sigma(S)$, Quotient Formulas, and Partial Right Translations -/

namespace LeftAmple

open Semigroup InverseSemigroup

section InverseHullTheory
variable {S : Type*} [Semigroup S]
/-- The inverse subsemigroup of $\mathcal{I}(S)$ generated by $\mathrm{im}\,\theta_S$. -/
noncomputable def inverseHullSubsemigroup (hS : IsLeftAmple S) :
    InverseSubsemigroup (PartialPerm S) :=
  InverseSubsemigroup.closure (Set.range (thetaS hS))

lemma inverseHullSubsemigroup_def (hS : IsLeftAmple S) :
    inverseHullSubsemigroup hS = InverseSubsemigroup.closure (Set.range (thetaS hS)) := rfl

/-- The *inverse hull* $\Sigma(S)$ of a left ample semigroup $S$, realized as the bundled inverse
subsemigroup of $\mathcal{I}(S)$ generated by $\mathrm{im}\,\theta_S$. -/
abbrev InverseHull (hS : IsLeftAmple S) := ↥(inverseHullSubsemigroup hS)

/-- The canonical $(2, 1)$-embedding $S \to_{\mathrm{n}*} \Sigma(S)$ into the inverse hull. -/
noncomputable def thetaHull (hS : IsLeftAmple S) : S →ₙ* InverseHull hS where
  toFun a := ⟨thetaS hS a, InverseSubsemigroup.subset_closure ⟨a, rfl⟩⟩
  map_mul' a b := Subtype.ext (map_mul (thetaS hS) a b)

lemma thetaHull_def (hS : IsLeftAmple S) (a : S) :
    thetaHull hS a = ⟨thetaS hS a, InverseSubsemigroup.subset_closure ⟨a, rfl⟩⟩ := rfl

@[simp, grind =]
lemma thetaHull_apply_val (hS : IsLeftAmple S) (a : S) :
    ((thetaHull hS a : InverseHull hS) : PartialPerm S) = rho hS a := rfl

/-- The canonical embedding `LeftAmple.thetaHull hS : S →ₙ* InverseHull hS` is injective. -/
theorem thetaHull_injective (hS : IsLeftAmple S) : Function.Injective (thetaHull hS) :=
  fun _ _ h ↦ rho_injective hS (congrArg Subtype.val h)

/-- In $\Sigma(S)$, $\theta_{\Sigma}(a^+) = \theta_{\Sigma}(a)\theta_{\Sigma}(a)^*$. -/
theorem thetaHull_plus (hS : IsLeftAmple S) (a : S) :
    thetaHull hS (hS.plus a) = thetaHull hS a * star (thetaHull hS a) :=
  Subtype.ext (thetaS_plus hS a)

/-- The canonical embedding `LeftAmple.thetaHull hS` is a $(2, 1)$-morphism. -/
theorem isTwoOneHom_thetaHull (hS : IsLeftAmple S) :
    IsTwoOneHom hS (InverseSemigroup.isLeftAmple (InverseHull hS)) (thetaHull hS) := fun a ↦ by
  rw [InverseSemigroup.plus_eq_mul_star, thetaHull_plus]

/-- Structural induction on elements of the inverse hull $\Sigma(S)$ generated by
`LeftAmple.thetaHull hS`. -/
@[elab_as_elim]
theorem inverseHull_induction (hS : IsLeftAmple S) {p : InverseHull hS → Prop}
    (hgen : ∀ a : S, p (thetaHull hS a))
    (hmul : ∀ x y : InverseHull hS, p x → p y → p (x * y))
    (hstar : ∀ x : InverseHull hS, p x → p (star x)) (x : InverseHull hS) : p x := by
  have hq : ∃ hx : (x : PartialPerm S) ∈ inverseHullSubsemigroup hS, p ⟨(x : PartialPerm S), hx⟩ :=
    InverseSubsemigroup.closure_induction
      (p := fun f : PartialPerm S ↦ ∃ hf : f ∈ inverseHullSubsemigroup hS, p ⟨f, hf⟩)
      (by rintro _ ⟨a, rfl⟩; exact ⟨InverseSubsemigroup.subset_closure ⟨a, rfl⟩, hgen a⟩)
      (fun _ _ _ _ ⟨hf, hpf⟩ ⟨hg, hpg⟩ ↦
        ⟨(inverseHullSubsemigroup hS).mul_mem hf hg, hmul ⟨_, hf⟩ ⟨_, hg⟩ hpf hpg⟩)
      (fun _ _ ⟨hf, hpf⟩ ↦ ⟨(inverseHullSubsemigroup hS).star_mem hf, hstar ⟨_, hf⟩ hpf⟩)
      x.property
  exact hq.2

/-- The inverse hull $\Sigma(S)$ is generated as an inverse subsemigroup by
`Set.range (thetaHull hS)`. -/
theorem inverseHull_eq_closure (hS : IsLeftAmple S) :
    (InverseSubsemigroup.closure (Set.range (thetaHull hS)) : Set (InverseHull hS)) = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun x ↦
    inverseHull_induction hS (fun a ↦ InverseSubsemigroup.subset_closure ⟨a, rfl⟩)
      (fun _ _ hx hy ↦ (InverseSubsemigroup.closure _).mul_mem hx hy)
      (fun _ hx ↦ (InverseSubsemigroup.closure _).star_mem hx) x

/-- Domain of a quotient partial translation: $\mathrm{dom}(\rho_a^* \rho_b) = S (b^+ a)$. -/
theorem dom_star_rho_mul_rho (hS : IsLeftAmple S) (a b : S) :
    (star (rho hS a) * rho hS b).dom = leftIdeal (hS.plus b * a) := by
  ext x
  simp only [PartialPerm.mem_dom_mul_iff, PartialPerm.toPEquiv_star, PEquiv.mem_iff_mem,
    mem_toPEquiv_rho_iff, dom_rho, mem_leftIdeal_iff]
  refine ⟨fun ⟨w, ⟨⟨s, hs⟩, hx⟩, hw⟩ ↦ ?_, fun ⟨s, hx⟩ ↦ ?_⟩
  · have hwb : w * hS.plus b = w :=
      (mem_leftIdeal_iff_mul_eq_of_isIdempotentElem (hS.plus_isIdempotentElem b)).mp hw
    refine ⟨s, ?_⟩
    calc x = w * a := hx
      _ = (w * hS.plus b) * a := by rw [hwb]
      _ = (s * hS.plus a * hS.plus b) * a := by rw [hs]
      _ = s * (hS.plus b * hS.plus a) * a := by
          rw [mul_assoc s (hS.plus a) (hS.plus b), hS.plus_mul_plus_comm a b, ← mul_assoc]
      _ = s * (hS.plus b * a) := by rw [mul_assoc, mul_assoc, hS.plus_mul_self]
  · refine ⟨s * (hS.plus a * hS.plus b), ⟨⟨s * hS.plus b, ?_⟩, ?_⟩, ⟨s * hS.plus a, ?_⟩⟩
    · rw [mul_assoc, hS.plus_mul_plus_comm b a]
    · calc x = s * (hS.plus b * a) := hx
        _ = s * (hS.plus b * (hS.plus a * a)) := by rw [hS.plus_mul_self]
        _ = s * ((hS.plus b * hS.plus a) * a) := by rw [mul_assoc (hS.plus b)]
        _ = s * (hS.plus a * hS.plus b) * a := by
            rw [hS.plus_mul_plus_comm b a, mul_assoc s (hS.plus a * hS.plus b) a]
    · rw [mul_assoc]

/-- Range of a quotient partial translation: $\mathrm{ran}(\rho_a^* \rho_b) = S (a^+ b)$. -/
theorem ran_star_rho_mul_rho (hS : IsLeftAmple S) (a b : S) :
    (star (rho hS a) * rho hS b).ran = leftIdeal (hS.plus a * b) := by
  rw [← PartialPerm.dom_star, star_mul, star_star, dom_star_rho_mul_rho]

/-- Action of a quotient partial translation: $(y b^+ a)(\rho_a^* \rho_b) = y a^+ b$. -/
theorem star_rho_mul_rho_apply (hS : IsLeftAmple S) (y a b : S) :
    (star (rho hS a) * rho hS b).toPEquiv (y * hS.plus b * a) = some (y * hS.plus a * b) := by
  change y * hS.plus a * b ∈ (star (rho hS a) * rho hS b).toPEquiv (y * hS.plus b * a)
  rw [PartialPerm.toPEquiv_mul, PEquiv.mem_trans]
  refine ⟨y * hS.plus a * hS.plus b, ?_, ?_⟩
  · rw [PartialPerm.toPEquiv_star, PEquiv.mem_iff_mem, mem_toPEquiv_rho_iff]
    refine ⟨⟨y * hS.plus b, ?_⟩, ?_⟩
    · rw [mul_assoc y (hS.plus a) (hS.plus b), hS.plus_mul_plus_comm a b, ← mul_assoc]
    · calc y * hS.plus b * a = y * hS.plus b * (hS.plus a * a) := by rw [hS.plus_mul_self]
        _ = y * (hS.plus b * hS.plus a) * a := by simp only [mul_assoc]
        _ = y * hS.plus a * hS.plus b * a := by
            rw [hS.plus_mul_plus_comm b a, ← mul_assoc y (hS.plus a) (hS.plus b)]
  · rw [mem_toPEquiv_rho_iff]
    exact ⟨⟨y * hS.plus a, rfl⟩, by rw [mul_assoc (y * hS.plus a), hS.plus_mul_self]⟩

/-- When $a \mathrel{\mathcal{R}^*} b$, $\mathrm{dom}(\rho_a^* \rho_b) = S a$. -/
theorem dom_star_rho_mul_rho_of_greenRStar (hS : IsLeftAmple S) {a b : S} (hab : GreenRStar a b) :
    (star (rho hS a) * rho hS b).dom = leftIdeal a := by
  rw [dom_star_rho_mul_rho, ← hS.greenRStar_iff_plus_eq.mp hab, hS.plus_mul_self]

/-- When $a \mathrel{\mathcal{R}^*} b$, $\mathrm{ran}(\rho_a^* \rho_b) = S b$. -/
theorem ran_star_rho_mul_rho_of_greenRStar (hS : IsLeftAmple S) {a b : S} (hab : GreenRStar a b) :
    (star (rho hS a) * rho hS b).ran = leftIdeal b := by
  rw [ran_star_rho_mul_rho, hS.greenRStar_iff_plus_eq.mp hab, hS.plus_mul_self]

/-- When $a \mathrel{\mathcal{R}^*} b$, $(y a)(\rho_a^* \rho_b) = y b$. -/
theorem star_rho_mul_rho_apply_of_greenRStar (hS : IsLeftAmple S) {a b : S} (hab : GreenRStar a b)
    (y : S) : (star (rho hS a) * rho hS b).toPEquiv (y * a) = some (y * b) := by
  have h := star_rho_mul_rho_apply hS y a b
  have hp : hS.plus a = hS.plus b := hS.greenRStar_iff_plus_eq.mp hab
  rwa [mul_assoc, ← hp, hS.plus_mul_self, mul_assoc, hp, hS.plus_mul_self] at h

/-- Graph membership for $\rho_a^* \rho_b$ when $a \mathrel{\mathcal{R}^*} b$:
$(x, y)$ lies in the graph of $\rho_a^* \rho_b$ iff $\exists s,\; x = s a \land y = s b$. -/
theorem mem_toPEquiv_star_rho_mul_rho_of_greenRStar (hS : IsLeftAmple S) {a b x y : S}
    (hab : GreenRStar a b) :
    y ∈ (star (rho hS a) * rho hS b).toPEquiv x ↔ ∃ s : S, x = s * a ∧ y = s * b := by
  refine ⟨fun hxy ↦ ?_, fun ⟨s, hx, hy⟩ ↦ ?_⟩
  · rw [PartialPerm.toPEquiv_mul, PEquiv.mem_trans] at hxy
    rcases hxy with ⟨w, hwa, hwb⟩
    rw [PartialPerm.toPEquiv_star, PEquiv.mem_iff_mem, mem_toPEquiv_rho_iff] at hwa
    rw [mem_toPEquiv_rho_iff] at hwb; exact ⟨w, hwa.2, hwb.2⟩
  · rw [hx, hy]; exact Option.mem_def.mpr (star_rho_mul_rho_apply_of_greenRStar hS hab s)

/-- The inverse hull embedding preserves and reflects Green's $\mathcal{L}$-relation:
$\theta_{\Sigma}(a) \mathrel{\mathcal{L}}^{\Sigma(S)} \theta_{\Sigma}(b) \iff
a \mathrel{\mathcal{L}}^S b$. -/
theorem greenL_thetaHull_iff (hS : IsLeftAmple S) {a b : S} :
    GreenL (thetaHull hS a) (thetaHull hS b) ↔ GreenL a b := by
  rw [InverseSubsemigroup.greenL_subtype_iff, thetaHull_apply_val, thetaHull_apply_val,
    PartialPerm.greenL_iff_ran_eq, ran_rho, ran_rho, Set.Subset.antisymm_iff,
    hS.leftIdeal_subset_leftIdeal_iff, hS.leftIdeal_subset_leftIdeal_iff, greenL_iff]

/-- The inverse hull embedding identifies $\mathcal{R}$ in $\Sigma(S)$ with $\mathcal{R}^*$ in $S$:
$\theta_{\Sigma}(a) \mathrel{\mathcal{R}}^{\Sigma(S)} \theta_{\Sigma}(b) \iff
a \mathrel{\mathcal{R}}^* b$. -/
theorem greenR_thetaHull_iff (hS : IsLeftAmple S) {a b : S} :
    GreenR (thetaHull hS a) (thetaHull hS b) ↔ GreenRStar a b := by
  rw [InverseSemigroup.greenR_iff_mul_star_eq, ← thetaHull_plus, ← thetaHull_plus,
    (thetaHull_injective hS).eq_iff, hS.greenRStar_iff_plus_eq]

/-- If $u b = v c$ with $u b^+ = u$ and $v c^+ = v$, then $u \mathrel{\mathcal{R}^*} v$. -/
theorem greenRStar_of_mul_eq_of_mul_plus_eq (hS : IsLeftAmple S) {b c u v : S}
    (huv : u * b = v * c) (hu : u * hS.plus b = u) (hv : v * hS.plus c = v) :
    GreenRStar u v := by
  have h1 : GreenRStar (u * b) u := by
    have h := (hS.plus_greenRStar b).mul_left u; rwa [hu] at h
  have h2 : GreenRStar (v * c) v := by
    have h := (hS.plus_greenRStar c).mul_left v; rwa [hv] at h
  exact h1.symm.trans (huv ▸ h2)

/-- Principal-ideal intersection formula: if $S b \cap S c = S w$ with $u b = v c = w$,
$u b^+ = u$, and $v c^+ = v$, then $\rho_b \rho_c^* = \rho_u^* \rho_v$. -/
theorem rho_mul_star_rho_eq_star_rho_mul_rho (hS : IsLeftAmple S) {b c w u v : S}
    (hinter : leftIdeal b ∩ leftIdeal c = leftIdeal w)
    (hub : u * b = w) (hvc : v * c = w) (hu : u * hS.plus b = u) (hv : v * hS.plus c = v) :
    rho hS b * star (rho hS c) = star (rho hS u) * rho hS v := by
  have huv : GreenRStar u v :=
    greenRStar_of_mul_eq_of_mul_plus_eq hS (hub.trans hvc.symm) hu hv
  refine PartialPerm.ext_mem_iff fun x y ↦ ?_
  rw [mem_toPEquiv_star_rho_mul_rho_of_greenRStar hS huv, PartialPerm.toPEquiv_mul,
    PEquiv.mem_trans]
  simp only [PartialPerm.toPEquiv_star, PEquiv.mem_iff_mem, mem_toPEquiv_rho_iff,
    mem_leftIdeal_iff_mul_eq_of_isIdempotentElem (hS.plus_isIdempotentElem _)]
  refine ⟨fun ⟨_, ⟨hx, rfl⟩, hy, hxy⟩ ↦ ?_, fun ⟨s, hx, hy⟩ ↦ ⟨x * b, ⟨?_, rfl⟩, ?_, ?_⟩⟩
  · have hmem : x * b ∈ leftIdeal w := by rw [← hinter]; exact ⟨⟨x, rfl⟩, ⟨y, hxy⟩⟩
    obtain ⟨s, hs⟩ := mem_leftIdeal_iff.mp hmem
    refine ⟨s, ?_, ?_⟩
    · have hsb : x * b = (s * u) * b := by rw [hs, ← hub, mul_assoc]
      calc x = x * hS.plus b := hx.symm
        _ = (s * u) * hS.plus b := right_cancel_to_plus hS hsb
        _ = s * u := by rw [mul_assoc, hu]
    · have hsc : y * c = (s * v) * c := by rw [← hxy, hs, ← hvc, mul_assoc]
      calc y = y * hS.plus c := hy.symm
        _ = (s * v) * hS.plus c := right_cancel_to_plus hS hsc
        _ = s * v := by rw [mul_assoc, hv]
  · rw [hx, mul_assoc, hu]
  · rw [hy, mul_assoc, hv]
  · rw [hx, hy, mul_assoc, hub, mul_assoc, hvc]

/-- Principal-ideal intersection formula inside the inverse hull $\Sigma(S)$:
$\theta_{\Sigma}(b) \theta_{\Sigma}(c)^* = \theta_{\Sigma}(u)^* \theta_{\Sigma}(v)$. -/
theorem thetaHull_mul_star_thetaHull_eq_star_thetaHull_mul_thetaHull (hS : IsLeftAmple S)
    {b c w u v : S} (hinter : leftIdeal b ∩ leftIdeal c = leftIdeal w)
    (hub : u * b = w) (hvc : v * c = w) (hu : u * hS.plus b = u) (hv : v * hS.plus c = v) :
    thetaHull hS b * star (thetaHull hS c) = star (thetaHull hS u) * thetaHull hS v :=
  Subtype.ext (rho_mul_star_rho_eq_star_rho_mul_rho hS hinter hub hvc hu hv)
end InverseHullTheory

section PartialRightTranslations
variable {S : Type*} [Semigroup S]
/-- A partial bijection $f \in \mathcal{I}(S)$ is a *partial right translation* of a semigroup $S$
if its domain is closed under left multiplication and $(x y) f = x (y f)$ whenever $y \in
\mathrm{dom}(f)$. -/
def IsPartialRightTranslation (f : PartialPerm S) : Prop :=
  ∀ x y z : S, z ∈ f.toPEquiv y → x * z ∈ f.toPEquiv (x * y)

lemma isPartialRightTranslation_def (f : PartialPerm S) :
    IsPartialRightTranslation f =
      ∀ x y z : S, z ∈ f.toPEquiv y → x * z ∈ f.toPEquiv (x * y) := rfl

@[simp, grind =]
theorem isPartialRightTranslation_iff {f : PartialPerm S} :
    IsPartialRightTranslation f ↔
      ∀ x y z : S, z ∈ f.toPEquiv y → x * z ∈ f.toPEquiv (x * y) := Iff.rfl

/-- Domain-and-evaluation characterization of `LeftAmple.IsPartialRightTranslation`:
$y \in \mathrm{dom}(f) \implies x y \in \mathrm{dom}(f) \land f(x y) = x \cdot f(y)$. -/
theorem isPartialRightTranslation_iff_dom_and_map {f : PartialPerm S} :
    IsPartialRightTranslation f ↔
      ∀ x y : S, y ∈ f.dom → x * y ∈ f.dom ∧ f.toPEquiv (x * y) = (f.toPEquiv y).map (x * ·) := by
  refine ⟨fun hf x y hy ↦ ?_, fun hf x y z hz ↦ ?_⟩
  · obtain ⟨z, hz⟩ := PartialPerm.mem_dom_iff.mp hy
    have hxz := hf x y z hz
    refine ⟨PartialPerm.mem_dom_iff.mpr ⟨x * z, hxz⟩, ?_⟩
    rw [Option.mem_def.mp hxz, Option.mem_def.mp hz, Option.map_some]
  · have h := (hf x y (PartialPerm.mem_dom_iff.mpr ⟨z, hz⟩)).2
    rw [Option.mem_def.mp hz, Option.map_some] at h; exact Option.mem_def.mpr h

/-- The domain of a partial right translation is closed under left multiplication. -/
theorem IsPartialRightTranslation.mul_mem_dom {f : PartialPerm S}
    (hf : IsPartialRightTranslation f) {x y : S} (hy : y ∈ f.dom) : x * y ∈ f.dom :=
  (isPartialRightTranslation_iff_dom_and_map.mp hf x y hy).1

/-- The inverse `star f` of a partial right translation is a partial right translation. -/
theorem IsPartialRightTranslation.star {f : PartialPerm S} (hf : IsPartialRightTranslation f) :
    IsPartialRightTranslation (star f) := fun x y z hz ↦ by
  rw [PartialPerm.toPEquiv_star, PEquiv.mem_iff_mem] at hz ⊢; exact hf x z y hz

/-- The range of a partial right translation is closed under left multiplication. -/
theorem IsPartialRightTranslation.mul_mem_ran {f : PartialPerm S}
    (hf : IsPartialRightTranslation f) {x y : S} (hy : y ∈ f.ran) : x * y ∈ f.ran := by
  rw [← PartialPerm.dom_star] at hy ⊢; exact hf.star.mul_mem_dom hy

/-- The composition of two partial right translations is a partial right translation. -/
theorem IsPartialRightTranslation.mul {f g : PartialPerm S}
    (hf : IsPartialRightTranslation f) (hg : IsPartialRightTranslation g) :
    IsPartialRightTranslation (f * g) := fun x y w hw ↦ by
  rw [PartialPerm.toPEquiv_mul, PEquiv.mem_trans] at hw ⊢
  obtain ⟨z, hfz, hgw⟩ := hw; exact ⟨x * z, hf x y z hfz, hg x z w hgw⟩

/-- If a partial right translation $f$ has principal range $S e$ with $d \mapsto e$, then its
domain is the principal left ideal $S d$. -/
theorem IsPartialRightTranslation.dom_eq_leftIdeal_of_ran_eq_leftIdeal {f : PartialPerm S}
    (hf : IsPartialRightTranslation f) {d e : S} (hde : e ∈ f.toPEquiv d)
    (hran : f.ran = leftIdeal e) : f.dom = leftIdeal d := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨y, hy⟩ := PartialPerm.mem_dom_iff.mp hx
    obtain ⟨s, rfl⟩ := mem_leftIdeal_iff.mp (hran ▸ PartialPerm.mem_ran_iff.mpr ⟨x, hy⟩)
    exact ⟨s, f.toPEquiv.inj hy (hf s d e hde)⟩
  · obtain ⟨s, rfl⟩ := mem_leftIdeal_iff.mp hx
    exact PartialPerm.mem_dom_iff.mpr ⟨s * e, hf s d e hde⟩

/-- Every right regular partial translation $\rho_a$ is a partial right translation. -/
theorem isPartialRightTranslation_rho (hS : IsLeftAmple S) (a : S) :
    IsPartialRightTranslation (rho hS a) := fun x y z hz ↦ by
  rw [mem_toPEquiv_rho_iff] at hz ⊢; obtain ⟨⟨s, rfl⟩, rfl⟩ := hz
  exact ⟨⟨x * s, (mul_assoc x s (hS.plus a)).symm⟩, (mul_assoc x (s * hS.plus a) a).symm⟩

/-- Every inverse right regular partial translation $\rho_a^*$ is a partial right translation. -/
theorem isPartialRightTranslation_star_rho (hS : IsLeftAmple S) (a : S) :
    IsPartialRightTranslation (star (rho hS a)) := (isPartialRightTranslation_rho hS a).star

/-- Every element of the inverse hull $\Sigma(S)$ is a one-one partial right translation of $S$. -/
theorem isPartialRightTranslation_of_mem_inverseHull (hS : IsLeftAmple S) (x : InverseHull hS) :
    IsPartialRightTranslation (x : PartialPerm S) :=
  inverseHull_induction hS (isPartialRightTranslation_rho hS)
    (fun _ _ hf hg ↦ hf.mul hg) (fun _ hf ↦ hf.star) x
end PartialRightTranslations

/-- The set of one-one partial right translations forms an inverse subsemigroup of
$\mathcal{I}(S)$. -/
theorem isInverseSubsemigroup_partialRightTranslations (S : Type*) [Semigroup S] :
    IsInverseSubsemigroup {f : PartialPerm S | IsPartialRightTranslation f} :=
  ⟨fun _ _ hf hg ↦ hf.mul hg, fun _ hf ↦ hf.star⟩

/-! ### 5. Monoid and Right Cancellative Monoid Specializations -/

section MonoidInverseHull
variable {M : Type*} [Monoid M]
/-- For a left ample monoid $M$, `1 : PartialPerm M` belongs to `inverseHullSubsemigroup hM`. -/
theorem one_mem_inverseHullSubsemigroup (hM : IsLeftAmple M) :
    (1 : PartialPerm M) ∈ inverseHullSubsemigroup hM :=
  thetaS_one hM ▸ InverseSubsemigroup.subset_closure ⟨1, rfl⟩

/-- Monoid structure on the inverse hull $\Sigma(M)$ of a left ample monoid $M$. -/
noncomputable instance instMonoidInverseHull (hM : IsLeftAmple M) : Monoid (InverseHull hM) where
  one := ⟨1, one_mem_inverseHullSubsemigroup hM⟩
  one_mul x := Subtype.ext (one_mul (x : PartialPerm M))
  mul_one x := Subtype.ext (mul_one (x : PartialPerm M))

/-- Inverse monoid structure on the inverse hull $\Sigma(M)$ of a left ample monoid $M$. -/
noncomputable instance instInverseMonoidInverseHull (hM : IsLeftAmple M) :
    InverseMonoid (InverseHull hM) := {}

@[simp, grind =]
lemma coe_one_inverseHull (hM : IsLeftAmple M) :
    ((1 : InverseHull hM) : PartialPerm M) = 1 := rfl

/-- The canonical embedding into the inverse hull of a left ample monoid preserves `1`. -/
@[simp, grind =]
theorem thetaHull_one (hM : IsLeftAmple M) : thetaHull hM 1 = 1 := Subtype.ext (thetaS_one hM)

/-- The unital $(2, 1)$-embedding $M \to^* \Sigma(M)$ of a left ample monoid $M$ into its inverse
hull. -/
noncomputable def thetaHullMonoidHom (hM : IsLeftAmple M) : M →* InverseHull hM where
  toFun := thetaHull hM
  map_one' := thetaHull_one hM
  map_mul' := map_mul (thetaHull hM)

lemma thetaHullMonoidHom_def (hM : IsLeftAmple M) :
    thetaHullMonoidHom hM = ⟨⟨thetaHull hM, thetaHull_one hM⟩, map_mul (thetaHull hM)⟩ := rfl

@[simp, grind =]
lemma thetaHullMonoidHom_apply (hM : IsLeftAmple M) (a : M) :
    thetaHullMonoidHom hM a = thetaHull hM a := rfl

/-- The unital embedding `LeftAmple.thetaHullMonoidHom hM : M →* InverseHull hM` is injective. -/
theorem thetaHullMonoidHom_injective (hM : IsLeftAmple M) :
    Function.Injective (thetaHullMonoidHom hM) := thetaHull_injective hM
end MonoidInverseHull

section RightCancellativeMonoid
variable {M : Type*} [Monoid M] [IsRightCancelMul M]
/-- For a right cancellative monoid $M$, every right translation $\rho_a$ has total domain $M$. -/
theorem dom_rho_of_isRightCancelMul (a : M) :
    (rho (Semigroup.isLeftAmple_of_isRightCancelMul M) a).dom = Set.univ := by
  rw [dom_rho, Semigroup.plus_eq_one_of_isRightCancelMul]
  exact Set.eq_univ_iff_forall.mpr fun x ↦ ⟨x, (mul_one x).symm⟩

/-- For a right cancellative monoid $M$, `1 : PartialPerm M` belongs to the inverse hull
subsemigroup. -/
theorem one_mem_inverseHullSubsemigroup_of_isRightCancelMul :
    (1 : PartialPerm M) ∈
      inverseHullSubsemigroup (Semigroup.isLeftAmple_of_isRightCancelMul M) :=
  one_mem_inverseHullSubsemigroup (Semigroup.isLeftAmple_of_isRightCancelMul M)

/-- For a right cancellative monoid $M$, every $\theta_{\Sigma}(a)$ is $\mathcal{R}$-related to
$1$ in $\Sigma(M)$ (that is, $\mathrm{im}\,\theta_M \subseteq R_1(\Sigma(M))$). -/
theorem greenR_thetaHull_one (a : M) :
    GreenR (thetaHull (Semigroup.isLeftAmple_of_isRightCancelMul M) a) 1 := by
  rw [InverseSubsemigroup.greenR_subtype_iff, thetaHull_apply_val, coe_one_inverseHull,
    PartialPerm.greenR_iff_dom_eq, dom_rho_of_isRightCancelMul, PartialPerm.dom_one]

/-- For a right cancellative monoid $M$, the image of `thetaHull` lies inside the right-unit
submonoid $R_1(\Sigma(M))$. -/
theorem thetaHull_mem_rightUnitSubmonoid_of_isRightCancelMul (a : M) :
    thetaHull (Semigroup.isLeftAmple_of_isRightCancelMul M) a ∈
      Monoid.rightUnitSubmonoid (InverseHull (Semigroup.isLeftAmple_of_isRightCancelMul M)) :=
  greenR_thetaHull_one a
end RightCancellativeMonoid

/-! ### 6. Concrete `[Nontrivial]` Positive and Negative Witnesses -/

section Witnesses
/-- Positive `[Nontrivial]` witness: the inverse hull of `Multiplicative ℕ` is nontrivial. -/
instance instNontrivialInverseHullMulNat :
    Nontrivial (InverseHull (Semigroup.isLeftAmple_of_isRightCancelMul (Multiplicative ℕ))) :=
  ⟨⟨thetaHull (Semigroup.isLeftAmple_of_isRightCancelMul (Multiplicative ℕ))
      (Multiplicative.ofAdd (0 : ℕ)),
    thetaHull (Semigroup.isLeftAmple_of_isRightCancelMul (Multiplicative ℕ))
      (Multiplicative.ofAdd (1 : ℕ)),
    fun h ↦ absurd (congrArg Multiplicative.toAdd (thetaHull_injective _ h) : (0 : ℕ) = 1)
      (by decide)⟩⟩

/-- Positive `[Nontrivial]` noncommutative witness: the inverse hull of `Semigroup.BicyclicMonoid`
is nontrivial. -/
instance instNontrivialInverseHullBicyclic :
    Nontrivial (InverseHull (InverseSemigroup.isLeftAmple Semigroup.BicyclicMonoid)) :=
  ⟨⟨thetaHull (InverseSemigroup.isLeftAmple Semigroup.BicyclicMonoid) 1,
    thetaHull (InverseSemigroup.isLeftAmple Semigroup.BicyclicMonoid) Semigroup.BicyclicMonoid.p,
    fun h ↦ absurd (congrArg Semigroup.BicyclicMonoid.right (thetaHull_injective _ h) : (0 : ℕ) = 1)
      (by decide)⟩⟩

/-- Concrete `[Nontrivial]` witness for the right cancellative monoid specialization:
`Multiplicative ℕ` embeds unital-injectively into the right-unit submonoid of its nontrivial
inverse hull. -/
theorem exists_nontrivial_inverseHull_rightCancelMul :
    ∃ (M : Type) (_ : Monoid M) (_ : IsRightCancelMul M) (_ : Nontrivial M),
      Nontrivial (InverseHull (Semigroup.isLeftAmple_of_isRightCancelMul M)) ∧
        Function.Injective (thetaHullMonoidHom (Semigroup.isLeftAmple_of_isRightCancelMul M)) ∧
        ∀ a : M, GreenR (thetaHull (Semigroup.isLeftAmple_of_isRightCancelMul M) a) 1 :=
  ⟨Multiplicative ℕ, inferInstance, inferInstance, inferInstance,
    inferInstance, thetaHullMonoidHom_injective _, greenR_thetaHull_one⟩

/-- In the inverse hull of `Multiplicative ℕ`, $\theta_{\Sigma}(1)^*$ does not lie in the image of
$\theta_{\Sigma}$ (showing the inverse hull strictly enlarges `Multiplicative ℕ`). -/
theorem star_thetaHull_notMem_range_mulNat :
    star (thetaHull (Semigroup.isLeftAmple_of_isRightCancelMul (Multiplicative ℕ))
        (Multiplicative.ofAdd (1 : ℕ))) ∉
      Set.range (thetaHull (Semigroup.isLeftAmple_of_isRightCancelMul (Multiplicative ℕ))) := by
  rintro ⟨a, ha⟩
  have hdom : (rho (Semigroup.isLeftAmple_of_isRightCancelMul (Multiplicative ℕ)) a).dom =
      (star (rho (Semigroup.isLeftAmple_of_isRightCancelMul (Multiplicative ℕ))
        (Multiplicative.ofAdd (1 : ℕ)))).dom :=
    congrArg (fun x : InverseHull _ ↦ (x : PartialPerm (Multiplicative ℕ)).dom) ha
  rw [dom_rho_of_isRightCancelMul, PartialPerm.dom_star, ran_rho] at hdom
  obtain ⟨s, hs⟩ := mem_leftIdeal_iff.mp (hdom ▸ Set.mem_univ (Multiplicative.ofAdd (0 : ℕ)))
  have hadd : (0 : ℕ) = Multiplicative.toAdd s + 1 := congrArg Multiplicative.toAdd hs; omega

/-- Positive `[Nontrivial]` witness for `LeftAmple.IsPartialRightTranslation` on
`Multiplicative ℕ`. -/
theorem isPartialRightTranslation_rho_mulNat :
    IsPartialRightTranslation
      (rho (Semigroup.isLeftAmple_of_isRightCancelMul (Multiplicative ℕ))
        (Multiplicative.ofAdd (1 : ℕ))) :=
  isPartialRightTranslation_rho _ _

/-- Negative `[Nontrivial]` witness for `LeftAmple.IsPartialRightTranslation`: the single-point
partial identity at $0 \in (\mathbb{N}, +)$ is not a partial right translation of
`Multiplicative ℕ`. -/
theorem not_isPartialRightTranslation_single_mulNat :
    ¬ IsPartialRightTranslation
        (⟨PEquiv.single (Multiplicative.ofAdd (0 : ℕ)) (Multiplicative.ofAdd (0 : ℕ))⟩ :
          PartialPerm (Multiplicative ℕ)) := by
  intro h
  have h0 : Multiplicative.ofAdd (0 : ℕ) ∈
      (PEquiv.single (Multiplicative.ofAdd (0 : ℕ)) (Multiplicative.ofAdd (0 : ℕ)))
        (Multiplicative.ofAdd (0 : ℕ)) :=
    (PEquiv.mem_single_iff _ _ _ _).mpr ⟨rfl, rfl⟩
  have h1 := h (Multiplicative.ofAdd (1 : ℕ)) (Multiplicative.ofAdd (0 : ℕ))
    (Multiplicative.ofAdd (0 : ℕ)) h0
  have heq : (1 : ℕ) + 0 = 0 :=
    congrArg Multiplicative.toAdd ((PEquiv.mem_single_iff _ _ _ _).mp h1).1; omega
end Witnesses

end LeftAmple

