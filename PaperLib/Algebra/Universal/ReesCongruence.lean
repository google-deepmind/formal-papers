module

public import PaperLib.Algebra.Universal.CongruencePermutability.Basic
public import Mathlib.SetTheory.Cardinal.Basic

/-!
# Subuniverses, Congruence Uniformity, and Rees Congruences

General universal-algebraic theory of subuniverses, congruence classes, congruence uniformity,
Csákány's subuniverse-class theorem, Rees congruences, and Rees algebras over
`FirstOrder.Language`.

## Main declarations

- `FirstOrder.Language.IsSubuniverse`, `FirstOrder.Language.Congruence.classOf`,
  `FirstOrder.Language.Congruence.quotUnion`, `FirstOrder.Language.IsIdempotentStructure`:
  subuniverses, congruence classes, saturated quotient unions, and idempotent structures.
- `FirstOrder.Language.IsCongruenceUniform`, `FirstOrder.Language.IsCongruenceUniformClass`,
  `FirstOrder.Language.IsUnaryIdempotentTermOn`,
  `FirstOrder.Language.exists_unaryIdempotentTerm_iff_forall_subuniverse_class`: congruence
  uniformity and Csákány's characterization of varieties whose congruences on non-trivial members
  admit subuniverse classes.
- `FirstOrder.Language.reesCongruenceRel`, `FirstOrder.Language.reesRelCongruence`,
  `FirstOrder.Language.IsReesCongruence`, `FirstOrder.Language.IsReesAlgebra`,
  `FirstOrder.Language.isReesAlgebra_iff_unaryPolyOp`,
  `FirstOrder.Language.IsReesAlgebra.substructure`,
  `FirstOrder.Language.IsReesAlgebra.of_surjective`,
  `FirstOrder.Language.isReesAlgebra_iff_finitelyGenerated_substructure`: Rees congruences,
  unary-polynomial characterization of Rees algebras, permanence under substructures and
  surjective homomorphisms, and reduction to finitely generated substructures.
- `FirstOrder.Language.isReesAlgebra_empty`,
  `FirstOrder.Language.not_isReesAlgebra_boolXor_prod`,
  `FirstOrder.Language.isCongruenceUniform_boolXor`: positive and negative separation and
  uniformity benchmarks.

## References

* Ivan Chajda, Helmut Länger, *Remarks on special congruences*, arXiv:2203.15871 (2022) (source
  licensed under CC BY 4.0).
-/

public section

universe u v w w'

open CategoryTheory (Bundled)

namespace FirstOrder.Language

/-! ### Subuniverses, Congruence Classes, and Csákány's Theorem -/

section SubuniversesAndClasses

/-- A subset `B : Set M` is a *subuniverse* of an `L`-structure `M` if `B` is closed under
every fundamental operation symbol of `L`. -/
def IsSubuniverse (L : Language.{u, v}) (M : Type w) [L.Structure M] (B : Set M) : Prop :=
  ∀ {n : ℕ} (f : L.Functions n) (x : Fin n → M), (∀ i, x i ∈ B) → Structure.funMap f x ∈ B

theorem isSubuniverse_def (L : Language.{u, v}) (M : Type w) [L.Structure M] (B : Set M) :
    IsSubuniverse L M B =
      (∀ {n : ℕ} (f : L.Functions n) (x : Fin n → M),
        (∀ i, x i ∈ B) → Structure.funMap f x ∈ B) := by
  rfl

@[simp, grind =]
theorem isSubuniverse_iff {L : Language.{u, v}} {M : Type w} [L.Structure M] {B : Set M} :
    IsSubuniverse L M B ↔
      ∀ {n : ℕ} (f : L.Functions n) (x : Fin n → M),
        (∀ i, x i ∈ B) → Structure.funMap f x ∈ B := by
  rfl

/-- Promote a subuniverse `B : Set M` to a bundled `L.Substructure M`. -/
def IsSubuniverse.substructure {L : Language.{u, v}} {M : Type w} [L.Structure M] {B : Set M}
    (hB : IsSubuniverse L M B) : L.Substructure M where
  carrier := B
  fun_mem {_} f _ hx := hB f _ hx

@[simp]
theorem IsSubuniverse.coe_substructure {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {B : Set M} (hB : IsSubuniverse L M B) : (hB.substructure : Set M) = B := by
  rfl

/-- Every `S : L.Substructure M` has a subuniverse carrier. -/
theorem Substructure.isSubuniverse {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (S : L.Substructure M) : IsSubuniverse L M (S : Set M) :=
  fun f _ hx ↦ S.fun_mem f _ hx

/-- Syntactic term evaluation preserves subuniverses whenever all variable values lie in `B`. -/
theorem IsSubuniverse.realize_term {L : Language.{u, v}} {M : Type w} [L.Structure M] {B : Set M}
    (hB : IsSubuniverse L M B) {α : Type*} (t : L.Term α) {ν : α → M}
    (hν : ∀ a, ν a ∈ B) : t.realize ν ∈ B := by
  induction t with
  | var a => exact hν a
  | func f ts ih => exact hB f (fun i ↦ (ts i).realize ν) ih

/-- An `L`-structure `M` is *idempotent* if `f(x, ..., x) = x` for every function symbol `f` and
element `x : M`. -/
def IsIdempotentStructure (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ∀ {n : ℕ} (f : L.Functions n) (x : M), Structure.funMap f (fun _ ↦ x) = x

theorem isIdempotentStructure_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    IsIdempotentStructure L M =
      ∀ {n : ℕ} (f : L.Functions n) (x : M), Structure.funMap f (fun _ ↦ x) = x := by
  rfl

@[simp, grind =]
theorem isIdempotentStructure_iff {L : Language.{u, v}} {M : Type w} [L.Structure M] :
    IsIdempotentStructure L M ↔
      ∀ {n : ℕ} (f : L.Functions n) (x : M), Structure.funMap f (fun _ ↦ x) = x := by
  rfl

namespace Congruence

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- The congruence class `{x : M | θ x a}` of `a : M` modulo `θ : L.Congruence M`. -/
def classOf (θ : L.Congruence M) (a : M) : Set M :=
  {x | θ x a}

theorem classOf_def (θ : L.Congruence M) (a : M) : θ.classOf a = {x | θ x a} := by
  rfl

@[simp, grind =]
theorem mem_classOf_iff {θ : L.Congruence M} {a x : M} : x ∈ θ.classOf a ↔ θ x a := by
  rfl

/-- Every element belongs to its own congruence class. -/
theorem self_mem_classOf (θ : L.Congruence M) (a : M) : a ∈ θ.classOf a :=
  θ.refl a

/-- Two congruence classes `θ.classOf a` and `θ.classOf b` coincide if and only if `θ a b`. -/
theorem classOf_eq_iff (θ : L.Congruence M) {a b : M} :
    θ.classOf a = θ.classOf b ↔ θ a b :=
  ⟨fun h ↦ mem_classOf_iff.mp (h ▸ θ.self_mem_classOf a),
   fun hab ↦ Set.ext fun _ ↦ ⟨fun h ↦ θ.trans h hab, fun h ↦ θ.trans h (θ.symm hab)⟩⟩

@[simp]
theorem classOf_bot (a : M) : (⊥ : L.Congruence M).classOf a = {a} := by
  ext _; simp

/-- Saturated preimage union `⋃ X ∈ B, {x | θ.quotMk x = X}` of `B : Set θ.Quotient`. -/
def quotUnion (θ : L.Congruence M) (B : Set θ.Quotient) : Set M :=
  ⋃ X ∈ B, {x | θ.quotMk x = X}

theorem quotUnion_def (θ : L.Congruence M) (B : Set θ.Quotient) :
    θ.quotUnion B = ⋃ X ∈ B, {x | θ.quotMk x = X} := by
  rfl

@[simp, grind =]
theorem mem_quotUnion_iff (θ : L.Congruence M) (B : Set θ.Quotient) (x : M) :
    x ∈ θ.quotUnion B ↔ θ.quotMk x ∈ B := by
  simp [quotUnion]

/-- Direct image of `θ.quotUnion B` under `θ.quotMk` recovers `B`. -/
theorem image_quotUnion (θ : L.Congruence M) (B : Set θ.Quotient) :
    θ.quotMk '' θ.quotUnion B = B := by
  ext X
  simp only [Set.mem_image, mem_quotUnion_iff]
  exact ⟨fun ⟨x, hx, hEq⟩ ↦ hEq ▸ hx, fun hX ↦ by
    obtain ⟨x, rfl⟩ := θ.quotMk_surjective X; exact ⟨x, hX, rfl⟩⟩

end Congruence

/-- On an idempotent structure, every congruence class is a subuniverse. -/
theorem IsIdempotentStructure.isSubuniverse_classOf {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (hidem : IsIdempotentStructure L M) (θ : L.Congruence M) (a : M) :
    IsSubuniverse L M (θ.classOf a) := by
  intro n f x hx
  rw [Congruence.mem_classOf_iff, ← hidem f a]
  exact θ.fun_equiv f hx

/-- Every non-trivial congruence on an idempotent structure admits a non-trivial subuniverse
class. -/
theorem IsIdempotentStructure.exists_nontrivial_subuniverse_classOf {L : Language.{u, v}}
    {M : Type w} [L.Structure M] (hidem : IsIdempotentStructure L M)
    {θ : L.Congruence M} (hθ : θ ≠ ⊥) :
    ∃ a : M, Nontrivial (θ.classOf a) ∧ IsSubuniverse L M (θ.classOf a) := by
  have hrel : ∃ x y : M, θ x y ∧ x ≠ y := by
    by_contra h
    push Not at h
    exact hθ (Congruence.ext fun x y ↦ ⟨h x y, fun hxy ↦ hxy ▸ θ.refl x⟩)
  obtain ⟨a, b, hab, hne⟩ := hrel
  refine ⟨a, ⟨⟨⟨a, θ.refl a⟩, ⟨b, θ.symm hab⟩, fun heq ↦ hne (congrArg Subtype.val heq)⟩⟩,
    hidem.isSubuniverse_classOf θ a⟩

/-- An `L`-structure `M` is *congruence uniform* if all classes of each congruence on `M` have
equal cardinality. -/
def IsCongruenceUniform (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ∀ (θ : L.Congruence M) (a b : M), Cardinal.mk (θ.classOf a) = Cardinal.mk (θ.classOf b)

theorem isCongruenceUniform_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    IsCongruenceUniform L M =
      ∀ (θ : L.Congruence M) (a b : M),
        Cardinal.mk (θ.classOf a) = Cardinal.mk (θ.classOf b) := by
  rfl

@[simp, grind =]
theorem isCongruenceUniform_iff {L : Language.{u, v}} {M : Type w} [L.Structure M] :
    IsCongruenceUniform L M ↔
      ∀ (θ : L.Congruence M) (a b : M),
        Cardinal.mk (θ.classOf a) = Cardinal.mk (θ.classOf b) := by
  rfl

/-- On a congruence-uniform structure, every congruence class of a non-trivial congruence is
non-trivial. -/
theorem IsCongruenceUniform.nontrivial_classOf {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (huni : IsCongruenceUniform L M) {θ : L.Congruence M} (hθ : θ ≠ ⊥)
    (a : M) : Nontrivial (θ.classOf a) := by
  have hrel : ∃ x y : M, θ x y ∧ x ≠ y := by
    by_contra h
    push Not at h
    exact hθ (Congruence.ext fun x y ↦ ⟨h x y, fun hxy ↦ hxy ▸ θ.refl x⟩)
  obtain ⟨x, y, hxy, hne⟩ := hrel
  have hx_nontriv : Nontrivial (θ.classOf x) :=
    ⟨⟨⟨x, θ.refl x⟩, ⟨y, θ.symm hxy⟩, fun heq ↦ hne (congrArg Subtype.val heq)⟩⟩
  have hcard : 1 < Cardinal.mk (θ.classOf a) := by
    rw [huni θ a x]
    exact Cardinal.one_lt_iff_nontrivial.mpr hx_nontriv
  exact Cardinal.one_lt_iff_nontrivial.mp hcard

/-- A class `K` of bundled `L`-structures is *congruence uniform* if every member of `K` is. -/
def IsCongruenceUniformClass {L : Language.{u, v}} (K : Set (Bundled.{w} L.Structure)) : Prop :=
  ∀ A ∈ K, IsCongruenceUniform L A

theorem isCongruenceUniformClass_def {L : Language.{u, v}}
    (K : Set (Bundled.{w} L.Structure)) :
    IsCongruenceUniformClass K = ∀ A ∈ K, IsCongruenceUniform L A := by
  rfl

@[simp, grind =]
theorem isCongruenceUniformClass_iff {L : Language.{u, v}}
    {K : Set (Bundled.{w} L.Structure)} :
    IsCongruenceUniformClass K ↔ ∀ A ∈ K, IsCongruenceUniform L A := by
  rfl

/-- A unary term `v : L.Term (Fin 1)` satisfies the *unary idempotent law* on `M` if
`f(v(x), ..., v(x)) = v(x)` holds for every fundamental operation `f` and `x : M`. -/
def IsUnaryIdempotentTermOn (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (v : L.Term (Fin 1)) : Prop :=
  ∀ {n : ℕ} (f : L.Functions n) (x : M),
    Structure.funMap f (fun _ : Fin n ↦ v.realize ![x]) = v.realize ![x]

theorem isUnaryIdempotentTermOn_def (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (v : L.Term (Fin 1)) :
    IsUnaryIdempotentTermOn L M v =
      (∀ {n : ℕ} (f : L.Functions n) (x : M),
        Structure.funMap f (fun _ : Fin n ↦ v.realize ![x]) = v.realize ![x]) := by
  rfl

@[simp, grind =]
theorem isUnaryIdempotentTermOn_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {v : L.Term (Fin 1)} :
    IsUnaryIdempotentTermOn L M v ↔
      ∀ {n : ℕ} (f : L.Functions n) (x : M),
        Structure.funMap f (fun _ : Fin n ↦ v.realize ![x]) = v.realize ![x] := by
  rfl

/-- Every congruence on a nonempty structure admitting a unary idempotent term has a subuniverse
class. -/
theorem exists_isSubuniverse_classOf_of_unaryIdempotent {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [Nonempty M] {v : L.Term (Fin 1)}
    (hv : IsUnaryIdempotentTermOn L M v) (θ : L.Congruence M) :
    ∃ a : M, IsSubuniverse L M (θ.classOf a) := by
  obtain ⟨x⟩ := ‹Nonempty M›
  refine ⟨v.realize ![x], @fun n f y hy ↦ ?_⟩
  rw [Congruence.mem_classOf_iff, ← hv f x]
  exact θ.fun_equiv f hy

/-- Csákány's subuniverse-class theorem: over an algebraic language `L`, an equational variety `V`
has the property that every congruence on every non-trivial member of `V` has a subuniverse class
if and only if there exists a unary term `v` satisfying `IsUnaryIdempotentTermOn L A v` for all
`A ∈ V`. -/
theorem exists_unaryIdempotentTerm_iff_forall_subuniverse_class {L : Language.{u, v}}
    [L.IsAlgebraic] {V : Set (Bundled.{max u w} L.Structure)} (hV : IsEquationalVariety V) :
    (∀ A ∈ V, Nontrivial A → ∀ θ : L.Congruence A, ∃ a : A, IsSubuniverse L A (θ.classOf a)) ↔
      ∃ v : L.Term (Fin 1), ∀ A ∈ V, IsUnaryIdempotentTermOn L A v := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨v, hv⟩ A hA hnt θ ↦
    @exists_isSubuniverse_classOf_of_unaryIdempotent L A A.str hnt.to_nonempty v (hv A hA) θ⟩
  let X1 := ULift.{max u w} (Fin 1)
  let F1 := FreeAlgebra V X1
  have hF1_mem : Bundled.of (c := L.Structure) F1 ∈ V :=
    (isEquationalVariety_iff_eq_classHSP.mp hV).ge (freeAlgebra_mem_classHSP V X1)
  by_cases hnt : Nontrivial F1
  · obtain ⟨a, ha_sub⟩ := h (Bundled.of F1) hF1_mem hnt ⊥
    obtain ⟨v₀, rfl⟩ := FreeAlgebra.quotMk_surjective V X1 a
    refine ⟨v₀.relabel ULift.down, fun A hA n f x ↦ ?_⟩
    have hmem := ha_sub f (fun _ ↦ FreeAlgebra.quotMk V X1 v₀) fun _ ↦
      Congruence.self_mem_classOf _ _
    rw [Congruence.classOf_bot, Set.mem_singleton_iff] at hmem
    let φ : F1 →[L] A := FreeAlgebra.liftOfMem hA fun _ ↦ x
    have hid := congrArg φ hmem
    rw [φ.map_fun, FreeAlgebra.liftOfMem_quotMk] at hid
    rw [Term.realize_relabel]
    have hcomp : (![x] ∘ ULift.down : X1 → A) = fun _ ↦ x :=
      funext fun y ↦ by rw [Function.comp_apply, Fin.eq_zero y.down]; rfl
    have hfun : (φ ∘ fun _ : Fin n ↦ FreeAlgebra.quotMk V X1 v₀) =
        fun _ ↦ Term.realize (fun _ ↦ x) v₀ :=
      funext fun _ ↦ FreeAlgebra.liftOfMem_quotMk hA _ v₀
    rwa [hcomp, ← hfun]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine ⟨Term.var 0, fun A hA n f x ↦ ?_⟩
    have hu : FreeAlgebra.quotMk V X1 (Term.func f fun _ ↦ Term.var (ULift.up 0)) =
        FreeAlgebra.iot V X1 (ULift.up 0) := hnt.elim _ _
    let φ : F1 →[L] A := FreeAlgebra.liftOfMem hA fun _ ↦ x
    have hid := congrArg φ hu
    rw [FreeAlgebra.liftOfMem_quotMk, Term.realize_func, FreeAlgebra.liftOfMem_iot] at hid
    exact hid

end SubuniversesAndClasses

/-! ### Rees Congruences and Rees Algebras -/

section ReesAlgebras

/-- Binary Rees relation `(B × B) ∪ ω_M` associated to `B : Set M`. -/
def reesCongruenceRel {M : Type w} (B : Set M) (x y : M) : Prop :=
  (x ∈ B ∧ y ∈ B) ∨ x = y

theorem reesCongruenceRel_def {M : Type w} (B : Set M) (x y : M) :
    reesCongruenceRel B x y = ((x ∈ B ∧ y ∈ B) ∨ x = y) := by
  rfl

@[simp, grind =]
theorem reesCongruenceRel_iff {M : Type w} {B : Set M} {x y : M} :
    reesCongruenceRel B x y ↔ (x ∈ B ∧ y ∈ B) ∨ x = y := by
  rfl

/-- `reesCongruenceRel B` is an equivalence relation on `M` for every subset `B : Set M`. -/
theorem reesCongruenceRel_equivalence {M : Type w} (B : Set M) :
    Equivalence (reesCongruenceRel B) where
  refl _ := .inr rfl
  symm h := h.elim (fun ⟨hx, hy⟩ ↦ .inl ⟨hy, hx⟩) fun hxy ↦ .inr hxy.symm
  trans h₁ h₂ := by
    rcases h₁ with ⟨hx, hy⟩ | rfl
    · rcases h₂ with ⟨_, hz⟩ | rfl
      · exact .inl ⟨hx, hz⟩
      · exact .inl ⟨hx, hy⟩
    · exact h₂

/-- Construct the congruence `(B × B) ∪ ω_M` from unary-polynomial compatibility on `B`. -/
def reesRelCongruence {L : Language.{u, v}} (M : Type w) [L.Structure M] (B : Set M)
    (hpoly : ∀ (p : M → M), IsUnaryPolyOp L p → ∀ a ∈ B, ∀ b ∈ B,
      reesCongruenceRel B (p a) (p b)) :
    L.Congruence M where
  toSetoid := ⟨reesCongruenceRel B, reesCongruenceRel_equivalence B⟩
  fun_equiv' {n} f {x y} hxy := by
    let w : Fin (n + 1) → Fin n → M := fun m i ↦ if i.val < m.val then y i else x i
    have hw0 : w 0 = x := by ext i; simp [w]
    have hwn : w (Fin.last n) = y := by ext i; simp [w, i.isLt]
    rw [← hw0, ← hwn]
    refine Fin.induction
      (motive := fun m ↦ reesCongruenceRel B (Structure.funMap f (w 0)) (Structure.funMap f (w m)))
      ((reesCongruenceRel_equivalence B).refl _) (fun k ih ↦ ?_) (Fin.last n)
    have hstep : reesCongruenceRel B (Structure.funMap f (w k.castSucc))
        (Structure.funMap f (w k.succ)) := by
      rcases hxy k with ⟨hxk, hyk⟩ | heqk
      · have hwk0 : Function.update (w k.castSucc) k (x k) = w k.castSucc := by
          ext i; by_cases hik : i = k <;> simp [hik, w]
        have hwk1 : Function.update (w k.castSucc) k (y k) = w k.succ := by
          ext i; by_cases hik : i = k
          · subst hik; simp [w]
          · simp only [Function.update_of_ne hik, w, Fin.val_succ, Fin.val_castSucc]
            have hne : i.val ≠ k.val := fun he ↦ hik (Fin.ext he)
            by_cases hlt : i.val < k.val
            · simp [hlt, Nat.lt_succ_of_lt hlt]
            · have hlt' : ¬ i.val < k.val + 1 := by omega
              simp [hlt, hlt']
        rw [← hwk0, ← hwk1]
        exact hpoly _ (isUnaryPolyOp_update_funMap f (w k.castSucc) k) (x k) hxk (y k) hyk
      · have heqw : w k.castSucc = w k.succ := by
          ext i; by_cases hik : i = k
          · subst hik; simp [w, heqk]
          · simp only [w, Fin.val_succ, Fin.val_castSucc]
            have hne : i.val ≠ k.val := fun he ↦ hik (Fin.ext he)
            by_cases hlt : i.val < k.val
            · simp [hlt, Nat.lt_succ_of_lt hlt]
            · have hlt' : ¬ i.val < k.val + 1 := by omega
              simp [hlt, hlt']
        rw [heqw]; exact (reesCongruenceRel_equivalence B).refl _
    exact (reesCongruenceRel_equivalence B).trans ih hstep

@[simp, grind =]
theorem reesRelCongruence_rel {L : Language.{u, v}} {M : Type w} [L.Structure M] {B : Set M}
    (hpoly : ∀ (p : M → M), IsUnaryPolyOp L p → ∀ a ∈ B, ∀ b ∈ B,
      reesCongruenceRel B (p a) (p b)) (x y : M) :
    reesRelCongruence M B hpoly x y ↔ reesCongruenceRel B x y := by
  rfl

private lemma exists_congruence_reesRel_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (B : Set M) :
    (∃ θ : L.Congruence M, ∀ x y : M, θ x y ↔ reesCongruenceRel B x y) ↔
      ∀ (a b : M) (p : M → M), a ∈ B → b ∈ B → IsUnaryPolyOp L p →
        reesCongruenceRel B (p a) (p b) := by
  refine ⟨fun ⟨θ, hθ⟩ a b p ha hb hp ↦ ?_,
    fun h ↦ ⟨reesRelCongruence M B (fun p hp a ha b hb ↦ h a b p ha hb hp), fun _ _ ↦ Iff.rfl⟩⟩
  rw [← hθ]
  exact hp.congr_congruence θ ((hθ a b).mpr (.inl ⟨ha, hb⟩))

/-- A congruence `θ : L.Congruence M` is a *Rees congruence* if `θ` coincides with `(B × B) ∪ ω_M`
for some subuniverse `B` of `M`. -/
def IsReesCongruence (L : Language.{u, v}) {M : Type w} [L.Structure M]
    (θ : L.Congruence M) : Prop :=
  ∃ B : Set M, IsSubuniverse L M B ∧ ∀ x y : M, θ x y ↔ reesCongruenceRel B x y

theorem isReesCongruence_def (L : Language.{u, v}) {M : Type w} [L.Structure M]
    (θ : L.Congruence M) :
    IsReesCongruence L θ =
      ∃ B : Set M, IsSubuniverse L M B ∧ ∀ x y : M, θ x y ↔ reesCongruenceRel B x y := by
  rfl

@[simp, grind =]
theorem isReesCongruence_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {θ : L.Congruence M} :
    IsReesCongruence L θ ↔
      ∃ B : Set M, IsSubuniverse L M B ∧ ∀ x y : M, θ x y ↔ reesCongruenceRel B x y := by
  rfl

/-- An `L`-structure `M` is a *Rees algebra* if `(B × B) ∪ ω_M` is a congruence on `M` for every
subuniverse `B` of `M`. -/
def IsReesAlgebra (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ∀ B : Set M, IsSubuniverse L M B →
    ∃ θ : L.Congruence M, ∀ x y : M, θ x y ↔ reesCongruenceRel B x y

theorem isReesAlgebra_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    IsReesAlgebra L M =
      (∀ B : Set M, IsSubuniverse L M B →
        ∃ θ : L.Congruence M, ∀ x y : M, θ x y ↔ reesCongruenceRel B x y) := by
  rfl

@[simp, grind =]
theorem isReesAlgebra_iff {L : Language.{u, v}} {M : Type w} [L.Structure M] :
    IsReesAlgebra L M ↔
      ∀ B : Set M, IsSubuniverse L M B →
        ∃ θ : L.Congruence M, ∀ x y : M, θ x y ↔ reesCongruenceRel B x y := by
  rfl

/-- Unary-polynomial characterization of Rees algebras: `M` is a Rees algebra if and only if for
all `a, b : M` and every unary polynomial operation `p` on `M`, `(p a, p b)` belongs to
`(⟨{a, b}⟩ × ⟨{a, b}⟩) ∪ ω_M`. -/
theorem isReesAlgebra_iff_unaryPolyOp {L : Language.{u, v}} {M : Type w} [L.Structure M] :
    IsReesAlgebra L M ↔
      ∀ (a b : M) (p : M → M), IsUnaryPolyOp L p →
        reesCongruenceRel (Substructure.closure L ({a, b} : Set M) : Set M) (p a) (p b) := by
  refine ⟨fun h a b p hp ↦ ?_, fun h B hB ↦ (exists_congruence_reesRel_iff B).mpr ?_⟩
  · have hsub : IsSubuniverse L M (Substructure.closure L ({a, b} : Set M) : Set M) :=
      (Substructure.closure L ({a, b} : Set M)).isSubuniverse
    have ha : a ∈ (Substructure.closure L ({a, b} : Set M) : Set M) :=
      Substructure.subset_closure (by simp)
    have hb : b ∈ (Substructure.closure L ({a, b} : Set M) : Set M) :=
      Substructure.subset_closure (by simp)
    exact (exists_congruence_reesRel_iff _).mp (h _ hsub) a b p ha hb hp
  · intro a b p ha hb hp
    have hle : (Substructure.closure L ({a, b} : Set M) : Set M) ⊆ B := by
      change Substructure.closure L ({a, b} : Set M) ≤ hB.substructure
      exact Substructure.closure_le.mpr (Set.insert_subset ha (Set.singleton_subset_iff.mpr hb))
    rcases h a b p hp with ⟨hpa, hpb⟩ | heq
    · exact .inl ⟨hle hpa, hle hpb⟩
    · exact .inr heq

/-- Every substructure of a Rees algebra is a Rees algebra. -/
theorem IsReesAlgebra.substructure {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (hM : IsReesAlgebra L M) (S : L.Substructure M) : IsReesAlgebra L S := by
  intro B hB
  rw [exists_congruence_reesRel_iff]
  intro a b p ha hb hp
  obtain ⟨p', hp', hp'_eq⟩ := hp.liftSubstructure
  have hB' : IsSubuniverse L M (Subtype.val '' B) := by
    rintro n f x hx
    choose y hyB hy_eq using hx
    refine ⟨Structure.funMap f y, hB f y hyB, ?_⟩
    change (S.subtype.toHom (Structure.funMap f y)) = Structure.funMap f x
    rw [S.subtype.toHom.map_fun]
    exact congrArg (Structure.funMap f) (funext hy_eq)
  have hres := (exists_congruence_reesRel_iff _).mp (hM _ hB') a b p'
    ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ hp'
  rw [hp'_eq a, hp'_eq b] at hres
  rcases hres with ⟨⟨u, hu, hu_eq⟩, ⟨v, hv, hv_eq⟩⟩ | heq
  · exact .inl ⟨Subtype.ext hu_eq ▸ hu, Subtype.ext hv_eq ▸ hv⟩
  · exact .inr (Subtype.ext heq)

private lemma lift_unaryPolyOp_surjective {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (φ : M →[L] N) (hφ : Function.Surjective φ)
    {p : N → N} (hp : IsUnaryPolyOp L p) :
    ∃ p' : M → M, IsUnaryPolyOp L p' ∧ ∀ x : M, φ (p' x) = p (φ x) := by
  induction hp with
  | id => exact ⟨fun x ↦ x, .id, fun _ ↦ rfl⟩
  | const d =>
    obtain ⟨c, rfl⟩ := hφ d
    exact ⟨fun _ ↦ c, .const c, fun _ ↦ rfl⟩
  | funMap f _ ih =>
    choose g hg hfg using ih
    refine ⟨fun x ↦ Structure.funMap f (fun i ↦ g i x), .funMap f hg, fun x ↦ ?_⟩
    rw [φ.map_fun]
    exact congrArg (Structure.funMap f) (funext fun i ↦ hfg i x)

/-- Every surjective homomorphic image of a Rees algebra is a Rees algebra. -/
theorem IsReesAlgebra.of_surjective {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (hM : IsReesAlgebra L M)
    (φ : M →[L] N) (hφ : Function.Surjective φ) : IsReesAlgebra L N := by
  intro S hS
  rw [exists_congruence_reesRel_iff]
  intro a b p ha hb hp
  obtain ⟨a', rfl⟩ := hφ a
  obtain ⟨b', rfl⟩ := hφ b
  obtain ⟨p', hp', hpp'⟩ := lift_unaryPolyOp_surjective φ hφ hp
  have hpre : IsSubuniverse L M (φ ⁻¹' S) := by
    intro n f x hx
    change φ (Structure.funMap f x) ∈ S
    rw [φ.map_fun]
    exact hS f (fun i ↦ φ (x i)) hx
  have hres := (exists_congruence_reesRel_iff (φ ⁻¹' S)).mp (hM (φ ⁻¹' S) hpre) a' b' p'
    ha hb hp'
  rw [← hpp' a', ← hpp' b']
  rcases hres with ⟨h1, h2⟩ | heq
  · exact .inl ⟨h1, h2⟩
  · exact .inr (congrArg φ heq)

/-- An `L`-structure `M` is a Rees algebra if and only if every finitely generated substructure
of `M` is a Rees algebra. -/
theorem isReesAlgebra_iff_finitelyGenerated_substructure {L : Language.{u, v}} {M : Type w}
    [L.Structure M] :
    IsReesAlgebra L M ↔
      ∀ (F : Finset M), IsReesAlgebra L (Substructure.closure L (F : Set M)) := by
  refine ⟨fun h F ↦ h.substructure (Substructure.closure L (F : Set M)),
    fun h ↦ isReesAlgebra_iff_unaryPolyOp.mpr fun a b p hp ↦ ?_⟩
  classical
  obtain ⟨r, t, u, htu⟩ := isUnaryPolyOp_iff_exists_term.mp hp
  let F : Finset M := {a, b} ∪ Finset.univ.image u
  let S : L.Substructure M := Substructure.closure L (F : Set M)
  have haS : a ∈ S := Substructure.subset_closure (Finset.mem_coe.mpr (by simp [F]))
  have hbS : b ∈ S := Substructure.subset_closure (Finset.mem_coe.mpr (by simp [F]))
  have huS : ∀ i : Fin r, u i ∈ S := fun i ↦
    Substructure.subset_closure (Finset.mem_coe.mpr (by simp [F]))
  let pS : S → S := fun z ↦ t.realize (Sum.elim (fun _ ↦ z) fun i ↦ ⟨u i, huS i⟩)
  have hpS : IsUnaryPolyOp L pS := by
    clear htu
    induction t with
    | var k =>
      cases k with
      | inl _ => exact .id
      | inr i => exact @IsUnaryPolyOp.const L S _ ⟨u i, huS i⟩
    | func f _ ih => exact .funMap f ih
  have hpS_coe : ∀ z : S, (pS z : M) = p z.val := fun z ↦ by
    rw [htu z.val]
    have h1 : (pS z : M) = S.subtype.toHom (pS z) := rfl
    rw [h1]
    change S.subtype.toHom (t.realize (Sum.elim (fun _ ↦ z) fun i ↦ ⟨u i, huS i⟩)) = _
    rw [← HomClass.realize_term S.subtype.toHom]
    exact congrArg t.realize (funext fun k ↦ by cases k <;> rfl)
  have hS_rees := isReesAlgebra_iff_unaryPolyOp.mp (h F) ⟨a, haS⟩ ⟨b, hbS⟩ pS hpS
  have hcl_sub : ∀ x : S, x ∈ Substructure.closure L ({(⟨a, haS⟩ : S), ⟨b, hbS⟩} : Set S) →
      (x : M) ∈ Substructure.closure L ({a, b} : Set M) := by
    intro x hx
    have hle : Substructure.closure L ({(⟨a, haS⟩ : S), ⟨b, hbS⟩} : Set S) ≤
        (Substructure.closure L ({a, b} : Set M)).comap S.subtype.toHom := by
      refine Substructure.closure_le.mpr ?_
      rintro y (rfl | rfl) <;> exact Substructure.subset_closure (by simp)
    exact hle hx
  rw [← hpS_coe ⟨a, haS⟩, ← hpS_coe ⟨b, hbS⟩]
  rcases hS_rees with ⟨h1, h2⟩ | heq
  · exact .inl ⟨hcl_sub _ h1, hcl_sub _ h2⟩
  · exact .inr (congrArg Subtype.val heq)

/-- Over `Language.empty`, every structure `M` is a Rees algebra. -/
theorem isReesAlgebra_empty (M : Type w) [Language.empty.Structure M] :
    IsReesAlgebra Language.empty M := by
  intro B _
  exact ⟨{ toSetoid := ⟨reesCongruenceRel B, reesCongruenceRel_equivalence B⟩
           fun_equiv' := fun f _ ↦ f.elim }, fun _ _ ↦ Iff.rfl⟩

/-- Over `binLanguage`, the product `BoolXor × BoolXor` is not a Rees algebra. -/
theorem not_isReesAlgebra_boolXor_prod :
    ¬ IsReesAlgebra binLanguage (BoolXor × BoolXor) := by
  intro hrees
  let B : Set (BoolXor × BoolXor) := {(⟨false⟩, ⟨false⟩), (⟨true⟩, ⟨false⟩)}
  have hB : IsSubuniverse binLanguage (BoolXor × BoolXor) B := by
    rintro n f x hx
    rcases n with _ | _ | _ | _
    · exact f.elim
    · exact f.elim
    · have hx0 : x 0 = (⟨false⟩, ⟨false⟩) ∨ x 0 = (⟨true⟩, ⟨false⟩) := by simpa [B] using hx 0
      have hx1 : x 1 = (⟨false⟩, ⟨false⟩) ∨ x 1 = (⟨true⟩, ⟨false⟩) := by simpa [B] using hx 1
      rcases hx0 with h0 | h0 <;> rcases hx1 with h1 | h1 <;>
      · change (⟨((x 0).1.toBool != (x 1).1.toBool)⟩,
          ⟨((x 0).2.toBool != (x 1).2.toBool)⟩) ∈ B
        rw [h0, h1]; simp [B]
    · exact f.elim
  obtain ⟨θ, hθ⟩ := hrees B hB
  have h01 : θ (⟨false⟩, ⟨false⟩) (⟨true⟩, ⟨false⟩) :=
    (hθ _ _).mpr (.inl ⟨.inl rfl, .inr rfl⟩)
  have hmul : θ
      (Structure.funMap (L := binLanguage) binOp ![(⟨false⟩, ⟨false⟩), (⟨false⟩, ⟨true⟩)])
      (Structure.funMap (L := binLanguage) binOp ![(⟨true⟩, ⟨false⟩), (⟨false⟩, ⟨true⟩)]) :=
    θ.fun_equiv binOp fun i ↦ by fin_cases i; exacts [h01, θ.refl _]
  have hrel := (hθ _ _).mp hmul
  rcases hrel with ⟨hL, _⟩ | heq
  · rcases hL with hL | hL
    · exact Bool.false_ne_true (congrArg (fun p : BoolXor × BoolXor ↦ p.2.toBool) hL).symm
    · exact Bool.false_ne_true (congrArg (fun p : BoolXor × BoolXor ↦ p.2.toBool) hL).symm
  · exact Bool.false_ne_true (congrArg (fun p : BoolXor × BoolXor ↦ p.1.toBool) heq)

/-- Over `binLanguage`, `BoolXor` is congruence uniform (`[a]θ ≃ [b]θ` via `y ↦ y ⊕ a ⊕ b`). -/
theorem isCongruenceUniform_boolXor :
    IsCongruenceUniform binLanguage BoolXor := by
  rw [isCongruenceUniform_iff]
  intro θ a b
  have hshift : ∀ {u v c : BoolXor}, θ u v →
      θ (Structure.funMap (L := binLanguage) binOp ![u, c])
        (Structure.funMap (L := binLanguage) binOp ![v, c]) := fun {u v c} huv ↦
    θ.fun_equiv binOp fun i ↦ by fin_cases i; exacts [huv, θ.refl c]
  let f : θ.classOf a → θ.classOf b := fun y ↦
    ⟨Structure.funMap (L := binLanguage) binOp
      ![Structure.funMap (L := binLanguage) binOp ![y.val, a], b], by
      rw [Congruence.mem_classOf_iff]
      have h1 := hshift (c := a) (Congruence.mem_classOf_iff.mp y.property)
      have h2 := hshift (c := b) h1
      have hmid : Structure.funMap (L := binLanguage) binOp
          ![Structure.funMap (L := binLanguage) binOp ![a, a], b] = b := by
        cases a with | ofBool a => cases b with | ofBool b =>
        change (⟨((a != a) != b)⟩ : BoolXor) = ⟨b⟩
        cases a <;> cases b <;> rfl
      simpa only [hmid] using h2⟩
  let g : θ.classOf b → θ.classOf a := fun z ↦
    ⟨Structure.funMap (L := binLanguage) binOp
      ![Structure.funMap (L := binLanguage) binOp ![z.val, b], a], by
      rw [Congruence.mem_classOf_iff]
      have h1 := hshift (c := b) (Congruence.mem_classOf_iff.mp z.property)
      have h2 := hshift (c := a) h1
      have hmid : Structure.funMap (L := binLanguage) binOp
          ![Structure.funMap (L := binLanguage) binOp ![b, b], a] = a := by
        cases a with | ofBool a => cases b with | ofBool b =>
        change (⟨((b != b) != a)⟩ : BoolXor) = ⟨a⟩
        cases a <;> cases b <;> rfl
      simpa only [hmid] using h2⟩
  refine Cardinal.eq.mpr ⟨⟨f, g, fun ⟨y, _⟩ ↦ Subtype.ext ?_, fun ⟨z, _⟩ ↦ Subtype.ext ?_⟩⟩
  · cases y with | ofBool y => cases a with | ofBool a => cases b with | ofBool b =>
    change (⟨((((y != a) != b) != b) != a)⟩ : BoolXor) = ⟨y⟩
    cases y <;> cases a <;> cases b <;> rfl
  · cases z with | ofBool z => cases a with | ofBool a => cases b with | ofBool b =>
    change (⟨((((z != b) != a) != a) != b)⟩ : BoolXor) = ⟨z⟩
    cases z <;> cases a <;> cases b <;> rfl

end ReesAlgebras

end FirstOrder.Language
