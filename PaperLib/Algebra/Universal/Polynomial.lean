module

public import PaperLib.ModelTheory.UniversalAlgebra.Subdirect
public import PaperLib.ModelTheory.UniversalAlgebra.Variety

/-!
# Polynomial Operations, Mal'cev Chains, Pushforward Congruences, and Permutability

This module develops unary and $(1 + |\iota|)$-ary polynomial operations on first-order structures
over `FirstOrder.Language`, proves their syntactic term representation and substructure lifting,
establishes Mal'cev's congruence generation theorem (`Congruence.MalcevStep`), introduces covariant
pushforward congruences `Congruence.map` with their Galois connection to `Congruence.comap`,
Ursini's direct-image formulas, and the surjective correspondence `Congruence.surjectiveOrderIso`,
proves Zorn coatomicity under compact top congruences, develops alternating chains
(`Congruence.AltChain`), relational composition (`Congruence.relComp`), and the permuting join
theorem (`Congruence.permutes_iff_sup_eq_relComp`), and provides separation models on Boolean
`XOR`/`AND` algebras (`BoolXor`, `BoolAnd` over `binLanguage`) and `(ℕ, ∅)` over `Language.empty`.

## Main declarations

- `FirstOrder.Language.freeAlgebra_mem_classS_classP`,
  `FirstOrder.Language.freeAlgebra_mem_classHSP`, `FirstOrder.Language.quotient_mem_classHSP`,
  `FirstOrder.Language.pi_mem_classHSP`, `FirstOrder.Language.prod_mem_classHSP`,
  `FirstOrder.Language.IsEquationalVariety.substructure_mem`,
  `FirstOrder.Language.IsEquationalVariety.quotient_mem`,
  `FirstOrder.Language.IsEquationalVariety.prod_mem`,
  `FirstOrder.Language.IsEquationalVariety.pi_mem`,
  `FirstOrder.Language.Congruence.conGenSet_range`,
  `FirstOrder.Language.Congruence.isCompactElement_conGenSet_range`: variety membership and closure
  properties of `classHSP`, `IsEquationalVariety`, and relativized free structures, plus indexed
  pair-set congruence generation.
- `FirstOrder.Language.IsUnaryPolyOp`, `FirstOrder.Language.isUnaryPolyOp_iff_exists_term`,
  `FirstOrder.Language.IsUnaryPolyOp.liftSubstructure`, `FirstOrder.Language.IsPolyOp`,
  `FirstOrder.Language.IsPolyOp.liftSubstructure`: unary and $(1 + |\iota|)$-ary matrix polynomial
  operations, congruence compatibility, composition, syntactic term representation, and lifting.
- `FirstOrder.Language.Congruence.MalcevStep`,
  `FirstOrder.Language.Congruence.conGen_iff_reflTransGen_malcevStep`,
  `FirstOrder.Language.Congruence.conGenSet_iff_reflTransGen_malcevStep`,
  `FirstOrder.Language.Congruence.principal_iff_reflTransGen_malcevStep`: Mal'cev's congruence
  generation theorem.
- `FirstOrder.Language.Congruence.map`, `FirstOrder.Language.Congruence.gc_map_comap`,
  `FirstOrder.Language.Congruence.map_rel_of_surjective_of_ker_le`,
  `FirstOrder.Language.Congruence.comap_map_of_surjective`,
  `FirstOrder.Language.Congruence.surjectiveOrderIso`,
  `FirstOrder.Language.Congruence.exists_isCoatom_le_of_isCompactElement_top`: pushforward
  congruences, Ursini's lemmas, surjective lattice correspondence, and Zorn coatomicity.
- `FirstOrder.Language.Congruence.AltChain`,
  `FirstOrder.Language.Congruence.sup_rel_iff_exists_altChain`,
  `FirstOrder.Language.Congruence.relComp`, `FirstOrder.Language.Congruence.Permutes`,
  `FirstOrder.Language.Congruence.permutes_iff_sup_eq_relComp`: alternating congruence joins,
  relational composition, and permuting congruences.
- `FirstOrder.Language.binLanguage`, `FirstOrder.Language.BoolXor`,
  `FirstOrder.Language.boolXorAddHom`, `FirstOrder.Language.BoolAnd`,
  `FirstOrder.Language.IsPolyOp.bxor_invariant`, `FirstOrder.Language.not_isPolyOp_boolXor_and`,
  `FirstOrder.Language.not_isCompactElement_top_empty_nat`,
  `FirstOrder.Language.not_permutes_principal_empty_nat`: Boolean and empty-language separation.
-/

@[expose] public section

universe u v w w'

private lemma exists_sigma_fin_equiv :
    ∀ (n : ℕ) (r : Fin n → ℕ), ∃ N : ℕ, Nonempty ((Σ i : Fin n, Fin (r i)) ≃ Fin N)
  | 0, _ => ⟨0, ⟨⟨fun ⟨i, _⟩ ↦ i.elim0, fun i ↦ i.elim0, fun ⟨i, _⟩ ↦ i.elim0, fun i ↦ i.elim0⟩⟩⟩
  | n + 1, r => by
    obtain ⟨N, ⟨e⟩⟩ := exists_sigma_fin_equiv n (fun i ↦ r i.succ)
    let split : (Σ i : Fin (n + 1), Fin (r i)) ≃ Fin (r 0) ⊕ (Σ i : Fin n, Fin (r i.succ)) :=
      { toFun := fun ⟨i, j⟩ ↦ Fin.cases (fun j₀ ↦ Sum.inl j₀) (fun k jk ↦ Sum.inr ⟨k, jk⟩) i j
        invFun := Sum.elim (fun j₀ ↦ ⟨0, j₀⟩) (fun ⟨k, jk⟩ ↦ ⟨k.succ, jk⟩)
        left_inv := fun ⟨i, j⟩ ↦ Fin.cases (fun _ ↦ rfl) (fun _ _ ↦ rfl) i j
        right_inv := by rintro (j₀ | ⟨k, jk⟩) <;> rfl }
    exact ⟨r 0 + N, ⟨(split.trans (Equiv.sumCongr (Equiv.refl _) e)).trans finSumFinEquiv⟩⟩

namespace FirstOrder.Language

/-! ### FreeAlgebra Variety Membership and Indexed Congruence Generation -/

section FreeAlgebraAndIndexedGen
open CategoryTheory (Bundled)
variable {L : Language.{u, v}}
/-- Over an algebraic language `L`, `FreeAlgebra K α` embeds into a direct product of members of
`K`, hence belongs to `classS (classP K)`. -/
theorem freeAlgebra_mem_classS_classP [L.IsAlgebraic]
    (K : Set (Bundled.{max u w} L.Structure)) (α : Type (max u w)) :
    Bundled.of (c := L.Structure) (FreeAlgebra K α) ∈ classS (classP K) :=
  mem_classS_of_embedding
    (pi_mem_classP (FreeAlgebra.separatingStruct_mem K α)) (FreeAlgebra.residualEmbedding K α)

/-- Over an algebraic language `L`, `FreeAlgebra K α` belongs to the variety `classHSP K`. -/
theorem freeAlgebra_mem_classHSP [L.IsAlgebraic]
    (K : Set (Bundled.{max u w} L.Structure)) (α : Type (max u w)) :
    Bundled.of (c := L.Structure) (FreeAlgebra K α) ∈ classHSP K :=
  mem_classHSP_iff.mpr (subset_classH _ (freeAlgebra_mem_classS_classP K α))

/-- Every variety `classHSP K` is closed under congruence quotients `χ.Quotient`. -/
theorem quotient_mem_classHSP {K : Set (Bundled.{w} L.Structure)}
    {M : Bundled.{w} L.Structure} (hM : M ∈ classHSP K) (χ : L.Congruence M) :
    Bundled.of (c := L.Structure) χ.Quotient ∈ classHSP K := by
  rw [← classH_classHSP K]; exact mem_classH_of_surjective hM χ.quotMk χ.quotMk_surjective

/-- Every variety `classHSP K` is closed under indexed direct products `∀ i : ι, A i`. -/
theorem pi_mem_classHSP {K : Set (Bundled.{w} L.Structure)} {ι : Type w}
    {A : ι → Bundled.{w} L.Structure} (hA : ∀ i, A i ∈ classHSP K) :
    Bundled.of (c := L.Structure) (∀ i, A i) ∈ classHSP K := by
  rw [← classP_classHSP K]; exact pi_mem_classP hA

/-- Every variety `classHSP K` is closed under binary direct products `A × B`. -/
theorem prod_mem_classHSP {K : Set (Bundled.{w} L.Structure)}
    {A B : Bundled.{w} L.Structure} (hA : A ∈ classHSP K) (hB : B ∈ classHSP K) :
    Bundled.of (c := L.Structure) (A × B) ∈ classHSP K := by
  let fam : ULift.{w} Bool → Bundled.{w} L.Structure := fun b ↦ if b.down then A else B
  have hfam : ∀ b, fam b ∈ classHSP K := fun ⟨b⟩ ↦ by cases b <;> assumption
  let e : (A × B) ≃[L] ∀ b : ULift.{w} Bool, fam b :=
    ⟨⟨fun p b ↦ match b with | ⟨true⟩ => p.1 | ⟨false⟩ => p.2, fun g ↦ (g ⟨true⟩, g ⟨false⟩),
      fun _ ↦ rfl, fun g ↦ funext fun ⟨b⟩ ↦ by cases b <;> rfl⟩,
     fun _ _ ↦ funext fun ⟨b⟩ ↦ by cases b <;> rfl,
     fun _ _ ↦ ⟨fun h ↦ ⟨h ⟨true⟩, h ⟨false⟩⟩, fun ⟨h₁, h₂⟩ ⟨b⟩ ↦ by cases b; exacts [h₂, h₁]⟩⟩
  exact mem_classHSP_of_equiv (pi_mem_classHSP hfam) e.symm

namespace IsEquationalVariety
variable {V : Set (Bundled.{w} L.Structure)}
/-- Every equational variety `V` is closed under `L`-substructures. -/
theorem substructure_mem (hV : IsEquationalVariety V) {A : Bundled.{w} L.Structure} (hA : A ∈ V)
    (S : L.Substructure A) : Bundled.of (c := L.Structure) S ∈ V :=
  let ⟨_, hE⟩ := hV; hE ▸ fun e he ↦ S.subtype.satisfiesEquation ((hE ▸ hA) e he)

/-- Every equational variety `V` is closed under congruence quotients `θ.Quotient`. -/
theorem quotient_mem (hV : IsEquationalVariety V) {A : Bundled.{w} L.Structure} (hA : A ∈ V)
    (θ : L.Congruence A) : Bundled.of (c := L.Structure) θ.Quotient ∈ V :=
  let ⟨_, hE⟩ := hV
  hE ▸ fun e he ↦ SatisfiesEquation.of_surjective θ.quotMk θ.quotMk_surjective ((hE ▸ hA) e he)

/-- Every equational variety `V` is closed under binary direct products `A × B`. -/
theorem prod_mem (hV : IsEquationalVariety V) {A B : Bundled.{w} L.Structure} (hA : A ∈ V)
    (hB : B ∈ V) : Bundled.of (c := L.Structure) (A × B) ∈ V :=
  let ⟨_, hE⟩ := hV; hE ▸ fun e he ↦ ((hE ▸ hA) e he).prod ((hE ▸ hB) e he)

/-- Every equational variety `V` is closed under indexed direct products `∀ i : ι, A i`. -/
theorem pi_mem (hV : IsEquationalVariety V) {ι : Type w} {A : ι → Bundled.{w} L.Structure}
    (hA : ∀ i, A i ∈ V) : Bundled.of (c := L.Structure) (∀ i, A i) ∈ V :=
  let ⟨_, hE⟩ := hV; hE ▸ fun e he ↦ SatisfiesEquation.pi fun i ↦ (hE ▸ hA i) e he
end IsEquationalVariety

namespace Congruence
variable {M : Type w} [L.Structure M]
/-- The congruence generated by `Set.range g` equals `⨆ i, principal (g i).1 (g i).2`. -/
theorem conGenSet_range {ι : Type*} (g : ι → M × M) :
    conGenSet (L := L) (Set.range g) = ⨆ i, principal (L := L) (g i).1 (g i).2 := by
  refine le_antisymm (conGenSet_le_iff.mpr ?_) (iSup_le fun i ↦ ?_)
  · rintro _ ⟨i, rfl⟩
    exact le_iSup (fun j ↦ principal (L := L) (g j).1 (g j).2) i (self_principal (g i).1 (g i).2)
  · exact principal_le_iff.mpr (le_conGenSet_of_mem ⟨i, rfl⟩)

/-- Over a finite index type `ι`, `conGenSet (Set.range g)` is compact in `L.Congruence M`. -/
theorem isCompactElement_conGenSet_range {ι : Type*} [Finite ι] (g : ι → M × M) :
    IsCompactElement (conGenSet (L := L) (Set.range g)) := by
  rw [conGenSet_range]
  exact IsCompactElement.iSup fun i ↦ isCompactElement_principal (g i).1 (g i).2
end Congruence
end FreeAlgebraAndIndexedGen

/-! ### Unary and Matrix Polynomial Operations -/

section PolynomialOperations
/-- Inductive characterization of a unary polynomial (translation) operation `p : M → M` on an
`L`-structure `M`, generated by the identity map, constant maps, and function symbols of `L`. -/
inductive IsUnaryPolyOp (L : Language.{u, v}) {M : Type w} [L.Structure M] : (M → M) → Prop
  /-- Identity unary polynomial `x ↦ x`. -/
  | id : IsUnaryPolyOp L (fun x ↦ x)
  /-- Constant unary polynomial `x ↦ c` for `c : M`. -/
  | const (c : M) : IsUnaryPolyOp L (fun _ ↦ c)
  /-- Pointwise composition of unary polynomials with an `n`-ary function symbol of `L`. -/
  | funMap {n : ℕ} (f : L.Functions n) {g : Fin n → M → M} :
      (∀ i, IsUnaryPolyOp L (g i)) → IsUnaryPolyOp L (fun x ↦ Structure.funMap f (fun i ↦ g i x))

/-- Inductive characterization of a `(1 + |ι|)`-ary matrix polynomial `t : M → (ι → M) → M` on `M`,
generated by projections, constant elements of `M`, and function symbols of `L`. -/
inductive IsPolyOp (L : Language.{u, v}) {M : Type w} [L.Structure M] {ι : Type*} :
    (M → (ι → M) → M) → Prop
  /-- Distinguished first projection `(a, u) ↦ a`. -/
  | fst : IsPolyOp L (fun a _ ↦ a)
  /-- Auxiliary coordinate projection `(a, u) ↦ u i` for `i : ι`. -/
  | proj (i : ι) : IsPolyOp L (fun _ u ↦ u i)
  /-- Constant polynomial operation `(a, u) ↦ c` for `c : M`. -/
  | const (c : M) : IsPolyOp L (fun _ _ ↦ c)
  /-- Pointwise composition of polynomial operations with an `n`-ary function symbol of `L`. -/
  | funMap {n : ℕ} (f : L.Functions n) {g : Fin n → M → (ι → M) → M} :
      (∀ j, IsPolyOp L (g j)) → IsPolyOp L (fun a u ↦ Structure.funMap f (fun j ↦ g j a u))
variable {L : Language.{u, v}} {M : Type w} [L.Structure M]
/-- Disjunctive inversion characterization of `IsUnaryPolyOp L p`. -/
@[grind =] theorem isUnaryPolyOp_iff {p : M → M} :
    IsUnaryPolyOp L p ↔ (p = fun x ↦ x) ∨ (∃ c : M, p = fun _ ↦ c) ∨
      ∃ (n : ℕ) (f : L.Functions n) (g : Fin n → M → M),
        (∀ i, IsUnaryPolyOp L (g i)) ∧ p = fun x ↦ Structure.funMap f (fun i ↦ g i x) :=
  ⟨by rintro (_ | ⟨c⟩ | ⟨f, hg⟩)
      exacts [.inl rfl, .inr (.inl ⟨c, rfl⟩), .inr (.inr ⟨_, f, _, hg, rfl⟩)],
   by rintro (rfl | ⟨c, rfl⟩ | ⟨_, f, _, hg, rfl⟩); exacts [.id, .const c, .funMap f hg]⟩

/-- Unary polynomial operations on `M` are closed under functional composition. -/
theorem IsUnaryPolyOp.comp {p q : M → M} (hp : IsUnaryPolyOp L p) (hq : IsUnaryPolyOp L q) :
    IsUnaryPolyOp L (fun x ↦ p (q x)) := by
  induction hp with
  | id => exact hq | const c => exact .const c | funMap f _ ih => exact .funMap f ih

/-- Every unary polynomial operation on `M` preserves every congruence `c : L.Congruence M`. -/
theorem IsUnaryPolyOp.congr_congruence {p : M → M} (hp : IsUnaryPolyOp L p) (c : L.Congruence M)
    {x y : M} (h : c x y) : c (p x) (p y) := by
  induction hp with
  | id => exact h | const a => exact c.refl a | funMap f _ ih => exact c.fun_equiv f ih

/-- Freezing all coordinates of `Structure.funMap f` except `k` yields a unary polynomial on `M`. -/
theorem isUnaryPolyOp_update_funMap {n : ℕ} (f : L.Functions n) (v : Fin n → M) (k : Fin n) :
    IsUnaryPolyOp L (fun z ↦ Structure.funMap f (Function.update v k z)) := by
  have hfun : (fun z ↦ Structure.funMap f (Function.update v k z)) =
      fun z ↦ Structure.funMap f (fun i ↦ if i = k then z else v i) :=
    funext fun z ↦ congrArg (Structure.funMap f) (funext fun i ↦ Function.update_apply v k z i)
  rw [hfun]
  refine IsUnaryPolyOp.funMap f (g := fun i z ↦ if i = k then z else v i) fun i ↦ ?_
  split_ifs
  · exact .id
  · exact .const (v i)

/-- Every unary polynomial operation on an `L`-substructure `S` lifts to the ambient `M`. -/
theorem IsUnaryPolyOp.liftSubstructure {S : L.Substructure M} {p : S → S}
    (hp : IsUnaryPolyOp L p) : ∃ p' : M → M, IsUnaryPolyOp L p' ∧ ∀ x : S, p' x = p x := by
  induction hp with
  | id => exact ⟨fun x ↦ x, .id, fun _ ↦ rfl⟩
  | const c => exact ⟨fun _ ↦ (c : M), .const (c : M), fun _ ↦ rfl⟩
  | funMap f _ ih =>
    choose g' hg' hval using ih
    exact ⟨fun x ↦ Structure.funMap f (fun i ↦ g' i x), .funMap f hg',
      fun x ↦ congrArg (Structure.funMap f) (funext fun i ↦ hval i x)⟩

private lemma isUnaryPolyOp_realize_sum {α : Type*} (t : L.Term (Unit ⊕ α)) (p : α → M) :
    IsUnaryPolyOp L (fun z ↦ t.realize (Sum.elim (fun _ ↦ z) p)) := by
  induction t with
  | var k => cases k with | inl _ => exact .id | inr a => exact .const (p a)
  | func f _ ih => exact .funMap f ih

/-- **Syntactic Term Representation of Unary Polynomials**: `q : M → M` satisfies `IsUnaryPolyOp`
iff `q` realizes a term `t : L.Term (Unit ⊕ Fin r)` with parameters `p : Fin r → M`. -/
theorem isUnaryPolyOp_iff_exists_term {q : M → M} :
    IsUnaryPolyOp L q ↔ ∃ (r : ℕ) (t : L.Term (Unit ⊕ Fin r)) (p : Fin r → M),
      ∀ z, q z = t.realize (Sum.elim (fun _ ↦ z) p) := by
  refine ⟨fun hq ↦ ?_, fun ⟨r, t, p, htp⟩ ↦ funext htp ▸ isUnaryPolyOp_realize_sum t p⟩
  induction hq with
  | id => exact ⟨0, Term.var (Sum.inl ()), Fin.elim0, fun _ ↦ rfl⟩
  | const c => exact ⟨1, Term.var (Sum.inr 0), fun _ ↦ c, fun _ ↦ rfl⟩
  | @funMap n f g _ ih =>
    choose r t p htp using ih
    obtain ⟨N, ⟨e⟩⟩ := exists_sigma_fin_equiv n r
    let evalPair : (Σ i : Fin n, Fin (r i)) → M := fun s ↦ p s.1 s.2
    refine ⟨N, Term.func f (fun i ↦ (t i).relabel (Sum.map id fun j ↦ e ⟨i, j⟩)),
      fun k ↦ evalPair (e.symm k), fun z ↦ ?_⟩
    rw [Term.realize_func]
    refine congrArg (Structure.funMap f) (funext fun i ↦ ?_)
    rw [htp i z, Term.realize_relabel]
    exact congrArg (t i).realize (funext fun u ↦
      Sum.rec (fun _ ↦ rfl) (fun j ↦ (congrArg evalPair (e.symm_apply_apply ⟨i, j⟩)).symm) u)

/-- Disjunctive inversion characterization of `(1 + |ι|)`-ary polynomial operations
`IsPolyOp L t`. -/
@[grind =] theorem isPolyOp_iff {ι : Type*} {t : M → (ι → M) → M} :
    IsPolyOp L t ↔ (t = fun a _ ↦ a) ∨ (∃ i : ι, t = fun _ u ↦ u i) ∨
      (∃ c : M, t = fun _ _ ↦ c) ∨
      ∃ (n : ℕ) (f : L.Functions n) (g : Fin n → M → (ι → M) → M),
        (∀ j, IsPolyOp L (g j)) ∧ t = fun a u ↦ Structure.funMap f (fun j ↦ g j a u) :=
  ⟨by rintro (_ | ⟨i⟩ | ⟨c⟩ | ⟨f, hg⟩)
      exacts [.inl rfl, .inr (.inl ⟨i, rfl⟩), .inr (.inr (.inl ⟨c, rfl⟩)),
        .inr (.inr (.inr ⟨_, f, _, hg, rfl⟩))],
   by rintro (rfl | ⟨i, rfl⟩ | ⟨c, rfl⟩ | ⟨_, f, _, hg, rfl⟩)
      exacts [.fst, .proj i, .const c, .funMap f hg]⟩

/-- Every `(1 + |ι|)`-ary polynomial operation preserves any congruence `c : L.Congruence M`
jointly across its distinguished and auxiliary arguments. -/
theorem IsPolyOp.congr_congruence {ι : Type*} {t : M → (ι → M) → M} (ht : IsPolyOp L t)
    (c : L.Congruence M) {a b : M} (hab : c a b) {u v : ι → M} (huv : ∀ i, c (u i) (v i)) :
    c (t a u) (t b v) := by
  induction ht with
  | fst => exact hab | proj i => exact huv i
  | const m => exact c.refl m | funMap f _ ih => exact c.fun_equiv f ih

/-- Reindexing auxiliary coordinates along `σ : ι' → ι` preserves `IsPolyOp`. -/
theorem IsPolyOp.reindex {ι ι' : Type*} {t : M → (ι' → M) → M} (ht : IsPolyOp L t)
    (σ : ι' → ι) : IsPolyOp L (fun a (u : ι → M) ↦ t a (u ∘ σ)) := by
  induction ht with
  | fst => exact .fst | proj i => exact .proj (σ i)
  | const c => exact .const c | funMap f _ ih => exact .funMap f ih

/-- Fixing the auxiliary tuple `u : ι → M` in `t` yields a unary polynomial `x ↦ t x u`. -/
theorem IsPolyOp.isUnaryPolyOp_fst {ι : Type*} {t : M → (ι → M) → M} (ht : IsPolyOp L t)
    (u : ι → M) : IsUnaryPolyOp L (fun x ↦ t x u) := by
  induction ht with
  | fst => exact .id | proj i => exact .const (u i)
  | const c => exact .const c | funMap f _ ih => exact .funMap f ih

/-- Fixing `a : M` and all coordinates of `u : ι → M` except `i` yields a unary polynomial
`x ↦ t a (Function.update u i x)`. -/
theorem IsPolyOp.isUnaryPolyOp_update {ι : Type*} [DecidableEq ι] {t : M → (ι → M) → M}
    (ht : IsPolyOp L t) (a : M) (u : ι → M) (i : ι) :
    IsUnaryPolyOp L (fun x ↦ t a (Function.update u i x)) := by
  induction ht with
  | fst => exact .const a
  | proj j =>
    by_cases hji : j = i
    · subst hji
      rw [show (fun x ↦ Function.update u j x j) = fun x ↦ x from
        funext fun x ↦ Function.update_self j x u]
      exact .id
    · rw [show (fun x ↦ Function.update u i x j) = fun _ ↦ u j from
        funext fun x ↦ Function.update_of_ne hji x u]
      exact .const (u j)
  | const c => exact .const c
  | funMap f _ ih => exact .funMap f ih

/-- Every unary polynomial `p : M → M` induces a `(1 + |ι|)`-ary polynomial `(a, u) ↦ p a`. -/
theorem IsUnaryPolyOp.isPolyOp_fst {ι : Type*} {p : M → M} (hp : IsUnaryPolyOp L p) :
    IsPolyOp L (fun a (_ : ι → M) ↦ p a) := by
  induction hp with
  | id => exact .fst | const c => exact .const c | funMap f _ ih => exact .funMap f ih

/-- Every `(1 + |ι|)`-ary polynomial operation on `S : L.Substructure M` lifts to `M`. -/
theorem IsPolyOp.liftSubstructure {S : L.Substructure M} {ι : Type*}
    {t : S → (ι → S) → S} (ht : IsPolyOp L t) :
    ∃ t' : M → (ι → M) → M, IsPolyOp L t' ∧
      ∀ (a : S) (u : ι → S), t' a (fun i ↦ (u i : M)) = t a u := by
  induction ht with
  | fst => exact ⟨fun a _ ↦ a, .fst, fun _ _ ↦ rfl⟩
  | proj i => exact ⟨fun _ u ↦ u i, .proj i, fun _ _ ↦ rfl⟩
  | const c => exact ⟨fun _ _ ↦ (c : M), .const (c : M), fun _ _ ↦ rfl⟩
  | funMap f _ ih =>
    choose g' hg' hval using ih
    exact ⟨fun a u ↦ Structure.funMap f (fun j ↦ g' j a u), .funMap f hg',
      fun a u ↦ congrArg (Structure.funMap f) (funext fun j ↦ hval j a u)⟩
end PolynomialOperations

/-! ### Mal'cev's Congruence Generation Theorem -/

namespace Congruence
private lemma reflTransGen_funMap_of_update {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {R : M → M → Prop} {n : ℕ} (f : L.Functions n) {x y : Fin n → M}
    (hstep : ∀ (v : Fin n → M) (k : Fin n),
      Relation.ReflTransGen R
        (Structure.funMap f (Function.update v k (x k)))
        (Structure.funMap f (Function.update v k (y k)))) :
    Relation.ReflTransGen R (Structure.funMap f x) (Structure.funMap f y) := by
  let w : Fin (n + 1) → Fin n → M := fun m i ↦ if i.val < m.val then y i else x i
  have hw0 : w 0 = x := by ext i; simp [w]
  have hwn : w (Fin.last n) = y := by ext i; simp [w, i.isLt]
  rw [← hw0, ← hwn]
  refine Fin.induction
    (motive := fun m ↦
      Relation.ReflTransGen R (Structure.funMap f (w 0)) (Structure.funMap f (w m)))
    .refl (fun k ih ↦ ?_) (Fin.last n)
  have hwk0 : Function.update (w k.castSucc) k (x k) = w k.castSucc := by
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
  exact ih.trans (hwk0 ▸ hwk1 ▸ hstep (w k.castSucc) k)

section Malcev
/-- A single Mal'cev polynomial step over `R : M → M → Prop`, relating `u = p x` and `v = p y`
for some unary polynomial `p` on `M` and pair `(x, y)` with `R x y ∨ R y x`. -/
def MalcevStep (L : Language.{u, v}) {M : Type w} [L.Structure M]
    (R : M → M → Prop) (u v : M) : Prop :=
  ∃ (p : M → M) (x y : M), IsUnaryPolyOp L p ∧ (R x y ∨ R y x) ∧ u = p x ∧ v = p y
variable {L : Language.{u, v}} {M : Type w} [L.Structure M]
/-- Definitional unfolding of `MalcevStep L R u v`. -/
theorem malcevStep_def (R : M → M → Prop) (u v : M) :
    MalcevStep L R u v =
      (∃ (p : M → M) (x y : M), IsUnaryPolyOp L p ∧ (R x y ∨ R y x) ∧ u = p x ∧ v = p y) := rfl

/-- Pointwise characterization of a single Mal'cev step `MalcevStep L R u v`. -/
@[simp, grind =] theorem malcevStep_iff {R : M → M → Prop} {u v : M} :
    MalcevStep L R u v ↔
      ∃ (p : M → M) (x y : M), IsUnaryPolyOp L p ∧ (R x y ∨ R y x) ∧ u = p x ∧ v = p y := Iff.rfl

/-- Symmetry of a single Mal'cev polynomial step. -/
theorem MalcevStep.symm {R : M → M → Prop} {u v : M} (h : MalcevStep L R u v) :
    MalcevStep L R v u := by
  rcases h with ⟨p, x, y, hp, hR, rfl, rfl⟩; exact ⟨p, y, x, hp, hR.symm, rfl, rfl⟩

/-- Unary polynomial operations preserve `MalcevStep` under postcomposition. -/
theorem MalcevStep.map_unaryPolyOp {R : M → M → Prop} {u v : M} {q : M → M}
    (hq : IsUnaryPolyOp L q) (h : MalcevStep L R u v) : MalcevStep L R (q u) (q v) := by
  rcases h with ⟨p, x, y, hp, hR, rfl, rfl⟩; exact ⟨fun z ↦ q (p z), x, y, hq.comp hp, hR, rfl, rfl⟩

/-- Monotonicity of `MalcevStep` in the generating binary relation `R`. -/
theorem MalcevStep.mono {R₁ R₂ : M → M → Prop} (hR : ∀ ⦃x y : M⦄, R₁ x y → R₂ x y)
    {u v : M} (h : MalcevStep L R₁ u v) : MalcevStep L R₂ u v := by
  rcases h with ⟨p, x, y, hp, hxy | hyx, rfl, rfl⟩
  · exact ⟨p, x, y, hp, .inl (hR hxy), rfl, rfl⟩
  · exact ⟨p, x, y, hp, .inr (hR hyx), rfl, rfl⟩

/-- Every pair `(x, y)` in `R` is related by a single identity `MalcevStep`. -/
theorem le_malcevStep {R : M → M → Prop} {x y : M} (h : R x y) : MalcevStep L R x y :=
  ⟨fun z ↦ z, x, y, .id, .inl h, rfl, rfl⟩

private lemma reflTransGen_malcevStep_symm {R : M → M → Prop} {u v : M}
    (h : Relation.ReflTransGen (MalcevStep L R) u v) :
    Relation.ReflTransGen (MalcevStep L R) v u := by
  induction h with | refl => exact .refl | tail _ hs ih => exact .head hs.symm ih

private lemma reflTransGen_malcevStep_map_unaryPolyOp {R : M → M → Prop} {u v : M} {q : M → M}
    (hq : IsUnaryPolyOp L q) (h : Relation.ReflTransGen (MalcevStep L R) u v) :
    Relation.ReflTransGen (MalcevStep L R) (q u) (q v) := by
  induction h with | refl => exact .refl | tail _ hs ih => exact ih.tail (hs.map_unaryPolyOp hq)

private def malcevChainCongruence (R : M → M → Prop) : L.Congruence M where
  toSetoid := ⟨Relation.ReflTransGen (MalcevStep L R),
    ⟨fun _ ↦ .refl, reflTransGen_malcevStep_symm, fun h₁ h₂ ↦ h₁.trans h₂⟩⟩
  fun_equiv' {_} f {_ _} hxy := reflTransGen_funMap_of_update f fun v k ↦
    reflTransGen_malcevStep_map_unaryPolyOp (isUnaryPolyOp_update_funMap f v k) (hxy k)

/-- **Mal'cev's Congruence Generation Theorem**: `(a, b)` belongs to `conGen R` if and only if `a`
and `b` are connected by a finite sequence of `MalcevStep L R` unary polynomial translations. -/
theorem conGen_iff_reflTransGen_malcevStep {R : M → M → Prop} {a b : M} :
    conGen (L := L) R a b ↔ Relation.ReflTransGen (MalcevStep L R) a b := by
  refine ⟨fun hab ↦ (conGen_le_iff.mpr fun _ _ hxy ↦ .single (le_malcevStep hxy) :
      conGen (L := L) R ≤ malcevChainCongruence R) hab, fun hchain ↦ ?_⟩
  induction hchain with
  | refl => exact (conGen R).refl a
  | tail _ hs ih =>
    rcases hs with ⟨p, x, y, hp, hR, rfl, rfl⟩
    exact (conGen R).trans ih (hp.congr_congruence (conGen R)
      (hR.elim le_conGen_of_rel fun hyx ↦ (conGen R).symm (le_conGen_of_rel hyx)))

/-- Mal'cev polynomial-chain characterization for set-generated congruences `conGenSet F`. -/
theorem conGenSet_iff_reflTransGen_malcevStep {F : Set (M × M)} {a b : M} :
    conGenSet (L := L) F a b ↔
      Relation.ReflTransGen (MalcevStep L fun x y ↦ (x, y) ∈ F) a b := by
  rw [conGenSet_def]; exact conGen_iff_reflTransGen_malcevStep

/-- Mal'cev polynomial-chain characterization for principal congruences `principal a b`. -/
theorem principal_iff_reflTransGen_malcevStep {a b u v : M} :
    principal (L := L) a b u v ↔
      Relation.ReflTransGen (MalcevStep L fun x y ↦ x = a ∧ y = b) u v := by
  rw [principal_def]; exact conGen_iff_reflTransGen_malcevStep
end Malcev

/-! ### Pushforward Congruences, Ursini's Lemmas, and Coatomicity -/

section PushforwardAndUrsini
variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
/-- Covariant pushforward `c.map φ : L.Congruence N` of `c : L.Congruence M` along `φ : M →[L] N`,
generated by the relational image of `c` under `φ`. -/
def map (φ : M →[L] N) (c : L.Congruence M) : L.Congruence N :=
  conGen fun u v ↦ ∃ x y : M, φ x = u ∧ φ y = v ∧ c x y

/-- Definitional unfolding of the pushforward congruence `c.map φ`. -/
theorem map_def (φ : M →[L] N) (c : L.Congruence M) :
    c.map φ = conGen fun u v ↦ ∃ x y : M, φ x = u ∧ φ y = v ∧ c x y := rfl

/-- Adjunction characterization of congruence pushforward: `c.map φ ≤ d ↔ c ≤ d.comap φ`. -/
@[simp, grind =] theorem map_le_iff {φ : M →[L] N} {c : L.Congruence M} {d : L.Congruence N} :
    c.map φ ≤ d ↔ c ≤ d.comap φ := by
  rw [map_def, conGen_le_iff]
  exact ⟨fun h x y hxy ↦ h (φ x) (φ y) ⟨x, y, rfl, rfl, hxy⟩,
    by rintro h _ _ ⟨x, y, rfl, rfl, hxy⟩; exact h hxy⟩

/-- Galois connection between `Congruence.map φ` and `Congruence.comap φ`. -/
theorem gc_map_comap (φ : M →[L] N) :
    GaloisConnection (map φ : L.Congruence M → L.Congruence N) (comap φ) :=
  fun _ _ ↦ map_le_iff

/-- Applying `φ : M →[L] N` sends `c`-related elements to `c.map φ`-related elements. -/
theorem rel_map_of_rel {φ : M →[L] N} {c : L.Congruence M} {x y : M} (h : c x y) :
    c.map φ (φ x) (φ y) := le_conGen_of_rel ⟨x, y, rfl, rfl, h⟩

/-- `Congruence.map φ` is monotone with respect to congruence inclusion. -/
theorem map_mono (φ : M →[L] N) {c₁ c₂ : L.Congruence M} (h : c₁ ≤ c₂) : c₁.map φ ≤ c₂.map φ :=
  (gc_map_comap φ).monotone_l h

/-- Pushing forward `⊥ : L.Congruence M` along `φ` yields `⊥ : L.Congruence N`. -/
@[simp] theorem map_bot (φ : M →[L] N) : (⊥ : L.Congruence M).map φ = ⊥ :=
  (gc_map_comap φ).l_bot

/-- Pushing forward `ker φ` along `φ` yields `⊥ : L.Congruence N`. -/
@[simp] theorem map_ker (φ : M →[L] N) : (ker φ).map φ = ⊥ :=
  eq_bot_iff.mpr (map_le_iff.mpr (ker_def φ).le)

/-- **Ursini's Principal Pushforward Formula**: `(principal a b).map φ = principal (φ a) (φ b)`. -/
@[simp] theorem map_principal (φ : M →[L] N) (a b : M) :
    (principal a b).map φ = principal (φ a) (φ b) :=
  le_antisymm (map_le_iff.mpr (principal_le_iff.mpr (self_principal (φ a) (φ b))))
    (principal_le_iff.mpr (rel_map_of_rel (self_principal a b)))

/-- Pushing forward `conGenSet F` along `φ` equals `conGenSet (Prod.map φ φ '' F)`. -/
theorem map_conGenSet (φ : M →[L] N) (F : Set (M × M)) :
    (conGenSet F).map φ = conGenSet (Prod.map φ φ '' F) := by
  refine le_antisymm
    (map_le_iff.mpr (conGenSet_le_iff.mpr fun p hp ↦ le_conGenSet_of_mem ⟨p, hp, rfl⟩))
    (conGenSet_le_iff.mpr ?_)
  rintro _ ⟨⟨x, y⟩, hxy, rfl⟩; exact rel_map_of_rel (le_conGenSet_of_mem hxy)

/-- `Congruence.map φ` preserves binary congruence joins `⊔`. -/
theorem map_sup (φ : M →[L] N) (c₁ c₂ : L.Congruence M) :
    (c₁ ⊔ c₂).map φ = c₁.map φ ⊔ c₂.map φ := (gc_map_comap φ).l_sup

/-- `Congruence.map φ` preserves arbitrary indexed congruence suprema `⨆`. -/
theorem map_iSup {ι : Sort*} (φ : M →[L] N) (c : ι → L.Congruence M) :
    (⨆ i, c i).map φ = ⨆ i, (c i).map φ := (gc_map_comap φ).l_iSup

/-- Pushing forward `c : L.Congruence M` along `Hom.id L M` returns `c`. -/
@[simp] theorem map_id (c : L.Congruence M) : c.map (Hom.id L M) = c :=
  le_antisymm (map_le_iff.mpr le_rfl) fun _ _ h ↦ rel_map_of_rel (φ := Hom.id L M) h

/-- Covariant functoriality of `Congruence.map` under composition of `L`-homomorphisms. -/
theorem map_comp {P : Type*} [L.Structure P] (ψ : N →[L] P) (φ : M →[L] N)
    (c : L.Congruence M) : c.map (ψ.comp φ) = (c.map φ).map ψ :=
  le_antisymm (by rw [map_le_iff, comap_comp, ← map_le_iff, ← map_le_iff])
    (by rw [map_le_iff, map_le_iff, ← comap_comp, ← map_le_iff])

/-- Along an `L`-isomorphism `e : M ≃[L] N`, `c.map e.toHom` equals `e.congruenceOrderIso c`. -/
theorem map_equiv_toHom (e : M ≃[L] N) (c : L.Congruence M) :
    c.map e.toHom = e.congruenceOrderIso c := by
  refine le_antisymm (map_le_iff.mpr fun x y hxy ↦ ?_) fun u v huv ↦ ?_
  · rw [comap_rel, Equiv.congruenceOrderIso_apply_rel]
    simpa only [Equiv.coe_toHom, e.symm_apply_apply] using hxy
  · rw [Equiv.congruenceOrderIso_apply_rel] at huv
    simpa only [Equiv.coe_toHom, e.apply_symm_apply] using rel_map_of_rel (φ := e.toHom) huv

/-- Every pullback congruence `d.comap φ` contains `ker φ`. -/
theorem ker_le_comap (φ : M →[L] N) (d : L.Congruence N) : ker φ ≤ d.comap φ :=
  (ker_def φ).trans_le (comap_mono φ bot_le)

/-- Along a surjective `L`-homomorphism `φ`, pullback `comap φ` is injective. -/
theorem comap_injective_of_surjective {φ : M →[L] N} (hφ : Function.Surjective φ) :
    Function.Injective (comap φ) := fun _ _ h ↦ ext fun u v ↦ by
  obtain ⟨x, rfl⟩ := hφ u; obtain ⟨y, rfl⟩ := hφ v
  exact iff_of_eq (congrArg (fun c : L.Congruence M ↦ c x y) h)

/-- **Ursini's Right-Inverse Lemma**: for surjective `φ : M →[L] N`, `(d.comap φ).map φ = d`. -/
@[simp] theorem map_comap_of_surjective {φ : M →[L] N} (hφ : Function.Surjective φ)
    (d : L.Congruence N) : (d.comap φ).map φ = d := by
  refine le_antisymm (map_le_iff.mpr le_rfl) fun u v huv ↦ ?_
  obtain ⟨x, rfl⟩ := hφ u; obtain ⟨y, rfl⟩ := hφ v; exact rel_map_of_rel (φ := φ) huv

private def relImageCongruence {φ : M →[L] N} (hφ : Function.Surjective φ)
    {c : L.Congruence M} (hc : ker φ ≤ c) : L.Congruence N where
  toSetoid :=
    { r := fun u v ↦ ∃ x y : M, φ x = u ∧ φ y = v ∧ c x y
      iseqv := by
        have himg : ∀ a b : M, (∃ x y : M, φ x = φ a ∧ φ y = φ b ∧ c x y) ↔ c a b := fun a b ↦
          ⟨fun ⟨x, y, hx, hy, hxy⟩ ↦
            c.trans (hc ((ker_rel φ).mpr hx.symm)) (c.trans hxy (hc ((ker_rel φ).mpr hy))),
           fun hab ↦ ⟨a, b, rfl, rfl, hab⟩⟩
        refine ⟨fun u ↦ ?_, fun ⟨x, y, hx, hy, hxy⟩ ↦ ⟨y, x, hy, hx, c.symm hxy⟩,
          fun {u v z} h₁ h₂ ↦ ?_⟩
        · obtain ⟨x, rfl⟩ := hφ u; exact ⟨x, x, rfl, rfl, c.refl x⟩
        · obtain ⟨a, rfl⟩ := hφ u; obtain ⟨b, rfl⟩ := hφ v; obtain ⟨e, rfl⟩ := hφ z
          exact ⟨a, e, rfl, rfl, c.trans ((himg a b).mp h₁) ((himg b e).mp h₂)⟩ }
  fun_equiv' {_} f {x y} hxy := by
    choose a ha using fun i ↦ hφ (x i); choose b hb using fun i ↦ hφ (y i)
    have hab : ∀ i, c (a i) (b i) := fun i ↦ by
      rcases hxy i with ⟨u, v, hu, hv, huv⟩
      exact c.trans (hc ((ker_rel φ).mpr ((ha i).trans hu.symm)))
        (c.trans huv (hc ((ker_rel φ).mpr (hv.trans (hb i).symm))))
    exact ⟨Structure.funMap f a, Structure.funMap f b,
      (φ.map_fun f a).trans (congrArg (Structure.funMap f) (funext ha)),
      (φ.map_fun f b).trans (congrArg (Structure.funMap f) (funext hb)), c.fun_equiv f hab⟩

/-- **Ursini's Direct-Image Lemma**: if `φ : M →[L] N` is surjective and `ker φ ≤ c`, then
`c.map φ` coincides pointwise with the relational image of `c` under `φ`. -/
theorem map_rel_of_surjective_of_ker_le {φ : M →[L] N} (hφ : Function.Surjective φ)
    {c : L.Congruence M} (hc : ker φ ≤ c) {u v : N} :
    c.map φ u v ↔ ∃ x y : M, φ x = u ∧ φ y = v ∧ c x y :=
  ⟨fun h ↦ (by rw [map_def]; exact conGen_le_iff.mpr fun _ _ hxy ↦ hxy :
      c.map φ ≤ relImageCongruence hφ hc) h,
   by rintro ⟨x, y, rfl, rfl, hxy⟩; exact rel_map_of_rel hxy⟩

/-- **Ursini's Pullback-Pushforward Lemma (above kernel)**: if `φ : M →[L] N` is surjective and
`ker φ ≤ c`, then `(c.map φ).comap φ = c`. -/
theorem comap_map_of_surjective_of_ker_le {φ : M →[L] N} (hφ : Function.Surjective φ)
    {c : L.Congruence M} (hc : ker φ ≤ c) : (c.map φ).comap φ = c := by
  ext a b; rw [comap_rel, map_rel_of_surjective_of_ker_le hφ hc]
  exact ⟨fun ⟨x, y, hx, hy, hxy⟩ ↦
    c.trans (hc ((ker_rel φ).mpr hx.symm)) (c.trans hxy (hc ((ker_rel φ).mpr hy))),
    fun hab ↦ ⟨a, b, rfl, rfl, hab⟩⟩

/-- **Ursini's General Pullback-Pushforward Formula**: for surjective `φ : M →[L] N` and
`c : L.Congruence M`, `(c.map φ).comap φ = c ⊔ ker φ`. -/
theorem comap_map_of_surjective {φ : M →[L] N} (hφ : Function.Surjective φ)
    (c : L.Congruence M) : (c.map φ).comap φ = c ⊔ ker φ := by
  refine le_antisymm (fun a b hab ↦ ?_)
    (sup_le ((gc_map_comap φ).le_u_l c) (ker_le_comap φ (c.map φ)))
  have hab' : ((c ⊔ ker φ).map φ).comap φ a b := map_mono φ le_sup_left hab
  rwa [comap_map_of_surjective_of_ker_le hφ le_sup_right] at hab'

/-- Absorbing `ker φ` before pushing forward along `φ` leaves `c.map φ` unchanged. -/
@[simp] theorem map_sup_ker (φ : M →[L] N) (c : L.Congruence M) :
    (c ⊔ ker φ).map φ = c.map φ := by rw [map_sup, map_ker, sup_bot_eq]

/-- **Surjective Lattice Correspondence Theorem**: for surjective `φ : M →[L] N`,
`{c : L.Congruence M // ker φ ≤ c}` is order-isomorphic to `L.Congruence N`. -/
def surjectiveOrderIso (φ : M →[L] N) (hφ : Function.Surjective φ) :
    {c : L.Congruence M // ker φ ≤ c} ≃o L.Congruence N where
  toFun c := c.val.map φ
  invFun d := ⟨d.comap φ, ker_le_comap φ d⟩
  left_inv c := Subtype.ext (comap_map_of_surjective_of_ker_le hφ c.property)
  right_inv d := map_comap_of_surjective hφ d
  map_rel_iff' {c₁ c₂} := by
    simp only [_root_.Equiv.coe_fn_mk, map_le_iff,
      comap_map_of_surjective_of_ker_le hφ c₂.property, Subtype.coe_le_coe]

/-- Forward evaluation of `surjectiveOrderIso φ hφ` as congruence pushforward `c.1.map φ`. -/
@[simp, grind =] theorem surjectiveOrderIso_apply (φ : M →[L] N) (hφ : Function.Surjective φ)
    (c : {c : L.Congruence M // ker φ ≤ c}) : surjectiveOrderIso φ hφ c = c.val.map φ := rfl

/-- Inverse evaluation of `surjectiveOrderIso φ hφ` as congruence pullback `d.comap φ`. -/
@[simp, grind =] theorem surjectiveOrderIso_symm_apply_coe (φ : M →[L] N)
    (hφ : Function.Surjective φ) (d : L.Congruence N) :
    ((surjectiveOrderIso φ hφ).symm d : L.Congruence M) = d.comap φ := rfl

/-- Agreement between `c.correspondence` and pushforward along `c.quotMk`. -/
theorem correspondence_apply_eq_map (c : L.Congruence M) {d : L.Congruence M} (hd : c ≤ d) :
    c.correspondence ⟨d, hd⟩ = d.map c.quotMk := by
  refine le_antisymm (fun q₁ q₂ hq ↦ ?_) (map_le_iff.mpr fun x y hxy ↦ ?_)
  · induction q₁ using Congruence.induction_on with | h x
    induction q₂ using Congruence.induction_on with | h y
    rw [correspondence_apply, quotCongruence_toQuotient] at hq
    exact rel_map_of_rel (φ := c.quotMk) hq
  · rw [comap_rel, correspondence_apply, quotCongruence_quotMk]; exact hxy

/-- If `⊤ : L.Congruence M` is a compact element, then `L.Congruence M` is coatomic. -/
theorem isCoatomic_of_isCompactElement_top
    (htop : IsCompactElement (⊤ : L.Congruence M)) : IsCoatomic (L.Congruence M) := by
  refine IsCoatomic.of_isChain_bounded fun S hSc hSne hnot_top ↦
    ⟨sSup S, fun hsup_top ↦ ?_, fun _ hc ↦ le_sSup hc⟩
  rw [isCompactElement_iff_le_of_directed_sSup_le] at htop
  obtain ⟨c, hcS, htop_le⟩ := htop S hSne hSc.directedOn hsup_top.symm.le
  exact hnot_top (le_top.antisymm htop_le ▸ hcS)

/-- **Zorn Coatomicity for Compact Top Congruences**: if `⊤ : L.Congruence M` is compact, then
every proper congruence `c ≠ ⊤` on `M` is contained in a maximal proper congruence (`IsCoatom`). -/
theorem exists_isCoatom_le_of_isCompactElement_top
    (htop : IsCompactElement (⊤ : L.Congruence M)) {c : L.Congruence M} (hc : c ≠ ⊤) :
    ∃ m : L.Congruence M, IsCoatom m ∧ c ≤ m :=
  ((isCoatomic_of_isCompactElement_top htop).eq_top_or_exists_le_coatom c).resolve_left hc
end PushforwardAndUrsini
end Congruence

namespace Equiv
section CongruenceOrderIsoBridge
variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
/-- `Equiv.congruenceOrderIso` agrees with pushforward `Congruence.map e.toHom`. -/
theorem congruenceOrderIso_eq_map (e : M ≃[L] N) (c : L.Congruence M) :
    e.congruenceOrderIso c = c.map e.toHom := (Congruence.map_equiv_toHom e c).symm

/-- `Equiv.congruenceOrderIso` maps `principal a b` to `principal (e a) (e b)`. -/
@[simp] theorem congruenceOrderIso_principal (e : M ≃[L] N) (a b : M) :
    e.congruenceOrderIso (Congruence.principal a b) = Congruence.principal (e a) (e b) := by
  rw [congruenceOrderIso_eq_map, Congruence.map_principal, coe_toHom]

/-- `Equiv.congruenceOrderIso` maps `conGenSet F` to `conGenSet (Prod.map e e '' F)`. -/
theorem congruenceOrderIso_conGenSet (e : M ≃[L] N) (F : Set (M × M)) :
    e.congruenceOrderIso (Congruence.conGenSet F) = Congruence.conGenSet (Prod.map e e '' F) := by
  rw [congruenceOrderIso_eq_map, Congruence.map_conGenSet, coe_toHom]
end CongruenceOrderIsoBridge
end Equiv

/-! ### Alternating Chains, Relational Composition, and Permuting Congruences -/

namespace Congruence
section AlternatingAndPermuting
/-- Alternating finite chain of length `k` between binary relations `R` and `S`, stepping by `R`
at even indices and by `S` at odd indices. -/
def AltChain {α : Type*} (R S : α → α → Prop) : ℕ → α → α → Prop
  | 0, x, y => x = y
  | k + 1, x, y => ∃ z, AltChain R S k x z ∧ (if Even k then R z y else S z y)

/-- Zero-step alternating chain `AltChain R S 0 x y` is equality `x = y`. -/
@[simp, grind =] theorem altChain_zero {α : Type*} {R S : α → α → Prop} {x y : α} :
    AltChain R S 0 x y ↔ x = y := Iff.rfl

/-- Recursive step characterization of `AltChain R S (k + 1) x y`. -/
@[simp, grind =] theorem altChain_succ {α : Type*} {R S : α → α → Prop} {k : ℕ} {x y : α} :
    AltChain R S (k + 1) x y ↔
      ∃ z, AltChain R S k x z ∧ (if Even k then R z y else S z y) := Iff.rfl

private lemma exists_altChain_of_reflTransGen {α : Type*} {R S : α → α → Prop}
    (hR : ∀ x, R x x) (hS : ∀ x, S x x) {x y : α}
    (h : Relation.ReflTransGen (fun u v ↦ R u v ∨ S u v) x y) : ∃ k : ℕ, AltChain R S k x y := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | @tail u v _ hs ih =>
    rcases ih with ⟨k, hk⟩
    rcases Nat.even_or_odd k with heven | hodd
    · rcases hs with hRu | hSu
      · exact ⟨k + 1, u, hk, by simp [heven, hRu]⟩
      · have hnot : ¬ Even (k + 1) := by rcases heven with ⟨m, rfl⟩; intro ⟨n, hn⟩; omega
        exact ⟨k + 2, u, ⟨u, hk, by simp [heven, hR u]⟩, by simp [hnot, hSu]⟩
    · have hnot : ¬ Even k := by rcases hodd with ⟨m, rfl⟩; intro ⟨n, hn⟩; omega
      rcases hs with hRu | hSu
      · have heven1 : Even (k + 1) := by rcases hodd with ⟨m, rfl⟩; exact ⟨m + 1, by omega⟩
        exact ⟨k + 2, u, ⟨u, hk, by simp [hnot, hS u]⟩, by simp [heven1, hRu]⟩
      · exact ⟨k + 1, u, hk, by simp [hnot, hSu]⟩
variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

private def joinChainCongruence (c d : L.Congruence M) : L.Congruence M where
  toSetoid :=
    { r := Relation.ReflTransGen fun u v ↦ c u v ∨ d u v
      iseqv := ⟨fun _ ↦ .refl,
        fun h ↦ by
          induction h with
          | refl => exact .refl | tail _ hs ih => exact .head (hs.imp c.symm d.symm) ih,
        fun h₁ h₂ ↦ h₁.trans h₂⟩ }
  fun_equiv' {_} f {u v} huv := reflTransGen_funMap_of_update f fun w k ↦ by
    have hcoord : ∀ z₁ z₂ : M, Relation.ReflTransGen (fun x y ↦ c x y ∨ d x y) z₁ z₂ →
        Relation.ReflTransGen (fun x y ↦ c x y ∨ d x y)
          (Structure.funMap f (Function.update w k z₁))
          (Structure.funMap f (Function.update w k z₂)) := fun z₁ z₂ hz ↦ by
      induction hz with
      | refl => exact .refl
      | tail _ hs ihz =>
        exact ihz.tail (hs.imp
          ((isUnaryPolyOp_update_funMap f w k).congr_congruence c)
          ((isUnaryPolyOp_update_funMap f w k).congr_congruence d))
    exact hcoord (u k) (v k) (huv k)

/-- Equivalence-closure characterization of the binary join `c ⊔ d` of congruences. -/
theorem sup_rel_iff_reflTransGen {c d : L.Congruence M} {x y : M} :
    (c ⊔ d) x y ↔ Relation.ReflTransGen (fun u v ↦ c u v ∨ d u v) x y := by
  refine ⟨fun hxy ↦ (sup_le (fun _ _ h ↦ .single (.inl h)) (fun _ _ h ↦ .single (.inr h)) :
      c ⊔ d ≤ joinChainCongruence c d) hxy, fun hchain ↦ ?_⟩
  induction hchain with
  | refl => exact (c ⊔ d).refl x
  | tail _ hs ih =>
    exact hs.elim (fun hc ↦ (c ⊔ d).trans ih (le_sup_left (a := c) hc))
      fun hd ↦ (c ⊔ d).trans ih (le_sup_right (b := d) hd)

/-- **Alternating-Chain Characterization of Congruence Joins**: `(c ⊔ d) x y` holds if and only if
`x` and `y` are connected by a finite alternating chain `AltChain c d k x y`. -/
theorem sup_rel_iff_exists_altChain {c d : L.Congruence M} {x y : M} :
    (c ⊔ d) x y ↔ ∃ k : ℕ, AltChain c d k x y := by
  refine ⟨fun hxy ↦ exists_altChain_of_reflTransGen c.refl d.refl (sup_rel_iff_reflTransGen.mp hxy),
    ?_⟩
  rintro ⟨k, hk⟩
  induction k generalizing y with
  | zero => exact (altChain_zero.mp hk) ▸ (c ⊔ d).refl x
  | succ k ih =>
    rcases hk with ⟨z, hxz, hzy⟩
    refine (c ⊔ d).trans (ih hxz) ?_
    by_cases he : Even k <;> simp only [he, ↓reduceIte] at hzy
    · exact le_sup_left (a := c) hzy
    · exact le_sup_right (b := d) hzy

/-- Relational composition `(c ∘ d) x z` of two congruences `c, d : L.Congruence M`. -/
def relComp (c d : L.Congruence M) (x z : M) : Prop := ∃ y : M, c x y ∧ d y z

/-- Definitional unfolding of relational composition `c.relComp d x z`. -/
theorem relComp_def (c d : L.Congruence M) (x z : M) :
    c.relComp d x z = (∃ y : M, c x y ∧ d y z) := rfl

/-- Pointwise characterization of relational composition `c.relComp d x z`. -/
@[simp, grind =] theorem relComp_iff {c d : L.Congruence M} {x z : M} :
    c.relComp d x z ↔ ∃ y : M, c x y ∧ d y z := Iff.rfl

/-- Two congruences `c, d : L.Congruence M` *permute* if `c.relComp d = d.relComp c`. -/
def Permutes (c d : L.Congruence M) : Prop := c.relComp d = d.relComp c

/-- Definitional unfolding of congruence permutability `c.Permutes d`. -/
theorem permutes_def (c d : L.Congruence M) : c.Permutes d = (c.relComp d = d.relComp c) := rfl

/-- Pointwise characterization of congruence permutability `c.Permutes d`. -/
@[grind =] theorem permutes_iff {c d : L.Congruence M} :
    c.Permutes d ↔ ∀ x z : M, c.relComp d x z ↔ d.relComp c x z :=
  ⟨fun h x z ↦ iff_of_eq (congrFun₂ h x z), fun h ↦ funext₂ fun x z ↦ propext (h x z)⟩

/-- Symmetry of congruence permutability. -/
theorem Permutes.symm {c d : L.Congruence M} (h : c.Permutes d) : d.Permutes c := Eq.symm h

/-- The equality congruence `⊥` permutes on the left with every congruence `d`. -/
@[simp] theorem permutes_bot_left (d : L.Congruence M) : (⊥ : L.Congruence M).Permutes d := by
  rw [permutes_iff]
  exact fun x z ↦ ⟨fun ⟨_, hxy, hyz⟩ ↦ ⟨z, (bot_rel.mp hxy) ▸ hyz, rfl⟩,
    fun ⟨_, hxy, hyz⟩ ↦ ⟨x, rfl, (bot_rel.mp hyz) ▸ hxy⟩⟩

/-- The equality congruence `⊥` permutes on the right with every congruence `c`. -/
@[simp] theorem permutes_bot_right (c : L.Congruence M) : c.Permutes (⊥ : L.Congruence M) :=
  (permutes_bot_left c).symm

/-- The universal congruence `⊤` permutes on the left with every congruence `d`. -/
@[simp] theorem permutes_top_left (d : L.Congruence M) : (⊤ : L.Congruence M).Permutes d := by
  rw [permutes_iff]
  exact fun x z ↦ ⟨fun _ ↦ ⟨x, d.refl x, trivial⟩, fun _ ↦ ⟨z, trivial, d.refl z⟩⟩

/-- The universal congruence `⊤` permutes on the right with every congruence `c`. -/
@[simp] theorem permutes_top_right (c : L.Congruence M) : c.Permutes (⊤ : L.Congruence M) :=
  (permutes_top_left c).symm

/-- Every congruence permutes with itself. -/
theorem permutes_self (c : L.Congruence M) : c.Permutes c := rfl

/-- Factor kernel congruences `ker (Hom.fst L M N)` and `ker (Hom.snd L M N)` on `M × N` permute. -/
theorem permutes_ker_fst_ker_snd {N : Type w'} [L.Structure N] :
    (ker (Hom.fst L M N)).Permutes (ker (Hom.snd L M N)) := by
  rw [permutes_iff]
  exact fun p q ↦ ⟨fun _ ↦ ⟨(q.1, p.2), (ker_rel _).mpr rfl, (ker_rel _).mpr rfl⟩,
    fun _ ↦ ⟨(p.1, q.2), (ker_rel _).mpr rfl, (ker_rel _).mpr rfl⟩⟩

/-- **Permuting Join Theorem**: two congruences `c` and `d` on `M` permute if and only if their
lattice join `c ⊔ d` coincides pointwise with their single relational composition `c.relComp d`. -/
theorem permutes_iff_sup_eq_relComp {c d : L.Congruence M} :
    c.Permutes d ↔ ∀ x z : M, (c ⊔ d) x z ↔ c.relComp d x z := by
  refine ⟨fun hp x z ↦ ⟨fun hxz ↦ ?_, fun ⟨y, hxy, hyz⟩ ↦
      (c ⊔ d).trans (le_sup_left (a := c) hxy) (le_sup_right (b := d) hyz)⟩,
    fun hsup ↦ permutes_iff.mpr fun x z ↦ ?_⟩
  · replace hxz := sup_rel_iff_reflTransGen.mp hxz
    induction hxz with
    | refl => exact ⟨x, c.refl x, d.refl x⟩
    | tail _ hs ih =>
      rcases ih with ⟨y, hxy, hyu⟩
      rcases hs with hcu | hdu
      · obtain ⟨w, hyw, hwz⟩ := (permutes_iff.mp hp y _).mpr ⟨_, hyu, hcu⟩
        exact ⟨w, c.trans hxy hyw, hwz⟩
      · exact ⟨y, hxy, d.trans hyu hdu⟩
  · have hconv : ∀ a b : M, d.relComp c a b ↔ c.relComp d b a := fun a b ↦
      ⟨fun ⟨y, hay, hyb⟩ ↦ ⟨y, c.symm hyb, d.symm hay⟩,
       fun ⟨y, hby, hya⟩ ↦ ⟨y, d.symm hya, c.symm hby⟩⟩
    rw [hconv x z, ← hsup z x, ← hsup x z]; exact ⟨(c ⊔ d).symm, (c ⊔ d).symm⟩
end AlternatingAndPermuting
end Congruence

/-! ### Canonical Binary Boolean and Empty-Language Separation Models -/

section SeparationModels
/-- Arity signature assigning `PUnit` at arity `2` and `Empty` at all other arities. -/
def binArity : ℕ → Type
  | 2 => PUnit
  | _ => Empty

/-- Algebraic language generated by a single binary function symbol and no relation symbols. -/
def binLanguage : Language.{0, 0} where
  Functions := binArity
  Relations _ := Empty

/-- `binLanguage` has no relation symbols and is therefore algebraic. -/
instance instIsAlgebraicBinLanguage : binLanguage.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- The unique binary function symbol of `binLanguage`. -/
def binOp : binLanguage.Functions 2 := PUnit.unit

/-- Two-element carrier equipping `Bool` with Boolean exclusive-or (`!=`) over `binLanguage`. -/
@[ext] structure BoolXor : Type where
  /-- Construct an element of `BoolXor` from `Bool`. -/
  ofBool ::
  /-- Underlying Boolean value of `BoolXor`. -/
  toBool : Bool

namespace BoolXor
/-- Decidable equality on `BoolXor`. -/
instance instDecidableEq : DecidableEq BoolXor :=
  fun a b ↦ decidable_of_iff (a.toBool = b.toBool) BoolXor.ext_iff.symm

/-- Explicit two-element `Fintype` structure on `BoolXor`. -/
instance instFintype : Fintype BoolXor where
  elems := {⟨false⟩, ⟨true⟩}
  complete := by rintro ⟨_ | _⟩ <;> simp

/-- `BoolXor` has two distinct elements `⟨false⟩` and `⟨true⟩`. -/
instance instNontrivial : Nontrivial BoolXor :=
  ⟨⟨false⟩, ⟨true⟩, fun h ↦ Bool.false_ne_true (congrArg BoolXor.toBool h)⟩

/-- `binLanguage`-structure on `BoolXor` interpreting `binOp` as Boolean exclusive-or `!=`. -/
instance instStructure : binLanguage.Structure BoolXor where
  funMap {n} f x := match n, f with | 2, PUnit.unit => ⟨(x 0).toBool != (x 1).toBool⟩
  RelMap {_} r _ := Empty.elim r

/-- Evaluation of the binary operation `binOp` on `BoolXor` as Boolean exclusive-or. -/
@[simp, grind =] theorem funMap_binOp (x : Fin 2 → BoolXor) :
    Structure.funMap binOp x = ⟨(x 0).toBool != (x 1).toBool⟩ := rfl

/-- Eta reduction for `BoolXor.ofBool` and `BoolXor.toBool`. -/
@[simp] theorem mk_toBool (x : BoolXor) : ofBool x.toBool = x := rfl
end BoolXor

/-- Diagonal exclusive-or `binLanguage`-homomorphism `(BoolXor × BoolXor) →[binLanguage] BoolXor`
sending `p ↦ ⟨p.1.toBool != p.2.toBool⟩`. -/
def boolXorAddHom : (BoolXor × BoolXor) →[binLanguage] BoolXor where
  toFun p := ⟨p.1.toBool != p.2.toBool⟩
  map_fun' {n} f x := match n, f with
    | 2, PUnit.unit => BoolXor.ext <|
      (by decide : ∀ a₁ b₁ a₂ b₂ : Bool,
        ((a₁ != b₁) != (a₂ != b₂)) = ((a₁ != a₂) != (b₁ != b₂)))
        (x 0).1.toBool (x 1).1.toBool (x 0).2.toBool (x 1).2.toBool
  map_rel' {_} r := Empty.elim r

/-- Pointwise evaluation of `boolXorAddHom` on a pair `p : BoolXor × BoolXor`. -/
@[simp, grind =] theorem boolXorAddHom_apply (p : BoolXor × BoolXor) :
    boolXorAddHom p = ⟨p.1.toBool != p.2.toBool⟩ := rfl

/-- Two-element carrier equipping `Bool` with Boolean conjunction (`&&`) over `binLanguage`. -/
@[ext] structure BoolAnd : Type where
  /-- Construct an element of `BoolAnd` from `Bool`. -/
  ofBool ::
  /-- Underlying Boolean value of `BoolAnd`. -/
  toBool : Bool

namespace BoolAnd
/-- Decidable equality on `BoolAnd`. -/
instance instDecidableEq : DecidableEq BoolAnd :=
  fun a b ↦ decidable_of_iff (a.toBool = b.toBool) BoolAnd.ext_iff.symm

/-- Explicit two-element `Fintype` structure on `BoolAnd`. -/
instance instFintype : Fintype BoolAnd where
  elems := {⟨false⟩, ⟨true⟩}
  complete := by rintro ⟨_ | _⟩ <;> simp

/-- `BoolAnd` has two distinct elements `⟨false⟩` and `⟨true⟩`. -/
instance instNontrivial : Nontrivial BoolAnd :=
  ⟨⟨false⟩, ⟨true⟩, fun h ↦ Bool.false_ne_true (congrArg BoolAnd.toBool h)⟩

/-- `binLanguage`-structure on `BoolAnd` interpreting `binOp` as Boolean conjunction `&&`. -/
instance instStructure : binLanguage.Structure BoolAnd where
  funMap {n} f x := match n, f with | 2, PUnit.unit => ⟨(x 0).toBool && (x 1).toBool⟩
  RelMap {_} r _ := Empty.elim r

/-- Evaluation of the binary operation `binOp` on `BoolAnd` as Boolean conjunction. -/
@[simp, grind =] theorem funMap_binOp (x : Fin 2 → BoolAnd) :
    Structure.funMap binOp x = ⟨(x 0).toBool && (x 1).toBool⟩ := rfl

/-- Eta reduction for `BoolAnd.ofBool` and `BoolAnd.toBool`. -/
@[simp] theorem mk_toBool (x : BoolAnd) : ofBool x.toBool = x := rfl
end BoolAnd

/-- **Affine Translation Invariance on `BoolXor`**: every `(1 + n)`-ary polynomial operation `t`
on `BoolXor` satisfies `(t a u != t a v) = (t b u != t b v)` on underlying Boolean values. -/
theorem IsPolyOp.bxor_invariant {n : ℕ} {t : BoolXor → (Fin n → BoolXor) → BoolXor}
    (ht : IsPolyOp binLanguage t) (a b : BoolXor) (u v : Fin n → BoolXor) :
    ((t a u).toBool != (t a v).toBool) = ((t b u).toBool != (t b v).toBool) := by
  induction ht with
  | fst => exact (by decide : ∀ x y : Bool, (x != x) = (y != y)) a.toBool b.toBool
  | proj _ => rfl
  | const _ => rfl
  | @funMap m f g _ ih =>
    match m, f with
    | 2, PUnit.unit =>
      have hswap : ∀ x₀ x₁ y₀ y₁ : Bool,
          ((x₀ != x₁) != (y₀ != y₁)) = ((x₀ != y₀) != (x₁ != y₁)) := by decide
      change (((g 0 a u).toBool != (g 1 a u).toBool) != ((g 0 a v).toBool != (g 1 a v).toBool)) =
        (((g 0 b u).toBool != (g 1 b u).toBool) != ((g 0 b v).toBool != (g 1 b v).toBool))
      rw [hswap, hswap (g 0 b u).toBool, ih 0, ih 1]

/-- Positive witness for `IsPolyOp` on `BoolXor`: `(a, u) ↦ a != u 0` is polynomial. -/
theorem isPolyOp_boolXor_xor :
    IsPolyOp binLanguage
      (fun (a : BoolXor) (u : Fin 1 → BoolXor) ↦ ⟨a.toBool != (u 0).toBool⟩) :=
  .funMap binOp (g := Fin.cases (fun a _ ↦ a) (fun _ _ u ↦ u 0))
    (Fin.cases .fst fun _ ↦ .proj 0)

/-- Negative witness for `IsPolyOp` on `BoolXor`: `(a, u) ↦ a && u 0` is not polynomial. -/
theorem not_isPolyOp_boolXor_and :
    ¬ IsPolyOp binLanguage
      (fun (a : BoolXor) (u : Fin 1 → BoolXor) ↦ ⟨a.toBool && (u 0).toBool⟩) := by
  intro ht
  have h := ht.bxor_invariant ⟨false⟩ ⟨true⟩ (fun _ ↦ ⟨false⟩) (fun _ ↦ ⟨true⟩)
  revert h; decide

/-- Positive witness for `IsUnaryPolyOp` on `BoolXor`: `x ↦ x != true` is unary polynomial. -/
theorem isUnaryPolyOp_boolXor_not :
    IsUnaryPolyOp binLanguage (fun (x : BoolXor) ↦ ⟨x.toBool != true⟩) :=
  .funMap binOp (g := Fin.cases (fun (x : BoolXor) ↦ x) (fun _ _ ↦ BoolXor.ofBool true))
    (Fin.cases .id fun _ ↦ .const (BoolXor.ofBool true))

private lemma isUnaryPolyOp_boolAnd_mono {p : BoolAnd → BoolAnd}
    (hp : IsUnaryPolyOp binLanguage p) {x y : BoolAnd} (hxy : x.toBool ≤ y.toBool) :
    (p x).toBool ≤ (p y).toBool := by
  induction hp with
  | id => exact hxy
  | const _ => exact le_rfl
  | @funMap m f g _ ih =>
    match m, f with
    | 2, PUnit.unit =>
      exact (by decide : ∀ a₁ a₂ b₁ b₂ : Bool, a₁ ≤ b₁ → a₂ ≤ b₂ → (a₁ && a₂) ≤ (b₁ && b₂))
        (g 0 x).toBool (g 1 x).toBool (g 0 y).toBool (g 1 y).toBool (ih 0) (ih 1)

/-- Negative witness for `IsUnaryPolyOp` on `BoolAnd`: `x ↦ !x` is not unary polynomial. -/
theorem not_isUnaryPolyOp_boolAnd_not :
    ¬ IsUnaryPolyOp binLanguage (fun (x : BoolAnd) ↦ ⟨!x.toBool⟩) := by
  intro hp
  have hmono := isUnaryPolyOp_boolAnd_mono hp (x := ⟨false⟩) (y := ⟨true⟩) (Bool.false_le true)
  revert hmono; decide

/-- Positive witness for `Congruence.MalcevStep` on `BoolXor`. -/
theorem malcevStep_boolXor_not :
    Congruence.MalcevStep binLanguage
      (fun x y : BoolXor ↦ x = ⟨true⟩ ∧ y = ⟨false⟩) ⟨false⟩ ⟨true⟩ :=
  ⟨fun x ↦ ⟨x.toBool != true⟩, ⟨true⟩, ⟨false⟩,
    isUnaryPolyOp_boolXor_not, .inl ⟨rfl, rfl⟩, rfl, rfl⟩

/-- Negative witness for `Congruence.MalcevStep` on `BoolXor` from the empty relation. -/
theorem not_malcevStep_empty_boolXor :
    ¬ Congruence.MalcevStep binLanguage (fun _ _ : BoolXor ↦ False) ⟨false⟩ ⟨true⟩ := by
  rintro ⟨_, _, _, _, h | h, _, _⟩ <;> exact h

/-- Canonical `Language.empty`-structure on `ℕ` with empty function and relation interpretations. -/
instance instEmptyLanguageStructureNat : Language.empty.Structure ℕ where
  funMap f _ := Empty.elim f
  RelMap r _ := Empty.elim r

private def natPredCongruence (P : ℕ → Prop) : Language.empty.Congruence ℕ where
  toSetoid := ⟨fun x y ↦ x = y ∨ (P x ∧ P y),
    ⟨fun _ ↦ .inl rfl,
     fun | .inl h => .inl h.symm | .inr ⟨hx, hy⟩ => .inr ⟨hy, hx⟩,
     fun
     | .inl rfl, h => h
     | h, .inl rfl => h
     | .inr ⟨hx, _⟩, .inr ⟨_, hz⟩ => .inr ⟨hx, hz⟩⟩⟩
  fun_equiv' {_} f := Empty.elim f

/-- Over `Language.empty` on `ℕ`, the principal congruence `principal 0 1` is compact. -/
theorem isCompactElement_principal_empty_nat :
    IsCompactElement (Congruence.principal (L := Language.empty) (0 : ℕ) 1) :=
  Congruence.isCompactElement_principal 0 1

/-- Over `Language.empty` on `ℕ`, the universal congruence `⊤` is not compact. -/
theorem not_isCompactElement_top_empty_nat :
    ¬ IsCompactElement (⊤ : Language.empty.Congruence ℕ) := by
  intro htop
  obtain ⟨F, hF⟩ := Congruence.isCompactElement_iff_exists_finset.mp htop
  let N : ℕ := F.sup fun p ↦ max p.1 p.2
  have hle : Congruence.conGenSet (L := Language.empty) (↑F) ≤ natPredCongruence (· ≤ N) := by
    refine Congruence.conGenSet_le_iff.mpr fun p hp ↦ .inr ?_
    have hpN : max p.1 p.2 ≤ N := Finset.le_sup (f := fun q : ℕ × ℕ ↦ max q.1 q.2) hp
    exact ⟨(le_max_left p.1 p.2).trans hpN, (le_max_right p.1 p.2).trans hpN⟩
  rw [hF] at hle
  have hrel : 0 = N + 1 ∨ (0 ≤ N ∧ N + 1 ≤ N) := hle (Congruence.top_rel 0 (N + 1))
  omega

/-- Over `Language.empty` on `ℕ`, `principal 0 1` and `principal 1 2` do not permute. -/
theorem not_permutes_principal_empty_nat :
    ¬ (Congruence.principal (L := Language.empty) (0 : ℕ) 1).Permutes
      (Congruence.principal 1 2) := by
  intro hp
  obtain ⟨y, hy₁₂, hy₀₁⟩ := (Congruence.permutes_iff.mp hp 0 2).mp
    ⟨1, Congruence.self_principal 0 1, Congruence.self_principal 1 2⟩
  have hle₀₁ : Congruence.principal (L := Language.empty) (0 : ℕ) 1 ≤
      natPredCongruence (fun x ↦ x = 0 ∨ x = 1) :=
    Congruence.principal_le_iff.mpr (.inr ⟨.inl rfl, .inr rfl⟩)
  have hle₁₂ : Congruence.principal (L := Language.empty) (1 : ℕ) 2 ≤
      natPredCongruence (fun x ↦ x = 1 ∨ x = 2) :=
    Congruence.principal_le_iff.mpr (.inr ⟨.inl rfl, .inr rfl⟩)
  have h₁ : 0 = y ∨ ((0 = 1 ∨ 0 = 2) ∧ (y = 1 ∨ y = 2)) := hle₁₂ hy₁₂
  have h₂ : y = 2 ∨ ((y = 0 ∨ y = 1) ∧ (2 = 0 ∨ 2 = 1)) := hle₀₁ hy₀₁
  omega
end SeparationModels
end FirstOrder.Language
