module

public import PaperLib.FieldTheory.RealClosure.SemialgebraicProjection
public import PaperLib.ModelTheory.Algebra.IsRealClosed.QuantifierElimination

import PaperLib.FieldTheory.IsRealClosed.RealClosure
import PaperLib.ModelTheory.Saturation.GeneratedSubstructure
import Mathlib.Algebra.Algebra.Subalgebra.Order
import TauCeti.FieldTheory.RealClosure.Hom
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.RingLanguage

/-!
# Completeness, Tarski Transfer, Pure-Ring Embeddings, and Semialgebraic Projections for `RCF`

Consequences of Tarski–Seidenberg quantifier elimination and model completeness for real closed
fields: upgrading pure-ring embeddings to elementary embeddings
(`FirstOrder.OrderedRing.elementaryEmbeddingOfRingEmbedding`), failure of quantifier elimination in
the pure ring language on `ℝ` (`FirstOrder.OrderedRing.not_hasQuantifierElimination_ring_real`),
satisfiability, completeness, and Tarski transfer (`Theory.isSatisfiable_RCF`,
`Theory.isComplete_RCF`, `elementarilyEquivalent_RCF`,
`elementarilyEquivalent_real_of_isRealClosed`,
`elementarilyEquivalent_ring_real_of_isRealClosed`), unconditional semialgebraic projection closure
(`IsRealClosed.hasSemialgebraicProjections`), and the separating witness `ℚ`.

## Main declarations

- `FirstOrder.OrderedRing.elementaryEmbeddingOfRingEmbedding`,
  `FirstOrder.OrderedRing.coe_elementaryEmbeddingOfRingEmbedding`,
  `FirstOrder.OrderedRing.elementaryEmbeddingOfRingEmbedding_apply`,
  `FirstOrder.OrderedRing.not_hasQuantifierElimination_ring_real`.
- `FirstOrder.Language.Theory.isSatisfiable_RCF`,
  `FirstOrder.OrderedRing.elementarilyEquivalent_RCF`,
  `FirstOrder.Language.Theory.isComplete_RCF`,
  `FirstOrder.OrderedRing.elementarilyEquivalent_real_of_isRealClosed`,
  `FirstOrder.OrderedRing.elementarilyEquivalent_ring_real_of_isRealClosed`,
  `IsRealClosed.hasSemialgebraicProjections`,
  `FirstOrder.OrderedRing.rat_models_orderedField_and_not_RCF`.

## References

* Manuel Bodirsky, Mario Kummer, Andreas Thom, *Spectrahedral Shadows and Completely Positive
  Maps on Real Closed Fields*, arXiv:2206.06312 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe w w₁ w₂

open Polynomial Set
open scoped Polynomial

namespace FirstOrder

namespace OrderedRing

open Language Structure BoundedFormula FirstOrder.Ring

/-! ### 1. Pure-Ring Elementary Embeddings and Failure of Pure-Ring QE on `ℝ` -/

private def orderedRingEmbeddingOfStrictMono {E : Type*} {R : Type*}
    [Field E] [LinearOrder E] [CompatibleRing E]
    [Language.order.Structure E] [(Language.ring.sum Language.order).OrderedStructure E]
    [Field R] [LinearOrder R] [CompatibleRing R]
    [Language.order.Structure R] [(Language.ring.sum Language.order).OrderedStructure R]
    (f : E →+* R) (hf : StrictMono f) : E ↪[Language.ring.sum Language.order] R where
  toFun := f
  inj' := f.injective
  map_fun' {_} fn x := by
    rcases fn with fn | fn
    · rw [LHom.funMap_sumInl, LHom.funMap_sumInl]; cases fn <;> simp
    · exact isEmptyElim fn
  map_rel' {_} rl x := by
    rcases rl with rl | rl
    · exact isEmptyElim rl
    · cases rl
      change RelMap (leSymb : (Language.ring.sum Language.order).Relations 2) (f ∘ x) ↔
        RelMap (leSymb : (Language.ring.sum Language.order).Relations 2) x
      simp [hf.le_iff_le]

section PureRingElementaryEmbedding

variable {R₁ : Type w₁} {R₂ : Type w₂} [Field R₁] [Field R₂] [IsRealClosed R₁] [IsRealClosed R₂]
  [CompatibleRing R₁] [CompatibleRing R₂]

private lemma map_formula_of_ringEmbedding_isRealClosed (f : R₁ ↪[Language.ring] R₂)
    {n : ℕ} (φ : Language.ring.Formula (Fin n)) (x : Fin n → R₁) :
    φ.Realize (f ∘ x) ↔ φ.Realize x := by
  let _ : LinearOrder R₁ := IsRealClosed.linearOrder R₁
  have _ : IsStrictOrderedRing R₁ := IsRealClosed.isStrictOrderedRing R₁
  let _ : LinearOrder R₂ := IsRealClosed.linearOrder R₂
  have _ : IsStrictOrderedRing R₂ := IsRealClosed.isStrictOrderedRing R₂
  let _ : Language.order.Structure R₁ := Language.orderStructure R₁
  let _ : Language.order.Structure R₂ := Language.orderStructure R₂
  let fh : R₁ →+* R₂ := (ringEmbeddingEquiv R₁ R₂ f).val
  let f_or := orderedRingEmbeddingOfStrictMono fh (RingHom.strictMono_of_isRealClosed fh)
  let g_or : R₁ ↪ₑ[Language.ring.sum Language.order] R₂ :=
    Theory.isModelComplete_RCF.elementaryEmbeddingOfEmbedding f_or
  have h := g_or.map_formula
    ((LHom.sumInl : Language.ring →ᴸ Language.ring.sum Language.order).onFormula φ) x
  rwa [LHom.realize_onFormula, LHom.realize_onFormula] at h

/-- In the pure ring language `Language.ring`, every ring embedding `f : R₁ ↪[Language.ring] R₂`
between compatible real closed fields upgrades to an elementary embedding
`R₁ ↪ₑ[Language.ring] R₂` with the same underlying map. -/
noncomputable def elementaryEmbeddingOfRingEmbedding (f : R₁ ↪[Language.ring] R₂) :
    R₁ ↪ₑ[Language.ring] R₂ where
  toFun := f
  map_formula' := by intro _ φ x; exact map_formula_of_ringEmbedding_isRealClosed f φ x

/-- Coercion of `elementaryEmbeddingOfRingEmbedding f` to a function agrees with `f`. -/
@[simp, grind =]
theorem coe_elementaryEmbeddingOfRingEmbedding (f : R₁ ↪[Language.ring] R₂) :
    ((elementaryEmbeddingOfRingEmbedding f : R₁ ↪ₑ[Language.ring] R₂) : R₁ → R₂) = f := rfl

/-- Evaluation of `elementaryEmbeddingOfRingEmbedding f` at `x` equals `f x`. -/
@[simp, grind =]
theorem elementaryEmbeddingOfRingEmbedding_apply (f : R₁ ↪[Language.ring] R₂) (x : R₁) :
    elementaryEmbeddingOfRingEmbedding f x = f x := rfl

end PureRingElementaryEmbedding

private noncomputable def ringTermToPoly : Language.ring.Term (Fin 1) → Polynomial ℤ
  | .var _ => Polynomial.X
  | .func .add ts => ringTermToPoly (ts 0) + ringTermToPoly (ts 1)
  | .func .mul ts => ringTermToPoly (ts 0) * ringTermToPoly (ts 1)
  | .func .neg ts => -ringTermToPoly (ts 0)
  | .func .zero _ => 0
  | .func .one _ => 1

private lemma realize_eq_eval_ringTermToPoly {R : Type*} [CommRing R] [CompatibleRing R]
    (t : Language.ring.Term (Fin 1)) (v : Fin 1 → R) :
    t.realize v = ((ringTermToPoly t).map (Int.castRingHom R)).eval (v 0) := by
  induction t with
  | var i => rw [Subsingleton.elim i 0]; simp [ringTermToPoly]
  | func f ts ih =>
    cases f
    · change funMap addFunc _ = _; simp [ringTermToPoly, ih]
    · change funMap mulFunc _ = _; simp [ringTermToPoly, ih]
    · change funMap negFunc _ = _; simp [ringTermToPoly, ih]
    · change funMap zeroFunc _ = _; simp [ringTermToPoly]
    · change funMap oneFunc _ = _; simp [ringTermToPoly]

private lemma finite_or_cofinite_of_isQF_ring_field {R : Type*} [Field R] [CompatibleRing R]
    {φ : Language.ring.BoundedFormula (Fin 1) 0} (hφ : φ.IsQF) :
    {x : R | φ.Realize ![x] default}.Finite ∨ {x : R | φ.Realize ![x] default}ᶜ.Finite := by
  induction hφ with
  | falsum =>
    have heq : {x : R | (⊥ : Language.ring.BoundedFormula (Fin 1) 0).Realize ![x] default} = ∅ := by
      ext x; simp
    exact .inl (heq ▸ finite_empty)
  | of_isAtomic hA =>
    cases hA with
    | equal t₁ t₂ =>
      classical
      let proj : Fin 1 ⊕ Fin 0 → Fin 1 := Sum.elim id Fin.elim0
      let p : R[X] := (ringTermToPoly (t₁.relabel proj) -
        ringTermToPoly (t₂.relabel proj)).map (Int.castRingHom R)
      have heq : {x : R | (t₁.bdEqual t₂).Realize ![x] default} = {x : R | p.eval x = 0} := by
        ext x
        have hsub : Sum.elim (![x] : Fin 1 → R) (default : Fin 0 → R) = (![x] : Fin 1 → R) ∘ proj :=
          funext fun | .inl _ => rfl | .inr j => j.elim0
        simp only [BoundedFormula.realize_bdEqual, hsub, ← Term.realize_relabel,
          realize_eq_eval_ringTermToPoly, mem_ofPred_eq, Polynomial.map_sub, Polynomial.eval_sub,
          sub_eq_zero, Matrix.cons_val_zero, p]
      rw [heq]
      by_cases hp0 : p = 0
      · rw [hp0]; exact .inr (by simp)
      · refine .inl (p.roots.toFinset.finite_toSet.subset fun x hx ↦ ?_)
        simpa [Polynomial.mem_roots hp0] using hx
    | rel r _ => exact nomatch r
  | @imp ψ₁ ψ₂ _ _ ih₁ ih₂ =>
    have hEq : {x : R | (ψ₁.imp ψ₂).Realize ![x] default} =
        {x : R | ψ₁.Realize ![x] default}ᶜ ∪ {x : R | ψ₂.Realize ![x] default} := by
      ext x; simp [imp_iff_not_or]
    rw [hEq]
    rcases ih₁ with h₁ | h₁
    · exact .inr (by simpa [compl_union] using h₁.inter_of_left _)
    · rcases ih₂ with h₂ | h₂
      · exact .inl (h₁.union h₂)
      · exact .inr (by simpa [compl_union] using h₂.inter_of_right _)

private lemma not_hasQuantifierElimination_ring_of_isRealClosed {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] [CompatibleRing R] :
    ¬ Structure.HasQuantifierElimination Language.ring R := by
  intro hQE
  let φ : Language.ring.BoundedFormula (Fin 1) 0 :=
    ∃' (((&0 * &0 : Language.ring.Term (Fin 1 ⊕ Fin 1))) =' Term.var (Sum.inl 0))
  obtain ⟨ψ, hψ_qf, hψ_iff⟩ := hQE (Fin 1) 0 φ
  let S : Set R := {x : R | ψ.Realize ![x] default}
  have hset_eq : S = Set.Ici (0 : R) := by
    ext x
    change ψ.Realize ![x] default ↔ x ∈ Set.Ici (0 : R)
    rw [← hψ_iff ![x] default]
    simp only [φ, BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual, realize_mul,
      Function.comp_apply, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
      Matrix.cons_val_zero, mem_Ici, IsRealClosed.nonneg_iff_isSquare, IsSquare]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, hy.symm⟩, fun ⟨y, hy⟩ ↦ ⟨y, hy.symm⟩⟩
  have hfincofin : S.Finite ∨ Sᶜ.Finite := finite_or_cofinite_of_isQF_ring_field hψ_qf
  rcases hfincofin with hfin | hcofin
  · rw [hset_eq] at hfin
    exact Set.Infinite.not_finite (Set.infinite_of_injective_forall_mem Nat.cast_injective
      fun n : ℕ ↦ (Nat.cast_nonneg n : (0 : R) ≤ n)) hfin
  · rw [hset_eq, compl_Ici] at hcofin
    have hinj : Function.Injective (fun n : ℕ ↦ -((n : R) + 1)) := fun _ _ h ↦
      Nat.cast_injective (R := R) (by linarith)
    have hmem : ∀ n : ℕ, -((n : R) + 1) ∈ Set.Iio (0 : R) := fun n ↦ by
      simp only [mem_Iio]
      linarith [Nat.cast_nonneg (α := R) n]
    exact Set.Infinite.not_finite (Set.infinite_of_injective_forall_mem hinj hmem) hcofin

/-- In the pure ring language `Language.ring`, `(ℝ, +, *, -, 0, 1)` fails quantifier elimination:
`{x : ℝ | 0 ≤ x}` is `∅`-definable by `∃ y, y * y = x` yet is neither finite nor cofinite. -/
theorem not_hasQuantifierElimination_ring_real :
    let _ := compatibleRingOfRing ℝ
    ¬ Structure.HasQuantifierElimination Language.ring ℝ := by
  intro _
  exact not_hasQuantifierElimination_ring_of_isRealClosed (R := ℝ)

/-! ### 2. Completeness, Tarski Transfer, and Semialgebraic Projections -/

/-- `Theory.RCF` is satisfiable (witnessed by `ℝ`). -/
theorem _root_.FirstOrder.Language.Theory.isSatisfiable_RCF :
    Theory.RCF.IsSatisfiable := by
  let _ := compatibleRingOfRing ℝ
  let _ := Language.orderStructure ℝ
  exact Theory.Model.isSatisfiable ℝ

/-- Any two real closed ordered fields `R₁ : Type w₁` and `R₂ : Type w₂` are elementarily equivalent
in `Language.ring.sum Language.order`. -/
theorem elementarilyEquivalent_RCF
    (R₁ : Type w₁) (R₂ : Type w₂)
    [Field R₁] [LinearOrder R₁] [IsStrictOrderedRing R₁] [IsRealClosed R₁]
    [CompatibleRing R₁] [Language.order.Structure R₁]
    [(Language.ring.sum Language.order).OrderedStructure R₁]
    [Field R₂] [LinearOrder R₂] [IsStrictOrderedRing R₂] [IsRealClosed R₂]
    [CompatibleRing R₂] [Language.order.Structure R₂]
    [(Language.ring.sum Language.order).OrderedStructure R₂] :
    R₁ ≅[Language.ring.sum Language.order] R₂ := by
  let E₁ := algebraicClosure ℚ R₁
  let E₂ := algebraicClosure ℚ R₂
  have _ : IsStrictOrderedRing E₁ := E₁.toSubalgebra.toIsStrictOrderedRing
  have _ : IsStrictOrderedRing E₂ := E₂.toSubalgebra.toIsStrictOrderedRing
  let _ : CompatibleRing E₁ := compatibleRingOfRing E₁
  let _ : CompatibleRing E₂ := compatibleRingOfRing E₂
  let _ : Language.order.Structure E₁ := Language.orderStructure E₁
  let _ : Language.order.Structure E₂ := Language.orderStructure E₂
  let e_iso : E₁ ≃[Language.ring.sum Language.order] E₂ :=
    (orderedRingIsoEquiv E₁ E₂).symm (IsRealClosure.orderRingIso ℚ E₁ E₂)
  let emb₁ := orderedRingEmbeddingOfStrictMono (algebraMap E₁ R₁) fun _ _ h ↦ h
  let emb₂ := orderedRingEmbeddingOfStrictMono (algebraMap E₂ R₂) fun _ _ h ↦ h
  let elem₁ : E₁ ↪ₑ[Language.ring.sum Language.order] R₁ :=
    Theory.isModelComplete_RCF.elementaryEmbeddingOfEmbedding emb₁
  let elem₂ : E₂ ↪ₑ[Language.ring.sum Language.order] R₂ :=
    Theory.isModelComplete_RCF.elementaryEmbeddingOfEmbedding emb₂
  exact elem₁.elementarilyEquivalent.symm.trans
    (e_iso.toElementaryEmbedding.elementarilyEquivalent.trans elem₂.elementarilyEquivalent)

/-- **Completeness of `Theory.RCF`**: the first-order theory of real closed ordered fields is
complete in `Language.ring.sum Language.order`. -/
theorem _root_.FirstOrder.Language.Theory.isComplete_RCF :
    Theory.RCF.IsComplete := by
  rw [Theory.IsComplete.isComplete_iff_models_elementarily_equivalent]
  exact ⟨Theory.isSatisfiable_RCF, fun M₁ M₂ ↦
    with_rcf_model_pair M₁ M₂ fun R₁ R₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e₁ e₂ ↦
    e₁.toElementaryEmbedding.elementarilyEquivalent.trans
      ((elementarilyEquivalent_RCF R₁ R₂).trans
        e₂.symm.toElementaryEmbedding.elementarilyEquivalent)⟩

/-- **Tarski's Transfer Principle (`Language.ring.sum Language.order`)**: every real closed ordered
field `R` is elementarily equivalent to `(ℝ, +, *, -, 0, 1, ≤)`. -/
theorem elementarilyEquivalent_real_of_isRealClosed (R : Type w)
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    [CompatibleRing R] [Language.order.Structure R]
    [(Language.ring.sum Language.order).OrderedStructure R] :
    let _ := compatibleRingOfRing ℝ
    let _ := Language.orderStructure ℝ
    R ≅[Language.ring.sum Language.order] ℝ := by
  intro _ _
  exact elementarilyEquivalent_RCF R ℝ

/-- **Tarski's Transfer Principle (`Language.ring`)**: every compatible real closed field `R` is
elementarily equivalent to `(ℝ, +, *, -, 0, 1)` in the pure ring language `Language.ring`. -/
theorem elementarilyEquivalent_ring_real_of_isRealClosed (R : Type w)
    [Field R] [IsRealClosed R] [CompatibleRing R] :
    let _ := compatibleRingOfRing ℝ
    R ≅[Language.ring] ℝ := by
  intro _
  let _ : LinearOrder R := IsRealClosed.linearOrder R
  have _ : IsStrictOrderedRing R := IsRealClosed.isStrictOrderedRing R
  let _ : Language.order.Structure R := Language.orderStructure R
  let _ : Language.order.Structure ℝ := Language.orderStructure ℝ
  have hee := elementarilyEquivalent_RCF R ℝ
  rw [elementarilyEquivalent_iff] at hee ⊢
  intro σ
  have h := hee ((LHom.sumInl : Language.ring →ᴸ Language.ring.sum Language.order).onSentence σ)
  rwa [LHom.realize_onSentence, LHom.realize_onSentence] at h

/-- **Unconditional Tarski–Seidenberg Projection Theorem**: over every real closed ordered field
`R`, semialgebraic sets are closed under coordinate projection
(`TauCeti.HasSemialgebraicProjections R`). -/
theorem _root_.IsRealClosed.hasSemialgebraicProjections (R : Type w)
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] :
    TauCeti.HasSemialgebraicProjections R := by
  let _ : CompatibleRing R := compatibleRingOfRing R
  let _ : Language.order.Structure R := Language.orderStructure R
  rw [TauCeti.hasSemialgebraicProjections_iff_forall_definable_isSemialgebraic]
  intro n s hs
  obtain ⟨φ, rfl⟩ := Set.definable_iff_exists_formula_sum.mp hs
  have hQE := Structure.hasQuantifierElimination_orderedRing_of_isRealClosed R
  obtain ⟨ψ₀, hψ₀_qf, hψ₀_iff⟩ := hQE.exists_isQF φ
  rw [TauCeti.isSemialgebraic_iff_exists_isQF]
  let g : ↥(univ : Set R) ⊕ Fin n → R ⊕ Fin n := Sum.map Subtype.val id
  refine ⟨ψ₀.mapFreeVar g, hψ₀_qf.mapFreeVar g, ?_⟩
  ext v
  simp only [mem_ofPred_eq, Formula.Realize]
  rw [BoundedFormula.realize_mapFreeVar, hψ₀_iff]
  rw [show Sum.elim id v ∘ g = Sum.elim (Subtype.val : ↥(univ : Set R) → R) v from
    funext fun | .inl _ => rfl | .inr _ => rfl]

/-- Separating `[Nontrivial]` witness: `ℚ` models `Theory.orderedField` yet fails to model
`Theory.RCF` (`2` is nonnegative in `ℚ` with no rational square root). -/
theorem rat_models_orderedField_and_not_RCF :
    let _ := compatibleRingOfRing ℚ
    let _ := Language.orderStructure ℚ
    ℚ ⊨ Theory.orderedField ∧ ¬ ℚ ⊨ Theory.RCF := by
  intro _ _
  exact ⟨inferInstance, fun h ↦
    IsRealClosed.rat_isSemireal_and_not_isRealClosed.2 (models_RCF_iff_isRealClosed.mp h)⟩

end OrderedRing

end FirstOrder
