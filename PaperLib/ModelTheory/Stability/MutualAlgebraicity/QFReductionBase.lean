module

public import PaperLib.ModelTheory.Stability.MutualAlgebraicity.DisjointTuples
import Mathlib.Data.Fin.VecNotation

/-!
# Foundations for Mutually Algebraic Quantifier-Free Reduction

This module establishes the core building blocks for quantifier-free reduction in mutually algebraic
structures: the inductive predicate `IsBCQFMA` for Boolean combinations of quantifier-free mutually
algebraic `L[[M]]`-formulas, hyperplane restriction (`exists_isBCQFMA_of_restrict_hyperplanes`),
quantifier-free majority-vote threshold formulas (`atLeastCount`), and $\mathbb{F}_2$ bilinear
evaluation dualization (`BoolBilinearExpr` and `exists_boolBilinearExpr_of_rank`).

## Main declarations

- `PaperLib.FirstOrder.Language.Formula.IsBCQFMA`: inductive predicate for Boolean combinations of
  quantifier-free mutually algebraic `L[[M]]`-formulas.
- `PaperLib.FirstOrder.Language.Formula.substCoord`: coordinate substitution of a parameter
  constant.
- `PaperLib.FirstOrder.Language.Formula.exists_isBCQFMA_of_restrict_hyperplanes`: hyperplane
  restriction
  lifting an `IsBCQFMA` equivalence off a finite bad set to all of `M ^ (n + 1)`.
- `PaperLib.FirstOrder.Language.Formula.atLeastCount`: threshold formula for finite majority voting.
- `PaperLib.FirstOrder.Language.QFReductionDetail.exists_boolBilinearExpr_of_rank`: Gaussian
  rank-reduction
  decomposition of finite-rank Boolean kernels into finitely many univariate slices.

## References

* Patrick Lutz, James Walsh, *A theory satisfying a strong version of Tennenbaum's theorem*,
  arXiv:2309.11598 (2023) (source licensed under CC BY 4.0).
-/

public section

universe u v u' w

open FirstOrder FirstOrder.Language

namespace PaperLib.FirstOrder.Language

namespace Formula

section IsBCQFMA

variable {L : Language.{u, v}}

/-- Boolean combinations of quantifier-free mutually algebraic `L[[M]]`-formulas on `Fin n`. -/
inductive IsBCQFMA (M : Type w) [L.Structure M] : {n : ℕ} → L[[M]].Formula (Fin n) → Prop
  | of_relabel {m n : ℕ} {ψ : L[[M]].Formula (Fin m)} (hqf : ψ.IsQF)
      (hMA : IsMutuallyAlgebraic M ψ) (ι : Fin m ↪ Fin n) : IsBCQFMA M (ψ.relabel ι)
  | bot {n : ℕ} : IsBCQFMA M (⊥ : L[[M]].Formula (Fin n))
  | imp {n : ℕ} {φ₁ φ₂ : L[[M]].Formula (Fin n)} :
      IsBCQFMA M φ₁ → IsBCQFMA M φ₂ → IsBCQFMA M (φ₁.imp φ₂)

namespace IsBCQFMA

variable {M : Type w} [L.Structure M]

omit [L.Structure M] in
lemma isQF_formula_relabel {α β : Type u'} (f : α → β) {φ : L.Formula α} (hφ : φ.IsQF) :
    (φ.relabel f).IsQF := by
  induction hφ with
  | falsum => exact BoundedFormula.IsQF.falsum
  | of_isAtomic h =>
    cases h with
    | equal _ _ => exact (BoundedFormula.IsAtomic.equal _ _).isQF
    | rel _ _ => exact (BoundedFormula.IsAtomic.rel _ _).isQF
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

lemma isQF {n : ℕ} {φ : L[[M]].Formula (Fin n)} (hφ : IsBCQFMA M φ) : φ.IsQF := by
  induction hφ with
  | of_relabel hqf _ ι => exact isQF_formula_relabel (⇑ι) hqf
  | bot => exact BoundedFormula.IsQF.falsum
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

lemma isBC {n : ℕ} {φ : L[[M]].Formula (Fin n)} (hφ : IsBCQFMA M φ) :
    IsBooleanCombinationOfMutuallyAlgebraic M φ := by
  induction hφ with
  | of_relabel _ hMA ι => exact IsBooleanCombinationOfMutuallyAlgebraic.of_relabel hMA ι
  | bot => exact IsBooleanCombinationOfMutuallyAlgebraic.bot
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

lemma top {n : ℕ} : IsBCQFMA M (⊤ : L[[M]].Formula (Fin n)) := bot.imp bot

lemma not {n : ℕ} {φ : L[[M]].Formula (Fin n)} (hφ : IsBCQFMA M φ) : IsBCQFMA M (∼φ) :=
  hφ.imp bot

lemma sup {n : ℕ} {φ₁ φ₂ : L[[M]].Formula (Fin n)} (h₁ : IsBCQFMA M φ₁) (h₂ : IsBCQFMA M φ₂) :
    IsBCQFMA M (φ₁ ⊔ φ₂) := h₁.not.imp h₂

lemma inf {n : ℕ} {φ₁ φ₂ : L[[M]].Formula (Fin n)} (h₁ : IsBCQFMA M φ₁) (h₂ : IsBCQFMA M φ₂) :
    IsBCQFMA M (φ₁ ⊓ φ₂) := (h₁.imp h₂.not).not

lemma iff {n : ℕ} {φ₁ φ₂ : L[[M]].Formula (Fin n)} (h₁ : IsBCQFMA M φ₁) (h₂ : IsBCQFMA M φ₂) :
    IsBCQFMA M (φ₁.iff φ₂) := (h₁.imp h₂).inf (h₂.imp h₁)

lemma listInf {n : ℕ} {fs : List (L[[M]].Formula (Fin n))} (hfs : ∀ φ ∈ fs, IsBCQFMA M φ) :
    IsBCQFMA M (BoundedFormula.listInf fs) := by
  induction fs with
  | nil => exact top
  | cons φ fs ih =>
    exact (hfs φ List.mem_cons_self).inf (ih fun ψ h ↦ hfs ψ (List.mem_cons_of_mem φ h))

lemma listSup {n : ℕ} {fs : List (L[[M]].Formula (Fin n))} (hfs : ∀ φ ∈ fs, IsBCQFMA M φ) :
    IsBCQFMA M (BoundedFormula.listSup fs) := by
  induction fs with
  | nil => exact bot
  | cons φ fs ih =>
    exact (hfs φ List.mem_cons_self).sup (ih fun ψ h ↦ hfs ψ (List.mem_cons_of_mem φ h))

lemma of_isQF_isMA {n : ℕ} {φ : L[[M]].Formula (Fin n)} (hqf : φ.IsQF)
    (hMA : IsMutuallyAlgebraic M φ) : IsBCQFMA M φ := by
  simpa only [Function.Embedding.coe_refl, relabel_id] using
    of_relabel hqf hMA (Function.Embedding.refl (Fin n))

lemma relabel {n : ℕ} {φ : L[[M]].Formula (Fin n)} (hφ : IsBCQFMA M φ) :
    ∀ {k : ℕ} (f : Fin n → Fin k), IsBCQFMA M (φ.relabel f) := by
  induction hφ with
  | @of_relabel m _ ψ hqf hMA ι =>
    intro k f
    classical
    let s : Finset (Fin k) := Finset.univ.image (f ∘ ι)
    let e : ↥s ≃ Fin s.card := s.equivFin
    let ι' : Fin s.card ↪ Fin k :=
      ⟨fun j ↦ (e.symm j).val, fun _ _ h ↦ e.symm.injective (Subtype.ext h)⟩
    let g : Fin m → Fin s.card :=
      fun i ↦ e ⟨f (ι i), Finset.mem_image_of_mem (f ∘ ι) (Finset.mem_univ i)⟩
    have hg_surj : Function.Surjective g := fun j ↦ by
      have hj := (e.symm j).property; rw [Finset.mem_image] at hj; obtain ⟨i, _, hi⟩ := hj
      refine ⟨i, e.symm.injective (Subtype.ext ?_)⟩; dsimp [g]; simpa using hi
    have hcomp : f ∘ ι = ι' ∘ g := by
      funext i; dsimp only [Function.comp_apply, g]
      change f (ι i) = (e.symm (e ⟨f (ι i), _⟩)).val; simp
    have hrel : (ψ.relabel ⇑ι).relabel f = (ψ.relabel g).relabel ⇑ι' := by
      rw [relabel_relabel, relabel_relabel, hcomp]
    rw [hrel]
    exact of_relabel (isQF_formula_relabel g hqf) (hMA.relabel_of_surjective hg_surj) ι'
  | bot => intro k f; exact bot
  | imp _ _ ih₁ ih₂ => intro k f; exact (ih₁ f).imp (ih₂ f)

lemma of_subsingleton {n : ℕ} [Subsingleton (Fin n)] {φ : L[[M]].Formula (Fin n)}
    (hqf : φ.IsQF) : IsBCQFMA M φ :=
  of_isQF_isMA hqf (isMutuallyAlgebraic_of_subsingleton φ)

end IsBCQFMA

lemma isQF_formula_subst {α β : Type u'} {φ : L.Formula α} (hφ : φ.IsQF) (f : α → L.Term β) :
    (φ.subst f).IsQF := by
  induction hφ with
  | falsum => exact BoundedFormula.IsQF.falsum
  | of_isAtomic h =>
    cases h with
    | equal _ _ => exact (BoundedFormula.IsAtomic.equal _ _).isQF
    | rel _ _ => exact (BoundedFormula.IsAtomic.rel _ _).isQF
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

variable {M : Type w} [L.Structure M]

/-- Substitute constant `c : M` at coordinate `i₀ : Fin (n + 1)` in an `L[[M]]`-formula. -/
noncomputable def substCoord {n : ℕ} (φ : L[[M]].Formula (Fin (n + 1))) (i₀ : Fin (n + 1))
    (c : M) : L[[M]].Formula (Fin n) :=
  φ.subst (Fin.insertNth (α := fun _ ↦ L[[M]].Term (Fin n)) i₀ (L.con c).term Term.var)

omit [L.Structure M] in
lemma substCoord_isQF {n : ℕ} {φ : L[[M]].Formula (Fin (n + 1))} (hφ : φ.IsQF)
    (i₀ : Fin (n + 1)) (c : M) : (substCoord (M := M) φ i₀ c).IsQF :=
  isQF_formula_subst hφ _

@[simp] lemma realize_substCoord {n : ℕ} (φ : L[[M]].Formula (Fin (n + 1))) (i₀ : Fin (n + 1))
    (c : M) (a : Fin n → M) :
    (substCoord (M := M) φ i₀ c).Realize a ↔ φ.Realize (Fin.insertNth i₀ c a) := by
  dsimp only [substCoord]; rw [Formula.Realize, BoundedFormula.realize_subst]
  have hsub : (fun i : Fin (n + 1) ↦
        Term.realize a (Fin.insertNth (α := fun _ ↦ L[[M]].Term (Fin n)) i₀
          (L.con c).term Term.var i)) = Fin.insertNth i₀ c a := by
    ext i
    by_cases hi : i = i₀
    · subst hi; simp only [Fin.insertNth_apply_same, Constants.term, Term.realize_func]; rfl
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
      simp [Fin.insertNth_apply_succAbove]
  change BoundedFormula.Realize φ _ Fin.elim0 ↔ φ.Realize (Fin.insertNth i₀ c a)
  rw [hsub]; exact Eq.to_iff (congrArg (BoundedFormula.Realize φ _) (Subsingleton.elim _ _))

lemma exists_isBCQFMA_of_finite [Finite M] {n : ℕ} (φ : L[[M]].Formula (Fin n)) :
    ∃ ψ : L[[M]].Formula (Fin n),
      (∀ a : Fin n → M, φ.Realize a ↔ ψ.Realize a) ∧ IsBCQFMA M ψ := by
  classical
  let _ := Fintype.ofFinite M
  let good : Finset (Fin n → M) := Finset.univ.filter fun a ↦ φ.Realize a
  let ptForm (a : Fin n → M) : L[[M]].Formula (Fin n) :=
    BoundedFormula.listInf ((List.finRange n).map fun i ↦
      (Term.var i).equal (L.con (a i)).term)
  have hpt_real : ∀ (a x : Fin n → M), (ptForm a).Realize x ↔ x = a := fun a x ↦ by
    simp only [ptForm, Formula.Realize, BoundedFormula.realize_listInf, List.mem_map,
      List.mem_finRange, true_and]
    constructor
    · intro h; ext i
      have h1 := h _ ⟨i, rfl⟩
      rw [Term.equal, BoundedFormula.realize_bdEqual] at h1
      change x i = a i at h1; exact h1
    · rintro rfl _ ⟨i, rfl⟩
      rw [Term.equal, BoundedFormula.realize_bdEqual]
      change x i = x i; rfl
  have hpt_qf : ∀ a : Fin n → M, (ptForm a).IsQF := fun a ↦ by
    refine BoundedFormula.IsQF.listInf fun _ hf ↦ ?_
    rw [List.mem_map] at hf; obtain ⟨i, _, rfl⟩ := hf
    exact (BoundedFormula.IsAtomic.equal _ _).isQF
  have hpt_MA : ∀ a : Fin n → M, IsMutuallyAlgebraic M (ptForm a) := fun a ↦ by
    refine ⟨1, fun S hS hSc a₀ ↦ ?_⟩
    have hsub : ({b : ↥(Sᶜ : Set (Fin n)) → M |
        (ptForm a).Realize (patchTuple S a₀ b)}).Subsingleton := by
      intro b₁ hb₁ b₂ hb₂
      have h₁ := (hpt_real a _).mp hb₁
      have h₂ := (hpt_real a _).mp hb₂
      ext ⟨i, hi⟩
      calc b₁ ⟨i, hi⟩ = patchTuple S a₀ b₁ i := (patchTuple_of_notMem _ _ hi).symm
        _ = a i := congrFun h₁ i
        _ = patchTuple S a₀ b₂ i := (congrFun h₂ i).symm
        _ = b₂ ⟨i, hi⟩ := patchTuple_of_notMem _ _ hi
    exact Set.encard_le_one_iff_subsingleton.mpr hsub
  let ψ : L[[M]].Formula (Fin n) := BoundedFormula.listSup (good.toList.map ptForm)
  refine ⟨ψ, fun x ↦ ?_, IsBCQFMA.listSup fun _ h ↦ ?_⟩
  · simp only [ψ, Formula.Realize, BoundedFormula.realize_listSup, List.mem_map,
      Finset.mem_toList]
    constructor
    · intro hx; exact ⟨ptForm x, ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩,
        (hpt_real x x).mpr rfl⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, hx⟩
      rw [(hpt_real a x).mp hx]; exact (Finset.mem_filter.mp ha).2
  · rw [List.mem_map] at h; obtain ⟨a, _, rfl⟩ := h
    exact IsBCQFMA.of_isQF_isMA (hpt_qf a) (hpt_MA a)

lemma exists_isBCQFMA_of_restrict_hyperplanes {n : ℕ} (φ : L[[M]].Formula (Fin (n + 1)))
    (F : Finset M) (ψ₀ : L[[M]].Formula (Fin (n + 1))) (hψ₀ : IsBCQFMA M ψ₀)
    (hopen : ∀ a : Fin (n + 1) → M, (∀ i : Fin (n + 1), a i ∉ F) →
      (φ.Realize a ↔ ψ₀.Realize a))
    (hhyp : ∀ (i : Fin (n + 1)) (c : M), c ∈ F →
      ∃ χ : L[[M]].Formula (Fin n),
        (∀ b : Fin n → M, (substCoord (M := M) φ i c).Realize b ↔ χ.Realize b) ∧
        IsBCQFMA M χ) :
    ∃ ψ : L[[M]].Formula (Fin (n + 1)),
      (∀ a : Fin (n + 1) → M, φ.Realize a ↔ ψ.Realize a) ∧ IsBCQFMA M ψ := by
  classical
  let coordEmb (i : Fin (n + 1)) : Fin 1 ↪ Fin (n + 1) :=
    ⟨fun _ ↦ i, fun x y _ ↦ Subsingleton.elim x y⟩
  let eqCoord (i : Fin (n + 1)) (c : M) : L[[M]].Formula (Fin (n + 1)) :=
    ((Term.var 0).equal (L.con c).term).relabel ⇑(coordEmb i)
  have heq_real : ∀ i c (a : Fin (n + 1) → M), (eqCoord i c).Realize a ↔ a i = c := fun i c a ↦ by
    dsimp only [eqCoord]; rw [Formula.realize_relabel]
    rw [Formula.Realize, Term.equal, BoundedFormula.realize_bdEqual]
    change a i = c ↔ a i = c; rfl
  have heq_bc : ∀ i c, IsBCQFMA M (eqCoord i c) := fun i c ↦
    IsBCQFMA.of_relabel (BoundedFormula.IsAtomic.equal _ _).isQF
      (isMutuallyAlgebraic_of_subsingleton ((Term.var 0).equal (L.con c).term)) (coordEmb i)
  let pairs := (List.finRange (n + 1)).product F.toList
  let avoidF : L[[M]].Formula (Fin (n + 1)) :=
    BoundedFormula.listInf (pairs.map fun p ↦ ∼(eqCoord p.1 p.2))
  have havoid_real : ∀ a : Fin (n + 1) → M,
      avoidF.Realize a ↔ ∀ i : Fin (n + 1), a i ∉ F := fun a ↦ by
    simp only [avoidF, Formula.Realize, BoundedFormula.realize_listInf, List.mem_map]
    constructor
    · intro h i hiF
      have h1 := h _ ⟨(i, a i),
        List.mem_product.mpr ⟨List.mem_finRange _, Finset.mem_toList.mpr hiF⟩, rfl⟩
      rw [← Formula.Realize, Formula.Realize, BoundedFormula.realize_not, ← Formula.Realize,
        heq_real] at h1
      exact h1 rfl
    · rintro h _ ⟨⟨i, c⟩, hcF, rfl⟩
      rw [← Formula.Realize, Formula.Realize, BoundedFormula.realize_not, ← Formula.Realize,
        heq_real]
      intro hic; exact h i (hic ▸ Finset.mem_toList.mp (List.mem_product.mp hcF).2)
  have havoid_bc : IsBCQFMA M avoidF := by
    refine IsBCQFMA.listInf fun _ h ↦ ?_
    rw [List.mem_map] at h; obtain ⟨⟨i, c⟩, _, rfl⟩ := h
    exact (heq_bc i c).not
  choose χ hχeq hχbc using fun (p : Fin (n + 1) × M) (hp : p.2 ∈ F) ↦ hhyp p.1 p.2 hp
  let hypBranch (i : Fin (n + 1)) (c : M) (hc : c ∈ F) : L[[M]].Formula (Fin (n + 1)) :=
    eqCoord i c ⊓ (χ (i, c) hc).relabel i.succAbove
  have hhyp_bc : ∀ i c (hc : c ∈ F), IsBCQFMA M (hypBranch i c hc) := fun i c hc ↦
    (heq_bc i c).inf ((hχbc (i, c) hc).relabel _)
  have hhyp_real : ∀ i c (hc : c ∈ F) (a : Fin (n + 1) → M),
      (hypBranch i c hc).Realize a ↔ a i = c ∧ φ.Realize a := fun i c hc a ↦ by
    rw [Formula.Realize, BoundedFormula.realize_inf, ← Formula.Realize, ← Formula.Realize,
      heq_real, Formula.realize_relabel]
    constructor
    · rintro ⟨hai, hχa⟩
      refine ⟨hai, ?_⟩
      have h1 := (hχeq (i, c) hc (fun j ↦ a (i.succAbove j))).mpr hχa
      rw [realize_substCoord] at h1
      have hvec : Fin.insertNth i c (fun j ↦ a (i.succAbove j)) = a := by
        ext k; by_cases hik : k = i
        · subst hik; simp [hai]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
          simp [Fin.insertNth_apply_succAbove]
      rwa [hvec] at h1
    · rintro ⟨hai, haφ⟩
      refine ⟨hai, (hχeq (i, c) hc (fun j ↦ a (i.succAbove j))).mp ?_⟩
      rw [realize_substCoord]
      have hvec : Fin.insertNth i c (fun j ↦ a (i.succAbove j)) = a := by
        ext k; by_cases hik : k = i
        · subst hik; simp [hai]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
          simp [Fin.insertNth_apply_succAbove]
      rwa [hvec]
  let hypList : List (L[[M]].Formula (Fin (n + 1))) :=
    pairs.attach.map fun ⟨⟨i, c⟩, hp⟩ ↦
      hypBranch i c (Finset.mem_toList.mp (List.mem_product.mp hp).2)
  let ψ : L[[M]].Formula (Fin (n + 1)) := (avoidF ⊓ ψ₀) ⊔ BoundedFormula.listSup hypList
  refine ⟨ψ, fun a ↦ ?_, (havoid_bc.inf hψ₀).sup (IsBCQFMA.listSup fun _ h ↦ ?_)⟩
  · by_cases hF : ∀ i : Fin (n + 1), a i ∉ F
    · change φ.Realize a ↔ BoundedFormula.Realize ((avoidF ⊓ ψ₀) ⊔ BoundedFormula.listSup hypList)
        a default
      rw [BoundedFormula.realize_sup, BoundedFormula.realize_inf]
      constructor
      · intro ha; left; exact ⟨(havoid_real a).mpr hF, (hopen a hF).mp ha⟩
      · rintro (⟨_, hψa⟩ | hsup)
        · exact (hopen a hF).mpr hψa
        · simp only [BoundedFormula.realize_listSup, hypList, List.mem_map, List.mem_attach,
            true_and, Subtype.exists] at hsup
          obtain ⟨_, ⟨⟨i, c⟩, hp, rfl⟩, hbranch⟩ := hsup
          have hcF := Finset.mem_toList.mp (List.mem_product.mp hp).2
          have hai := ((hhyp_real i c hcF a).mp hbranch).1
          exact absurd (hai ▸ hcF) (hF i)
    · push Not at hF; obtain ⟨i₀, hi₀⟩ := hF
      have hp_mem : (i₀, a i₀) ∈ pairs :=
        List.mem_product.mpr ⟨List.mem_finRange i₀, Finset.mem_toList.mpr hi₀⟩
      change φ.Realize a ↔ BoundedFormula.Realize ((avoidF ⊓ ψ₀) ⊔ BoundedFormula.listSup hypList)
        a default
      rw [BoundedFormula.realize_sup, BoundedFormula.realize_inf]
      constructor
      · intro ha; right
        simp only [BoundedFormula.realize_listSup, hypList, List.mem_map, List.mem_attach,
          true_and, Subtype.exists]
        refine ⟨hypBranch i₀ (a i₀) hi₀, ⟨(i₀, a i₀), hp_mem, rfl⟩, ?_⟩
        exact (hhyp_real i₀ (a i₀) hi₀ a).mpr ⟨rfl, ha⟩
      · rintro (⟨hno, _⟩ | hsup)
        · exact absurd ((havoid_real a).mp hno i₀) (fun h ↦ h hi₀)
        · simp only [BoundedFormula.realize_listSup, hypList, List.mem_map, List.mem_attach,
            true_and, Subtype.exists] at hsup
          obtain ⟨_, ⟨⟨i, c⟩, hp, rfl⟩, hbranch⟩ := hsup
          exact ((hhyp_real i c _ a).mp hbranch).2
  · simp only [hypList, List.mem_map, List.mem_attach, true_and, Subtype.exists] at h
    obtain ⟨⟨i, c⟩, _, rfl⟩ := h; exact hhyp_bc i c _

/-- Quantifier-free threshold formula expressing that at least `k` formulas in `fs` hold. -/
def atLeastCount {n : ℕ} : ℕ → List (L[[M]].Formula (Fin n)) → L[[M]].Formula (Fin n)
  | 0, _ => ⊤
  | _ + 1, [] => ⊥
  | k + 1, f :: fs => (f ⊓ atLeastCount k fs) ⊔ atLeastCount (k + 1) fs

lemma isBCQFMA_atLeastCount {n : ℕ} (k : ℕ) (fs : List (L[[M]].Formula (Fin n)))
    (hfs : ∀ f ∈ fs, IsBCQFMA M f) : IsBCQFMA M (atLeastCount (M := M) k fs) := by
  induction k generalizing fs with
  | zero => simp [atLeastCount, IsBCQFMA.top]
  | succ k ihk =>
    induction fs with
    | nil => simp [atLeastCount, IsBCQFMA.bot]
    | cons f fs ihfs =>
      simp only [atLeastCount]
      exact ((hfs f List.mem_cons_self).inf
        (ihk fs fun g hg ↦ hfs g (List.mem_cons_of_mem f hg))).sup
        (ihfs fun g hg ↦ hfs g (List.mem_cons_of_mem f hg))

omit [L.Structure M] in
lemma isQF_atLeastCount {n : ℕ} (k : ℕ) (fs : List (L[[M]].Formula (Fin n)))
    (hfs : ∀ f ∈ fs, f.IsQF) : (atLeastCount (M := M) k fs).IsQF := by
  induction k generalizing fs with
  | zero => simp only [atLeastCount]; exact BoundedFormula.IsQF.top
  | succ k ihk =>
    induction fs with
    | nil => simp only [atLeastCount]; exact BoundedFormula.IsQF.falsum
    | cons f fs ihfs =>
      simp only [atLeastCount]
      exact ((hfs f List.mem_cons_self).inf
        (ihk fs fun g hg ↦ hfs g (List.mem_cons_of_mem f hg))).sup
        (ihfs fun g hg ↦ hfs g (List.mem_cons_of_mem f hg))

lemma realize_atLeastCount {n : ℕ} (k : ℕ) (fs : List (L[[M]].Formula (Fin n)))
    (a : Fin n → M) :
    (atLeastCount (M := M) k fs).Realize a ↔
      k ≤ (fs.countP fun f ↦ @decide (f.Realize a) (Classical.propDecidable _)) := by
  classical
  induction k generalizing fs with
  | zero => simp [atLeastCount]
  | succ k ihk =>
    induction fs with
    | nil => simp [atLeastCount]
    | cons f fs ihfs =>
      rw [atLeastCount, Formula.Realize, BoundedFormula.realize_sup, BoundedFormula.realize_inf]
      change (f.Realize a ∧ (atLeastCount (M := M) k fs).Realize a) ∨
        (atLeastCount (M := M) (k + 1) fs).Realize a ↔ _
      rw [ihk fs, ihfs, List.countP_cons]
      by_cases hf : f.Realize a
      · simp only [hf, decide_true, ↓reduceIte, true_and]
        exact ⟨fun h ↦ h.elim Nat.succ_le_succ (fun h1 ↦ Nat.le_trans h1 (Nat.le_succ _)),
          fun h ↦ Or.inl (Nat.le_of_succ_le_succ h)⟩
      · simp [hf]

lemma realize_majVote_eq {n : ℕ} (K : ℕ) (fs : List (L[[M]].Formula (Fin n)))
    (hlen : fs.length = 2 * K + 1) (a : Fin n → M) (b : Bool)
    (herr : (fs.countP fun f ↦
      decide ((@decide (f.Realize a) (Classical.propDecidable _)) ≠ b)) ≤ K) :
    (atLeastCount (M := M) (K + 1) fs).Realize a ↔ b = true := by
  classical
  rw [realize_atLeastCount]
  let p : L[[M]].Formula (Fin n) → Bool := fun f ↦ @decide (f.Realize a) (Classical.propDecidable _)
  have hsum : ∀ gs : List (L[[M]].Formula (Fin n)),
      gs.countP p + gs.countP (fun f ↦ !p f) = gs.length := fun gs ↦ by
    induction gs with
    | nil => simp
    | cons g gs ih =>
      simp only [List.countP_cons, List.length_cons]
      cases p g <;> simp <;> omega
  have hsum_fs := hsum fs
  cases b
  · have herr' : fs.countP p ≤ K := by
      refine le_trans (le_of_eq (congrArg (fun q ↦ fs.countP q) (funext fun f ↦ ?_))) herr
      dsimp only [p]; cases @decide (f.Realize a) (Classical.propDecidable _) <;> rfl
    simp only [Bool.false_eq_true, iff_false]
    change ¬ (K + 1 ≤ fs.countP p); omega
  · have herr' : fs.countP (fun f ↦ !p f) ≤ K := by
      refine le_trans (le_of_eq (congrArg (fun q ↦ fs.countP q) (funext fun f ↦ ?_))) herr
      dsimp only [p]; cases @decide (f.Realize a) (Classical.propDecidable _) <;> rfl
    simp only [iff_true]
    change K + 1 ≤ fs.countP p; omega

end IsBCQFMA

end Formula

namespace QFReductionDetail

/-- Boolean parity (`XOR` fold) of a `Fin k`-indexed family of Booleans. -/
@[expose] def xorFin {k : ℕ} (f : Fin k → Bool) : Bool :=
  (List.finRange k).foldr (fun i acc ↦ Bool.xor (f i) acc) false

lemma xorFin_zero (f : Fin 0 → Bool) : xorFin f = false := rfl

lemma xorFin_succ {k : ℕ} (f : Fin (k + 1) → Bool) :
    xorFin f = Bool.xor (f 0) (xorFin fun i : Fin k ↦ f i.succ) := by
  dsimp only [xorFin]; rw [List.finRange_succ]; simp [List.foldr_map]

lemma xorFin_xor {k : ℕ} (f g : Fin k → Bool) :
    xorFin (fun i ↦ Bool.xor (f i) (g i)) = Bool.xor (xorFin f) (xorFin g) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [xorFin_succ, xorFin_succ, xorFin_succ, ih]
    cases f 0 <;> cases g 0 <;> cases xorFin (fun i : Fin k ↦ f i.succ) <;>
      cases xorFin (fun i : Fin k ↦ g i.succ) <;> rfl

lemma xorFin_and_left {k : ℕ} (c : Bool) (f : Fin k → Bool) :
    (c && xorFin f) = xorFin (fun i ↦ c && f i) := by
  cases c
  · induction k with
    | zero => rfl
    | succ k ih => simp only [Bool.false_and] at ih ⊢; rw [xorFin_succ]; simpa using ih
  · simp

lemma xorFin_and_right {k : ℕ} (f : Fin k → Bool) (c : Bool) :
    (xorFin f && c) = xorFin (fun i ↦ f i && c) := by
  rw [Bool.and_comm, xorFin_and_left]; congr 1; ext i; exact Bool.and_comm _ _

lemma xorFin_false {k : ℕ} : xorFin (fun _ : Fin k ↦ false) = false := by
  induction k with
  | zero => rfl
  | succ k ih => rw [xorFin_succ]; simp [ih]

lemma xorFin_insert {k : ℕ} (i₀ : Fin (k + 1)) (f : Fin (k + 1) → Bool) :
    xorFin f = Bool.xor (f i₀) (xorFin fun j : Fin k ↦ f (i₀.succAbove j)) := by
  induction k with
  | zero => rw [Fin.eq_zero i₀, xorFin_succ]; rfl
  | succ k ih =>
    rcases Fin.eq_zero_or_eq_succ i₀ with rfl | ⟨i₀', rfl⟩
    · rw [xorFin_succ]; rfl
    · rw [xorFin_succ, xorFin_succ (fun j : Fin (k + 1) ↦ f (i₀'.succ.succAbove j))]
      have h0 : i₀'.succ.succAbove 0 = 0 := rfl
      have hs : (fun j : Fin k ↦ f (i₀'.succ.succAbove j.succ)) =
          fun j : Fin k ↦ (fun t : Fin (k + 1) ↦ f t.succ) (i₀'.succAbove j) := by
        ext j; simp [Fin.succ_succAbove_succ]
      rw [h0, hs, ih i₀' (fun t ↦ f t.succ)]
      cases f 0 <;> cases f i₀'.succ <;>
        cases xorFin (fun j : Fin k ↦ f (i₀'.succAbove j).succ) <;> rfl

/-- Boolean expression built from constants, `x`-slices `S · y`, and `y`-slices `S x ·`. -/
inductive BoolBilinearExpr (X Y : Type*) : Type _
  | xSlice (y : Y) : BoolBilinearExpr X Y
  | ySlice (x : X) : BoolBilinearExpr X Y
  | xor (e₁ e₂ : BoolBilinearExpr X Y) : BoolBilinearExpr X Y
  | and (e₁ e₂ : BoolBilinearExpr X Y) : BoolBilinearExpr X Y
  | const (b : Bool) : BoolBilinearExpr X Y

/-- Evaluates a `BoolBilinearExpr` against a binary Boolean relation `S : X → Y → Bool` at
`(x, y)`. -/
@[expose] def BoolBilinearExpr.eval {X Y : Type*} (S : X → Y → Bool) (x : X) (y : Y) :
    BoolBilinearExpr X Y → Bool
  | .xSlice y₀ => S x y₀
  | .ySlice x₀ => S x₀ y
  | .xor e₁ e₂ => Bool.xor (e₁.eval S x y) (e₂.eval S x y)
  | .and e₁ e₂ => e₁.eval S x y && e₂.eval S x y
  | .const b => b

/-- Substitutes expressions `fx` and `fy` for the `xSlice` and `ySlice` generators of a
`BoolBilinearExpr`. -/
@[expose] def BoolBilinearExpr.substSlices {X Y : Type*}
    (fx : Y → BoolBilinearExpr X Y) (fy : X → BoolBilinearExpr X Y) :
    BoolBilinearExpr X Y → BoolBilinearExpr X Y
  | .xSlice y₀ => fx y₀
  | .ySlice x₀ => fy x₀
  | .xor e₁ e₂ => .xor (e₁.substSlices fx fy) (e₂.substSlices fx fy)
  | .and e₁ e₂ => .and (e₁.substSlices fx fy) (e₂.substSlices fx fy)
  | .const b => .const b

lemma BoolBilinearExpr.eval_substSlices {X Y : Type*}
    (S₁ S₂ : X → Y → Bool) (fx : Y → BoolBilinearExpr X Y) (fy : X → BoolBilinearExpr X Y)
    (hfx : ∀ x y₀ y, (fx y₀).eval S₁ x y = S₂ x y₀)
    (hfy : ∀ x₀ x y, (fy x₀).eval S₁ x y = S₂ x₀ y)
    (e : BoolBilinearExpr X Y) (x : X) (y : Y) :
    (e.substSlices fx fy).eval S₁ x y = e.eval S₂ x y := by
  induction e with
  | xSlice y₀ => exact hfx x y₀ y
  | ySlice x₀ => exact hfy x₀ x y
  | xor _ _ ih₁ ih₂ => simp [BoolBilinearExpr.eval, BoolBilinearExpr.substSlices, ih₁, ih₂]
  | and _ _ ih₁ ih₂ => simp [BoolBilinearExpr.eval, BoolBilinearExpr.substSlices, ih₁, ih₂]
  | const b => rfl

lemma exists_boolBilinearExpr_of_rank {X Y : Type*} [Nonempty X] [Nonempty Y] :
    ∀ (L : ℕ) (S : X → Y → Bool) (g : X → Bool) (h : Y → Bool)
      (γ : Fin L → X → Bool) (β : Fin L → Y → Bool),
      (∀ x y, S x y = Bool.xor (g x) (Bool.xor (h y) (xorFin fun i ↦ γ i x && β i y))) →
      ∃ e : BoolBilinearExpr X Y, ∀ x y, e.eval S x y = S x y := by
  intro L
  induction L with
  | zero =>
    intro S g h γ β hS
    let x₀ : X := Classical.arbitrary X
    let y₀ : Y := Classical.arbitrary Y
    refine ⟨.xor (.xSlice y₀) (.xor (.ySlice x₀) (.const (S x₀ y₀))), fun x y ↦ ?_⟩
    simp only [BoolBilinearExpr.eval, hS, xorFin_zero, Bool.xor_false]
    cases g x <;> cases g x₀ <;> cases h y <;> cases h y₀ <;> rfl
  | succ L ih =>
    intro S g h γ β hS
    let x₀ : X := Classical.arbitrary X
    let y₀ : Y := Classical.arbitrary Y
    let B (x : X) (y : Y) : Bool :=
      Bool.xor (S x y) (Bool.xor (S x y₀) (Bool.xor (S x₀ y) (S x₀ y₀)))
    have hB_eq : ∀ x y, B x y =
        xorFin (fun i : Fin (L + 1) ↦ Bool.xor (γ i x) (γ i x₀) && Bool.xor (β i y) (β i y₀)) := by
      intro x y
      have hexp : ∀ i : Fin (L + 1),
          (Bool.xor (γ i x) (γ i x₀) && Bool.xor (β i y) (β i y₀)) =
            Bool.xor (γ i x && β i y) (Bool.xor (γ i x && β i y₀)
              (Bool.xor (γ i x₀ && β i y) (γ i x₀ && β i y₀))) := fun i ↦ by
        cases γ i x <;> cases γ i x₀ <;> cases β i y <;> cases β i y₀ <;> rfl
      simp_rw [hexp, xorFin_xor]
      dsimp only [B]; simp only [hS]
      cases g x <;> cases g x₀ <;> cases h y <;> cases h y₀ <;>
        cases xorFin (fun i ↦ γ i x && β i y) <;>
        cases xorFin (fun i ↦ γ i x && β i y₀) <;>
        cases xorFin (fun i ↦ γ i x₀ && β i y) <;>
        cases xorFin (fun i ↦ γ i x₀ && β i y₀) <;> rfl
    by_cases hzero : ∀ x y, B x y = false
    · refine ⟨.xor (.xSlice y₀) (.xor (.ySlice x₀) (.const (S x₀ y₀))), fun x y ↦ ?_⟩
      have h0 := hzero x y
      dsimp only [B] at h0; simp only [BoolBilinearExpr.eval]
      revert h0; generalize S x y = s1; generalize S x y₀ = s2
      generalize S x₀ y = s3; generalize S x₀ y₀ = s4
      cases s1 <;> cases s2 <;> cases s3 <;> cases s4 <;> simp_all
    · push Not at hzero
      obtain ⟨x₁, y₁, hB1⟩ := hzero
      have hB1' : B x₁ y₁ = true := Bool.eq_true_of_not_eq_false hB1
      let a : Fin (L + 1) → X → Bool := fun i x ↦ Bool.xor (γ i x) (γ i x₀)
      let b : Fin (L + 1) → Y → Bool := fun i y ↦ Bool.xor (β i y) (β i y₀)
      have hex_i0 : ∃ i₀ : Fin (L + 1), a i₀ x₁ = true ∧ b i₀ y₁ = true := by
        by_contra hnone
        push Not at hnone
        have hall : (fun i : Fin (L + 1) ↦ a i x₁ && b i y₁) = fun _ ↦ false := by
          ext i; by_cases ha : a i x₁ = true
          · simp [ha, Bool.eq_false_iff.mpr (hnone i ha)]
          · simp [Bool.eq_false_iff.mpr ha]
        have hB1f := hB_eq x₁ y₁
        change B x₁ y₁ = xorFin (fun i ↦ a i x₁ && b i y₁) at hB1f
        rw [hall, xorFin_false, hB1'] at hB1f
        exact Bool.noConfusion hB1f
      obtain ⟨i₀, ha₀, hb₀⟩ := hex_i0
      let c (i : Fin (L + 1)) (y : Y) : Bool := Bool.xor (b i y) (b i y₁ && B x₁ y)
      let B' (x : X) (y : Y) : Bool := Bool.xor (B x y) (B x y₁ && B x₁ y)
      have hB'_sum : ∀ x y, B' x y = xorFin (fun i : Fin (L + 1) ↦ a i x && c i y) := by
        intro x y
        dsimp only [B', c]
        have hterm : ∀ i : Fin (L + 1), (a i x && Bool.xor (b i y) (b i y₁ && B x₁ y)) =
            Bool.xor (a i x && b i y) ((a i x && b i y₁) && B x₁ y) := fun i ↦ by
          cases a i x <;> cases b i y <;> cases b i y₁ <;> cases B x₁ y <;> rfl
        simp_rw [hterm, xorFin_xor, ← xorFin_and_right]
        rw [← hB_eq x y, ← hB_eq x y₁]
      have hci0 : ∀ y, c i₀ y = xorFin (fun j : Fin L ↦
          a (i₀.succAbove j) x₁ && c (i₀.succAbove j) y) := fun y ↦ by
        have hzero_x1 : xorFin (fun i : Fin (L + 1) ↦ a i x₁ && c i y) = false := by
          rw [← hB'_sum x₁ y]; dsimp only [B']; rw [hB1']; cases B x₁ y <;> rfl
        rw [xorFin_insert i₀, ha₀, Bool.true_and] at hzero_x1
        revert hzero_x1
        generalize c i₀ y = u
        generalize xorFin (fun j : Fin L ↦ a (i₀.succAbove j) x₁ && c (i₀.succAbove j) y) = v
        cases u <;> cases v <;> simp_all
      let γ' (j : Fin L) (x : X) : Bool :=
        Bool.xor (a (i₀.succAbove j) x) (a (i₀.succAbove j) x₁ && a i₀ x)
      let β' (j : Fin L) (y : Y) : Bool := c (i₀.succAbove j) y
      have hB'_red : ∀ x y, B' x y = Bool.xor false (Bool.xor false
          (xorFin fun j : Fin L ↦ γ' j x && β' j y)) := by
        intro x y
        simp only [Bool.false_xor]
        rw [hB'_sum x y, xorFin_insert i₀, hci0 y, xorFin_and_left]
        have hswap : xorFin (fun j : Fin L ↦ γ' j x && β' j y) =
            Bool.xor (xorFin fun j : Fin L ↦ a (i₀.succAbove j) x && c (i₀.succAbove j) y)
              (xorFin fun j : Fin L ↦
                a i₀ x && (a (i₀.succAbove j) x₁ && c (i₀.succAbove j) y)) := by
          rw [← xorFin_xor]; congr 1; ext j; dsimp only [γ', β']
          cases a (i₀.succAbove j) x <;> cases a (i₀.succAbove j) x₁ <;>
            cases a i₀ x <;> cases c (i₀.succAbove j) y <;> rfl
        rw [hswap, Bool.xor_comm]
      obtain ⟨e', he'⟩ := ih B' (fun _ ↦ false) (fun _ ↦ false) γ' β' hB'_red
      let liftB (y' : Y) : BoolBilinearExpr X Y :=
        .xor (.xSlice y') (.xor (.xSlice y₀) (.const (Bool.xor (S x₀ y') (S x₀ y₀))))
      let liftBy (x' : X) : BoolBilinearExpr X Y :=
        .xor (.ySlice x') (.xor (.ySlice x₀) (.const (Bool.xor (S x' y₀) (S x₀ y₀))))
      have h_liftB : ∀ x y' y, (liftB y').eval S x y = B x y' := fun _ _ _ ↦ rfl
      have h_liftBy : ∀ x' x y, (liftBy x').eval S x y = B x' y := fun x' x y ↦ by
        dsimp only [liftBy, BoolBilinearExpr.eval, B]
        generalize S x' y = s1; generalize S x' y₀ = s2
        generalize S x₀ y = s3; generalize S x₀ y₀ = s4
        cases s1 <;> cases s2 <;> cases s3 <;> cases s4 <;> rfl
      let fx (y' : Y) : BoolBilinearExpr X Y :=
        .xor (liftB y') (.and (liftB y₁) (.const (B x₁ y')))
      let fy (x' : X) : BoolBilinearExpr X Y :=
        .xor (liftBy x') (.and (.const (B x' y₁)) (liftBy x₁))
      let eB' : BoolBilinearExpr X Y := e'.substSlices fx fy
      have heB' : ∀ x y, eB'.eval S x y = B' x y := fun x y ↦ by
        dsimp only [eB']
        rw [BoolBilinearExpr.eval_substSlices S B' fx fy
          (fun x y' y ↦ by dsimp only [fx, BoolBilinearExpr.eval, B']; rw [h_liftB, h_liftB])
          (fun x' x y ↦ by dsimp only [fy, BoolBilinearExpr.eval, B']; rw [h_liftBy, h_liftBy]),
          he']
      refine ⟨.xor (.xSlice y₀) (.xor (.ySlice x₀) (.xor (.const (S x₀ y₀))
        (.xor (.and (liftB y₁) (liftBy x₁)) eB'))), fun x y ↦ ?_⟩
      simp only [BoolBilinearExpr.eval, heB', h_liftB, h_liftBy]
      have hB'def : B' x y = Bool.xor (B x y) (B x y₁ && B x₁ y) := rfl
      have hBdef : B x y = Bool.xor (S x y) (Bool.xor (S x y₀) (Bool.xor (S x₀ y) (S x₀ y₀))) := rfl
      rw [hB'def, hBdef]
      generalize S x y = s0; generalize S x y₀ = s1; generalize S x₀ y = s2
      generalize S x₀ y₀ = s3; generalize (B x y₁ && B x₁ y) = s4
      cases s0 <;> cases s1 <;> cases s2 <;> cases s3 <;> cases s4 <;> rfl

end QFReductionDetail

end PaperLib.FirstOrder.Language
