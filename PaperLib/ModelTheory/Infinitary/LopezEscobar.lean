module

public import PaperLib.ModelTheory.Infinitary.PositiveHierarchy
public import PaperLib.ModelTheory.Infinitary.VaughtTransform
public import TauCeti.ModelTheory.Scott.NatPredicate

import PaperLib.ModelTheory.Encoding.RelationalConfiguration.LopezEscobar

/-!
# López–Escobar's Invariant Borel Definability Theorem for `L_{ω₁ω}`

This module proves López–Escobar's invariant Borel definability theorem connecting the boldface
Borel hierarchy $(\boldsymbol{\Sigma}^0_\alpha, \boldsymbol{\Pi}^0_\alpha)$ on the Polish logic
space `TauCeti.RelationalConfiguration L ℕ` of countable relational structures to the infinitary
Borel / Lévy syntactic hierarchy $(\Sigma_\alpha^{\mathrm{inf}}, \Pi_\alpha^{\mathrm{inf}})$ of
$\mathcal{L}_{\omega_1\omega}$ across all countable ordinals $1 \le \alpha < \omega_1$:

1. **Borel complexity of formula evaluation and model classes**: in any relational language with
   countably many relation symbols of each arity, evaluating a $\Sigma_\alpha^{\mathrm{inf}}$
   (resp. $\Pi_\alpha^{\mathrm{inf}}$) formula at any tuple on a countable carrier produces a
   $\boldsymbol{\Sigma}^0_\alpha$ (resp. $\boldsymbol{\Pi}^0_\alpha$) set of configurations, and
   model classes `modelsOf σ` of sentences are isomorphism-invariant.
2. **Level-by-level definability of Vaught transforms**: using the quantifier-free pairwise
   distinctness formula `pairwiseDistinctQF` / `pairwiseDistinctω`, open-set cylinder decomposition
   into quantifier-free finitary evaluation sets, and Baire localization of Vaught transforms, for
   every $1 \le \alpha < \omega_1$, $B \in \boldsymbol{\Sigma}^0_\alpha$ (resp.
   $C \in \boldsymbol{\Pi}^0_\alpha$), and $k \in \mathbb{N}$, there exists a $k$-ary
   $\Sigma_\alpha^{\mathrm{inf}}$ (resp. $\Pi_\alpha^{\mathrm{inf}}$) formula defining
   `vaughtDelta u B` (resp. `vaughtStar u C`) simultaneously for all injective `u : Fin k → ℕ`.
3. **Level-by-level and full Borel López–Escobar equivalences**: a subset of
   `RelationalConfiguration L ℕ` is isomorphism-invariant (or `Equiv.Perm ℕ`-invariant) and
   lies in $\boldsymbol{\Sigma}^0_\alpha$ (resp. $\boldsymbol{\Pi}^0_\alpha$) for
   $1 \le \alpha < \omega_1$ if and only if it equals `modelsOf σ` for some
   $\Sigma_\alpha^{\mathrm{inf}}$ (resp. $\Pi_\alpha^{\mathrm{inf}}$) sentence $\sigma$, and it is
   isomorphism-invariant and Borel measurable if and only if it equals `modelsOf σ` for some
   sentence $\sigma \in \mathcal{L}_{\omega_1\omega}$. Concrete `[Nontrivial]` separation witnesses
   over `TauCeti.natPredicateLanguage` exhibit strict hierarchy separation and non-invariant clopen
   cylinders.

## Main declarations

- `TauCeti.RelationalConfiguration.isInvariantBlock_modelsOf`,
  `TauCeti.RelationalConfiguration.isBorelSigma_evalModelsOf_of_isLevySigma`,
  `TauCeti.RelationalConfiguration.isBorelPi_evalModelsOf_of_isLevyPi`,
  `TauCeti.RelationalConfiguration.isBorelSigma_modelsOf_of_isLevySigma`,
  `TauCeti.RelationalConfiguration.isBorelPi_modelsOf_of_isLevyPi`
- `TauCeti.RelationalConfiguration.pairwiseDistinctQF`,
  `TauCeti.RelationalConfiguration.pairwiseDistinctω`,
  `TauCeti.RelationalConfiguration.exists_eq_iUnion_evalModelsOf_of_isOpen`,
  `TauCeti.RelationalConfiguration.exists_isLevySigma_vaughtDelta_eq`,
  `TauCeti.RelationalConfiguration.exists_isLevyPi_vaughtStar_eq`
- `isomorphismInvariant_and_isBorelSigma_iff_exists_isLevySigma_modelsOf`,
  `isInvariantBlock_and_isBorelSigma_iff_exists_isLevySigma_modelsOf`,
  `isomorphismInvariant_and_isBorelPi_iff_exists_isLevyPi_modelsOf`,
  `isInvariantBlock_and_isBorelPi_iff_exists_isLevyPi_modelsOf`,
  `isomorphismInvariant_and_measurableSet_iff_exists_modelsOf`,
  `isInvariantBlock_and_measurableSet_iff_exists_modelsOf`
- `TauCeti.RelationalConfiguration.natPredSomeTrueSet`,
  `TauCeti.RelationalConfiguration.natPredAllFalseSet`,
  `TauCeti.RelationalConfiguration.natPredZeroTrueSet`,
  `TauCeti.RelationalConfiguration.not_exists_isLevySigma_one_modelsOf_eq_natPredAllFalseSet`,
  `TauCeti.RelationalConfiguration.not_exists_modelsOf_eq_natPredZeroTrueSet`

## References

* Matthew Harrison-Trainor, Miles Kretschmer, *Infinitary Logic Has No Expressive Efficiency
  Over Finitary Logic*, arXiv:2209.05615 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v w uι

namespace TauCeti.RelationalConfiguration

open FirstOrder FirstOrder.Language Set TopologicalSpace
open scoped Ordinal Pointwise

/-! ### 1. Borel Class of Formula Evaluation & Model Sets -/

section BorelEvaluation

variable {L : Language.{u, v}} [L.IsRelational]

/-- Model classes of infinitary sentences on any carrier `V` are invariant blocks under the logic
action of `Equiv.Perm V`. -/
theorem isInvariantBlock_modelsOf {V : Type w} {ι : Type uι} (σ : L.SentenceInf ι) :
    MulAction.IsInvariantBlock (Equiv.Perm V) (modelsOf (V := V) σ) :=
  isomorphismInvariant_iff_isInvariantBlock.mp
    (PaperLib.RelationalConfiguration.isomorphismInvariant_modelsOf σ)

private theorem isBorel_evalModelsOf_pair [∀ n, Countable (L.Relations n)] {V : Type w}
    [Countable V] :
    (∀ {α : Ordinal.{0}} {k : ℕ} {φ : L.BoundedFormulaω Empty k}, φ.IsLevySigma α →
      ∀ u : Fin k → V, IsBorelSigma α (evalModelsOf φ u)) ∧
    (∀ {α : Ordinal.{0}} {k : ℕ} {ψ : L.BoundedFormulaω Empty k}, ψ.IsLevyPi α →
      ∀ u : Fin k → V, IsBorelPi α (evalModelsOf ψ u)) := by
  have iUnion_borel {α : Ordinal.{0}} (hα : 1 ≤ α)
      {f : V → Set (RelationalConfiguration L V)}
      (hf : ∀ x, IsBorelSigma α (f x)) : IsBorelSigma α (⋃ x : V, f x) := by
    rcases isEmpty_or_nonempty V with hV | hV
    · rw [iUnion_of_empty]; exact .empty hα
    · obtain ⟨e, he⟩ := exists_surjective_nat V
      have heq : (⋃ x : V, f x) = ⋃ n : ℕ, f (e n) := by
        ext c; simp only [mem_iUnion]
        refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨n, hn⟩ ↦ ⟨e n, hn⟩⟩
        obtain ⟨n, hn⟩ := he x
        exact ⟨n, hn ▸ hx⟩
      rw [heq]; exact .iUnion fun n ↦ hf (e n)
  have iInter_borel {α : Ordinal.{0}} (hα : 1 ≤ α)
      {f : V → Set (RelationalConfiguration L V)}
      (hf : ∀ x, IsBorelPi α (f x)) : IsBorelPi α (⋂ x : V, f x) := by
    rw [isBorelPi_iff, compl_iInter]
    exact iUnion_borel hα fun x ↦ isBorelPi_iff.mp (hf x)
  have srec :
      ∀ {α : Ordinal.{0}} {k : ℕ} {φ : L.BoundedFormulaω Empty k}, φ.IsLevySigma α →
        ∀ u : Fin k → V, IsBorelSigma α (evalModelsOf φ u) := by
    intro α k φ hφ
    exact @BoundedFormulaInf.IsLevySigma.rec L Empty
      (fun α k φ _ ↦ ∀ u : Fin k → V, IsBorelSigma α (evalModelsOf φ u))
      (fun α k ψ _ ↦ ∀ u : Fin k → V, IsBorelPi α (evalModelsOf ψ u))
      (fun {_} hα {_ _} hθ u ↦ (isClopen_evalModelsOf_of_isQF hθ u).isBorelSigma hα)
      (fun {_ _} hγ hγα {_ _ _} ih u ↦ .of_isBorelPi_lt hγ hγα (ih u))
      (fun {_ _} hγ hγα {_ _ _} ih u ↦ by
        rw [evalModelsOf_not]; exact .compl_lt hγ hγα (ih u))
      (fun {_ _ _ _ _ _} ih₁ ih₂ u ↦ by
        rw [evalModelsOf_inf]; exact (ih₁ u).inter (ih₂ u))
      (fun {_ _ _ _ _ _} ih₁ ih₂ u ↦ by
        rw [evalModelsOf_sup]; exact (ih₁ u).union (ih₂ u))
      (fun {_} _ {_ _ _} ih u ↦ by rw [evalModelsOf_iSup]; exact .iUnion fun i ↦ ih i u)
      (fun {_ _ _} hφ₀ ih u ↦ by
        rw [evalModelsOf_ex]; exact iUnion_borel hφ₀.one_le fun x ↦ ih (Fin.snoc u x))
      (fun {_ _} hγα {_ _ _} ih u ↦ (ih u).mono hγα)
      (fun {_} hα {_ _} hθ u ↦ (isClopen_evalModelsOf_of_isQF hθ u).isBorelPi hα)
      (fun {_ _} hγ hγα {_ _ _} ih u ↦ .of_isBorelSigma_lt hγ hγα (ih u))
      (fun {_ _ _ _} ih u ↦ by rw [evalModelsOf_not]; exact isBorelPi_compl_iff.mpr (ih u))
      (fun {_ _} hγ hγα {_ _ _ _ _} ih₁ ih₂ u ↦ by
        rw [evalModelsOf_imp]
        exact (IsBorelPi.mono hγα.le (isBorelPi_compl_iff.mpr (ih₁ u))).union
          (.of_isBorelSigma_lt hγ hγα (ih₂ u)))
      (fun {_ _ _ _ _ _} ih₁ ih₂ u ↦ by
        rw [evalModelsOf_inf]; exact (ih₁ u).inter (ih₂ u))
      (fun {_ _ _ _ _ _} ih₁ ih₂ u ↦ by
        rw [evalModelsOf_sup]; exact (ih₁ u).union (ih₂ u))
      (fun {_} _ {_ _ _} ih u ↦ by rw [evalModelsOf_iInf]; exact .iInter fun i ↦ ih i u)
      (fun {_ _ _} hψ₀ ih u ↦ by
        rw [evalModelsOf_all]; exact iInter_borel hψ₀.one_le fun x ↦ ih (Fin.snoc u x))
      (fun {_ _} hγα {_ _ _} ih u ↦ (ih u).mono hγα) α k φ hφ
  refine ⟨srec, fun {α k ψ} hψ u ↦ ?_⟩
  obtain ⟨φ, hφ, heq⟩ :=
    BoundedFormulaInf.IsLevyPi.exists_isLevySigma_realize_not_iff.{u, v, 0, w} hψ
  rw [isBorelPi_iff]
  have hset : (evalModelsOf ψ u)ᶜ = evalModelsOf φ u := by
    ext c
    simp only [mem_compl_iff, mem_evalModelsOf_iff]
    exact (@heq V c.toStructure Empty.elim u).symm
  rw [hset]
  exact srec hφ u

/-- **López–Escobar Part (i), $\Sigma_\alpha^{\mathrm{inf}}$ evaluation**: in a relational
language with countably many relation symbols of each arity, evaluating a
$\Sigma_\alpha^{\mathrm{inf}}$ formula at any tuple on a countable carrier yields a
$\boldsymbol{\Sigma}^0_\alpha$ set of configurations. -/
theorem isBorelSigma_evalModelsOf_of_isLevySigma [∀ n, Countable (L.Relations n)] {V : Type w}
    [Countable V] {α : Ordinal.{0}} {k : ℕ} {φ : L.BoundedFormulaω Empty k}
    (hφ : φ.IsLevySigma α) (u : Fin k → V) :
    IsBorelSigma α (evalModelsOf φ u) :=
  isBorel_evalModelsOf_pair.1 hφ u

/-- **López–Escobar Part (i), $\Pi_\alpha^{\mathrm{inf}}$ evaluation**: in a relational language
with countably many relation symbols of each arity, evaluating a $\Pi_\alpha^{\mathrm{inf}}$
formula at any tuple on a countable carrier yields a $\boldsymbol{\Pi}^0_\alpha$ set of
configurations. -/
theorem isBorelPi_evalModelsOf_of_isLevyPi [∀ n, Countable (L.Relations n)] {V : Type w}
    [Countable V] {α : Ordinal.{0}} {k : ℕ} {ψ : L.BoundedFormulaω Empty k}
    (hψ : ψ.IsLevyPi α) (u : Fin k → V) :
    IsBorelPi α (evalModelsOf ψ u) :=
  isBorel_evalModelsOf_pair.2 hψ u

/-- Sentence specialization of `isBorelSigma_evalModelsOf_of_isLevySigma`: the model class of a
$\Sigma_\alpha^{\mathrm{inf}}$ sentence on a countable carrier belongs to
$\boldsymbol{\Sigma}^0_\alpha$. -/
theorem isBorelSigma_modelsOf_of_isLevySigma [∀ n, Countable (L.Relations n)] {V : Type w}
    [Countable V] {α : Ordinal.{0}} {σ : L.Sentenceω} (hσ : σ.IsLevySigma α) :
    IsBorelSigma α (modelsOf (V := V) σ) := by
  rw [← evalModelsOf_elim0_eq_modelsOf]
  exact isBorelSigma_evalModelsOf_of_isLevySigma hσ Fin.elim0

/-- Sentence specialization of `isBorelPi_evalModelsOf_of_isLevyPi`: the model class of a
$\Pi_\alpha^{\mathrm{inf}}$ sentence on a countable carrier belongs to
$\boldsymbol{\Pi}^0_\alpha$. -/
theorem isBorelPi_modelsOf_of_isLevyPi [∀ n, Countable (L.Relations n)] {V : Type w}
    [Countable V] {α : Ordinal.{0}} {σ : L.Sentenceω} (hσ : σ.IsLevyPi α) :
    IsBorelPi α (modelsOf (V := V) σ) := by
  rw [← evalModelsOf_elim0_eq_modelsOf]
  exact isBorelPi_evalModelsOf_of_isLevyPi hσ Fin.elim0

end BorelEvaluation

/-! ### 2. Pairwise Distinctness & Open Cylinder Decomposition -/

section PairwiseDistinct

variable (L : Language.{u, v})

/-- Finitary quantifier-free bounded formula asserting that the `k` bound variables
`v_0, …, v_{k-1}` are pairwise distinct: $\bigwedge_{i < j} \neg(v_i = v_j)$. -/
def pairwiseDistinctQF (k : ℕ) : L.BoundedFormula Empty k :=
  (((List.finRange k).product (List.finRange k)).filter (fun p ↦ decide (p.1 < p.2)) |>.map
    fun p ↦ ((Term.var (.inr p.1)).bdEqual (Term.var (.inr p.2))).not).foldr (· ⊓ ·) ⊤

/-- Definitional unfolding of `pairwiseDistinctQF`. -/
theorem pairwiseDistinctQF_def (k : ℕ) :
    pairwiseDistinctQF L k =
      (((List.finRange k).product (List.finRange k)).filter (fun p ↦ decide (p.1 < p.2)) |>.map
        fun p ↦
          ((Term.var (.inr p.1)).bdEqual (Term.var (.inr p.2))).not).foldr (· ⊓ ·) ⊤ :=
  rfl

/-- Infinitary $\mathcal{L}_{\omega_1\omega}$ formula asserting pairwise distinctness of the `k`
bound variables, obtained by embedding `pairwiseDistinctQF`. -/
def pairwiseDistinctω (k : ℕ) : L.BoundedFormulaω Empty k :=
  (pairwiseDistinctQF L k).toOmega

/-- Definitional unfolding of `pairwiseDistinctω`. -/
theorem pairwiseDistinctω_def (k : ℕ) :
    pairwiseDistinctω L k = (pairwiseDistinctQF L k).toOmega :=
  rfl

variable {L}

private theorem isQF_foldr_inf {α : Type*} {n : ℕ} (l : List (L.BoundedFormula α n))
    (hl : ∀ φ ∈ l, φ.IsQF) : (l.foldr (· ⊓ ·) ⊤).IsQF := by
  induction l with
  | nil => exact BoundedFormula.IsQF.top
  | cons φ l ih =>
    exact (hl φ List.mem_cons_self).inf (ih fun ψ hψ ↦ hl ψ (List.mem_cons_of_mem φ hψ))

/-- `pairwiseDistinctQF L k` is quantifier-free. -/
theorem isQF_pairwiseDistinctQF (k : ℕ) : (pairwiseDistinctQF L k).IsQF := by
  refine isQF_foldr_inf _ fun φ hφ ↦ ?_
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hφ
  exact (BoundedFormula.IsAtomic.equal _ _).isQF.not

/-- `pairwiseDistinctω L k` belongs to $\Sigma_\alpha^{\mathrm{inf}}$ for every $1 \le \alpha$. -/
theorem isLevySigma_pairwiseDistinctω {α : Ordinal.{0}} (hα : 1 ≤ α) (k : ℕ) :
    (pairwiseDistinctω L k).IsLevySigma α :=
  .of_isQF hα (isQF_pairwiseDistinctQF k)

/-- `pairwiseDistinctω L k` belongs to $\Pi_\alpha^{\mathrm{inf}}$ for every $1 \le \alpha$. -/
theorem isLevyPi_pairwiseDistinctω {α : Ordinal.{0}} (hα : 1 ≤ α) (k : ℕ) :
    (pairwiseDistinctω L k).IsLevyPi α :=
  .of_isQF hα (isQF_pairwiseDistinctQF k)

/-- A tuple `u : Fin k → M` realizes `pairwiseDistinctQF L k` iff `u` is injective. -/
@[simp, grind =]
theorem realize_pairwiseDistinctQF_iff {M : Type w} [L.Structure M] {k : ℕ}
    {v : Empty → M} {u : Fin k → M} :
    (pairwiseDistinctQF L k).Realize v u ↔ Function.Injective u := by
  rw [pairwiseDistinctQF_def, BoundedFormula.realize_foldr_inf]
  refine ⟨fun h i j hij ↦ ?_, fun hu φ hφ ↦ ?_⟩
  · have hmem {a b : Fin k} (hab : a < b) :
        ((Term.var (.inr a)).bdEqual (Term.var (.inr b)) : L.BoundedFormula Empty k).not ∈
          (((List.finRange k).product (List.finRange k)).filter
            (fun p ↦ decide (p.1 < p.2))).map
            fun p ↦ ((Term.var (.inr p.1)).bdEqual (Term.var (.inr p.2))).not :=
      List.mem_map.mpr ⟨(a, b), List.mem_filter.mpr
        ⟨List.mem_product.mpr ⟨List.mem_finRange a, List.mem_finRange b⟩,
          decide_eq_true hab⟩, rfl⟩
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hne := h _ (hmem hlt)
      simp only [BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
        Term.realize_var, Sum.elim_inr] at hne
      exact False.elim (hne hij)
    · rfl
    · have hne := h _ (hmem hgt)
      simp only [BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
        Term.realize_var, Sum.elim_inr] at hne
      exact False.elim (hne hij.symm)
  · obtain ⟨⟨i, j⟩, hp, rfl⟩ := List.mem_map.mp hφ
    have hij : i < j := of_decide_eq_true (List.mem_filter.mp hp).2
    simp only [BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
      Term.realize_var, Sum.elim_inr]
    exact fun heq ↦ hij.ne (hu heq)

/-- A tuple `u : Fin k → M` realizes `pairwiseDistinctω L k` iff `u` is injective. -/
@[simp, grind =]
theorem realize_pairwiseDistinctω_iff {M : Type w} [L.Structure M] {k : ℕ}
    {v : Empty → M} {u : Fin k → M} :
    (pairwiseDistinctω L k).Realize v u ↔ Function.Injective u := by
  rw [pairwiseDistinctω_def, BoundedFormula.realize_toInf, realize_pairwiseDistinctQF_iff]

/-- A relational configuration `c` belongs to `evalModelsOf (pairwiseDistinctω L k) u` iff `u` is
injective. -/
@[simp]
theorem mem_evalModelsOf_pairwiseDistinctω_iff [L.IsRelational] {V : Type w} {k : ℕ}
    {u : Fin k → V} {c : RelationalConfiguration L V} :
    c ∈ evalModelsOf (pairwiseDistinctω L k) u ↔ Function.Injective u := by
  rw [mem_evalModelsOf_iff]
  let _ : L.Structure V := c.toStructure
  exact realize_pairwiseDistinctω_iff

end PairwiseDistinct

/-! ### 3. Level-by-Level Definability of Vaught Transforms -/

section VaughtDefinabilityHelpers

variable {L : Language.{u, v}}

/-- $\Sigma_1^{\mathrm{inf}}$ formula defining
`vaughtDelta u (evalModelsOf θ.toOmega Fin.val)` for all injective `u : Fin k → ℕ`. -/
private def vaughtDeltaBasicFormula {m : ℕ} (θ : L.BoundedFormula Empty m) (k : ℕ) :
    L.BoundedFormulaω Empty k :=
  if hkm : m ≤ k then
    θ.toOmega.mapBound (Fin.castLE hkm)
  else
    ((pairwiseDistinctω L (k + (m - k)) ⊓
      θ.toOmega.mapBound (Fin.cast (by omega : m = k + (m - k)))).exsLast)

private theorem isLevySigma_one_vaughtDeltaBasicFormula {m : ℕ} {θ : L.BoundedFormula Empty m}
    (hθ : θ.IsQF) (k : ℕ) : (vaughtDeltaBasicFormula θ k).IsLevySigma 1 := by
  dsimp only [vaughtDeltaBasicFormula]
  split_ifs with hkm
  · exact (BoundedFormulaInf.IsLevySigma.of_isQF le_rfl hθ).mapBound _
  · exact ((isLevySigma_pairwiseDistinctω le_rfl _).inf
      ((BoundedFormulaInf.IsLevySigma.of_isQF le_rfl hθ).mapBound _)).exsLast

end VaughtDefinabilityHelpers

section VaughtDefinability

variable {L : Language.{u, v}} [L.IsRelational]

private theorem exists_signedAtomQF {m : ℕ} (a : Atom L (Fin m)) (b : Bool) :
    ∃ θ : L.BoundedFormula Empty m, θ.IsQF ∧
      ∀ c : RelationalConfiguration L ℕ,
        c ∈ evalModelsOf θ.toOmega Fin.val ↔ c.eval (a.map Fin.val) = b := by
  induction a using Atom.induction_atom with
  | h R x =>
    let θ₀ : L.BoundedFormula Empty m := R.boundedFormula fun i ↦ Term.var (.inr (x i))
    cases b
    · refine ⟨θ₀.not, (BoundedFormula.IsAtomic.rel _ _).isQF.not, fun c ↦ ?_⟩
      let _ : L.Structure ℕ := c.toStructure
      rw [Atom.map_atom, mem_evalModelsOf_iff]
      change θ₀.not.toOmega.Realize Empty.elim Fin.val ↔
        c.eval (atom R (Fin.val ∘ x)) = false
      simp [θ₀, Function.comp_def]
    · refine ⟨θ₀, (BoundedFormula.IsAtomic.rel _ _).isQF, fun c ↦ ?_⟩
      let _ : L.Structure ℕ := c.toStructure
      rw [Atom.map_atom, mem_evalModelsOf_iff]
      change θ₀.toOmega.Realize Empty.elim Fin.val ↔ c.eval (atom R (Fin.val ∘ x)) = true
      simp [θ₀, Function.comp_def]

/-- **Open Cylinder Decomposition**: in a relational language with countably many relation symbols
of each arity, every open subset `B` of `RelationalConfiguration L ℕ` is a countable union of
clopen evaluation sets `evalModelsOf (θ n).toOmega Fin.val` of finitary quantifier-free formulas
`θ n`. -/
theorem exists_eq_iUnion_evalModelsOf_of_isOpen [∀ n, Countable (L.Relations n)]
    {B : Set (RelationalConfiguration L ℕ)} (hB : IsOpen B) :
    ∃ (m : ℕ → ℕ) (θ : ∀ n, L.BoundedFormula Empty (m n)),
      (∀ n, (θ n).IsQF) ∧ B = ⋃ n : ℕ, evalModelsOf (θ n).toOmega Fin.val := by
  classical
  have hbasis : IsTopologicalBasis {S : Set (RelationalConfiguration L ℕ) |
      ∃ (m : ℕ) (θ : L.BoundedFormula Empty m),
        θ.IsQF ∧ S = evalModelsOf θ.toOmega Fin.val} := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨m, θ, hθ, rfl⟩
      exact (isClopen_evalModelsOf_of_isQF hθ Fin.val).isOpen
    · intro c U hcU hU
      obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hU c hcU
      obtain ⟨m, hm⟩ := Atom.exists_forall_map_val I
      choose b hb using fun a (ha : a ∈ I) ↦ hm a ha
      choose ψ hψqf hψeval using fun a (ha : a ∈ I) ↦ exists_signedAtomQF (b a ha) (c.eval a)
      let l : List (L.BoundedFormula Empty m) :=
        I.attach.toList.map fun a ↦ ψ a.val a.property
      let θ : L.BoundedFormula Empty m := l.foldr (· ⊓ ·) ⊤
      have hθ : θ.IsQF := isQF_foldr_inf l fun φ hφ ↦ by
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hφ
        exact hψqf a.val a.property
      have hmem : ∀ d : RelationalConfiguration L ℕ,
          d ∈ evalModelsOf θ.toOmega Fin.val ↔ ∀ a ∈ I, d.eval a = c.eval a := by
        intro d
        let _ : L.Structure ℕ := d.toStructure
        change θ.toOmega.Realize Empty.elim Fin.val ↔ ∀ a ∈ I, d.eval a = c.eval a
        rw [BoundedFormula.realize_toInf, BoundedFormula.realize_foldr_inf]
        simp only [l, List.mem_map, Finset.mem_toList, Finset.mem_attach, true_and,
          Subtype.exists, forall_exists_index]
        refine ⟨fun hd a ha ↦ ?_, fun hd φ a ha hφ ↦ ?_⟩
        · have h1 := hd _ a ha rfl
          have h2 : d ∈ evalModelsOf (ψ a ha).toOmega Fin.val :=
            mem_evalModelsOf_iff.mpr ((BoundedFormula.realize_toInf _ _ _).mpr h1)
          rwa [hψeval a ha, hb a ha] at h2
        · subst hφ
          have h2 : d ∈ evalModelsOf (ψ a ha).toOmega Fin.val := by
            rw [hψeval a ha, hb a ha, hd a ha]
          exact (BoundedFormula.realize_toInf _ _ _).mp (mem_evalModelsOf_iff.mp h2)
      refine ⟨evalModelsOf θ.toOmega Fin.val, ⟨m, θ, hθ, rfl⟩,
        (hmem c).mpr fun _ _ ↦ rfl, ?_⟩
      intro d hd
      refine hsub fun a ha ↦ ?_
      have hda : d a = c a :=
        (eval_def d a).symm.trans (((hmem d).mp hd a (Finset.mem_coe.mp ha)).trans (eval_def c a))
      rw [hda]
      exact (hu a (Finset.mem_coe.mp ha)).2
  obtain ⟨S, hSsub, hScnt, hBS⟩ := hbasis.exists_countable_biUnion_of_isOpen hB
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · refine ⟨fun _ ↦ 0, fun _ ↦ ⊥, fun _ ↦ BoundedFormula.isQF_bot, ?_⟩
    rw [hBS]
    ext c
    let _ : L.Structure ℕ := c.toStructure
    simp
  · have hne : Nonempty S := hSne.to_subtype
    have hcnt : Countable S := hScnt.to_subtype
    obtain ⟨e, he⟩ := exists_surjective_nat S
    choose m θ hθ heq using fun s : S ↦ hSsub s.property
    refine ⟨fun n ↦ m (e n), fun n ↦ θ (e n), fun n ↦ hθ (e n), ?_⟩
    rw [hBS]
    ext c
    simp only [mem_iUnion, exists_prop]
    refine ⟨fun ⟨s, hsS, hcs⟩ ↦ ?_,
      fun ⟨n, hcn⟩ ↦ ⟨(e n).val, (e n).property, heq (e n) ▸ hcn⟩⟩
    obtain ⟨n, hn⟩ := he ⟨s, hsS⟩
    exact ⟨n, by rwa [hn, ← heq ⟨s, hsS⟩]⟩

private theorem vaughtDelta_evalModelsOf_eq {m : ℕ} {θ : L.BoundedFormula Empty m}
    (hθ : θ.IsQF) {k : ℕ} {u : Fin k → ℕ} (hu : Function.Injective u) :
    vaughtDelta u (evalModelsOf θ.toOmega Fin.val) =
      evalModelsOf (vaughtDeltaBasicFormula θ k) u := by
  ext c
  rw [mem_vaughtDelta_of_isOpen_iff (isClopen_evalModelsOf_of_isQF hθ Fin.val).isOpen]
  simp_rw [inv_smul_mem_evalModelsOf_iff]
  dsimp only [vaughtDeltaBasicFormula]
  let _ : L.Structure ℕ := c.toStructure
  split_ifs with hkm
  · rw [mem_evalModelsOf_iff]
    change (∃ g ∈ Equiv.Perm.cylinder u, c ∈ evalModelsOf θ.toOmega (g ∘ Fin.val)) ↔
      (θ.toOmega.mapBound (Fin.castLE hkm)).Realize Empty.elim u
    rw [BoundedFormulaInf.realize_mapBound]
    refine ⟨fun ⟨g, hgu, hgc⟩ ↦ ?_, fun hcu ↦ ?_⟩
    · have hgu' : g ∘ (Fin.val : Fin m → ℕ) = u ∘ Fin.castLE hkm := by
        ext i; simp only [Function.comp_apply]
        exact Equiv.Perm.mem_cylinder_iff.mp hgu (Fin.castLE hkm i)
      rw [mem_evalModelsOf_iff, hgu'] at hgc
      exact hgc
    · obtain ⟨g, hgu⟩ := (Equiv.Perm.cylinder_nonempty_iff u).mpr hu
      refine ⟨g, hgu, ?_⟩
      have hgu' : g ∘ (Fin.val : Fin m → ℕ) = u ∘ Fin.castLE hkm := by
        ext i; simp only [Function.comp_apply]
        exact Equiv.Perm.mem_cylinder_iff.mp hgu (Fin.castLE hkm i)
      rw [mem_evalModelsOf_iff, hgu']
      exact hcu
  · have hmk : m = k + (m - k) := by omega
    rw [mem_evalModelsOf_iff]
    change (∃ g ∈ Equiv.Perm.cylinder u, c ∈ evalModelsOf θ.toOmega (g ∘ Fin.val)) ↔
      ((pairwiseDistinctω L (k + (m - k)) ⊓
        θ.toOmega.mapBound (Fin.cast hmk)).exsLast).Realize Empty.elim u
    rw [BoundedFormulaInf.realize_exsLast]
    simp_rw [BoundedFormulaInf.realize_inf, realize_pairwiseDistinctω_iff,
      BoundedFormulaInf.realize_mapBound]
    refine ⟨fun ⟨g, hgu, hgc⟩ ↦ ?_, fun ⟨w, huw, hcw⟩ ↦ ?_⟩
    · let w : Fin (m - k) → ℕ := fun j ↦ g (k + j.val)
      have heq : ∀ z : Fin (k + (m - k)), Fin.append u w z = g z.val := fun z ↦
        Fin.addCases
          (fun i ↦ by
            rw [Fin.append_left, Fin.val_castAdd, Equiv.Perm.mem_cylinder_iff.mp hgu i])
          (fun j ↦ by rw [Fin.append_right, Fin.val_natAdd]) z
      have hinj : Function.Injective (Fin.append u w) := fun z₁ z₂ hz ↦
        Fin.val_injective (g.injective (by rw [← heq z₁, ← heq z₂, hz]))
      have hcomp : Fin.append u w ∘ Fin.cast hmk = g ∘ (Fin.val : Fin m → ℕ) := by
        ext i; simp only [Function.comp_apply]; rw [heq (Fin.cast hmk i), Fin.val_cast]
      rw [mem_evalModelsOf_iff, ← hcomp] at hgc
      exact ⟨w, hinj, hgc⟩
    · obtain ⟨g, hguw⟩ := (Equiv.Perm.cylinder_nonempty_iff (Fin.append u w)).mpr huw
      refine ⟨g, Equiv.Perm.cylinder_append_subset u w hguw, ?_⟩
      have hcomp : g ∘ (Fin.val : Fin m → ℕ) = Fin.append u w ∘ Fin.cast hmk := by
        ext i; simp only [Function.comp_apply]
        simpa only [Fin.val_cast] using Equiv.Perm.mem_cylinder_iff.mp hguw (Fin.cast hmk i)
      rw [mem_evalModelsOf_iff, hcomp]
      exact hcw

/-- **López–Escobar Part (ii), $\boldsymbol{\Sigma}^0_\alpha$ Vaught Transform Definability**:
in a relational language with countably many relation symbols of each arity, for every countable
ordinal $1 \le \alpha < \omega_1$, every $B \in \boldsymbol{\Sigma}^0_\alpha$, and every $k \in
\mathbb{N}$, there exists a $k$-ary $\Sigma_\alpha^{\mathrm{inf}}$ formula $\varphi$ defining
`vaughtDelta u B` simultaneously on all injective tuples `u : Fin k → ℕ`. -/
theorem exists_isLevySigma_vaughtDelta_eq [∀ n, Countable (L.Relations n)] {α : Ordinal.{0}}
    (h1α : 1 ≤ α) (hαω : α < ω₁) {B : Set (RelationalConfiguration L ℕ)}
    (hB : IsBorelSigma α B) (k : ℕ) :
    ∃ φ : L.BoundedFormulaω Empty k, φ.IsLevySigma α ∧
      ∀ {u : Fin k → ℕ}, Function.Injective u → vaughtDelta u B = evalModelsOf φ u := by
  induction α using WellFoundedLT.induction generalizing B k with
  | ind α ih =>
    rcases h1α.eq_or_lt with rfl | h1lt
    · rw [isBorelSigma_one_iff] at hB
      obtain ⟨m, θ, hθ, rfl⟩ := exists_eq_iUnion_evalModelsOf_of_isOpen hB
      refine ⟨.iSup fun n ↦ vaughtDeltaBasicFormula (θ n) k,
        .iSup le_rfl fun n ↦ isLevySigma_one_vaughtDeltaBasicFormula (hθ n) k, fun hu ↦ ?_⟩
      rw [vaughtDelta_iUnion, evalModelsOf_iSup]
      exact iUnion_congr fun n ↦ vaughtDelta_evalModelsOf_eq (hθ n) hu
    · obtain ⟨β, C, hC, rfl⟩ := hB.exists_eq_iUnion_isBorelPi_lt h1lt
      have hstar : ∀ (n m : ℕ), ∃ ψ : L.BoundedFormulaω Empty (k + m),
          ψ.IsLevyPi (β n) ∧ ∀ {z : Fin (k + m) → ℕ}, Function.Injective z →
            vaughtStar z (C n) = evalModelsOf ψ z := by
        intro n m
        obtain ⟨h1β, hβα, hCπ⟩ := hC n
        obtain ⟨χ, hχ, hχeq⟩ :=
          ih (β n) hβα h1β (hβα.trans hαω) (isBorelPi_iff.mp hCπ) (k + m)
        refine ⟨χ.not, .negSigma hχ, fun hz ↦ ?_⟩
        rw [← compl_inj_iff, ← vaughtDelta_compl, hχeq hz, evalModelsOf_not, compl_compl]
      choose ψ hψπ hψeq using hstar
      let e := Nat.pairEquiv
      let branchFrom : ℕ × ℕ → L.BoundedFormulaω Empty k := fun q ↦
        (pairwiseDistinctω L (k + q.2) ⊓ ψ q.1 q.2).exsLast
      let branch : ℕ → L.BoundedFormulaω Empty k := fun p ↦ branchFrom (e.symm p)
      have hbranch : ∀ p, (branch p).IsLevySigma α := fun p ↦ by
        dsimp only [branch, branchFrom]
        exact ((isLevySigma_pairwiseDistinctω h1α (k + (e.symm p).2)).inf
          (.of_isLevyPi_lt (hC (e.symm p).1).1 (hC (e.symm p).1).2.1
            (hψπ (e.symm p).1 (e.symm p).2))).exsLast
      refine ⟨.iSup branch, .iSup h1α hbranch, fun {u} hu ↦ ?_⟩
      rw [vaughtDelta_iUnion, evalModelsOf_iSup]
      ext c
      let _ : L.Structure ℕ := c.toStructure
      have hbranch_mem (q : ℕ × ℕ) :
          c ∈ evalModelsOf (branchFrom q) u ↔
            ∃ w : Fin q.2 → ℕ,
              Function.Injective (Fin.append u w) ∧
                c ∈ evalModelsOf (ψ q.1 q.2) (Fin.append u w) := by
        rw [mem_evalModelsOf_iff]
        change ((pairwiseDistinctω L (k + q.2) ⊓ ψ q.1 q.2).exsLast).Realize Empty.elim u ↔ _
        rw [BoundedFormulaInf.realize_exsLast]
        refine exists_congr fun w ↦ ?_
        rw [BoundedFormulaInf.realize_inf, realize_pairwiseDistinctω_iff, mem_evalModelsOf_iff]
      simp only [mem_iUnion, branch, hbranch_mem]
      refine ⟨fun ⟨n, hcn⟩ ↦ ?_, fun ⟨p, w, huw, hcw⟩ ↦ ?_⟩
      · obtain ⟨m, w, huw, hcw⟩ :=
          (mem_vaughtDelta_iff_exists_vaughtStar hu (hC n).2.2.measurableSet).mp hcn
        rw [hψeq n m huw] at hcw
        refine ⟨e (n, m), ?_⟩
        rw [Equiv.symm_apply_apply]
        exact ⟨w, huw, hcw⟩
      · rw [← hψeq (e.symm p).1 (e.symm p).2 huw] at hcw
        exact ⟨(e.symm p).1,
          (mem_vaughtDelta_iff_exists_vaughtStar hu (hC (e.symm p).1).2.2.measurableSet).mpr
            ⟨(e.symm p).2, w, huw, hcw⟩⟩

/-- **López–Escobar Part (ii), $\boldsymbol{\Pi}^0_\alpha$ Vaught Transform Definability**:
in a relational language with countably many relation symbols of each arity, for every countable
ordinal $1 \le \alpha < \omega_1$, every $C \in \boldsymbol{\Pi}^0_\alpha$, and every $k \in
\mathbb{N}$, there exists a $k$-ary $\Pi_\alpha^{\mathrm{inf}}$ formula $\psi$ defining
`vaughtStar u C` simultaneously on all injective tuples `u : Fin k → ℕ`. -/
theorem exists_isLevyPi_vaughtStar_eq [∀ n, Countable (L.Relations n)] {α : Ordinal.{0}}
    (h1α : 1 ≤ α) (hαω : α < ω₁) {C : Set (RelationalConfiguration L ℕ)}
    (hC : IsBorelPi α C) (k : ℕ) :
    ∃ ψ : L.BoundedFormulaω Empty k, ψ.IsLevyPi α ∧
      ∀ {u : Fin k → ℕ}, Function.Injective u → vaughtStar u C = evalModelsOf ψ u := by
  obtain ⟨φ, hφ, hφeq⟩ :=
    exists_isLevySigma_vaughtDelta_eq h1α hαω (isBorelPi_iff.mp hC) k
  refine ⟨φ.not, .negSigma hφ, fun hu ↦ ?_⟩
  rw [← compl_inj_iff, ← vaughtDelta_compl, hφeq hu, evalModelsOf_not, compl_compl]

end VaughtDefinability

/-! ### 4. Level-by-Level and Full Borel López–Escobar Equivalences -/

section LopezEscobar

variable {L : Language.{u, v}} [L.IsRelational] [∀ n, Countable (L.Relations n)]

/-- **López–Escobar Level-by-Level $\boldsymbol{\Sigma}^0_\alpha$ Equivalence**: for every
countable ordinal $1 \le \alpha < \omega_1$, a subset $B \subseteq \mathrm{Mod}(\mathcal{L})$ on
`ℕ` is isomorphism-invariant and belongs to $\boldsymbol{\Sigma}^0_\alpha$ if and only if
$B = \mathrm{Mod}(\sigma)$ for some sentence $\sigma \in \Sigma_\alpha^{\mathrm{inf}}$. -/
theorem isomorphismInvariant_and_isBorelSigma_iff_exists_isLevySigma_modelsOf {α : Ordinal.{0}}
    (h1α : 1 ≤ α) (hαω : α < ω₁) {B : Set (RelationalConfiguration L ℕ)} :
    (IsomorphismInvariant B ∧ IsBorelSigma α B) ↔
      ∃ σ : L.Sentenceω, σ.IsLevySigma α ∧ B = modelsOf σ := by
  refine ⟨fun ⟨hinv, hB⟩ ↦ ?_, fun ⟨σ, hσ, hB⟩ ↦ ?_⟩
  · obtain ⟨σ, hσ, hσeq⟩ := exists_isLevySigma_vaughtDelta_eq h1α hαω hB 0
    have hinj : Function.Injective (Fin.elim0 : Fin 0 → ℕ) := fun i ↦ i.elim0
    refine ⟨σ, hσ, ?_⟩
    rw [← vaughtDelta_elim0_eq_self hinv, hσeq hinj, evalModelsOf_elim0_eq_modelsOf]
  · rw [hB]
    exact ⟨PaperLib.RelationalConfiguration.isomorphismInvariant_modelsOf σ,
      isBorelSigma_modelsOf_of_isLevySigma hσ⟩

/-- Logic-action (`Equiv.Perm ℕ`-invariant block) formulation of
`isomorphismInvariant_and_isBorelSigma_iff_exists_isLevySigma_modelsOf`. -/
theorem isInvariantBlock_and_isBorelSigma_iff_exists_isLevySigma_modelsOf {α : Ordinal.{0}}
    (h1α : 1 ≤ α) (hαω : α < ω₁) {B : Set (RelationalConfiguration L ℕ)} :
    (MulAction.IsInvariantBlock (Equiv.Perm ℕ) B ∧ IsBorelSigma α B) ↔
      ∃ σ : L.Sentenceω, σ.IsLevySigma α ∧ B = modelsOf σ := by
  rw [← isomorphismInvariant_iff_isInvariantBlock,
    isomorphismInvariant_and_isBorelSigma_iff_exists_isLevySigma_modelsOf h1α hαω]

/-- **López–Escobar Level-by-Level $\boldsymbol{\Pi}^0_\alpha$ Equivalence**: for every countable
ordinal $1 \le \alpha < \omega_1$, a subset $C \subseteq \mathrm{Mod}(\mathcal{L})$ on `ℕ` is
isomorphism-invariant and belongs to $\boldsymbol{\Pi}^0_\alpha$ if and only if $C =
\mathrm{Mod}(\sigma)$ for some sentence $\sigma \in \Pi_\alpha^{\mathrm{inf}}$. -/
theorem isomorphismInvariant_and_isBorelPi_iff_exists_isLevyPi_modelsOf {α : Ordinal.{0}}
    (h1α : 1 ≤ α) (hαω : α < ω₁) {C : Set (RelationalConfiguration L ℕ)} :
    (IsomorphismInvariant C ∧ IsBorelPi α C) ↔
      ∃ σ : L.Sentenceω, σ.IsLevyPi α ∧ C = modelsOf σ := by
  refine ⟨fun ⟨hinv, hC⟩ ↦ ?_, fun ⟨σ, hσ, hC⟩ ↦ ?_⟩
  · obtain ⟨σ, hσ, hσeq⟩ := exists_isLevyPi_vaughtStar_eq h1α hαω hC 0
    have hinj : Function.Injective (Fin.elim0 : Fin 0 → ℕ) := fun i ↦ i.elim0
    refine ⟨σ, hσ, ?_⟩
    rw [← vaughtStar_elim0_eq_self hinv, hσeq hinj, evalModelsOf_elim0_eq_modelsOf]
  · rw [hC]
    exact ⟨PaperLib.RelationalConfiguration.isomorphismInvariant_modelsOf σ,
      isBorelPi_modelsOf_of_isLevyPi hσ⟩

/-- Logic-action (`Equiv.Perm ℕ`-invariant block) formulation of
`isomorphismInvariant_and_isBorelPi_iff_exists_isLevyPi_modelsOf`. -/
theorem isInvariantBlock_and_isBorelPi_iff_exists_isLevyPi_modelsOf {α : Ordinal.{0}}
    (h1α : 1 ≤ α) (hαω : α < ω₁) {C : Set (RelationalConfiguration L ℕ)} :
    (MulAction.IsInvariantBlock (Equiv.Perm ℕ) C ∧ IsBorelPi α C) ↔
      ∃ σ : L.Sentenceω, σ.IsLevyPi α ∧ C = modelsOf σ := by
  rw [← isomorphismInvariant_iff_isInvariantBlock,
    isomorphismInvariant_and_isBorelPi_iff_exists_isLevyPi_modelsOf h1α hαω]

/-- **López–Escobar's Invariant Borel Definability Theorem**: in a relational language with
countably many relation symbols of each arity, a subset $B$ of `RelationalConfiguration L ℕ` is
isomorphism-invariant and Borel measurable if and only if $B = \mathrm{Mod}(\sigma)$ for some
sentence $\sigma \in \mathcal{L}_{\omega_1\omega}$. -/
theorem isomorphismInvariant_and_measurableSet_iff_exists_modelsOf
    {B : Set (RelationalConfiguration L ℕ)} :
    (IsomorphismInvariant B ∧ MeasurableSet B) ↔ ∃ σ : L.Sentenceω, B = modelsOf σ := by
  refine ⟨fun ⟨hinv, hB⟩ ↦ ?_, fun ⟨σ, hB⟩ ↦ ?_⟩
  · obtain ⟨α, h1α, hαω, hBα⟩ := measurableSet_iff_exists_lt_omega_one_isBorelSigma.mp hB
    have hex :=
      (isomorphismInvariant_and_isBorelSigma_iff_exists_isLevySigma_modelsOf h1α hαω).mp
        ⟨hinv, hBα⟩
    exact ⟨hex.choose, hex.choose_spec.2⟩
  · rw [hB]
    exact ⟨PaperLib.RelationalConfiguration.isomorphismInvariant_modelsOf σ,
      measurableSet_modelsOf σ⟩

/-- Logic-action (`Equiv.Perm ℕ`-invariant block) formulation of
`isomorphismInvariant_and_measurableSet_iff_exists_modelsOf`. -/
theorem isInvariantBlock_and_measurableSet_iff_exists_modelsOf
    {B : Set (RelationalConfiguration L ℕ)} :
    (MulAction.IsInvariantBlock (Equiv.Perm ℕ) B ∧ MeasurableSet B) ↔
      ∃ σ : L.Sentenceω, B = modelsOf σ := by
  rw [← isomorphismInvariant_iff_isInvariantBlock,
    isomorphismInvariant_and_measurableSet_iff_exists_modelsOf]

end LopezEscobar

/-! ### 5. Concrete `[Nontrivial]` Separation Witnesses over `natPredicateLanguage` -/

section SeparationWitnesses

/-- Nonempty proper isomorphism-invariant open ($\boldsymbol{\Sigma}^0_1$) class over
`natPredicateLanguage`: configurations in which `pred 0` holds at some vertex `x : ℕ`. -/
def natPredSomeTrueSet : Set (RelationalConfiguration natPredicateLanguage ℕ) :=
  {c | ∃ x : ℕ,
    c.eval (atom (NatPredicateRel.pred 0 : natPredicateLanguage.Relations 1) ![x]) = true}

/-- Definitional unfolding of `natPredSomeTrueSet`. -/
theorem natPredSomeTrueSet_def :
    natPredSomeTrueSet =
      {c | ∃ x : ℕ,
        c.eval (atom (NatPredicateRel.pred 0 : natPredicateLanguage.Relations 1) ![x]) = true} :=
  rfl

/-- Membership characterization for `natPredSomeTrueSet`. -/
@[simp, grind =]
theorem mem_natPredSomeTrueSet_iff {c : RelationalConfiguration natPredicateLanguage ℕ} :
    c ∈ natPredSomeTrueSet ↔
      ∃ x : ℕ,
        c.eval (atom (NatPredicateRel.pred 0 : natPredicateLanguage.Relations 1) ![x]) = true :=
  Iff.rfl

/-- Closed ($\boldsymbol{\Pi}^0_1$) isomorphism-invariant complement of `natPredSomeTrueSet`:
configurations in which `pred 0` is false at every vertex `x : ℕ`. -/
def natPredAllFalseSet : Set (RelationalConfiguration natPredicateLanguage ℕ) :=
  {c | ∀ x : ℕ,
    c.eval (atom (NatPredicateRel.pred 0 : natPredicateLanguage.Relations 1) ![x]) = false}

/-- Definitional unfolding of `natPredAllFalseSet`. -/
theorem natPredAllFalseSet_def :
    natPredAllFalseSet =
      {c | ∀ x : ℕ,
        c.eval (atom (NatPredicateRel.pred 0 : natPredicateLanguage.Relations 1) ![x]) = false} :=
  rfl

/-- Membership characterization for `natPredAllFalseSet`. -/
@[simp, grind =]
theorem mem_natPredAllFalseSet_iff {c : RelationalConfiguration natPredicateLanguage ℕ} :
    c ∈ natPredAllFalseSet ↔
      ∀ x : ℕ,
        c.eval (atom (NatPredicateRel.pred 0 : natPredicateLanguage.Relations 1) ![x]) = false :=
  Iff.rfl

/-- Clopen non-invariant coordinate cylinder over `natPredicateLanguage`: configurations in which
`pred 0` holds at vertex `0`. -/
def natPredZeroTrueSet : Set (RelationalConfiguration natPredicateLanguage ℕ) :=
  {c | c.eval (atom (NatPredicateRel.pred 0 : natPredicateLanguage.Relations 1) ![0]) = true}

/-- Definitional unfolding of `natPredZeroTrueSet`. -/
theorem natPredZeroTrueSet_def :
    natPredZeroTrueSet =
      {c |
        c.eval (atom (NatPredicateRel.pred 0 : natPredicateLanguage.Relations 1) ![0]) = true} :=
  rfl

/-- Membership characterization for `natPredZeroTrueSet`. -/
@[simp, grind =]
theorem mem_natPredZeroTrueSet_iff {c : RelationalConfiguration natPredicateLanguage ℕ} :
    c ∈ natPredZeroTrueSet ↔
      c.eval (atom (NatPredicateRel.pred 0 : natPredicateLanguage.Relations 1) ![0]) = true :=
  Iff.rfl

/-- `RelationalConfiguration natPredicateLanguage ℕ` is a nontrivial Polish space. -/
instance instNontrivialRelationalConfigurationNatPredicate :
    Nontrivial (RelationalConfiguration natPredicateLanguage ℕ) := by
  refine ⟨mk fun _ ↦ false, mk fun _ ↦ true, fun h ↦ ?_⟩
  have hev := congrArg
    (fun c ↦ c.eval (atom (NatPredicateRel.pred 0 : natPredicateLanguage.Relations 1) ![0])) h
  simp at hev

/-- The complement of `natPredSomeTrueSet` is `natPredAllFalseSet`. -/
@[simp]
theorem compl_natPredSomeTrueSet : natPredSomeTrueSetᶜ = natPredAllFalseSet := by
  ext c; simp

@[instance_reducible]
private def singleTrueStructure (m : ℕ) : natPredicateLanguage.Structure ℕ where
  RelMap | .pred _ => fun x ↦ x 0 = m

private noncomputable def singleTrueConfig (m : ℕ) :
    RelationalConfiguration natPredicateLanguage ℕ :=
  @ofStructure natPredicateLanguage ℕ (singleTrueStructure m)

private theorem eval_singleTrueConfig_pred (m : ℕ) (i : ℕ) (x : Fin 1 → ℕ) :
    (singleTrueConfig m).eval
        (atom (NatPredicateRel.pred i : natPredicateLanguage.Relations 1) x) =
      decide (x 0 = m) :=
  (@eval_ofStructure natPredicateLanguage ℕ (singleTrueStructure m) 1
    (NatPredicateRel.pred i) x).trans (by simp; rfl)

/-- `natPredSomeTrueSet` is isomorphism-invariant and belongs to $\boldsymbol{\Sigma}^0_1$, hence
is defined by a $\Sigma_1^{\mathrm{inf}}$ sentence via López–Escobar. -/
theorem isomorphismInvariant_and_isBorelSigma_one_natPredSomeTrueSet :
    IsomorphismInvariant natPredSomeTrueSet ∧ IsBorelSigma 1 natPredSomeTrueSet := by
  refine ⟨isomorphismInvariant_iff_isInvariantBlock.mpr fun g c hc ↦ ?_,
    isBorelSigma_one_iff.mpr ?_⟩
  · obtain ⟨d, ⟨x, hx⟩, rfl⟩ := hc
    rw [mem_natPredSomeTrueSet_iff]
    refine ⟨g x, ?_⟩
    rw [eval_perm_smul,
      Atom.map_atom (L := natPredicateLanguage) g.symm
        (NatPredicateRel.pred 0 : natPredicateLanguage.Relations 1) (![g x])]
    have hcomp : ⇑g.symm ∘ ![g x] = ![x] := by ext i; fin_cases i; simp
    rwa [hcomp]
  · have heq : natPredSomeTrueSet =
        ⋃ x : ℕ, {c : RelationalConfiguration natPredicateLanguage ℕ |
          c.eval (atom (NatPredicateRel.pred 0 : natPredicateLanguage.Relations 1) ![x]) =
            true} := by
      ext c; simp
    rw [heq]
    exact isOpen_iUnion fun x ↦ (isClopen_setOf_eval _ true).isOpen

/-- `natPredSomeTrueSet` is both nonempty and a proper subset of
`RelationalConfiguration natPredicateLanguage ℕ`. -/
theorem nonempty_and_ne_univ_natPredSomeTrueSet :
    natPredSomeTrueSet.Nonempty ∧ natPredSomeTrueSet ≠ Set.univ := by
  refine ⟨⟨mk fun _ ↦ true, 0, by simp⟩, fun h ↦ ?_⟩
  have hmem : (mk fun _ ↦ false) ∈ natPredSomeTrueSet := h ▸ mem_univ _
  obtain ⟨x, hx⟩ := hmem
  simp at hx

/-- `natPredAllFalseSet` is isomorphism-invariant and closed ($\boldsymbol{\Pi}^0_1$), hence is
defined by a $\Pi_1^{\mathrm{inf}}$ sentence via López–Escobar. -/
theorem isomorphismInvariant_and_isBorelPi_one_natPredAllFalseSet :
    IsomorphismInvariant natPredAllFalseSet ∧ IsBorelPi 1 natPredAllFalseSet := by
  rw [← compl_natPredSomeTrueSet]
  exact ⟨isomorphismInvariant_and_isBorelSigma_one_natPredSomeTrueSet.1.compl,
    isBorelPi_compl_iff.mpr isomorphismInvariant_and_isBorelSigma_one_natPredSomeTrueSet.2⟩

/-- `natPredAllFalseSet` is not open ($\notin \boldsymbol{\Sigma}^0_1$). -/
theorem not_isBorelSigma_one_natPredAllFalseSet : ¬ IsBorelSigma 1 natPredAllFalseSet := by
  rw [isBorelSigma_one_iff]
  intro hopen
  obtain ⟨I, u, hu, hsub⟩ :=
    isOpen_pi_iff.mp hopen (mk fun _ ↦ false) (mem_natPredAllFalseSet_iff.mpr fun _ ↦ by simp)
  obtain ⟨m, hm⟩ := Atom.exists_forall_map_val I
  let d := singleTrueConfig m
  have hdI : d ∈ Set.pi (↑I) u := fun a ha ↦ by
    obtain ⟨b, hb⟩ := hm a (Finset.mem_coe.mp ha)
    have hdfalse : d.eval a = false := by
      rw [← hb]
      induction b using Atom.induction_atom with
      | h R x =>
        rw [Atom.map_atom]
        rcases R with ⟨i⟩
        rw [eval_singleTrueConfig_pred, decide_eq_false_iff_not]
        exact (x 0).isLt.ne
    have hda : d a = (mk fun _ ↦ false) a :=
      (eval_def d a).symm.trans
        (hdfalse.trans ((eval_mk (fun _ ↦ false) a).symm.trans (eval_def (mk fun _ ↦ false) a)))
    rw [hda]
    exact (hu a (Finset.mem_coe.mp ha)).2
  have hdm : d.eval (atom (NatPredicateRel.pred 0 : natPredicateLanguage.Relations 1) ![m]) =
      false :=
    mem_natPredAllFalseSet_iff.mp (hsub hdI) m
  rw [eval_singleTrueConfig_pred] at hdm
  simp at hdm

/-- **Strict Level-$1$ Hierarchy Separation Witness**: `natPredAllFalseSet` is definable by a
$\Pi_1^{\mathrm{inf}}$ sentence (and hence a $\Sigma_2^{\mathrm{inf}}$ sentence), yet admits no
defining $\Sigma_1^{\mathrm{inf}}$ sentence. -/
theorem not_exists_isLevySigma_one_modelsOf_eq_natPredAllFalseSet :
    ¬ ∃ σ : natPredicateLanguage.Sentenceω,
        σ.IsLevySigma 1 ∧ natPredAllFalseSet = modelsOf σ := by
  rintro ⟨σ, hσ, heq⟩
  exact not_isBorelSigma_one_natPredAllFalseSet
    (heq ▸ isBorelSigma_modelsOf_of_isLevySigma hσ)

/-- `natPredZeroTrueSet` is clopen (hence Borel measurable), yet not isomorphism-invariant. -/
theorem isClopen_and_not_isomorphismInvariant_natPredZeroTrueSet :
    IsClopen natPredZeroTrueSet ∧ ¬ IsomorphismInvariant natPredZeroTrueSet := by
  refine ⟨isClopen_setOf_eval _ true, fun hinv ↦ ?_⟩
  let c := singleTrueConfig 0
  have hc : c ∈ natPredZeroTrueSet := by
    rw [mem_natPredZeroTrueSet_iff, eval_singleTrueConfig_pred]
    simp
  let g : Equiv.Perm ℕ := Equiv.swap 0 1
  have hgc : g • c ∈ natPredZeroTrueSet :=
    (hinv.mem_iff (isoSetoid_perm_smul g c)).mp hc
  rw [mem_natPredZeroTrueSet_iff, eval_perm_smul,
    Atom.map_atom (L := natPredicateLanguage) g.symm
      (NatPredicateRel.pred 0 : natPredicateLanguage.Relations 1) (![0])] at hgc
  have hcomp : ⇑g.symm ∘ ![0] = ![1] := by ext i; fin_cases i; simp [g]
  rw [hcomp, eval_singleTrueConfig_pred] at hgc
  simp at hgc

/-- **Invariance Necessity Witness**: the clopen Borel cylinder `natPredZeroTrueSet` admits no
defining sentence $\sigma \in \mathcal{L}_{\omega_1\omega}$. -/
theorem not_exists_modelsOf_eq_natPredZeroTrueSet :
    ¬ ∃ σ : natPredicateLanguage.Sentenceω, natPredZeroTrueSet = modelsOf σ := by
  rintro ⟨σ, heq⟩
  exact isClopen_and_not_isomorphismInvariant_natPredZeroTrueSet.2
    (heq ▸ PaperLib.RelationalConfiguration.isomorphismInvariant_modelsOf σ)

end SeparationWitnesses

end TauCeti.RelationalConfiguration
