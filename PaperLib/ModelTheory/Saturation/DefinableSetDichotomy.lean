module

public import PaperLib.ModelTheory.Saturation.KappaOneStep

import PaperLib.ModelTheory.Saturation.KappaSaturatedExtension
import Mathlib.Data.Set.Finite.Lattice

/-!
# Multi-Variable Type Realization and the Definable-Set Cardinality Dichotomy

This module establishes consequences of $\kappa$-saturation
(`FirstOrder.Language.IsLambdaSaturated`) for multi-variable partial types and definable sets:
- Coordinate-by-coordinate realization of finitely satisfiable partial $n$-types and
  `Finite`-variable partial types over fewer than $\kappa$ parameters when $\aleph_0 \le \kappa$.
- Definable obstacle avoidance for families of definable subsets not finitely covering a definable
  set $X$.
- The cardinality dichotomy for definable sets in $\kappa$-saturated structures: every definable
  subset of $M^n$, $M^\alpha$ (`Finite` index $\alpha$), or $M$ is either finite or has cardinality
  at least $\kappa$; in particular, no definable set in an $\aleph_1$-saturated structure has
  cardinality $\aleph_0$.
- Cardinality bounds ($\ge \kappa$) and strict enlargement (new points outside the image of the
  base) for infinite definable sets across elementary embeddings into $\kappa$-saturated
  structures.

## Main declarations

- `FirstOrder.Language.IsLambdaSaturated.exists_realize_fin_type`,
  `FirstOrder.Language.IsLambdaSaturated.exists_realize_finite_type`: realization of finitely
  satisfiable partial $n$-types and `Finite`-variable partial types over fewer than $\kappa$
  parameters in a $\kappa$-saturated structure ($\aleph_0 \le \kappa$).
- `FirstOrder.Language.IsLambdaSaturated.exists_mem_definable_notMem_iUnion`,
  `FirstOrder.Language.IsLambdaSaturated.exists_mem_univ_definable_notMem_iUnion`: definable
  obstacle avoidance for families of definable subsets not finitely covering $X$.
- `FirstOrder.Language.IsLambdaSaturated.finite_or_le_mk_of_definable_fin`,
  `FirstOrder.Language.IsLambdaSaturated.finite_or_le_mk_of_definable`,
  `FirstOrder.Language.IsLambdaSaturated.finite_or_le_mk_of_definable₁`: cardinality dichotomy for
  definable subsets of $M^n$, $M^\alpha$, and $M$.
- `FirstOrder.Language.IsLambdaSaturated.not_infinite_and_countable_of_definable_fin`,
  `FirstOrder.Language.IsLambdaSaturated.mk_ne_aleph0_of_definable_fin`,
  `FirstOrder.Language.IsLambdaSaturated.mk_ne_aleph0_of_definable₁`: absence of countably infinite
  definable subsets in $\aleph_1$-saturated structures.
- `FirstOrder.Language.ElementaryEmbedding.le_mk_of_infinite_definable`,
  `FirstOrder.Language.ElementaryEmbedding.exists_notMem_image_of_infinite_definable`: cardinality
  lower bound and strict enlargement of infinite definable sets in $\kappa$-saturated elementary
  extensions.

## References

* Grzegorz Jagiella, *On canonicity of almost linear minimal orders*, arXiv:2609.36313 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

section MultiVariableRealizationAndObstacleAvoidance

/- Explicit universes `u`, `v`, `w`, and `w'` allow symbol universes `u, v`, carrier/parameter
universe `w`, and finite variable-index universe `w'` to vary independently. -/
universe u v w w'

open Cardinal FirstOrder Set

namespace FirstOrder.Language

variable {L : Language.{u, v}}

/-- Iterated conjunction of a list of formulas $l$ over $L$. -/
def formulaListInf {α : Type*} (l : List (L.Formula α)) : L.Formula α :=
  l.foldr (· ⊓ ·) ⊤

/-- Definitional unfolding of `FirstOrder.Language.formulaListInf`. -/
lemma formulaListInf_def {α : Type*} (l : List (L.Formula α)) :
    formulaListInf l = l.foldr (· ⊓ ·) ⊤ :=
  rfl

/-- The conjunction of the empty list of formulas is `⊤`. -/
@[simp, grind =]
theorem formulaListInf_nil {α : Type*} :
    formulaListInf ([] : List (L.Formula α)) = ⊤ :=
  rfl

/-- Consing a formula onto a list prepends a conjunct under `formulaListInf`. -/
@[simp, grind =]
theorem formulaListInf_cons {α : Type*} (φ : L.Formula α) (l : List (L.Formula α)) :
    formulaListInf (φ :: l) = φ ⊓ formulaListInf l :=
  rfl

/-- `FirstOrder.Language.formulaListInf` belongs to `FirstOrder.Language.conjClosure` of $p$
whenever every element of $l$ belongs to `FirstOrder.Language.conjClosure` of $p$. -/
theorem formulaListInf_mem_conjClosure {α : Type*} {p : Set (L.Formula α)}
    {l : List (L.Formula α)} (hl : ∀ φ ∈ l, φ ∈ conjClosure p) :
    formulaListInf l ∈ conjClosure p := by
  induction l with
  | nil => exact top_mem_conjClosure p
  | cons ψ tl ih =>
    exact inf_mem_conjClosure (hl ψ List.mem_cons_self)
      (ih fun φ hφ ↦ hl φ (List.mem_cons_of_mem ψ hφ))

/-- Realization of `FirstOrder.Language.formulaListInf` is equivalent to realizing every formula in
the list. -/
@[simp, grind =]
theorem realize_formulaListInf {M : Type w} [L.Structure M] {α : Type*}
    (l : List (L.Formula α)) (v : α → M) :
    (formulaListInf l).Realize v ↔ ∀ φ ∈ l, φ.Realize v := by
  induction l with
  | nil => simp
  | cons ψ tl ih => simp [ih]

/-- Equivalence splitting the last coordinate of `Fin` $(n + 1)$ off $I \oplus \mathrm{Fin}(n + 1)$.
-/
def sumFinSuccEquiv (I : Type*) (n : ℕ) : I ⊕ Fin (n + 1) ≃ (I ⊕ Fin n) ⊕ Unit where
  toFun
    | Sum.inl i => Sum.inl (Sum.inl i)
    | Sum.inr k => Fin.lastCases (Sum.inr ()) (fun j ↦ Sum.inl (Sum.inr j)) k
  invFun
    | Sum.inl (Sum.inl i) => Sum.inl i
    | Sum.inl (Sum.inr j) => Sum.inr j.castSucc
    | Sum.inr () => Sum.inr (Fin.last n)
  left_inv
    | Sum.inl _ => rfl
    | Sum.inr k => by refine Fin.lastCases ?_ ?_ k <;> simp
  right_inv
    | Sum.inl (Sum.inl _) => rfl
    | Sum.inl (Sum.inr j) => by simp [Fin.lastCases_castSucc]
    | Sum.inr () => by simp [Fin.lastCases_last]

/-- `sumFinSuccEquiv` maps `Sum.inl i` to `Sum.inl (Sum.inl i)`. -/
@[simp, grind =]
theorem sumFinSuccEquiv_inl (I : Type*) (n : ℕ) (i : I) :
    sumFinSuccEquiv I n (Sum.inl i) = Sum.inl (Sum.inl i) :=
  rfl

/-- `sumFinSuccEquiv` maps `Sum.inr j.castSucc` to `Sum.inl (Sum.inr j)`. -/
@[simp, grind =]
theorem sumFinSuccEquiv_inr_castSucc (I : Type*) (n : ℕ) (j : Fin n) :
    sumFinSuccEquiv I n (Sum.inr j.castSucc) = Sum.inl (Sum.inr j) := by
  simp [sumFinSuccEquiv, Fin.lastCases_castSucc]

/-- `sumFinSuccEquiv` maps `Sum.inr (Fin.last n)` to `Sum.inr ()`. -/
@[simp, grind =]
theorem sumFinSuccEquiv_inr_last (I : Type*) (n : ℕ) :
    sumFinSuccEquiv I n (Sum.inr (Fin.last n)) = Sum.inr () := by
  simp [sumFinSuccEquiv, Fin.lastCases_last]

/-- `(sumFinSuccEquiv I n).symm` maps `Sum.inl (Sum.inl i)` to `Sum.inl i`. -/
@[simp, grind =]
theorem sumFinSuccEquiv_symm_inl_inl (I : Type*) (n : ℕ) (i : I) :
    (sumFinSuccEquiv I n).symm (Sum.inl (Sum.inl i)) = Sum.inl i :=
  rfl

/-- `(sumFinSuccEquiv I n).symm` maps `Sum.inl (Sum.inr j)` to `Sum.inr j.castSucc`. -/
@[simp, grind =]
theorem sumFinSuccEquiv_symm_inl_inr (I : Type*) (n : ℕ) (j : Fin n) :
    (sumFinSuccEquiv I n).symm (Sum.inl (Sum.inr j)) = Sum.inr j.castSucc :=
  rfl

/-- `(sumFinSuccEquiv I n).symm` maps `Sum.inr u` to `Sum.inr (Fin.last n)`. -/
@[simp, grind =]
theorem sumFinSuccEquiv_symm_inr (I : Type*) (n : ℕ) (u : Unit) :
    (sumFinSuccEquiv I n).symm (Sum.inr u) = Sum.inr (Fin.last n) :=
  rfl

/-- Composing nested `Sum.elim` evaluation with `FirstOrder.Language.sumFinSuccEquiv` yields
evaluation against `Fin.snoc`. -/
@[simp]
theorem sumElim_comp_sumFinSuccEquiv {M : Type w} {I : Type*} {n : ℕ}
    (a : I → M) (x₀ : Fin n → M) (c : M) :
    Sum.elim (Sum.elim a x₀) (fun _ : Unit ↦ c) ∘ sumFinSuccEquiv I n =
      Sum.elim a (Fin.snoc x₀ c) := by
  ext (i | k)
  · rfl
  · refine Fin.lastCases ?_ (fun j ↦ ?_) k <;> simp

/-- **Multi-Variable Type Realization (`Fin` Form)**: In a $\kappa$-saturated structure $M$ with
$\aleph_0 \le \kappa$, every finitely satisfiable partial $n$-type over fewer than $\kappa$
parameters in $M$ is realized in $M^n$. -/
theorem IsLambdaSaturated.exists_realize_fin_type {M : Type w} [L.Structure M]
    {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ) (hsat : L.IsLambdaSaturated M κ)
    {I : Type w} (hI : #I < κ) (a : I → M) {n : ℕ}
    (p : Set (L.Formula (I ⊕ Fin n))) (hp : L.IsFinitelySatisfiableOver a p) :
    ∃ x : Fin n → M, ∀ φ ∈ p, φ.Realize (Sum.elim a x) := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0, fun φ hφ ↦ ?_⟩
    obtain ⟨x, hx⟩ := hp {φ} (Finset.coe_singleton φ ▸ singleton_subset_iff.mpr hφ)
    have hreal := hx φ (Finset.mem_singleton_self φ)
    rwa [Subsingleton.elim x Fin.elim0] at hreal
  | succ n ih =>
    let proj : L.Formula (I ⊕ Fin (n + 1)) → L.Formula (I ⊕ Fin n) := fun ψ ↦
      (Formula.relabel (sumFinSuccEquiv I n) ψ).iExs Unit
    have hproj : ∀ (ψ : L.Formula (I ⊕ Fin (n + 1))) (x₀ : Fin n → M),
        (proj ψ).Realize (Sum.elim a x₀) ↔
          ∃ c : M, ψ.Realize (Sum.elim a (Fin.snoc x₀ c)) := by
      intro ψ x₀
      simp only [proj, Formula.realize_iExs, Formula.realize_relabel]
      refine ⟨fun ⟨u, hu⟩ ↦ ⟨u (), ?_⟩, fun ⟨c, hc⟩ ↦ ⟨fun _ ↦ c, ?_⟩⟩
      · have hu_eq : u = fun _ : Unit ↦ u () := funext fun _ ↦ rfl
        rwa [hu_eq, sumElim_comp_sumFinSuccEquiv] at hu
      · rwa [sumElim_comp_sumFinSuccEquiv]
    have hp_conj : L.IsFinitelySatisfiableOver a (conjClosure p) :=
      isFinitelySatisfiableOver_conjClosure_iff.mpr hp
    let p₀ : Set (L.Formula (I ⊕ Fin n)) := proj '' conjClosure p
    have hp₀ : L.IsFinitelySatisfiableOver a p₀ := by
      rw [isFinitelySatisfiableOver_iff]
      intro s hs
      classical
      let pre : ∀ χ ∈ s, L.Formula (I ⊕ Fin (n + 1)) := fun χ hχ ↦ Classical.choose (hs hχ)
      let l : List (L.Formula (I ⊕ Fin (n + 1))) :=
        s.attach.toList.map (fun q ↦ pre q.val q.property)
      have hl_mem : ∀ ψ ∈ l, ψ ∈ conjClosure p := by
        intro ψ hψ
        rcases List.mem_map.mp hψ with ⟨q, -, rfl⟩
        exact (Classical.choose_spec (hs q.property)).1
      have hΨ_mem : formulaListInf l ∈ conjClosure p := formulaListInf_mem_conjClosure hl_mem
      obtain ⟨x, hx⟩ := hp_conj {formulaListInf l}
        (Finset.coe_singleton _ ▸ singleton_subset_iff.mpr hΨ_mem)
      have hreal := (realize_formulaListInf l _).mp (hx _ (Finset.mem_singleton_self _))
      refine ⟨Fin.init x, fun χ hχ ↦ ?_⟩
      have hpre_eq : proj (pre χ hχ) = χ := (Classical.choose_spec (hs hχ)).2
      rw [← hpre_eq, hproj]
      refine ⟨x (Fin.last n), ?_⟩
      rw [Fin.snoc_init_self]
      exact hreal (pre χ hχ)
        (List.mem_map.mpr ⟨⟨χ, hχ⟩, Finset.mem_toList.mpr (Finset.mem_attach s ⟨χ, hχ⟩), rfl⟩)
    obtain ⟨x₀, hx₀⟩ := ih p₀ hp₀
    let p₁ : Set (L.Formula ((I ⊕ Fin n) ⊕ Unit)) :=
      Formula.relabel (sumFinSuccEquiv I n) '' p
    have hp₁ : L.IsFinitelySatisfiableOver (Sum.elim a x₀) p₁ := by
      rw [isFinitelySatisfiableOver_iff]
      intro t ht
      classical
      let pre₁ : ∀ θ ∈ t, L.Formula (I ⊕ Fin (n + 1)) := fun θ hθ ↦ Classical.choose (ht hθ)
      let l₁ : List (L.Formula (I ⊕ Fin (n + 1))) :=
        t.attach.toList.map (fun q ↦ pre₁ q.val q.property)
      have hl₁_mem : ∀ ψ ∈ l₁, ψ ∈ conjClosure p := by
        intro ψ hψ
        rcases List.mem_map.mp hψ with ⟨q, -, rfl⟩
        exact subset_conjClosure p (Classical.choose_spec (ht q.property)).1
      have hΦ_mem : formulaListInf l₁ ∈ conjClosure p := formulaListInf_mem_conjClosure hl₁_mem
      have hΦ_proj : (proj (formulaListInf l₁)).Realize (Sum.elim a x₀) :=
        hx₀ _ (mem_image_of_mem proj hΦ_mem)
      obtain ⟨c, hc⟩ := (hproj (formulaListInf l₁) x₀).mp hΦ_proj
      rw [realize_formulaListInf] at hc
      refine ⟨fun _ : Unit ↦ c, fun θ hθ ↦ ?_⟩
      have hpre₁_eq : Formula.relabel (sumFinSuccEquiv I n) (pre₁ θ hθ) = θ :=
        (Classical.choose_spec (ht hθ)).2
      rw [← hpre₁_eq, Formula.realize_relabel, sumElim_comp_sumFinSuccEquiv]
      exact hc (pre₁ θ hθ)
        (List.mem_map.mpr ⟨⟨θ, hθ⟩, Finset.mem_toList.mpr (Finset.mem_attach t ⟨θ, hθ⟩), rfl⟩)
    have hcard : #(I ⊕ Fin n) < κ := by
      rw [Cardinal.mk_sum, Cardinal.mk_fin, Cardinal.lift_uzero, Cardinal.lift_natCast]
      exact Cardinal.add_lt_of_lt hκ hI ((Cardinal.natCast_lt_aleph0).trans_le hκ)
    obtain ⟨c, hc⟩ := isLambdaSaturated_iff_forall_isFinitelySatisfiableOver.mp hsat
      hcard (Sum.elim a x₀) p₁ hp₁
    refine ⟨Fin.snoc x₀ c, fun φ hφ ↦ ?_⟩
    have hreal := hc (Formula.relabel (sumFinSuccEquiv I n) φ) (mem_image_of_mem _ hφ)
    rwa [Formula.realize_relabel, sumElim_comp_sumFinSuccEquiv] at hreal

/-- **Multi-Variable Type Realization (`Finite` Index Form)**: In a $\kappa$-saturated structure
$M$ with $\aleph_0 \le \kappa$, every finitely satisfiable partial type in finitely many free
variables (`Finite` index $\alpha$) over fewer than $\kappa$ parameters is realized in $M^\alpha$.
-/
theorem IsLambdaSaturated.exists_realize_finite_type {M : Type w} [L.Structure M]
    {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ) (hsat : L.IsLambdaSaturated M κ)
    {I : Type w} (hI : #I < κ) (a : I → M) {α : Type w'} [Finite α]
    (p : Set (L.Formula (I ⊕ α))) (hp : L.IsFinitelySatisfiableOver a p) :
    ∃ x : α → M, ∀ φ ∈ p, φ.Realize (Sum.elim a x) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  have hpFin : L.IsFinitelySatisfiableOver a
      (Formula.relabel (Sum.map (_root_.Equiv.refl I) e) '' p) :=
    hp.image_relabel (_root_.Equiv.refl I) e
  obtain ⟨y, hy⟩ := hsat.exists_realize_fin_type hκ hI a _ hpFin
  refine ⟨y ∘ e, fun φ hφ ↦ ?_⟩
  have hreal := hy (Formula.relabel (Sum.map (_root_.Equiv.refl I) e) φ) (mem_image_of_mem _ hφ)
  rw [Formula.realize_relabel, Sum.elim_comp_map] at hreal
  exact hreal

/-- **Definable Obstacle Avoidance (Fixed Parameter Set Form)**: In a $\kappa$-saturated structure
$M$ ($\aleph_0 \le \kappa$), if $A \subseteq M$ satisfies $\#A < \kappa$, $X \subseteq M^\alpha$
(`Finite` index $\alpha$) is $A$-definable, $(Y_i)_{i \in \iota}$ is a family of $A$-definable
subsets of $M^\alpha$, and $X$ is not covered by any finite subfamily of $(Y_i)$, then
$X \setminus \bigcup_{i \in \iota} Y_i$ is nonempty. -/
theorem IsLambdaSaturated.exists_mem_definable_notMem_iUnion {M : Type w} [L.Structure M]
    {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ) (hsat : L.IsLambdaSaturated M κ)
    {A : Set M} (hA : #A < κ) {α : Type w'} [Finite α]
    {X : Set (α → M)} (hX : A.Definable L X)
    {ι : Type*} {Y : ι → Set (α → M)} (hY : ∀ i, A.Definable L (Y i))
    (hnot_cov : ∀ s : Finset ι, ¬ X ⊆ ⋃ i ∈ s, Y i) :
    ∃ x ∈ X, x ∉ ⋃ i : ι, Y i := by
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp hX
  have hY_form : ∀ i : ι, ∃ ψ : L.Formula (↥A ⊕ α),
      Y i = { v | ψ.Realize (Sum.elim Subtype.val v) } :=
    fun i ↦ Set.definable_iff_exists_formula_sum.mp (hY i)
  let ψ : ι → L.Formula (↥A ⊕ α) := fun i ↦ Classical.choose (hY_form i)
  have hψ : ∀ i : ι, Y i = { v | (ψ i).Realize (Sum.elim Subtype.val v) } :=
    fun i ↦ Classical.choose_spec (hY_form i)
  let p : Set (L.Formula (↥A ⊕ α)) := insert φ (range fun i : ι ↦ (ψ i).not)
  have hp : L.IsFinitelySatisfiableOver (Subtype.val : ↥A → M) p := by
    rw [isFinitelySatisfiableOver_iff]
    intro s hs
    classical
    let sNeg : Finset (L.Formula (↥A ⊕ α)) := s.filter (fun θ ↦ θ ∈ range fun i : ι ↦ (ψ i).not)
    let idxOf : ∀ θ ∈ sNeg, ι := fun θ hθ ↦
      Classical.choose ((Finset.mem_filter.mp hθ).2)
    let J : Finset ι := sNeg.attach.image (fun q ↦ idxOf q.val q.property)
    have hne : ∃ x ∈ X, x ∉ ⋃ i ∈ J, Y i := by
      by_contra hsub
      push Not at hsub
      exact hnot_cov J hsub
    obtain ⟨x, hxX, hxJ⟩ := hne
    refine ⟨x, fun θ hθ ↦ ?_⟩
    rcases hs hθ with rfl | hneg
    · rw [hφ] at hxX; exact hxX
    · have hθ_neg : θ ∈ sNeg := Finset.mem_filter.mpr ⟨hθ, hneg⟩
      have hspec : (ψ (idxOf θ hθ_neg)).not = θ :=
        Classical.choose_spec ((Finset.mem_filter.mp hθ_neg).2)
      have hjJ : idxOf θ hθ_neg ∈ J :=
        Finset.mem_image.mpr ⟨⟨θ, hθ_neg⟩, Finset.mem_attach _ _, rfl⟩
      have hx_not_Y : x ∉ Y (idxOf θ hθ_neg) := fun hxY ↦
        hxJ (mem_iUnion₂.mpr ⟨idxOf θ hθ_neg, hjJ, hxY⟩)
      rw [hψ] at hx_not_Y
      rw [← hspec, Formula.realize_not]
      exact hx_not_Y
  obtain ⟨x, hx⟩ := hsat.exists_realize_finite_type hκ hA Subtype.val p hp
  refine ⟨x, ?_, ?_⟩
  · rw [hφ]; exact hx φ (mem_insert φ _)
  · rw [mem_iUnion]
    rintro ⟨i, hxi⟩
    rw [hψ i] at hxi
    have hnot := hx (ψ i).not (mem_insert_of_mem φ (mem_range_self i))
    rw [Formula.realize_not] at hnot
    exact hnot hxi

/-- **Definable Obstacle Avoidance (Unrestricted Parameters Form)**: In a $\kappa$-saturated
structure $M$ with $\aleph_0 < \kappa$, if $X \subseteq M^\alpha$ (`Finite` index $\alpha$) and a
$< \kappa$-indexed family $(Y_i)_{i \in \iota}$ of subsets of $M^\alpha$ are definable with
arbitrary parameters from $M$, and no finite subfamily of $(Y_i)$ covers $X$, then
$X \setminus \bigcup_{i \in \iota} Y_i$ is nonempty. -/
theorem IsLambdaSaturated.exists_mem_univ_definable_notMem_iUnion {M : Type w} [L.Structure M]
    {κ : Cardinal.{w}} (hκ : ℵ₀ < κ) (hsat : L.IsLambdaSaturated M κ)
    {α : Type w'} [Finite α] {X : Set (α → M)} (hX : (Set.univ : Set M).Definable L X)
    {ι : Type w} (hι : #ι < κ) {Y : ι → Set (α → M)}
    (hY : ∀ i, (Set.univ : Set M).Definable L (Y i))
    (hnot_cov : ∀ s : Finset ι, ¬ X ⊆ ⋃ i ∈ s, Y i) :
    ∃ x ∈ X, x ∉ ⋃ i : ι, Y i := by
  obtain ⟨AX, -, hAX⟩ := Set.definable_iff_finitely_definable.mp hX
  have hY_fin : ∀ i : ι, ∃ Ai : Finset M, (Ai : Set M).Definable L (Y i) := fun i ↦ by
    obtain ⟨Ai, -, hAi⟩ := Set.definable_iff_finitely_definable.mp (hY i)
    exact ⟨Ai, hAi⟩
  let Ai : ι → Finset M := fun i ↦ Classical.choose (hY_fin i)
  have hAi : ∀ i : ι, (Ai i : Set M).Definable L (Y i) := fun i ↦
    Classical.choose_spec (hY_fin i)
  let B : Set M := (AX : Set M) ∪ ⋃ i : ι, (Ai i : Set M)
  have hB_card : #B < κ := by
    have hAX_lt : #(AX : Set M) < κ := by
      simp only [Finset.coe_sort_coe, Cardinal.mk_fintype, Fintype.card_coe]
      exact (Cardinal.natCast_lt_aleph0).trans hκ
    have hpoint : ∀ i : ι, #(Ai i : Set M) ≤ ℵ₀ := fun i ↦ by
      simp only [Finset.coe_sort_coe, Cardinal.mk_fintype, Fintype.card_coe]
      exact (Cardinal.natCast_lt_aleph0).le
    have hU_le : #(⋃ i : ι, (Ai i : Set M)) ≤ #ι * ℵ₀ :=
      (Cardinal.mk_iUnion_le _).trans (mul_le_mul' le_rfl (ciSup_le' hpoint))
    have hU_lt : #(⋃ i : ι, (Ai i : Set M)) < κ :=
      hU_le.trans_lt (Cardinal.mul_lt_of_lt hκ.le hι hκ)
    exact (Cardinal.mk_union_le _ _).trans_lt
      (Cardinal.add_lt_of_lt hκ.le hAX_lt hU_lt)
  exact hsat.exists_mem_definable_notMem_iUnion hκ.le hB_card
    (hAX.mono subset_union_left)
    (fun i ↦ (hAi i).mono ((subset_iUnion (fun j ↦ (Ai j : Set M)) i).trans subset_union_right))
    hnot_cov

end FirstOrder.Language

end MultiVariableRealizationAndObstacleAvoidance

section DefinableSetCardinalityDichotomy

/- Explicit universes `u`, `v`, `w`, and `w'` keep carrier `M : Type w` and finite index
`α : Type w'` independent. -/
universe u v w w'

open Cardinal FirstOrder Set

namespace FirstOrder.Language

variable {L : Language.{u, v}}

/-- Any singleton tuple $\{y\} \subseteq M^\alpha$ (`Finite` index $\alpha$) whose coordinates lie
in $B \subseteq M$ is $B$-definable. -/
theorem definable_singleton_tuple {M : Type w} [L.Structure M] {B : Set M}
    {α : Type w'} [Finite α] {y : α → M} (hy : range y ⊆ B) :
    B.Definable L ({y} : Set (α → M)) := by
  have hcoord : ∀ a : α, B.Definable L { v : α → M | v a = y a } := fun a ↦
    ⟨(Term.var a).equal (L.con ⟨y a, hy (mem_range_self a)⟩).term, by ext v; simp⟩
  have hInter : (⋂ a : α, { v : α → M | v a = y a }) = ({y} : Set (α → M)) := by
    ext v; simp [funext_iff]
  exact hInter ▸ Set.definable_iInter_of_finite hcoord

/-- **Definable-Set Cardinality Dichotomy (`Fin` Form)**: In a $\kappa$-saturated structure $M$,
every definable subset $X \subseteq M^n$ (over any parameter set $A \subseteq M$) is either finite
or satisfies $\kappa \le \#X$. -/
theorem IsLambdaSaturated.finite_or_le_mk_of_definable_fin {M : Type w} [L.Structure M]
    {κ : Cardinal.{w}} (hsat : L.IsLambdaSaturated M κ)
    {A : Set M} {n : ℕ} {X : Set (Fin n → M)} (hX : A.Definable L X) :
    X.Finite ∨ κ ≤ #X := by
  by_contra! h
  obtain ⟨hX_inf, hX_lt⟩ := h
  have _ : Infinite ↥X := Set.infinite_coe_iff.mpr hX_inf
  have hκ_gt : ℵ₀ < κ := (Cardinal.aleph0_le_mk ↥X).trans_lt hX_lt
  have hY : ∀ y : ↥X, (Set.univ : Set M).Definable L ({y.val} : Set (Fin n → M)) := fun y ↦
    definable_singleton_tuple (subset_univ _)
  have hnot_cov : ∀ s : Finset ↥X, ¬ X ⊆ ⋃ y ∈ s, ({y.val} : Set (Fin n → M)) := by
    intro s hsub
    exact hX_inf ((s.finite_toSet.biUnion fun y _ ↦ finite_singleton y.val).subset hsub)
  obtain ⟨x, hxX, hx_not⟩ :=
    hsat.exists_mem_univ_definable_notMem_iUnion hκ_gt (hX.mono (subset_univ A))
      hX_lt hY hnot_cov
  exact hx_not (mem_iUnion.mpr ⟨⟨x, hxX⟩, rfl⟩)

/-- **Definable-Set Cardinality Dichotomy (`Finite` Index Form)**: In a $\kappa$-saturated
structure $M$, every definable subset $X \subseteq M^\alpha$ (`Finite` index $\alpha$, over any
parameter set $A \subseteq M$) is either finite or satisfies $\mathrm{lift}\,\kappa \le \#X$. -/
theorem IsLambdaSaturated.finite_or_le_mk_of_definable {M : Type w} [L.Structure M]
    {κ : Cardinal.{w}} (hsat : L.IsLambdaSaturated M κ)
    {A : Set M} {α : Type w'} [Finite α] {X : Set (α → M)} (hX : A.Definable L X) :
    X.Finite ∨ Cardinal.lift.{w'} κ ≤ #X := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  let g : (α → M) ≃ (Fin n → M) :=
    { toFun := fun v ↦ v ∘ e.symm
      invFun := fun u ↦ u ∘ e
      left_inv := fun v ↦ by ext a; simp
      right_inv := fun u ↦ by ext k; simp }
  have hgX : A.Definable L (g '' X) := hX.image_comp_equiv e.symm
  rcases hsat.finite_or_le_mk_of_definable_fin hgX with hfin | hle
  · exact Or.inl (hfin.of_finite_image g.injective.injOn)
  · right
    have heq : #X = Cardinal.lift.{w'} #(g '' X) := by
      have hbij : ↥X ≃ ULift.{w'} ↥(g '' X) :=
        (_root_.Equiv.Set.image g X g.injective).trans _root_.Equiv.ulift.symm
      rw [Cardinal.mk_congr hbij, Cardinal.mk_uLift]
    rw [heq]
    exact Cardinal.lift_le.mpr hle

/-- **Unary Definable-Set Cardinality Dichotomy**: In a $\kappa$-saturated structure $M$, every
unary definable subset $X \subseteq M$ (`Set.Definable₁`) is either finite or satisfies
$\kappa \le \#X$. -/
theorem IsLambdaSaturated.finite_or_le_mk_of_definable₁ {M : Type w} [L.Structure M]
    {κ : Cardinal.{w}} (hsat : L.IsLambdaSaturated M κ)
    {A : Set M} {X : Set M} (hX : A.Definable₁ L X) :
    X.Finite ∨ κ ≤ #X := by
  let X₁ : Set (Fin 1 → M) := { v | v 0 ∈ X }
  have hbij : ↥X₁ ≃ ↥X :=
    { toFun := fun v ↦ ⟨v.val 0, v.property⟩
      invFun := fun m ↦ ⟨fun _ ↦ m.val, m.property⟩
      left_inv := fun v ↦ Subtype.ext (funext fun i ↦ congr_arg v.val (Subsingleton.elim 0 i))
      right_inv := fun _ ↦ rfl }
  rcases hsat.finite_or_le_mk_of_definable_fin hX with hfin | hle
  · have _ : Finite ↥X₁ := hfin.to_subtype
    have _ : Finite ↥X := Finite.of_equiv ↥X₁ hbij
    exact Or.inl (Set.toFinite X)
  · exact Or.inr (hle.trans_eq (Cardinal.mk_congr hbij))

private lemma not_infinite_and_countable_of_finite_or_aleph1_le {α : Type w} {X : Set α}
    (hdich : X.Finite ∨ ℵ₁ ≤ #X) : ¬ (X.Infinite ∧ X.Countable) := by
  rintro ⟨hinf, hcnt⟩
  rcases hdich with hfin | hle
  · exact hinf hfin
  · have _ : Countable ↥X := hcnt.to_subtype
    exact not_lt_of_ge (hle.trans Cardinal.mk_le_aleph0) Cardinal.aleph0_lt_aleph_one

private lemma mk_ne_aleph0_of_finite_or_aleph1_le {α : Type w} {X : Set α}
    (hdich : X.Finite ∨ ℵ₁ ≤ #X) : #X ≠ ℵ₀ := by
  intro hcard
  rcases hdich with hfin | hle
  · exact (hcard ▸ mk_set_lt_aleph0_iff.mpr hfin).false
  · exact not_lt_of_ge (hcard ▸ hle) Cardinal.aleph0_lt_aleph_one

/-- **No Countably Infinite Definable Sets in $\aleph_1$-Saturated Structures ($M^n$ Form)**: In
an $\aleph_1$-saturated structure $M$, no definable subset $X \subseteq M^n$ is countably
infinite. -/
theorem IsLambdaSaturated.not_infinite_and_countable_of_definable_fin {M : Type w} [L.Structure M]
    (hsat : L.IsLambdaSaturated M ℵ₁) {A : Set M} {n : ℕ}
    {X : Set (Fin n → M)} (hX : A.Definable L X) :
    ¬ (X.Infinite ∧ X.Countable) :=
  not_infinite_and_countable_of_finite_or_aleph1_le (hsat.finite_or_le_mk_of_definable_fin hX)

/-- **No Countably Infinite Definable Sets in $\aleph_1$-Saturated Structures (Unary Form)**: In
an $\aleph_1$-saturated structure $M$, no unary definable subset $X \subseteq M$ is countably
infinite. -/
theorem IsLambdaSaturated.not_infinite_and_countable_of_definable₁ {M : Type w} [L.Structure M]
    (hsat : L.IsLambdaSaturated M ℵ₁) {A : Set M} {X : Set M} (hX : A.Definable₁ L X) :
    ¬ (X.Infinite ∧ X.Countable) :=
  not_infinite_and_countable_of_finite_or_aleph1_le (hsat.finite_or_le_mk_of_definable₁ hX)

/-- **Exclusion of Cardinality $\aleph_0$ for Definable Sets in $\aleph_1$-Saturated Structures
($M^n$ Form)**: In an $\aleph_1$-saturated structure $M$, every definable subset $X \subseteq M^n$
satisfies $\#X \ne \aleph_0$. -/
theorem IsLambdaSaturated.mk_ne_aleph0_of_definable_fin {M : Type w} [L.Structure M]
    (hsat : L.IsLambdaSaturated M ℵ₁) {A : Set M} {n : ℕ}
    {X : Set (Fin n → M)} (hX : A.Definable L X) :
    #X ≠ ℵ₀ :=
  mk_ne_aleph0_of_finite_or_aleph1_le (hsat.finite_or_le_mk_of_definable_fin hX)

/-- **Exclusion of Cardinality $\aleph_0$ for Unary Definable Sets in $\aleph_1$-Saturated
Structures**: In an $\aleph_1$-saturated structure $M$, every unary definable subset $X \subseteq M$
satisfies $\#X \ne \aleph_0$. -/
theorem IsLambdaSaturated.mk_ne_aleph0_of_definable₁ {M : Type w} [L.Structure M]
    (hsat : L.IsLambdaSaturated M ℵ₁) {A : Set M} {X : Set M} (hX : A.Definable₁ L X) :
    #X ≠ ℵ₀ :=
  mk_ne_aleph0_of_finite_or_aleph1_le (hsat.finite_or_le_mk_of_definable₁ hX)

/-- Pushing a formula-defined tuple set $X_M = \{x \in M^n \mid M \models \varphi(a, x)\}$ forward
along an elementary embedding $e : M \hookrightarrow_e N$ maps into the re-evaluated formula set
$X_N = \{y \in N^n \mid N \models \varphi(e \circ a, y)\}$. -/
theorem ElementaryEmbedding.image_comp_setOf_realize_subset
    {M : Type w'} {N : Type w} [L.Structure M] [L.Structure N] (e : M ↪ₑ[L] N)
    {I : Type*} (a : I → M) {n : ℕ} (φ : L.Formula (I ⊕ Fin n)) :
    (fun x : Fin n → M ↦ e ∘ x) '' { x : Fin n → M | φ.Realize (Sum.elim a x) } ⊆
      { y : Fin n → N | φ.Realize (Sum.elim (e ∘ a) y) } := by
  rintro _ ⟨x, hx, rfl⟩
  simp only [mem_ofPred_eq] at hx ⊢
  have hsum : Sum.elim (e ∘ a) (e ∘ x) = e ∘ Sum.elim a x := by ext (i | k) <;> rfl
  rw [hsum, e.map_formula]
  exact hx

/-- **Cardinality Bound for Infinite Definable Sets in $\kappa$-Saturated Extensions**: If
$e : M \hookrightarrow_e N$ is an elementary embedding into a $\kappa$-saturated structure $N$ and
$\varphi(a, x)$ defines an infinite subset of $M^n$, then the re-evaluated definable set
$X_N = \{y \in N^n \mid N \models \varphi(e \circ a, y)\}$ satisfies $\kappa \le \#X_N$. -/
theorem ElementaryEmbedding.le_mk_of_infinite_definable
    {M : Type w'} {N : Type w} [L.Structure M] [L.Structure N] (e : M ↪ₑ[L] N)
    {κ : Cardinal.{w}} (hsat : L.IsLambdaSaturated N κ)
    {I : Type*} (a : I → M) {n : ℕ} (φ : L.Formula (I ⊕ Fin n))
    (hinf : { x : Fin n → M | φ.Realize (Sum.elim a x) }.Infinite) :
    κ ≤ #{ y : Fin n → N | φ.Realize (Sum.elim (e ∘ a) y) } := by
  let XN : Set (Fin n → N) := { y | φ.Realize (Sum.elim (e ∘ a) y) }
  have hXN_def : (Set.univ : Set N).Definable L XN := by
    rw [Set.definable_iff_exists_formula_sum]
    let fIdx : I ⊕ Fin n → ↥(Set.univ : Set N) ⊕ Fin n :=
      Sum.map (fun i ↦ ⟨e (a i), trivial⟩) id
    refine ⟨Formula.relabel fIdx φ, ?_⟩
    ext y
    simp only [XN, mem_ofPred_eq, Formula.realize_relabel]
    have hcomp : Sum.elim Subtype.val y ∘ fIdx = Sum.elim (e ∘ a) y := by
      ext (i | k) <;> rfl
    rw [hcomp]
  have hinj : Function.Injective (fun x : Fin n → M ↦ e ∘ x) := fun x₁ x₂ h ↦
    funext fun k ↦ e.injective (congr_fun h k)
  have hXN_inf : XN.Infinite :=
    (hinf.image hinj.injOn).mono (e.image_comp_setOf_realize_subset a φ)
  rcases hsat.finite_or_le_mk_of_definable_fin hXN_def with hfin | hle
  · exact False.elim (hXN_inf hfin)
  · exact hle

/-- **Strict Enlargement of Small Infinite Definable Sets in $\kappa$-Saturated Extensions**: If
$e : M \hookrightarrow_e N$ is an elementary embedding into a $\kappa$-saturated structure $N$ and
$\varphi(a, x)$ defines an infinite subset $X_M \subseteq M^n$ with
$\mathrm{lift}\,\#X_M < \mathrm{lift}\,\kappa$, then the re-evaluated definable set
$X_N = \{y \in N^n \mid N \models \varphi(e \circ a, y)\}$ contains a tuple $y \in X_N$ outside the
image of $X_M$ under $e$. -/
theorem ElementaryEmbedding.exists_notMem_image_of_infinite_definable
    {M : Type w'} {N : Type w} [L.Structure M] [L.Structure N] (e : M ↪ₑ[L] N)
    {κ : Cardinal.{w}} (hsat : L.IsLambdaSaturated N κ)
    {I : Type*} (a : I → M) {n : ℕ} (φ : L.Formula (I ⊕ Fin n))
    (hinf : { x : Fin n → M | φ.Realize (Sum.elim a x) }.Infinite)
    (hcard : Cardinal.lift.{w} #{ x : Fin n → M | φ.Realize (Sum.elim a x) } <
      Cardinal.lift.{w'} κ) :
    ∃ y : Fin n → N, φ.Realize (Sum.elim (e ∘ a) y) ∧
      y ∉ (fun x : Fin n → M ↦ e ∘ x) '' { x : Fin n → M | φ.Realize (Sum.elim a x) } := by
  let XM : Set (Fin n → M) := { x | φ.Realize (Sum.elim a x) }
  let XN : Set (Fin n → N) := { y | φ.Realize (Sum.elim (e ∘ a) y) }
  have hXN_ge : κ ≤ #XN := e.le_mk_of_infinite_definable hsat a φ hinf
  have hinj : Function.Injective (fun x : Fin n → M ↦ e ∘ x) := fun x₁ x₂ h ↦
    funext fun k ↦ e.injective (congr_fun h k)
  by_contra! hcov
  have heq_set : XN = (fun x : Fin n → M ↦ e ∘ x) '' XM :=
    Subset.antisymm (fun y hy ↦ hcov y hy) (e.image_comp_setOf_realize_subset a φ)
  have hcard_eq : Cardinal.lift.{w'} #XN = Cardinal.lift.{w} #XM := by
    rw [heq_set]
    exact Cardinal.lift_mk_eq.{w, w', 0}.mpr ⟨(_root_.Equiv.Set.image _ XM hinj).symm⟩
  exact not_lt_of_ge ((Cardinal.lift_le.{w'}.mpr hXN_ge).trans_eq hcard_eq) hcard

end FirstOrder.Language

end DefinableSetCardinalityDichotomy

section Witnesses

open Cardinal FirstOrder Set

namespace FirstOrder.Language

/-- Separation witness: $\mathbb{N}$ equipped with `FirstOrder.Language.emptyStructure` over
`FirstOrder.Language.empty` is not $\aleph_1$-saturated because the $\emptyset$-definable full
carrier $\mathbb{N}$ has cardinality $\aleph_0$. -/
theorem not_isLambdaSaturated_empty_nat_aleph1 :
    ¬ @IsLambdaSaturated Language.empty ℕ Language.emptyStructure (ℵ₁ : Cardinal.{0}) := by
  let _ : Language.empty.Structure ℕ := Language.emptyStructure
  intro hsat_nat
  have huniv : (∅ : Set ℕ).Definable₁ Language.empty (Set.univ : Set ℕ) :=
    Set.definable_univ
  exact hsat_nat.mk_ne_aleph0_of_definable₁ huniv (Cardinal.mk_univ.trans Cardinal.mk_nat)

/-- Non-vacuity and proper enlargement witness: starting from $\mathbb{N}$ over
`FirstOrder.Language.empty`, `FirstOrder.Language.KappaSaturatedExtension` at $\aleph_1$ is
nontrivial, $\aleph_1$-saturated, has cardinality $\ge \aleph_1$, and strictly enlarges $\mathbb{N}$
by elements outside the image of $\mathbb{N}$. -/
theorem exists_nontrivial_definable_dichotomy_witness :
    ∃ (N : Type) (_ : Language.empty.Structure N) (_ : Nontrivial N)
      (e : @ElementaryEmbedding Language.empty ℕ N Language.emptyStructure _),
      Language.empty.IsLambdaSaturated N (ℵ₁ : Cardinal.{0}) ∧
      (ℵ₁ : Cardinal.{0}) ≤ #N ∧
      ∃ y : N, y ∉ range e := by
  let _ : Language.empty.Structure ℕ := Language.emptyStructure
  let N := @KappaSaturatedExtension Language.empty (ℵ₁ : Cardinal.{0}) ℕ Language.emptyStructure
  let e : ℕ ↪ₑ[Language.empty] N :=
    @kappaSaturatedEmbedding Language.empty (ℵ₁ : Cardinal.{0}) ℕ Language.emptyStructure
  have hsat : Language.empty.IsLambdaSaturated N (ℵ₁ : Cardinal.{0}) :=
    @isLambdaSaturated_kappaSaturatedExtension Language.empty (ℵ₁ : Cardinal.{0}) ℕ
      Language.emptyStructure
  have hXM_inf : { x : Fin 1 → ℕ | (⊤ : Language.empty.Formula (Empty ⊕ Fin 1)).Realize
      (Sum.elim Empty.elim x) }.Infinite := by
    have heq : { x : Fin 1 → ℕ | (⊤ : Language.empty.Formula (Empty ⊕ Fin 1)).Realize
        (Sum.elim Empty.elim x) } = Set.univ := by ext x; simp
    rw [heq]
    exact Set.infinite_univ
  have hXM_card : Cardinal.lift.{0} #{ x : Fin 1 → ℕ |
      (⊤ : Language.empty.Formula (Empty ⊕ Fin 1)).Realize (Sum.elim Empty.elim x) } <
      Cardinal.lift.{0} (ℵ₁ : Cardinal.{0}) := by
    have hbij : ↥{ x : Fin 1 → ℕ |
        (⊤ : Language.empty.Formula (Empty ⊕ Fin 1)).Realize (Sum.elim Empty.elim x) } ≃ ℕ :=
      { toFun := fun x ↦ x.val 0
        invFun := fun m ↦ ⟨fun _ ↦ m, by simp⟩
        left_inv := fun x ↦ Subtype.ext (funext fun i ↦ congr_arg x.val (Subsingleton.elim 0 i))
        right_inv := fun _ ↦ rfl }
    rw [Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_congr hbij, Cardinal.mk_nat]
    exact Cardinal.aleph0_lt_aleph_one
  have hcardN₁ := e.le_mk_of_infinite_definable hsat Empty.elim ⊤ hXM_inf
  obtain ⟨y, -, hy_not⟩ :=
    e.exists_notMem_image_of_infinite_definable hsat Empty.elim ⊤ hXM_inf hXM_card
  have hcardN : (ℵ₁ : Cardinal.{0}) ≤ #N := by
    have hbijN : ↥{ y : Fin 1 → N |
        (⊤ : Language.empty.Formula (Empty ⊕ Fin 1)).Realize
          (Sum.elim (e ∘ Empty.elim) y) } ≃ N :=
      { toFun := fun v ↦ v.val 0
        invFun := fun z ↦ ⟨fun _ ↦ z, by simp⟩
        left_inv := fun v ↦ Subtype.ext (funext fun i ↦ congr_arg v.val (Subsingleton.elim 0 i))
        right_inv := fun _ ↦ rfl }
    exact hcardN₁.trans_eq (Cardinal.mk_congr hbijN)
  refine ⟨N, inferInstance, e.injective.nontrivial, e, hsat, hcardN, y 0, ?_⟩
  rintro ⟨m, hm⟩
  apply hy_not
  exact ⟨fun _ ↦ m, by simp, funext fun i ↦ hm.trans (congr_arg y (Subsingleton.elim 0 i))⟩

end FirstOrder.Language

end Witnesses
