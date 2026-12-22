module

public import PaperLib.ModelTheory.Stability.MutualAlgebraicity.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Quantifier Elimination and Finite-Cover Characterization for Mutual Algebraicity

Laskowski's quantifier-elimination and finite-cover theorems for mutually algebraic formulas and
structures over an arbitrary first-order language `L`:

- **Connected-hypergraph conjunctions**
  (`PaperLib.FirstOrder.Language.Formula.isMutuallyAlgebraic_of_connected_hypergraph`): any finite
  conjunction of mutually algebraic formulas whose variable hypergraph is connected on `Fin N` is
  mutually algebraic.
- **Literal-conjunction quantifier elimination**
  (`PaperLib.FirstOrder.Language.Formula.exists_isBC_of_elim_ma_literal_conj`): eliminating an
  existential
  quantifier over a finite conjunction of mutually algebraic literals (`ψ.relabel ι` or
  `∼(ψ.relabel ι)`) into a Boolean combination of mutually algebraic formulas.
- **Laskowski's atomic criterion (Theorem 3.3)**
  (`PaperLib.FirstOrder.Language.Structure.isMutuallyAlgebraic_of_atomic`,
  `PaperLib.FirstOrder.Language.Structure.isMutuallyAlgebraic_iff_atomic`): an `L`-structure `M` is
  mutually algebraic if and only if every atomic `L[[M]]`-formula is equivalent in `M` to a Boolean
  combination of mutually algebraic formulas.
- **Derived consequences**: bounded-formula reduction, finite-or-cofinite fiber dichotomy for
  conjunctions of mutually algebraic literals
  (`PaperLib.FirstOrder.Language.Formula.ma_literal_conj_fiber_dichotomy`), and isomorphism
  invariance
  (`PaperLib.FirstOrder.Language.Structure.isMutuallyAlgebraic_of_equiv`).

## Main declarations

- `PaperLib.FirstOrder.Language.Formula.isMutuallyAlgebraic_of_connected_hypergraph`,
  `PaperLib.FirstOrder.Language.Formula.IsMutuallyAlgebraicWithBound.fiber_encard_le`
- `PaperLib.FirstOrder.Language.Formula.exists_isBC_of_elim_ma_literal_conj`,
  `PaperLib.FirstOrder.Language.Formula.exists_isBC_of_boundedFormula_of_atomic`
- `PaperLib.FirstOrder.Language.Structure.isMutuallyAlgebraic_of_atomic`,
  `PaperLib.FirstOrder.Language.Structure.isMutuallyAlgebraic_iff_atomic`
- `PaperLib.FirstOrder.Language.Formula.ma_literal_conj_fiber_dichotomy`
- `PaperLib.FirstOrder.Language.Structure.isMutuallyAlgebraic_of_equiv`,
  `PaperLib.FirstOrder.Language.Structure.isMutuallyAlgebraic_iff_of_equiv`

## References

* Patrick Lutz, James Walsh, *A theory satisfying a strong version of Tennenbaum's theorem*,
  arXiv:2309.11598 (2023) (source licensed under CC BY 4.0).
-/

public section

universe u v u' w w'

open FirstOrder FirstOrder.Language

namespace PaperLib.FirstOrder.Language

/-! ### 1. Connected-Hypergraph Conjunctions and Fiber Bounds -/

namespace Formula

section Hypergraph
variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

private lemma encard_biUnion_finset_le {α β : Type*} (s : Finset α) (f : α → Set β) :
    (⋃ a ∈ s, f a).encard ≤ ∑ a ∈ s, (f a).encard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.encard_union_le _ _).trans (add_le_add le_rfl ih)

private lemma exists_uniform_bound_of_list {N : ℕ}
    (edges : List (Σ m : ℕ, L[[M]].Formula (Fin m) × (Fin m ↪ Fin N)))
    (hMA : ∀ e ∈ edges, IsMutuallyAlgebraic M e.2.1) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ e ∈ edges, IsMutuallyAlgebraicWithBound M e.2.1 K := by
  induction edges with
  | nil => exact ⟨1, le_rfl, fun _ h ↦ by simp at h⟩
  | cons e es ih =>
    obtain ⟨K₁, hK₁, hrest⟩ := ih fun e' he' ↦ hMA e' (List.mem_cons_of_mem e he')
    obtain ⟨k₀, hk₀⟩ := hMA e List.mem_cons_self
    refine ⟨max K₁ k₀, le_trans hK₁ (le_max_left _ _), fun e' he' ↦ ?_⟩
    rcases List.mem_cons.mp he' with rfl | hmem
    · exact hk₀.mono (le_max_right _ _)
    · exact (hrest e' hmem).mono (le_max_left _ _)

/-- A finite conjunction of mutually algebraic formulas relabeled into `Fin N` whose incidence
hypergraph is connected (every proper nonempty cut `A ⊔ Aᶜ` is crossed by at least one edge) is
mutually algebraic with explicit bound `K ^ N`. -/
theorem isMutuallyAlgebraic_of_connected_hypergraph {N : ℕ}
    (edges : List (Σ m : ℕ, L[[M]].Formula (Fin m) × (Fin m ↪ Fin N)))
    (hMA : ∀ e ∈ edges, IsMutuallyAlgebraic M e.2.1)
    (hconn : ∀ A : Finset (Fin N), A.Nonempty → (Finset.univ \ A).Nonempty →
      ∃ e ∈ edges, (∃ i : Fin e.1, e.2.2 i ∈ A) ∧ (∃ j : Fin e.1, e.2.2 j ∉ A)) :
    IsMutuallyAlgebraic M
      (BoundedFormula.listInf (edges.map fun e ↦ (e.2.1.relabel ⇑e.2.2 : L[[M]].Formula (Fin N))) :
        L[[M]].Formula (Fin N)) := by
  classical
  obtain ⟨K, hK1, hK⟩ := exists_uniform_bound_of_list edges hMA
  let conjEdges : L[[M]].Formula (Fin N) :=
    BoundedFormula.listInf (edges.map fun e ↦ (e.2.1.relabel ⇑e.2.2 : L[[M]].Formula (Fin N)))
  let compFin (S : Set (Fin N)) : Finset (Fin N) :=
    @Finset.filter (Fin N) (fun v ↦ v ∉ S) (Classical.decPred _) Finset.univ
  have hmem_cf : ∀ (T : Set (Fin N)) (v : Fin N), v ∈ compFin T ↔ v ∉ T := fun T v ↦ by
    simp [compFin]
  have hstep : ∀ (d : ℕ) (S : Set (Fin N)), (compFin S).card ≤ d → S.Nonempty →
      ∀ a₀ : ↥S → M,
        ({a₁ : ↥(Sᶜ : Set (Fin N)) → M |
          conjEdges.Realize (patchTuple S a₀ a₁)}).encard ≤ (K ^ d : ℕ) := by
    intro d; induction d with
    | zero =>
      intro S hcard _ a₀
      have hsub : Subsingleton (↥(Sᶜ : Set (Fin N)) → M) := ⟨fun f g ↦ by
        ext ⟨v, hv⟩; exfalso
        have hmem : v ∈ compFin S := (hmem_cf S v).mpr hv
        rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)] at hmem; simp at hmem⟩
      have hsubS : ({a₁ : ↥(Sᶜ : Set (Fin N)) → M |
          conjEdges.Realize (patchTuple S a₀ a₁)}).Subsingleton := fun f _ g _ ↦
        @Subsingleton.elim _ hsub f g
      exact (Set.encard_le_one_iff_subsingleton.mpr hsubS).trans (by simp)
    | succ d ih =>
      intro S hcard hS a₀
      let A : Finset (Fin N) :=
        @Finset.filter (Fin N) (fun v ↦ v ∈ S) (Classical.decPred _) Finset.univ
      have hAne : A.Nonempty := by
        obtain ⟨v, hv⟩ := hS; exact ⟨v, by simp [A, hv]⟩
      have hcomp_eq : Finset.univ \ A = compFin S := by ext v; simp [A, hmem_cf]
      by_cases hem : (Finset.univ \ A).Nonempty
      · obtain ⟨e, he, ⟨i₀, hi₀⟩, ⟨j₀, hj₀⟩⟩ := hconn A hAne hem
        rcases e with ⟨m, ψ, ι⟩
        have hi₀S : ι i₀ ∈ S := by simpa [A] using hi₀
        have hj₀S : ι j₀ ∉ S := fun h ↦ hj₀ (by simp [A, h])
        let S_ι : Set (Fin m) := {i : Fin m | ι i ∈ S}
        let a₀_ι : ↥S_ι → M := fun ⟨i, hi⟩ ↦ a₀ ⟨ι i, hi⟩
        let T : Set (↥(S_ιᶜ : Set (Fin m)) → M) :=
          {b : ↥(S_ιᶜ : Set (Fin m)) → M | ψ.Realize (patchTuple S_ι a₀_ι b)}
        have hTle : T.encard ≤ K := hK ⟨m, ψ, ι⟩ he S_ι ⟨i₀, hi₀S⟩ ⟨j₀, hj₀S⟩ a₀_ι
        have hTfin : T.Finite := Set.finite_of_encard_le_coe hTle
        let S' : Set (Fin N) := S ∪ Set.range ι
        have hcard' : (compFin S').card ≤ d := by
          have hsub : compFin S' ⊂ compFin S := by
            rw [Finset.ssubset_iff_of_subset]
            · refine ⟨ι j₀, (hmem_cf S _).mpr hj₀S, fun h ↦ ?_⟩
              exact ((hmem_cf S' _).mp h) (Or.inr ⟨j₀, rfl⟩)
            · intro v hv; rw [hmem_cf] at hv ⊢; exact fun hvS ↦ hv (Or.inl hvS)
          exact Nat.le_of_lt_succ ((Finset.card_lt_card hsub).trans_le hcard)
        let Good : Set (↥(Sᶜ : Set (Fin N)) → M) :=
          {a₁ | conjEdges.Realize (patchTuple S a₀ a₁)}
        let res (a₁ : ↥(Sᶜ : Set (Fin N)) → M) : ↥(S_ιᶜ : Set (Fin m)) → M :=
          fun ⟨i, hi⟩ ↦ a₁ ⟨ι i, hi⟩
        have hres_mem : ∀ a₁ ∈ Good, res a₁ ∈ T := fun a₁ ha₁ ↦ by
          have hreal : Formula.Realize (ψ.relabel ⇑ι) (patchTuple S a₀ a₁) := by
            simp only [Good, Set.mem_ofPred_eq, conjEdges, Formula.Realize,
              BoundedFormula.realize_listInf, List.mem_map] at ha₁
            exact ha₁ _ ⟨⟨m, ψ, ι⟩, he, rfl⟩
          rw [Formula.realize_relabel] at hreal
          have hEq : patchTuple S a₀ a₁ ∘ ⇑ι = patchTuple S_ι a₀_ι (res a₁) := by
            ext i; by_cases hi : ι i ∈ S
            · simp [patchTuple_of_mem _ _ hi, patchTuple_of_mem _ _ (show i ∈ S_ι from hi), a₀_ι]
            · simp [patchTuple_of_notMem _ _ hi,
                patchTuple_of_notMem _ _ (show i ∉ S_ι from hi), res]
          change ψ.Realize (patchTuple S_ι a₀_ι (res a₁)); rwa [← hEq]
        have hGood_eq : Good ⊆ ⋃ b ∈ hTfin.toFinset, {a₁ ∈ Good | res a₁ = b} := fun a₁ ha₁ ↦
          Set.mem_iUnion₂.mpr ⟨res a₁, hTfin.mem_toFinset.mpr (hres_mem a₁ ha₁), ha₁, rfl⟩
        have hfib_le : ∀ b ∈ hTfin.toFinset, ({a₁ ∈ Good | res a₁ = b}).encard ≤ (K ^ d : ℕ) := by
          intro b _
          have hmemS' : ∀ (v : Fin N), v ∈ S' → v ∉ S → ∃ i : Fin m, ι i = v := fun v hv hvS ↦ by
            rcases hv with hv1 | ⟨i, hi⟩; exacts [False.elim (hvS hv1), ⟨i, hi⟩]
          let a₀' : ↥S' → M := fun ⟨v, hv⟩ ↦
            if hvS : v ∈ S then a₀ ⟨v, hvS⟩
            else
              let i := Classical.choose (hmemS' v hv hvS)
              b ⟨i, by change ι i ∉ S; rw [Classical.choose_spec (hmemS' v hv hvS)]; exact hvS⟩
          let restrictS' (a₁ : ↥(Sᶜ : Set (Fin N)) → M) : ↥(S'ᶜ : Set (Fin N)) → M :=
            fun ⟨v, hv⟩ ↦ a₁ ⟨v, fun hvS ↦ hv (Or.inl hvS)⟩
          have hinj_fib : Set.InjOn restrictS' {a₁ ∈ Good | res a₁ = b} := by
            rintro a₁ ⟨_, hb₁⟩ a₂ ⟨_, hb₂⟩ hEq
            ext ⟨v, hv⟩; by_cases hvS' : v ∈ S'
            · obtain ⟨i, rfl⟩ := hmemS' v hvS' hv
              exact (congrFun hb₁ ⟨i, hv⟩).trans (congrFun hb₂ ⟨i, hv⟩).symm
            · exact congrFun hEq ⟨v, hvS'⟩
          rw [← hinj_fib.encard_image]
          refine (Set.encard_mono ?_).trans (ih S' hcard' (hS.mono Set.subset_union_left) a₀')
          rintro _ ⟨a₁, ⟨ha₁G, ha₁b⟩, rfl⟩
          have hEqP : patchTuple S a₀ a₁ = patchTuple S' a₀' (restrictS' a₁) := by
            ext v; by_cases hvS : v ∈ S
            · have hvS' : v ∈ S' := Or.inl hvS
              rw [patchTuple_of_mem _ _ hvS, patchTuple_of_mem _ _ hvS']
              dsimp only [a₀']; split_ifs; rfl
            · by_cases hvS' : v ∈ S'
              · rw [patchTuple_of_notMem _ _ hvS, patchTuple_of_mem _ _ hvS']
                dsimp only [a₀']; split_ifs
                let i := Classical.choose (hmemS' v hvS' hvS)
                have hi_eq : ι i = v := Classical.choose_spec (hmemS' v hvS' hvS)
                have hbi := congrFun ha₁b ⟨i, by change ι i ∉ S; rw [hi_eq]; exact hvS⟩
                have hlhs : a₁ ⟨v, hvS⟩ = res a₁ ⟨i, by change ι i ∉ S; rw [hi_eq]; exact hvS⟩ := by
                  dsimp only [res]; congr 1; exact Subtype.ext hi_eq.symm
                rw [hlhs]; exact hbi
              · simp [patchTuple_of_notMem _ _ hvS, patchTuple_of_notMem _ _ hvS', restrictS']
          change conjEdges.Realize (patchTuple S' a₀' (restrictS' a₁)); rw [← hEqP]; exact ha₁G
        refine (Set.encard_mono hGood_eq).trans ((encard_biUnion_finset_le _ _).trans ?_)
        have hsum : ∑ b ∈ hTfin.toFinset, ({a₁ ∈ Good | res a₁ = b}).encard ≤
            ∑ _ ∈ hTfin.toFinset, ((K ^ d : ℕ) : ℕ∞) :=
          Finset.sum_le_sum fun b hb ↦ hfib_le b hb
        refine hsum.trans ?_; rw [Finset.sum_const, nsmul_eq_mul]
        have hcardN : hTfin.toFinset.card ≤ K := Nat.cast_le.mp (by
          rw [← hTfin.encard_eq_coe_toFinset_card]; exact hTle)
        calc ((hTfin.toFinset.card : ℕ∞) * ((K ^ d : ℕ) : ℕ∞))
            = ((hTfin.toFinset.card * K ^ d : ℕ) : ℕ∞) := by push_cast; rfl
          _ ≤ ((K * K ^ d : ℕ) : ℕ∞) := Nat.cast_le.mpr (Nat.mul_le_mul_right _ hcardN)
          _ = ((K ^ (d + 1) : ℕ) : ℕ∞) := by push_cast; ring
      · have hem' : (compFin S).card = 0 := Finset.card_eq_zero.mpr (by
          rw [← hcomp_eq]; rwa [Finset.not_nonempty_iff_eq_empty] at hem)
        have hsub : Subsingleton (↥(Sᶜ : Set (Fin N)) → M) := ⟨fun f g ↦ by
          ext ⟨v, hv⟩; exfalso
          have hmem : v ∈ compFin S := (hmem_cf S v).mpr hv
          rw [Finset.card_eq_zero.mp hem'] at hmem; simp at hmem⟩
        have hsubS : ({a₁ : ↥(Sᶜ : Set (Fin N)) → M |
            conjEdges.Realize (patchTuple S a₀ a₁)}).Subsingleton := fun f _ g _ ↦
          @Subsingleton.elim _ hsub f g
        exact (Set.encard_le_one_iff_subsingleton.mpr hsubS).trans
          (Nat.cast_le.mpr (Nat.one_le_pow _ _ hK1))
  exact ⟨K ^ N, fun S hS _ a₀ ↦ hstep N S ((Finset.card_le_univ _).trans (by simp)) hS a₀⟩

/-- Fixing all variables except a single distinguished coordinate in a mutually algebraic formula of
arity `m ≥ 2` leaves at most `k` solutions in that coordinate. -/
theorem IsMutuallyAlgebraicWithBound.fiber_encard_le {n m k : ℕ} {ψ : L[[M]].Formula (Fin m)}
    (hψ : IsMutuallyAlgebraicWithBound M ψ k) (hm : 2 ≤ m) (ι : Fin m ↪ Fin n ⊕ Fin 1)
    (hr : Sum.inr 0 ∈ Set.range ι) (a : Fin n → M) :
    ({y : M | ψ.Realize (Sum.elim a (fun _ ↦ y) ∘ ⇑ι)}).encard ≤ k := by
  obtain ⟨r₀, hr₀⟩ := hr
  let S : Set (Fin m) := {i : Fin m | ι i ≠ Sum.inr 0}
  have hr₀_not : r₀ ∉ S := fun h ↦ h hr₀
  have hS_ne : S.Nonempty := by
    let j₀ : Fin m := if r₀ = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hj₀ : j₀ ≠ r₀ := by
      dsimp only [j₀]; split_ifs with h
      · exact fun heq ↦ absurd (Fin.mk.inj (heq.trans h)) (by decide)
      · exact Ne.symm h
    exact ⟨j₀, fun h ↦ hj₀ (ι.injective (h.trans hr₀.symm))⟩
  have hιS : ∀ i ∈ S, ∃ j : Fin n, ι i = Sum.inl j := fun i hi ↦ by
    cases h : ι i with
    | inl j => exact ⟨j, rfl⟩
    | inr r => rw [Fin.eq_zero r] at h; exact False.elim (hi h)
  let a₀ : ↥S → M := fun ⟨i, hi⟩ ↦ a (Classical.choose (hιS i hi))
  let injY : M → (↥(Sᶜ : Set (Fin m)) → M) := fun y _ ↦ y
  have hinj : Function.Injective injY := fun _ _ h ↦ congrFun h ⟨r₀, hr₀_not⟩
  rw [← hinj.encard_image]
  refine (Set.encard_mono ?_).trans (hψ S hS_ne ⟨r₀, hr₀_not⟩ a₀)
  rintro _ ⟨y, hy, rfl⟩
  have hEq : Sum.elim a (fun _ ↦ y) ∘ ⇑ι = patchTuple S a₀ (injY y) := by
    ext i; by_cases hi : i ∈ S
    · rw [Function.comp_apply, patchTuple_of_mem _ _ hi]; dsimp only [a₀]
      nth_rw 1 [Classical.choose_spec (hιS i hi)]; rfl
    · have hi_eq : ι i = Sum.inr 0 := by_contra fun hne ↦ hi hne
      rw [Function.comp_apply, hi_eq, Sum.elim_inr, patchTuple_of_notMem _ _ hi]
  change ψ.Realize (patchTuple S a₀ (injY y)); rwa [← hEq]

end Hypergraph

/-! ### 2. Literal-Conjunction Quantifier Elimination (Theorem 3.3 Core) -/

section QuantifierElimination
variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

private def extractInl {n : ℕ} : ∀ x : Fin n ⊕ Fin 1, x ≠ Sum.inr 0 → Fin n
  | Sum.inl j, _ => j
  | Sum.inr r, h => False.elim (h (congrArg Sum.inr (Fin.eq_zero r)))

private lemma extractInl_inl {n : ℕ} {x : Fin n ⊕ Fin 1} (hx : x ≠ Sum.inr 0) :
    (Sum.inl (extractInl x hx) : Fin n ⊕ Fin 1) = x := by
  rcases x with j | r
  · rfl
  · exfalso; exact hx (congrArg Sum.inr (Fin.eq_zero r))

private lemma extractInl_inj {n : ℕ} {x₁ x₂ : Fin n ⊕ Fin 1}
    (hx₁ : x₁ ≠ Sum.inr 0) (hx₂ : x₂ ≠ Sum.inr 0)
    (h : extractInl x₁ hx₁ = extractInl x₂ hx₂) : x₁ = x₂ := by
  rw [← extractInl_inl hx₁, ← extractInl_inl hx₂, h]

private lemma subst_const_edge_isBC {n : ℕ}
    (e : Σ m : ℕ, L[[M]].Formula (Fin m) × (Fin m ↪ Fin n ⊕ Fin 1))
    (hMA : IsMutuallyAlgebraic M e.2.1) (hr : Sum.inr 0 ∈ Set.range e.2.2) (y₀ : M) :
    ∃ χ : L[[M]].Formula (Fin n),
      (∀ a : Fin n → M, χ.Realize a ↔ e.2.1.Realize (Sum.elim a (fun _ ↦ y₀) ∘ ⇑e.2.2)) ∧
      IsBooleanCombinationOfMutuallyAlgebraic M χ := by
  classical
  rcases e with ⟨m, ψ, ι⟩; obtain ⟨r₀, hr₀⟩ := hr
  let S : Finset (Fin m) := Finset.univ.erase r₀
  let eS : ↥S ≃ Fin S.card := S.equivFin
  let toSum (i : Fin m) : Fin S.card ⊕ Fin 1 :=
    if hi : i = r₀ then Sum.inr 0
    else Sum.inl (eS ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩)
  let ofSum : Fin S.card ⊕ Fin 1 → Fin m := Sum.elim (fun j ↦ (eS.symm j).val) (fun _ ↦ r₀)
  let e₁ : Fin m ≃ Fin S.card ⊕ Fin 1 :=
    { toFun := toSum, invFun := ofSum
      left_inv := fun i ↦ by dsimp only [toSum, ofSum]; split_ifs with hi; exacts [hi.symm, by simp]
      right_inv := fun u ↦ by
        rcases u with j | r
        · have hne : (eS.symm j).val ≠ r₀ := (Finset.mem_erase.mp (eS.symm j).property).1
          dsimp only [toSum, ofSum]; split_ifs with h; exacts [absurd h hne, by simp]
        · rw [Fin.eq_zero r]; dsimp only [toSum, ofSum]; simp }
  let ψ₁ : L[[M]].Formula (Fin S.card ⊕ Fin 1) := ψ.relabel e₁
  have hψ₁ : IsMutuallyAlgebraic M ψ₁ := (isMutuallyAlgebraic_relabel_equiv e₁ ψ).mpr hMA
  let ψ₂ : L[[M]].Formula (Fin S.card) :=
    ψ₁.subst (Sum.elim Term.var fun (_ : Fin 1) ↦ (L.con y₀).term)
  have hψ₂ : IsMutuallyAlgebraic M ψ₂ := hψ₁.subst_sum_const (fun _ ↦ y₀)
  have hne_inr : ∀ j : Fin S.card, ι (eS.symm j).val ≠ Sum.inr 0 := fun j h ↦
    (Finset.mem_erase.mp (eS.symm j).property).1 (ι.injective (h.trans hr₀.symm))
  let ι' : Fin S.card ↪ Fin n :=
    { toFun := fun j ↦ extractInl (ι (eS.symm j).val) (hne_inr j)
      inj' := fun j₁ j₂ hEq ↦ eS.symm.injective (Subtype.ext (ι.injective
        (extractInl_inj (hne_inr j₁) (hne_inr j₂) hEq))) }
  have hι'_eq : ∀ j : Fin S.card, (Sum.inl (ι' j) : Fin n ⊕ Fin 1) = ι (eS.symm j).val := fun j ↦
    extractInl_inl (hne_inr j)
  refine ⟨ψ₂.relabel ι', fun a ↦ ?_,
    IsBooleanCombinationOfMutuallyAlgebraic.of_relabel hψ₂ ι'⟩
  rw [Formula.realize_relabel]
  change Formula.Realize (ψ₁.subst (Sum.elim Term.var fun (_ : Fin 1) ↦ (L.con y₀).term))
    (a ∘ ⇑ι') ↔ _
  rw [Formula.Realize, BoundedFormula.realize_subst]
  have hsub : (fun u : Fin S.card ⊕ Fin 1 ↦
        Term.realize (a ∘ ⇑ι') (Sum.elim Term.var (fun (_ : Fin 1) ↦ (L.con y₀).term) u)) =
      Sum.elim (a ∘ ⇑ι') (fun (_ : Fin 1) ↦ y₀) := by
    ext u; rcases u with j | r <;> [simp; (simp [Constants.term, Language.con]; rfl)]
  change ψ₁.Realize (fun u ↦ _) ↔ _; rw [hsub]; dsimp only [ψ₁]; rw [Formula.realize_relabel]
  have hEq : Sum.elim (a ∘ ⇑ι') (fun _ ↦ y₀) ∘ ⇑e₁ = Sum.elim a (fun _ ↦ y₀) ∘ ⇑ι := by
    ext i; dsimp only [Function.comp_apply, e₁]
    change Sum.elim (a ∘ ⇑ι') (fun _ ↦ y₀) (toSum i) = _
    dsimp only [toSum]; split_ifs with hi
    · rw [hi, hr₀]; rfl
    · have h1 := hι'_eq (eS ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩)
      simp only [eS.symm_apply_apply] at h1
      rw [Sum.elim_inl, Function.comp_apply]
      have h2 : Sum.elim a (fun _ ↦ y₀) (Sum.inl (ι' (eS ⟨i, _⟩))) =
          Sum.elim a (fun _ ↦ y₀) (ι i) :=
        congrArg (Sum.elim a fun _ ↦ y₀) h1
      simpa using h2
  rw [hEq]

private lemma encard_ge_iff_exists_injective {α : Type*} (S : Set α) (s : ℕ) :
    (s : ℕ∞) ≤ S.encard ↔ ∃ ys : Fin s → α, Function.Injective ys ∧ ∀ u : Fin s, ys u ∈ S := by
  constructor
  · intro hs; rcases S.finite_or_infinite with hfin | hinf
    · have hle : s ≤ hfin.toFinset.card := by
        rw [← Nat.cast_le (α := ℕ∞), ← hfin.encard_eq_coe_toFinset_card]; exact hs
      obtain ⟨f⟩ := (Function.Embedding.nonempty_of_card_le (by simpa using hle) :
        Nonempty (Fin s ↪ ↥hfin.toFinset))
      exact ⟨fun u ↦ (f u).val, fun _ _ h ↦ f.injective (Subtype.ext h),
        fun u ↦ hfin.mem_toFinset.mp (f u).property⟩
    · obtain ⟨t, htS, hcard⟩ := hinf.exists_subset_card_eq s
      let e := (Fintype.equivFinOfCardEq (by simp [hcard]) : ↥t ≃ Fin s).symm
      exact ⟨fun u ↦ (e u).val, fun _ _ h ↦ e.injective (Subtype.ext h), fun u ↦ htS (e u).property⟩
  · rintro ⟨ys, hinj, hmem⟩
    have hcard : (s : ℕ∞) = (Set.range ys).encard := by
      rw [← Set.image_univ, hinj.encard_image]; simp
    rw [hcard]; exact Set.encard_mono (Set.range_subset_iff.mpr hmem)

private lemma exists_hasAtLeast_isBC {n s : ℕ} (hs : 1 ≤ s)
    (anchor : Σ m : ℕ, L[[M]].Formula (Fin m) × (Fin m ↪ Fin n ⊕ Fin 1))
    (hanch_m : 2 ≤ anchor.1) (hanch_r : Sum.inr 0 ∈ Set.range anchor.2.2)
    (edgeList : Fin s → List (Σ m : ℕ, L[[M]].Formula (Fin m) × (Fin m ↪ Fin n ⊕ Fin 1)))
    (hMA : ∀ u : Fin s, ∀ e ∈ edgeList u, IsMutuallyAlgebraic M e.2.1)
    (hr : ∀ u : Fin s, ∀ e ∈ edgeList u, Sum.inr 0 ∈ Set.range e.2.2)
    (hanch_mem : ∀ u : Fin s, anchor ∈ edgeList u) :
    ∃ χ : L[[M]].Formula (Fin n),
      (∀ a : Fin n → M, χ.Realize a ↔
        ∃ ys : Fin s → M, Function.Injective ys ∧
          ∀ (u : Fin s), ∀ e ∈ edgeList u, e.2.1.Realize (Sum.elim a (fun _ ↦ ys u) ∘ ⇑e.2.2)) ∧
      IsBooleanCombinationOfMutuallyAlgebraic M χ := by
  classical
  let U : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦
    ∃ u : Fin s, ∃ e ∈ edgeList u, Sum.inl x ∈ Set.range e.2.2
  let eU : ↥U ≃ Fin U.card := U.equivFin
  obtain ⟨x₀, hx₀U, i₀_anch, hi₀_anch⟩ :
      ∃ x₀ : Fin n, x₀ ∈ U ∧ ∃ i₀ : Fin anchor.1, anchor.2.2 i₀ = Sum.inl x₀ := by
    obtain ⟨r₀, hr₀⟩ := hanch_r
    let i₀ : Fin anchor.1 := if r₀ = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hi₀ : i₀ ≠ r₀ := by
      dsimp only [i₀]; split_ifs with h
      · exact fun heq ↦ absurd (Fin.mk.inj (heq.trans h)) (by decide)
      · exact Ne.symm h
    have hne : anchor.2.2 i₀ ≠ Sum.inr 0 := fun h ↦ hi₀ (anchor.2.2.injective (h.trans hr₀.symm))
    cases hval : anchor.2.2 i₀ with
    | inr r => rw [Fin.eq_zero r] at hval; exact False.elim (hne hval)
    | inl x₀ =>
      let u₀ : Fin s := ⟨0, by omega⟩
      exact ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₀, anchor, hanch_mem u₀, i₀, hval⟩,
        i₀, hval⟩
  let embedVal (u : Fin s) (e : Σ m : ℕ, L[[M]].Formula (Fin m) × (Fin m ↪ Fin n ⊕ Fin 1))
      (he : e ∈ edgeList u) : Fin e.1 → Fin U.card ⊕ Fin s := fun i ↦
    match h : e.2.2 i with
    | Sum.inl x => Sum.inl (eU ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, e, he, i, h⟩⟩)
    | Sum.inr _ => Sum.inr u
  have hembed_inl : ∀ u e he i x, e.2.2 i = Sum.inl x →
      ∃ hx : x ∈ U, embedVal u e he i = Sum.inl (eU ⟨x, hx⟩) := fun u e he i x hi ↦ by
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, e, he, i, hi⟩, ?_⟩
    dsimp only [embedVal]; split
    · rename_i x' hx'; have := Sum.inl.inj (hi.symm.trans hx'); subst this; rfl
    · rename_i hx'; exact absurd (hi.symm.trans hx') (by simp)
  have hembed_inr : ∀ u e he i r, e.2.2 i = Sum.inr r →
      embedVal u e he i = Sum.inr u := fun u e he i r hi ↦ by
    dsimp only [embedVal]; split
    · rename_i hx'; exact absurd (hi.symm.trans hx') (by simp)
    · rfl
  let embedEdge (u : Fin s) (e : Σ m : ℕ, L[[M]].Formula (Fin m) × (Fin m ↪ Fin n ⊕ Fin 1))
      (he : e ∈ edgeList u) : Σ m : ℕ, L[[M]].Formula (Fin m) × (Fin m ↪ Fin (U.card + s)) :=
    ⟨e.1, e.2.1,
      { toFun := fun i ↦ finSumFinEquiv (embedVal u e he i)
        inj' := fun i₁ i₂ hEq ↦ by
          have hEq' := finSumFinEquiv.injective hEq
          cases h₁ : e.2.2 i₁ with
          | inl x₁ =>
            obtain ⟨_, heq₁⟩ := hembed_inl u e he i₁ x₁ h₁
            cases h₂ : e.2.2 i₂ with
            | inl x₂ =>
              obtain ⟨_, heq₂⟩ := hembed_inl u e he i₂ x₂ h₂
              rw [heq₁, heq₂] at hEq'
              apply e.2.2.injective; rw [h₁, h₂]
              exact congrArg Sum.inl (congrArg Subtype.val (eU.injective (Sum.inl.inj hEq')))
            | inr r₂ => rw [heq₁, hembed_inr u e he i₂ r₂ h₂] at hEq'; simp at hEq'
          | inr r₁ =>
            rw [hembed_inr u e he i₁ r₁ h₁] at hEq'
            cases h₂ : e.2.2 i₂ with
            | inl x₂ =>
              obtain ⟨_, heq₂⟩ := hembed_inl u e he i₂ x₂ h₂; rw [heq₂] at hEq'; simp at hEq'
            | inr r₂ =>
              apply e.2.2.injective; rw [h₁, h₂]
              exact congrArg Sum.inr ((Fin.eq_zero r₁).trans (Fin.eq_zero r₂).symm) }⟩
  let allEdges : List (Σ m : ℕ, L[[M]].Formula (Fin m) × (Fin m ↪ Fin (U.card + s))) :=
    (List.finRange s).flatMap fun u ↦ (edgeList u).attach.map fun ⟨e, he⟩ ↦ embedEdge u e he
  have hEdgesMA : ∀ e' ∈ allEdges, IsMutuallyAlgebraic M e'.2.1 := by
    intro e' he'
    simp only [allEdges, List.mem_flatMap, List.mem_map, List.mem_attach, true_and,
      Subtype.exists] at he'
    rcases he' with ⟨u, _, e, he, rfl⟩; exact hMA u e he
  have hconn : ∀ A : Finset (Fin (U.card + s)), A.Nonempty → (Finset.univ \ A).Nonempty →
      ∃ e' ∈ allEdges, (∃ i : Fin e'.1, e'.2.2 i ∈ A) ∧ (∃ j : Fin e'.1, e'.2.2 j ∉ A) := by
    intro A hAne hAc
    let yPt (u : Fin s) : Fin (U.card + s) := finSumFinEquiv (Sum.inr u)
    have hA_of_x : ∀ x : Fin n, ∀ hx : x ∈ U, ∃ u e he,
        ∃ i : Fin e.1, (embedEdge u e he).2.2 i = finSumFinEquiv (Sum.inl (eU ⟨x, hx⟩)) := by
      intro x hx; obtain ⟨_, u, e, he, i, hi⟩ := Finset.mem_filter.mp hx
      obtain ⟨hx', heq⟩ := hembed_inl u e he i x hi
      refine ⟨u, e, he, i, ?_⟩; change finSumFinEquiv (embedVal u e he i) = _; rw [heq]
    by_cases hAllY : ∀ u : Fin s, yPt u ∈ A
    · obtain ⟨w, hw⟩ := hAc; rw [Finset.mem_sdiff] at hw
      cases hsw : finSumFinEquiv.symm w with
      | inl k =>
        have hw_eq : w = finSumFinEquiv (Sum.inl k) := by rw [← hsw]; simp
        obtain ⟨u, e, he, i, hi⟩ := hA_of_x (eU.symm k).val (eU.symm k).property
        obtain ⟨r₀, hr₀⟩ := hr u e he
        have hj : (embedEdge u e he).2.2 r₀ = yPt u := by
          change finSumFinEquiv (embedVal u e he r₀) = yPt u
          rw [hembed_inr u e he r₀ 0 hr₀]
        refine ⟨embedEdge u e he, List.mem_flatMap.mpr ⟨u, List.mem_finRange u,
          List.mem_map.mpr ⟨⟨e, he⟩, List.mem_attach _ _, rfl⟩⟩,
          ⟨r₀, by rw [hj]; exact hAllY u⟩, ⟨i, by rw [hi]; simpa [hw_eq] using hw.2⟩⟩
      | inr u =>
        exfalso
        have hw_eq : w = yPt u := by dsimp only [yPt]; rw [← hsw]; simp
        rw [hw_eq] at hw; exact hw.2 (hAllY u)
    · by_cases hNoY : ∀ u : Fin s, yPt u ∉ A
      · obtain ⟨w, hw⟩ := hAne
        cases hsw : finSumFinEquiv.symm w with
        | inl k =>
          have hw_eq : w = finSumFinEquiv (Sum.inl k) := by rw [← hsw]; simp
          obtain ⟨u, e, he, i, hi⟩ := hA_of_x (eU.symm k).val (eU.symm k).property
          obtain ⟨r₀, hr₀⟩ := hr u e he
          have hj : (embedEdge u e he).2.2 r₀ = yPt u := by
            change finSumFinEquiv (embedVal u e he r₀) = yPt u
            rw [hembed_inr u e he r₀ 0 hr₀]
          refine ⟨embedEdge u e he, List.mem_flatMap.mpr ⟨u, List.mem_finRange u,
            List.mem_map.mpr ⟨⟨e, he⟩, List.mem_attach _ _, rfl⟩⟩,
            ⟨i, by rw [hi]; simpa [hw_eq] using hw⟩, ⟨r₀, by rw [hj]; exact hNoY u⟩⟩
        | inr u =>
          exfalso
          have hw_eq : w = yPt u := by dsimp only [yPt]; rw [← hsw]; simp
          rw [hw_eq] at hw; exact hNoY u hw
      · push Not at hAllY hNoY
        obtain ⟨uOut, huOut⟩ := hAllY; obtain ⟨uIn, huIn⟩ := hNoY
        let x₀Pt : Fin (U.card + s) := finSumFinEquiv (Sum.inl (eU ⟨x₀, hx₀U⟩))
        obtain ⟨r₀, hr₀⟩ := hanch_r
        have hx₀_edge : ∀ u : Fin s,
            (embedEdge u anchor (hanch_mem u)).2.2 i₀_anch = x₀Pt := fun u ↦ by
          obtain ⟨_, heq⟩ := hembed_inl u anchor (hanch_mem u) i₀_anch x₀ hi₀_anch
          change finSumFinEquiv (embedVal u anchor (hanch_mem u) i₀_anch) = x₀Pt; rw [heq]
        have hy_edge : ∀ u : Fin s,
            (embedEdge u anchor (hanch_mem u)).2.2 r₀ = yPt u := fun u ↦ by
          change finSumFinEquiv (embedVal u anchor (hanch_mem u) r₀) = yPt u
          rw [hembed_inr u anchor (hanch_mem u) r₀ 0 hr₀]
        by_cases hx₀A : x₀Pt ∈ A
        · refine ⟨embedEdge uOut anchor (hanch_mem uOut),
            List.mem_flatMap.mpr ⟨uOut, List.mem_finRange uOut,
              List.mem_map.mpr ⟨⟨anchor, hanch_mem uOut⟩, List.mem_attach _ _, rfl⟩⟩,
            ⟨i₀_anch, by rw [hx₀_edge]; exact hx₀A⟩, ⟨r₀, by rw [hy_edge]; exact huOut⟩⟩
        · refine ⟨embedEdge uIn anchor (hanch_mem uIn),
            List.mem_flatMap.mpr ⟨uIn, List.mem_finRange uIn,
              List.mem_map.mpr ⟨⟨anchor, hanch_mem uIn⟩, List.mem_attach _ _, rfl⟩⟩,
            ⟨r₀, by rw [hy_edge]; exact huIn⟩, ⟨i₀_anch, by rw [hx₀_edge]; exact hx₀A⟩⟩
  let conjAll : L[[M]].Formula (Fin (U.card + s)) :=
    BoundedFormula.listInf (allEdges.map fun e' ↦ (e'.2.1.relabel ⇑e'.2.2 : L[[M]].Formula _))
  have hConjMA : IsMutuallyAlgebraic M conjAll :=
    isMutuallyAlgebraic_of_connected_hypergraph allEdges hEdgesMA hconn
  let Φsum : L[[M]].Formula (Fin U.card ⊕ Fin s) := conjAll.relabel ⇑finSumFinEquiv.symm
  have hΦsumMA : IsMutuallyAlgebraic M Φsum :=
    (isMutuallyAlgebraic_relabel_equiv finSumFinEquiv.symm conjAll).mpr hConjMA
  let distinctPairs : List (Fin s × Fin s) :=
    ((List.finRange s).product (List.finRange s)).filter fun p ↦ p.1 ≠ p.2
  let distinctYs : L[[M]].Formula (Fin U.card ⊕ Fin s) := BoundedFormula.listInf
    (distinctPairs.map fun p ↦ ∼((Term.var (Sum.inr p.1)).equal (Term.var (Sum.inr p.2))))
  let Φex : L[[M]].Formula (Fin U.card) := (Φsum ⊓ distinctYs).iExs (Fin s)
  have hΦexMA : IsMutuallyAlgebraic M Φex := (hΦsumMA.inf_left distinctYs).iExs
  let ι_U : Fin U.card ↪ Fin n :=
    ⟨fun j ↦ (eU.symm j).val, fun _ _ h ↦ eU.symm.injective (Subtype.ext h)⟩
  refine ⟨Φex.relabel ι_U, fun a ↦ ?_,
    IsBooleanCombinationOfMutuallyAlgebraic.of_relabel hΦexMA ι_U⟩
  rw [Formula.realize_relabel]
  change Formula.Realize ((Φsum ⊓ distinctYs).iExs (Fin s)) (a ∘ ⇑ι_U) ↔ _
  rw [Formula.realize_iExs]
  have hdist : ∀ (ys : Fin s → M),
      distinctYs.Realize (Sum.elim (a ∘ ⇑ι_U) ys) ↔ Function.Injective ys := fun ys ↦ by
    dsimp only [distinctYs]; rw [Formula.Realize, BoundedFormula.realize_listInf]
    simp only [List.mem_map]
    constructor
    · intro h u v huv; by_contra hne
      have hmem : (u, v) ∈ distinctPairs := List.mem_filter.mpr
        ⟨List.mem_product.mpr ⟨List.mem_finRange u, List.mem_finRange v⟩, by simpa using hne⟩
      have h1 := h _ ⟨(u, v), hmem, rfl⟩
      rw [BoundedFormula.realize_not] at h1
      simp only [Term.equal, BoundedFormula.realize_bdEqual] at h1
      exact h1 huv
    · rintro hinj _ ⟨p, hp, rfl⟩
      have hne : p.1 ≠ p.2 := by simpa [distinctPairs] using (List.mem_filter.mp hp).2
      rw [BoundedFormula.realize_not]
      simp only [Term.equal, BoundedFormula.realize_bdEqual]
      exact fun huv ↦ hne (hinj huv)
  have hΦeq : ∀ (ys : Fin s → M),
      Φsum.Realize (Sum.elim (a ∘ ⇑ι_U) ys) ↔
        ∀ (u : Fin s), ∀ e ∈ edgeList u,
          e.2.1.Realize (Sum.elim a (fun _ ↦ ys u) ∘ ⇑e.2.2) := fun ys ↦ by
    dsimp only [Φsum, conjAll]; rw [Formula.realize_relabel]
    simp only [Formula.Realize, BoundedFormula.realize_listInf, List.mem_map, allEdges,
      List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
    have hcomp_edge : ∀ (u : Fin s) (e : Σ m : ℕ, L[[M]].Formula (Fin m) × (Fin m ↪ Fin n ⊕ Fin 1))
        (he : e ∈ edgeList u),
        (Sum.elim (a ∘ ⇑ι_U) ys ∘ ⇑finSumFinEquiv.symm) ∘ ⇑(embedEdge u e he).2.2 =
          Sum.elim a (fun _ ↦ ys u) ∘ ⇑e.2.2 := fun u e he ↦ by
      ext i
      change Sum.elim (a ∘ ⇑ι_U) ys (finSumFinEquiv.symm (finSumFinEquiv (embedVal u e he i))) =
        Sum.elim a (fun _ ↦ ys u) (e.2.2 i)
      rw [finSumFinEquiv.symm_apply_apply]
      cases h : e.2.2 i with
      | inl x =>
        obtain ⟨_, heq⟩ := hembed_inl u e he i x h; rw [heq]
        change a (eU.symm (eU ⟨x, _⟩)).val = a x; simp
      | inr r => rw [hembed_inr u e he i r h]; simp only [Sum.elim_inr]
    constructor
    · intro h u e he
      have h1 := h _ ⟨embedEdge u e he, ⟨u, List.mem_finRange u, e, he, rfl⟩, rfl⟩
      change Formula.Realize (e.2.1.relabel (embedEdge u e he).2.2)
        (Sum.elim (a ∘ ⇑ι_U) ys ∘ ⇑finSumFinEquiv.symm) at h1
      rw [Formula.realize_relabel, hcomp_edge u e he] at h1; exact h1
    · rintro h _ ⟨e', ⟨u, _, e, he, rfl⟩, rfl⟩
      change Formula.Realize (e.2.1.relabel (embedEdge u e he).2.2)
        (Sum.elim (a ∘ ⇑ι_U) ys ∘ ⇑finSumFinEquiv.symm)
      rw [Formula.realize_relabel, hcomp_edge u e he]; exact h u e he
  refine ⟨fun ⟨ys, hys⟩ ↦ ⟨ys, (hdist ys).mp (BoundedFormula.realize_inf.mp hys).2,
    (hΦeq ys).mp (BoundedFormula.realize_inf.mp hys).1⟩,
    fun ⟨ys, hinj, hsat⟩ ↦ ⟨ys, BoundedFormula.realize_inf.mpr
      ⟨(hΦeq ys).mpr hsat, (hdist ys).mpr hinj⟩⟩⟩

private lemma split_ma_lits {n : ℕ} (lits : List (L[[M]].Formula (Fin n ⊕ Fin 1)))
    (hlits : ∀ lit ∈ lits,
      ∃ (m : ℕ) (ψ : L[[M]].Formula (Fin m)) (ι : Fin m ↪ Fin n ⊕ Fin 1),
        IsMutuallyAlgebraic M ψ ∧ (lit = ψ.relabel ι ∨ lit = ∼(ψ.relabel ι))) :
    ∃ (freePart : L[[M]].Formula (Fin n)) (unaryConj : L[[M]].Formula (Fin 1))
      (posEdges negEdges : List (Σ m : ℕ, L[[M]].Formula (Fin m) × (Fin m ↪ Fin n ⊕ Fin 1))),
      IsBooleanCombinationOfMutuallyAlgebraic M freePart ∧
      (∀ e ∈ posEdges, IsMutuallyAlgebraic M e.2.1 ∧ 2 ≤ e.1 ∧ Sum.inr 0 ∈ Set.range e.2.2) ∧
      (∀ e ∈ negEdges, IsMutuallyAlgebraic M e.2.1 ∧ 2 ≤ e.1 ∧ Sum.inr 0 ∈ Set.range e.2.2) ∧
      ∀ (a : Fin n → M) (y : M),
        Formula.Realize (BoundedFormula.listInf lits) (Sum.elim a fun _ ↦ y) ↔
          freePart.Realize a ∧ unaryConj.Realize (fun _ ↦ y) ∧
            (∀ e ∈ posEdges, e.2.1.Realize (Sum.elim a (fun _ ↦ y) ∘ ⇑e.2.2)) ∧
            (∀ e ∈ negEdges, ¬ e.2.1.Realize (Sum.elim a (fun _ ↦ y) ∘ ⇑e.2.2)) := by
  classical
  induction lits with
  | nil =>
    exact ⟨⊤, ⊤, [], [], IsBooleanCombinationOfMutuallyAlgebraic.top,
      fun _ h ↦ by simp at h, fun _ h ↦ by simp at h, fun _ _ ↦ by simp [Formula.Realize]⟩
  | cons lit rest ih =>
    obtain ⟨fR, uR, pR, nR, hfR, hpR, hnR, hR⟩ := ih fun l hl ↦ hlits l (List.mem_cons_of_mem _ hl)
    obtain ⟨m, ψ, ι, hψ, hlit⟩ := hlits lit List.mem_cons_self
    by_cases hr : Sum.inr 0 ∈ Set.range ι
    · cases m with
      | zero => exact False.elim (by obtain ⟨r, _⟩ := hr; exact r.elim0)
      | succ m₁ =>
        cases m₁ with
        | zero =>
          have hι0 : ∀ (a : Fin n → M) (y : M),
              Sum.elim a (fun _ ↦ y) ∘ ⇑ι = fun _ ↦ y := fun a y ↦ by
            obtain ⟨r, hr0⟩ := hr; ext i; rw [Fin.eq_zero i, Fin.eq_zero r] at *; simp [hr0]
          rcases hlit with rfl | rfl
          · refine ⟨fR, ψ ⊓ uR, pR, nR, hfR, hpR, hnR, fun a y ↦ ?_⟩
            have hcons : Formula.Realize (BoundedFormula.listInf (ψ.relabel ⇑ι :: rest))
                (Sum.elim a fun _ ↦ y) ↔ (ψ.relabel ⇑ι).Realize (Sum.elim a fun _ ↦ y) ∧
                  Formula.Realize (BoundedFormula.listInf rest) (Sum.elim a fun _ ↦ y) := by
              simp [Formula.Realize, BoundedFormula.realize_listInf]
            rw [hcons, Formula.realize_relabel, hι0 a y, hR a y]
            have hinf : (ψ ⊓ uR).Realize (fun _ ↦ y) ↔
                ψ.Realize (fun _ ↦ y) ∧ uR.Realize (fun _ ↦ y) := BoundedFormula.realize_inf
            rw [hinf]; exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h2, ⟨h1, h3⟩, h4, h5⟩,
              fun ⟨h2, ⟨h1, h3⟩, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩
          · refine ⟨fR, (∼ψ) ⊓ uR, pR, nR, hfR, hpR, hnR, fun a y ↦ ?_⟩
            have hcons : Formula.Realize (BoundedFormula.listInf (∼(ψ.relabel ⇑ι) :: rest))
                (Sum.elim a fun _ ↦ y) ↔ ¬ (ψ.relabel ⇑ι).Realize (Sum.elim a fun _ ↦ y) ∧
                  Formula.Realize (BoundedFormula.listInf rest) (Sum.elim a fun _ ↦ y) := by
              simp [Formula.Realize, BoundedFormula.realize_listInf]
            rw [hcons, Formula.realize_relabel, hι0 a y, hR a y]
            have hinf : Formula.Realize ((∼ψ) ⊓ uR) (fun _ ↦ y) ↔
                (¬ ψ.Realize (fun _ ↦ y)) ∧ uR.Realize (fun _ ↦ y) := by
              rw [Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_not]; rfl
            rw [hinf]; exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h2, ⟨h1, h3⟩, h4, h5⟩,
              fun ⟨h2, ⟨h1, h3⟩, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩
        | succ m' =>
          let edge : Σ k : ℕ, L[[M]].Formula (Fin k) × (Fin k ↪ Fin n ⊕ Fin 1) := ⟨m' + 2, ψ, ι⟩
          rcases hlit with rfl | rfl
          · refine ⟨fR, uR, edge :: pR, nR, hfR, fun e he ↦ ?_, hnR, fun a y ↦ ?_⟩
            · rcases List.mem_cons.mp he with rfl | he'
              · exact ⟨hψ, by dsimp only [edge]; omega, hr⟩
              · exact hpR e he'
            · have hcons : Formula.Realize (BoundedFormula.listInf (ψ.relabel ⇑ι :: rest))
                  (Sum.elim a fun _ ↦ y) ↔ (ψ.relabel ⇑ι).Realize (Sum.elim a fun _ ↦ y) ∧
                    Formula.Realize (BoundedFormula.listInf rest) (Sum.elim a fun _ ↦ y) := by
                simp [Formula.Realize, BoundedFormula.realize_listInf]
              rw [hcons, Formula.realize_relabel, hR a y]
              simp only [List.mem_cons, forall_eq_or_imp]
              exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h2, h3, ⟨h1, h4⟩, h5⟩,
                fun ⟨h2, h3, ⟨h1, h4⟩, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩
          · refine ⟨fR, uR, pR, edge :: nR, hfR, hpR, fun e he ↦ ?_, fun a y ↦ ?_⟩
            · rcases List.mem_cons.mp he with rfl | he'
              · exact ⟨hψ, by dsimp only [edge]; omega, hr⟩
              · exact hnR e he'
            · have hcons : Formula.Realize (BoundedFormula.listInf (∼(ψ.relabel ⇑ι) :: rest))
                  (Sum.elim a fun _ ↦ y) ↔ ¬ (ψ.relabel ⇑ι).Realize (Sum.elim a fun _ ↦ y) ∧
                    Formula.Realize (BoundedFormula.listInf rest) (Sum.elim a fun _ ↦ y) := by
                simp [Formula.Realize, BoundedFormula.realize_listInf]
              rw [hcons, Formula.realize_relabel, hR a y]
              simp only [List.mem_cons, forall_eq_or_imp]
              exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h2, h3, h4, ⟨h1, h5⟩⟩,
                fun ⟨h2, h3, h4, ⟨h1, h5⟩⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩
    · have hne : ∀ i : Fin m, ι i ≠ Sum.inr 0 := fun i h ↦ hr ⟨i, h⟩
      let ι' : Fin m ↪ Fin n :=
        { toFun := fun i ↦ extractInl (ι i) (hne i)
          inj' := fun i₁ i₂ hEq ↦ ι.injective (extractInl_inj (hne i₁) (hne i₂) hEq) }
      have hιeq : ∀ (a : Fin n → M) (y : M), Sum.elim a (fun _ ↦ y) ∘ ⇑ι = a ∘ ⇑ι' := fun a y ↦ by
        ext i; dsimp only [Function.comp_apply]
        rw [← extractInl_inl (hne i)]; rfl
      rcases hlit with rfl | rfl
      · refine ⟨(ψ.relabel ι') ⊓ fR, uR, pR, nR,
          (IsBooleanCombinationOfMutuallyAlgebraic.of_relabel hψ ι').inf hfR,
          hpR, hnR, fun a y ↦ ?_⟩
        have hcons : Formula.Realize (BoundedFormula.listInf (ψ.relabel ⇑ι :: rest))
            (Sum.elim a fun _ ↦ y) ↔ (ψ.relabel ⇑ι).Realize (Sum.elim a fun _ ↦ y) ∧
              Formula.Realize (BoundedFormula.listInf rest) (Sum.elim a fun _ ↦ y) := by
          simp [Formula.Realize, BoundedFormula.realize_listInf]
        rw [hcons, Formula.realize_relabel, hιeq a y, hR a y]
        have hrel' : Formula.Realize ((ψ.relabel ι') ⊓ fR) a ↔
            ψ.Realize (a ∘ ⇑ι') ∧ fR.Realize a := by
          rw [Formula.Realize, BoundedFormula.realize_inf,
            ← Formula.Realize, Formula.realize_relabel]
          rfl
        rw [hrel']; exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨⟨h1, h2⟩, h3, h4, h5⟩,
          fun ⟨⟨h1, h2⟩, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩
      · refine ⟨(∼(ψ.relabel ι')) ⊓ fR, uR, pR, nR,
          (IsBooleanCombinationOfMutuallyAlgebraic.of_relabel hψ ι').not.inf hfR, hpR, hnR,
          fun a y ↦ ?_⟩
        have hcons : Formula.Realize (BoundedFormula.listInf (∼(ψ.relabel ⇑ι) :: rest))
            (Sum.elim a fun _ ↦ y) ↔ ¬ (ψ.relabel ⇑ι).Realize (Sum.elim a fun _ ↦ y) ∧
              Formula.Realize (BoundedFormula.listInf rest) (Sum.elim a fun _ ↦ y) := by
          simp [Formula.Realize, BoundedFormula.realize_listInf]
        rw [hcons, Formula.realize_relabel, hιeq a y, hR a y]
        have hrel' : Formula.Realize ((∼(ψ.relabel ι')) ⊓ fR) a ↔
            (¬ ψ.Realize (a ∘ ⇑ι')) ∧ fR.Realize a := by
          rw [Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_not,
            ← Formula.Realize, Formula.realize_relabel]; rfl
        rw [hrel']; exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨⟨h1, h2⟩, h3, h4, h5⟩,
          fun ⟨⟨h1, h2⟩, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- **Laskowski literal-conjunction quantifier elimination (Theorem 3.3 core)**: for any finite
list `lits` of mutually algebraic literals (`ψ.relabel ι` or `∼(ψ.relabel ι)`) on `Fin n ⊕ Fin 1`,
the existential formula `∃ y, lits(x, y)` is equivalent in `M` to a Boolean combination of mutually
algebraic formulas on `Fin n`. -/
theorem exists_isBC_of_elim_ma_literal_conj {n : ℕ}
    (lits : List (L[[M]].Formula (Fin n ⊕ Fin 1)))
    (hlits : ∀ lit ∈ lits,
      ∃ (m : ℕ) (ψ : L[[M]].Formula (Fin m)) (ι : Fin m ↪ Fin n ⊕ Fin 1),
        IsMutuallyAlgebraic M ψ ∧ (lit = ψ.relabel ι ∨ lit = ∼(ψ.relabel ι))) :
    ∃ χ : L[[M]].Formula (Fin n),
      (∀ a : Fin n → M,
        (∃ y : M, Formula.Realize (BoundedFormula.listInf lits) (Sum.elim a fun _ ↦ y)) ↔
          χ.Realize a) ∧
      IsBooleanCombinationOfMutuallyAlgebraic M χ := by
  classical
  obtain ⟨freePart, unaryConj, posEdges, negEdges, hFreeBC, hPosOK, hNegOK, hmaster⟩ :=
    split_ma_lits lits hlits
  cases hpos : posEdges with
  | nil =>
    let P : M → Prop := fun y ↦ unaryConj.Realize (fun _ ↦ y)
    rcases Set.finite_or_infinite {y : M | P y} with hfin | hinf
    · choose subF hsubEq hsubBC using fun (y₀ : M) (e : {e // e ∈ negEdges}) ↦
        subst_const_edge_isBC e.val (hNegOK e.val e.property).1 (hNegOK e.val e.property).2.2 y₀
      let branch (y₀ : M) : L[[M]].Formula (Fin n) :=
        BoundedFormula.listInf (negEdges.attach.map fun e ↦ ∼(subF y₀ e))
      have hbranchBC : ∀ y₀, IsBooleanCombinationOfMutuallyAlgebraic M (branch y₀) := fun y₀ ↦
        IsBooleanCombinationOfMutuallyAlgebraic.listInf fun φ hφ ↦ by
          rw [List.mem_map] at hφ; obtain ⟨e, _, rfl⟩ := hφ; exact (hsubBC y₀ e).not
      have hbranchEq : ∀ y₀ a, (branch y₀).Realize a ↔
          ∀ e ∈ negEdges, ¬ e.2.1.Realize (Sum.elim a (fun _ ↦ y₀) ∘ ⇑e.2.2) := fun y₀ a ↦ by
        simp only [branch, Formula.Realize, BoundedFormula.realize_listInf, List.mem_map]
        refine ⟨fun h e he ↦ ?_, fun h φ hφ ↦ ?_⟩
        · have h1 := h (∼(subF y₀ ⟨e, he⟩)) ⟨⟨e, he⟩, List.mem_attach _ _, rfl⟩
          rw [BoundedFormula.realize_not, ← Formula.Realize, hsubEq y₀ ⟨e, he⟩ a] at h1; exact h1
        · obtain ⟨⟨e, he⟩, _, rfl⟩ := hφ
          rw [BoundedFormula.realize_not, ← Formula.Realize, hsubEq y₀ ⟨e, he⟩ a]; exact h e he
      refine ⟨freePart ⊓ BoundedFormula.listSup (hfin.toFinset.toList.map branch), fun a ↦ ?_,
        hFreeBC.inf (IsBooleanCombinationOfMutuallyAlgebraic.listSup fun _ hφ ↦ by
          rw [List.mem_map] at hφ; obtain ⟨y₀, _, rfl⟩ := hφ; exact hbranchBC y₀)⟩
      rw [Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_listSup]
      simp only [List.mem_map, Finset.mem_toList, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨y, hy⟩
        obtain ⟨hf, hu, _, hneg⟩ := (hmaster a y).mp hy; rw [hpos] at *
        exact ⟨hf, branch y, ⟨y, hu, rfl⟩, (hbranchEq y a).mpr hneg⟩
      · rintro ⟨hf, _, ⟨y₀, hy₀, rfl⟩, hby⟩
        exact ⟨y₀, (hmaster a y₀).mpr ⟨hf, hy₀, fun e he ↦ by rw [hpos] at he; simp at he,
          (hbranchEq y₀ a).mp hby⟩⟩
    · refine ⟨freePart, fun a ↦ ?_, hFreeBC⟩
      constructor
      · rintro ⟨y, hy⟩; exact ((hmaster a y).mp hy).1
      · intro hf
        have hBadFin :
            (⋃ e ∈ negEdges, {y : M | e.2.1.Realize (Sum.elim a (fun _ ↦ y) ∘ ⇑e.2.2)}).Finite := by
          refine Set.Finite.biUnion negEdges.finite_toSet fun e he ↦ ?_
          obtain ⟨hMA, hm2, hr⟩ := hNegOK e he; obtain ⟨k, hk⟩ := hMA
          exact Set.finite_of_encard_le_coe (hk.fiber_encard_le hm2 e.2.2 hr a)
        obtain ⟨y, hyP, hyGood⟩ := (hinf.sdiff hBadFin).nonempty
        refine ⟨y, (hmaster a y).mpr ⟨hf, hyP, fun e he ↦ by rw [hpos] at he; simp at he,
          fun e he hsat ↦ hyGood (Set.mem_iUnion₂.mpr ⟨e, he, hsat⟩)⟩⟩
  | cons pos₀ posRest =>
    rcases pos₀ with ⟨m₀, ψ₀, ι₀⟩
    obtain ⟨hψ₀MA, hm₀, hr₀⟩ := hPosOK ⟨m₀, ψ₀, ι₀⟩ (by rw [hpos]; exact List.mem_cons_self)
    obtain ⟨k₀, hk₀⟩ := hψ₀MA
    have hr₀_mem : Sum.inr 0 ∈ Set.range ι₀ := hr₀
    obtain ⟨r₀_idx, hr₀_eq⟩ := hr₀_mem
    let ψ₀' : L[[M]].Formula (Fin m₀) := ψ₀ ⊓ (unaryConj.relabel fun _ ↦ r₀_idx)
    have hψ₀' : IsMutuallyAlgebraicWithBound M ψ₀' k₀ := hk₀.inf_left _
    let anchor : Σ m : ℕ, L[[M]].Formula (Fin m) × (Fin m ↪ Fin n ⊕ Fin 1) := ⟨m₀, ψ₀', ι₀⟩
    let posEdges' := anchor :: posRest
    have hPosOK' : ∀ e ∈ posEdges',
        IsMutuallyAlgebraic M e.2.1 ∧ 2 ≤ e.1 ∧ Sum.inr 0 ∈ Set.range e.2.2 := by
      intro e he; rcases List.mem_cons.mp he with rfl | he'
      · exact ⟨⟨k₀, hψ₀'⟩, hm₀, hr₀⟩
      · exact hPosOK e (by rw [hpos]; exact List.mem_cons_of_mem _ he')
    have hanch_real : ∀ (a : Fin n → M) (y : M),
        ψ₀'.Realize (Sum.elim a (fun _ ↦ y) ∘ ⇑ι₀) ↔
          ψ₀.Realize (Sum.elim a (fun _ ↦ y) ∘ ⇑ι₀) ∧ unaryConj.Realize (fun _ ↦ y) := by
      intro a y
      have hi : ψ₀'.Realize (Sum.elim a (fun _ ↦ y) ∘ ⇑ι₀) ↔
          ψ₀.Realize (Sum.elim a (fun _ ↦ y) ∘ ⇑ι₀) ∧
            (unaryConj.relabel fun (_ : Fin 1) ↦ r₀_idx).Realize (Sum.elim a (fun _ ↦ y) ∘ ⇑ι₀) :=
        BoundedFormula.realize_inf
      have hsub : (Sum.elim a (fun _ ↦ y) ∘ ⇑ι₀) ∘ (fun (_ : Fin 1) ↦ r₀_idx) = fun _ ↦ y := by
        ext _; simp [hr₀_eq]
      rw [hi, Formula.realize_relabel, hsub]
    have hpos_equiv : ∀ (a : Fin n → M) (y : M),
        (unaryConj.Realize (fun _ ↦ y) ∧
          ∀ e ∈ posEdges, e.2.1.Realize (Sum.elim a (fun _ ↦ y) ∘ ⇑e.2.2)) ↔
        ∀ e ∈ posEdges', e.2.1.Realize (Sum.elim a (fun _ ↦ y) ∘ ⇑e.2.2) := by
      intro a y; rw [hpos]
      simp only [posEdges', anchor, List.mem_cons, forall_eq_or_imp, hanch_real]
      exact ⟨fun ⟨hu, hp, hr'⟩ ↦ ⟨⟨hp, hu⟩, hr'⟩, fun ⟨⟨hp, hu⟩, hr'⟩ ↦ ⟨hu, hp, hr'⟩⟩
    let A (a : Fin n → M) : Set M :=
      {y : M | ∀ e ∈ posEdges', e.2.1.Realize (Sum.elim a (fun _ ↦ y) ∘ ⇑e.2.2)}
    let B (a : Fin n → M) : Set M :=
      {y ∈ A a | ∃ e ∈ negEdges, e.2.1.Realize (Sum.elim a (fun _ ↦ y) ∘ ⇑e.2.2)}
    have hAle : ∀ a : Fin n → M, (A a).encard ≤ k₀ := fun a ↦
      (Set.encard_mono fun y (hy : y ∈ A a) ↦
        (hy : ∀ e ∈ posEdges', _) anchor List.mem_cons_self).trans
        (hψ₀'.fiber_encard_le hm₀ ι₀ hr₀ a)
    have hhasA : ∀ r : ℕ, ∃ χ : L[[M]].Formula (Fin n),
        (∀ a : Fin n → M, χ.Realize a ↔ ((r + 1 : ℕ) : ℕ∞) ≤ (A a).encard) ∧
        IsBooleanCombinationOfMutuallyAlgebraic M χ := by
      intro r
      obtain ⟨χ, hχeq, hχbc⟩ := exists_hasAtLeast_isBC (Nat.succ_pos r) anchor hm₀ hr₀
        (fun (_ : Fin (r + 1)) ↦ posEdges')
        (fun _ e he ↦ (hPosOK' e he).1) (fun _ e he ↦ (hPosOK' e he).2.2)
        (fun _ ↦ List.mem_cons_self)
      refine ⟨χ, fun a ↦ (hχeq a).trans ?_, hχbc⟩
      rw [encard_ge_iff_exists_injective]
      exact ⟨fun ⟨ys, hinj, hmem⟩ ↦ ⟨ys, hinj, fun u ↦ hmem u⟩,
        fun ⟨ys, hinj, hmem⟩ ↦ ⟨ys, hinj, fun u ↦ hmem u⟩⟩
    have hhasB : ∀ r : ℕ, ∃ χ : L[[M]].Formula (Fin n),
        (∀ a : Fin n → M, χ.Realize a ↔ ((r + 1 : ℕ) : ℕ∞) ≤ (B a).encard) ∧
        IsBooleanCombinationOfMutuallyAlgebraic M χ := by
      intro r
      choose F_σ hFeq hFbc using fun (σ : Fin (r + 1) → Fin negEdges.length) ↦
        exists_hasAtLeast_isBC (Nat.succ_pos r) anchor hm₀ hr₀
          (fun u ↦ negEdges.get (σ u) :: posEdges')
          (fun u e he ↦ by
            rcases List.mem_cons.mp he with rfl | he'
            · exact (hNegOK _ (List.get_mem _ _)).1
            · exact (hPosOK' e he').1)
          (fun u e he ↦ by
            rcases List.mem_cons.mp he with rfl | he'
            · exact (hNegOK _ (List.get_mem _ _)).2.2
            · exact (hPosOK' e he').2.2)
          (fun u ↦ List.mem_cons_of_mem _ List.mem_cons_self)
      let allσ : List (Fin (r + 1) → Fin negEdges.length) := Finset.univ.toList
      refine ⟨BoundedFormula.listSup (allσ.map F_σ), fun a ↦ ?_,
        IsBooleanCombinationOfMutuallyAlgebraic.listSup fun _ hφ ↦ by
          rw [List.mem_map] at hφ; obtain ⟨σ, _, rfl⟩ := hφ; exact hFbc σ⟩
      simp only [Formula.Realize, BoundedFormula.realize_listSup, List.mem_map, allσ,
        Finset.mem_toList, Finset.mem_univ, true_and]
      rw [encard_ge_iff_exists_injective]
      constructor
      · rintro ⟨_, ⟨σ, rfl⟩, hsat⟩
        obtain ⟨ys, hinj, hmem⟩ := (hFeq σ a).mp hsat
        refine ⟨ys, hinj, fun u ↦ ⟨fun e he ↦ hmem u e (List.mem_cons_of_mem _ he),
          ⟨negEdges.get (σ u), List.get_mem _ _, hmem u _ List.mem_cons_self⟩⟩⟩
      · rintro ⟨ys, hinj, hmem⟩
        have hidx : ∀ u : Fin (r + 1), ∃ i : Fin negEdges.length,
            (negEdges.get i).2.1.Realize (Sum.elim a (fun _ ↦ ys u) ∘ ⇑(negEdges.get i).2.2) := by
          intro u; obtain ⟨e, he, hsat⟩ := (hmem u).2
          obtain ⟨i, rfl⟩ := List.mem_iff_get.mp he; exact ⟨i, hsat⟩
        choose σ hσ using hidx
        refine ⟨F_σ σ, ⟨σ, rfl⟩, (hFeq σ a).mpr ⟨ys, hinj, fun u e he ↦ ?_⟩⟩
        rcases List.mem_cons.mp he with rfl | he'; exacts [hσ u, (hmem u).1 e he']
    choose chiA hAeq hABC using hhasA
    choose chiB hBeq hBBC using hhasB
    let diffCond : L[[M]].Formula (Fin n) :=
      BoundedFormula.listSup ((List.range k₀).map fun r ↦ chiA r ⊓ ∼(chiB r))
    refine ⟨freePart ⊓ diffCond, fun a ↦ ?_,
      hFreeBC.inf (IsBooleanCombinationOfMutuallyAlgebraic.listSup fun _ hφ ↦ by
        rw [List.mem_map] at hφ; obtain ⟨r, _, rfl⟩ := hφ; exact (hABC r).inf (hBBC r).not)⟩
    have hdiff_iff : diffCond.Realize a ↔ (A a \ B a).Nonempty := by
      simp only [diffCond, Formula.Realize, BoundedFormula.realize_listSup, List.mem_map,
        List.mem_range]
      have hAfin : (A a).Finite := Set.finite_of_encard_le_coe (hAle a)
      have hBsub : B a ⊆ A a := fun _ hy ↦ hy.1
      have hBfin : (B a).Finite := hAfin.subset hBsub
      have hB_le_A : hBfin.toFinset.card ≤ hAfin.toFinset.card :=
        Finset.card_le_card fun y hy ↦ hAfin.mem_toFinset.mpr (hBsub (hBfin.mem_toFinset.mp hy))
      have hA_le_k : hAfin.toFinset.card ≤ k₀ := by
        rw [← Nat.cast_le (α := ℕ∞), ← hAfin.encard_eq_coe_toFinset_card]; exact hAle a
      constructor
      · rintro ⟨_, ⟨r, _, rfl⟩, hsat⟩
        rw [BoundedFormula.realize_inf, BoundedFormula.realize_not, ← Formula.Realize,
          ← Formula.Realize, hAeq, hBeq] at hsat
        obtain ⟨hA_ge, hB_lt⟩ := hsat
        have h1 : r + 1 ≤ hAfin.toFinset.card := by
          rw [← Nat.cast_le (α := ℕ∞), ← hAfin.encard_eq_coe_toFinset_card]; exact hA_ge
        have h2 : ¬ (r + 1 ≤ hBfin.toFinset.card) := fun hle ↦ hB_lt (by
          rw [hBfin.encard_eq_coe_toFinset_card]; exact Nat.cast_le.mpr hle)
        have hss : hBfin.toFinset ⊂ hAfin.toFinset :=
          Finset.ssubset_iff_subset_ne.mpr ⟨fun y hy ↦
            hAfin.mem_toFinset.mpr (hBsub (hBfin.mem_toFinset.mp hy)), fun heq ↦ h2 (heq ▸ h1)⟩
        obtain ⟨y, hyA, hyB⟩ := Finset.exists_of_ssubset hss
        exact ⟨y, hAfin.mem_toFinset.mp hyA, fun hyB' ↦ hyB (hBfin.mem_toFinset.mpr hyB')⟩
      · rintro ⟨y, hyA, hyB⟩
        have hlt : hBfin.toFinset.card < hAfin.toFinset.card := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz ↦
            hAfin.mem_toFinset.mpr (hBsub (hBfin.mem_toFinset.mp hz)),
            fun heq ↦ hyB (hBfin.mem_toFinset.mp (heq ▸ hAfin.mem_toFinset.mpr hyA))⟩)
        have hpos_A : 0 < hAfin.toFinset.card := by omega
        refine ⟨chiA (hAfin.toFinset.card - 1) ⊓ ∼(chiB (hAfin.toFinset.card - 1)),
          ⟨hAfin.toFinset.card - 1, by omega, rfl⟩, ?_⟩
        rw [BoundedFormula.realize_inf, BoundedFormula.realize_not, ← Formula.Realize,
          ← Formula.Realize, hAeq, hBeq]
        refine ⟨?_, fun hle ↦ ?_⟩
        · rw [hAfin.encard_eq_coe_toFinset_card]; exact Nat.cast_le.mpr (by omega)
        · rw [hBfin.encard_eq_coe_toFinset_card] at hle
          have hle' := Nat.cast_le.mp hle; omega
    rw [Formula.Realize, BoundedFormula.realize_inf]
    change (∃ y : M, Formula.Realize (BoundedFormula.listInf lits) (Sum.elim a fun _ ↦ y)) ↔
      freePart.Realize a ∧ diffCond.Realize a
    rw [hdiff_iff]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨hf, hu, hpos', hneg'⟩ := (hmaster a y).mp hy
      exact ⟨hf, y, (hpos_equiv a y).mp ⟨hu, hpos'⟩, fun ⟨_, e, he, hsat⟩ ↦ hneg' e he hsat⟩
    · rintro ⟨hf, y, hyA, hyB⟩
      obtain ⟨hu, hpos'⟩ := (hpos_equiv a y).mpr hyA
      exact ⟨y, (hmaster a y).mpr ⟨hf, hu, hpos', fun e he hsat ↦ hyB ⟨hyA, e, he, hsat⟩⟩⟩

end QuantifierElimination

end Formula

/-! ### 3. Laskowski's Atomic Criterion (Theorem 3.3) and Derived Corollaries -/

section Theorem33AndCorollaries

variable {L : Language.{u, v}}

/-- If every atomic `L[[M]]`-formula on `Fin n` is equivalent in `M` to a Boolean combination of
mutually algebraic formulas, then every `L[[M]]`-bounded formula on `Fin n` with `k` bounded
variables is equivalent in `M` to a Boolean combination of mutually algebraic formulas on
`Fin (n + k)`. -/
theorem Formula.exists_isBC_of_boundedFormula_of_atomic {M : Type w} [L.Structure M]
    (hatom : ∀ (n : ℕ) (φ : L[[M]].Formula (Fin n)), φ.IsAtomic →
      ∃ ψ : L[[M]].Formula (Fin n),
        (∀ a : Fin n → M, φ.Realize a ↔ ψ.Realize a) ∧
          Formula.IsBooleanCombinationOfMutuallyAlgebraic M ψ) :
    ∀ (n k : ℕ) (φ : L[[M]].BoundedFormula (Fin n) k),
      ∃ ψ : L[[M]].Formula (Fin (n + k)),
        (∀ (a : Fin n → M) (b : Fin k → M),
          φ.Realize a b ↔ ψ.Realize (Sum.elim a b ∘ ⇑finSumFinEquiv.symm)) ∧
        Formula.IsBooleanCombinationOfMutuallyAlgebraic M ψ := by
  classical
  intro n k φ
  induction φ with
  | falsum => exact ⟨⊥, fun _ _ ↦ Iff.rfl, Formula.IsBooleanCombinationOfMutuallyAlgebraic.bot⟩
  | @equal k' t₁ t₂ =>
    let eqF : L[[M]].Formula (Fin n ⊕ Fin k') := t₁.equal t₂
    let eqN : L[[M]].Formula (Fin (n + k')) := eqF.relabel ⇑finSumFinEquiv
    have hAt : eqN.IsAtomic := by
      change (BoundedFormula.equal _ _).IsAtomic; exact BoundedFormula.IsAtomic.equal _ _
    obtain ⟨ψ, hψeq, hψbc⟩ := hatom (n + k') eqN hAt
    refine ⟨ψ, fun a b ↦ ?_, hψbc⟩
    rw [← hψeq (Sum.elim a b ∘ ⇑finSumFinEquiv.symm)]
    have hcomp : (Sum.elim a b ∘ ⇑finSumFinEquiv.symm) ∘ ⇑finSumFinEquiv = Sum.elim a b := by
      ext x; simp
    have heq : eqN.Realize (Sum.elim a b ∘ ⇑finSumFinEquiv.symm) ↔ eqF.Realize (Sum.elim a b) := by
      dsimp only [eqN]; rw [Formula.realize_relabel, hcomp]
    rw [heq]; simp [eqF, Formula.Realize, Term.equal, BoundedFormula.Realize, Term.realize_relabel]
  | @rel k' l R ts =>
    let relF : L[[M]].Formula (Fin n ⊕ Fin k') := R.formula ts
    let relN : L[[M]].Formula (Fin (n + k')) := relF.relabel ⇑finSumFinEquiv
    have hAt : relN.IsAtomic := by
      change (BoundedFormula.rel _ _).IsAtomic; exact BoundedFormula.IsAtomic.rel _ _
    obtain ⟨ψ, hψeq, hψbc⟩ := hatom (n + k') relN hAt
    refine ⟨ψ, fun a b ↦ ?_, hψbc⟩
    rw [← hψeq (Sum.elim a b ∘ ⇑finSumFinEquiv.symm)]
    have hcomp : (Sum.elim a b ∘ ⇑finSumFinEquiv.symm) ∘ ⇑finSumFinEquiv = Sum.elim a b := by
      ext x; simp
    have heq :
        relN.Realize (Sum.elim a b ∘ ⇑finSumFinEquiv.symm) ↔ relF.Realize (Sum.elim a b) := by
      dsimp only [relN]; rw [Formula.realize_relabel, hcomp]
    rw [heq]
    have hts : (fun i : Fin l ↦ Term.realize (Sum.elim (Sum.elim a b) (Fin.elim0 : Fin 0 → M))
          ((ts i).relabel Sum.inl)) = fun i ↦ Term.realize (Sum.elim a b) (ts i) := by
      funext i; rw [Term.realize_relabel]; rfl
    change Structure.RelMap R (fun i ↦ Term.realize (Sum.elim a b) (ts i)) ↔ _
    have hrel_eq : relF.Realize (Sum.elim a b) ↔
        Structure.RelMap R fun i ↦ Term.realize (Sum.elim (Sum.elim a b) (Fin.elim0 : Fin 0 → M))
          ((ts i).relabel Sum.inl) := by
      have h0 : (default : Fin 0 → M) = Fin.elim0 := Subsingleton.elim _ _
      simp only [relF, Formula.Realize, Relations.formula, Relations.boundedFormula, h0]
      rfl
    rw [hrel_eq, hts]
  | @imp k' φ₁ φ₂ ih₁ ih₂ =>
    obtain ⟨ψ₁, he₁, hb₁⟩ := ih₁; obtain ⟨ψ₂, he₂, hb₂⟩ := ih₂
    refine ⟨ψ₁.imp ψ₂, fun a b ↦ ?_, hb₁.imp hb₂⟩
    rw [BoundedFormula.realize_imp, he₁ a b, he₂ a b]; rfl
  | @all k' θ ih =>
    obtain ⟨ψ, he, hb⟩ := ih
    let e_mid : (Fin n ⊕ Fin (k' + 1)) ≃ (Fin n ⊕ Fin k') ⊕ Fin 1 :=
      { toFun := Sum.elim (Sum.inl ∘ Sum.inl)
          (Fin.lastCases (Sum.inr 0) fun j ↦ Sum.inl (Sum.inr j))
        invFun := Sum.elim (Sum.elim Sum.inl fun j ↦ Sum.inr j.castSucc)
          fun _ ↦ Sum.inr (Fin.last k')
        left_inv := fun x ↦ by
          rcases x with i | j
          · rfl
          · refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
              simp [Fin.lastCases_last, Fin.lastCases_castSucc]
        right_inv := fun x ↦ by
          rcases x with (i | j) | r
          · rfl
          · simp [Fin.lastCases_castSucc]
          · simp [Fin.lastCases_last, Fin.eq_zero r] }
    let e_swap : Fin (n + (k' + 1)) ≃ Fin (n + k') ⊕ Fin 1 :=
      ((finSumFinEquiv : Fin n ⊕ Fin (k' + 1) ≃ Fin (n + (k' + 1))).symm.trans e_mid).trans
        (Equiv.sumCongr (finSumFinEquiv : Fin n ⊕ Fin k' ≃ Fin (n + k'))
          (_root_.Equiv.refl (Fin 1)))
    obtain ⟨clauses, hdnf, hlits⟩ := hb.not.exists_dnf
    have hlits' : ∀ cl ∈ clauses, ∀ lit ∈ cl.map (Formula.relabel ⇑e_swap),
        ∃ (m : ℕ) (χ₀ : L[[M]].Formula (Fin m)) (ι : Fin m ↪ Fin (n + k') ⊕ Fin 1),
          Formula.IsMutuallyAlgebraic M χ₀ ∧ (lit = χ₀.relabel ι ∨ lit = ∼(χ₀.relabel ι)) := by
      intro cl hcl lit hlit
      rw [List.mem_map] at hlit; obtain ⟨lit₀, hlit₀, rfl⟩ := hlit
      obtain ⟨m, χ₀, ι₀, hχ₀, rfl | rfl⟩ := hlits cl hcl lit₀ hlit₀
      · refine ⟨m, χ₀, ι₀.trans e_swap.toEmbedding, hχ₀, Or.inl ?_⟩
        rw [Formula.relabel_relabel]; rfl
      · refine ⟨m, χ₀, ι₀.trans e_swap.toEmbedding, hχ₀, Or.inr ?_⟩
        dsimp only [Formula.relabel]; rw [BoundedFormula.relabel_not]
        congr 1; exact Formula.relabel_relabel _ _ _
    choose χ hχeq hχbc using fun cl (hcl : cl ∈ clauses) ↦
      Formula.exists_isBC_of_elim_ma_literal_conj (cl.map (Formula.relabel ⇑e_swap)) (hlits' cl hcl)
    let χall : L[[M]].Formula (Fin (n + k')) :=
      ∼(BoundedFormula.listSup (clauses.attach.map fun ⟨cl, hcl⟩ ↦ χ cl hcl))
    refine ⟨χall, fun a b ↦ ?_, (Formula.IsBooleanCombinationOfMutuallyAlgebraic.listSup
      fun _ hφ ↦ by
        rw [List.mem_map] at hφ; obtain ⟨⟨cl, hcl⟩, _, rfl⟩ := hφ; exact hχbc cl hcl).not⟩
    have hveq : ∀ y : M,
        (Sum.elim (Sum.elim a b ∘ ⇑finSumFinEquiv.symm) (fun _ ↦ y)) ∘ ⇑e_swap =
          Sum.elim a (Fin.snoc b y) ∘ ⇑finSumFinEquiv.symm := fun y ↦ by
      ext u; dsimp only [Function.comp_apply, e_swap, Equiv.trans_apply, Equiv.sumCongr_apply]
      cases (finSumFinEquiv : Fin n ⊕ Fin (k' + 1) ≃ Fin (n + (k' + 1))).symm u with
      | inl i => dsimp only [e_mid]; simp
      | inr j =>
        dsimp only [e_mid]
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simp [Fin.lastCases_last, Fin.snoc_last]
        · simp [Fin.lastCases_castSucc, Fin.snoc_castSucc]
    rw [BoundedFormula.realize_all]
    have hiff : (∀ y : M, θ.Realize a (Fin.snoc b y)) ↔
        ¬ (∃ y : M, (Formula.relabel (⇑e_swap) (∼ψ)).Realize
          (Sum.elim (Sum.elim a b ∘ ⇑finSumFinEquiv.symm) fun _ ↦ y)) := by
      have hrel : ∀ y : M, (Formula.relabel (⇑e_swap) (∼ψ)).Realize
            (Sum.elim (Sum.elim a b ∘ ⇑finSumFinEquiv.symm) fun _ ↦ y) ↔
          ¬ ψ.Realize (Sum.elim a (Fin.snoc b y) ∘ ⇑finSumFinEquiv.symm) := fun y ↦ by
        rw [Formula.realize_relabel, hveq y]; rfl
      simp_rw [hrel, ← he a]
      exact ⟨fun h ⟨y, hy⟩ ↦ hy (h y), fun h y ↦ by_contra fun hny ↦ h ⟨y, hny⟩⟩
    rw [hiff]
    simp only [χall, Formula.Realize, BoundedFormula.realize_not, BoundedFormula.realize_listSup,
      List.mem_map, List.mem_attach, true_and, Subtype.exists]
    refine not_congr ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨_, ⟨cl, hcl, rfl⟩, hs⟩ ↦ ?_⟩
    · change (Formula.relabel (⇑e_swap) (∼ψ)).Realize _ at hy
      rw [Formula.realize_relabel] at hy
      have hy' := (hdnf _).mp hy
      simp only [Formula.Realize, BoundedFormula.realize_listSup, List.mem_map] at hy'
      obtain ⟨_, ⟨cl, hcl, rfl⟩, hsat⟩ := hy'
      refine ⟨χ cl hcl, ⟨cl, hcl, rfl⟩, (hχeq cl hcl _).mp ⟨y, ?_⟩⟩
      simp only [Formula.Realize, BoundedFormula.realize_listInf, List.mem_map] at hsat ⊢
      rintro _ ⟨lit₀, hlit₀, rfl⟩
      change (Formula.relabel (⇑e_swap) lit₀).Realize _
      rw [Formula.realize_relabel]; exact hsat lit₀ hlit₀
    · obtain ⟨y, hy⟩ := (hχeq cl hcl _).mpr hs
      refine ⟨y, ?_⟩
      change (Formula.relabel (⇑e_swap) (∼ψ)).Realize _
      rw [Formula.realize_relabel]; refine (hdnf _).mpr ?_
      simp only [Formula.Realize, BoundedFormula.realize_listSup, List.mem_map]
      refine ⟨BoundedFormula.listInf cl, ⟨cl, hcl, rfl⟩, ?_⟩
      simp only [Formula.Realize, BoundedFormula.realize_listInf, List.mem_map] at hy ⊢
      intro lit₀ hlit₀
      have hy0 := hy (Formula.relabel (⇑e_swap) lit₀) ⟨lit₀, hlit₀, rfl⟩
      change (Formula.relabel (⇑e_swap) lit₀).Realize _ at hy0
      rwa [Formula.realize_relabel] at hy0

/-- **Laskowski's atomic criterion (Theorem 3.3)**: an `L`-structure `M` is mutually algebraic if
every atomic `L[[M]]`-formula is equivalent in `M` to a Boolean combination of mutually algebraic
formulas. -/
theorem Structure.isMutuallyAlgebraic_of_atomic {M : Type w} [L.Structure M]
    (hatom : ∀ (n : ℕ) (φ : L[[M]].Formula (Fin n)), φ.IsAtomic →
      ∃ ψ : L[[M]].Formula (Fin n),
        (∀ a : Fin n → M, φ.Realize a ↔ ψ.Realize a) ∧
          Formula.IsBooleanCombinationOfMutuallyAlgebraic M ψ) :
    Structure.IsMutuallyAlgebraic L M := by
  intro n φ
  obtain ⟨ψ, hψeq, hψbc⟩ := Formula.exists_isBC_of_boundedFormula_of_atomic hatom n 0 φ
  refine ⟨ψ, fun a ↦ ?_, hψbc⟩
  have h0 := hψeq a Fin.elim0
  have he : Sum.elim a (Fin.elim0 : Fin 0 → M) ∘ ⇑(finSumFinEquiv (m := n) (n := 0)).symm = a := by
    ext i
    have hi : (finSumFinEquiv (m := n) (n := 0)).symm i = Sum.inl i := by
      apply finSumFinEquiv.injective; simp; rfl
    simp [hi]
  rw [he] at h0
  exact (Eq.to_iff (congrArg (BoundedFormula.Realize φ a) (Subsingleton.elim _ _))).trans h0

/-- An `L`-structure `M` is mutually algebraic if and only if every atomic `L[[M]]`-formula is
equivalent in `M` to a Boolean combination of mutually algebraic formulas. -/
theorem Structure.isMutuallyAlgebraic_iff_atomic {M : Type w} [L.Structure M] :
    Structure.IsMutuallyAlgebraic L M ↔
      ∀ (n : ℕ) (φ : L[[M]].Formula (Fin n)), φ.IsAtomic →
        ∃ ψ : L[[M]].Formula (Fin n),
          (∀ a : Fin n → M, φ.Realize a ↔ ψ.Realize a) ∧
            Formula.IsBooleanCombinationOfMutuallyAlgebraic M ψ :=
  ⟨fun h n φ _ ↦ h n φ, Structure.isMutuallyAlgebraic_of_atomic⟩

private lemma cast_sum_enat {α : Type*} (s : Finset α) (f : α → ℕ) :
    ((∑ x ∈ s, f x : ℕ) : ℕ∞) = ∑ x ∈ s, (f x : ℕ∞) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.cast_add, ih]

/-- **Finite-or-cofinite fiber dichotomy**: for any finite conjunction `lits` of mutually algebraic
literals on `Fin n ⊕ Fin 1`, either the solution set `{y | lits(a, y)}` has uniformly bounded
finite cardinality `≤ K` for all `a : Fin n → M`, or there is an infinite unary `L[[M]]`-definable
set `{y | P y}` inside which every fiber `{y | P y ∧ lits(a, y)}` is either empty or cofinite with
complement of cardinality `≤ K`. -/
theorem Formula.ma_literal_conj_fiber_dichotomy {M : Type w} [L.Structure M] {n : ℕ}
    (lits : List (L[[M]].Formula (Fin n ⊕ Fin 1)))
    (hlits : ∀ lit ∈ lits,
      ∃ (m : ℕ) (ψ : L[[M]].Formula (Fin m)) (ι : Fin m ↪ Fin n ⊕ Fin 1),
        Formula.IsMutuallyAlgebraic M ψ ∧ (lit = ψ.relabel ι ∨ lit = ∼(ψ.relabel ι))) :
    ∃ (P : M → Prop) (K : ℕ),
      (∀ a : Fin n → M,
        ({y : M | Formula.Realize (BoundedFormula.listInf lits) (Sum.elim a fun _ ↦ y)}).encard
          ≤ K) ∨
      ({y : M | P y}.Infinite ∧
        ∀ a : Fin n → M,
          (∀ y, P y → ¬ Formula.Realize (BoundedFormula.listInf lits) (Sum.elim a fun _ ↦ y)) ∨
          ({y : M | P y ∧ ¬ Formula.Realize (BoundedFormula.listInf lits)
            (Sum.elim a fun _ ↦ y)}).encard ≤ K) := by
  classical
  obtain ⟨freePart, unaryConj, posEdges, negEdges, _, hPosOK, hNegOK, hmaster⟩ :=
    Formula.split_ma_lits lits hlits
  let P : M → Prop := fun y ↦ unaryConj.Realize (fun _ ↦ y)
  cases hpos : posEdges with
  | cons pos₀ posRest =>
    obtain ⟨hMA, hm2, hr⟩ := hPosOK pos₀ (by rw [hpos]; exact List.mem_cons_self)
    obtain ⟨k₀, hk₀⟩ := hMA
    refine ⟨P, k₀, Or.inl fun a ↦ ?_⟩
    refine (Set.encard_mono fun y hy ↦ ?_).trans (hk₀.fiber_encard_le hm2 pos₀.2.2 hr a)
    exact ((hmaster a y).mp hy).2.2.1 pos₀ (by rw [hpos]; exact List.mem_cons_self)
  | nil =>
    rcases Set.finite_or_infinite {y : M | P y} with hfin | hinf
    · refine ⟨P, hfin.toFinset.card, Or.inl fun a ↦ ?_⟩
      refine (Set.encard_mono fun y hy ↦ hfin.mem_toFinset.mpr ((hmaster a y).mp hy).2.1).trans ?_
      rw [Set.encard_coe_eq_coe_finsetCard]
    · choose bound hbound using fun e (he : e ∈ negEdges) ↦ (hNegOK e he).1
      let K : ℕ := ∑ e ∈ negEdges.attach.toFinset, bound e.val e.property
      refine ⟨P, K, Or.inr ⟨hinf, fun a ↦ ?_⟩⟩
      by_cases hf : freePart.Realize a
      · refine Or.inr ?_
        have hsub : {y : M | P y ∧
              ¬ Formula.Realize (BoundedFormula.listInf lits) (Sum.elim a fun _ ↦ y)} ⊆
            ⋃ e ∈ negEdges.attach.toFinset,
              {y : M | e.val.2.1.Realize (Sum.elim a (fun _ ↦ y) ∘ ⇑e.val.2.2)} := by
          rintro y ⟨hyP, hnot⟩
          rw [hmaster a y, hpos] at hnot; push Not at hnot
          obtain ⟨e, he, hsat⟩ := hnot hf hyP (fun _ h ↦ by simp at h)
          exact Set.mem_iUnion₂.mpr ⟨⟨e, he⟩, List.mem_toFinset.mpr (List.mem_attach _ _), hsat⟩
        refine (Set.encard_mono hsub).trans ((Formula.encard_biUnion_finset_le _ _).trans ?_)
        have hsum : ∑ e ∈ negEdges.attach.toFinset,
              ({y : M | e.val.2.1.Realize (Sum.elim a (fun _ ↦ y) ∘ ⇑e.val.2.2)}).encard ≤
            ∑ e ∈ negEdges.attach.toFinset, (bound e.val e.property : ℕ∞) :=
          Finset.sum_le_sum fun e _ ↦
            (hbound e.val e.property).fiber_encard_le (hNegOK e.val e.property).2.1 e.val.2.2
                (hNegOK e.val e.property).2.2 a
        exact hsum.trans_eq (cast_sum_enat negEdges.attach.toFinset
            (fun e ↦ bound e.val e.property)).symm
      · exact Or.inl fun y _ hy ↦ hf ((hmaster a y).mp hy).1

private lemma mapWithConstants_onTerm_relabel {L₁ L₂ : Language} (φ : L₁ →ᴸ L₂)
    {α β : Type*} (f : α → β) (t : L₁.Term α) :
    φ.onTerm (t.relabel f) = (φ.onTerm t).relabel f := by
  induction t with
  | var i => rfl
  | func g ts ih =>
    change Term.func (φ.onFunction g) (fun i ↦ φ.onTerm ((ts i).relabel f)) =
      Term.func (φ.onFunction g) (fun i ↦ (φ.onTerm (ts i)).relabel f)
    congr 1; funext i; exact ih i

private lemma mapWithConstants_onBoundedFormula_relabel {L₁ L₂ : Language} (φ : L₁ →ᴸ L₂)
    {k : ℕ} : ∀ {α β : Type*} (g : α → β ⊕ Fin 0) (ψ : L₁.BoundedFormula α k),
      φ.onBoundedFormula (ψ.relabel g) = (φ.onBoundedFormula ψ).relabel g := by
  intro α β g ψ; induction ψ with
  | falsum => rfl
  | equal t₁ t₂ =>
    change BoundedFormula.equal (φ.onTerm (t₁.relabel _)) (φ.onTerm (t₂.relabel _)) =
      BoundedFormula.equal ((φ.onTerm t₁).relabel _) ((φ.onTerm t₂).relabel _)
    rw [mapWithConstants_onTerm_relabel, mapWithConstants_onTerm_relabel]
  | rel R ts =>
    change BoundedFormula.rel (φ.onRelation R) (fun i ↦ φ.onTerm ((ts i).relabel _)) =
      BoundedFormula.rel (φ.onRelation R) (fun i ↦ (φ.onTerm (ts i)).relabel _)
    congr 1; funext i; exact mapWithConstants_onTerm_relabel φ _ (ts i)
  | imp _ _ ih₁ ih₂ => simp only [BoundedFormula.relabel_imp, LHom.onBoundedFormula, ih₁, ih₂]
  | all _ ih => simp only [BoundedFormula.relabel_all, LHom.onBoundedFormula, ih]

private lemma mapWithConstants_realize_term {M : Type w} {N : Type w'} [L.Structure M]
    [L.Structure N] (e : M ≃[L] N) {α : Type u'} (t : L[[M]].Term α) (v : α → M) :
    ((L.lhomWithConstantsMap e).onTerm t).realize (e ∘ v) = e (t.realize v) := by
  have hon : ∀ {l : ℕ} (f : L[[M]].Functions l) (ts : Fin l → L[[M]].Term α),
      (L.lhomWithConstantsMap e).onTerm (Term.func f ts) =
        Term.func ((L.lhomWithConstantsMap e).onFunction f)
          (fun i ↦ (L.lhomWithConstantsMap e).onTerm (ts i)) := fun _ _ ↦ rfl
  induction t with
  | var i => rfl
  | @func l f ts ih =>
    rw [hon, Term.realize_func, Term.realize_func]
    cases l with
    | zero =>
      rcases f with fL | c
      · have hs : (fun i : Fin 0 ↦ ((L.lhomWithConstantsMap e).onTerm (ts i)).realize (e ∘ v)) =
            (fun i ↦ e ((ts i).realize v)) := funext fun i ↦ i.elim0
        change Structure.funMap fL _ = e (Structure.funMap fL _)
        rw [hs]; exact (e.map_fun fL (fun i ↦ (ts i).realize v)).symm
      · rfl
    | succ k =>
      rcases f with fL | c
      · have hs : (fun i ↦ ((L.lhomWithConstantsMap e).onTerm (ts i)).realize (e ∘ v)) =
            (fun i ↦ e ((ts i).realize v)) := funext ih
        change Structure.funMap fL _ = e (Structure.funMap fL _)
        rw [hs]; exact (e.map_fun fL (fun i ↦ (ts i).realize v)).symm
      · exact PEmpty.elim c

private lemma mapWithConstants_realize_boundedFormula {M : Type w} {N : Type w'} [L.Structure M]
    [L.Structure N] (e : M ≃[L] N) {α : Type u'} :
    ∀ {k : ℕ} (φ : L[[M]].BoundedFormula α k) (v : α → M) (w : Fin k → M),
      ((L.lhomWithConstantsMap e).onBoundedFormula φ).Realize (e ∘ v) (e ∘ w) ↔
        φ.Realize v w := by
  intro k φ; induction φ with
  | falsum => intro _ _; rfl
  | equal t₁ t₂ =>
    intro v w
    change Term.realize (Sum.elim (e ∘ v) (e ∘ w)) ((L.lhomWithConstantsMap e).onTerm t₁) =
        Term.realize (Sum.elim (e ∘ v) (e ∘ w)) ((L.lhomWithConstantsMap e).onTerm t₂) ↔
      Term.realize (Sum.elim v w) t₁ = Term.realize (Sum.elim v w) t₂
    have hcomp : Sum.elim (e ∘ v) (e ∘ w) = e ∘ Sum.elim v w := by ext x; rcases x <;> rfl
    rw [hcomp, mapWithConstants_realize_term, mapWithConstants_realize_term]
    exact e.injective.eq_iff
  | rel R ts =>
    intro v w
    rcases R with RL | RM
    · change Structure.RelMap RL (fun i ↦ Term.realize (Sum.elim (e ∘ v) (e ∘ w))
          ((L.lhomWithConstantsMap e).onTerm (ts i))) ↔
        Structure.RelMap RL (fun i ↦ Term.realize (Sum.elim v w) (ts i))
      have hcomp : Sum.elim (e ∘ v) (e ∘ w) = e ∘ Sum.elim v w := by ext x; rcases x <;> rfl
      have hts : (fun i ↦ Term.realize (Sum.elim (e ∘ v) (e ∘ w))
            ((L.lhomWithConstantsMap e).onTerm (ts i))) =
          e ∘ (fun i ↦ Term.realize (Sum.elim v w) (ts i)) := by
        ext i; rw [hcomp, mapWithConstants_realize_term]; rfl
      rw [hts]; exact e.map_rel RL _
    · exact Empty.elim RM
  | imp _ _ ih₁ ih₂ =>
    intro v w
    change (BoundedFormula.Realize _ (e ∘ v) (e ∘ w) → BoundedFormula.Realize _ (e ∘ v) (e ∘ w)) ↔
      (BoundedFormula.Realize _ v w → BoundedFormula.Realize _ v w)
    rw [ih₁ v w, ih₂ v w]
  | all _ ih =>
    intro v w
    change (∀ y : N, BoundedFormula.Realize _ (e ∘ v) (Fin.snoc (e ∘ w) y)) ↔
      ∀ y : M, BoundedFormula.Realize _ v (Fin.snoc w y)
    constructor
    · intro h y; have h1 := h (e y)
      have hsnoc : Fin.snoc (e ∘ w) (e y) = e ∘ Fin.snoc w y := by
        ext i; refine Fin.lastCases (by simp) (fun j ↦ by simp) i
      rw [hsnoc] at h1; exact (ih v (Fin.snoc w y)).mp h1
    · intro h y; obtain ⟨y', rfl⟩ := e.surjective y
      have hsnoc : Fin.snoc (e ∘ w) (e y') = e ∘ Fin.snoc w y' := by
        ext i; refine Fin.lastCases (by simp) (fun j ↦ by simp) i
      rw [hsnoc]; exact (ih v (Fin.snoc w y')).mpr (h y')

private lemma mapWithConstants_realize_formula {M : Type w} {N : Type w'} [L.Structure M]
    [L.Structure N] (e : M ≃[L] N) {α : Type u'} (φ : L[[M]].Formula α) (v : α → M) :
    ((L.lhomWithConstantsMap e).onFormula φ).Realize (e ∘ v) ↔ φ.Realize v := by
  have he0 : e ∘ (Fin.elim0 : Fin 0 → M) = Fin.elim0 := Subsingleton.elim _ _
  have h := mapWithConstants_realize_boundedFormula e φ v Fin.elim0
  rw [he0] at h; exact h

/-- Mutual algebraicity of structures is invariant under `L`-isomorphism `e : M ≃[L] N`. -/
theorem Structure.isMutuallyAlgebraic_of_equiv {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N)
    (hM : Structure.IsMutuallyAlgebraic L M) :
    Structure.IsMutuallyAlgebraic L N := by
  have hMA_map : ∀ {m k : ℕ} {φ : L[[M]].Formula (Fin m)},
      Formula.IsMutuallyAlgebraicWithBound M φ k →
      Formula.IsMutuallyAlgebraicWithBound N ((L.lhomWithConstantsMap e).onFormula φ) k := by
    intro m k φ hφ S hS hSc a₀
    let a₀M : ↥S → M := fun i ↦ e.symm (a₀ i)
    let lift : (↥(Sᶜ : Set (Fin m)) → M) → (↥(Sᶜ : Set (Fin m)) → N) := fun a₁ i ↦ e (a₁ i)
    have hbij : Function.Bijective lift :=
      ⟨fun _ _ h ↦ funext fun i ↦ e.injective (congrFun h i),
       fun b₁ ↦ ⟨fun i ↦ e.symm (b₁ i), funext fun i ↦ e.apply_symm_apply _⟩⟩
    have himg : {a₁ : ↥(Sᶜ : Set (Fin m)) → N |
          ((L.lhomWithConstantsMap e).onFormula φ).Realize (Formula.patchTuple S a₀ a₁)} =
        lift '' {a₁ : ↥(Sᶜ : Set (Fin m)) → M | φ.Realize (Formula.patchTuple S a₀M a₁)} := by
      ext b₁; constructor
      · intro hb₁
        dsimp only [Set.mem_ofPred_eq] at hb₁
        refine ⟨fun i ↦ e.symm (b₁ i), ?_, funext fun i ↦ e.apply_symm_apply _⟩
        have hEq : Formula.patchTuple S a₀ b₁ =
            e ∘ Formula.patchTuple S a₀M (fun i ↦ e.symm (b₁ i)) := by
          ext i; by_cases hi : i ∈ S <;> simp [a₀M, hi]
        rw [hEq] at hb₁
        exact (mapWithConstants_realize_formula e φ _).mp hb₁
      · rintro ⟨a₁, ha₁, rfl⟩
        have hEq : Formula.patchTuple S a₀ (lift a₁) = e ∘ Formula.patchTuple S a₀M a₁ := by
          ext i; by_cases hi : i ∈ S <;> simp [a₀M, lift, hi]
        change ((L.lhomWithConstantsMap e).onFormula φ).Realize
          (Formula.patchTuple S a₀ (lift a₁))
        rw [hEq]
        exact (mapWithConstants_realize_formula e φ _).mpr ha₁
    rw [himg, hbij.injective.encard_image]; exact hφ S hS hSc a₀M
  have hBC_map : ∀ {n : ℕ} {ψ : L[[M]].Formula (Fin n)},
      Formula.IsBooleanCombinationOfMutuallyAlgebraic M ψ →
      Formula.IsBooleanCombinationOfMutuallyAlgebraic N
        ((L.lhomWithConstantsMap e).onFormula ψ) := by
    intro n ψ hψ; induction hψ with
    | @of_relabel m χ hχ ι =>
      obtain ⟨k, hk⟩ := hχ
      have hrel : (L.lhomWithConstantsMap e).onFormula (χ.relabel ⇑ι) =
          ((L.lhomWithConstantsMap e).onFormula χ).relabel ⇑ι :=
        mapWithConstants_onBoundedFormula_relabel (L.lhomWithConstantsMap e) (Sum.inl ∘ ⇑ι) χ
      rw [hrel]; exact Formula.IsBooleanCombinationOfMutuallyAlgebraic.of_relabel ⟨k, hMA_map hk⟩ ι
    | bot => exact Formula.IsBooleanCombinationOfMutuallyAlgebraic.bot
    | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂
  intro n φ
  let φM : L[[M]].Formula (Fin n) := (L.lhomWithConstantsMap e.symm).onFormula φ
  obtain ⟨ψM, hψMeq, hψMbc⟩ := hM n φM
  refine ⟨(L.lhomWithConstantsMap e).onFormula ψM, fun a ↦ ?_, hBC_map hψMbc⟩
  have ha : a = e ∘ (e.symm ∘ a) := by ext i; simp
  have h1 := (mapWithConstants_realize_formula e ψM (e.symm ∘ a)).symm
  have h2 := mapWithConstants_realize_formula e.symm φ a
  have h3 := hψMeq (e.symm ∘ a)
  conv_rhs => rw [ha]
  exact h2.symm.trans (h3.trans h1)

/-- Mutual algebraicity is preserved and reflected by `L`-isomorphisms `e : M ≃[L] N`. -/
theorem Structure.isMutuallyAlgebraic_iff_of_equiv {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) :
    Structure.IsMutuallyAlgebraic L M ↔ Structure.IsMutuallyAlgebraic L N :=
  ⟨Structure.isMutuallyAlgebraic_of_equiv e, Structure.isMutuallyAlgebraic_of_equiv e.symm⟩

end Theorem33AndCorollaries

end PaperLib.FirstOrder.Language
