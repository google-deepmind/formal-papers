module

public import PaperLib.Order.Pseudocomplemented.FreePoset
public import PaperLib.Order.Pseudocomplemented.LeePoset

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

/-!
# Free Distributive $p$-Algebras and Finite-Generator Combinatorial Duality

Canonical free algebras in the Lee varieties $\mathsf{Pa}_m$ (`FirstOrder.Language.leeFreeAlgebra`)
and in the variety $\mathsf{Pa}$ of all distributive $p$-algebras
(`FirstOrder.Language.freePAlgebra`), finite-variable factorization of homomorphisms out of finite
structures into quasivariety free objects, and explicit $p$-algebra isomorphisms between finitely
generated free algebras and the dual upper-set algebras of `FreePAlgebraPoset`:

1. **Poset Width Bound for Lee Varieties (`UpperSet.models_leeVariety_of_card_maxAboveFinset_le`)**:
   Whenever a finite partial order `X` satisfies `(Order.maxAboveFinset x).card ≤ m` for `1 ≤ m`,
   `(UpperSet X)ᵒᵈ` models `leeVariety m`.
2. **Combinatorial Dual Generators (`ComplPseudocomplementedLattice.FreePAlgebraPoset.genDual`)**:
   `(UpperSet (ComplPseudocomplementedLattice.FreePAlgebraPoset m k))ᵒᵈ` models `leeVariety m` for
   every `m, k : ℕ` (`ComplPseudocomplementedLattice.FreePAlgebraPoset.dual_models_leeVariety`) and
   is generated as a `pAlgLanguage`-algebra by the $k$-element family
   `ComplPseudocomplementedLattice.FreePAlgebraPoset.genDual m k`
   (`ComplPseudocomplementedLattice.FreePAlgebraPoset.evalHom_genDual_surjective`).
3. **Free Algebras, Finite-Variable Factorization, and Combinatorial Duality**:
   Finite-variable factorization
   (`FirstOrder.Language.Quasivariety.exists_fin_factorization_of_finite`) on
   `Quasivariety.freeObj`, universe-polymorphic free algebras `leeFreeAlgebra` and `freePAlgebra`
   (with comparison `leeFreeAlgebraEquivFreeAlgebra` to `FreeAlgebra`), and the finite-generator
   duality equivalences `leeFreeFinEquiv` and `freePAlgFinEquiv`.

## Main declarations

- `UpperSet.models_leeVariety_of_card_maxAboveFinset_le`
- `ComplPseudocomplementedLattice.FreePAlgebraPoset.genDual`,
  `ComplPseudocomplementedLattice.FreePAlgebraPoset.genDual_def`,
  `ComplPseudocomplementedLattice.FreePAlgebraPoset.mem_genDual_iff`,
  `ComplPseudocomplementedLattice.FreePAlgebraPoset.dual_models_leeVariety`,
  `ComplPseudocomplementedLattice.FreePAlgebraPoset.evalHom_genDual_surjective`
- `FirstOrder.Language.Quasivariety.exists_fin_factorization_of_finite`
- `FirstOrder.Language.leeFreeAlgebra`, `FirstOrder.Language.leeFreeVar`,
  `FirstOrder.Language.leeFreeLift`, `FirstOrder.Language.leeFreeAlgebraEquivFreeObj`,
  `FirstOrder.Language.leeFreeAlgebraEquivFreeAlgebra`
- `FirstOrder.Language.freePAlgebra`, `FirstOrder.Language.freePAlgVar`,
  `FirstOrder.Language.freePAlgLift`, `FirstOrder.Language.freePAlgebraEquivFreeObj`
- `FirstOrder.Language.leeFreeFinEquiv`, `FirstOrder.Language.leeFreeFinEquiv_leeFreeVar`,
  `FirstOrder.Language.freePAlgFinEquiv`, `FirstOrder.Language.freePAlgFinEquiv_freePAlgVar`

## References

* Zalán Gyenis, *Two questions of Kowalski-Słomczyńska*, arXiv:2607.19414 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open PaperLib (IsDistribLattice)
open scoped ComplPseudocomplementedLattice
open ComplPseudocomplementedLattice (PAlgHom PAlgEquiv LeeAlgebra PPMorphism PrimeFilterSpectrum
  LeePoset FreePAlgebraPoset)

universe w w'

/-! ### Dual Upper-Set Algebras Modeling `leeVariety m` -/

namespace UpperSet

/-- If `X` is a finite partial order and `1 ≤ m` bounds `(Order.maxAboveFinset x).card` for every
`x : X`, then the dual upper-set $p$-algebra `(UpperSet X)ᵒᵈ` models `leeVariety m`. -/
theorem models_leeVariety_of_card_maxAboveFinset_le {X : Type*} [PartialOrder X] [Fintype X]
    [DecidableRel (· ≤ · : X → X → Prop)] {m : ℕ} (hm : 1 ≤ m)
    (hcard : ∀ x : X, (Order.maxAboveFinset x).card ≤ m) :
    (FirstOrder.Language.leeVariety m).Models (UpperSet X)ᵒᵈ := by
  have hsurj_max : ∀ x : X, ∃ σ : Fin m → X, Set.range σ = Order.maxAbove x := fun x ↦ by
    let S := Order.maxAboveFinset x
    have hne : (S : Set X).Nonempty := by
      rw [Order.coe_maxAboveFinset]
      exact Order.maxAbove_nonempty x
    have hpos : 0 < Fintype.card S := Fintype.card_pos_iff.mpr hne.to_subtype
    have hle : Fintype.card S ≤ m := by
      rw [Fintype.card_coe]
      exact hcard x
    let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
    refine ⟨fun j ↦ (e.symm ⟨j.val % Fintype.card S, Nat.mod_lt j.val hpos⟩).val, ?_⟩
    rw [← Order.coe_maxAboveFinset]
    ext y
    simp only [Set.mem_range, Finset.mem_coe]
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨j, rfl⟩
      exact (e.symm _).property
    · let k := e ⟨y, hy⟩
      refine ⟨⟨k.val, k.isLt.trans_le hle⟩, ?_⟩
      have hmod : (⟨k.val % Fintype.card S, Nat.mod_lt k.val hpos⟩ : Fin (Fintype.card S)) = k := by
        ext
        exact Nat.mod_eq_of_lt k.isLt
      rw [hmod]
      exact congrArg Subtype.val (e.symm_apply_apply ⟨y, hy⟩)
  choose σ hσ using hsurj_max
  let g : X → LeePoset m →ₚₚ X := fun x ↦
    { toFun := fun
        | .bot => x
        | .atom j => σ x j
      monotone' := fun w₁ w₂ hle ↦ by
        cases w₁ with
        | bot =>
          cases w₂ with
          | bot => exact le_rfl
          | atom j =>
            have hmem : σ x j ∈ Order.maxAbove x := hσ x ▸ Set.mem_range_self j
            exact (Order.mem_maxAbove_iff.mp hmem).1
        | atom i =>
          cases w₂ with
          | bot => exact False.elim hle
          | atom j =>
            obtain rfl : i = j := hle
            exact le_rfl
      map_maxAbove' := fun w ↦ by
        cases w with
        | bot =>
          rw [LeePoset.maxAbove_bot hm, ← Set.range_comp]
          exact hσ x
        | atom j =>
          have hmem : σ x j ∈ Order.maxAbove x := hσ x ▸ Set.mem_range_self j
          rw [LeePoset.maxAbove_atom, Set.image_singleton,
            Order.maxAbove_eq_singleton (Order.mem_maxAbove_iff.mp hmem).2] }
  let φ : X → FirstOrder.Language.Hom FirstOrder.Language.pAlgLanguage
      (UpperSet X)ᵒᵈ (LeeAlgebra m) :=
    fun x ↦ ((LeeAlgebra.dualLeePosetEquiv m).symm.toPAlgHom.comp
      (PPMorphism.dualHom (g x))).toLanguageHom
  let Φ := FirstOrder.Language.Hom.pi φ
  have hΦ_inj : Function.Injective Φ := by
    intro U V hUV
    apply OrderDual.ofDual_inj.mp
    ext x
    have hx := congr_fun hUV x
    change (LeeAlgebra.dualLeePosetEquiv m).symm (PPMorphism.dualHom (g x) U) =
      (LeeAlgebra.dualLeePosetEquiv m).symm (PPMorphism.dualHom (g x) V) at hx
    have hdual : PPMorphism.dualHom (g x) U = PPMorphism.dualHom (g x) V :=
      (LeeAlgebra.dualLeePosetEquiv m).symm.injective hx
    have hbot := congrArg
      (fun W : (UpperSet (LeePoset m))ᵒᵈ ↦
        LeePoset.bot ∈ (OrderDual.ofDual W : UpperSet (LeePoset m))) hdual
    change (x ∈ (OrderDual.ofDual U : UpperSet X)) =
      (x ∈ (OrderDual.ofDual V : UpperSet X)) at hbot
    exact eq_iff_iff.mp hbot
  exact (FirstOrder.Language.Variety.Models.pi
    fun _ : X ↦ FirstOrder.Language.leeAlgebra_models_leeVariety m).of_injective Φ hΦ_inj

end UpperSet

/-! ### Combinatorial Generators and Term Generation on `(UpperSet (FreePAlgebraPoset m k))ᵒᵈ` -/

namespace ComplPseudocomplementedLattice

namespace FreePAlgebraPoset

private lemma mem_dual_finsetInf_iff {X ι : Type*} [Preorder X] (s : Finset ι)
    (f : ι → (UpperSet X)ᵒᵈ) (x : X) :
    x ∈ (OrderDual.ofDual (s.inf f) : UpperSet X) ↔
      ∀ i ∈ s, x ∈ (OrderDual.ofDual (f i) : UpperSet X) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.inf_empty, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, iff_true]
    exact UpperSet.mem_bot
  | insert a t ha ih =>
    rw [Finset.inf_insert]
    change (x ∈ (OrderDual.ofDual (f a) : UpperSet X) ∧
      x ∈ (OrderDual.ofDual (t.inf f) : UpperSet X)) ↔ _
    rw [ih, Finset.forall_mem_insert]

private lemma mem_dual_finsetSup_iff {X ι : Type*} [Preorder X] (s : Finset ι)
    (f : ι → (UpperSet X)ᵒᵈ) (x : X) :
    x ∈ (OrderDual.ofDual (s.sup f) : UpperSet X) ↔
      ∃ i ∈ s, x ∈ (OrderDual.ofDual (f i) : UpperSet X) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty, Finset.notMem_empty, false_and, exists_false, iff_false]
    exact UpperSet.notMem_top
  | insert a t ha ih =>
    rw [Finset.sup_insert]
    change (x ∈ (OrderDual.ofDual (f a) : UpperSet X) ∨
      x ∈ (OrderDual.ofDual (t.sup f) : UpperSet X)) ↔ _
    rw [ih, Finset.exists_mem_insert]

/-- The $i$-th canonical generator upper set $\{p \in \mathbf{P}_{m,k} \mid i \in p.\mathrm{gens}\}$
in `(UpperSet (FreePAlgebraPoset m k))ᵒᵈ`. -/
@[expose]
def genDual (m k : ℕ) (i : Fin k) : (UpperSet (FreePAlgebraPoset m k))ᵒᵈ :=
  OrderDual.toDual ⟨{p : FreePAlgebraPoset m k | i ∈ p.gens}, fun _ _ hpq hi ↦ hpq.2 hi⟩

/-- Definitional expansion of `FreePAlgebraPoset.genDual`. -/
theorem genDual_def (m k : ℕ) (i : Fin k) :
    genDual m k i =
      OrderDual.toDual ⟨{p : FreePAlgebraPoset m k | i ∈ p.gens}, fun _ _ hpq hi ↦ hpq.2 hi⟩ :=
  rfl

/-- Membership in `FreePAlgebraPoset.genDual m k i` characterizes `i ∈ p.gens`. -/
@[simp, grind =]
theorem mem_genDual_iff {m k : ℕ} {i : Fin k} {p : FreePAlgebraPoset m k} :
    p ∈ (OrderDual.ofDual (genDual m k i) : UpperSet (FreePAlgebraPoset m k)) ↔ i ∈ p.gens :=
  Iff.rfl

/-- For all `m, k : ℕ`, `(UpperSet (FreePAlgebraPoset m k))ᵒᵈ` models `leeVariety m`. -/
theorem dual_models_leeVariety (m k : ℕ) :
    (FirstOrder.Language.leeVariety m).Models (UpperSet (FreePAlgebraPoset m k))ᵒᵈ := by
  by_cases hm : m = 0
  · subst hm
    rw [FirstOrder.Language.models_leeVariety_iff]
    refine ⟨UpperSet.models_pAlgVariety (FreePAlgebraPoset 0 k), ?_⟩
    rw [FirstOrder.Language.satisfiesEquation_iff]
    intro v
    let v' : Fin 1 → (UpperSet (FreePAlgebraPoset 0 k))ᵒᵈ := v
    change v' 0 ⊔ (v' 0)ᶜ = (⊤ : (UpperSet (FreePAlgebraPoset 0 k))ᵒᵈ)
    apply OrderDual.ofDual_inj.mp
    ext p
    change (p ∈ (OrderDual.ofDual (v' 0) : UpperSet (FreePAlgebraPoset 0 k)) ∨
      p ∈ (OrderDual.ofDual (v' 0)ᶜ : UpperSet (FreePAlgebraPoset 0 k))) ↔
      p ∈ (⊥ : UpperSet (FreePAlgebraPoset 0 k))
    simp only [UpperSet.mem_bot, iff_true, UpperSet.mem_dual_compl_iff]
    by_cases hp : p ∈ (OrderDual.ofDual (v' 0) : UpperSet (FreePAlgebraPoset 0 k))
    · exact Or.inl hp
    · exact Or.inr fun q hpq ↦ (le_iff_eq_of_zero.mp hpq) ▸ hp
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
    exact UpperSet.models_leeVariety_of_card_maxAboveFinset_le hm1 (card_maxAboveFinset_le hm1)

/-- The canonical generator family `genDual m k` generates `(UpperSet (FreePAlgebraPoset m k))ᵒᵈ`
under the `pAlgLanguage` operations: `Term.evalHom (genDual m k)` is surjective. -/
theorem evalHom_genDual_surjective (m k : ℕ) :
    Function.Surjective
      (FirstOrder.Language.Term.evalHom (L := FirstOrder.Language.pAlgLanguage) (genDual m k)) := by
  classical
  let eval :=
    FirstOrder.Language.Term.evalHom (L := FirstOrder.Language.pAlgLanguage) (genDual m k)
  let S : Set (UpperSet (FreePAlgebraPoset m k))ᵒᵈ := Set.range eval
  have htop : (⊤ : (UpperSet (FreePAlgebraPoset m k))ᵒᵈ) ∈ S :=
    ⟨FirstOrder.Language.pAlgTop, rfl⟩
  have hbot : (⊥ : (UpperSet (FreePAlgebraPoset m k))ᵒᵈ) ∈ S :=
    ⟨FirstOrder.Language.pAlgBot, rfl⟩
  have hgen : ∀ i : Fin k, genDual m k i ∈ S :=
    fun i ↦ ⟨FirstOrder.Language.Term.var i, rfl⟩
  have hcompl : ∀ {U}, U ∈ S → Uᶜ ∈ S := by
    rintro U ⟨t, rfl⟩
    exact ⟨FirstOrder.Language.pAlgCompl t, rfl⟩
  have hsup : ∀ {U V}, U ∈ S → V ∈ S → U ⊔ V ∈ S := by
    rintro U V ⟨t₁, rfl⟩ ⟨t₂, rfl⟩
    exact ⟨FirstOrder.Language.pAlgSup t₁ t₂, rfl⟩
  have hinf : ∀ {U V}, U ∈ S → V ∈ S → U ⊓ V ∈ S := by
    rintro U V ⟨t₁, rfl⟩ ⟨t₂, rfl⟩
    exact ⟨FirstOrder.Language.pAlgInf t₁ t₂, rfl⟩
  have hfinInf : ∀ {ι : Type} (s : Finset ι) (f : ι → (UpperSet (FreePAlgebraPoset m k))ᵒᵈ),
      (∀ a ∈ s, f a ∈ S) → s.inf f ∈ S := by
    intro ι s f hf
    induction s using Finset.induction_on with
    | empty => simpa using htop
    | insert a t ha ih =>
      rw [Finset.inf_insert]
      exact hinf (hf a (Finset.mem_insert_self a t))
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
  have hfinSup : ∀ {ι : Type} (s : Finset ι) (f : ι → (UpperSet (FreePAlgebraPoset m k))ᵒᵈ),
      (∀ a ∈ s, f a ∈ S) → s.sup f ∈ S := by
    intro ι s f hf
    induction s using Finset.induction_on with
    | empty => simpa using hbot
    | insert a t ha ih =>
      rw [Finset.sup_insert]
      exact hsup (hf a (Finset.mem_insert_self a t))
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
  have hmem_compl : ∀ (i : Fin k) (p : FreePAlgebraPoset m k),
      p ∈ (OrderDual.ofDual (genDual m k i)ᶜ : UpperSet (FreePAlgebraPoset m k)) ↔
        ∀ w ∈ p.vals, w i = false := by
    intro i p
    rw [UpperSet.mem_dual_compl_iff_disjoint_maxAbove, maxAbove_eq_image, Set.disjoint_left]
    simp only [Set.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, SetLike.mem_coe, mem_genDual_iff, mem_ofVal_gens,
      Bool.not_eq_true]
  have hmem_compl_compl : ∀ (i : Fin k) (p : FreePAlgebraPoset m k),
      p ∈ (OrderDual.ofDual (genDual m k i)ᶜᶜ : UpperSet (FreePAlgebraPoset m k)) ↔
        ∀ w ∈ p.vals, w i = true := by
    intro i p
    rw [UpperSet.mem_dual_compl_compl_iff_maxAbove_subset, maxAbove_eq_image, Set.subset_def]
    simp only [Set.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, SetLike.mem_coe, mem_genDual_iff, mem_ofVal_gens]
  let Mv : (Fin k → Bool) → (UpperSet (FreePAlgebraPoset m k))ᵒᵈ := fun v ↦
    (Finset.univ.inf fun i : Fin k ↦ if v i then (genDual m k i)ᶜᶜ else (genDual m k i)ᶜ) ⊓
      ((Finset.univ.filter fun i : Fin k ↦ v i = true).inf (genDual m k))
  have hMv_mem : ∀ v : Fin k → Bool, Mv v ∈ S := fun v ↦
    hinf
      (hfinInf (Finset.univ : Finset (Fin k))
        (fun i : Fin k ↦ if v i then (genDual m k i)ᶜᶜ else (genDual m k i)ᶜ)
        fun i _ ↦ by
          by_cases hvi : v i = true
          · simp only [hvi, ↓reduceIte]; exact hcompl (hcompl (hgen i))
          · simp only [hvi, Bool.false_eq_true, ↓reduceIte]; exact hcompl (hgen i))
      (hfinInf (Finset.univ.filter fun i : Fin k ↦ v i = true) (genDual m k)
        fun i _ ↦ hgen i)
  have hMv_iff : ∀ (v : Fin k → Bool) (p : FreePAlgebraPoset m k),
      p ∈ (OrderDual.ofDual (Mv v) : UpperSet (FreePAlgebraPoset m k)) ↔ p = ofVal v := by
    intro v p
    change (p ∈ (OrderDual.ofDual
        (Finset.univ.inf fun i : Fin k ↦
          if v i then (genDual m k i)ᶜᶜ else (genDual m k i)ᶜ) :
          UpperSet (FreePAlgebraPoset m k)) ∧
      p ∈ (OrderDual.ofDual
        ((Finset.univ.filter fun i : Fin k ↦ v i = true).inf (genDual m k)) :
          UpperSet (FreePAlgebraPoset m k))) ↔ p = ofVal v
    rw [mem_dual_finsetInf_iff, mem_dual_finsetInf_iff]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun hp ↦ ?_⟩
    · have hw_eq : ∀ w ∈ p.vals, w = v := fun w hw ↦ by
        funext i
        have hi := h1 i (Finset.mem_univ i)
        cases hvi : v i
        · simp only [hvi, Bool.false_eq_true, ↓reduceIte, hmem_compl] at hi
          exact hi w hw
        · simp only [hvi, ↓reduceIte, hmem_compl_compl] at hi
          exact hi w hw
      have hvals : p.vals = {v} := by
        refine Finset.Subset.antisymm (fun w hw ↦ Finset.mem_singleton.mpr (hw_eq w hw)) ?_
        obtain ⟨w₀, hw₀⟩ := p.vals_nonempty
        exact Finset.singleton_subset_iff.mpr (hw_eq w₀ hw₀ ▸ hw₀)
      refine ext hvals ?_
      ext i
      rw [mem_ofVal_gens]
      refine ⟨fun hi ↦ p.gens_subset i hi v (hvals ▸ Finset.mem_singleton_self v), fun hvi ↦ ?_⟩
      exact mem_genDual_iff.mp (h2 i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩))
    · subst hp
      refine ⟨fun i _ ↦ ?_, fun i hi ↦ ?_⟩
      · cases hvi : v i
        · simp only [hvi, Bool.false_eq_true, ↓reduceIte, hmem_compl, ofVal_vals,
            Finset.mem_singleton, forall_eq]
        · simp only [hvi, ↓reduceIte, hmem_compl_compl, ofVal_vals,
            Finset.mem_singleton, forall_eq]
      · rw [mem_genDual_iff, mem_ofVal_gens]
        exact (Finset.mem_filter.mp hi).2
  have hMv_compl_iff : ∀ (v : Fin k → Bool) (p : FreePAlgebraPoset m k),
      p ∈ (OrderDual.ofDual (Mv v)ᶜ : UpperSet (FreePAlgebraPoset m k)) ↔ v ∉ p.vals := by
    intro v p
    rw [UpperSet.mem_dual_compl_iff_disjoint_maxAbove, maxAbove_eq_image, Set.disjoint_left]
    simp only [Set.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, SetLike.mem_coe, hMv_iff, ofVal_inj]
    exact ⟨fun h hv ↦ h v hv rfl, fun hv w hw hwv ↦ hv (hwv ▸ hw)⟩
  let prin : FreePAlgebraPoset m k → (UpperSet (FreePAlgebraPoset m k))ᵒᵈ := fun p ↦
    ((Finset.univ.filter fun v : Fin k → Bool ↦ v ∉ p.vals).inf fun v ↦ (Mv v)ᶜ) ⊓
      (p.gens.inf (genDual m k))
  have hprin_mem : ∀ p : FreePAlgebraPoset m k, prin p ∈ S := fun p ↦
    hinf (hfinInf _ _ fun v _ ↦ hcompl (hMv_mem v)) (hfinInf _ _ fun i _ ↦ hgen i)
  have hprin_iff : ∀ p q : FreePAlgebraPoset m k,
      q ∈ (OrderDual.ofDual (prin p) : UpperSet (FreePAlgebraPoset m k)) ↔ p ≤ q := by
    intro p q
    change (q ∈ (OrderDual.ofDual
        ((Finset.univ.filter fun v : Fin k → Bool ↦ v ∉ p.vals).inf fun v ↦ (Mv v)ᶜ) :
          UpperSet (FreePAlgebraPoset m k)) ∧
      q ∈ (OrderDual.ofDual (p.gens.inf (genDual m k)) :
          UpperSet (FreePAlgebraPoset m k))) ↔ p ≤ q
    rw [mem_dual_finsetInf_iff, mem_dual_finsetInf_iff, le_iff]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun v hvq ↦ ?_, fun i hip ↦ mem_genDual_iff.mp (h2 i hip)⟩,
      fun ⟨hvals, hgens⟩ ↦ ⟨fun v hv ↦ ?_, fun i hip ↦ mem_genDual_iff.mpr (hgens hip)⟩⟩
    · by_contra hvp
      exact (hMv_compl_iff v q).mp (h1 v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvp⟩)) hvq
    · rw [hMv_compl_iff]
      exact fun hvq ↦ (Finset.mem_filter.mp hv).2 (hvals hvq)
  intro U
  let W : (UpperSet (FreePAlgebraPoset m k))ᵒᵈ :=
    ((Finset.univ : Finset (FreePAlgebraPoset m k)).filter
      fun p ↦ p ∈ (OrderDual.ofDual U : UpperSet (FreePAlgebraPoset m k))).sup prin
  have hW_mem : W ∈ S := hfinSup _ _ fun p _ ↦ hprin_mem p
  have hWU : W = U := by
    apply OrderDual.ofDual_inj.mp
    refine SetLike.ext fun q ↦ ?_
    change q ∈ (OrderDual.ofDual
        (((Finset.univ : Finset (FreePAlgebraPoset m k)).filter
          fun p ↦ p ∈ (OrderDual.ofDual U : UpperSet (FreePAlgebraPoset m k))).sup prin) :
          UpperSet (FreePAlgebraPoset m k)) ↔
      q ∈ (OrderDual.ofDual U : UpperSet (FreePAlgebraPoset m k))
    rw [mem_dual_finsetSup_iff]
    refine ⟨?_, fun hqU ↦ ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqU⟩,
      (hprin_iff q q).mpr le_rfl⟩⟩
    rintro ⟨p, hp, hpq⟩
    exact (OrderDual.ofDual U : UpperSet (FreePAlgebraPoset m k)).upper
      ((hprin_iff p q).mp hpq) (Finset.mem_filter.mp hp).2
  exact hWU ▸ hW_mem

end FreePAlgebraPoset

end ComplPseudocomplementedLattice

/-! ### Free Algebras, Finite-Variable Factorization, and Combinatorial Duality -/

namespace FirstOrder.Language

namespace Quasivariety

/-- Every homomorphism out of a finite `pAlgLanguage`-structure `B` into a quasivariety free
algebra `Quasivariety.freeObj Q X` factors through an injective homomorphism out of a finitely
generated free algebra `Quasivariety.freeObj Q (Fin k)`. -/
theorem exists_fin_factorization_of_finite (Q : pAlgLanguage.Quasivariety)
    {X : Type w} {B : Type w'} [pAlgLanguage.Structure B] [Finite B]
    (φ : B →[pAlgLanguage] freeObj Q X) :
    ∃ (k : ℕ) (ψ : B →[pAlgLanguage] freeObj Q (Fin k))
      (ι : freeObj Q (Fin k) →[pAlgLanguage] freeObj Q X),
      Function.Injective ι ∧ ι.comp ψ = φ := by
  by_cases hX : IsEmpty X
  · let j : Fin 0 → X := Fin.elim0
    let r : X → Fin 0 := isEmptyElim
    refine ⟨0, (freeMap Q r).comp φ, freeMap Q j,
      freeMap_injective_of_leftInverse Q (r := r) (fun i ↦ Fin.elim0 i), ?_⟩
    ext b
    have hid : (freeMap Q j).comp (freeMap Q r) = Hom.id pAlgLanguage (freeObj Q X) := by
      rw [← freeMap_comp, show j ∘ r = id from funext fun x ↦ isEmptyElim x, freeMap_id]
    exact DFunLike.congr_fun hid (φ b)
  · classical
    obtain ⟨x₀⟩ := not_isEmpty_iff.mp hX
    let _ : Fintype B := Fintype.ofFinite B
    have hsurj : Function.Surjective (Term.evalHom (L := pAlgLanguage) (freeVar Q X)) :=
      evalHom_freeVar_surjective Q X
    choose t ht using fun b : B ↦ hsurj (φ b)
    let S : Finset X := insert x₀ (Finset.univ.biUnion fun b : B ↦ (t b).varFinset)
    let k := Fintype.card S
    let e : Fin k ≃ S := (Fintype.equivFin S).symm
    let j : Fin k → X := fun i ↦ (e i).val
    let r : X → Fin k := fun x ↦
      if hx : x ∈ S then e.symm ⟨x, hx⟩ else e.symm ⟨x₀, Finset.mem_insert_self _ _⟩
    have hrj : Function.LeftInverse r j := fun i ↦ by
      dsimp only [j, r]
      split_ifs
      · exact e.symm_apply_apply i
      · exact absurd (e i).property ‹_›
    refine ⟨k, (freeMap Q r).comp φ, freeMap Q j, freeMap_injective_of_leftInverse Q hrj, ?_⟩
    ext b
    change freeMap Q j (freeMap Q r (φ b)) = φ b
    have hcomp : freeMap Q j (freeMap Q r (φ b)) = freeMap Q (j ∘ r) (φ b) := by
      rw [freeMap_comp]
      rfl
    rw [hcomp, ← ht b, Term.evalHom_apply, freeMap_realize_freeVar]
    refine Term.realize_congr_varFinset (t b) fun y hy ↦ ?_
    have hyS : y ∈ S :=
      Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, hy⟩)
    dsimp only [Function.comp_apply, j, r]
    split_ifs
    exact congrArg (freeVar Q X) (congrArg Subtype.val (e.apply_symm_apply ⟨y, ‹_›⟩))

end Quasivariety

/-! ### Canonical Free Algebras in $\mathsf{Pa}_m$ and $\mathsf{Pa}$ -/

/-- The free algebra on generator type `X` in the $m$-th Lee variety `leeVariety m`. -/
@[expose]
def leeFreeAlgebra (m : ℕ) (X : Type w) : Type w :=
  (Quasivariety.freeObj (leeVariety m).toQuasivariety X).carrier

/-- Definitional expansion of `FirstOrder.Language.leeFreeAlgebra`. -/
theorem leeFreeAlgebra_def (m : ℕ) (X : Type w) :
    leeFreeAlgebra m X = (Quasivariety.freeObj (leeVariety m).toQuasivariety X).carrier :=
  rfl

/-- Canonical `pAlgLanguage.Structure` on `leeFreeAlgebra m X`. -/
instance instStructureLeeFreeAlgebra (m : ℕ) (X : Type w) :
    pAlgLanguage.Structure (leeFreeAlgebra m X) :=
  (Quasivariety.freeObj (leeVariety m).toQuasivariety X).str

/-- `leeFreeAlgebra m X` models `leeVariety m`. -/
theorem leeFreeAlgebra_models_leeVariety (m : ℕ) (X : Type w) :
    (leeVariety m).Models (leeFreeAlgebra m X) :=
  ((leeVariety m).toQuasivariety_models_iff _).mp
    (Quasivariety.freeObj (leeVariety m).toQuasivariety X).models

/-- Canonical generator insertion `X → leeFreeAlgebra m X`. -/
@[expose]
def leeFreeVar (m : ℕ) (X : Type w) : X → leeFreeAlgebra m X :=
  Quasivariety.freeVar (leeVariety m).toQuasivariety X

/-- Definitional expansion of `FirstOrder.Language.leeFreeVar`. -/
theorem leeFreeVar_def (m : ℕ) (X : Type w) :
    leeFreeVar m X = Quasivariety.freeVar (leeVariety m).toQuasivariety X :=
  rfl

/-- Universal lift of a valuation `v : X → B` into a model `B` of `leeVariety m`. -/
@[expose]
def leeFreeLift {m : ℕ} {X : Type w} {B : Type w'} [pAlgLanguage.Structure B]
    (hB : (leeVariety m).Models B) (v : X → B) : leeFreeAlgebra m X →[pAlgLanguage] B :=
  Quasivariety.freeLift
    (B := Quasivariety.ModelCat.of (leeVariety m).toQuasivariety B
      (((leeVariety m).toQuasivariety_models_iff B).mpr hB)) v

/-- Definitional expansion of `FirstOrder.Language.leeFreeLift`. -/
theorem leeFreeLift_def {m : ℕ} {X : Type w} {B : Type w'} [pAlgLanguage.Structure B]
    (hB : (leeVariety m).Models B) (v : X → B) :
    leeFreeLift hB v =
      Quasivariety.freeLift
        (B := Quasivariety.ModelCat.of (leeVariety m).toQuasivariety B
          (((leeVariety m).toQuasivariety_models_iff B).mpr hB)) v :=
  rfl

/-- Evaluating `leeFreeLift hB v` on `leeFreeVar m X x` returns `v x`. -/
@[simp, grind =]
theorem leeFreeLift_leeFreeVar {m : ℕ} {X : Type w} {B : Type w'} [pAlgLanguage.Structure B]
    (hB : (leeVariety m).Models B) (v : X → B) (x : X) :
    leeFreeLift hB v (leeFreeVar m X x) = v x :=
  Quasivariety.freeLift_freeVar _ x

/-- Two `pAlgLanguage`-homomorphisms out of `leeFreeAlgebra m X` are equal if they agree on all
generators `leeFreeVar m X x`. -/
theorem leeFreeAlgebra_hom_ext {m : ℕ} {X : Type w} {B : Type w'} [pAlgLanguage.Structure B]
    {φ ψ : leeFreeAlgebra m X →[pAlgLanguage] B}
    (h : ∀ x : X, φ (leeFreeVar m X x) = ψ (leeFreeVar m X x)) : φ = ψ :=
  Quasivariety.freeObj_hom_ext h

/-- Canonical `pAlgLanguage`-isomorphism identifying `leeFreeAlgebra m X` with
`Quasivariety.freeObj (leeVariety m).toQuasivariety X`. -/
@[expose]
def leeFreeAlgebraEquivFreeObj (m : ℕ) (X : Type w) :
    leeFreeAlgebra m X ≃[pAlgLanguage] Quasivariety.freeObj (leeVariety m).toQuasivariety X :=
  Equiv.refl pAlgLanguage (leeFreeAlgebra m X)

/-- `leeFreeAlgebraEquivFreeObj` identifies `leeFreeVar` with `Quasivariety.freeVar`. -/
@[simp, grind =]
theorem leeFreeAlgebraEquivFreeObj_leeFreeVar (m : ℕ) (X : Type w) (x : X) :
    leeFreeAlgebraEquivFreeObj m X (leeFreeVar m X x) =
      Quasivariety.freeVar (leeVariety m).toQuasivariety X x :=
  rfl

/-- `(leeFreeAlgebraEquivFreeObj m X).symm` maps `Quasivariety.freeVar` to `leeFreeVar`. -/
@[simp, grind =]
theorem leeFreeAlgebraEquivFreeObj_symm_freeVar (m : ℕ) (X : Type w) (x : X) :
    (leeFreeAlgebraEquivFreeObj m X).symm
        (Quasivariety.freeVar (leeVariety m).toQuasivariety X x) =
      leeFreeVar m X x :=
  rfl

private lemma satisfiesEquation_of_models_leeVariety {m : ℕ} {M : Type w}
    [pAlgLanguage.Structure M] (hM : (leeVariety m).Models M) {α : Type*}
    {t₁ t₂ : pAlgLanguage.Term α} (hLee : SatisfiesEquation (LeeAlgebra m) t₁ t₂) :
    SatisfiesEquation M t₁ t₂ := by
  have hUlift : SatisfiesEquation (ULift.{w} (LeeAlgebra m)) t₁ t₂ :=
    ((Equiv.ulift pAlgLanguage (LeeAlgebra m)).satisfiesEquation_iff).mpr hLee
  obtain ⟨P, ⟨ι, fam, hfam, ⟨eP⟩⟩, ⟨emb⟩⟩ :=
    (models_leeVariety_iff_mem_classS_classP_ulift m
      (CategoryTheory.Bundled.of (c := pAlgLanguage.Structure) M)).mp hM
  have hPi : SatisfiesEquation (∀ i : ι, fam i) t₁ t₂ :=
    SatisfiesEquation.pi fun i ↦ by
      rw [Set.mem_singleton_iff.mp (hfam i)]
      exact hUlift
  exact emb.satisfiesEquation (eP.satisfiesEquation_iff.mpr hPi)

private lemma leeFreeAlgebra_satisfies_equationalCongruence (m : ℕ) (X : Type w)
    ⦃t₁ t₂ : pAlgLanguage.Term X⦄
    (ht : equationalCongruence (leeVarietyClass.{w'} m) X t₁ t₂) :
    SatisfiesEquation (leeFreeAlgebra m X) t₁ t₂ := by
  have hUliftMem :
      CategoryTheory.Bundled.of (c := pAlgLanguage.Structure) (ULift.{w'} (LeeAlgebra m)) ∈
        leeVarietyClass.{w'} m :=
    (leeAlgebra_models_leeVariety m).of_equiv (Equiv.ulift pAlgLanguage (LeeAlgebra m)).symm
  have hLee : SatisfiesEquation (LeeAlgebra m) t₁ t₂ :=
    ((Equiv.ulift pAlgLanguage (LeeAlgebra m)).satisfiesEquation_iff).mp
      (equationalCongruence_rel.mp ht _ hUliftMem)
  exact satisfiesEquation_of_models_leeVariety (leeFreeAlgebra_models_leeVariety m X) hLee

private lemma leeVariety_models_freeAlgebra (m : ℕ) (X : Type w) :
    (leeVariety m).Models (FreeAlgebra (leeVarietyClass.{w'} m) X) :=
  (Variety.Models.pi fun j : FreeAlgebra.SeparatingIdx (leeVarietyClass.{w'} m) X ↦
    (mem_leeVarietyClass_iff m _).mp
      (FreeAlgebra.separatingStruct_mem (leeVarietyClass.{w'} m) X j)).of_injective
    (FreeAlgebra.residualHom (leeVarietyClass.{w'} m) X)
    (FreeAlgebra.residualHom_injective (leeVarietyClass.{w'} m) X)

private noncomputable def leeFreeToFreeAlgHom (m : ℕ) (X : Type w) :
    leeFreeAlgebra m X →[pAlgLanguage] FreeAlgebra (leeVarietyClass.{w'} m) X :=
  leeFreeLift (leeVariety_models_freeAlgebra.{w, w'} m X)
    (FreeAlgebra.iot (leeVarietyClass.{w'} m) X)

private noncomputable def freeAlgToLeeFreeHom (m : ℕ) (X : Type w) :
    FreeAlgebra (leeVarietyClass.{w'} m) X →[pAlgLanguage] leeFreeAlgebra m X :=
  FreeAlgebra.lift (leeFreeAlgebra_satisfies_equationalCongruence.{w, w'} m X) (leeFreeVar m X)

private lemma leeFreeToFreeAlgHom_left_inv (m : ℕ) (X : Type w) (a : leeFreeAlgebra m X) :
    freeAlgToLeeFreeHom.{w, w'} m X (leeFreeToFreeAlgHom.{w, w'} m X a) = a := by
  have hleft :
      (freeAlgToLeeFreeHom.{w, w'} m X).comp (leeFreeToFreeAlgHom.{w, w'} m X) =
        Hom.id pAlgLanguage (leeFreeAlgebra m X) :=
    leeFreeAlgebra_hom_ext fun x ↦ by
      change freeAlgToLeeFreeHom.{w, w'} m X (leeFreeToFreeAlgHom.{w, w'} m X (leeFreeVar m X x)) =
        leeFreeVar m X x
      simp only [leeFreeToFreeAlgHom, freeAlgToLeeFreeHom, leeFreeLift_leeFreeVar,
        FreeAlgebra.lift_iot]
  exact DFunLike.congr_fun hleft a

private lemma leeFreeToFreeAlgHom_right_inv (m : ℕ) (X : Type w)
    (b : FreeAlgebra (leeVarietyClass.{w'} m) X) :
    leeFreeToFreeAlgHom.{w, w'} m X (freeAlgToLeeFreeHom.{w, w'} m X b) = b := by
  have hright :
      (leeFreeToFreeAlgHom.{w, w'} m X).comp (freeAlgToLeeFreeHom.{w, w'} m X) =
        Hom.id pAlgLanguage (FreeAlgebra (leeVarietyClass.{w'} m) X) :=
    FreeAlgebra.hom_ext fun x ↦ by
      change leeFreeToFreeAlgHom.{w, w'} m X
          (freeAlgToLeeFreeHom.{w, w'} m X (FreeAlgebra.iot (leeVarietyClass.{w'} m) X x)) =
        FreeAlgebra.iot (leeVarietyClass.{w'} m) X x
      simp only [leeFreeToFreeAlgHom, freeAlgToLeeFreeHom, FreeAlgebra.lift_iot,
        leeFreeLift_leeFreeVar]
  exact DFunLike.congr_fun hright b

/-- Canonical `pAlgLanguage`-isomorphism between `leeFreeAlgebra m X` and Birkhoff's equational
free algebra `FreeAlgebra (leeVarietyClass.{w'} m) X`. -/
noncomputable def leeFreeAlgebraEquivFreeAlgebra (m : ℕ) (X : Type w) :
    leeFreeAlgebra m X ≃[pAlgLanguage] FreeAlgebra (leeVarietyClass.{w'} m) X where
  toEquiv :=
    { toFun := leeFreeToFreeAlgHom.{w, w'} m X
      invFun := freeAlgToLeeFreeHom.{w, w'} m X
      left_inv := leeFreeToFreeAlgHom_left_inv.{w, w'} m X
      right_inv := leeFreeToFreeAlgHom_right_inv.{w, w'} m X }
  map_fun' := (leeFreeToFreeAlgHom.{w, w'} m X).map_fun'
  map_rel' := @fun _ r ↦ Empty.elim r

/-- `leeFreeAlgebraEquivFreeAlgebra` maps `leeFreeVar m X x` to `FreeAlgebra.iot _ X x`. -/
@[simp, grind =]
theorem leeFreeAlgebraEquivFreeAlgebra_leeFreeVar (m : ℕ) (X : Type w) (x : X) :
    (leeFreeAlgebraEquivFreeAlgebra.{w, w'} m X) (leeFreeVar m X x) =
      FreeAlgebra.iot (leeVarietyClass.{w'} m) X x := by
  change leeFreeToFreeAlgHom.{w, w'} m X (leeFreeVar m X x) = _
  unfold leeFreeToFreeAlgHom
  exact leeFreeLift_leeFreeVar (leeVariety_models_freeAlgebra.{w, w'} m X)
    (FreeAlgebra.iot (leeVarietyClass.{w'} m) X) x

/-- `(leeFreeAlgebraEquivFreeAlgebra m X).symm` maps `FreeAlgebra.iot _ X x` to
`leeFreeVar m X x`. -/
@[simp, grind =]
theorem leeFreeAlgebraEquivFreeAlgebra_symm_iot (m : ℕ) (X : Type w) (x : X) :
    (leeFreeAlgebraEquivFreeAlgebra.{w, w'} m X).symm
        (FreeAlgebra.iot (leeVarietyClass.{w'} m) X x) =
      leeFreeVar m X x := by
  unfold leeFreeAlgebraEquivFreeAlgebra freeAlgToLeeFreeHom
  exact FreeAlgebra.lift_iot (L := pAlgLanguage)
    (leeFreeAlgebra_satisfies_equationalCongruence.{w, w'} m X) (leeFreeVar m X) x

/-- The free distributive $p$-algebra on generator type `X` in `pAlgVariety`. -/
@[expose]
def freePAlgebra (X : Type w) : Type w :=
  (Quasivariety.freeObj pAlgVariety.toQuasivariety X).carrier

/-- Definitional expansion of `FirstOrder.Language.freePAlgebra`. -/
theorem freePAlgebra_def (X : Type w) :
    freePAlgebra X = (Quasivariety.freeObj pAlgVariety.toQuasivariety X).carrier :=
  rfl

/-- Canonical `pAlgLanguage.Structure` on `freePAlgebra X`. -/
instance instStructureFreePAlgebra (X : Type w) : pAlgLanguage.Structure (freePAlgebra X) :=
  (Quasivariety.freeObj pAlgVariety.toQuasivariety X).str

/-- `freePAlgebra X` models `pAlgVariety`. -/
theorem freePAlgebra_models_pAlgVariety (X : Type w) : pAlgVariety.Models (freePAlgebra X) :=
  (pAlgVariety.toQuasivariety_models_iff _).mp
    (Quasivariety.freeObj pAlgVariety.toQuasivariety X).models

/-- Canonical generator insertion `X → freePAlgebra X`. -/
@[expose]
def freePAlgVar (X : Type w) : X → freePAlgebra X :=
  Quasivariety.freeVar pAlgVariety.toQuasivariety X

/-- Definitional expansion of `FirstOrder.Language.freePAlgVar`. -/
theorem freePAlgVar_def (X : Type w) :
    freePAlgVar X = Quasivariety.freeVar pAlgVariety.toQuasivariety X :=
  rfl

/-- Universal lift of a valuation `v : X → B` into a model `B` of `pAlgVariety`. -/
@[expose]
def freePAlgLift {X : Type w} {B : Type w'} [pAlgLanguage.Structure B]
    (hB : pAlgVariety.Models B) (v : X → B) : freePAlgebra X →[pAlgLanguage] B :=
  Quasivariety.freeLift
    (B := Quasivariety.ModelCat.of pAlgVariety.toQuasivariety B
      ((pAlgVariety.toQuasivariety_models_iff B).mpr hB)) v

/-- Definitional expansion of `FirstOrder.Language.freePAlgLift`. -/
theorem freePAlgLift_def {X : Type w} {B : Type w'} [pAlgLanguage.Structure B]
    (hB : pAlgVariety.Models B) (v : X → B) :
    freePAlgLift hB v =
      Quasivariety.freeLift
        (B := Quasivariety.ModelCat.of pAlgVariety.toQuasivariety B
          ((pAlgVariety.toQuasivariety_models_iff B).mpr hB)) v :=
  rfl

/-- Evaluating `freePAlgLift hB v` on `freePAlgVar X x` returns `v x`. -/
@[simp, grind =]
theorem freePAlgLift_freePAlgVar {X : Type w} {B : Type w'} [pAlgLanguage.Structure B]
    (hB : pAlgVariety.Models B) (v : X → B) (x : X) :
    freePAlgLift hB v (freePAlgVar X x) = v x :=
  Quasivariety.freeLift_freeVar _ x

/-- Two `pAlgLanguage`-homomorphisms out of `freePAlgebra X` are equal if they agree on all
generators `freePAlgVar X x`. -/
theorem freePAlgebra_hom_ext {X : Type w} {B : Type w'} [pAlgLanguage.Structure B]
    {φ ψ : freePAlgebra X →[pAlgLanguage] B}
    (h : ∀ x : X, φ (freePAlgVar X x) = ψ (freePAlgVar X x)) : φ = ψ :=
  Quasivariety.freeObj_hom_ext h

/-- Canonical `pAlgLanguage`-isomorphism identifying `freePAlgebra X` with
`Quasivariety.freeObj pAlgVariety.toQuasivariety X`. -/
@[expose]
def freePAlgebraEquivFreeObj (X : Type w) :
    freePAlgebra X ≃[pAlgLanguage] Quasivariety.freeObj pAlgVariety.toQuasivariety X :=
  Equiv.refl pAlgLanguage (freePAlgebra X)

/-- `freePAlgebraEquivFreeObj` identifies `freePAlgVar` with `Quasivariety.freeVar`. -/
@[simp, grind =]
theorem freePAlgebraEquivFreeObj_freePAlgVar (X : Type w) (x : X) :
    freePAlgebraEquivFreeObj X (freePAlgVar X x) =
      Quasivariety.freeVar pAlgVariety.toQuasivariety X x :=
  rfl

/-- `(freePAlgebraEquivFreeObj X).symm` maps `Quasivariety.freeVar` to `freePAlgVar`. -/
@[simp, grind =]
theorem freePAlgebraEquivFreeObj_symm_freeVar (X : Type w) (x : X) :
    (freePAlgebraEquivFreeObj X).symm
        (Quasivariety.freeVar pAlgVariety.toQuasivariety X x) =
      freePAlgVar X x :=
  rfl

/-! ### Finite-Generator Combinatorial Duality Equivalences -/

private lemma exists_pAlgHom_leeAlgebra_genDual (m k : ℕ) (u : Fin k → LeeAlgebra m) :
    ∃ ψ : PAlgHom (UpperSet (FreePAlgebraPoset m k))ᵒᵈ (LeeAlgebra m),
      ∀ i : Fin k, ψ (FreePAlgebraPoset.genDual m k i) = u i := by
  classical
  let U : Fin k → (UpperSet (LeePoset m))ᵒᵈ := fun i ↦ LeeAlgebra.dualLeePosetEquiv m (u i)
  let valOf : LeePoset m → Fin k → Bool := fun w i ↦
    decide (w ∈ (OrderDual.ofDual (U i) : UpperSet (LeePoset m)))
  have hex_pp : ∃ f : LeePoset m →ₚₚ FreePAlgebraPoset m k,
      ∀ i : Fin k, PPMorphism.dualHom f (FreePAlgebraPoset.genDual m k i) = U i := by
    by_cases hm : m = 0
    · subst hm
      have hmax_bot : IsMax (LeePoset.bot : LeePoset 0) := fun y _ ↦ by
        cases y with
        | bot => exact le_rfl
        | atom j => exact Fin.elim0 j
      let f : LeePoset 0 →ₚₚ FreePAlgebraPoset 0 k :=
        { toFun := fun w ↦ FreePAlgebraPoset.ofVal (valOf w)
          monotone' := fun w₁ w₂ _ ↦ by
            cases w₁ with
            | atom j => exact Fin.elim0 j
            | bot =>
              cases w₂ with
              | atom j => exact Fin.elim0 j
              | bot => exact le_rfl
          map_maxAbove' := fun w ↦ by
            cases w with
            | atom j => exact Fin.elim0 j
            | bot =>
              rw [Order.maxAbove_eq_singleton hmax_bot, Set.image_singleton,
                Order.maxAbove_eq_singleton (FreePAlgebraPoset.isMax_ofVal _)] }
      refine ⟨f, fun i ↦ ?_⟩
      apply OrderDual.ofDual_inj.mp
      ext w
      cases w with
      | atom j => exact Fin.elim0 j
      | bot =>
        change i ∈ (FreePAlgebraPoset.ofVal (m := 0) (k := k) (valOf LeePoset.bot)).gens ↔
          LeePoset.bot ∈ (OrderDual.ofDual (U i) : UpperSet (LeePoset 0))
        simp [valOf]
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
      let pBot : FreePAlgebraPoset m k :=
        { vals := (Finset.univ : Finset (Fin m)).image fun j ↦ valOf (LeePoset.atom j)
          gens := (Finset.univ : Finset (Fin k)).filter fun i ↦
            LeePoset.bot ∈ (OrderDual.ofDual (U i) : UpperSet (LeePoset m))
          vals_nonempty := Finset.Nonempty.image ⟨⟨0, hm1⟩, Finset.mem_univ _⟩ _
          vals_card_le := (Finset.card_image_le).trans
            ((Finset.card_fin m).le.trans (le_max_left m 1))
          gens_subset := fun i hi v hv ↦ by
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
            have hbot : LeePoset.bot ∈ (OrderDual.ofDual (U i) : UpperSet (LeePoset m)) :=
              (Finset.mem_filter.mp hi).2
            have hatom : LeePoset.atom j ∈ (OrderDual.ofDual (U i) : UpperSet (LeePoset m)) :=
              (OrderDual.ofDual (U i) : UpperSet (LeePoset m)).upper
                (LeePoset.bot_le _) hbot
            exact decide_eq_true hatom
          gens_of_zero := fun hm0 ↦ absurd hm0 hm }
      let f : LeePoset m →ₚₚ FreePAlgebraPoset m k :=
        { toFun := fun
            | .bot => pBot
            | .atom j => FreePAlgebraPoset.ofVal (valOf (LeePoset.atom j))
          monotone' := fun w₁ w₂ hle ↦ by
            cases w₁ with
            | bot =>
              cases w₂ with
              | bot => exact le_rfl
              | atom j =>
                exact FreePAlgebraPoset.le_ofVal_iff.mpr
                  (Finset.mem_image_of_mem _ (Finset.mem_univ j))
            | atom j₁ =>
              cases w₂ with
              | bot => exact False.elim hle
              | atom j₂ =>
                obtain rfl : j₁ = j₂ := hle
                exact le_rfl
          map_maxAbove' := fun w ↦ by
            cases w with
            | atom j =>
              rw [LeePoset.maxAbove_atom, Set.image_singleton,
                Order.maxAbove_eq_singleton (FreePAlgebraPoset.isMax_ofVal _)]
            | bot =>
              rw [LeePoset.maxAbove_bot hm1, FreePAlgebraPoset.maxAbove_eq_image]
              ext q
              simp [pBot] }
      refine ⟨f, fun i ↦ ?_⟩
      apply OrderDual.ofDual_inj.mp
      ext w
      cases w with
      | bot =>
        change i ∈ pBot.gens ↔ LeePoset.bot ∈ (OrderDual.ofDual (U i) : UpperSet (LeePoset m))
        simp [pBot]
      | atom j =>
        change i ∈ (FreePAlgebraPoset.ofVal (m := m) (k := k) (valOf (LeePoset.atom j))).gens ↔
          LeePoset.atom j ∈ (OrderDual.ofDual (U i) : UpperSet (LeePoset m))
        simp [valOf]
  obtain ⟨f, hf⟩ := hex_pp
  refine ⟨(LeeAlgebra.dualLeePosetEquiv m).symm.toPAlgHom.comp (PPMorphism.dualHom f), fun i ↦ ?_⟩
  rw [PAlgHom.comp_apply, hf i, PAlgEquiv.toPAlgHom_apply]
  exact (LeeAlgebra.dualLeePosetEquiv m).symm_apply_apply (u i)

private noncomputable def leeFreeFinEquivHom (m k : ℕ) :
    leeFreeAlgebra m (Fin k) →[pAlgLanguage] (UpperSet (FreePAlgebraPoset m k))ᵒᵈ :=
  leeFreeLift (FreePAlgebraPoset.dual_models_leeVariety m k) (FreePAlgebraPoset.genDual m k)

private lemma leeFreeFinEquivHom_bijective (m k : ℕ) :
    Function.Bijective (leeFreeFinEquivHom m k) := by
  have hcomp :
      (leeFreeFinEquivHom m k).comp (Term.evalHom (leeFreeVar m (Fin k))) =
        Term.evalHom (FreePAlgebraPoset.genDual m k) :=
    Term.hom_ext fun i ↦ by
      rw [Hom.comp_apply]
      exact leeFreeLift_leeFreeVar (FreePAlgebraPoset.dual_models_leeVariety m k)
        (FreePAlgebraPoset.genDual m k) i
  have hsurj : Function.Surjective (leeFreeFinEquivHom m k) := fun U ↦ by
    obtain ⟨t, ht⟩ := FreePAlgebraPoset.evalHom_genDual_surjective m k U
    exact ⟨Term.evalHom (leeFreeVar m (Fin k)) t, by rwa [← hcomp, Hom.comp_apply] at ht⟩
  have hvar_surj :
      Function.Surjective (Term.evalHom (L := pAlgLanguage) (leeFreeVar m (Fin k))) :=
    Quasivariety.evalHom_freeVar_surjective (leeVariety m).toQuasivariety (Fin k)
  have hinj : Function.Injective (leeFreeFinEquivHom m k) := by
    intro a₁ a₂ hEq
    obtain ⟨t₁, rfl⟩ := hvar_surj a₁
    obtain ⟨t₂, rfl⟩ := hvar_surj a₂
    have htEq : Term.evalHom (FreePAlgebraPoset.genDual m k) t₁ =
        Term.evalHom (FreePAlgebraPoset.genDual m k) t₂ := by
      rw [← hcomp, Hom.comp_apply, Hom.comp_apply, hEq]
    have hLee : SatisfiesEquation (LeeAlgebra m) t₁ t₂ := by
      rw [satisfiesEquation_iff]
      intro u
      obtain ⟨ψ, hψ⟩ := exists_pAlgHom_leeAlgebra_genDual m k u
      let ψL := ψ.toLanguageHom
      have hu : u = ψL ∘ FreePAlgebraPoset.genDual m k := funext fun i ↦ (hψ i).symm
      have h1 : ψL (Term.evalHom (FreePAlgebraPoset.genDual m k) t₁) = Term.realize u t₁ := by
        rw [Term.evalHom_apply, ← HomClass.realize_term, ← hu]
      have h2 : ψL (Term.evalHom (FreePAlgebraPoset.genDual m k) t₂) = Term.realize u t₂ := by
        rw [Term.evalHom_apply, ← HomClass.realize_term, ← hu]
      rw [← h1, ← h2, htEq]
    have hFreeSat : SatisfiesEquation (leeFreeAlgebra m (Fin k)) t₁ t₂ :=
      satisfiesEquation_of_models_leeVariety (leeFreeAlgebra_models_leeVariety m (Fin k)) hLee
    exact satisfiesEquation_iff.mp hFreeSat (leeFreeVar m (Fin k))
  exact ⟨hinj, hsurj⟩

/-- Explicit `pAlgLanguage`-isomorphism between the $k$-generated free algebra `leeFreeAlgebra m
(Fin k)` in `leeVariety m` and `(UpperSet (FreePAlgebraPoset m k))ᵒᵈ`. -/
noncomputable def leeFreeFinEquiv (m k : ℕ) :
    leeFreeAlgebra m (Fin k) ≃[pAlgLanguage] (UpperSet (FreePAlgebraPoset m k))ᵒᵈ where
  toEquiv := _root_.Equiv.ofBijective (leeFreeFinEquivHom m k) (leeFreeFinEquivHom_bijective m k)
  map_fun' := (leeFreeFinEquivHom m k).map_fun'
  map_rel' := @fun _ r ↦ Empty.elim r

/-- `leeFreeFinEquiv m k` maps the $i$-th free generator `leeFreeVar m (Fin k) i` to
`FreePAlgebraPoset.genDual m k i`. -/
@[simp, grind =]
theorem leeFreeFinEquiv_leeFreeVar (m k : ℕ) (i : Fin k) :
    leeFreeFinEquiv m k (leeFreeVar m (Fin k) i) = FreePAlgebraPoset.genDual m k i := by
  unfold leeFreeFinEquiv leeFreeFinEquivHom
  exact leeFreeLift_leeFreeVar (FreePAlgebraPoset.dual_models_leeVariety m k)
    (FreePAlgebraPoset.genDual m k) i

private lemma exists_dualHom_evalHom_eq {B : Type*}
    [PaperLib.ComplPseudocomplementedLattice B] [IsDistribLattice B] (k : ℕ) (ν : Fin k → B) :
    ∃ ψ : PAlgHom (UpperSet (FreePAlgebraPoset (2 ^ k) k))ᵒᵈ (UpperSet (PrimeFilterSpectrum B))ᵒᵈ,
      ∀ i : Fin k, ψ (FreePAlgebraPoset.genDual (2 ^ k) k i) =
        PrimeFilterSpectrum.evalHom B (ν i) := by
  classical
  let val : PrimeFilterSpectrum B → Fin k → Bool := fun U i ↦ decide (ν i ∈ U)
  have hpow_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  let fFun : PrimeFilterSpectrum B → FreePAlgebraPoset (2 ^ k) k := fun P ↦
    { vals := (Finset.univ : Finset (Fin k → Bool)).filter fun v ↦
        ∃ U ∈ Order.maxAbove P, val U = v
      gens := (Finset.univ : Finset (Fin k)).filter fun i ↦ ν i ∈ P
      vals_nonempty := by
        obtain ⟨U, hPU, hUmax⟩ := PrimeFilterSpectrum.exists_le_isMax P
        exact ⟨val U, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ⟨U, Order.mem_maxAbove_iff.mpr ⟨hPU, hUmax⟩, rfl⟩⟩⟩
      vals_card_le := by
        have hle : ((Finset.univ : Finset (Fin k → Bool)).filter fun v ↦
            ∃ U ∈ Order.maxAbove P, val U = v).card ≤ Fintype.card (Fin k → Bool) :=
          Finset.card_le_univ _
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle
        exact hle.trans (le_max_left (2 ^ k) 1)
      gens_subset := fun i hi v hv ↦ by
        obtain ⟨U, hU, rfl⟩ := (Finset.mem_filter.mp hv).2
        exact decide_eq_true ((Order.mem_maxAbove_iff.mp hU).1 (Finset.mem_filter.mp hi).2)
      gens_of_zero := fun h0 ↦ absurd h0 (by omega) }
  have hfFun_max : ∀ {U : PrimeFilterSpectrum B}, IsMax U →
      fFun U = FreePAlgebraPoset.ofVal (val U) := by
    intro U hU
    apply FreePAlgebraPoset.ext
    · ext v
      simp [fFun, Order.maxAbove_eq_singleton hU, eq_comm]
    · ext i
      simp [fFun, val]
  let f : PrimeFilterSpectrum B →ₚₚ FreePAlgebraPoset (2 ^ k) k :=
    { toFun := fFun
      monotone' := fun P Q hPQ ↦ FreePAlgebraPoset.le_iff.mpr
        ⟨fun v hv ↦ by
          obtain ⟨U, hU, rfl⟩ := (Finset.mem_filter.mp hv).2
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ⟨U, Order.maxAbove_anti hPQ hU, rfl⟩⟩,
         fun i hi ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hPQ (Finset.mem_filter.mp hi).2⟩⟩
      map_maxAbove' := fun P ↦ by
        rw [FreePAlgebraPoset.maxAbove_eq_image]
        ext q
        simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          fFun]
        refine ⟨?_, ?_⟩
        · rintro ⟨U, hU, rfl⟩
          exact ⟨val U, ⟨U, hU, rfl⟩, (hfFun_max hU.2).symm⟩
        · rintro ⟨v, ⟨U, hU, rfl⟩, rfl⟩
          exact ⟨U, hU, hfFun_max hU.2⟩ }
  let ψ : PAlgHom (UpperSet (FreePAlgebraPoset (2 ^ k) k))ᵒᵈ
      (UpperSet (PrimeFilterSpectrum B))ᵒᵈ :=
    { toLatticeHom := (UpperSet.comapHom f.toOrderHom).toLatticeHom
      map_bot' := rfl
      map_compl' := fun V ↦ by
        apply OrderDual.ofDual_inj.mp
        ext P
        change f P ∈ (OrderDual.ofDual Vᶜ : UpperSet (FreePAlgebraPoset (2 ^ k) k)) ↔
          ∀ Q : PrimeFilterSpectrum B, P ≤ Q →
            f Q ∉ (OrderDual.ofDual V : UpperSet (FreePAlgebraPoset (2 ^ k) k))
        rw [UpperSet.mem_dual_compl_iff_disjoint_maxAbove, ← f.map_maxAbove P,
          Set.disjoint_image_left, Set.disjoint_left]
        refine ⟨fun hdisj Q hPQ hfQ ↦ ?_, fun h U hU hfU ↦ h U hU.1 hfU⟩
        obtain ⟨U, hQU, hUmax⟩ := PrimeFilterSpectrum.exists_le_isMax Q
        exact hdisj (Order.mem_maxAbove_iff.mpr ⟨hPQ.trans hQU, hUmax⟩)
          ((OrderDual.ofDual V : UpperSet (FreePAlgebraPoset (2 ^ k) k)).upper
            (f.monotone' hQU) hfQ) }
  refine ⟨ψ, fun i ↦ ?_⟩
  apply OrderDual.ofDual_inj.mp
  ext P
  change i ∈ (fFun P).gens ↔ ν i ∈ P
  simp [fFun]

private lemma evalHom_primeFilterSpectrum_injective (B : Type*)
    [PaperLib.ComplPseudocomplementedLattice B] [IsDistribLattice B] :
    Function.Injective (PrimeFilterSpectrum.evalHom B) := by
  intro a b hEq
  have hle : ∀ {x y : B},
      PrimeFilterSpectrum.evalHom B x = PrimeFilterSpectrum.evalHom B y → x ≤ y := by
    intro x y hxy
    by_contra hnot
    obtain ⟨P, hxP, hyP⟩ := PrimeFilterSpectrum.exists_mem_notMem hnot
    have hP := congrArg
      (fun U : (UpperSet (PrimeFilterSpectrum B))ᵒᵈ ↦
        P ∈ (OrderDual.ofDual U : UpperSet (PrimeFilterSpectrum B))) hxy
    exact hyP (hP.mp hxP)
  exact le_antisymm (hle hEq) (hle hEq.symm)

private lemma exists_hom_comp_genDual_injective {B : Type w} [str : pAlgLanguage.Structure B]
    (hB : pAlgVariety.Models B) {k : ℕ} (ν : Fin k → B) :
    ∃ (C : Type w) (_ : pAlgLanguage.Structure C)
      (ψ : (UpperSet (FreePAlgebraPoset (2 ^ k) k))ᵒᵈ →[pAlgLanguage] C)
      (ε : B →[pAlgLanguage] C),
      Function.Injective ε ∧
        ∀ i : Fin k, ψ (FreePAlgebraPoset.genDual (2 ^ k) k i) = ε (ν i) := by
  let _ := str
  obtain ⟨instP, instT, instD, rfl⟩ := (models_pAlgVariety_iff B).mp hB
  obtain ⟨ψ, hψ⟩ := exists_dualHom_evalHom_eq k ν
  refine ⟨(UpperSet (PrimeFilterSpectrum B))ᵒᵈ, inferInstance,
    ψ.toLanguageHom, (PrimeFilterSpectrum.evalHom B).toLanguageHom,
    evalHom_primeFilterSpectrum_injective B, fun i ↦ hψ i⟩

private noncomputable def freePAlgFinEquivHom (k : ℕ) :
    freePAlgebra (Fin k) →[pAlgLanguage] (UpperSet (FreePAlgebraPoset (2 ^ k) k))ᵒᵈ :=
  freePAlgLift (UpperSet.models_pAlgVariety (FreePAlgebraPoset (2 ^ k) k))
    (FreePAlgebraPoset.genDual (2 ^ k) k)

private lemma freePAlgFinEquivHom_bijective (k : ℕ) :
    Function.Bijective (freePAlgFinEquivHom k) := by
  have hcomp :
      (freePAlgFinEquivHom k).comp (Term.evalHom (freePAlgVar (Fin k))) =
        Term.evalHom (FreePAlgebraPoset.genDual (2 ^ k) k) :=
    Term.hom_ext fun i ↦ by
      rw [Hom.comp_apply]
      exact freePAlgLift_freePAlgVar (UpperSet.models_pAlgVariety (FreePAlgebraPoset (2 ^ k) k))
        (FreePAlgebraPoset.genDual (2 ^ k) k) i
  have hsurj : Function.Surjective (freePAlgFinEquivHom k) := fun U ↦ by
    obtain ⟨t, ht⟩ := FreePAlgebraPoset.evalHom_genDual_surjective (2 ^ k) k U
    exact ⟨Term.evalHom (freePAlgVar (Fin k)) t, by rwa [← hcomp, Hom.comp_apply] at ht⟩
  have hinj : Function.Injective (freePAlgFinEquivHom k) := by
    obtain ⟨C, _, ψ, ε, hε_inj, hcomm⟩ :=
      exists_hom_comp_genDual_injective (freePAlgebra_models_pAlgVariety (Fin k))
        (freePAlgVar (Fin k))
    have hEq : ψ.comp (freePAlgFinEquivHom k) = ε :=
      freePAlgebra_hom_ext fun i ↦ by
        rw [Hom.comp_apply, show (freePAlgFinEquivHom k) (freePAlgVar (Fin k) i) =
            FreePAlgebraPoset.genDual (2 ^ k) k i from
          freePAlgLift_freePAlgVar (UpperSet.models_pAlgVariety (FreePAlgebraPoset (2 ^ k) k))
            (FreePAlgebraPoset.genDual (2 ^ k) k) i]
        exact hcomm i
    intro a b hab
    apply hε_inj
    rw [← hEq, Hom.comp_apply, Hom.comp_apply, hab]
  exact ⟨hinj, hsurj⟩

/-- Explicit `pAlgLanguage`-isomorphism between the $k$-generated free distributive $p$-algebra
`freePAlgebra (Fin k)` and `(UpperSet (FreePAlgebraPoset (2 ^ k) k))ᵒᵈ`. -/
noncomputable def freePAlgFinEquiv (k : ℕ) :
    freePAlgebra (Fin k) ≃[pAlgLanguage] (UpperSet (FreePAlgebraPoset (2 ^ k) k))ᵒᵈ where
  toEquiv := _root_.Equiv.ofBijective (freePAlgFinEquivHom k) (freePAlgFinEquivHom_bijective k)
  map_fun' := (freePAlgFinEquivHom k).map_fun'
  map_rel' := @fun _ r ↦ Empty.elim r

/-- `freePAlgFinEquiv k` maps the $i$-th free generator `freePAlgVar (Fin k) i` to
`FreePAlgebraPoset.genDual (2 ^ k) k i`. -/
@[simp, grind =]
theorem freePAlgFinEquiv_freePAlgVar (k : ℕ) (i : Fin k) :
    freePAlgFinEquiv k (freePAlgVar (Fin k) i) = FreePAlgebraPoset.genDual (2 ^ k) k i := by
  unfold freePAlgFinEquiv freePAlgFinEquivHom
  exact freePAlgLift_freePAlgVar (UpperSet.models_pAlgVariety (FreePAlgebraPoset (2 ^ k) k))
    (FreePAlgebraPoset.genDual (2 ^ k) k) i

end FirstOrder.Language
