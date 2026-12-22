module

public import PaperLib.GroupTheory.Equations.DiophantineProblem

/-!
# Disjoint-Variable Conjunct Compiler for PE-Interpretations

Provides the disjoint-variable block compiler (`blockVar`, `varMap`, `compileConjuncts`) and its
semantic invariant (`ConjSat`, `satisfies_compileConjuncts_forward`,
`satisfies_compileConjuncts_backward`), together with block patching (`patchBlock`) and constant
substitution (`substSecondFormula`) used by both group and ring syntactic equation reductions.

## Main declarations

- `blockVar`, `varMap`, `compileConjuncts`, `primrec₂_compileConjuncts`.
- `ConjSat`, `conjSat_congr_lt`, `satisfies_compileConjuncts_forward`,
  `satisfies_compileConjuncts_backward`.
- `patchBlock`, `patchBlock_eq_self`, `patchBlock_lt`, `patchBlock_ne_block`.
- `substSecondWord`, `substSecondFormula`, `satisfies_substSecondFormula`.
- `conjSat_singleton_interp`, `conjSat_singleton_dom`, `conjSat_singleton_const`.

## References

* Laura Ciobanu, Albert Garreta, *Group equations with abelian predicates*, arXiv:2204.13946
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Encodable

lemma primrec₂_max : Primrec₂ (max : ℕ → ℕ → ℕ) :=
  Primrec₂.mk <| (Primrec.ite (Primrec.nat_le.comp Primrec.fst Primrec.snd)
    Primrec.snd Primrec.fst).of_eq fun _ ↦ max_def _ _

private lemma freeGroup_map_mk {α β : Type*} (f : α → β) (L : List (α × Bool)) :
    FreeGroup.map f (FreeGroup.mk L) = FreeGroup.mk (L.map fun p ↦ (f p.1, p.2)) := by
  have hId : (FreeGroup.lift (FreeGroup.of : β → FreeGroup β)) = MonoidHom.id _ := by ext x; simp
  rw [FreeGroup.map_eq_lift, FreeGroup.lift_mk]
  have hR := congrArg (fun φ : FreeGroup β →* FreeGroup β ↦
    φ (FreeGroup.mk (L.map fun p ↦ (f p.1, p.2)))) hId
  simpa [FreeGroup.lift_mk, List.map_map, Function.comp_def] using hR

private lemma primrec_renameVars_param {α ι : Type*} [Primcodable α] [Primcodable ι]
    {f : α → ℕ → ℕ} (hf : Primrec₂ f) :
    Primrec₂ fun (a : α) (Φ : GroupEqFormula ι) ↦ Φ.renameVars (f a) := by
  have hletter : Primrec₂ fun (a : α) (p : (ι ⊕ ℕ) × Bool) ↦ (Sum.map id (f a) p.1, p.2) :=
    Primrec₂.mk <| (Primrec.sumCasesOn (Primrec.fst.comp Primrec.snd)
      (Primrec.sumInl.comp Primrec.snd).to₂
      (Primrec.sumInr.comp (hf.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)).to₂).of_eq
      (fun p ↦ by rcases p with ⟨a, ⟨i | v, b⟩⟩ <;> rfl) |>.pair
      (Primrec.snd.comp Primrec.snd)
  have hW : Primrec₂ fun (a : α) (w : GroupEqWord ι) ↦ GroupEqWord.renameVars (f a) w :=
    Primrec₂.mk <| (FreeGroup.primrec_mk.comp (Primrec.list_map
      (FreeGroup.primrec_primToWord.comp Primrec.snd)
      (hletter.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂)).of_eq fun p ↦ by
        dsimp only
        rw [GroupEqWord.renameVars_def]
        conv_rhs => rw [← FreeGroup.mk_primToWord p.2, freeGroup_map_mk]
  have hA : Primrec₂ fun (a : α) (a' : GroupRelAtom ι) ↦ a'.renameVars (f a) :=
    Primrec₂.mk <| (GroupRelAtom.primrec₂_mk.comp (GroupRelAtom.primrec_rel.comp Primrec.snd)
      (Primrec.list_map (GroupRelAtom.primrec_args.comp Primrec.snd)
        (hW.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂)).of_eq
      fun p ↦ (GroupRelAtom.renameVars_def (f p.1) p.2).symm
  have hC : Primrec₂ fun (a : α) (c : GroupEqClause ι) ↦ c.renameVars (f a) :=
    Primrec₂.mk <| (GroupEqClause.primrec₂_mk.comp
      (Primrec.list_map (GroupEqClause.primrec_eqs.comp Primrec.snd)
        (hW.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂)
      (Primrec.list_map (GroupEqClause.primrec_atoms.comp Primrec.snd)
        (hA.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂)).of_eq
      fun p ↦ (GroupEqClause.renameVars_def (f p.1) p.2).symm
  exact Primrec₂.mk <| (Primrec.list_map Primrec.snd
    (Primrec₂.mk (hC.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))).of_eq fun p ↦
    (GroupEqFormula.renameVars_def (f p.1) p.2).symm

private lemma primrec₂_foldMax {α : Type*} [Primcodable α] :
    Primrec₂ fun (_ : α) (p : ℕ × ℕ) ↦ max p.1 p.2 :=
  Primrec₂.mk <| primrec₂_max.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)

private lemma primrec_varBound_formula {ι : Type*} [Primcodable ι] :
    Primrec (GroupEqFormula.varBound (ι := ι)) := by
  have hlet : Primrec fun p : (ι ⊕ ℕ) × Bool ↦ match p.1 with | .inl _ => 0 | .inr v => v + 1 :=
    (Primrec.sumCasesOn Primrec.fst (Primrec.const 0).to₂
      (Primrec.succ.comp Primrec.snd).to₂).of_eq fun p ↦ by rcases p with ⟨_ | _, _⟩ <;> rfl
  have hW : Primrec (GroupEqWord.varBound (ι := ι)) :=
    (Primrec.list_foldr (h := fun _ p ↦ max p.1 p.2)
      (Primrec.list_map FreeGroup.primrec_primToWord (hlet.comp Primrec.snd).to₂)
      (Primrec.const 0) primrec₂_foldMax).of_eq fun w ↦ (GroupEqWord.varBound_def w).symm
  have hA : Primrec (GroupRelAtom.varBound (ι := ι)) :=
    (Primrec.list_foldr (h := fun _ p ↦ max p.1 p.2)
      (Primrec.list_map GroupRelAtom.primrec_args (hW.comp Primrec.snd).to₂)
      (Primrec.const 0) primrec₂_foldMax).of_eq fun a ↦ (GroupRelAtom.varBound_def a).symm
  have hC : Primrec (GroupEqClause.varBound (ι := ι)) :=
    (primrec₂_max.comp
      (Primrec.list_foldr (h := fun _ p ↦ max p.1 p.2)
        (Primrec.list_map GroupEqClause.primrec_eqs (hW.comp Primrec.snd).to₂)
        (Primrec.const 0) primrec₂_foldMax)
      (Primrec.list_foldr (h := fun _ p ↦ max p.1 p.2)
        (Primrec.list_map GroupEqClause.primrec_atoms (hA.comp Primrec.snd).to₂)
        (Primrec.const 0) primrec₂_foldMax)).of_eq fun c ↦ (GroupEqClause.varBound_def c).symm
  exact (Primrec.list_foldr (h := fun _ p ↦ max p.1 p.2)
    (Primrec.list_map Primrec.id (hC.comp Primrec.snd).to₂)
    (Primrec.const 0) primrec₂_foldMax).of_eq fun Φ ↦ (GroupEqFormula.varBound_def Φ).symm

private lemma primrec_formula_and {ι : Type*} [Primcodable ι] :
    Primrec₂ (GroupEqFormula.and (ι := ι)) :=
  Primrec₂.mk <| (Primrec.list_flatMap Primrec.fst
    (Primrec.list_map (Primrec.snd.comp Primrec.fst)
      (GroupEqClause.primrec₂_mk.comp
        (Primrec.list_append.comp (GroupEqClause.primrec_eqs.comp (Primrec.snd.comp Primrec.fst))
          (GroupEqClause.primrec_eqs.comp Primrec.snd))
        (Primrec.list_append.comp (GroupEqClause.primrec_atoms.comp (Primrec.snd.comp Primrec.fst))
          (GroupEqClause.primrec_atoms.comp Primrec.snd))).to₂).to₂).of_eq
    fun p ↦ (GroupEqFormula.and_def p.1 p.2).symm

/-- Variable index `j + n * u` representing coordinate `j` of block `u` in `G^n`. -/
def blockVar (n u : ℕ) (j : Fin n) : ℕ := j.val + n * u

/-- Definitional unfolding of `blockVar`. -/
theorem blockVar_def (n u : ℕ) (j : Fin n) : blockVar n u j = j.val + n * u := rfl

/-- Every coordinate of block `u < B` lies below `B * n`. -/
@[simp] theorem blockVar_lt {n u B : ℕ} (j : Fin n) (hu : u < B) : blockVar n u j < B * n := by
  simp only [blockVar_def]; nlinarith [j.isLt]

/-- Block quotient recovery for `blockVar`. -/
@[simp] theorem blockVar_div {n u : ℕ} (j : Fin n) : blockVar n u j / n = u := by
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 ↦ by have := j.isLt; omega)
  rw [blockVar_def, add_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, add_zero]

/-- Coordinate remainder recovery for `blockVar`. -/
@[simp] theorem blockVar_mod {n u : ℕ} (j : Fin n) : blockVar n u j % n = j.val := by
  rw [blockVar_def, add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

/-- Remap variables of a `k`-ary conjunct onto block indices `args` and shifted tail `base`. -/
def varMap (n k : ℕ) (args : List ℕ) (base v : ℕ) : ℕ :=
  if v < k * n then (v % n) + n * (args[v / n]?.getD 0) else base + (v - k * n)

/-- Definitional unfolding of `varMap`. -/
theorem varMap_def (n k : ℕ) (args : List ℕ) (base v : ℕ) :
    varMap n k args base v =
      if v < k * n then (v % n) + n * (args[v / n]?.getD 0) else base + (v - k * n) := rfl

private lemma primrec₂_varMap {ι : Type*} [Primcodable ι] (n : ℕ) :
    Primrec₂ fun (p : (List ℕ × GroupEqFormula ι) × ℕ) (v : ℕ) ↦
      varMap n p.1.1.length p.1.1 p.2 v := by
  have hargs : Primrec fun q : ((List ℕ × GroupEqFormula ι) × ℕ) × ℕ ↦ q.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hlen : Primrec fun q : ((List ℕ × GroupEqFormula ι) × ℕ) × ℕ ↦ q.1.1.1.length * n :=
    Primrec.nat_mul.comp (Primrec.list_length.comp hargs) (Primrec.const n)
  have hcond :
      PrimrecPred fun q : ((List ℕ × GroupEqFormula ι) × ℕ) × ℕ ↦ q.2 < q.1.1.1.length * n :=
    Primrec.nat_lt.comp Primrec.snd hlen
  have hthen : Primrec fun q : ((List ℕ × GroupEqFormula ι) × ℕ) × ℕ ↦
      q.2 % n + n * (q.1.1.1[q.2 / n]?.getD 0) :=
    Primrec.nat_add.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const n))
      (Primrec.nat_mul.comp (Primrec.const n)
        (Primrec.option_getD.comp
          (Primrec.list_getElem?.comp hargs (Primrec.nat_div.comp Primrec.snd (Primrec.const n)))
          (Primrec.const 0)))
  have helse : Primrec fun q : ((List ℕ × GroupEqFormula ι) × ℕ) × ℕ ↦
      q.1.2 + (q.2 - q.1.1.1.length * n) :=
    Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) (Primrec.nat_sub.comp Primrec.snd hlen)
  exact Primrec₂.mk <| Primrec.ite hcond hthen helse

/-- Helper list of renamed formulas for `compileConjuncts`. -/
def compileConjunctsList {ι : Type*} [Primcodable ι] (n : ℕ) :
    ℕ → List (List ℕ × GroupEqFormula ι) → List (GroupEqFormula ι)
  | _, [] => []
  | base, (args, Φ) :: rest =>
    Φ.renameVars (varMap n args.length args base) ::
      compileConjunctsList n (base + Φ.varBound) rest

/-- Compile a list of conjunct formulas `(args, Φ)` into a single `GroupEqFormula` by allocating
disjoint existential variable blocks starting at `base`. -/
def compileConjuncts {ι : Type*} [Primcodable ι] (n base : ℕ)
    (conj : List (List ℕ × GroupEqFormula ι)) : GroupEqFormula ι :=
  (compileConjunctsList n base conj).foldr GroupEqFormula.and [⟨[], []⟩]

private def compileConjStep {ι : Type*} [Primcodable ι] (n : ℕ)
    (st : ℕ × List (GroupEqFormula ι)) (p : List ℕ × GroupEqFormula ι) :
    ℕ × List (GroupEqFormula ι) :=
  (st.1 + p.2.varBound, p.2.renameVars (varMap n p.1.length p.1 st.1) :: st.2)

private lemma primrec₂_compileConjStep {ι : Type*} [Primcodable ι] (n : ℕ) :
    Primrec₂ (compileConjStep (ι := ι) n) := by
  have hren := primrec_renameVars_param (α := (List ℕ × GroupEqFormula ι) × ℕ) (ι := ι)
    (primrec₂_varMap n)
  have h1 := Primrec.nat_add.comp
    (Primrec.fst.comp (Primrec.fst (α := ℕ × List (GroupEqFormula ι))
      (β := List ℕ × GroupEqFormula ι)))
    (primrec_varBound_formula.comp (Primrec.snd.comp Primrec.snd))
  have h2 := Primrec.list_cons.comp
    (Primrec.comp hren ((Primrec.pair (Primrec.snd (α := ℕ × List (GroupEqFormula ι))
      (β := List ℕ × GroupEqFormula ι)) (Primrec.fst.comp Primrec.fst)).pair
      (Primrec.snd.comp Primrec.snd)))
    (Primrec.snd.comp Primrec.fst)
  exact Primrec₂.mk <| (h1.pair h2).of_eq fun _ ↦ rfl

/-- Primitive recursiveness of `compileConjuncts n` in `(base, conj)`. -/
theorem primrec₂_compileConjuncts {ι : Type*} [Primcodable ι] (n : ℕ) :
    Primrec₂ (compileConjuncts (ι := ι) n) := by
  have hfold : Primrec₂ fun (base : ℕ) (conj : List (List ℕ × GroupEqFormula ι)) ↦
      (conj.foldl (compileConjStep n) (base, [])).2.reverse :=
    Primrec₂.mk <| Primrec.list_reverse.comp (Primrec.snd.comp
      (Primrec.list_foldl Primrec.snd (Primrec.pair Primrec.fst (Primrec.const []))
        (Primrec.comp (primrec₂_compileConjStep n) Primrec.snd).to₂))
  have heq (base : ℕ) (conj : List (List ℕ × GroupEqFormula ι)) :
      (conj.foldl (compileConjStep n) (base, [])).2.reverse = compileConjunctsList n base conj := by
    suffices ∀ acc : List (GroupEqFormula ι),
        (conj.foldl (compileConjStep n) (base, acc)).2.reverse =
          acc.reverse ++ compileConjunctsList n base conj by
      simpa using this []
    induction conj generalizing base with
    | nil => intro acc; simp [compileConjunctsList]
    | cons p rest ih =>
      intro acc
      simp only [List.foldl_cons, compileConjunctsList, compileConjStep]
      rw [ih (base + p.2.varBound) _, List.reverse_cons, List.append_assoc, List.singleton_append]
  exact Primrec₂.mk <| (Primrec.list_foldr (hfold.comp Primrec.fst Primrec.snd)
    (Primrec.const [⟨[], []⟩]) (Primrec.comp primrec_formula_and Primrec.snd).to₂).of_eq fun p ↦ by
      rw [compileConjuncts, heq]

private lemma satisfies_foldr_and_iff {G ι : Type*} [Group G] (P : Group.Generators G ι)
    (R : List (RelSpec G)) (L : List (GroupEqFormula ι)) (σ : ℕ → G) :
    GroupEqFormula.Satisfies P R (L.foldr GroupEqFormula.and [⟨[], []⟩]) σ ↔
      ∀ Φ ∈ L, Φ.Satisfies P R σ := by
  induction L with
  | nil => simp
  | cons Φ rest ih =>
    simp only [List.foldr_cons, GroupEqFormula.satisfies_and, ih, List.mem_cons, forall_eq_or_imp]

private lemma varMap_lt_base {n : ℕ} {args : List ℕ} {base B v : ℕ}
    (hb : ∀ u ∈ args, (u + 1) * n ≤ B) (hv : v < args.length * n) :
    varMap n args.length args base v < B := by
  simp only [varMap, hv, ↓reduceIte]
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 ↦ by simp [h0] at hv)
  have hdiv : v / n < args.length := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hmem := hb _ (List.getElem_mem hdiv)
  rw [show args[v / n]?.getD 0 = args[v / n] by simp [List.getElem?_eq_getElem hdiv]]
  calc v % n + n * args[v / n] < n + n * args[v / n] := Nat.add_lt_add_right (Nat.mod_lt v hn) _
    _ = (args[v / n] + 1) * n := by ring
    _ ≤ B := hmem

private lemma varMap_finProd {n k : ℕ} (args : List ℕ) (base : ℕ) (i : Fin k) (j : Fin n)
    (hk : args.length = k) :
    varMap n k args base (finProdFinEquiv (i, j)).val = blockVar n args[i.val] j := by
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 ↦ by have := j.isLt; omega)
  have hlt : (finProdFinEquiv (i, j)).val < k * n := (finProdFinEquiv (i, j)).isLt
  rw [varMap]
  simp only [hlt, ↓reduceIte]
  simp only [finProdFinEquiv, Equiv.coe_fn_mk, blockVar]
  rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt j.isLt, zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt j.isLt, List.getElem?_eq_getElem (hk ▸ i.isLt)]
  simp only [Option.getD_some]

/-- Semantic satisfaction of a conjunct list `conj` under valuation `σ : ℕ → G`. -/
def ConjSat {G ι_G : Type*} [Group G] (P : Group.Generators G ι_G)
    (R : List (RelSpec G)) (n : ℕ) (σ : ℕ → G) (conj : List (List ℕ × GroupEqFormula ι_G)) :
    Prop :=
  ∀ p ∈ conj, ∃ τ : ℕ → G, (∀ v < p.1.length * n, τ v = σ (varMap n p.1.length p.1 0 v)) ∧
    p.2.Satisfies P R τ

/-- `ConjSat` depends only on `σ` below `B * n` when all argument blocks are `< B`. -/
theorem conjSat_congr_lt {G ι_G : Type*} [Group G] (P : Group.Generators G ι_G)
    (R : List (RelSpec G)) {n B : ℕ} {σ₁ σ₂ : ℕ → G}
    {conj : List (List ℕ × GroupEqFormula ι_G)} (hσ : ∀ v < B * n, σ₁ v = σ₂ v)
    (hb : ∀ p ∈ conj, ∀ u ∈ p.1, u < B) (h : ConjSat P R n σ₁ conj) :
    ConjSat P R n σ₂ conj := by
  intro p hp
  obtain ⟨τ, hτ_eq, hτ_sat⟩ := h p hp
  refine ⟨τ, fun v hv ↦ ?_, hτ_sat⟩
  rw [hτ_eq v hv]
  exact hσ _ (varMap_lt_base (fun u hu ↦ Nat.mul_le_mul_right n (hb p hp u hu)) hv)

/-- Soundness (forward direction) of `compileConjuncts`. -/
theorem satisfies_compileConjuncts_forward {G ι : Type*} [Group G] [Primcodable ι]
    (P : Group.Generators G ι) (R : List (RelSpec G)) {n base : ℕ}
    {conj : List (List ℕ × GroupEqFormula ι)} {σ : ℕ → G}
    (hsat : (compileConjuncts n base conj).Satisfies P R σ) :
    ConjSat P R n σ conj := by
  dsimp only [compileConjuncts] at hsat
  rw [satisfies_foldr_and_iff] at hsat
  induction conj generalizing base with
  | nil => intro p hp; cases hp
  | cons q rest ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hrest
    · have hq := hsat (p.2.renameVars (varMap n p.1.length p.1 base))
        (by simp [compileConjunctsList])
      rw [GroupEqFormula.satisfies_renameVars] at hq
      refine ⟨σ ∘ varMap n p.1.length p.1 base, fun v hv ↦ ?_, hq⟩
      simp [varMap, hv]
    · exact ih (base := base + q.2.varBound)
        (fun Φ hΦ ↦ hsat Φ (by simp [compileConjunctsList, hΦ])) p hrest

/-- Completeness (backward direction) of `compileConjuncts`. -/
theorem satisfies_compileConjuncts_backward {G ι : Type*} [Group G] [Primcodable ι]
    (P : Group.Generators G ι) (R : List (RelSpec G)) {n base : ℕ}
    {conj : List (List ℕ × GroupEqFormula ι)} {σ : ℕ → G}
    (hb : ∀ p ∈ conj, ∀ u ∈ p.1, (u + 1) * n ≤ base)
    (hconj : ConjSat P R n σ conj) :
    ∃ σ' : ℕ → G, (∀ v < base, σ' v = σ v) ∧ (compileConjuncts n base conj).Satisfies P R σ' := by
  dsimp only [compileConjuncts]
  simp_rw [satisfies_foldr_and_iff]
  induction conj generalizing base σ with
  | nil => exact ⟨σ, fun _ _ ↦ rfl, fun _ h ↦ by cases h⟩
  | cons q rest ih =>
    obtain ⟨τ, hτ_eq, hτ_sat⟩ := hconj q (by simp)
    let b₁ := base + q.2.varBound
    let σ₁ : ℕ → G := fun v ↦
      if h : base ≤ v ∧ v < b₁ then τ (v - base + q.1.length * n) else σ v
    have hσ₁_lt : ∀ v < base, σ₁ v = σ v := fun v hv ↦ by
      dsimp only [σ₁]; split_ifs with h <;> [omega; rfl]
    have hrest_b : ∀ p ∈ rest, ∀ u ∈ p.1, (u + 1) * n ≤ b₁ := fun p hp u hu ↦
      (hb p (by simp [hp]) u hu).trans (Nat.le_add_right _ _)
    have hrest_c : ConjSat P R n σ₁ rest := by
      intro p hp
      obtain ⟨τp, hτp_eq, hτp_sat⟩ := hconj p (by simp [hp])
      refine ⟨τp, fun v hv ↦ ?_, hτp_sat⟩
      rw [hτp_eq v hv, hσ₁_lt]
      simpa [varMap, hv] using varMap_lt_base (base := 0) (hb p (by simp [hp])) hv
    obtain ⟨σ', hσ'_lt, hσ'_rest⟩ := ih hrest_b hrest_c
    refine ⟨σ', fun v hv ↦ (hσ'_lt v (lt_of_lt_of_le hv (Nat.le_add_right _ _))).trans
      (hσ₁_lt v hv), fun Φ hΦ ↦ ?_⟩
    rcases List.mem_cons.mp hΦ with rfl | hmem
    · rw [GroupEqFormula.satisfies_renameVars]
      refine (GroupEqFormula.satisfies_congr_lt P R fun v hv ↦ ?_).mpr hτ_sat
      have hvm_lt : varMap n q.1.length q.1 base v < b₁ := by
        by_cases hlt : v < q.1.length * n
        · exact (varMap_lt_base (hb q (by simp)) hlt).trans_le (Nat.le_add_right _ _)
        · simp only [varMap, hlt, ↓reduceIte]; omega
      rw [Function.comp_apply, hσ'_lt _ hvm_lt]
      by_cases hlt : v < q.1.length * n
      · rw [hσ₁_lt _ (varMap_lt_base (hb q (by simp)) hlt), hτ_eq v hlt]
        simp [varMap, hlt]
      · simp only [varMap, hlt, ↓reduceIte, σ₁]
        split_ifs with hcond
        · congr 1; omega
        · omega
    · exact hσ'_rest Φ hmem

/-- Overwrite block `u` of `σ : ℕ → G` with `d : Fin n → G`. -/
def patchBlock {G : Type*} (n : ℕ) (σ : ℕ → G) (u : ℕ) (d : Fin n → G) : ℕ → G :=
  fun v ↦ if h : u * n ≤ v ∧ v < (u + 1) * n then
    d ⟨v - u * n, by rw [Nat.add_mul, one_mul] at h; omega⟩ else σ v

/-- `patchBlock` evaluates to `d` on block `u`. -/
theorem patchBlock_eq_self {G : Type*} {n : ℕ} (σ : ℕ → G) (u : ℕ) (d : Fin n → G)
    (j : Fin n) : patchBlock n σ u d (blockVar n u j) = d j := by
  dsimp only [patchBlock, blockVar]
  split_ifs with h
  · congr 1; ext; simp [Nat.mul_comm]
  · exfalso; apply h; constructor <;> nlinarith [j.isLt]

/-- `patchBlock` leaves indices below `u * n` unchanged. -/
theorem patchBlock_lt {G : Type*} {n : ℕ} (σ : ℕ → G) (u : ℕ) (d : Fin n → G)
    {v : ℕ} (hv : v < u * n) : patchBlock n σ u d v = σ v := by
  dsimp only [patchBlock]; split_ifs with h <;> [omega; rfl]

/-- `patchBlock` leaves distinct blocks `w ≠ u` unchanged. -/
theorem patchBlock_ne_block {G : Type*} {n : ℕ} (σ : ℕ → G) {u w : ℕ} (hw : w ≠ u)
    (d : Fin n → G) (j : Fin n) : patchBlock n σ u d (blockVar n w j) = σ (blockVar n w j) := by
  dsimp only [patchBlock, blockVar]
  split_ifs with h
  · exfalso
    rcases Nat.lt_or_gt_of_ne hw with hlt | hgt
    · have : j.val + n * w < (w + 1) * n := by nlinarith [j.isLt]
      have : (w + 1) * n ≤ u * n := Nat.mul_le_mul_right n hlt
      omega
    · have : (u + 1) * n ≤ w * n := Nat.mul_le_mul_right n hgt
      nlinarith [j.isLt]
  · rfl

/-- Substitute a constant `G`-word tuple `w : Fin n → FreeGroup ι` into the second `n`-block of a
binary formula. -/
def substSecondWord {ι : Type*} (n : ℕ) (w : Fin n → FreeGroup ι) :
    GroupEqWord ι →* GroupEqWord ι :=
  FreeGroup.lift fun x ↦ match x with
    | .inl a => FreeGroup.of (.inl a)
    | .inr v => if hv : v < 2 * n then
        if v < n then FreeGroup.of (.inr v) else FreeGroup.map Sum.inl (w ⟨v - n, by omega⟩)
      else FreeGroup.of (.inr (v - n))

/-- Substitute `w : Fin n → FreeGroup ι` into the second `n`-block of a formula `Φ`. -/
def substSecondFormula {ι : Type*} (n : ℕ) (w : Fin n → FreeGroup ι)
    (Φ : GroupEqFormula ι) : GroupEqFormula ι :=
  Φ.map fun c ↦ ⟨c.eqs.map (substSecondWord n w),
    c.atoms.map fun a ↦ ⟨a.rel, a.args.map (substSecondWord n w)⟩⟩

/-- Semantic characterization of `substSecondFormula` for constant equality predicates. -/
theorem satisfies_substSecondFormula {G M ι : Type*} [Group G] [Primcodable ι]
    {P : Group.Generators G ι} {R : List (RelSpec G)} {n : ℕ} {D : Set (Fin n → G)} {φ : D → M}
    {w : Fin n → FreeGroup ι} {d : Fin n → G} (hw : ∀ j, P.lift (w j) = d j) (hd : d ∈ D)
    {Φ : GroupEqFormula ι}
    (hΦ : ∀ a : Fin (2 * n) → G, a ∈ interpTuplePred D φ (fun v ↦ v 0 = v 1) ↔
      ∃ σ : ℕ → G, (∀ p : Fin (2 * n), σ p.val = a p) ∧ Φ.Satisfies P R σ)
    (a : Fin n → G) :
    (∃ ha : a ∈ D, φ ⟨a, ha⟩ = φ ⟨d, hd⟩) ↔
      ∃ σ : ℕ → G, (∀ j : Fin n, σ j.val = a j) ∧ (substSecondFormula n w Φ).Satisfies P R σ := by
  have heval (σ : ℕ → G) (u : GroupEqWord ι) :
      GroupEqWord.eval P σ (substSecondWord n w u) =
        GroupEqWord.eval P (fun v ↦ if hv : v < 2 * n then
          if v < n then σ v else d ⟨v - n, by omega⟩ else σ (v - n)) u := by
    rw [GroupEqWord.eval_def, GroupEqWord.eval_def]
    change ((FreeGroup.lift (Sum.elim P.val σ)).comp (substSecondWord n w)) u = _
    congr 1; ext x; cases x with
    | inl c => simp [substSecondWord]
    | inr v =>
      simp only [MonoidHom.comp_apply, substSecondWord, FreeGroup.lift_apply_of]
      by_cases hv1 : v < 2 * n
      · by_cases hv2 : v < n
        · simp [hv1, hv2]
        · simp only [hv1, hv2, ↓reduceDIte, ↓reduceIte, Sum.elim_inr]
          rw [← hw ⟨v - n, by omega⟩]
          change ((FreeGroup.lift (Sum.elim P.val σ)).comp (FreeGroup.map Sum.inl)) _ = _
          congr 1; ext b; simp [FreeGroup.map.of]
      · simp [hv1]
  have hsat_eq (σ : ℕ → G) : (substSecondFormula n w Φ).Satisfies P R σ ↔
      Φ.Satisfies P R (fun v ↦ if hv : v < 2 * n then
        if v < n then σ v else d ⟨v - n, by omega⟩ else σ (v - n)) := by
    simp only [GroupEqFormula.satisfies_def, substSecondFormula, List.mem_map,
      exists_exists_and_eq_and]
    refine exists_congr fun c ↦ and_congr_right fun _ ↦ ?_
    simp only [GroupEqClause.satisfies_def, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, heval]
    refine and_congr Iff.rfl (forall₂_congr fun a _ ↦ ?_)
    simp only [GroupRelAtom.satisfies_def]
    cases R[a.rel]? with
    | none => rfl
    | some sp =>
      rcases sp with ⟨k, S⟩
      simp only [List.length_map, List.getElem_map, heval]
  let a₂ (a : Fin n → G) : Fin (2 * n) → G := fun p ↦
    if hp : p.val < n then a ⟨p.val, hp⟩ else d ⟨p.val - n, by omega⟩
  have ha₂_eq (a : Fin n → G) (ha : a ∈ D) :
      a₂ a ∈ interpTuplePred D φ (fun v ↦ v 0 = v 1) ↔ φ ⟨a, ha⟩ = φ ⟨d, hd⟩ := by
    simp only [mem_interpTuplePred_iff]
    have hblk0 : (fun j : Fin n ↦ a₂ a (finProdFinEquiv (0, j))) = a := by
      ext j; simp [a₂, finProdFinEquiv, j.isLt]
    have hblk1 : (fun j : Fin n ↦ a₂ a (finProdFinEquiv (1, j))) = d := by
      ext j; simp [a₂, finProdFinEquiv, show ¬ (j.val + n < n) by omega]
    constructor
    · rintro ⟨hD, hEq⟩
      convert hEq using 2 <;> [exact Subtype.ext hblk0.symm; exact Subtype.ext hblk1.symm]
    · intro hEq
      refine ⟨fun i ↦ by fin_cases i <;> [simpa [hblk0]; simpa [hblk1]], ?_⟩
      convert hEq using 2 <;> [exact Subtype.ext hblk0; exact Subtype.ext hblk1]
  constructor
  · rintro ⟨ha, hφ⟩
    obtain ⟨τ, hτ_eq, hτ_sat⟩ := (hΦ (a₂ a)).mp ((ha₂_eq a ha).mpr hφ)
    refine ⟨fun v ↦ if hv : v < n then a ⟨v, hv⟩ else τ (v + n), fun j ↦ by simp [j.isLt], ?_⟩
    rw [hsat_eq]
    refine (GroupEqFormula.satisfies_congr_lt P R ?_).mpr hτ_sat
    intro v _
    by_cases hv1 : v < 2 * n
    · by_cases hv2 : v < n
      · simpa [hv1, hv2, a₂] using (hτ_eq ⟨v, hv1⟩).symm
      · simpa [hv1, hv2, a₂] using (hτ_eq ⟨v, hv1⟩).symm
    · have hnot : ¬ v - n < n := by omega
      simp only [hv1, ↓reduceDIte, hnot]
      rw [show v - n + n = v by omega]
  · rintro ⟨σ, hσ, hsat⟩
    rw [hsat_eq] at hsat
    have ha₂_mem : a₂ a ∈ interpTuplePred D φ (fun v ↦ v 0 = v 1) := by
      refine (hΦ (a₂ a)).mpr ⟨_, fun p ↦ ?_, hsat⟩
      dsimp only [a₂]
      by_cases hp : p.val < n
      · simp only [p.isLt, ↓reduceDIte, ↓reduceIte, hp]; exact hσ ⟨p.val, hp⟩
      · simp only [p.isLt, ↓reduceDIte, ↓reduceIte, hp]
    have haD : a ∈ D := by
      obtain ⟨hD, _⟩ := ha₂_mem
      convert hD 0 using 1; ext j; simp [a₂, finProdFinEquiv, j.isLt]
    exact ⟨haD, (ha₂_eq a haD).mp ha₂_mem⟩

/-- Characterization of a singleton `ConjSat` against `interpTuplePred`. -/
theorem conjSat_singleton_interp {G M ι_G : Type*} [Group G]
    {P : Group.Generators G ι_G} {R : List (RelSpec G)} {n k : ℕ} {D : Set (Fin n → G)}
    {φ : D → M} {S : (Fin k → M) → Prop} {Φ : GroupEqFormula ι_G}
    (hΦ : ∀ a : Fin (k * n) → G, a ∈ interpTuplePred D φ S ↔
      ∃ σ : ℕ → G, (∀ p : Fin (k * n), σ p.val = a p) ∧ Φ.Satisfies P R σ)
    {args : List ℕ} (hlen : args.length = k) (σ : ℕ → G) :
    ConjSat P R n σ [(args, Φ)] ↔
      ∃ hD : ∀ i : Fin k, (fun j : Fin n ↦ σ (blockVar n args[i.val] j)) ∈ D,
        S (fun i : Fin k ↦ φ ⟨fun j : Fin n ↦ σ (blockVar n args[i.val] j), hD i⟩) := by
  let a : Fin (k * n) → G := fun p ↦ σ (varMap n k args 0 p.val)
  have hblk (i : Fin k) (j : Fin n) : a (finProdFinEquiv (i, j)) = σ (blockVar n args[i.val] j) :=
    congrArg σ (varMap_finProd args 0 i j hlen)
  have hrhs : (∃ hD : ∀ i : Fin k, (fun j : Fin n ↦ σ (blockVar n args[i.val] j)) ∈ D,
      S (fun i : Fin k ↦ φ ⟨fun j : Fin n ↦ σ (blockVar n args[i.val] j), hD i⟩)) ↔
      a ∈ interpTuplePred D φ S := by
    simp only [mem_interpTuplePred_iff, hblk]
  simp only [ConjSat, List.mem_singleton, forall_eq, hlen]
  rw [hrhs, hΦ a]
  exact ⟨fun ⟨τ, hτ_eq, hτ_sat⟩ ↦ ⟨τ, fun p ↦ hτ_eq p.val p.isLt, hτ_sat⟩,
    fun ⟨τ, hτ_eq, hτ_sat⟩ ↦ ⟨τ, fun v hv ↦ hτ_eq ⟨v, hv⟩, hτ_sat⟩⟩

/-- Characterization of a singleton `ConjSat` against the interpreted domain `D`. -/
theorem conjSat_singleton_dom {G ι_G : Type*} [Group G]
    {P : Group.Generators G ι_G} {R : List (RelSpec G)} {n : ℕ} {D : Set (Fin n → G)}
    {Φ_D : GroupEqFormula ι_G}
    (hD : ∀ a : Fin n → G, a ∈ D ↔ ∃ σ : ℕ → G, (∀ i : Fin n, σ i.val = a i) ∧ Φ_D.Satisfies P R σ)
    (u : ℕ) (σ : ℕ → G) :
    ConjSat P R n σ [([u], Φ_D)] ↔ (fun j : Fin n ↦ σ (blockVar n u j)) ∈ D := by
  simp only [ConjSat, List.mem_singleton, forall_eq, List.length_singleton, one_mul]
  rw [hD]
  refine exists_congr fun τ ↦ and_congr_left fun _ ↦ ⟨fun h i ↦ ?_, fun h v hv ↦ ?_⟩
  · rw [h i.val i.isLt]; simp [varMap, i.isLt, blockVar, Nat.mod_eq_of_lt, Nat.div_eq_of_lt]
  · rw [h ⟨v, hv⟩]; simp [varMap, hv, blockVar, Nat.mod_eq_of_lt, Nat.div_eq_of_lt]

/-- Characterization of a singleton `ConjSat` against a substituted constant
`substSecondFormula`. -/
theorem conjSat_singleton_const {G M ι_G : Type*} [Group G] [Primcodable ι_G]
    {P : Group.Generators G ι_G} {R : List (RelSpec G)} {n : ℕ} {D : Set (Fin n → G)}
    {φ : D → M} {w : Fin n → FreeGroup ι_G} {d : Fin n → G}
    (hw : ∀ j, P.lift (w j) = d j) (hd : d ∈ D) {Φ_eq : GroupEqFormula ι_G}
    (hΦ : ∀ a : Fin (2 * n) → G, a ∈ interpTuplePred D φ (fun v ↦ v 0 = v 1) ↔
      ∃ σ : ℕ → G, (∀ p : Fin (2 * n), σ p.val = a p) ∧ Φ_eq.Satisfies P R σ)
    (u : ℕ) (σ : ℕ → G) :
    ConjSat P R n σ [([u], substSecondFormula n w Φ_eq)] ↔
      ∃ ha : (fun j : Fin n ↦ σ (blockVar n u j)) ∈ D, φ ⟨_, ha⟩ = φ ⟨d, hd⟩ := by
  simp only [ConjSat, List.mem_singleton, forall_eq, List.length_singleton, one_mul]
  rw [satisfies_substSecondFormula hw hd hΦ]
  refine exists_congr fun τ ↦ and_congr_left fun _ ↦ ⟨fun h i ↦ ?_, fun h v hv ↦ ?_⟩
  · rw [h i.val i.isLt]; simp [varMap, i.isLt, blockVar, Nat.mod_eq_of_lt, Nat.div_eq_of_lt]
  · rw [h ⟨v, hv⟩]; simp [varMap, hv, blockVar, Nat.mod_eq_of_lt, Nat.div_eq_of_lt]

/-- Any function out of a finite `Primcodable` type is primitive recursive. -/
theorem primrec_of_finite {α β : Type*} [Finite α] [Primcodable α] [Primcodable β]
    (f : α → β) : Primrec f := by
  classical
  let instFin : Fintype α := Fintype.ofFinite α
  let L : List (α × β) := Finset.univ.toList.map fun x ↦ (x, f x)
  have hstep : Primrec₂ (fun (a : α) (q : (α × β) × Option β) ↦
      if q.1.1 = a then some q.1.2 else q.2) :=
    Primrec.ite (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)) Primrec.fst)
      (Primrec.option_some.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)
  refine Primrec.option_some_iff.mp <|
    (Primrec.list_foldr (Primrec.const L) (Primrec.const none) hstep).of_eq fun a ↦ ?_
  suffices ∀ l : List α,
      (l.map fun x ↦ (x, f x)).foldr (fun p acc ↦ if p.1 = a then some p.2 else acc) none =
        if a ∈ l then some (f a) else none by
    simpa using this Finset.univ.toList
  intro l; induction l with
  | nil => rfl
  | cons x t ih =>
    simp only [List.map_cons, List.foldr_cons, List.mem_cons]
    by_cases hxa : x = a
    · subst hxa; simp
    · simp [hxa, ne_comm.mp hxa, ih]

/-- Any element of a list of natural numbers is bounded by its `foldr max 0`. -/
lemma le_foldr_max {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    rcases List.mem_cons.mp hx with rfl | ht
    · exact le_max_left _ _
    · exact (ih ht).trans (le_max_right _ _)

/-- Folding `max 0` over a primitive-recursive list of naturals is primitive recursive. -/
theorem primrec_foldr_max {α : Type*} [Primcodable α] {f : α → List ℕ} (hf : Primrec f) :
    Primrec fun a ↦ (f a).foldr max 0 :=
  Primrec.list_foldr hf (Primrec.const 0)
    (Primrec₂.mk (f := fun (_ : α) (p : ℕ × ℕ) ↦ max p.1 p.2) <|
      primrec₂_max.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))

/-- `GroupEqWord.varBound` is primitive recursive. -/
theorem primrec_groupEqWord_varBound {ι : Type*} [Primcodable ι] :
    Primrec (GroupEqWord.varBound (ι := ι)) := by
  have hletW : Primrec fun p : (ι ⊕ ℕ) × Bool ↦ match p.1 with | .inl _ => 0 | .inr v => v + 1 :=
    (Primrec.sumCasesOn Primrec.fst (Primrec.const 0).to₂
      (Primrec.succ.comp Primrec.snd).to₂).of_eq fun p ↦ by rcases p with ⟨_ | _, _⟩ <;> rfl
  exact (primrec_foldr_max
    (Primrec.list_map FreeGroup.primrec_primToWord (hletW.comp Primrec.snd).to₂)).of_eq fun w ↦
      (GroupEqWord.varBound_def w).symm

/-- `GroupRelAtom.varBound` is primitive recursive. -/
theorem primrec_groupRelAtom_varBound {ι : Type*} [Primcodable ι] :
    Primrec (GroupRelAtom.varBound (ι := ι)) :=
  (primrec_foldr_max
    (Primrec.list_map GroupRelAtom.primrec_args
      (primrec_groupEqWord_varBound.comp Primrec.snd).to₂)).of_eq fun a ↦
        (GroupRelAtom.varBound_def a).symm

/-- `GroupEqClause.varBound` is primitive recursive. -/
theorem primrec_groupEqClause_varBound {ι : Type*} [Primcodable ι] :
    Primrec (GroupEqClause.varBound (ι := ι)) :=
  (primrec₂_max.comp
    (primrec_foldr_max (Primrec.list_map GroupEqClause.primrec_eqs
      (primrec_groupEqWord_varBound.comp Primrec.snd).to₂))
    (primrec_foldr_max (Primrec.list_map GroupEqClause.primrec_atoms
      (primrec_groupRelAtom_varBound.comp Primrec.snd).to₂))).of_eq fun c ↦
        (GroupEqClause.varBound_def c).symm

/-- Variable indices in `c.eqs` are strictly below `c.varBound`. -/
lemma varBound_lt_of_eqs {ι : Type*} [Primcodable ι] {c : GroupEqClause ι}
    {w : GroupEqWord ι} (hw : w ∈ c.eqs) {p} (hp : p ∈ w.primToWord) {k : ℕ}
    (hk : p.1 = .inr k) : k < c.varBound := by
  have h1 : k + 1 ≤ w.varBound := by
    rw [GroupEqWord.varBound_def]
    exact le_foldr_max (List.mem_map.mpr ⟨p, hp, by simp [hk]⟩)
  have h2 : w.varBound ≤ c.varBound := by
    rw [GroupEqClause.varBound_def]
    exact (le_foldr_max (List.mem_map.mpr ⟨w, hw, rfl⟩)).trans (le_max_left _ _)
  omega

/-- Variable indices in `c.atoms` are strictly below `c.varBound`. -/
lemma varBound_lt_of_atoms {ι : Type*} [Primcodable ι] {c : GroupEqClause ι}
    {a : GroupRelAtom ι} (ha : a ∈ c.atoms) {w : GroupEqWord ι} (hw : w ∈ a.args)
    {p} (hp : p ∈ w.primToWord) {k : ℕ} (hk : p.1 = .inr k) : k < c.varBound := by
  have h1 : k + 1 ≤ w.varBound := by
    rw [GroupEqWord.varBound_def]
    exact le_foldr_max (List.mem_map.mpr ⟨p, hp, by simp [hk]⟩)
  have h2 : w.varBound ≤ a.varBound := by
    rw [GroupRelAtom.varBound_def]; exact le_foldr_max (List.mem_map.mpr ⟨w, hw, rfl⟩)
  have h3 : a.varBound ≤ c.varBound := by
    rw [GroupEqClause.varBound_def]
    exact (le_foldr_max (List.mem_map.mpr ⟨a, ha, rfl⟩)).trans (le_max_right _ _)
  omega

