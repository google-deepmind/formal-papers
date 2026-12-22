module

public import PaperLib.Analysis.AnalyticOMinimality.PowerField.PowerReduct

/-!
# O-Minimal Cut Extensions and Compactness Realization for `realExpansion` Models

Establishes 1-variable cut transfer (`realize_formula_of_sameCut`), unique o-minimal 1-point
elementary extension to `dcl(B ∪ {b})` (`exists_unique_elemEmb_dcl_insert_of_sameCut`), and
universe-preserving compactness realization of order cuts and inequality constraints.
-/

@[expose] public section

namespace Real

open FirstOrder FirstOrder.Language Set Filter
open scoped Topology

/-! ### 3. Cut Transfer and Unique O-Minimal 1-Point Elementary Extension -/

section OnePointExtension

private def formulaListInf {L : Language} {α : Type*} :
    List (L.Formula α) → L.Formula α
  | [] => ⊤
  | φ :: l => φ ⊓ formulaListInf l

private lemma realize_formulaListInf {L : Language} {α M : Type*} [L.Structure M]
    (l : List (L.Formula α)) (v : α → M) :
    (formulaListInf l).Realize v ↔ ∀ φ ∈ l, φ.Realize v := by
  induction l with
  | nil => simp [formulaListInf]
  | cons φ l ih => simp [formulaListInf, ih]

variable {F : FunctionFamily} {N M' : Type*}
  [Field N] [LinearOrder N] [IsStrictOrderedRing N]
  [(realExpansion F).Structure N] [CompatibleRealExpansion F N]
  [hN : N ⊨ realExpansionTheory F]
  [Field M'] [LinearOrder M'] [IsStrictOrderedRing M']
  [(realExpansion F).Structure M'] [CompatibleRealExpansion F M']
  [hM' : M' ⊨ realExpansionTheory F]

/-- Formula preservation for an elementary embedding `g : B ↪ₑ[L] M'` from an elementary
substructure `B ≼ N`. -/
lemma elemEmb_substructure_map_formula {L : Language} {P Q : Type*}
    [L.Structure P] [L.Structure Q]
    (B : L.ElementarySubstructure P) (g : B ↪ₑ[L] Q)
    {m : ℕ} (φ : L.Formula (Fin m)) (c : Fin m → B) :
    φ.Realize (g ∘ c) ↔ φ.Realize (fun i ↦ (c i : P)) :=
  (g.map_formula φ c).trans (B.subtype.map_formula φ c).symm

omit hN hM' in
@[simp] lemma elemEmb_substructure_map_le (B : (realExpansion F).ElementarySubstructure N)
    (g : B ↪ₑ[realExpansion F] M') (a b : B) : g a ≤ g b ↔ (a : N) ≤ (b : N) := by
  have h1 := g.map_rel RealExpansionRel.leSym ![a, b]
  have h2 := B.subtype.map_rel RealExpansionRel.leSym ![a, b]
  have harg1 : (g ∘ ![a, b] : Fin 2 → M') = ![g a, g b] := by funext i; fin_cases i <;> rfl
  have harg2 : (B.subtype ∘ ![a, b] : Fin 2 → N) = ![(a : N), (b : N)] := by
    funext i; fin_cases i <;> rfl
  rw [harg1, CompatibleRealExpansion.relMap_le] at h1
  rw [harg2, CompatibleRealExpansion.relMap_le] at h2
  exact h1.trans h2.symm

omit hN hM' in
@[simp] lemma elemEmb_substructure_map_lt (B : (realExpansion F).ElementarySubstructure N)
    (g : B ↪ₑ[realExpansion F] M') (a b : B) : g a < g b ↔ (a : N) < (b : N) := by
  rw [lt_iff_not_ge, lt_iff_not_ge, elemEmb_substructure_map_le]

lemma elemEmb_substructure_map_realEmbed (B : (realExpansion F).ElementarySubstructure N)
    (g : B ↪ₑ[realExpansion F] M') (r : ℝ) :
    g ⟨realEmbed F N r, realEmbed_mem_elementarySubstructure B r⟩ = realEmbed F M' r := by
  have h1 := elemEmb_substructure_map_formula B g
    (Term.equal (Term.var 0) (reConst F r))
    ![⟨realEmbed F N r, realEmbed_mem_elementarySubstructure B r⟩]
  simp only [Formula.realize_equal, Term.realize_var, realize_reConst, Function.comp_apply,
    Matrix.cons_val_zero] at h1
  exact h1.mpr trivial

omit hN hM' in
lemma elemEmb_substructure_map_add (B : (realExpansion F).ElementarySubstructure N)
    (g : B ↪ₑ[realExpansion F] M') (a b : B)
    (hab : (a : N) + (b : N) ∈ (B : Set N)) :
    g ⟨(a : N) + (b : N), hab⟩ = g a + g b := by
  have h1 := elemEmb_substructure_map_formula B g
    (Term.equal (Term.var 2) (reAdd F (Term.var 0) (Term.var 1)))
    ![a, b, ⟨(a : N) + (b : N), hab⟩]
  simp only [Formula.realize_equal, Term.realize_var, realize_reAdd, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
  exact h1.mpr trivial

omit hN hM' in
lemma elemEmb_substructure_map_mul (B : (realExpansion F).ElementarySubstructure N)
    (g : B ↪ₑ[realExpansion F] M') (a b : B)
    (hab : (a : N) * (b : N) ∈ (B : Set N)) :
    g ⟨(a : N) * (b : N), hab⟩ = g a * g b := by
  have h1 := elemEmb_substructure_map_formula B g
    (Term.equal (Term.var 2) (reMul F (Term.var 0) (Term.var 1)))
    ![a, b, ⟨(a : N) * (b : N), hab⟩]
  simp only [Formula.realize_equal, Term.realize_var, realize_reMul, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
  exact h1.mpr trivial

lemma elemEmb_substructure_map_pow (B : (realExpansion F).ElementarySubstructure N)
    (g : B ↪ₑ[realExpansion F] M') (a : B) (k : ℕ)
    (hk : (a : N) ^ k ∈ (B : Set N)) :
    g ⟨(a : N) ^ k, hk⟩ = (g a) ^ k := by
  induction k with
  | zero =>
    simpa only [pow_zero, map_one] using elemEmb_substructure_map_realEmbed B g 1
  | succ k ih =>
    have hpow_mem : (a : N) ^ k ∈ (B : Set N) := by
      have h1 : (1 : N) ∈ (B : Set N) := by
        simpa only [map_one] using realEmbed_mem_elementarySubstructure B 1
      clear ih hk
      induction k with
      | zero => simpa only [pow_zero] using h1
      | succ j ihj =>
        rw [pow_succ]
        have hmul := B.toSubstructure.fun_mem RealExpansionFunc.mulSym ![_, a.val]
          (fun i ↦ by
            fin_cases i
            · exact ihj
            · exact a.property)
        rwa [CompatibleRealExpansion.funMap_mul] at hmul
    have hmul := elemEmb_substructure_map_mul B g ⟨(a : N) ^ k, hpow_mem⟩ a
      (by simpa only [pow_succ] using hk)
    simpa only [pow_succ, ih hpow_mem] using hmul

lemma elemEmb_substructure_map_inv (B : (realExpansion F).ElementarySubstructure N)
    (g : B ↪ₑ[realExpansion F] M') (a : B) (ha0 : (a : N) ≠ 0)
    (hinv : (a : N)⁻¹ ∈ (B : Set N)) :
    g ⟨(a : N)⁻¹, hinv⟩ = (g a)⁻¹ := by
  have hmul_mem : (a : N) * (a : N)⁻¹ ∈ (B : Set N) := by
    rw [mul_inv_cancel₀ ha0]
    simpa only [map_one] using realEmbed_mem_elementarySubstructure B 1
  have h1 := elemEmb_substructure_map_mul B g a ⟨(a : N)⁻¹, hinv⟩ hmul_mem
  have h1' : g ⟨(a : N) * (a : N)⁻¹, hmul_mem⟩ = 1 := by
    have heq : (⟨(a : N) * (a : N)⁻¹, hmul_mem⟩ : B) =
        ⟨realEmbed F N 1, realEmbed_mem_elementarySubstructure B 1⟩ := by
      apply Subtype.ext
      change (a : N) * (a : N)⁻¹ = realEmbed F N 1
      rw [mul_inv_cancel₀ ha0, map_one]
    rw [heq, elemEmb_substructure_map_realEmbed, map_one]
  rw [h1'] at h1
  exact eq_inv_of_mul_eq_one_right h1.symm

lemma elemEmb_substructure_map_div (B : (realExpansion F).ElementarySubstructure N)
    (g : B ↪ₑ[realExpansion F] M') (a b : B) (hb0 : (b : N) ≠ 0)
    (hdiv : (a : N) / (b : N) ∈ (B : Set N)) :
    g ⟨(a : N) / (b : N), hdiv⟩ = g a / g b := by
  have hinv_mem : (b : N)⁻¹ ∈ (B : Set N) := by
    have h1 := B.dcl_eq
    rw [← h1, mem_dcl_iff, Set.Definable₁]
    have hconst_b := (realExpansion F).definableFun_const (Fin 1) b.property
    have hconst_1 := (realExpansion F).definableFun_const (Fin 1)
      (by simpa only [map_one] using realEmbed_mem_elementarySubstructure (F := F) B 1)
    have hmul := (definableFun_mul_B B).comp (g := fun v : Fin 1 → N ↦ ![(b : N), v 0])
      fun i ↦ by
        fin_cases i
        · exact hconst_b
        · exact Set.DefinableFun.proj (realExpansion F)
    convert hmul.ofPred_eq hconst_1 using 1
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact ⟨fun heq ↦ by rw [heq, mul_inv_cancel₀ hb0],
      fun hprod ↦ eq_inv_of_mul_eq_one_right hprod⟩
  have hmul_mem : (a : N) * (b : N)⁻¹ ∈ (B : Set N) := by rwa [← div_eq_mul_inv]
  have hsub : (⟨(a : N) / (b : N), hdiv⟩ : B) = ⟨(a : N) * (b : N)⁻¹, hmul_mem⟩ :=
    Subtype.ext (div_eq_mul_inv _ _)
  rw [hsub, elemEmb_substructure_map_mul B g a ⟨(b : N)⁻¹, hinv_mem⟩ hmul_mem,
    elemEmb_substructure_map_inv B g b hb0 hinv_mem, div_eq_mul_inv]

/-- Predicate asserting that `b : N` and `b' : M'` realize the same order cut over `B ≼ N`
via `g : B ↪ₑ M'`. -/
def SameCut (B : (realExpansion F).ElementarySubstructure N)
    (g : B ↪ₑ[realExpansion F] M') (b : N) (b' : M') : Prop :=
  ∀ a : B, (g a < b' ↔ (a : N) < b) ∧ (b' < g a ↔ b < (a : N))

omit [Field N] [IsStrictOrderedRing N] [CompatibleRealExpansion F N] hN
  [Field M'] [IsStrictOrderedRing M'] [CompatibleRealExpansion F M'] hM' in
lemma SameCut.eq_iff {B : (realExpansion F).ElementarySubstructure N}
    {g : B ↪ₑ[realExpansion F] M'} {b : N} {b' : M'} (hcut : SameCut B g b b') (a : B) :
    g a = b' ↔ (a : N) = b := by
  constructor
  · intro heq
    rcases lt_trichotomy (a : N) b with hlt | heq' | hgt
    · exact absurd ((hcut a).1.mpr hlt) (heq ▸ lt_irrefl _)
    · exact heq'
    · exact absurd ((hcut a).2.mpr hgt) (heq ▸ lt_irrefl _)
  · intro heq
    rcases lt_trichotomy (g a) b' with hlt | heq' | hgt
    · exact absurd ((hcut a).1.mp hlt) (heq ▸ lt_irrefl _)
    · exact heq'
    · exact absurd ((hcut a).2.mp hgt) (heq ▸ lt_irrefl _)

omit [Field N] [IsStrictOrderedRing N] [CompatibleRealExpansion F N] hN
  [Field M'] [IsStrictOrderedRing M'] [CompatibleRealExpansion F M'] hM' in
lemma SameCut.le_iff {B : (realExpansion F).ElementarySubstructure N}
    {g : B ↪ₑ[realExpansion F] M'} {b : N} {b' : M'} (hcut : SameCut B g b b') (a : B) :
    (g a ≤ b' ↔ (a : N) ≤ b) ∧ (b' ≤ g a ↔ b ≤ (a : N)) := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, le_iff_lt_or_eq, le_iff_lt_or_eq,
    (hcut a).1, (hcut a).2, hcut.eq_iff a, eq_comm (a := b'), eq_comm (a := b), hcut.eq_iff a]
  exact ⟨Iff.rfl, Iff.rfl⟩

omit hN hM' in
/-- **1-Variable Cut Transfer**: if `N` is o-minimal and `b : N`, `b' : M'` realize the same order
cut over `B ≼ N` via `g : B ↪ₑ M'`, then `(c, b)` and `(g ∘ c, b')` satisfy the same
`(realExpansion F)`-formulas. -/
theorem realize_formula_of_sameCut [(realExpansion F).IsOMinimal N]
    (B : (realExpansion F).ElementarySubstructure N)
    (g : B ↪ₑ[realExpansion F] M') {b : N} {b' : M'} (hcut : SameCut B g b b')
    {m : ℕ} (φ : (realExpansion F).Formula (Fin (m + 1))) (c : Fin m → B) :
    φ.Realize (Fin.snoc (g ∘ c) b') ↔ φ.Realize (Fin.snoc (fun i ↦ (c i : N)) b) := by
  have _ : DenselyOrdered N := denselyOrdered_of_orderedField
  have _ : (realExpansion F).OrderedStructure N := orderedStructure_of_compatibleRealExpansion
  let _ := Preorder.topology N; have _ : OrderTopology N := ⟨rfl⟩
  by_cases hbB : b ∈ (B : Set N)
  · let a : B := ⟨b, hbB⟩
    have hga : g a = b' := (hcut.eq_iff a).mpr rfl
    have hsnoc1 : Fin.snoc (g ∘ c) b' = g ∘ Fin.snoc c a := by
      funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [hga]
    have hsnoc2 : Fin.snoc (fun i ↦ (c i : N)) b =
        fun i ↦ (((Fin.snoc c a : Fin (m + 1) → B) i) : N) := by
      funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [a]
    rw [hsnoc1, hsnoc2]
    exact elemEmb_substructure_map_formula B g φ (Fin.snoc c a)
  · -- Prove one direction for any formula `ψ`, then apply to `φ` and `∼φ`
    have hdir : ∀ (ψ : (realExpansion F).Formula (Fin (m + 1))),
        ψ.Realize (Fin.snoc (fun i ↦ (c i : N)) b) → ψ.Realize (Fin.snoc (g ∘ c) b') := by
      intro ψ hψb
      let S : Set N := {x : N | ψ.Realize (Fin.snoc (fun i ↦ (c i : N)) x)}
      have hS_def : (B : Set N).Definable₁ (realExpansion F) S := by
        rw [Set.Definable₁]
        refine Set.definable_iff_exists_formula_sum.mpr ?_
        let relab : Fin (m + 1) → (B : Set N) ⊕ Fin 1 :=
          Fin.snoc (fun i ↦ Sum.inl (c i)) (Sum.inr 0)
        refine ⟨ψ.relabel relab, Set.ext fun v ↦ ?_⟩
        simp only [Set.mem_ofPred_eq, Formula.realize_relabel, S]
        refine iff_of_eq (congrArg ψ.Realize (funext fun i ↦ ?_))
        refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [relab]
      have hS_omin : S.IsFiniteUnionOfPointsAndIntervals :=
        IsOMinimal.isFiniteUnionOfPointsAndIntervals_of_definable₁ (L := realExpansion F)
          (hS_def.mono (subset_univ _))
      have hFr_def : (B : Set N).Definable₁ (realExpansion F) (frontier S) :=
        definable₁_frontier hS_def
      have hFr_fin : (frontier S).Finite := hS_omin.finite_frontier
      have hFr_sub : frontier S ⊆ (B : Set N) := fun e he ↦ by
        rw [← B.dcl_eq, mem_dcl_iff]
        exact definable₁_singleton_of_finite_definable₁ hFr_fin hFr_def he
      have hno_fr :
          ∀ x : N, (∀ e ∈ frontier S, ¬ (min b x ≤ e ∧ e ≤ max b x)) → x ∈ S := by
        intro x hno
        by_contra hxS
        rcases lt_trichotomy b x with hlt | rfl | hgt
        · obtain ⟨e, heFr, he1, he2⟩ :=
            exists_mem_frontier_Icc_of_isFiniteUnionOfPointsAndIntervals hS_omin hψb hxS hlt
          exact hno e heFr ⟨by rwa [min_eq_left hlt.le], by rwa [max_eq_right hlt.le]⟩
        · exact hxS hψb
        · obtain ⟨e, heFr, he1, he2⟩ :=
            exists_mem_frontier_Icc_of_isFiniteUnionOfPointsAndIntervals
              hS_omin.compl hxS (not_not.mpr hψb) hgt
          rw [frontier_compl] at heFr
          exact hno e heFr ⟨by rwa [min_eq_right hgt.le], by rwa [max_eq_left hgt.le]⟩
      let E_lo : Finset N := hFr_fin.toFinset.filter (· < b)
      let E_hi : Finset N := hFr_fin.toFinset.filter (b < ·)
      by_cases hlo : E_lo.Nonempty
      · let a₀ : N := E_lo.max' hlo
        have ha₀_mem : a₀ ∈ E_lo := Finset.max'_mem E_lo hlo
        have ha₀_fr : a₀ ∈ frontier S :=
          hFr_fin.mem_toFinset.mp (Finset.mem_filter.mp ha₀_mem).1
        have ha₀_lt : a₀ < b := (Finset.mem_filter.mp ha₀_mem).2
        have ha₀B : a₀ ∈ (B : Set N) := hFr_sub ha₀_fr
        let a : B := ⟨a₀, ha₀B⟩
        by_cases hhi : E_hi.Nonempty
        · let d₀ : N := E_hi.min' hhi
          have hd₀_mem : d₀ ∈ E_hi := Finset.min'_mem E_hi hhi
          have hd₀_fr : d₀ ∈ frontier S :=
            hFr_fin.mem_toFinset.mp (Finset.mem_filter.mp hd₀_mem).1
          have hd₀_gt : b < d₀ := (Finset.mem_filter.mp hd₀_mem).2
          have hd₀B : d₀ ∈ (B : Set N) := hFr_sub hd₀_fr
          let d : B := ⟨d₀, hd₀B⟩
          have hallN : ∀ x : N, a₀ < x → x < d₀ →
              ψ.Realize (Fin.snoc (fun i ↦ (c i : N)) x) := by
            intro x hax hxd
            refine hno_fr x fun e heFr ⟨he1, he2⟩ ↦ ?_
            have he_ne : e ≠ b := fun heq ↦ hbB (heq ▸ hFr_sub heFr)
            rcases lt_or_gt_of_ne he_ne with heb | hbe
            · have he_lo : e ∈ E_lo :=
                Finset.mem_filter.mpr ⟨hFr_fin.mem_toFinset.mpr heFr, heb⟩
              have hea : e ≤ a₀ := Finset.le_max' E_lo e he_lo
              have hlt_min : a₀ < min b x := lt_min ha₀_lt hax
              linarith
            · have he_hi : e ∈ E_hi :=
                Finset.mem_filter.mpr ⟨hFr_fin.mem_toFinset.mpr heFr, hbe⟩
              have hde : d₀ ≤ e := Finset.min'_le E_hi e he_hi
              have hmax_lt : max b x < d₀ := max_lt hd₀_gt hxd
              linarith
          let θ : (realExpansion F).Formula (Fin (m + 2)) :=
            reAllLast
              ((reLt F (Term.var (Fin.last m).castSucc.castSucc) (Term.var (Fin.last (m + 2))) ⊓
                reLt F (Term.var (Fin.last (m + 2))) (Term.var (Fin.last (m + 1)).castSucc)) ⟹
                ψ.relabel (Fin.snoc (fun i ↦ (i.castSucc.castSucc).castSucc)
                  (Fin.last (m + 2))))
          have hθN : θ.Realize
              (fun i ↦ (((Fin.snoc (Fin.snoc c a) d : Fin (m + 2) → B) i) : N)) := by
            simp only [θ, realize_reAllLast, Formula.realize_imp, Formula.realize_inf,
              realize_reLt, Term.realize_var, Formula.realize_relabel]
            intro x ⟨h1, h2⟩
            have h1' : a₀ < x := by simpa [a, d] using h1
            have h2' : x < d₀ := by simpa [a, d] using h2
            convert hallN x h1' h2' using 1
            funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [a, d]
          have hθM :=
            (elemEmb_substructure_map_formula B g θ (Fin.snoc (Fin.snoc c a) d)).mpr hθN
          simp only [θ, realize_reAllLast, Formula.realize_imp, Formula.realize_inf,
            realize_reLt, Term.realize_var, Formula.realize_relabel] at hθM
          have h1' : (Fin.snoc (g ∘ Fin.snoc (Fin.snoc c a) d) b' : Fin (m + 3) → M')
              (Fin.last m).castSucc.castSucc <
              (Fin.snoc (g ∘ Fin.snoc (Fin.snoc c a) d) b' : Fin (m + 3) → M')
                (Fin.last (m + 2)) := by
            simpa only [Fin.snoc_castSucc, Fin.snoc_last, Function.comp_apply] using
              (hcut a).1.mpr ha₀_lt
          have h2' : (Fin.snoc (g ∘ Fin.snoc (Fin.snoc c a) d) b' : Fin (m + 3) → M')
              (Fin.last (m + 2)) <
              (Fin.snoc (g ∘ Fin.snoc (Fin.snoc c a) d) b' : Fin (m + 3) → M')
                (Fin.last (m + 1)).castSucc := by
            simpa only [Fin.snoc_castSucc, Fin.snoc_last, Function.comp_apply] using
              (hcut d).2.mpr hd₀_gt
          convert hθM b' ⟨h1', h2'⟩ using 1
          funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
        · have hallN : ∀ x : N, a₀ < x → ψ.Realize (Fin.snoc (fun i ↦ (c i : N)) x) := by
            intro x hax
            refine hno_fr x fun e heFr ⟨he1, _⟩ ↦ ?_
            have he_ne : e ≠ b := fun heq ↦ hbB (heq ▸ hFr_sub heFr)
            rcases lt_or_gt_of_ne he_ne with heb | hbe
            · have he_lo : e ∈ E_lo :=
                Finset.mem_filter.mpr ⟨hFr_fin.mem_toFinset.mpr heFr, heb⟩
              have hea : e ≤ a₀ := Finset.le_max' E_lo e he_lo
              have hlt_min : a₀ < min b x := lt_min ha₀_lt hax
              linarith
            · exact hhi ⟨e, Finset.mem_filter.mpr ⟨hFr_fin.mem_toFinset.mpr heFr, hbe⟩⟩
          let θ : (realExpansion F).Formula (Fin (m + 1)) :=
            reAllLast
              (reLt F (Term.var (Fin.last m).castSucc) (Term.var (Fin.last (m + 1))) ⟹
                ψ.relabel (Fin.snoc (fun i ↦ i.castSucc.castSucc) (Fin.last (m + 1))))
          have hθN : θ.Realize (fun i ↦ (((Fin.snoc c a : Fin (m + 1) → B) i) : N)) := by
            simp only [θ, realize_reAllLast, Formula.realize_imp, realize_reLt, Term.realize_var,
              Formula.realize_relabel]
            intro x h1
            have h1' : a₀ < x := by simpa [a] using h1
            convert hallN x h1' using 1
            funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [a]
          have hθM := (elemEmb_substructure_map_formula B g θ (Fin.snoc c a)).mpr hθN
          simp only [θ, realize_reAllLast, Formula.realize_imp, realize_reLt, Term.realize_var,
            Formula.realize_relabel] at hθM
          have h1' : (Fin.snoc (g ∘ Fin.snoc c a) b' : Fin (m + 2) → M') (Fin.last m).castSucc <
              (Fin.snoc (g ∘ Fin.snoc c a) b' : Fin (m + 2) → M') (Fin.last (m + 1)) := by
            simpa only [Fin.snoc_castSucc, Fin.snoc_last, Function.comp_apply] using
              (hcut a).1.mpr ha₀_lt
          convert hθM b' h1' using 1
          funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
      · by_cases hhi : E_hi.Nonempty
        · let d₀ : N := E_hi.min' hhi
          have hd₀_mem : d₀ ∈ E_hi := Finset.min'_mem E_hi hhi
          have hd₀_fr : d₀ ∈ frontier S :=
            hFr_fin.mem_toFinset.mp (Finset.mem_filter.mp hd₀_mem).1
          have hd₀_gt : b < d₀ := (Finset.mem_filter.mp hd₀_mem).2
          have hd₀B : d₀ ∈ (B : Set N) := hFr_sub hd₀_fr
          let d : B := ⟨d₀, hd₀B⟩
          have hallN : ∀ x : N, x < d₀ → ψ.Realize (Fin.snoc (fun i ↦ (c i : N)) x) := by
            intro x hxd
            refine hno_fr x fun e heFr ⟨_, he2⟩ ↦ ?_
            have he_ne : e ≠ b := fun heq ↦ hbB (heq ▸ hFr_sub heFr)
            rcases lt_or_gt_of_ne he_ne with heb | hbe
            · exact hlo ⟨e, Finset.mem_filter.mpr ⟨hFr_fin.mem_toFinset.mpr heFr, heb⟩⟩
            · have he_hi : e ∈ E_hi :=
                Finset.mem_filter.mpr ⟨hFr_fin.mem_toFinset.mpr heFr, hbe⟩
              have hde : d₀ ≤ e := Finset.min'_le E_hi e he_hi
              have hmax_lt : max b x < d₀ := max_lt hd₀_gt hxd
              linarith
          let θ : (realExpansion F).Formula (Fin (m + 1)) :=
            reAllLast
              (reLt F (Term.var (Fin.last (m + 1))) (Term.var (Fin.last m).castSucc) ⟹
                ψ.relabel (Fin.snoc (fun i ↦ i.castSucc.castSucc) (Fin.last (m + 1))))
          have hθN : θ.Realize (fun i ↦ (((Fin.snoc c d : Fin (m + 1) → B) i) : N)) := by
            simp only [θ, realize_reAllLast, Formula.realize_imp, realize_reLt, Term.realize_var,
              Formula.realize_relabel]
            intro x h1
            have h1' : x < d₀ := by simpa [d] using h1
            convert hallN x h1' using 1
            funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [d]
          have hθM := (elemEmb_substructure_map_formula B g θ (Fin.snoc c d)).mpr hθN
          simp only [θ, realize_reAllLast, Formula.realize_imp, realize_reLt, Term.realize_var,
            Formula.realize_relabel] at hθM
          have h1' : (Fin.snoc (g ∘ Fin.snoc c d) b' : Fin (m + 2) → M') (Fin.last (m + 1)) <
              (Fin.snoc (g ∘ Fin.snoc c d) b' : Fin (m + 2) → M') (Fin.last m).castSucc := by
            simpa only [Fin.snoc_castSucc, Fin.snoc_last, Function.comp_apply] using
              (hcut d).2.mpr hd₀_gt
          convert hθM b' h1' using 1
          funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
        · have hallN : ∀ x : N, ψ.Realize (Fin.snoc (fun i ↦ (c i : N)) x) := by
            intro x
            refine hno_fr x fun e heFr _ ↦ ?_
            have he_ne : e ≠ b := fun heq ↦ hbB (heq ▸ hFr_sub heFr)
            rcases lt_or_gt_of_ne he_ne with heb | hbe
            · exact hlo ⟨e, Finset.mem_filter.mpr ⟨hFr_fin.mem_toFinset.mpr heFr, heb⟩⟩
            · exact hhi ⟨e, Finset.mem_filter.mpr ⟨hFr_fin.mem_toFinset.mpr heFr, hbe⟩⟩
          have hθN : (reAllLast ψ).Realize (fun i ↦ (c i : N)) := by
            rw [realize_reAllLast]; exact hallN
          have hθM := (elemEmb_substructure_map_formula B g (reAllLast ψ) c).mpr hθN
          rw [realize_reAllLast] at hθM
          exact hθM b'
    refine ⟨fun hM' ↦ ?_, hdir φ⟩
    by_contra hnot
    exact hdir (∼φ) (Formula.realize_not.mpr hnot) hM'

omit [Field N] [LinearOrder N] [IsStrictOrderedRing N] [CompatibleRealExpansion F N] hN in
/-- Parameter extraction for `x ∈ dcl N (B ∪ {b})`: there exist `c : Fin m → B` and a formula
`φ : Formula (Fin (m + 2))` uniquely defining `x` over `(c, b)`. -/
lemma exists_defining_formula_of_mem_dcl_insert
    (B : (realExpansion F).ElementarySubstructure N) {b x : N}
    (hx : x ∈ (realExpansion F).dcl N ((B : Set N) ∪ {b})) :
    ∃ (m : ℕ) (c : Fin m → B) (φ : (realExpansion F).Formula (Fin (m + 2))),
      ∀ y : N, φ.Realize (Fin.snoc (Fin.snoc (fun i ↦ (c i : N)) b) y) ↔ y = x := by
  classical
  rw [mem_dcl_iff, Set.Definable₁] at hx
  obtain ⟨ψ, hψ⟩ := Set.definable_iff_exists_formula_sum.mp hx
  let A : Set N := (B : Set N) ∪ {b}
  let S : Finset A :=
    (ψ.freeVarFinset.preimage Sum.inl fun _ _ _ _ hEq ↦ Sum.inl.inj hEq).filter
      (fun a : A ↦ a.val ∈ (B : Set N))
  let m : ℕ := S.card
  let e : S ≃ Fin m := S.equivFin
  let c : Fin m → B := fun i ↦ ⟨(e.symm i).val.val, (Finset.mem_filter.mp (e.symm i).property).2⟩
  let mapVar : A ⊕ Fin 1 → Fin (m + 2) := fun z ↦
    match z with
    | Sum.inl a =>
        if ha : a ∈ S then ((e ⟨a, ha⟩).castSucc).castSucc
        else (Fin.last m).castSucc
    | Sum.inr _ => Fin.last (m + 1)
  refine ⟨m, c, ψ.relabel mapVar, fun y ↦ ?_⟩
  have hmem : (![y] : Fin 1 → N) ∈ {v : Fin 1 → N | v 0 ∈ ({x} : Set N)} ↔
      ψ.Realize (Sum.elim (fun a : A ↦ a.val) ![y]) := by
    rw [hψ]; rfl
  rw [show (y = x) ↔ (![y] : Fin 1 → N) ∈ {v : Fin 1 → N | v 0 ∈ ({x} : Set N)} by simp,
    hmem, Formula.realize_relabel]
  let w : Fin (m + 2) → N := Fin.snoc (Fin.snoc (fun i ↦ (c i : N)) b) y
  have hagree : ∀ z : ψ.freeVarFinset,
      Sum.elim (fun a : A ↦ a.val) ![y] z.val = (w ∘ mapVar) z.val := by
    rintro ⟨z, hz⟩
    cases z with
    | inl a =>
      by_cases haB : a.val ∈ (B : Set N)
      · have haS : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_preimage.mpr hz, haB⟩
        simp only [Sum.elim_inl, Function.comp_apply, mapVar, dite_eq_left_of_eq_true (eq_true haS),
          w, Fin.snoc_castSucc, c, Equiv.symm_apply_apply]
      · have haS : a ∉ S := fun haS ↦ haB (Finset.mem_filter.mp haS).2
        have hab : a.val = b := by
          rcases a.property with hB | hEq
          · exact (haB hB).elim
          · exact hEq
        simp only [Sum.elim_inl, Function.comp_apply, mapVar,
          dite_eq_right_of_eq_false (eq_false haS), w, Fin.snoc_castSucc, Fin.snoc_last, hab]
    | inr j =>
      fin_cases j
      simp [mapVar, w]
  have h1 := BoundedFormula.realize_restrictFreeVar (φ := ψ) (f := id)
    (v := fun z : ψ.freeVarFinset ↦ Sum.elim (fun a : A ↦ a.val) ![y] z.val)
    (v' := Sum.elim (fun a : A ↦ a.val) ![y]) (xs := default) (fun _ ↦ rfl)
  have h2 := BoundedFormula.realize_restrictFreeVar (φ := ψ) (f := id)
    (v := fun z : ψ.freeVarFinset ↦ Sum.elim (fun a : A ↦ a.val) ![y] z.val)
    (v' := w ∘ mapVar) (xs := default) (fun z ↦ hagree z)
  exact (h1.symm.trans h2).symm

omit hM' in
/-- **Unique O-Minimal 1-Point Elementary Extension**: if `N` is o-minimal and `b : N`, `b' : M'`
realize the same order cut over `B ≼ N` via `g : B ↪ₑ M'`, then `g` extends uniquely to an
elementary embedding `dcl(B ∪ {b}) ↪ₑ M'` sending `b ↦ b'`. -/
theorem exists_unique_elemEmb_dcl_insert_of_sameCut [(realExpansion F).IsOMinimal N]
    (B : (realExpansion F).ElementarySubstructure N)
    (g : B ↪ₑ[realExpansion F] M') {b : N} {b' : M'} (hcut : SameCut B g b b') :
    let B' := dclElementarySubstructure (F := F) (N := N) ((B : Set N) ∪ {b})
    ∃! g' : B' ↪ₑ[realExpansion F] M',
      (∀ a : B, g' ⟨a.val, by
        change a.val ∈ (dclElementarySubstructure (F := F) (N := N) ((B : Set N) ∪ {b}) : Set N)
        rw [coe_dclElementarySubstructure]
        exact (realExpansion F).dcl N |>.le_closure _ (Or.inl a.property)⟩ = g a) ∧
      g' ⟨b, by
        change b ∈ (dclElementarySubstructure (F := F) (N := N) ((B : Set N) ∪ {b}) : Set N)
        rw [coe_dclElementarySubstructure]
        exact (realExpansion F).dcl N |>.le_closure _ (Or.inr rfl)⟩ = b' := by
  classical
  intro B'
  have hsubB : (B : Set N) ⊆ (B' : Set N) := fun a ha ↦ by
    rw [coe_dclElementarySubstructure]
    exact ((realExpansion F).dcl N).le_closure _ (Or.inl ha)
  have hbB' : b ∈ (B' : Set N) := by
    rw [coe_dclElementarySubstructure]
    exact ((realExpansion F).dcl N).le_closure _ (Or.inr rfl)
  have hdef : ∀ x : B',
      ∃ (m : ℕ) (c : Fin m → B) (φ : (realExpansion F).Formula (Fin (m + 2))),
        ∀ y : N, φ.Realize (Fin.snoc (Fin.snoc (fun i ↦ (c i : N)) b) y) ↔ y = x.val := by
    intro x
    have hx : x.val ∈ (B' : Set N) := x.property
    rw [coe_dclElementarySubstructure] at hx
    exact exists_defining_formula_of_mem_dcl_insert B hx
  choose mx cx φx hφx using hdef
  have hex_uniq : ∀ x : B',
      ∃! y' : M', (φx x).Realize (Fin.snoc (Fin.snoc (g ∘ cx x) b') y') := by
    intro x
    let uniqF : (realExpansion F).Formula (Fin (mx x + 1)) :=
      reExLast (φx x) ⊓
        reAllLast (reAllLast
          (((φx x).relabel
              (Fin.snoc (fun i ↦ (i.castSucc).castSucc) (Fin.last (mx x + 1)).castSucc) ⊓
            (φx x).relabel
              (Fin.snoc (fun i ↦ (i.castSucc).castSucc) (Fin.last (mx x + 2)))) ⟹
            Term.equal (Term.var (Fin.last (mx x + 1)).castSucc) (Term.var (Fin.last (mx x + 2)))))
    have hN_uniq : uniqF.Realize (Fin.snoc (fun i ↦ (cx x i : N)) b) := by
      simp only [uniqF, Formula.realize_inf, realize_reExLast, realize_reAllLast,
        Formula.realize_imp, Formula.realize_equal, Term.realize_var, Formula.realize_relabel,
        Fin.snoc_castSucc, Fin.snoc_last]
      refine ⟨⟨x.val, (hφx x x.val).mpr rfl⟩, fun y₁ y₂ ⟨h1, h2⟩ ↦ ?_⟩
      have h1' : (φx x).Realize (Fin.snoc (Fin.snoc (fun i ↦ (cx x i : N)) b) y₁) := by
        convert h1 using 1; funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
      have h2' : (φx x).Realize (Fin.snoc (Fin.snoc (fun i ↦ (cx x i : N)) b) y₂) := by
        convert h2 using 1; funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
      exact ((hφx x y₁).mp h1').trans ((hφx x y₂).mp h2').symm
    have hM'_uniq := (realize_formula_of_sameCut B g hcut uniqF (cx x)).mpr hN_uniq
    simp only [uniqF, Formula.realize_inf, realize_reExLast, realize_reAllLast,
      Formula.realize_imp, Formula.realize_equal, Term.realize_var, Formula.realize_relabel,
      Fin.snoc_castSucc, Fin.snoc_last] at hM'_uniq
    obtain ⟨⟨y₀, hy₀⟩, huniq⟩ := hM'_uniq
    refine ⟨y₀, hy₀, fun y₁ hy₁ ↦ huniq y₁ y₀ ⟨?_, ?_⟩⟩
    · convert hy₁ using 1; funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
    · convert hy₀ using 1; funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  let gFun : B' → M' := fun x ↦ Classical.choose (hex_uniq x).exists
  have hgFun_iff : ∀ (x : B') (y' : M'),
      (φx x).Realize (Fin.snoc (Fin.snoc (g ∘ cx x) b') y') ↔ y' = gFun x := fun x y' ↦ by
    have hspec : (φx x).Realize (Fin.snoc (Fin.snoc (g ∘ cx x) b') (gFun x)) :=
      Classical.choose_spec (hex_uniq x).exists
    refine ⟨fun hy ↦ (hex_uniq x).unique hy hspec, fun hy ↦ hy ▸ hspec⟩
  let g' : B' ↪ₑ[realExpansion F] M' :=
    { toFun := gFun
      map_formula' := by
        intro k θ xs
        let idx := Sigma fun j : Fin k ↦ Fin (mx (xs j))
        let M : ℕ := Fintype.card idx
        let e : idx ≃ Fin M := Fintype.equivFin idx
        let cAll : Fin M → B := fun p ↦ cx (xs (e.symm p).1) (e.symm p).2
        have hcAll : ∀ (j : Fin k) (l : Fin (mx (xs j))), cAll (e ⟨j, l⟩) = cx (xs j) l := by
          intro j l; dsimp only [cAll]; rw [e.symm_apply_apply]
        let φList : List ((realExpansion F).Formula (Fin (M + 1) ⊕ Fin k)) :=
          (List.finRange k).map fun j ↦
            (φx (xs j)).relabel (Fin.snoc
              (Fin.snoc (fun l ↦ Sum.inl (e ⟨j, l⟩).castSucc) (Sum.inl (Fin.last M)))
              (Sum.inr j))
        let body : (realExpansion F).Formula (Fin (M + 1) ⊕ Fin k) :=
          formulaListInf φList ⊓ θ.relabel Sum.inr
        let ψ : (realExpansion F).Formula (Fin (M + 1)) := body.iExs (Fin k)
        have hψN : ψ.Realize (Fin.snoc (fun p ↦ (cAll p : N)) b) ↔
            θ.Realize (fun j ↦ (xs j : N)) := by
          simp only [ψ, Formula.realize_iExs, body, Formula.realize_inf, Formula.realize_relabel,
            Sum.elim_comp_inr]
          constructor
          · rintro ⟨ys, hlist, hθy⟩
            have hys : ys = fun j ↦ (xs j : N) := by
              funext j
              rw [realize_formulaListInf] at hlist
              have hj := hlist _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
              rw [Formula.realize_relabel] at hj
              have hj' : (φx (xs j)).Realize
                  (Fin.snoc (Fin.snoc (fun l ↦ (cx (xs j) l : N)) b) (ys j)) := by
                convert hj using 1
                funext i; refine Fin.lastCases ?_ (fun i' ↦ ?_) i
                · simp
                · refine Fin.lastCases ?_ (fun l ↦ ?_) i' <;> simp [hcAll]
              exact (hφx (xs j) (ys j)).mp hj'
            rwa [← hys]
          · intro hθx
            refine ⟨fun j ↦ (xs j : N), ?_, hθx⟩
            rw [realize_formulaListInf]
            intro ξ hξ
            rcases List.mem_map.mp hξ with ⟨j, _, rfl⟩
            rw [Formula.realize_relabel]
            convert (hφx (xs j) (xs j).val).mpr rfl using 1
            funext i; refine Fin.lastCases ?_ (fun i' ↦ ?_) i
            · simp
            · refine Fin.lastCases ?_ (fun l ↦ ?_) i' <;> simp [hcAll]
        have hψM' : ψ.Realize (Fin.snoc (g ∘ cAll) b') ↔ θ.Realize (gFun ∘ xs) := by
          simp only [ψ, Formula.realize_iExs, body, Formula.realize_inf, Formula.realize_relabel,
            Sum.elim_comp_inr]
          constructor
          · rintro ⟨ys, hlist, hθy⟩
            have hys : ys = gFun ∘ xs := by
              funext j
              rw [realize_formulaListInf] at hlist
              have hj := hlist _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
              rw [Formula.realize_relabel] at hj
              have hj' : (φx (xs j)).Realize
                  (Fin.snoc (Fin.snoc (g ∘ cx (xs j)) b') (ys j)) := by
                convert hj using 1
                funext i; refine Fin.lastCases ?_ (fun i' ↦ ?_) i
                · simp
                · refine Fin.lastCases ?_ (fun l ↦ ?_) i' <;> simp [hcAll]
              exact (hgFun_iff (xs j) (ys j)).mp hj'
            rwa [← hys]
          · intro hθg
            refine ⟨gFun ∘ xs, ?_, hθg⟩
            rw [realize_formulaListInf]
            intro ξ hξ
            rcases List.mem_map.mp hξ with ⟨j, _, rfl⟩
            rw [Formula.realize_relabel]
            convert (hgFun_iff (xs j) (gFun (xs j))).mpr rfl using 1
            funext i; refine Fin.lastCases ?_ (fun i' ↦ ?_) i
            · simp
            · refine Fin.lastCases ?_ (fun l ↦ ?_) i' <;> simp [hcAll]
        exact hψM'.symm.trans ((realize_formula_of_sameCut B g hcut ψ cAll).trans
          (hψN.trans (B'.subtype.map_formula θ xs))) }
  have hg'_B : ∀ a : B, g' ⟨a.val, hsubB a.property⟩ = g a := fun a ↦ by
    let x : B' := ⟨a.val, hsubB a.property⟩
    let ψa : (realExpansion F).Formula (Fin (mx x + 2)) :=
      (φx x).relabel (Fin.snoc
        (Fin.snoc (fun i ↦ (i.castSucc).castSucc) (Fin.last (mx x + 1)))
        (Fin.last (mx x)).castSucc)
    have hNa : ψa.Realize
        (Fin.snoc (fun i ↦ (((Fin.snoc (cx x) a : Fin (mx x + 1) → B) i) : N)) b) := by
      rw [Formula.realize_relabel]
      convert (hφx x a.val).mpr rfl using 1
      funext i; refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · simp
      · refine Fin.lastCases ?_ (fun l ↦ ?_) i' <;> simp
    have hM'a := (realize_formula_of_sameCut B g hcut ψa (Fin.snoc (cx x) a)).mpr hNa
    rw [Formula.realize_relabel] at hM'a
    have hM'a' : (φx x).Realize (Fin.snoc (Fin.snoc (g ∘ cx x) b') (g a)) := by
      convert hM'a using 1
      funext i; refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · simp
      · refine Fin.lastCases ?_ (fun l ↦ ?_) i' <;> simp
    exact ((hgFun_iff x (g a)).mp hM'a').symm
  have hg'_b : g' ⟨b, hbB'⟩ = b' := by
    let x : B' := ⟨b, hbB'⟩
    let ψb : (realExpansion F).Formula (Fin (mx x + 1)) :=
      (φx x).relabel (Fin.snoc (Fin.snoc Fin.castSucc (Fin.last (mx x))) (Fin.last (mx x)))
    have hNb : ψb.Realize (Fin.snoc (fun i ↦ (cx x i : N)) b) := by
      rw [Formula.realize_relabel]
      convert (hφx x b).mpr rfl using 1
      funext i; refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · simp
      · refine Fin.lastCases ?_ (fun l ↦ ?_) i' <;> simp
    have hM'b := (realize_formula_of_sameCut B g hcut ψb (cx x)).mpr hNb
    rw [Formula.realize_relabel] at hM'b
    have hM'b' : (φx x).Realize (Fin.snoc (Fin.snoc (g ∘ cx x) b') b') := by
      convert hM'b using 1
      funext i; refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · simp
      · refine Fin.lastCases ?_ (fun l ↦ ?_) i' <;> simp
    exact ((hgFun_iff x b').mp hM'b').symm
  refine ⟨g', ⟨hg'_B, hg'_b⟩, fun h ⟨hhB, hhb⟩ ↦ ?_⟩
  ext x
  let tup : Fin (mx x + 2) → B' :=
    Fin.snoc (Fin.snoc (fun i ↦ ⟨(cx x i).val, hsubB (cx x i).property⟩) ⟨b, hbB'⟩) x
  have hNx : (φx x).Realize (B'.subtype ∘ tup) := by
    convert (hφx x x.val).mpr rfl using 1
    funext i; refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · simp [tup]
    · refine Fin.lastCases ?_ (fun l ↦ ?_) i' <;> simp [tup]
  have hBx := (B'.subtype.map_formula (φx x) tup).mp hNx
  have hM'h := (h.map_formula (φx x) tup).mpr hBx
  have harg : h ∘ tup = Fin.snoc (Fin.snoc (g ∘ cx x) b') (h x) := by
    funext i; refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · simp [tup]
    · refine Fin.lastCases ?_ (fun l ↦ ?_) i'
      · simp [tup, hhb]
      · simp [tup, hhB]
  rw [harg] at hM'h
  exact (hgFun_iff x (h x)).mp hM'h

end OnePointExtension

/-! ### 4. Universe-Preserving Compactness Realization of Order Cuts -/

section CompactnessCuts

universe w

private lemma lhomWithConstantsMap_isExpansionOn_cut {L : Language} {α β M : Type*}
    [L.Structure M] {f : α → β} {vα : α → M} {vβ : β → M} (h : vβ ∘ f = vα) :
    @LHom.IsExpansionOn L[[α]] L[[β]] (L.lhomWithConstantsMap f) M
      (@withConstantsStructure L M _ α (constantsOn.structure vα))
      (@withConstantsStructure L M _ β (constantsOn.structure vβ)) := by
  let _ : (constantsOn α).Structure M := constantsOn.structure vα
  let _ : (constantsOn β).Structure M := constantsOn.structure vβ
  refine ⟨fun {n} fn _ ↦ ?_,
    fun {_} R _ ↦ by cases R with | inl _ => rfl | inr r => exact r.elim⟩
  cases fn with
  | inl _ => rfl
  | inr c => cases n with | zero => exact congrFun h c | succ _ => exact isEmptyElim c

private lemma lhomWithConstantsMap_isExpansionOn_reduct_cut {L : Language} {α β N : Type*}
    [instβ : L[[β]].Structure N] (f : α → β) :
    @LHom.IsExpansionOn L[[α]] L[[β]] (L.lhomWithConstantsMap f) N
      (@withConstantsStructure L N ((L.lhomWithConstants β).reduct N) α
        (constantsOn.structure fun a ↦ (L.con (f a) : N))) instβ := by
  let _ : L.Structure N := (L.lhomWithConstants β).reduct N
  let _ : (constantsOn α).Structure N := constantsOn.structure fun a ↦ (L.con (f a) : N)
  refine ⟨fun {n} fn xs ↦ ?_,
    fun {_} R _ ↦ by cases R with | inl _ => rfl | inr r => exact r.elim⟩
  cases fn with
  | inl _ => rfl
  | inr c => cases n with | zero => rw [Unique.eq_default xs]; rfl | succ _ => exact isEmptyElim c

/-- General universe-preserving compactness realization of order cuts and inequality constraints
inside an elementary extension `j : M' ↪ₑ[realExpansion F] M''`. -/
theorem exists_elemExt_realizing_cut_ne_set {F : FunctionFamily} {M' : Type w}
    [Field M'] [LinearOrder M'] [IsStrictOrderedRing M']
    [(realExpansion F).Structure M'] [CompatibleRealExpansion F M']
    [M' ⊨ realExpansionTheory F]
    (Lset Uset Nset : Set M')
    (hfin : ∀ (SL SU SN : Finset M'), (SL : Set M') ⊆ Lset → (SU : Set M') ⊆ Uset →
      (SN : Set M') ⊆ Nset →
      ∃ c₀ : M',
        (∀ l ∈ SL, l < c₀) ∧ (∀ u ∈ SU, c₀ < u) ∧ (∀ z ∈ SN, c₀ ≠ z)) :
    ∃ (M'' : Type w) (_ : Field M'') (_ : LinearOrder M'') (_ : IsStrictOrderedRing M'')
      (_ : (realExpansion F).Structure M'') (_ : CompatibleRealExpansion F M'')
      (_ : M'' ⊨ realExpansionTheory F)
      (j : M' ↪ₑ[realExpansion F] M'') (c : M''),
      (∀ l ∈ Lset, j l < c) ∧ (∀ u ∈ Uset, c < j u) ∧ (∀ z ∈ Nset, c ≠ j z) := by
  classical
  let L := realExpansion F
  let γ : Type w := M' ⊕ PUnit.{w + 1}
  let inlM : L[[M']] →ᴸ L[[γ]] := L.lhomWithConstantsMap Sum.inl
  let cTerm : L[[γ]].Term Empty := (L.con (Sum.inr PUnit.unit : γ)).term
  let mTerm (x : M') : L[[γ]].Term Empty := (L.con (Sum.inl x : γ)).term
  let ltSent (s t : L[[γ]].Term Empty) : L[[γ]].Sentence :=
    BoundedFormula.rel (Sum.inl RealExpansionRel.leSym) ![s.relabel Sum.inl, t.relabel Sum.inl] ⊓
      ∼(Term.equal s t)
  let Lsent : Set L[[γ]].Sentence := {ξ | ∃ l ∈ Lset, ξ = ltSent (mTerm l) cTerm}
  let Usent : Set L[[γ]].Sentence := {ξ | ∃ u ∈ Uset, ξ = ltSent cTerm (mTerm u)}
  let Nsent : Set L[[γ]].Sentence := {ξ | ∃ z ∈ Nset, ξ = ∼(Term.equal cTerm (mTerm z))}
  let Γ : L[[γ]].Theory := inlM.onTheory (L.elementaryDiagram M') ∪ Lsent ∪ Usent ∪ Nsent
  have hsat : Γ.IsSatisfiable := by
    rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]
    intro S hS
    let S_L : Finset L[[γ]].Sentence := S.filter (· ∈ Lsent)
    let S_U : Finset L[[γ]].Sentence := S.filter (· ∈ Usent)
    let S_N : Finset L[[γ]].Sentence := S.filter (· ∈ Nsent)
    choose lf hlf_mem hlf_eq using fun ξ : ↥S_L ↦ (Finset.mem_filter.mp ξ.property).2
    choose uf huf_mem huf_eq using fun ξ : ↥S_U ↦ (Finset.mem_filter.mp ξ.property).2
    choose nf hnf_mem hnf_eq using fun ξ : ↥S_N ↦ (Finset.mem_filter.mp ξ.property).2
    let SL : Finset M' := S_L.attach.image lf
    let SU : Finset M' := S_U.attach.image uf
    let SN : Finset M' := S_N.attach.image nf
    have hSL : (SL : Set M') ⊆ Lset := by
      rintro _ hx; rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨ξ, _, rfl⟩
      exact hlf_mem ξ
    have hSU : (SU : Set M') ⊆ Uset := by
      rintro _ hx; rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨ξ, _, rfl⟩
      exact huf_mem ξ
    have hSN : (SN : Set M') ⊆ Nset := by
      rintro _ hx; rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨ξ, _, rfl⟩
      exact hnf_mem ξ
    obtain ⟨c₀, hcL, hcU, hcN⟩ := hfin SL SU SN hSL hSU hSN
    let valγ : γ → M' := Sum.elim id (fun _ ↦ c₀)
    let _ : (constantsOn γ).Structure M' := constantsOn.structure valγ
    have hinl_exp := lhomWithConstantsMap_isExpansionOn_cut (L := L)
      (f := (Sum.inl : M' → γ)) (vα := id) (vβ := valγ) rfl
    have hlt_real : ∀ (s t : L[[γ]].Term Empty),
        M' ⊨ ltSent s t ↔ s.realize default < t.realize default := fun s t ↦ by
      simp only [ltSent, Sentence.Realize, Formula.realize_inf, Formula.realize_not,
        Formula.realize_equal]
      change Structure.RelMap (L := L) (M := M') RealExpansionRel.leSym _ ∧ _ ↔ _
      have harg : (fun i : Fin 2 ↦
          (![s.relabel Sum.inl, t.relabel Sum.inl] i).realize
            (Sum.elim (default : Empty → M') (default : Fin 0 → M'))) =
          ![s.realize default, t.realize default] := by
        funext i; fin_cases i <;> simp [Term.realize_relabel]
      rw [harg, CompatibleRealExpansion.relMap_le]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact lt_iff_le_and_ne.symm
    have hM'_S : M' ⊨ (S : L[[γ]].Theory) := ⟨fun χ hχ ↦ by
      rcases hS hχ with ((⟨ξ, hξ, rfl⟩ | hχL) | hχU) | hχN
      · exact (@LHom.realize_onSentence L[[M']] L[[γ]] M' inferInstance inferInstance
          inlM hinl_exp ξ).mpr hξ
      · have hmem : χ ∈ S_L := Finset.mem_filter.mpr ⟨hχ, hχL⟩
        have heq : χ = ltSent (mTerm (lf ⟨χ, hmem⟩)) cTerm := hlf_eq ⟨χ, hmem⟩
        rw [heq, hlt_real]
        exact hcL (lf ⟨χ, hmem⟩)
          (Finset.mem_image_of_mem lf (Finset.mem_attach _ ⟨χ, hmem⟩))
      · have hmem : χ ∈ S_U := Finset.mem_filter.mpr ⟨hχ, hχU⟩
        have heq : χ = ltSent cTerm (mTerm (uf ⟨χ, hmem⟩)) := huf_eq ⟨χ, hmem⟩
        rw [heq, hlt_real]
        exact hcU (uf ⟨χ, hmem⟩)
          (Finset.mem_image_of_mem uf (Finset.mem_attach _ ⟨χ, hmem⟩))
      · have hmem : χ ∈ S_N := Finset.mem_filter.mpr ⟨hχ, hχN⟩
        have heq : χ = ∼(Term.equal cTerm (mTerm (nf ⟨χ, hmem⟩))) := hnf_eq ⟨χ, hmem⟩
        rw [heq, Sentence.Realize, Formula.realize_not, Formula.realize_equal]
        exact hcN (nf ⟨χ, hmem⟩)
          (Finset.mem_image_of_mem nf (Finset.mem_attach _ ⟨χ, hmem⟩))⟩
    exact Theory.Model.isSatisfiable M'
  obtain ⟨M₀⟩ := hsat
  let _ : (realExpansion F).Structure M₀ := (L.lhomWithConstants γ).reduct M₀
  have _ : (L.lhomWithConstants γ).IsExpansionOn M₀ :=
    (L.lhomWithConstants γ).isExpansionOn_reduct M₀
  let jFun : M' → M₀ := fun x ↦ (L.con (Sum.inl x : γ) : M₀)
  let c : M₀ := (L.con (Sum.inr PUnit.unit : γ) : M₀)
  have hj_mod : @Theory.Model L[[M']] M₀
      (@withConstantsStructure L M₀ _ M' (constantsOn.structure jFun))
      (L.elementaryDiagram M') := by
    let _ : (constantsOn M').Structure M₀ := constantsOn.structure jFun
    have hinl_M₀ := lhomWithConstantsMap_isExpansionOn_reduct_cut (L := L) (N := M₀)
      (Sum.inl : M' → γ)
    exact ⟨fun ξ hξ ↦ (@LHom.realize_onSentence L[[M']] L[[γ]] M₀ inferInstance M₀.struc
      inlM hinl_M₀ ξ).mp
      (Theory.realize_sentence_of_mem Γ (Or.inl (Or.inl (Or.inl ⟨ξ, hξ, rfl⟩))))⟩
  let j : M' ↪ₑ[L] M₀ :=
    (ElementaryEmbedding.equivModelsElementaryDiagram L M' M₀).symm ⟨jFun, hj_mod⟩
  have _ : M₀ ⊨ realExpansionTheory F := ⟨fun σ hσ ↦
    (j.map_sentence σ).mp (Theory.realize_sentence_of_mem (M := M') (realExpansionTheory F) hσ)⟩
  let _ : Field M₀ := fieldOfRealExpansion F M₀
  let _ : LinearOrder M₀ := linearOrderOfRealExpansion F M₀
  have _ : IsStrictOrderedRing M₀ := isStrictOrderedRing_of_realExpansion F M₀
  have _ : CompatibleRealExpansion F M₀ := compatibleRealExpansion_of_models F M₀
  have hlt_M₀ : ∀ (s t : L[[γ]].Term Empty),
      M₀ ⊨ ltSent s t ↔ s.realize default < t.realize default := fun s t ↦ by
    simp only [ltSent, Sentence.Realize, Formula.realize_inf, Formula.realize_not,
      Formula.realize_equal]
    change Structure.RelMap (L := L) (M := M₀) RealExpansionRel.leSym _ ∧ _ ↔ _
    have harg : (fun i : Fin 2 ↦
        (![s.relabel Sum.inl, t.relabel Sum.inl] i).realize
          (Sum.elim (default : Empty → M₀) (default : Fin 0 → M₀))) =
        ![s.realize default, t.realize default] := by
      funext i; fin_cases i <;> simp [Term.realize_relabel]
    rw [harg, CompatibleRealExpansion.relMap_le]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact lt_iff_le_and_ne.symm
  refine ⟨M₀, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, j, c, ?_, ?_, ?_⟩
  · intro l hl
    have hsent :=
      Theory.realize_sentence_of_mem (M := M₀) Γ (Or.inl (Or.inl (Or.inr ⟨l, hl, rfl⟩)))
    rw [hlt_M₀] at hsent
    simpa only [mTerm, cTerm, Term.realize_constants,
      ElementaryEmbedding.equivModelsElementaryDiagram_symm_apply, j, jFun, c] using hsent
  · intro u hu
    have hsent := Theory.realize_sentence_of_mem (M := M₀) Γ (Or.inl (Or.inr ⟨u, hu, rfl⟩))
    rw [hlt_M₀] at hsent
    simpa only [mTerm, cTerm, Term.realize_constants,
      ElementaryEmbedding.equivModelsElementaryDiagram_symm_apply, j, jFun, c] using hsent
  · intro z hz
    have hsent := Theory.realize_sentence_of_mem (M := M₀) Γ (Or.inr ⟨z, hz, rfl⟩)
    rw [Sentence.Realize, Formula.realize_not, Formula.realize_equal] at hsent
    simpa only [mTerm, cTerm, Term.realize_constants,
      ElementaryEmbedding.equivModelsElementaryDiagram_symm_apply, j, jFun, c] using hsent

/-- Realize any consistent order cut `(Lset, Uset)` over `M'` in an elementary extension
`M'' ≻ M'` in the same universe. -/
theorem exists_elemExt_realizing_orderCut {F : FunctionFamily} {M' : Type w}
    [Field M'] [LinearOrder M'] [IsStrictOrderedRing M']
    [(realExpansion F).Structure M'] [CompatibleRealExpansion F M']
    [M' ⊨ realExpansionTheory F]
    (Lset Uset : Set M') (hcut : ∀ l ∈ Lset, ∀ u ∈ Uset, l < u) :
    ∃ (M'' : Type w) (_ : Field M'') (_ : LinearOrder M'') (_ : IsStrictOrderedRing M'')
      (_ : (realExpansion F).Structure M'') (_ : CompatibleRealExpansion F M'')
      (_ : M'' ⊨ realExpansionTheory F)
      (j : M' ↪ₑ[realExpansion F] M'') (c : M''),
      (∀ l ∈ Lset, j l < c) ∧ (∀ u ∈ Uset, c < j u) := by
  obtain ⟨M'', _, _, _, _, _, _, j, c, hL, hU, _⟩ :=
    exists_elemExt_realizing_cut_ne_set (F := F) Lset Uset ∅ fun SL SU _ hSL hSU hSN ↦ by
      by_cases hLne : SL.Nonempty
      · by_cases hUne : SU.Nonempty
        · let l₀ := SL.max' hLne
          let u₀ := SU.min' hUne
          have hlu : l₀ < u₀ :=
            hcut l₀ (hSL (Finset.max'_mem SL hLne)) u₀ (hSU (Finset.min'_mem SU hUne))
          refine ⟨(l₀ + u₀) / 2, fun l hl ↦ ?_, fun u hu ↦ ?_,
            fun _ hz ↦ (hSN hz).elim⟩
          · have hle : l ≤ l₀ := Finset.le_max' SL l hl; linarith
          · have hle : u₀ ≤ u := Finset.min'_le SU u hu; linarith
        · let l₀ := SL.max' hLne
          refine ⟨l₀ + 1, fun l hl ↦ ?_, fun u hu ↦ (hUne ⟨u, hu⟩).elim,
            fun _ hz ↦ (hSN hz).elim⟩
          have hle : l ≤ l₀ := Finset.le_max' SL l hl; linarith
      · by_cases hUne : SU.Nonempty
        · let u₀ := SU.min' hUne
          refine ⟨u₀ - 1, fun l hl ↦ (hLne ⟨l, hl⟩).elim, fun u hu ↦ ?_,
            fun _ hz ↦ (hSN hz).elim⟩
          have hle : u₀ ≤ u := Finset.min'_le SU u hu; linarith
        · exact ⟨0, fun l hl ↦ (hLne ⟨l, hl⟩).elim, fun u hu ↦ (hUne ⟨u, hu⟩).elim,
            fun _ hz ↦ (hSN hz).elim⟩
  exact ⟨M'', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, j, c, hL, hU⟩

/-- Realize the order cut of a point `y₀ : M'` over `(Lset, Uset)` by a distinct point
`c ≠ j y₀` in an elementary extension `M'' ≻ M'`. -/
theorem exists_elemExt_realizing_orderCut_ne {F : FunctionFamily} {M' : Type w}
    [Field M'] [LinearOrder M'] [IsStrictOrderedRing M']
    [(realExpansion F).Structure M'] [CompatibleRealExpansion F M']
    [M' ⊨ realExpansionTheory F]
    (Lset Uset : Set M') (y₀ : M')
    (hL : ∀ l ∈ Lset, l < y₀) (hU : ∀ u ∈ Uset, y₀ < u) :
    ∃ (M'' : Type w) (_ : Field M'') (_ : LinearOrder M'') (_ : IsStrictOrderedRing M'')
      (_ : (realExpansion F).Structure M'') (_ : CompatibleRealExpansion F M'')
      (_ : M'' ⊨ realExpansionTheory F)
      (j : M' ↪ₑ[realExpansion F] M'') (c : M''),
      (∀ l ∈ Lset, j l < c) ∧ (∀ u ∈ Uset, c < j u) ∧ c ≠ j y₀ := by
  obtain ⟨M'', _, _, _, _, _, _, j, c, hL', hU', hN'⟩ :=
    exists_elemExt_realizing_cut_ne_set (F := F) Lset Uset {y₀} fun SL SU SN hSL hSU hSN ↦ by
      by_cases hUne : SU.Nonempty
      · let u₀ := SU.min' hUne
        have hyu : y₀ < u₀ := hU u₀ (hSU (Finset.min'_mem SU hUne))
        refine ⟨(y₀ + u₀) / 2, fun l hl ↦ ?_, fun u hu ↦ ?_, fun z hz ↦ ?_⟩
        · have hly : l < y₀ := hL l (hSL hl); linarith
        · have hle : u₀ ≤ u := Finset.min'_le SU u hu; linarith
        · have hzy : z = y₀ := hSN hz; subst hzy; linarith
      · refine ⟨y₀ + 1, fun l hl ↦ ?_, fun u hu ↦ (hUne ⟨u, hu⟩).elim,
          fun z hz ↦ ?_⟩
        · have hly : l < y₀ := hL l (hSL hl); linarith
        · have hzy : z = y₀ := hSN hz; subst hzy; linarith
  exact ⟨M'', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, j, c, hL', hU', hN' y₀ rfl⟩

/-- Construct an elementary extension `M'' ≻ M'` containing an element `c` strictly larger than
every element of `M'`. -/
theorem exists_elemExt_gt_all {F : FunctionFamily} {M' : Type w}
    [Field M'] [LinearOrder M'] [IsStrictOrderedRing M']
    [(realExpansion F).Structure M'] [CompatibleRealExpansion F M']
    [M' ⊨ realExpansionTheory F] :
    ∃ (M'' : Type w) (_ : Field M'') (_ : LinearOrder M'') (_ : IsStrictOrderedRing M'')
      (_ : (realExpansion F).Structure M'') (_ : CompatibleRealExpansion F M'')
      (_ : M'' ⊨ realExpansionTheory F)
      (j : M' ↪ₑ[realExpansion F] M'') (c : M''),
      ∀ x : M', j x < c := by
  obtain ⟨M'', _, _, _, _, _, _, j, c, hL, _⟩ :=
    exists_elemExt_realizing_orderCut (F := F) (M' := M') Set.univ ∅ (fun _ _ _ hu ↦ hu.elim)
  exact ⟨M'', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, j, c, fun x ↦ hL x trivial⟩

end CompactnessCuts

end Real
