module

public import PaperLib.GroupTheory.Equations.GroupWordCompiler

/-!
# Syntactic Equation Reduction and Decidability Transfer for Groups

Constructs the syntactic equation-reduction compiler for positive-existential interpretations of
groups inside enriched groups (`equation_reduction_group`,
`equation_reduction_group_isSatisfiable`), and proves primitive-recursive many-one decidability
transfer: `manyOneReducible_formula_of_isPEInterpretableGroup`,
`isDecidableDP_of_isPEInterpretableGroup`.

## Main declarations

- `equation_reduction_group`, `equation_reduction_group_isSatisfiable`.
- `manyOneReducible_formula_of_isPEInterpretableGroup`, `isDecidableDP_of_isPEInterpretableGroup`.

## References

* Laura Ciobanu, Albert Garreta, *Group equations with abelian predicates*, arXiv:2204.13946
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Encodable

/-! ### Group Equation Reduction and Decidability Transfer -/

private def compileGroupEqs {ι_H ι_G : Type*} [Primcodable ι_H]
    (Φ_mul Φ_eq : GroupEqFormula ι_G) (genFormula : ι_H → GroupEqFormula ι_G)
    (z nv₀ : ℕ) (eqs : List (GroupEqWord ι_H)) :
    ℕ × List (List ℕ × GroupEqFormula ι_G) :=
  eqs.foldr (fun w (st : ℕ × List (List ℕ × GroupEqFormula ι_G)) ↦
    let r := compileGroupWord Φ_mul genFormula z st.1 w
    (r.2.1, ([r.1, z], Φ_eq) :: (r.2.2 ++ st.2))) (nv₀, [])

private lemma compileGroupEqs_bound {ι_H ι_G : Type*} [Primcodable ι_H]
    (Φ_mul Φ_eq : GroupEqFormula ι_G) (genFormula : ι_H → GroupEqFormula ι_G)
    {z nv₀ B : ℕ} (hz : z < B) (hB : B ≤ nv₀) (eqs : List (GroupEqWord ι_H))
    (heqs : ∀ w ∈ eqs, ∀ p ∈ w.primToWord, ∀ k, p.1 = .inr k → k < B) :
    let res := compileGroupEqs Φ_mul Φ_eq genFormula z nv₀ eqs
    nv₀ ≤ res.1 ∧ ∀ q ∈ res.2, ∀ u ∈ q.1, u < res.1 := by
  induction eqs with
  | nil => exact ⟨le_rfl, fun _ h ↦ by cases h⟩
  | cons w ws ih =>
    obtain ⟨hnv, hcs⟩ := ih (fun w' hw' ↦ heqs w' (by simp [hw']))
    obtain ⟨hr1, hr2, hr3⟩ := compileGroupWord_bound Φ_mul genFormula hz (hB.trans hnv) w
      (heqs w (by simp))
    refine ⟨hnv.trans hr1, fun q hq u hu ↦ ?_⟩
    simp only [compileGroupEqs, List.foldr_cons, List.mem_cons, List.mem_append] at hq
    rcases hq with rfl | hq' | hq'
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact hr2
      · exact hz.trans_le (hB.trans (hnv.trans hr1))
    · exact hr3 q hq' u hu
    · exact (hcs q hq' u hu).trans_le hr1

private lemma compileGroupEqs_forward {H G ι_H ι_G : Type*} [Group H] [Group G]
    [Primcodable ι_H] [Primcodable ι_G] {P_H : Group.Generators H ι_H}
    {P_G : Group.Generators G ι_G} {R_G : List (RelSpec G)} {n : ℕ} {D : Set (Fin n → G)}
    {φ : D → H} {Φ_mul Φ_eq : GroupEqFormula ι_G} {genW : ι_H → Fin n → FreeGroup ι_G}
    {genD : ι_H → Fin n → G} (hgenW : ∀ a j, P_G.lift (genW a j) = genD a j)
    (hgenD : ∀ a, ∃ ha : genD a ∈ D, φ ⟨genD a, ha⟩ = P_H.val a)
    (hΦ_mul : ∀ a : Fin (3 * n) → G, a ∈ interpTuplePred D φ (fun v ↦ v 0 * v 1 = v 2) ↔
      ∃ σ : ℕ → G, (∀ p : Fin (3 * n), σ p.val = a p) ∧ Φ_mul.Satisfies P_G R_G σ)
    (hΦ_eq : ∀ a : Fin (2 * n) → G, a ∈ interpTuplePred D φ (fun v ↦ v 0 = v 1) ↔
      ∃ σ : ℕ → G, (∀ p : Fin (2 * n), σ p.val = a p) ∧ Φ_eq.Satisfies P_G R_G σ)
    {z nv₀ : ℕ} {eqs : List (GroupEqWord ι_H)} {σ_G : ℕ → G} {σ_H : ℕ → H}
    (hz : ∃ h : (fun j ↦ σ_G (blockVar n z j)) ∈ D, φ ⟨_, h⟩ = 1)
    (hσ_H : ∀ w ∈ eqs, ∀ p ∈ w.primToWord, ∀ k, p.1 = .inr k →
      ∃ hk : (fun j ↦ σ_G (blockVar n k j)) ∈ D, φ ⟨_, hk⟩ = σ_H k)
    (hsat : ConjSat P_G R_G n σ_G
      (compileGroupEqs Φ_mul Φ_eq (fun a ↦ substSecondFormula n (genW a) Φ_eq) z nv₀ eqs).2) :
    ∀ w ∈ eqs, GroupEqWord.eval P_H σ_H w = 1 := by
  induction eqs with
  | nil => intro _ hw; cases hw
  | cons w ws ih =>
    simp only [compileGroupEqs, List.foldr_cons] at hsat
    have hws_sat : ConjSat P_G R_G n σ_G
        (compileGroupEqs Φ_mul Φ_eq (fun a ↦ substSecondFormula n (genW a) Φ_eq) z nv₀ ws).2 :=
      fun q hq ↦ hsat q (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr hq)))
    intro w' hw'
    rcases List.mem_cons.mp hw' with rfl | hws
    · have hw_sat : ConjSat P_G R_G n σ_G
          (compileGroupWord Φ_mul (fun a ↦ substSecondFormula n (genW a) Φ_eq) z
            (compileGroupEqs Φ_mul Φ_eq (fun a ↦ substSecondFormula n (genW a) Φ_eq)
              z nv₀ ws).1 w').2.2 :=
        fun q hq ↦ hsat q (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl hq)))
      have heq_sat : ConjSat P_G R_G n σ_G
          [([(compileGroupWord Φ_mul (fun a ↦ substSecondFormula n (genW a) Φ_eq) z
            (compileGroupEqs Φ_mul Φ_eq (fun a ↦ substSecondFormula n (genW a) Φ_eq)
              z nv₀ ws).1 w').1, z], Φ_eq)] :=
        fun q hq ↦ hsat q (by rw [List.mem_singleton.mp hq]; exact List.mem_cons_self)
      obtain ⟨_, hw_eval⟩ := compileGroupWord_forward hgenW hgenD hΦ_mul hΦ_eq hz
        (hσ_H w' (by simp)) hw_sat
      obtain ⟨hD2, hEq⟩ := (conjSat_singleton_interp hΦ_eq (by rfl : [_, z].length = 2) σ_G).mp
        heq_sat
      rw [← hw_eval, ← hz.2]
      exact (hEq : φ ⟨_, hD2 0⟩ = φ ⟨_, hD2 1⟩)
    · exact ih (fun u hu ↦ hσ_H u (by simp [hu])) hws_sat w' hws

private lemma compileGroupEqs_backward {H G ι_H ι_G : Type*} [Group H] [Group G]
    [Primcodable ι_H] [Primcodable ι_G] {P_H : Group.Generators H ι_H}
    {P_G : Group.Generators G ι_G} {R_G : List (RelSpec G)} {n : ℕ} {D : Set (Fin n → G)}
    {φ : D → H} (hsurj : Function.Surjective φ) {Φ_mul Φ_eq : GroupEqFormula ι_G}
    {genW : ι_H → Fin n → FreeGroup ι_G} {genD : ι_H → Fin n → G}
    (hgenW : ∀ a j, P_G.lift (genW a j) = genD a j)
    (hgenD : ∀ a, ∃ ha : genD a ∈ D, φ ⟨genD a, ha⟩ = P_H.val a)
    (hΦ_mul : ∀ a : Fin (3 * n) → G, a ∈ interpTuplePred D φ (fun v ↦ v 0 * v 1 = v 2) ↔
      ∃ σ : ℕ → G, (∀ p : Fin (3 * n), σ p.val = a p) ∧ Φ_mul.Satisfies P_G R_G σ)
    (hΦ_eq : ∀ a : Fin (2 * n) → G, a ∈ interpTuplePred D φ (fun v ↦ v 0 = v 1) ↔
      ∃ σ : ℕ → G, (∀ p : Fin (2 * n), σ p.val = a p) ∧ Φ_eq.Satisfies P_G R_G σ)
    {z nv₀ B : ℕ} (hzB : z < B) (hBnv : B ≤ nv₀) (eqs : List (GroupEqWord ι_H))
    (σ_G : ℕ → G) (σ_H : ℕ → H)
    (hz : ∃ h : (fun j ↦ σ_G (blockVar n z j)) ∈ D, φ ⟨_, h⟩ = 1)
    (hσ_H : ∀ w ∈ eqs, ∀ p ∈ w.primToWord, ∀ k, p.1 = .inr k →
      k < B ∧ ∃ hk : (fun j ↦ σ_G (blockVar n k j)) ∈ D, φ ⟨_, hk⟩ = σ_H k)
    (heqs : ∀ w ∈ eqs, GroupEqWord.eval P_H σ_H w = 1) :
    let res := compileGroupEqs Φ_mul Φ_eq (fun a ↦ substSecondFormula n (genW a) Φ_eq) z nv₀ eqs
    ∃ σ_G' : ℕ → G, (∀ v < nv₀ * n, σ_G' v = σ_G v) ∧ ConjSat P_G R_G n σ_G' res.2 := by
  let gf := fun a ↦ substSecondFormula n (genW a) Φ_eq
  induction eqs with
  | nil => exact ⟨σ_G, (fun _ _ ↦ rfl), (fun _ h ↦ by cases h)⟩
  | cons w ws ih =>
    obtain ⟨σ₁, hσ₁_lt, hws_sat⟩ :=
      ih (fun u hu ↦ hσ_H u (by simp [hu])) (fun u hu ↦ heqs u (by simp [hu]))
    obtain ⟨hnv, hws_b⟩ := compileGroupEqs_bound Φ_mul Φ_eq gf hzB hBnv ws
      (fun u hu p hp k hk ↦ (hσ_H u (by simp [hu]) p hp k hk).1)
    have hz₁ : ∃ h : (fun j ↦ σ₁ (blockVar n z j)) ∈ D, φ ⟨_, h⟩ = 1 := by
      have hblk := block_congr_lt hσ₁_lt (hzB.trans_le hBnv)
      exact ⟨by simpa [hblk] using hz.1, (congrArg φ (Subtype.ext hblk)).trans hz.2⟩
    have hw_H : ∀ p ∈ w.primToWord, ∀ k, p.1 = .inr k →
        k < B ∧ ∃ hk : (fun j ↦ σ₁ (blockVar n k j)) ∈ D, φ ⟨_, hk⟩ = σ_H k := by
      intro p hp k hk
      obtain ⟨hkB, hkD, hφk⟩ := hσ_H w (by simp) p hp k hk
      have hblk := block_congr_lt hσ₁_lt (hkB.trans_le hBnv)
      exact ⟨hkB, by simpa [hblk] using hkD, (congrArg φ (Subtype.ext hblk)).trans hφk⟩
    obtain ⟨σ₂, hσ₂_lt, hw_sat, hw_D, hw_eq⟩ := compileGroupWord_backward hsurj hgenW hgenD
      hΦ_mul hΦ_eq hzB (hBnv.trans hnv) w σ₁ σ_H hz₁ hw_H
    have hz₂ : ∃ h : (fun j ↦ σ₂ (blockVar n z j)) ∈ D, φ ⟨_, h⟩ = 1 := by
      have hblk := block_congr_lt hσ₂_lt (hzB.trans_le (hBnv.trans hnv))
      exact ⟨by simpa [hblk] using hz₁.1, (congrArg φ (Subtype.ext hblk)).trans hz₁.2⟩
    have heq_sat : ConjSat P_G R_G n σ₂
        [([(compileGroupWord Φ_mul gf z (compileGroupEqs Φ_mul Φ_eq gf z nv₀ ws).1 w).1, z],
          Φ_eq)] := by
      refine (conjSat_singleton_interp hΦ_eq (by rfl : [_, z].length = 2) σ₂).mpr
        ⟨fun i ↦ by fin_cases i <;> [exact hw_D; exact hz₂.1], ?_⟩
      dsimp only [Fin.isValue, Fin.val_zero, Fin.val_one, List.getElem_cons_zero,
        List.getElem_cons_succ, gf]
      rw [hw_eq, hz₂.2]; exact heqs w (by simp)
    dsimp only [compileGroupEqs] at heq_sat
    refine ⟨σ₂, fun v hv ↦ (hσ₂_lt v (lt_of_lt_of_le hv (Nat.mul_le_mul_right n hnv))).trans
      (hσ₁_lt v hv), fun q hq ↦ ?_⟩
    simp only [compileGroupEqs, List.foldr_cons, List.mem_cons, List.mem_append] at hq
    rcases hq with rfl | hq' | hq'
    · exact heq_sat _ (by simp [gf])
    · exact hw_sat _ hq'
    · exact conjSat_congr_lt P_G R_G (fun v hv ↦ (hσ₂_lt v hv).symm) hws_b hws_sat _ hq'

private def compileGroupAtoms {ι_H ι_G : Type*} [Primcodable ι_H]
    (Φ_mul : GroupEqFormula ι_G) (genFormula : ι_H → GroupEqFormula ι_G)
    (relSpecs : List (ℕ × GroupEqFormula ι_G)) (z nv₀ : ℕ)
    (atoms : List (GroupRelAtom ι_H)) :
    Bool × ℕ × List (List ℕ × GroupEqFormula ι_G) :=
  atoms.foldr (fun a (st : Bool × ℕ × List (List ℕ × GroupEqFormula ι_G)) ↦
    if !st.1 then st
    else match relSpecs[a.rel]? with
      | none => (false, st.2)
      | some (ar, Φ_r) =>
        if a.args.length = ar then
          let r := compileGroupWordList Φ_mul genFormula z st.2.1 a.args
          (true, r.2.1, (r.1, Φ_r) :: (r.2.2 ++ st.2.2))
        else (false, st.2)) (true, nv₀, [])

private lemma compileGroupAtoms_cons {ι_H ι_G : Type*} [Primcodable ι_H]
    (Φ_mul : GroupEqFormula ι_G) (genFormula : ι_H → GroupEqFormula ι_G)
    (relSpecs : List (ℕ × GroupEqFormula ι_G)) (z nv₀ : ℕ)
    (hd : GroupRelAtom ι_H) (tl : List (GroupRelAtom ι_H)) :
    compileGroupAtoms Φ_mul genFormula relSpecs z nv₀ (hd :: tl) =
      let st := compileGroupAtoms Φ_mul genFormula relSpecs z nv₀ tl
      if !st.1 then st
      else match relSpecs[hd.rel]? with
        | none => (false, st.2)
        | some (ar, Φ_r) =>
          if hd.args.length = ar then
            let r := compileGroupWordList Φ_mul genFormula z st.2.1 hd.args
            (true, r.2.1, (r.1, Φ_r) :: (r.2.2 ++ st.2.2))
          else (false, st.2) := rfl

private lemma compileGroupAtoms_ok_iff {H ι_H ι_G : Type*} [Primcodable ι_H]
    (R_H : List (RelSpec H)) (Φ_rels : List (GroupEqFormula ι_G))
    (hlen_rels : Φ_rels.length = R_H.length) (Φ_mul : GroupEqFormula ι_G)
    (genFormula : ι_H → GroupEqFormula ι_G) (z nv₀ : ℕ) (atoms : List (GroupRelAtom ι_H)) :
    (compileGroupAtoms Φ_mul genFormula (List.zipWith (fun r Φ_r ↦ (r.1, Φ_r)) R_H Φ_rels)
      z nv₀ atoms).1 = true ↔
      ∀ a ∈ atoms, ∃ h1 : a.rel < R_H.length, a.args.length = R_H[a.rel].1 := by
  let relSpecs := List.zipWith (fun r Φ_r ↦ (r.1, Φ_r)) R_H Φ_rels
  have hrelSpecs (idx : ℕ) : relSpecs[idx]? =
      if h : idx < R_H.length then some (R_H[idx].1, Φ_rels[idx]'(hlen_rels ▸ h)) else none := by
    by_cases h : idx < R_H.length <;> simp [relSpecs, h, hlen_rels]
  change (compileGroupAtoms Φ_mul genFormula relSpecs z nv₀ atoms).1 = true ↔ _
  induction atoms with
  | nil => simp [compileGroupAtoms]
  | cons hd tl ih =>
    rw [compileGroupAtoms_cons]
    simp only [List.mem_cons, forall_eq_or_imp]
    cases htl : (compileGroupAtoms Φ_mul genFormula relSpecs z nv₀ tl).1 with
    | false =>
      have hfalse : ¬ ∀ a ∈ tl, ∃ h1 : a.rel < R_H.length, a.args.length = R_H[a.rel].1 := by
        intro h; rw [ih.mpr h] at htl; cases htl
      simp [htl, hfalse]
    | true =>
      have htrue := ih.mp htl
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [iff_true_intro htrue, and_true]
      by_cases h1 : hd.rel < R_H.length
      · have hget : relSpecs[hd.rel]? =
            some (R_H[hd.rel].1, Φ_rels[hd.rel]'(hlen_rels ▸ h1)) := by
          simp [hrelSpecs, h1]
        rw [hget]
        by_cases h2 : hd.args.length = R_H[hd.rel].1 <;> simp [h1, h2]
      · have hget : relSpecs[hd.rel]? = none := by simp [hrelSpecs, h1]
        rw [hget]
        simp [h1]

private lemma compileGroupAtoms_bound {H ι_H ι_G : Type*} [Primcodable ι_H]
    (R_H : List (RelSpec H)) (Φ_rels : List (GroupEqFormula ι_G))
    (hlen_rels : Φ_rels.length = R_H.length) (Φ_mul : GroupEqFormula ι_G)
    (genFormula : ι_H → GroupEqFormula ι_G) {z nv₀ B : ℕ} (hz : z < B) (hB : B ≤ nv₀)
    (atoms : List (GroupRelAtom ι_H))
    (hatoms : ∀ a ∈ atoms, ∀ w ∈ a.args, ∀ p ∈ w.primToWord, ∀ k, p.1 = .inr k → k < B) :
    let res := compileGroupAtoms Φ_mul genFormula
      (List.zipWith (fun r Φ_r ↦ (r.1, Φ_r)) R_H Φ_rels) z nv₀ atoms
    res.1 = true → nv₀ ≤ res.2.1 ∧ ∀ q ∈ res.2.2, ∀ u ∈ q.1, u < res.2.1 := by
  let relSpecs := List.zipWith (fun r Φ_r ↦ (r.1, Φ_r)) R_H Φ_rels
  have hrelSpecs (idx : ℕ) : relSpecs[idx]? =
      if h : idx < R_H.length then some (R_H[idx].1, Φ_rels[idx]'(hlen_rels ▸ h)) else none := by
    by_cases h : idx < R_H.length <;> simp [relSpecs, h, hlen_rels]
  dsimp only
  change (compileGroupAtoms Φ_mul genFormula relSpecs z nv₀ atoms).1 = true →
    nv₀ ≤ (compileGroupAtoms Φ_mul genFormula relSpecs z nv₀ atoms).2.1 ∧
    ∀ q ∈ (compileGroupAtoms Φ_mul genFormula relSpecs z nv₀ atoms).2.2,
      ∀ u ∈ q.1, u < (compileGroupAtoms Φ_mul genFormula relSpecs z nv₀ atoms).2.1
  induction atoms with
  | nil => intro _; exact ⟨le_rfl, fun _ h ↦ by cases h⟩
  | cons hd tl ih =>
    intro hok
    have hall := (compileGroupAtoms_ok_iff R_H Φ_rels hlen_rels Φ_mul genFormula z nv₀
      (hd :: tl)).mp hok
    obtain ⟨h1, h2⟩ := hall hd (by simp)
    have htl_ok : (compileGroupAtoms Φ_mul genFormula relSpecs z nv₀ tl).1 = true :=
      (compileGroupAtoms_ok_iff R_H Φ_rels hlen_rels Φ_mul genFormula z nv₀ tl).mpr
        (fun a ha ↦ hall a (by simp [ha]))
    obtain ⟨hnv, hcs⟩ := ih (fun a ha ↦ hatoms a (by simp [ha])) htl_ok
    obtain ⟨_, hr_nv, hus, hcs_hd⟩ := compileGroupWordList_bound Φ_mul genFormula hz (hB.trans hnv)
      hd.args (hatoms hd (by simp))
    have hstep : compileGroupAtoms Φ_mul genFormula relSpecs z nv₀ (hd :: tl) =
        let st := compileGroupAtoms Φ_mul genFormula relSpecs z nv₀ tl
        let r := compileGroupWordList Φ_mul genFormula z st.2.1 hd.args
        (true, r.2.1, (r.1, Φ_rels[hd.rel]'(hlen_rels ▸ h1)) :: (r.2.2 ++ st.2.2)) := by
      rw [compileGroupAtoms_cons]
      simp [htl_ok, hrelSpecs, h1, h2]
    rw [hstep]
    refine ⟨hnv.trans hr_nv, fun q hq u hu ↦ ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact hus u hu
    · rcases List.mem_append.mp hq' with hq'' | hq''
      · exact hcs_hd q hq'' u hu
      · exact (hcs q hq'' u hu).trans_le hr_nv

private lemma compileGroupAtoms_forward {H G ι_H ι_G : Type*} [Group H] [Group G]
    [Primcodable ι_H] [Primcodable ι_G] (P_H : Group.Generators H ι_H) (R_H : List (RelSpec H))
    (P_G : Group.Generators G ι_G) (R_G : List (RelSpec G))
    {n : ℕ} {D : Set (Fin n → G)} {φ : D → H} {Φ_mul Φ_eq : GroupEqFormula ι_G}
    {Φ_rels : List (GroupEqFormula ι_G)} {genW : ι_H → Fin n → FreeGroup ι_G}
    {genD : ι_H → Fin n → G} (hgenW : ∀ a j, P_G.lift (genW a j) = genD a j)
    (hgenD : ∀ a, ∃ ha : genD a ∈ D, φ ⟨genD a, ha⟩ = P_H.val a)
    (hΦ_mul : ∀ a : Fin (3 * n) → G, a ∈ interpTuplePred D φ (fun v ↦ v 0 * v 1 = v 2) ↔
      ∃ σ : ℕ → G, (∀ p : Fin (3 * n), σ p.val = a p) ∧ Φ_mul.Satisfies P_G R_G σ)
    (hΦ_eq : ∀ a : Fin (2 * n) → G, a ∈ interpTuplePred D φ (fun v ↦ v 0 = v 1) ↔
      ∃ σ : ℕ → G, (∀ p : Fin (2 * n), σ p.val = a p) ∧ Φ_eq.Satisfies P_G R_G σ)
    (hlen_rels : Φ_rels.length = R_H.length)
    (hΦ_rels : ∀ (idx : ℕ) (hi : idx < R_H.length),
      ∀ a : Fin (R_H[idx].1 * n) → G, a ∈ interpTuplePred D φ R_H[idx].2 ↔
        ∃ σ : ℕ → G, (∀ p : Fin (R_H[idx].1 * n), σ p.val = a p) ∧
          (Φ_rels[idx]'(hlen_rels ▸ hi)).Satisfies P_G R_G σ)
    {z nv₀ : ℕ} {atoms : List (GroupRelAtom ι_H)} {σ_G : ℕ → G} {σ_H : ℕ → H}
    (hz : ∃ h : (fun j ↦ σ_G (blockVar n z j)) ∈ D, φ ⟨_, h⟩ = 1)
    (hσ_H : ∀ a ∈ atoms, ∀ w ∈ a.args, ∀ p ∈ w.primToWord, ∀ k, p.1 = .inr k →
      ∃ hk : (fun j ↦ σ_G (blockVar n k j)) ∈ D, φ ⟨_, hk⟩ = σ_H k)
    (hok : (compileGroupAtoms Φ_mul (fun b ↦ substSecondFormula n (genW b) Φ_eq)
      (List.zipWith (fun r Φ_r ↦ (r.1, Φ_r)) R_H Φ_rels) z nv₀ atoms).1 = true)
    (hsat : ConjSat P_G R_G n σ_G (compileGroupAtoms Φ_mul
      (fun b ↦ substSecondFormula n (genW b) Φ_eq)
      (List.zipWith (fun r Φ_r ↦ (r.1, Φ_r)) R_H Φ_rels) z nv₀ atoms).2.2) :
    ∀ a ∈ atoms, a.Satisfies P_H R_H σ_H := by
  let gf := fun b ↦ substSecondFormula n (genW b) Φ_eq
  let relSpecs := List.zipWith (fun r Φ_r ↦ (r.1, Φ_r)) R_H Φ_rels
  have hrelSpecs (idx : ℕ) : relSpecs[idx]? =
      if h : idx < R_H.length then some (R_H[idx].1, Φ_rels[idx]'(hlen_rels ▸ h)) else none := by
    by_cases h : idx < R_H.length <;> simp [relSpecs, h, hlen_rels]
  induction atoms with
  | nil => intro _ ha; cases ha
  | cons hd tl ih =>
    have hall := (compileGroupAtoms_ok_iff R_H Φ_rels hlen_rels Φ_mul gf z nv₀ (hd :: tl)).mp hok
    obtain ⟨h1, h2⟩ := hall hd (by simp)
    have htl_ok : (compileGroupAtoms Φ_mul gf relSpecs z nv₀ tl).1 = true :=
      (compileGroupAtoms_ok_iff R_H Φ_rels hlen_rels Φ_mul gf z nv₀ tl).mpr
        (fun a ha ↦ hall a (by simp [ha]))
    have hstep : compileGroupAtoms Φ_mul gf relSpecs z nv₀ (hd :: tl) =
        let st := compileGroupAtoms Φ_mul gf relSpecs z nv₀ tl
        let r := compileGroupWordList Φ_mul gf z st.2.1 hd.args
        (true, r.2.1, (r.1, Φ_rels[hd.rel]'(hlen_rels ▸ h1)) :: (r.2.2 ++ st.2.2)) := by
      rw [compileGroupAtoms_cons]
      simp [htl_ok, hrelSpecs, h1, h2]
    change ConjSat P_G R_G n σ_G (compileGroupAtoms Φ_mul gf relSpecs z nv₀ (hd :: tl)).2.2 at hsat
    rw [hstep] at hsat
    intro a ha
    rcases List.mem_cons.mp ha with rfl | htl
    · let r := compileGroupWordList Φ_mul gf z
        (compileGroupAtoms Φ_mul gf relSpecs z nv₀ tl).2.1 a.args
      have hargs_sat : ConjSat P_G R_G n σ_G r.2.2 :=
        fun q hq ↦ hsat q (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl hq)))
      have hrel_sat : ConjSat P_G R_G n σ_G [(r.1, Φ_rels[a.rel]'(hlen_rels ▸ h1))] :=
        fun q hq ↦ hsat q (by rw [List.mem_singleton.mp hq]; exact List.mem_cons_self)
      have hargs_for := compileGroupWordList_forward hgenW hgenD hΦ_mul hΦ_eq hz
        (hσ_H a (by simp)) hargs_sat
      obtain ⟨hDr, hSr⟩ := (conjSat_singleton_interp (hΦ_rels a.rel h1)
        (hargs_for.length_eq.trans h2) σ_G).mp hrel_sat
      rw [GroupRelAtom.satisfies_def, List.getElem?_eq_getElem h1]
      refine ⟨h2, ?_⟩
      refine Eq.mp (congrArg R_H[a.rel].2 (funext fun i ↦ ?_)) hSr
      have hidx := (List.forall₂_iff_get.mp hargs_for).2 i.val
        (by rw [hargs_for.length_eq, h2]; exact i.isLt) (by rw [h2]; exact i.isLt)
      exact hidx.2
    · exact ih (fun b hb ↦ hσ_H b (by simp [hb])) htl_ok
        (fun q hq ↦ hsat q (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr hq)))) a htl

private lemma compileGroupAtoms_backward {H G ι_H ι_G : Type*} [Group H] [Group G]
    [Primcodable ι_H] [Primcodable ι_G] (P_H : Group.Generators H ι_H) (R_H : List (RelSpec H))
    (P_G : Group.Generators G ι_G) (R_G : List (RelSpec G))
    {n : ℕ} {D : Set (Fin n → G)} {φ : D → H} (hsurj : Function.Surjective φ)
    {Φ_mul Φ_eq : GroupEqFormula ι_G} {Φ_rels : List (GroupEqFormula ι_G)}
    {genW : ι_H → Fin n → FreeGroup ι_G} {genD : ι_H → Fin n → G}
    (hgenW : ∀ a j, P_G.lift (genW a j) = genD a j)
    (hgenD : ∀ a, ∃ ha : genD a ∈ D, φ ⟨genD a, ha⟩ = P_H.val a)
    (hΦ_mul : ∀ a : Fin (3 * n) → G, a ∈ interpTuplePred D φ (fun v ↦ v 0 * v 1 = v 2) ↔
      ∃ σ : ℕ → G, (∀ p : Fin (3 * n), σ p.val = a p) ∧ Φ_mul.Satisfies P_G R_G σ)
    (hΦ_eq : ∀ a : Fin (2 * n) → G, a ∈ interpTuplePred D φ (fun v ↦ v 0 = v 1) ↔
      ∃ σ : ℕ → G, (∀ p : Fin (2 * n), σ p.val = a p) ∧ Φ_eq.Satisfies P_G R_G σ)
    (hlen_rels : Φ_rels.length = R_H.length)
    (hΦ_rels : ∀ (idx : ℕ) (hi : idx < R_H.length),
      ∀ a : Fin (R_H[idx].1 * n) → G, a ∈ interpTuplePred D φ R_H[idx].2 ↔
        ∃ σ : ℕ → G, (∀ p : Fin (R_H[idx].1 * n), σ p.val = a p) ∧
          (Φ_rels[idx]'(hlen_rels ▸ hi)).Satisfies P_G R_G σ)
    {z nv₀ B : ℕ} (hzB : z < B) (hBnv : B ≤ nv₀) (atoms : List (GroupRelAtom ι_H))
    (σ_G : ℕ → G) (σ_H : ℕ → H)
    (hz : ∃ h : (fun j ↦ σ_G (blockVar n z j)) ∈ D, φ ⟨_, h⟩ = 1)
    (hσ_H : ∀ a ∈ atoms, ∀ w ∈ a.args, ∀ p ∈ w.primToWord, ∀ k, p.1 = .inr k →
      k < B ∧ ∃ hk : (fun j ↦ σ_G (blockVar n k j)) ∈ D, φ ⟨_, hk⟩ = σ_H k)
    (hatoms : ∀ a ∈ atoms, a.Satisfies P_H R_H σ_H) :
    let res := compileGroupAtoms Φ_mul (fun b ↦ substSecondFormula n (genW b) Φ_eq)
      (List.zipWith (fun r Φ_r ↦ (r.1, Φ_r)) R_H Φ_rels) z nv₀ atoms
    res.1 = true ∧
      ∃ σ_G' : ℕ → G, (∀ v < nv₀ * n, σ_G' v = σ_G v) ∧ ConjSat P_G R_G n σ_G' res.2.2 := by
  let gf := fun b ↦ substSecondFormula n (genW b) Φ_eq
  let relSpecs := List.zipWith (fun r Φ_r ↦ (r.1, Φ_r)) R_H Φ_rels
  have hrelSpecs (idx : ℕ) : relSpecs[idx]? =
      if h : idx < R_H.length then some (R_H[idx].1, Φ_rels[idx]'(hlen_rels ▸ h)) else none := by
    by_cases h : idx < R_H.length <;> simp [relSpecs, h, hlen_rels]
  have hok_all : ∀ a ∈ atoms, ∃ h1 : a.rel < R_H.length, a.args.length = R_H[a.rel].1 := by
    intro a ha
    have hsat := hatoms a ha
    rw [GroupRelAtom.satisfies_def] at hsat
    cases hget : R_H[a.rel]? with
    | none => simp [hget] at hsat
    | some sp =>
      have hlt : a.rel < R_H.length := (List.getElem?_eq_some_iff.mp hget).1
      rw [List.getElem?_eq_getElem hlt] at hget
      rw [List.getElem?_eq_getElem hlt] at hsat
      exact ⟨hlt, hsat.1⟩
  have hok : (compileGroupAtoms Φ_mul gf relSpecs z nv₀ atoms).1 = true :=
    (compileGroupAtoms_ok_iff R_H Φ_rels hlen_rels Φ_mul gf z nv₀ atoms).mpr hok_all
  refine ⟨hok, ?_⟩
  induction atoms with
  | nil => exact ⟨σ_G, (fun _ _ ↦ rfl), (fun _ h ↦ by cases h)⟩
  | cons hd tl ih =>
    obtain ⟨h1, h2⟩ := hok_all hd (by simp)
    have htl_ok : (compileGroupAtoms Φ_mul gf relSpecs z nv₀ tl).1 = true :=
      (compileGroupAtoms_ok_iff R_H Φ_rels hlen_rels Φ_mul gf z nv₀ tl).mpr
        (fun a ha ↦ hok_all a (by simp [ha]))
    obtain ⟨σ₁, hσ₁_lt, htl_sat⟩ := ih (fun a ha ↦ hσ_H a (by simp [ha]))
      (fun a ha ↦ hatoms a (by simp [ha])) (fun a ha ↦ hok_all a (by simp [ha])) htl_ok
    obtain ⟨hnv, htl_b⟩ := compileGroupAtoms_bound R_H Φ_rels hlen_rels Φ_mul gf hzB hBnv tl
      (fun a ha w hw p hp k hk ↦ (hσ_H a (by simp [ha]) w hw p hp k hk).1) htl_ok
    let st := compileGroupAtoms Φ_mul gf relSpecs z nv₀ tl
    have hz₁ : ∃ h : (fun j ↦ σ₁ (blockVar n z j)) ∈ D, φ ⟨_, h⟩ = 1 := by
      have hblk := block_congr_lt hσ₁_lt (hzB.trans_le hBnv)
      exact ⟨by simpa [hblk] using hz.1, (congrArg φ (Subtype.ext hblk)).trans hz.2⟩
    have hhd_H : ∀ w ∈ hd.args, ∀ p ∈ w.primToWord, ∀ k, p.1 = .inr k →
        k < B ∧ ∃ hk : (fun j ↦ σ₁ (blockVar n k j)) ∈ D, φ ⟨_, hk⟩ = σ_H k := by
      intro w hw p hp k hk
      obtain ⟨hkB, hkD, hφk⟩ := hσ_H hd (by simp) w hw p hp k hk
      have hblk := block_congr_lt hσ₁_lt (hkB.trans_le hBnv)
      exact ⟨hkB, by simpa [hblk] using hkD, (congrArg φ (Subtype.ext hblk)).trans hφk⟩
    obtain ⟨σ₂, hσ₂_lt, hargs_sat, hargs_for⟩ := compileGroupWordList_backward hsurj hgenW hgenD
      hΦ_mul hΦ_eq hzB (hBnv.trans hnv) hd.args σ₁ σ_H hz₁ hhd_H
    let r := compileGroupWordList Φ_mul gf z st.2.1 hd.args
    have ha_orig := hatoms hd (by simp)
    rw [GroupRelAtom.satisfies_def, List.getElem?_eq_getElem h1] at ha_orig
    obtain ⟨_, ha_rel⟩ := ha_orig
    have hfor_idx : ∀ i : Fin R_H[hd.rel].1,
        ∃ hu : (fun j ↦ σ₂ (blockVar n
            (r.1[i.val]'(i.isLt.trans_eq (hargs_for.length_eq.trans h2).symm)) j)) ∈ D,
          φ ⟨_, hu⟩ = GroupEqWord.eval P_H σ_H (hd.args[i.val]'(i.isLt.trans_eq h2.symm)) := by
      have hrlen : r.1.length = hd.args.length := hargs_for.length_eq
      exact fun i ↦ (List.forall₂_iff_get.mp hargs_for).2 i.val
        (by rw [hrlen, h2]; exact i.isLt) (by rw [h2]; exact i.isLt)
    have hrel_q : ConjSat P_G R_G n σ₂ [(r.1, Φ_rels[hd.rel]'(hlen_rels ▸ h1))] := by
      refine (conjSat_singleton_interp (hΦ_rels hd.rel h1)
        (hargs_for.length_eq.trans h2) σ₂).mpr ⟨fun i ↦ (hfor_idx i).1, ?_⟩
      exact Eq.mp (congrArg R_H[hd.rel].2 (funext fun i ↦ (hfor_idx i).2.symm)) ha_rel
    have hstep : compileGroupAtoms Φ_mul gf relSpecs z nv₀ (hd :: tl) =
        (true, r.2.1, (r.1, Φ_rels[hd.rel]'(hlen_rels ▸ h1)) :: (r.2.2 ++ st.2.2)) := by
      rw [compileGroupAtoms_cons]
      simp [htl_ok, hrelSpecs, h1, h2, st, r]
    refine ⟨σ₂, fun v hv ↦ (hσ₂_lt v (lt_of_lt_of_le hv (Nat.mul_le_mul_right n hnv))).trans
      (hσ₁_lt v hv), ?_⟩
    change ConjSat P_G R_G n σ₂ (compileGroupAtoms Φ_mul gf relSpecs z nv₀ (hd :: tl)).2.2
    rw [hstep]
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact hrel_q _ (by simp [r])
    · rcases List.mem_append.mp hq' with hq'' | hq''
      · exact hargs_sat _ hq''
      · exact conjSat_congr_lt P_G R_G (fun v hv ↦ (hσ₂_lt v hv).symm) htl_b htl_sat _ hq''

private def compileGroupClause {ι_H ι_G : Type*} [Primcodable ι_H] [Primcodable ι_G]
    (n : ℕ) (Φ_D Φ_mul Φ_eq : GroupEqFormula ι_G) (genFormula : ι_H → GroupEqFormula ι_G)
    (relSpecs : List (ℕ × GroupEqFormula ι_G)) (m : ℕ) (c : GroupEqClause ι_H) :
    GroupEqFormula ι_G :=
  let B := max m c.varBound
  let initConj : List (List ℕ × GroupEqFormula ι_G) :=
    ([B, B, B], Φ_mul) :: ((List.range B).map fun u ↦ ([u], Φ_D))
  let eqRes := compileGroupEqs Φ_mul Φ_eq genFormula B (B + 1) c.eqs
  let atomRes := compileGroupAtoms Φ_mul genFormula relSpecs B eqRes.1 c.atoms
  if atomRes.1 then compileConjuncts n (atomRes.2.1 * n) (atomRes.2.2 ++ eqRes.2 ++ initConj)
  else []

private lemma compileGroupClause_spec {H G ι_H ι_G : Type*} [Group H] [Group G] [Primcodable ι_H]
    [Primcodable ι_G] (P_H : Group.Generators H ι_H) (R_H : List (RelSpec H))
    (P_G : Group.Generators G ι_G) (R_G : List (RelSpec G))
    {n : ℕ} {D : Set (Fin n → G)} {φ : D → H} (hsurj : Function.Surjective φ)
    {Φ_D Φ_mul Φ_eq : GroupEqFormula ι_G} {Φ_rels : List (GroupEqFormula ι_G)}
    {genW : ι_H → Fin n → FreeGroup ι_G} {genD : ι_H → Fin n → G}
    (hgenW : ∀ a j, P_G.lift (genW a j) = genD a j)
    (hgenD : ∀ a, ∃ ha : genD a ∈ D, φ ⟨genD a, ha⟩ = P_H.val a)
    (hΦ_D : ∀ a : Fin n → G, a ∈ D ↔
      ∃ σ : ℕ → G, (∀ i : Fin n, σ i.val = a i) ∧ Φ_D.Satisfies P_G R_G σ)
    (hΦ_mul : ∀ a : Fin (3 * n) → G, a ∈ interpTuplePred D φ (fun v ↦ v 0 * v 1 = v 2) ↔
      ∃ σ : ℕ → G, (∀ p : Fin (3 * n), σ p.val = a p) ∧ Φ_mul.Satisfies P_G R_G σ)
    (hΦ_eq : ∀ a : Fin (2 * n) → G, a ∈ interpTuplePred D φ (fun v ↦ v 0 = v 1) ↔
      ∃ σ : ℕ → G, (∀ p : Fin (2 * n), σ p.val = a p) ∧ Φ_eq.Satisfies P_G R_G σ)
    (hlen_rels : Φ_rels.length = R_H.length)
    (hΦ_rels : ∀ (idx : ℕ) (hi : idx < R_H.length),
      ∀ a : Fin (R_H[idx].1 * n) → G, a ∈ interpTuplePred D φ R_H[idx].2 ↔
        ∃ σ : ℕ → G, (∀ p : Fin (R_H[idx].1 * n), σ p.val = a p) ∧
          (Φ_rels[idx]'(hlen_rels ▸ hi)).Satisfies P_G R_G σ)
    (m : ℕ) (c : GroupEqClause ι_H) (a : Fin (m * n) → G) :
    (∃ hD_m : ∀ i : Fin m, (fun j : Fin n ↦ a (finProdFinEquiv (i, j))) ∈ D,
      ∃ σ_H : ℕ → H,
        (∀ i : Fin m, σ_H i.val = φ ⟨fun j : Fin n ↦ a (finProdFinEquiv (i, j)), hD_m i⟩) ∧
        c.Satisfies P_H R_H σ_H) ↔
    ∃ σ_G : ℕ → G, (∀ p : Fin (m * n), σ_G p.val = a p) ∧
      (compileGroupClause n Φ_D Φ_mul Φ_eq (fun b ↦ substSecondFormula n (genW b) Φ_eq)
        (List.zipWith (fun r Φ_r ↦ (r.1, Φ_r)) R_H Φ_rels) m c).Satisfies P_G R_G σ_G := by
  let gf := fun b ↦ substSecondFormula n (genW b) Φ_eq
  let relSpecs := List.zipWith (fun r Φ_r ↦ (r.1, Φ_r)) R_H Φ_rels
  let B := max m c.varBound
  let initConj : List (List ℕ × GroupEqFormula ι_G) :=
    ([B, B, B], Φ_mul) :: ((List.range B).map fun u ↦ ([u], Φ_D))
  let eqRes := compileGroupEqs Φ_mul Φ_eq gf B (B + 1) c.eqs
  let atomRes := compileGroupAtoms Φ_mul gf relSpecs B eqRes.1 c.atoms
  have hinit_b : ∀ q ∈ initConj, ∀ u ∈ q.1, u < B + 1 := fun q hq u hu ↦ by
    rcases List.mem_cons.mp hq with rfl | hq'
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl <;> omega
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hq'
      rw [List.mem_singleton.mp hu]; rw [List.mem_range] at hv; omega
  have heq_b : B + 1 ≤ eqRes.1 ∧ ∀ q ∈ eqRes.2, ∀ u ∈ q.1, u < eqRes.1 :=
    compileGroupEqs_bound Φ_mul Φ_eq gf (Nat.lt_succ_self B) le_rfl c.eqs
      (fun w hw p hp k hk ↦ (varBound_lt_of_eqs hw hp hk).trans_le
        ((le_max_right _ _).trans (Nat.le_succ _)))
  constructor
  · rintro ⟨hD_m, σ_H, hσ_m, hsat_eq, hsat_atom⟩
    obtain ⟨⟨d₀, hd₀⟩, hφ₀⟩ := hsurj 1
    choose d_ex hφ_ex using fun u : ℕ ↦ hsurj (σ_H u)
    let σ₀ : ℕ → G := fun v ↦
      if hv : v < m * n then a ⟨v, hv⟩
      else if hn : 0 < n then
        if v < B * n then (d_ex (v / n)).val ⟨v % n, Nat.mod_lt _ hn⟩
        else d₀ ⟨v % n, Nat.mod_lt _ hn⟩
      else 1
    have hblk_m (i : Fin m) : (fun j : Fin n ↦ σ₀ (blockVar n i.val j)) =
        fun j : Fin n ↦ a (finProdFinEquiv (i, j)) := by
      ext j; simp only [σ₀, blockVar_lt j i.isLt, ↓reduceDIte]; exact congrArg a (Fin.ext rfl)
    have hblk_B (u : ℕ) (hu : u < B) : ∃ h : (fun j : Fin n ↦ σ₀ (blockVar n u j)) ∈ D,
        φ ⟨_, h⟩ = σ_H u := by
      by_cases hum : u < m
      · refine ⟨by simpa [hblk_m ⟨u, hum⟩] using hD_m ⟨u, hum⟩, ?_⟩
        exact (congrArg φ (Subtype.ext (hblk_m ⟨u, hum⟩))).trans (hσ_m ⟨u, hum⟩).symm
      · have heq : (fun j : Fin n ↦ σ₀ (blockVar n u j)) = (d_ex u).val := by
          ext j; have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 ↦ by have := j.isLt; omega)
          have hge : ¬ (blockVar n u j < m * n) := by simp only [blockVar_def]; nlinarith [j.isLt]
          simp only [σ₀, hge, ↓reduceDIte, hn, blockVar_lt j hu, ↓reduceIte]
          have hmod : (⟨blockVar n u j % n, Nat.mod_lt _ hn⟩ : Fin n) = j :=
            Fin.ext (blockVar_mod j)
          rw [hmod]
          exact congrArg (fun k ↦ (d_ex k).val j) (blockVar_div j)
        exact ⟨by simp [heq], (congrArg φ (Subtype.ext heq)).trans (hφ_ex u)⟩
    have hz₀ : ∃ h : (fun j : Fin n ↦ σ₀ (blockVar n B j)) ∈ D, φ ⟨_, h⟩ = 1 := by
      have heq : (fun j : Fin n ↦ σ₀ (blockVar n B j)) = d₀ := by
        ext j; have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 ↦ by have := j.isLt; omega)
        have hmB : m ≤ B := le_max_left _ _
        have hge1 : ¬ (blockVar n B j < m * n) := by simp only [blockVar_def]; nlinarith [j.isLt]
        have hge2 : ¬ (blockVar n B j < B * n) := by simp only [blockVar_def]; nlinarith [j.isLt]
        simp only [σ₀, hge1, ↓reduceDIte, hn, hge2, ↓reduceIte]; congr 1; ext; exact blockVar_mod j
      exact ⟨by simpa [heq] using hd₀, (congrArg φ (Subtype.ext heq)).trans hφ₀⟩
    have hinit_sat : ConjSat P_G R_G n σ₀ initConj := by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · refine (conjSat_singleton_interp hΦ_mul (by rfl : [B, B, B].length = 3) σ₀).mpr
          ⟨fun i ↦ by fin_cases i <;> exact hz₀.1, by simp [hz₀.2]⟩ _ List.mem_cons_self
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hq'
        exact (conjSat_singleton_dom hΦ_D u σ₀).mpr
          (hblk_B u (List.mem_range.mp hu)).1 _ List.mem_cons_self
    obtain ⟨σ₁, hσ₁_lt, hσ₁_eq⟩ := compileGroupEqs_backward hsurj hgenW hgenD hΦ_mul hΦ_eq
      (Nat.lt_succ_self B) le_rfl c.eqs σ₀ σ_H hz₀
      (fun w hw p hp k hk ↦ by
        have hkB : k < B := lt_of_lt_of_le (varBound_lt_of_eqs hw hp hk) (le_max_right _ _)
        exact ⟨hkB.trans (Nat.lt_succ_self B), hblk_B k hkB⟩) hsat_eq
    have hz₁ : ∃ h : (fun j ↦ σ₁ (blockVar n B j)) ∈ D, φ ⟨_, h⟩ = 1 := by
      have hblk := block_congr_lt hσ₁_lt (Nat.lt_succ_self B)
      exact ⟨by simpa [hblk] using hz₀.1, (congrArg φ (Subtype.ext hblk)).trans hz₀.2⟩
    have hB₁ : ∀ u < B, ∃ h : (fun j ↦ σ₁ (blockVar n u j)) ∈ D, φ ⟨_, h⟩ = σ_H u := by
      intro u hu; obtain ⟨huD, hφu⟩ := hblk_B u hu
      have hblk := block_congr_lt hσ₁_lt (by omega : u < B + 1)
      exact ⟨by simpa [hblk] using huD, (congrArg φ (Subtype.ext hblk)).trans hφu⟩
    obtain ⟨hatom_ok, σ₂, hσ₂_lt, hσ₂_atom⟩ := compileGroupAtoms_backward P_H R_H P_G R_G hsurj
      hgenW hgenD hΦ_mul hΦ_eq hlen_rels hΦ_rels (Nat.lt_succ_self B) heq_b.1 c.atoms σ₁ σ_H hz₁
      (fun a ha w hw p hp k hk ↦ by
        have hkB : k < B := lt_of_lt_of_le (varBound_lt_of_atoms ha hw hp hk) (le_max_right _ _)
        exact ⟨hkB.trans (Nat.lt_succ_self B), hB₁ k hkB⟩) hsat_atom
    have hatom_b := compileGroupAtoms_bound R_H Φ_rels hlen_rels Φ_mul gf
      (Nat.lt_succ_self B) heq_b.1 c.atoms
      (fun a ha w hw p hp k hk ↦ (varBound_lt_of_atoms ha hw hp hk).trans_le
        ((le_max_right _ _).trans (Nat.le_succ _))) hatom_ok
    have hσ₂_all : ConjSat P_G R_G n σ₂ (atomRes.2.2 ++ eqRes.2 ++ initConj) := by
      intro q hq
      rcases List.mem_append.mp hq with hq12 | hq3
      · rcases List.mem_append.mp hq12 with hq1 | hq2
        · exact hσ₂_atom q hq1
        · exact conjSat_congr_lt P_G R_G (fun v hv ↦ (hσ₂_lt v hv).symm) heq_b.2 hσ₁_eq q hq2
      · have hσ₁_init := conjSat_congr_lt P_G R_G (fun v hv ↦ (hσ₁_lt v hv).symm) hinit_b hinit_sat
        exact conjSat_congr_lt P_G R_G (fun v hv ↦ (hσ₂_lt v hv).symm)
          (fun q' hq' u hu ↦ (hinit_b q' hq' u hu).trans_le heq_b.1) hσ₁_init q hq3
    have hfinal_b : ∀ q ∈ (atomRes.2.2 ++ eqRes.2 ++ initConj),
        ∀ u ∈ q.1, (u + 1) * n ≤ atomRes.2.1 * n := by
      intro q hq u hu
      apply Nat.mul_le_mul_right n
      rcases List.mem_append.mp hq with hq12 | hq3
      · rcases List.mem_append.mp hq12 with hq1 | hq2
        · exact hatom_b.2 q hq1 u hu
        · exact (heq_b.2 q hq2 u hu).trans_le hatom_b.1
      · exact (hinit_b q hq3 u hu).trans_le (heq_b.1.trans hatom_b.1)
    obtain ⟨σ_G, hσ_G_lt, hσ_G_sat⟩ := satisfies_compileConjuncts_backward P_G R_G hfinal_b hσ₂_all
    refine ⟨σ_G, fun p ↦ ?_, ?_⟩
    · have hpmn : p.val < m * n := p.isLt
      have hm_le_e : m ≤ eqRes.1 := (le_max_left m c.varBound).trans (Nat.le_of_succ_le heq_b.1)
      have hm_le_a : m ≤ atomRes.2.1 := hm_le_e.trans hatom_b.1
      have hlt_a : p.val < atomRes.2.1 * n := lt_of_lt_of_le hpmn (Nat.mul_le_mul_right n hm_le_a)
      have hlt_e : p.val < eqRes.1 * n := lt_of_lt_of_le hpmn (Nat.mul_le_mul_right n hm_le_e)
      have hlt_B : p.val < (B + 1) * n :=
        lt_of_lt_of_le hpmn (Nat.mul_le_mul_right n (Nat.le_succ_of_le (le_max_left _ _)))
      rw [hσ_G_lt p.val hlt_a, hσ₂_lt p.val hlt_e, hσ₁_lt p.val hlt_B]
      simp [σ₀, hpmn]
    · dsimp only [compileGroupClause, B, eqRes, atomRes, initConj, gf, relSpecs]
          at hσ_G_sat hatom_ok ⊢
      simpa [hatom_ok] using hσ_G_sat
  · rintro ⟨σ_G, hσ_G, hsat⟩
    dsimp only [compileGroupClause] at hsat
    have hatom_ok : atomRes.1 = true := by
      cases hok : atomRes.1 with
      | false => simp [hok, atomRes, eqRes, gf, relSpecs, B] at hsat
      | true => rfl
    dsimp only [atomRes, eqRes, gf, relSpecs, B] at hatom_ok
    simp only [hatom_ok, ↓reduceIte] at hsat
    have hconj := satisfies_compileConjuncts_forward P_G R_G hsat
    have hinit_sat : ConjSat P_G R_G n σ_G initConj :=
      fun q hq ↦ hconj q (List.mem_append.mpr (Or.inr hq))
    have heq_sat : ConjSat P_G R_G n σ_G eqRes.2 :=
      fun q hq ↦ hconj q (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hq))))
    have hatom_sat : ConjSat P_G R_G n σ_G atomRes.2.2 :=
      fun q hq ↦ hconj q (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hq))))
    have hz_sat : ConjSat P_G R_G n σ_G [([B, B, B], Φ_mul)] := fun q hq ↦
      hinit_sat q (by simp [initConj, List.mem_singleton.mp hq])
    obtain ⟨hzD3, hz_mul⟩ := (conjSat_singleton_interp hΦ_mul (by rfl : [B, B, B].length = 3)
      σ_G).mp hz_sat
    have hz : ∃ h : (fun j ↦ σ_G (blockVar n B j)) ∈ D, φ ⟨_, h⟩ = 1 := by
      have h1 : φ ⟨_, hzD3 0⟩ * φ ⟨_, hzD3 0⟩ = φ ⟨_, hzD3 0⟩ * 1 := by simpa using hz_mul
      exact ⟨hzD3 0, mul_left_cancel h1⟩
    have hBD : ∀ u < B, (fun j : Fin n ↦ σ_G (blockVar n u j)) ∈ D := fun u hu ↦
      (conjSat_singleton_dom hΦ_D u σ_G).mp fun q hq ↦
        hinit_sat q (by simp [initConj, List.mem_singleton.mp hq, hu])
    have hD_m : ∀ i : Fin m, (fun j : Fin n ↦ a (finProdFinEquiv (i, j))) ∈ D := fun i ↦ by
      have heq_a : (fun j : Fin n ↦ a (finProdFinEquiv (i, j))) =
          fun j : Fin n ↦ σ_G (blockVar n i.val j) := by
        ext j; exact (hσ_G (finProdFinEquiv (i, j))).symm
      rw [heq_a]; exact hBD i.val (lt_of_lt_of_le i.isLt (le_max_left _ _))
    let σ_H : ℕ → H := fun u ↦
      if hu : u < B then φ ⟨fun j ↦ σ_G (blockVar n u j), hBD u hu⟩ else 1
    have hσ_H_m : ∀ i : Fin m,
        σ_H i.val = φ ⟨fun j : Fin n ↦ a (finProdFinEquiv (i, j)), hD_m i⟩ := fun i ↦ by
      have hiB : i.val < B := lt_of_lt_of_le i.isLt (le_max_left _ _)
      simp only [σ_H, hiB, ↓reduceDIte]; congr 1; ext j; exact hσ_G (finProdFinEquiv (i, j))
    have hσ_H_B : ∀ u < B, ∃ hu : (fun j ↦ σ_G (blockVar n u j)) ∈ D, φ ⟨_, hu⟩ = σ_H u :=
      fun u hu ↦ ⟨hBD u hu, by simp [σ_H, hu]⟩
    refine ⟨hD_m, σ_H, hσ_H_m, ?_, ?_⟩
    · exact compileGroupEqs_forward hgenW hgenD hΦ_mul hΦ_eq hz
        (fun w hw p hp k hk ↦ hσ_H_B k (lt_of_lt_of_le (varBound_lt_of_eqs hw hp hk)
          (le_max_right _ _))) heq_sat
    · exact compileGroupAtoms_forward P_H R_H P_G R_G hgenW hgenD hΦ_mul hΦ_eq hlen_rels hΦ_rels
        hz (fun a' ha' w hw p hp k hk ↦ hσ_H_B k (lt_of_lt_of_le (varBound_lt_of_atoms ha' hw hp hk)
          (le_max_right _ _))) hatom_ok hatom_sat

/-- **Syntactic Equation Reduction**: given a PE-interpretation
`(D, φ)` of `(H, R_H)` in `(G, P_G, R_G)` and any positive-existential group formula `Φ` over
`(P_H, R_H)` with `m` free variables, there exists a positive-existential group formula `Ψ` over
`(P_G, R_G)` whose `G^{m * n}`-solutions are precisely tuples in `D^m` whose `φ`-images extend to
solutions of `Φ`. -/
theorem equation_reduction_group {H G ι_H ι_G : Type*} [Group H] [Group G] [Primcodable ι_H]
    [Primcodable ι_G] (P_H : Group.Generators H ι_H) (R_H : List (RelSpec H))
    (P_G : Group.Generators G ι_G) (R_G : List (RelSpec G))
    (n : ℕ) (D : Set (Fin n → G)) (φ : D → H) (hsurj : Function.Surjective φ)
    (hD : Set.IsPEDefinableIn P_G R_G n D)
    (hmul : Set.IsPEDefinableIn P_G R_G (3 * n) (interpTuplePred D φ fun v ↦ v 0 * v 1 = v 2))
    (heq : Set.IsPEDefinableIn P_G R_G (2 * n) (interpTuplePred D φ fun v ↦ v 0 = v 1))
    (hrels : ∀ r ∈ R_H, Set.IsPEDefinableIn P_G R_G (r.1 * n) (interpTuplePred D φ r.2))
    (m : ℕ) (Φ : GroupEqFormula ι_H) :
    ∃ Ψ : GroupEqFormula ι_G, ∀ a : Fin (m * n) → G,
      (∃ hD_m : ∀ i : Fin m, (fun j : Fin n ↦ a (finProdFinEquiv (i, j))) ∈ D,
        ∃ σ_H : ℕ → H,
          (∀ i : Fin m, σ_H i.val = φ ⟨fun j : Fin n ↦ a (finProdFinEquiv (i, j)), hD_m i⟩) ∧
          Φ.Satisfies P_H R_H σ_H) ↔
      ∃ σ_G : ℕ → G, (∀ p : Fin (m * n), σ_G p.val = a p) ∧ Ψ.Satisfies P_G R_G σ_G := by
  classical
  obtain ⟨Φ_D, hΦ_D⟩ := hD
  obtain ⟨Φ_mul, hΦ_mul⟩ := hmul
  obtain ⟨Φ_eq, hΦ_eq⟩ := heq
  choose genD hgenD using fun b : ι_H ↦ hsurj (P_H.val b)
  choose genW hgenW using fun (b : ι_H) (j : Fin n) ↦ P_G.lift_surjective ((genD b).val j)
  have hrel_ex : ∀ idx : Fin R_H.length, ∃ Φ_r : GroupEqFormula ι_G,
      ∀ a : Fin (R_H[idx.val].1 * n) → G, a ∈ interpTuplePred D φ R_H[idx.val].2 ↔
        ∃ σ : ℕ → G, (∀ p : Fin (R_H[idx.val].1 * n), σ p.val = a p) ∧ Φ_r.Satisfies P_G R_G σ :=
    fun idx ↦ hrels R_H[idx.val] (List.getElem_mem idx.isLt)
  choose Φ_rel_fn hΦ_rel_fn using hrel_ex
  let Φ_rels : List (GroupEqFormula ι_G) := (List.finRange R_H.length).map Φ_rel_fn
  have hlen_rels : Φ_rels.length = R_H.length := by simp [Φ_rels]
  let gf := fun b ↦ substSecondFormula n (genW b) Φ_eq
  let relSpecs := List.zipWith (fun r Φ_r ↦ (r.1, Φ_r)) R_H Φ_rels
  refine ⟨Φ.flatMap (compileGroupClause n Φ_D Φ_mul Φ_eq gf relSpecs m), fun a ↦ ?_⟩
  have hclause (c : GroupEqClause ι_H) :=
    compileGroupClause_spec P_H R_H P_G R_G hsurj hgenW
      (fun b ↦ ⟨(genD b).property, hgenD b⟩) hΦ_D hΦ_mul hΦ_eq hlen_rels
      (fun idx hi ↦ by simpa [Φ_rels] using hΦ_rel_fn ⟨idx, hi⟩) m c a
  simp only [GroupEqFormula.satisfies_def, List.mem_flatMap]
  constructor
  · rintro ⟨hD_m, σ_H, hσ_m, c, hc, hsat⟩
    obtain ⟨σ_G, hσ_G, c', hc', hcsat⟩ := (hclause c).mp ⟨hD_m, σ_H, hσ_m, hsat⟩
    exact ⟨σ_G, hσ_G, c', ⟨c, hc, hc'⟩, hcsat⟩
  · rintro ⟨σ_G, hσ_G, c', ⟨c, hc, hc'⟩, hcsat⟩
    obtain ⟨hD_m, σ_H, hσ_m, hsat⟩ := (hclause c).mpr ⟨σ_G, hσ_G, c', hc', hcsat⟩
    exact ⟨hD_m, σ_H, hσ_m, c, hc, hsat⟩

/-- Satisfiability preservation (`m = 0`) for syntactic equation reduction in groups. -/
theorem equation_reduction_group_isSatisfiable {H G ι_H ι_G : Type*} [Group H] [Group G]
    [Primcodable ι_H] [Primcodable ι_G]
    (P_H : Group.Generators H ι_H) (R_H : List (RelSpec H))
    (P_G : Group.Generators G ι_G) (R_G : List (RelSpec G))
    (h : IsPEInterpretableGroup R_H P_G R_G) (Φ : GroupEqFormula ι_H) :
    ∃ Ψ : GroupEqFormula ι_G, Φ.IsSatisfiable P_H R_H ↔ Ψ.IsSatisfiable P_G R_G := by
  obtain ⟨n, D, φ, hsurj, hD, hmul, heq, hrels⟩ := h
  obtain ⟨Ψ, hΨ⟩ := equation_reduction_group P_H R_H P_G R_G n D φ hsurj hD hmul heq hrels 0 Φ
  refine ⟨Ψ, ?_⟩
  have h0 := hΨ (fun p ↦ Fin.elim0 (p.cast (Nat.zero_mul n)))
  simp only [GroupEqFormula.isSatisfiable_def]
  constructor
  · rintro ⟨σ_H, hsat⟩
    obtain ⟨σ_G, _, hGs⟩ := h0.mp ⟨(fun i ↦ Fin.elim0 i), σ_H, (fun i ↦ Fin.elim0 i), hsat⟩
    exact ⟨σ_G, hGs⟩
  · rintro ⟨σ_G, hGs⟩
    obtain ⟨_, σ_H, _, hsat⟩ :=
      h0.mpr ⟨σ_G, (fun p ↦ Fin.elim0 (p.cast (Nat.zero_mul n))), hGs⟩
    exact ⟨σ_H, hsat⟩

private lemma primrec_compileGroupEqs {ι_H ι_G : Type*} [Finite ι_H] [Primcodable ι_H]
    [Primcodable ι_G] (Φ_mul Φ_eq : GroupEqFormula ι_G)
    (genFormula : ι_H → GroupEqFormula ι_G) (m : ℕ) :
    Primrec fun c : GroupEqClause ι_H ↦
      compileGroupEqs Φ_mul Φ_eq genFormula (max m c.varBound) (max m c.varBound + 1) c.eqs := by
  have hword := primrec_compileGroupWord Φ_mul genFormula
  have hB : Primrec fun c : GroupEqClause ι_H ↦ max m c.varBound :=
    primrec₂_max.comp (Primrec.const m) primrec_groupEqClause_varBound
  let nilN : List ℕ := []
  let nilCs : List (List ℕ × GroupEqFormula ι_G) := []
  have heqStep : Primrec₂ fun (c : GroupEqClause ι_H)
      (wst : GroupEqWord ι_H × (ℕ × List (List ℕ × GroupEqFormula ι_G))) ↦
      let r := compileGroupWord Φ_mul genFormula (max m c.varBound) wst.2.1 wst.1
      (r.2.1, ([r.1, max m c.varBound], Φ_eq) :: (r.2.2 ++ wst.2.2)) :=
    Primrec₂.mk <|
      let r := Primrec.comp hword
        ((Primrec.pair (hB.comp Primrec.fst) (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).pair
          (Primrec.fst.comp Primrec.snd))
      (Primrec.fst.comp (Primrec.snd.comp r)).pair
        (Primrec.list_cons.comp
          ((Primrec.list_cons.comp (Primrec.fst.comp r)
            (Primrec.list_cons.comp (hB.comp Primrec.fst) (Primrec.const nilN))).pair
            (Primrec.const Φ_eq))
          (Primrec.list_append.comp (Primrec.snd.comp (Primrec.snd.comp r))
            (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  exact Primrec.list_foldr GroupEqClause.primrec_eqs
    (Primrec.pair (Primrec.succ.comp hB) (Primrec.const nilCs)) heqStep

private lemma primrec_compileGroupAtoms {ι_H ι_G : Type*} [Finite ι_H] [Primcodable ι_H]
    [Primcodable ι_G] (Φ_mul : GroupEqFormula ι_G) (genFormula : ι_H → GroupEqFormula ι_G)
    (relSpecs : List (ℕ × GroupEqFormula ι_G)) (m : ℕ)
    {nv₀ : GroupEqClause ι_H → ℕ} (hnv₀ : Primrec nv₀) :
    Primrec fun c : GroupEqClause ι_H ↦
      compileGroupAtoms Φ_mul genFormula relSpecs (max m c.varBound) (nv₀ c) c.atoms := by
  have hwlist := primrec_compileGroupWordList Φ_mul genFormula
  have hB : Primrec fun c : GroupEqClause ι_H ↦ max m c.varBound :=
    primrec₂_max.comp (Primrec.const m) primrec_groupEqClause_varBound
  let nilCs : List (List ℕ × GroupEqFormula ι_G) := []
  have hatomStep : Primrec₂ fun (z : ℕ)
      (ast : GroupRelAtom ι_H × (Bool × ℕ × List (List ℕ × GroupEqFormula ι_G))) ↦
      if !ast.2.1 then ast.2
      else match relSpecs[ast.1.rel]? with
        | none => (false, ast.2.2)
        | some (ar, Φ_r) =>
          if ast.1.args.length = ar then
            let r := compileGroupWordList Φ_mul genFormula z ast.2.2.1 ast.1.args
            (true, r.2.1, (r.1, Φ_r) :: (r.2.2 ++ ast.2.2.2))
          else (false, ast.2.2) := by
    have hrelGet : Primrec fun x : ℕ × (GroupRelAtom ι_H ×
        (Bool × ℕ × List (List ℕ × GroupEqFormula ι_G))) ↦ relSpecs[x.2.1.rel]? :=
      (Primrec.list_getElem?₁ relSpecs).comp
        (GroupRelAtom.primrec_rel.comp (Primrec.fst.comp Primrec.snd))
    have hbranch : Primrec₂ fun (x : ℕ × (GroupRelAtom ι_H ×
        (Bool × ℕ × List (List ℕ × GroupEqFormula ι_G)))) (sp : ℕ × GroupEqFormula ι_G) ↦
        if x.2.1.args.length = sp.1 then
          let r := compileGroupWordList Φ_mul genFormula x.1 x.2.2.2.1 x.2.1.args
          (true, r.2.1, (r.1, sp.2) :: (r.2.2 ++ x.2.2.2.2))
        else (false, x.2.2.2) :=
      Primrec₂.mk <| Primrec.ite
        (Primrec.eq.comp (Primrec.list_length.comp
          (GroupRelAtom.primrec_args.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))
          (Primrec.fst.comp Primrec.snd))
        (let r := Primrec.comp hwlist
          ((Primrec.pair (Primrec.fst.comp Primrec.fst)
            (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
              (Primrec.snd.comp Primrec.fst))))).pair
            (GroupRelAtom.primrec_args.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))
        (Primrec.const true).pair ((Primrec.fst.comp (Primrec.snd.comp r)).pair
          (Primrec.list_cons.comp ((Primrec.fst.comp r).pair (Primrec.snd.comp Primrec.snd))
            (Primrec.list_append.comp (Primrec.snd.comp (Primrec.snd.comp r))
              (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
                (Primrec.snd.comp Primrec.fst))))))))
        (Primrec.pair (Primrec.const false)
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
    have hcond : Primrec fun x : ℕ × (GroupRelAtom ι_H ×
        (Bool × ℕ × List (List ℕ × GroupEqFormula ι_G))) ↦
        bif x.2.2.1 then Option.casesOn relSpecs[x.2.1.rel]? (false, x.2.2.2)
          (fun sp ↦ if x.2.1.args.length = sp.1 then
            let r := compileGroupWordList Φ_mul genFormula x.1 x.2.2.2.1 x.2.1.args
            (true, r.2.1, (r.1, sp.2) :: (r.2.2 ++ x.2.2.2.2))
          else (false, x.2.2.2))
        else x.2.2 :=
      Primrec.cond (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.option_casesOn hrelGet
          (Primrec.pair (Primrec.const false)
            (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))) hbranch)
        (Primrec.snd.comp Primrec.snd)
    refine Primrec₂.mk <| hcond.of_eq fun x ↦ ?_
    rcases x with ⟨z, ⟨a, ⟨b, nv, acc⟩⟩⟩
    cases b
    · rfl
    · cases relSpecs[a.rel]? <;> simp
  have hfoldStep : Primrec₂ fun (c : GroupEqClause ι_H)
      (ast : GroupRelAtom ι_H × (Bool × ℕ × List (List ℕ × GroupEqFormula ι_G))) ↦
      if !ast.2.1 then ast.2
      else match relSpecs[ast.1.rel]? with
        | none => (false, ast.2.2)
        | some (ar, Φ_r) =>
          if ast.1.args.length = ar then
            let r := compileGroupWordList Φ_mul genFormula (max m c.varBound) ast.2.2.1 ast.1.args
            (true, r.2.1, (r.1, Φ_r) :: (r.2.2 ++ ast.2.2.2))
          else (false, ast.2.2) :=
    Primrec₂.mk <| Primrec.comp hatomStep ((hB.comp Primrec.fst).pair Primrec.snd)
  exact Primrec.list_foldr GroupEqClause.primrec_atoms
    (Primrec.pair (Primrec.const true) (Primrec.pair hnv₀ (Primrec.const nilCs))) hfoldStep

private lemma primrec_compileGroupClause {ι_H ι_G : Type*} [Finite ι_H] [Primcodable ι_H]
    [Primcodable ι_G] (n : ℕ) (Φ_D Φ_mul Φ_eq : GroupEqFormula ι_G)
    (genFormula : ι_H → GroupEqFormula ι_G) (relSpecs : List (ℕ × GroupEqFormula ι_G))
    (m : ℕ) :
    Primrec (compileGroupClause n Φ_D Φ_mul Φ_eq genFormula relSpecs m) := by
  have hB : Primrec fun c : GroupEqClause ι_H ↦ max m c.varBound :=
    primrec₂_max.comp (Primrec.const m) primrec_groupEqClause_varBound
  let nilN : List ℕ := []
  have hinit : Primrec fun c : GroupEqClause ι_H ↦
      (([max m c.varBound, max m c.varBound, max m c.varBound], Φ_mul) ::
        ((List.range (max m c.varBound)).map fun u ↦ ([u], Φ_D))) :=
    Primrec.list_cons.comp
      ((Primrec.list_cons.comp hB (Primrec.list_cons.comp hB
        (Primrec.list_cons.comp hB (Primrec.const nilN)))).pair (Primrec.const Φ_mul))
      (Primrec.list_map (Primrec.list_range.comp hB)
        (Primrec₂.mk <|
          (Primrec.list_cons.comp Primrec.snd (Primrec.const nilN)).pair (Primrec.const Φ_D)))
  have heqRes := primrec_compileGroupEqs Φ_mul Φ_eq genFormula m
  have hatomRes := primrec_compileGroupAtoms Φ_mul genFormula relSpecs m (Primrec.fst.comp heqRes)
  refine (Primrec.cond (Primrec.fst.comp hatomRes)
    (Primrec.comp (primrec₂_compileConjuncts n)
      ((Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.snd.comp hatomRes)) (Primrec.const n)).pair
        (Primrec.list_append.comp (Primrec.list_append.comp
          (Primrec.snd.comp (Primrec.snd.comp hatomRes)) (Primrec.snd.comp heqRes)) hinit)))
    (Primrec.const ([] : GroupEqFormula ι_G))).of_eq fun c ↦ ?_
  dsimp only [compileGroupClause]
  cases (compileGroupAtoms Φ_mul genFormula relSpecs (max m c.varBound)
    (compileGroupEqs Φ_mul Φ_eq genFormula (max m c.varBound) (max m c.varBound + 1)
      c.eqs).1 c.atoms).1 <;> simp

/-- Primitive-recursive many-one reducibility of formula satisfiability for PE-interpretable groups
with finitely many generators. -/
theorem manyOneReducible_formula_of_isPEInterpretableGroup {H G ι_H ι_G : Type*} [Group H] [Group G]
    [Finite ι_H] [Primcodable ι_H] [Primcodable ι_G]
    (P_H : Group.Generators H ι_H) (R_H : List (RelSpec H))
    (P_G : Group.Generators G ι_G) (R_G : List (RelSpec G))
    (h : IsPEInterpretableGroup R_H P_G R_G) :
    ManyOneReducible (fun Φ : GroupEqFormula ι_H ↦ Φ.IsSatisfiable P_H R_H)
      (fun Ψ : GroupEqFormula ι_G ↦ Ψ.IsSatisfiable P_G R_G) := by
  classical
  obtain ⟨n, D, φ, hsurj, hD, hmul, heq, hrels⟩ := h
  obtain ⟨Φ_D, hΦ_D⟩ := hD; obtain ⟨Φ_mul, hΦ_mul⟩ := hmul; obtain ⟨Φ_eq, hΦ_eq⟩ := heq
  choose genD hgenD using fun b : ι_H ↦ hsurj (P_H.val b)
  choose genW hgenW using fun (b : ι_H) (j : Fin n) ↦ P_G.lift_surjective ((genD b).val j)
  have hrel_ex : ∀ idx : Fin R_H.length, ∃ Φ_r : GroupEqFormula ι_G,
      ∀ a : Fin (R_H[idx.val].1 * n) → G, a ∈ interpTuplePred D φ R_H[idx.val].2 ↔
        ∃ σ : ℕ → G, (∀ p : Fin (R_H[idx.val].1 * n), σ p.val = a p) ∧ Φ_r.Satisfies P_G R_G σ :=
    fun idx ↦ hrels R_H[idx.val] (List.getElem_mem idx.isLt)
  choose Φ_rel_fn hΦ_rel_fn using hrel_ex
  let Φ_rels : List (GroupEqFormula ι_G) := (List.finRange R_H.length).map Φ_rel_fn
  have hlen_rels : Φ_rels.length = R_H.length := by simp [Φ_rels]
  let gf := fun b ↦ substSecondFormula n (genW b) Φ_eq
  let relSpecs := List.zipWith (fun r Φ_r ↦ (r.1, Φ_r)) R_H Φ_rels
  let compC := compileGroupClause n Φ_D Φ_mul Φ_eq gf relSpecs 0
  let compF : GroupEqFormula ι_H → GroupEqFormula ι_G := fun Φ ↦ Φ.flatMap compC
  have hcompF : Primrec compF := Primrec.list_flatMap Primrec.id
    ((primrec_compileGroupClause n Φ_D Φ_mul Φ_eq gf relSpecs 0).comp Primrec.snd).to₂
  refine ⟨compF, hcompF.to_comp, fun Φ ↦ ?_⟩
  have hclause (c : GroupEqClause ι_H) := compileGroupClause_spec P_H R_H P_G R_G hsurj hgenW
    (fun b ↦ ⟨(genD b).property, hgenD b⟩) hΦ_D hΦ_mul hΦ_eq hlen_rels
    (fun idx hi ↦ by simpa [Φ_rels] using hΦ_rel_fn ⟨idx, hi⟩) 0 c
    (fun p ↦ Fin.elim0 (p.cast (Nat.zero_mul n)))
  simp only [GroupEqFormula.isSatisfiable_def, GroupEqFormula.satisfies_def, compF,
    List.mem_flatMap]
  constructor
  · rintro ⟨σ_H, c, hc, hsat⟩
    obtain ⟨σ_G, _, c', hc', hcsat⟩ :=
      (hclause c).mp ⟨(fun i ↦ Fin.elim0 i), σ_H, (fun i ↦ Fin.elim0 i), hsat⟩
    exact ⟨σ_G, c', ⟨c, hc, hc'⟩, hcsat⟩
  · rintro ⟨σ_G, c', ⟨c, hc, hc'⟩, hcsat⟩
    obtain ⟨_, σ_H, _, hsat⟩ :=
      (hclause c).mpr ⟨σ_G, (fun p ↦ Fin.elim0 (p.cast (Nat.zero_mul n))), c', hc', hcsat⟩
    exact ⟨σ_H, c, hc, hsat⟩

/-- **Decidability Transfer for Groups**: if `(H, R_H)`
is PE-interpretable in `(G, R_G)` and `P_H` is finite, then decidability of `DP(G, R_G)` implies
decidability of `DP(H, R_H)`. -/
theorem isDecidableDP_of_isPEInterpretableGroup {H G ι_H ι_G : Type*} [Group H] [Group G]
    [Finite ι_H] [Primcodable ι_H] [Primcodable ι_G]
    (P_H : Group.Generators H ι_H) (R_H : List (RelSpec H))
    (P_G : Group.Generators G ι_G) (R_G : List (RelSpec G))
    (h : IsPEInterpretableGroup R_H P_G R_G) (hG : IsDecidableDP P_G R_G) :
    IsDecidableDP P_H R_H :=
  (isDecidableDP_iff_formula P_H R_H).mpr <| ComputablePred.computable_of_manyOneReducible
    (manyOneReducible_formula_of_isPEInterpretableGroup P_H R_H P_G R_G h)
    ((isDecidableDP_iff_formula P_G R_G).mp hG)
