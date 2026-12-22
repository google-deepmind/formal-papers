module

public import PaperLib.Computability.Complexity.ExactThreeCover.Gadget

/-!
# Equisatisfiability of the Garey–Johnson 3-SAT-to-X3C Reduction

Proves exact soundness and completeness of `Computability.threeSATToExactThreeCover` against
`Computability.threeSATLanguage`, showing that a 3-SAT instance `Φ` is satisfiable if and only
if `threeSATToExactThreeCover Φ` belongs to `Computability.canonicalExactThreeCoverLanguage`
(and hence `Computability.exactThreeCoverLanguage`).

## Main declarations

- `Computability.threeSATToExactThreeCover_mem_iff`
- `Computability.threeSATToExactThreeCover_mem_exact_iff`
-/

@[expose] public section

namespace Computability

private lemma ite_one_zero_lt_two (b : Bool) : (if b then 1 else 0) < 2 := by
  cases b <;> decide

/-! ### Equisatisfiability of the Garey–Johnson Reduction -/

private lemma hubIdx_mem_triple_iff (Φ : ThreeSATInstance) (hm : 0 < Φ.clauses.length)
    (hn : 0 < Φ.numVars) {t : ExactThreeCoverTriple} (ht : t ∈ threeSATReductionTriples Φ)
    {i k : ℕ} (hi : i < Φ.numVars) (hk : k < 3 * Φ.clauses.length)
    (hhub : hubIdx Φ.clauses.length i k < 18 * (Φ.numVars * Φ.clauses.length)) :
    (⟨hubIdx Φ.clauses.length i k, hhub⟩ :
        Fin (18 * (Φ.numVars * Φ.clauses.length))) ∈
        t.toFinset (18 * (Φ.numVars * Φ.clauses.length)) ↔
      t = varTrueTriple Φ.numVars Φ.clauses.length i k ∨
      t = varFalseTriple Φ.numVars Φ.clauses.length i k := by
  have hr := hubIdx_range hi hk
  rw [ExactThreeCoverTriple.mem_toFinset_iff]
  constructor
  · intro hmem
    rcases (mem_threeSATReductionTriples_iff Φ hm).mp ht with
      ⟨j, hj, r, _, rfl⟩ | ⟨i', hi', k', hk', rfl | rfl⟩ | ⟨u, _, s, hs, rfl⟩
    · have hcl0 := clIdx_lt hj (by omega : 0 < 2)
      have hcl1 := clIdx_lt hj (by omega : 1 < 2)
      have hlit := litIdx_range (n := Φ.numVars) (m := Φ.clauses.length)
        (clauseSlotVar_lt hj r) (by omega : 3 * j + r < 3 * Φ.clauses.length)
        (ite_one_zero_lt_two (clauseSlotPol Φ j r))
      rw [clauseTriple_def] at hmem; dsimp only at hmem; omega
    · have hl := linkIdx_range hi' hk'
      have hlt := litIdx_range hi' hk' (by omega : 0 < 2)
      rw [varTrueTriple_def] at hmem; dsimp only at hmem
      rcases hmem with heq | heq | heq
      · obtain ⟨rfl, rfl⟩ := hubIdx_inj hk hk' heq; exact Or.inl rfl
      · omega
      · omega
    · have hl := linkIdx_range hi' (Nat.mod_lt (k' + 1) (by omega : 0 < 3 * Φ.clauses.length))
      have hlt := litIdx_range hi' hk' (by omega : 1 < 2)
      rw [varFalseTriple_def] at hmem; dsimp only at hmem
      rcases hmem with heq | heq | heq
      · obtain ⟨rfl, rfl⟩ := hubIdx_inj hk hk' heq; exact Or.inr rfl
      · omega
      · omega
    · have hg0 := gbIdx_range (m := Φ.clauses.length) hn hs (by omega : 0 < 2)
      have hg1 := gbIdx_range (m := Φ.clauses.length) hn hs (by omega : 1 < 2)
      rw [garbageTriple_def] at hmem; dsimp only at hmem; omega
  · rintro (rfl | rfl) <;> exact Or.inl rfl

private lemma clIdx0_mem_triple_iff (Φ : ThreeSATInstance) (hm : 0 < Φ.clauses.length)
    (hn : 0 < Φ.numVars) {t : ExactThreeCoverTriple} (ht : t ∈ threeSATReductionTriples Φ)
    {j : ℕ} (hj : j < Φ.clauses.length)
    (hcl : clIdx j 0 < 18 * (Φ.numVars * Φ.clauses.length)) :
    (⟨clIdx j 0, hcl⟩ : Fin (18 * (Φ.numVars * Φ.clauses.length))) ∈
        t.toFinset (18 * (Φ.numVars * Φ.clauses.length)) ↔
      ∃ r < 3, t = clauseTriple Φ j r := by
  have hclj := clIdx_lt hj (by omega : 0 < 2)
  rw [ExactThreeCoverTriple.mem_toFinset_iff]
  constructor
  · intro hmem
    rcases (mem_threeSATReductionTriples_iff Φ hm).mp ht with
      ⟨j', hj', r, hr, rfl⟩ | ⟨i', hi', k', hk', rfl | rfl⟩ | ⟨u, _, s, hs, rfl⟩
    · have hlit := litIdx_range (n := Φ.numVars) (m := Φ.clauses.length)
        (clauseSlotVar_lt hj' r) (by omega : 3 * j' + r < 3 * Φ.clauses.length)
        (ite_one_zero_lt_two (clauseSlotPol Φ j' r))
      dsimp only at hmem
      simp only [clauseTriple_def, clIdx_def] at hmem
      rcases hmem with heq | heq | heq
      · obtain rfl : j = j' := by omega
        exact ⟨r, hr, rfl⟩
      · omega
      · omega
    · have hh := hubIdx_range hi' hk'
      have hl := linkIdx_range hi' hk'
      have hlt := litIdx_range hi' hk' (by omega : 0 < 2)
      rw [varTrueTriple_def] at hmem; dsimp only at hmem; omega
    · have hh := hubIdx_range hi' hk'
      have hl := linkIdx_range hi' (Nat.mod_lt (k' + 1) (by omega : 0 < 3 * Φ.clauses.length))
      have hlt := litIdx_range hi' hk' (by omega : 1 < 2)
      rw [varFalseTriple_def] at hmem; dsimp only at hmem; omega
    · have hg0 := gbIdx_range (m := Φ.clauses.length) hn hs (by omega : 0 < 2)
      have hg1 := gbIdx_range (m := Φ.clauses.length) hn hs (by omega : 1 < 2)
      rw [garbageTriple_def] at hmem; dsimp only at hmem; omega
  · rintro ⟨r, _, rfl⟩; exact Or.inl rfl

private lemma exists_consistent_assignment_of_isExactCover (Φ : ThreeSATInstance)
    (hm : 0 < Φ.clauses.length)
    {C : Finset (Finset (Fin (18 * (Φ.numVars * Φ.clauses.length))))}
    (hC : (⟨18 * (Φ.numVars * Φ.clauses.length), threeSATReductionTriples Φ⟩ :
      ExactThreeCoverInstance).IsExactCover C) :
    ∃ τ : Fin Φ.numVars → Bool, ∀ (i : Fin Φ.numVars) (k : ℕ), k < 3 * Φ.clauses.length →
      (if τ i then (varTrueTriple Φ.numVars Φ.clauses.length i.val k).toFinset
          (18 * (Φ.numVars * Φ.clauses.length))
       else (varFalseTriple Φ.numVars Φ.clauses.length i.val k).toFinset
          (18 * (Φ.numVars * Φ.clauses.length))) ∈ C := by
  have hn : 0 < Φ.numVars := numVars_pos_of_clauses_pos hm
  have htop := two_mul_add_twelve_le (m := Φ.clauses.length) hn
  have hchar := (ExactThreeCoverInstance.isExactCover_iff_pairwiseDisjoint_biUnion
    ⟨18 * (Φ.numVars * Φ.clauses.length), threeSATReductionTriples Φ⟩ C).mp hC
  have huniq := hC.2
  have hdisj : ∀ S₁ ∈ C, ∀ S₂ ∈ C, ∀ x : Fin (18 * (Φ.numVars * Φ.clauses.length)),
      x ∈ S₁ → x ∈ S₂ → S₁ = S₂ := by
    intro S₁ h₁ S₂ h₂ x hx₁ hx₂
    by_contra hne
    exact Finset.disjoint_left.mp (hchar.2.1 h₁ h₂ hne) hx₁ hx₂
  have hvar_choice : ∀ i < Φ.numVars, ∀ k < 3 * Φ.clauses.length,
      (varTrueTriple Φ.numVars Φ.clauses.length i k).toFinset
        (18 * (Φ.numVars * Φ.clauses.length)) ∈ C ∨
      (varFalseTriple Φ.numVars Φ.clauses.length i k).toFinset
        (18 * (Φ.numVars * Φ.clauses.length)) ∈ C := by
    intro i hi k hk
    have hhub : hubIdx Φ.clauses.length i k < 18 * (Φ.numVars * Φ.clauses.length) := by
      have hr := hubIdx_range hi hk; omega
    obtain ⟨S, ⟨hSC, hxS⟩, _⟩ := huniq ⟨hubIdx Φ.clauses.length i k, hhub⟩
    rcases ExactThreeCoverInstance.mem_collection_iff.mp (hchar.1 hSC) with ⟨t, ht, rfl⟩
    rcases (hubIdx_mem_triple_iff Φ hm hn ht hi hk hhub).mp hxS with rfl | rfl
    · exact Or.inl hSC
    · exact Or.inr hSC
  have hne_tv : ∀ i₁ k₁ i₂ k₂, i₁ < Φ.numVars → k₁ < 3 * Φ.clauses.length →
      i₂ < Φ.numVars → k₂ < 3 * Φ.clauses.length →
      (varTrueTriple Φ.numVars Φ.clauses.length i₁ k₁).toFinset
        (18 * (Φ.numVars * Φ.clauses.length)) ≠
      (varFalseTriple Φ.numVars Φ.clauses.length i₂ k₂).toFinset
        (18 * (Φ.numVars * Φ.clauses.length)) := by
    intro i₁ k₁ i₂ k₂ hi₁ hk₁ hi₂ hk₂ heq
    have hlt2 := litIdx_range hi₂ hk₂ (by omega : 1 < 2)
    have hmem : (⟨litIdx Φ.numVars Φ.clauses.length i₂ k₂ 1, by omega⟩ :
        Fin (18 * (Φ.numVars * Φ.clauses.length))) ∈
        (varFalseTriple Φ.numVars Φ.clauses.length i₂ k₂).toFinset
          (18 * (Φ.numVars * Φ.clauses.length)) :=
      ExactThreeCoverTriple.mem_toFinset_iff.mpr (Or.inr (Or.inr rfl))
    rw [← heq, ExactThreeCoverTriple.mem_toFinset_iff] at hmem
    have hh1 := hubIdx_range hi₁ hk₁
    have hl1 := linkIdx_range hi₁ hk₁
    rw [varTrueTriple_def] at hmem; dsimp only at hmem
    rcases hmem with he | he | he
    · omega
    · omega
    · simp only [litIdx_def] at he; omega
  have hfalse_step : ∀ i < Φ.numVars, ∀ k < 3 * Φ.clauses.length,
      (varFalseTriple Φ.numVars Φ.clauses.length i k).toFinset
        (18 * (Φ.numVars * Φ.clauses.length)) ∈ C →
      (varFalseTriple Φ.numVars Φ.clauses.length i
        ((k + 1) % (3 * Φ.clauses.length))).toFinset
          (18 * (Φ.numVars * Φ.clauses.length)) ∈ C := by
    intro i hi k hk hfk
    let k' := (k + 1) % (3 * Φ.clauses.length)
    have hk' : k' < 3 * Φ.clauses.length := Nat.mod_lt _ (by omega)
    have hlink_lt : linkIdx Φ.numVars Φ.clauses.length i k' <
        18 * (Φ.numVars * Φ.clauses.length) := by
      have hl := linkIdx_range hi hk'; omega
    have hmemF : (⟨linkIdx Φ.numVars Φ.clauses.length i k', hlink_lt⟩ :
        Fin (18 * (Φ.numVars * Φ.clauses.length))) ∈
        (varFalseTriple Φ.numVars Φ.clauses.length i k).toFinset
          (18 * (Φ.numVars * Φ.clauses.length)) :=
      ExactThreeCoverTriple.mem_toFinset_iff.mpr (Or.inr (Or.inl rfl))
    have hmemT : (⟨linkIdx Φ.numVars Φ.clauses.length i k', hlink_lt⟩ :
        Fin (18 * (Φ.numVars * Φ.clauses.length))) ∈
        (varTrueTriple Φ.numVars Φ.clauses.length i k').toFinset
          (18 * (Φ.numVars * Φ.clauses.length)) :=
      ExactThreeCoverTriple.mem_toFinset_iff.mpr (Or.inr (Or.inl rfl))
    rcases hvar_choice i hi k' hk' with htk' | hfk'
    · exact absurd (hdisj _ htk' _ hfk _ hmemT hmemF) (hne_tv i k' i k hi hk' hi hk)
    · exact hfk'
  have hfalse_all : ∀ i < Φ.numVars, ∀ k₀ < 3 * Φ.clauses.length,
      (varFalseTriple Φ.numVars Φ.clauses.length i k₀).toFinset
        (18 * (Φ.numVars * Φ.clauses.length)) ∈ C →
      ∀ k < 3 * Φ.clauses.length,
        (varFalseTriple Φ.numVars Φ.clauses.length i k).toFinset
          (18 * (Φ.numVars * Φ.clauses.length)) ∈ C := by
    intro i hi k₀ hk₀ hfk₀
    have hwalk : ∀ t : ℕ,
        (varFalseTriple Φ.numVars Φ.clauses.length i
          ((k₀ + t) % (3 * Φ.clauses.length))).toFinset
            (18 * (Φ.numVars * Φ.clauses.length)) ∈ C := by
      intro t
      induction t with
      | zero => simpa [Nat.mod_eq_of_lt hk₀] using hfk₀
      | succ t ih =>
        have hk_mod : ((k₀ + t) % (3 * Φ.clauses.length) + 1) % (3 * Φ.clauses.length) =
            (k₀ + (t + 1)) % (3 * Φ.clauses.length) := by
          rw [Nat.mod_add_mod, Nat.add_assoc]
        rw [← hk_mod]
        exact hfalse_step i hi _ (Nat.mod_lt _ (by omega)) ih
    intro k hk
    have hreach : (k₀ + (3 * Φ.clauses.length - k₀ + k)) % (3 * Φ.clauses.length) = k := by
      have heq : k₀ + (3 * Φ.clauses.length - k₀ + k) = 3 * Φ.clauses.length + k := by omega
      rw [heq, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hk]
    rw [← hreach]
    exact hwalk (3 * Φ.clauses.length - k₀ + k)
  classical
  let τ : Fin Φ.numVars → Bool := fun i ↦
    decide ((varTrueTriple Φ.numVars Φ.clauses.length i.val 0).toFinset
      (18 * (Φ.numVars * Φ.clauses.length)) ∈ C)
  refine ⟨τ, fun i k hk ↦ ?_⟩
  cases hτi : τ i
  · have hnt : (varTrueTriple Φ.numVars Φ.clauses.length i.val 0).toFinset
        (18 * (Φ.numVars * Φ.clauses.length)) ∉ C := by simpa [τ] using hτi
    have hf0 := (hvar_choice i.val i.isLt 0 (by omega)).resolve_left hnt
    simpa using hfalse_all i.val i.isLt 0 (by omega) hf0 k hk
  · have ht0 : (varTrueTriple Φ.numVars Φ.clauses.length i.val 0).toFinset
        (18 * (Φ.numVars * Φ.clauses.length)) ∈ C := by simpa [τ] using hτi
    rcases hvar_choice i.val i.isLt k hk with htk | hfk
    · simpa using htk
    · exfalso
      have hf0 := hfalse_all i.val i.isLt k hk hfk 0 (by omega)
      have hhub0 : hubIdx Φ.clauses.length i.val 0 < 18 * (Φ.numVars * Φ.clauses.length) := by
        have hr := hubIdx_range i.isLt (by omega : 0 < 3 * Φ.clauses.length); omega
      have hmemT : (⟨hubIdx Φ.clauses.length i.val 0, hhub0⟩ :
          Fin (18 * (Φ.numVars * Φ.clauses.length))) ∈
          (varTrueTriple Φ.numVars Φ.clauses.length i.val 0).toFinset
            (18 * (Φ.numVars * Φ.clauses.length)) :=
        ExactThreeCoverTriple.mem_toFinset_iff.mpr (Or.inl rfl)
      have hmemF : (⟨hubIdx Φ.clauses.length i.val 0, hhub0⟩ :
          Fin (18 * (Φ.numVars * Φ.clauses.length))) ∈
          (varFalseTriple Φ.numVars Φ.clauses.length i.val 0).toFinset
            (18 * (Φ.numVars * Φ.clauses.length)) :=
        ExactThreeCoverTriple.mem_toFinset_iff.mpr (Or.inl rfl)
      exact hne_tv i.val 0 i.val 0 i.isLt (by omega) i.isLt (by omega)
        (hdisj _ ht0 _ hf0 _ hmemT hmemF)

private lemma nonEmptyReduction_sound (Φ : ThreeSATInstance) (hm : 0 < Φ.clauses.length) :
    (⟨18 * (Φ.numVars * Φ.clauses.length), threeSATReductionTriples Φ⟩ :
      ExactThreeCoverInstance).HasExactCover → Φ.IsSatisfiable := by
  have hn : 0 < Φ.numVars := numVars_pos_of_clauses_pos hm
  have htop := two_mul_add_twelve_le (m := Φ.clauses.length) hn
  rintro ⟨C, hC⟩
  have hchar := (ExactThreeCoverInstance.isExactCover_iff_pairwiseDisjoint_biUnion _ C).mp hC
  have huniq := hC.2
  have hdisj : ∀ S₁ ∈ C, ∀ S₂ ∈ C, ∀ x : Fin (18 * (Φ.numVars * Φ.clauses.length)),
      x ∈ S₁ → x ∈ S₂ → S₁ = S₂ := by
    intro S₁ h₁ S₂ h₂ x hx₁ hx₂
    by_contra hne
    exact Finset.disjoint_left.mp (hchar.2.1 h₁ h₂ hne) hx₁ hx₂
  obtain ⟨τ, hvar_mem⟩ := exists_consistent_assignment_of_isExactCover Φ hm hC
  refine ThreeSATInstance.isSatisfiable_iff.mpr ⟨τ, fun c hc ↦ ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
  have hcl0_lt : clIdx j 0 < 18 * (Φ.numVars * Φ.clauses.length) := by
    have hcl := clIdx_lt hj (by omega : 0 < 2); omega
  obtain ⟨S, ⟨hSC, hxS⟩, _⟩ := huniq ⟨clIdx j 0, hcl0_lt⟩
  rcases ExactThreeCoverInstance.mem_collection_iff.mp (hchar.1 hSC) with ⟨t, ht, rfl⟩
  obtain ⟨r, hr, rfl⟩ := (clIdx0_mem_triple_iff Φ hm hn ht hj hcl0_lt).mp hxS
  let v : Fin Φ.numVars := ⟨clauseSlotVar Φ j r, clauseSlotVar_lt hj r⟩
  have hpol : τ v = clauseSlotPol Φ j r := by
    by_contra hne
    let bPol : ℕ := if clauseSlotPol Φ j r then 1 else 0
    have hlit_lt : litIdx Φ.numVars Φ.clauses.length v.val (3 * j + r) bPol <
        18 * (Φ.numVars * Φ.clauses.length) := by
      have hlr := litIdx_range v.isLt (by omega : 3 * j + r < 3 * Φ.clauses.length)
        (ite_one_zero_lt_two (clauseSlotPol Φ j r))
      dsimp only [bPol] at *; omega
    have hmemC : (⟨litIdx Φ.numVars Φ.clauses.length v.val (3 * j + r) bPol, hlit_lt⟩ :
        Fin (18 * (Φ.numVars * Φ.clauses.length))) ∈
        (clauseTriple Φ j r).toFinset (18 * (Φ.numVars * Φ.clauses.length)) :=
      ExactThreeCoverTriple.mem_toFinset_iff.mpr (Or.inr (Or.inr rfl))
    have hvk := hvar_mem v (3 * j + r) (by omega)
    have hne_cl : ∀ S_v : Finset (Fin (18 * (Φ.numVars * Φ.clauses.length))),
        (S_v = (varTrueTriple Φ.numVars Φ.clauses.length v.val (3 * j + r)).toFinset
            (18 * (Φ.numVars * Φ.clauses.length)) ∨
         S_v = (varFalseTriple Φ.numVars Φ.clauses.length v.val (3 * j + r)).toFinset
            (18 * (Φ.numVars * Φ.clauses.length))) →
        (clauseTriple Φ j r).toFinset (18 * (Φ.numVars * Φ.clauses.length)) ≠ S_v := by
      intro S_v hSv heq
      have hmemCl : (⟨clIdx j 0, hcl0_lt⟩ : Fin (18 * (Φ.numVars * Φ.clauses.length))) ∈
          (clauseTriple Φ j r).toFinset (18 * (Φ.numVars * Φ.clauses.length)) :=
        ExactThreeCoverTriple.mem_toFinset_iff.mpr (Or.inl rfl)
      rw [heq] at hmemCl
      have hclj := clIdx_lt hj (by omega : 0 < 2)
      have hh := hubIdx_range v.isLt (by omega : 3 * j + r < 3 * Φ.clauses.length)
      have hl1 := linkIdx_range v.isLt (by omega : 3 * j + r < 3 * Φ.clauses.length)
      have hl2 := linkIdx_range v.isLt
        (Nat.mod_lt (3 * j + r + 1) (by omega : 0 < 3 * Φ.clauses.length))
      have hlt0 := litIdx_range v.isLt (by omega : 3 * j +
          r < 3 * Φ.clauses.length) (by omega : 0 < 2)
      have hlt1 := litIdx_range v.isLt (by omega : 3 * j +
          r < 3 * Φ.clauses.length) (by omega : 1 < 2)
      rcases hSv with rfl | rfl
      · rw [ExactThreeCoverTriple.mem_toFinset_iff, varTrueTriple_def] at hmemCl
        dsimp only at hmemCl; omega
      · rw [ExactThreeCoverTriple.mem_toFinset_iff, varFalseTriple_def] at hmemCl
        dsimp only at hmemCl; omega
    cases hτv : τ v <;> cases hp : clauseSlotPol Φ j r
    · exact hne (hτv.trans hp.symm)
    · rw [hτv] at hvk; simp only [Bool.false_eq_true, ↓reduceIte] at hvk
      have hmemV : (⟨litIdx Φ.numVars Φ.clauses.length v.val (3 * j + r) bPol, hlit_lt⟩ :
          Fin (18 * (Φ.numVars * Φ.clauses.length))) ∈
          (varFalseTriple Φ.numVars Φ.clauses.length v.val (3 * j + r)).toFinset
            (18 * (Φ.numVars * Φ.clauses.length)) := by
        rw [ExactThreeCoverTriple.mem_toFinset_iff, varFalseTriple_def]
        right; right; simp [bPol, hp]
      exact hne_cl _ (Or.inr rfl) (hdisj _ hSC _ hvk _ hmemC hmemV)
    · rw [hτv] at hvk; simp only [↓reduceIte] at hvk
      have hmemV : (⟨litIdx Φ.numVars Φ.clauses.length v.val (3 * j + r) bPol, hlit_lt⟩ :
          Fin (18 * (Φ.numVars * Φ.clauses.length))) ∈
          (varTrueTriple Φ.numVars Φ.clauses.length v.val (3 * j + r)).toFinset
            (18 * (Φ.numVars * Φ.clauses.length)) := by
        rw [ExactThreeCoverTriple.mem_toFinset_iff, varTrueTriple_def]
        right; right; simp [bPol, hp]
      exact hne_cl _ (Or.inl rfl) (hdisj _ hSC _ hvk _ hmemC hmemV)
    · exact hne (hτv.trans hp.symm)
  exact clause_satisfies_of_slot hj r τ hpol

private def skipNat (q t : ℕ) : ℕ := if t < q then t else t + 1

private lemma skipNat_lt {M q t : ℕ} (ht : t < M) : skipNat q t < M + 1 := by
  unfold skipNat; split_ifs <;> omega

private lemma skipNat_ne (q t : ℕ) : skipNat q t ≠ q := by
  unfold skipNat; split_ifs <;> omega

private lemma skipNat_inj (q : ℕ) {t₁ t₂ : ℕ} (h : skipNat q t₁ = skipNat q t₂) : t₁ = t₂ := by
  unfold skipNat at h; split_ifs at h <;> omega

private abbrev CoverKey (Φ : ThreeSATInstance) : Type :=
  Fin Φ.clauses.length ⊕ (Fin Φ.numVars × Fin (3 * Φ.clauses.length)) ⊕
    Fin ((3 * Φ.numVars - 1) * Φ.clauses.length)

private def qStar (Φ : ThreeSATInstance) (rOf : Fin Φ.clauses.length → Fin 3)
    (j : Fin Φ.clauses.length) : ℕ :=
  Φ.numVars * (rOf j).val + clauseSlotVar Φ j.val (rOf j).val

private def coverQ (Φ : ThreeSATInstance) (rOf : Fin Φ.clauses.length → Fin 3)
    (s : Fin ((3 * Φ.numVars - 1) * Φ.clauses.length)) : ℕ :=
  skipNat (qStar Φ rOf ⟨s.val / (3 * Φ.numVars - 1), Nat.div_lt_of_lt_mul s.isLt⟩)
    (s.val % (3 * Φ.numVars - 1))

private def coverU (Φ : ThreeSATInstance) (hn : 0 < Φ.numVars) (τ : Fin Φ.numVars → Bool)
    (rOf : Fin Φ.clauses.length → Fin 3)
    (s : Fin ((3 * Φ.numVars - 1) * Φ.clauses.length)) : ℕ :=
  2 * (Φ.numVars * (3 * (s.val / (3 * Φ.numVars - 1)) + coverQ Φ rOf s / Φ.numVars) +
    coverQ Φ rOf s % Φ.numVars) +
    if τ ⟨coverQ Φ rOf s % Φ.numVars, Nat.mod_lt (coverQ Φ rOf s) hn⟩ then 1 else 0

private def pickTriple (Φ : ThreeSATInstance) (hn : 0 < Φ.numVars) (τ : Fin Φ.numVars → Bool)
    (rOf : Fin Φ.clauses.length → Fin 3) : CoverKey Φ → ExactThreeCoverTriple
  | .inl j => clauseTriple Φ j.val (rOf j).val
  | .inr (.inl ⟨i, k⟩) =>
    if τ i then varTrueTriple Φ.numVars Φ.clauses.length i.val k.val
    else varFalseTriple Φ.numVars Φ.clauses.length i.val k.val
  | .inr (.inr s) => garbageTriple Φ.numVars Φ.clauses.length (coverU Φ hn τ rOf s) s.val

private lemma coverQ_lt {Φ : ThreeSATInstance} (hn : 0 < Φ.numVars)
    (rOf : Fin Φ.clauses.length → Fin 3)
    (s : Fin ((3 * Φ.numVars - 1) * Φ.clauses.length)) :
    coverQ Φ rOf s < 3 * Φ.numVars := by
  have ht_lt : s.val % (3 * Φ.numVars - 1) < 3 * Φ.numVars - 1 := Nat.mod_lt _ (by omega)
  have hlt := skipNat_lt (q :=
      qStar Φ rOf ⟨s.val / (3 * Φ.numVars - 1), Nat.div_lt_of_lt_mul s.isLt⟩)
    ht_lt
  dsimp only [coverQ]; omega

private lemma coverU_lt {Φ : ThreeSATInstance} (hn : 0 < Φ.numVars)
    (τ : Fin Φ.numVars → Bool) (rOf : Fin Φ.clauses.length → Fin 3)
    (s : Fin ((3 * Φ.numVars - 1) * Φ.clauses.length)) :
    coverU Φ hn τ rOf s < 6 * (Φ.numVars * Φ.clauses.length) := by
  dsimp only [coverU]
  have hj_lt : s.val / (3 * Φ.numVars - 1) < Φ.clauses.length := Nat.div_lt_of_lt_mul s.isLt
  have hq_lt := coverQ_lt hn rOf s
  have hr_lt : coverQ Φ rOf s / Φ.numVars < 3 :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hq_lt)
  have hi_lt : coverQ Φ rOf s % Φ.numVars < Φ.numVars := Nat.mod_lt (coverQ Φ rOf s) hn
  have hk_lt : 3 * (s.val / (3 * Φ.numVars - 1)) + coverQ Φ rOf s / Φ.numVars <
      3 * Φ.clauses.length := by omega
  have hnk := n_mul_add_lt hi_lt hk_lt
  have hb := ite_one_zero_lt_two (τ ⟨coverQ Φ rOf s % Φ.numVars, hi_lt⟩)
  omega

private lemma pickTriple_clause_var_disj {Φ : ThreeSATInstance} (hm : 0 < Φ.clauses.length)
    (hn : 0 < Φ.numVars) {τ : Fin Φ.numVars → Bool} {rOf : Fin Φ.clauses.length → Fin 3}
    (hrOf : ∀ j : Fin Φ.clauses.length,
      τ ⟨clauseSlotVar Φ j.val (rOf j).val, clauseSlotVar_lt j.isLt (rOf j).val⟩ =
        clauseSlotPol Φ j.val (rOf j).val)
    (j : Fin Φ.clauses.length) (i : Fin Φ.numVars) (k : Fin (3 * Φ.clauses.length)) (v : ℕ)
    (h1 : v = (pickTriple Φ hn τ rOf (.inl j)).a₁ ∨ v = (pickTriple Φ hn τ rOf (.inl j)).a₂ ∨
      v = (pickTriple Φ hn τ rOf (.inl j)).a₃)
    (h2 : v = (pickTriple Φ hn τ rOf (.inr (.inl ⟨i, k⟩))).a₁ ∨
      v = (pickTriple Φ hn τ rOf (.inr (.inl ⟨i, k⟩))).a₂ ∨
      v = (pickTriple Φ hn τ rOf (.inr (.inl ⟨i, k⟩))).a₃) : False := by
  have hc0 := clIdx_lt j.isLt (by omega : 0 < 2)
  have hc1 := clIdx_lt j.isLt (by omega : 1 < 2)
  have hv := clauseSlotVar_lt j.isLt (rOf j).val
  have hlc := litIdx_range (n := Φ.numVars) (m := Φ.clauses.length) hv
    (by omega : 3 * j.val + (rOf j).val < 3 * Φ.clauses.length)
    (ite_one_zero_lt_two (clauseSlotPol Φ j.val (rOf j).val))
  have hh := hubIdx_range i.isLt k.isLt
  have hl1 := linkIdx_range i.isLt k.isLt
  have hl2 := linkIdx_range i.isLt (Nat.mod_lt (k.val + 1) (by omega : 0 < 3 * Φ.clauses.length))
  have hlv0 := litIdx_range i.isLt k.isLt (by omega : 0 < 2)
  have hlv1 := litIdx_range i.isLt k.isLt (by omega : 1 < 2)
  dsimp only [pickTriple] at h1 h2
  rw [clauseTriple_def] at h1; dsimp only at h1
  cases hτi : τ i
  · rw [hτi] at h2; simp only [Bool.false_eq_true, ↓reduceIte] at h2
    rw [varFalseTriple_def] at h2; dsimp only at h2
    rcases h1 with rfl | rfl | rfl
    · rcases h2 with he | he | he <;> omega
    · rcases h2 with he | he | he <;> omega
    · rcases h2 with he | he | he
      · omega
      · omega
      · rw [litIdx_def, litIdx_def] at he
        have hb_pol := ite_one_zero_lt_two (clauseSlotPol Φ j.val (rOf j).val)
        have hb_eq : (if clauseSlotPol Φ j.val (rOf j).val then 1 else 0) = 1 := by omega
        have hpol : clauseSlotPol Φ j.val (rOf j).val = true := by
          cases hc : clauseSlotPol Φ j.val (rOf j).val <;> simp [hc] at hb_eq ⊢
        have hp : Φ.numVars * (3 * j.val + (rOf j).val) + clauseSlotVar Φ j.val (rOf j).val =
            Φ.numVars * k.val + i.val := by omega
        have hmodn := congrArg (· % Φ.numVars) hp
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hv, Nat.mul_add_mod,
          Nat.mod_eq_of_lt i.isLt] at hmodn
        have hfin : (⟨clauseSlotVar Φ j.val (rOf j).val, hv⟩ : Fin Φ.numVars) = i := Fin.ext hmodn
        have htr := hrOf j; rw [hfin, hτi, hpol] at htr; exact Bool.false_ne_true htr
  · rw [hτi] at h2; simp only [↓reduceIte] at h2
    rw [varTrueTriple_def] at h2; dsimp only at h2
    rcases h1 with rfl | rfl | rfl
    · rcases h2 with he | he | he <;> omega
    · rcases h2 with he | he | he <;> omega
    · rcases h2 with he | he | he
      · omega
      · omega
      · rw [litIdx_def, litIdx_def] at he
        have hb_pol := ite_one_zero_lt_two (clauseSlotPol Φ j.val (rOf j).val)
        have hb_eq : (if clauseSlotPol Φ j.val (rOf j).val then 1 else 0) = 0 := by omega
        have hpol : clauseSlotPol Φ j.val (rOf j).val = false := by
          cases hc : clauseSlotPol Φ j.val (rOf j).val <;> simp [hc] at hb_eq ⊢
        have hp : Φ.numVars * (3 * j.val + (rOf j).val) + clauseSlotVar Φ j.val (rOf j).val =
            Φ.numVars * k.val + i.val := by omega
        have hmodn := congrArg (· % Φ.numVars) hp
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hv, Nat.mul_add_mod,
          Nat.mod_eq_of_lt i.isLt] at hmodn
        have hfin : (⟨clauseSlotVar Φ j.val (rOf j).val, hv⟩ : Fin Φ.numVars) = i := Fin.ext hmodn
        have htr := hrOf j; rw [hfin, hτi, hpol] at htr; exact Bool.false_ne_true htr.symm

private lemma pickTriple_clause_gb_disj {Φ : ThreeSATInstance} (hn : 0 < Φ.numVars)
    (τ : Fin Φ.numVars → Bool) (rOf : Fin Φ.clauses.length → Fin 3)
    (j : Fin Φ.clauses.length) (s : Fin ((3 * Φ.numVars - 1) * Φ.clauses.length)) (v : ℕ)
    (h1 : v = (pickTriple Φ hn τ rOf (.inl j)).a₁ ∨ v = (pickTriple Φ hn τ rOf (.inl j)).a₂ ∨
      v = (pickTriple Φ hn τ rOf (.inl j)).a₃)
    (h2 : v = (pickTriple Φ hn τ rOf (.inr (.inr s))).a₁ ∨
      v = (pickTriple Φ hn τ rOf (.inr (.inr s))).a₂ ∨
      v = (pickTriple Φ hn τ rOf (.inr (.inr s))).a₃) : False := by
  have hc0 := clIdx_lt j.isLt (by omega : 0 < 2)
  have hc1 := clIdx_lt j.isLt (by omega : 1 < 2)
  have hv := clauseSlotVar_lt j.isLt (rOf j).val
  have hlc := litIdx_range (n := Φ.numVars) (m := Φ.clauses.length) hv
    (by omega : 3 * j.val + (rOf j).val < 3 * Φ.clauses.length)
    (ite_one_zero_lt_two (clauseSlotPol Φ j.val (rOf j).val))
  have hg0 := gbIdx_range (m := Φ.clauses.length) hn s.isLt (by omega : 0 < 2)
  have hg1 := gbIdx_range (m := Φ.clauses.length) hn s.isLt (by omega : 1 < 2)
  have hu := coverU_lt hn τ rOf s
  dsimp only [pickTriple] at h1 h2
  rw [clauseTriple_def] at h1; dsimp only at h1
  rw [garbageTriple_def] at h2; dsimp only at h2
  rcases h1 with rfl | rfl | rfl
  · rcases h2 with he | he | he <;> omega
  · rcases h2 with he | he | he <;> omega
  · rcases h2 with he | he | he
    · rw [litIdx_def] at he; dsimp only [coverU] at he
      have hq_lt := coverQ_lt hn rOf s
      have hr_lt : coverQ Φ rOf s / Φ.numVars < 3 :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hq_lt)
      have hi_lt : coverQ Φ rOf s % Φ.numVars < Φ.numVars := Nat.mod_lt (coverQ Φ rOf s) hn
      have hb1 := ite_one_zero_lt_two (clauseSlotPol Φ j.val (rOf j).val)
      have hb2 := ite_one_zero_lt_two (τ ⟨coverQ Φ rOf s % Φ.numVars, hi_lt⟩)
      have hpair : Φ.numVars * (3 * j.val + (rOf j).val) + clauseSlotVar Φ j.val (rOf j).val =
          Φ.numVars * (3 * (s.val / (3 * Φ.numVars - 1)) + coverQ Φ rOf s / Φ.numVars) +
            coverQ Φ rOf s % Φ.numVars := by omega
      have hdivn := congrArg (· / Φ.numVars) hpair
      rw [Nat.mul_add_div hn, Nat.div_eq_of_lt hv, Nat.mul_add_div hn,
        Nat.div_eq_of_lt hi_lt, Nat.add_zero, Nat.add_zero] at hdivn
      have hmodn := congrArg (· % Φ.numVars) hpair
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hv, Nat.mul_add_mod,
        Nat.mod_eq_of_lt hi_lt] at hmodn
      have hr_lt' := (rOf j).isLt
      have hj_eq : j.val = s.val / (3 * Φ.numVars - 1) := by
        have hd3 := congrArg (· / 3) hdivn
        rw [Nat.mul_add_div (by omega : 0 < 3), Nat.div_eq_of_lt hr_lt',
          Nat.mul_add_div (by omega : 0 < 3), Nat.div_eq_of_lt hr_lt] at hd3
        omega
      have hr_eq : (rOf j).val = coverQ Φ rOf s / Φ.numVars := by rw [hj_eq] at hdivn; omega
      have hj_fin : j = ⟨s.val / (3 * Φ.numVars - 1), Nat.div_lt_of_lt_mul s.isLt⟩ := Fin.ext hj_eq
      have hq_eq : coverQ Φ rOf s = qStar Φ rOf j := by
        dsimp only [qStar]; rw [hmodn, hr_eq, Nat.div_add_mod]
      rw [hj_fin] at hq_eq
      exact skipNat_ne _ _ hq_eq
    · omega
    · omega

private lemma pickTriple_var_gb_disj {Φ : ThreeSATInstance} (hm : 0 < Φ.clauses.length)
    (hn : 0 < Φ.numVars) (τ : Fin Φ.numVars → Bool) (rOf : Fin Φ.clauses.length → Fin 3)
    (i : Fin Φ.numVars) (k : Fin (3 * Φ.clauses.length))
    (s : Fin ((3 * Φ.numVars - 1) * Φ.clauses.length)) (v : ℕ)
    (h1 : v = (pickTriple Φ hn τ rOf (.inr (.inl ⟨i, k⟩))).a₁ ∨
      v = (pickTriple Φ hn τ rOf (.inr (.inl ⟨i, k⟩))).a₂ ∨
      v = (pickTriple Φ hn τ rOf (.inr (.inl ⟨i, k⟩))).a₃)
    (h2 : v = (pickTriple Φ hn τ rOf (.inr (.inr s))).a₁ ∨
      v = (pickTriple Φ hn τ rOf (.inr (.inr s))).a₂ ∨
      v = (pickTriple Φ hn τ rOf (.inr (.inr s))).a₃) : False := by
  have hh := hubIdx_range i.isLt k.isLt
  have hl1 := linkIdx_range i.isLt k.isLt
  have hl2 := linkIdx_range i.isLt (Nat.mod_lt (k.val + 1) (by omega : 0 < 3 * Φ.clauses.length))
  have hlv0 := litIdx_range i.isLt k.isLt (by omega : 0 < 2)
  have hlv1 := litIdx_range i.isLt k.isLt (by omega : 1 < 2)
  have hg0 := gbIdx_range (m := Φ.clauses.length) hn s.isLt (by omega : 0 < 2)
  have hg1 := gbIdx_range (m := Φ.clauses.length) hn s.isLt (by omega : 1 < 2)
  have hu := coverU_lt hn τ rOf s
  have hi_lt : coverQ Φ rOf s % Φ.numVars < Φ.numVars := Nat.mod_lt (coverQ Φ rOf s) hn
  have hb2 := ite_one_zero_lt_two (τ ⟨coverQ Φ rOf s % Φ.numVars, hi_lt⟩)
  dsimp only [pickTriple] at h1 h2
  rw [garbageTriple_def] at h2; dsimp only at h2
  cases hτi : τ i
  · rw [hτi] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
    rw [varFalseTriple_def] at h1; dsimp only at h1
    rcases h1 with rfl | rfl | rfl
    · rcases h2 with he | he | he <;> omega
    · rcases h2 with he | he | he <;> omega
    · rcases h2 with he | he | he
      · rw [litIdx_def] at he; dsimp only [coverU] at he
        have hb_eq : 1 = (if τ ⟨coverQ Φ rOf s % Φ.numVars, hi_lt⟩ then 1 else 0) := by omega
        have hp : Φ.numVars * k.val + i.val =
            Φ.numVars * (3 * (s.val / (3 * Φ.numVars - 1)) + coverQ Φ rOf s / Φ.numVars) +
              coverQ Φ rOf s % Φ.numVars := by omega
        have hmodn := congrArg (· % Φ.numVars) hp
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt, Nat.mul_add_mod,
          Nat.mod_eq_of_lt hi_lt] at hmodn
        have hfin : i = ⟨coverQ Φ rOf s % Φ.numVars, hi_lt⟩ := Fin.ext hmodn
        rw [← hfin, hτi] at hb_eq; simp at hb_eq
      · omega
      · omega
  · rw [hτi] at h1; simp only [↓reduceIte] at h1
    rw [varTrueTriple_def] at h1; dsimp only at h1
    rcases h1 with rfl | rfl | rfl
    · rcases h2 with he | he | he <;> omega
    · rcases h2 with he | he | he <;> omega
    · rcases h2 with he | he | he
      · rw [litIdx_def] at he; dsimp only [coverU] at he
        have hb_eq : 0 = (if τ ⟨coverQ Φ rOf s % Φ.numVars, hi_lt⟩ then 1 else 0) := by omega
        have hp : Φ.numVars * k.val + i.val =
            Φ.numVars * (3 * (s.val / (3 * Φ.numVars - 1)) + coverQ Φ rOf s / Φ.numVars) +
              coverQ Φ rOf s % Φ.numVars := by omega
        have hmodn := congrArg (· % Φ.numVars) hp
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt, Nat.mul_add_mod,
          Nat.mod_eq_of_lt hi_lt] at hmodn
        have hfin : i = ⟨coverQ Φ rOf s % Φ.numVars, hi_lt⟩ := Fin.ext hmodn
        rw [← hfin, hτi] at hb_eq; simp at hb_eq
      · omega
      · omega

private lemma pickTriple_var_var_fst_eq {Φ : ThreeSATInstance} (hm : 0 < Φ.clauses.length)
    (hn : 0 < Φ.numVars) (τ : Fin Φ.numVars → Bool) (rOf : Fin Φ.clauses.length → Fin 3)
    (i₁ i₂ : Fin Φ.numVars) (c₁ c₂ : Fin (3 * Φ.clauses.length)) (v : ℕ)
    (hx₁ : v = (pickTriple Φ hn τ rOf (.inr (.inl ⟨i₁, c₁⟩))).a₁ ∨
      v = (pickTriple Φ hn τ rOf (.inr (.inl ⟨i₁, c₁⟩))).a₂ ∨
      v = (pickTriple Φ hn τ rOf (.inr (.inl ⟨i₁, c₁⟩))).a₃)
    (hx₂ : v = (pickTriple Φ hn τ rOf (.inr (.inl ⟨i₂, c₂⟩))).a₁ ∨
      v = (pickTriple Φ hn τ rOf (.inr (.inl ⟨i₂, c₂⟩))).a₂ ∨
      v = (pickTriple Φ hn τ rOf (.inr (.inl ⟨i₂, c₂⟩))).a₃) : i₁ = i₂ := by
  have h3m : 0 < 3 * Φ.clauses.length := by omega
  have hh₁ := hubIdx_range i₁.isLt c₁.isLt
  have hh₂ := hubIdx_range i₂.isLt c₂.isLt
  have hl1₁ := linkIdx_range i₁.isLt c₁.isLt
  have hl1₂ := linkIdx_range i₂.isLt c₂.isLt
  have hc1_mod : (c₁.val + 1) % (3 * Φ.clauses.length) < 3 * Φ.clauses.length := Nat.mod_lt _ h3m
  have hc2_mod : (c₂.val + 1) % (3 * Φ.clauses.length) < 3 * Φ.clauses.length := Nat.mod_lt _ h3m
  have hl2₁ := linkIdx_range i₁.isLt hc1_mod
  have hl2₂ := linkIdx_range i₂.isLt hc2_mod
  have hlv0₁ := litIdx_range i₁.isLt c₁.isLt (by omega : 0 < 2)
  have hlv1₁ := litIdx_range i₁.isLt c₁.isLt (by omega : 1 < 2)
  have hlv0₂ := litIdx_range i₂.isLt c₂.isLt (by omega : 0 < 2)
  have hlv1₂ := litIdx_range i₂.isLt c₂.isLt (by omega : 1 < 2)
  dsimp only [pickTriple] at hx₁ hx₂
  cases hτ1 : τ i₁ <;> cases hτ2 : τ i₂ <;>
    simp only [hτ1, hτ2, ↓reduceIte, Bool.false_eq_true,
      varTrueTriple_def, varFalseTriple_def] at hx₁ hx₂
  · rcases hx₁ with h1 | h1 | h1 <;> rcases hx₂ with h2 | h2 | h2
    · exact Fin.ext (hubIdx_inj c₁.isLt c₂.isLt (h1.symm.trans h2)).1
    · omega
    · omega
    · omega
    · simp only [linkIdx_def] at h1 h2
      have hs : 3 * Φ.clauses.length * i₁.val + (c₁.val + 1) % (3 * Φ.clauses.length) =
          3 * Φ.clauses.length * i₂.val + (c₂.val + 1) % (3 * Φ.clauses.length) := by omega
      have hd := congrArg (· / (3 * Φ.clauses.length)) hs
      rw [Nat.mul_add_div h3m, Nat.div_eq_of_lt hc1_mod, Nat.mul_add_div h3m,
        Nat.div_eq_of_lt hc2_mod, Nat.add_zero, Nat.add_zero] at hd
      exact Fin.ext hd
    · omega
    · omega
    · omega
    · simp only [litIdx_def] at h1 h2
      have hp : Φ.numVars * c₁.val + i₁.val = Φ.numVars * c₂.val + i₂.val := by omega
      have hm' := congrArg (· % Φ.numVars) hp
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i₁.isLt, Nat.mul_add_mod,
        Nat.mod_eq_of_lt i₂.isLt] at hm'
      exact Fin.ext hm'
  · rcases hx₁ with h1 | h1 | h1 <;> rcases hx₂ with h2 | h2 | h2
    · exact Fin.ext (hubIdx_inj c₁.isLt c₂.isLt (h1.symm.trans h2)).1
    · omega
    · omega
    · omega
    · simp only [linkIdx_def] at h1 h2
      have hs : 3 * Φ.clauses.length * i₁.val + (c₁.val + 1) % (3 * Φ.clauses.length) =
          3 * Φ.clauses.length * i₂.val + c₂.val := by omega
      have hd := congrArg (· / (3 * Φ.clauses.length)) hs
      rw [Nat.mul_add_div h3m, Nat.div_eq_of_lt hc1_mod, Nat.mul_add_div h3m,
        Nat.div_eq_of_lt c₂.isLt, Nat.add_zero, Nat.add_zero] at hd
      exact Fin.ext hd
    · omega
    · omega
    · omega
    · simp only [litIdx_def] at h1 h2; omega
  · rcases hx₁ with h1 | h1 | h1 <;> rcases hx₂ with h2 | h2 | h2
    · exact Fin.ext (hubIdx_inj c₁.isLt c₂.isLt (h1.symm.trans h2)).1
    · omega
    · omega
    · omega
    · simp only [linkIdx_def] at h1 h2
      have hs : 3 * Φ.clauses.length * i₁.val + c₁.val =
          3 * Φ.clauses.length * i₂.val + (c₂.val + 1) % (3 * Φ.clauses.length) := by omega
      have hd := congrArg (· / (3 * Φ.clauses.length)) hs
      rw [Nat.mul_add_div h3m, Nat.div_eq_of_lt c₁.isLt, Nat.mul_add_div h3m,
        Nat.div_eq_of_lt hc2_mod, Nat.add_zero, Nat.add_zero] at hd
      exact Fin.ext hd
    · omega
    · omega
    · omega
    · simp only [litIdx_def] at h1 h2; omega
  · rcases hx₁ with h1 | h1 | h1 <;> rcases hx₂ with h2 | h2 | h2
    · exact Fin.ext (hubIdx_inj c₁.isLt c₂.isLt (h1.symm.trans h2)).1
    · omega
    · omega
    · omega
    · simp only [linkIdx_def] at h1 h2
      have hs : 3 * Φ.clauses.length * i₁.val + c₁.val =
          3 * Φ.clauses.length * i₂.val + c₂.val := by omega
      have hd := congrArg (· / (3 * Φ.clauses.length)) hs
      rw [Nat.mul_add_div h3m, Nat.div_eq_of_lt c₁.isLt, Nat.mul_add_div h3m,
        Nat.div_eq_of_lt c₂.isLt, Nat.add_zero, Nat.add_zero] at hd
      exact Fin.ext hd
    · omega
    · omega
    · omega
    · simp only [litIdx_def] at h1 h2
      have hp : Φ.numVars * c₁.val + i₁.val = Φ.numVars * c₂.val + i₂.val := by omega
      have hm' := congrArg (· % Φ.numVars) hp
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i₁.isLt, Nat.mul_add_mod,
        Nat.mod_eq_of_lt i₂.isLt] at hm'
      exact Fin.ext hm'

private lemma pickTriple_var_var_inj {Φ : ThreeSATInstance} (hm : 0 < Φ.clauses.length)
    (hn : 0 < Φ.numVars) (τ : Fin Φ.numVars → Bool) (rOf : Fin Φ.clauses.length → Fin 3)
    (i₁ i₂ : Fin Φ.numVars) (c₁ c₂ : Fin (3 * Φ.clauses.length)) (v : ℕ)
    (hx₁ : v = (pickTriple Φ hn τ rOf (.inr (.inl ⟨i₁, c₁⟩))).a₁ ∨
      v = (pickTriple Φ hn τ rOf (.inr (.inl ⟨i₁, c₁⟩))).a₂ ∨
      v = (pickTriple Φ hn τ rOf (.inr (.inl ⟨i₁, c₁⟩))).a₃)
    (hx₂ : v = (pickTriple Φ hn τ rOf (.inr (.inl ⟨i₂, c₂⟩))).a₁ ∨
      v = (pickTriple Φ hn τ rOf (.inr (.inl ⟨i₂, c₂⟩))).a₂ ∨
      v = (pickTriple Φ hn τ rOf (.inr (.inl ⟨i₂, c₂⟩))).a₃) :
    (i₁, c₁) = (i₂, c₂) := by
  have hi_eq := pickTriple_var_var_fst_eq hm hn τ rOf i₁ i₂ c₁ c₂ v hx₁ hx₂
  subst hi_eq
  have h3m : 0 < 3 * Φ.clauses.length := by omega
  have hh₁ := hubIdx_range i₁.isLt c₁.isLt
  have hh₂ := hubIdx_range i₁.isLt c₂.isLt
  have hl1₁ := linkIdx_range i₁.isLt c₁.isLt
  have hl1₂ := linkIdx_range i₁.isLt c₂.isLt
  have hc1_mod : (c₁.val + 1) % (3 * Φ.clauses.length) < 3 * Φ.clauses.length := Nat.mod_lt _ h3m
  have hc2_mod : (c₂.val + 1) % (3 * Φ.clauses.length) < 3 * Φ.clauses.length := Nat.mod_lt _ h3m
  have hl2₁ := linkIdx_range i₁.isLt hc1_mod
  have hl2₂ := linkIdx_range i₁.isLt hc2_mod
  have hlv0₁ := litIdx_range i₁.isLt c₁.isLt (by omega : 0 < 2)
  have hlv1₁ := litIdx_range i₁.isLt c₁.isLt (by omega : 1 < 2)
  have hlv0₂ := litIdx_range i₁.isLt c₂.isLt (by omega : 0 < 2)
  have hlv1₂ := litIdx_range i₁.isLt c₂.isLt (by omega : 1 < 2)
  dsimp only [pickTriple] at hx₁ hx₂
  have hc_eq : c₁.val = c₂.val := by
    cases hτ1 : τ i₁
    · rw [hτ1] at hx₁ hx₂
      simp only [Bool.false_eq_true, ↓reduceIte, varFalseTriple_def] at hx₁ hx₂
      rcases hx₁ with h1 | h1 | h1 <;> rcases hx₂ with h2 | h2 | h2
      · exact (hubIdx_inj c₁.isLt c₂.isLt (h1.symm.trans h2)).2
      · omega
      · omega
      · omega
      · simp only [linkIdx_def] at h1 h2
        have hmod_eq : (c₁.val + 1) % (3 * Φ.clauses.length) =
            (c₂.val + 1) % (3 * Φ.clauses.length) := by omega
        have hc1_lt := c₁.isLt; have hc2_lt := c₂.isLt
        by_cases hw1 : c₁.val + 1 < 3 * Φ.clauses.length <;>
          by_cases hw2 : c₂.val + 1 < 3 * Φ.clauses.length
        · rw [Nat.mod_eq_of_lt hw1, Nat.mod_eq_of_lt hw2] at hmod_eq; omega
        · have he2 : c₂.val + 1 = 3 * Φ.clauses.length := by omega
          rw [Nat.mod_eq_of_lt hw1, he2, Nat.mod_self] at hmod_eq; omega
        · have he1 : c₁.val + 1 = 3 * Φ.clauses.length := by omega
          rw [he1, Nat.mod_self, Nat.mod_eq_of_lt hw2] at hmod_eq; omega
        · omega
      · omega
      · omega
      · omega
      · simp only [litIdx_def] at h1 h2
        have hp : Φ.numVars * c₁.val = Φ.numVars * c₂.val := by omega
        exact Nat.eq_of_mul_eq_mul_left hn hp
    · rw [hτ1] at hx₁ hx₂
      simp only [↓reduceIte, varTrueTriple_def] at hx₁ hx₂
      rcases hx₁ with h1 | h1 | h1 <;> rcases hx₂ with h2 | h2 | h2
      · exact (hubIdx_inj c₁.isLt c₂.isLt (h1.symm.trans h2)).2
      · omega
      · omega
      · omega
      · simp only [linkIdx_def] at h1 h2; omega
      · omega
      · omega
      · omega
      · simp only [litIdx_def] at h1 h2
        have hp : Φ.numVars * c₁.val = Φ.numVars * c₂.val := by omega
        exact Nat.eq_of_mul_eq_mul_left hn hp
  exact Prod.ext rfl (Fin.ext hc_eq)

private lemma pickTriple_gb_gb_inj {Φ : ThreeSATInstance} (hn : 0 < Φ.numVars)
    (τ : Fin Φ.numVars → Bool) (rOf : Fin Φ.clauses.length → Fin 3)
    (s₁ s₂ : Fin ((3 * Φ.numVars - 1) * Φ.clauses.length)) (v : ℕ)
    (hx₁ : v = (pickTriple Φ hn τ rOf (.inr (.inr s₁))).a₁ ∨
      v = (pickTriple Φ hn τ rOf (.inr (.inr s₁))).a₂ ∨
      v = (pickTriple Φ hn τ rOf (.inr (.inr s₁))).a₃)
    (hx₂ : v = (pickTriple Φ hn τ rOf (.inr (.inr s₂))).a₁ ∨
      v = (pickTriple Φ hn τ rOf (.inr (.inr s₂))).a₂ ∨
      v = (pickTriple Φ hn τ rOf (.inr (.inr s₂))).a₃) : s₁ = s₂ := by
  ext
  have hg0₁ := gbIdx_range (m := Φ.clauses.length) hn s₁.isLt (by omega : 0 < 2)
  have hg1₁ := gbIdx_range (m := Φ.clauses.length) hn s₁.isLt (by omega : 1 < 2)
  have hg0₂ := gbIdx_range (m := Φ.clauses.length) hn s₂.isLt (by omega : 0 < 2)
  have hg1₂ := gbIdx_range (m := Φ.clauses.length) hn s₂.isLt (by omega : 1 < 2)
  have hu₁ := coverU_lt hn τ rOf s₁
  have hu₂ := coverU_lt hn τ rOf s₂
  dsimp only [pickTriple] at hx₁ hx₂
  simp only [garbageTriple_def] at hx₁ hx₂
  rcases hx₁ with h1 | h1 | h1 <;> rcases hx₂ with h2 | h2 | h2
  · have hcov : coverU Φ hn τ rOf s₁ = coverU Φ hn τ rOf s₂ := by omega
    dsimp only [coverU] at hcov
    have hq₁ := coverQ_lt hn rOf s₁; have hq₂ := coverQ_lt hn rOf s₂
    have hr₁ : coverQ Φ rOf s₁ / Φ.numVars < 3 :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hq₁)
    have hr₂ : coverQ Φ rOf s₂ / Φ.numVars < 3 :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hq₂)
    have hi₁ : coverQ Φ rOf s₁ % Φ.numVars < Φ.numVars := Nat.mod_lt _ hn
    have hi₂ : coverQ Φ rOf s₂ % Φ.numVars < Φ.numVars := Nat.mod_lt _ hn
    have hb₁ := ite_one_zero_lt_two (τ ⟨coverQ Φ rOf s₁ % Φ.numVars, hi₁⟩)
    have hb₂ := ite_one_zero_lt_two (τ ⟨coverQ Φ rOf s₂ % Φ.numVars, hi₂⟩)
    have hp : Φ.numVars * (3 * (s₁.val / (3 * Φ.numVars - 1)) + coverQ Φ rOf s₁ / Φ.numVars) +
        coverQ Φ rOf s₁ % Φ.numVars =
        Φ.numVars * (3 * (s₂.val / (3 * Φ.numVars - 1)) + coverQ Φ rOf s₂ / Φ.numVars) +
        coverQ Φ rOf s₂ % Φ.numVars := by omega
    have hd := congrArg (· / Φ.numVars) hp
    rw [Nat.mul_add_div hn, Nat.div_eq_of_lt hi₁, Nat.mul_add_div hn,
      Nat.div_eq_of_lt hi₂, Nat.add_zero, Nat.add_zero] at hd
    have hm' := congrArg (· % Φ.numVars) hp
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi₁, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hi₂] at hm'
    have hj_eq : s₁.val / (3 * Φ.numVars - 1) = s₂.val / (3 * Φ.numVars - 1) := by
      have hd3 := congrArg (· / 3) hd
      rw [Nat.mul_add_div (by omega : 0 < 3), Nat.div_eq_of_lt hr₁,
        Nat.mul_add_div (by omega : 0 < 3), Nat.div_eq_of_lt hr₂] at hd3
      omega
    have hr_eq : coverQ Φ rOf s₁ / Φ.numVars = coverQ Φ rOf s₂ / Φ.numVars := by
      rw [hj_eq] at hd; omega
    have hq_eq : coverQ Φ rOf s₁ = coverQ Φ rOf s₂ := by
      rw [← Nat.div_add_mod (coverQ Φ rOf s₁) Φ.numVars,
        ← Nat.div_add_mod (coverQ Φ rOf s₂) Φ.numVars, hr_eq, hm']
    dsimp only [coverQ] at hq_eq
    have hj_fin : (⟨s₁.val / (3 * Φ.numVars - 1), Nat.div_lt_of_lt_mul s₁.isLt⟩ :
        Fin Φ.clauses.length) = ⟨s₂.val / (3 * Φ.numVars - 1), Nat.div_lt_of_lt_mul s₂.isLt⟩ :=
      Fin.ext hj_eq
    rw [hj_fin] at hq_eq
    have ht_eq := skipNat_inj _ hq_eq
    rw [← Nat.div_add_mod s₁.val (3 * Φ.numVars - 1),
      ← Nat.div_add_mod s₂.val (3 * Φ.numVars - 1), hj_eq, ht_eq]
  · omega
  · omega
  · omega
  · simp only [gbIdx_def] at h1 h2; omega
  · simp only [gbIdx_def] at h1 h2; omega
  · omega
  · simp only [gbIdx_def] at h1 h2; omega
  · simp only [gbIdx_def] at h1 h2; omega

private lemma pickTriple_key_disj {Φ : ThreeSATInstance} (hm : 0 < Φ.clauses.length)
    (hn : 0 < Φ.numVars) {τ : Fin Φ.numVars → Bool} {rOf : Fin Φ.clauses.length → Fin 3}
    (hrOf : ∀ j : Fin Φ.clauses.length,
      τ ⟨clauseSlotVar Φ j.val (rOf j).val, clauseSlotVar_lt j.isLt (rOf j).val⟩ =
        clauseSlotPol Φ j.val (rOf j).val)
    (k₁ k₂ : CoverKey Φ) (x : Fin (18 * (Φ.numVars * Φ.clauses.length)))
    (hx₁ : x ∈ (pickTriple Φ hn τ rOf k₁).toFinset (18 * (Φ.numVars * Φ.clauses.length)))
    (hx₂ : x ∈ (pickTriple Φ hn τ rOf k₂).toFinset (18 * (Φ.numVars * Φ.clauses.length))) :
    k₁ = k₂ := by
  rw [ExactThreeCoverTriple.mem_toFinset_iff] at hx₁ hx₂
  rcases k₁ with j₁ | ⟨i₁, c₁⟩ | s₁ <;> rcases k₂ with j₂ | ⟨i₂, c₂⟩ | s₂
  · congr 1; ext
    have hc0₁ := clIdx_lt j₁.isLt (by omega : 0 < 2)
    have hc1₁ := clIdx_lt j₁.isLt (by omega : 1 < 2)
    have hc0₂ := clIdx_lt j₂.isLt (by omega : 0 < 2)
    have hc1₂ := clIdx_lt j₂.isLt (by omega : 1 < 2)
    have hv₁ := clauseSlotVar_lt j₁.isLt (rOf j₁).val
    have hv₂ := clauseSlotVar_lt j₂.isLt (rOf j₂).val
    have hlc₁ := litIdx_range (n := Φ.numVars) (m := Φ.clauses.length) hv₁
      (by omega : 3 * j₁.val + (rOf j₁).val < 3 * Φ.clauses.length)
      (ite_one_zero_lt_two (clauseSlotPol Φ j₁.val (rOf j₁).val))
    have hlc₂ := litIdx_range (n := Φ.numVars) (m := Φ.clauses.length) hv₂
      (by omega : 3 * j₂.val + (rOf j₂).val < 3 * Φ.clauses.length)
      (ite_one_zero_lt_two (clauseSlotPol Φ j₂.val (rOf j₂).val))
    dsimp only [pickTriple] at hx₁ hx₂
    simp only [clauseTriple_def] at hx₁ hx₂
    rcases hx₁ with h1 | h1 | h1 <;> rcases hx₂ with h2 | h2 | h2
    · simp only [clIdx_def] at h1 h2; omega
    · simp only [clIdx_def] at h1 h2; omega
    · omega
    · simp only [clIdx_def] at h1 h2; omega
    · simp only [clIdx_def] at h1 h2; omega
    · omega
    · omega
    · omega
    · simp only [litIdx_def] at h1 h2
      have hb₁ := ite_one_zero_lt_two (clauseSlotPol Φ j₁.val (rOf j₁).val)
      have hb₂ := ite_one_zero_lt_two (clauseSlotPol Φ j₂.val (rOf j₂).val)
      have hpair : Φ.numVars * (3 * j₁.val + (rOf j₁).val) + clauseSlotVar Φ j₁.val (rOf j₁).val =
          Φ.numVars * (3 * j₂.val + (rOf j₂).val) + clauseSlotVar Φ j₂.val (rOf j₂).val := by omega
      have hd := congrArg (· / Φ.numVars) hpair
      rw [Nat.mul_add_div hn, Nat.div_eq_of_lt hv₁, Nat.mul_add_div hn,
        Nat.div_eq_of_lt hv₂, Nat.add_zero, Nat.add_zero] at hd
      have := (rOf j₁).isLt; have := (rOf j₂).isLt; omega
  · exact False.elim (pickTriple_clause_var_disj hm hn hrOf j₁ i₂ c₂ x.val hx₁ hx₂)
  · exact False.elim (pickTriple_clause_gb_disj hn τ rOf j₁ s₂ x.val hx₁ hx₂)
  · exact False.elim (pickTriple_clause_var_disj hm hn hrOf j₂ i₁ c₁ x.val hx₂ hx₁)
  · exact congrArg (Sum.inr ∘ Sum.inl)
      (pickTriple_var_var_inj hm hn τ rOf i₁ i₂ c₁ c₂ x.val hx₁ hx₂)
  · exact False.elim (pickTriple_var_gb_disj hm hn τ rOf i₁ c₁ s₂ x.val hx₁ hx₂)
  · exact False.elim (pickTriple_clause_gb_disj hn τ rOf j₂ s₁ x.val hx₂ hx₁)
  · exact False.elim (pickTriple_var_gb_disj hm hn τ rOf i₂ c₂ s₁ x.val hx₂ hx₁)
  · exact congrArg (Sum.inr ∘ Sum.inr) (pickTriple_gb_gb_inj hn τ rOf s₁ s₂ x.val hx₁ hx₂)

private lemma nonEmptyReduction_complete (Φ : ThreeSATInstance) (hm : 0 < Φ.clauses.length) :
    Φ.IsSatisfiable →
      (⟨18 * (Φ.numVars * Φ.clauses.length), threeSATReductionTriples Φ⟩ :
        ExactThreeCoverInstance).HasExactCover := by
  have hn : 0 < Φ.numVars := numVars_pos_of_clauses_pos hm
  rintro hsat
  obtain ⟨τ, hτ⟩ := ThreeSATInstance.isSatisfiable_iff.mp hsat
  classical
  let rOf : Fin Φ.clauses.length → Fin 3 := fun j ↦
    Classical.choose (exists_slot_of_clause_satisfies j.isLt
      (hτ (Φ.clauses[j.val]'j.isLt) (List.getElem_mem j.isLt)))
  have hrOf : ∀ j : Fin Φ.clauses.length,
      τ ⟨clauseSlotVar Φ j.val (rOf j).val, clauseSlotVar_lt j.isLt (rOf j).val⟩ =
        clauseSlotPol Φ j.val (rOf j).val := fun j ↦
    Classical.choose_spec (exists_slot_of_clause_satisfies j.isLt
      (hτ (Φ.clauses[j.val]'j.isLt) (List.getElem_mem j.isLt)))
  have hpick_mem : ∀ key : CoverKey Φ,
      pickTriple Φ hn τ rOf key ∈ threeSATReductionTriples Φ := by
    rintro (j | ⟨i, k⟩ | s)
    · exact (mem_threeSATReductionTriples_iff Φ hm).mpr
        (Or.inl ⟨j.val, j.isLt, (rOf j).val, (rOf j).isLt, rfl⟩)
    · dsimp only [pickTriple]
      split_ifs
      · exact (mem_threeSATReductionTriples_iff Φ hm).mpr
          (Or.inr (Or.inl ⟨i.val, i.isLt, k.val, k.isLt, Or.inl rfl⟩))
      · exact (mem_threeSATReductionTriples_iff Φ hm).mpr
          (Or.inr (Or.inl ⟨i.val, i.isLt, k.val, k.isLt, Or.inr rfl⟩))
    · exact (mem_threeSATReductionTriples_iff Φ hm).mpr
        (Or.inr (Or.inr ⟨coverU Φ hn τ rOf s, coverU_lt hn τ rOf s, s.val, s.isLt, rfl⟩))
  have hwf_inst : (threeSATToExactThreeCover Φ).IsWellFormed :=
    (threeSATToExactThreeCover_isCanonical Φ).1
  have hpick_wf : ∀ key : CoverKey Φ,
      (pickTriple Φ hn τ rOf key).WellFormed (18 * (Φ.numVars * Φ.clauses.length)) := by
    intro key
    have hm_ne : Φ.clauses.length ≠ 0 := Nat.ne_of_gt hm
    rw [threeSATToExactThreeCover_of_clauses_pos hm_ne,
      ExactThreeCoverInstance.isWellFormed_iff] at hwf_inst
    exact hwf_inst.2 _ (hpick_mem key)
  let N := 18 * (Φ.numVars * Φ.clauses.length)
  let f : CoverKey Φ → Finset (Fin N) := fun key ↦ (pickTriple Φ hn τ rOf key).toFinset N
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ heq
    have hcard : (f k₁).card = 3 := ExactThreeCoverTriple.card_toFinset_of_wellFormed (hpick_wf k₁)
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (f k₁).card)
    have hx₂ : x ∈ f k₂ := heq ▸ hx
    exact pickTriple_key_disj hm hn hrOf k₁ k₂ x hx hx₂
  let C : Finset (Finset (Fin N)) := Finset.univ.image f
  refine ⟨C, (ExactThreeCoverInstance.isExactCover_iff_pairwiseDisjoint_biUnion
    ⟨N, threeSATReductionTriples Φ⟩ C).mpr ⟨?_, ?_, ?_⟩⟩
  · intro S hS
    rcases Finset.mem_image.mp hS with ⟨key, _, rfl⟩
    exact ExactThreeCoverInstance.mem_collection_iff.mpr
      ⟨pickTriple Φ hn τ rOf key, hpick_mem key, rfl⟩
  · rw [Finset.pairwiseDisjoint_iff]
    intro S₁ h₁ S₂ h₂ ⟨x, hx⟩
    rcases Finset.mem_inter.mp hx with ⟨hx₁, hx₂⟩
    rcases Finset.mem_image.mp h₁ with ⟨k₁, _, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨k₂, _, rfl⟩
    rw [pickTriple_key_disj hm hn hrOf k₁ k₂ x hx₁ hx₂]
  · have hpwd : (C : Set (Finset (Fin N))).PairwiseDisjoint id := by
      rw [Finset.pairwiseDisjoint_iff]
      intro S₁ h₁ S₂ h₂ ⟨x, hx⟩
      rcases Finset.mem_inter.mp hx with ⟨hx₁, hx₂⟩
      rcases Finset.mem_image.mp h₁ with ⟨k₁, _, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨k₂, _, rfl⟩
      rw [pickTriple_key_disj hm hn hrOf k₁ k₂ x hx₁ hx₂]
    have hcard_C : C.card = 6 * (Φ.numVars * Φ.clauses.length) := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ]
      simp only [CoverKey, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      have hK := three_n_sub_one_mul_add (m := Φ.clauses.length) hn
      have hc : Φ.numVars * (3 * Φ.clauses.length) = 3 * (Φ.numVars * Φ.clauses.length) := by ring
      omega
    have hcard_each : ∀ S ∈ C, (id S).card = 3 := by
      intro S hS
      rcases Finset.mem_image.mp hS with ⟨key, _, rfl⟩
      exact ExactThreeCoverTriple.card_toFinset_of_wellFormed (hpick_wf key)
    have hcard_union : (C.biUnion id).card = N := by
      rw [Finset.card_biUnion hpwd, Finset.sum_congr rfl fun S hS ↦ hcard_each S hS,
        Finset.sum_const, smul_eq_mul, hcard_C]
      dsimp only [N]; ring
    exact Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by rw [Finset.card_univ, Fintype.card_fin, hcard_union])

/-- Exact soundness and completeness of `threeSATToExactThreeCover` into
`canonicalExactThreeCoverLanguage`. -/
theorem threeSATToExactThreeCover_mem_iff (Φ : ThreeSATInstance) :
    threeSATToExactThreeCover Φ ∈ canonicalExactThreeCoverLanguage ↔ Φ ∈ threeSATLanguage := by
  rw [mem_canonicalExactThreeCoverLanguage_iff, mem_threeSATLanguage_iff]
  constructor
  · rintro ⟨_, hcov⟩
    by_cases hm0 : Φ.clauses.length = 0
    · exact ThreeSATInstance.isSatisfiable_iff.mpr ⟨fun _ ↦ false, fun c hc ↦ by
        have hlen : Φ.clauses = [] := List.eq_nil_of_length_eq_zero hm0
        rw [hlen] at hc; cases hc⟩
    · have hm : 0 < Φ.clauses.length := Nat.pos_of_ne_zero hm0
      rw [threeSATToExactThreeCover_of_clauses_pos hm0] at hcov
      exact nonEmptyReduction_sound Φ hm hcov
  · intro hsat
    refine ⟨threeSATToExactThreeCover_isCanonical Φ, ?_⟩
    by_cases hm0 : Φ.clauses.length = 0
    · rw [threeSATToExactThreeCover_of_clauses_eq_zero hm0]
      exact ⟨∅, Finset.empty_subset _, fun x ↦ Fin.elim0 x⟩
    · have hm : 0 < Φ.clauses.length := Nat.pos_of_ne_zero hm0
      rw [threeSATToExactThreeCover_of_clauses_pos hm0]
      exact nonEmptyReduction_complete Φ hm hsat

/-- Exact soundness and completeness of `threeSATToExactThreeCover` into
`exactThreeCoverLanguage`. -/
theorem threeSATToExactThreeCover_mem_exact_iff (Φ : ThreeSATInstance) :
    threeSATToExactThreeCover Φ ∈ exactThreeCoverLanguage ↔ Φ ∈ threeSATLanguage := by
  rw [← threeSATToExactThreeCover_mem_iff]
  exact ⟨fun h ↦ ⟨threeSATToExactThreeCover_isCanonical Φ, h.2⟩,
    fun h ↦ canonicalExactThreeCoverLanguage_subset h⟩

end Computability
