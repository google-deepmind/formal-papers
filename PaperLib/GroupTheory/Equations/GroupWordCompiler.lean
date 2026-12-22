module

public import PaperLib.GroupTheory.Equations.ConjunctCompiler

/-!
# Syntactic Group Word Compiler for PE-Interpretations

Compiles `GroupEqWord` expressions (`compileGroupLetter`, `compileGroupWord`) and argument word
lists (`compileGroupWordList`) into disjoint-variable group-equation conjuncts, proves their
variable-bound, soundness, and completeness invariants, and establishes their primitive
recursiveness (`primrec_compileGroupWord`, `primrec_compileGroupWordList`).

## Main declarations

- `compileGroupLetter`, `compileGroupWordStep`, `compileGroupWord`, `compileGroupWordList`.
- `compileGroupWord_bound`, `compileGroupWord_forward`, `compileGroupWord_backward`.
- `compileGroupWordList_bound`, `compileGroupWordList_forward`, `compileGroupWordList_backward`.
- `primrec_compileGroupLetter`, `primrec_compileGroupWord`, `primrec_compileGroupWordList`.

## References

* Laura Ciobanu, Albert Garreta, *Group equations with abelian predicates*, arXiv:2204.13946
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Encodable

/-! ### Group Letter, Word, and Argument-List Compilation -/

/-- Compile a single generator or variable letter (possibly inverted) into block-variable conjuncts
using identity block `z` and next free block index `nv`. -/
def compileGroupLetter {ι_H ι_G : Type*}
    (Φ_mul : GroupEqFormula ι_G) (genFormula : ι_H → GroupEqFormula ι_G)
    (z nv : ℕ) (p : (ι_H ⊕ ℕ) × Bool) :
    ℕ × ℕ × List (List ℕ × GroupEqFormula ι_G) :=
  match p.1, p.2 with
  | .inr k, true => (k, nv, [])
  | .inr k, false => (nv, nv + 1, [([nv, k, z], Φ_mul)])
  | .inl a, true => (nv, nv + 1, [([nv], genFormula a)])
  | .inl a, false => (nv + 1, nv + 2, [([nv + 1, nv, z], Φ_mul), ([nv], genFormula a)])

@[simp] lemma compileGroupLetter_inr_true {ι_H ι_G : Type*} (Φ_mul : GroupEqFormula ι_G)
    (genFormula : ι_H → GroupEqFormula ι_G) (z nv k : ℕ) :
    compileGroupLetter Φ_mul genFormula z nv (.inr k, true) = (k, nv, []) := rfl

@[simp] lemma compileGroupLetter_inr_false {ι_H ι_G : Type*} (Φ_mul : GroupEqFormula ι_G)
    (genFormula : ι_H → GroupEqFormula ι_G) (z nv k : ℕ) :
    compileGroupLetter Φ_mul genFormula z nv (.inr k, false) =
      (nv, nv + 1, [([nv, k, z], Φ_mul)]) := rfl

@[simp] lemma compileGroupLetter_inl_true {ι_H ι_G : Type*} (Φ_mul : GroupEqFormula ι_G)
    (genFormula : ι_H → GroupEqFormula ι_G) (z nv : ℕ) (a : ι_H) :
    compileGroupLetter Φ_mul genFormula z nv (.inl a, true) =
      (nv, nv + 1, [([nv], genFormula a)]) := rfl

@[simp] lemma compileGroupLetter_inl_false {ι_H ι_G : Type*} (Φ_mul : GroupEqFormula ι_G)
    (genFormula : ι_H → GroupEqFormula ι_G) (z nv : ℕ) (a : ι_H) :
    compileGroupLetter Φ_mul genFormula z nv (.inl a, false) =
      (nv + 1, nv + 2, [([nv + 1, nv, z], Φ_mul), ([nv], genFormula a)]) := rfl

/-- Single fold step for compiling a `GroupEqWord` letter by letter. -/
def compileGroupWordStep {ι_H ι_G : Type*}
    (Φ_mul : GroupEqFormula ι_G) (genFormula : ι_H → GroupEqFormula ι_G) (z : ℕ)
    (st : ℕ × ℕ × List (List ℕ × GroupEqFormula ι_G)) (p : (ι_H ⊕ ℕ) × Bool) :
    ℕ × ℕ × List (List ℕ × GroupEqFormula ι_G) :=
  let r := compileGroupLetter Φ_mul genFormula z st.2.1 p
  (r.2.1, r.2.1 + 1, ([st.1, r.1, r.2.1], Φ_mul) :: (r.2.2 ++ st.2.2))

/-- Compile a `GroupEqWord` into an output block index, next free block index, and conjuncts. -/
def compileGroupWord {ι_H ι_G : Type*} [Primcodable ι_H]
    (Φ_mul : GroupEqFormula ι_G) (genFormula : ι_H → GroupEqFormula ι_G)
    (z nv : ℕ) (w : GroupEqWord ι_H) : ℕ × ℕ × List (List ℕ × GroupEqFormula ι_G) :=
  w.primToWord.foldl (compileGroupWordStep Φ_mul genFormula z) (z, nv, [])

/-- Variable-index bound invariant for `compileGroupLetter`. -/
lemma compileGroupLetter_bound {ι_H ι_G : Type*}
    (Φ_mul : GroupEqFormula ι_G) (genFormula : ι_H → GroupEqFormula ι_G)
    {z nv B : ℕ} (hz : z < B) (hB : B ≤ nv) (p : (ι_H ⊕ ℕ) × Bool)
    (hp : ∀ k, p.1 = .inr k → k < B) :
    let r := compileGroupLetter Φ_mul genFormula z nv p
    nv ≤ r.2.1 ∧ r.1 < r.2.1 ∧ ∀ c ∈ r.2.2, ∀ u ∈ c.1, u < r.2.1 := by
  rcases p with ⟨a | k, false | true⟩ <;> simp only [compileGroupLetter]
  · refine ⟨by omega, by omega, fun c hc u hu ↦ ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc'
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl <;> omega
    · simp only [List.mem_singleton] at hc'; subst hc'; simp only [List.mem_singleton] at hu; omega
  · refine ⟨by omega, by omega, fun c hc u hu ↦ ?_⟩
    simp only [List.mem_singleton] at hc; subst hc; simp only [List.mem_singleton] at hu; omega
  · have hk := hp k rfl
    refine ⟨by omega, by omega, fun c hc u hu ↦ ?_⟩
    simp only [List.mem_singleton] at hc; subst hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl <;> omega
  · have hk := hp k rfl; exact ⟨le_rfl, by omega, fun _ hc ↦ by cases hc⟩

/-- Variable-index bound invariant for `compileGroupWord`. -/
lemma compileGroupWord_bound {ι_H ι_G : Type*} [Primcodable ι_H]
    (Φ_mul : GroupEqFormula ι_G) (genFormula : ι_H → GroupEqFormula ι_G)
    {z nv B : ℕ} (hz : z < B) (hB : B ≤ nv) (w : GroupEqWord ι_H)
    (hw : ∀ p ∈ w.primToWord, ∀ k, p.1 = .inr k → k < B) :
    let res := compileGroupWord Φ_mul genFormula z nv w
    nv ≤ res.2.1 ∧ res.1 < res.2.1 ∧ ∀ c ∈ res.2.2, ∀ u ∈ c.1, u < res.2.1 := by
  dsimp only [compileGroupWord]
  suffices h : ∀ (L : List ((ι_H ⊕ ℕ) × Bool)) (init : ℕ × ℕ × List (List ℕ × GroupEqFormula ι_G)),
      (∀ p ∈ L, ∀ k, p.1 = .inr k → k < B) → init.1 < init.2.1 → B ≤ init.2.1 →
      (∀ c ∈ init.2.2, ∀ u ∈ c.1, u < init.2.1) →
      let res := L.foldl (compileGroupWordStep Φ_mul genFormula z) init
      init.2.1 ≤ res.2.1 ∧ res.1 < res.2.1 ∧ ∀ c ∈ res.2.2, ∀ u ∈ c.1, u < res.2.1 by
    exact h w.primToWord (z, nv, []) hw (hz.trans_le hB) hB (fun _ hc ↦ by cases hc)
  intro L; induction L with
  | nil => intro init _ h1 _ h3; exact ⟨le_rfl, h1, h3⟩
  | cons p t ih =>
    intro init hL h1 hB' h3
    obtain ⟨hr1, hr2, hr3⟩ := compileGroupLetter_bound Φ_mul genFormula hz hB' p (hL p (by simp))
    have hstep := ih (compileGroupWordStep Φ_mul genFormula z init p)
      (fun q hq ↦ hL q (by simp [hq])) (by dsimp [compileGroupWordStep]; omega)
      (by dsimp [compileGroupWordStep]; omega) (fun c hc u hu ↦ ?_)
    · exact ⟨le_trans (by dsimp [compileGroupWordStep]; omega) hstep.1, hstep.2⟩
    · simp only [compileGroupWordStep, List.mem_cons, List.mem_append] at hc
      rcases hc with rfl | hc' | hc'
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        dsimp only [compileGroupWordStep]
        rcases hu with rfl | rfl | rfl <;> omega
      · dsimp only [compileGroupWordStep]; exact (hr3 c hc' u hu).trans (Nat.lt_succ_self _)
      · dsimp only [compileGroupWordStep]
        exact (h3 c hc' u hu).trans (lt_of_le_of_lt hr1 (Nat.lt_succ_self _))

/-- Forward soundness for `compileGroupLetter`. -/
lemma compileGroupLetter_forward {H G ι_H ι_G : Type*} [Group H] [Group G]
    [Primcodable ι_G] {P_H : Group.Generators H ι_H} {P_G : Group.Generators G ι_G}
    {R_G : List (RelSpec G)} {n : ℕ} {D : Set (Fin n → G)} {φ : D → H}
    {Φ_mul Φ_eq : GroupEqFormula ι_G} {genW : ι_H → Fin n → FreeGroup ι_G}
    {genD : ι_H → Fin n → G} (hgenW : ∀ a j, P_G.lift (genW a j) = genD a j)
    (hgenD : ∀ a, ∃ ha : genD a ∈ D, φ ⟨genD a, ha⟩ = P_H.val a)
    (hΦ_mul : ∀ a : Fin (3 * n) → G, a ∈ interpTuplePred D φ (fun v ↦ v 0 * v 1 = v 2) ↔
      ∃ σ : ℕ → G, (∀ p : Fin (3 * n), σ p.val = a p) ∧ Φ_mul.Satisfies P_G R_G σ)
    (hΦ_eq : ∀ a : Fin (2 * n) → G, a ∈ interpTuplePred D φ (fun v ↦ v 0 = v 1) ↔
      ∃ σ : ℕ → G, (∀ p : Fin (2 * n), σ p.val = a p) ∧ Φ_eq.Satisfies P_G R_G σ)
    {z nv : ℕ} {σ_G : ℕ → G} {σ_H : ℕ → H}
    (hz : ∃ h : (fun j ↦ σ_G (blockVar n z j)) ∈ D, φ ⟨_, h⟩ = 1)
    (p : (ι_H ⊕ ℕ) × Bool)
    (hp : ∀ k, p.1 = .inr k → ∃ hk : (fun j ↦ σ_G (blockVar n k j)) ∈ D, φ ⟨_, hk⟩ = σ_H k)
    (hsat : ConjSat P_G R_G n σ_G
      (compileGroupLetter Φ_mul (fun a ↦ substSecondFormula n (genW a) Φ_eq) z nv p).2.2) :
    ∃ hres : (fun j ↦ σ_G (blockVar n
      (compileGroupLetter Φ_mul (fun a ↦ substSecondFormula n (genW a) Φ_eq) z nv p).1 j)) ∈ D,
      φ ⟨_, hres⟩ = cond p.2 (Sum.elim P_H.val σ_H p.1) (Sum.elim P_H.val σ_H p.1)⁻¹ := by
  rcases p with ⟨a | k, false | true⟩ <;> simp only [compileGroupLetter] at hsat ⊢
  · have h1 := (conjSat_singleton_const (hgenW a) (hgenD a).1 hΦ_eq nv σ_G).mp
      (fun q hq ↦ hsat q (by rw [List.mem_singleton.mp hq]; simp))
    have h2 := (conjSat_singleton_interp hΦ_mul (by rfl : [nv + 1, nv, z].length = 3) σ_G).mp
      (fun q hq ↦ hsat q (by rw [List.mem_singleton.mp hq]; simp))
    obtain ⟨hD2, hmul⟩ := h2
    refine ⟨hD2 0, ?_⟩
    have hmul' : φ ⟨_, hD2 0⟩ * φ ⟨_, hD2 1⟩ = φ ⟨_, hD2 2⟩ := hmul
    rw [show φ ⟨_, hD2 1⟩ = P_H.val a from h1.2.trans (hgenD a).2,
      show φ ⟨_, hD2 2⟩ = 1 from hz.2] at hmul'
    exact eq_inv_of_mul_eq_one_left hmul'
  · obtain ⟨ha, hφ⟩ := (conjSat_singleton_const (hgenW a) (hgenD a).1 hΦ_eq nv σ_G).mp hsat
    exact ⟨ha, hφ.trans (hgenD a).2⟩
  · obtain ⟨hD2, hmul⟩ :=
      (conjSat_singleton_interp hΦ_mul (by rfl : [nv, k, z].length = 3) σ_G).mp hsat
    obtain ⟨hk, hσk⟩ := hp k rfl
    refine ⟨hD2 0, ?_⟩
    have hmul' : φ ⟨_, hD2 0⟩ * φ ⟨_, hD2 1⟩ = φ ⟨_, hD2 2⟩ := hmul
    rw [show φ ⟨_, hD2 1⟩ = σ_H k from hσk, show φ ⟨_, hD2 2⟩ = 1 from hz.2] at hmul'
    exact eq_inv_of_mul_eq_one_left hmul'
  · exact hp k rfl

/-- Forward soundness for `compileGroupWord`. -/
lemma compileGroupWord_forward {H G ι_H ι_G : Type*} [Group H] [Group G]
    [Primcodable ι_H] [Primcodable ι_G] {P_H : Group.Generators H ι_H}
    {P_G : Group.Generators G ι_G} {R_G : List (RelSpec G)} {n : ℕ} {D : Set (Fin n → G)}
    {φ : D → H} {Φ_mul Φ_eq : GroupEqFormula ι_G} {genW : ι_H → Fin n → FreeGroup ι_G}
    {genD : ι_H → Fin n → G} (hgenW : ∀ a j, P_G.lift (genW a j) = genD a j)
    (hgenD : ∀ a, ∃ ha : genD a ∈ D, φ ⟨genD a, ha⟩ = P_H.val a)
    (hΦ_mul : ∀ a : Fin (3 * n) → G, a ∈ interpTuplePred D φ (fun v ↦ v 0 * v 1 = v 2) ↔
      ∃ σ : ℕ → G, (∀ p : Fin (3 * n), σ p.val = a p) ∧ Φ_mul.Satisfies P_G R_G σ)
    (hΦ_eq : ∀ a : Fin (2 * n) → G, a ∈ interpTuplePred D φ (fun v ↦ v 0 = v 1) ↔
      ∃ σ : ℕ → G, (∀ p : Fin (2 * n), σ p.val = a p) ∧ Φ_eq.Satisfies P_G R_G σ)
    {z nv : ℕ} {w : GroupEqWord ι_H} {σ_G : ℕ → G} {σ_H : ℕ → H}
    (hz : ∃ h : (fun j ↦ σ_G (blockVar n z j)) ∈ D, φ ⟨_, h⟩ = 1)
    (hσ_H : ∀ p ∈ w.primToWord, ∀ k, p.1 = .inr k →
      ∃ hk : (fun j ↦ σ_G (blockVar n k j)) ∈ D, φ ⟨_, hk⟩ = σ_H k)
    (hsat : ConjSat P_G R_G n σ_G
      (compileGroupWord Φ_mul (fun a ↦ substSecondFormula n (genW a) Φ_eq) z nv w).2.2) :
    ∃ hres : (fun j ↦ σ_G (blockVar n
      (compileGroupWord Φ_mul (fun a ↦ substSecondFormula n (genW a) Φ_eq) z nv w).1 j)) ∈ D,
      φ ⟨_, hres⟩ = GroupEqWord.eval P_H σ_H w := by
  have heval_w : GroupEqWord.eval P_H σ_H w = (w.primToWord.map fun p ↦ cond p.2
      (Sum.elim P_H.val σ_H p.1) (Sum.elim P_H.val σ_H p.1)⁻¹).prod := by
    conv_lhs => rw [← FreeGroup.mk_primToWord w]
    rw [GroupEqWord.eval_def, FreeGroup.lift_mk]
  rw [heval_w]
  dsimp only [compileGroupWord] at hsat ⊢
  let gf := fun a ↦ substSecondFormula n (genW a) Φ_eq
  suffices h : ∀ (L : List ((ι_H ⊕ ℕ) × Bool)) (cur nv₀ : ℕ)
      (acc : List (List ℕ × GroupEqFormula ι_G)),
      (∀ p ∈ L, ∀ k, p.1 = .inr k →
        ∃ hk : (fun j ↦ σ_G (blockVar n k j)) ∈ D, φ ⟨_, hk⟩ = σ_H k) →
      (fun j ↦ σ_G (blockVar n cur j)) ∈ D →
      ConjSat P_G R_G n σ_G (L.foldl (compileGroupWordStep Φ_mul gf z) (cur, nv₀, acc)).2.2 →
      ∃ hres : (fun j ↦ σ_G (blockVar n
        (L.foldl (compileGroupWordStep Φ_mul gf z) (cur, nv₀, acc)).1 j)) ∈ D,
        ∀ hcur : (fun j ↦ σ_G (blockVar n cur j)) ∈ D,
          φ ⟨_, hres⟩ = φ ⟨_, hcur⟩ * (L.map fun p ↦ cond p.2
            (Sum.elim P_H.val σ_H p.1) (Sum.elim P_H.val σ_H p.1)⁻¹).prod by
    obtain ⟨hres, heq⟩ := h w.primToWord z nv [] hσ_H hz.1 hsat
    exact ⟨hres, by rw [heq hz.1, hz.2, one_mul]⟩
  intro L; induction L with
  | nil => intro cur nv₀ acc _ hcur _; exact ⟨hcur, fun _ ↦ by simp⟩
  | cons p t ih =>
    intro cur nv₀ acc hL hcur hfold
    let r := compileGroupLetter Φ_mul gf z nv₀ p
    have hmem_step : ∀ q ∈ ([cur, r.1, r.2.1], Φ_mul) :: r.2.2,
        q ∈ (t.foldl (compileGroupWordStep Φ_mul gf z)
          (compileGroupWordStep Φ_mul gf z (cur, nv₀, acc) p)).2.2 := by
      have hsub : ∀ (L' : List ((ι_H ⊕ ℕ) × Bool)) (st : ℕ × ℕ × List (List ℕ × GroupEqFormula ι_G))
          q, q ∈ st.2.2 → q ∈ (L'.foldl (compileGroupWordStep Φ_mul gf z) st).2.2 := by
        intro L'; induction L' with
        | nil => intro _ _ hq; exact hq
        | cons _ _ ih' =>
          intro st q hq; exact ih' _ q (by simp [compileGroupWordStep, hq])
      intro q hq; exact hsub t _ q (by simp [compileGroupWordStep, r] at hq ⊢; tauto)
    have hmul_sat : ConjSat P_G R_G n σ_G [([cur, r.1, r.2.1], Φ_mul)] :=
      fun q hq ↦ hfold q (hmem_step q (by simp [List.mem_singleton.mp hq]))
    have hlet_sat : ConjSat P_G R_G n σ_G r.2.2 :=
      fun q hq ↦ hfold q (hmem_step q (by simp [hq]))
    obtain ⟨hD3, hmul⟩ :=
      (conjSat_singleton_interp hΦ_mul (by rfl : [cur, r.1, r.2.1].length = 3) σ_G).mp hmul_sat
    have hr2D : (fun j ↦ σ_G (blockVar n r.2.1 j)) ∈ D := hD3 2
    obtain ⟨hres, heq⟩ := ih r.2.1 (r.2.1 + 1) (([cur, r.1, r.2.1], Φ_mul) :: (r.2.2 ++ acc))
      (fun q hq ↦ hL q (by simp [hq])) hr2D hfold
    obtain ⟨hlet_D, hlet_eq⟩ := compileGroupLetter_forward hgenW hgenD hΦ_mul hΦ_eq hz p
      (hL p (by simp)) hlet_sat
    refine ⟨hres, fun hcur' ↦ ?_⟩
    change φ ⟨_, hres⟩ = _
    rw [heq hr2D]
    have hmul' : φ ⟨_, hcur'⟩ * φ ⟨_, hlet_D⟩ = φ ⟨_, hr2D⟩ := hmul
    rw [← hmul', hlet_eq, List.map_cons, List.prod_cons, mul_assoc]

/-- Backward completeness for `compileGroupLetter`. -/
lemma compileGroupLetter_backward {H G ι_H ι_G : Type*} [Group H] [Group G]
    [Primcodable ι_G] {P_H : Group.Generators H ι_H} {P_G : Group.Generators G ι_G}
    {R_G : List (RelSpec G)} {n : ℕ} {D : Set (Fin n → G)} {φ : D → H}
    (hsurj : Function.Surjective φ) {Φ_mul Φ_eq : GroupEqFormula ι_G}
    {genW : ι_H → Fin n → FreeGroup ι_G} {genD : ι_H → Fin n → G}
    (hgenW : ∀ a j, P_G.lift (genW a j) = genD a j)
    (hgenD : ∀ a, ∃ ha : genD a ∈ D, φ ⟨genD a, ha⟩ = P_H.val a)
    (hΦ_mul : ∀ a : Fin (3 * n) → G, a ∈ interpTuplePred D φ (fun v ↦ v 0 * v 1 = v 2) ↔
      ∃ σ : ℕ → G, (∀ p : Fin (3 * n), σ p.val = a p) ∧ Φ_mul.Satisfies P_G R_G σ)
    (hΦ_eq : ∀ a : Fin (2 * n) → G, a ∈ interpTuplePred D φ (fun v ↦ v 0 = v 1) ↔
      ∃ σ : ℕ → G, (∀ p : Fin (2 * n), σ p.val = a p) ∧ Φ_eq.Satisfies P_G R_G σ)
    {z nv B : ℕ} (hzB : z < B) (hBnv : B ≤ nv) (σ_G : ℕ → G) (σ_H : ℕ → H)
    (hz : ∃ h : (fun j ↦ σ_G (blockVar n z j)) ∈ D, φ ⟨_, h⟩ = 1)
    (p : (ι_H ⊕ ℕ) × Bool)
    (hp : ∀ k, p.1 = .inr k →
      k < B ∧ ∃ hk : (fun j ↦ σ_G (blockVar n k j)) ∈ D, φ ⟨_, hk⟩ = σ_H k) :
    let r := compileGroupLetter Φ_mul (fun a ↦ substSecondFormula n (genW a) Φ_eq) z nv p
    ∃ σ_G' : ℕ → G, (∀ v < nv * n, σ_G' v = σ_G v) ∧
      ConjSat P_G R_G n σ_G' r.2.2 ∧
      ∃ hres : (fun j ↦ σ_G' (blockVar n r.1 j)) ∈ D,
        φ ⟨_, hres⟩ = cond p.2 (Sum.elim P_H.val σ_H p.1) (Sum.elim P_H.val σ_H p.1)⁻¹ := by
  rcases p with ⟨a | k, false | true⟩ <;> simp only [compileGroupLetter]
  · let σ₁ := patchBlock n σ_G nv (genD a)
    obtain ⟨⟨d_inv, hd_inv⟩, hφ_inv⟩ := hsurj (P_H.val a)⁻¹
    let σ₂ := patchBlock n σ₁ (nv + 1) d_inv
    have hσ₂_lt : ∀ v < nv * n, σ₂ v = σ_G v := fun v hv ↦
      (patchBlock_lt σ₁ (nv + 1) d_inv
        (lt_of_lt_of_le hv (Nat.mul_le_mul_right n (by omega)))).trans
        (patchBlock_lt σ_G nv (genD a) hv)
    have hblk_nv : (fun j ↦ σ₂ (blockVar n nv j)) = genD a := by
      ext j; dsimp only [σ₂, σ₁]; rw [patchBlock_ne_block _ (by omega), patchBlock_eq_self]
    have hblk_nv1 : (fun j ↦ σ₂ (blockVar n (nv + 1) j)) = d_inv := by
      ext j; dsimp only [σ₂]; rw [patchBlock_eq_self]
    have hblk_z : (fun j ↦ σ₂ (blockVar n z j)) = (fun j ↦ σ_G (blockVar n z j)) := by
      ext j; exact hσ₂_lt _ (blockVar_lt j (hzB.trans_le hBnv))
    refine ⟨σ₂, hσ₂_lt, fun q hq ↦ ?_, by simpa [hblk_nv1] using hd_inv,
      (congrArg φ (Subtype.ext hblk_nv1)).trans hφ_inv⟩
    rcases List.mem_cons.mp hq with rfl | hq'
    · refine ((conjSat_singleton_interp hΦ_mul (by rfl : [nv + 1, nv, z].length = 3) σ₂).mpr
        ⟨fun i ↦ by fin_cases i <;>
          [simpa [hblk_nv1] using hd_inv; simpa [hblk_nv] using (hgenD a).1;
            simpa [hblk_z] using hz.1], ?_⟩) _ (by simp)
      dsimp only [Fin.isValue, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [(congrArg φ (Subtype.ext hblk_nv1)).trans hφ_inv,
        (congrArg φ (Subtype.ext hblk_nv)).trans (hgenD a).2,
        (congrArg φ (Subtype.ext hblk_z)).trans hz.2, inv_mul_cancel]
    · rw [List.mem_singleton.mp hq']
      exact ((conjSat_singleton_const (hgenW a) (hgenD a).1 hΦ_eq nv σ₂).mpr
        ⟨by simpa [hblk_nv] using (hgenD a).1, congrArg φ (Subtype.ext hblk_nv)⟩) _ (by simp)
  · let σ₁ := patchBlock n σ_G nv (genD a)
    have hσ₁_lt : ∀ v < nv * n, σ₁ v = σ_G v := fun v hv ↦ patchBlock_lt σ_G nv (genD a) hv
    have hblk_nv : (fun j ↦ σ₁ (blockVar n nv j)) = genD a := by
      ext j; dsimp only [σ₁]; rw [patchBlock_eq_self]
    refine ⟨σ₁, hσ₁_lt, ?_, by simpa [hblk_nv] using (hgenD a).1,
      (congrArg φ (Subtype.ext hblk_nv)).trans (hgenD a).2⟩
    exact (conjSat_singleton_const (hgenW a) (hgenD a).1 hΦ_eq nv σ₁).mpr
      ⟨by simpa [hblk_nv] using (hgenD a).1, congrArg φ (Subtype.ext hblk_nv)⟩
  · obtain ⟨hkB, hkD, hφk⟩ := hp k rfl
    obtain ⟨⟨d_inv, hd_inv⟩, hφ_inv⟩ := hsurj (σ_H k)⁻¹
    let σ₁ := patchBlock n σ_G nv d_inv
    have hσ₁_lt : ∀ v < nv * n, σ₁ v = σ_G v := fun v hv ↦ patchBlock_lt σ_G nv d_inv hv
    have hblk_nv : (fun j ↦ σ₁ (blockVar n nv j)) = d_inv := by
      ext j; dsimp only [σ₁]; rw [patchBlock_eq_self]
    have hblk_k : (fun j ↦ σ₁ (blockVar n k j)) = (fun j ↦ σ_G (blockVar n k j)) := by
      ext j; exact hσ₁_lt _ (blockVar_lt j (hkB.trans_le hBnv))
    have hblk_z : (fun j ↦ σ₁ (blockVar n z j)) = (fun j ↦ σ_G (blockVar n z j)) := by
      ext j; exact hσ₁_lt _ (blockVar_lt j (hzB.trans_le hBnv))
    refine ⟨σ₁, hσ₁_lt, ?_, by simpa [hblk_nv] using hd_inv,
      (congrArg φ (Subtype.ext hblk_nv)).trans hφ_inv⟩
    refine (conjSat_singleton_interp hΦ_mul (by rfl : [nv, k, z].length = 3) σ₁).mpr
      ⟨fun i ↦ by fin_cases i <;> [simpa [hblk_nv] using hd_inv; simpa [hblk_k] using hkD;
        simpa [hblk_z] using hz.1], ?_⟩
    dsimp only [Fin.isValue, List.getElem_cons_zero, List.getElem_cons_succ]
    rw [(congrArg φ (Subtype.ext hblk_nv)).trans hφ_inv,
      (congrArg φ (Subtype.ext hblk_k)).trans hφk,
      (congrArg φ (Subtype.ext hblk_z)).trans hz.2, inv_mul_cancel]
  · obtain ⟨_, hkD, hφk⟩ := hp k rfl
    exact ⟨σ_G, (fun _ _ ↦ rfl), (fun _ hq ↦ by cases hq), hkD, hφk⟩

/-- Backward completeness for `compileGroupWord`. -/
lemma compileGroupWord_backward {H G ι_H ι_G : Type*} [Group H] [Group G]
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
    {z nv B : ℕ} (hzB : z < B) (hBnv : B ≤ nv) (w : GroupEqWord ι_H) (σ_G : ℕ → G) (σ_H : ℕ → H)
    (hz : ∃ h : (fun j ↦ σ_G (blockVar n z j)) ∈ D, φ ⟨_, h⟩ = 1)
    (hσ_H : ∀ p ∈ w.primToWord, ∀ k, p.1 = .inr k →
      k < B ∧ ∃ hk : (fun j ↦ σ_G (blockVar n k j)) ∈ D, φ ⟨_, hk⟩ = σ_H k) :
    let res := compileGroupWord Φ_mul (fun a ↦ substSecondFormula n (genW a) Φ_eq) z nv w
    ∃ σ_G' : ℕ → G, (∀ v < nv * n, σ_G' v = σ_G v) ∧
      ConjSat P_G R_G n σ_G' res.2.2 ∧
      ∃ hres : (fun j ↦ σ_G' (blockVar n res.1 j)) ∈ D,
        φ ⟨_, hres⟩ = GroupEqWord.eval P_H σ_H w := by
  have heval_w : GroupEqWord.eval P_H σ_H w = (w.primToWord.map fun p ↦ cond p.2
      (Sum.elim P_H.val σ_H p.1) (Sum.elim P_H.val σ_H p.1)⁻¹).prod := by
    conv_lhs => rw [← FreeGroup.mk_primToWord w]
    rw [GroupEqWord.eval_def, FreeGroup.lift_mk]
  rw [heval_w]
  dsimp only [compileGroupWord]
  let gf := fun a ↦ substSecondFormula n (genW a) Φ_eq
  suffices h : ∀ (L : List ((ι_H ⊕ ℕ) × Bool)) (cur nv₀ : ℕ)
      (acc : List (List ℕ × GroupEqFormula ι_G)) (σ₀ : ℕ → G),
      (∀ p ∈ L, ∀ k, p.1 = .inr k →
        k < B ∧ ∃ hk : (fun j ↦ σ₀ (blockVar n k j)) ∈ D, φ ⟨_, hk⟩ = σ_H k) →
      cur < nv₀ → B ≤ nv₀ →
      (∀ c ∈ acc, ∀ u ∈ c.1, u < nv₀) →
      (∃ hz₀ : (fun j ↦ σ₀ (blockVar n z j)) ∈ D, φ ⟨_, hz₀⟩ = 1) →
      ConjSat P_G R_G n σ₀ acc →
      ∀ hcur₀ : (fun j ↦ σ₀ (blockVar n cur j)) ∈ D,
      let res := L.foldl (compileGroupWordStep Φ_mul gf z) (cur, nv₀, acc)
      ∃ σ' : ℕ → G, (∀ v < nv₀ * n, σ' v = σ₀ v) ∧
        ConjSat P_G R_G n σ' res.2.2 ∧
        ∃ hres : (fun j ↦ σ' (blockVar n res.1 j)) ∈ D,
          φ ⟨_, hres⟩ = φ ⟨_, hcur₀⟩ * (L.map fun p ↦ cond p.2
            (Sum.elim P_H.val σ_H p.1) (Sum.elim P_H.val σ_H p.1)⁻¹).prod by
    obtain ⟨σ', hlt, hsat, hres, heq⟩ :=
      h w.primToWord z nv [] σ_G hσ_H (hzB.trans_le hBnv) hBnv (fun _ hc ↦ by cases hc)
        hz (fun _ hc ↦ by cases hc) hz.1
    exact ⟨σ', hlt, hsat, hres, by rw [heq, hz.2, one_mul]⟩
  intro L; induction L with
  | nil =>
    intro cur nv₀ acc σ₀ _ _ _ _ _ hacc hcur₀
    exact ⟨σ₀, (fun _ _ ↦ rfl), hacc, hcur₀, by simp⟩
  | cons p t ih =>
    intro cur nv₀ acc σ₀ hL hcur hBnv₀ hacc_b hz₀ hacc hcur₀
    let r := compileGroupLetter Φ_mul gf z nv₀ p
    have ⟨hr1, hr2, hr3⟩ : nv₀ ≤ r.2.1 ∧ r.1 < r.2.1 ∧ ∀ c ∈ r.2.2, ∀ u ∈ c.1, u < r.2.1 :=
      compileGroupLetter_bound Φ_mul gf hzB hBnv₀ p (fun k hk ↦ (hL p (by simp) k hk).1)
    obtain ⟨σ₁, hσ₁_lt, hlet_sat, hlet_D, hlet_eq⟩ := compileGroupLetter_backward hsurj hgenW hgenD
      hΦ_mul hΦ_eq hzB hBnv₀ σ₀ σ_H hz₀ p (hL p (by simp))
    let prodVal : H := φ ⟨_, hcur₀⟩ *
      cond p.2 (Sum.elim P_H.val σ_H p.1) (Sum.elim P_H.val σ_H p.1)⁻¹
    obtain ⟨⟨d_prod, hd_prod⟩, hφ_prod⟩ := hsurj prodVal
    let σ₂ := patchBlock n σ₁ r.2.1 d_prod
    have hσ₂_lt : ∀ v < r.2.1 * n, σ₂ v = σ₁ v := fun v hv ↦ patchBlock_lt σ₁ r.2.1 d_prod hv
    have hσ₂_nv₀ : ∀ v < nv₀ * n, σ₂ v = σ₀ v := fun v hv ↦
      (hσ₂_lt v (lt_of_lt_of_le hv (Nat.mul_le_mul_right n hr1))).trans (hσ₁_lt v hv)
    have hblk_cur : (fun j ↦ σ₂ (blockVar n cur j)) = (fun j ↦ σ₀ (blockVar n cur j)) := by
      ext j; exact hσ₂_nv₀ _ (blockVar_lt j hcur)
    have hblk_r1 : (fun j ↦ σ₂ (blockVar n r.1 j)) = (fun j ↦ σ₁ (blockVar n r.1 j)) := by
      ext j; exact hσ₂_lt _ (blockVar_lt j hr2)
    have hblk_r2 : (fun j ↦ σ₂ (blockVar n r.2.1 j)) = d_prod := by
      ext j; dsimp only [σ₂]; rw [patchBlock_eq_self]
    have hmul_sat : ConjSat P_G R_G n σ₂ [([cur, r.1, r.2.1], Φ_mul)] := by
      refine (conjSat_singleton_interp hΦ_mul (by rfl : [cur, r.1, r.2.1].length = 3) σ₂).mpr
        ⟨fun i ↦ by
          fin_cases i <;>
            [simpa [hblk_cur] using hcur₀; simpa [hblk_r1] using hlet_D;
              simpa [hblk_r2] using hd_prod], ?_⟩
      dsimp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        List.getElem_cons_zero, List.getElem_cons_succ]
      have h0 : φ ⟨fun j ↦ σ₂ (blockVar n cur j), by simpa [hblk_cur] using hcur₀⟩ =
          φ ⟨_, hcur₀⟩ := congrArg φ (Subtype.ext hblk_cur)
      have h1 : φ ⟨fun j ↦ σ₂ (blockVar n r.1 j), by simpa [hblk_r1] using hlet_D⟩ =
          φ ⟨_, hlet_D⟩ := congrArg φ (Subtype.ext hblk_r1)
      have h2 : φ ⟨fun j ↦ σ₂ (blockVar n r.2.1 j), by simpa [hblk_r2] using hd_prod⟩ =
          φ ⟨_, hd_prod⟩ := congrArg φ (Subtype.ext hblk_r2)
      rw [h0, h1.trans hlet_eq, h2.trans hφ_prod]
    have hstep_sat :
        ConjSat P_G R_G n σ₂ (compileGroupWordStep Φ_mul gf z (cur, nv₀, acc) p).2.2 := by
      intro q hq
      simp only [compileGroupWordStep, List.mem_cons, List.mem_append] at hq
      rcases hq with rfl | hq' | hq'
      · exact hmul_sat _ (by simp [r])
      · exact conjSat_congr_lt P_G R_G (fun v hv ↦ (hσ₂_lt v hv).symm) hr3 hlet_sat _ hq'
      · exact conjSat_congr_lt P_G R_G (fun v hv ↦ (hσ₂_nv₀ v hv).symm) hacc_b hacc _ hq'
    have hstep_b : ∀ c ∈ (compileGroupWordStep Φ_mul gf z (cur, nv₀, acc) p).2.2,
        ∀ u ∈ c.1, u < r.2.1 + 1 := by
      intro c hc u hu
      simp only [compileGroupWordStep, List.mem_cons, List.mem_append] at hc
      rcases hc with rfl | hc' | hc'
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        dsimp only [r] at hr1 hr2 ⊢
        rcases hu with rfl | rfl | rfl <;> omega
      · exact (hr3 c hc' u hu).trans (Nat.lt_succ_self _)
      · exact (hacc_b c hc' u hu).trans (lt_of_le_of_lt hr1 (Nat.lt_succ_self _))
    have htL : ∀ q ∈ t, ∀ k, q.1 = .inr k →
        k < B ∧ ∃ hk : (fun j ↦ σ₂ (blockVar n k j)) ∈ D, φ ⟨_, hk⟩ = σ_H k := by
      intro q hq k hk
      obtain ⟨hkB, hkD, hφk⟩ := hL q (by simp [hq]) k hk
      have hblk_k : (fun j ↦ σ₂ (blockVar n k j)) = (fun j ↦ σ₀ (blockVar n k j)) := by
        ext j; exact hσ₂_nv₀ _ (blockVar_lt j (hkB.trans_le hBnv₀))
      exact ⟨hkB, by simpa [hblk_k] using hkD, (congrArg φ (Subtype.ext hblk_k)).trans hφk⟩
    have hz₂ : ∃ h : (fun j ↦ σ₂ (blockVar n z j)) ∈ D, φ ⟨_, h⟩ = 1 := by
      have hblk_z : (fun j ↦ σ₂ (blockVar n z j)) = (fun j ↦ σ₀ (blockVar n z j)) := by
        ext j; exact hσ₂_nv₀ _ (blockVar_lt j (hzB.trans_le hBnv₀))
      exact ⟨by simpa [hblk_z] using hz₀.1, (congrArg φ (Subtype.ext hblk_z)).trans hz₀.2⟩
    have hB_r : B ≤ r.2.1 + 1 := hBnv₀.trans (hr1.trans (Nat.le_succ _))
    have hnv_r : nv₀ ≤ r.2.1 + 1 := hr1.trans (Nat.le_succ _)
    obtain ⟨σ', hσ'_lt, hσ'_sat, hres, heq⟩ := ih r.2.1 (r.2.1 + 1) _ σ₂ htL (Nat.lt_succ_self _)
      hB_r hstep_b hz₂ hstep_sat (by simpa [hblk_r2] using hd_prod)
    refine ⟨σ', fun v hv ↦ (hσ'_lt v (lt_of_lt_of_le hv
      (Nat.mul_le_mul_right n hnv_r))).trans (hσ₂_nv₀ v hv), hσ'_sat, hres, ?_⟩
    change φ ⟨_, hres⟩ = _
    rw [heq, (congrArg φ (Subtype.ext hblk_r2)).trans hφ_prod]
    simp [prodVal, mul_assoc]

/-- Block equality on `u < nv` when two valuations agree below `nv * n`. -/
lemma block_congr_lt {G : Type*} {n nv u : ℕ} {σ₁ σ₂ : ℕ → G}
    (h : ∀ v < nv * n, σ₁ v = σ₂ v) (hu : u < nv) :
    (fun j : Fin n ↦ σ₁ (blockVar n u j)) = (fun j : Fin n ↦ σ₂ (blockVar n u j)) := by
  ext j; exact h _ (blockVar_lt j hu)

/-- Compile a list of argument `GroupEqWord`s into output block indices, next free block index,
and conjuncts. -/
def compileGroupWordList {ι_H ι_G : Type*} [Primcodable ι_H]
    (Φ_mul : GroupEqFormula ι_G) (genFormula : ι_H → GroupEqFormula ι_G)
    (z nv : ℕ) (args : List (GroupEqWord ι_H)) :
    List ℕ × ℕ × List (List ℕ × GroupEqFormula ι_G) :=
  args.foldr (fun w (st : List ℕ × ℕ × List (List ℕ × GroupEqFormula ι_G)) ↦
    let r := compileGroupWord Φ_mul genFormula z st.2.1 w
    (r.1 :: st.1, r.2.1, r.2.2 ++ st.2.2)) ([], nv, [])

@[simp] lemma compileGroupWordList_nil {ι_H ι_G : Type*} [Primcodable ι_H]
    (Φ_mul : GroupEqFormula ι_G) (genFormula : ι_H → GroupEqFormula ι_G) (z nv : ℕ) :
    compileGroupWordList Φ_mul genFormula z nv [] = ([], nv, []) := rfl

@[simp] lemma compileGroupWordList_cons {ι_H ι_G : Type*} [Primcodable ι_H]
    (Φ_mul : GroupEqFormula ι_G) (genFormula : ι_H → GroupEqFormula ι_G) (z nv : ℕ)
    (w : GroupEqWord ι_H) (ws : List (GroupEqWord ι_H)) :
    compileGroupWordList Φ_mul genFormula z nv (w :: ws) =
      let st := compileGroupWordList Φ_mul genFormula z nv ws
      let r := compileGroupWord Φ_mul genFormula z st.2.1 w
      (r.1 :: st.1, r.2.1, r.2.2 ++ st.2.2) := rfl

/-- Variable-index bound invariant for `compileGroupWordList`. -/
lemma compileGroupWordList_bound {ι_H ι_G : Type*} [Primcodable ι_H]
    (Φ_mul : GroupEqFormula ι_G) (genFormula : ι_H → GroupEqFormula ι_G)
    {z nv B : ℕ} (hz : z < B) (hB : B ≤ nv) (args : List (GroupEqWord ι_H))
    (hargs : ∀ w ∈ args, ∀ p ∈ w.primToWord, ∀ k, p.1 = .inr k → k < B) :
    let res := compileGroupWordList Φ_mul genFormula z nv args
    res.1.length = args.length ∧ nv ≤ res.2.1 ∧
      (∀ u ∈ res.1, u < res.2.1) ∧ ∀ c ∈ res.2.2, ∀ u ∈ c.1, u < res.2.1 := by
  induction args with
  | nil => exact ⟨rfl, le_rfl, (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩
  | cons w ws ih =>
    obtain ⟨hlen, hnv, hus, hcs⟩ := ih (fun w' hw' ↦ hargs w' (by simp [hw']))
    obtain ⟨hr1, hr2, hr3⟩ := compileGroupWord_bound Φ_mul genFormula hz (hB.trans hnv) w
      (hargs w (by simp))
    refine ⟨congrArg (· + 1) hlen, hnv.trans hr1, fun u hu ↦ ?_, fun c hc u hu ↦ ?_⟩
    · simp only [compileGroupWordList, List.foldr_cons, List.mem_cons] at hu
      rcases hu with rfl | hu'
      · exact hr2
      · exact (hus u hu').trans_le hr1
    · simp only [compileGroupWordList, List.foldr_cons, List.mem_append] at hc
      rcases hc with hc' | hc'
      · exact hr3 c hc' u hu
      · exact (hcs c hc' u hu).trans_le hr1

/-- Forward soundness for `compileGroupWordList`. -/
lemma compileGroupWordList_forward {H G ι_H ι_G : Type*} [Group H] [Group G]
    [Primcodable ι_H] [Primcodable ι_G] {P_H : Group.Generators H ι_H}
    {P_G : Group.Generators G ι_G} {R_G : List (RelSpec G)} {n : ℕ} {D : Set (Fin n → G)}
    {φ : D → H} {Φ_mul Φ_eq : GroupEqFormula ι_G} {genW : ι_H → Fin n → FreeGroup ι_G}
    {genD : ι_H → Fin n → G} (hgenW : ∀ a j, P_G.lift (genW a j) = genD a j)
    (hgenD : ∀ a, ∃ ha : genD a ∈ D, φ ⟨genD a, ha⟩ = P_H.val a)
    (hΦ_mul : ∀ a : Fin (3 * n) → G, a ∈ interpTuplePred D φ (fun v ↦ v 0 * v 1 = v 2) ↔
      ∃ σ : ℕ → G, (∀ p : Fin (3 * n), σ p.val = a p) ∧ Φ_mul.Satisfies P_G R_G σ)
    (hΦ_eq : ∀ a : Fin (2 * n) → G, a ∈ interpTuplePred D φ (fun v ↦ v 0 = v 1) ↔
      ∃ σ : ℕ → G, (∀ p : Fin (2 * n), σ p.val = a p) ∧ Φ_eq.Satisfies P_G R_G σ)
    {z nv : ℕ} {args : List (GroupEqWord ι_H)} {σ_G : ℕ → G} {σ_H : ℕ → H}
    (hz : ∃ h : (fun j ↦ σ_G (blockVar n z j)) ∈ D, φ ⟨_, h⟩ = 1)
    (hσ_H : ∀ w ∈ args, ∀ p ∈ w.primToWord, ∀ k, p.1 = .inr k →
      ∃ hk : (fun j ↦ σ_G (blockVar n k j)) ∈ D, φ ⟨_, hk⟩ = σ_H k)
    (hsat : ConjSat P_G R_G n σ_G
      (compileGroupWordList Φ_mul (fun a ↦ substSecondFormula n (genW a) Φ_eq) z nv args).2.2) :
    List.Forall₂ (fun u w ↦ ∃ hu : (fun j ↦ σ_G (blockVar n u j)) ∈ D,
        φ ⟨_, hu⟩ = GroupEqWord.eval P_H σ_H w)
      (compileGroupWordList Φ_mul
        (fun a ↦ substSecondFormula n (genW a) Φ_eq) z nv args).1 args := by
  induction args with
  | nil => exact List.Forall₂.nil
  | cons w ws ih =>
    simp only [compileGroupWordList, List.foldr_cons] at hsat ⊢
    refine List.Forall₂.cons ?_ (ih (fun w' hw' ↦ hσ_H w' (by simp [hw']))
      (fun q hq ↦ hsat q (List.mem_append.mpr (Or.inr hq))))
    exact compileGroupWord_forward hgenW hgenD hΦ_mul hΦ_eq hz (hσ_H w (by simp))
      (fun q hq ↦ hsat q (List.mem_append.mpr (Or.inl hq)))

/-- Transport a `List.Forall₂` block-evaluation invariant across a valuation agreeing below
`nv * n`. -/
lemma forall₂_block_congr_lt {H G ι_H : Type*} [Group H] {P_H : Group.Generators H ι_H}
    {n nv : ℕ} {D : Set (Fin n → G)} {φ : D → H} {σ₁ σ₂ : ℕ → G} {σ_H : ℕ → H}
    (h : ∀ v < nv * n, σ₂ v = σ₁ v) :
    ∀ {us : List ℕ} {ws : List (GroupEqWord ι_H)},
      (∀ u ∈ us, u < nv) →
      List.Forall₂ (fun u w ↦ ∃ hu : (fun j ↦ σ₁ (blockVar n u j)) ∈ D,
        φ ⟨_, hu⟩ = GroupEqWord.eval P_H σ_H w) us ws →
      List.Forall₂ (fun u w ↦ ∃ hu : (fun j ↦ σ₂ (blockVar n u j)) ∈ D,
        φ ⟨_, hu⟩ = GroupEqWord.eval P_H σ_H w) us ws := by
  intro us ws hus hfor
  induction hfor with
  | nil => exact List.Forall₂.nil
  | cons hhd _ ih =>
    obtain ⟨huD, hu_eq⟩ := hhd
    have hblk := block_congr_lt h (hus _ List.mem_cons_self)
    exact List.Forall₂.cons ⟨by simpa [hblk] using huD,
        (congrArg φ (Subtype.ext hblk)).trans hu_eq⟩
      (ih (fun u hu ↦ hus u (by simp [hu])))

/-- Backward completeness for `compileGroupWordList`. -/
lemma compileGroupWordList_backward {H G ι_H ι_G : Type*} [Group H] [Group G]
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
    {z nv B : ℕ} (hzB : z < B) (hBnv : B ≤ nv) (args : List (GroupEqWord ι_H))
    (σ_G : ℕ → G) (σ_H : ℕ → H)
    (hz : ∃ h : (fun j ↦ σ_G (blockVar n z j)) ∈ D, φ ⟨_, h⟩ = 1)
    (hσ_H : ∀ w ∈ args, ∀ p ∈ w.primToWord, ∀ k, p.1 = .inr k →
      k < B ∧ ∃ hk : (fun j ↦ σ_G (blockVar n k j)) ∈ D, φ ⟨_, hk⟩ = σ_H k) :
    let res := compileGroupWordList Φ_mul (fun a ↦ substSecondFormula n (genW a) Φ_eq) z nv args
    ∃ σ_G' : ℕ → G, (∀ v < nv * n, σ_G' v = σ_G v) ∧ ConjSat P_G R_G n σ_G' res.2.2 ∧
      List.Forall₂ (fun u w ↦ ∃ hu : (fun j ↦ σ_G' (blockVar n u j)) ∈ D,
        φ ⟨_, hu⟩ = GroupEqWord.eval P_H σ_H w) res.1 args := by
  let gf := fun a ↦ substSecondFormula n (genW a) Φ_eq
  induction args with
  | nil => exact ⟨σ_G, (fun _ _ ↦ rfl), (fun _ h ↦ by cases h), List.Forall₂.nil⟩
  | cons w ws ih =>
    obtain ⟨σ₁, hσ₁_lt, hws_sat, hws_for⟩ := ih (fun w' hw' ↦ hσ_H w' (by simp [hw']))
    obtain ⟨_, hnv, hus, hcs⟩ := compileGroupWordList_bound Φ_mul gf hzB hBnv ws
      (fun w' hw' p hp k hk ↦ (hσ_H w' (by simp [hw']) p hp k hk).1)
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
    refine ⟨σ₂, fun v hv ↦ (hσ₂_lt v (lt_of_lt_of_le hv (Nat.mul_le_mul_right n hnv))).trans
      (hσ₁_lt v hv), ?_,
      List.Forall₂.cons ⟨hw_D, hw_eq⟩ (forall₂_block_congr_lt hσ₂_lt hus hws_for)⟩
    intro q hq; simp only [compileGroupWordList, List.foldr_cons, List.mem_append] at hq
    rcases hq with hq' | hq'
    · exact hw_sat q hq'
    · exact conjSat_congr_lt P_G R_G (fun v hv ↦ (hσ₂_lt v hv).symm) hcs hws_sat q hq'

/-- Primitive recursiveness of `compileGroupLetter`. -/
lemma primrec_compileGroupLetter {ι_H ι_G : Type*} [Finite ι_H] [Primcodable ι_H]
    [Primcodable ι_G] (Φ_mul : GroupEqFormula ι_G) (genFormula : ι_H → GroupEqFormula ι_G) :
    Primrec₂ fun (znv : ℕ × ℕ) (p : (ι_H ⊕ ℕ) × Bool) ↦
      compileGroupLetter Φ_mul genFormula znv.1 znv.2 p := by
  have hgen : Primrec genFormula := primrec_of_finite genFormula
  let nilN : List ℕ := []
  let nilCs : List (List ℕ × GroupEqFormula ι_G) := []
  have hinl : Primrec₂ fun (st : ℕ × ℕ × Bool) (a : ι_H) ↦
      if st.2.2 then (st.2.1, st.2.1 + 1, [([st.2.1], genFormula a)])
      else (st.2.1 + 1, st.2.1 + 2,
        [([st.2.1 + 1, st.2.1, st.1], Φ_mul), ([st.2.1], genFormula a)]) := by
    let p_z : Primrec fun q : (ℕ × ℕ × Bool) × ι_H ↦ q.1.1 := Primrec.fst.comp Primrec.fst
    let p_nv : Primrec fun q : (ℕ × ℕ × Bool) × ι_H ↦ q.1.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have hcond : Primrec fun q : (ℕ × ℕ × Bool) × ι_H ↦ cond q.1.2.2
        (q.1.2.1, q.1.2.1 + 1, [([q.1.2.1], genFormula q.2)])
        (q.1.2.1 + 1, q.1.2.1 + 2,
          [([q.1.2.1 + 1, q.1.2.1, q.1.1], Φ_mul), ([q.1.2.1], genFormula q.2)]) :=
      Primrec.cond (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (p_nv.pair ((Primrec.succ.comp p_nv).pair (Primrec.list_cons.comp
          ((Primrec.list_cons.comp p_nv (Primrec.const nilN)).pair (hgen.comp Primrec.snd))
          (Primrec.const nilCs))))
        ((Primrec.succ.comp p_nv).pair ((Primrec.nat_add.comp p_nv (Primrec.const 2)).pair
          (Primrec.list_cons.comp
            ((Primrec.list_cons.comp (Primrec.succ.comp p_nv)
              (Primrec.list_cons.comp p_nv (Primrec.list_cons.comp p_z (Primrec.const nilN)))).pair
              (Primrec.const Φ_mul))
            (Primrec.list_cons.comp
              ((Primrec.list_cons.comp p_nv (Primrec.const nilN)).pair (hgen.comp Primrec.snd))
              (Primrec.const nilCs)))))
    exact Primrec₂.mk <| hcond.of_eq fun q ↦ by rcases q with ⟨⟨_, _, b⟩, _⟩; cases b <;> rfl
  have hinr : Primrec₂ fun (st : ℕ × ℕ × Bool) (k : ℕ) ↦
      if st.2.2 then (k, st.2.1, nilCs)
      else (st.2.1, st.2.1 + 1, [([st.2.1, k, st.1], Φ_mul)]) := by
    let p_z : Primrec fun q : (ℕ × ℕ × Bool) × ℕ ↦ q.1.1 := Primrec.fst.comp Primrec.fst
    let p_nv : Primrec fun q : (ℕ × ℕ × Bool) × ℕ ↦ q.1.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have hcond : Primrec fun q : (ℕ × ℕ × Bool) × ℕ ↦ cond q.1.2.2
        (q.2, q.1.2.1, nilCs)
        (q.1.2.1, q.1.2.1 + 1, [([q.1.2.1, q.2, q.1.1], Φ_mul)]) :=
      Primrec.cond (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.snd.pair (p_nv.pair (Primrec.const nilCs)))
        (p_nv.pair ((Primrec.succ.comp p_nv).pair (Primrec.list_cons.comp
          ((Primrec.list_cons.comp p_nv (Primrec.list_cons.comp Primrec.snd
            (Primrec.list_cons.comp p_z (Primrec.const nilN)))).pair (Primrec.const Φ_mul))
          (Primrec.const nilCs))))
    exact Primrec₂.mk <| hcond.of_eq fun q ↦ by rcases q with ⟨⟨_, _, b⟩, _⟩; cases b <;> rfl
  let st3 : Primrec fun q : (ℕ × ℕ) × ((ι_H ⊕ ℕ) × Bool) ↦ (q.1.1, q.1.2, q.2.2) :=
    (Primrec.fst.comp Primrec.fst).pair ((Primrec.snd.comp Primrec.fst).pair
      (Primrec.snd.comp Primrec.snd))
  have hsum : Primrec fun q : (ℕ × ℕ) × ((ι_H ⊕ ℕ) × Bool) ↦
      q.2.1.elim (fun a ↦ if q.2.2 then (q.1.2, q.1.2 + 1, [([q.1.2], genFormula a)])
        else (q.1.2 + 1, q.1.2 + 2,
          [([q.1.2 + 1, q.1.2, q.1.1], Φ_mul), ([q.1.2], genFormula a)]))
        (fun k ↦ if q.2.2 then (k, q.1.2, nilCs)
        else (q.1.2, q.1.2 + 1, [([q.1.2, k, q.1.1], Φ_mul)])) :=
    Primrec.sumCasesOn (Primrec.fst.comp Primrec.snd)
      (Primrec₂.mk <| Primrec.comp hinl ((st3.comp Primrec.fst).pair Primrec.snd))
      (Primrec₂.mk <| Primrec.comp hinr ((st3.comp Primrec.fst).pair Primrec.snd))
  refine Primrec₂.mk <| hsum.of_eq fun q ↦ ?_
  rcases q with ⟨⟨z₀, nv₀⟩, ⟨a | k, b⟩⟩ <;> cases b <;> rfl

/-- Primitive recursiveness of `compileGroupWord`. -/
lemma primrec_compileGroupWord {ι_H ι_G : Type*} [Finite ι_H] [Primcodable ι_H]
    [Primcodable ι_G] (Φ_mul : GroupEqFormula ι_G) (genFormula : ι_H → GroupEqFormula ι_G) :
    Primrec₂ fun (znv : ℕ × ℕ) (w : GroupEqWord ι_H) ↦
      compileGroupWord Φ_mul genFormula znv.1 znv.2 w := by
  have hlet := primrec_compileGroupLetter Φ_mul genFormula
  let nilN : List ℕ := []
  let nilCs : List (List ℕ × GroupEqFormula ι_G) := []
  have hstep : Primrec₂ fun (zst : ℕ × (ℕ × ℕ × List (List ℕ × GroupEqFormula ι_G)))
      (p : (ι_H ⊕ ℕ) × Bool) ↦ compileGroupWordStep Φ_mul genFormula zst.1 zst.2 p :=
    Primrec₂.mk <|
      let r := Primrec.comp hlet
        ((Primrec.pair (Primrec.fst.comp Primrec.fst)
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))).pair Primrec.snd)
      (Primrec.fst.comp (Primrec.snd.comp r)).pair
        ((Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp r))).pair
          (Primrec.list_cons.comp
            ((Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
              (Primrec.list_cons.comp (Primrec.fst.comp r)
                (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp r))
                  (Primrec.const nilN)))).pair (Primrec.const Φ_mul))
            (Primrec.list_append.comp (Primrec.snd.comp (Primrec.snd.comp r))
              (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))))
  have hfoldStep : Primrec₂ fun (a : (ℕ × ℕ) × GroupEqWord ι_H)
      (sb : (ℕ × ℕ × List (List ℕ × GroupEqFormula ι_G)) × ((ι_H ⊕ ℕ) × Bool)) ↦
      compileGroupWordStep Φ_mul genFormula a.1.1 sb.1 sb.2 :=
    Primrec₂.mk <| Primrec.comp hstep
      ((Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.fst.comp Primrec.snd)).pair (Primrec.snd.comp Primrec.snd))
  exact Primrec₂.mk <| Primrec.list_foldl (FreeGroup.primrec_primToWord.comp Primrec.snd)
    (Primrec.pair (Primrec.fst.comp Primrec.fst)
      (Primrec.pair (Primrec.snd.comp Primrec.fst) (Primrec.const nilCs)))
    hfoldStep

/-- Primitive recursiveness of `compileGroupWordList`. -/
lemma primrec_compileGroupWordList {ι_H ι_G : Type*} [Finite ι_H] [Primcodable ι_H]
    [Primcodable ι_G] (Φ_mul : GroupEqFormula ι_G) (genFormula : ι_H → GroupEqFormula ι_G) :
    Primrec₂ fun (znv : ℕ × ℕ) (args : List (GroupEqWord ι_H)) ↦
      compileGroupWordList Φ_mul genFormula znv.1 znv.2 args := by
  have hword := primrec_compileGroupWord Φ_mul genFormula
  let nilN : List ℕ := []
  let nilCs : List (List ℕ × GroupEqFormula ι_G) := []
  have hfoldStep : Primrec₂ fun (a : (ℕ × ℕ) × List (GroupEqWord ι_H))
      (ws : GroupEqWord ι_H × (List ℕ × ℕ × List (List ℕ × GroupEqFormula ι_G))) ↦
      let r := compileGroupWord Φ_mul genFormula a.1.1 ws.2.2.1 ws.1
      (r.1 :: ws.2.1, r.2.1, r.2.2 ++ ws.2.2.2) :=
    Primrec₂.mk <|
      let r := Primrec.comp hword
        ((Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).pair
          (Primrec.fst.comp Primrec.snd))
      (Primrec.list_cons.comp (Primrec.fst.comp r)
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).pair
        ((Primrec.fst.comp (Primrec.snd.comp r)).pair
          (Primrec.list_append.comp (Primrec.snd.comp (Primrec.snd.comp r))
            (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
  exact Primrec₂.mk <| Primrec.list_foldr Primrec.snd
    (Primrec.pair (Primrec.const nilN)
      (Primrec.pair (Primrec.snd.comp Primrec.fst) (Primrec.const nilCs)))
    hfoldStep
