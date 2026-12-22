module

public import PaperLib.GroupTheory.Equations.RingTermCompiler

/-!
# Syntactic Equation Reduction and Decidability Transfer for Rings

Constructs the syntactic equation-reduction compiler for positive-existential interpretations of
rings inside enriched groups (`equation_reduction_ring`, `equation_reduction_ring_isSatisfiable`),
proves primitive-recursive many-one decidability transfer:
`manyOneReducible_formula_of_isPEInterpretableRing`, `isDecidableRingDP_of_isPEInterpretableRing`,
and deduces undecidability of `DP(G, R_G)` whenever `(ℤ, [])` is PE-interpretable in
`(G, R_G)` (`not_isDecidableDP_of_isPEInterpretableRing_int`).

## Main declarations

- `equation_reduction_ring`, `equation_reduction_ring_isSatisfiable`.
- `manyOneReducible_formula_of_isPEInterpretableRing`,
  `isDecidableRingDP_of_isPEInterpretableRing`, `not_isDecidableDP_of_isPEInterpretableRing_int`.

## References

* Laura Ciobanu, Albert Garreta, *Group equations with abelian predicates*, arXiv:2204.13946
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Encodable

/-! ### Lists, Equations, Atoms, and Clauses for Ring Reduction -/

private def compileRingTermList {ι_G : Type*} (Φ_add Φ_mul : GroupEqFormula ι_G) (z o nv : ℕ) :
    List RingEqTerm → List ℕ × ℕ × List (List ℕ × GroupEqFormula ι_G)
  | [] => ([], nv, [])
  | t :: ts =>
    let r₁ := compileRingTerm Φ_add Φ_mul z o nv t
    let r₂ := compileRingTermList Φ_add Φ_mul z o r₁.2.1 ts
    (r₁.1 :: r₂.1, r₂.2.1, r₁.2.2 ++ r₂.2.2)

private lemma compileRingTermList_bound {ι_G : Type*} (Φ_add Φ_mul : GroupEqFormula ι_G)
    {z o nv B : ℕ} (hz : z < B) (ho : o < B) (hB : B ≤ nv) (args : List RingEqTerm)
    (hargs : ∀ t ∈ args, t.varBound ≤ B) :
    let res := compileRingTermList Φ_add Φ_mul z o nv args
    res.1.length = args.length ∧ nv ≤ res.2.1 ∧
      (∀ u ∈ res.1, u < res.2.1) ∧ ∀ q ∈ res.2.2, ∀ u ∈ q.1, u < res.2.1 := by
  induction args generalizing nv with
  | nil => exact ⟨rfl, le_rfl, (fun _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩
  | cons t ts ih =>
    obtain ⟨hr1a, hr1b, hr1c⟩ :=
      compileRingTerm_bound Φ_add Φ_mul hz ho hB t (hargs t (by simp))
    obtain ⟨hlen, hnv, hus, hcs⟩ :=
      ih (hB.trans hr1a) (fun t' ht' ↦ hargs t' (by simp [ht']))
    dsimp only [compileRingTermList]
    refine ⟨by simp [hlen], hr1a.trans hnv, fun u hu ↦ ?_, fun q hq u hu ↦ ?_⟩
    · rcases List.mem_cons.mp hu with rfl | hu'
      · exact hr1b.trans_le hnv
      · exact hus u hu'
    · rcases List.mem_append.mp hq with hq' | hq'
      · exact (hr1c q hq' u hu).trans_le hnv
      · exact hcs q hq' u hu

private lemma compileRingTermList_forward {R_ring G ι_G : Type*} [Ring R_ring] [Group G]
    {P_G : Group.Generators G ι_G} {R_G : List (RelSpec G)} {n : ℕ} {D : Set (Fin n → G)}
    {φ : D → R_ring} {Φ_add Φ_mul : GroupEqFormula ι_G}
    (hΦ_add : ∀ a : Fin (3 * n) → G, a ∈ interpTuplePred D φ (fun v ↦ v 0 + v 1 = v 2) ↔
      ∃ σ : ℕ → G, (∀ p : Fin (3 * n), σ p.val = a p) ∧ Φ_add.Satisfies P_G R_G σ)
    (hΦ_mul : ∀ a : Fin (3 * n) → G, a ∈ interpTuplePred D φ (fun v ↦ v 0 * v 1 = v 2) ↔
      ∃ σ : ℕ → G, (∀ p : Fin (3 * n), σ p.val = a p) ∧ Φ_mul.Satisfies P_G R_G σ)
    {z o nv B : ℕ} {σ_G : ℕ → G} {σ_R : ℕ → R_ring}
    (hz : ∃ h : (fun j ↦ σ_G (blockVar n z j)) ∈ D, φ ⟨_, h⟩ = 0)
    (ho : ∃ h : (fun j ↦ σ_G (blockVar n o j)) ∈ D, φ ⟨_, h⟩ = 1)
    (hσ_R : ∀ i < B, ∃ hi : (fun j ↦ σ_G (blockVar n i j)) ∈ D, φ ⟨_, hi⟩ = σ_R i)
    {args : List RingEqTerm} (hargs : ∀ t ∈ args, t.varBound ≤ B)
    (hsat : ConjSat P_G R_G n σ_G (compileRingTermList Φ_add Φ_mul z o nv args).2.2) :
    List.Forall₂ (fun u t ↦ ∃ hu : (fun j ↦ σ_G (blockVar n u j)) ∈ D,
        φ ⟨_, hu⟩ = RingEqTerm.eval σ_R t)
      (compileRingTermList Φ_add Φ_mul z o nv args).1 args := by
  induction args generalizing nv with
  | nil => exact List.Forall₂.nil
  | cons t ts ih =>
    dsimp only [compileRingTermList] at hsat ⊢
    refine List.Forall₂.cons ?_ (ih (fun t' ht' ↦ hargs t' (by simp [ht']))
      (fun q hq ↦ hsat q (List.mem_append.mpr (Or.inr hq))))
    exact compileRingTerm_forward hΦ_add hΦ_mul hz ho hσ_R (hargs t (by simp))
      (fun q hq ↦ hsat q (List.mem_append.mpr (Or.inl hq)))

private lemma forall₂_ring_block_congr_lt {R_ring G : Type*} [Ring R_ring] {n nv : ℕ}
    {D : Set (Fin n → G)} {φ : D → R_ring} {σ₁ σ₂ : ℕ → G} {σ_R : ℕ → R_ring}
    (h : ∀ v < nv * n, σ₂ v = σ₁ v) :
    ∀ {us : List ℕ} {ts : List RingEqTerm},
      (∀ u ∈ us, u < nv) →
      List.Forall₂ (fun u t ↦ ∃ hu : (fun j ↦ σ₁ (blockVar n u j)) ∈ D,
        φ ⟨_, hu⟩ = RingEqTerm.eval σ_R t) us ts →
      List.Forall₂ (fun u t ↦ ∃ hu : (fun j ↦ σ₂ (blockVar n u j)) ∈ D,
        φ ⟨_, hu⟩ = RingEqTerm.eval σ_R t) us ts := by
  intro us ts hus hfor
  induction hfor with
  | nil => exact List.Forall₂.nil
  | cons hhd _ ih =>
    obtain ⟨huD, hu_eq⟩ := hhd
    have hblk := ring_block_congr_lt h (hus _ List.mem_cons_self)
    exact List.Forall₂.cons ⟨by simpa [hblk] using huD,
        (congrArg φ (Subtype.ext hblk)).trans hu_eq⟩
      (ih (fun u hu ↦ hus u (by simp [hu])))

private lemma ring_block_val_congr {R_ring G : Type*} {n nv : ℕ} {D : Set (Fin n → G)}
    {φ : D → R_ring} {σ₁ σ₂ : ℕ → G} (h : ∀ v < nv * n, σ₁ v = σ₂ v) {u : ℕ} (hu : u < nv)
    {c : R_ring} (hc : ∃ hD : (fun j ↦ σ₂ (blockVar n u j)) ∈ D, φ ⟨_, hD⟩ = c) :
    ∃ hD : (fun j ↦ σ₁ (blockVar n u j)) ∈ D, φ ⟨_, hD⟩ = c := by
  have hblk := ring_block_congr_lt h hu
  exact ⟨by simpa [hblk] using hc.1, (congrArg φ (Subtype.ext hblk)).trans hc.2⟩

private lemma compileRingTermList_backward {R_ring G ι_G : Type*} [Ring R_ring] [Group G]
    {P_G : Group.Generators G ι_G} {R_G : List (RelSpec G)} {n : ℕ} {D : Set (Fin n → G)}
    {φ : D → R_ring} (hsurj : Function.Surjective φ) {Φ_add Φ_mul : GroupEqFormula ι_G}
    (hΦ_add : ∀ a : Fin (3 * n) → G, a ∈ interpTuplePred D φ (fun v ↦ v 0 + v 1 = v 2) ↔
      ∃ σ : ℕ → G, (∀ p : Fin (3 * n), σ p.val = a p) ∧ Φ_add.Satisfies P_G R_G σ)
    (hΦ_mul : ∀ a : Fin (3 * n) → G, a ∈ interpTuplePred D φ (fun v ↦ v 0 * v 1 = v 2) ↔
      ∃ σ : ℕ → G, (∀ p : Fin (3 * n), σ p.val = a p) ∧ Φ_mul.Satisfies P_G R_G σ)
    {z o nv B : ℕ} (hzB : z < B) (hoB : o < B) (hBnv : B ≤ nv) (args : List RingEqTerm)
    (σ_G : ℕ → G) (σ_R : ℕ → R_ring)
    (hz : ∃ h : (fun j ↦ σ_G (blockVar n z j)) ∈ D, φ ⟨_, h⟩ = 0)
    (ho : ∃ h : (fun j ↦ σ_G (blockVar n o j)) ∈ D, φ ⟨_, h⟩ = 1)
    (hσ_R : ∀ i < B, ∃ hi : (fun j ↦ σ_G (blockVar n i j)) ∈ D, φ ⟨_, hi⟩ = σ_R i)
    (hargs : ∀ t ∈ args, t.varBound ≤ B) :
    let res := compileRingTermList Φ_add Φ_mul z o nv args
    ∃ σ_G' : ℕ → G, (∀ v < nv * n, σ_G' v = σ_G v) ∧ ConjSat P_G R_G n σ_G' res.2.2 ∧
      List.Forall₂ (fun u t ↦ ∃ hu : (fun j ↦ σ_G' (blockVar n u j)) ∈ D,
        φ ⟨_, hu⟩ = RingEqTerm.eval σ_R t) res.1 args := by
  induction args generalizing nv σ_G with
  | nil => exact ⟨σ_G, (fun _ _ ↦ rfl), (fun _ h ↦ by cases h), List.Forall₂.nil⟩
  | cons t ts ih =>
    have ht : t.varBound ≤ B := hargs t (by simp)
    have hts : ∀ t' ∈ ts, t'.varBound ≤ B := fun t' ht' ↦ hargs t' (by simp [ht'])
    obtain ⟨σ₁, hσ₁_lt, ht_sat, ht_D, ht_eq⟩ :=
      compileRingTerm_backward hsurj hΦ_add hΦ_mul hzB hoB hBnv σ_G σ_R hz ho hσ_R ht
    obtain ⟨hr1a, hr1b, hr1c⟩ := compileRingTerm_bound Φ_add Φ_mul hzB hoB hBnv t ht
    obtain ⟨_, hts_nv, hts_us, hts_b⟩ :=
      compileRingTermList_bound Φ_add Φ_mul hzB hoB (hBnv.trans hr1a) ts hts
    have hz₁ := ring_block_val_congr hσ₁_lt (hzB.trans_le hBnv) hz
    have ho₁ := ring_block_val_congr hσ₁_lt (hoB.trans_le hBnv) ho
    have hσ₁_R : ∀ i < B, ∃ hi : (fun j ↦ σ₁ (blockVar n i j)) ∈ D, φ ⟨_, hi⟩ = σ_R i :=
      fun i hi ↦ ring_block_val_congr hσ₁_lt (hi.trans_le hBnv) (hσ_R i hi)
    obtain ⟨σ₂, hσ₂_lt, hts_sat, hts_for⟩ :=
      ih (hBnv.trans hr1a) σ₁ hz₁ ho₁ hσ₁_R hts
    have hblk_t : (fun j ↦ σ₂ (blockVar n (compileRingTerm Φ_add Φ_mul z o nv t).1 j)) =
        (fun j ↦ σ₁ (blockVar n (compileRingTerm Φ_add Φ_mul z o nv t).1 j)) :=
      ring_block_congr_lt hσ₂_lt hr1b
    refine ⟨σ₂, fun v hv ↦ (hσ₂_lt v (lt_of_lt_of_le hv (Nat.mul_le_mul_right n hr1a))).trans
      (hσ₁_lt v hv), ?_, List.Forall₂.cons ⟨by simpa [hblk_t] using ht_D,
        (congrArg φ (Subtype.ext hblk_t)).trans ht_eq⟩ hts_for⟩
    intro q hq
    rcases List.mem_append.mp hq with hq' | hq'
    · exact conjSat_congr_lt P_G R_G (fun v hv ↦ (hσ₂_lt v hv).symm) hr1c ht_sat _ hq'
    · exact hts_sat _ hq'

private def compileRingEqs {ι_G : Type*} (Φ_add Φ_mul Φ_eq : GroupEqFormula ι_G) (z o nv₀ : ℕ) :
    List (RingEqTerm × RingEqTerm) → ℕ × List (List ℕ × GroupEqFormula ι_G)
  | [] => (nv₀, [])
  | p :: ps =>
    let r₁ := compileRingTerm Φ_add Φ_mul z o nv₀ p.1
    let r₂ := compileRingTerm Φ_add Φ_mul z o r₁.2.1 p.2
    let rest := compileRingEqs Φ_add Φ_mul Φ_eq z o r₂.2.1 ps
    (rest.1, ([r₁.1, r₂.1], Φ_eq) :: (r₂.2.2 ++ r₁.2.2 ++ rest.2))

private lemma compileRingEqs_bound {ι_G : Type*} (Φ_add Φ_mul Φ_eq : GroupEqFormula ι_G)
    {z o nv₀ B : ℕ} (hz : z < B) (ho : o < B) (hB : B ≤ nv₀)
    (eqs : List (RingEqTerm × RingEqTerm))
    (heqs : ∀ p ∈ eqs, p.1.varBound ≤ B ∧ p.2.varBound ≤ B) :
    let res := compileRingEqs Φ_add Φ_mul Φ_eq z o nv₀ eqs
    nv₀ ≤ res.1 ∧ ∀ q ∈ res.2, ∀ u ∈ q.1, u < res.1 := by
  induction eqs generalizing nv₀ with
  | nil => exact ⟨le_rfl, fun _ h ↦ by cases h⟩
  | cons p ps ih =>
    have hp := heqs p (by simp)
    obtain ⟨h1a, h1b, h1c⟩ := compileRingTerm_bound Φ_add Φ_mul hz ho hB p.1 hp.1
    obtain ⟨h2a, h2b, h2c⟩ := compileRingTerm_bound Φ_add Φ_mul hz ho (hB.trans h1a) p.2 hp.2
    obtain ⟨hrest, hrest_b⟩ :=
      ih (hB.trans (h1a.trans h2a)) (fun p' hp' ↦ heqs p' (by simp [hp']))
    dsimp only [compileRingEqs]
    refine ⟨h1a.trans (h2a.trans hrest), fun q hq u hu ↦ ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq'
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact h1b.trans_le (h2a.trans hrest)
      · exact h2b.trans_le hrest
    · rcases List.mem_append.mp hq' with hq12 | hq3
      · rcases List.mem_append.mp hq12 with hq2 | hq1
        · exact (h2c q hq2 u hu).trans_le hrest
        · exact (h1c q hq1 u hu).trans_le (h2a.trans hrest)
      · exact hrest_b q hq3 u hu

private lemma compileRingEqs_forward {R_ring G ι_G : Type*} [Ring R_ring] [Group G]
    {P_G : Group.Generators G ι_G} {R_G : List (RelSpec G)} {n : ℕ} {D : Set (Fin n → G)}
    {φ : D → R_ring} {Φ_add Φ_mul Φ_eq : GroupEqFormula ι_G}
    (hΦ_add : ∀ a : Fin (3 * n) → G, a ∈ interpTuplePred D φ (fun v ↦ v 0 + v 1 = v 2) ↔
      ∃ σ : ℕ → G, (∀ p : Fin (3 * n), σ p.val = a p) ∧ Φ_add.Satisfies P_G R_G σ)
    (hΦ_mul : ∀ a : Fin (3 * n) → G, a ∈ interpTuplePred D φ (fun v ↦ v 0 * v 1 = v 2) ↔
      ∃ σ : ℕ → G, (∀ p : Fin (3 * n), σ p.val = a p) ∧ Φ_mul.Satisfies P_G R_G σ)
    (hΦ_eq : ∀ a : Fin (2 * n) → G, a ∈ interpTuplePred D φ (fun v ↦ v 0 = v 1) ↔
      ∃ σ : ℕ → G, (∀ p : Fin (2 * n), σ p.val = a p) ∧ Φ_eq.Satisfies P_G R_G σ)
    {z o nv₀ B : ℕ} {eqs : List (RingEqTerm × RingEqTerm)} {σ_G : ℕ → G} {σ_R : ℕ → R_ring}
    (hz : ∃ h : (fun j ↦ σ_G (blockVar n z j)) ∈ D, φ ⟨_, h⟩ = 0)
    (ho : ∃ h : (fun j ↦ σ_G (blockVar n o j)) ∈ D, φ ⟨_, h⟩ = 1)
    (hσ_R : ∀ i < B, ∃ hi : (fun j ↦ σ_G (blockVar n i j)) ∈ D, φ ⟨_, hi⟩ = σ_R i)
    (heqs : ∀ p ∈ eqs, p.1.varBound ≤ B ∧ p.2.varBound ≤ B)
    (hsat : ConjSat P_G R_G n σ_G (compileRingEqs Φ_add Φ_mul Φ_eq z o nv₀ eqs).2) :
    ∀ p ∈ eqs, RingEqTerm.eval σ_R p.1 = RingEqTerm.eval σ_R p.2 := by
  induction eqs generalizing nv₀ with
  | nil => intro _ hp; cases hp
  | cons p ps ih =>
    dsimp only [compileRingEqs] at hsat
    have hp := heqs p (by simp)
    intro p' hp'
    rcases List.mem_cons.mp hp' with rfl | hps
    · obtain ⟨_, h1_eq⟩ := compileRingTerm_forward hΦ_add hΦ_mul hz ho hσ_R hp.1
        (fun q hq ↦ hsat q (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl
          (List.mem_append.mpr (Or.inr hq))))))
      obtain ⟨_, h2_eq⟩ := compileRingTerm_forward hΦ_add hΦ_mul hz ho hσ_R hp.2
        (fun q hq ↦ hsat q (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl
          (List.mem_append.mpr (Or.inl hq))))))
      have heq_sat : ConjSat P_G R_G n σ_G
          [([(compileRingTerm Φ_add Φ_mul z o nv₀ p'.1).1,
             (compileRingTerm Φ_add Φ_mul z o
               (compileRingTerm Φ_add Φ_mul z o nv₀ p'.1).2.1 p'.2).1], Φ_eq)] :=
        fun q hq ↦ hsat q (by rw [List.mem_singleton.mp hq]; exact List.mem_cons_self)
      obtain ⟨hD2, hEq⟩ := (conjSat_singleton_interp hΦ_eq (by rfl : [_, _].length = 2) σ_G).mp
        heq_sat
      rw [← h1_eq, ← h2_eq]
      exact (hEq : φ ⟨_, hD2 0⟩ = φ ⟨_, hD2 1⟩)
    · exact ih (fun q hq ↦ heqs q (by simp [hq]))
        (fun q hq ↦ hsat q (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr hq)))) p' hps

private lemma compileRingEqs_backward {R_ring G ι_G : Type*} [Ring R_ring] [Group G]
    {P_G : Group.Generators G ι_G} {R_G : List (RelSpec G)} {n : ℕ} {D : Set (Fin n → G)}
    {φ : D → R_ring} (hsurj : Function.Surjective φ) {Φ_add Φ_mul Φ_eq : GroupEqFormula ι_G}
    (hΦ_add : ∀ a : Fin (3 * n) → G, a ∈ interpTuplePred D φ (fun v ↦ v 0 + v 1 = v 2) ↔
      ∃ σ : ℕ → G, (∀ p : Fin (3 * n), σ p.val = a p) ∧ Φ_add.Satisfies P_G R_G σ)
    (hΦ_mul : ∀ a : Fin (3 * n) → G, a ∈ interpTuplePred D φ (fun v ↦ v 0 * v 1 = v 2) ↔
      ∃ σ : ℕ → G, (∀ p : Fin (3 * n), σ p.val = a p) ∧ Φ_mul.Satisfies P_G R_G σ)
    (hΦ_eq : ∀ a : Fin (2 * n) → G, a ∈ interpTuplePred D φ (fun v ↦ v 0 = v 1) ↔
      ∃ σ : ℕ → G, (∀ p : Fin (2 * n), σ p.val = a p) ∧ Φ_eq.Satisfies P_G R_G σ)
    {z o nv₀ B : ℕ} (hzB : z < B) (hoB : o < B) (hBnv : B ≤ nv₀)
    (eqs : List (RingEqTerm × RingEqTerm)) (σ_G : ℕ → G) (σ_R : ℕ → R_ring)
    (hz : ∃ h : (fun j ↦ σ_G (blockVar n z j)) ∈ D, φ ⟨_, h⟩ = 0)
    (ho : ∃ h : (fun j ↦ σ_G (blockVar n o j)) ∈ D, φ ⟨_, h⟩ = 1)
    (hσ_R : ∀ i < B, ∃ hi : (fun j ↦ σ_G (blockVar n i j)) ∈ D, φ ⟨_, hi⟩ = σ_R i)
    (heqs_b : ∀ p ∈ eqs, p.1.varBound ≤ B ∧ p.2.varBound ≤ B)
    (heqs : ∀ p ∈ eqs, RingEqTerm.eval σ_R p.1 = RingEqTerm.eval σ_R p.2) :
    let res := compileRingEqs Φ_add Φ_mul Φ_eq z o nv₀ eqs
    ∃ σ_G' : ℕ → G, (∀ v < nv₀ * n, σ_G' v = σ_G v) ∧ ConjSat P_G R_G n σ_G' res.2 := by
  induction eqs generalizing nv₀ σ_G with
  | nil => exact ⟨σ_G, (fun _ _ ↦ rfl), (fun _ h ↦ by cases h)⟩
  | cons p ps ih =>
    have hp := heqs_b p (by simp)
    obtain ⟨σ₁, hσ₁_lt, h1_sat, h1D, h1_eq⟩ :=
      compileRingTerm_backward hsurj hΦ_add hΦ_mul hzB hoB hBnv σ_G σ_R hz ho hσ_R hp.1
    obtain ⟨h1a, h1b, h1c⟩ := compileRingTerm_bound Φ_add Φ_mul hzB hoB hBnv p.1 hp.1
    have hz₁ := ring_block_val_congr hσ₁_lt (hzB.trans_le hBnv) hz
    have ho₁ := ring_block_val_congr hσ₁_lt (hoB.trans_le hBnv) ho
    have hσ₁_R : ∀ i < B, ∃ hi : (fun j ↦ σ₁ (blockVar n i j)) ∈ D, φ ⟨_, hi⟩ = σ_R i :=
      fun i hi ↦ ring_block_val_congr hσ₁_lt (hi.trans_le hBnv) (hσ_R i hi)
    obtain ⟨σ₂, hσ₂_lt, h2_sat, h2D, h2_eq⟩ := compileRingTerm_backward hsurj hΦ_add hΦ_mul hzB hoB
      (hBnv.trans h1a) σ₁ σ_R hz₁ ho₁ hσ₁_R hp.2
    obtain ⟨h2a, h2b, h2c⟩ := compileRingTerm_bound Φ_add Φ_mul hzB hoB (hBnv.trans h1a) p.2 hp.2
    have hz₂ : ∃ h : (fun j ↦ σ₂ (blockVar n z j)) ∈ D, φ ⟨_, h⟩ = 0 := by
      have hblk := ring_block_congr_lt hσ₂_lt (hzB.trans_le (hBnv.trans h1a))
      exact ⟨by simpa [hblk] using hz₁.1, (congrArg φ (Subtype.ext hblk)).trans hz₁.2⟩
    have ho₂ : ∃ h : (fun j ↦ σ₂ (blockVar n o j)) ∈ D, φ ⟨_, h⟩ = 1 := by
      have hblk := ring_block_congr_lt hσ₂_lt (hoB.trans_le (hBnv.trans h1a))
      exact ⟨by simpa [hblk] using ho₁.1, (congrArg φ (Subtype.ext hblk)).trans ho₁.2⟩
    have hσ₂_R : ∀ i < B, ∃ hi : (fun j ↦ σ₂ (blockVar n i j)) ∈ D, φ ⟨_, hi⟩ = σ_R i := by
      intro i hi; obtain ⟨hiD, hi_eq⟩ := hσ₁_R i hi
      have hblk := ring_block_congr_lt hσ₂_lt (hi.trans_le (hBnv.trans h1a))
      exact ⟨by simpa [hblk] using hiD, (congrArg φ (Subtype.ext hblk)).trans hi_eq⟩
    obtain ⟨σ₃, hσ₃_lt, hps_sat⟩ :=
      ih (hBnv.trans (h1a.trans h2a)) σ₂ hz₂ ho₂ hσ₂_R
        (fun p' hp' ↦ heqs_b p' (by simp [hp'])) (fun p' hp' ↦ heqs p' (by simp [hp']))
    let r₁ := compileRingTerm Φ_add Φ_mul z o nv₀ p.1
    let r₂ := compileRingTerm Φ_add Φ_mul z o r₁.2.1 p.2
    have hσ₃_r₁ : ∀ v < r₁.2.1 * n, σ₃ v = σ₁ v := fun v hv ↦
      (hσ₃_lt v (lt_of_lt_of_le hv (Nat.mul_le_mul_right n h2a))).trans (hσ₂_lt v hv)
    have hblk_r₁ : (fun j ↦ σ₃ (blockVar n r₁.1 j)) = (fun j ↦ σ₁ (blockVar n r₁.1 j)) :=
      ring_block_congr_lt hσ₃_r₁ h1b
    have hblk_r₂ : (fun j ↦ σ₃ (blockVar n r₂.1 j)) = (fun j ↦ σ₂ (blockVar n r₂.1 j)) :=
      ring_block_congr_lt hσ₃_lt h2b
    have heq_sat : ConjSat P_G R_G n σ₃ [([r₁.1, r₂.1], Φ_eq)] := by
      refine (conjSat_singleton_interp hΦ_eq (by rfl : [r₁.1, r₂.1].length = 2) σ₃).mpr
        ⟨fun i ↦ by fin_cases i <;> [simpa [hblk_r₁] using h1D; simpa [hblk_r₂] using h2D], ?_⟩
      dsimp only [Fin.isValue, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [(congrArg φ (Subtype.ext hblk_r₁)).trans h1_eq,
        (congrArg φ (Subtype.ext hblk_r₂)).trans h2_eq]
      exact heqs p (by simp)
    refine ⟨σ₃, fun v hv ↦ (hσ₃_r₁ v (lt_of_lt_of_le hv (Nat.mul_le_mul_right n h1a))).trans
      (hσ₁_lt v hv), fun q hq ↦ ?_⟩
    dsimp only [compileRingEqs] at hq
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact heq_sat _ (by simp [r₁, r₂])
    · rcases List.mem_append.mp hq' with hq12 | hq3
      · rcases List.mem_append.mp hq12 with hq2 | hq1
        · exact conjSat_congr_lt P_G R_G (fun v hv ↦ (hσ₃_lt v hv).symm) h2c h2_sat _ hq2
        · exact conjSat_congr_lt P_G R_G (fun v hv ↦ (hσ₃_r₁ v hv).symm) h1c h1_sat _ hq1
      · exact hps_sat _ hq3

private def compileRingAtoms {ι_G : Type*} (Φ_add Φ_mul : GroupEqFormula ι_G)
    (relSpecs : List (ℕ × GroupEqFormula ι_G)) (z o nv₀ : ℕ) :
    List RingRelAtom → Bool × ℕ × List (List ℕ × GroupEqFormula ι_G)
  | [] => (true, nv₀, [])
  | a :: tl =>
    match relSpecs[a.rel]? with
    | none => (false, nv₀, [])
    | some (ar, Φ_r) =>
      if a.args.length = ar then
        let r := compileRingTermList Φ_add Φ_mul z o nv₀ a.args
        let rest := compileRingAtoms Φ_add Φ_mul relSpecs z o r.2.1 tl
        (rest.1, rest.2.1, (r.1, Φ_r) :: (r.2.2 ++ rest.2.2))
      else (false, nv₀, [])

private lemma relSpecs_getElem? {R_ring ι_G : Type*} (R_rel : List (RelSpec R_ring))
    (Φ_rels : List (GroupEqFormula ι_G)) (hlen_rels : Φ_rels.length = R_rel.length) (idx : ℕ) :
    (List.zipWith (fun r Φ_r ↦ (r.1, Φ_r)) R_rel Φ_rels)[idx]? =
      if h : idx < R_rel.length then some (R_rel[idx].1, Φ_rels[idx]'(hlen_rels ▸ h))
      else none := by
  by_cases h : idx < R_rel.length <;> simp [h, hlen_rels]

private lemma compileRingAtoms_ok_iff {R_ring ι_G : Type*} (R_rel : List (RelSpec R_ring))
    (Φ_rels : List (GroupEqFormula ι_G)) (hlen_rels : Φ_rels.length = R_rel.length)
    (Φ_add Φ_mul : GroupEqFormula ι_G) (z o nv₀ : ℕ) (atoms : List RingRelAtom) :
    (compileRingAtoms Φ_add Φ_mul (List.zipWith (fun r Φ_r ↦ (r.1, Φ_r)) R_rel Φ_rels)
      z o nv₀ atoms).1 = true ↔
      ∀ a ∈ atoms, ∃ h1 : a.rel < R_rel.length, a.args.length = R_rel[a.rel].1 := by
  let relSpecs := List.zipWith (fun r Φ_r ↦ (r.1, Φ_r)) R_rel Φ_rels
  have hrelSpecs := relSpecs_getElem? R_rel Φ_rels hlen_rels
  change (compileRingAtoms Φ_add Φ_mul relSpecs z o nv₀ atoms).1 = true ↔ _
  induction atoms generalizing nv₀ with
  | nil => simp [compileRingAtoms]
  | cons a tl ih =>
    dsimp only [compileRingAtoms]
    rw [hrelSpecs a.rel]
    by_cases h1 : a.rel < R_rel.length
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : a.args.length = R_rel[a.rel].1
      · split_ifs with h2'
        · simp only [List.mem_cons, forall_eq_or_imp]
          rw [ih]; exact ⟨fun h ↦ ⟨⟨h1, h2⟩, h⟩, fun h ↦ h.2⟩
        · exact absurd h2 h2'
      · simp [h1, h2]
    · simp [h1]

private lemma compileRingAtoms_bound {R_ring ι_G : Type*} (R_rel : List (RelSpec R_ring))
    (Φ_rels : List (GroupEqFormula ι_G)) (hlen_rels : Φ_rels.length = R_rel.length)
    (Φ_add Φ_mul : GroupEqFormula ι_G) {z o nv₀ B : ℕ} (hz : z < B) (ho : o < B) (hB : B ≤ nv₀)
    (atoms : List RingRelAtom) (hatoms : ∀ a ∈ atoms, ∀ t ∈ a.args, t.varBound ≤ B) :
    let res := compileRingAtoms Φ_add Φ_mul
      (List.zipWith (fun r Φ_r ↦ (r.1, Φ_r)) R_rel Φ_rels) z o nv₀ atoms
    res.1 = true → nv₀ ≤ res.2.1 ∧ ∀ q ∈ res.2.2, ∀ u ∈ q.1, u < res.2.1 := by
  let relSpecs := List.zipWith (fun r Φ_r ↦ (r.1, Φ_r)) R_rel Φ_rels
  have hrelSpecs := relSpecs_getElem? R_rel Φ_rels hlen_rels
  dsimp only
  change (compileRingAtoms Φ_add Φ_mul relSpecs z o nv₀ atoms).1 = true →
    nv₀ ≤ (compileRingAtoms Φ_add Φ_mul relSpecs z o nv₀ atoms).2.1 ∧
    ∀ q ∈ (compileRingAtoms Φ_add Φ_mul relSpecs z o nv₀ atoms).2.2,
      ∀ u ∈ q.1, u < (compileRingAtoms Φ_add Φ_mul relSpecs z o nv₀ atoms).2.1
  induction atoms generalizing nv₀ with
  | nil => intro _; exact ⟨le_rfl, fun _ h ↦ by cases h⟩
  | cons a tl ih =>
    intro hok
    have hall := (compileRingAtoms_ok_iff R_rel Φ_rels hlen_rels Φ_add Φ_mul z o nv₀
      (a :: tl)).mp hok
    obtain ⟨h1, h2⟩ := hall a (by simp)
    obtain ⟨_, hr_nv, hus, hcs_hd⟩ := compileRingTermList_bound Φ_add Φ_mul hz ho hB a.args
      (hatoms a (by simp))
    have htl_ok : (compileRingAtoms Φ_add Φ_mul relSpecs z o
        (compileRingTermList Φ_add Φ_mul z o nv₀ a.args).2.1 tl).1 = true :=
      (compileRingAtoms_ok_iff R_rel Φ_rels hlen_rels Φ_add Φ_mul z o _ tl).mpr
        (fun a' ha' ↦ hall a' (by simp [ha']))
    obtain ⟨htl_nv, htl_b⟩ := ih (hB.trans hr_nv) (fun a' ha' ↦ hatoms a' (by simp [ha'])) htl_ok
    have hstep : compileRingAtoms Φ_add Φ_mul relSpecs z o nv₀ (a :: tl) =
        let r := compileRingTermList Φ_add Φ_mul z o nv₀ a.args
        let rest := compileRingAtoms Φ_add Φ_mul relSpecs z o r.2.1 tl
        (rest.1, rest.2.1, (r.1, Φ_rels[a.rel]'(hlen_rels ▸ h1)) :: (r.2.2 ++ rest.2.2)) := by
      dsimp only [compileRingAtoms]; rw [hrelSpecs a.rel]; simp [h1, h2]
    rw [hstep]
    refine ⟨hr_nv.trans htl_nv, fun q hq u hu ↦ ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact (hus u hu).trans_le htl_nv
    · rcases List.mem_append.mp hq' with hq'' | hq''
      · exact (hcs_hd q hq'' u hu).trans_le htl_nv
      · exact htl_b q hq'' u hu

private lemma compileRingAtoms_forward {R_ring G ι_G : Type*} [Ring R_ring] [Group G]
    (R_rel : List (RelSpec R_ring)) (P_G : Group.Generators G ι_G) (R_G : List (RelSpec G))
    {n : ℕ} {D : Set (Fin n → G)} {φ : D → R_ring} {Φ_add Φ_mul : GroupEqFormula ι_G}
    {Φ_rels : List (GroupEqFormula ι_G)}
    (hΦ_add : ∀ a : Fin (3 * n) → G, a ∈ interpTuplePred D φ (fun v ↦ v 0 + v 1 = v 2) ↔
      ∃ σ : ℕ → G, (∀ p : Fin (3 * n), σ p.val = a p) ∧ Φ_add.Satisfies P_G R_G σ)
    (hΦ_mul : ∀ a : Fin (3 * n) → G, a ∈ interpTuplePred D φ (fun v ↦ v 0 * v 1 = v 2) ↔
      ∃ σ : ℕ → G, (∀ p : Fin (3 * n), σ p.val = a p) ∧ Φ_mul.Satisfies P_G R_G σ)
    (hlen_rels : Φ_rels.length = R_rel.length)
    (hΦ_rels : ∀ (idx : ℕ) (hi : idx < R_rel.length),
      ∀ a : Fin (R_rel[idx].1 * n) → G, a ∈ interpTuplePred D φ R_rel[idx].2 ↔
        ∃ σ : ℕ → G, (∀ p : Fin (R_rel[idx].1 * n), σ p.val = a p) ∧
          (Φ_rels[idx]'(hlen_rels ▸ hi)).Satisfies P_G R_G σ)
    {z o nv₀ B : ℕ} {atoms : List RingRelAtom} {σ_G : ℕ → G} {σ_R : ℕ → R_ring}
    (hz : ∃ h : (fun j ↦ σ_G (blockVar n z j)) ∈ D, φ ⟨_, h⟩ = 0)
    (ho : ∃ h : (fun j ↦ σ_G (blockVar n o j)) ∈ D, φ ⟨_, h⟩ = 1)
    (hσ_R : ∀ i < B, ∃ hi : (fun j ↦ σ_G (blockVar n i j)) ∈ D, φ ⟨_, hi⟩ = σ_R i)
    (hatoms : ∀ a ∈ atoms, ∀ t ∈ a.args, t.varBound ≤ B)
    (hok : (compileRingAtoms Φ_add Φ_mul
      (List.zipWith (fun r Φ_r ↦ (r.1, Φ_r)) R_rel Φ_rels) z o nv₀ atoms).1 = true)
    (hsat : ConjSat P_G R_G n σ_G (compileRingAtoms Φ_add Φ_mul
      (List.zipWith (fun r Φ_r ↦ (r.1, Φ_r)) R_rel Φ_rels) z o nv₀ atoms).2.2) :
    ∀ a ∈ atoms, a.Satisfies R_rel σ_R := by
  let relSpecs := List.zipWith (fun r Φ_r ↦ (r.1, Φ_r)) R_rel Φ_rels
  have hrelSpecs := relSpecs_getElem? R_rel Φ_rels hlen_rels
  induction atoms generalizing nv₀ with
  | nil => intro _ ha; cases ha
  | cons a tl ih =>
    have hall := (compileRingAtoms_ok_iff R_rel Φ_rels hlen_rels Φ_add Φ_mul z o nv₀
      (a :: tl)).mp hok
    obtain ⟨h1, h2⟩ := hall a (by simp)
    have hstep : compileRingAtoms Φ_add Φ_mul relSpecs z o nv₀ (a :: tl) =
        let r := compileRingTermList Φ_add Φ_mul z o nv₀ a.args
        let rest := compileRingAtoms Φ_add Φ_mul relSpecs z o r.2.1 tl
        (rest.1, rest.2.1, (r.1, Φ_rels[a.rel]'(hlen_rels ▸ h1)) :: (r.2.2 ++ rest.2.2)) := by
      dsimp only [compileRingAtoms]; rw [hrelSpecs a.rel]; simp [h1, h2]
    change ConjSat P_G R_G n σ_G (compileRingAtoms Φ_add Φ_mul relSpecs z o nv₀ (a :: tl)).2.2
      at hsat
    rw [hstep] at hsat
    intro a' ha'
    rcases List.mem_cons.mp ha' with rfl | htl
    · let r := compileRingTermList Φ_add Φ_mul z o nv₀ a'.args
      have hargs_sat : ConjSat P_G R_G n σ_G r.2.2 :=
        fun q hq ↦ hsat q (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl hq)))
      have hrel_sat : ConjSat P_G R_G n σ_G [(r.1, Φ_rels[a'.rel]'(hlen_rels ▸ h1))] :=
        fun q hq ↦ hsat q (by rw [List.mem_singleton.mp hq]; exact List.mem_cons_self)
      have hargs_for := compileRingTermList_forward hΦ_add hΦ_mul hz ho hσ_R
        (hatoms a' (by simp)) hargs_sat
      obtain ⟨hDr, hSr⟩ := (conjSat_singleton_interp (hΦ_rels a'.rel h1)
        (hargs_for.length_eq.trans h2) σ_G).mp hrel_sat
      rw [RingRelAtom.satisfies_def, List.getElem?_eq_getElem h1]
      refine ⟨h2, ?_⟩
      refine Eq.mp (congrArg R_rel[a'.rel].2 (funext fun i ↦ ?_)) hSr
      have hidx := (List.forall₂_iff_get.mp hargs_for).2 i.val
        (by rw [hargs_for.length_eq, h2]; exact i.isLt) (by rw [h2]; exact i.isLt)
      exact hidx.2
    · have htl_ok : (compileRingAtoms Φ_add Φ_mul relSpecs z o
          (compileRingTermList Φ_add Φ_mul z o nv₀ a.args).2.1 tl).1 = true :=
        (compileRingAtoms_ok_iff R_rel Φ_rels hlen_rels Φ_add Φ_mul z o _ tl).mpr
          (fun x hx ↦ hall x (by simp [hx]))
      exact ih (fun x hx ↦ hatoms x (by simp [hx])) htl_ok
        (fun q hq ↦ hsat q (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr hq)))) a' htl

private lemma compileRingAtoms_backward {R_ring G ι_G : Type*} [Ring R_ring] [Group G]
    (R_rel : List (RelSpec R_ring)) (P_G : Group.Generators G ι_G) (R_G : List (RelSpec G))
    {n : ℕ} {D : Set (Fin n → G)} {φ : D → R_ring} (hsurj : Function.Surjective φ)
    {Φ_add Φ_mul : GroupEqFormula ι_G} {Φ_rels : List (GroupEqFormula ι_G)}
    (hΦ_add : ∀ a : Fin (3 * n) → G, a ∈ interpTuplePred D φ (fun v ↦ v 0 + v 1 = v 2) ↔
      ∃ σ : ℕ → G, (∀ p : Fin (3 * n), σ p.val = a p) ∧ Φ_add.Satisfies P_G R_G σ)
    (hΦ_mul : ∀ a : Fin (3 * n) → G, a ∈ interpTuplePred D φ (fun v ↦ v 0 * v 1 = v 2) ↔
      ∃ σ : ℕ → G, (∀ p : Fin (3 * n), σ p.val = a p) ∧ Φ_mul.Satisfies P_G R_G σ)
    (hlen_rels : Φ_rels.length = R_rel.length)
    (hΦ_rels : ∀ (idx : ℕ) (hi : idx < R_rel.length),
      ∀ a : Fin (R_rel[idx].1 * n) → G, a ∈ interpTuplePred D φ R_rel[idx].2 ↔
        ∃ σ : ℕ → G, (∀ p : Fin (R_rel[idx].1 * n), σ p.val = a p) ∧
          (Φ_rels[idx]'(hlen_rels ▸ hi)).Satisfies P_G R_G σ)
    {z o nv₀ B : ℕ} (hzB : z < B) (hoB : o < B) (hBnv : B ≤ nv₀) (atoms : List RingRelAtom)
    (σ_G : ℕ → G) (σ_R : ℕ → R_ring)
    (hz : ∃ h : (fun j ↦ σ_G (blockVar n z j)) ∈ D, φ ⟨_, h⟩ = 0)
    (ho : ∃ h : (fun j ↦ σ_G (blockVar n o j)) ∈ D, φ ⟨_, h⟩ = 1)
    (hσ_R : ∀ i < B, ∃ hi : (fun j ↦ σ_G (blockVar n i j)) ∈ D, φ ⟨_, hi⟩ = σ_R i)
    (hatoms_b : ∀ a ∈ atoms, ∀ t ∈ a.args, t.varBound ≤ B)
    (hatoms : ∀ a ∈ atoms, a.Satisfies R_rel σ_R) :
    let res := compileRingAtoms Φ_add Φ_mul
      (List.zipWith (fun r Φ_r ↦ (r.1, Φ_r)) R_rel Φ_rels) z o nv₀ atoms
    res.1 = true ∧
      ∃ σ_G' : ℕ → G, (∀ v < nv₀ * n, σ_G' v = σ_G v) ∧ ConjSat P_G R_G n σ_G' res.2.2 := by
  let relSpecs := List.zipWith (fun r Φ_r ↦ (r.1, Φ_r)) R_rel Φ_rels
  have hrelSpecs := relSpecs_getElem? R_rel Φ_rels hlen_rels
  have hok_all : ∀ a ∈ atoms, ∃ h1 : a.rel < R_rel.length, a.args.length = R_rel[a.rel].1 := by
    intro a ha
    have hsat := hatoms a ha
    rw [RingRelAtom.satisfies_def] at hsat
    cases hget : R_rel[a.rel]? with
    | none => simp [hget] at hsat
    | some sp =>
      have hlt : a.rel < R_rel.length := (List.getElem?_eq_some_iff.mp hget).1
      rw [List.getElem?_eq_getElem hlt] at hsat
      exact ⟨hlt, hsat.1⟩
  have hok : (compileRingAtoms Φ_add Φ_mul relSpecs z o nv₀ atoms).1 = true :=
    (compileRingAtoms_ok_iff R_rel Φ_rels hlen_rels Φ_add Φ_mul z o nv₀ atoms).mpr hok_all
  refine ⟨hok, ?_⟩
  induction atoms generalizing nv₀ σ_G with
  | nil => exact ⟨σ_G, (fun _ _ ↦ rfl), (fun _ h ↦ by cases h)⟩
  | cons a tl ih =>
    obtain ⟨h1, h2⟩ := hok_all a (by simp)
    obtain ⟨σ₁, hσ₁_lt, hargs_sat, hargs_for⟩ := compileRingTermList_backward hsurj hΦ_add hΦ_mul
      hzB hoB hBnv a.args σ_G σ_R hz ho hσ_R (hatoms_b a (by simp))
    obtain ⟨_, hr_nv, hus, hargs_b⟩ := compileRingTermList_bound Φ_add Φ_mul hzB hoB hBnv a.args
      (hatoms_b a (by simp))
    have hz₁ := ring_block_val_congr hσ₁_lt (hzB.trans_le hBnv) hz
    have ho₁ := ring_block_val_congr hσ₁_lt (hoB.trans_le hBnv) ho
    have hσ₁_R : ∀ i < B, ∃ hi : (fun j ↦ σ₁ (blockVar n i j)) ∈ D, φ ⟨_, hi⟩ = σ_R i :=
      fun i hi ↦ ring_block_val_congr hσ₁_lt (hi.trans_le hBnv) (hσ_R i hi)
    have htl_ok : (compileRingAtoms Φ_add Φ_mul relSpecs z o
        (compileRingTermList Φ_add Φ_mul z o nv₀ a.args).2.1 tl).1 = true :=
      (compileRingAtoms_ok_iff R_rel Φ_rels hlen_rels Φ_add Φ_mul z o _ tl).mpr
        (fun x hx ↦ hok_all x (by simp [hx]))
    obtain ⟨σ₂, hσ₂_lt, htl_sat⟩ := ih (hBnv.trans hr_nv) σ₁ hz₁ ho₁ hσ₁_R
      (fun x hx ↦ hatoms_b x (by simp [hx])) (fun x hx ↦ hatoms x (by simp [hx]))
      (fun x hx ↦ hok_all x (by simp [hx])) htl_ok
    let r := compileRingTermList Φ_add Φ_mul z o nv₀ a.args
    have hargs_for₂ := forall₂_ring_block_congr_lt hσ₂_lt hus hargs_for
    have ha_orig := hatoms a (by simp)
    rw [RingRelAtom.satisfies_def, List.getElem?_eq_getElem h1] at ha_orig
    obtain ⟨_, ha_rel⟩ := ha_orig
    have hfor_idx : ∀ i : Fin R_rel[a.rel].1,
        ∃ hu : (fun j ↦ σ₂ (blockVar n r.1[i.val] j)) ∈ D,
          φ ⟨_, hu⟩ = RingEqTerm.eval σ_R (a.args[i.val]'(i.isLt.trans_eq h2.symm)) := by
      have hrlen : r.1.length = a.args.length := hargs_for₂.length_eq
      exact fun i ↦ (List.forall₂_iff_get.mp hargs_for₂).2 i.val
        (by rw [hrlen, h2]; exact i.isLt) (by rw [h2]; exact i.isLt)
    have hrel_q : ConjSat P_G R_G n σ₂ [(r.1, Φ_rels[a.rel]'(hlen_rels ▸ h1))] := by
      refine (conjSat_singleton_interp (hΦ_rels a.rel h1)
        (hargs_for₂.length_eq.trans h2) σ₂).mpr ⟨fun i ↦ (hfor_idx i).1, ?_⟩
      exact Eq.mp (congrArg R_rel[a.rel].2 (funext fun i ↦ (hfor_idx i).2.symm)) ha_rel
    have hstep : compileRingAtoms Φ_add Φ_mul relSpecs z o nv₀ (a :: tl) =
        (true, (compileRingAtoms Φ_add Φ_mul relSpecs z o r.2.1 tl).2.1,
          (r.1, Φ_rels[a.rel]'(hlen_rels ▸ h1)) ::
            (r.2.2 ++ (compileRingAtoms Φ_add Φ_mul relSpecs z o r.2.1 tl).2.2)) := by
      dsimp only [compileRingAtoms]; rw [hrelSpecs a.rel]
      simp [h1, h2, htl_ok, r]
    refine ⟨σ₂, fun v hv ↦ (hσ₂_lt v (lt_of_lt_of_le hv (Nat.mul_le_mul_right n hr_nv))).trans
      (hσ₁_lt v hv), ?_⟩
    change ConjSat P_G R_G n σ₂ (compileRingAtoms Φ_add Φ_mul relSpecs z o nv₀ (a :: tl)).2.2
    rw [hstep]
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact hrel_q _ (by simp [r])
    · rcases List.mem_append.mp hq' with hq'' | hq''
      · exact conjSat_congr_lt P_G R_G (fun v hv ↦ (hσ₂_lt v hv).symm) hargs_b hargs_sat _ hq''
      · exact htl_sat _ hq''

/-! ### Clause Compilation and `equation_reduction_ring` -/

private def compileRingClause {ι_G : Type*} [Primcodable ι_G]
    (n : ℕ) (Φ_D Φ_add Φ_mul Φ_eq Φ_one : GroupEqFormula ι_G)
    (relSpecs : List (ℕ × GroupEqFormula ι_G)) (m : ℕ) (c : RingEqClause) :
    GroupEqFormula ι_G :=
  let B := max m c.varBound
  let initConj : List (List ℕ × GroupEqFormula ι_G) :=
    ([B, B, B], Φ_add) :: ([B + 1], Φ_one) :: ((List.range B).map fun u ↦ ([u], Φ_D))
  let eqRes := compileRingEqs Φ_add Φ_mul Φ_eq B (B + 1) (B + 2) c.eqs
  let atomRes := compileRingAtoms Φ_add Φ_mul relSpecs B (B + 1) eqRes.1 c.atoms
  if atomRes.1 then compileConjuncts n (atomRes.2.1 * n) (atomRes.2.2 ++ eqRes.2 ++ initConj)
  else []

private lemma ring_varBound_of_eqs {c : RingEqClause} {p : RingEqTerm × RingEqTerm}
    (hp : p ∈ c.eqs) : p.1.varBound ≤ c.varBound ∧ p.2.varBound ≤ c.varBound := by
  have h1 : max p.1.varBound p.2.varBound ≤
      (c.eqs.map fun q ↦ max q.1.varBound q.2.varBound).foldr max 0 :=
    le_foldr_max (List.mem_map.mpr ⟨p, hp, rfl⟩)
  have h2 : (c.eqs.map fun q ↦ max q.1.varBound q.2.varBound).foldr max 0 ≤ c.varBound := by
    rw [RingEqClause.varBound_def]; exact le_max_left _ _
  exact ⟨(le_max_left _ _).trans (h1.trans h2), (le_max_right _ _).trans (h1.trans h2)⟩

private lemma ring_varBound_of_atoms {c : RingEqClause} {a : RingRelAtom} (ha : a ∈ c.atoms)
    {t : RingEqTerm} (ht : t ∈ a.args) : t.varBound ≤ c.varBound := by
  have h1 : t.varBound ≤ (a.args.map RingEqTerm.varBound).foldr max 0 :=
    le_foldr_max (List.mem_map.mpr ⟨t, ht, rfl⟩)
  have h2 : (a.args.map RingEqTerm.varBound).foldr max 0 ≤
      (c.atoms.map fun b ↦ (b.args.map RingEqTerm.varBound).foldr max 0).foldr max 0 :=
    le_foldr_max (List.mem_map.mpr ⟨a, ha, rfl⟩)
  have h3 : (c.atoms.map fun b ↦ (b.args.map RingEqTerm.varBound).foldr max 0).foldr max 0 ≤
      c.varBound := by
    rw [RingEqClause.varBound_def]; exact le_max_right _ _
  exact h1.trans (h2.trans h3)

private lemma ringEqTerm_eval_congr_lt {R_ring : Type*} [Ring R_ring] {σ₁ σ₂ : ℕ → R_ring}
    {B : ℕ} (h : ∀ i < B, σ₁ i = σ₂ i) :
    ∀ {t : RingEqTerm}, t.varBound ≤ B → RingEqTerm.eval σ₁ t = RingEqTerm.eval σ₂ t := by
  intro t ht
  induction t with
  | var i =>
    simp only [RingEqTerm.varBound_var] at ht
    exact h i (by omega)
  | const c => rfl
  | add t₁ t₂ ih₁ ih₂ =>
    simp only [RingEqTerm.varBound_add] at ht
    simp [ih₁ (ht.trans' (le_max_left _ _)), ih₂ (ht.trans' (le_max_right _ _))]
  | mul t₁ t₂ ih₁ ih₂ =>
    simp only [RingEqTerm.varBound_mul] at ht
    simp [ih₁ (ht.trans' (le_max_left _ _)), ih₂ (ht.trans' (le_max_right _ _))]
  | neg t ih =>
    simp only [RingEqTerm.varBound_neg] at ht
    simp [ih ht]

private lemma compileRingClause_spec {R_ring G ι_G : Type*} [Ring R_ring] [Group G]
    [Primcodable ι_G] (R_rel : List (RelSpec R_ring)) (P_G : Group.Generators G ι_G)
    (R_G : List (RelSpec G)) {n : ℕ} {D : Set (Fin n → G)} {φ : D → R_ring}
    (hsurj : Function.Surjective φ) {Φ_D Φ_add Φ_mul Φ_eq : GroupEqFormula ι_G}
    {Φ_rels : List (GroupEqFormula ι_G)} {oneW : Fin n → FreeGroup ι_G} {d_one : Fin n → G}
    (honeW : ∀ j, P_G.lift (oneW j) = d_one j)
    (honeD : ∃ hd : d_one ∈ D, φ ⟨d_one, hd⟩ = 1)
    (hΦ_D : ∀ a : Fin n → G, a ∈ D ↔
      ∃ σ : ℕ → G, (∀ i : Fin n, σ i.val = a i) ∧ Φ_D.Satisfies P_G R_G σ)
    (hΦ_add : ∀ a : Fin (3 * n) → G, a ∈ interpTuplePred D φ (fun v ↦ v 0 + v 1 = v 2) ↔
      ∃ σ : ℕ → G, (∀ p : Fin (3 * n), σ p.val = a p) ∧ Φ_add.Satisfies P_G R_G σ)
    (hΦ_mul : ∀ a : Fin (3 * n) → G, a ∈ interpTuplePred D φ (fun v ↦ v 0 * v 1 = v 2) ↔
      ∃ σ : ℕ → G, (∀ p : Fin (3 * n), σ p.val = a p) ∧ Φ_mul.Satisfies P_G R_G σ)
    (hΦ_eq : ∀ a : Fin (2 * n) → G, a ∈ interpTuplePred D φ (fun v ↦ v 0 = v 1) ↔
      ∃ σ : ℕ → G, (∀ p : Fin (2 * n), σ p.val = a p) ∧ Φ_eq.Satisfies P_G R_G σ)
    (hlen_rels : Φ_rels.length = R_rel.length)
    (hΦ_rels : ∀ (idx : ℕ) (hi : idx < R_rel.length),
      ∀ a : Fin (R_rel[idx].1 * n) → G, a ∈ interpTuplePred D φ R_rel[idx].2 ↔
        ∃ σ : ℕ → G, (∀ p : Fin (R_rel[idx].1 * n), σ p.val = a p) ∧
          (Φ_rels[idx]'(hlen_rels ▸ hi)).Satisfies P_G R_G σ)
    (m : ℕ) (c : RingEqClause) (a : Fin (m * n) → G) :
    (∃ hD_m : ∀ i : Fin m, (fun j : Fin n ↦ a (finProdFinEquiv (i, j))) ∈ D,
      ∃ σ_R : ℕ → R_ring,
        (∀ i : Fin m, σ_R i.val = φ ⟨fun j : Fin n ↦ a (finProdFinEquiv (i, j)), hD_m i⟩) ∧
        c.Satisfies R_rel σ_R) ↔
    ∃ σ_G : ℕ → G, (∀ p : Fin (m * n), σ_G p.val = a p) ∧
      (compileRingClause n Φ_D Φ_add Φ_mul Φ_eq (substSecondFormula n oneW Φ_eq)
        (List.zipWith (fun r Φ_r ↦ (r.1, Φ_r)) R_rel Φ_rels) m c).Satisfies P_G R_G σ_G := by
  let Φ_one := substSecondFormula n oneW Φ_eq
  let relSpecs := List.zipWith (fun r Φ_r ↦ (r.1, Φ_r)) R_rel Φ_rels
  let B := max m c.varBound
  let initConj : List (List ℕ × GroupEqFormula ι_G) :=
    ([B, B, B], Φ_add) :: ([B + 1], Φ_one) :: ((List.range B).map fun u ↦ ([u], Φ_D))
  let eqRes := compileRingEqs Φ_add Φ_mul Φ_eq B (B + 1) (B + 2) c.eqs
  let atomRes := compileRingAtoms Φ_add Φ_mul relSpecs B (B + 1) eqRes.1 c.atoms
  have hinit_b : ∀ q ∈ initConj, ∀ u ∈ q.1, u < B + 2 := fun q hq u hu ↦ by
    rcases List.mem_cons.mp hq with rfl | hq'
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl <;> omega
    · rcases List.mem_cons.mp hq' with rfl | hq''
      · rw [List.mem_singleton.mp hu]; omega
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hq''
        rw [List.mem_singleton.mp hu]; rw [List.mem_range] at hv; omega
  have hcB2 : c.varBound ≤ B + 2 := (le_max_right m c.varBound).trans (Nat.le_add_right _ 2)
  have heq_b : B + 2 ≤ eqRes.1 ∧ ∀ q ∈ eqRes.2, ∀ u ∈ q.1, u < eqRes.1 :=
    compileRingEqs_bound Φ_add Φ_mul Φ_eq (B := B + 2) (by omega) (by omega)
      le_rfl c.eqs (fun p hp ↦ ⟨(ring_varBound_of_eqs hp).1.trans hcB2,
        (ring_varBound_of_eqs hp).2.trans hcB2⟩)
  constructor
  · rintro ⟨hD_m, σ_R, hσ_m, hsat_eq, hsat_atom⟩
    obtain ⟨⟨d₀, hd₀⟩, hφ₀⟩ := hsurj 0
    choose d_ex hφ_ex using fun u : ℕ ↦ hsurj (σ_R u)
    let σ₀ : ℕ → G := fun v ↦
      if hv : v < m * n then a ⟨v, hv⟩
      else if hn : 0 < n then
        if v < B * n then (d_ex (v / n)).val ⟨v % n, Nat.mod_lt _ hn⟩
        else if v < (B + 1) * n then d₀ ⟨v % n, Nat.mod_lt _ hn⟩
        else d_one ⟨v % n, Nat.mod_lt _ hn⟩
      else 1
    have hblk_m (i : Fin m) : (fun j : Fin n ↦ σ₀ (blockVar n i.val j)) =
        fun j : Fin n ↦ a (finProdFinEquiv (i, j)) := by
      ext j; simp only [σ₀, blockVar_lt j i.isLt, ↓reduceDIte]; rfl
    have hblk_B (u : ℕ) (hu : u < B) : ∃ h : (fun j : Fin n ↦ σ₀ (blockVar n u j)) ∈ D,
        φ ⟨_, h⟩ = σ_R u := by
      by_cases hum : u < m
      · refine ⟨by simpa [hblk_m ⟨u, hum⟩] using hD_m ⟨u, hum⟩, ?_⟩
        exact (congrArg φ (Subtype.ext (hblk_m ⟨u, hum⟩))).trans (hσ_m ⟨u, hum⟩).symm
      · have heq : (fun j : Fin n ↦ σ₀ (blockVar n u j)) = (d_ex u).val := by
          ext j; have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 ↦ by have := j.isLt; omega)
          have hge : ¬ (blockVar n u j < m * n) := by simp only [blockVar_def]; nlinarith [j.isLt]
          simp only [σ₀, hge, ↓reduceDIte, hn, blockVar_lt j hu, ↓reduceIte]
          rw [blockVar_div j]; exact congrArg (d_ex u).val (Fin.ext (blockVar_mod j))
        exact ⟨by rw [heq]; exact (d_ex u).property, (congrArg φ (Subtype.ext heq)).trans (hφ_ex u)⟩
    have hz₀ : ∃ h : (fun j ↦ σ₀ (blockVar n B j)) ∈ D, φ ⟨_, h⟩ = 0 := by
      have heq : (fun j ↦ σ₀ (blockVar n B j)) = d₀ := by
        ext j; have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 ↦ by have := j.isLt; omega)
        have hmB : m ≤ B := le_max_left _ _
        have hge1 : ¬ (blockVar n B j < m * n) := by simp only [blockVar_def]; nlinarith [j.isLt]
        have hge2 : ¬ (blockVar n B j < B * n) := by simp only [blockVar_def]; nlinarith [j.isLt]
        simp only [σ₀, hge1, ↓reduceDIte, hn, hge2, ↓reduceIte,
          blockVar_lt j (Nat.lt_succ_self B)]
        congr 1; ext; exact blockVar_mod j
      exact ⟨by simpa [heq] using hd₀, (congrArg φ (Subtype.ext heq)).trans hφ₀⟩
    have ho₀ : ∃ h : (fun j ↦ σ₀ (blockVar n (B + 1) j)) ∈ D, φ ⟨_, h⟩ = 1 := by
      have heq : (fun j ↦ σ₀ (blockVar n (B + 1) j)) = d_one := by
        ext j; have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 ↦ by have := j.isLt; omega)
        have hmB : m ≤ B := le_max_left _ _
        have hge1 : ¬ (blockVar n (B + 1) j < m * n) := by
            simp only [blockVar_def]; nlinarith [j.isLt]
        have hge2 : ¬ (blockVar n (B + 1) j < B * n) := by
            simp only [blockVar_def]; nlinarith [j.isLt]
        have hge3 : ¬ (blockVar n (B + 1) j < (B + 1) * n) := by
          simp only [blockVar_def]; nlinarith [j.isLt]
        simp only [σ₀, hge1, ↓reduceDIte, hn, hge2, hge3, ↓reduceIte]
        congr 1; ext; exact blockVar_mod j
      exact ⟨by simpa [heq] using honeD.1, (congrArg φ (Subtype.ext heq)).trans honeD.2⟩
    let σ_R' : ℕ → R_ring := fun u ↦ if u < B then σ_R u else if u = B then 0 else 1
    have hσ_R'_lt : ∀ u < B, σ_R' u = σ_R u := fun u hu ↦ by simp [σ_R', hu]
    have hblk_B' : ∀ i < B + 2, ∃ hi : (fun j ↦ σ₀ (blockVar n i j)) ∈ D,
        φ ⟨_, hi⟩ = σ_R' i := fun i hi ↦ by
      by_cases hiB : i < B
      · obtain ⟨hD, hφ⟩ := hblk_B i hiB
        exact ⟨hD, hφ.trans (hσ_R'_lt i hiB).symm⟩
      · have hcases : i = B ∨ i = B + 1 := by omega
        rcases hcases with rfl | rfl
        · simpa [σ_R'] using hz₀
        · simpa [σ_R', show ¬ (B + 1 < B) by omega, show B + 1 ≠ B by omega] using ho₀
    have hsat_eq' : ∀ p ∈ c.eqs, RingEqTerm.eval σ_R' p.1 = RingEqTerm.eval σ_R' p.2 :=
      fun p hp ↦ by
        rw [ringEqTerm_eval_congr_lt hσ_R'_lt
              ((ring_varBound_of_eqs hp).1.trans (le_max_right _ _)),
            ringEqTerm_eval_congr_lt hσ_R'_lt
              ((ring_varBound_of_eqs hp).2.trans (le_max_right _ _))]
        exact hsat_eq p hp
    have hsat_atom' : ∀ a' ∈ c.atoms, a'.Satisfies R_rel σ_R' := fun a' ha' ↦ by
      have ha := hsat_atom a' ha'
      rw [RingRelAtom.satisfies_def] at ha ⊢
      cases hget : R_rel[a'.rel]? with
      | none => simp [hget] at ha
      | some sp =>
        simp only [hget] at ha ⊢
        refine ⟨ha.1, Eq.mp (congrArg sp.2 (funext fun i ↦ ?_)) ha.2⟩
        exact (ringEqTerm_eval_congr_lt hσ_R'_lt
          ((ring_varBound_of_atoms ha' (List.getElem_mem _)).trans (le_max_right _ _))).symm
    have hinit_sat : ConjSat P_G R_G n σ₀ initConj := by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact (conjSat_singleton_interp hΦ_add (by rfl : [B, B, B].length = 3) σ₀).mpr
          ⟨fun i ↦ by fin_cases i <;> exact hz₀.1, by simp [hz₀.2]⟩ _ List.mem_cons_self
      · rcases List.mem_cons.mp hq' with rfl | hq''
        · exact (conjSat_singleton_const honeW honeD.1 hΦ_eq (B + 1) σ₀).mpr
            ⟨ho₀.1, ho₀.2.trans honeD.2.symm⟩ _ List.mem_cons_self
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hq''
          exact (conjSat_singleton_dom hΦ_D u σ₀).mpr (hblk_B u (List.mem_range.mp hu)).1 _
            List.mem_cons_self
    obtain ⟨σ₁, hσ₁_lt, hσ₁_eq⟩ := compileRingEqs_backward hsurj hΦ_add hΦ_mul hΦ_eq
      (B := B + 2) (by omega) (by omega) le_rfl c.eqs σ₀ σ_R' hz₀ ho₀ hblk_B'
      (fun p hp ↦ ⟨(ring_varBound_of_eqs hp).1.trans hcB2,
        (ring_varBound_of_eqs hp).2.trans hcB2⟩) hsat_eq'
    have hz₁ : ∃ h : (fun j ↦ σ₁ (blockVar n B j)) ∈ D, φ ⟨_, h⟩ = 0 := by
      have hblk := ring_block_congr_lt hσ₁_lt (by omega : B < B + 2)
      exact ⟨by simpa [hblk] using hz₀.1, (congrArg φ (Subtype.ext hblk)).trans hz₀.2⟩
    have ho₁ : ∃ h : (fun j ↦ σ₁ (blockVar n (B + 1) j)) ∈ D, φ ⟨_, h⟩ = 1 := by
      have hblk := ring_block_congr_lt hσ₁_lt (by omega : B + 1 < B + 2)
      exact ⟨by simpa [hblk] using ho₀.1, (congrArg φ (Subtype.ext hblk)).trans ho₀.2⟩
    have hB₁ : ∀ i < B + 2, ∃ hi : (fun j ↦ σ₁ (blockVar n i j)) ∈ D, φ ⟨_, hi⟩ = σ_R' i := by
      intro i hi; obtain ⟨hiD, hφi⟩ := hblk_B' i hi
      have hblk := ring_block_congr_lt hσ₁_lt hi
      exact ⟨by simpa [hblk] using hiD, (congrArg φ (Subtype.ext hblk)).trans hφi⟩
    obtain ⟨hatom_ok, σ₂, hσ₂_lt, hσ₂_atom⟩ := compileRingAtoms_backward R_rel P_G R_G hsurj
      hΦ_add hΦ_mul hlen_rels hΦ_rels (B := B + 2) (by omega : B < B + 2)
      (by omega : B + 1 < B + 2) heq_b.1 c.atoms σ₁ σ_R' hz₁ ho₁ hB₁
      (fun a' ha' t ht ↦ (ring_varBound_of_atoms ha' ht).trans hcB2) hsat_atom'
    have hatom_b := compileRingAtoms_bound R_rel Φ_rels hlen_rels Φ_add Φ_mul
      (B := B + 2) (by omega : B < B + 2)
      (by omega : B + 1 < B + 2) heq_b.1 c.atoms
      (fun a' ha' t ht ↦ (ring_varBound_of_atoms ha' ht).trans hcB2) hatom_ok
    have hatom_nv : eqRes.1 ≤ atomRes.2.1 := hatom_b.1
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
      have hlt_a : p.val < atomRes.2.1 * n :=
        lt_of_lt_of_le hpmn (Nat.mul_le_mul_right n (by
          have : m ≤ B := le_max_left _ _; have := heq_b.1; omega))
      have hlt_e : p.val < eqRes.1 * n :=
        lt_of_lt_of_le hpmn (Nat.mul_le_mul_right n (by
          have : m ≤ B := le_max_left _ _; have := heq_b.1; omega))
      have hlt_B : p.val < (B + 2) * n :=
        lt_of_lt_of_le hpmn (Nat.mul_le_mul_right n (by have : m ≤ B := le_max_left _ _; omega))
      rw [hσ_G_lt p.val hlt_a, hσ₂_lt p.val hlt_e, hσ₁_lt p.val hlt_B]
      simp [σ₀, hpmn]
    · dsimp only [compileRingClause, B, eqRes, atomRes, initConj, Φ_one, relSpecs]
          at hσ_G_sat hatom_ok ⊢
      simpa [hatom_ok] using hσ_G_sat
  · rintro ⟨σ_G, hσ_G, hsat⟩
    dsimp only [compileRingClause] at hsat
    have hatom_ok : atomRes.1 = true := by
      cases hok : atomRes.1 with
      | false => simp [hok, atomRes, eqRes, relSpecs, B] at hsat
      | true => rfl
    dsimp only [atomRes, eqRes, relSpecs, B] at hatom_ok
    simp only [hatom_ok, ↓reduceIte] at hsat
    have hconj := satisfies_compileConjuncts_forward P_G R_G hsat
    have hinit_sat : ConjSat P_G R_G n σ_G initConj :=
      fun q hq ↦ hconj q (List.mem_append.mpr (Or.inr hq))
    have heq_sat : ConjSat P_G R_G n σ_G eqRes.2 :=
      fun q hq ↦ hconj q (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hq))))
    have hatom_sat : ConjSat P_G R_G n σ_G atomRes.2.2 :=
      fun q hq ↦ hconj q (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hq))))
    have hz_sat : ConjSat P_G R_G n σ_G [([B, B, B], Φ_add)] := fun q hq ↦
      hinit_sat q (by rw [List.mem_singleton.mp hq]; exact List.mem_cons_self)
    obtain ⟨hzD3, hz_add⟩ := (conjSat_singleton_interp hΦ_add (by rfl : [B, B, B].length = 3)
      σ_G).mp hz_sat
    have hz : ∃ h : (fun j ↦ σ_G (blockVar n B j)) ∈ D, φ ⟨_, h⟩ = 0 := by
      have h0 : φ ⟨_, hzD3 0⟩ + φ ⟨_, hzD3 0⟩ = φ ⟨_, hzD3 0⟩ + 0 := by simpa using hz_add
      exact ⟨hzD3 0, add_left_cancel h0⟩
    have ho_sat : ConjSat P_G R_G n σ_G [([B + 1], Φ_one)] := fun q hq ↦
      hinit_sat q (by
        rw [List.mem_singleton.mp hq]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨hoD, ho_eq⟩ := (conjSat_singleton_const honeW honeD.1 hΦ_eq (B + 1) σ_G).mp ho_sat
    have ho : ∃ h : (fun j ↦ σ_G (blockVar n (B + 1) j)) ∈ D, φ ⟨_, h⟩ = 1 :=
      ⟨hoD, ho_eq.trans honeD.2⟩
    have hBD : ∀ u < B, (fun j : Fin n ↦ σ_G (blockVar n u j)) ∈ D := fun u hu ↦
      (conjSat_singleton_dom hΦ_D u σ_G).mp fun q hq ↦
        hinit_sat q (by
          rw [List.mem_singleton.mp hq]
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_map.mpr ⟨u, List.mem_range.mpr hu, rfl⟩)))
    have hD_m : ∀ i : Fin m, (fun j : Fin n ↦ a (finProdFinEquiv (i, j))) ∈ D := fun i ↦ by
      have heq_a : (fun j : Fin n ↦ a (finProdFinEquiv (i, j))) =
          fun j : Fin n ↦ σ_G (blockVar n i.val j) := by
        ext j; exact (hσ_G (finProdFinEquiv (i, j))).symm
      rw [heq_a]; exact hBD i.val (lt_of_lt_of_le i.isLt (le_max_left _ _))
    let σ_R : ℕ → R_ring := fun u ↦
      if hu : u < B then φ ⟨fun j ↦ σ_G (blockVar n u j), hBD u hu⟩ else 0
    have hσ_R_m : ∀ i : Fin m,
        σ_R i.val = φ ⟨fun j : Fin n ↦ a (finProdFinEquiv (i, j)), hD_m i⟩ := fun i ↦ by
      have hiB : i.val < B := lt_of_lt_of_le i.isLt (le_max_left _ _)
      simp only [σ_R, hiB, ↓reduceDIte]; congr 1; ext j; exact hσ_G (finProdFinEquiv (i, j))
    have hσ_R_B : ∀ u < B, ∃ hu : (fun j ↦ σ_G (blockVar n u j)) ∈ D, φ ⟨_, hu⟩ = σ_R u :=
      fun u hu ↦ ⟨hBD u hu, by simp [σ_R, hu]⟩
    refine ⟨hD_m, σ_R, hσ_R_m, ?_, ?_⟩
    · exact compileRingEqs_forward hΦ_add hΦ_mul hΦ_eq hz ho hσ_R_B
        (fun p hp ↦ ⟨(ring_varBound_of_eqs hp).1.trans (le_max_right _ _),
          (ring_varBound_of_eqs hp).2.trans (le_max_right _ _)⟩) heq_sat
    · exact compileRingAtoms_forward R_rel P_G R_G hΦ_add hΦ_mul hlen_rels hΦ_rels hz ho hσ_R_B
        (fun a' ha' t ht ↦ (ring_varBound_of_atoms ha' ht).trans (le_max_right _ _))
        hatom_ok hatom_sat

/-- **Syntactic Equation Reduction for Rings**: given a
PE-interpretation `(D, φ)` of a ring with relations `(R_ring, R_rel)` in `(G, P_G, R_G)` and any
positive-existential ring formula `Φ` with `m` free variables, there exists a positive-existential
group formula `Ψ` over `(P_G, R_G)` whose `G^{m * n}`-solutions are precisely tuples in `D^m`
whose `φ`-images extend to solutions of `Φ`. -/
theorem equation_reduction_ring (R_ring : Type*) {G ι_G : Type*} [Ring R_ring] [Group G]
    [Primcodable ι_G] (R_rel : List (RelSpec R_ring)) (P_G : Group.Generators G ι_G)
    (R_G : List (RelSpec G)) (n : ℕ) (D : Set (Fin n → G)) (φ : D → R_ring)
    (hsurj : Function.Surjective φ)
    (hD : Set.IsPEDefinableIn P_G R_G n D)
    (hadd : Set.IsPEDefinableIn P_G R_G (3 * n) (interpTuplePred D φ fun v ↦ v 0 + v 1 = v 2))
    (hmul : Set.IsPEDefinableIn P_G R_G (3 * n) (interpTuplePred D φ fun v ↦ v 0 * v 1 = v 2))
    (heq : Set.IsPEDefinableIn P_G R_G (2 * n) (interpTuplePred D φ fun v ↦ v 0 = v 1))
    (hrels : ∀ r ∈ R_rel, Set.IsPEDefinableIn P_G R_G (r.1 * n) (interpTuplePred D φ r.2))
    (m : ℕ) (Φ : RingEqFormula) :
    ∃ Ψ : GroupEqFormula ι_G, ∀ a : Fin (m * n) → G,
      (∃ hD_m : ∀ i : Fin m, (fun j : Fin n ↦ a (finProdFinEquiv (i, j))) ∈ D,
        ∃ σ_R : ℕ → R_ring,
          (∀ i : Fin m, σ_R i.val = φ ⟨fun j : Fin n ↦ a (finProdFinEquiv (i, j)), hD_m i⟩) ∧
          Φ.Satisfies R_rel σ_R) ↔
      ∃ σ_G : ℕ → G, (∀ p : Fin (m * n), σ_G p.val = a p) ∧ Ψ.Satisfies P_G R_G σ_G := by
  classical
  obtain ⟨Φ_D, hΦ_D⟩ := hD
  obtain ⟨Φ_add, hΦ_add⟩ := hadd
  obtain ⟨Φ_mul, hΦ_mul⟩ := hmul
  obtain ⟨Φ_eq, hΦ_eq⟩ := heq
  obtain ⟨⟨d_one, hd_one⟩, hφ_one⟩ := hsurj 1
  choose oneW honeW using fun j : Fin n ↦ P_G.lift_surjective (d_one j)
  have hrel_ex : ∀ idx : Fin R_rel.length, ∃ Φ_r : GroupEqFormula ι_G,
      ∀ a : Fin (R_rel[idx.val].1 * n) → G, a ∈ interpTuplePred D φ R_rel[idx.val].2 ↔
        ∃ σ : ℕ → G, (∀ p : Fin (R_rel[idx.val].1 * n), σ p.val = a p) ∧ Φ_r.Satisfies P_G R_G σ :=
    fun idx ↦ hrels R_rel[idx.val] (List.getElem_mem idx.isLt)
  choose Φ_rel_fn hΦ_rel_fn using hrel_ex
  let Φ_rels : List (GroupEqFormula ι_G) := (List.finRange R_rel.length).map Φ_rel_fn
  have hlen_rels : Φ_rels.length = R_rel.length := by simp [Φ_rels]
  let Φ_one := substSecondFormula n oneW Φ_eq
  let relSpecs := List.zipWith (fun r Φ_r ↦ (r.1, Φ_r)) R_rel Φ_rels
  refine ⟨Φ.flatMap (compileRingClause n Φ_D Φ_add Φ_mul Φ_eq Φ_one relSpecs m), fun a ↦ ?_⟩
  have hclause (c : RingEqClause) :=
    compileRingClause_spec R_rel P_G R_G hsurj honeW ⟨hd_one, hφ_one⟩ hΦ_D hΦ_add hΦ_mul hΦ_eq
      hlen_rels (fun idx hi ↦ by simpa [Φ_rels] using hΦ_rel_fn ⟨idx, hi⟩) m c a
  simp only [RingEqFormula.satisfies_def, GroupEqFormula.satisfies_def, List.mem_flatMap]
  constructor
  · rintro ⟨hD_m, σ_R, hσ_m, c, hc, hsat⟩
    obtain ⟨σ_G, hσ_G, c', hc', hcsat⟩ := (hclause c).mp ⟨hD_m, σ_R, hσ_m, hsat⟩
    exact ⟨σ_G, hσ_G, c', ⟨c, hc, hc'⟩, hcsat⟩
  · rintro ⟨σ_G, hσ_G, c', ⟨c, hc, hc'⟩, hcsat⟩
    obtain ⟨hD_m, σ_R, hσ_m, hsat⟩ := (hclause c).mpr ⟨σ_G, hσ_G, c', hc', hcsat⟩
    exact ⟨hD_m, σ_R, hσ_m, c, hc, hsat⟩

/-- Satisfiability preservation (`m = 0`) for syntactic equation reduction in rings. -/
theorem equation_reduction_ring_isSatisfiable (R_ring : Type*) {G ι_G : Type*} [Ring R_ring]
    [Group G] [Primcodable ι_G] (R_rel : List (RelSpec R_ring)) (P_G : Group.Generators G ι_G)
    (R_G : List (RelSpec G)) (h : IsPEInterpretableRing R_ring R_rel P_G R_G)
    (Φ : RingEqFormula) :
    ∃ Ψ : GroupEqFormula ι_G, Φ.IsSatisfiable R_ring R_rel ↔ Ψ.IsSatisfiable P_G R_G := by
  obtain ⟨n, D, φ, hsurj, hD, hadd, hmul, heq, hrels⟩ := h
  obtain ⟨Ψ, hΨ⟩ :=
    equation_reduction_ring R_ring R_rel P_G R_G n D φ hsurj hD hadd hmul heq hrels 0 Φ
  refine ⟨Ψ, ?_⟩
  have h0 := hΨ (fun p ↦ Fin.elim0 (p.cast (Nat.zero_mul n)))
  simp only [RingEqFormula.isSatisfiable_def, GroupEqFormula.isSatisfiable_def]
  constructor
  · rintro ⟨σ_R, hsat⟩
    obtain ⟨σ_G, _, hGs⟩ := h0.mp ⟨(fun i ↦ Fin.elim0 i), σ_R, (fun i ↦ Fin.elim0 i), hsat⟩
    exact ⟨σ_G, hGs⟩
  · rintro ⟨σ_G, hGs⟩
    obtain ⟨_, σ_R, _, hsat⟩ :=
      h0.mpr ⟨σ_G, (fun p ↦ Fin.elim0 (p.cast (Nat.zero_mul n))), hGs⟩
    exact ⟨σ_R, hsat⟩

/-! ### Primitive Recursiveness and Decidability Transfer for Rings -/

private def compileRingTermListAcc {ι_G : Type*} (Φ_add Φ_mul : GroupEqFormula ι_G) (z o : ℕ)
    (st : ℕ × List ℕ × List (List ℕ × GroupEqFormula ι_G)) (t : RingEqTerm) :
    ℕ × List ℕ × List (List ℕ × GroupEqFormula ι_G) :=
  let r := compileRingTerm Φ_add Φ_mul z o st.1 t
  (r.2.1, r.1 :: st.2.1, st.2.2 ++ r.2.2)

private lemma compileRingTermList_eq_foldl {ι_G : Type*} (Φ_add Φ_mul : GroupEqFormula ι_G)
    (z o : ℕ) (args : List RingEqTerm) :
    ∀ (nv : ℕ) (us : List ℕ) (acc : List (List ℕ × GroupEqFormula ι_G)),
      args.foldl (compileRingTermListAcc Φ_add Φ_mul z o) (nv, us, acc) =
        let res := compileRingTermList Φ_add Φ_mul z o nv args
        (res.2.1, res.1.reverse ++ us, acc ++ res.2.2) := by
  induction args with
  | nil => intro nv us acc; simp [compileRingTermList]
  | cons t ts ih =>
    intro nv us acc
    dsimp only [List.foldl_cons, compileRingTermListAcc, compileRingTermList]
    rw [ih]
    simp [List.reverse_cons, List.append_assoc]

private def compileRingEqsAcc {ι_G : Type*} (Φ_add Φ_mul Φ_eq : GroupEqFormula ι_G) (z o : ℕ)
    (st : ℕ × List (List ℕ × GroupEqFormula ι_G)) (p : RingEqTerm × RingEqTerm) :
    ℕ × List (List ℕ × GroupEqFormula ι_G) :=
  let r₁ := compileRingTerm Φ_add Φ_mul z o st.1 p.1
  let r₂ := compileRingTerm Φ_add Φ_mul z o r₁.2.1 p.2
  (r₂.2.1, st.2 ++ ([r₁.1, r₂.1], Φ_eq) :: (r₂.2.2 ++ r₁.2.2))

private lemma compileRingEqs_eq_foldl {ι_G : Type*} (Φ_add Φ_mul Φ_eq : GroupEqFormula ι_G)
    (z o : ℕ) (eqs : List (RingEqTerm × RingEqTerm)) :
    ∀ (nv : ℕ) (acc : List (List ℕ × GroupEqFormula ι_G)),
      eqs.foldl (compileRingEqsAcc Φ_add Φ_mul Φ_eq z o) (nv, acc) =
        let res := compileRingEqs Φ_add Φ_mul Φ_eq z o nv eqs
        (res.1, acc ++ res.2) := by
  induction eqs with
  | nil => intro nv acc; simp [compileRingEqs]
  | cons p ps ih =>
    intro nv acc
    dsimp only [List.foldl_cons, compileRingEqsAcc, compileRingEqs]
    rw [ih]
    simp [List.append_assoc]

private def compileRingAtomsAcc {ι_G : Type*} (Φ_add Φ_mul : GroupEqFormula ι_G)
    (relSpecs : List (ℕ × GroupEqFormula ι_G)) (z o : ℕ)
    (st : Bool × ℕ × List (List ℕ × GroupEqFormula ι_G)) (a : RingRelAtom) :
    Bool × ℕ × List (List ℕ × GroupEqFormula ι_G) :=
  if !st.1 then st
  else match relSpecs[a.rel]? with
    | none => (false, st.2)
    | some (ar, Φ_r) =>
      if a.args.length = ar then
        let r := compileRingTermList Φ_add Φ_mul z o st.2.1 a.args
        (true, r.2.1, st.2.2 ++ (r.1, Φ_r) :: r.2.2)
      else (false, st.2)

private lemma compileRingAtomsAcc_false {ι_G : Type*} (Φ_add Φ_mul : GroupEqFormula ι_G)
    (relSpecs : List (ℕ × GroupEqFormula ι_G)) (z o : ℕ) (atoms : List RingRelAtom)
    (nv : ℕ) (acc : List (List ℕ × GroupEqFormula ι_G)) :
    (atoms.foldl (compileRingAtomsAcc Φ_add Φ_mul relSpecs z o) (false, nv, acc)).1 = false := by
  induction atoms generalizing nv acc with
  | nil => rfl
  | cons a tl ih =>
    simpa [List.foldl_cons, compileRingAtomsAcc] using ih nv acc

private lemma compileRingAtoms_eq_foldl {ι_G : Type*} (Φ_add Φ_mul : GroupEqFormula ι_G)
    (relSpecs : List (ℕ × GroupEqFormula ι_G)) (z o : ℕ) (atoms : List RingRelAtom) :
    ∀ (nv : ℕ) (acc : List (List ℕ × GroupEqFormula ι_G)),
      let f := atoms.foldl (compileRingAtomsAcc Φ_add Φ_mul relSpecs z o) (true, nv, acc)
      let c := compileRingAtoms Φ_add Φ_mul relSpecs z o nv atoms
      f.1 = c.1 ∧ (c.1 = true → f.2 = (c.2.1, acc ++ c.2.2)) := by
  induction atoms with
  | nil => intro nv acc; simp [compileRingAtoms]
  | cons a tl ih =>
    intro nv acc
    dsimp only [List.foldl_cons, compileRingAtomsAcc, compileRingAtoms]
    cases hget : relSpecs[a.rel]? with
    | none => simp [compileRingAtomsAcc_false]
    | some sp =>
      rcases sp with ⟨ar, Φ_r⟩
      by_cases har : a.args.length = ar
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, har]
        obtain ⟨h1, h2⟩ := ih (compileRingTermList Φ_add Φ_mul z o nv a.args).2.1
          (acc ++ ((compileRingTermList Φ_add Φ_mul z o nv a.args).1, Φ_r) ::
            (compileRingTermList Φ_add Φ_mul z o nv a.args).2.2)
        refine ⟨h1, fun hc ↦ ?_⟩
        rw [h2 hc]
        simp [List.append_assoc]
      · simp [har, compileRingAtomsAcc_false]

private lemma primrec_ringEqTerm_varBound : Primrec RingEqTerm.varBound := by
  have hv : Primrec₂ fun (_ : RingEqTerm) (i : ℕ) ↦ i + 1 :=
    Primrec₂.mk <| Primrec.succ.comp Primrec.snd
  have hc : Primrec₂ fun (_ : RingEqTerm) (_ : ℤ) ↦ 0 := Primrec₂.mk <| Primrec.const 0
  have hm : Primrec₂ fun (_ : RingEqTerm) (p : ℕ × ℕ) ↦ max p.1 p.2 :=
    Primrec₂.mk <| primrec₂_max.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  have hn : Primrec₂ fun (_ : RingEqTerm) (r : ℕ) ↦ r := Primrec₂.mk <| Primrec.snd
  exact (RingEqTerm.primrec_rec (t := fun t : RingEqTerm ↦ t)
    Primrec.id hv hc hm hm hn).of_eq fun t ↦ by
    induction t <;> simp only [RingEqTerm.varBound_var, RingEqTerm.varBound_const,
      RingEqTerm.varBound_add, RingEqTerm.varBound_mul, RingEqTerm.varBound_neg, *]

private lemma primrec_ringEqClause_varBound : Primrec RingEqClause.varBound := by
  have heqMax : Primrec₂ fun (_ : RingEqClause) (p : RingEqTerm × RingEqTerm) ↦
      max p.1.varBound p.2.varBound :=
    Primrec₂.mk <| primrec₂_max.comp
      (primrec_ringEqTerm_varBound.comp (Primrec.fst.comp Primrec.snd))
      (primrec_ringEqTerm_varBound.comp (Primrec.snd.comp Primrec.snd))
  have hatomArg : Primrec₂ fun (_ : RingEqClause × RingRelAtom) (t : RingEqTerm) ↦ t.varBound :=
    Primrec₂.mk <| primrec_ringEqTerm_varBound.comp Primrec.snd
  have hatomMax : Primrec₂ fun (_ : RingEqClause) (a : RingRelAtom) ↦
      (a.args.map RingEqTerm.varBound).foldr max 0 :=
    Primrec₂.mk <| primrec_foldr_max
      (Primrec.list_map (RingRelAtom.primrec_args.comp Primrec.snd) hatomArg)
  exact (primrec₂_max.comp
    (primrec_foldr_max (Primrec.list_map RingEqClause.primrec_eqs heqMax))
    (primrec_foldr_max (Primrec.list_map RingEqClause.primrec_atoms hatomMax))).of_eq fun c ↦
    (RingEqClause.varBound_def c).symm

private lemma primrec_compileRingTermList {ι_G : Type*} [Primcodable ι_G]
    (Φ_add Φ_mul : GroupEqFormula ι_G) :
    Primrec₂ fun (zov : (ℕ × ℕ) × ℕ) (args : List RingEqTerm) ↦
      compileRingTermList Φ_add Φ_mul zov.1.1 zov.1.2 zov.2 args := by
  have hterm := primrec_compileRingTerm Φ_add Φ_mul
  let nilUs : List ℕ := []
  let nilCs : List (List ℕ × GroupEqFormula ι_G) := []
  have hstep : Primrec₂ fun (zo : ℕ × ℕ)
      (p : (ℕ × List ℕ × List (List ℕ × GroupEqFormula ι_G)) × RingEqTerm) ↦
      compileRingTermListAcc Φ_add Φ_mul zo.1 zo.2 p.1 p.2 :=
    Primrec₂.mk <|
      let r := Primrec.comp hterm
        ((Primrec.pair Primrec.fst (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))).pair
          (Primrec.snd.comp Primrec.snd))
      (Primrec.fst.comp (Primrec.snd.comp r)).pair
        ((Primrec.list_cons.comp (Primrec.fst.comp r)
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))).pair
          (Primrec.list_append.comp
            (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
            (Primrec.snd.comp (Primrec.snd.comp r))))
  have hfoldStep : Primrec₂ fun (q : ((ℕ × ℕ) × ℕ) × List RingEqTerm)
      (sb : (ℕ × List ℕ × List (List ℕ × GroupEqFormula ι_G)) × RingEqTerm) ↦
      compileRingTermListAcc Φ_add Φ_mul q.1.1.1 q.1.1.2 sb.1 sb.2 :=
    Primrec₂.mk <|
      Primrec.comp hstep ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair Primrec.snd)
  have hfold : Primrec₂ fun (zov : (ℕ × ℕ) × ℕ) (args : List RingEqTerm) ↦
      args.foldl (compileRingTermListAcc Φ_add Φ_mul zov.1.1 zov.1.2) (zov.2, nilUs, nilCs) :=
    Primrec₂.mk <| Primrec.list_foldl Primrec.snd
      (Primrec.pair (Primrec.snd.comp Primrec.fst) (Primrec.const (nilUs, nilCs)))
      hfoldStep
  refine Primrec₂.mk <|
    ((Primrec.list_reverse.comp (Primrec.fst.comp (Primrec.snd.comp hfold))).pair
      ((Primrec.fst.comp hfold).pair (Primrec.snd.comp (Primrec.snd.comp hfold)))).of_eq
      fun q ↦ ?_
  simp [compileRingTermList_eq_foldl, nilUs, nilCs]

private lemma primrec_compileRingEqs {ι_G : Type*} [Primcodable ι_G]
    (Φ_add Φ_mul Φ_eq : GroupEqFormula ι_G) (m : ℕ) :
    Primrec fun c : RingEqClause ↦
      c.eqs.foldl (compileRingEqsAcc Φ_add Φ_mul Φ_eq (max m c.varBound) (max m c.varBound + 1))
        (max m c.varBound + 2, ([] : List (List ℕ × GroupEqFormula ι_G))) := by
  have hB : Primrec fun c : RingEqClause ↦ max m c.varBound :=
    primrec₂_max.comp (Primrec.const m) primrec_ringEqClause_varBound
  have hterm := primrec_compileRingTerm Φ_add Φ_mul
  let nilN : List ℕ := []
  let nilCs : List (List ℕ × GroupEqFormula ι_G) := []
  have heqStep : Primrec₂ fun (B₀ : ℕ)
      (p : (ℕ × List (List ℕ × GroupEqFormula ι_G)) × (RingEqTerm × RingEqTerm)) ↦
      compileRingEqsAcc Φ_add Φ_mul Φ_eq B₀ (B₀ + 1) p.1 p.2 :=
    Primrec₂.mk <|
      let zo := Primrec.pair Primrec.fst (Primrec.succ.comp Primrec.fst)
      let r₁ := Primrec.comp hterm
        ((Primrec.pair zo (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))).pair
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
      let r₂ := Primrec.comp hterm
        ((Primrec.pair zo (Primrec.fst.comp (Primrec.snd.comp r₁))).pair
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.fst.comp (Primrec.snd.comp r₂)).pair
        (Primrec.list_append.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.list_cons.comp
            ((Primrec.list_cons.comp (Primrec.fst.comp r₁)
              (Primrec.list_cons.comp (Primrec.fst.comp r₂) (Primrec.const nilN))).pair
              (Primrec.const Φ_eq))
            (Primrec.list_append.comp (Primrec.snd.comp (Primrec.snd.comp r₂))
              (Primrec.snd.comp (Primrec.snd.comp r₁)))))
  have heqFoldStep : Primrec₂ fun (c : RingEqClause)
      (sb : (ℕ × List (List ℕ × GroupEqFormula ι_G)) × (RingEqTerm × RingEqTerm)) ↦
      compileRingEqsAcc Φ_add Φ_mul Φ_eq (max m c.varBound) (max m c.varBound + 1) sb.1 sb.2 :=
    Primrec₂.mk <| Primrec.comp heqStep ((hB.comp Primrec.fst).pair Primrec.snd)
  exact Primrec.list_foldl RingEqClause.primrec_eqs
    (Primrec.pair (Primrec.nat_add.comp hB (Primrec.const 2)) (Primrec.const nilCs))
    heqFoldStep

private lemma primrec_compileRingAtoms {ι_G : Type*} [Primcodable ι_G]
    (Φ_add Φ_mul : GroupEqFormula ι_G) (relSpecs : List (ℕ × GroupEqFormula ι_G)) (m : ℕ)
    {nv₀ : RingEqClause → ℕ} (hnv₀ : Primrec nv₀) :
    Primrec fun c : RingEqClause ↦
      c.atoms.foldl
        (compileRingAtomsAcc Φ_add Φ_mul relSpecs (max m c.varBound) (max m c.varBound + 1))
        (true, nv₀ c, ([] : List (List ℕ × GroupEqFormula ι_G))) := by
  have hB : Primrec fun c : RingEqClause ↦ max m c.varBound :=
    primrec₂_max.comp (Primrec.const m) primrec_ringEqClause_varBound
  have hwlist := primrec_compileRingTermList Φ_add Φ_mul
  let nilCs : List (List ℕ × GroupEqFormula ι_G) := []
  have hrelGet : Primrec fun x : ℕ ×
      ((Bool × ℕ × List (List ℕ × GroupEqFormula ι_G)) × RingRelAtom) ↦
      relSpecs[x.2.2.rel]? :=
    (Primrec.list_getElem?₁ relSpecs).comp
      (RingRelAtom.primrec_rel.comp (Primrec.snd.comp Primrec.snd))
  have hbranch : Primrec₂ fun (x : ℕ ×
      ((Bool × ℕ × List (List ℕ × GroupEqFormula ι_G)) × RingRelAtom))
      (sp : ℕ × GroupEqFormula ι_G) ↦
      if x.2.2.args.length = sp.1 then
        let r := compileRingTermList Φ_add Φ_mul x.1 (x.1 + 1) x.2.1.2.1 x.2.2.args
        (true, r.2.1, x.2.1.2.2 ++ (r.1, sp.2) :: r.2.2)
      else (false, x.2.1.2) :=
    Primrec₂.mk <| Primrec.ite
      (Primrec.eq.comp (Primrec.list_length.comp
        (RingRelAtom.primrec_args.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
        (Primrec.fst.comp Primrec.snd))
      (let st := Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      let r := Primrec.comp hwlist
        ((Primrec.pair
          (Primrec.pair (Primrec.fst.comp Primrec.fst)
            (Primrec.succ.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.fst.comp st)).pair
          (RingRelAtom.primrec_args.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
      (Primrec.const true).pair ((Primrec.fst.comp (Primrec.snd.comp r)).pair
        (Primrec.list_append.comp (Primrec.snd.comp st)
          (Primrec.list_cons.comp ((Primrec.fst.comp r).pair (Primrec.snd.comp Primrec.snd))
            (Primrec.snd.comp (Primrec.snd.comp r))))))
      (Primrec.pair (Primrec.const false)
        (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))
  have hatomStep : Primrec₂ fun (B₀ : ℕ)
      (p : (Bool × ℕ × List (List ℕ × GroupEqFormula ι_G)) × RingRelAtom) ↦
      compileRingAtomsAcc Φ_add Φ_mul relSpecs B₀ (B₀ + 1) p.1 p.2 :=
    Primrec₂.mk <| (Primrec.cond
      (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.option_casesOn hrelGet
        (Primrec.pair (Primrec.const false) (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
        hbranch)
      (Primrec.fst.comp Primrec.snd)).of_eq fun x ↦ by
        rcases x with ⟨B₀, ⟨⟨b, nv, acc⟩, a⟩⟩
        cases b
        · rfl
        · cases h : relSpecs[a.rel]? <;> simp [compileRingAtomsAcc, h]
  have hatomFoldStep : Primrec₂ fun (c : RingEqClause)
      (sb : (Bool × ℕ × List (List ℕ × GroupEqFormula ι_G)) × RingRelAtom) ↦
      compileRingAtomsAcc Φ_add Φ_mul relSpecs (max m c.varBound) (max m c.varBound + 1)
        sb.1 sb.2 :=
    Primrec₂.mk <| Primrec.comp hatomStep ((hB.comp Primrec.fst).pair Primrec.snd)
  exact Primrec.list_foldl RingEqClause.primrec_atoms
    (Primrec.pair (Primrec.const true) (Primrec.pair hnv₀ (Primrec.const nilCs)))
    hatomFoldStep

private lemma primrec_compileRingClause {ι_G : Type*} [Primcodable ι_G]
    (n : ℕ) (Φ_D Φ_add Φ_mul Φ_eq Φ_one : GroupEqFormula ι_G)
    (relSpecs : List (ℕ × GroupEqFormula ι_G)) (m : ℕ) :
    Primrec (compileRingClause n Φ_D Φ_add Φ_mul Φ_eq Φ_one relSpecs m) := by
  have hB : Primrec fun c : RingEqClause ↦ max m c.varBound :=
    primrec₂_max.comp (Primrec.const m) primrec_ringEqClause_varBound
  let nilN : List ℕ := []
  have hinit : Primrec fun c : RingEqClause ↦
      (([max m c.varBound, max m c.varBound, max m c.varBound], Φ_add) ::
        ([max m c.varBound + 1], Φ_one) ::
        ((List.range (max m c.varBound)).map fun u ↦ ([u], Φ_D))) :=
    Primrec.list_cons.comp
      ((Primrec.list_cons.comp hB (Primrec.list_cons.comp hB
        (Primrec.list_cons.comp hB (Primrec.const nilN)))).pair (Primrec.const Φ_add))
      (Primrec.list_cons.comp
        ((Primrec.list_cons.comp (Primrec.succ.comp hB) (Primrec.const nilN)).pair
          (Primrec.const Φ_one))
        (Primrec.list_map (Primrec.list_range.comp hB)
          (Primrec₂.mk <|
            (Primrec.list_cons.comp Primrec.snd (Primrec.const nilN)).pair (Primrec.const Φ_D))))
  have heqRes := primrec_compileRingEqs Φ_add Φ_mul Φ_eq m
  have hatomRes := primrec_compileRingAtoms Φ_add Φ_mul relSpecs m (Primrec.fst.comp heqRes)
  refine (Primrec.cond (Primrec.fst.comp hatomRes)
    (Primrec.comp (primrec₂_compileConjuncts n)
      ((Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.snd.comp hatomRes)) (Primrec.const n)).pair
        (Primrec.list_append.comp
          (Primrec.list_append.comp (Primrec.snd.comp (Primrec.snd.comp hatomRes))
            (Primrec.snd.comp heqRes))
          hinit)))
    (Primrec.const ([] : GroupEqFormula ι_G))).of_eq fun c ↦ ?_
  dsimp only [compileRingClause]
  have heq := compileRingEqs_eq_foldl Φ_add Φ_mul Φ_eq (max m c.varBound) (max m c.varBound + 1)
    c.eqs (max m c.varBound + 2) []
  have heq₁ : (c.eqs.foldl (compileRingEqsAcc Φ_add Φ_mul Φ_eq (max m c.varBound)
      (max m c.varBound + 1)) (max m c.varBound + 2, [])).1 =
      (compileRingEqs Φ_add Φ_mul Φ_eq (max m c.varBound) (max m c.varBound + 1)
        (max m c.varBound + 2) c.eqs).1 := congrArg Prod.fst heq
  have heq₂ : (c.eqs.foldl (compileRingEqsAcc Φ_add Φ_mul Φ_eq (max m c.varBound)
      (max m c.varBound + 1)) (max m c.varBound + 2, [])).2 =
      (compileRingEqs Φ_add Φ_mul Φ_eq (max m c.varBound) (max m c.varBound + 1)
        (max m c.varBound + 2) c.eqs).2 := by simpa using congrArg Prod.snd heq
  rw [heq₁, heq₂]
  have hatom := compileRingAtoms_eq_foldl Φ_add Φ_mul relSpecs (max m c.varBound)
    (max m c.varBound + 1) c.atoms
    (compileRingEqs Φ_add Φ_mul Φ_eq (max m c.varBound) (max m c.varBound + 1)
      (max m c.varBound + 2) c.eqs).1 []
  dsimp only at hatom
  rw [hatom.1]
  cases hok : (compileRingAtoms Φ_add Φ_mul relSpecs (max m c.varBound)
      (max m c.varBound + 1)
      (compileRingEqs Φ_add Φ_mul Φ_eq (max m c.varBound) (max m c.varBound + 1)
        (max m c.varBound + 2) c.eqs).1 c.atoms).1 with
  | false => rfl
  | true =>
    have h2 := hatom.2 hok
    have ha₁ := congrArg Prod.fst h2
    have ha₂ : (c.atoms.foldl (compileRingAtomsAcc Φ_add Φ_mul relSpecs (max m c.varBound)
        (max m c.varBound + 1)) (true, (compileRingEqs Φ_add Φ_mul Φ_eq (max m c.varBound)
          (max m c.varBound + 1) (max m c.varBound + 2) c.eqs).1, [])).2.2 =
        (compileRingAtoms Φ_add Φ_mul relSpecs (max m c.varBound) (max m c.varBound + 1)
          (compileRingEqs Φ_add Φ_mul Φ_eq (max m c.varBound) (max m c.varBound + 1)
            (max m c.varBound + 2) c.eqs).1 c.atoms).2.2 := by
      simpa using congrArg Prod.snd h2
    simp only [Bool.cond_true, ↓reduceIte]
    rw [ha₁, ha₂]

/-- Primitive-recursive many-one reducibility of ring formula satisfiability to group formula
satisfiability for any PE-interpretable ring `(R_ring, R_rel)` inside `(G, P_G, R_G)`. -/
theorem manyOneReducible_formula_of_isPEInterpretableRing (R_ring : Type*) {G ι_G : Type*}
    [Ring R_ring] [Group G] [Primcodable ι_G]
    (R_rel : List (RelSpec R_ring)) (P_G : Group.Generators G ι_G) (R_G : List (RelSpec G))
    (h : IsPEInterpretableRing R_ring R_rel P_G R_G) :
    ManyOneReducible (fun Φ : RingEqFormula ↦ Φ.IsSatisfiable R_ring R_rel)
      (fun Ψ : GroupEqFormula ι_G ↦ Ψ.IsSatisfiable P_G R_G) := by
  classical
  obtain ⟨n, D, φ, hsurj, hD, hadd, hmul, heq, hrels⟩ := h
  obtain ⟨Φ_D, hΦ_D⟩ := hD
  obtain ⟨Φ_add, hΦ_add⟩ := hadd
  obtain ⟨Φ_mul, hΦ_mul⟩ := hmul
  obtain ⟨Φ_eq, hΦ_eq⟩ := heq
  obtain ⟨⟨d_one, hd_one⟩, hφ_one⟩ := hsurj 1
  choose oneW honeW using fun j : Fin n ↦ P_G.lift_surjective (d_one j)
  have hrel_ex : ∀ idx : Fin R_rel.length, ∃ Φ_r : GroupEqFormula ι_G,
      ∀ a : Fin (R_rel[idx.val].1 * n) → G, a ∈ interpTuplePred D φ R_rel[idx.val].2 ↔
        ∃ σ : ℕ → G, (∀ p : Fin (R_rel[idx.val].1 * n), σ p.val = a p) ∧ Φ_r.Satisfies P_G R_G σ :=
    fun idx ↦ hrels R_rel[idx.val] (List.getElem_mem idx.isLt)
  choose Φ_rel_fn hΦ_rel_fn using hrel_ex
  let Φ_rels : List (GroupEqFormula ι_G) := (List.finRange R_rel.length).map Φ_rel_fn
  have hlen_rels : Φ_rels.length = R_rel.length := by simp [Φ_rels]
  let Φ_one := substSecondFormula n oneW Φ_eq
  let relSpecs := List.zipWith (fun r Φ_r ↦ (r.1, Φ_r)) R_rel Φ_rels
  let compC := compileRingClause n Φ_D Φ_add Φ_mul Φ_eq Φ_one relSpecs 0
  let compF : RingEqFormula → GroupEqFormula ι_G := fun Φ ↦ Φ.flatMap compC
  have hcompF : Primrec compF :=
    Primrec.list_flatMap Primrec.id
      (Primrec₂.mk <| (primrec_compileRingClause n Φ_D Φ_add Φ_mul Φ_eq Φ_one relSpecs 0).comp
        Primrec.snd)
  refine ⟨compF, hcompF.to_comp, fun Φ ↦ ?_⟩
  have hclause (c : RingEqClause) :=
    compileRingClause_spec R_rel P_G R_G hsurj honeW ⟨hd_one, hφ_one⟩ hΦ_D hΦ_add hΦ_mul hΦ_eq
      hlen_rels (fun idx hi ↦ by simpa [Φ_rels] using hΦ_rel_fn ⟨idx, hi⟩) 0 c
      (fun p ↦ Fin.elim0 (p.cast (Nat.zero_mul n)))
  simp only [RingEqFormula.isSatisfiable_def, RingEqFormula.satisfies_def,
    GroupEqFormula.isSatisfiable_def, GroupEqFormula.satisfies_def, compF, List.mem_flatMap]
  constructor
  · rintro ⟨σ_R, c, hc, hsat⟩
    obtain ⟨σ_G, _, c', hc', hcsat⟩ :=
      (hclause c).mp ⟨(fun i ↦ Fin.elim0 i), σ_R, (fun i ↦ Fin.elim0 i), hsat⟩
    exact ⟨σ_G, c', ⟨c, hc, hc'⟩, hcsat⟩
  · rintro ⟨σ_G, c', ⟨c, hc, hc'⟩, hcsat⟩
    obtain ⟨_, σ_R, _, hsat⟩ :=
      (hclause c).mpr ⟨σ_G, (fun p ↦ Fin.elim0 (p.cast (Nat.zero_mul n))), c', hc', hcsat⟩
    exact ⟨σ_R, c, hc, hsat⟩

/-- **Decidability Transfer for Rings**: if a ring with
relations `(R_ring, R_rel)` is PE-interpretable in `(G, P_G, R_G)`, then decidability of
`DP(G, R_G)` implies decidability of `DP(R_ring, R_rel)`. -/
theorem isDecidableRingDP_of_isPEInterpretableRing (R_ring : Type*) {G ι_G : Type*}
    [Ring R_ring] [Group G] [Primcodable ι_G]
    (R_rel : List (RelSpec R_ring)) (P_G : Group.Generators G ι_G) (R_G : List (RelSpec G))
    (h : IsPEInterpretableRing R_ring R_rel P_G R_G) (hG : IsDecidableDP P_G R_G) :
    IsDecidableRingDP R_ring R_rel :=
  (isDecidableRingDP_iff_formula R_ring R_rel).mpr <|
    ComputablePred.computable_of_manyOneReducible
      (manyOneReducible_formula_of_isPEInterpretableRing R_ring R_rel P_G R_G h)
      ((isDecidableDP_iff_formula P_G R_G).mp hG)

/-- **Undecidability via PE-Interpretation of `ℤ`**: if
the ring `ℤ` (with no auxiliary relations) is PE-interpretable in `(G, P_G, R_G)`, then
`DP(G, R_G)` is undecidable. -/
theorem not_isDecidableDP_of_isPEInterpretableRing_int {G ι_G : Type*} [Group G] [Primcodable ι_G]
    (P_G : Group.Generators G ι_G) (R_G : List (RelSpec G))
    (h : IsPEInterpretableRing ℤ [] P_G R_G) : ¬ IsDecidableDP P_G R_G :=
  fun hG ↦ not_isDecidableRingDP_int (isDecidableRingDP_of_isPEInterpretableRing ℤ [] P_G R_G h hG)
