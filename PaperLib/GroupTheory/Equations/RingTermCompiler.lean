module

public import PaperLib.GroupTheory.Equations.ConjunctCompiler

import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding

/-!
# Syntactic Ring Term Compiler for PE-Interpretations

Compiles integer constants (`compileNatConst`, `compileIntConst`) and arbitrary `RingEqTerm`
expressions (`compileRingTerm`) into disjoint-variable group-equation conjuncts, proves their
variable-bound, soundness, and completeness invariants, and establishes primitive recursiveness of
`compileRingTerm` via a shift-invariant raw compiler (`compileRingTermRaw`, `resolveRaw`,
`primrec_compileRingTerm`).

## Main declarations

- `compileNatConst`, `compileIntConst`, `compileRingTerm`.
- `compileRingTerm_bound`, `compileRingTerm_forward`, `compileRingTerm_backward`.
- `primrec_compileRingTerm`.

## References

* Laura Ciobanu, Albert Garreta, *Group equations with abelian predicates*, arXiv:2204.13946
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Encodable

/-- Block equality on `u < nv` when two valuations agree below `nv * n`. -/
lemma ring_block_congr_lt {G : Type*} {n nv u : ℕ} {σ₁ σ₂ : ℕ → G}
    (h : ∀ v < nv * n, σ₁ v = σ₂ v) (hu : u < nv) :
    (fun j : Fin n ↦ σ₁ (blockVar n u j)) = (fun j : Fin n ↦ σ₂ (blockVar n u j)) := by
  ext j; exact h _ (blockVar_lt j hu)

/-! ### Syntactic Ring Term Compilation -/

/-- Compile a nonnegative integer constant `k : ℕ` into group-equation conjuncts using zero
block `z` and one block `o`. -/
def compileNatConst {ι_G : Type*} (Φ_add : GroupEqFormula ι_G) (z o nv : ℕ) :
    ℕ → ℕ × ℕ × List (List ℕ × GroupEqFormula ι_G)
  | 0 => (z, nv, [])
  | k + 1 =>
    let r := compileNatConst Φ_add z o nv k
    (r.2.1, r.2.1 + 1, ([r.1, o, r.2.1], Φ_add) :: r.2.2)

@[simp] lemma compileNatConst_zero {ι_G : Type*} (Φ_add : GroupEqFormula ι_G) (z o nv : ℕ) :
    compileNatConst Φ_add z o nv 0 = (z, nv, []) := rfl

/-- Compile an integer constant `c : ℤ` into group-equation conjuncts. -/
def compileIntConst {ι_G : Type*} (Φ_add : GroupEqFormula ι_G) (z o nv : ℕ) (c : ℤ) :
    ℕ × ℕ × List (List ℕ × GroupEqFormula ι_G) :=
  if (c.natAbs : ℤ) = c then compileNatConst Φ_add z o nv c.natAbs
  else
    let r := compileNatConst Φ_add z o nv c.natAbs
    (r.2.1, r.2.1 + 1, ([r.2.1, r.1, z], Φ_add) :: r.2.2)

/-- Compile a `RingEqTerm` into group-equation conjuncts using zero block `z`, one block `o`,
and fresh-variable counter `nv`. -/
def compileRingTerm {ι_G : Type*} (Φ_add Φ_mul : GroupEqFormula ι_G) (z o nv : ℕ) :
    RingEqTerm → ℕ × ℕ × List (List ℕ × GroupEqFormula ι_G)
  | .var i => (i, nv, [])
  | .const c => compileIntConst Φ_add z o nv c
  | .add t₁ t₂ =>
    let r₁ := compileRingTerm Φ_add Φ_mul z o nv t₁
    let r₂ := compileRingTerm Φ_add Φ_mul z o r₁.2.1 t₂
    (r₂.2.1, r₂.2.1 + 1, ([r₁.1, r₂.1, r₂.2.1], Φ_add) :: (r₂.2.2 ++ r₁.2.2))
  | .mul t₁ t₂ =>
    let r₁ := compileRingTerm Φ_add Φ_mul z o nv t₁
    let r₂ := compileRingTerm Φ_add Φ_mul z o r₁.2.1 t₂
    (r₂.2.1, r₂.2.1 + 1, ([r₁.1, r₂.1, r₂.2.1], Φ_mul) :: (r₂.2.2 ++ r₁.2.2))
  | .neg t =>
    let r := compileRingTerm Φ_add Φ_mul z o nv t
    (r.2.1, r.2.1 + 1, ([r.2.1, r.1, z], Φ_add) :: r.2.2)

@[simp] lemma compileRingTerm_var {ι_G : Type*} (Φ_add Φ_mul : GroupEqFormula ι_G)
    (z o nv i : ℕ) : compileRingTerm Φ_add Φ_mul z o nv (.var i) = (i, nv, []) := rfl

@[simp] lemma compileRingTerm_const {ι_G : Type*} (Φ_add Φ_mul : GroupEqFormula ι_G)
    (z o nv : ℕ) (c : ℤ) :
    compileRingTerm Φ_add Φ_mul z o nv (.const c) = compileIntConst Φ_add z o nv c := rfl

private lemma compileNatConst_bound {ι_G : Type*} (Φ_add : GroupEqFormula ι_G)
    {z o nv B : ℕ} (hz : z < B) (ho : o < B) (hB : B ≤ nv) (k : ℕ) :
    let res := compileNatConst Φ_add z o nv k
    nv ≤ res.2.1 ∧ res.1 < res.2.1 ∧ ∀ q ∈ res.2.2, ∀ u ∈ q.1, u < res.2.1 := by
  induction k with
  | zero => exact ⟨le_rfl, hz.trans_le hB, fun _ h ↦ by cases h⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    dsimp only [compileNatConst]
    refine ⟨h1.trans (Nat.le_succ _), Nat.lt_succ_self _, fun q hq u hu ↦ ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq'
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl <;> omega
    · exact (h3 q hq' u hu).trans (Nat.lt_succ_self _)

private lemma compileIntConst_bound {ι_G : Type*} (Φ_add : GroupEqFormula ι_G)
    {z o nv B : ℕ} (hz : z < B) (ho : o < B) (hB : B ≤ nv) (c : ℤ) :
    let res := compileIntConst Φ_add z o nv c
    nv ≤ res.2.1 ∧ res.1 < res.2.1 ∧ ∀ q ∈ res.2.2, ∀ u ∈ q.1, u < res.2.1 := by
  dsimp only [compileIntConst]
  split_ifs
  · exact compileNatConst_bound Φ_add hz ho hB c.natAbs
  · obtain ⟨h1, h2, h3⟩ := compileNatConst_bound Φ_add hz ho hB c.natAbs
    dsimp only
    refine ⟨h1.trans (Nat.le_succ _), Nat.lt_succ_self _, fun q hq u hu ↦ ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq'
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl <;> omega
    · exact (h3 q hq' u hu).trans (Nat.lt_succ_self _)

/-- Fresh-variable bound invariant for `compileRingTerm`. -/
lemma compileRingTerm_bound {ι_G : Type*} (Φ_add Φ_mul : GroupEqFormula ι_G)
    {z o nv B : ℕ} (hz : z < B) (ho : o < B) (hB : B ≤ nv) (t : RingEqTerm)
    (ht : t.varBound ≤ B) :
    let res := compileRingTerm Φ_add Φ_mul z o nv t
    nv ≤ res.2.1 ∧ res.1 < res.2.1 ∧ ∀ q ∈ res.2.2, ∀ u ∈ q.1, u < res.2.1 := by
  induction t generalizing nv with
  | var i =>
    simp only [RingEqTerm.varBound_var] at ht
    dsimp only [compileRingTerm]
    exact ⟨le_rfl, by omega, fun _ h ↦ by cases h⟩
  | const c => exact compileIntConst_bound Φ_add hz ho hB c
  | add t₁ t₂ ih₁ ih₂ =>
    simp only [RingEqTerm.varBound_add] at ht
    obtain ⟨h1a, h1b, h1c⟩ := ih₁ hB (ht.trans' (le_max_left _ _))
    obtain ⟨h2a, h2b, h2c⟩ := ih₂ (hB.trans h1a) (ht.trans' (le_max_right _ _))
    dsimp only [compileRingTerm]
    refine ⟨h1a.trans (h2a.trans (Nat.le_succ _)), Nat.lt_succ_self _, fun q hq u hu ↦ ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq'
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl <;> omega
    · rcases List.mem_append.mp hq' with hq'' | hq''
      · exact (h2c q hq'' u hu).trans (Nat.lt_succ_self _)
      · exact (h1c q hq'' u hu).trans (lt_of_le_of_lt h2a (Nat.lt_succ_self _))
  | mul t₁ t₂ ih₁ ih₂ =>
    simp only [RingEqTerm.varBound_mul] at ht
    obtain ⟨h1a, h1b, h1c⟩ := ih₁ hB (ht.trans' (le_max_left _ _))
    obtain ⟨h2a, h2b, h2c⟩ := ih₂ (hB.trans h1a) (ht.trans' (le_max_right _ _))
    dsimp only [compileRingTerm]
    refine ⟨h1a.trans (h2a.trans (Nat.le_succ _)), Nat.lt_succ_self _, fun q hq u hu ↦ ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq'
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl <;> omega
    · rcases List.mem_append.mp hq' with hq'' | hq''
      · exact (h2c q hq'' u hu).trans (Nat.lt_succ_self _)
      · exact (h1c q hq'' u hu).trans (lt_of_le_of_lt h2a (Nat.lt_succ_self _))
  | neg t ih =>
    simp only [RingEqTerm.varBound_neg] at ht
    obtain ⟨h1, h2, h3⟩ := ih hB ht
    dsimp only [compileRingTerm]
    refine ⟨h1.trans (Nat.le_succ _), Nat.lt_succ_self _, fun q hq u hu ↦ ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq'
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl <;> omega
    · exact (h3 q hq' u hu).trans (Nat.lt_succ_self _)

private lemma compileNatConst_forward {R_ring G ι_G : Type*} [Ring R_ring] [Group G]
    {P_G : Group.Generators G ι_G} {R_G : List (RelSpec G)} {n : ℕ} {D : Set (Fin n → G)}
    {φ : D → R_ring} {Φ_add : GroupEqFormula ι_G}
    (hΦ_add : ∀ a : Fin (3 * n) → G, a ∈ interpTuplePred D φ (fun v ↦ v 0 + v 1 = v 2) ↔
      ∃ σ : ℕ → G, (∀ p : Fin (3 * n), σ p.val = a p) ∧ Φ_add.Satisfies P_G R_G σ)
    {z o nv : ℕ} {σ_G : ℕ → G}
    (hz : ∃ h : (fun j ↦ σ_G (blockVar n z j)) ∈ D, φ ⟨_, h⟩ = 0)
    (ho : ∃ h : (fun j ↦ σ_G (blockVar n o j)) ∈ D, φ ⟨_, h⟩ = 1)
    {k : ℕ} (hsat : ConjSat P_G R_G n σ_G (compileNatConst Φ_add z o nv k).2.2) :
    ∃ hres : (fun j ↦ σ_G (blockVar n (compileNatConst Φ_add z o nv k).1 j)) ∈ D,
      φ ⟨_, hres⟩ = (k : R_ring) := by
  induction k with
  | zero => dsimp only [compileNatConst]; exact ⟨hz.1, by simpa using hz.2⟩
  | succ k ih =>
    dsimp only [compileNatConst] at hsat ⊢
    obtain ⟨hkD, hk_eq⟩ := ih fun q hq ↦ hsat q (List.mem_cons_of_mem _ hq)
    have hadd_sat : ConjSat P_G R_G n σ_G
        [([(compileNatConst Φ_add z o nv k).1, o, (compileNatConst Φ_add z o nv k).2.1], Φ_add)] :=
      fun q hq ↦ hsat q (by rw [List.mem_singleton.mp hq]; exact List.mem_cons_self)
    obtain ⟨hD3, hadd⟩ := (conjSat_singleton_interp hΦ_add (by rfl : [_, o, _].length = 3) σ_G).mp
      hadd_sat
    refine ⟨hD3 2, ?_⟩
    have hadd' : φ ⟨_, hD3 0⟩ + φ ⟨_, hD3 1⟩ = φ ⟨_, hD3 2⟩ := hadd
    rw [show φ ⟨_, hD3 0⟩ = (k : R_ring) from hk_eq,
      show φ ⟨_, hD3 1⟩ = 1 from ho.2] at hadd'
    simpa [Nat.cast_succ] using hadd'.symm

private lemma compileIntConst_forward {R_ring G ι_G : Type*} [Ring R_ring] [Group G]
    {P_G : Group.Generators G ι_G} {R_G : List (RelSpec G)} {n : ℕ} {D : Set (Fin n → G)}
    {φ : D → R_ring} {Φ_add : GroupEqFormula ι_G}
    (hΦ_add : ∀ a : Fin (3 * n) → G, a ∈ interpTuplePred D φ (fun v ↦ v 0 + v 1 = v 2) ↔
      ∃ σ : ℕ → G, (∀ p : Fin (3 * n), σ p.val = a p) ∧ Φ_add.Satisfies P_G R_G σ)
    {z o nv : ℕ} {σ_G : ℕ → G}
    (hz : ∃ h : (fun j ↦ σ_G (blockVar n z j)) ∈ D, φ ⟨_, h⟩ = 0)
    (ho : ∃ h : (fun j ↦ σ_G (blockVar n o j)) ∈ D, φ ⟨_, h⟩ = 1)
    {c : ℤ} (hsat : ConjSat P_G R_G n σ_G (compileIntConst Φ_add z o nv c).2.2) :
    ∃ hres : (fun j ↦ σ_G (blockVar n (compileIntConst Φ_add z o nv c).1 j)) ∈ D,
      φ ⟨_, hres⟩ = (c : R_ring) := by
  dsimp only [compileIntConst] at hsat ⊢
  by_cases hpos : (c.natAbs : ℤ) = c
  · simp only [hpos, ↓reduceIte] at hsat ⊢
    obtain ⟨hres, heq⟩ := compileNatConst_forward hΦ_add hz ho hsat
    refine ⟨hres, heq.trans ?_⟩
    simpa using congrArg (Int.cast : ℤ → R_ring) hpos
  · simp only [hpos, ↓reduceIte] at hsat ⊢
    obtain ⟨hkD, hk_eq⟩ :=
      compileNatConst_forward hΦ_add hz ho (fun q hq ↦ hsat q (List.mem_cons_of_mem _ hq))
    have hadd_sat : ConjSat P_G R_G n σ_G
        [([(compileNatConst Φ_add z o nv c.natAbs).2.1,
           (compileNatConst Φ_add z o nv c.natAbs).1, z], Φ_add)] :=
      fun q hq ↦ hsat q (by rw [List.mem_singleton.mp hq]; exact List.mem_cons_self)
    obtain ⟨hD3, hadd⟩ := (conjSat_singleton_interp hΦ_add (by rfl : [_, _, z].length = 3) σ_G).mp
      hadd_sat
    refine ⟨hD3 0, ?_⟩
    have hadd' : φ ⟨_, hD3 0⟩ + φ ⟨_, hD3 1⟩ = φ ⟨_, hD3 2⟩ := hadd
    rw [show φ ⟨_, hD3 1⟩ = ((c.natAbs : ℕ) : R_ring) from hk_eq,
      show φ ⟨_, hD3 2⟩ = 0 from hz.2] at hadd'
    have hneg : -(c.natAbs : ℤ) = c := by rcases Int.natAbs_eq c with h | h <;> omega
    have hnegR : -((c.natAbs : ℕ) : R_ring) = (c : R_ring) := by
      have : ((-(c.natAbs : ℤ) : ℤ) : R_ring) = (c : R_ring) := congrArg Int.cast hneg
      simpa using this
    exact (eq_neg_of_add_eq_zero_left hadd').trans hnegR

/-- Forward soundness of `compileRingTerm`: satisfying its conjuncts evaluates the output block
to `RingEqTerm.eval σ_R t`. -/
lemma compileRingTerm_forward {R_ring G ι_G : Type*} [Ring R_ring] [Group G]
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
    {t : RingEqTerm} (ht : t.varBound ≤ B)
    (hsat : ConjSat P_G R_G n σ_G (compileRingTerm Φ_add Φ_mul z o nv t).2.2) :
    ∃ hres : (fun j ↦ σ_G (blockVar n (compileRingTerm Φ_add Φ_mul z o nv t).1 j)) ∈ D,
      φ ⟨_, hres⟩ = RingEqTerm.eval σ_R t := by
  induction t generalizing nv with
  | var i =>
    simp only [RingEqTerm.varBound_var] at ht
    exact hσ_R i (by omega)
  | const c => exact compileIntConst_forward hΦ_add hz ho hsat
  | add t₁ t₂ ih₁ ih₂ =>
    simp only [RingEqTerm.varBound_add] at ht
    dsimp only [compileRingTerm] at hsat ⊢
    obtain ⟨h1D, h1_eq⟩ := ih₁ (ht.trans' (le_max_left _ _))
      (fun q hq ↦ hsat q (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr hq))))
    obtain ⟨h2D, h2_eq⟩ := ih₂ (ht.trans' (le_max_right _ _))
      (fun q hq ↦ hsat q (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl hq))))
    have hadd_sat : ConjSat P_G R_G n σ_G
        [([(compileRingTerm Φ_add Φ_mul z o nv t₁).1,
           (compileRingTerm Φ_add Φ_mul z o (compileRingTerm Φ_add Φ_mul z o nv t₁).2.1 t₂).1,
           (compileRingTerm Φ_add Φ_mul z o (compileRingTerm Φ_add Φ_mul z o nv t₁).2.1 t₂).2.1],
          Φ_add)] :=
      fun q hq ↦ hsat q (by rw [List.mem_singleton.mp hq]; exact List.mem_cons_self)
    obtain ⟨hD3, hadd⟩ := (conjSat_singleton_interp hΦ_add (by rfl : [_, _, _].length = 3) σ_G).mp
      hadd_sat
    refine ⟨hD3 2, ?_⟩
    have hadd' : φ ⟨_, hD3 0⟩ + φ ⟨_, hD3 1⟩ = φ ⟨_, hD3 2⟩ := hadd
    rw [show φ ⟨_, hD3 0⟩ = RingEqTerm.eval σ_R t₁ from h1_eq,
      show φ ⟨_, hD3 1⟩ = RingEqTerm.eval σ_R t₂ from h2_eq] at hadd'
    simpa [RingEqTerm.eval_add] using hadd'.symm
  | mul t₁ t₂ ih₁ ih₂ =>
    simp only [RingEqTerm.varBound_mul] at ht
    dsimp only [compileRingTerm] at hsat ⊢
    obtain ⟨h1D, h1_eq⟩ := ih₁ (ht.trans' (le_max_left _ _))
      (fun q hq ↦ hsat q (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr hq))))
    obtain ⟨h2D, h2_eq⟩ := ih₂ (ht.trans' (le_max_right _ _))
      (fun q hq ↦ hsat q (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl hq))))
    have hmul_sat : ConjSat P_G R_G n σ_G
        [([(compileRingTerm Φ_add Φ_mul z o nv t₁).1,
           (compileRingTerm Φ_add Φ_mul z o (compileRingTerm Φ_add Φ_mul z o nv t₁).2.1 t₂).1,
           (compileRingTerm Φ_add Φ_mul z o (compileRingTerm Φ_add Φ_mul z o nv t₁).2.1 t₂).2.1],
          Φ_mul)] :=
      fun q hq ↦ hsat q (by rw [List.mem_singleton.mp hq]; exact List.mem_cons_self)
    obtain ⟨hD3, hmul⟩ := (conjSat_singleton_interp hΦ_mul (by rfl : [_, _, _].length = 3) σ_G).mp
      hmul_sat
    refine ⟨hD3 2, ?_⟩
    have hmul' : φ ⟨_, hD3 0⟩ * φ ⟨_, hD3 1⟩ = φ ⟨_, hD3 2⟩ := hmul
    rw [show φ ⟨_, hD3 0⟩ = RingEqTerm.eval σ_R t₁ from h1_eq,
      show φ ⟨_, hD3 1⟩ = RingEqTerm.eval σ_R t₂ from h2_eq] at hmul'
    simpa [RingEqTerm.eval_mul] using hmul'.symm
  | neg t ih =>
    simp only [RingEqTerm.varBound_neg] at ht
    dsimp only [compileRingTerm] at hsat ⊢
    obtain ⟨htD, ht_eq⟩ := ih ht (fun q hq ↦ hsat q (List.mem_cons_of_mem _ hq))
    have hadd_sat : ConjSat P_G R_G n σ_G
        [([(compileRingTerm Φ_add Φ_mul z o nv t).2.1,
           (compileRingTerm Φ_add Φ_mul z o nv t).1, z], Φ_add)] :=
      fun q hq ↦ hsat q (by rw [List.mem_singleton.mp hq]; exact List.mem_cons_self)
    obtain ⟨hD3, hadd⟩ := (conjSat_singleton_interp hΦ_add (by rfl : [_, _, z].length = 3) σ_G).mp
      hadd_sat
    refine ⟨hD3 0, ?_⟩
    have hadd' : φ ⟨_, hD3 0⟩ + φ ⟨_, hD3 1⟩ = φ ⟨_, hD3 2⟩ := hadd
    rw [show φ ⟨_, hD3 1⟩ = RingEqTerm.eval σ_R t from ht_eq,
      show φ ⟨_, hD3 2⟩ = 0 from hz.2] at hadd'
    simpa [RingEqTerm.eval_neg] using eq_neg_of_add_eq_zero_left hadd'

private lemma compileNatConst_backward {R_ring G ι_G : Type*} [Ring R_ring] [Group G]
    {P_G : Group.Generators G ι_G} {R_G : List (RelSpec G)} {n : ℕ} {D : Set (Fin n → G)}
    {φ : D → R_ring} (hsurj : Function.Surjective φ) {Φ_add : GroupEqFormula ι_G}
    (hΦ_add : ∀ a : Fin (3 * n) → G, a ∈ interpTuplePred D φ (fun v ↦ v 0 + v 1 = v 2) ↔
      ∃ σ : ℕ → G, (∀ p : Fin (3 * n), σ p.val = a p) ∧ Φ_add.Satisfies P_G R_G σ)
    {z o nv B : ℕ} (hzB : z < B) (hoB : o < B) (hBnv : B ≤ nv) (σ_G : ℕ → G)
    (hz : ∃ h : (fun j ↦ σ_G (blockVar n z j)) ∈ D, φ ⟨_, h⟩ = 0)
    (ho : ∃ h : (fun j ↦ σ_G (blockVar n o j)) ∈ D, φ ⟨_, h⟩ = 1) (k : ℕ) :
    let res := compileNatConst Φ_add z o nv k
    ∃ σ_G' : ℕ → G, (∀ v < nv * n, σ_G' v = σ_G v) ∧ ConjSat P_G R_G n σ_G' res.2.2 ∧
      ∃ hres : (fun j ↦ σ_G' (blockVar n res.1 j)) ∈ D, φ ⟨_, hres⟩ = (k : R_ring) := by
  induction k with
  | zero =>
    dsimp only [compileNatConst]
    exact ⟨σ_G, (fun _ _ ↦ rfl), (fun _ h ↦ by cases h), hz.1, by simpa using hz.2⟩
  | succ k ih =>
    obtain ⟨σ₁, hσ₁_lt, hk_sat, hkD, hk_eq⟩ := ih
    obtain ⟨hk_nv, hk_r1, hk_b⟩ := compileNatConst_bound Φ_add hzB hoB hBnv k
    let r := compileNatConst Φ_add z o nv k
    obtain ⟨⟨d_succ, hd_succ⟩, hφ_succ⟩ := hsurj ((k + 1 : ℕ) : R_ring)
    let σ₂ := patchBlock n σ₁ r.2.1 d_succ
    have hσ₂_lt : ∀ v < r.2.1 * n, σ₂ v = σ₁ v := fun v hv ↦ patchBlock_lt σ₁ r.2.1 d_succ hv
    have hσ₂_nv : ∀ v < nv * n, σ₂ v = σ_G v := fun v hv ↦
      (hσ₂_lt v (lt_of_lt_of_le hv (Nat.mul_le_mul_right n hk_nv))).trans (hσ₁_lt v hv)
    have hblk_r1 : (fun j ↦ σ₂ (blockVar n r.1 j)) = (fun j ↦ σ₁ (blockVar n r.1 j)) :=
      ring_block_congr_lt hσ₂_lt hk_r1
    have hblk_o : (fun j ↦ σ₂ (blockVar n o j)) = (fun j ↦ σ_G (blockVar n o j)) :=
      ring_block_congr_lt hσ₂_nv (hoB.trans_le hBnv)
    have hblk_r2 : (fun j ↦ σ₂ (blockVar n r.2.1 j)) = d_succ := by
      ext j; dsimp only [σ₂]; rw [patchBlock_eq_self]
    have hadd_sat : ConjSat P_G R_G n σ₂ [([r.1, o, r.2.1], Φ_add)] := by
      refine (conjSat_singleton_interp hΦ_add (by rfl : [r.1, o, r.2.1].length = 3) σ₂).mpr
        ⟨fun i ↦ by fin_cases i <;>
          [simpa [hblk_r1] using hkD; simpa [hblk_o] using ho.1; simpa [hblk_r2] using hd_succ],
          ?_⟩
      dsimp only [Fin.isValue, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [(congrArg φ (Subtype.ext hblk_r1)).trans hk_eq,
        (congrArg φ (Subtype.ext hblk_o)).trans ho.2,
        (congrArg φ (Subtype.ext hblk_r2)).trans hφ_succ]
      simp [Nat.cast_succ]
    dsimp only [compileNatConst]
    refine ⟨σ₂, hσ₂_nv, fun q hq ↦ ?_, by simpa [r, hblk_r2] using hd_succ,
      (congrArg φ (Subtype.ext hblk_r2)).trans hφ_succ⟩
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact hadd_sat _ (by simp [r])
    · exact conjSat_congr_lt P_G R_G (fun v hv ↦ (hσ₂_lt v hv).symm) hk_b hk_sat _ hq'

private lemma compileIntConst_backward {R_ring G ι_G : Type*} [Ring R_ring] [Group G]
    {P_G : Group.Generators G ι_G} {R_G : List (RelSpec G)} {n : ℕ} {D : Set (Fin n → G)}
    {φ : D → R_ring} (hsurj : Function.Surjective φ) {Φ_add : GroupEqFormula ι_G}
    (hΦ_add : ∀ a : Fin (3 * n) → G, a ∈ interpTuplePred D φ (fun v ↦ v 0 + v 1 = v 2) ↔
      ∃ σ : ℕ → G, (∀ p : Fin (3 * n), σ p.val = a p) ∧ Φ_add.Satisfies P_G R_G σ)
    {z o nv B : ℕ} (hzB : z < B) (hoB : o < B) (hBnv : B ≤ nv) (σ_G : ℕ → G)
    (hz : ∃ h : (fun j ↦ σ_G (blockVar n z j)) ∈ D, φ ⟨_, h⟩ = 0)
    (ho : ∃ h : (fun j ↦ σ_G (blockVar n o j)) ∈ D, φ ⟨_, h⟩ = 1) (c : ℤ) :
    let res := compileIntConst Φ_add z o nv c
    ∃ σ_G' : ℕ → G, (∀ v < nv * n, σ_G' v = σ_G v) ∧ ConjSat P_G R_G n σ_G' res.2.2 ∧
      ∃ hres : (fun j ↦ σ_G' (blockVar n res.1 j)) ∈ D, φ ⟨_, hres⟩ = (c : R_ring) := by
  dsimp only [compileIntConst]
  by_cases hpos : (c.natAbs : ℤ) = c
  · simp only [hpos, ↓reduceIte]
    obtain ⟨σ', hlt, hsat, hres, heq⟩ :=
      compileNatConst_backward hsurj hΦ_add hzB hoB hBnv σ_G hz ho c.natAbs
    refine ⟨σ', hlt, hsat, hres, heq.trans ?_⟩
    simpa using congrArg (Int.cast : ℤ → R_ring) hpos
  · simp only [hpos, ↓reduceIte]
    obtain ⟨σ₁, hσ₁_lt, hk_sat, hkD, hk_eq⟩ :=
      compileNatConst_backward hsurj hΦ_add hzB hoB hBnv σ_G hz ho c.natAbs
    obtain ⟨hk_nv, hk_r1, hk_b⟩ := compileNatConst_bound Φ_add hzB hoB hBnv c.natAbs
    let r := compileNatConst Φ_add z o nv c.natAbs
    obtain ⟨⟨d_neg, hd_neg⟩, hφ_neg⟩ := hsurj (c : R_ring)
    let σ₂ := patchBlock n σ₁ r.2.1 d_neg
    have hσ₂_lt : ∀ v < r.2.1 * n, σ₂ v = σ₁ v := fun v hv ↦ patchBlock_lt σ₁ r.2.1 d_neg hv
    have hσ₂_nv : ∀ v < nv * n, σ₂ v = σ_G v := fun v hv ↦
      (hσ₂_lt v (lt_of_lt_of_le hv (Nat.mul_le_mul_right n hk_nv))).trans (hσ₁_lt v hv)
    have hblk_r1 : (fun j ↦ σ₂ (blockVar n r.1 j)) = (fun j ↦ σ₁ (blockVar n r.1 j)) :=
      ring_block_congr_lt hσ₂_lt hk_r1
    have hblk_z : (fun j ↦ σ₂ (blockVar n z j)) = (fun j ↦ σ_G (blockVar n z j)) :=
      ring_block_congr_lt hσ₂_nv (hzB.trans_le hBnv)
    have hblk_r2 : (fun j ↦ σ₂ (blockVar n r.2.1 j)) = d_neg := by
      ext j; dsimp only [σ₂]; rw [patchBlock_eq_self]
    have hneg : -(c.natAbs : ℤ) = c := by rcases Int.natAbs_eq c with h | h <;> omega
    have hnegR : (c : R_ring) + ((c.natAbs : ℕ) : R_ring) = 0 := by
      have : ((c + (c.natAbs : ℤ) : ℤ) : R_ring) = 0 := by rw [← hneg]; simp
      simpa using this
    have hadd_sat : ConjSat P_G R_G n σ₂ [([r.2.1, r.1, z], Φ_add)] := by
      refine (conjSat_singleton_interp hΦ_add (by rfl : [r.2.1, r.1, z].length = 3) σ₂).mpr
        ⟨fun i ↦ by fin_cases i <;>
          [simpa [hblk_r2] using hd_neg; simpa [hblk_r1] using hkD; simpa [hblk_z] using hz.1],
          ?_⟩
      dsimp only [Fin.isValue, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [(congrArg φ (Subtype.ext hblk_r2)).trans hφ_neg,
        (congrArg φ (Subtype.ext hblk_r1)).trans hk_eq,
        (congrArg φ (Subtype.ext hblk_z)).trans hz.2]
      exact hnegR
    refine ⟨σ₂, hσ₂_nv, fun q hq ↦ ?_, by simpa [r, hblk_r2] using hd_neg,
      (congrArg φ (Subtype.ext hblk_r2)).trans hφ_neg⟩
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact hadd_sat _ (by simp [r])
    · exact conjSat_congr_lt P_G R_G (fun v hv ↦ (hσ₂_lt v hv).symm) hk_b hk_sat _ hq'

/-- Backward completeness of `compileRingTerm`: extending a valuation `σ_G` on fresh blocks `≥ nv`
to realize `RingEqTerm.eval σ_R t`. -/
lemma compileRingTerm_backward {R_ring G ι_G : Type*} [Ring R_ring] [Group G]
    {P_G : Group.Generators G ι_G} {R_G : List (RelSpec G)} {n : ℕ} {D : Set (Fin n → G)}
    {φ : D → R_ring} (hsurj : Function.Surjective φ) {Φ_add Φ_mul : GroupEqFormula ι_G}
    (hΦ_add : ∀ a : Fin (3 * n) → G, a ∈ interpTuplePred D φ (fun v ↦ v 0 + v 1 = v 2) ↔
      ∃ σ : ℕ → G, (∀ p : Fin (3 * n), σ p.val = a p) ∧ Φ_add.Satisfies P_G R_G σ)
    (hΦ_mul : ∀ a : Fin (3 * n) → G, a ∈ interpTuplePred D φ (fun v ↦ v 0 * v 1 = v 2) ↔
      ∃ σ : ℕ → G, (∀ p : Fin (3 * n), σ p.val = a p) ∧ Φ_mul.Satisfies P_G R_G σ)
    {z o nv B : ℕ} (hzB : z < B) (hoB : o < B) (hBnv : B ≤ nv) (σ_G : ℕ → G) (σ_R : ℕ → R_ring)
    (hz : ∃ h : (fun j ↦ σ_G (blockVar n z j)) ∈ D, φ ⟨_, h⟩ = 0)
    (ho : ∃ h : (fun j ↦ σ_G (blockVar n o j)) ∈ D, φ ⟨_, h⟩ = 1)
    (hσ_R : ∀ i < B, ∃ hi : (fun j ↦ σ_G (blockVar n i j)) ∈ D, φ ⟨_, hi⟩ = σ_R i)
    {t : RingEqTerm} (ht : t.varBound ≤ B) :
    let res := compileRingTerm Φ_add Φ_mul z o nv t
    ∃ σ_G' : ℕ → G, (∀ v < nv * n, σ_G' v = σ_G v) ∧ ConjSat P_G R_G n σ_G' res.2.2 ∧
      ∃ hres : (fun j ↦ σ_G' (blockVar n res.1 j)) ∈ D, φ ⟨_, hres⟩ = RingEqTerm.eval σ_R t := by
  induction t generalizing nv σ_G with
  | var i =>
    simp only [RingEqTerm.varBound_var] at ht
    dsimp only [compileRingTerm]
    obtain ⟨hiD, hi_eq⟩ := hσ_R i (by omega)
    exact ⟨σ_G, (fun _ _ ↦ rfl), (fun _ h ↦ by cases h), hiD, hi_eq⟩
  | const c => exact compileIntConst_backward hsurj hΦ_add hzB hoB hBnv σ_G hz ho c
  | add t₁ t₂ ih₁ ih₂ =>
    simp only [RingEqTerm.varBound_add] at ht
    have ht₁ : t₁.varBound ≤ B := ht.trans' (le_max_left _ _)
    have ht₂ : t₂.varBound ≤ B := ht.trans' (le_max_right _ _)
    obtain ⟨σ₁, hσ₁_lt, h1_sat, h1D, h1_eq⟩ := ih₁ hBnv σ_G hz ho hσ_R ht₁
    obtain ⟨h1a, h1b, h1c⟩ := compileRingTerm_bound Φ_add Φ_mul hzB hoB hBnv t₁ ht₁
    obtain ⟨h2a, h2b, h2c⟩ := compileRingTerm_bound Φ_add Φ_mul hzB hoB (hBnv.trans h1a) t₂ ht₂
    have hz₁ : ∃ h : (fun j ↦ σ₁ (blockVar n z j)) ∈ D, φ ⟨_, h⟩ = 0 := by
      have hblk := ring_block_congr_lt hσ₁_lt (hzB.trans_le hBnv)
      exact ⟨by simpa [hblk] using hz.1, (congrArg φ (Subtype.ext hblk)).trans hz.2⟩
    have ho₁ : ∃ h : (fun j ↦ σ₁ (blockVar n o j)) ∈ D, φ ⟨_, h⟩ = 1 := by
      have hblk := ring_block_congr_lt hσ₁_lt (hoB.trans_le hBnv)
      exact ⟨by simpa [hblk] using ho.1, (congrArg φ (Subtype.ext hblk)).trans ho.2⟩
    have hσ₁_R : ∀ i < B, ∃ hi : (fun j ↦ σ₁ (blockVar n i j)) ∈ D, φ ⟨_, hi⟩ = σ_R i := by
      intro i hi; obtain ⟨hiD, hi_eq⟩ := hσ_R i hi
      have hblk := ring_block_congr_lt hσ₁_lt (hi.trans_le hBnv)
      exact ⟨by simpa [hblk] using hiD, (congrArg φ (Subtype.ext hblk)).trans hi_eq⟩
    obtain ⟨σ₂, hσ₂_lt, h2_sat, h2D, h2_eq⟩ := ih₂ (hBnv.trans h1a) σ₁ hz₁ ho₁ hσ₁_R ht₂
    let r₁ := compileRingTerm Φ_add Φ_mul z o nv t₁
    let r₂ := compileRingTerm Φ_add Φ_mul z o r₁.2.1 t₂
    obtain ⟨⟨d_val, hd_val⟩, hφ_val⟩ := hsurj (RingEqTerm.eval σ_R (.add t₁ t₂))
    let σ₃ := patchBlock n σ₂ r₂.2.1 d_val
    have hσ₃_lt : ∀ v < r₂.2.1 * n, σ₃ v = σ₂ v := fun v hv ↦ patchBlock_lt σ₂ r₂.2.1 d_val hv
    have hσ₃_r₁ : ∀ v < r₁.2.1 * n, σ₃ v = σ₁ v := fun v hv ↦
      (hσ₃_lt v (lt_of_lt_of_le hv (Nat.mul_le_mul_right n h2a))).trans (hσ₂_lt v hv)
    have hσ₃_nv : ∀ v < nv * n, σ₃ v = σ_G v := fun v hv ↦
      (hσ₃_r₁ v (lt_of_lt_of_le hv (Nat.mul_le_mul_right n h1a))).trans (hσ₁_lt v hv)
    have hblk_r₁ : (fun j ↦ σ₃ (blockVar n r₁.1 j)) = (fun j ↦ σ₁ (blockVar n r₁.1 j)) :=
      ring_block_congr_lt hσ₃_r₁ h1b
    have hblk_r₂ : (fun j ↦ σ₃ (blockVar n r₂.1 j)) = (fun j ↦ σ₂ (blockVar n r₂.1 j)) :=
      ring_block_congr_lt hσ₃_lt h2b
    have hblk_out : (fun j ↦ σ₃ (blockVar n r₂.2.1 j)) = d_val := by
      ext j; dsimp only [σ₃]; rw [patchBlock_eq_self]
    have hadd_sat : ConjSat P_G R_G n σ₃ [([r₁.1, r₂.1, r₂.2.1], Φ_add)] := by
      refine (conjSat_singleton_interp hΦ_add (by rfl : [r₁.1, r₂.1, r₂.2.1].length = 3) σ₃).mpr
        ⟨fun i ↦ by fin_cases i <;>
          [simpa [hblk_r₁] using h1D; simpa [hblk_r₂] using h2D; simpa [hblk_out] using hd_val],
          ?_⟩
      dsimp only [Fin.isValue, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [(congrArg φ (Subtype.ext hblk_r₁)).trans h1_eq,
        (congrArg φ (Subtype.ext hblk_r₂)).trans h2_eq,
        (congrArg φ (Subtype.ext hblk_out)).trans hφ_val]
      rfl
    dsimp only [compileRingTerm]
    refine ⟨σ₃, hσ₃_nv, fun q hq ↦ ?_, by simpa [r₁, r₂, hblk_out] using hd_val,
      (congrArg φ (Subtype.ext hblk_out)).trans hφ_val⟩
    simp only [List.mem_cons, List.mem_append] at hq
    rcases hq with rfl | hq' | hq'
    · exact hadd_sat _ (by simp [r₁, r₂])
    · exact conjSat_congr_lt P_G R_G (fun v hv ↦ (hσ₃_lt v hv).symm) h2c h2_sat _ hq'
    · exact conjSat_congr_lt P_G R_G (fun v hv ↦ (hσ₃_r₁ v hv).symm) h1c h1_sat _ hq'
  | mul t₁ t₂ ih₁ ih₂ =>
    simp only [RingEqTerm.varBound_mul] at ht
    have ht₁ : t₁.varBound ≤ B := ht.trans' (le_max_left _ _)
    have ht₂ : t₂.varBound ≤ B := ht.trans' (le_max_right _ _)
    obtain ⟨σ₁, hσ₁_lt, h1_sat, h1D, h1_eq⟩ := ih₁ hBnv σ_G hz ho hσ_R ht₁
    obtain ⟨h1a, h1b, h1c⟩ := compileRingTerm_bound Φ_add Φ_mul hzB hoB hBnv t₁ ht₁
    obtain ⟨h2a, h2b, h2c⟩ := compileRingTerm_bound Φ_add Φ_mul hzB hoB (hBnv.trans h1a) t₂ ht₂
    have hz₁ : ∃ h : (fun j ↦ σ₁ (blockVar n z j)) ∈ D, φ ⟨_, h⟩ = 0 := by
      have hblk := ring_block_congr_lt hσ₁_lt (hzB.trans_le hBnv)
      exact ⟨by simpa [hblk] using hz.1, (congrArg φ (Subtype.ext hblk)).trans hz.2⟩
    have ho₁ : ∃ h : (fun j ↦ σ₁ (blockVar n o j)) ∈ D, φ ⟨_, h⟩ = 1 := by
      have hblk := ring_block_congr_lt hσ₁_lt (hoB.trans_le hBnv)
      exact ⟨by simpa [hblk] using ho.1, (congrArg φ (Subtype.ext hblk)).trans ho.2⟩
    have hσ₁_R : ∀ i < B, ∃ hi : (fun j ↦ σ₁ (blockVar n i j)) ∈ D, φ ⟨_, hi⟩ = σ_R i := by
      intro i hi; obtain ⟨hiD, hi_eq⟩ := hσ_R i hi
      have hblk := ring_block_congr_lt hσ₁_lt (hi.trans_le hBnv)
      exact ⟨by simpa [hblk] using hiD, (congrArg φ (Subtype.ext hblk)).trans hi_eq⟩
    obtain ⟨σ₂, hσ₂_lt, h2_sat, h2D, h2_eq⟩ := ih₂ (hBnv.trans h1a) σ₁ hz₁ ho₁ hσ₁_R ht₂
    let r₁ := compileRingTerm Φ_add Φ_mul z o nv t₁
    let r₂ := compileRingTerm Φ_add Φ_mul z o r₁.2.1 t₂
    obtain ⟨⟨d_val, hd_val⟩, hφ_val⟩ := hsurj (RingEqTerm.eval σ_R (.mul t₁ t₂))
    let σ₃ := patchBlock n σ₂ r₂.2.1 d_val
    have hσ₃_lt : ∀ v < r₂.2.1 * n, σ₃ v = σ₂ v := fun v hv ↦ patchBlock_lt σ₂ r₂.2.1 d_val hv
    have hσ₃_r₁ : ∀ v < r₁.2.1 * n, σ₃ v = σ₁ v := fun v hv ↦
      (hσ₃_lt v (lt_of_lt_of_le hv (Nat.mul_le_mul_right n h2a))).trans (hσ₂_lt v hv)
    have hσ₃_nv : ∀ v < nv * n, σ₃ v = σ_G v := fun v hv ↦
      (hσ₃_r₁ v (lt_of_lt_of_le hv (Nat.mul_le_mul_right n h1a))).trans (hσ₁_lt v hv)
    have hblk_r₁ : (fun j ↦ σ₃ (blockVar n r₁.1 j)) = (fun j ↦ σ₁ (blockVar n r₁.1 j)) :=
      ring_block_congr_lt hσ₃_r₁ h1b
    have hblk_r₂ : (fun j ↦ σ₃ (blockVar n r₂.1 j)) = (fun j ↦ σ₂ (blockVar n r₂.1 j)) :=
      ring_block_congr_lt hσ₃_lt h2b
    have hblk_out : (fun j ↦ σ₃ (blockVar n r₂.2.1 j)) = d_val := by
      ext j; dsimp only [σ₃]; rw [patchBlock_eq_self]
    have hmul_sat : ConjSat P_G R_G n σ₃ [([r₁.1, r₂.1, r₂.2.1], Φ_mul)] := by
      refine (conjSat_singleton_interp hΦ_mul (by rfl : [r₁.1, r₂.1, r₂.2.1].length = 3) σ₃).mpr
        ⟨fun i ↦ by fin_cases i <;>
          [simpa [hblk_r₁] using h1D; simpa [hblk_r₂] using h2D; simpa [hblk_out] using hd_val],
          ?_⟩
      dsimp only [Fin.isValue, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [(congrArg φ (Subtype.ext hblk_r₁)).trans h1_eq,
        (congrArg φ (Subtype.ext hblk_r₂)).trans h2_eq,
        (congrArg φ (Subtype.ext hblk_out)).trans hφ_val]
      rfl
    dsimp only [compileRingTerm]
    refine ⟨σ₃, hσ₃_nv, fun q hq ↦ ?_, by simpa [r₁, r₂, hblk_out] using hd_val,
      (congrArg φ (Subtype.ext hblk_out)).trans hφ_val⟩
    simp only [List.mem_cons, List.mem_append] at hq
    rcases hq with rfl | hq' | hq'
    · exact hmul_sat _ (by simp [r₁, r₂])
    · exact conjSat_congr_lt P_G R_G (fun v hv ↦ (hσ₃_lt v hv).symm) h2c h2_sat _ hq'
    · exact conjSat_congr_lt P_G R_G (fun v hv ↦ (hσ₃_r₁ v hv).symm) h1c h1_sat _ hq'
  | neg t ih =>
    simp only [RingEqTerm.varBound_neg] at ht
    obtain ⟨σ₁, hσ₁_lt, h1_sat, h1D, h1_eq⟩ := ih hBnv σ_G hz ho hσ_R ht
    obtain ⟨h1a, h1b, h1c⟩ := compileRingTerm_bound Φ_add Φ_mul hzB hoB hBnv t ht
    let r := compileRingTerm Φ_add Φ_mul z o nv t
    obtain ⟨⟨d_neg, hd_neg⟩, hφ_neg⟩ := hsurj (RingEqTerm.eval σ_R (.neg t))
    let σ₂ := patchBlock n σ₁ r.2.1 d_neg
    have hσ₂_lt : ∀ v < r.2.1 * n, σ₂ v = σ₁ v := fun v hv ↦ patchBlock_lt σ₁ r.2.1 d_neg hv
    have hσ₂_nv : ∀ v < nv * n, σ₂ v = σ_G v := fun v hv ↦
      (hσ₂_lt v (lt_of_lt_of_le hv (Nat.mul_le_mul_right n h1a))).trans (hσ₁_lt v hv)
    have hblk_r1 : (fun j ↦ σ₂ (blockVar n r.1 j)) = (fun j ↦ σ₁ (blockVar n r.1 j)) :=
      ring_block_congr_lt hσ₂_lt h1b
    have hblk_z : (fun j ↦ σ₂ (blockVar n z j)) = (fun j ↦ σ_G (blockVar n z j)) :=
      ring_block_congr_lt hσ₂_nv (hzB.trans_le hBnv)
    have hblk_r2 : (fun j ↦ σ₂ (blockVar n r.2.1 j)) = d_neg := by
      ext j; dsimp only [σ₂]; rw [patchBlock_eq_self]
    have hadd_sat : ConjSat P_G R_G n σ₂ [([r.2.1, r.1, z], Φ_add)] := by
      refine (conjSat_singleton_interp hΦ_add (by rfl : [r.2.1, r.1, z].length = 3) σ₂).mpr
        ⟨fun i ↦ by fin_cases i <;>
          [simpa [hblk_r2] using hd_neg; simpa [hblk_r1] using h1D; simpa [hblk_z] using hz.1],
          ?_⟩
      dsimp only [Fin.isValue, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [(congrArg φ (Subtype.ext hblk_r2)).trans hφ_neg,
        (congrArg φ (Subtype.ext hblk_r1)).trans h1_eq,
        (congrArg φ (Subtype.ext hblk_z)).trans hz.2]
      simp [RingEqTerm.eval_neg]
    dsimp only [compileRingTerm]
    refine ⟨σ₂, hσ₂_nv, fun q hq ↦ ?_, by simpa [r, hblk_r2] using hd_neg,
      (congrArg φ (Subtype.ext hblk_r2)).trans hφ_neg⟩
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact hadd_sat _ (by simp [r])
    · exact conjSat_congr_lt P_G R_G (fun v hv ↦ (hσ₂_lt v hv).symm) h1c h1_sat _ hq'

/-! ### Primitive Recursiveness of `compileRingTerm` -/

private def compileNatConstRaw : ℕ → (ℕ ⊕ ℕ) × ℕ × List (List (ℕ ⊕ ℕ) × Bool)
  | 0 => (.inl 0, 0, [])
  | k + 1 =>
    let r := compileNatConstRaw k
    (.inr r.2.1, r.2.1 + 1, ([r.1, .inl 1, .inr r.2.1], false) :: r.2.2)

private def compileIntConstRaw (c : ℤ) : (ℕ ⊕ ℕ) × ℕ × List (List (ℕ ⊕ ℕ) × Bool) :=
  if (c.natAbs : ℤ) = c then compileNatConstRaw c.natAbs
  else
    let r := compileNatConstRaw c.natAbs
    (.inr r.2.1, r.2.1 + 1, ([.inr r.2.1, r.1, .inl 0], false) :: r.2.2)

private def shiftRawIdx (d : ℕ) : ℕ ⊕ ℕ → ℕ ⊕ ℕ
  | .inl u => .inl u
  | .inr f => .inr (f + d)

private def shiftRawRes (d : ℕ) (r : (ℕ ⊕ ℕ) × ℕ × List (List (ℕ ⊕ ℕ) × Bool)) :
    (ℕ ⊕ ℕ) × ℕ × List (List (ℕ ⊕ ℕ) × Bool) :=
  (shiftRawIdx d r.1, r.2.1 + d, r.2.2.map fun q ↦ (q.1.map (shiftRawIdx d), q.2))

private def compileRingTermRaw : RingEqTerm → (ℕ ⊕ ℕ) × ℕ × List (List (ℕ ⊕ ℕ) × Bool)
  | .var i => (.inl (i + 2), 0, [])
  | .const c => compileIntConstRaw c
  | .add t₁ t₂ =>
    let r₁ := compileRingTermRaw t₁
    let r₂ := shiftRawRes r₁.2.1 (compileRingTermRaw t₂)
    (.inr r₂.2.1, r₂.2.1 + 1, ([r₁.1, r₂.1, .inr r₂.2.1], false) :: (r₂.2.2 ++ r₁.2.2))
  | .mul t₁ t₂ =>
    let r₁ := compileRingTermRaw t₁
    let r₂ := shiftRawRes r₁.2.1 (compileRingTermRaw t₂)
    (.inr r₂.2.1, r₂.2.1 + 1, ([r₁.1, r₂.1, .inr r₂.2.1], true) :: (r₂.2.2 ++ r₁.2.2))
  | .neg t =>
    let r := compileRingTermRaw t
    (.inr r.2.1, r.2.1 + 1, ([.inr r.2.1, r.1, .inl 0], false) :: r.2.2)

private def resolveRawIdx (z o nv : ℕ) : ℕ ⊕ ℕ → ℕ
  | .inl 0 => z
  | .inl 1 => o
  | .inl (i + 2) => i
  | .inr f => nv + f

private def resolveRaw {ι_G : Type*} (Φ_add Φ_mul : GroupEqFormula ι_G) (z o nv : ℕ)
    (r : (ℕ ⊕ ℕ) × ℕ × List (List (ℕ ⊕ ℕ) × Bool)) :
    ℕ × ℕ × List (List ℕ × GroupEqFormula ι_G) :=
  (resolveRawIdx z o nv r.1, nv + r.2.1,
    r.2.2.map fun q ↦ (q.1.map (resolveRawIdx z o nv), if q.2 then Φ_mul else Φ_add))

private lemma resolveRawIdx_shiftRawIdx (z o nv d : ℕ) (x : ℕ ⊕ ℕ) :
    resolveRawIdx z o nv (shiftRawIdx d x) = resolveRawIdx z o (nv + d) x := by
  rcases x with u | f
  · rcases u with _ | _ | i <;> rfl
  · simp only [shiftRawIdx, resolveRawIdx]; omega

private lemma resolveRaw_shiftRawRes {ι_G : Type*} (Φ_add Φ_mul : GroupEqFormula ι_G)
    (z o nv d : ℕ) (r : (ℕ ⊕ ℕ) × ℕ × List (List (ℕ ⊕ ℕ) × Bool)) :
    resolveRaw Φ_add Φ_mul z o nv (shiftRawRes d r) =
      resolveRaw Φ_add Φ_mul z o (nv + d) r := by
  simp only [resolveRaw, shiftRawRes, List.map_map, Function.comp_def, resolveRawIdx_shiftRawIdx]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  dsimp only; omega

private lemma compileNatConst_eq_resolveRaw {ι_G : Type*} (Φ_add Φ_mul : GroupEqFormula ι_G)
    (z o nv k : ℕ) :
    compileNatConst Φ_add z o nv k =
      resolveRaw Φ_add Φ_mul z o nv (compileNatConstRaw k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [compileNatConst, compileNatConstRaw, resolveRaw, ih, List.map_cons, List.map_nil,
      resolveRawIdx, Nat.add_assoc]
    rfl

private lemma compileIntConst_eq_resolveRaw {ι_G : Type*} (Φ_add Φ_mul : GroupEqFormula ι_G)
    (z o nv : ℕ) (c : ℤ) :
    compileIntConst Φ_add z o nv c =
      resolveRaw Φ_add Φ_mul z o nv (compileIntConstRaw c) := by
  dsimp only [compileIntConst, compileIntConstRaw]
  split_ifs
  · exact compileNatConst_eq_resolveRaw Φ_add Φ_mul z o nv c.natAbs
  · simp only [compileNatConst_eq_resolveRaw Φ_add Φ_mul z o nv c.natAbs, resolveRaw, List.map_cons,
      List.map_nil, resolveRawIdx, Nat.add_assoc]
    rfl

private lemma compileRingTerm_eq_resolveRaw {ι_G : Type*} (Φ_add Φ_mul : GroupEqFormula ι_G)
    (z o nv : ℕ) (t : RingEqTerm) :
    compileRingTerm Φ_add Φ_mul z o nv t =
      resolveRaw Φ_add Φ_mul z o nv (compileRingTermRaw t) := by
  induction t generalizing nv with
  | var i => rfl
  | const c => exact compileIntConst_eq_resolveRaw Φ_add Φ_mul z o nv c
  | add t₁ t₂ ih₁ ih₂ =>
    simp only [compileRingTerm, compileRingTermRaw]
    have hr₁ : (resolveRaw Φ_add Φ_mul z o nv (compileRingTermRaw t₁)).2.1 =
        nv + (compileRingTermRaw t₁).2.1 := rfl
    rw [ih₁ nv, ih₂ _, hr₁, ← resolveRaw_shiftRawRes]
    simp [resolveRaw, shiftRawRes, resolveRawIdx, List.map_append, Nat.add_assoc]
  | mul t₁ t₂ ih₁ ih₂ =>
    simp only [compileRingTerm, compileRingTermRaw]
    have hr₁ : (resolveRaw Φ_add Φ_mul z o nv (compileRingTermRaw t₁)).2.1 =
        nv + (compileRingTermRaw t₁).2.1 := rfl
    rw [ih₁ nv, ih₂ _, hr₁, ← resolveRaw_shiftRawRes]
    simp [resolveRaw, shiftRawRes, resolveRawIdx, List.map_append, Nat.add_assoc]
  | neg t ih =>
    simp only [compileRingTerm, compileRingTermRaw]
    rw [ih nv]
    simp [resolveRaw, resolveRawIdx, Nat.add_assoc]

private abbrev RawCompileRes := (ℕ ⊕ ℕ) × ℕ × List (List (ℕ ⊕ ℕ) × Bool)

private lemma primrec_compileNatConstRaw : Primrec compileNatConstRaw := by
  let step : ℕ → RawCompileRes → RawCompileRes := fun _ r ↦
    (.inr r.2.1, r.2.1 + 1, ([r.1, .inl 1, .inr r.2.1], false) :: r.2.2)
  have hstep : Primrec₂ step :=
    Primrec₂.mk <|
      (Primrec.sumInr.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).pair
      ((Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).pair
        (Primrec.list_cons.comp
          ((Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
            (Primrec.list_cons.comp (Primrec.const (.inl 1))
              (Primrec.list_cons.comp
                (Primrec.sumInr.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
                (Primrec.const [])))).pair (Primrec.const false))
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  exact (Primrec.nat_rec₁ ((.inl 0, 0, []) : RawCompileRes) hstep).of_eq fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => simp [compileNatConstRaw, step, ih]

private lemma primrec_compileIntConstRaw : Primrec compileIntConstRaw := by
  have hcond : PrimrecPred fun c : ℤ ↦ (c.natAbs : ℤ) = c :=
    Primrec.eq.comp (Computability.primrec_int_ofNat.comp Computability.primrec_int_natAbs)
      Primrec.id
  have hr := primrec_compileNatConstRaw.comp Computability.primrec_int_natAbs
  let inl0 : ℕ ⊕ ℕ := .inl 0
  let nilW : List (ℕ ⊕ ℕ) := []
  let pSumInr : Primrec (Sum.inr : ℕ → ℕ ⊕ ℕ) := Primrec.sumInr
  have helse := (pSumInr.comp (Primrec.fst.comp (Primrec.snd.comp hr))).pair
    ((Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp hr))).pair
      (Primrec.list_cons.comp
        ((Primrec.list_cons.comp (pSumInr.comp (Primrec.fst.comp (Primrec.snd.comp hr)))
          (Primrec.list_cons.comp (Primrec.fst.comp hr)
            (Primrec.list_cons.comp (Primrec.const inl0) (Primrec.const nilW)))).pair
          (Primrec.const false))
        (Primrec.snd.comp (Primrec.snd.comp hr))))
  exact Primrec.ite hcond hr helse

private lemma primrec_shiftRawIdx : Primrec₂ shiftRawIdx := by
  have hinl : Primrec₂ fun (_ : ℕ × (ℕ ⊕ ℕ)) (u : ℕ) ↦ (Sum.inl u : ℕ ⊕ ℕ) :=
    Primrec₂.mk <| Primrec.sumInl.comp Primrec.snd
  have hinr : Primrec₂ fun (p : ℕ × (ℕ ⊕ ℕ)) (f : ℕ) ↦ (Sum.inr (f + p.1) : ℕ ⊕ ℕ) :=
    Primrec₂.mk <| Primrec.sumInr.comp (Primrec.nat_add.comp Primrec.snd
      (Primrec.fst.comp Primrec.fst))
  exact Primrec₂.mk <| (Primrec.sumCasesOn Primrec.snd hinl hinr).of_eq fun p ↦ by
    rcases p with ⟨d, u | f⟩ <;> rfl

private lemma primrec_shiftRawRes : Primrec₂ shiftRawRes := by
  have hmapW : Primrec₂ fun (p : (ℕ × RawCompileRes) × (List (ℕ ⊕ ℕ) × Bool)) (x : ℕ ⊕ ℕ) ↦
      shiftRawIdx p.1.1 x :=
    Primrec₂.mk <| Primrec₂.comp primrec_shiftRawIdx
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
  have hmap : Primrec₂ fun (p : ℕ × RawCompileRes) (q : List (ℕ ⊕ ℕ) × Bool) ↦
      (q.1.map (shiftRawIdx p.1), q.2) :=
    Primrec₂.mk <| (Primrec.list_map (Primrec.fst.comp Primrec.snd) hmapW).pair
      (Primrec.snd.comp Primrec.snd)
  exact Primrec₂.mk <|
    (Primrec₂.comp primrec_shiftRawIdx Primrec.fst (Primrec.fst.comp Primrec.snd)).pair
    ((Primrec.nat_add.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) Primrec.fst).pair
      (Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) hmap))

private lemma primrec_compileRingTermRaw : Primrec compileRingTermRaw := by
  let nilRes : List (List (ℕ ⊕ ℕ) × Bool) := []
  let inl0 : ℕ ⊕ ℕ := .inl 0
  let nilW : List (ℕ ⊕ ℕ) := []
  let pSumInr : Primrec (Sum.inr : ℕ → ℕ ⊕ ℕ) := Primrec.sumInr
  have hvar : Primrec₂ fun (_ : RingEqTerm) (i : ℕ) ↦ ((.inl (i + 2) : ℕ ⊕ ℕ), 0, nilRes) :=
    Primrec₂.mk <| (Primrec.sumInl.comp (Primrec.nat_add.comp Primrec.snd (Primrec.const 2))).pair
      (Primrec.const (0, nilRes))
  have hconst : Primrec₂ fun (_ : RingEqTerm) (c : ℤ) ↦ compileIntConstRaw c :=
    Primrec₂.mk <| primrec_compileIntConstRaw.comp Primrec.snd
  have hbin (b : Bool) : Primrec₂ fun (_ : RingEqTerm) (p : RawCompileRes × RawCompileRes) ↦
      (let r₂ := shiftRawRes p.1.2.1 p.2
      (Sum.inr r₂.2.1, r₂.2.1 + 1, ([p.1.1, r₂.1, Sum.inr r₂.2.1], b) :: (r₂.2.2 ++ p.1.2.2)) :
        RawCompileRes) := by
    have hr₂ : Primrec fun q : RingEqTerm × (RawCompileRes × RawCompileRes) ↦
        shiftRawRes q.2.1.2.1 q.2.2 :=
      Primrec₂.comp primrec_shiftRawRes
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
        (Primrec.snd.comp Primrec.snd)
    exact Primrec₂.mk <| (pSumInr.comp (Primrec.fst.comp (Primrec.snd.comp hr₂))).pair
      ((Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp hr₂))).pair
        (Primrec.list_cons.comp
          ((Primrec.list_cons.comp
            (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
            (Primrec.list_cons.comp (Primrec.fst.comp hr₂)
              (Primrec.list_cons.comp (pSumInr.comp
                (Primrec.fst.comp (Primrec.snd.comp hr₂))) (Primrec.const nilW)))).pair
            (Primrec.const b))
          (Primrec.list_append.comp (Primrec.snd.comp (Primrec.snd.comp hr₂))
            (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))))))
  have hneg : Primrec₂ fun (_ : RingEqTerm) (r : RawCompileRes) ↦
      ((Sum.inr r.2.1, r.2.1 + 1, ([Sum.inr r.2.1, r.1, .inl 0], false) :: r.2.2) :
        RawCompileRes) :=
    Primrec₂.mk <|
      (pSumInr.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).pair
      ((Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).pair
        (Primrec.list_cons.comp
          ((Primrec.list_cons.comp
            (pSumInr.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
            (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
              (Primrec.list_cons.comp (Primrec.const inl0) (Primrec.const nilW)))).pair
            (Primrec.const false))
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  exact (RingEqTerm.primrec_rec (t := fun t : RingEqTerm ↦ t) Primrec.id
    hvar hconst (hbin false) (hbin true) hneg).of_eq fun t ↦ by
    induction t <;> simp [compileRingTermRaw, nilRes, *]

/-- Primitive recursiveness of `compileRingTerm` as a function of `((z, o), nv)` and `t`. -/
lemma primrec_compileRingTerm {ι_G : Type*} [Primcodable ι_G]
    (Φ_add Φ_mul : GroupEqFormula ι_G) :
    Primrec₂ fun (zov : (ℕ × ℕ) × ℕ) (t : RingEqTerm) ↦
      compileRingTerm Φ_add Φ_mul zov.1.1 zov.1.2 zov.2 t := by
  have hidx : Primrec₂ fun (zov : (ℕ × ℕ) × ℕ) (x : ℕ ⊕ ℕ) ↦
      resolveRawIdx zov.1.1 zov.1.2 zov.2 x := by
    have hinl : Primrec₂ fun (p : ((ℕ × ℕ) × ℕ) × (ℕ ⊕ ℕ)) (u : ℕ) ↦
        if u = 0 then p.1.1.1 else if u = 1 then p.1.1.2 else u - 2 :=
      Primrec₂.mk <| Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0))
        (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 1))
          (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.nat_sub.comp Primrec.snd (Primrec.const 2)))
    have hinr : Primrec₂ fun (p : ((ℕ × ℕ) × ℕ) × (ℕ ⊕ ℕ)) (f : ℕ) ↦ p.1.2 + f :=
      Primrec₂.mk <| Primrec.nat_add.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        Primrec.snd
    exact Primrec₂.mk <| (Primrec.sumCasesOn Primrec.snd hinl hinr).of_eq fun p ↦ by
      rcases p with ⟨⟨⟨z, o⟩, nv⟩, u | f⟩
      · rcases u with _ | _ | i <;> rfl
      · rfl
  have hmapW : Primrec₂ fun (p : (((ℕ × ℕ) × ℕ) × RawCompileRes) × (List (ℕ ⊕ ℕ) × Bool))
      (x : ℕ ⊕ ℕ) ↦ resolveRawIdx p.1.1.1.1 p.1.1.1.2 p.1.1.2 x :=
    Primrec₂.mk <| Primrec₂.comp hidx (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
  have hcond : Primrec fun (q : (((ℕ × ℕ) × ℕ) × RawCompileRes) × (List (ℕ ⊕ ℕ) × Bool)) ↦
      if q.2.2 then Φ_mul else Φ_add :=
    (Primrec.cond (Primrec.snd.comp Primrec.snd) (Primrec.const Φ_mul)
      (Primrec.const Φ_add)).of_eq fun q ↦ by cases q.2.2 <;> rfl
  have hmap : Primrec₂ fun (p : ((ℕ × ℕ) × ℕ) × RawCompileRes) (q : List (ℕ ⊕ ℕ) × Bool) ↦
      (q.1.map (resolveRawIdx p.1.1.1 p.1.1.2 p.1.2), if q.2 then Φ_mul else Φ_add) :=
    Primrec₂.mk <| (Primrec.list_map (Primrec.fst.comp Primrec.snd) hmapW).pair hcond
  have hres : Primrec₂ fun (zov : (ℕ × ℕ) × ℕ) (r : RawCompileRes) ↦
      resolveRaw Φ_add Φ_mul zov.1.1 zov.1.2 zov.2 r :=
    Primrec₂.mk <|
      (Primrec₂.comp hidx Primrec.fst (Primrec.fst.comp Primrec.snd)).pair
      ((Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).pair
        (Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) hmap))
  exact Primrec₂.mk <|
    (Primrec₂.comp hres Primrec.fst (primrec_compileRingTermRaw.comp Primrec.snd)).of_eq fun p ↦
    (compileRingTerm_eq_resolveRaw Φ_add Φ_mul p.1.1.1 p.1.1.2 p.1.2 p.2).symm
