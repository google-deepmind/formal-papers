module

public import PaperLib.Combinatorics.PermutationPattern.SmallPatterns

/-!
# Brändén–Claesson Mesh Patterns and Bivincular Avoidance

Brändén–Claesson mesh patterns (`MeshPattern`), pairing a nonempty classical permutation pattern
`pattern : PatternPerm` of size `k` with a subset `shaded` of shaded cells in the
`(k + 1) × (k + 1)` grid `Fin (k + 1) × Fin (k + 1)`, computable containment and avoidance
(`Equiv.Perm.ContainsMeshPattern`, `Equiv.Perm.AvoidsMeshPattern`) on `Equiv.Perm (Fin n)` for all
`n : ℕ` (including `n = 0`), the canonical bivincular length-3 patterns `MeshPattern.perm123Star`
(`123*`) and `MeshPattern.perm132Star` (`132*`), their exact consecutive-position /
consecutive-value characterizations, and concrete `Perm (Fin 5)` witnesses.

## Main declarations

- `MeshPattern`, `MeshPattern.ext`, `MeshPattern.instDecidableEq`, `MeshPattern.size`,
  `MeshPattern.perm`, `MeshPattern.ofPatternPerm`, `MeshPattern.colCells`, `MeshPattern.rowCells`:
  mesh patterns, extensionality, basic projections, unshaded classical embedding, and column/row
  cell strips.
- `MeshPattern.perm123Star`, `MeshPattern.perm132Star`: canonical bivincular length-3 mesh
  patterns with shaded column `2` and row `2`.
- `Equiv.Perm.InMeshColumn`, `Equiv.Perm.InMeshRow`, `Equiv.Perm.ContainsMeshPattern`,
  `Equiv.Perm.AvoidsMeshPattern`, computable `Decidable` instances,
  `Equiv.Perm.containsMeshPattern_ofPatternPerm_iff`,
  `Equiv.Perm.avoidsMeshPattern_ofPatternPerm_iff`, `Equiv.Perm.AvoidsMeshPattern.of_avoidsPattern`,
  `Equiv.Perm.not_containsMeshPattern_zero`, `Equiv.Perm.avoidsMeshPattern_zero`: mesh grid
  incidence, containment, and avoidance.
- `Equiv.Perm.containsMeshPattern_perm123Star_iff`, `Equiv.Perm.avoidsMeshPattern_perm123Star_iff`,
  `Equiv.Perm.containsMeshPattern_perm132Star_iff`, `Equiv.Perm.avoidsMeshPattern_perm132Star_iff`,
  `Equiv.Perm.AvoidsMeshPattern.perm123Star_of_perm123`,
  `Equiv.Perm.AvoidsMeshPattern.perm132Star_of_perm132`: index-value characterizations and
  classical-to-mesh avoidance implications for `123*` and `132*`.

## References

* Christopher Bao, Giulio Cerbai, Yunseo Choi, Katelyn Gan, Owen Zhang, *On a conjecture on
  pattern-avoiding machines*, arXiv:2308.09344 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-- A Brändén–Claesson mesh pattern `M = (π, R)`, consisting of a nonempty underlying permutation
pattern `pattern : PatternPerm` of size `k` together with a set `shaded` of shaded grid cells in
`{0, ..., k} × {0, ..., k}`. -/
structure MeshPattern where
  /-- The underlying classical permutation pattern of size `k`. -/
  pattern : PatternPerm
  /-- The subset of shaded boxes in the `(k + 1) × (k + 1)` mesh grid. -/
  shaded : Finset (Fin (pattern.size + 1) × Fin (pattern.size + 1))

namespace MeshPattern

section Core

/-- Two mesh patterns with equal underlying patterns and matching shaded cell membership are
equal. -/
@[ext (iff := false)] theorem ext {M₁ M₂ : MeshPattern} (hpat : M₁.pattern = M₂.pattern)
    (hsh : ∀ x : Fin (M₁.pattern.size + 1) × Fin (M₁.pattern.size + 1),
      x ∈ M₁.shaded ↔
        (x.1.cast (congrArg (· + 1) (congrArg PatternPerm.size hpat)),
         x.2.cast (congrArg (· + 1) (congrArg PatternPerm.size hpat))) ∈ M₂.shaded) :
    M₁ = M₂ := by
  cases M₁ with
  | mk p₁ s₁ =>
    cases M₂ with
    | mk p₂ s₂ =>
      dsimp only at hpat hsh
      subst hpat
      congr 1
      ext x
      exact hsh x

/-- Two mesh patterns with the same underlying pattern `π` and equal shaded sets are equal. -/
theorem ext_of_pattern_eq {π : PatternPerm}
    {s₁ s₂ : Finset (Fin (π.size + 1) × Fin (π.size + 1))}
    (h : s₁ = s₂) : (⟨π, s₁⟩ : MeshPattern) = ⟨π, s₂⟩ :=
  congrArg (MeshPattern.mk π) h

/-- Computable decidable equality on `MeshPattern`. -/
instance instDecidableEq : DecidableEq MeshPattern := fun M₁ M₂ ↦
  if hpat : M₁.pattern = M₂.pattern then
    match M₁, M₂, hpat with
    | ⟨_, s₁⟩, ⟨_, s₂⟩, rfl =>
      if hsh : s₁ = s₂ then isTrue (by subst hsh; rfl)
      else isFalse fun h ↦ hsh (by cases h; rfl)
  else
    isFalse fun h ↦ hpat (congrArg pattern h)

/-- The length `k` of the underlying permutation pattern of a mesh pattern `M`. -/
def size (M : MeshPattern) : ℕ := M.pattern.size

/-- Every mesh pattern has positive size. -/
theorem size_pos (M : MeshPattern) : 0 < M.size := M.pattern.size_pos

/-- The underlying bijection on `Fin M.size` of a mesh pattern `M`. -/
def perm (M : MeshPattern) : Equiv.Perm (Fin M.size) := M.pattern.perm

/-- Embed a classical permutation pattern `π : PatternPerm` as a mesh pattern with no shaded
boxes. -/
def ofPatternPerm (π : PatternPerm) : MeshPattern := ⟨π, ∅⟩

@[simp, grind =] theorem pattern_ofPatternPerm (π : PatternPerm) :
    (ofPatternPerm π).pattern = π := rfl

@[simp, grind =] theorem size_ofPatternPerm (π : PatternPerm) :
    (ofPatternPerm π).size = π.size := rfl

@[simp, grind =] theorem perm_ofPatternPerm (π : PatternPerm) :
    (ofPatternPerm π).perm = π.perm := rfl

@[simp, grind =] theorem shaded_ofPatternPerm (π : PatternPerm) :
    (ofPatternPerm π).shaded = ∅ := rfl

theorem ofPatternPerm_injective : Function.Injective ofPatternPerm :=
  fun _ _ h ↦ congrArg pattern h

/-- All cells in column `x : Fin (k + 1)` of the `(k + 1) × (k + 1)` mesh grid. -/
def colCells (k : ℕ) (x : Fin (k + 1)) : Finset (Fin (k + 1) × Fin (k + 1)) :=
  Finset.univ.image fun y ↦ (x, y)

/-- All cells in row `y : Fin (k + 1)` of the `(k + 1) × (k + 1)` mesh grid. -/
def rowCells (k : ℕ) (y : Fin (k + 1)) : Finset (Fin (k + 1) × Fin (k + 1)) :=
  Finset.univ.image fun x ↦ (x, y)

@[simp, grind =] theorem mem_colCells {k : ℕ} {x : Fin (k + 1)}
    {c : Fin (k + 1) × Fin (k + 1)} : c ∈ colCells k x ↔ c.1 = x := by
  simp only [colCells, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨y, hy⟩ ↦ congrArg Prod.fst hy.symm, fun hx ↦ ⟨c.2, Prod.ext hx.symm rfl⟩⟩

@[simp, grind =] theorem mem_rowCells {k : ℕ} {y : Fin (k + 1)}
    {c : Fin (k + 1) × Fin (k + 1)} : c ∈ rowCells k y ↔ c.2 = y := by
  simp only [rowCells, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨x, hx⟩ ↦ congrArg Prod.snd hx.symm, fun hy ↦ ⟨c.1, Prod.ext rfl hy.symm⟩⟩

end Core

section BivincularStars

/-- The canonical bivincular mesh pattern `123*`, having underlying pattern `123` and shaded
column `2` and row `2` in `Fin 4 × Fin 4`. -/
def perm123Star : MeshPattern := ⟨PatternPerm.perm123, colCells 3 2 ∪ rowCells 3 2⟩

/-- The canonical bivincular mesh pattern `132*`, having underlying pattern `132` and shaded
column `2` and row `2` in `Fin 4 × Fin 4`. -/
def perm132Star : MeshPattern := ⟨PatternPerm.perm132, colCells 3 2 ∪ rowCells 3 2⟩

@[simp, grind =] theorem pattern_perm123Star : perm123Star.pattern = PatternPerm.perm123 := rfl

@[simp, grind =] theorem size_perm123Star : perm123Star.size = 3 := rfl

@[simp, grind =] theorem perm_perm123Star : perm123Star.perm = PatternPerm.perm123.perm := rfl

@[simp, grind =] theorem mem_shaded_perm123Star {c : Fin 4 × Fin 4} :
    c ∈ perm123Star.shaded ↔ c.1 = 2 ∨ c.2 = 2 := by
  change c ∈ colCells 3 2 ∪ rowCells 3 2 ↔ c.1 = 2 ∨ c.2 = 2
  rw [Finset.mem_union, mem_colCells, mem_rowCells]

@[simp, grind =] theorem pattern_perm132Star : perm132Star.pattern = PatternPerm.perm132 := rfl

@[simp, grind =] theorem size_perm132Star : perm132Star.size = 3 := rfl

@[simp, grind =] theorem perm_perm132Star : perm132Star.perm = PatternPerm.perm132.perm := rfl

@[simp, grind =] theorem mem_shaded_perm132Star {c : Fin 4 × Fin 4} :
    c ∈ perm132Star.shaded ↔ c.1 = 2 ∨ c.2 = 2 := by
  change c ∈ colCells 3 2 ∪ rowCells 3 2 ↔ c.1 = 2 ∨ c.2 = 2
  rw [Finset.mem_union, mem_colCells, mem_rowCells]

theorem perm123Star_ne_perm132Star : perm123Star ≠ perm132Star := by decide

end BivincularStars

end MeshPattern

namespace Equiv.Perm

section Core

/-- An index `p : Fin n` lies in column `x : Fin (k + 1)` relative to a strictly increasing
selection `e : Fin k ↪o Fin n` when `e a < p` for all `a < x` and `p < e a` for all `a ≥ x`. -/
def InMeshColumn {k n : ℕ} (e : Fin k ↪o Fin n) (p : Fin n) (x : Fin (k + 1)) : Prop :=
  (∀ a : Fin k, a.val < x.val → e a < p) ∧ (∀ a : Fin k, x.val ≤ a.val → p < e a)

/-- An index `p : Fin n` lies in row `y : Fin (π.size + 1)` relative to `ω : Perm (Fin n)` and
an occurrence `e : Fin π.size ↪o Fin n` of `π` when `ω (e a) < ω p` for all `a` with
`(π.perm a).val < y.val` and `ω p < ω (e a)` for all `a` with `y.val ≤ (π.perm a).val`. -/
def InMeshRow {n : ℕ} (ω : Perm (Fin n)) (π : PatternPerm)
    (e : Fin π.size ↪o Fin n) (p : Fin n) (y : Fin (π.size + 1)) : Prop :=
  (∀ a : Fin π.size, (π.perm a).val < y.val → ω (e a) < ω p) ∧
    (∀ a : Fin π.size, y.val ≤ (π.perm a).val → ω p < ω (e a))

theorem inMeshColumn_def {k n : ℕ} (e : Fin k ↪o Fin n) (p : Fin n) (x : Fin (k + 1)) :
    InMeshColumn e p x ↔
      (∀ a : Fin k, a.val < x.val → e a < p) ∧ (∀ a : Fin k, x.val ≤ a.val → p < e a) :=
  Iff.rfl

theorem inMeshRow_def {n : ℕ} (ω : Perm (Fin n)) (π : PatternPerm)
    (e : Fin π.size ↪o Fin n) (p : Fin n) (y : Fin (π.size + 1)) :
    InMeshRow ω π e p y ↔
      (∀ a : Fin π.size, (π.perm a).val < y.val → ω (e a) < ω p) ∧
        (∀ a : Fin π.size, y.val ≤ (π.perm a).val → ω p < ω (e a)) :=
  Iff.rfl

/-- Computable decidability of `Equiv.Perm.InMeshColumn`. -/
instance instDecidableInMeshColumn {k n : ℕ} (e : Fin k ↪o Fin n) (p : Fin n) (x : Fin (k + 1)) :
    Decidable (InMeshColumn e p x) :=
  inferInstanceAs (Decidable
    ((∀ a : Fin k, a.val < x.val → e a < p) ∧ (∀ a : Fin k, x.val ≤ a.val → p < e a)))

/-- Computable decidability of `Equiv.Perm.InMeshRow`. -/
instance instDecidableInMeshRow {n : ℕ} (ω : Perm (Fin n)) (π : PatternPerm)
    (e : Fin π.size ↪o Fin n) (p : Fin n) (y : Fin (π.size + 1)) :
    Decidable (InMeshRow ω π e p y) :=
  inferInstanceAs (Decidable
    ((∀ a : Fin π.size, (π.perm a).val < y.val → ω (e a) < ω p) ∧
      (∀ a : Fin π.size, y.val ≤ (π.perm a).val → ω p < ω (e a))))

private theorem exists_inMeshColumn_of_not_mem_range {k n : ℕ} (e : Fin k ↪o Fin n) (p : Fin n)
    (hp : ∀ a : Fin k, p ≠ e a) : ∃ x : Fin (k + 1), InMeshColumn e p x := by
  let S : Finset (Fin k) := Finset.univ.filter fun a : Fin k ↦ e a < p
  refine ⟨⟨S.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)⟩,
    fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · by_contra hle
    have hpa : p < e a := lt_of_le_of_ne (not_lt.mp hle) (hp a)
    have hsub : S ⊆ Finset.univ.filter fun b : Fin k ↦ b.val < a.val := fun b hb ↦ by
      have hbp : e b < p := (Finset.mem_filter.mp hb).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, e.strictMono.lt_iff_lt.mp (hbp.trans hpa)⟩
    have hcard : S.card ≤ a.val := by
      have hle' := Finset.card_le_card hsub
      rw [Fin.card_filter_val_lt] at hle'
      omega
    exact not_lt_of_ge hcard ha
  · by_contra hle
    have hap : e a < p := lt_of_le_of_ne (not_lt.mp hle) (hp a).symm
    have hsub : Finset.univ.filter (fun b : Fin k ↦ b.val < a.val + 1) ⊆ S := fun b hb ↦ by
      have hba : b ≤ a := Fin.le_def.mpr (Nat.lt_succ_iff.mp (Finset.mem_filter.mp hb).2)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, (e.monotone hba).trans_lt hap⟩
    have hcard : a.val + 1 ≤ S.card := by
      have hle' := Finset.card_le_card hsub
      rw [Fin.card_filter_val_lt] at hle'
      omega
    exact not_lt_of_ge ha (Nat.lt_of_succ_le hcard)

private theorem exists_inMeshRow_of_not_mem_range {n : ℕ} (ω : Perm (Fin n)) (π : PatternPerm)
    (e : Fin π.size ↪o Fin n) (hiso : IsOrderIsomorphic (fun i ↦ ω (e i)) π.perm)
    (p : Fin n) (hp : ∀ a : Fin π.size, p ≠ e a) :
    ∃ y : Fin (π.size + 1), InMeshRow ω π e p y := by
  let f : Fin π.size → Fin n := fun b ↦ ω (e (π.perm.symm b))
  have hf : StrictMono f := fun b₁ b₂ hb ↦ by
    refine (hiso (π.perm.symm b₁) (π.perm.symm b₂)).mpr ?_
    simpa only [Equiv.apply_symm_apply] using hb
  obtain ⟨y, hy1, hy2⟩ := exists_inMeshColumn_of_not_mem_range (OrderEmbedding.ofStrictMono f hf)
    (ω p) (fun b h ↦ hp (π.perm.symm b) (ω.injective h))
  refine ⟨y, fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · simpa [f] using hy1 (π.perm a) ha
  · simpa [f] using hy2 (π.perm a) ha

/-- A permutation `ω : Equiv.Perm (Fin n)` contains the mesh pattern `M` when there exists an
order-embedding `e : Fin M.size ↪o Fin n` such that `i ↦ ω (e i)` is order-isomorphic to `M.perm`
and no point `(p, ω p)` falls inside any shaded cell `(x, y) ∈ M.shaded`. -/
def ContainsMeshPattern {n : ℕ} (ω : Perm (Fin n)) (M : MeshPattern) : Prop :=
  ∃ e : Fin M.size ↪o Fin n,
    IsOrderIsomorphic (fun i ↦ ω (e i)) M.perm ∧
      ∀ c ∈ M.shaded, ∀ p : Fin n, ¬ (InMeshColumn e p c.1 ∧ InMeshRow ω M.pattern e p c.2)

/-- A permutation `ω : Equiv.Perm (Fin n)` avoids the mesh pattern `M` when it does not contain
`M`. -/
def AvoidsMeshPattern {n : ℕ} (ω : Perm (Fin n)) (M : MeshPattern) : Prop :=
  ¬ ω.ContainsMeshPattern M

theorem containsMeshPattern_def {n : ℕ} (ω : Perm (Fin n)) (M : MeshPattern) :
    ω.ContainsMeshPattern M ↔
      ∃ e : Fin M.size ↪o Fin n,
        IsOrderIsomorphic (fun i ↦ ω (e i)) M.perm ∧
          ∀ c ∈ M.shaded, ∀ p : Fin n,
            ¬ (InMeshColumn e p c.1 ∧ InMeshRow ω M.pattern e p c.2) :=
  Iff.rfl

theorem avoidsMeshPattern_def {n : ℕ} (ω : Perm (Fin n)) (M : MeshPattern) :
    ω.AvoidsMeshPattern M ↔ ¬ ω.ContainsMeshPattern M := Iff.rfl

@[simp, grind =] theorem avoidsMeshPattern_iff {n : ℕ} (ω : Perm (Fin n)) (M : MeshPattern) :
    ω.AvoidsMeshPattern M ↔ ¬ ω.ContainsMeshPattern M := Iff.rfl

/-- Pure list of all strictly increasing maps `Fin k → Fin n`, enabling fast kernel reduction. -/
def allStrictMonoFin : (k n : ℕ) → List (Fin k → Fin n)
  | 0, _ => [Fin.elim0]
  | k + 1, n =>
    (List.finRange n).flatMap fun x ↦
      (allStrictMonoFin k n).filterMap fun f ↦
        if ∀ i : Fin k, x < f i then some (Fin.cons x f) else none

theorem strictMono_of_mem_allStrictMonoFin :
    ∀ {k n : ℕ} {f : Fin k → Fin n}, f ∈ allStrictMonoFin k n → StrictMono f
  | 0, _, _, _ => fun i ↦ i.elim0
  | k + 1, n, g, hg => by
    simp only [allStrictMonoFin, List.mem_flatMap, List.mem_filterMap] at hg
    rcases hg with ⟨x, _, f, hf, hsome⟩
    split_ifs at hsome with hx
    cases hsome
    intro a b
    refine Fin.cases ?_ (fun i ↦ ?_) a
    · refine Fin.cases ?_ (fun j ↦ ?_) b
      · intro hab; exact absurd hab (lt_irrefl _)
      · intro _; simpa only [Fin.cons_zero, Fin.cons_succ] using hx j
    · refine Fin.cases ?_ (fun j ↦ ?_) b
      · intro hab; exact absurd hab (not_lt_of_gt (Fin.succ_pos i))
      · intro hab
        simpa only [Fin.cons_succ] using
          strictMono_of_mem_allStrictMonoFin hf (Fin.succ_lt_succ_iff.mp hab)

theorem mem_allStrictMonoFin_of_strictMono :
    ∀ {k n : ℕ} {f : Fin k → Fin n}, StrictMono f → f ∈ allStrictMonoFin k n
  | 0, _, f, _ => by
    have hf : f = Fin.elim0 := funext fun i ↦ i.elim0
    subst hf
    simp [allStrictMonoFin]
  | k + 1, n, g, hg => by
    simp only [allStrictMonoFin, List.mem_flatMap, List.mem_filterMap]
    refine ⟨g 0, List.mem_finRange _, fun i ↦ g i.succ,
      mem_allStrictMonoFin_of_strictMono (fun i j hij ↦ hg (Fin.succ_lt_succ_iff.mpr hij)), ?_⟩
    have hx : ∀ i : Fin k, g 0 < (fun i : Fin k ↦ g i.succ) i := fun i ↦ hg (Fin.succ_pos i)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h]
    congr 1
    ext a
    refine Fin.cases rfl (fun i ↦ rfl) a

theorem exists_orderEmbedding_iff_exists_mem_allStrictMonoFin {k n : ℕ}
    (P : (Fin k ↪o Fin n) → Prop) :
    (∃ e : Fin k ↪o Fin n, P e) ↔
      ∃ f ∈ allStrictMonoFin k n, ∃ hf : StrictMono f, P (OrderEmbedding.ofStrictMono f hf) := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨e, mem_allStrictMonoFin_of_strictMono e.strictMono, e.strictMono, ?_⟩
    have heq : OrderEmbedding.ofStrictMono e e.strictMono = e := DFunLike.ext _ _ fun _ ↦ rfl
    rwa [heq]
  · rintro ⟨f, _, hf, hP⟩
    exact ⟨OrderEmbedding.ofStrictMono f hf, hP⟩

/-- Kernel-reducible boolean check for whether an embedding `e : Fin M.size ↪o Fin n` witnesses
a valid mesh pattern occurrence of `M` in `ω`. -/
def meshEmbMatches {n : ℕ} (ω : Perm (Fin n)) (M : MeshPattern) (e : Fin M.size ↪o Fin n) : Bool :=
  decide (∀ i j : Fin M.size, ω (e i) < ω (e j) ↔ M.perm i < M.perm j) &&
    (List.finRange (M.pattern.size + 1)).all fun x ↦
      (List.finRange (M.pattern.size + 1)).all fun y ↦
        !(decide ((x, y) ∈ M.shaded)) ||
          (List.finRange n).all fun p ↦
            !(@decide (InMeshColumn e p x) (instDecidableInMeshColumn e p x) &&
              @decide (InMeshRow ω M.pattern e p y) (instDecidableInMeshRow ω M.pattern e p y))

theorem meshEmbMatches_eq_true_iff {n : ℕ} (ω : Perm (Fin n)) (M : MeshPattern)
    (e : Fin M.size ↪o Fin n) :
    meshEmbMatches ω M e = true ↔
      IsOrderIsomorphic (fun i ↦ ω (e i)) M.perm ∧
        ∀ c ∈ M.shaded, ∀ p : Fin n, ¬ (InMeshColumn e p c.1 ∧ InMeshRow ω M.pattern e p c.2) := by
  simp only [meshEmbMatches, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, Bool.and_eq_false_iff,
    List.all_eq_true, List.mem_finRange, true_implies, isOrderIsomorphic_def]
  refine and_congr_right fun _ ↦ ⟨fun h c hc p ↦ ?_, fun h x y ↦ ?_⟩
  · rcases h c.1 c.2 with hnot | hp
    · exact absurd hc hnot
    · rcases hp p with hcol | hrow
      · exact fun ⟨hc1, _⟩ ↦ hcol hc1
      · exact fun ⟨_, hr1⟩ ↦ hrow hr1
  · by_cases hxy : (x, y) ∈ M.shaded
    · refine Or.inr fun p ↦ ?_
      by_cases hcol : InMeshColumn e p x
      · exact Or.inr fun hrow ↦ h (x, y) hxy p ⟨hcol, hrow⟩
      · exact Or.inl hcol
    · exact Or.inl hxy

/-- Computable decidability of `Equiv.Perm.ContainsMeshPattern`. -/
instance instDecidableContainsMeshPattern {n : ℕ} (ω : Perm (Fin n)) (M : MeshPattern) :
    Decidable (ω.ContainsMeshPattern M) :=
  decidable_of_iff
    ((allStrictMonoFin M.size n).any (fun f ↦
      if hf : StrictMono f then meshEmbMatches ω M (OrderEmbedding.ofStrictMono f hf)
      else false) = true)
    (by
      rw [List.any_eq_true, containsMeshPattern_def,
        exists_orderEmbedding_iff_exists_mem_allStrictMonoFin]
      refine exists_congr fun f ↦ and_congr_right fun hf_mem ↦ ?_
      have hf : StrictMono f := strictMono_of_mem_allStrictMonoFin hf_mem
      split_ifs
      rw [meshEmbMatches_eq_true_iff]
      exact ⟨fun h ↦ ⟨hf, h⟩, fun ⟨_, h⟩ ↦ h⟩)

/-- Computable decidability of `Equiv.Perm.AvoidsMeshPattern`. -/
instance instDecidableAvoidsMeshPattern {n : ℕ} (ω : Perm (Fin n)) (M : MeshPattern) :
    Decidable (ω.AvoidsMeshPattern M) :=
  inferInstanceAs (Decidable (¬ ω.ContainsMeshPattern M))

/-- Containing an unshaded mesh pattern `MeshPattern.ofPatternPerm π` is equivalent to classical
pattern containment `ω.ContainsPattern π`. -/
@[simp, grind =] theorem containsMeshPattern_ofPatternPerm_iff {n : ℕ} (ω : Perm (Fin n))
    (π : PatternPerm) :
    ω.ContainsMeshPattern (MeshPattern.ofPatternPerm π) ↔ ω.ContainsPattern π := by
  rw [containsMeshPattern_def, containsPattern_iff_exists_orderEmbedding]
  refine exists_congr fun e ↦ ?_
  simp only [MeshPattern.size_ofPatternPerm, MeshPattern.perm_ofPatternPerm,
    MeshPattern.shaded_ofPatternPerm, Finset.notMem_empty, false_implies, implies_true, and_true]
  exact Iff.rfl

/-- Avoiding an unshaded mesh pattern `MeshPattern.ofPatternPerm π` is equivalent to classical
pattern avoidance `ω.AvoidsPattern π`. -/
theorem avoidsMeshPattern_ofPatternPerm_iff {n : ℕ} (ω : Perm (Fin n))
    (π : PatternPerm) :
    ω.AvoidsMeshPattern (MeshPattern.ofPatternPerm π) ↔ ω.AvoidsPattern π := by
  rw [avoidsMeshPattern_iff, avoidsPattern_iff, containsMeshPattern_ofPatternPerm_iff]

/-- Every mesh pattern occurrence induces a classical occurrence of its underlying pattern. -/
theorem ContainsMeshPattern.containsPattern {n : ℕ} {ω : Perm (Fin n)} {M : MeshPattern}
    (h : ω.ContainsMeshPattern M) : ω.ContainsPattern M.pattern := by
  rcases h with ⟨e, hiso, _⟩
  exact (containsPattern_iff_exists_orderEmbedding ω M.pattern).mpr ⟨e, hiso⟩

/-- Enlarging the shaded region preserves mesh pattern avoidance. -/
theorem AvoidsMeshPattern.mono_shaded {n : ℕ} {ω : Perm (Fin n)} {π : PatternPerm}
    {s₁ s₂ : Finset (Fin (π.size + 1) × Fin (π.size + 1))}
    (h : ω.AvoidsMeshPattern ⟨π, s₁⟩) (hsub : s₁ ⊆ s₂) :
    ω.AvoidsMeshPattern ⟨π, s₂⟩ := by
  rintro ⟨e, hiso, hsh⟩
  exact h ⟨e, hiso, fun c hc p ↦ hsh c (hsub hc) p⟩

/-- Avoiding the underlying classical pattern `M.pattern` implies avoiding the mesh pattern `M`. -/
theorem AvoidsMeshPattern.of_avoidsPattern {n : ℕ} {ω : Perm (Fin n)} {M : MeshPattern}
    (h : ω.AvoidsPattern M.pattern) : ω.AvoidsMeshPattern M :=
  fun hc ↦ h hc.containsPattern

theorem size_le_of_containsMeshPattern {n : ℕ} {ω : Perm (Fin n)} {M : MeshPattern}
    (h : ω.ContainsMeshPattern M) : M.size ≤ n :=
  size_le_of_containsPattern h.containsPattern

theorem not_containsMeshPattern_of_lt {n : ℕ} (ω : Perm (Fin n)) {M : MeshPattern}
    (h : n < M.size) : ¬ ω.ContainsMeshPattern M :=
  fun hc ↦ not_le_of_gt h (size_le_of_containsMeshPattern hc)

theorem avoidsMeshPattern_of_lt {n : ℕ} (ω : Perm (Fin n)) {M : MeshPattern}
    (h : n < M.size) : ω.AvoidsMeshPattern M :=
  not_containsMeshPattern_of_lt ω h

@[simp] theorem not_containsMeshPattern_zero (ω : Perm (Fin 0)) (M : MeshPattern) :
    ¬ ω.ContainsMeshPattern M :=
  not_containsMeshPattern_of_lt ω M.size_pos

theorem avoidsMeshPattern_zero (ω : Perm (Fin 0)) (M : MeshPattern) :
    ω.AvoidsMeshPattern M :=
  not_containsMeshPattern_zero ω M

end Core

section BivincularCharacterizations

private def pos3 {α : Type*} (i j k : α) : Fin 3 → α
  | ⟨0, _⟩ => i
  | ⟨1, _⟩ => j
  | ⟨2, _⟩ => k

private theorem strictMono_pos3 {α : Type*} [Preorder α] {i j k : α} (hij : i < j) (hjk : j < k) :
    StrictMono (pos3 i j k) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro a
  fin_cases a
  · exact hij
  · exact hjk

private theorem inMeshColumn_fin3_two_iff {n : ℕ} (e : Fin 3 ↪o Fin n) (p : Fin n) :
    InMeshColumn e p 2 ↔ e 1 < p ∧ p < e 2 := by
  rw [inMeshColumn_def]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1 1 (by decide), h2 2 (by decide)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · fin_cases a
      · exact (e.strictMono (by decide : (0 : Fin 3) < 1)).trans h1
      · exact h1
      · simp at ha
    · fin_cases a
      · simp at ha
      · simp at ha
      · exact h2

private theorem colCells_three_two_iff {n : ℕ} (ω : Perm (Fin n)) (π : PatternPerm)
    (hsz : π.size = 3) (e : Fin π.size ↪o Fin n)
    (hiso : IsOrderIsomorphic (fun i ↦ ω (e i)) π.perm) :
    (∀ c ∈ MeshPattern.colCells 3 2, ∀ p : Fin n,
      ¬ (InMeshColumn e p (c.1.cast (by omega)) ∧ InMeshRow ω π e p (c.2.cast (by omega)))) ↔
      (e ((2 : Fin 3).cast hsz.symm)).val = (e ((1 : Fin 3).cast hsz.symm)).val + 1 := by
  cases π with
  | mk m hm p =>
    dsimp only at hsz; subst hsz; dsimp only at *
    simp only [MeshPattern.mem_colCells, Prod.forall, Fin.cast_refl, id_eq]
    constructor
    · intro hcol
      have h12 : e 1 < e 2 := e.strictMono (by decide : (1 : Fin 3) < 2)
      by_contra hne
      have hlt : (e 1).val + 1 < (e 2).val := by
        have : (e 1).val < (e 2).val := h12
        omega
      let q : Fin n := ⟨(e 1).val + 1, hlt.trans (e 2).isLt⟩
      have hq_not_range : ∀ a : Fin 3, q ≠ e a := fun a ↦ by
        fin_cases a
        · have h01 : (e 0).val < (e 1).val := e.strictMono (by decide : (0 : Fin 3) < 1)
          exact Fin.ne_of_val_ne (by dsimp [q]; omega)
        · exact Fin.ne_of_val_ne (by dsimp [q]; omega)
        · exact Fin.ne_of_val_ne (by dsimp [q]; omega)
      obtain ⟨y, hy⟩ := exists_inMeshRow_of_not_mem_range ω ⟨3, hm, p⟩ e hiso q hq_not_range
      exact hcol 2 y rfl q ⟨(inMeshColumn_fin3_two_iff e q).mpr
        ⟨Fin.lt_def.mpr (by dsimp [q]; omega), Fin.lt_def.mpr hlt⟩, hy⟩
    · intro hadj x y hx q ⟨hcolq, _⟩
      subst hx
      obtain ⟨h1, h2⟩ := (inMeshColumn_fin3_two_iff e q).mp hcolq
      have h1' : (e 1).val < q.val := h1
      have h2' : q.val < (e 2).val := h2
      omega

private theorem inMeshRow_fin3_two_iff {n : ℕ} (ω : Perm (Fin n)) (p : Equiv.Perm (Fin 3))
    (e : Fin 3 ↪o Fin n) (hiso : IsOrderIsomorphic (fun i ↦ ω (e i)) p)
    (a₀ a₁ a₂ : Fin 3) (ha₀ : (p a₀).val = 0) (ha₁ : (p a₁).val = 1) (ha₂ : (p a₂).val = 2)
    (q : Fin n) :
    InMeshRow ω ⟨3, by decide, p⟩ e q 2 ↔ ω (e a₁) < ω q ∧ ω q < ω (e a₂) := by
  have ha₀' : p a₀ = 0 := Fin.ext ha₀
  have ha₁' : p a₁ = 1 := Fin.ext ha₁
  have ha₂' : p a₂ = 2 := Fin.ext ha₂
  have hlt01 : ω (e a₀) < ω (e a₁) := (hiso a₀ a₁).mpr (by rw [ha₀', ha₁']; decide)
  rw [inMeshRow_def]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1 a₁ (by dsimp; omega), h2 a₂ (by dsimp; omega)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · have ha_ne : p a ≠ p a₂ := fun heq ↦ by
        have : (p a).val = (p a₂).val := congrArg Fin.val heq
        dsimp at ha; omega
      have ha_ne' : a ≠ a₂ := fun heq ↦ ha_ne (congrArg p heq)
      have ha_cases : a = a₀ ∨ a = a₁ := by
        fin_cases a <;> fin_cases a₀ <;> fin_cases a₁ <;> fin_cases a₂ <;> simp_all
      rcases ha_cases with h | h
      · subst h; exact hlt01.trans h1
      · subst h; exact h1
    · have ha_eq : a = a₂ := by
        have hge2 : 2 ≤ (p a).val := ha
        have hlt3 : (p a).val < 3 := (p a).isLt
        have hpa : p a = 2 := Fin.ext (by omega)
        exact p.injective (hpa.trans ha₂'.symm)
      subst ha_eq
      exact h2

private theorem rowCells_three_two_iff {n : ℕ} (ω : Perm (Fin n)) (π : PatternPerm)
    (hsz : π.size = 3) (e : Fin π.size ↪o Fin n)
    (hiso : IsOrderIsomorphic (fun i ↦ ω (e i)) π.perm)
    (a₀ a₁ a₂ : Fin 3)
    (ha₀ : (π.perm (a₀.cast hsz.symm)).val = 0)
    (ha₁ : (π.perm (a₁.cast hsz.symm)).val = 1)
    (ha₂ : (π.perm (a₂.cast hsz.symm)).val = 2) :
    (∀ c ∈ MeshPattern.rowCells 3 2, ∀ q : Fin n,
      ¬ (InMeshColumn e q (c.1.cast (by omega)) ∧ InMeshRow ω π e q (c.2.cast (by omega)))) ↔
      (ω (e (a₂.cast hsz.symm))).val = (ω (e (a₁.cast hsz.symm))).val + 1 := by
  cases π with
  | mk m hm p =>
    dsimp only at hsz ha₀ ha₁ ha₂; subst hsz; dsimp only at *
    simp only [MeshPattern.mem_rowCells, Prod.forall, Fin.cast_refl, id_eq]
    have ha₀' : p a₀ = 0 := Fin.ext ha₀
    have ha₁' : p a₁ = 1 := Fin.ext ha₁
    have ha₂' : p a₂ = 2 := Fin.ext ha₂
    have hlt01 : ω (e a₀) < ω (e a₁) :=
      (hiso a₀ a₁).mpr (by rw [ha₀', ha₁']; exact (by decide : (0 : Fin 3) < 1))
    have hlt12 : ω (e a₁) < ω (e a₂) :=
      (hiso a₁ a₂).mpr (by rw [ha₁', ha₂']; exact (by decide : (1 : Fin 3) < 2))
    constructor
    · intro hrow
      by_contra hne
      have hlt : (ω (e a₁)).val + 1 < (ω (e a₂)).val := by
        have : (ω (e a₁)).val < (ω (e a₂)).val := hlt12
        omega
      let v : Fin n := ⟨(ω (e a₁)).val + 1, hlt.trans (ω (e a₂)).isLt⟩
      let q : Fin n := ω.symm v
      have hωq : ω q = v := ω.apply_symm_apply v
      have hq_not_range : ∀ a : Fin 3, q ≠ e a := fun a heq ↦ by
        have hval : (ω q).val = (ω (e a)).val := congrArg (fun z ↦ (ω z).val) heq
        rw [hωq] at hval
        have hne_all : a ≠ a₀ ∧ a ≠ a₁ ∧ a ≠ a₂ := by
          refine ⟨?_, ?_, ?_⟩
          · intro h; rw [h] at hval
            have : (ω (e a₀)).val < (ω (e a₁)).val := hlt01
            dsimp [v] at hval; omega
          · intro h; rw [h] at hval; dsimp [v] at hval; omega
          · intro h; rw [h] at hval; dsimp [v] at hval; omega
        fin_cases a <;> fin_cases a₀ <;> fin_cases a₁ <;> fin_cases a₂ <;> simp_all
      obtain ⟨x, hx⟩ := exists_inMeshColumn_of_not_mem_range e q hq_not_range
      have hrowq : InMeshRow ω ⟨3, hm, p⟩ e q 2 :=
        (inMeshRow_fin3_two_iff ω p e hiso a₀ a₁ a₂ ha₀ ha₁ ha₂ q).mpr
          ⟨Fin.lt_def.mpr (by rw [hωq]; dsimp [v]; omega),
           Fin.lt_def.mpr (by rw [hωq]; dsimp [v]; exact hlt)⟩
      exact hrow x 2 rfl q ⟨hx, hrowq⟩
    · intro hadj x y hy q ⟨_, hrowq⟩
      subst hy
      obtain ⟨h1, h2⟩ := (inMeshRow_fin3_two_iff ω p e hiso a₀ a₁ a₂ ha₀ ha₁ ha₂ q).mp hrowq
      have h1' : (ω (e a₁)).val < (ω q).val := h1
      have h2' : (ω q).val < (ω (e a₂)).val := h2
      omega

private theorem isOrderIsomorphic_pos3_perm123 {n : ℕ} (ω : Perm (Fin n)) {i j k : Fin n}
    (hij : i < j) (hjk : j < k) (hωij : ω i < ω j) (hωjk : ω j < ω k) :
    IsOrderIsomorphic
      (fun a ↦ ω (OrderEmbedding.ofStrictMono (pos3 i j k) (strictMono_pos3 hij hjk) a))
      PatternPerm.perm123.perm := by
  intro a b
  have hωik : ω i < ω k := hωij.trans hωjk
  change ω (pos3 i j k a) < ω (pos3 i j k b) ↔
    PatternPerm.perm123.perm a < PatternPerm.perm123.perm b
  fin_cases a <;> fin_cases b <;> dsimp only [pos3]
  · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (by decide)⟩
  · exact iff_true_intro hωij |>.trans (iff_true_intro (by decide)).symm
  · exact iff_true_intro hωik |>.trans (iff_true_intro (by decide)).symm
  · exact iff_false_intro (lt_asymm hωij) |>.trans (iff_false_intro (by decide)).symm
  · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (by decide)⟩
  · exact iff_true_intro hωjk |>.trans (iff_true_intro (by decide)).symm
  · exact iff_false_intro (lt_asymm hωik) |>.trans (iff_false_intro (by decide)).symm
  · exact iff_false_intro (lt_asymm hωjk) |>.trans (iff_false_intro (by decide)).symm
  · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (by decide)⟩

private theorem isOrderIsomorphic_pos3_perm132 {n : ℕ} (ω : Perm (Fin n)) {i j k : Fin n}
    (hij : i < j) (hjk : j < k) (hωik : ω i < ω k) (hωkj : ω k < ω j) :
    IsOrderIsomorphic
      (fun a ↦ ω (OrderEmbedding.ofStrictMono (pos3 i j k) (strictMono_pos3 hij hjk) a))
      PatternPerm.perm132.perm := by
  intro a b
  have hωij : ω i < ω j := hωik.trans hωkj
  change ω (pos3 i j k a) < ω (pos3 i j k b) ↔
    PatternPerm.perm132.perm a < PatternPerm.perm132.perm b
  fin_cases a <;> fin_cases b <;> dsimp only [pos3]
  · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (by decide)⟩
  · exact iff_true_intro hωij |>.trans (iff_true_intro (by decide)).symm
  · exact iff_true_intro hωik |>.trans (iff_true_intro (by decide)).symm
  · exact iff_false_intro (lt_asymm hωij) |>.trans (iff_false_intro (by decide)).symm
  · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (by decide)⟩
  · exact iff_false_intro (lt_asymm hωkj) |>.trans (iff_false_intro (by decide)).symm
  · exact iff_false_intro (lt_asymm hωik) |>.trans (iff_false_intro (by decide)).symm
  · exact iff_true_intro hωkj |>.trans (iff_true_intro (by decide)).symm
  · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (by decide)⟩

/-- Exact index-value characterization of containing `123*` (`MeshPattern.perm123Star`): `ω`
contains `123*` iff there exist positions `i < j` with `j + 1 < n`, `ω i < ω j`, and
`(ω (j + 1)).val = (ω j).val + 1`. -/
theorem containsMeshPattern_perm123Star_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.ContainsMeshPattern MeshPattern.perm123Star ↔
      ∃ (i j : Fin n) (hj : j.val + 1 < n),
        i < j ∧ ω i < ω j ∧ (ω ⟨j.val + 1, hj⟩).val = (ω j).val + 1 := by
  rw [containsMeshPattern_def]
  constructor
  · rintro ⟨e, hiso, hsh⟩
    have hcol : (e (2 : Fin 3)).val = (e (1 : Fin 3)).val + 1 :=
      (colCells_three_two_iff ω PatternPerm.perm123 rfl e hiso).mp fun c hc p ↦
        hsh c (Finset.mem_union_left _ hc) p
    have hrow : (ω (e (2 : Fin 3))).val = (ω (e (1 : Fin 3))).val + 1 :=
      (rowCells_three_two_iff ω PatternPerm.perm123 rfl e hiso 0 1 2 rfl rfl rfl).mp fun c hc p ↦
        hsh c (Finset.mem_union_right _ hc) p
    have hj : (e (1 : Fin 3)).val + 1 < n := hcol ▸ (e (2 : Fin 3)).isLt
    have he2 : e (2 : Fin 3) = ⟨(e (1 : Fin 3)).val + 1, hj⟩ := Fin.ext hcol
    have h01 : ω (e (0 : Fin 3)) < ω (e (1 : Fin 3)) :=
      (hiso (0 : Fin 3) (1 : Fin 3)).mpr (by decide)
    exact ⟨e (0 : Fin 3), e (1 : Fin 3), hj,
      e.strictMono (by decide : (0 : Fin 3) < 1), h01, he2 ▸ hrow⟩
  · rintro ⟨i, j, hj, hij, hωij, hadj⟩
    let k : Fin n := ⟨j.val + 1, hj⟩
    have hjk : j < k := Fin.lt_def.mpr (by dsimp [k]; omega)
    let e : Fin 3 ↪o Fin n := OrderEmbedding.ofStrictMono (pos3 i j k) (strictMono_pos3 hij hjk)
    have hωjk : ω j < ω k := Fin.lt_def.mpr (by change (ω k).val = (ω j).val + 1 at hadj; omega)
    have hiso : IsOrderIsomorphic (fun a ↦ ω (e a)) PatternPerm.perm123.perm :=
      isOrderIsomorphic_pos3_perm123 ω hij hjk hωij hωjk
    refine ⟨e, hiso, fun c hc p ↦ ?_⟩
    rcases Finset.mem_union.mp hc with hcol | hrow
    · exact (colCells_three_two_iff ω PatternPerm.perm123 rfl e hiso).mpr rfl c hcol p
    · exact (rowCells_three_two_iff ω PatternPerm.perm123 rfl e hiso 0 1 2 rfl rfl rfl).mpr
        hadj c hrow p

/-- Exact index-value characterization of avoiding `123*` (`MeshPattern.perm123Star`). -/
theorem avoidsMeshPattern_perm123Star_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.AvoidsMeshPattern MeshPattern.perm123Star ↔
      ∀ (i j : Fin n) (hj : j.val + 1 < n),
        i < j → ω i < ω j → (ω ⟨j.val + 1, hj⟩).val ≠ (ω j).val + 1 := by
  rw [avoidsMeshPattern_iff, containsMeshPattern_perm123Star_iff]
  push Not
  rfl

/-- Exact index-value characterization of containing `132*` (`MeshPattern.perm132Star`): `ω`
contains `132*` iff there exist positions `i < j` with `j + 1 < n`, `ω i < ω (j + 1)`, and
`(ω j).val = (ω (j + 1)).val + 1`. -/
theorem containsMeshPattern_perm132Star_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.ContainsMeshPattern MeshPattern.perm132Star ↔
      ∃ (i j : Fin n) (hj : j.val + 1 < n),
        i < j ∧ ω i < ω ⟨j.val + 1, hj⟩ ∧ (ω j).val = (ω ⟨j.val + 1, hj⟩).val + 1 := by
  rw [containsMeshPattern_def]
  constructor
  · rintro ⟨e, hiso, hsh⟩
    have hcol : (e (2 : Fin 3)).val = (e (1 : Fin 3)).val + 1 :=
      (colCells_three_two_iff ω PatternPerm.perm132 rfl e hiso).mp fun c hc p ↦
        hsh c (Finset.mem_union_left _ hc) p
    have hrow : (ω (e (1 : Fin 3))).val = (ω (e (2 : Fin 3))).val + 1 :=
      (rowCells_three_two_iff ω PatternPerm.perm132 rfl e hiso 0 2 1 rfl rfl rfl).mp fun c hc p ↦
        hsh c (Finset.mem_union_right _ hc) p
    have hj : (e (1 : Fin 3)).val + 1 < n := hcol ▸ (e (2 : Fin 3)).isLt
    have he2 : e (2 : Fin 3) = ⟨(e (1 : Fin 3)).val + 1, hj⟩ := Fin.ext hcol
    have h02 : ω (e (0 : Fin 3)) < ω (e (2 : Fin 3)) :=
      (hiso (0 : Fin 3) (2 : Fin 3)).mpr (by decide)
    exact ⟨e (0 : Fin 3), e (1 : Fin 3), hj,
      e.strictMono (by decide : (0 : Fin 3) < 1), he2 ▸ h02, he2 ▸ hrow⟩
  · rintro ⟨i, j, hj, hij, hωik, hadj⟩
    let k : Fin n := ⟨j.val + 1, hj⟩
    have hjk : j < k := Fin.lt_def.mpr (by dsimp [k]; omega)
    let e : Fin 3 ↪o Fin n := OrderEmbedding.ofStrictMono (pos3 i j k) (strictMono_pos3 hij hjk)
    have hωkj : ω k < ω j := Fin.lt_def.mpr (by change (ω j).val = (ω k).val + 1 at hadj; omega)
    have hiso : IsOrderIsomorphic (fun a ↦ ω (e a)) PatternPerm.perm132.perm :=
      isOrderIsomorphic_pos3_perm132 ω hij hjk hωik hωkj
    refine ⟨e, hiso, fun c hc p ↦ ?_⟩
    rcases Finset.mem_union.mp hc with hcol | hrow
    · exact (colCells_three_two_iff ω PatternPerm.perm132 rfl e hiso).mpr rfl c hcol p
    · exact (rowCells_three_two_iff ω PatternPerm.perm132 rfl e hiso 0 2 1 rfl rfl rfl).mpr
        hadj c hrow p

/-- Exact index-value characterization of avoiding `132*` (`MeshPattern.perm132Star`). -/
theorem avoidsMeshPattern_perm132Star_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.AvoidsMeshPattern MeshPattern.perm132Star ↔
      ∀ (i j : Fin n) (hj : j.val + 1 < n),
        i < j → ω i < ω ⟨j.val + 1, hj⟩ → (ω j).val ≠ (ω ⟨j.val + 1, hj⟩).val + 1 := by
  rw [avoidsMeshPattern_iff, containsMeshPattern_perm132Star_iff]
  push Not
  rfl

/-- Any `123`-avoiding permutation avoids `123*`. -/
theorem AvoidsMeshPattern.perm123Star_of_perm123 {n : ℕ} {ω : Perm (Fin n)}
    (h : ω.AvoidsPattern PatternPerm.perm123) :
    ω.AvoidsMeshPattern MeshPattern.perm123Star :=
  AvoidsMeshPattern.of_avoidsPattern h

/-- Any `132`-avoiding permutation avoids `132*`. -/
theorem AvoidsMeshPattern.perm132Star_of_perm132 {n : ℕ} {ω : Perm (Fin n)}
    (h : ω.AvoidsPattern PatternPerm.perm132) :
    ω.AvoidsMeshPattern MeshPattern.perm132Star :=
  AvoidsMeshPattern.of_avoidsPattern h

end BivincularCharacterizations

section MeshWitnesses

/-- The permutation `12543` on `Fin 5` contains `132*` and avoids `123*`. -/
theorem perm12543_mesh_witness :
    ContainsMeshPattern
        (PatternPerm.ofList [1, 2, 5, 4, 3] (by decide) (by decide) (by decide)).perm
        MeshPattern.perm132Star ∧
      AvoidsMeshPattern
        (PatternPerm.ofList [1, 2, 5, 4, 3] (by decide) (by decide) (by decide)).perm
        MeshPattern.perm123Star := by decide

/-- The permutation `12453` on `Fin 5` contains `123*` and avoids `132*`. -/
theorem perm12453_mesh_witness :
    ContainsMeshPattern
        (PatternPerm.ofList [1, 2, 4, 5, 3] (by decide) (by decide) (by decide)).perm
        MeshPattern.perm123Star ∧
      AvoidsMeshPattern
        (PatternPerm.ofList [1, 2, 4, 5, 3] (by decide) (by decide) (by decide)).perm
        MeshPattern.perm132Star := by decide

/-- The permutation `12534` on `Fin 5` contains `123*` (at positions `0, 3, 4`) and avoids
`132*`. -/
theorem perm12534_mesh_witness :
    ContainsMeshPattern
        (PatternPerm.ofList [1, 2, 5, 3, 4] (by decide) (by decide) (by decide)).perm
        MeshPattern.perm123Star ∧
      AvoidsMeshPattern
        (PatternPerm.ofList [1, 2, 5, 3, 4] (by decide) (by decide) (by decide)).perm
        MeshPattern.perm132Star := by decide

/-- The permutation `14253` on `Fin 5` avoids both `123*` and `132*` while containing both
classical patterns `123` and `132`. -/
theorem perm14253_mesh_witness :
    AvoidsMeshPattern
        (PatternPerm.ofList [1, 4, 2, 5, 3] (by decide) (by decide) (by decide)).perm
        MeshPattern.perm123Star ∧
      AvoidsMeshPattern
        (PatternPerm.ofList [1, 4, 2, 5, 3] (by decide) (by decide) (by decide)).perm
        MeshPattern.perm132Star ∧
      ContainsPattern
        (PatternPerm.ofList [1, 4, 2, 5, 3] (by decide) (by decide) (by decide)).perm
        PatternPerm.perm123 ∧
      ContainsPattern
        (PatternPerm.ofList [1, 4, 2, 5, 3] (by decide) (by decide) (by decide)).perm
        PatternPerm.perm132 := by decide

/-- Zero-length boundary witness: the unique permutation on `Fin 0` avoids `123*` and `132*`. -/
theorem one_avoidsMeshPattern_fin0 :
    (1 : Perm (Fin 0)).AvoidsMeshPattern MeshPattern.perm123Star ∧
      (1 : Perm (Fin 0)).AvoidsMeshPattern MeshPattern.perm132Star := by decide

end MeshWitnesses

end Equiv.Perm
