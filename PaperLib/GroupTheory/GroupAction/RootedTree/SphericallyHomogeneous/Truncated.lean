module

public import PaperLib.GroupTheory.GroupAction.RootedTree.SphericallyHomogeneous.Basic

/-!
# Rooted, Truncated, Finitary, and Spherically Transitive Automorphisms of `SeqTreeAut`

This module develops rooted automorphisms, finite-depth truncated automorphisms, finitary
automorphisms, and spherical transitivity for `SeqTreeAut X`, building on
`PaperLib.GroupTheory.GroupAction.RootedTree.SphericallyHomogeneous.Basic`:

1. **Rooted and finite-depth truncated automorphisms**:
   The injective rooted-automorphism embedding `SeqTreeAut.rootedAut`, finite-depth truncated
   automorphisms `SeqTruncatedTreeAut X n` with `SeqTruncatedTreeAut.bottomHom_injective`,
   `SeqTreeAut.truncHom`, `SeqTreeAut.finitaryAut`, `SeqTreeAut.finitaryTrunc`, and the canonical
   isomorphism `SeqTruncatedTreeAut.rangeLevelHomMulEquiv`.
2. **Finitary automorphisms and subgroup**:
   `SeqTreeAut.IsFinitary`, closure under `1`, `*`, `⁻¹`, and finitary conjugation,
   `SeqTreeAut.finitarySubgroup`, and finitarity of `finitaryAut`, `finitaryTrunc`, and
   `rootedAut`.
3. **Spherical transitivity and concrete witnesses on `fun n ↦ Fin (n + 2)`**:
   `SeqTreeAut.ActsTransitivelyOnLevel`, `SeqTreeAut.IsLevelTransitive`, spherical transitivity of
   `⊤`, non-transitivity of `⊥`, and nontrivial finitary (`growingFinRootedSwap`) and non-finitary
   (`growingFinDiagonalSwap`) automorphisms on `fun n ↦ Fin (n + 2)`.

## Main declarations

- `SeqTreeAut.rootedAut`, `SeqTreeAut.rootedAut_injective`
- `IsSeqTruncatedTreeAut`, `seqTruncatedTreeAutSubgroup`, `SeqTruncatedTreeAut`,
  `SeqTruncatedTreeAut.levelHom`, `SeqTruncatedTreeAut.levelPerm`, `SeqTruncatedTreeAut.bottomHom`,
  `SeqTruncatedTreeAut.bottomHom_injective`, `SeqTreeAut.truncHom`, `SeqTreeAut.finitaryAut`,
  `SeqTreeAut.finitaryAut_injective`, `SeqTreeAut.truncHom_surjective`, `SeqTreeAut.finitaryTrunc`,
  `SeqTruncatedTreeAut.rangeLevelHomMulEquiv`
- `SeqTreeAut.IsFinitary`, `SeqTreeAut.finitarySubgroup`, `SeqTreeAut.isFinitary_finitaryAut`,
  `SeqTreeAut.isFinitary_finitaryTrunc`, `SeqTreeAut.isFinitary_rootedAut`
- `SeqTreeAut.ActsTransitivelyOnLevel`, `SeqTreeAut.IsLevelTransitive`,
  `SeqTreeAut.isLevelTransitive_top`, `SeqTreeAut.not_isLevelTransitive_bot`
- `SeqTreeAut.growingFinRootedSwap`, `SeqTreeAut.isFinitary_growingFinRootedSwap`,
  `SeqTreeAut.growingFinDiagonalSwap`, `SeqTreeAut.not_isFinitary_growingFinDiagonalSwap`

## References

* Alex Bishop, Eduard Schesler, *A branch group with unsolvable conjugacy problem*,
  arXiv:2509.12161 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped SeqTreeWord

/-! ### 1. Rooted and Finite-Depth Truncated Automorphisms -/

namespace SeqTreeAut

variable {X : ℕ → Type*}

/-- Rooted automorphism homomorphism $\widehat{\cdot} : \mathrm{Sym}(X_0) \to
\mathrm{Aut}(\mathcal{T}_X)$ sending $\sigma$ to $x w \mapsto \sigma(x) w$. -/
def rootedAut : Equiv.Perm (X 0) →* SeqTreeAut X where
  toFun σ := wreathMk σ 1
  map_one' := wreathMk_one
  map_mul' σ₁ σ₂ := by
    rw [wreathMk_mul]
    simp only [Pi.one_apply, mul_one]
    rfl

theorem rootedAut_def (σ : Equiv.Perm (X 0)) : rootedAut σ = wreathMk σ 1 := rfl

@[grind =]
theorem rootedAut_cons (σ : Equiv.Perm (X 0)) (x : X 0) (w : SeqTreeWord (SeqTreeShift X 1)) :
    rootedAut σ (SeqTreeWord.cons x w) = SeqTreeWord.cons (σ x) w := by
  rw [rootedAut_def, wreathMk_cons, Pi.one_apply, one_apply]

@[simp, grind =]
theorem firstLevelPerm_rootedAut (σ : Equiv.Perm (X 0)) :
    (rootedAut σ).firstLevelPerm = σ := firstLevelPerm_wreathMk σ 1

@[simp, grind =]
theorem restrictLetter_rootedAut (σ : Equiv.Perm (X 0)) (x : X 0) :
    (rootedAut σ).restrictLetter x = 1 := restrictLetter_wreathMk σ 1 x

@[simp, grind =]
theorem firstLevelHom_comp_rootedAut :
    (firstLevelHom (X := X)).comp rootedAut = MonoidHom.id (Equiv.Perm (X 0)) := by
  ext σ x; simp

/-- `SeqTreeAut.rootedAut` is injective for every alphabet sequence $X$. -/
theorem rootedAut_injective : Function.Injective (rootedAut (X := X)) :=
  Function.LeftInverse.injective firstLevelPerm_rootedAut

end SeqTreeAut

/-- Prefix-preserving family of level permutations up to depth $n$ on `LevelWord X`. -/
def IsSeqTruncatedTreeAut {X : ℕ → Type*} {n : ℕ}
    (p : ∀ k : Fin (n + 1), Equiv.Perm (LevelWord X k.val)) : Prop :=
  ∀ ⦃i j : Fin (n + 1)⦄ ⦃v : LevelWord X i.val⦄ ⦃w : LevelWord X j.val⦄,
    (⟨i.val, v⟩ : SeqTreeWord X) ≤_pref ⟨j.val, w⟩ →
      (⟨i.val, p i v⟩ : SeqTreeWord X) ≤_pref ⟨j.val, p j w⟩

theorem isSeqTruncatedTreeAut_def {X : ℕ → Type*} {n : ℕ}
    (p : ∀ k : Fin (n + 1), Equiv.Perm (LevelWord X k.val)) :
    IsSeqTruncatedTreeAut p =
      ∀ ⦃i j : Fin (n + 1)⦄ ⦃v : LevelWord X i.val⦄ ⦃w : LevelWord X j.val⦄,
        (⟨i.val, v⟩ : SeqTreeWord X) ≤_pref ⟨j.val, w⟩ →
          (⟨i.val, p i v⟩ : SeqTreeWord X) ≤_pref ⟨j.val, p j w⟩ := rfl

@[grind =]
theorem isSeqTruncatedTreeAut_iff {X : ℕ → Type*} {n : ℕ}
    {p : ∀ k : Fin (n + 1), Equiv.Perm (LevelWord X k.val)} :
    IsSeqTruncatedTreeAut p ↔
      ∀ ⦃i j : Fin (n + 1)⦄ ⦃v : LevelWord X i.val⦄ ⦃w : LevelWord X j.val⦄,
        (⟨i.val, v⟩ : SeqTreeWord X) ≤_pref ⟨j.val, w⟩ →
          (⟨i.val, p i v⟩ : SeqTreeWord X) ≤_pref ⟨j.val, p j w⟩ := Iff.rfl

/-- Subgroup of depth-$n$ truncated tree automorphisms inside $\prod_{k \le n} \mathrm{Sym}(X^k)$.
-/
def seqTruncatedTreeAutSubgroup (X : ℕ → Type*) (n : ℕ) :
    Subgroup (∀ k : Fin (n + 1), Equiv.Perm (LevelWord X k.val)) where
  carrier := {p | IsSeqTruncatedTreeAut p}
  one_mem' _ _ _ _ h := h
  mul_mem' hp hq _ _ _ _ h := hp (hq h)
  inv_mem' {p} hp i j v w hvw := by
    have hij : i.val ≤ j.val := hvw.fst_le
    let u : LevelWord X i.val := (p⁻¹ j w).take hij
    have hpu : (⟨i.val, p i u⟩ : SeqTreeWord X) ≤_pref ⟨j.val, w⟩ := by
      simpa using hp (i := i) (j := j) (v := u) (w := p⁻¹ j w) ⟨hij, fun _ ↦ rfl⟩
    have hpu_eq : p i u = v := funext fun m ↦ (hpu.2 m).trans (hvw.2 m).symm
    exact ((p i).injective (by simp [hpu_eq]) : u = p⁻¹ i v) ▸ ⟨hij, fun _ ↦ rfl⟩

/-- Group $\mathrm{Aut}(\mathcal{T}_X^{[n]})$ of depth-$n$ truncated automorphisms of
$\mathcal{T}_X$. -/
def SeqTruncatedTreeAut (X : ℕ → Type*) (n : ℕ) : Type _ := ↥(seqTruncatedTreeAutSubgroup X n)

namespace SeqTruncatedTreeAut

variable {X : ℕ → Type*}

/-- Group structure on `SeqTruncatedTreeAut X n` under levelwise composition. -/
instance instGroup (n : ℕ) : Group (SeqTruncatedTreeAut X n) :=
  Subgroup.toGroup (seqTruncatedTreeAutSubgroup X n)

/-- Inhabited instance on `SeqTruncatedTreeAut X n`, witnessed by $1$. -/
instance instInhabited (n : ℕ) : Inhabited (SeqTruncatedTreeAut X n) := ⟨1⟩

/-- Level-$k$ evaluation homomorphism $\mathrm{Aut}(\mathcal{T}_X^{[n]}) \to \mathrm{Sym}(X^k)$. -/
def levelHom {n : ℕ} (k : Fin (n + 1)) :
    SeqTruncatedTreeAut X n →* Equiv.Perm (LevelWord X k.val) where
  toFun p := p.val k
  map_one' := rfl
  map_mul' _ _ := rfl

@[ext]
theorem ext {n : ℕ} {p q : SeqTruncatedTreeAut X n}
    (h : ∀ (k : Fin (n + 1)) (v : LevelWord X k.val), levelHom k p v = levelHom k q v) : p = q :=
  Subtype.ext <| funext fun k ↦ Equiv.ext (h k)

theorem isPrefix_apply {n : ℕ} (p : SeqTruncatedTreeAut X n) {i j : Fin (n + 1)}
    {v : LevelWord X i.val} {w : LevelWord X j.val}
    (h : (⟨i.val, v⟩ : SeqTreeWord X) ≤_pref ⟨j.val, w⟩) :
    (⟨i.val, levelHom i p v⟩ : SeqTreeWord X) ≤_pref ⟨j.val, levelHom j p w⟩ := p.property h

/-- Level-$k$ permutation induced by $p \in \mathrm{Aut}(\mathcal{T}_X^{[n]})$ for $k \le n$. -/
def levelPerm {n k : ℕ} (hk : k ≤ n) (p : SeqTruncatedTreeAut X n) : Equiv.Perm (LevelWord X k) :=
  levelHom ⟨k, Nat.lt_succ_of_le hk⟩ p

/-- Bottom-level action homomorphism $\mathrm{Aut}(\mathcal{T}_X^{[n]}) \to \mathrm{Sym}(X^n)$. -/
def bottomHom {n : ℕ} : SeqTruncatedTreeAut X n →* Equiv.Perm (LevelWord X n) :=
  levelHom (Fin.last n)

/-- When every level alphabet $X_k$ is nonempty, `bottomHom` is injective. -/
theorem bottomHom_injective [hX : ∀ k, Nonempty (X k)] {n : ℕ} :
    Function.Injective (bottomHom (X := X) (n := n)) := by
  intro p q hpq
  refine SeqTruncatedTreeAut.ext fun i v ↦ ?_
  let u : LevelWord X n := fun j ↦ if hj : j.val < i.val then v ⟨j.val, hj⟩ else (hX j.val).some
  have hpref : (⟨i.val, v⟩ : SeqTreeWord X) ≤_pref ⟨n, u⟩ :=
    ⟨Nat.le_of_lt_succ i.isLt, fun m ↦ by dsimp [u]; simp [m.isLt]⟩
  have hp := p.isPrefix_apply (j := Fin.last n) hpref
  have hq := q.isPrefix_apply (j := Fin.last n) hpref
  exact funext fun m ↦ (hp.2 m).trans ((congrFun (DFunLike.congr_fun hpq u) _).trans (hq.2 m).symm)

end SeqTruncatedTreeAut

namespace SeqTreeAut

variable {X : ℕ → Type*}

/-- Depth-$n$ truncation homomorphism $\mathrm{res}_n : \mathrm{Aut}(\mathcal{T}_X) \to
\mathrm{Aut}(\mathcal{T}_X^{[n]})$. -/
def truncHom (n : ℕ) : SeqTreeAut X →* SeqTruncatedTreeAut X n where
  toFun g := ⟨fun k ↦ levelHom k.val g, fun _ _ _ _ h ↦ by
    rw [mk_levelHom, mk_levelHom]; exact g.isPrefix_apply h⟩
  map_one' := SeqTruncatedTreeAut.ext fun _ _ ↦ rfl
  map_mul' g h := SeqTruncatedTreeAut.ext fun k v ↦ by
    change levelHom k.val (g * h) v = (levelHom k.val g * levelHom k.val h) v; rw [map_mul]

@[simp, grind =]
theorem levelHom_truncHom {n : ℕ} (k : Fin (n + 1)) (g : SeqTreeAut X) :
    SeqTruncatedTreeAut.levelHom k (truncHom n g) = levelHom k.val g := rfl

@[simp, grind =]
theorem bottomHom_truncHom (n : ℕ) (g : SeqTreeAut X) :
    SeqTruncatedTreeAut.bottomHom (truncHom n g) = levelHom n g := rfl

/-- Word action of a depth-$n$ truncated automorphism extended trivially below level $n$. -/
def finitaryFun {n : ℕ} (p : SeqTruncatedTreeAut X n) (u : SeqTreeWord X) : SeqTreeWord X :=
  if hu : u.1 ≤ n then ⟨u.1, p.levelPerm hu u.2⟩
  else SeqTreeWord.append (SeqTruncatedTreeAut.bottomHom p (u.takeLevel (Nat.le_of_not_ge hu)))
    (u.drop n)

private lemma fst_finitaryFun {n : ℕ} (p : SeqTruncatedTreeAut X n) (u : SeqTreeWord X) :
    (finitaryFun p u).1 = u.1 := by
  by_cases hu : u.1 ≤ n
  · simp [finitaryFun, hu]
  · simp [finitaryFun, hu, Nat.add_sub_of_le (Nat.le_of_not_ge hu)]

private lemma finitaryFun_append {n : ℕ} (p : SeqTruncatedTreeAut X n) (v : LevelWord X n)
    (w : SeqTreeWord (SeqTreeShift X n)) :
    finitaryFun p (SeqTreeWord.append v w) =
      SeqTreeWord.append (SeqTruncatedTreeAut.bottomHom p v) w := by
  by_cases hu : (SeqTreeWord.append v w).1 ≤ n
  · have hw0 : w = SeqTreeWord.nil :=
      SeqTreeWord.eq_nil_iff_fst_eq_zero.mpr (by rw [SeqTreeWord.fst_append] at hu; omega)
    rw [hw0, SeqTreeWord.append_nil_right, SeqTreeWord.append_nil_right]
    simp [finitaryFun, SeqTruncatedTreeAut.levelPerm, SeqTruncatedTreeAut.bottomHom, Fin.last]
  · simp only [finitaryFun, hu, ↓reduceDIte, SeqTreeWord.takeLevel_append, SeqTreeWord.drop_append]

private lemma finitaryFun_one {n : ℕ} (u : SeqTreeWord X) :
    finitaryFun (1 : SeqTruncatedTreeAut X n) u = u := by
  by_cases hu : u.1 ≤ n
  · simp [finitaryFun, hu, SeqTruncatedTreeAut.levelPerm]
  · simp only [finitaryFun, hu, ↓reduceDIte, map_one, Equiv.Perm.one_apply]
    exact SeqTreeWord.append_takeLevel_drop u (Nat.le_of_not_ge hu)

private lemma finitaryFun_mul {n : ℕ} (p q : SeqTruncatedTreeAut X n) (u : SeqTreeWord X) :
    finitaryFun (p * q) u = finitaryFun p (finitaryFun q u) := by
  by_cases hu : u.1 ≤ n
  · have hq : finitaryFun q u = ⟨u.1, q.levelPerm hu u.2⟩ := by simp [finitaryFun, hu]
    rw [hq]
    simp [finitaryFun, hu, SeqTruncatedTreeAut.levelPerm]
  · have hle : n ≤ u.1 := Nat.le_of_not_ge hu
    rw [← SeqTreeWord.append_takeLevel_drop u hle, finitaryFun_append, finitaryFun_append,
      finitaryFun_append, map_mul, Equiv.Perm.mul_apply]

private lemma isPrefix_finitaryFun {n : ℕ} (p : SeqTruncatedTreeAut X n)
    {u₁ u₂ : SeqTreeWord X} (h : u₁ ≤_pref u₂) : finitaryFun p u₁ ≤_pref finitaryFun p u₂ := by
  have hlen := h.fst_le
  by_cases h₂ : u₂.1 ≤ n
  · have h₁ : u₁.1 ≤ n := hlen.trans h₂
    simpa [finitaryFun, h₁, h₂, SeqTruncatedTreeAut.levelPerm] using
      p.isPrefix_apply (i := ⟨u₁.1, Nat.lt_succ_of_le h₁⟩) (j := ⟨u₂.1, Nat.lt_succ_of_le h₂⟩) h
  · have hn₂ : n ≤ u₂.1 := Nat.le_of_not_ge h₂
    by_cases h₁ : u₁.1 ≤ n
    · have hp := p.isPrefix_apply (i := ⟨u₁.1, Nat.lt_succ_of_le h₁⟩) (j := Fin.last n)
        (show u₁ ≤_pref ⟨n, u₂.takeLevel hn₂⟩ from ⟨h₁, fun m ↦ h.2 m⟩)
      rw [← SeqTreeWord.append_takeLevel_drop u₂ hn₂, finitaryFun_append]
      simpa [finitaryFun, h₁, SeqTruncatedTreeAut.levelPerm, SeqTruncatedTreeAut.bottomHom] using
        hp.trans (SeqTreeWord.isPrefix_append _ _)
    · have hn₁ : n ≤ u₁.1 := Nat.le_of_not_ge h₁
      have hv_eq : u₁.takeLevel hn₁ = u₂.takeLevel hn₂ :=
        funext fun m ↦ h.2 ⟨m.val, lt_of_lt_of_le m.isLt hn₁⟩
      rw [← SeqTreeWord.append_takeLevel_drop u₁ hn₁,
        ← SeqTreeWord.append_takeLevel_drop u₂ hn₂, hv_eq] at h ⊢
      rw [finitaryFun_append, finitaryFun_append, SeqTreeWord.append_isPrefix_append_iff]
      exact (SeqTreeWord.append_isPrefix_append_iff _).mp h

/-- Finitary extension homomorphism $\widehat{\cdot} : \mathrm{Aut}(\mathcal{T}_X^{[n]}) \to
\mathrm{Aut}(\mathcal{T}_X)$ extending by trivial sections below level $n$. -/
def finitaryAut {n : ℕ} : SeqTruncatedTreeAut X n →* SeqTreeAut X where
  toFun p :=
    ⟨{ toFun := finitaryFun p
       invFun := finitaryFun p⁻¹
       left_inv := fun u ↦ by rw [← finitaryFun_mul, inv_mul_cancel, finitaryFun_one]
       right_inv := fun u ↦ by rw [← finitaryFun_mul, mul_inv_cancel, finitaryFun_one] },
      by exact fst_finitaryFun p,
      by exact fun {_ _} h ↦ isPrefix_finitaryFun p h⟩
  map_one' := by exact ext finitaryFun_one
  map_mul' p q := by exact ext (finitaryFun_mul p q)

theorem finitaryAut_apply {n : ℕ} (p : SeqTruncatedTreeAut X n) (u : SeqTreeWord X) :
    finitaryAut p u = finitaryFun p u := rfl

@[grind =]
theorem finitaryAut_append {n : ℕ} (p : SeqTruncatedTreeAut X n) (v : LevelWord X n)
    (w : SeqTreeWord (SeqTreeShift X n)) :
    finitaryAut p (SeqTreeWord.append v w) =
      SeqTreeWord.append (SeqTruncatedTreeAut.bottomHom p v) w :=
  finitaryFun_append p v w

@[simp, grind =]
theorem truncHom_finitaryAut {n : ℕ} (p : SeqTruncatedTreeAut X n) :
    truncHom n (finitaryAut p) = p := by
  refine SeqTruncatedTreeAut.ext fun ⟨k, hk⟩ v ↦ ?_
  have hle : k ≤ n := Nat.le_of_lt_succ hk
  have h : finitaryAut p ⟨k, v⟩ = ⟨k, p.levelPerm hle v⟩ := by
    rw [finitaryAut_apply]; simp [finitaryFun, hle]
  have hmk := mk_levelHom k (finitaryAut p) v
  rw [h] at hmk
  exact eq_of_heq (Sigma.mk.inj_iff.mp hmk).2

/-- `SeqTreeAut.finitaryAut` is injective for every depth $n$ and alphabet sequence $X$. -/
theorem finitaryAut_injective {n : ℕ} : Function.Injective (finitaryAut (X := X) (n := n)) :=
  Function.LeftInverse.injective truncHom_finitaryAut

/-- `SeqTreeAut.truncHom n` is surjective for every depth $n$ and alphabet sequence $X$. -/
theorem truncHom_surjective (n : ℕ) : Function.Surjective (truncHom (X := X) n) :=
  fun p ↦ ⟨finitaryAut p, truncHom_finitaryAut p⟩

@[simp, grind =]
theorem smul_finitaryAut_bottom {n : ℕ} (p : SeqTruncatedTreeAut X n) (v : LevelWord X n) :
    finitaryAut p • v = SeqTruncatedTreeAut.bottomHom p v := by
  have h := bottomHom_truncHom n (finitaryAut p)
  rw [truncHom_finitaryAut] at h
  exact (DFunLike.congr_fun h v).symm

@[simp, grind =]
theorem restrict_finitaryAut_self {n : ℕ} (p : SeqTruncatedTreeAut X n) (v : LevelWord X n) :
    (finitaryAut p).restrict v = 1 :=
  ((eq_restrict_iff (finitaryAut p) v).mpr fun w ↦ by
    rw [finitaryAut_append, smul_finitaryAut_bottom, one_apply]).symm

/-- Depth-$n$ finitary truncation homomorphism $g \mapsto \widehat{\pi_n(g)}$. -/
def finitaryTrunc (n : ℕ) : SeqTreeAut X →* SeqTreeAut X := finitaryAut.comp (truncHom n)

theorem finitaryTrunc_def (n : ℕ) :
    finitaryTrunc (X := X) n = finitaryAut.comp (truncHom n) := rfl

@[grind =]
theorem finitaryTrunc_append (n : ℕ) (g : SeqTreeAut X) (v : LevelWord X n)
    (w : SeqTreeWord (SeqTreeShift X n)) :
    finitaryTrunc n g (SeqTreeWord.append v w) = SeqTreeWord.append (g • v) w := by
  rw [finitaryTrunc_def, MonoidHom.comp_apply, finitaryAut_append, bottomHom_truncHom,
    smul_levelWord_def]

@[simp, grind =]
theorem restrict_finitaryTrunc_self (n : ℕ) (g : SeqTreeAut X) (v : LevelWord X n) :
    (finitaryTrunc n g).restrict v = 1 :=
  restrict_finitaryAut_self (truncHom n g) v

end SeqTreeAut

/-- When every level alphabet $X_k$ is nonempty, `SeqTruncatedTreeAut X n` is canonically
isomorphic to the image `(SeqTreeAut.levelHom n).range` inside `Equiv.Perm (LevelWord X n)`. -/
noncomputable def SeqTruncatedTreeAut.rangeLevelHomMulEquiv {X : ℕ → Type*}
    [∀ k, Nonempty (X k)] (n : ℕ) :
    SeqTruncatedTreeAut X n ≃* (SeqTreeAut.levelHom (X := X) n).range :=
  (MulEquiv.ofBijective SeqTruncatedTreeAut.bottomHom.rangeRestrict
    ⟨fun _ _ h ↦ SeqTruncatedTreeAut.bottomHom_injective (congrArg Subtype.val h),
      SeqTruncatedTreeAut.bottomHom.rangeRestrict_surjective⟩).trans <|
    MulEquiv.subgroupCongr <| by
      ext σ; simp only [MonoidHom.mem_range]
      exact ⟨fun ⟨p, hp⟩ ↦ ⟨SeqTreeAut.finitaryAut p, by
          rw [← SeqTreeAut.bottomHom_truncHom, SeqTreeAut.truncHom_finitaryAut, hp]⟩,
        fun ⟨g, hg⟩ ↦ ⟨SeqTreeAut.truncHom n g, hg⟩⟩

/-! ### 2. Finitary Automorphisms and `finitarySubgroup` -/

namespace SeqTreeAut

variable {X : ℕ → Type*}

/-- A tree automorphism $g \in \mathrm{Aut}(\mathcal{T}_X)$ is finitary if there exists a depth $n$
at which all sections $g|_v$ ($v \in X^n$) are trivial. -/
def IsFinitary (g : SeqTreeAut X) : Prop :=
  ∃ n : ℕ, ∀ v : LevelWord X n, g.restrict v = 1

theorem isFinitary_def (g : SeqTreeAut X) :
    g.IsFinitary = ∃ n : ℕ, ∀ v : LevelWord X n, g.restrict v = 1 := rfl

@[grind =]
theorem isFinitary_iff {g : SeqTreeAut X} :
    g.IsFinitary ↔ ∃ n : ℕ, ∀ v : LevelWord X n, g.restrict v = 1 := Iff.rfl

private lemma restrict_eq_one_of_le {g : SeqTreeAut X} {m k : ℕ}
    (hm : ∀ u : LevelWord X m, g.restrict u = 1) (hmk : m ≤ k) (v : LevelWord X k) :
    g.restrict v = 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
  rw [← LevelWord.append_castAdd_natAdd v, restrict_append, hm, one_restrict, map_one]

/-- The identity automorphism is finitary (with depth $0$). -/
theorem isFinitary_one : (1 : SeqTreeAut X).IsFinitary := ⟨0, fun v ↦ one_restrict v⟩

/-- The product of two finitary automorphisms is finitary. -/
theorem IsFinitary.mul {g h : SeqTreeAut X} (hg : g.IsFinitary) (hh : h.IsFinitary) :
    (g * h).IsFinitary := by
  obtain ⟨m, hm⟩ := hg; obtain ⟨n, hn⟩ := hh
  refine ⟨max m n, fun v ↦ ?_⟩
  rw [restrict_mul, restrict_eq_one_of_le hm (le_max_left m n),
    restrict_eq_one_of_le hn (le_max_right m n), mul_one]

/-- The inverse of a finitary automorphism is finitary. -/
theorem IsFinitary.inv {g : SeqTreeAut X} (hg : g.IsFinitary) : g⁻¹.IsFinitary := by
  obtain ⟨n, hn⟩ := hg; exact ⟨n, fun v ↦ by rw [restrict_inv, hn, inv_one]⟩

/-- Conjugating a finitary automorphism by a finitary automorphism yields a finitary automorphism.
-/
theorem IsFinitary.conj {g h : SeqTreeAut X} (hg : g.IsFinitary) (hh : h.IsFinitary) :
    (h * g * h⁻¹).IsFinitary := (hh.mul hg).mul hh.inv

/-- Subgroup $\mathrm{Aut}_{\mathrm{fin}}(\mathcal{T}_X) \le \mathrm{Aut}(\mathcal{T}_X)$ of
finitary tree automorphisms. -/
def finitarySubgroup (X : ℕ → Type*) : Subgroup (SeqTreeAut X) where
  carrier := {g | g.IsFinitary}
  one_mem' := isFinitary_one
  mul_mem' hg hh := hg.mul hh
  inv_mem' hg := hg.inv

@[simp, grind =]
theorem mem_finitarySubgroup_iff {g : SeqTreeAut X} :
    g ∈ finitarySubgroup X ↔ g.IsFinitary := Iff.rfl

/-- Every automorphism in the image of `finitaryAut` is finitary. -/
theorem isFinitary_finitaryAut {n : ℕ} (p : SeqTruncatedTreeAut X n) :
    (finitaryAut p).IsFinitary := ⟨n, restrict_finitaryAut_self p⟩

/-- Every depth-$n$ finitary truncation `finitaryTrunc n g` is finitary. -/
theorem isFinitary_finitaryTrunc (n : ℕ) (g : SeqTreeAut X) : (finitaryTrunc n g).IsFinitary :=
  ⟨n, restrict_finitaryTrunc_self n g⟩

/-- Every rooted automorphism `rootedAut σ` is finitary (with trivial sections at level $1$). -/
theorem isFinitary_rootedAut (σ : Equiv.Perm (X 0)) : (rootedAut σ).IsFinitary :=
  ⟨1, fun v ↦ by
    obtain ⟨x, rfl⟩ := LevelWord.singletonEquiv.surjective v
    exact restrictLetter_rootedAut σ x⟩

/-- Conjugating a finitary automorphism by a rooted automorphism preserves finitarity. -/
theorem IsFinitary.conj_rootedAut {g : SeqTreeAut X} (hg : g.IsFinitary)
    (σ : Equiv.Perm (X 0)) : (rootedAut σ * g * (rootedAut σ)⁻¹).IsFinitary :=
  hg.conj (isFinitary_rootedAut σ)

/-! ### 3. Level Transitivity and Concrete Witnesses on `fun n ↦ Fin (n + 2)` -/

/-- A subgroup $G \le \mathrm{Aut}(\mathcal{T}_X)$ acts transitively on level $n$ if $G$ acts
pretransitively on `LevelWord X n`. -/
def ActsTransitivelyOnLevel (G : Subgroup (SeqTreeAut X)) (n : ℕ) : Prop :=
  MulAction.IsPretransitive G (LevelWord X n)

theorem actsTransitivelyOnLevel_def (G : Subgroup (SeqTreeAut X)) (n : ℕ) :
    ActsTransitivelyOnLevel G n = MulAction.IsPretransitive G (LevelWord X n) := rfl

@[simp, grind =]
theorem actsTransitivelyOnLevel_iff {G : Subgroup (SeqTreeAut X)} {n : ℕ} :
    ActsTransitivelyOnLevel G n ↔ MulAction.IsPretransitive G (LevelWord X n) := Iff.rfl

theorem actsTransitivelyOnLevel_iff_map_levelHom (G : Subgroup (SeqTreeAut X)) (n : ℕ) :
    ActsTransitivelyOnLevel G n ↔
      MulAction.IsPretransitive (G.map (levelHom n)) (LevelWord X n) := by
  refine ⟨fun h ↦ ⟨fun u v ↦ ?_⟩, fun h ↦ ⟨fun u v ↦ ?_⟩⟩
  · obtain ⟨⟨g, hg⟩, hgu⟩ := h.exists_smul_eq u v
    exact ⟨⟨levelHom n g, g, hg, rfl⟩, by change levelHom n g u = v; exact hgu⟩
  · obtain ⟨⟨_, g, hg, rfl⟩, hgu⟩ := h.exists_smul_eq u v
    exact ⟨⟨g, hg⟩, by change levelHom n g u = v at hgu; exact hgu⟩

theorem actsTransitivelyOnLevel_one_iff_map_firstLevelHom (G : Subgroup (SeqTreeAut X)) :
    ActsTransitivelyOnLevel G 1 ↔ MulAction.IsPretransitive (G.map firstLevelHom) (X 0) := by
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_⟩, fun h ↦ ⟨fun u v ↦ ?_⟩⟩
  · obtain ⟨⟨g, hg⟩, hgx⟩ := h.exists_smul_eq
      (LevelWord.singletonEquiv x) (LevelWord.singletonEquiv y)
    have hgx' : g • LevelWord.singletonEquiv x = LevelWord.singletonEquiv y := hgx
    exact ⟨⟨firstLevelHom g, g, hg, rfl⟩,
      LevelWord.singletonEquiv.injective ((smul_singletonEquiv g x).symm.trans hgx')⟩
  · obtain ⟨x, rfl⟩ := LevelWord.singletonEquiv.surjective u
    obtain ⟨y, rfl⟩ := LevelWord.singletonEquiv.surjective v
    obtain ⟨⟨_, g, hg, rfl⟩, hxy⟩ := h.exists_smul_eq x y
    have hxy' : g.firstLevelPerm x = y := hxy
    exact ⟨⟨g, hg⟩, (smul_singletonEquiv g x).trans (congrArg LevelWord.singletonEquiv hxy')⟩

theorem actsTransitivelyOnLevel_zero (G : Subgroup (SeqTreeAut X)) :
    ActsTransitivelyOnLevel G 0 := ⟨fun _ _ ↦ ⟨1, Subsingleton.elim _ _⟩⟩

theorem ActsTransitivelyOnLevel.mono {G H : Subgroup (SeqTreeAut X)} (hGH : G ≤ H) {n : ℕ}
    (hG : ActsTransitivelyOnLevel G n) : ActsTransitivelyOnLevel H n :=
  ⟨fun u v ↦ by obtain ⟨⟨g, hg⟩, hgu⟩ := hG.exists_smul_eq u v; exact ⟨⟨g, hGH hg⟩, hgu⟩⟩

private lemma cons_tail_eq {X : ℕ → Type*} {n : ℕ} (u : LevelWord X (n + 1)) :
    SeqTreeWord.cons (u ⟨0, Nat.succ_pos n⟩)
      ⟨n, fun i ↦ Equiv.cast (congrArg X (Nat.add_comm i.val 1)) (u i.succ)⟩ = ⟨n + 1, u⟩ := by
  let u' : LevelWord (SeqTreeShift X 1) n :=
    fun i ↦ Equiv.cast (congrArg X (Nat.add_comm i.val 1)) (u i.succ)
  have hlen : (SeqTreeWord.cons (u ⟨0, Nat.succ_pos n⟩) ⟨n, u'⟩).1 = n + 1 :=
    (SeqTreeWord.fst_cons _ _).trans (Nat.add_comm 1 n)
  refine SeqTreeWord.ext hlen fun k hk ↦ ?_
  rcases k with _ | k
  · exact SeqTreeWord.append_snd_lt _ _ hk Nat.one_pos
  · have hk' : 1 + k < (SeqTreeWord.cons (u ⟨0, Nat.succ_pos n⟩) ⟨n, u'⟩).1 :=
      (Nat.add_comm 1 k).trans_lt hk
    have h1 := (LevelWord.cast_apply (SeqTreeWord.cons (u ⟨0, Nat.succ_pos n⟩) ⟨n, u'⟩).2
      (Nat.add_comm k 1) hk hk').symm
    have h2 : (SeqTreeWord.cons (u ⟨0, Nat.succ_pos n⟩) ⟨n, u'⟩).2 ⟨1 + k, hk'⟩ =
        u' ⟨k, Nat.lt_of_add_lt_add_left (hk'.trans_eq (SeqTreeWord.fst_cons _ _))⟩ :=
      SeqTreeWord.append_snd_add (LevelWord.singletonEquiv (u ⟨0, Nat.succ_pos n⟩)) ⟨n, u'⟩ k hk'
    exact h1.trans ((congrArg _ h2).trans
      ((Equiv.cast (congrArg X (Nat.add_comm k 1))).symm_apply_apply _))

/-- The full automorphism group `⊤ : Subgroup (SeqTreeAut X)` acts transitively on every level. -/
theorem actsTransitivelyOnLevel_top {X : ℕ → Type*} (n : ℕ) :
    ActsTransitivelyOnLevel (⊤ : Subgroup (SeqTreeAut X)) n := by
  induction n generalizing X with
  | zero => exact actsTransitivelyOnLevel_zero ⊤
  | succ n ih =>
    classical
    refine ⟨fun u v ↦ ?_⟩
    let u₀ : X 0 := u ⟨0, Nat.succ_pos n⟩
    let v₀ : X 0 := v ⟨0, Nat.succ_pos n⟩
    let u' : LevelWord (SeqTreeShift X 1) n :=
      fun i ↦ Equiv.cast (congrArg X (Nat.add_comm i.val 1)) (u i.succ)
    let v' : LevelWord (SeqTreeShift X 1) n :=
      fun i ↦ Equiv.cast (congrArg X (Nat.add_comm i.val 1)) (v i.succ)
    obtain ⟨⟨h, _⟩, hh⟩ := (ih (X := SeqTreeShift X 1)).exists_smul_eq u' v'
    have hh' : h • u' = v' := hh
    let g : SeqTreeAut X := wreathMk (Equiv.swap u₀ v₀) (fun _ ↦ h)
    have hgv : g ⟨n + 1, u⟩ = ⟨n + 1, v⟩ := by
      rw [← cons_tail_eq u]
      have hw := wreathMk_cons (Equiv.swap u₀ v₀) (fun _ ↦ h) u₀ ⟨n, u'⟩
      rw [hw, Equiv.swap_apply_left, ← mk_smul_levelWord, hh', cons_tail_eq v]
    have hmk : (⟨n + 1, g • u⟩ : SeqTreeWord X) = ⟨n + 1, v⟩ := (mk_smul_levelWord g u).trans hgv
    exact ⟨⟨g, Subgroup.mem_top g⟩, eq_of_heq (Sigma.mk.inj_iff.mp hmk).2⟩

/-- A subgroup $G \le \mathrm{Aut}(\mathcal{T}_X)$ is level-transitive (spherically transitive) if
it acts transitively on `LevelWord X n` for every $n \in \mathbb{N}$. -/
def IsLevelTransitive (G : Subgroup (SeqTreeAut X)) : Prop :=
  ∀ n : ℕ, ActsTransitivelyOnLevel G n

theorem isLevelTransitive_def (G : Subgroup (SeqTreeAut X)) :
    IsLevelTransitive G = ∀ n : ℕ, ActsTransitivelyOnLevel G n := rfl

@[grind =]
theorem isLevelTransitive_iff {G : Subgroup (SeqTreeAut X)} :
    IsLevelTransitive G ↔ ∀ n : ℕ, ActsTransitivelyOnLevel G n := Iff.rfl

theorem IsLevelTransitive.mono {G H : Subgroup (SeqTreeAut X)} (hGH : G ≤ H)
    (hG : IsLevelTransitive G) : IsLevelTransitive H := fun n ↦ (hG n).mono hGH

/-- The full automorphism group `⊤ : Subgroup (SeqTreeAut X)` is spherically transitive. -/
theorem isLevelTransitive_top : IsLevelTransitive (⊤ : Subgroup (SeqTreeAut X)) :=
  actsTransitivelyOnLevel_top

/-- When $X_0$ is nontrivial, the trivial subgroup `⊥` is not spherically transitive. -/
theorem not_isLevelTransitive_bot [Nontrivial (X 0)] :
    ¬ IsLevelTransitive (⊥ : Subgroup (SeqTreeAut X)) := fun h ↦ by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (X 0)
  obtain ⟨⟨g, hg⟩, hgx⟩ := (h 1).exists_smul_eq
    (LevelWord.singletonEquiv x) (LevelWord.singletonEquiv y)
  rw [Subgroup.mem_bot] at hg; subst hg
  exact hxy (LevelWord.singletonEquiv.injective (by simpa using hgx))

/-- Nontrivial rooted (hence finitary) involution swapping $0$ and $1$ at level $0$ on
`fun n ↦ Fin (n + 2)`. -/
def growingFinRootedSwap : SeqTreeAut (fun n ↦ Fin (n + 2)) := rootedAut (Equiv.swap 0 1)

/-- `SeqTreeAut.growingFinRootedSwap` is non-identity. -/
theorem growingFinRootedSwap_ne_one : growingFinRootedSwap ≠ 1 := fun h ↦ by
  have h0 := congrArg (fun g : SeqTreeAut (fun n ↦ Fin (n + 2)) ↦ g.firstLevelPerm 0) h
  simp [growingFinRootedSwap] at h0

/-- `SeqTreeAut.growingFinRootedSwap` is a finitary automorphism of `fun n ↦ Fin (n + 2)`. -/
theorem isFinitary_growingFinRootedSwap : growingFinRootedSwap.IsFinitary :=
  isFinitary_rootedAut (Equiv.swap 0 1)

/-- Coordinatewise involution on `SeqTreeWord (fun n ↦ Fin (n + 2))` swapping $0$ and $1$ at every
level $n \in \mathbb{N}$ simultaneously. -/
def growingFinDiagonalSwap : SeqTreeAut (fun n ↦ Fin (n + 2)) :=
  ⟨{ toFun := fun u ↦ ⟨u.1, fun i ↦ Equiv.swap 0 1 (u.2 i)⟩
     invFun := fun u ↦ ⟨u.1, fun i ↦ Equiv.swap 0 1 (u.2 i)⟩
     left_inv := fun _ ↦ SeqTreeWord.ext rfl fun _ _ ↦ Equiv.swap_apply_self 0 1 _
     right_inv := fun _ ↦ SeqTreeWord.ext rfl fun _ _ ↦ Equiv.swap_apply_self 0 1 _ },
    fun _ ↦ rfl,
    fun {_ _} ⟨hle, h⟩ ↦ ⟨hle, fun i ↦ congrArg (Equiv.swap 0 1) (h i)⟩⟩

/-- `SeqTreeAut.growingFinDiagonalSwap` is non-identity. -/
theorem growingFinDiagonalSwap_ne_one : growingFinDiagonalSwap ≠ 1 := fun h ↦ by
  have hw := congrArg (fun g : SeqTreeAut (fun n ↦ Fin (n + 2)) ↦
      g ⟨1, LevelWord.singletonEquiv 0⟩) h
  have h0 := congrFun (eq_of_heq (Sigma.mk.inj_iff.mp hw).2) ⟨0, Nat.one_pos⟩
  change Equiv.swap (0 : Fin 2) 1 0 = 0 at h0
  simp at h0

/-- `SeqTreeAut.growingFinDiagonalSwap` is not finitary: at every depth $n$, its section at the
all-zero word swaps $0$ and $1$ at level $n$. -/
theorem not_isFinitary_growingFinDiagonalSwap : ¬ growingFinDiagonalSwap.IsFinitary := by
  rintro ⟨n, hn⟩
  let v : LevelWord (fun m ↦ Fin (m + 2)) n := fun _ ↦ 0
  let w : SeqTreeWord (SeqTreeShift (fun m ↦ Fin (m + 2)) n) :=
    ⟨1, LevelWord.singletonEquiv 0⟩
  have hvw := apply_append growingFinDiagonalSwap v w
  rw [hn v, one_apply] at hvw
  have hn₀ : n + 0 < (SeqTreeWord.append v w).1 := by
    rw [SeqTreeWord.fst_append]; exact Nat.add_lt_add_left Nat.one_pos n
  have hn₁ : n + 0 < (growingFinDiagonalSwap (SeqTreeWord.append v w)).1 := by
    rwa [length_apply]
  have hn₂ : n + 0 < (SeqTreeWord.append (growingFinDiagonalSwap • v) w).1 := by
    rw [SeqTreeWord.fst_append]; exact Nat.add_lt_add_left Nat.one_pos n
  have hidx : (growingFinDiagonalSwap (SeqTreeWord.append v w)).2 ⟨n + 0, hn₁⟩ =
      (SeqTreeWord.append (growingFinDiagonalSwap • v) w).2 ⟨n + 0, hn₂⟩ :=
    congrFun (eq_of_heq (Sigma.mk.inj_iff.mp hvw).2) ⟨n + 0, hn₁⟩
  have hlhs : (growingFinDiagonalSwap (SeqTreeWord.append v w)).2 ⟨n + 0, hn₁⟩ = 1 :=
    (congrArg (Equiv.swap 0 1) (SeqTreeWord.append_snd_add v w 0 hn₀)).trans
      (Equiv.swap_apply_left 0 1)
  have hrhs : (SeqTreeWord.append (growingFinDiagonalSwap • v) w).2 ⟨n + 0, hn₂⟩ = 0 :=
    SeqTreeWord.append_snd_add (growingFinDiagonalSwap • v) w 0 hn₂
  have h10 : (1 : Fin (n + 0 + 2)) = 0 := hlhs.symm.trans (hidx.trans hrhs)
  have hval : (1 : ℕ) = 0 := by
    simpa [Nat.mod_eq_of_lt (by omega : 1 < n + 0 + 2)] using congrArg Fin.val h10
  omega

end SeqTreeAut
