module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Positivity

/-!
# Ternary Neighborly Codes, Axis-Aligned Cuboids, and Helly Normalization

Foundational theory of $k$-neighborly ternary codes, axis-aligned closed cuboids in $\mathbb{R}^d$,
Alon's product lower bound, and Helly normalization equivalence
$n_{\mathrm{box}}(k, d) = n_{\mathrm{code}}(k, d)$, proved under standard Lean axioms:

1. **Ternary alphabet and codes**: `PaperLib.NeighborlyBox.TernarySymbol`,
   `PaperLib.NeighborlyBox.TernaryWord`, `PaperLib.NeighborlyBox.ternaryDist`,
   `PaperLib.NeighborlyBox.concatBlocks`, coordinate permutation and flip invariance
   (`Equiv.Perm (Fin d)`, `PaperLib.NeighborlyBox.flipCoords`), binary matching
   (`PaperLib.NeighborlyBox.MatchesBinary`), `PaperLib.NeighborlyBox.IsKNeighborlyCode`, and
   `PaperLib.NeighborlyBox.neighborlyCodeNumber`, with `#U ≤ 2 ^ d` and boundary evaluations.
2. **Alon's product lower bound**: `(d / k + 1) ^ k ≤ neighborlyCodeNumber k d` and
   `((d : ℝ) / k) ^ k ≤ (neighborlyCodeNumber k d : ℝ)` for `1 ≤ k`.
3. **Axis-aligned cuboids and Helly normalization**: `PaperLib.NeighborlyBox.ClosedCuboid`,
   `PaperLib.NeighborlyBox.ClosedCuboid.toSet`, `PaperLib.NeighborlyBox.ClosedCuboid.interDim`
   (guarded by nonemptiness), `PaperLib.NeighborlyBox.IsKNeighborlyBox`,
   `PaperLib.NeighborlyBox.IsKNeighborlyBoxSet` (including finiteness of any `k`-neighborly cuboid
   set), `PaperLib.NeighborlyBox.neighborlyBoxNumber`, `PaperLib.NeighborlyBox.normalizedBox`, and
   `PaperLib.NeighborlyBox.neighborlyBoxNumber_eq_neighborlyCodeNumber`.

Open conjectures, Pascal-type recurrence consequences, and concrete dimension-$1$/$2$/$3$
benchmark witnesses are in `PaperLib.Combinatorics.Polytope.NeighborlyBox.Conjectures`.

## Main definitions

- `PaperLib.NeighborlyBox.TernarySymbol`, `PaperLib.NeighborlyBox.TernaryWord`,
  `PaperLib.NeighborlyBox.ternaryDist`, `PaperLib.NeighborlyBox.concatLen`,
  `PaperLib.NeighborlyBox.concatPrefix`, `PaperLib.NeighborlyBox.concatBlocks`,
  `PaperLib.NeighborlyBox.TernarySymbol.flip`, `PaperLib.NeighborlyBox.flipCoords`,
  `PaperLib.NeighborlyBox.TernarySymbol.ofBool`, `PaperLib.NeighborlyBox.MatchesBinary`,
  `PaperLib.NeighborlyBox.padJoker`, `PaperLib.NeighborlyBox.IsKNeighborlyCode`,
  `PaperLib.NeighborlyBox.neighborlyCodeNumber`.
- `PaperLib.NeighborlyBox.ClosedCuboid`, `PaperLib.NeighborlyBox.ClosedCuboid.toSet`,
  `PaperLib.NeighborlyBox.ClosedCuboid.interDim`, `PaperLib.NeighborlyBox.IsKNeighborlyBox`,
  `PaperLib.NeighborlyBox.neighborlyBoxNumber`, `PaperLib.NeighborlyBox.normalizedBox`,
  `PaperLib.NeighborlyBox.normalizedBoxEmb`, `PaperLib.NeighborlyBox.IsKNeighborlyBoxSet`.

## Main results

- `PaperLib.NeighborlyBox.ternaryDist_concatBlocks`,
  `PaperLib.NeighborlyBox.ternaryDist_comp_equiv`, `PaperLib.NeighborlyBox.ternaryDist_comp_perm`,
  `PaperLib.NeighborlyBox.ternaryDist_flipCoords`,
  `PaperLib.NeighborlyBox.ternaryDist_eq_zero_iff_exists_matchesBinary`: algebraic and symmetry
  properties of passing distance.
- `PaperLib.NeighborlyBox.IsKNeighborlyCode.card_le_two_pow`,
  `PaperLib.NeighborlyBox.neighborlyCodeNumber_eq_two_pow_of_le`,
  `PaperLib.NeighborlyBox.neighborlyCodeNumber_self`,
  `PaperLib.NeighborlyBox.pow_le_neighborlyCodeNumber`,
  `PaperLib.NeighborlyBox.div_pow_le_neighborlyCodeNumber`: hypercube upper bound, saturation, and
  Alon's product lower bound.
- `PaperLib.NeighborlyBox.ClosedCuboid.interDim_eq_card_lt_of_nonempty`,
  `PaperLib.NeighborlyBox.IsKNeighborlyBox.exists_isKNeighborlyCode_card_eq`,
  `PaperLib.NeighborlyBox.normalizedBox_interDim`,
  `PaperLib.NeighborlyBox.neighborlyBoxNumber_eq_neighborlyCodeNumber`: cuboid intersection
  dimension and Helly normalization equivalence $n_{\mathrm{box}}(k, d) = n_{\mathrm{code}}(k, d)$.
- `PaperLib.NeighborlyBox.pow_le_neighborlyBoxNumber`,
  `PaperLib.NeighborlyBox.div_pow_le_neighborlyBoxNumber`,
  `PaperLib.NeighborlyBox.IsKNeighborlyBoxSet.finite`,
  `PaperLib.NeighborlyBox.IsKNeighborlyBoxSet.ncard_le_neighborlyBoxNumber`: box lower bounds and
  finiteness of arbitrary $k$-neighborly cuboid families.

## References

- Noga Alon, *Neighborly families of boxes and bipartite coverings*, in *The Mathematics of Paul
  Erdős II* (R. L. Graham and J. Nešetřil, eds.), Algorithms and Combinatorics, vol. 14, Springer,
  Berlin, 1997, pp. 27–31.
- Joseph Zaks, *How does a complete graph split into bipartite graphs and how are neighborly cubes
  arranged?*, Amer. Math. Monthly **92** (1985), no. 8, 568–571.
- Jiří Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics, vol. 212,
  Springer, New York, 2002, `doi:10.1007/978-1-4613-0039-7`.
- Branko Grünbaum, *Convex Polytopes*, 2nd ed., Graduate Texts in Mathematics, vol. 221, Springer,
  New York, 2003, `doi:10.1007/978-1-4613-0019-9`.
* Jarosław Grytczuk, Andrzej P. Kisielewicz, Krzysztof Przesławski, *Neighborly boxes and
  bipartite coverings; constructions and conjectures*, arXiv:2402.02199 (2024) (source licensed
  under CC BY 4.0).
-/

public section

open scoped Finset

namespace PaperLib.NeighborlyBox

/-! ### 1. Ternary Alphabet, Passing Distance, and $k$-Neighborly Codes -/

section TernaryCodes

/-- The ternary alphabet `{0, 1, *}` used to encode normalized axis-aligned boxes. -/
inductive TernarySymbol : Type
  | zero
  | one
  | joker
  deriving DecidableEq, Repr, Inhabited

/-- Canonical `Fintype` instance on `TernarySymbol`. -/
instance : Fintype TernarySymbol where
  elems := {.zero, .one, .joker}
  complete x := by cases x <;> simp

/-- The ternary alphabet has cardinality `3`. -/
@[simp]
theorem card_ternarySymbol : Fintype.card TernarySymbol = 3 := rfl

/-- A ternary word of length `d`, modeled as `Fin d → TernarySymbol`. -/
abbrev TernaryWord (d : ℕ) := Fin d → TernarySymbol

/-- There are `3 ^ d` ternary words of length `d`. -/
theorem card_ternaryWord (d : ℕ) : Fintype.card (TernaryWord d) = 3 ^ d := by simp

/-- The passing distance between two ternary words `u, v : TernaryWord d`: the number of
coordinates `i : Fin d` where `u i` and `v i` are distinct non-joker symbols. -/
def ternaryDist {d : ℕ} (u v : TernaryWord d) : ℕ :=
  #{i : Fin d | u i ≠ v i ∧ u i ≠ .joker ∧ v i ≠ .joker}

/-- Definitional unfolding of `ternaryDist`. -/
theorem ternaryDist_def {d : ℕ} (u v : TernaryWord d) :
    ternaryDist u v = #{i : Fin d | u i ≠ v i ∧ u i ≠ .joker ∧ v i ≠ .joker} := by rfl

/-- Expression of `ternaryDist` as the cardinality of an explicit `Finset.univ.filter`. -/
theorem ternaryDist_eq_card_filter {d : ℕ} (u v : TernaryWord d) :
    ternaryDist u v =
      #(Finset.univ.filter fun i : Fin d ↦ u i ≠ v i ∧ u i ≠ .joker ∧ v i ≠ .joker) := by rfl

/-- Expression of `ternaryDist` via opposing binary pairs `{.zero, .one}`. -/
theorem ternaryDist_eq_card_opposite {d : ℕ} (u v : TernaryWord d) :
    ternaryDist u v =
      #(Finset.univ.filter fun i : Fin d ↦
        (u i = .zero ∧ v i = .one) ∨ (u i = .one ∧ v i = .zero)) := by
  rw [ternaryDist_eq_card_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases u i <;> cases v i <;> simp

/-- Passing distance from a word to itself is `0`. -/
@[simp]
theorem ternaryDist_self {d : ℕ} (u : TernaryWord d) : ternaryDist u u = 0 := by
  simp [ternaryDist_def]

/-- Passing distance is symmetric. -/
theorem ternaryDist_comm {d : ℕ} (u v : TernaryWord d) : ternaryDist u v = ternaryDist v u := by
  rw [ternaryDist_eq_card_filter, ternaryDist_eq_card_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

/-- Passing distance in length `d` is at most `d`. -/
theorem ternaryDist_le {d : ℕ} (u v : TernaryWord d) : ternaryDist u v ≤ d := by
  rw [ternaryDist_eq_card_filter]
  exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin d)

/-- Reindexing ternary words along an equality of lengths preserves passing distance. -/
theorem ternaryDist_cast {d₁ d₂ : ℕ} (h : d₁ = d₂) (u v : TernaryWord d₁) :
    ternaryDist (u ∘ Fin.cast h.symm) (v ∘ Fin.cast h.symm) = ternaryDist u v := by
  subst h; rfl

/-- Passing distance is additive under `Fin.append`. -/
theorem ternaryDist_append {d₁ d₂ : ℕ} (u₁ v₁ : TernaryWord d₁) (u₂ v₂ : TernaryWord d₂) :
    ternaryDist (Fin.append u₁ u₂) (Fin.append v₁ v₂) =
      ternaryDist u₁ v₁ + ternaryDist u₂ v₂ := by
  classical
  rw [ternaryDist_eq_card_filter, ternaryDist_eq_card_filter, ternaryDist_eq_card_filter]
  let S := Finset.univ.filter fun i : Fin (d₁ + d₂) ↦
    Fin.append u₁ u₂ i ≠ Fin.append v₁ v₂ i ∧
    Fin.append u₁ u₂ i ≠ .joker ∧ Fin.append v₁ v₂ i ≠ .joker
  let S₁ := Finset.univ.filter fun i : Fin d₁ ↦ u₁ i ≠ v₁ i ∧ u₁ i ≠ .joker ∧ v₁ i ≠ .joker
  let S₂ := Finset.univ.filter fun i : Fin d₂ ↦ u₂ i ≠ v₂ i ∧ u₂ i ≠ .joker ∧ v₂ i ≠ .joker
  change #S = #S₁ + #S₂
  have hpart : S = S₁.image (Fin.castAdd d₂) ∪ S₂.image (Fin.natAdd d₁) := by
    ext i
    simp only [S, S₁, S₂, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · intro hi
      by_cases hlt : i.val < d₁
      · left
        have heq : i = Fin.castAdd d₂ ⟨i.val, hlt⟩ := Fin.ext rfl
        have hi' := heq ▸ hi
        rw [Fin.append_left, Fin.append_left] at hi'
        exact ⟨⟨i.val, hlt⟩, hi', heq.symm⟩
      · right
        have heq : i = Fin.natAdd d₁ ⟨i.val - d₁, by omega⟩ := Fin.ext (by simp; omega)
        have hi' := heq ▸ hi
        rw [Fin.append_right, Fin.append_right] at hi'
        exact ⟨⟨i.val - d₁, by omega⟩, hi', heq.symm⟩
    · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
      · simpa [Fin.append_left] using hj
      · simpa [Fin.append_right] using hj
  have hdisj : Disjoint (S₁.image (Fin.castAdd d₂)) (S₂.image (Fin.natAdd d₁)) := by
    rw [Finset.disjoint_left]
    rintro i hi₁ hi₂
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi₁
    obtain ⟨b, _, hab⟩ := Finset.mem_image.mp hi₂
    have hval := congrArg Fin.val hab
    simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
    omega
  rw [hpart, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (Fin.castAdd_injective d₁ d₂),
    Finset.card_image_of_injective _ (Fin.natAdd_injective d₂ d₁)]

/-- Passing distance increments by `1` under `Fin.snoc` iff the appended symbols pass. -/
theorem ternaryDist_snoc {d : ℕ} (u v : TernaryWord d) (a b : TernarySymbol) :
    ternaryDist (Fin.snoc u a) (Fin.snoc v b) =
      ternaryDist u v + if a ≠ b ∧ a ≠ .joker ∧ b ≠ .joker then 1 else 0 := by
  classical
  have hsnoc : ∀ (w : TernaryWord d) (c : TernarySymbol),
      Fin.snoc w c = Fin.append w (fun _ : Fin 1 ↦ c) := fun w c ↦ by
    ext i
    by_cases hi : i.val < d
    · have heq : i = (⟨i.val, hi⟩ : Fin d).castSucc := Fin.ext rfl
      rw [heq, Fin.snoc_castSucc]
      simpa using (Fin.append_left w (fun _ : Fin 1 ↦ c) ⟨i.val, hi⟩).symm
    · have heq : i = Fin.last d := Fin.ext (by simp; omega)
      rw [heq, Fin.snoc_last]
      have heq' : Fin.last d = Fin.natAdd d 0 := Fin.ext (by simp)
      rw [heq', Fin.append_right]
  rw [hsnoc u a, hsnoc v b, ternaryDist_append]
  congr 1
  rw [ternaryDist_eq_card_filter]
  split_ifs with h
  · have hEq : (Finset.univ.filter fun _ : Fin 1 ↦ a ≠ b ∧ a ≠ .joker ∧ b ≠ .joker) =
        Finset.univ := by ext i; simp [h]
    rw [hEq, Finset.card_univ, Fintype.card_fin]
  · have hEq : (Finset.univ.filter fun _ : Fin 1 ↦ a ≠ b ∧ a ≠ .joker ∧ b ≠ .joker) = ∅ := by
      ext i; simp [h]
    rw [hEq, Finset.card_empty]

/-- Cumulative block lengths `∑_{i < m} d i` for iterated block concatenation. -/
def concatLen (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => concatLen d m + d m

/-- Definitional characterization of `concatLen` as a finite range sum. -/
theorem concatLen_eq_sum_range (d : ℕ → ℕ) (m : ℕ) :
    concatLen d m = ∑ i ∈ Finset.range m, d i := by
  induction m with
  | zero => rfl
  | succ m ih => simp [concatLen, Finset.sum_range_succ, ih]

/-- Concatenation of the first `m` block words `u 0, ..., u (m - 1)`. -/
def concatPrefix {d : ℕ → ℕ} (u : ∀ i, TernaryWord (d i)) :
    (m : ℕ) → TernaryWord (concatLen d m)
  | 0 => fun i ↦ Fin.elim0 i
  | m + 1 => Fin.append (concatPrefix u m) (u m)

/-- Additivity of `ternaryDist` under `concatPrefix`. -/
theorem ternaryDist_concatPrefix {d : ℕ → ℕ} (u v : ∀ i, TernaryWord (d i)) (m : ℕ) :
    ternaryDist (concatPrefix u m) (concatPrefix v m) =
      ∑ i ∈ Finset.range m, ternaryDist (u i) (v i) := by
  induction m with
  | zero =>
    rw [Finset.sum_range_zero]
    exact Nat.eq_zero_of_le_zero (ternaryDist_le _ _)
  | succ m ih =>
    change ternaryDist (Fin.append (concatPrefix u m) (u m))
      (Fin.append (concatPrefix v m) (v m)) = _
    rw [ternaryDist_append, ih, Finset.sum_range_succ]

/-- Concatenation of an indexed family of `m` ternary words `u i : TernaryWord (d i)` into
`TernaryWord (∑ i, d i)`. -/
def concatBlocks {m : ℕ} {d : Fin m → ℕ} (u : ∀ i : Fin m, TernaryWord (d i)) :
    TernaryWord (∑ i : Fin m, d i) :=
  let d' : ℕ → ℕ := fun i ↦ if hi : i < m then d ⟨i, hi⟩ else 0
  let u' : ∀ i, TernaryWord (d' i) := fun i ↦
    if hi : i < m then u ⟨i, hi⟩ ∘ Fin.cast (by simp [d', hi]) else fun _ ↦ .joker
  have hlen : ∑ i : Fin m, d i = concatLen d' m := by
    rw [concatLen_eq_sum_range, ← Fin.sum_univ_eq_sum_range (f := d')]
    exact Finset.sum_congr rfl fun i _ ↦ (by simp [d'])
  concatPrefix u' m ∘ Fin.cast hlen

/-- `m`-block concatenation additivity: passing distance of `concatBlocks u` and `concatBlocks v`
equals `∑ i : Fin m, ternaryDist (u i) (v i)`. -/
theorem ternaryDist_concatBlocks {m : ℕ} {d : Fin m → ℕ}
    (u v : ∀ i : Fin m, TernaryWord (d i)) :
    ternaryDist (concatBlocks u) (concatBlocks v) = ∑ i : Fin m, ternaryDist (u i) (v i) := by
  let d' : ℕ → ℕ := fun i ↦ if hi : i < m then d ⟨i, hi⟩ else 0
  let u' : ∀ i, TernaryWord (d' i) := fun i ↦
    if hi : i < m then u ⟨i, hi⟩ ∘ Fin.cast (by simp [d', hi]) else fun _ ↦ .joker
  let v' : ∀ i, TernaryWord (d' i) := fun i ↦
    if hi : i < m then v ⟨i, hi⟩ ∘ Fin.cast (by simp [d', hi]) else fun _ ↦ .joker
  have hlen : ∑ i : Fin m, d i = concatLen d' m := by
    rw [concatLen_eq_sum_range, ← Fin.sum_univ_eq_sum_range (f := d')]
    exact Finset.sum_congr rfl fun i _ ↦ (by simp [d'])
  dsimp only [concatBlocks]
  rw [ternaryDist_cast hlen.symm, ternaryDist_concatPrefix,
    ← Fin.sum_univ_eq_sum_range (f := fun i ↦ ternaryDist (u' i) (v' i))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcast : d' i = d i := by simp [d']
  have hu' : u' i = u i ∘ Fin.cast hcast := by
    dsimp only [u']
    rw [dite_eq_left_of_eq_true (eq_true i.isLt)]
  have hv' : v' i = v i ∘ Fin.cast hcast := by
    dsimp only [v']
    rw [dite_eq_left_of_eq_true (eq_true i.isLt)]
  rw [hu', hv']
  exact ternaryDist_cast hcast.symm _ _

/-- Coordinate equivalence invariance of `ternaryDist`. -/
theorem ternaryDist_comp_equiv {d₁ d₂ : ℕ} (e : Fin d₂ ≃ Fin d₁) (u v : TernaryWord d₁) :
    ternaryDist (u ∘ e) (v ∘ e) = ternaryDist u v := by
  rw [ternaryDist_eq_card_filter, ternaryDist_eq_card_filter]
  refine Finset.card_bij (fun i _ ↦ e i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
    fun j hj ↦ ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
    exact hi
  · refine ⟨e.symm j, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      Equiv.apply_symm_apply] at hj ⊢
    exact hj

/-- Coordinate permutation invariance of `ternaryDist`. -/
theorem ternaryDist_comp_perm {d : ℕ} (σ : Equiv.Perm (Fin d)) (u v : TernaryWord d) :
    ternaryDist (u ∘ σ) (v ∘ σ) = ternaryDist u v :=
  ternaryDist_comp_equiv σ u v

/-- Swaps binary symbols `.zero ↔ .one` while fixing `.joker`. -/
def TernarySymbol.flip : TernarySymbol → TernarySymbol
  | .zero => .one
  | .one => .zero
  | .joker => .joker

@[simp] theorem TernarySymbol.flip_zero : TernarySymbol.zero.flip = .one := by rfl

@[simp] theorem TernarySymbol.flip_one : TernarySymbol.one.flip = .zero := by rfl

@[simp] theorem TernarySymbol.flip_joker : TernarySymbol.joker.flip = .joker := by rfl

@[simp] theorem TernarySymbol.flip_flip (s : TernarySymbol) : s.flip.flip = s := by
  cases s <;> rfl

/-- Flips `0 ↔ 1` on coordinates in `S : Finset (Fin d)` while leaving all other coordinates
unchanged. -/
def flipCoords {d : ℕ} (S : Finset (Fin d)) (u : TernaryWord d) : TernaryWord d :=
  fun i ↦ if i ∈ S then (u i).flip else u i

/-- Definitional unfolding of `flipCoords`. -/
theorem flipCoords_def {d : ℕ} (S : Finset (Fin d)) (u : TernaryWord d) :
    flipCoords S u = fun i ↦ if i ∈ S then (u i).flip else u i := by rfl

@[simp]
theorem flipCoords_apply {d : ℕ} (S : Finset (Fin d)) (u : TernaryWord d) (i : Fin d) :
    flipCoords S u i = if i ∈ S then (u i).flip else u i := by rfl

/-- Coordinate flipping on any subset `S` is an involution. -/
@[simp]
theorem flipCoords_involutive {d : ℕ} (S : Finset (Fin d)) :
    Function.Involutive (flipCoords S) := by
  intro u
  ext i
  by_cases hi : i ∈ S <;> simp [hi]

/-- Coordinate flipping on any subset `S` is injective. -/
theorem flipCoords_injective {d : ℕ} (S : Finset (Fin d)) :
    Function.Injective (flipCoords S) :=
  (flipCoords_involutive S).injective

/-- Swapping `0 ↔ 1` on any subset of coordinates preserves `ternaryDist`. -/
theorem ternaryDist_flipCoords {d : ℕ} (S : Finset (Fin d)) (u v : TernaryWord d) :
    ternaryDist (flipCoords S u) (flipCoords S v) = ternaryDist u v := by
  rw [ternaryDist_eq_card_filter, ternaryDist_eq_card_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [flipCoords_apply]
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]
    cases u i <;> cases v i <;> simp
  · simp only [hi, ↓reduceIte]

/-- Converts a Boolean bit to a binary `TernarySymbol` (`false ↦ .zero`, `true ↦ .one`). -/
def TernarySymbol.ofBool (b : Bool) : TernarySymbol :=
  if b then .one else .zero

@[simp] theorem TernarySymbol.ofBool_false : TernarySymbol.ofBool false = .zero := by rfl

@[simp] theorem TernarySymbol.ofBool_true : TernarySymbol.ofBool true = .one := by rfl

/-- Predicate asserting that binary word `w : Fin d → Bool` matches ternary word
`u : TernaryWord d` at every non-joker coordinate. -/
def MatchesBinary {d : ℕ} (w : Fin d → Bool) (u : TernaryWord d) : Prop :=
  ∀ i : Fin d, u i ≠ .joker → TernarySymbol.ofBool (w i) = u i

/-- Definitional unfolding of `MatchesBinary`. -/
theorem matchesBinary_def {d : ℕ} (w : Fin d → Bool) (u : TernaryWord d) :
    MatchesBinary w u = (∀ i : Fin d, u i ≠ .joker → TernarySymbol.ofBool (w i) = u i) := by rfl

/-- Logical characterization of `MatchesBinary`. -/
@[grind =]
theorem matchesBinary_iff {d : ℕ} {w : Fin d → Bool} {u : TernaryWord d} :
    MatchesBinary w u ↔ ∀ i : Fin d, u i ≠ .joker → TernarySymbol.ofBool (w i) = u i := Iff.rfl

/-- Two words in `TernaryWord d` have passing distance `0` iff some binary word matches both. -/
theorem ternaryDist_eq_zero_iff_exists_matchesBinary {d : ℕ} (u v : TernaryWord d) :
    ternaryDist u v = 0 ↔ ∃ w : Fin d → Bool, MatchesBinary w u ∧ MatchesBinary w v := by
  classical
  constructor
  · intro h0
    rw [ternaryDist_eq_card_filter, Finset.card_eq_zero] at h0
    let w : Fin d → Bool := fun i ↦
      if u i = .one then true else if u i = .zero then false else decide (v i = .one)
    refine ⟨w, fun i hui ↦ ?_, fun i hvi ↦ ?_⟩
    · cases hu : u i <;> simp [w, hu] at hui ⊢
    · have hi :
          i ∉ Finset.univ.filter fun j : Fin d ↦ u j ≠ v j ∧ u j ≠ .joker ∧ v j ≠ .joker := by
        rw [h0]
        exact Finset.notMem_empty i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hi
      cases hu : u i <;> cases hv : v i <;> simp [w, hu, hv] at hi hvi ⊢
  · rintro ⟨w, hwu, hwv⟩
    rw [ternaryDist_eq_card_filter, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hi.1 ((hwu i hi.2.1).symm.trans (hwv i hi.2.2))

/-- Pads a ternary word of length `d₁` to length `d₂` by appending jokers at indices `≥ d₁`. -/
def padJoker {d₁ d₂ : ℕ} (u : TernaryWord d₁) : TernaryWord d₂ :=
  fun i ↦ if hi : i.val < d₁ then u ⟨i.val, hi⟩ else .joker

/-- Padding with jokers is injective whenever `d₁ ≤ d₂`. -/
theorem padJoker_injective {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    Function.Injective (padJoker (d₁ := d₁) (d₂ := d₂)) := by
  intro u v huv
  ext i
  simpa [padJoker, i.isLt] using congrFun huv ⟨i.val, lt_of_lt_of_le i.isLt hd⟩

/-- Padding with jokers preserves passing distance whenever `d₁ ≤ d₂`. -/
theorem ternaryDist_padJoker {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (u v : TernaryWord d₁) :
    ternaryDist (padJoker (d₂ := d₂) u) (padJoker (d₂ := d₂) v) = ternaryDist u v := by
  classical
  rw [ternaryDist_eq_card_filter, ternaryDist_eq_card_filter]
  refine Finset.card_bij
    (fun j hj ↦ ⟨j.val, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      by_contra hlt
      exact hj.2.1 (by simp [padJoker, hlt])⟩)
    (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin d₁ → ℕ) h)) ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_cases hlt : i.val < d₁
    · simpa [padJoker, hlt] using hi
    · exfalso; simp [padJoker, hlt] at hi
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨⟨i.val, lt_of_lt_of_le i.isLt hd⟩, ?_, Fin.ext rfl⟩
    simpa [padJoker, i.isLt] using hi

/-- A finite set `U` of ternary words of length `d` is a *`k`-neighborly code* if every pair of
distinct words `u, v ∈ U` satisfies `1 ≤ ternaryDist u v ≤ k`. -/
def IsKNeighborlyCode {d : ℕ} (k : ℕ) (U : Finset (TernaryWord d)) : Prop :=
  ∀ ⦃u⦄, u ∈ U → ∀ ⦃v⦄, v ∈ U → u ≠ v → 1 ≤ ternaryDist u v ∧ ternaryDist u v ≤ k

/-- Definitional unfolding of `IsKNeighborlyCode`. -/
theorem isKNeighborlyCode_def {d : ℕ} (k : ℕ) (U : Finset (TernaryWord d)) :
    IsKNeighborlyCode k U =
      (∀ ⦃u⦄, u ∈ U → ∀ ⦃v⦄, v ∈ U → u ≠ v → 1 ≤ ternaryDist u v ∧ ternaryDist u v ≤ k) := by rfl

/-- Logical characterization of `IsKNeighborlyCode`. -/
@[grind =]
theorem isKNeighborlyCode_iff {d k : ℕ} {U : Finset (TernaryWord d)} :
    IsKNeighborlyCode k U ↔
      ∀ ⦃u⦄, u ∈ U → ∀ ⦃v⦄, v ∈ U → u ≠ v → 1 ≤ ternaryDist u v ∧ ternaryDist u v ≤ k :=
  Iff.rfl

/-- Every subset of a `k`-neighborly code is `k`-neighborly. -/
theorem IsKNeighborlyCode.subset {d k : ℕ} {U V : Finset (TernaryWord d)}
    (hV : IsKNeighborlyCode k V) (hUV : U ⊆ V) : IsKNeighborlyCode k U :=
  fun _ hu _ hv huv ↦ hV (hUV hu) (hUV hv) huv

/-- Monotonicity of `IsKNeighborlyCode` in `k`. -/
theorem IsKNeighborlyCode.mono {d k₁ k₂ : ℕ} {U : Finset (TernaryWord d)}
    (hk : k₁ ≤ k₂) (hU : IsKNeighborlyCode k₁ U) : IsKNeighborlyCode k₂ U :=
  fun _ hu _ hv huv ↦ ⟨(hU hu hv huv).1, (hU hu hv huv).2.trans hk⟩

/-- The empty code is `k`-neighborly for every `k` and `d`. -/
theorem isKNeighborlyCode_empty (d k : ℕ) :
    IsKNeighborlyCode k (∅ : Finset (TernaryWord d)) := by
  simp [isKNeighborlyCode_iff]

/-- Every singleton code is `k`-neighborly for every `k` and `d`. -/
theorem isKNeighborlyCode_singleton {d : ℕ} (k : ℕ) (u : TernaryWord d) :
    IsKNeighborlyCode k ({u} : Finset (TernaryWord d)) := by
  intro a ha b hb hab
  simp only [Finset.mem_singleton] at ha hb
  exact (hab (ha.trans hb.symm)).elim

/-- Characterization of `IsKNeighborlyCode` on `{u, v}` with `u ≠ v`. -/
theorem isKNeighborlyCode_pair {d k : ℕ} {u v : TernaryWord d} (huv : u ≠ v) :
    IsKNeighborlyCode k ({u, v} : Finset (TernaryWord d)) ↔
      1 ≤ ternaryDist u v ∧ ternaryDist u v ≤ k := by
  constructor
  · intro h
    exact h (Finset.mem_insert_self u {v})
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) huv
  · intro h a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · exact h
    · simpa [ternaryDist_comm] using h
    · exact (hab rfl).elim

/-- Invariance of `IsKNeighborlyCode` under any injective map preserving `ternaryDist`. -/
theorem isKNeighborlyCode_image_iff_of_dist_eq {d₁ d₂ k : ℕ}
    {f : TernaryWord d₁ → TernaryWord d₂} (hf_inj : Function.Injective f)
    (hf_dist : ∀ u v, ternaryDist (f u) (f v) = ternaryDist u v)
    {U : Finset (TernaryWord d₁)} :
    IsKNeighborlyCode k (U.image f) ↔ IsKNeighborlyCode k U := by
  classical
  constructor
  · intro hU u hu v hv huv
    simpa [hf_dist u v] using hU (Finset.mem_image_of_mem f hu)
      (Finset.mem_image_of_mem f hv) (fun h ↦ huv (hf_inj h))
  · intro hU a ha b hb hab
    rw [Finset.mem_image] at ha hb
    obtain ⟨u, hu, rfl⟩ := ha
    obtain ⟨v, hv, rfl⟩ := hb
    simpa [hf_dist u v] using hU hu hv (fun h ↦ hab (congrArg f h))

/-- Invariance of `IsKNeighborlyCode` under reindexing coordinates along an equivalence. -/
theorem isKNeighborlyCode_image_equiv {d₁ d₂ k : ℕ} (e : Fin d₂ ≃ Fin d₁)
    (U : Finset (TernaryWord d₁)) :
    IsKNeighborlyCode k (U.image (· ∘ e)) ↔ IsKNeighborlyCode k U := by
  refine isKNeighborlyCode_image_iff_of_dist_eq (fun u v huv ↦ ?_)
    (fun u v ↦ ternaryDist_comp_equiv e u v)
  ext i
  simpa using congrFun huv (e.symm i)

/-- Coordinate permutation invariance of `IsKNeighborlyCode`. -/
theorem isKNeighborlyCode_image_perm {d k : ℕ} (σ : Equiv.Perm (Fin d))
    (U : Finset (TernaryWord d)) :
    IsKNeighborlyCode k (U.image (· ∘ σ)) ↔ IsKNeighborlyCode k U :=
  isKNeighborlyCode_image_equiv σ U

/-- Swapping `0 ↔ 1` on any subset of coordinates preserves `IsKNeighborlyCode`. -/
theorem isKNeighborlyCode_image_flipCoords {d k : ℕ} (S : Finset (Fin d))
    (U : Finset (TernaryWord d)) :
    IsKNeighborlyCode k (U.image (flipCoords S)) ↔ IsKNeighborlyCode k U :=
  isKNeighborlyCode_image_iff_of_dist_eq (flipCoords_injective S)
    (fun u v ↦ ternaryDist_flipCoords S u v)

/-- The maximum cardinality `n_code(k, d)` of a `k`-neighborly ternary code in `TernaryWord d`. -/
noncomputable def neighborlyCodeNumber (k d : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ U : Finset (TernaryWord d), IsKNeighborlyCode k U ∧ #U = m}

/-- Definitional unfolding of `neighborlyCodeNumber`. -/
theorem neighborlyCodeNumber_def (k d : ℕ) :
    neighborlyCodeNumber k d =
      sSup {m : ℕ | ∃ U : Finset (TernaryWord d), IsKNeighborlyCode k U ∧ #U = m} := by rfl

/-- Every `k`-neighborly code in `TernaryWord d` has cardinality at most `2 ^ d`. -/
theorem IsKNeighborlyCode.card_le_two_pow {d k : ℕ} {U : Finset (TernaryWord d)}
    (hU : IsKNeighborlyCode k U) : #U ≤ 2 ^ d := by
  let proj : TernaryWord d → (Fin d → Bool) := fun u i ↦ decide (u i = .one)
  have hinj : Set.InjOn proj (U : Set (TernaryWord d)) := by
    intro u hu v hv huv
    by_contra hne
    have hdist : 0 < ternaryDist u v := (hU hu hv hne).1
    rw [ternaryDist_eq_card_opposite, Finset.card_pos] at hdist
    obtain ⟨i, hi⟩ := hdist
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hpi := congrFun huv i
    rcases hi with ⟨hu0, hv1⟩ | ⟨hu1, hv0⟩
    · simp [proj, hu0, hv1] at hpi
    · simp [proj, hu1, hv0] at hpi
  calc #U = #(U.image proj) := (Finset.card_image_of_injOn hinj).symm
    _ ≤ #(Finset.univ : Finset (Fin d → Bool)) := Finset.card_le_univ _
    _ = 2 ^ d := by simp

/-- The set of cardinalities of `k`-neighborly codes of length `d` is bounded above by `2 ^ d`. -/
theorem bddAbove_codeCardSet (k d : ℕ) :
    BddAbove {m : ℕ | ∃ U : Finset (TernaryWord d), IsKNeighborlyCode k U ∧ #U = m} :=
  ⟨2 ^ d, by rintro m ⟨U, hU, rfl⟩; exact hU.card_le_two_pow⟩

/-- Existence of a `k`-neighborly code of length `d` attaining `neighborlyCodeNumber k d`. -/
theorem exists_isKNeighborlyCode_card_eq (k d : ℕ) :
    ∃ U : Finset (TernaryWord d), IsKNeighborlyCode k U ∧ #U = neighborlyCodeNumber k d := by
  have hne : {m : ℕ | ∃ U : Finset (TernaryWord d), IsKNeighborlyCode k U ∧ #U = m}.Nonempty :=
    ⟨0, ∅, isKNeighborlyCode_empty d k, Finset.card_empty⟩
  exact Nat.sSup_mem hne (bddAbove_codeCardSet k d)

/-- Any `k`-neighborly code of length `d` has cardinality at most `neighborlyCodeNumber k d`. -/
theorem IsKNeighborlyCode.card_le_neighborlyCodeNumber {d k : ℕ} {U : Finset (TernaryWord d)}
    (hU : IsKNeighborlyCode k U) : #U ≤ neighborlyCodeNumber k d :=
  le_csSup (bddAbove_codeCardSet k d) ⟨U, hU, rfl⟩

/-- `neighborlyCodeNumber k d` is at most `2 ^ d`. -/
theorem neighborlyCodeNumber_le_two_pow (k d : ℕ) : neighborlyCodeNumber k d ≤ 2 ^ d := by
  obtain ⟨U, hU, hcard⟩ := exists_isKNeighborlyCode_card_eq k d
  exact hcard ▸ hU.card_le_two_pow

/-- `m ≤ neighborlyCodeNumber k d` iff a `k`-neighborly code of length `d` and size `m` exists. -/
theorem le_neighborlyCodeNumber_iff {k d m : ℕ} :
    m ≤ neighborlyCodeNumber k d ↔
      ∃ U : Finset (TernaryWord d), IsKNeighborlyCode k U ∧ #U = m := by
  constructor
  · intro hm
    obtain ⟨V, hV, hcard⟩ := exists_isKNeighborlyCode_card_eq k d
    obtain ⟨U, hUV, hUcard⟩ := Finset.exists_subset_card_eq (hcard.symm ▸ hm)
    exact ⟨U, hV.subset hUV, hUcard⟩
  · rintro ⟨U, hU, rfl⟩
    exact hU.card_le_neighborlyCodeNumber

/-- Every `neighborlyCodeNumber k d` is at least `1`. -/
theorem one_le_neighborlyCodeNumber (k d : ℕ) : 1 ≤ neighborlyCodeNumber k d :=
  le_neighborlyCodeNumber_iff.mpr
    ⟨{fun _ ↦ .zero}, isKNeighborlyCode_singleton k _, Finset.card_singleton _⟩

/-- For `k = 0`, `neighborlyCodeNumber 0 d = 1`. -/
theorem neighborlyCodeNumber_zero (d : ℕ) : neighborlyCodeNumber 0 d = 1 := by
  refine le_antisymm ?_ (one_le_neighborlyCodeNumber 0 d)
  obtain ⟨U, hU, hcard⟩ := exists_isKNeighborlyCode_card_eq 0 d
  rw [← hcard]
  by_contra hgt
  have h1 : 1 < #U := by omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h1
  have hdist := hU hu hv huv
  omega

/-- For `d = 0`, `neighborlyCodeNumber k 0 = 1`. -/
theorem neighborlyCodeNumber_zero_right (k : ℕ) : neighborlyCodeNumber k 0 = 1 := by
  refine le_antisymm ?_ (one_le_neighborlyCodeNumber k 0)
  calc neighborlyCodeNumber k 0 ≤ 2 ^ 0 := neighborlyCodeNumber_le_two_pow k 0
    _ = 1 := by norm_num

/-- Whenever `d ≤ k`, `neighborlyCodeNumber k d = 2 ^ d`. -/
theorem neighborlyCodeNumber_eq_two_pow_of_le {k d : ℕ} (hdk : d ≤ k) :
    neighborlyCodeNumber k d = 2 ^ d := by
  refine le_antisymm (neighborlyCodeNumber_le_two_pow k d) ?_
  let binWord : (Fin d → Bool) → TernaryWord d := fun b i ↦ if b i then .one else .zero
  have hinj : Function.Injective binWord := by
    intro b₁ b₂ hb
    ext i
    have hi := congrFun hb i
    cases h1 : b₁ i <;> cases h2 : b₂ i <;> simp_all [binWord]
  let U : Finset (TernaryWord d) := Finset.univ.image binWord
  have hU : IsKNeighborlyCode k U := by
    intro u hu v hv huv
    rw [Finset.mem_image] at hu hv
    obtain ⟨b₁, _, rfl⟩ := hu
    obtain ⟨b₂, _, rfl⟩ := hv
    have hbne : b₁ ≠ b₂ := fun h ↦ huv (congrArg binWord h)
    have hcoord : ∃ i, b₁ i ≠ b₂ i := by
      by_contra h; push Not at h; exact hbne (funext h)
    obtain ⟨i, hi⟩ := hcoord
    refine ⟨?_, (ternaryDist_le _ _).trans hdk⟩
    rw [ternaryDist_eq_card_filter]
    refine Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩⟩
    cases h1 : b₁ i <;> cases h2 : b₂ i <;> simp_all [binWord]
  calc 2 ^ d = #(Finset.univ : Finset (Fin d → Bool)) := by simp
    _ = #U := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ neighborlyCodeNumber k d := hU.card_le_neighborlyCodeNumber

/-- Diagonal evaluation `neighborlyCodeNumber d d = 2 ^ d`. -/
@[simp]
theorem neighborlyCodeNumber_self (d : ℕ) : neighborlyCodeNumber d d = 2 ^ d :=
  neighborlyCodeNumber_eq_two_pow_of_le le_rfl

/-- `neighborlyCodeNumber` is monotone in `k`. -/
theorem neighborlyCodeNumber_mono_left {k₁ k₂ d : ℕ} (hk : k₁ ≤ k₂) :
    neighborlyCodeNumber k₁ d ≤ neighborlyCodeNumber k₂ d := by
  obtain ⟨U, hU, hcard⟩ := exists_isKNeighborlyCode_card_eq k₁ d
  exact hcard ▸ (hU.mono hk).card_le_neighborlyCodeNumber

/-- `neighborlyCodeNumber` is monotone in `d` (by padding with `.joker`). -/
theorem neighborlyCodeNumber_mono_right {k d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    neighborlyCodeNumber k d₁ ≤ neighborlyCodeNumber k d₂ := by
  obtain ⟨U, hU, hcard⟩ := exists_isKNeighborlyCode_card_eq k d₁
  let V : Finset (TernaryWord d₂) := U.image (padJoker (d₁ := d₁) (d₂ := d₂))
  have hV : IsKNeighborlyCode k V := by
    intro a ha b hb hab
    rw [Finset.mem_image] at ha hb
    obtain ⟨u, hu, rfl⟩ := ha
    obtain ⟨v, hv, rfl⟩ := hb
    simpa [ternaryDist_padJoker hd] using hU hu hv (fun h ↦ hab (congrArg _ h))
  calc neighborlyCodeNumber k d₁ = #U := hcard.symm
    _ = #V := (Finset.card_image_of_injective _ (padJoker_injective hd)).symm
    _ ≤ neighborlyCodeNumber k d₂ := hV.card_le_neighborlyCodeNumber

end TernaryCodes

/-! ### 2. Alon's Product Lower Bound -/

section AlonLowerBound

private def alonBlockWord (q : ℕ) (r : Fin (q + 1)) : TernaryWord q :=
  fun i ↦ if i.val < r.val then .zero else if i.val = r.val then .one else .joker

private lemma alonBlockWord_pass_iff {q : ℕ} {r s : Fin (q + 1)} (hrs : r ≠ s) (i : Fin q) :
    (alonBlockWord q r i ≠ alonBlockWord q s i ∧
      alonBlockWord q r i ≠ .joker ∧ alonBlockWord q s i ≠ .joker) ↔
    i.val = min r.val s.val := by
  have hrs_val : r.val ≠ s.val := Fin.val_ne_of_ne hrs
  simp only [alonBlockWord]
  constructor
  · intro h
    by_cases h1 : i.val < r.val <;> by_cases h2 : i.val < s.val <;>
      by_cases e1 : i.val = r.val <;> by_cases e2 : i.val = s.val <;>
      simp_all <;> omega
  · intro hi
    rcases lt_or_gt_of_ne hrs_val with hlt | hgt
    · have hir : i.val = r.val := by omega
      have his : i.val < s.val := by omega
      split_ifs <;> simp_all
    · have his : i.val = s.val := by omega
      have hir : i.val < r.val := by omega
      split_ifs <;> simp_all

private def alonProdWord (k q d : ℕ) (c : Fin k → Fin (q + 1)) : TernaryWord d :=
  fun j ↦
    if hj : j.val < k * q then
      have hq : 0 < q := Nat.pos_of_ne_zero fun hq0 ↦ by simp [hq0] at hj
      alonBlockWord q (c ⟨j.val / q, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hj)⟩)
        ⟨j.val % q, Nat.mod_lt j.val hq⟩
    else .joker

private lemma ternaryDist_alonProdWord {k q d : ℕ} (hqd : k * q ≤ d)
    (c₁ c₂ : Fin k → Fin (q + 1)) :
    ternaryDist (alonProdWord k q d c₁) (alonProdWord k q d c₂) =
      #{m : Fin k | c₁ m ≠ c₂ m} := by
  classical
  rw [ternaryDist_eq_card_filter]
  have hlt_of_mem : ∀ {j : Fin d},
      (alonProdWord k q d c₁ j ≠ alonProdWord k q d c₂ j ∧
        alonProdWord k q d c₁ j ≠ .joker ∧ alonProdWord k q d c₂ j ≠ .joker) →
      j.val < k * q := fun {j} hj ↦ by
    by_contra hge
    exact hj.2.1 (by simp [alonProdWord, hge])
  refine Finset.card_bij
    (fun j hj ↦
      ⟨j.val / q, Nat.div_lt_of_lt_mul (by
        rw [Nat.mul_comm]
        exact hlt_of_mem (Finset.mem_filter.mp hj).2)⟩)
    (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ hdiv ↦ ?_) (fun m hm ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    have hjlt := hlt_of_mem hj
    intro heq
    exact hj.1 (by simp [alonProdWord, hjlt, heq])
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    have hj₁lt := hlt_of_mem hj₁
    have hj₂lt := hlt_of_mem hj₂
    have hq : 0 < q := Nat.pos_of_ne_zero fun hq0 ↦ by simp [hq0] at hj₁lt
    let m : Fin k := ⟨j₁.val / q, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hj₁lt)⟩
    have hm_eq : j₂.val / q = m.val := (congrArg Fin.val hdiv).symm
    have hne : c₁ m ≠ c₂ m := fun heq ↦ hj₁.1 (by simp [alonProdWord, hj₁lt, m, heq])
    have hpass₁ :
        alonBlockWord q (c₁ m) ⟨j₁.val % q, Nat.mod_lt j₁.val hq⟩ ≠
          alonBlockWord q (c₂ m) ⟨j₁.val % q, Nat.mod_lt j₁.val hq⟩ ∧
        alonBlockWord q (c₁ m) ⟨j₁.val % q, Nat.mod_lt j₁.val hq⟩ ≠ .joker ∧
        alonBlockWord q (c₂ m) ⟨j₁.val % q, Nat.mod_lt j₁.val hq⟩ ≠ .joker := by
      simpa [alonProdWord, hj₁lt, m] using hj₁
    have hpass₂ :
        alonBlockWord q (c₁ m) ⟨j₂.val % q, Nat.mod_lt j₂.val hq⟩ ≠
          alonBlockWord q (c₂ m) ⟨j₂.val % q, Nat.mod_lt j₂.val hq⟩ ∧
        alonBlockWord q (c₁ m) ⟨j₂.val % q, Nat.mod_lt j₂.val hq⟩ ≠ .joker ∧
        alonBlockWord q (c₂ m) ⟨j₂.val % q, Nat.mod_lt j₂.val hq⟩ ≠ .joker := by
      have hm₂ : (⟨j₂.val / q, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hj₂lt)⟩ :
          Fin k) = m := Fin.ext hm_eq
      simpa [alonProdWord, hj₂lt, hm₂] using hj₂
    have hmod₁ : j₁.val % q = min (c₁ m).val (c₂ m).val :=
      (alonBlockWord_pass_iff hne ⟨j₁.val % q, Nat.mod_lt j₁.val hq⟩).mp hpass₁
    have hmod₂ : j₂.val % q = min (c₁ m).val (c₂ m).val :=
      (alonBlockWord_pass_iff hne ⟨j₂.val % q, Nat.mod_lt j₂.val hq⟩).mp hpass₂
    apply Fin.ext
    calc j₁.val = q * (j₁.val / q) + j₁.val % q := (Nat.div_add_mod j₁.val q).symm
      _ = q * (j₂.val / q) + j₂.val % q := by rw [hm_eq, hmod₁, hmod₂]
      _ = j₂.val := Nat.div_add_mod j₂.val q
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    let i₀ : ℕ := min (c₁ m).val (c₂ m).val
    have hval_ne : (c₁ m).val ≠ (c₂ m).val := Fin.val_ne_of_ne hm
    have hi₀_lt : i₀ < q := by
      have h1 := (c₁ m).isLt
      have h2 := (c₂ m).isLt
      omega
    have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le _) hi₀_lt
    have hj_lt_kq : m.val * q + i₀ < k * q := by
      calc m.val * q + i₀ < m.val * q + q := Nat.add_lt_add_left hi₀_lt _
        _ = (m.val + 1) * q := by ring
        _ ≤ k * q := Nat.mul_le_mul_right q m.isLt
    let j : Fin d := ⟨m.val * q + i₀, lt_of_lt_of_le hj_lt_kq hqd⟩
    have hjlt : j.val < k * q := hj_lt_kq
    have hjdiv : j.val / q = m.val := by
      change (m.val * q + i₀) / q = m.val
      rw [Nat.mul_comm m.val q, Nat.mul_add_div hq]
      simp [Nat.div_eq_of_lt hi₀_lt]
    have hjmod : j.val % q = i₀ := by
      change (m.val * q + i₀) % q = i₀
      rw [Nat.mul_comm m.val q, Nat.mul_add_mod, Nat.mod_eq_of_lt hi₀_lt]
    refine ⟨j, ?_, Fin.ext hjdiv⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hm_fin : (⟨j.val / q, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hjlt)⟩ :
        Fin k) = m := Fin.ext hjdiv
    have hpass := (alonBlockWord_pass_iff hm ⟨j.val % q, Nat.mod_lt j.val hq⟩).mpr hjmod
    simp only [alonProdWord, hjlt, dite_true, hm_fin]
    exact hpass

/-- Alon's product lower bound in `ℕ`: `(d / k + 1) ^ k ≤ neighborlyCodeNumber k d` (`1 ≤ k`). -/
theorem pow_le_neighborlyCodeNumber {k d : ℕ} (hk : 1 ≤ k) :
    (d / k + 1) ^ k ≤ neighborlyCodeNumber k d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  let q := d / (m + 1)
  have hqd : (m + 1) * q ≤ d := Nat.mul_div_le d (m + 1)
  have hinj : Function.Injective (alonProdWord (m + 1) q d) := by
    intro c₁ c₂ heq
    by_contra hne
    have hdist := ternaryDist_alonProdWord hqd c₁ c₂
    rw [heq, ternaryDist_self] at hdist
    have hcoord : ∃ i, c₁ i ≠ c₂ i := by
      by_contra h; push Not at h; exact hne (funext h)
    obtain ⟨i, hi⟩ := hcoord
    have hpos : 0 < #{i : Fin (m + 1) | c₁ i ≠ c₂ i} :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    omega
  let U : Finset (TernaryWord d) := Finset.univ.image (alonProdWord (m + 1) q d)
  have hU : IsKNeighborlyCode (m + 1) U := by
    intro u hu v hv huv
    rw [Finset.mem_image] at hu hv
    obtain ⟨c₁, _, rfl⟩ := hu
    obtain ⟨c₂, _, rfl⟩ := hv
    have hc : c₁ ≠ c₂ := fun h ↦ huv (congrArg _ h)
    rw [ternaryDist_alonProdWord hqd]
    have hcoord : ∃ i, c₁ i ≠ c₂ i := by
      by_contra h; push Not at h; exact hc (funext h)
    obtain ⟨i, hi⟩ := hcoord
    refine ⟨Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩, ?_⟩
    exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin (m + 1))
  calc (d / (m + 1) + 1) ^ (m + 1) =
        #(Finset.univ : Finset (Fin (m + 1) → Fin (q + 1))) := by simp [q]
    _ = #U := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ neighborlyCodeNumber (m + 1) d := hU.card_le_neighborlyCodeNumber

/-- Alon's asymptotic lower bound in `ℝ`: `((d : ℝ) / k) ^ k ≤ (neighborlyCodeNumber k d : ℝ)`. -/
theorem div_pow_le_neighborlyCodeNumber {k d : ℕ} (hk : 1 ≤ k) :
    ((d : ℝ) / k) ^ k ≤ (neighborlyCodeNumber k d : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hdiv_lt : (d : ℝ) / (k : ℝ) ≤ ((d / k + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ hkpos]
    have hmod : d % k < k := Nat.mod_lt d hk
    have hle : d ≤ (d / k + 1) * k := by
      calc d = (d / k) * k + d % k := (Nat.div_add_mod' d k).symm
        _ ≤ (d / k) * k + k := Nat.add_le_add_left hmod.le _
        _ = (d / k + 1) * k := by ring
    exact_mod_cast hle
  have hnonneg : (0 : ℝ) ≤ (d : ℝ) / (k : ℝ) := by positivity
  calc ((d : ℝ) / (k : ℝ)) ^ k
      ≤ ((d / k + 1 : ℕ) : ℝ) ^ k := pow_le_pow_left₀ hnonneg hdiv_lt k
    _ = (((d / k + 1) ^ k : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ (neighborlyCodeNumber k d : ℝ) := by exact_mod_cast pow_le_neighborlyCodeNumber hk

end AlonLowerBound

/-! ### 3. Axis-Aligned Cuboids and Helly Normalization Equivalence -/

section CuboidsAndHelly

/-- A non-degenerate axis-aligned closed cuboid $\prod_{i=1}^d [\mathrm{lower}_i, \mathrm{upper}_i]$
in $\mathbb{R}^d$, requiring $\mathrm{lower}_i < \mathrm{upper}_i$ in every coordinate. -/
@[ext]
structure ClosedCuboid (d : ℕ) where
  /-- Lower coordinate endpoints. -/
  lower : Fin d → ℝ
  /-- Upper coordinate endpoints. -/
  upper : Fin d → ℝ
  /-- Non-degeneracy: each coordinate interval has positive length. -/
  lower_lt_upper : ∀ i, lower i < upper i

/-- The geometric realization of a `ClosedCuboid d` as a subset of `EuclideanSpace ℝ (Fin d)`. -/
def ClosedCuboid.toSet {d : ℕ} (B : ClosedCuboid d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Set.Icc (B.lower i) (B.upper i)}

/-- Definitional unfolding of `ClosedCuboid.toSet`. -/
theorem ClosedCuboid.toSet_def {d : ℕ} (B : ClosedCuboid d) :
    B.toSet = {x | ∀ i, x i ∈ Set.Icc (B.lower i) (B.upper i)} := by rfl

/-- Coordinatewise membership characterization of `ClosedCuboid.toSet`. -/
@[grind =]
theorem ClosedCuboid.mem_toSet_iff {d : ℕ} {B : ClosedCuboid d}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ B.toSet ↔ ∀ i, B.lower i ≤ x i ∧ x i ≤ B.upper i := by
  simp [ClosedCuboid.toSet]

/-- Every `ClosedCuboid` has nonempty realization in `EuclideanSpace ℝ (Fin d)`. -/
theorem ClosedCuboid.toSet_nonempty {d : ℕ} (B : ClosedCuboid d) : B.toSet.Nonempty :=
  ⟨WithLp.toLp 2 B.lower, ClosedCuboid.mem_toSet_iff.mpr fun i ↦ ⟨le_rfl, (B.lower_lt_upper i).le⟩⟩

/-- Two closed cuboids intersect iff `max (A.lower i) (B.lower i) ≤ min (A.upper i) (B.upper i)`
for every coordinate `i`. -/
theorem ClosedCuboid.toSet_inter_nonempty_iff {d : ℕ} (A B : ClosedCuboid d) :
    (A.toSet ∩ B.toSet).Nonempty ↔
      ∀ i : Fin d, max (A.lower i) (B.lower i) ≤ min (A.upper i) (B.upper i) := by
  constructor
  · rintro ⟨x, hxA, hxB⟩ i
    have hA := ClosedCuboid.mem_toSet_iff.mp hxA i
    have hB := ClosedCuboid.mem_toSet_iff.mp hxB i
    exact max_le (le_min (hA.1.trans hA.2) (hA.1.trans hB.2))
      (le_min (hB.1.trans hA.2) (hB.1.trans hB.2))
  · intro h
    refine ⟨WithLp.toLp 2 (fun i ↦ max (A.lower i) (B.lower i)), ?_, ?_⟩
    · exact ClosedCuboid.mem_toSet_iff.mpr fun i ↦ ⟨le_max_left _ _, (h i).trans (min_le_left _ _)⟩
    · exact ClosedCuboid.mem_toSet_iff.mpr fun i ↦
        ⟨le_max_right _ _, (h i).trans (min_le_right _ _)⟩

/-- The affine dimension of `A.toSet ∩ B.toSet`, defined via `Module.finrank`. Callers should pair
this with an explicit `(A.toSet ∩ B.toSet).Nonempty` guard, since `finrank ℝ ⊥ = 0` at `∅`. -/
noncomputable def ClosedCuboid.interDim {d : ℕ} (A B : ClosedCuboid d) : ℕ :=
  Module.finrank ℝ (vectorSpan ℝ (A.toSet ∩ B.toSet))

/-- Definitional unfolding of `ClosedCuboid.interDim`. -/
theorem ClosedCuboid.interDim_def {d : ℕ} (A B : ClosedCuboid d) :
    A.interDim B = Module.finrank ℝ (vectorSpan ℝ (A.toSet ∩ B.toSet)) := by rfl

/-- Intersection dimension of closed cuboids is symmetric. -/
theorem ClosedCuboid.interDim_comm {d : ℕ} (A B : ClosedCuboid d) :
    A.interDim B = B.interDim A := by
  rw [ClosedCuboid.interDim_def, ClosedCuboid.interDim_def, Set.inter_comm]

/-- Intersection dimension of closed cuboids in `ℝ^d` is at most `d`. -/
theorem ClosedCuboid.interDim_le {d : ℕ} (A B : ClosedCuboid d) : A.interDim B ≤ d := by
  rw [ClosedCuboid.interDim_def]
  exact (Submodule.finrank_le _).trans_eq finrank_euclideanSpace_fin

/-- Whenever `A.toSet ∩ B.toSet` is nonempty, `A.interDim B` equals the number of coordinates
where `max (A.lower i) (B.lower i) < min (A.upper i) (B.upper i)`. -/
theorem ClosedCuboid.interDim_eq_card_lt_of_nonempty {d : ℕ} {A B : ClosedCuboid d}
    (hne : (A.toSet ∩ B.toSet).Nonempty) :
    A.interDim B =
      #{i : Fin d | max (A.lower i) (B.lower i) < min (A.upper i) (B.upper i)} := by
  classical
  let l : Fin d → ℝ := fun i ↦ max (A.lower i) (B.lower i)
  let u : Fin d → ℝ := fun i ↦ min (A.upper i) (B.upper i)
  have hlu : ∀ i, l i ≤ u i := (ClosedCuboid.toSet_inter_nonempty_iff A B).mp hne
  let p₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 l
  have hp₀ : p₀ ∈ A.toSet ∩ B.toSet :=
    ⟨ClosedCuboid.mem_toSet_iff.mpr fun i ↦ ⟨le_max_left _ _, (hlu i).trans (min_le_left _ _)⟩,
      ClosedCuboid.mem_toSet_iff.mpr fun i ↦ ⟨le_max_right _ _, (hlu i).trans (min_le_right _ _)⟩⟩
  let I : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ l i < u i
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hspan : vectorSpan ℝ (A.toSet ∩ B.toSet) = Submodule.span ℝ (b '' (I : Set (Fin d))) := by
    refine le_antisymm ?_ ?_
    · rw [vectorSpan_eq_span_vsub_set_right ℝ hp₀, Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      have hx_mem : ∀ i, l i ≤ x i ∧ x i ≤ u i := fun i ↦
        ⟨max_le (ClosedCuboid.mem_toSet_iff.mp hx.1 i).1 (ClosedCuboid.mem_toSet_iff.mp hx.2 i).1,
          le_min (ClosedCuboid.mem_toSet_iff.mp hx.1 i).2 (ClosedCuboid.mem_toSet_iff.mp hx.2 i).2⟩
      have hrepr : x -ᵥ p₀ = ∑ i : Fin d, (x i - p₀ i) • b i := by
        simpa [b, vsub_eq_sub] using (b.sum_repr (x -ᵥ p₀)).symm
      rw [hrepr]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      by_cases hi : i ∈ I
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
      · have hle : u i ≤ l i := by
          simpa [I] using hi
        have hxi : x i = l i := le_antisymm ((hx_mem i).2.trans hle) (hx_mem i).1
        rw [hxi, show p₀ i = l i from rfl, sub_self, zero_smul]
        exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro v ⟨i, hi, rfl⟩
      have hlt : l i < u i := by simpa [I] using hi
      let δ : ℝ := u i - l i
      have hδpos : 0 < δ := sub_pos.mpr hlt
      let p₁ : EuclideanSpace ℝ (Fin d) := p₀ + δ • b i
      have hp₁ : p₁ ∈ A.toSet ∩ B.toSet := by
        have hcoord : ∀ j : Fin d, l j ≤ p₁ j ∧ p₁ j ≤ u j := fun j ↦ by
          have hbj : (b i) j = if j = i then 1 else 0 := by
            simp [b, EuclideanSpace.basisFun_apply, PiLp.single_apply]
          have hp₁j : p₁ j = l j + δ * (if j = i then 1 else 0) := by simp [p₁, p₀, hbj]
          by_cases hji : j = i
          · subst hji
            simp only [↓reduceIte, mul_one, δ] at hp₁j
            rw [hp₁j, add_sub_cancel]
            exact ⟨hlt.le, le_rfl⟩
          · simp only [hji, ↓reduceIte, mul_zero, add_zero] at hp₁j
            rw [hp₁j]
            exact ⟨le_rfl, hlu j⟩
        exact ⟨ClosedCuboid.mem_toSet_iff.mpr fun j ↦
            ⟨le_trans (le_max_left _ _) (hcoord j).1, le_trans (hcoord j).2 (min_le_left _ _)⟩,
          ClosedCuboid.mem_toSet_iff.mpr fun j ↦
            ⟨le_trans (le_max_right _ _) (hcoord j).1, le_trans (hcoord j).2 (min_le_right _ _)⟩⟩
      have heq : δ⁻¹ • (p₁ -ᵥ p₀) = b i := by
        have hsmul : p₁ -ᵥ p₀ = δ • b i := by simp [p₁, vsub_eq_sub]
        rw [hsmul, smul_smul, inv_mul_cancel₀ hδpos.ne', one_smul]
      rw [← heq]
      exact Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ hp₁ hp₀)
  rw [ClosedCuboid.interDim_def, hspan]
  have hlin : LinearIndepOn ℝ id (b '' (I : Set (Fin d))) :=
    (b.toBasis.linearIndepOn (I : Set (Fin d))).id_image
  rw [← Finset.coe_image, finrank_span_finset_eq_card (s := I.image b) (by simpa using hlin)]
  exact Finset.card_image_of_injective I b.toBasis.injective

/-- A closed cuboid has intersection dimension `d` with itself. -/
@[simp]
theorem ClosedCuboid.interDim_self {d : ℕ} (A : ClosedCuboid d) : A.interDim A = d := by
  have hne : (A.toSet ∩ A.toSet).Nonempty := by simpa using A.toSet_nonempty
  rw [ClosedCuboid.interDim_eq_card_lt_of_nonempty hne]
  have hfilt : (Finset.univ.filter fun i : Fin d ↦
      max (A.lower i) (A.lower i) < min (A.upper i) (A.upper i)) = Finset.univ := by
    ext i; simp [A.lower_lt_upper i]
  change #(Finset.univ.filter _) = d
  rw [hfilt, Finset.card_univ, Fintype.card_fin]

/-- A finite collection `ℬ` of closed cuboids in `ℝ^d` is *`k`-neighborly* if every pair of
distinct cuboids `A, B ∈ ℬ` intersects nonemptily with intersection dimension satisfying
`(d : ℤ) - k ≤ (A.interDim B : ℤ)` and `A.interDim B + 1 ≤ d`. -/
def IsKNeighborlyBox {d : ℕ} (k : ℕ) (ℬ : Finset (ClosedCuboid d)) : Prop :=
  ∀ ⦃A⦄, A ∈ ℬ → ∀ ⦃B⦄, B ∈ ℬ → A ≠ B →
    (A.toSet ∩ B.toSet).Nonempty ∧ ((d : ℤ) - k ≤ (A.interDim B : ℤ) ∧ A.interDim B + 1 ≤ d)

/-- Definitional unfolding of `IsKNeighborlyBox`. -/
theorem isKNeighborlyBox_def {d : ℕ} (k : ℕ) (ℬ : Finset (ClosedCuboid d)) :
    IsKNeighborlyBox k ℬ =
      (∀ ⦃A⦄, A ∈ ℬ → ∀ ⦃B⦄, B ∈ ℬ → A ≠ B →
        (A.toSet ∩ B.toSet).Nonempty ∧
          ((d : ℤ) - k ≤ (A.interDim B : ℤ) ∧ A.interDim B + 1 ≤ d)) := by rfl

/-- Logical characterization of `IsKNeighborlyBox`. -/
@[grind =]
theorem isKNeighborlyBox_iff {d k : ℕ} {ℬ : Finset (ClosedCuboid d)} :
    IsKNeighborlyBox k ℬ ↔
      ∀ ⦃A⦄, A ∈ ℬ → ∀ ⦃B⦄, B ∈ ℬ → A ≠ B →
        (A.toSet ∩ B.toSet).Nonempty ∧
          ((d : ℤ) - k ≤ (A.interDim B : ℤ) ∧ A.interDim B + 1 ≤ d) :=
  Iff.rfl

/-- Every subcollection of a `k`-neighborly family of cuboids is `k`-neighborly. -/
theorem IsKNeighborlyBox.subset {d k : ℕ} {ℬ 𝒞 : Finset (ClosedCuboid d)}
    (h𝒞 : IsKNeighborlyBox k 𝒞) (hℬ𝒞 : ℬ ⊆ 𝒞) : IsKNeighborlyBox k ℬ :=
  fun _ hA _ hB hAB ↦ h𝒞 (hℬ𝒞 hA) (hℬ𝒞 hB) hAB

/-- Monotonicity of `IsKNeighborlyBox` in `k`. -/
theorem IsKNeighborlyBox.mono {d k₁ k₂ : ℕ} {ℬ : Finset (ClosedCuboid d)}
    (hk : k₁ ≤ k₂) (hℬ : IsKNeighborlyBox k₁ ℬ) : IsKNeighborlyBox k₂ ℬ := by
  intro A hA B hB hAB
  obtain ⟨hne, hlo, hhi⟩ := hℬ hA hB hAB
  exact ⟨hne, by omega, hhi⟩

/-- The empty family of cuboids is `k`-neighborly. -/
theorem isKNeighborlyBox_empty (d k : ℕ) :
    IsKNeighborlyBox k (∅ : Finset (ClosedCuboid d)) := by
  intro A hA; simp at hA

/-- Every singleton family of cuboids is `k`-neighborly. -/
theorem isKNeighborlyBox_singleton {d : ℕ} (k : ℕ) (A : ClosedCuboid d) :
    IsKNeighborlyBox k ({A} : Finset (ClosedCuboid d)) := by
  intro X hX Y hY hXY
  simp only [Finset.mem_singleton] at hX hY
  exact (hXY (hX.trans hY.symm)).elim

/-- Characterization of `IsKNeighborlyBox` on a two-element `Finset.cons` collection. -/
theorem isKNeighborlyBox_cons {d k : ℕ} {A B : ClosedCuboid d} (hAB : A ≠ B) :
    IsKNeighborlyBox k (Finset.cons A {B} (Finset.notMem_singleton.mpr hAB)) ↔
      (A.toSet ∩ B.toSet).Nonempty ∧
        ((d : ℤ) - k ≤ (A.interDim B : ℤ) ∧ A.interDim B + 1 ≤ d) := by
  constructor
  · intro h
    exact h (Finset.mem_cons_self A {B})
      (Finset.mem_cons_of_mem (Finset.mem_singleton_self B)) hAB
  · intro h X hX Y hY hXY
    simp only [Finset.mem_cons, Finset.mem_singleton] at hX hY
    rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
    · exact (hXY rfl).elim
    · exact h
    · simpa [Set.inter_comm, ClosedCuboid.interDim_comm] using h
    · exact (hXY rfl).elim

/-- Characterization of `IsKNeighborlyBox` on `{A, B}` with `A ≠ B`. -/
theorem isKNeighborlyBox_pair {d k : ℕ} [DecidableEq (ClosedCuboid d)] {A B : ClosedCuboid d}
    (hAB : A ≠ B) :
    IsKNeighborlyBox k ({A, B} : Finset (ClosedCuboid d)) ↔
      (A.toSet ∩ B.toSet).Nonempty ∧
        ((d : ℤ) - k ≤ (A.interDim B : ℤ) ∧ A.interDim B + 1 ≤ d) := by
  simpa [Finset.cons_eq_insert] using isKNeighborlyBox_cons (k := k) hAB

/-- Equivalence between `k`-neighborly `Finset (ClosedCuboid d)` families of size `m` and
injective `Fin m`-indexed families satisfying pairwise `k`-neighborliness. -/
theorem exists_inj_isKNeighborlyBox_iff (k d m : ℕ) :
    (∃ ℬ : Finset (ClosedCuboid d), IsKNeighborlyBox k ℬ ∧ #ℬ = m) ↔
      ∃ f : Fin m → ClosedCuboid d, Function.Injective f ∧
        ∀ i j, i ≠ j → ((f i).toSet ∩ (f j).toSet).Nonempty ∧
          ((d : ℤ) - k ≤ ((f i).interDim (f j) : ℤ) ∧ (f i).interDim (f j) + 1 ≤ d) := by
  classical
  constructor
  · rintro ⟨ℬ, hℬ, hcard⟩
    let e : ℬ ≃ Fin m := ℬ.equivFinOfCardEq hcard
    refine ⟨fun i ↦ (e.symm i).val, fun i j hij ↦ e.symm.injective (Subtype.ext hij),
      fun i j hij ↦ hℬ (e.symm i).property (e.symm j).property
        (fun heq ↦ hij (e.symm.injective (Subtype.ext heq)))⟩
  · rintro ⟨f, hinj, hf⟩
    refine ⟨Finset.univ.image f, ?_, ?_⟩
    · intro A hA B hB hAB
      rw [Finset.mem_image] at hA hB
      obtain ⟨i, _, rfl⟩ := hA
      obtain ⟨j, _, rfl⟩ := hB
      exact hf i j fun hij ↦ hAB (congrArg f hij)
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- The maximum cardinality `n(k, d)` of a `k`-neighborly family of closed cuboids in `ℝ^d`. -/
noncomputable def neighborlyBoxNumber (k d : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ ℬ : Finset (ClosedCuboid d), IsKNeighborlyBox k ℬ ∧ #ℬ = m}

/-- Definitional unfolding of `neighborlyBoxNumber`. -/
theorem neighborlyBoxNumber_def (k d : ℕ) :
    neighborlyBoxNumber k d =
      sSup {m : ℕ | ∃ ℬ : Finset (ClosedCuboid d), IsKNeighborlyBox k ℬ ∧ #ℬ = m} := by rfl

/-- Helly normalization: any `k`-neighborly family `ℬ` of closed cuboids in `ℝ^d` yields a
`k`-neighborly ternary code `U` with `#U = #ℬ`. -/
theorem IsKNeighborlyBox.exists_isKNeighborlyCode_card_eq {d k : ℕ}
    {ℬ : Finset (ClosedCuboid d)} (hℬ : IsKNeighborlyBox k ℬ) :
    ∃ U : Finset (TernaryWord d), IsKNeighborlyCode k U ∧ #U = #ℬ := by
  classical
  rcases ℬ.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, isKNeighborlyCode_empty d k, rfl⟩
  let p : Fin d → ℝ := fun i ↦ (ℬ.image (fun B ↦ B.lower i)).max' (hne.image _)
  have hp_mem : ∀ B ∈ ℬ, ∀ i : Fin d, B.lower i ≤ p i ∧ p i ≤ B.upper i := by
    intro B hB i
    refine ⟨Finset.le_max' (ℬ.image (fun B ↦ B.lower i)) (B.lower i)
        (Finset.mem_image_of_mem (fun B ↦ B.lower i) hB), ?_⟩
    obtain ⟨C, hC, hCp⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hne.image (fun B ↦ B.lower i)))
    dsimp only [p]
    rw [← hCp]
    by_cases hCB : C = B
    · subst hCB; exact (C.lower_lt_upper i).le
    · obtain ⟨⟨x, hxC, hxB⟩, _⟩ := hℬ hC hB hCB
      exact le_trans ((ClosedCuboid.mem_toSet_iff.mp hxC) i).1
        ((ClosedCuboid.mem_toSet_iff.mp hxB) i).2
  let encode : ClosedCuboid d → TernaryWord d := fun B i ↦
    if p i = B.upper i then .zero else if p i = B.lower i then .one else .joker
  have hpass : ∀ A ∈ ℬ, ∀ B ∈ ℬ, ∀ i : Fin d,
      (encode A i ≠ encode B i ∧ encode A i ≠ .joker ∧ encode B i ≠ .joker) ↔
        ¬ (max (A.lower i) (B.lower i) < min (A.upper i) (B.upper i)) := by
    intro A hA B hB i
    have hAi := hp_mem A hA i
    have hBi := hp_mem B hB i
    have hAlt := A.lower_lt_upper i
    have hBlt := B.lower_lt_upper i
    constructor
    · rintro ⟨hneAB, hAnj, hBnj⟩ hlt
      simp only [encode] at hneAB hAnj hBnj
      split_ifs at hneAB hAnj hBnj with hAu hBu hBl hAl hBu' hBl'
      all_goals try contradiction
      all_goals
        have hmax := max_lt_iff.mp hlt
        have hmin₁ := lt_min_iff.mp hmax.1
        have hmin₂ := lt_min_iff.mp hmax.2
        linarith
    · intro hnotlt
      have hle : min (A.upper i) (B.upper i) ≤ max (A.lower i) (B.lower i) := not_lt.mp hnotlt
      have hmax_eq : max (A.lower i) (B.lower i) = p i :=
        le_antisymm (max_le hAi.1 hBi.1) (le_trans (le_min hAi.2 hBi.2) hle)
      have hmin_eq : min (A.upper i) (B.upper i) = p i :=
        le_antisymm (hle.trans (max_le hAi.1 hBi.1)) (le_min hAi.2 hBi.2)
      rcases le_total (A.lower i) (B.lower i) with hl | hl <;>
        rcases le_total (A.upper i) (B.upper i) with hu | hu
      · have hBl : p i = B.lower i := by rw [← hmax_eq, max_eq_right hl]
        have hAu : p i = A.upper i := by rw [← hmin_eq, min_eq_left hu]
        have hBu_ne : p i ≠ B.upper i := by linarith
        dsimp only [encode]
        split_ifs; simp_all
      · have hBl : p i = B.lower i := by rw [← hmax_eq, max_eq_right hl]
        have hBu : p i = B.upper i := by rw [← hmin_eq, min_eq_right hu]
        linarith
      · have hAl : p i = A.lower i := by rw [← hmax_eq, max_eq_left hl]
        have hAu : p i = A.upper i := by rw [← hmin_eq, min_eq_left hu]
        linarith
      · have hAl : p i = A.lower i := by rw [← hmax_eq, max_eq_left hl]
        have hBu : p i = B.upper i := by rw [← hmin_eq, min_eq_right hu]
        have hAu_ne : p i ≠ A.upper i := by linarith
        dsimp only [encode]
        split_ifs; all_goals simp_all
  have hdist_eq : ∀ A ∈ ℬ, ∀ B ∈ ℬ, A ≠ B →
      A.interDim B = d - ternaryDist (encode A) (encode B) := by
    intro A hA B hB hAB
    rw [ClosedCuboid.interDim_eq_card_lt_of_nonempty (hℬ hA hB hAB).1, ternaryDist_eq_card_filter]
    have hcomp :
        (Finset.univ.filter fun i : Fin d ↦
            max (A.lower i) (B.lower i) < min (A.upper i) (B.upper i)) =
          Finset.univ \ (Finset.univ.filter fun i : Fin d ↦
            encode A i ≠ encode B i ∧ encode A i ≠ .joker ∧ encode B i ≠ .joker) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      rw [hpass A hA B hB i]
      exact not_not.symm
    rw [hcomp, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hinj : Set.InjOn encode (ℬ : Set (ClosedCuboid d)) := by
    intro A hA B hB heq
    by_contra hAB
    have hdim := hdist_eq A hA B hB hAB
    rw [heq, ternaryDist_self, Nat.sub_zero] at hdim
    have hlt := (hℬ hA hB hAB).2.2
    omega
  refine ⟨ℬ.image encode, ?_, Finset.card_image_of_injOn hinj⟩
  intro u hu v hv huv
  rw [Finset.mem_image] at hu hv
  obtain ⟨A, hA, rfl⟩ := hu
  obtain ⟨B, hB, rfl⟩ := hv
  have hAB : A ≠ B := fun h ↦ huv (congrArg encode h)
  have hdim := hdist_eq A hA B hB hAB
  have htle := ternaryDist_le (encode A) (encode B)
  obtain ⟨_, hlo, hhi⟩ := hℬ hA hB hAB
  omega

/-- Every `k`-neighborly family of cuboids in `ℝ^d` has cardinality at most `2 ^ d`. -/
theorem IsKNeighborlyBox.card_le_two_pow {d k : ℕ} {ℬ : Finset (ClosedCuboid d)}
    (hℬ : IsKNeighborlyBox k ℬ) : #ℬ ≤ 2 ^ d := by
  obtain ⟨U, hU, hcard⟩ := hℬ.exists_isKNeighborlyCode_card_eq
  exact hcard ▸ hU.card_le_two_pow

/-- The set of cardinalities of `k`-neighborly cuboid families in `ℝ^d` is bounded above. -/
theorem bddAbove_boxCardSet (k d : ℕ) :
    BddAbove {m : ℕ | ∃ ℬ : Finset (ClosedCuboid d), IsKNeighborlyBox k ℬ ∧ #ℬ = m} :=
  ⟨2 ^ d, by rintro m ⟨ℬ, hℬ, rfl⟩; exact hℬ.card_le_two_pow⟩

/-- Existence of a `k`-neighborly cuboid family in `ℝ^d` attaining `neighborlyBoxNumber k d`. -/
theorem exists_isKNeighborlyBox_card_eq (k d : ℕ) :
    ∃ ℬ : Finset (ClosedCuboid d), IsKNeighborlyBox k ℬ ∧ #ℬ = neighborlyBoxNumber k d := by
  have hne : {m : ℕ | ∃ ℬ : Finset (ClosedCuboid d), IsKNeighborlyBox k ℬ ∧ #ℬ = m}.Nonempty :=
    ⟨0, ∅, isKNeighborlyBox_empty d k, Finset.card_empty⟩
  exact Nat.sSup_mem hne (bddAbove_boxCardSet k d)

/-- Any `k`-neighborly cuboid family in `ℝ^d` has cardinality at most `neighborlyBoxNumber k d`. -/
theorem IsKNeighborlyBox.card_le_neighborlyBoxNumber {d k : ℕ} {ℬ : Finset (ClosedCuboid d)}
    (hℬ : IsKNeighborlyBox k ℬ) : #ℬ ≤ neighborlyBoxNumber k d :=
  le_csSup (bddAbove_boxCardSet k d) ⟨ℬ, hℬ, rfl⟩

/-- `m ≤ neighborlyBoxNumber k d` iff a `k`-neighborly cuboid family of size `m` exists in `ℝ^d`. -/
theorem le_neighborlyBoxNumber_iff {k d m : ℕ} :
    m ≤ neighborlyBoxNumber k d ↔
      ∃ ℬ : Finset (ClosedCuboid d), IsKNeighborlyBox k ℬ ∧ #ℬ = m := by
  constructor
  · intro hm
    obtain ⟨𝒞, h𝒞, hcard⟩ := exists_isKNeighborlyBox_card_eq k d
    obtain ⟨ℬ, hℬ𝒞, hℬcard⟩ := Finset.exists_subset_card_eq (hcard.symm ▸ hm)
    exact ⟨ℬ, h𝒞.subset hℬ𝒞, hℬcard⟩
  · rintro ⟨ℬ, hℬ, rfl⟩
    exact hℬ.card_le_neighborlyBoxNumber

/-- Normalized cuboid associated with `u : TernaryWord d`, mapping `.zero` to `[0, 1/2]`,
`.one` to `[1/2, 1]`, and `.joker` to `[0, 1]` in each coordinate. -/
noncomputable def normalizedBox {d : ℕ} (u : TernaryWord d) : ClosedCuboid d where
  lower i := match u i with
    | .zero => 0
    | .one => 1 / 2
    | .joker => 0
  upper i := match u i with
    | .zero => 1 / 2
    | .one => 1
    | .joker => 1
  lower_lt_upper i := by cases u i <;> norm_num

/-- `normalizedBox` is injective on `TernaryWord d`. -/
theorem normalizedBox_injective (d : ℕ) : Function.Injective (normalizedBox (d := d)) := by
  intro u v huv
  ext i
  have hlo := congrFun (congrArg ClosedCuboid.lower huv) i
  have hhi := congrFun (congrArg ClosedCuboid.upper huv) i
  cases hu : u i <;> cases hv : v i <;>
    simp only [normalizedBox, hu, hv] at hlo hhi <;>
    solve | rfl | norm_num at hlo | norm_num at hhi

/-- Bundled embedding of `TernaryWord d` into `ClosedCuboid d` via `normalizedBox`. -/
noncomputable def normalizedBoxEmb (d : ℕ) : TernaryWord d ↪ ClosedCuboid d :=
  ⟨normalizedBox, normalizedBox_injective d⟩

/-- Evaluation of `normalizedBoxEmb`. -/
@[simp]
theorem normalizedBoxEmb_apply {d : ℕ} (u : TernaryWord d) :
    normalizedBoxEmb d u = normalizedBox u := by rfl

/-- Any two normalized boxes intersect nonemptily (containing `(1/2, …, 1/2)`). -/
theorem normalizedBox_inter_nonempty {d : ℕ} (u v : TernaryWord d) :
    ((normalizedBox u).toSet ∩ (normalizedBox v).toSet).Nonempty := by
  refine ⟨WithLp.toLp 2 (fun _ ↦ (1 : ℝ) / 2), ?_, ?_⟩
  · rw [ClosedCuboid.mem_toSet_iff]
    intro i; cases hu : u i <;> simp [normalizedBox, hu] <;> norm_num
  · rw [ClosedCuboid.mem_toSet_iff]
    intro i; cases hv : v i <;> simp [normalizedBox, hv] <;> norm_num

/-- The intersection dimension of two normalized boxes equals `d - ternaryDist u v`. -/
theorem normalizedBox_interDim {d : ℕ} (u v : TernaryWord d) :
    (normalizedBox u).interDim (normalizedBox v) = d - ternaryDist u v := by
  rw [ClosedCuboid.interDim_eq_card_lt_of_nonempty (normalizedBox_inter_nonempty u v),
    ternaryDist_eq_card_filter]
  have hcomp :
      (Finset.univ.filter fun i : Fin d ↦
          max ((normalizedBox u).lower i) ((normalizedBox v).lower i) <
            min ((normalizedBox u).upper i) ((normalizedBox v).upper i)) =
        Finset.univ \
          (Finset.univ.filter fun i : Fin d ↦ u i ≠ v i ∧ u i ≠ .joker ∧ v i ≠ .joker) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, normalizedBox]
    cases hu : u i <;> cases hv : v i <;> simp [hu, hv] <;> norm_num
  rw [hcomp, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]

/-- A finite code `U ⊆ TernaryWord d` is `k`-neighborly iff `U.map (normalizedBoxEmb d)` is a
`k`-neighborly box family. -/
theorem isKNeighborlyBox_map_normalizedBox_iff {d k : ℕ} {U : Finset (TernaryWord d)} :
    IsKNeighborlyBox k (U.map (normalizedBoxEmb d)) ↔ IsKNeighborlyCode k U := by
  constructor
  · intro hB u hu v hv huv
    have hne : normalizedBox u ≠ normalizedBox v := fun h ↦ huv (normalizedBox_injective d h)
    obtain ⟨_, hlo, hhi⟩ := hB (Finset.mem_map_of_mem _ hu) (Finset.mem_map_of_mem _ hv) hne
    simp only [normalizedBoxEmb_apply, normalizedBox_interDim] at hlo hhi
    have htle := ternaryDist_le u v
    omega
  · intro hU A hA B hB hAB
    rw [Finset.mem_map] at hA hB
    obtain ⟨u, hu, rfl⟩ := hA
    obtain ⟨v, hv, rfl⟩ := hB
    have huv : u ≠ v := fun h ↦ hAB (congrArg (normalizedBoxEmb d) h)
    refine ⟨normalizedBox_inter_nonempty u v, ?_⟩
    rw [normalizedBoxEmb_apply, normalizedBoxEmb_apply, normalizedBox_interDim]
    have htle := ternaryDist_le u v
    obtain ⟨h1, h2⟩ := hU hu hv huv
    omega

/-- **Helly Normalization Equivalence**: `neighborlyBoxNumber k d = neighborlyCodeNumber k d`. -/
theorem neighborlyBoxNumber_eq_neighborlyCodeNumber (k d : ℕ) :
    neighborlyBoxNumber k d = neighborlyCodeNumber k d := by
  refine le_antisymm ?_ ?_
  · obtain ⟨ℬ, hℬ, hcard⟩ := exists_isKNeighborlyBox_card_eq k d
    obtain ⟨U, hU, hUcard⟩ := hℬ.exists_isKNeighborlyCode_card_eq
    calc neighborlyBoxNumber k d = #ℬ := hcard.symm
      _ = #U := hUcard.symm
      _ ≤ neighborlyCodeNumber k d := hU.card_le_neighborlyCodeNumber
  · obtain ⟨U, hU, hcard⟩ := exists_isKNeighborlyCode_card_eq k d
    have hB := isKNeighborlyBox_map_normalizedBox_iff.mpr hU
    calc neighborlyCodeNumber k d = #U := hcard.symm
      _ = #(U.map (normalizedBoxEmb d)) := (Finset.card_map _).symm
      _ ≤ neighborlyBoxNumber k d := hB.card_le_neighborlyBoxNumber

/-- Every `neighborlyBoxNumber k d` is at least `1`. -/
theorem one_le_neighborlyBoxNumber (k d : ℕ) : 1 ≤ neighborlyBoxNumber k d := by
  rw [neighborlyBoxNumber_eq_neighborlyCodeNumber]
  exact one_le_neighborlyCodeNumber k d

/-- For `k = 0`, `neighborlyBoxNumber 0 d = 1`. -/
theorem neighborlyBoxNumber_zero (d : ℕ) : neighborlyBoxNumber 0 d = 1 := by
  rw [neighborlyBoxNumber_eq_neighborlyCodeNumber]
  exact neighborlyCodeNumber_zero d

/-- For `d = 0`, `neighborlyBoxNumber k 0 = 1`. -/
theorem neighborlyBoxNumber_zero_right (k : ℕ) : neighborlyBoxNumber k 0 = 1 := by
  rw [neighborlyBoxNumber_eq_neighborlyCodeNumber]
  exact neighborlyCodeNumber_zero_right k

/-- Whenever `d ≤ k`, `neighborlyBoxNumber k d = 2 ^ d`. -/
theorem neighborlyBoxNumber_eq_two_pow_of_le {k d : ℕ} (hdk : d ≤ k) :
    neighborlyBoxNumber k d = 2 ^ d := by
  rw [neighborlyBoxNumber_eq_neighborlyCodeNumber]
  exact neighborlyCodeNumber_eq_two_pow_of_le hdk

/-- Diagonal evaluation `neighborlyBoxNumber d d = 2 ^ d`. -/
@[simp]
theorem neighborlyBoxNumber_self (d : ℕ) : neighborlyBoxNumber d d = 2 ^ d := by
  rw [neighborlyBoxNumber_eq_neighborlyCodeNumber]
  exact neighborlyCodeNumber_self d

/-- `neighborlyBoxNumber` is monotone in `k`. -/
theorem neighborlyBoxNumber_mono_left {k₁ k₂ d : ℕ} (hk : k₁ ≤ k₂) :
    neighborlyBoxNumber k₁ d ≤ neighborlyBoxNumber k₂ d := by
  simp only [neighborlyBoxNumber_eq_neighborlyCodeNumber]
  exact neighborlyCodeNumber_mono_left hk

/-- `neighborlyBoxNumber` is monotone in `d`. -/
theorem neighborlyBoxNumber_mono_right {k d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    neighborlyBoxNumber k d₁ ≤ neighborlyBoxNumber k d₂ := by
  simp only [neighborlyBoxNumber_eq_neighborlyCodeNumber]
  exact neighborlyCodeNumber_mono_right hd

/-- Alon's product lower bound in `ℕ` for `neighborlyBoxNumber`. -/
theorem pow_le_neighborlyBoxNumber {k d : ℕ} (hk : 1 ≤ k) :
    (d / k + 1) ^ k ≤ neighborlyBoxNumber k d := by
  rw [neighborlyBoxNumber_eq_neighborlyCodeNumber]
  exact pow_le_neighborlyCodeNumber hk

/-- Alon's asymptotic lower bound in `ℝ` for `neighborlyBoxNumber`. -/
theorem div_pow_le_neighborlyBoxNumber {k d : ℕ} (hk : 1 ≤ k) :
    ((d : ℝ) / k) ^ k ≤ (neighborlyBoxNumber k d : ℝ) := by
  rw [neighborlyBoxNumber_eq_neighborlyCodeNumber]
  exact div_pow_le_neighborlyCodeNumber hk

/-- An arbitrary (possibly infinite) set `ℬ` of closed cuboids in `ℝ^d` is *`k`-neighborly*
if every pair of distinct cuboids `A, B ∈ ℬ` intersects nonemptily with intersection dimension
satisfying `(d : ℤ) - k ≤ (A.interDim B : ℤ)` and `A.interDim B + 1 ≤ d`. -/
def IsKNeighborlyBoxSet {d : ℕ} (k : ℕ) (ℬ : Set (ClosedCuboid d)) : Prop :=
  ∀ ⦃A⦄, A ∈ ℬ → ∀ ⦃B⦄, B ∈ ℬ → A ≠ B →
    (A.toSet ∩ B.toSet).Nonempty ∧ ((d : ℤ) - k ≤ (A.interDim B : ℤ) ∧ A.interDim B + 1 ≤ d)

/-- Definitional unfolding of `IsKNeighborlyBoxSet`. -/
theorem isKNeighborlyBoxSet_def {d : ℕ} (k : ℕ) (ℬ : Set (ClosedCuboid d)) :
    IsKNeighborlyBoxSet k ℬ =
      (∀ ⦃A⦄, A ∈ ℬ → ∀ ⦃B⦄, B ∈ ℬ → A ≠ B →
        (A.toSet ∩ B.toSet).Nonempty ∧
          ((d : ℤ) - k ≤ (A.interDim B : ℤ) ∧ A.interDim B + 1 ≤ d)) := by rfl

/-- Logical characterization of `IsKNeighborlyBoxSet`. -/
@[grind =]
theorem isKNeighborlyBoxSet_iff {d k : ℕ} {ℬ : Set (ClosedCuboid d)} :
    IsKNeighborlyBoxSet k ℬ ↔
      ∀ ⦃A⦄, A ∈ ℬ → ∀ ⦃B⦄, B ∈ ℬ → A ≠ B →
        (A.toSet ∩ B.toSet).Nonempty ∧
          ((d : ℤ) - k ≤ (A.interDim B : ℤ) ∧ A.interDim B + 1 ≤ d) :=
  Iff.rfl

/-- Compatibility of `IsKNeighborlyBoxSet` with coercion from `Finset (ClosedCuboid d)`. -/
theorem isKNeighborlyBoxSet_coe_finset {d k : ℕ} {ℬ : Finset (ClosedCuboid d)} :
    IsKNeighborlyBoxSet k (ℬ : Set (ClosedCuboid d)) ↔ IsKNeighborlyBox k ℬ :=
  Iff.rfl

/-- Any finite subset of a `k`-neighborly cuboid set is `k`-neighborly. -/
theorem IsKNeighborlyBoxSet.isKNeighborlyBox_of_subset {d k : ℕ}
    {ℱ : Finset (ClosedCuboid d)} {ℬ : Set (ClosedCuboid d)}
    (hℬ : IsKNeighborlyBoxSet k ℬ) (hℱℬ : (ℱ : Set (ClosedCuboid d)) ⊆ ℬ) :
    IsKNeighborlyBox k ℱ :=
  fun _ hA _ hB hAB ↦ hℬ (hℱℬ hA) (hℱℬ hB) hAB

/-- No infinite set of closed cuboids in `ℝ^d` can be `k`-neighborly: every `k`-neighborly set
is finite. -/
theorem IsKNeighborlyBoxSet.finite {d k : ℕ} {ℬ : Set (ClosedCuboid d)}
    (hℬ : IsKNeighborlyBoxSet k ℬ) : ℬ.Finite := by
  by_contra hinf
  obtain ⟨ℱ, hℱℬ, hℱcard⟩ := (show ℬ.Infinite from hinf).exists_subset_card_eq (2 ^ d + 1)
  have hle : #ℱ ≤ 2 ^ d := (hℬ.isKNeighborlyBox_of_subset hℱℬ).card_le_two_pow
  omega

/-- No infinite set of closed cuboids in `ℝ^d` is `k`-neighborly. -/
theorem not_isKNeighborlyBoxSet_of_infinite {d k : ℕ} {ℬ : Set (ClosedCuboid d)}
    (hinf : ℬ.Infinite) : ¬ IsKNeighborlyBoxSet k ℬ :=
  fun hℬ ↦ hinf hℬ.finite

/-- Every `k`-neighborly set of closed cuboids in `ℝ^d` has cardinality at most
`neighborlyBoxNumber k d`. -/
theorem IsKNeighborlyBoxSet.ncard_le_neighborlyBoxNumber {d k : ℕ} {ℬ : Set (ClosedCuboid d)}
    (hℬ : IsKNeighborlyBoxSet k ℬ) : ℬ.ncard ≤ neighborlyBoxNumber k d := by
  have hfin : ℬ.Finite := hℬ.finite
  rw [← hfin.coe_toFinset, Set.ncard_coe_finset]
  exact (hℬ.isKNeighborlyBox_of_subset (by simp)).card_le_neighborlyBoxNumber

end CuboidsAndHelly

end PaperLib.NeighborlyBox
