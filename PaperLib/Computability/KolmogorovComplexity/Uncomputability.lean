module

public import PaperLib.Computability.KolmogorovComplexity.Invariance
public import Mathlib.Computability.RE

import PaperLib.Computability.KolmogorovComplexity.Kraft
import PaperLib.Computability.KolmogorovComplexity.UpperBound

/-!
# Uncomputability of Plain and Prefix-Free Kolmogorov Complexity

This module formalizes Berry's paradox and Chaitin's uncomputability theorems for conditional and
unconditional plain ($C$) and prefix-free ($K$) Kolmogorov complexity over binary words `List Bool`:

- **Unboundedness and infinite superlevel sets**: every superlevel set
  `{x : List Bool | m ≤ plainComplexityCond x y}`, `{x | m ≤ plainComplexity x}`,
  `{x | m ≤ prefixComplexityCond x y}`, and `{x | m ≤ prefixComplexity x}` is infinite (hence
  nonempty), so $C$ and $K$ (including on unary natural numbers `Computability.plainComplexityNat`
  and `Computability.prefixComplexityNat`) are unbounded above (`¬ BddAbove (Set.range ...)`).
- **Berry's paradox**: no computable sequence `g : ℕ → List Bool` can satisfy
  `m ≤ prefixComplexity (g m)` for all `m : ℕ` (nor the conditional or plain variants
  `m ≤ prefixComplexityCond (g m) y`, `m ≤ plainComplexity (g m)`, or
  `m ≤ plainComplexityCond (g m) y`), proved by comparing `prefixComplexity (g s.length)` at
  `s = natAsString m` against `2 * m.bits.length + c` and `4 * m.bits.length ≤ m + 8`.
- **No unbounded computable lower bound and uncomputability**: any computable function
  `B : List Bool → ℕ` everywhere bounded above by `prefixComplexity`, `prefixComplexityCond · y`,
  `plainComplexity`, or `plainComplexityCond · y` is bounded above (`BddAbove (Set.range B)`).
  Consequently, `Computability.prefixComplexity`, `Computability.plainComplexity`,
  `Computability.prefixComplexityCond`, `Computability.plainComplexityCond`,
  `Computability.prefixComplexityNat`, `Computability.plainComplexityNat`, and their strict and
  non-strict threshold predicates (`<`, `≤`) are uncomputable.
- **Positive contrast (computable upper bounds)**: unlike lower bounds, computable upper bounds on
  both `C` (`x.length + c`) and `K` (`2 * x.length + c`) do exist.

## Main declarations

- `Computability.infinite_le_plainComplexityCond`, `Computability.infinite_le_plainComplexity`,
  `Computability.infinite_le_prefixComplexityCond`, `Computability.infinite_le_prefixComplexity`,
  `Computability.forall_exists_le_plainComplexityCond`,
  `Computability.forall_exists_le_plainComplexity`,
  `Computability.forall_exists_le_prefixComplexityCond`,
  `Computability.forall_exists_le_prefixComplexity`,
  `Computability.forall_exists_le_plainComplexityNat`,
  `Computability.forall_exists_le_prefixComplexityNat`,
  `Computability.not_bddAbove_plainComplexityCond`, `Computability.not_bddAbove_plainComplexity`,
  `Computability.not_bddAbove_prefixComplexityCond`,
  `Computability.not_bddAbove_prefixComplexity`: infinite superlevel sets and unboundedness of
  plain and prefix-free Kolmogorov complexity.
- `Computability.not_exists_computable_forall_le_prefixComplexity`,
  `Computability.not_exists_computable_forall_le_prefixComplexityCond`,
  `Computability.not_exists_computable_forall_le_plainComplexity`,
  `Computability.not_exists_computable_forall_le_plainComplexityCond`: Berry's paradox (no
  computable sequence can produce words of complexity exceeding every threshold).
- `Computability.exists_upper_bound_of_computable_le_prefixComplexity`,
  `Computability.bddAbove_of_computable_le_prefixComplexity`,
  `Computability.exists_upper_bound_of_computable_le_prefixComplexityCond`,
  `Computability.bddAbove_of_computable_le_prefixComplexityCond`,
  `Computability.exists_upper_bound_of_computable_le_plainComplexity`,
  `Computability.bddAbove_of_computable_le_plainComplexity`,
  `Computability.exists_upper_bound_of_computable_le_plainComplexityCond`,
  `Computability.bddAbove_of_computable_le_plainComplexityCond`: no unbounded computable lower
  bound exists for $K$ or $C$.
- `Computability.not_computable_prefixComplexity`, `Computability.not_computable_plainComplexity`,
  `Computability.not_computable_prefixComplexityCond`,
  `Computability.not_computable_plainComplexityCond`,
  `Computability.not_computable₂_prefixComplexityCond`,
  `Computability.not_computable₂_plainComplexityCond`,
  `Computability.not_computable_prefixComplexityNat`,
  `Computability.not_computable_plainComplexityNat`,
  `Computability.not_computablePred_prefixComplexity_lt`,
  `Computability.not_computablePred_plainComplexity_lt`,
  `Computability.not_computablePred_prefixComplexity_le`,
  `Computability.not_computablePred_plainComplexity_le`,
  `Computability.not_computablePred_prefixComplexityCond_lt`,
  `Computability.not_computablePred_plainComplexityCond_lt`,
  `Computability.not_computablePred_prefixComplexityCond_le`,
  `Computability.not_computablePred_plainComplexityCond_le`: uncomputability of $K$, $C$, their
  conditional and unary variants, and their threshold predicates.
- `Computability.exists_computable_ge_plainComplexity`,
  `Computability.exists_computable_ge_prefixComplexity`,
  `Computability.exists_computable₂_ge_plainComplexityCond`,
  `Computability.exists_computable₂_ge_prefixComplexityCond`: positive contrast showing existence of
  computable upper bounds on $C$ and $K$.

## References

* Kamal Dingle, Boumediene Hamzi, Marcus Hutter, Houman Owhadi, *Retrodicting Chaotic Systems:
  An Algorithmic Information Theory Approach*, arXiv:2507.04780 (2025) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

namespace Computability

section Unboundedness

private lemma infinite_le_of_finite_lt {f : List Bool → ℕ} {m : ℕ}
    (hfin : {x : List Bool | f x < m}.Finite) : {x : List Bool | m ≤ f x}.Infinite := by
  have hdiff : (Set.univ \ {x : List Bool | f x < m}).Infinite := Set.infinite_univ.sdiff hfin
  have heq : Set.univ \ {x : List Bool | f x < m} = {x : List Bool | m ≤ f x} := by
    ext x; simp [not_lt]
  rwa [heq] at hdiff

private lemma not_bddAbove_of_forall_exists_le {α : Type*} {f : α → ℕ}
    (hunb : ∀ m : ℕ, ∃ x : α, m ≤ f x) : ¬ BddAbove (Set.range f) := by
  rintro ⟨M, hM⟩
  obtain ⟨x, hx⟩ := hunb (M + 1)
  have hxM : f x ≤ M := hM ⟨x, rfl⟩
  omega

/-- For every auxiliary word `y` and threshold `m : ℕ`, the conditional plain complexity
superlevel set `{x : List Bool | m ≤ plainComplexityCond x y}` is infinite. -/
theorem infinite_le_plainComplexityCond (y : List Bool) (m : ℕ) :
    {x : List Bool | m ≤ plainComplexityCond x y}.Infinite :=
  infinite_le_of_finite_lt (finite_plainComplexityCond_lt y m)

/-- For every threshold `m : ℕ`, the unconditional plain complexity superlevel set
`{x : List Bool | m ≤ plainComplexity x}` is infinite. -/
theorem infinite_le_plainComplexity (m : ℕ) :
    {x : List Bool | m ≤ plainComplexity x}.Infinite :=
  infinite_le_plainComplexityCond [] m

/-- For every auxiliary word `y` and threshold `m : ℕ`, the conditional prefix-free complexity
superlevel set `{x : List Bool | m ≤ prefixComplexityCond x y}` is infinite. -/
theorem infinite_le_prefixComplexityCond (y : List Bool) (m : ℕ) :
    {x : List Bool | m ≤ prefixComplexityCond x y}.Infinite :=
  infinite_le_of_finite_lt
    ((finite_prefixComplexityCond_le y m).subset fun _ hx ↦ Nat.le_of_lt hx)

/-- For every threshold `m : ℕ`, the unconditional prefix-free complexity superlevel set
`{x : List Bool | m ≤ prefixComplexity x}` is infinite. -/
theorem infinite_le_prefixComplexity (m : ℕ) :
    {x : List Bool | m ≤ prefixComplexity x}.Infinite :=
  infinite_le_prefixComplexityCond [] m

/-- Conditional plain Kolmogorov complexity `x ↦ plainComplexityCond x y` is unbounded above: for
every `y` and `m : ℕ`, some `x : List Bool` satisfies `m ≤ plainComplexityCond x y`. -/
theorem forall_exists_le_plainComplexityCond (y : List Bool) (m : ℕ) :
    ∃ x : List Bool, m ≤ plainComplexityCond x y :=
  let ⟨x, _, hx⟩ := exists_length_eq_and_le_plainComplexityCond m y
  ⟨x, hx⟩

/-- Unconditional plain Kolmogorov complexity is unbounded above: for every `m : ℕ`, some
`x : List Bool` satisfies `m ≤ plainComplexity x`. -/
theorem forall_exists_le_plainComplexity (m : ℕ) :
    ∃ x : List Bool, m ≤ plainComplexity x :=
  forall_exists_le_plainComplexityCond [] m

/-- Conditional prefix-free Kolmogorov complexity `x ↦ prefixComplexityCond x y` is unbounded above:
for every `y` and `m : ℕ`, some `x : List Bool` satisfies `m ≤ prefixComplexityCond x y`. -/
theorem forall_exists_le_prefixComplexityCond (y : List Bool) (m : ℕ) :
    ∃ x : List Bool, m ≤ prefixComplexityCond x y :=
  (infinite_le_prefixComplexityCond y m).nonempty

/-- Unconditional prefix-free Kolmogorov complexity is unbounded above: for every `m : ℕ`, some
`x : List Bool` satisfies `m ≤ prefixComplexity x`. -/
theorem forall_exists_le_prefixComplexity (m : ℕ) :
    ∃ x : List Bool, m ≤ prefixComplexity x :=
  forall_exists_le_prefixComplexityCond [] m

/-- Plain Kolmogorov complexity on unary natural numbers `Computability.plainComplexityNat` is
unbounded above: for every `m : ℕ`, some `n : ℕ` satisfies `m ≤ plainComplexityNat n`. -/
theorem forall_exists_le_plainComplexityNat (m : ℕ) :
    ∃ n : ℕ, m ≤ plainComplexityNat n := by
  by_contra h
  push Not at h
  have hsub : Set.range natAsString ⊆ {x : List Bool | plainComplexity x < m} := by
    rintro _ ⟨n, rfl⟩
    simpa [plainComplexityNat_def] using h n
  exact Set.infinite_range_of_injective natAsString_injective
    ((finite_plainComplexity_lt m).subset hsub)

/-- Prefix-free Kolmogorov complexity on unary natural numbers `Computability.prefixComplexityNat`
is unbounded above: for every `m : ℕ`, some `n : ℕ` satisfies `m ≤ prefixComplexityNat n`. -/
theorem forall_exists_le_prefixComplexityNat (m : ℕ) :
    ∃ n : ℕ, m ≤ prefixComplexityNat n := by
  by_contra h
  push Not at h
  have hsub : Set.range natAsString ⊆ {x : List Bool | prefixComplexity x ≤ m} := by
    rintro _ ⟨n, rfl⟩
    exact Nat.le_of_lt (by simpa [prefixComplexityNat_def] using h n)
  exact Set.infinite_range_of_injective natAsString_injective
    ((finite_prefixComplexity_le m).subset hsub)

/-- For every auxiliary word `y`, the range of `x ↦ plainComplexityCond x y` is not bounded
above. -/
theorem not_bddAbove_plainComplexityCond (y : List Bool) :
    ¬ BddAbove (Set.range fun x : List Bool ↦ plainComplexityCond x y) :=
  not_bddAbove_of_forall_exists_le (forall_exists_le_plainComplexityCond y)

/-- The range of `Computability.plainComplexity` is not bounded above. -/
theorem not_bddAbove_plainComplexity : ¬ BddAbove (Set.range plainComplexity) :=
  not_bddAbove_of_forall_exists_le forall_exists_le_plainComplexity

/-- For every auxiliary word `y`, the range of `x ↦ prefixComplexityCond x y` is not bounded
above. -/
theorem not_bddAbove_prefixComplexityCond (y : List Bool) :
    ¬ BddAbove (Set.range fun x : List Bool ↦ prefixComplexityCond x y) :=
  not_bddAbove_of_forall_exists_le (forall_exists_le_prefixComplexityCond y)

/-- The range of `Computability.prefixComplexity` is not bounded above. -/
theorem not_bddAbove_prefixComplexity : ¬ BddAbove (Set.range prefixComplexity) :=
  not_bddAbove_of_forall_exists_le forall_exists_le_prefixComplexity

end Unboundedness

section BerryParadox

private lemma not_exists_computable_forall_le_of_asymptoticLe {f g : List Bool → ℕ}
    (hfg : ∃ c : ℕ, ∀ x : List Bool, f x ≤ g x + c)
    (hg : ¬ ∃ s : ℕ → List Bool, Computable s ∧ ∀ m : ℕ, m ≤ g (s m)) :
    ¬ ∃ s : ℕ → List Bool, Computable s ∧ ∀ m : ℕ, m ≤ f (s m) := by
  rintro ⟨s, hs, hle⟩
  obtain ⟨c₀, hc₀⟩ := hfg
  refine hg ⟨fun m ↦ s (m + c₀),
    hs.comp (Primrec.nat_add.comp Primrec.id (Primrec.const c₀)).to_comp, fun m ↦ ?_⟩
  have h₁ := hle (m + c₀)
  have h₂ := hc₀ (s (m + c₀))
  dsimp only
  omega

/-- Berry's paradox for prefix-free Kolmogorov complexity: no computable sequence
`g : ℕ → List Bool` satisfies `m ≤ prefixComplexity (g m)` for all `m : ℕ`. -/
theorem not_exists_computable_forall_le_prefixComplexity :
    ¬ ∃ g : ℕ → List Bool, Computable g ∧ ∀ m : ℕ, m ≤ prefixComplexity (g m) := by
  rintro ⟨g, hg, hle⟩
  have hf : Computable (fun s : List Bool ↦ g s.length) :=
    hg.comp Primrec.list_length.to_comp
  obtain ⟨c₁, hc₁⟩ := prefixComplexity_map_le hf
  obtain ⟨c₂, hc₂⟩ := prefixComplexityNat_le_two_mul_length_bits
  let m : ℕ := 2 * (c₁ + c₂) + 9
  have hm : m ≤ prefixComplexity (g m) := hle m
  have hmap : prefixComplexity (g m) ≤ prefixComplexityNat m + c₁ := by
    rw [prefixComplexityNat_def]
    simpa using hc₁ (natAsString m)
  have hbits := hc₂ m
  have hfour := four_mul_length_bits_le m
  omega

/-- Berry's paradox for conditional prefix-free Kolmogorov complexity: for any fixed auxiliary word
`y`, no computable sequence `g : ℕ → List Bool` satisfies `m ≤ prefixComplexityCond (g m) y` for
all `m : ℕ`. -/
theorem not_exists_computable_forall_le_prefixComplexityCond (y : List Bool) :
    ¬ ∃ g : ℕ → List Bool, Computable g ∧ ∀ m : ℕ, m ≤ prefixComplexityCond (g m) y :=
  not_exists_computable_forall_le_of_asymptoticLe
    (let ⟨c, hc⟩ := prefixComplexityCond_le_prefixComplexity; ⟨c, fun x ↦ hc x y⟩)
    not_exists_computable_forall_le_prefixComplexity

/-- Berry's paradox for plain Kolmogorov complexity: no computable sequence `g : ℕ → List Bool`
satisfies `m ≤ plainComplexity (g m)` for all `m : ℕ`. -/
theorem not_exists_computable_forall_le_plainComplexity :
    ¬ ∃ g : ℕ → List Bool, Computable g ∧ ∀ m : ℕ, m ≤ plainComplexity (g m) :=
  not_exists_computable_forall_le_of_asymptoticLe plainComplexity_le_prefixComplexity
    not_exists_computable_forall_le_prefixComplexity

/-- Berry's paradox for conditional plain Kolmogorov complexity: for any fixed auxiliary word `y`,
no computable sequence `g : ℕ → List Bool` satisfies `m ≤ plainComplexityCond (g m) y` for all
`m : ℕ`. -/
theorem not_exists_computable_forall_le_plainComplexityCond (y : List Bool) :
    ¬ ∃ g : ℕ → List Bool, Computable g ∧ ∀ m : ℕ, m ≤ plainComplexityCond (g m) y :=
  not_exists_computable_forall_le_of_asymptoticLe
    (let ⟨c, hc⟩ := plainComplexityCond_le_plainComplexity; ⟨c, fun x ↦ hc x y⟩)
    not_exists_computable_forall_le_plainComplexity

end BerryParadox

section LowerBoundAndUncomputability

private lemma exists_computable_forall_le_of_unbounded {B : List Bool → ℕ} (hB : Computable B)
    (hunb : ∀ m : ℕ, ∃ x : List Bool, m ≤ B x) :
    ∃ g : ℕ → List Bool, Computable g ∧ ∀ m : ℕ, m ≤ B (g m) := by
  let enumList : ℕ → List Bool := fun k ↦ (Encodable.decode (α := List Bool) k).getD []
  have henum : Computable enumList :=
    Computable₂.comp Primrec.option_getD.to_comp Computable.decode (Computable.const [])
  let p : ℕ → ℕ → Bool := fun m k ↦ decide (m ≤ B (enumList k))
  have hp : Partrec₂ (fun m k ↦ (Part.some (p m k) : Part Bool)) := by
    have hcomp : Computable (fun q : ℕ × ℕ ↦ decide (q.1 ≤ B (enumList q.2))) :=
      Computable₂.comp Primrec.nat_le.decide.to_comp Computable.fst
        (hB.comp (henum.comp Computable.snd))
    exact hcomp.partrec.to₂
  have hdom (m : ℕ) : (Nat.rfind (fun k ↦ Part.some (p m k))).Dom := by
    obtain ⟨x, hx⟩ := hunb m
    have henc : enumList (Encodable.encode x) = x := by simp [enumList, Encodable.encodek]
    have htrue : p m (Encodable.encode x) = true := by simpa [p, henc] using hx
    obtain ⟨k, hk, _⟩ := Nat.rfind_min' (p := p m) htrue
    exact hk.fst
  let κ : ℕ → ℕ := fun m ↦ (Nat.rfind (fun k ↦ Part.some (p m k))).get (hdom m)
  have hκ : Computable κ :=
    (Partrec.rfind hp).of_eq_tot fun m ↦ Part.get_mem (hdom m)
  refine ⟨fun m ↦ enumList (κ m), henum.comp hκ, fun m ↦ ?_⟩
  have hspec := Nat.rfind_spec (Part.get_mem (hdom m))
  have hp_true : p m (κ m) = true := by simpa using hspec
  simpa [p] using hp_true

private lemma exists_upper_bound_of_computable_le {f B : List Bool → ℕ}
    (hnone : ¬ ∃ g : ℕ → List Bool, Computable g ∧ ∀ m : ℕ, m ≤ f (g m))
    (hB : Computable B) (hle : ∀ x : List Bool, B x ≤ f x) :
    ∃ M : ℕ, ∀ x : List Bool, B x ≤ M := by
  by_contra h
  push Not at h
  have hunb : ∀ m : ℕ, ∃ x : List Bool, m ≤ B x := fun m ↦
    let ⟨x, hx⟩ := h m
    ⟨x, Nat.le_of_lt hx⟩
  obtain ⟨g, hg, hgm⟩ := exists_computable_forall_le_of_unbounded hB hunb
  exact hnone ⟨g, hg, fun m ↦ (hgm m).trans (hle (g m))⟩

private lemma bddAbove_of_exists_upper_bound {B : List Bool → ℕ}
    (hM : ∃ M : ℕ, ∀ x : List Bool, B x ≤ M) : BddAbove (Set.range B) := by
  obtain ⟨M, hM⟩ := hM
  exact ⟨M, by rintro _ ⟨x, rfl⟩; exact hM x⟩

/-- No unbounded computable lower bound for `Computability.prefixComplexity`: every computable
function `B : List Bool → ℕ` with `B x ≤ prefixComplexity x` for all `x` admits an explicit
uniform upper bound `M : ℕ`. -/
theorem exists_upper_bound_of_computable_le_prefixComplexity {B : List Bool → ℕ}
    (hB : Computable B) (hle : ∀ x : List Bool, B x ≤ prefixComplexity x) :
    ∃ M : ℕ, ∀ x : List Bool, B x ≤ M :=
  exists_upper_bound_of_computable_le not_exists_computable_forall_le_prefixComplexity hB hle

/-- No unbounded computable lower bound for `Computability.prefixComplexity`: every computable
function `B : List Bool → ℕ` with `B x ≤ prefixComplexity x` for all `x` satisfies
`BddAbove (Set.range B)`. -/
theorem bddAbove_of_computable_le_prefixComplexity {B : List Bool → ℕ}
    (hB : Computable B) (hle : ∀ x : List Bool, B x ≤ prefixComplexity x) :
    BddAbove (Set.range B) :=
  bddAbove_of_exists_upper_bound (exists_upper_bound_of_computable_le_prefixComplexity hB hle)

/-- No unbounded computable lower bound for `Computability.prefixComplexityCond`: for any fixed
auxiliary word `y`, every computable function `B : List Bool → ℕ` with
`B x ≤ prefixComplexityCond x y` for all `x` admits an explicit uniform upper bound `M : ℕ`. -/
theorem exists_upper_bound_of_computable_le_prefixComplexityCond {y : List Bool}
    {B : List Bool → ℕ} (hB : Computable B)
    (hle : ∀ x : List Bool, B x ≤ prefixComplexityCond x y) :
    ∃ M : ℕ, ∀ x : List Bool, B x ≤ M :=
  exists_upper_bound_of_computable_le
    (not_exists_computable_forall_le_prefixComplexityCond y) hB hle

/-- No unbounded computable lower bound for `Computability.prefixComplexityCond`: for any fixed
auxiliary word `y`, every computable function `B : List Bool → ℕ` with
`B x ≤ prefixComplexityCond x y` for all `x` satisfies `BddAbove (Set.range B)`. -/
theorem bddAbove_of_computable_le_prefixComplexityCond {y : List Bool} {B : List Bool → ℕ}
    (hB : Computable B) (hle : ∀ x : List Bool, B x ≤ prefixComplexityCond x y) :
    BddAbove (Set.range B) :=
  bddAbove_of_exists_upper_bound
    (exists_upper_bound_of_computable_le_prefixComplexityCond hB hle)

/-- No unbounded computable lower bound for `Computability.plainComplexity`: every computable
function `B : List Bool → ℕ` with `B x ≤ plainComplexity x` for all `x` admits an explicit
uniform upper bound `M : ℕ`. -/
theorem exists_upper_bound_of_computable_le_plainComplexity {B : List Bool → ℕ}
    (hB : Computable B) (hle : ∀ x : List Bool, B x ≤ plainComplexity x) :
    ∃ M : ℕ, ∀ x : List Bool, B x ≤ M :=
  exists_upper_bound_of_computable_le not_exists_computable_forall_le_plainComplexity hB hle

/-- No unbounded computable lower bound for `Computability.plainComplexity`: every computable
function `B : List Bool → ℕ` with `B x ≤ plainComplexity x` for all `x` satisfies
`BddAbove (Set.range B)`. -/
theorem bddAbove_of_computable_le_plainComplexity {B : List Bool → ℕ}
    (hB : Computable B) (hle : ∀ x : List Bool, B x ≤ plainComplexity x) :
    BddAbove (Set.range B) :=
  bddAbove_of_exists_upper_bound (exists_upper_bound_of_computable_le_plainComplexity hB hle)

/-- No unbounded computable lower bound for `Computability.plainComplexityCond`: for any fixed
auxiliary word `y`, every computable function `B : List Bool → ℕ` with
`B x ≤ plainComplexityCond x y` for all `x` admits an explicit uniform upper bound `M : ℕ`. -/
theorem exists_upper_bound_of_computable_le_plainComplexityCond {y : List Bool}
    {B : List Bool → ℕ} (hB : Computable B)
    (hle : ∀ x : List Bool, B x ≤ plainComplexityCond x y) :
    ∃ M : ℕ, ∀ x : List Bool, B x ≤ M :=
  exists_upper_bound_of_computable_le
    (not_exists_computable_forall_le_plainComplexityCond y) hB hle

/-- No unbounded computable lower bound for `Computability.plainComplexityCond`: for any fixed
auxiliary word `y`, every computable function `B : List Bool → ℕ` with
`B x ≤ plainComplexityCond x y` for all `x` satisfies `BddAbove (Set.range B)`. -/
theorem bddAbove_of_computable_le_plainComplexityCond {y : List Bool} {B : List Bool → ℕ}
    (hB : Computable B) (hle : ∀ x : List Bool, B x ≤ plainComplexityCond x y) :
    BddAbove (Set.range B) :=
  bddAbove_of_exists_upper_bound
    (exists_upper_bound_of_computable_le_plainComplexityCond hB hle)

/-- Uncomputability of unconditional prefix-free Kolmogorov complexity:
`Computability.prefixComplexity` is not computable. -/
theorem not_computable_prefixComplexity : ¬ Computable prefixComplexity := fun h ↦
  not_bddAbove_prefixComplexity (bddAbove_of_computable_le_prefixComplexity h fun _ ↦ le_rfl)

/-- Uncomputability of unconditional plain Kolmogorov complexity:
`Computability.plainComplexity` is not computable. -/
theorem not_computable_plainComplexity : ¬ Computable plainComplexity := fun h ↦
  not_bddAbove_plainComplexity (bddAbove_of_computable_le_plainComplexity h fun _ ↦ le_rfl)

/-- Uncomputability of conditional prefix-free Kolmogorov complexity at every fixed auxiliary word
`y`: `x ↦ prefixComplexityCond x y` is not computable. -/
theorem not_computable_prefixComplexityCond (y : List Bool) :
    ¬ Computable (fun x : List Bool ↦ prefixComplexityCond x y) := fun h ↦
  not_bddAbove_prefixComplexityCond y
    (bddAbove_of_computable_le_prefixComplexityCond h fun _ ↦ le_rfl)

/-- Uncomputability of conditional plain Kolmogorov complexity at every fixed auxiliary word `y`:
`x ↦ plainComplexityCond x y` is not computable. -/
theorem not_computable_plainComplexityCond (y : List Bool) :
    ¬ Computable (fun x : List Bool ↦ plainComplexityCond x y) := fun h ↦
  not_bddAbove_plainComplexityCond y
    (bddAbove_of_computable_le_plainComplexityCond h fun _ ↦ le_rfl)

/-- Uncomputability of binary conditional prefix-free Kolmogorov complexity
`Computability.prefixComplexityCond`. -/
theorem not_computable₂_prefixComplexityCond : ¬ Computable₂ prefixComplexityCond := fun h ↦
  not_computable_prefixComplexity <|
    (h.comp Computable.id (Computable.const [])).of_eq fun x ↦ (prefixComplexity_def x).symm

/-- Uncomputability of binary conditional plain Kolmogorov complexity
`Computability.plainComplexityCond`. -/
theorem not_computable₂_plainComplexityCond : ¬ Computable₂ plainComplexityCond := fun h ↦
  not_computable_plainComplexity <|
    (h.comp Computable.id (Computable.const [])).of_eq fun x ↦ (plainComplexity_def x).symm

/-- Uncomputability of prefix-free Kolmogorov complexity on unary natural numbers:
`Computability.prefixComplexityNat` is not computable. -/
theorem not_computable_prefixComplexityNat : ¬ Computable prefixComplexityNat := fun h ↦ by
  obtain ⟨M, hM⟩ := exists_upper_bound_of_computable_le_prefixComplexity
    (h.comp Primrec.list_length.to_comp) prefixComplexityNat_le_prefixComplexity
  obtain ⟨n, hn⟩ := forall_exists_le_prefixComplexityNat (M + 1)
  have hnM : prefixComplexityNat n ≤ M := by simpa using hM (natAsString n)
  omega

/-- Uncomputability of plain Kolmogorov complexity on unary natural numbers:
`Computability.plainComplexityNat` is not computable. -/
theorem not_computable_plainComplexityNat : ¬ Computable plainComplexityNat := fun h ↦ by
  obtain ⟨M, hM⟩ := exists_upper_bound_of_computable_le_plainComplexity
    (h.comp Primrec.list_length.to_comp) plainComplexityNat_le_plainComplexity
  obtain ⟨n, hn⟩ := forall_exists_le_plainComplexityNat (M + 1)
  have hnM : plainComplexityNat n ≤ M := by simpa using hM (natAsString n)
  omega

private lemma computable_of_computablePred_le {f : List Bool → ℕ}
    (hf : ComputablePred (fun p : List Bool × ℕ ↦ f p.1 ≤ p.2)) : Computable f :=
  have hex : ∀ x : List Bool, ∃ k : ℕ, f x ≤ k := fun x ↦ ⟨f x, le_rfl⟩
  (Computable.find hf hex).of_eq fun x ↦
    le_antisymm (Nat.find_min' (hex x) le_rfl) (Nat.find_spec (hex x))

private lemma computable_of_computablePred_lt {f : List Bool → ℕ}
    (hf : ComputablePred (fun p : List Bool × ℕ ↦ f p.1 < p.2)) : Computable f := by
  have hdec : Computable (fun p : List Bool × ℕ ↦ decide (f p.1 < p.2 + 1)) :=
    hf.decide.comp (Computable.fst.pair (Primrec.succ.to_comp.comp Computable.snd))
  exact computable_of_computablePred_le (hdec.computablePred.of_eq fun _ ↦ Nat.lt_succ_iff)

/-- The non-strict threshold predicate `prefixComplexity x ≤ k` is not computable. -/
theorem not_computablePred_prefixComplexity_le :
    ¬ ComputablePred (fun p : List Bool × ℕ ↦ prefixComplexity p.1 ≤ p.2) := fun h ↦
  not_computable_prefixComplexity (computable_of_computablePred_le h)

/-- The strict threshold predicate `prefixComplexity x < k` is not computable. -/
theorem not_computablePred_prefixComplexity_lt :
    ¬ ComputablePred (fun p : List Bool × ℕ ↦ prefixComplexity p.1 < p.2) := fun h ↦
  not_computable_prefixComplexity (computable_of_computablePred_lt h)

/-- The non-strict threshold predicate `plainComplexity x ≤ k` is not computable. -/
theorem not_computablePred_plainComplexity_le :
    ¬ ComputablePred (fun p : List Bool × ℕ ↦ plainComplexity p.1 ≤ p.2) := fun h ↦
  not_computable_plainComplexity (computable_of_computablePred_le h)

/-- The strict threshold predicate `plainComplexity x < k` is not computable. -/
theorem not_computablePred_plainComplexity_lt :
    ¬ ComputablePred (fun p : List Bool × ℕ ↦ plainComplexity p.1 < p.2) := fun h ↦
  not_computable_plainComplexity (computable_of_computablePred_lt h)

/-- The conditional non-strict threshold predicate `prefixComplexityCond x y ≤ k` is not
computable. -/
theorem not_computablePred_prefixComplexityCond_le :
    ¬ ComputablePred
        (fun p : (List Bool × List Bool) × ℕ ↦ prefixComplexityCond p.1.1 p.1.2 ≤ p.2) :=
  fun h ↦ not_computablePred_prefixComplexity_le <|
    (h.decide.comp
      ((Computable.fst.pair (Computable.const [])).pair Computable.snd)).computablePred.of_eq
      fun p ↦ by rw [prefixComplexity_def]

/-- The conditional strict threshold predicate `prefixComplexityCond x y < k` is not computable. -/
theorem not_computablePred_prefixComplexityCond_lt :
    ¬ ComputablePred
        (fun p : (List Bool × List Bool) × ℕ ↦ prefixComplexityCond p.1.1 p.1.2 < p.2) :=
  fun h ↦ not_computablePred_prefixComplexity_lt <|
    (h.decide.comp
      ((Computable.fst.pair (Computable.const [])).pair Computable.snd)).computablePred.of_eq
      fun p ↦ by rw [prefixComplexity_def]

/-- The conditional non-strict threshold predicate `plainComplexityCond x y ≤ k` is not
computable. -/
theorem not_computablePred_plainComplexityCond_le :
    ¬ ComputablePred
        (fun p : (List Bool × List Bool) × ℕ ↦ plainComplexityCond p.1.1 p.1.2 ≤ p.2) :=
  fun h ↦ not_computablePred_plainComplexity_le <|
    (h.decide.comp
      ((Computable.fst.pair (Computable.const [])).pair Computable.snd)).computablePred.of_eq
      fun p ↦ by rw [plainComplexity_def]

/-- The conditional strict threshold predicate `plainComplexityCond x y < k` is not computable. -/
theorem not_computablePred_plainComplexityCond_lt :
    ¬ ComputablePred
        (fun p : (List Bool × List Bool) × ℕ ↦ plainComplexityCond p.1.1 p.1.2 < p.2) :=
  fun h ↦ not_computablePred_plainComplexity_lt <|
    (h.decide.comp
      ((Computable.fst.pair (Computable.const [])).pair Computable.snd)).computablePred.of_eq
      fun p ↦ by rw [plainComplexity_def]

end LowerBoundAndUncomputability

section ComputableUpperBounds

/-- Positive contrast to `Computability.exists_upper_bound_of_computable_le_plainComplexity`:
there exists a computable function `U : List Bool → ℕ` bounding `plainComplexity x ≤ U x` for
all `x` (explicitly `U x = x.length + c`). -/
theorem exists_computable_ge_plainComplexity :
    ∃ U : List Bool → ℕ, Computable U ∧ ∀ x : List Bool, plainComplexity x ≤ U x := by
  obtain ⟨c, hc⟩ := plainComplexity_le_length
  exact ⟨fun x ↦ x.length + c,
    (Primrec.nat_add.comp Primrec.list_length (Primrec.const c)).to_comp, hc⟩

/-- Positive contrast to `Computability.exists_upper_bound_of_computable_le_prefixComplexity`:
there exists a computable function `U : List Bool → ℕ` bounding `prefixComplexity x ≤ U x` for
all `x` (explicitly `U x = 2 * x.length + c`). -/
theorem exists_computable_ge_prefixComplexity :
    ∃ U : List Bool → ℕ, Computable U ∧ ∀ x : List Bool, prefixComplexity x ≤ U x := by
  obtain ⟨c₁, hc₁⟩ := prefixComplexity_le_length_add_prefixComplexityNat
  obtain ⟨c₂, hc₂⟩ := prefixComplexityNat_le_two_mul_length_bits
  refine ⟨fun x ↦ 2 * x.length + (c₁ + c₂ + 4),
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.list_length)
      (Primrec.const (c₁ + c₂ + 4))).to_comp, fun x ↦ ?_⟩
  have h₁ := hc₁ x
  have h₂ := hc₂ x.length
  have hbits := four_mul_length_bits_le x.length
  dsimp only
  omega

/-- Conditional positive contrast for plain complexity: there exists a computable binary function
`U : List Bool → List Bool → ℕ` bounding `plainComplexityCond x y ≤ U x y` for all `x` and `y`. -/
theorem exists_computable₂_ge_plainComplexityCond :
    ∃ U : List Bool → List Bool → ℕ,
      Computable₂ U ∧ ∀ x y : List Bool, plainComplexityCond x y ≤ U x y := by
  obtain ⟨U, hU, hle⟩ := exists_computable_ge_plainComplexity
  obtain ⟨c, hc⟩ := plainComplexityCond_le_plainComplexity
  refine ⟨fun x _ ↦ U x + c,
    (Primrec.nat_add.to_comp.comp (hU.comp Computable.fst) (Computable.const c)).to₂,
    fun x y ↦ (hc x y).trans (Nat.add_le_add_right (hle x) c)⟩

/-- Conditional positive contrast for prefix-free complexity: there exists a computable binary
function `U : List Bool → List Bool → ℕ` bounding `prefixComplexityCond x y ≤ U x y` for all `x`
and `y`. -/
theorem exists_computable₂_ge_prefixComplexityCond :
    ∃ U : List Bool → List Bool → ℕ,
      Computable₂ U ∧ ∀ x y : List Bool, prefixComplexityCond x y ≤ U x y := by
  obtain ⟨U, hU, hle⟩ := exists_computable_ge_prefixComplexity
  obtain ⟨c, hc⟩ := prefixComplexityCond_le_prefixComplexity
  refine ⟨fun x _ ↦ U x + c,
    (Primrec.nat_add.to_comp.comp (hU.comp Computable.fst) (Computable.const c)).to₂,
    fun x y ↦ (hc x y).trans (Nat.add_le_add_right (hle x) c)⟩

end ComputableUpperBounds

end Computability

end
