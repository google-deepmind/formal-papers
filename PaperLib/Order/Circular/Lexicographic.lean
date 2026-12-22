module

public import PaperLib.Order.Circular.BasepointCut
public import PaperLib.Order.Circular.Defs

/-!
# Lexicographic Cyclic Orders and Fiberwise Extensions

This module develops fiberwise ordering relations along an arbitrary map $\sigma : C' \to C''$, the
lexicographic cyclic relation $\mathrm{Lex}(\sigma, r'', \{\le_c\})$ splicing fiber binary relations
into a base ternary relation, preservation of Huntington--Novák partial and total cyclic orders
under lexicographic extension, reconstruction of circular betweenness from basepoint cuts via
linearly represented cyclic relations, specializations to injective maps and one-point targets, and
concrete finite-fiber witnesses.

## Main declarations

- `Order.Circular.fiberLE`, `Order.Circular.fiberLE_iff_of_map_eq`, `Order.Circular.fiberLE_refl`,
  `Order.Circular.fiberLE_trans`, `Order.Circular.fiberLE_antisymm`,
  `Order.Circular.fiberLE_total`: fiberwise binary comparison along $\sigma : C' \to C''$ and its
  preorder, partial-order, and linear-order properties.
- `Order.Circular.lexTwoFiberClause`, `Order.Circular.lexOneFiberClause`,
  `Order.Circular.lexCyclicOrder`: two-fiber and single-fiber clauses and the lexicographic cyclic
  relation $\mathrm{Lex}(\sigma, r'', \{\le_c\})$.
- `Order.Circular.IsPartialCyclicOrder.lex`, `Order.Circular.IsTotalCyclicOrder.lex`: preservation
  of partial cyclic orders under partially ordered fibers and total cyclic orders under linearly
  ordered fibers.
- `Order.Circular.linearToCyclicRel_basepointCut_iff_btw`,
  `Order.Circular.lexCyclicOrder_of_injective_of_refl`,
  `Order.Circular.lexCyclicOrder_of_injective`, `Order.Circular.unitFiberLinearOrder`,
  `Order.Circular.lexCyclicOrder_unit_eq_linearToCyclicRel`: basepoint-cut reconstruction,
  injective pullback specialization under reflexive or preordered fibers, and one-point target
  specialization recovering `linearToCyclicRel`.
- `Order.Circular.prodFstFiberLinearOrder`, `Order.Circular.isTotalCyclicOrder_lex_finThree_bool`:
  concrete non-injective two-point fiber extension on `Fin 3 × Bool → Fin 3` and positive/negative
  witnesses for `fiberLE` and `lexCyclicOrder`.
-/

namespace Order.Circular

@[expose] public section

section FiberLexicographicOrder

/-- Fiberwise ordering relation $a \le_\sigma b$ inside a single fiber of $\sigma : C' \to C''$,
asserting that $\sigma(b) = \sigma(a)$ and $(a, \mathrm{rfl}) \le (b, h)$ in the fiber relation over
$\sigma(a)$. -/
def fiberLE {C' C'' : Type*} (σ : C' → C'') (leFib : ∀ c : C'', LE {x : C' // σ x = c})
    (a b : C') : Prop :=
  ∃ h : σ b = σ a, @LE.le {x : C' // σ x = σ a} (leFib (σ a)) ⟨a, rfl⟩ ⟨b, h⟩

/-- Definitional formula for `fiberLE`. -/
lemma fiberLE_def {C' C'' : Type*} (σ : C' → C'') (leFib : ∀ c : C'', LE {x : C' // σ x = c}) :
    fiberLE σ leFib = fun a b ↦
      ∃ h : σ b = σ a, @LE.le {x : C' // σ x = σ a} (leFib (σ a)) ⟨a, rfl⟩ ⟨b, h⟩ := rfl

/-- Unfolding characterization of `fiberLE`. -/
@[simp, grind =]
lemma fiberLE_iff {C' C'' : Type*} {σ : C' → C''} {leFib : ∀ c : C'', LE {x : C' // σ x = c}}
    {a b : C'} :
    fiberLE σ leFib a b ↔
      ∃ h : σ b = σ a, @LE.le {x : C' // σ x = σ a} (leFib (σ a)) ⟨a, rfl⟩ ⟨b, h⟩ := Iff.rfl

/-- Any pair related by `fiberLE` lies in the same $\sigma$-fiber. -/
lemma fiberLE.eq_map {C' C'' : Type*} {σ : C' → C''}
    {leFib : ∀ c : C'', LE {x : C' // σ x = c}} {a b : C'} (h : fiberLE σ leFib a b) :
    σ a = σ b :=
  h.1.symm

/-- Characterization of `fiberLE` when both points are known to map to a given $c \in C''$. -/
lemma fiberLE_iff_of_map_eq {C' C'' : Type*} {σ : C' → C''}
    {leFib : ∀ c : C'', LE {x : C' // σ x = c}} {c : C''} {a b : C'}
    (ha : σ a = c) (hb : σ b = c) :
    fiberLE σ leFib a b ↔ @LE.le {x : C' // σ x = c} (leFib c) ⟨a, ha⟩ ⟨b, hb⟩ := by
  subst ha
  exact ⟨fun ⟨_, hle⟩ ↦ hle, fun hle ↦ ⟨hb, hle⟩⟩

/-- Reflexivity of `fiberLE` when each fiber relation is reflexive. -/
lemma fiberLE_refl_of_refl {C' C'' : Type*} {σ : C' → C''}
    {leFib : ∀ c : C'', LE {x : C' // σ x = c}}
    (hrefl : ∀ (c : C'') (u : {x : C' // σ x = c}), @LE.le {x : C' // σ x = c} (leFib c) u u)
    (a : C') :
    fiberLE σ leFib a a :=
  ⟨rfl, hrefl (σ a) ⟨a, rfl⟩⟩

/-- Reflexivity of `fiberLE` for a family of fiber preorders. -/
lemma fiberLE_refl {C' C'' : Type*} {σ : C' → C''}
    (ordFib : ∀ c : C'', Preorder {x : C' // σ x = c}) (a : C') :
    fiberLE σ (fun c ↦ (ordFib c).toLE) a a :=
  fiberLE_refl_of_refl (fun c u ↦ @le_refl _ (ordFib c) u) a

/-- Transitivity of `fiberLE` for a family of fiber preorders. -/
lemma fiberLE_trans {C' C'' : Type*} {σ : C' → C''}
    (ordFib : ∀ c : C'', Preorder {x : C' // σ x = c}) {a b d : C'}
    (hab : fiberLE σ (fun c ↦ (ordFib c).toLE) a b)
    (hbd : fiberLE σ (fun c ↦ (ordFib c).toLE) b d) :
    fiberLE σ (fun c ↦ (ordFib c).toLE) a d := by
  have hb : σ b = σ a := hab.1
  have hd : σ d = σ a := hbd.1.trans hb
  rw [fiberLE_iff_of_map_eq (c := σ a) rfl hb] at hab
  rw [fiberLE_iff_of_map_eq (c := σ a) hb hd] at hbd
  rw [fiberLE_iff_of_map_eq (c := σ a) rfl hd]
  exact @le_trans _ (ordFib (σ a)) _ _ _ hab hbd

/-- Antisymmetry of `fiberLE` for a family of fiber partial orders. -/
lemma fiberLE_antisymm {C' C'' : Type*} {σ : C' → C''}
    (ordFib : ∀ c : C'', PartialOrder {x : C' // σ x = c}) {a b : C'}
    (hab : fiberLE σ (fun c ↦ (ordFib c).toLE) a b)
    (hba : fiberLE σ (fun c ↦ (ordFib c).toLE) b a) : a = b := by
  have hb : σ b = σ a := hab.1
  rw [fiberLE_iff_of_map_eq (c := σ a) rfl hb] at hab
  rw [fiberLE_iff_of_map_eq (c := σ a) hb rfl] at hba
  exact congrArg Subtype.val (@le_antisymm _ (ordFib (σ a)) _ _ hab hba)

/-- Totality of `fiberLE` within a common fiber for a family of fiber linear orders. -/
lemma fiberLE_total {C' C'' : Type*} {σ : C' → C''}
    (ordFib : ∀ c : C'', LinearOrder {x : C' // σ x = c}) {a b : C'} (h : σ a = σ b) :
    fiberLE σ (fun c ↦ (ordFib c).toLE) a b ∨ fiberLE σ (fun c ↦ (ordFib c).toLE) b a := by
  rw [fiberLE_iff_of_map_eq (c := σ a) rfl h.symm, fiberLE_iff_of_map_eq (c := σ a) h.symm rfl]
  exact @le_total _ (ordFib (σ a)) ⟨a, rfl⟩ ⟨b, h.symm⟩

/-- Auxiliary two-fiber clause in the definition of `lexCyclicOrder`: two arguments lie in the same
fiber distinct from the third, ordered monotonically inside their common fiber. -/
def lexTwoFiberClause {C' C'' : Type*} (σ : C' → C'')
    (leFib : ∀ c : C'', LE {x : C' // σ x = c}) (a b c : C') : Prop :=
  (σ a = σ b ∧ σ b ≠ σ c ∧ fiberLE σ leFib a b) ∨
  (σ b = σ c ∧ σ c ≠ σ a ∧ fiberLE σ leFib b c) ∨
  (σ c = σ a ∧ σ a ≠ σ b ∧ fiberLE σ leFib c a)

/-- Definitional formula for `lexTwoFiberClause`. -/
lemma lexTwoFiberClause_def {C' C'' : Type*} (σ : C' → C'')
    (leFib : ∀ c : C'', LE {x : C' // σ x = c}) :
    lexTwoFiberClause σ leFib = fun a b c ↦
      (σ a = σ b ∧ σ b ≠ σ c ∧ fiberLE σ leFib a b) ∨
      (σ b = σ c ∧ σ c ≠ σ a ∧ fiberLE σ leFib b c) ∨
      (σ c = σ a ∧ σ a ≠ σ b ∧ fiberLE σ leFib c a) := rfl

/-- Unfolding characterization of `lexTwoFiberClause` (kept untagged so `lexCyclicOrder_iff` stays
in `simp` normal form). -/
lemma lexTwoFiberClause_iff {C' C'' : Type*} {σ : C' → C''}
    {leFib : ∀ c : C'', LE {x : C' // σ x = c}} {a b c : C'} :
    lexTwoFiberClause σ leFib a b c ↔
      (σ a = σ b ∧ σ b ≠ σ c ∧ fiberLE σ leFib a b) ∨
      (σ b = σ c ∧ σ c ≠ σ a ∧ fiberLE σ leFib b c) ∨
      (σ c = σ a ∧ σ a ≠ σ b ∧ fiberLE σ leFib c a) := Iff.rfl

/-- Auxiliary single-fiber clause in the definition of `lexCyclicOrder`: all three arguments lie in
the same fiber and form a cyclic chain under `fiberLE`. -/
def lexOneFiberClause {C' C'' : Type*} (σ : C' → C'')
    (leFib : ∀ c : C'', LE {x : C' // σ x = c}) (a b c : C') : Prop :=
  σ a = σ b ∧ σ b = σ c ∧
  ((fiberLE σ leFib a b ∧ fiberLE σ leFib b c) ∨
   (fiberLE σ leFib b c ∧ fiberLE σ leFib c a) ∨
   (fiberLE σ leFib c a ∧ fiberLE σ leFib a b))

/-- Definitional formula for `lexOneFiberClause`. -/
lemma lexOneFiberClause_def {C' C'' : Type*} (σ : C' → C'')
    (leFib : ∀ c : C'', LE {x : C' // σ x = c}) :
    lexOneFiberClause σ leFib = fun a b c ↦
      σ a = σ b ∧ σ b = σ c ∧
      ((fiberLE σ leFib a b ∧ fiberLE σ leFib b c) ∨
       (fiberLE σ leFib b c ∧ fiberLE σ leFib c a) ∨
       (fiberLE σ leFib c a ∧ fiberLE σ leFib a b)) := rfl

/-- Unfolding characterization of `lexOneFiberClause` (kept untagged so `lexCyclicOrder_iff` stays
in `simp` normal form). -/
lemma lexOneFiberClause_iff {C' C'' : Type*} {σ : C' → C''}
    {leFib : ∀ c : C'', LE {x : C' // σ x = c}} {a b c : C'} :
    lexOneFiberClause σ leFib a b c ↔
      σ a = σ b ∧ σ b = σ c ∧
      ((fiberLE σ leFib a b ∧ fiberLE σ leFib b c) ∨
       (fiberLE σ leFib b c ∧ fiberLE σ leFib c a) ∨
       (fiberLE σ leFib c a ∧ fiberLE σ leFib a b)) := Iff.rfl

/-- The *lexicographic cyclic relation* $\mathrm{Lex}(\sigma, r'', \{\le_c\})$ on $C'$ induced by a
map $\sigma : C' \to C''$, a ternary relation $r''$ on $C''$, and binary relations on the fibers
$\{x \in C' \mid \sigma(x) = c\}$: a triple $(a, b, c)$ holds if and only if
$r''(\sigma(a), \sigma(b), \sigma(c))$ holds and either:
1. $\sigma(a), \sigma(b), \sigma(c)$ are pairwise distinct;
2. for some cyclic shift $(x, y, z)$ of $(a, b, c)$, $\sigma(x) = \sigma(y) \neq \sigma(z)$ and
   $x \le_\sigma y$;
3. $\sigma(a) = \sigma(b) = \sigma(c)$ and for some cyclic shift $(x, y, z)$ of $(a, b, c)$,
   $x \le_\sigma y$ and $y \le_\sigma z$. -/
def lexCyclicOrder {C' C'' : Type*} (σ : C' → C'') (r'' : C'' → C'' → C'' → Prop)
    (leFib : ∀ c : C'', LE {x : C' // σ x = c}) (a b c : C') : Prop :=
  r'' (σ a) (σ b) (σ c) ∧
    ((σ a ≠ σ b ∧ σ b ≠ σ c ∧ σ c ≠ σ a) ∨
     lexTwoFiberClause σ leFib a b c ∨
     lexOneFiberClause σ leFib a b c)

/-- Definitional formula for `lexCyclicOrder`. -/
lemma lexCyclicOrder_def {C' C'' : Type*} (σ : C' → C'') (r'' : C'' → C'' → C'' → Prop)
    (leFib : ∀ c : C'', LE {x : C' // σ x = c}) :
    lexCyclicOrder σ r'' leFib = fun a b c ↦
      r'' (σ a) (σ b) (σ c) ∧
        ((σ a ≠ σ b ∧ σ b ≠ σ c ∧ σ c ≠ σ a) ∨
         lexTwoFiberClause σ leFib a b c ∨
         lexOneFiberClause σ leFib a b c) := rfl

/-- Unfolding characterization of `lexCyclicOrder`. -/
@[simp, grind =]
lemma lexCyclicOrder_iff {C' C'' : Type*} {σ : C' → C''} {r'' : C'' → C'' → C'' → Prop}
    {leFib : ∀ c : C'', LE {x : C' // σ x = c}} {a b c : C'} :
    lexCyclicOrder σ r'' leFib a b c ↔
      r'' (σ a) (σ b) (σ c) ∧
        ((σ a ≠ σ b ∧ σ b ≠ σ c ∧ σ c ≠ σ a) ∨
         lexTwoFiberClause σ leFib a b c ∨
         lexOneFiberClause σ leFib a b c) := Iff.rfl

end FiberLexicographicOrder

section LexicographicAntisymmetry

private lemma lexCyclicOrder_cyclic_left {C' C'' : Type*} {σ : C' → C''}
    {r'' : C'' → C'' → C'' → Prop} (hr'' : IsPartialCyclicOrder r'')
    {leFib : ∀ c : C'', LE {x : C' // σ x = c}} {a b c : C'}
    (h : lexCyclicOrder σ r'' leFib a b c) :
    lexCyclicOrder σ r'' leFib b c a := by
  refine ⟨hr''.cyclic_left h.1, ?_⟩
  rcases h.2 with ⟨hab, hbc, hca⟩ | (h2 | h2 | h2) | ⟨hab, hbc, h1 | h1 | h1⟩
  · exact Or.inl ⟨hbc, hca, hab⟩
  · exact Or.inr (Or.inl (Or.inr (Or.inr h2)))
  · exact Or.inr (Or.inl (Or.inl h2))
  · exact Or.inr (Or.inl (Or.inr (Or.inl h2)))
  · exact Or.inr (Or.inr ⟨hbc, (hab.trans hbc).symm, Or.inr (Or.inr h1)⟩)
  · exact Or.inr (Or.inr ⟨hbc, (hab.trans hbc).symm, Or.inl h1⟩)
  · exact Or.inr (Or.inr ⟨hbc, (hab.trans hbc).symm, Or.inr (Or.inl h1)⟩)

private lemma lexTwoFiber_extract_ab {C' C'' : Type*} {σ : C' → C''}
    {leFib : ∀ c : C'', LE {x : C' // σ x = c}} {a b c : C'}
    (hsab : σ a = σ b) (hsbc : σ b ≠ σ c)
    (h : (σ a ≠ σ b ∧ σ b ≠ σ c ∧ σ c ≠ σ a) ∨
      lexTwoFiberClause σ leFib a b c ∨ lexOneFiberClause σ leFib a b c) :
    fiberLE σ leFib a b := by
  rcases h with ⟨hne, _⟩ | (⟨_, _, hab⟩ | ⟨h_eq, _⟩ | ⟨h_eq, _⟩) | ⟨_, h_eq, _⟩
  · exact absurd hsab hne
  · exact hab
  · exact absurd h_eq hsbc
  · exact absurd (hsab.symm.trans h_eq.symm) hsbc
  · exact absurd h_eq hsbc

private lemma lexOneFiber_extract {C' C'' : Type*} {σ : C' → C''}
    {leFib : ∀ c : C'', LE {x : C' // σ x = c}} {a b c : C'}
    (hsab : σ a = σ b) (hsbc : σ b = σ c)
    (h : (σ a ≠ σ b ∧ σ b ≠ σ c ∧ σ c ≠ σ a) ∨
      lexTwoFiberClause σ leFib a b c ∨ lexOneFiberClause σ leFib a b c) :
    (fiberLE σ leFib a b ∧ fiberLE σ leFib b c) ∨
    (fiberLE σ leFib b c ∧ fiberLE σ leFib c a) ∨
    (fiberLE σ leFib c a ∧ fiberLE σ leFib a b) := by
  rcases h with ⟨hne, _⟩ | (⟨_, hne, _⟩ | ⟨_, hne, _⟩ | ⟨_, hne, _⟩) | ⟨_, _, h1⟩
  · exact absurd hsab hne
  · exact absurd hsbc hne
  · exact absurd (hsab.trans hsbc).symm hne
  · exact absurd hsab hne
  · exact h1

private lemma le_ext {α : Type*} {l₁ l₂ : LE α}
    (h : ∀ a b : α, @LE.le α l₁ a b ↔ @LE.le α l₂ a b) : l₁ = l₂ := by
  cases l₁; cases l₂; congr; funext a b; exact propext (h a b)

/-- Extensionality for two `LE` structures on a single fiber $\{x \in C' \mid \sigma(x) = c\}$. -/
lemma fiberLE_at_ext {C' C'' : Type*} {σ : C' → C''} {c : C''}
    {l₁ l₂ : LE {x : C' // σ x = c}}
    (h : ∀ u v : {x : C' // σ x = c}, @LE.le _ l₁ u v ↔ @LE.le _ l₂ u v) : l₁ = l₂ :=
  le_ext h

/-- Extensionality for families of fiber `LE` relations along $\sigma : C' \to C''$. -/
lemma fiberLE_family_ext {C' C'' : Type*} {σ : C' → C''}
    {le₁ le₂ : ∀ c : C'', LE {x : C' // σ x = c}}
    (h : ∀ (c : C'') (u v : {x : C' // σ x = c}),
      @LE.le _ (le₁ c) u v ↔ @LE.le _ (le₂ c) u v) : le₁ = le₂ :=
  funext fun c ↦ le_ext (h c)

/-- In `lexCyclicOrder σ r'' leFib a b c`, if $\sigma(a) = \sigma(b) \neq \sigma(c)$, then
`fiberLE σ leFib a b` holds. -/
theorem lexCyclicOrder.fiberLE_of_map_eq {C' C'' : Type*} {σ : C' → C''}
    {r'' : C'' → C'' → C'' → Prop} {leFib : ∀ c : C'', LE {x : C' // σ x = c}} {a b c : C'}
    (h : lexCyclicOrder σ r'' leFib a b c) (hsab : σ a = σ b) (hsbc : σ b ≠ σ c) :
    fiberLE σ leFib a b :=
  lexTwoFiber_extract_ab hsab hsbc h.2

/-- In `lexCyclicOrder σ r'' leFib a b c`, if $\sigma(a) = \sigma(b) = \sigma(c)$, then $(a, b, c)$
forms a cyclic chain under `fiberLE σ leFib`. -/
theorem lexCyclicOrder.fiberLE_chain_of_map_eq {C' C'' : Type*} {σ : C' → C''}
    {r'' : C'' → C'' → C'' → Prop} {leFib : ∀ c : C'', LE {x : C' // σ x = c}} {a b c : C'}
    (h : lexCyclicOrder σ r'' leFib a b c) (hsab : σ a = σ b) (hsbc : σ b = σ c) :
    (fiberLE σ leFib a b ∧ fiberLE σ leFib b c) ∨
    (fiberLE σ leFib b c ∧ fiberLE σ leFib c a) ∨
    (fiberLE σ leFib c a ∧ fiberLE σ leFib a b) :=
  lexOneFiber_extract hsab hsbc h.2

private lemma lexOneFiber_to_btw {C' C'' : Type*} {σ : C' → C''}
    {leFib : ∀ c : C'', LE {x : C' // σ x = c}} {a b c : C'}
    (hsab : σ a = σ b) (hsac : σ a = σ c)
    (h : (fiberLE σ leFib a b ∧ fiberLE σ leFib b c) ∨
      (fiberLE σ leFib b c ∧ fiberLE σ leFib c a) ∨
      (fiberLE σ leFib c a ∧ fiberLE σ leFib a b)) :
    @linearToCyclicRel {x : C' // σ x = σ a} (leFib (σ a))
      ⟨a, rfl⟩ ⟨b, hsab.symm⟩ ⟨c, hsac.symm⟩ := by
  rcases h with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩
  · exact Or.inl ⟨(fiberLE_iff_of_map_eq rfl hsab.symm).mp p,
      (fiberLE_iff_of_map_eq hsab.symm hsac.symm).mp q⟩
  · exact Or.inr (Or.inl ⟨(fiberLE_iff_of_map_eq hsab.symm hsac.symm).mp p,
      (fiberLE_iff_of_map_eq hsac.symm rfl).mp q⟩)
  · exact Or.inr (Or.inr ⟨(fiberLE_iff_of_map_eq hsac.symm rfl).mp p,
      (fiberLE_iff_of_map_eq rfl hsab.symm).mp q⟩)

private lemma btw_to_lexOneFiber {C' C'' : Type*} {σ : C' → C''}
    {leFib : ∀ c : C'', LE {x : C' // σ x = c}} {c₀ : C''} {a b c : C'}
    (ha : σ a = c₀) (hb : σ b = c₀) (hc : σ c = c₀)
    (h : @linearToCyclicRel {x : C' // σ x = c₀} (leFib c₀) ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩) :
    lexOneFiberClause σ leFib a b c := by
  refine ⟨ha.trans hb.symm, hb.trans hc.symm, ?_⟩
  rcases h with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩
  · exact Or.inl ⟨(fiberLE_iff_of_map_eq ha hb).mpr p, (fiberLE_iff_of_map_eq hb hc).mpr q⟩
  · exact Or.inr (Or.inl ⟨(fiberLE_iff_of_map_eq hb hc).mpr p, (fiberLE_iff_of_map_eq hc ha).mpr q⟩)
  · exact Or.inr (Or.inr ⟨(fiberLE_iff_of_map_eq hc ha).mpr p, (fiberLE_iff_of_map_eq ha hb).mpr q⟩)

private lemma lexCyclicOrder_antisymm {C' C'' : Type*} {σ : C' → C''}
    {r'' : C'' → C'' → C'' → Prop} (hr'' : IsPartialCyclicOrder r'')
    (ordFib : ∀ c : C'', PartialOrder {x : C' // σ x = c}) {a b c : C'}
    (h₁ : lexCyclicOrder σ r'' (fun c ↦ (ordFib c).toLE) a b c)
    (h₂ : lexCyclicOrder σ r'' (fun c ↦ (ordFib c).toLE) b a c) :
    a = b ∨ b = c ∨ c = a := by
  let leFib := fun c ↦ (ordFib c).toLE
  rcases eq_or_ne (σ a) (σ b) with hsab | hsab
  · rcases eq_or_ne (σ b) (σ c) with hsbc | hsbc
    · let P : PartialOrder {x : C' // σ x = σ a} := ordFib (σ a)
      let cpo : CircularPartialOrder {x : C' // σ x = σ a} :=
        PartialOrder.toCircularPartialOrder {x : C' // σ x = σ a}
      let : CircularPartialOrder {x : C' // σ x = σ a} := cpo
      have hb₁ : btw (⟨a, rfl⟩ : {x : C' // σ x = σ a}) ⟨b, hsab.symm⟩
          ⟨c, (hsab.trans hsbc).symm⟩ :=
        lexOneFiber_to_btw hsab (hsab.trans hsbc) (lexOneFiber_extract hsab hsbc h₁.2)
      have hb₂ : btw (⟨a, rfl⟩ : {x : C' // σ x = σ a}) ⟨c, (hsab.trans hsbc).symm⟩
          ⟨b, hsab.symm⟩ :=
        lexOneFiber_to_btw (hsab.trans hsbc) hsab
          (lexOneFiber_extract (hsab.trans hsbc) hsbc.symm (lexCyclicOrder_cyclic_left hr'' h₂).2)
      rcases btw_antisymm hb₁ hb₂.cyclic_left with hxy | hyz | hzx
      · exact Or.inl (congrArg Subtype.val hxy)
      · exact Or.inr (Or.inl (congrArg Subtype.val hyz))
      · exact Or.inr (Or.inr (congrArg Subtype.val hzx))
    · have h_ab := lexTwoFiber_extract_ab hsab hsbc h₁.2
      have h_ba := lexTwoFiber_extract_ab hsab.symm (fun h ↦ hsbc (hsab.symm.trans h)) h₂.2
      exact Or.inl (fiberLE_antisymm ordFib h_ab h_ba)
  · rcases hr''.antisymm h₁.1 h₂.1 with h_eq | hsbc | hsca
    · exact absurd h_eq hsab
    · have h_bc := lexTwoFiber_extract_ab hsbc (fun h ↦ hsab (hsbc.trans h).symm)
        (lexCyclicOrder_cyclic_left hr'' h₁).2
      have h_cb := lexTwoFiber_extract_ab hsbc.symm hsab.symm
        (lexCyclicOrder_cyclic_left hr'' (lexCyclicOrder_cyclic_left hr'' h₂)).2
      exact Or.inr (Or.inl (fiberLE_antisymm ordFib h_bc h_cb))
    · have h_ca := lexTwoFiber_extract_ab hsca hsab
        (lexCyclicOrder_cyclic_left hr'' (lexCyclicOrder_cyclic_left hr'' h₁)).2
      have h_ac := lexTwoFiber_extract_ab hsca.symm (fun h ↦ hsab (hsca.symm.trans h))
        (lexCyclicOrder_cyclic_left hr'' h₂).2
      exact Or.inr (Or.inr (fiberLE_antisymm ordFib h_ca h_ac))

private lemma lexCyclicOrder_diag_left {C' C'' : Type*} {σ : C' → C''}
    {r'' : C'' → C'' → C'' → Prop} (hr'' : IsPartialCyclicOrder r'')
    (ordFib : ∀ c : C'', Preorder {x : C' // σ x = c}) {a b c : C'}
    (h : lexCyclicOrder σ r'' (fun c ↦ (ordFib c).toLE) a b c) :
    lexCyclicOrder σ r'' (fun c ↦ (ordFib c).toLE) a a c := by
  let leFib := fun c ↦ (ordFib c).toLE
  refine ⟨hr''.diag_left_of_rel h.1, ?_⟩
  rcases eq_or_ne (σ a) (σ c) with hsac | hsac
  · rcases eq_or_ne (σ a) (σ b) with hsab | hsab
    · have hsbc : σ b = σ c := hsab.symm.trans hsac
      refine Or.inr (Or.inr ⟨rfl, hsac, ?_⟩)
      rcases lexOneFiber_extract hsab hsbc h.2 with ⟨hab, hbc⟩ | ⟨_, hca⟩ | ⟨hca, _⟩
      · exact Or.inl ⟨fiberLE_refl ordFib a, fiberLE_trans ordFib hab hbc⟩
      · exact Or.inr (Or.inr ⟨hca, fiberLE_refl ordFib a⟩)
      · exact Or.inr (Or.inr ⟨hca, fiberLE_refl ordFib a⟩)
    · have hca : fiberLE σ leFib c a :=
        lexTwoFiber_extract_ab hsac.symm hsab (lexCyclicOrder_cyclic_left hr''
          (lexCyclicOrder_cyclic_left hr'' h)).2
      exact Or.inr (Or.inr ⟨rfl, hsac, Or.inr (Or.inr ⟨hca, fiberLE_refl ordFib a⟩)⟩)
  · exact Or.inr (Or.inl (Or.inl ⟨rfl, hsac, fiberLE_refl ordFib a⟩))

end LexicographicAntisymmetry

section LexicographicTransitivity

private lemma lexCyclicOrder_trans_left {C' C'' : Type*} {σ : C' → C''}
    {r'' : C'' → C'' → C'' → Prop} (hr'' : IsPartialCyclicOrder r'')
    (ordFib : ∀ c : C'', PartialOrder {x : C' // σ x = c}) {a b c d : C'}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hcd : c ≠ d)
    (h₁ : lexCyclicOrder σ r'' (fun c ↦ (ordFib c).toLE) a b c)
    (h₂ : lexCyclicOrder σ r'' (fun c ↦ (ordFib c).toLE) a c d) :
    lexCyclicOrder σ r'' (fun c ↦ (ordFib c).toLE) a b d := by
  let leFib := fun c ↦ (ordFib c).toLE
  let hpre := fun c ↦ (ordFib c).toPreorder
  rcases eq_or_ne (σ a) (σ b) with hsab | hsab
  · rcases eq_or_ne (σ a) (σ c) with hsac | hsac
    · rcases eq_or_ne (σ a) (σ d) with hsad | hsad
      · let P : PartialOrder {x : C' // σ x = σ a} := ordFib (σ a)
        let : CircularPartialOrder {x : C' // σ x = σ a} :=
          PartialOrder.toCircularPartialOrder {x : C' // σ x = σ a}
        have hb₁ : btw (⟨a, rfl⟩ : {x : C' // σ x = σ a}) ⟨b, hsab.symm⟩ ⟨c, hsac.symm⟩ :=
          lexOneFiber_to_btw hsab hsac (lexOneFiber_extract hsab (hsab.symm.trans hsac) h₁.2)
        have hb₂ : btw (⟨a, rfl⟩ : {x : C' // σ x = σ a}) ⟨c, hsac.symm⟩ ⟨d, hsad.symm⟩ :=
          lexOneFiber_to_btw hsac hsad (lexOneFiber_extract hsac (hsac.symm.trans hsad) h₂.2)
        have hs₁ : sbtw (⟨a, rfl⟩ : {x : C' // σ x = σ a}) ⟨b, hsab.symm⟩ ⟨c, hsac.symm⟩ :=
          sbtw_iff_btw_not_btw.mpr ⟨hb₁, fun hrev ↦ (btw_antisymm hb₁ hrev).elim
            (fun h ↦ hab (congrArg Subtype.val h)) fun h ↦ h.elim
              (fun h ↦ hbc (congrArg Subtype.val h)) (fun h ↦ hac (congrArg Subtype.val h.symm))⟩
        have hs₂ : sbtw (⟨a, rfl⟩ : {x : C' // σ x = σ a}) ⟨c, hsac.symm⟩ ⟨d, hsad.symm⟩ :=
          sbtw_iff_btw_not_btw.mpr ⟨hb₂, fun hrev ↦ (btw_antisymm hb₂ hrev).elim
            (fun h ↦ hac (congrArg Subtype.val h)) fun h ↦ h.elim
              (fun h ↦ hcd (congrArg Subtype.val h)) (fun h ↦ had (congrArg Subtype.val h.symm))⟩
        exact ⟨by rw [← hsab, ← hsad]; exact hr''.refl (σ a),
          Or.inr (Or.inr (btw_to_lexOneFiber rfl hsab.symm hsad.symm
            (hs₁.trans_right hs₂).btw))⟩
      · have hle_ac : fiberLE σ leFib a c :=
          lexTwoFiber_extract_ab hsac (hsac.symm.trans_ne hsad) h₂.2
        have hle_ab : fiberLE σ leFib a b := by
          rcases lexOneFiber_extract hsab (hsab.symm.trans hsac) h₁.2 with
            ⟨p, _⟩ | ⟨_, q⟩ | ⟨_, q⟩
          · exact p
          · exact absurd (fiberLE_antisymm ordFib hle_ac q) hac
          · exact q
        refine ⟨by have h₂' := h₂.1; rw [← hsac] at h₂'; rw [← hsab]; exact h₂',
          Or.inr (Or.inl (Or.inl ⟨hsab, hsab.symm.trans_ne hsad, hle_ab⟩))⟩
    · have hle_ab : fiberLE σ leFib a b :=
        lexTwoFiber_extract_ab hsab (hsab.symm.trans_ne hsac) h₁.2
      rcases eq_or_ne (σ a) (σ d) with hsad | hsad
      · have hle_da : fiberLE σ leFib d a :=
          lexTwoFiber_extract_ab hsad.symm hsac (lexCyclicOrder_cyclic_left hr''
            (lexCyclicOrder_cyclic_left hr'' h₂)).2
        exact ⟨by rw [← hsab, ← hsad]; exact hr''.refl (σ a),
          Or.inr (Or.inr ⟨hsab, hsab.symm.trans hsad, Or.inr (Or.inr ⟨hle_da, hle_ab⟩)⟩)⟩
      · exact ⟨by rw [← hsab]; exact hr''.diag_left_of_rel h₂.1,
          Or.inr (Or.inl (Or.inl ⟨hsab, hsab.symm.trans_ne hsad, hle_ab⟩))⟩
  · rcases eq_or_ne (σ b) (σ c) with hsbc | hsbc
    · have hle_bc : fiberLE σ leFib b c :=
        lexTwoFiber_extract_ab hsbc (hsbc ▸ hsab.symm) (lexCyclicOrder_cyclic_left hr'' h₁).2
      rcases eq_or_ne (σ c) (σ d) with hscd | hscd
      · have hle_cd : fiberLE σ leFib c d :=
          lexTwoFiber_extract_ab hscd (hscd ▸ (hsab.trans_eq hsbc).symm)
            (lexCyclicOrder_cyclic_left hr'' h₂).2
        have hle_bd : fiberLE σ leFib b d := fiberLE_trans hpre hle_bc hle_cd
        have hsbd : σ b = σ d := hsbc.trans hscd
        exact ⟨by rw [hsbc]; exact h₂.1, Or.inr (Or.inl (Or.inr (Or.inl
          ⟨hsbd, hsbd ▸ hsab.symm, hle_bd⟩)))⟩
      · rcases eq_or_ne (σ a) (σ d) with hsad | hsad
        · have hle_da : fiberLE σ leFib d a :=
            lexTwoFiber_extract_ab hsad.symm (hsab.trans_eq hsbc)
              (lexCyclicOrder_cyclic_left hr'' (lexCyclicOrder_cyclic_left hr'' h₂)).2
          have hr_abd : r'' (σ a) (σ b) (σ d) := by
            rw [← hsad, hsbc]; exact hr''.diag_mid_of_rel h₁.1
          exact ⟨hr_abd, Or.inr (Or.inl (Or.inr (Or.inr ⟨hsad.symm, hsab, hle_da⟩)))⟩
        · exact ⟨by rw [hsbc]; exact h₂.1, Or.inl ⟨hsab, hsbc.trans_ne hscd, hsad.symm⟩⟩
    · rcases eq_or_ne (σ a) (σ c) with hsac | hsac
      · have hle_ca : fiberLE σ leFib c a :=
          lexTwoFiber_extract_ab hsac.symm hsab (lexCyclicOrder_cyclic_left hr''
            (lexCyclicOrder_cyclic_left hr'' h₁)).2
        rcases eq_or_ne (σ c) (σ d) with hscd | hscd
        · rcases lexOneFiber_extract hsac hscd h₂.2 with ⟨p, _⟩ | ⟨_, q⟩ | ⟨_, q⟩
          · exact absurd (fiberLE_antisymm ordFib p hle_ca) hac
          · have hsda : σ d = σ a := (hsac.trans hscd).symm
            exact ⟨by rw [hsda]; exact hsac ▸ h₁.1,
              Or.inr (Or.inl (Or.inr (Or.inr ⟨hsda, hsab, q⟩)))⟩
          · exact absurd (fiberLE_antisymm ordFib q hle_ca) hac
        · have hle_ac : fiberLE σ leFib a c := lexTwoFiber_extract_ab hsac hscd h₂.2
          exact absurd (fiberLE_antisymm ordFib hle_ac hle_ca) hac
      · rcases eq_or_ne (σ c) (σ d) with hscd | hscd
        · exact ⟨by rw [← hscd]; exact h₁.1, Or.inl ⟨hsab, hscd ▸ hsbc, hscd ▸ hsac.symm⟩⟩
        · rcases eq_or_ne (σ a) (σ d) with hsad | hsad
          · have hle_da : fiberLE σ leFib d a :=
              lexTwoFiber_extract_ab hsad.symm hsac (lexCyclicOrder_cyclic_left hr''
                (lexCyclicOrder_cyclic_left hr'' h₂)).2
            have hr_abd : r'' (σ a) (σ b) (σ d) := by
              rw [← hsad]; exact hr''.cyclic_right (hr''.diag_right_of_rel (hr''.cyclic_left h₁.1))
            exact ⟨hr_abd, Or.inr (Or.inl (Or.inr (Or.inr ⟨hsad.symm, hsab, hle_da⟩)))⟩
          · rcases eq_or_ne (σ b) (σ d) with hsbd | hsbd
            · exfalso
              have h_acb : r'' (σ a) (σ c) (σ b) := hsbd ▸ h₂.1
              rcases hr''.antisymm (hr''.cyclic_left h₁.1) (hr''.cyclic_left h_acb) with
                h | h | h
              · exact hsbc h
              · exact hsac h.symm
              · exact hsab h
            · have h_abd : r'' (σ a) (σ b) (σ d) :=
                (hr''.trans_distinct hsab hsac hsad hsbc hsbd hscd h₁.1 h₂.1).1
              exact ⟨h_abd, Or.inl ⟨hsab, hsbd, hsad.symm⟩⟩

end LexicographicTransitivity

section LexicographicPreservation

@[instance_reducible]
private def dualPartialOrder {α : Type*} (P : PartialOrder α) : PartialOrder α where
  le a b := @LE.le α P.toLE b a
  lt a b := @LT.lt α P.toLT b a
  le_refl a := @le_refl α P.toPreorder a
  le_trans _ _ _ hab hbc := @le_trans α P.toPreorder _ _ _ hbc hab
  lt_iff_le_not_ge a b := @lt_iff_le_not_ge α P.toPreorder b a
  le_antisymm _ _ hab hba := @le_antisymm α P _ _ hba hab

private lemma fiberLE_dual_iff {C' C'' : Type*} {σ : C' → C''}
    (ordFib : ∀ c : C'', PartialOrder {x : C' // σ x = c}) {u v : C'} :
    fiberLE σ (fun c ↦ (dualPartialOrder (ordFib c)).toLE) u v ↔
    fiberLE σ (fun c ↦ (ordFib c).toLE) v u :=
  ⟨fun ⟨huv, hle⟩ ↦ (fiberLE_iff_of_map_eq (leFib := fun c ↦ (ordFib c).toLE) huv rfl).mpr hle,
   fun ⟨hvu, hle⟩ ↦ (fiberLE_iff_of_map_eq
     (leFib := fun c ↦ (dualPartialOrder (ordFib c)).toLE) hvu rfl).mpr hle⟩

private lemma lexCyclicOrder_rev_imp {C' C'' : Type*} {σ : C' → C''}
    {r₁ r₂ : C'' → C'' → C'' → Prop} (hr : ∀ {x y z}, r₁ x y z → r₂ z y x)
    {le₁ le₂ : ∀ c : C'', LE {x : C' // σ x = c}}
    (hle : ∀ {u v : C'}, fiberLE σ le₁ u v → fiberLE σ le₂ v u) {a b c : C'}
    (h : lexCyclicOrder σ r₁ le₁ a b c) :
    lexCyclicOrder σ r₂ le₂ c b a := by
  refine ⟨hr h.1, ?_⟩
  rcases h.2 with ⟨h1, h2, h3⟩ | (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨h2.symm, h1.symm, h3.symm⟩
  · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨h1.symm, fun k ↦ h2 (h1.symm.trans k), hle h3⟩)))
  · exact Or.inr (Or.inl (Or.inl ⟨h1.symm, fun k ↦ h2 (h1.symm.trans k), hle h3⟩))
  · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨h1.symm, fun k ↦ h2 (h1.symm.trans k), hle h3⟩)))
  · refine Or.inr (Or.inr ⟨h2.symm, h1.symm, ?_⟩)
    rcases h3 with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩
    · exact Or.inl ⟨hle q, hle p⟩
    · exact Or.inr (Or.inr ⟨hle q, hle p⟩)
    · exact Or.inr (Or.inl ⟨hle q, hle p⟩)

private lemma lexCyclicOrder_rev {C' C'' : Type*} (σ : C' → C'')
    (r'' : C'' → C'' → C'' → Prop) (ordFib : ∀ c : C'', PartialOrder {x : C' // σ x = c})
    {a b c : C'} :
    lexCyclicOrder σ (fun x y z ↦ r'' z y x)
      (fun c ↦ (dualPartialOrder (ordFib c)).toLE) a b c ↔
    lexCyclicOrder σ r'' (fun c ↦ (ordFib c).toLE) c b a :=
  ⟨lexCyclicOrder_rev_imp id (fun h ↦ (fiberLE_dual_iff ordFib).mp h),
   lexCyclicOrder_rev_imp id (fun h ↦ (fiberLE_dual_iff ordFib).mpr h)⟩

/-- If $r''$ is a partial cyclic order on $C''$ and each fiber $\{x \in C' \mid \sigma(x) = c\}$
carries a partial order, then `lexCyclicOrder` is a partial cyclic order on $C'$. -/
theorem IsPartialCyclicOrder.lex {C' C'' : Type*} (σ : C' → C'')
    {r'' : C'' → C'' → C'' → Prop} (hr'' : IsPartialCyclicOrder r'')
    (ordFib : ∀ c : C'', PartialOrder {x : C' // σ x = c}) :
    IsPartialCyclicOrder (lexCyclicOrder σ r'' (fun c ↦ (ordFib c).toLE)) := by
  let hpre := fun c ↦ (ordFib c).toPreorder
  refine ⟨fun c ↦ ⟨hr''.refl (σ c),
      Or.inr (Or.inr ⟨rfl, rfl, Or.inl ⟨fiberLE_refl hpre c, fiberLE_refl hpre c⟩⟩)⟩,
    fun _ _ _ h₁ h₂ ↦ lexCyclicOrder_antisymm hr'' ordFib h₁ h₂,
    ?_,
    fun _ _ _ h ↦ lexCyclicOrder_cyclic_left hr'' h,
    fun _ _ _ h ↦ lexCyclicOrder_diag_left hr'' hpre h⟩
  intro a b c d hab hac had hbc _ hcd h₁ h₂
  refine ⟨lexCyclicOrder_trans_left hr'' ordFib hab hac had hbc hcd h₁ h₂, ?_⟩
  have h₂_dac : lexCyclicOrder σ r'' (fun c ↦ (ordFib c).toLE) d a c :=
    lexCyclicOrder_cyclic_left hr'' (lexCyclicOrder_cyclic_left hr'' h₂)
  have h_rev : lexCyclicOrder σ (fun x y z ↦ r'' z y x)
      (fun c ↦ (dualPartialOrder (ordFib c)).toLE) c b d :=
    lexCyclicOrder_trans_left hr''.rev
      (fun c ↦ dualPartialOrder (ordFib c))
      hbc.symm hac.symm hcd hab.symm had
      ((lexCyclicOrder_rev σ r'' ordFib).mpr h₁)
      ((lexCyclicOrder_rev σ r'' ordFib).mpr h₂_dac)
  exact lexCyclicOrder_cyclic_left hr'' ((lexCyclicOrder_rev σ r'' ordFib).mp h_rev)

/-- If $r''$ is a total cyclic order on $C''$ and each fiber $\{x \in C' \mid \sigma(x) = c\}$
carries a linear order, then `lexCyclicOrder` is a total cyclic order on $C'$. -/
theorem IsTotalCyclicOrder.lex {C' C'' : Type*} (σ : C' → C'')
    {r'' : C'' → C'' → C'' → Prop} (hr'' : IsTotalCyclicOrder r'')
    (ordFib : ∀ c : C'', LinearOrder {x : C' // σ x = c}) :
    IsTotalCyclicOrder (lexCyclicOrder σ r'' (fun c ↦ (ordFib c).toLE)) := by
  refine ⟨hr''.1.lex σ (fun c ↦ (ordFib c).toPartialOrder), fun a b c ↦ ?_⟩
  rcases eq_or_ne (σ a) (σ b) with hsab | hsab
  · rcases eq_or_ne (σ b) (σ c) with hsbc | hsbc
    · let L : LinearOrder {x : C' // σ x = σ a} := ordFib (σ a)
      let co := LinearOrder.toCircularOrder {x : C' // σ x = σ a}
      let x : {x : C' // σ x = σ a} := ⟨a, rfl⟩
      let y : {x : C' // σ x = σ a} := ⟨b, hsab.symm⟩
      let z : {x : C' // σ x = σ a} := ⟨c, (hsab.trans hsbc).symm⟩
      let : CircularOrder {x : C' // σ x = σ a} := co
      rcases btw_total x y z with h | h
      · exact Or.inl ⟨by rw [← hsab, ← hsbc, ← hsab]; exact hr''.1.refl (σ a),
          Or.inr (Or.inr (btw_to_lexOneFiber rfl hsab.symm (hsab.trans hsbc).symm h))⟩
      · exact Or.inr ⟨by rw [← hsab, ← hsbc, ← hsab]; exact hr''.1.refl (σ a),
          Or.inr (Or.inr (btw_to_lexOneFiber hsab.symm rfl (hsab.trans hsbc).symm h.cyclic_left))⟩
    · rcases fiberLE_total ordFib hsab with hab | hba
      · exact Or.inl ⟨hsab ▸ hr''.refl_left (σ a) (σ c),
          Or.inr (Or.inl (Or.inl ⟨hsab, hsbc, hab⟩))⟩
      · exact Or.inr ⟨hsab ▸ hr''.refl_left (σ a) (σ c),
          Or.inr (Or.inl (Or.inl ⟨hsab.symm, hsab ▸ hsbc, hba⟩))⟩
  · rcases eq_or_ne (σ b) (σ c) with hsbc | hsbc
    · rcases fiberLE_total ordFib hsbc with hbc | hcb
      · exact Or.inl ⟨hsbc ▸ hr''.refl_right (σ a) (σ b),
          Or.inr (Or.inl (Or.inr (Or.inl ⟨hsbc, hsbc ▸ hsab.symm, hbc⟩)))⟩
      · exact Or.inr ⟨hsbc ▸ hr''.refl_left_right (σ b) (σ a),
          Or.inr (Or.inl (Or.inr (Or.inr ⟨hsbc.symm, hsab.symm, hcb⟩)))⟩
    · rcases eq_or_ne (σ c) (σ a) with hsca | hsca
      · rcases fiberLE_total ordFib hsca with hca | hac
        · exact Or.inl ⟨hsca ▸ hr''.refl_left_right (σ c) (σ b),
            Or.inr (Or.inl (Or.inr (Or.inr ⟨hsca, hsab, hca⟩)))⟩
        · exact Or.inr ⟨hsca ▸ hr''.refl_right (σ b) (σ c),
            Or.inr (Or.inl (Or.inr (Or.inl ⟨hsca.symm, hsca ▸ hsab, hac⟩)))⟩
      · rcases hr''.total (σ a) (σ b) (σ c) with h | h
        · exact Or.inl ⟨h, Or.inl ⟨hsab, hsbc, hsca⟩⟩
        · exact Or.inr ⟨h, Or.inl ⟨hsab.symm, hsca.symm, hsbc.symm⟩⟩

end LexicographicPreservation

section SpecializationsAndLinearRepresentations

/-- Reconstructing `Btw.btw` on any `CircularOrder` from `BasepointCut` via `linearToCyclicRel`. -/
theorem linearToCyclicRel_basepointCut_iff_btw {C : Type*} [CircularOrder C] (o a b c : C) :
    linearToCyclicRel (BasepointCut.ofCut o a) (BasepointCut.ofCut o b) (BasepointCut.ofCut o c) ↔
      btw a b c := by
  simp only [linearToCyclicRel_iff, BasepointCut.ofCut_le_ofCut, ← btw_iff_cutLE o]

/-- When $\sigma : C' \to C''$ is injective and each fiber relation `leFib c` is reflexive on
$\{x \in C' \mid \sigma(x) = c\}$, `lexCyclicOrder` coincides with `comapRel`. -/
theorem lexCyclicOrder_of_injective_of_refl {C' C'' : Type*} {σ : C' → C''}
    (hσ : Function.Injective σ) (r'' : C'' → C'' → C'' → Prop)
    (leFib : ∀ c : C'', LE {x : C' // σ x = c})
    (hrefl : ∀ (c : C'') (u : {x : C' // σ x = c}), @LE.le {x : C' // σ x = c} (leFib c) u u) :
    lexCyclicOrder σ r'' leFib = comapRel σ r'' := by
  ext a b c
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  rcases eq_or_ne a b with rfl | hab
  · rcases eq_or_ne a c with rfl | hac
    · exact Or.inr (Or.inr ⟨rfl, rfl, Or.inl
        ⟨fiberLE_refl_of_refl hrefl a, fiberLE_refl_of_refl hrefl a⟩⟩)
    · exact Or.inr (Or.inl (Or.inl ⟨rfl, hσ.ne hac, fiberLE_refl_of_refl hrefl a⟩))
  · rcases eq_or_ne b c with rfl | hbc
    · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨rfl, hσ.ne hab.symm, fiberLE_refl_of_refl hrefl b⟩)))
    · rcases eq_or_ne c a with rfl | hca
      · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨rfl, hσ.ne hab, fiberLE_refl_of_refl hrefl c⟩)))
      · exact Or.inl ⟨hσ.ne hab, hσ.ne hbc, hσ.ne hca⟩

/-- When $\sigma : C' \to C''$ is injective, `lexCyclicOrder` coincides with `comapRel` for any
family of preorders on the fibers. -/
theorem lexCyclicOrder_of_injective {C' C'' : Type*} {σ : C' → C''} (hσ : Function.Injective σ)
    (r'' : C'' → C'' → C'' → Prop)
    (ordFib : ∀ c : C'', Preorder {x : C' // σ x = c}) :
    lexCyclicOrder σ r'' (fun c ↦ (ordFib c).toLE) = comapRel σ r'' :=
  lexCyclicOrder_of_injective_of_refl hσ r'' (fun c ↦ (ordFib c).toLE)
    (fun c u ↦ @le_refl _ (ordFib c) u)

/-- Canonical `LinearOrder` transferred to every fiber of the constant map $A \to \mathrm{Unit}$
from a `LinearOrder` on $A$. -/
@[instance_reducible]
def unitFiberLinearOrder (A : Type*) [LinearOrder A] (u : Unit) :
    LinearOrder (Subtype (fun _ ↦ () = u : A → Prop)) :=
  Subtype.instLinearOrder fun _ ↦ () = u

/-- Definitional formula for `unitFiberLinearOrder`. -/
lemma unitFiberLinearOrder_def (A : Type*) [LinearOrder A] (u : Unit) :
    unitFiberLinearOrder A u = Subtype.instLinearOrder fun _ ↦ () = u := rfl

/-- The `LE` structure of `unitFiberLinearOrder` coincides with `Subtype.instLE`. -/
@[simp]
lemma unitFiberLinearOrder_toLE (A : Type*) [LinearOrder A] (u : Unit) :
    (unitFiberLinearOrder A u).toLE = Subtype.instLE := rfl

/-- The `LT` structure of `unitFiberLinearOrder` coincides with `Subtype.instLT`. -/
@[simp]
lemma unitFiberLinearOrder_toLT (A : Type*) [LinearOrder A] (u : Unit) :
    (unitFiberLinearOrder A u).toLT = Subtype.instLT := rfl

/-- Non-strict comparison in `unitFiberLinearOrder` reduces to comparison in $A$. -/
lemma unitFiberLinearOrder_le_iff {A : Type*} [LinearOrder A] {u : Unit}
    {x y : Subtype (fun _ ↦ () = u : A → Prop)} :
    @LE.le (Subtype (fun _ ↦ () = u : A → Prop)) (unitFiberLinearOrder A u).toLE x y ↔
      x.val ≤ y.val := Iff.rfl

/-- Strict comparison in `unitFiberLinearOrder` reduces to strict comparison in $A$. -/
lemma unitFiberLinearOrder_lt_iff {A : Type*} [LinearOrder A] {u : Unit}
    {x y : Subtype (fun _ ↦ () = u : A → Prop)} :
    @LT.lt (Subtype (fun _ ↦ () = u : A → Prop)) (unitFiberLinearOrder A u).toLT x y ↔
      x.val < y.val := Iff.rfl

/-- When $\sigma : A \to \mathrm{Unit}$ is the unique map to a one-point type and $A$ is linearly
ordered, `lexCyclicOrder` equals `linearToCyclicRel`. -/
theorem lexCyclicOrder_unit_eq_linearToCyclicRel (A : Type*) [LinearOrder A] :
    lexCyclicOrder (Function.const A ()) (fun _ _ _ ↦ True)
      (fun u ↦ (unitFiberLinearOrder A u).toLE) = linearToCyclicRel (A := A) := by
  ext a b c
  have hfib : ∀ x y : A,
      fiberLE (Function.const A ()) (fun u ↦ (unitFiberLinearOrder A u).toLE) x y ↔ x ≤ y :=
    fun _ _ ↦ ⟨fun ⟨_, h⟩ ↦ unitFiberLinearOrder_le_iff.mp h,
      fun h ↦ ⟨rfl, unitFiberLinearOrder_le_iff.mpr h⟩⟩
  simp only [lexCyclicOrder_iff, lexTwoFiberClause, lexOneFiberClause, linearToCyclicRel_iff, hfib,
    ne_eq, not_true_eq_false, false_and, and_false, or_self, false_or, true_and]

end SpecializationsAndLinearRepresentations

section NonVacuityWitnesses

attribute [local instance] decidableBtwFin

/-- Canonical `LinearOrder` on each fiber $\{x \in \alpha \times \beta \mid x.1 = c\}$ of
`Prod.fst`, transferred along the second-coordinate injection into $\beta$. -/
@[instance_reducible]
def prodFstFiberLinearOrder (α β : Type*) [LinearOrder β] (c : α) :
    LinearOrder {x : α × β // x.1 = c} :=
  LinearOrder.lift' (fun u : {x : α × β // x.1 = c} ↦ u.val.2)
    (fun u v huv ↦ Subtype.ext (Prod.ext (u.property.trans v.property.symm) huv))

/-- Definitional formula for `prodFstFiberLinearOrder`. -/
lemma prodFstFiberLinearOrder_def (α β : Type*) [LinearOrder β] (c : α) :
    prodFstFiberLinearOrder α β c =
      LinearOrder.lift' (fun u : {x : α × β // x.1 = c} ↦ u.val.2)
        (fun u v huv ↦ Subtype.ext (Prod.ext (u.property.trans v.property.symm) huv)) := rfl

/-- Non-strict comparison in `prodFstFiberLinearOrder` reduces to comparing second coordinates in
$\beta$. -/
@[simp, grind =]
lemma prodFstFiberLinearOrder_le_iff {α β : Type*} [LinearOrder β] {c : α}
    {u v : {x : α × β // x.1 = c}} :
    @LE.le {x : α × β // x.1 = c} (prodFstFiberLinearOrder α β c).toLE u v ↔ u.val.2 ≤ v.val.2 :=
  Iff.rfl

/-- Positive witness for `fiberLE` on the two-point fiber over `0 : Fin 3` of
`Prod.fst : Fin 3 × Bool → Fin 3`: `(0, false)` precedes `(0, true)`. -/
theorem fiberLE_finThree_bool_false_true :
    fiberLE (Prod.fst : Fin 3 × Bool → Fin 3)
      (fun c ↦ (prodFstFiberLinearOrder (Fin 3) Bool c).toLE)
      (0, false) (0, true) :=
  ⟨rfl, by simp⟩

/-- Negative witness for `fiberLE` within the same two-point fiber over `0 : Fin 3`:
`(0, true)` does not precede `(0, false)`. -/
theorem not_fiberLE_finThree_bool_true_false :
    ¬ fiberLE (Prod.fst : Fin 3 × Bool → Fin 3)
      (fun c ↦ (prodFstFiberLinearOrder (Fin 3) Bool c).toLE)
      (0, true) (0, false) := by
  rintro ⟨_, hle⟩
  exact not_le.mpr Bool.false_lt_true (prodFstFiberLinearOrder_le_iff.mp hle)

/-- Negative witness for `fiberLE` across distinct fibers of `Prod.fst : Fin 3 × Bool → Fin 3`. -/
theorem not_fiberLE_finThree_bool_diff_fiber :
    ¬ fiberLE (Prod.fst : Fin 3 × Bool → Fin 3)
      (fun c ↦ (prodFstFiberLinearOrder (Fin 3) Bool c).toLE)
      (0, false) (1, false) := by
  rintro ⟨h, _⟩
  exact absurd h (by decide)

/-- Positive witness for `IsTotalCyclicOrder.lex`: lexicographically extending standard circular
betweenness on `Fin 3` by two-element `Bool` fibers yields a total cyclic order on
`Fin 3 × Bool`. -/
theorem isTotalCyclicOrder_lex_finThree_bool :
    IsTotalCyclicOrder
      (lexCyclicOrder (Prod.fst : Fin 3 × Bool → Fin 3) (Btw.btw (α := Fin 3))
        (fun c ↦ (prodFstFiberLinearOrder (Fin 3) Bool c).toLE)) :=
  (btw_isTotalCyclicOrder (Fin 3)).lex Prod.fst (prodFstFiberLinearOrder (Fin 3) Bool)

/-- Positive witness for `lexCyclicOrder` on `Fin 3 × Bool`: the two-fiber triple
`((0, false), (0, true), (1, false))` is lexicographically cyclically ordered. -/
theorem lexCyclicOrder_finThree_bool_two_fiber :
    lexCyclicOrder (Prod.fst : Fin 3 × Bool → Fin 3) (Btw.btw (α := Fin 3))
      (fun c ↦ (prodFstFiberLinearOrder (Fin 3) Bool c).toLE)
      (0, false) (0, true) (1, false) :=
  ⟨by decide, Or.inr (Or.inl (Or.inl ⟨rfl, by decide, fiberLE_finThree_bool_false_true⟩))⟩

/-- Negative witness for `lexCyclicOrder` on `Fin 3 × Bool`: reversing the order inside the
doubled fiber over `0` makes `((0, true), (0, false), (1, false))` fail `lexCyclicOrder`. -/
theorem not_lexCyclicOrder_finThree_bool_two_fiber :
    ¬ lexCyclicOrder (Prod.fst : Fin 3 × Bool → Fin 3) (Btw.btw (α := Fin 3))
      (fun c ↦ (prodFstFiberLinearOrder (Fin 3) Bool c).toLE)
      (0, true) (0, false) (1, false) := by
  intro h
  exact not_fiberLE_finThree_bool_true_false
    (lexTwoFiber_extract_ab rfl (by decide) h.2)

end NonVacuityWitnesses

end

end Order.Circular
